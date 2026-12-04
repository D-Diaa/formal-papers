module

public import PaperLib.Analysis.Spectral.CompactCoercive
public import PaperLib.Probability.PointProcess.NumberRigidity
public import PaperLib.Probability.StochasticAiry.BilinearForm
public import PaperLib.Probability.StochasticAiry.FormCompactness

import TauCeti.Analysis.InnerProductSpace.Variational.Rayleigh
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Stochastic Airy Operator: Self-Adjoint Realization and Variational Spectrum

Constructs the unique lower-semibounded Friedrichs self-adjoint realization `saoFriedrichsOp` on
`saoFriedrichsDomain` of the pathwise stochastic Airy bilinear form `saoBilinearForm`, derives its
compact shifted resolvent, orthonormal eigenbasis `saoEigenbasis`, form-domain eigenfunctions
`saoEigenvec`, and ordered diverging variational eigenvalues `saoEigenval`, establishes sequential
Rayleigh--Ritz and Courant--Fischer min-max characterizations together with a countable dense
rational min-max representation yielding continuity congruence and Borel measurability, and builds
the eigenvalue point process `saoEigenprocess` and heat-semigroup trace `saoSemigroupTrace`.

## Main declarations

* `ProbabilityTheory.not_finiteDimensional_saoHalfLineL2`,
  `ProbabilityTheory.saoGardingShift`, `ProbabilityTheory.saoShiftedBilinearForm`,
  `ProbabilityTheory.isCoercive_saoShiftedBilinearForm`: infinite-dimensionality of `L²((0, ∞))`
  and the Gårding-shifted coercive symmetric bilinear form.
* `ProbabilityTheory.saoEigenbasis`, `ProbabilityTheory.saoEigenvec`,
  `ProbabilityTheory.saoEigenval`: `ℕ`-indexed orthonormal eigenbasis, form-domain eigenfunctions,
  and nondecreasing variational eigenvalues diverging to `+∞`.
* `ProbabilityTheory.saoFriedrichsDomain`, `ProbabilityTheory.saoFriedrichsOp`,
  `ProbabilityTheory.mem_saoFriedrichsDomain_iff`,
  `ProbabilityTheory.eq_saoFriedrichsOp_of_form_compatible`: unique form-compatible
  lower-semibounded self-adjoint Friedrichs operator and its compact shifted resolvent.
* `ProbabilityTheory.saoEigenval_eq_seq_rayleigh`,
  `ProbabilityTheory.saoEigenval_eq_rayleigh_ground`,
  `ProbabilityTheory.saoEigenval_eq_courantFischer`,
  `ProbabilityTheory.saoEigenval_eq_iInf_iSup_rat`,
  `ProbabilityTheory.measurable_saoEigenval`, `ProbabilityTheory.aemeasurable_saoEigenval`:
  variational min-max characterizations, continuity congruence, and measurability of eigenvalues.
* `ProbabilityTheory.saoEigenprocess`, `ProbabilityTheory.saoSemigroupTrace`,
  `ProbabilityTheory.not_summable_exp_neg_mul_saoEigenval_of_nonpos`: eigenvalue point process,
  semigroup trace, measurability, and nonpositive-time divergence.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Probability Topology
open scoped ENNReal InnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### 1. Infinite-Dimensionality and Shifted Coercive Bilinear Form -/

private noncomputable def halfLineUnitInd (n : ℕ) : SAOHalfLineL2 :=
  indicatorConstLp 2 measurableSet_Ioc
    (saoHalfLineMeasure_Ioc_ne_top (n : ℝ) ((n : ℝ) + 1)) (1 : ℝ)

private lemma halfLineUnitInd_ne_zero (n : ℕ) : halfLineUnitInd n ≠ 0 := by
  intro h0
  have hnorm : ‖halfLineUnitInd n‖ =
      ‖(1 : ℝ)‖ * saoHalfLineMeasure.real (Ioc (n : ℝ) ((n : ℝ) + 1)) ^
        (1 / (2 : ℝ≥0∞).toReal) :=
    norm_indicatorConstLp (by norm_num) (by norm_num)
  have hsub : Ioc (n : ℝ) ((n : ℝ) + 1) ⊆ Ioi (0 : ℝ) :=
    fun x hx ↦ lt_of_le_of_lt (Nat.cast_nonneg n) hx.1
  have hmeas : saoHalfLineMeasure (Ioc (n : ℝ) ((n : ℝ) + 1)) = 1 := by
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub, Real.volume_Ioc]
    norm_num
  have hreal : saoHalfLineMeasure.real (Ioc (n : ℝ) ((n : ℝ) + 1)) = 1 := by
    rw [measureReal_def, hmeas, ENNReal.toReal_one]
  rw [h0, norm_zero, hreal, Real.one_rpow, mul_one, norm_one] at hnorm; linarith

private lemma inner_halfLineUnitInd_eq_zero {m n : ℕ} (hmn : m ≠ n) :
    ⟪halfLineUnitInd m, halfLineUnitInd n⟫_ℝ = 0 := by
  rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := saoHalfLineMeasure)
      (s := Ioc (m : ℝ) ((m : ℝ) + 1)) (hs := measurableSet_Ioc)
      (hμs := saoHalfLineMeasure_Ioc_ne_top (m : ℝ) ((m : ℝ) + 1)) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (μ := saoHalfLineMeasure)
      (s := Ioc (n : ℝ) ((n : ℝ) + 1)) (hs := measurableSet_Ioc)
      (hμs := saoHalfLineMeasure_Ioc_ne_top (n : ℝ) ((n : ℝ) + 1)) (c := (1 : ℝ))] with x hxm hxn
  change ⟪(halfLineUnitInd m : ℝ → ℝ) x, (halfLineUnitInd n : ℝ → ℝ) x⟫_ℝ = 0
  dsimp only [halfLineUnitInd]; rw [hxm, hxn]
  have hdisj : Disjoint (Ioc (m : ℝ) ((m : ℝ) + 1)) (Ioc (n : ℝ) ((n : ℝ) + 1)) := by
    rw [Set.disjoint_iff_forall_ne]
    rintro x ⟨hxm1, hxm2⟩ y ⟨hyn1, hyn2⟩ rfl
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
  by_cases hx1 : x ∈ Ioc (m : ℝ) ((m : ℝ) + 1)
  · simp [hx1, Set.disjoint_left.1 hdisj hx1]
  · simp [hx1]

/-- `SAOHalfLineL2 = L²((0, ∞))` is infinite-dimensional. -/
theorem not_finiteDimensional_saoHalfLineL2 : ¬ FiniteDimensional ℝ SAOHalfLineL2 := by
  intro hfin
  let N := Module.finrank ℝ SAOHalfLineL2 + 1
  have hli : LinearIndependent ℝ (fun i : Fin N ↦ halfLineUnitInd i.1) := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have hinner : ⟪halfLineUnitInd k.1, ∑ i : Fin N, c i • halfLineUnitInd i.1⟫_ℝ = 0 := by
      rw [hc, inner_zero_right]
    rw [inner_sum] at hinner; simp only [inner_smul_right] at hinner
    have hsingle : c k * ⟪halfLineUnitInd k.1, halfLineUnitInd k.1⟫_ℝ = 0 := by
      rw [← hinner]; symm
      refine Finset.sum_eq_single k (fun i _ hik ↦ ?_) (fun h ↦ (h (Finset.mem_univ k)).elim)
      rw [inner_halfLineUnitInd_eq_zero (Fin.val_ne_of_ne hik.symm), mul_zero]
    rw [real_inner_self_eq_norm_sq] at hsingle
    exact (mul_eq_zero.1 hsingle).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (halfLineUnitInd_ne_zero k.1)))
  have hle := hli.fintype_card_le_finrank; simp only [Fintype.card_fin, N] at hle; omega

/-- Pathwise Gårding shift `γ(ω)` chosen from `exists_garding_saoBilinearForm`. -/
def saoGardingShift {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  Classical.choose (exists_garding_saoBilinearForm β w W ω)

/-- Gårding inequality for `saoBilinearForm β w W ω` with shift `saoGardingShift β w W ω`. -/
theorem saoGardingShift_spec {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (u : SAOFormDomain w) :
    ‖u‖ ^ 2 / 2 ≤
      saoBilinearForm β w W ω u u + saoGardingShift β w W ω * ‖saoToL2 w u‖ ^ 2 :=
  Classical.choose_spec (exists_garding_saoBilinearForm β w W ω) u

private noncomputable def saoL2InnerForm (w : WithTop ℝ) :
    SAOFormDomain w →L[ℝ] SAOFormDomain w →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪saoToL2 w u, saoToL2 w v⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_right]
          map_smul' := fun c v ↦ by
            rw [map_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        change ⟪saoToL2 w (u₁ + u₂), saoToL2 w v⟫_ℝ =
          ⟪saoToL2 w u₁, saoToL2 w v⟫_ℝ + ⟪saoToL2 w u₂, saoToL2 w v⟫_ℝ
        rw [map_add, inner_add_left]
      map_smul' := fun c u ↦ by
        ext v
        change ⟪saoToL2 w (c • u), saoToL2 w v⟫_ℝ = c * ⟪saoToL2 w u, saoToL2 w v⟫_ℝ
        rw [map_smul, real_inner_smul_left] }
    1 fun u v ↦ by
      rw [Real.norm_eq_abs, one_mul]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (norm_saoToL2_le w u) (norm_saoToL2_le w v) (norm_nonneg _) (norm_nonneg _))

/-- Shifted symmetric coercive bilinear form `E_{β, w, ω}(u, v) + γ(ω) ⟨ι_w u, ι_w v⟩`. -/
def saoShiftedBilinearForm {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    SAOFormDomain w →L[ℝ] SAOFormDomain w →L[ℝ] ℝ :=
  saoBilinearForm β w W ω + saoGardingShift β w W ω • saoL2InnerForm w

/-- Pointwise evaluation of `saoShiftedBilinearForm`. -/
@[simp]
theorem saoShiftedBilinearForm_apply {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (u v : SAOFormDomain w) :
    saoShiftedBilinearForm β w W ω u v =
      saoBilinearForm β w W ω u v +
        saoGardingShift β w W ω * ⟪saoToL2 w u, saoToL2 w v⟫_ℝ := by
  rw [saoShiftedBilinearForm]
  change saoBilinearForm β w W ω u v + saoGardingShift β w W ω * saoL2InnerForm w u v = _
  rw [saoL2InnerForm, LinearMap.mkContinuous₂_apply]; rfl

/-- Symmetry of `saoShiftedBilinearForm`. -/
theorem saoShiftedBilinearForm_symm {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (u v : SAOFormDomain w) :
    saoShiftedBilinearForm β w W ω u v = saoShiftedBilinearForm β w W ω v u := by
  simp only [saoShiftedBilinearForm_apply]; rw [saoBilinearForm_symm, real_inner_comm]

/-- Coercivity of `saoShiftedBilinearForm` with coercivity constant `1 / 2`. -/
theorem isCoercive_saoShiftedBilinearForm {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    IsCoercive (saoShiftedBilinearForm β w W ω) := by
  refine ⟨1 / 2, by norm_num, fun u ↦ ?_⟩
  rw [saoShiftedBilinearForm_apply, real_inner_self_eq_norm_sq]
  have hg := saoGardingShift_spec β w W ω u
  linarith [show (1 / 2 : ℝ) * ‖u‖ * ‖u‖ = ‖u‖ ^ 2 / 2 by ring]

/-! ### 2. Variational Eigenbasis, Eigenfunctions, and Eigenvalues -/

private lemma exists_saoSpectralData {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ∃ (basis : HilbertBasis ℕ ℝ SAOHalfLineL2) (eigval : ℕ → ℝ)
      (eigvec : ℕ → SAOFormDomain w),
      (∀ n, 0 < eigval n) ∧ Monotone eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ n, saoToL2 w (eigvec n) = basis n) ∧
      (∀ (n : ℕ) (v : SAOFormDomain w),
        saoShiftedBilinearForm β w W ω (eigvec n) v =
          eigval n * ⟪saoToL2 w (eigvec n), saoToL2 w v⟫_ℝ) ∧
      ∀ x : SAOHalfLineL2,
        HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr x n • basis n)
          ((isCoercive_saoShiftedBilinearForm β w W ω).formSolutionOperator
            (saoToL2 w) x) :=
  (isCoercive_saoShiftedBilinearForm β w W ω).exists_hilbertBasis_nat_forall_apply_eq_smul_inner
    (isCompactOperator_saoToL2 w) (denseRange_saoToL2 w)
    (saoShiftedBilinearForm_symm β w W ω) not_finiteDimensional_saoHalfLineL2

/-- Orthonormal Hilbert basis of `SAOHalfLineL2` formed by the eigenfunctions of
`saoShiftedBilinearForm β w W ω`. -/
def saoEigenbasis {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : HilbertBasis ℕ ℝ SAOHalfLineL2 :=
  Classical.choose (exists_saoSpectralData β w W ω)

private noncomputable def saoShiftedEigenval {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℕ → ℝ :=
  Classical.choose (Classical.choose_spec (exists_saoSpectralData β w W ω))

/-- Form-domain eigenfunction `e_{k, ω} ∈ SAOFormDomain w` corresponding to `saoEigenval`. -/
def saoEigenvec {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) : SAOFormDomain w :=
  Classical.choose
    (Classical.choose_spec (Classical.choose_spec (exists_saoSpectralData β w W ω))) k

/-- `k`-th variational eigenvalue `Λ_k(ω)` of the pathwise stochastic Airy operator. -/
def saoEigenval {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) : ℝ :=
  saoShiftedEigenval β w W ω k - saoGardingShift β w W ω

private lemma saoSpectralData_spec {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (∀ n, 0 < saoShiftedEigenval β w W ω n) ∧
      Monotone (saoShiftedEigenval β w W ω) ∧
      Tendsto (saoShiftedEigenval β w W ω) atTop atTop ∧
      (∀ n, saoToL2 w (saoEigenvec β w W ω n) = saoEigenbasis β w W ω n) ∧
      (∀ (n : ℕ) (v : SAOFormDomain w),
        saoShiftedBilinearForm β w W ω (saoEigenvec β w W ω n) v =
          saoShiftedEigenval β w W ω n *
            ⟪saoToL2 w (saoEigenvec β w W ω n), saoToL2 w v⟫_ℝ) ∧
      ∀ x : SAOHalfLineL2,
        HasSum
          (fun n ↦ (saoShiftedEigenval β w W ω n)⁻¹ •
            (saoEigenbasis β w W ω).repr x n • saoEigenbasis β w W ω n)
          ((isCoercive_saoShiftedBilinearForm β w W ω).formSolutionOperator
            (saoToL2 w) x) :=
  Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (exists_saoSpectralData β w W ω)))

private lemma saoShiftedEigenval_eq {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) :
    saoShiftedEigenval β w W ω k =
      saoEigenval β w W ω k + saoGardingShift β w W ω := by
  simp [saoEigenval]

/-- The `L²`-embedding `saoToL2 w (saoEigenvec β w W ω k)` equals the basis vector
`saoEigenbasis β w W ω k`. -/
@[simp]
theorem saoToL2_saoEigenvec {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) :
    saoToL2 w (saoEigenvec β w W ω k) = saoEigenbasis β w W ω k :=
  (saoSpectralData_spec β w W ω).2.2.2.1 k

/-- Weak eigenvalue identity for `saoBilinearForm` on `saoEigenvec`. -/
theorem saoBilinearForm_saoEigenvec {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) (v : SAOFormDomain w) :
    saoBilinearForm β w W ω (saoEigenvec β w W ω k) v =
      saoEigenval β w W ω k * ⟪saoToL2 w (saoEigenvec β w W ω k), saoToL2 w v⟫_ℝ := by
  have hshift := (saoSpectralData_spec β w W ω).2.2.2.2.1 k v
  rw [saoShiftedBilinearForm_apply, saoShiftedEigenval_eq] at hshift
  linarith

/-- Weak eigenvalue identity for `saoShiftedBilinearForm` on `saoEigenvec`. -/
theorem saoShiftedBilinearForm_saoEigenvec {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) (v : SAOFormDomain w) :
    saoShiftedBilinearForm β w W ω (saoEigenvec β w W ω k) v =
      (saoEigenval β w W ω k + saoGardingShift β w W ω) *
        ⟪saoToL2 w (saoEigenvec β w W ω k), saoToL2 w v⟫_ℝ := by
  rw [← saoShiftedEigenval_eq]
  exact (saoSpectralData_spec β w W ω).2.2.2.2.1 k v

/-- Every eigenvalue strictly exceeds `-saoGardingShift β w W ω`. -/
theorem neg_saoGardingShift_lt_saoEigenval {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) :
    -saoGardingShift β w W ω < saoEigenval β w W ω k := by
  have hpos := (saoSpectralData_spec β w W ω).1 k
  rw [saoShiftedEigenval_eq] at hpos
  linarith

/-- Nondecreasing ordering `Λ_0(ω) ≤ Λ_1(ω) ≤ ⋯` of the variational eigenvalues. -/
theorem monotone_saoEigenval {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Monotone (saoEigenval β w W ω) := by
  intro m n hmn
  have hle := (saoSpectralData_spec β w W ω).2.1 hmn
  rw [saoShiftedEigenval_eq, saoShiftedEigenval_eq] at hle
  linarith

/-- Divergence `Λ_k(ω) → +∞` as `k → ∞`. -/
theorem tendsto_saoEigenval_atTop {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Tendsto (saoEigenval β w W ω) atTop atTop := by
  have ht := (saoSpectralData_spec β w W ω).2.2.1
  have hsub : (fun k ↦ saoShiftedEigenval β w W ω k - saoGardingShift β w W ω) =
      saoEigenval β w W ω := rfl
  rw [← hsub]
  exact ht.atTop_add tendsto_const_nhds

/-- Every eigenfunction `saoEigenvec β w W ω k` is nonzero. -/
theorem saoEigenvec_ne_zero {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) :
    saoEigenvec β w W ω k ≠ 0 := by
  intro h0
  have hn : ‖saoToL2 w (saoEigenvec β w W ω k)‖ = 1 := by
    rw [saoToL2_saoEigenvec]
    exact (saoEigenbasis β w W ω).orthonormal.1 k
  rw [h0, map_zero, norm_zero] at hn
  norm_num at hn

/-! ### 3. Unique Friedrichs Self-Adjoint Realization -/

private noncomputable def saoResolventOp {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : SAOHalfLineL2 →L[ℝ] SAOHalfLineL2 :=
  (isCoercive_saoShiftedBilinearForm β w W ω).formSolutionOperator (saoToL2 w)

private lemma range_saoToL2_orthogonal_eq_bot (w : WithTop ℝ) :
    (LinearMap.range (saoToL2 w : SAOFormDomain w →ₗ[ℝ] SAOHalfLineL2))ᗮ = ⊥ := by
  have hcl :
      (LinearMap.range (saoToL2 w : SAOFormDomain w →ₗ[ℝ] SAOHalfLineL2)).topologicalClosure =
        ⊤ := by
    apply SetLike.coe_injective
    rw [Submodule.topologicalClosure_coe, Submodule.top_coe]
    exact (denseRange_saoToL2 w).closure_range
  rw [← Submodule.orthogonal_closure, hcl]
  exact Submodule.top_orthogonal_eq_bot

private lemma saoResolventOp_injective {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Function.Injective (saoResolventOp β w W ω) := by
  have hker := (isCoercive_saoShiftedBilinearForm β w W ω).ker_formSolutionOperator (saoToL2 w)
  have hlin : LinearMap.ker (saoResolventOp β w W ω : SAOHalfLineL2 →ₗ[ℝ] SAOHalfLineL2) = ⊥ := by
    rw [saoResolventOp, hker, range_saoToL2_orthogonal_eq_bot w]
  exact LinearMap.ker_eq_bot.1 hlin

/-- Operator domain `dom(H_{β, w}(ω)) ⊆ SAOHalfLineL2` of the Friedrichs realization, defined as
the range of the shifted compact Lax--Milgram solution operator. -/
def saoFriedrichsDomain {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : Submodule ℝ SAOHalfLineL2 :=
  LinearMap.range
    ((isCoercive_saoShiftedBilinearForm β w W ω).formSolutionOperator (saoToL2 w) :
      SAOHalfLineL2 →ₗ[ℝ] SAOHalfLineL2)

/-- Definitional characterization of `saoFriedrichsDomain`. -/
theorem saoFriedrichsDomain_def {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    saoFriedrichsDomain β w W ω =
      LinearMap.range
        ((isCoercive_saoShiftedBilinearForm β w W ω).formSolutionOperator (saoToL2 w) :
          SAOHalfLineL2 →ₗ[ℝ] SAOHalfLineL2) := by
  rfl

/-- Intrinsic variational characterization of `saoFriedrichsDomain` independent of the shift `γ`:
`f ∈ dom(H_{β, w}(ω))` iff `f = ι_w u` for some `u ∈ D_w` such that `v ↦ E(u, v)` is
represented in `L²` by some `h`. -/
theorem mem_saoFriedrichsDomain_iff {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (f : SAOHalfLineL2) :
    f ∈ saoFriedrichsDomain β w W ω ↔
      ∃ u : SAOFormDomain w, saoToL2 w u = f ∧
        ∃ h : SAOHalfLineL2, ∀ v : SAOFormDomain w,
          saoBilinearForm β w W ω u v = ⟪h, saoToL2 w v⟫_ℝ := by
  rw [saoFriedrichsDomain_def]
  constructor
  · rintro ⟨g, rfl⟩
    let u := (isCoercive_saoShiftedBilinearForm β w W ω).formSolutionMap (saoToL2 w) g
    refine ⟨u,
      ((isCoercive_saoShiftedBilinearForm β w W ω).formSolutionOperator_apply (saoToL2 w) g).symm,
      g - saoGardingShift β w W ω •
        (isCoercive_saoShiftedBilinearForm β w W ω).formSolutionOperator (saoToL2 w) g,
      fun v ↦ ?_⟩
    have happ :=
      (isCoercive_saoShiftedBilinearForm β w W ω).apply_formSolutionMap (saoToL2 w) g v
    rw [saoShiftedBilinearForm_apply] at happ
    rw [inner_sub_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial,
      IsCoercive.formSolutionOperator_apply]
    change saoBilinearForm β w W ω u v =
      ⟪g, saoToL2 w v⟫_ℝ - saoGardingShift β w W ω * ⟪saoToL2 w u, saoToL2 w v⟫_ℝ
    change saoBilinearForm β w W ω u v +
      saoGardingShift β w W ω * ⟪saoToL2 w u, saoToL2 w v⟫_ℝ = ⟪g, saoToL2 w v⟫_ℝ at happ
    linarith
  · rintro ⟨u, rfl, h, hh⟩
    let g := h + saoGardingShift β w W ω • saoToL2 w u
    have hu :
        u = (isCoercive_saoShiftedBilinearForm β w W ω).formSolutionMap (saoToL2 w) g := by
      refine (isCoercive_saoShiftedBilinearForm β w W ω).eq_formSolutionMap (saoToL2 w)
        fun v ↦ ?_
      rw [saoShiftedBilinearForm_apply, hh v, inner_add_left, inner_smul_left]
      simp
    refine ⟨g, ?_⟩
    change ((isCoercive_saoShiftedBilinearForm β w W ω).formSolutionOperator (saoToL2 w) g :
      SAOHalfLineL2) = saoToL2 w u
    rw [(isCoercive_saoShiftedBilinearForm β w W ω).formSolutionOperator_apply, ← hu]

/-- Unique Friedrichs self-adjoint realization `H_{β, w}(ω) : dom(H_{β, w}(ω)) →ₗ[ℝ] L²`. -/
def saoFriedrichsOp {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    saoFriedrichsDomain β w W ω →ₗ[ℝ] SAOHalfLineL2 where
  toFun f := Classical.choose f.2 - saoGardingShift β w W ω • (f : SAOHalfLineL2)
  map_add' f₁ f₂ := by
    have h1 : saoResolventOp β w W ω (Classical.choose f₁.2) = f₁ := Classical.choose_spec f₁.2
    have h2 : saoResolventOp β w W ω (Classical.choose f₂.2) = f₂ := Classical.choose_spec f₂.2
    have h12 : saoResolventOp β w W ω (Classical.choose (f₁ + f₂).2) =
        (f₁ + f₂ : SAOHalfLineL2) := Classical.choose_spec (f₁ + f₂).2
    have hch : Classical.choose (f₁ + f₂).2 = Classical.choose f₁.2 + Classical.choose f₂.2 :=
      saoResolventOp_injective β w W ω (by rw [h12, map_add, h1, h2])
    rw [hch, Submodule.coe_add, smul_add]; abel
  map_smul' c f := by
    have h1 : saoResolventOp β w W ω (Classical.choose f.2) = f := Classical.choose_spec f.2
    have hc : saoResolventOp β w W ω (Classical.choose (c • f).2) =
        (c • f : SAOHalfLineL2) := Classical.choose_spec (c • f).2
    have hch : Classical.choose (c • f).2 = c • Classical.choose f.2 :=
      saoResolventOp_injective β w W ω (by rw [hc, map_smul, h1])
    rw [hch, Submodule.coe_smul, RingHom.id_apply, smul_sub, smul_comm]

/-- Form-representation identity `E_{β, w, ω}(u, v) = ⟨H_{β, w}(ω) ι_w u, ι_w v⟩`. -/
theorem saoBilinearForm_eq_inner_saoFriedrichsOp {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) {u : SAOFormDomain w}
    (hu : saoToL2 w u ∈ saoFriedrichsDomain β w W ω) (v : SAOFormDomain w) :
    saoBilinearForm β w W ω u v =
      ⟪saoFriedrichsOp β w W ω ⟨saoToL2 w u, hu⟩, saoToL2 w v⟫_ℝ := by
  let g := Classical.choose hu
  have hu_eq :
      (isCoercive_saoShiftedBilinearForm β w W ω).formSolutionMap (saoToL2 w) g = u := by
    apply saoToL2_injective w
    rw [← (isCoercive_saoShiftedBilinearForm β w W ω).formSolutionOperator_apply (saoToL2 w) g]
    exact Classical.choose_spec hu
  have happ :=
    (isCoercive_saoShiftedBilinearForm β w W ω).apply_formSolutionMap (saoToL2 w) g v
  rw [hu_eq, saoShiftedBilinearForm_apply] at happ
  have hop : saoFriedrichsOp β w W ω ⟨saoToL2 w u, hu⟩ =
      g - saoGardingShift β w W ω • saoToL2 w u := rfl
  rw [hop, inner_sub_left, inner_smul_left]; simp only [starRingEnd_apply, star_trivial]; linarith

/-- Every `f ∈ saoFriedrichsDomain β w W ω` lies in the range of `saoToL2 w`. -/
theorem saoFriedrichsDomain_le_range_saoToL2 {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    saoFriedrichsDomain β w W ω ≤
      LinearMap.range (saoToL2 w : SAOFormDomain w →ₗ[ℝ] SAOHalfLineL2) := by
  intro f hf; obtain ⟨u, hu, _⟩ := (mem_saoFriedrichsDomain_iff β w W ω f).1 hf; exact ⟨u, hu⟩

/-- Symmetry of the Friedrichs operator `saoFriedrichsOp` on `saoFriedrichsDomain`. -/
theorem saoFriedrichsOp_symm {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (f₁ f₂ : saoFriedrichsDomain β w W ω) :
    ⟪saoFriedrichsOp β w W ω f₁, (f₂ : SAOHalfLineL2)⟫_ℝ =
      ⟪(f₁ : SAOHalfLineL2), saoFriedrichsOp β w W ω f₂⟫_ℝ := by
  obtain ⟨u₁, hu₁⟩ := saoFriedrichsDomain_le_range_saoToL2 β w W ω f₁.2
  obtain ⟨u₂, hu₂⟩ := saoFriedrichsDomain_le_range_saoToL2 β w W ω f₂.2
  have hf₁ : f₁ = ⟨saoToL2 w u₁, hu₁ ▸ f₁.2⟩ := Subtype.ext hu₁.symm
  have hf₂ : f₂ = ⟨saoToL2 w u₂, hu₂ ▸ f₂.2⟩ := Subtype.ext hu₂.symm
  rw [hf₁, hf₂]; dsimp only
  rw [← saoBilinearForm_eq_inner_saoFriedrichsOp β w W ω (hu₁ ▸ f₁.2) u₂,
    saoBilinearForm_symm, real_inner_comm,
    ← saoBilinearForm_eq_inner_saoFriedrichsOp β w W ω (hu₂ ▸ f₂.2) u₁]

/-- Lower semiboundedness of `saoFriedrichsOp` with lower bound `-saoGardingShift β w W ω`. -/
theorem lowerSemibounded_saoFriedrichsOp {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (f : saoFriedrichsDomain β w W ω) :
    (-saoGardingShift β w W ω) * ‖(f : SAOHalfLineL2)‖ ^ 2 ≤
      ⟪saoFriedrichsOp β w W ω f, (f : SAOHalfLineL2)⟫_ℝ := by
  obtain ⟨u, hu⟩ := saoFriedrichsDomain_le_range_saoToL2 β w W ω f.2
  have hf : f = ⟨saoToL2 w u, hu ▸ f.2⟩ := Subtype.ext hu.symm
  rw [hf]; dsimp only
  rw [← saoBilinearForm_eq_inner_saoFriedrichsOp β w W ω (hu ▸ f.2) u]
  have hg := saoGardingShift_spec β w W ω u
  have hnn : 0 ≤ ‖u‖ ^ 2 / 2 := by positivity
  linarith

/-- The image of `g : SAOHalfLineL2` under the shifted compact resolvent lies in
`saoFriedrichsDomain β w W ω`. -/
theorem mem_saoFriedrichsDomain_formSolutionOperator {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (g : SAOHalfLineL2) :
    (isCoercive_saoShiftedBilinearForm β w W ω).formSolutionOperator (saoToL2 w) g ∈
      saoFriedrichsDomain β w W ω := by
  rw [saoFriedrichsDomain_def]; exact ⟨g, rfl⟩

/-- Right-inverse identity `(H + γI)(S_γ g) = g` for the shifted Friedrichs operator. -/
theorem shifted_saoFriedrichsOp_formSolutionOperator {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (g : SAOHalfLineL2) :
    saoFriedrichsOp β w W ω
        ⟨(isCoercive_saoShiftedBilinearForm β w W ω).formSolutionOperator (saoToL2 w) g,
          mem_saoFriedrichsDomain_formSolutionOperator β w W ω g⟩ +
      saoGardingShift β w W ω •
        (isCoercive_saoShiftedBilinearForm β w W ω).formSolutionOperator (saoToL2 w) g =
      g := by
  let hm := mem_saoFriedrichsDomain_formSolutionOperator β w W ω g
  have hch : Classical.choose hm = g :=
    saoResolventOp_injective β w W ω (Classical.choose_spec hm)
  change (Classical.choose hm - saoGardingShift β w W ω • saoResolventOp β w W ω g) +
    saoGardingShift β w W ω • saoResolventOp β w W ω g = g
  rw [hch]; abel

/-- Left-inverse identity `S_γ((H + γI) f) = f` for the shifted Friedrichs operator. -/
theorem formSolutionOperator_shifted_saoFriedrichsOp {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (f : saoFriedrichsDomain β w W ω) :
    (isCoercive_saoShiftedBilinearForm β w W ω).formSolutionOperator (saoToL2 w)
      (saoFriedrichsOp β w W ω f + saoGardingShift β w W ω • (f : SAOHalfLineL2)) = f := by
  change saoResolventOp β w W ω ((Classical.choose f.2 -
    saoGardingShift β w W ω • (f : SAOHalfLineL2)) +
      saoGardingShift β w W ω • (f : SAOHalfLineL2)) = f
  rw [sub_add_cancel]; exact Classical.choose_spec f.2

/-- Bijectivity of `H_{β, w}(ω) + γ(ω) I : dom(H_{β, w}(ω)) → L²((0, ∞))`, whose inverse is
the compact operator `(isCoercive_saoShiftedBilinearForm β w W ω).formSolutionOperator`. -/
theorem bijective_shifted_saoFriedrichsOp {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Function.Bijective (fun f : saoFriedrichsDomain β w W ω ↦
      saoFriedrichsOp β w W ω f + saoGardingShift β w W ω • (f : SAOHalfLineL2)) := by
  refine ⟨fun f₁ f₂ heq ↦ ?_, fun g ↦
    ⟨⟨_, mem_saoFriedrichsDomain_formSolutionOperator β w W ω g⟩,
      shifted_saoFriedrichsOp_formSolutionOperator β w W ω g⟩⟩
  have h1 := formSolutionOperator_shifted_saoFriedrichsOp β w W ω f₁
  have h2 := formSolutionOperator_shifted_saoFriedrichsOp β w W ω f₂
  dsimp only at heq; rw [heq] at h1; exact Subtype.ext (h1.symm.trans h2)

/-- Every `L²`-embedded eigenfunction `saoToL2 w (saoEigenvec β w W ω k)` lies in
`saoFriedrichsDomain β w W ω`. -/
theorem saoToL2_saoEigenvec_mem_saoFriedrichsDomain {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) :
    saoToL2 w (saoEigenvec β w W ω k) ∈ saoFriedrichsDomain β w W ω := by
  rw [mem_saoFriedrichsDomain_iff]
  exact ⟨saoEigenvec β w W ω k, rfl,
    saoEigenval β w W ω k • saoToL2 w (saoEigenvec β w W ω k), fun v ↦ by
      rw [saoBilinearForm_saoEigenvec, inner_smul_left]; simp⟩

/-- Eigenvalue equation `H_{β, w}(ω) (ι_w e_{k, ω}) = Λ_k(ω) • ι_w e_{k, ω}`. -/
theorem saoFriedrichsOp_saoEigenvec {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) :
    saoFriedrichsOp β w W ω ⟨saoToL2 w (saoEigenvec β w W ω k),
        saoToL2_saoEigenvec_mem_saoFriedrichsDomain β w W ω k⟩ =
      saoEigenval β w W ω k • saoToL2 w (saoEigenvec β w W ω k) := by
  have hin (v : SAOFormDomain w) :
      ⟪saoFriedrichsOp β w W ω ⟨saoToL2 w (saoEigenvec β w W ω k),
          saoToL2_saoEigenvec_mem_saoFriedrichsDomain β w W ω k⟩ -
        saoEigenval β w W ω k • saoToL2 w (saoEigenvec β w W ω k), saoToL2 w v⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left,
      ← saoBilinearForm_eq_inner_saoFriedrichsOp β w W ω _ v, saoBilinearForm_saoEigenvec]
    simp
  have hmem : saoFriedrichsOp β w W ω ⟨saoToL2 w (saoEigenvec β w W ω k),
        saoToL2_saoEigenvec_mem_saoFriedrichsDomain β w W ω k⟩ -
      saoEigenval β w W ω k • saoToL2 w (saoEigenvec β w W ω k) ∈
      (LinearMap.range (saoToL2 w : SAOFormDomain w →ₗ[ℝ] SAOHalfLineL2))ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩; rw [real_inner_comm]; exact hin v
  rw [range_saoToL2_orthogonal_eq_bot w, Submodule.mem_bot] at hmem; exact sub_eq_zero.1 hmem

/-- Density of `saoFriedrichsDomain β w W ω` in `SAOHalfLineL2`. -/
theorem dense_saoFriedrichsDomain {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (saoFriedrichsDomain β w W ω).topologicalClosure = ⊤ := by
  have hle : Submodule.span ℝ (Set.range (saoEigenbasis β w W ω)) ≤
      saoFriedrichsDomain β w W ω := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; rw [← saoToL2_saoEigenvec β w W ω k]
    exact saoToL2_saoEigenvec_mem_saoFriedrichsDomain β w W ω k
  have hcl := Submodule.topologicalClosure_mono hle
  rw [(saoEigenbasis β w W ω).dense_span] at hcl; exact top_le_iff.1 hcl

/-- Compactness of the shifted resolvent `S_γ = (H_{β, w}(ω) + γ(ω) I)⁻¹`. -/
theorem isCompactOperator_saoResolvent {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    IsCompactOperator
      ((isCoercive_saoShiftedBilinearForm β w W ω).formSolutionOperator (saoToL2 w)) :=
  (isCoercive_saoShiftedBilinearForm β w W ω).isCompactOperator_formSolutionOperator
    (isCompactOperator_saoToL2 w)

/-- Uniqueness of the Friedrichs realization among form-compatible operators `T' : D' → L²` with
`D' ≤ range (saoToL2 w)` and `(T' + γI)` surjective onto `SAOHalfLineL2`. -/
theorem eq_saoFriedrichsOp_of_form_compatible {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    {D' : Submodule ℝ SAOHalfLineL2} (T' : D' →ₗ[ℝ] SAOHalfLineL2)
    (hD' : D' ≤ LinearMap.range (saoToL2 w : SAOFormDomain w →ₗ[ℝ] SAOHalfLineL2))
    (hcompat : ∀ (f : D') (u : SAOFormDomain w), saoToL2 w u = f →
      ∀ v : SAOFormDomain w, ⟪T' f, saoToL2 w v⟫_ℝ = saoBilinearForm β w W ω u v)
    {γ : ℝ} (hsurj : Function.Surjective (fun f : D' ↦ T' f + γ • (f : SAOHalfLineL2))) :
    D' = saoFriedrichsDomain β w W ω ∧
      ∀ (f : D') (hf : (f : SAOHalfLineL2) ∈ saoFriedrichsDomain β w W ω),
        T' f = saoFriedrichsOp β w W ω ⟨f, hf⟩ := by
  have hsub : D' ≤ saoFriedrichsDomain β w W ω := fun f hf ↦ by
    obtain ⟨u, hu⟩ := hD' hf
    exact (mem_saoFriedrichsDomain_iff β w W ω f).2
      ⟨u, hu, T' ⟨f, hf⟩, fun v ↦ (hcompat ⟨f, hf⟩ u hu v).symm⟩
  have hagree : ∀ (f : D') (hf : (f : SAOHalfLineL2) ∈ saoFriedrichsDomain β w W ω),
      T' f = saoFriedrichsOp β w W ω ⟨f, hf⟩ := by
    intro f hf; obtain ⟨u, hu⟩ := hD' f.2
    have hdiff : T' f - saoFriedrichsOp β w W ω ⟨f, hf⟩ ∈
        (LinearMap.range (saoToL2 w : SAOFormDomain w →ₗ[ℝ] SAOHalfLineL2))ᗮ := by
      rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
      rw [real_inner_comm, inner_sub_left]
      change ⟪T' f, saoToL2 w v⟫_ℝ - ⟪saoFriedrichsOp β w W ω ⟨f, hf⟩, saoToL2 w v⟫_ℝ = 0
      have hf' : (⟨(f : SAOHalfLineL2), hf⟩ : saoFriedrichsDomain β w W ω) =
          ⟨saoToL2 w u, hu ▸ hf⟩ := Subtype.ext hu.symm
      rw [hcompat f u hu v, hf',
        ← saoBilinearForm_eq_inner_saoFriedrichsOp β w W ω (hu ▸ hf) v, sub_self]
    rw [range_saoToL2_orthogonal_eq_bot w, Submodule.mem_bot] at hdiff; exact sub_eq_zero.1 hdiff
  refine ⟨le_antisymm hsub fun f hf ↦ ?_, hagree⟩
  obtain ⟨f', hf'⟩ := hsurj (saoFriedrichsOp β w W ω ⟨f, hf⟩ + γ • f); dsimp only at hf'
  have hf'_mem : (f' : SAOHalfLineL2) ∈ saoFriedrichsDomain β w W ω := hsub f'.2
  rw [hagree f' hf'_mem] at hf'
  let d : saoFriedrichsDomain β w W ω := ⟨f, hf⟩ - ⟨f', hf'_mem⟩
  have hd_eq : saoFriedrichsOp β w W ω d + γ • (d : SAOHalfLineL2) = 0 := by
    change saoFriedrichsOp β w W ω (⟨f, hf⟩ - ⟨f', hf'_mem⟩) +
      γ • (f - (f' : SAOHalfLineL2)) = 0
    rw [map_sub, smul_sub, sub_add_sub_comm, sub_eq_zero]; exact hf'.symm
  have hd_orth (y : SAOHalfLineL2) : ⟪y, (d : SAOHalfLineL2)⟫_ℝ = 0 := by
    obtain ⟨x, rfl⟩ := hsurj y; dsimp only
    have hx_mem : (x : SAOHalfLineL2) ∈ saoFriedrichsDomain β w W ω := hsub x.2
    rw [hagree x hx_mem, inner_add_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    rw [saoFriedrichsOp_symm β w W ω ⟨x, hx_mem⟩ d]
    change ⟪(x : SAOHalfLineL2), saoFriedrichsOp β w W ω d⟫_ℝ + γ * ⟪(x : SAOHalfLineL2), d⟫_ℝ = 0
    rw [← real_inner_smul_right, ← inner_add_right, hd_eq, inner_zero_right]
  have hd_zero : (d : SAOHalfLineL2) = 0 := by have h0 := hd_orth d; rwa [inner_self_eq_zero] at h0
  have hfeq : f = (f' : SAOHalfLineL2) := sub_eq_zero.1 hd_zero; rw [hfeq]; exact f'.2

/-! ### 4. Courant--Fischer Min-Max, Rayleigh--Ritz, Congruence, and Measurability -/

private lemma saoShiftedBilinearForm_saoEigenvec_saoEigenvec {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (m n : ℕ) :
    saoShiftedBilinearForm β w W ω (saoEigenvec β w W ω m) (saoEigenvec β w W ω n) =
      if m = n then saoEigenval β w W ω m + saoGardingShift β w W ω else 0 := by
  rw [saoShiftedBilinearForm_saoEigenvec, saoToL2_saoEigenvec, saoToL2_saoEigenvec,
    (orthonormal_iff_ite.1 (saoEigenbasis β w W ω).orthonormal) m n]
  split_ifs <;> simp

private lemma saoShiftedBilinearForm_sum_left {Ω ι : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : Finset ι) (a : ι → ℝ) (f : ι → SAOFormDomain w)
    (y : SAOFormDomain w) :
    saoShiftedBilinearForm β w W ω (∑ i ∈ s, a i • f i) y =
      ∑ i ∈ s, a i * saoShiftedBilinearForm β w W ω (f i) y := by
  rw [saoShiftedBilinearForm_symm, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, saoShiftedBilinearForm_symm]

private lemma saoShiftedBilinearForm_sum_right {Ω ι : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (x : SAOFormDomain w) (s : Finset ι) (a : ι → ℝ)
    (f : ι → SAOFormDomain w) :
    saoShiftedBilinearForm β w W ω x (∑ i ∈ s, a i • f i) =
      ∑ i ∈ s, a i * saoShiftedBilinearForm β w W ω x (f i) := by
  rw [map_sum]; simp only [map_smul, smul_eq_mul]

private lemma saoBilinearForm_orth_lower_bound {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) (u : SAOFormDomain w)
    (horth : ∀ i : Fin k, ⟪saoToL2 w u, saoToL2 w (saoEigenvec β w W ω i)⟫_ℝ = 0) :
    saoEigenval β w W ω k * ‖saoToL2 w u‖ ^ 2 ≤ saoBilinearForm β w W ω u u := by
  let b := saoEigenbasis β w W ω
  let e := saoEigenvec β w W ω
  let B := saoShiftedBilinearForm β w W ω
  let μ : ℕ → ℝ := fun n ↦ saoEigenval β w W ω n + saoGardingShift β w W ω
  let c : ℕ → ℝ := fun n ↦ b.repr (saoToL2 w u) n
  have hc_inner (n : ℕ) : c n = ⟪b n, saoToL2 w u⟫_ℝ := b.repr_apply_apply (saoToL2 w u) n
  have hc_zero {n : ℕ} (hn : n < k) : c n = 0 := by
    rw [hc_inner, real_inner_comm, ← saoToL2_saoEigenvec β w W ω n]; exact horth ⟨n, hn⟩
  have hB_ue (n : ℕ) : B u (e n) = μ n * c n := by
    rw [saoShiftedBilinearForm_symm, saoShiftedBilinearForm_saoEigenvec, saoToL2_saoEigenvec,
      hc_inner]
  have hBee (m n : ℕ) : B (e m) (e n) = if m = n then μ m else 0 :=
    saoShiftedBilinearForm_saoEigenvec_saoEigenvec β w W ω m n
  have hbound (N : ℕ) : μ k * ∑ n ∈ Finset.range N, c n ^ 2 ≤ B u u := by
    let S : SAOFormDomain w := ∑ n ∈ Finset.range N, c n • e n
    have hnn : 0 ≤ B (u - S) (u - S) :=
      (isCoercive_saoShiftedBilinearForm β w W ω).apply_self_nonneg _
    have hBuS : B u S = ∑ n ∈ Finset.range N, μ n * c n ^ 2 := by
      dsimp only [B, S]; rw [saoShiftedBilinearForm_sum_right]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change c n * B u (e n) = μ n * c n ^ 2; rw [hB_ue n]; ring
    have hBSS : B S S = ∑ n ∈ Finset.range N, μ n * c n ^ 2 := by
      dsimp only [B, S]; rw [saoShiftedBilinearForm_sum_left]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [saoShiftedBilinearForm_sum_right]
      have hsingle : ∑ n ∈ Finset.range N, c n * B (e m) (e n) = c m * μ m := by
        rw [Finset.sum_eq_single m]
        · simp [hBee]
        · intro n _ hnm; rw [hBee m n, ite_eq_right hnm.symm, mul_zero]
        · intro h; exact (h hm).elim
      change c m * ∑ n ∈ Finset.range N, c n * B (e m) (e n) = μ m * c m ^ 2
      rw [hsingle]; ring
    have h1 : B (u - S) u = B u u - B S u := by rw [map_sub, sub_apply]
    have h2 : B (u - S) S = B u S - B S S := by rw [map_sub, sub_apply]
    have hexp : B (u - S) (u - S) = B u u - ∑ n ∈ Finset.range N, μ n * c n ^ 2 := by
      rw [map_sub, h1, h2, saoShiftedBilinearForm_symm β w W ω S u, hBuS, hBSS]; ring
    have hsum_le :
        ∑ n ∈ Finset.range N, μ k * c n ^ 2 ≤ ∑ n ∈ Finset.range N, μ n * c n ^ 2 := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      by_cases hn : n < k
      · rw [hc_zero hn]; simp
      · exact mul_le_mul_of_nonneg_right
          (by simpa [μ] using monotone_saoEigenval β w W ω (Nat.le_of_not_lt hn)) (sq_nonneg _)
    rw [← Finset.mul_sum] at hsum_le; linarith
  have hhas : HasSum (fun n ↦ c n ^ 2) (‖saoToL2 w u‖ ^ 2) := by
    have h := b.hasSum_inner_mul_inner (saoToL2 w u) (saoToL2 w u)
    rw [real_inner_self_eq_norm_sq] at h
    exact h.congr_fun fun n ↦ by rw [hc_inner, real_inner_comm (saoToL2 w u) (b n), sq]
  have hlim : μ k * ‖saoToL2 w u‖ ^ 2 ≤ B u u :=
    le_of_tendsto (tendsto_const_nhds.mul hhas.tendsto_sum_nat) (Eventually.of_forall hbound)
  rw [saoShiftedBilinearForm_apply, real_inner_self_eq_norm_sq] at hlim
  dsimp only [B, μ] at hlim; linarith

private lemma saoBilinearForm_span_le {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) (a : Fin (k + 1) → ℝ) :
    ‖saoToL2 w (∑ i : Fin (k + 1), a i • saoEigenvec β w W ω i)‖ ^ 2 =
      ∑ i : Fin (k + 1), a i ^ 2 ∧
    saoBilinearForm β w W ω (∑ i : Fin (k + 1), a i • saoEigenvec β w W ω i)
        (∑ i : Fin (k + 1), a i • saoEigenvec β w W ω i) ≤
      saoEigenval β w W ω k *
        ‖saoToL2 w (∑ i : Fin (k + 1), a i • saoEigenvec β w W ω i)‖ ^ 2 := by
  let b := saoEigenbasis β w W ω
  let e := saoEigenvec β w W ω
  let B := saoShiftedBilinearForm β w W ω
  let μ : ℕ → ℝ := fun n ↦ saoEigenval β w W ω n + saoGardingShift β w W ω
  let u : SAOFormDomain w := ∑ i : Fin (k + 1), a i • e i
  have hbe (i : Fin (k + 1)) : saoToL2 w (e i) = b i := saoToL2_saoEigenvec β w W ω i
  have hnorm : ‖saoToL2 w u‖ ^ 2 = ∑ i : Fin (k + 1), a i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [u, map_sum, map_smul, hbe, inner_sum, sum_inner,
      real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [(orthonormal_iff_ite.1 b.orthonormal) i.1 i.1, ite_eq_left rfl]; ring
    · intro j _ hji
      rw [(orthonormal_iff_ite.1 b.orthonormal) j.1 i.1,
        ite_eq_right (Fin.val_ne_of_ne hji), mul_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hBuu : B u u = ∑ i : Fin (k + 1), μ i * a i ^ 2 := by
    dsimp only [u, B]; rw [saoShiftedBilinearForm_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [saoShiftedBilinearForm_sum_right, Finset.sum_eq_single i]
    · rw [saoShiftedBilinearForm_saoEigenvec_saoEigenvec]; simp [μ]; ring
    · intro j _ hji
      rw [saoShiftedBilinearForm_saoEigenvec_saoEigenvec,
        ite_eq_right (Fin.val_ne_of_ne hji.symm), mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hB_le : B u u ≤ μ k * ‖saoToL2 w u‖ ^ 2 := by
    rw [hBuu, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (by simpa [μ] using monotone_saoEigenval β w W ω (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)
  refine ⟨hnorm, ?_⟩
  rw [saoShiftedBilinearForm_apply, real_inner_self_eq_norm_sq] at hB_le
  dsimp only [B, μ] at hB_le; linarith

private lemma rayleigh_bddAbove_on_submodule {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (M : Submodule ℝ (SAOFormDomain w)) [FiniteDimensional ℝ M] :
    BddAbove {r : ℝ | ∃ v ∈ M, v ≠ 0 ∧
      saoBilinearForm β w W ω v v / ‖saoToL2 w v‖ ^ 2 = r} := by
  let f : M →ₗ[ℝ] SAOHalfLineL2 := (saoToL2 w : SAOFormDomain w →ₗ[ℝ] SAOHalfLineL2).comp M.subtype
  let e : M ≃ₗ[ℝ] LinearMap.range f :=
    LinearEquiv.ofInjective f ((saoToL2_injective w).comp Subtype.coe_injective)
  have : FiniteDimensional ℝ (LinearMap.range f) := Module.Finite.equiv e
  let invCLM : LinearMap.range f →L[ℝ] M := e.symm.toLinearMap.toContinuousLinearMap
  refine ⟨‖saoBilinearForm β w W ω‖ * ‖invCLM‖ ^ 2, ?_⟩
  rintro _ ⟨v, hvM, hv0, rfl⟩
  let vm : M := ⟨v, hvM⟩
  have hnorm_v : ‖v‖ ≤ ‖invCLM‖ * ‖saoToL2 w v‖ := by
    have hv_eq : vm = invCLM (e vm) := (e.symm_apply_apply vm).symm
    change ‖vm‖ ≤ ‖invCLM‖ * ‖e vm‖
    conv_lhs => rw [hv_eq]
    exact invCLM.le_opNorm (e vm)
  have hL2_pos : 0 < ‖saoToL2 w v‖ ^ 2 := pow_pos (norm_pos_iff.2
    fun h ↦ hv0 (saoToL2_injective w (h.trans (map_zero _).symm))) 2
  rw [div_le_iff₀ hL2_pos]
  calc saoBilinearForm β w W ω v v
      ≤ |saoBilinearForm β w W ω v v| := le_abs_self _
    _ ≤ ‖saoBilinearForm β w W ω‖ * ‖v‖ * ‖v‖ := (saoBilinearForm β w W ω).le_opNorm₂ v v
    _ ≤ ‖saoBilinearForm β w W ω‖ * (‖invCLM‖ * ‖saoToL2 w v‖) * (‖invCLM‖ * ‖saoToL2 w v‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnorm_v (norm_nonneg _)) hnorm_v (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ = ‖saoBilinearForm β w W ω‖ * ‖invCLM‖ ^ 2 * ‖saoToL2 w v‖ ^ 2 := by ring

/-- **Sequential Rayleigh--Ritz attainment** for `saoEigenval β w W ω k`: `Λ_k(ω)` is the minimum
of the Rayleigh quotient over nonzero `u ∈ SAOFormDomain w` orthogonal in `L²` to the first `k`
eigenfunctions `e_{0, ω}, ..., e_{k - 1, ω}`. -/
theorem isLeast_saoEigenval_seq_rayleigh {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) :
    IsLeast
      {r : ℝ | ∃ u : SAOFormDomain w, u ≠ 0 ∧
        (∀ i : Fin k, ⟪saoToL2 w u, saoToL2 w (saoEigenvec β w W ω i)⟫_ℝ = 0) ∧
        saoBilinearForm β w W ω u u / ‖saoToL2 w u‖ ^ 2 = r}
      (saoEigenval β w W ω k) := by
  refine ⟨⟨saoEigenvec β w W ω k, saoEigenvec_ne_zero β w W ω k, fun i ↦ ?_, ?_⟩, ?_⟩
  · rw [saoToL2_saoEigenvec, saoToL2_saoEigenvec,
      (orthonormal_iff_ite.1 (saoEigenbasis β w W ω).orthonormal) k i.1,
      ite_eq_right (Nat.ne_of_gt i.isLt)]
  · rw [saoBilinearForm_saoEigenvec, real_inner_self_eq_norm_sq, saoToL2_saoEigenvec,
      (saoEigenbasis β w W ω).orthonormal.1 k, one_pow, mul_one, div_one]
  · rintro _ ⟨u, hu0, horth, rfl⟩
    have hL2_pos : 0 < ‖saoToL2 w u‖ ^ 2 := pow_pos (norm_pos_iff.2
      fun h ↦ hu0 (saoToL2_injective w (h.trans (map_zero _).symm))) 2
    rw [le_div_iff₀ hL2_pos]; exact saoBilinearForm_orth_lower_bound β w W ω k u horth

/-- **Sequential Rayleigh--Ritz characterization** of `saoEigenval β w W ω k`. -/
theorem saoEigenval_eq_seq_rayleigh {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) :
    saoEigenval β w W ω k =
      sInf {r : ℝ | ∃ u : SAOFormDomain w, u ≠ 0 ∧
        (∀ i : Fin k, ⟪saoToL2 w u, saoToL2 w (saoEigenvec β w W ω i)⟫_ℝ = 0) ∧
        saoBilinearForm β w W ω u u / ‖saoToL2 w u‖ ^ 2 = r} :=
  (isLeast_saoEigenval_seq_rayleigh β w W ω k).csInf_eq.symm

/-- **Ground-state Rayleigh principle** for `saoEigenval β w W ω 0`. -/
theorem saoEigenval_eq_rayleigh_ground {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    saoEigenval β w W ω 0 =
      sInf {r : ℝ | ∃ u : SAOFormDomain w, u ≠ 0 ∧
        saoBilinearForm β w W ω u u / ‖saoToL2 w u‖ ^ 2 = r} := by
  rw [saoEigenval_eq_seq_rayleigh β w W ω 0]; congr 1; ext r
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨u, hu, _, hr⟩ ↦ ⟨u, hu, hr⟩, fun ⟨u, hu, hr⟩ ↦ ⟨u, hu, fun i ↦ Fin.elim0 i, hr⟩⟩

private lemma exists_orth_mem_of_finrank {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) (M : Submodule ℝ (SAOFormDomain w))
    (hM : Module.finrank ℝ M = k + 1) :
    ∃ u ∈ M, u ≠ 0 ∧ ∀ i : Fin k, ⟪saoToL2 w u, saoToL2 w (saoEigenvec β w W ω i)⟫_ℝ = 0 := by
  have : FiniteDimensional ℝ M := Module.finite_of_finrank_pos (by omega)
  let L : M →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun u i ↦ ⟪saoToL2 w (u : SAOFormDomain w),
        saoToL2 w (saoEigenvec β w W ω i)⟫_ℝ
      map_add' := fun u v ↦ by ext i; simp [map_add, inner_add_left]
      map_smul' := fun c u ↦ by ext i; simp [map_smul, real_inner_smul_left] }
  have hlt : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ M := by
    rw [Module.finrank_fin_fun, hM]; exact Nat.lt_succ_self k
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt hlt)
  refine ⟨u.1, u.2, fun h0 ↦ hu_ne (Subtype.ext h0), fun i ↦ ?_⟩
  change (L u) i = 0; rw [LinearMap.mem_ker.1 hu_mem, Pi.zero_apply]

/-- **Courant--Fischer min-max attainment** for `saoEigenval β w W ω k`: `Λ_k(ω)` is the
minimum over `(k + 1)`-dimensional subspaces `M ≤ SAOFormDomain w` of the supremum of the Rayleigh
quotient on `M \ {0}`. -/
theorem isLeast_saoEigenval_courantFischer {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) :
    IsLeast
      {s : ℝ | ∃ M : Submodule ℝ (SAOFormDomain w), Module.finrank ℝ M = k + 1 ∧
        s = sSup {r : ℝ | ∃ v ∈ M, v ≠ 0 ∧
          saoBilinearForm β w W ω v v / ‖saoToL2 w v‖ ^ 2 = r}}
      (saoEigenval β w W ω k) := by
  let e := saoEigenvec β w W ω
  let M₀ : Submodule ℝ (SAOFormDomain w) := Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦ e i)
  have hliL2 : LinearIndependent ℝ (fun i : Fin (k + 1) ↦ saoToL2 w (e i)) := by
    refine Orthonormal.linearIndependent (orthonormal_iff_ite.2 fun i j ↦ ?_)
    rw [saoToL2_saoEigenvec, saoToL2_saoEigenvec,
      (orthonormal_iff_ite.1 (saoEigenbasis β w W ω).orthonormal) i.1 j.1]
    simp [Fin.ext_iff]
  have hli : LinearIndependent ℝ (fun i : Fin (k + 1) ↦ e i) :=
    LinearIndependent.of_comp (saoToL2 w : SAOFormDomain w →ₗ[ℝ] SAOHalfLineL2) hliL2
  have hfinM₀ : Module.finrank ℝ M₀ = k + 1 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hsupM₀ : sSup {r : ℝ | ∃ v ∈ M₀, v ≠ 0 ∧
      saoBilinearForm β w W ω v v / ‖saoToL2 w v‖ ^ 2 = r} = saoEigenval β w W ω k := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, ⟨e k, Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩,
        saoEigenvec_ne_zero β w W ω k, rfl⟩⟩ ?_
      rintro _ ⟨v, hvM₀, hv0, rfl⟩
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hvM₀
      have hL2_pos : 0 < ‖saoToL2 w (∑ i : Fin (k + 1), a i • e i)‖ ^ 2 := pow_pos
        (norm_pos_iff.2 fun h ↦ hv0 (saoToL2_injective w (h.trans (map_zero _).symm))) 2
      rw [div_le_iff₀ hL2_pos]; exact (saoBilinearForm_span_le β w W ω k a).2
    · have : FiniteDimensional ℝ M₀ := Module.finite_of_finrank_pos (by omega)
      refine le_trans ?_ (le_csSup (rayleigh_bddAbove_on_submodule β w W ω M₀)
        ⟨e k, Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩,
          saoEigenvec_ne_zero β w W ω k, rfl⟩)
      rw [saoBilinearForm_saoEigenvec, real_inner_self_eq_norm_sq, saoToL2_saoEigenvec,
        (saoEigenbasis β w W ω).orthonormal.1 k, one_pow, mul_one, div_one]
  refine ⟨⟨M₀, hfinM₀, hsupM₀.symm⟩, ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  have : FiniteDimensional ℝ M := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u, huM, hu0, horth⟩ := exists_orth_mem_of_finrank β w W ω k M hM
  exact ((isLeast_saoEigenval_seq_rayleigh β w W ω k).2 ⟨u, hu0, horth, rfl⟩).trans
    (le_csSup (rayleigh_bddAbove_on_submodule β w W ω M) ⟨u, huM, hu0, rfl⟩)

/-- **Courant--Fischer min-max characterization** of `saoEigenval β w W ω k`. -/
theorem saoEigenval_eq_courantFischer {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ) :
    saoEigenval β w W ω k =
      sInf {s : ℝ | ∃ M : Submodule ℝ (SAOFormDomain w), Module.finrank ℝ M = k + 1 ∧
        s = sSup {r : ℝ | ∃ v ∈ M, v ≠ 0 ∧
          saoBilinearForm β w W ω v v / ‖saoToL2 w v‖ ^ 2 = r}} :=
  (isLeast_saoEigenval_courantFischer β w W ω k).csInf_eq.symm

private lemma sao_rat_poly_bound {μ ε bnorm cu A t : ℝ} (hμ : 0 < μ + ε) (hb : 0 ≤ bnorm)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) (hA : A = 2 * bnorm * cu + bnorm + 2 * (μ + ε))
    (hAt : A * t ≤ ε) :
    μ + 2 * bnorm * cu * t + bnorm * t ^ 2 ≤ (μ + ε) * (1 - t) ^ 2 := by
  have ht_sq : t ^ 2 ≤ t := by nlinarith
  have hb_sq : bnorm * t ^ 2 ≤ bnorm * t := mul_le_mul_of_nonneg_left ht_sq hb
  have hpos : 0 ≤ (μ + ε) * t ^ 2 := mul_nonneg hμ.le (sq_nonneg t)
  calc μ + 2 * bnorm * cu * t + bnorm * t ^ 2
      ≤ μ + 2 * bnorm * cu * t + bnorm * t := by linarith
    _ = μ + (A - 2 * (μ + ε)) * t := by rw [hA]; ring
    _ = μ + A * t - 2 * (μ + ε) * t := by ring
    _ ≤ μ + ε - 2 * (μ + ε) * t := by linarith
    _ ≤ (μ + ε) - 2 * (μ + ε) * t + (μ + ε) * t ^ 2 := by linarith
    _ = (μ + ε) * (1 - t) ^ 2 := by ring

/-- **Countable dense rational Courant--Fischer characterization** of `saoEigenval β w W ω k`:
over any countable dense sequence `ψ : ℕ → SAOFormDomain w`, `(saoEigenval β w W ω k : EReal)`
equals the countable infimum-supremum over `(k + 1)`-tuples of `L²`-independent basis indices and
nonzero rational coefficient tuples. -/
theorem saoEigenval_eq_iInf_iSup_rat {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (k : ℕ)
    {ψ : ℕ → SAOFormDomain w} (hψ : DenseRange ψ) :
    (saoEigenval β w W ω k : EReal) =
      ⨅ m : {m : Fin (k + 1) → ℕ // LinearIndependent ℝ (fun i ↦ saoToL2 w (ψ (m i)))},
        ⨆ q : {q : Fin (k + 1) → ℚ // q ≠ 0},
          ((saoBilinearForm β w W ω (∑ i, (q.1 i : ℝ) • ψ (m.1 i))
              (∑ i, (q.1 i : ℝ) • ψ (m.1 i)) /
            ‖saoToL2 w (∑ i, (q.1 i : ℝ) • ψ (m.1 i))‖ ^ 2 : ℝ) : EReal) := by
  let R (m : {m : Fin (k + 1) → ℕ // LinearIndependent ℝ (fun i ↦ saoToL2 w (ψ (m i)))})
      (q : {q : Fin (k + 1) → ℚ // q ≠ 0}) : ℝ :=
    saoBilinearForm β w W ω (∑ i, (q.1 i : ℝ) • ψ (m.1 i))
        (∑ i, (q.1 i : ℝ) • ψ (m.1 i)) /
      ‖saoToL2 w (∑ i, (q.1 i : ℝ) • ψ (m.1 i))‖ ^ 2
  have hlower : (saoEigenval β w W ω k : EReal) ≤
      ⨅ m : {m : Fin (k + 1) → ℕ // LinearIndependent ℝ (fun i ↦ saoToL2 w (ψ (m i)))},
        ⨆ q : {q : Fin (k + 1) → ℚ // q ≠ 0}, (R m q : EReal) := by
    refine le_iInf fun m ↦ ?_
    let M : Submodule ℝ (SAOFormDomain w) :=
      Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦ ψ (m.1 i))
    have hli : LinearIndependent ℝ (fun i : Fin (k + 1) ↦ ψ (m.1 i)) :=
      LinearIndependent.of_comp (saoToL2 w : SAOFormDomain w →ₗ[ℝ] SAOHalfLineL2) m.2
    have hfinM : Module.finrank ℝ M = k + 1 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
    obtain ⟨u, huM, hu0, horth⟩ := exists_orth_mem_of_finrank β w W ω k M hfinM
    obtain ⟨a, ha_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 huM
    have ha_ne : a ≠ 0 := by
      rintro rfl; simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at ha_eq
      exact hu0 ha_eq.symm
    have hlam_le : saoEigenval β w W ω k ≤
        saoBilinearForm β w W ω (∑ i, a i • ψ (m.1 i)) (∑ i, a i • ψ (m.1 i)) /
          ‖saoToL2 w (∑ i, a i • ψ (m.1 i))‖ ^ 2 := by
      rw [ha_eq]; exact (isLeast_saoEigenval_seq_rayleigh β w W ω k).2 ⟨u, hu0, horth, rfl⟩
    have hq_ex : ∀ (i : Fin (k + 1)) (n : ℕ), ∃ q : ℚ, dist (a i) (q : ℝ) < 1 / ((n : ℝ) + 1) :=
      fun i n ↦ (Rat.denseRange_cast (𝕜 := ℝ)).exists_dist_lt (a i) (by positivity)
    choose q hq_dist using hq_ex
    have hq (i : Fin (k + 1)) : Tendsto (fun n ↦ (q i n : ℝ)) atTop (𝓝 (a i)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_comm]
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      exact ((hq_dist i n).trans_le h1).trans hN
    let vecL : (Fin (k + 1) → ℝ) →ₗ[ℝ] SAOFormDomain w :=
      { toFun := fun c ↦ ∑ i, c i • ψ (m.1 i)
        map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by simp [Finset.smul_sum, smul_smul] }
    have hvec_cont : Continuous vecL := vecL.continuous_of_finiteDimensional
    have hL2_ne : saoToL2 w (vecL a) ≠ 0 := by
      change saoToL2 w (∑ i, a i • ψ (m.1 i)) ≠ 0; rw [ha_eq]
      exact fun h ↦ hu0 (saoToL2_injective w (h.trans (map_zero _).symm))
    have hray_tend : Tendsto
        (fun n ↦ (saoBilinearForm β w W ω (vecL fun i ↦ (q i n : ℝ)) (vecL fun i ↦ (q i n : ℝ)) /
          ‖saoToL2 w (vecL fun i ↦ (q i n : ℝ))‖ ^ 2 : EReal))
        atTop (𝓝 ((saoBilinearForm β w W ω (vecL a) (vecL a) /
          ‖saoToL2 w (vecL a)‖ ^ 2 : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.continuousAt.tendsto).comp
        ((((saoBilinearForm β w W ω).continuous₂.comp (hvec_cont.prodMk hvec_cont)).continuousAt.div
          (((saoToL2 w).continuous.comp hvec_cont).norm.pow 2).continuousAt
          (pow_ne_zero 2 (norm_ne_zero_iff.2 hL2_ne))).tendsto.comp (tendsto_pi_nhds.mpr hq))
    have hq_ev : ∀ᶠ n in atTop, (fun i ↦ q i n) ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, a i₀ ≠ 0 := Function.ne_iff.1 ha_ne
      filter_upwards [(hq i₀).eventually_ne hi₀] with n hn h0
      exact hn (by rw [congrFun h0 i₀, Pi.zero_apply, Rat.cast_zero])
    exact le_trans (EReal.coe_le_coe_iff.2 hlam_le) (le_of_tendsto hray_tend (hq_ev.mono fun n hn ↦
      le_iSup (fun q' : {q : Fin (k + 1) → ℚ // q ≠ 0} ↦ (R m q' : EReal)) ⟨fun i ↦ q i n, hn⟩))
  refine le_antisymm hlower ?_
  suffices hforall : ∀ ε : ℝ, 0 < ε →
      ⨅ m : {m : Fin (k + 1) → ℕ // LinearIndependent ℝ (fun i ↦ saoToL2 w (ψ (m i)))},
        ⨆ q : {q : Fin (k + 1) → ℚ // q ≠ 0}, (R m q : EReal) ≤
      ((saoEigenval β w W ω k + ε : ℝ) : EReal) by
    set z := ⨅ m : {m : Fin (k + 1) → ℕ // LinearIndependent ℝ (fun i ↦ saoToL2 w (ψ (m i)))},
      ⨆ q : {q : Fin (k + 1) → ℚ // q ≠ 0}, (R m q : EReal)
    cases hz : z using EReal.rec with
    | bot => exact bot_le
    | top =>
      have h1 := hforall 1 one_pos; rw [hz, top_le_iff] at h1; exact absurd h1 (EReal.coe_ne_top _)
    | coe x =>
      rw [EReal.coe_le_coe_iff]; by_contra hlt; push Not at hlt
      have h2 := hforall ((x - saoEigenval β w W ω k) / 2) (by linarith)
      rw [hz, EReal.coe_le_coe_iff] at h2; linarith
  intro ε hε
  let γ := saoGardingShift β w W ω
  let B := saoShiftedBilinearForm β w W ω
  let μ := saoEigenval β w W ω k + γ
  have hμ_pos : 0 < μ := by
    have hlt := neg_saoGardingShift_lt_saoEigenval β w W ω k; dsimp only [μ, γ]; linarith
  let e := saoEigenvec β w W ω
  let K₁ : ℝ := Real.sqrt ((k : ℝ) + 1)
  have hK₁_ge : 1 ≤ K₁ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le one_pos hK₁_ge
  let C_u : ℝ := (∑ i : Fin (k + 1), ‖e i‖) * K₁
  have hC_u_nn : 0 ≤ C_u := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hK₁_pos.le
  let A : ℝ := 2 * ‖B‖ * C_u + ‖B‖ + 2 * (μ + ε)
  have hA_pos : 0 < A := by
    dsimp only [A]; have h1 : 0 < μ + ε := add_pos hμ_pos hε; positivity
  let t : ℝ := min (1 / 2) (ε / A)
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hA_pos)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le : A * t ≤ ε := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) (ε / A)) hA_pos.le
    rwa [mul_div_cancel₀ _ hA_pos.ne'] at h
  let δ : ℝ := t / K₁
  have hδ_pos : 0 < δ := div_pos ht_pos hK₁_pos
  have hm_ex : ∀ i : Fin (k + 1), ∃ m, ‖ψ m - e i‖ < δ := fun i ↦ by
    obtain ⟨m, hm⟩ := hψ.exists_dist_lt (e i) hδ_pos
    exact ⟨m, by simpa only [dist_eq_norm, norm_sub_rev] using hm⟩
  choose m hm using hm_ex
  have hbound_real (a : Fin (k + 1) → ℝ) :
      let u := ∑ i : Fin (k + 1), a i • e i
      let S := ∑ i : Fin (k + 1), a i • ψ (m i)
      (1 - t) * ‖saoToL2 w u‖ ≤ ‖saoToL2 w S‖ ∧ B S S ≤ (μ + ε) * ‖saoToL2 w S‖ ^ 2 := by
    intro u S
    let R_a : SAOFormDomain w := S - u
    have hL2_u_sq : ‖saoToL2 w u‖ ^ 2 = ∑ i : Fin (k + 1), a i ^ 2 :=
      (saoBilinearForm_span_le β w W ω k a).1
    have hsum_abs : ∑ i : Fin (k + 1), |a i| ≤ K₁ * ‖saoToL2 w u‖ := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (k + 1) ↦ (1 : ℝ))
        (fun i ↦ |a i|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at hcs
      rw [← hL2_u_sq] at hcs
      have hsq : (∑ i : Fin (k + 1), |a i|) ^ 2 ≤ (K₁ * ‖saoToL2 w u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        simpa only [Nat.cast_add, Nat.cast_one] using hcs
      exact le_of_sq_le_sq hsq (mul_nonneg hK₁_pos.le (norm_nonneg _))
    have hR_norm : ‖R_a‖ ≤ t * ‖saoToL2 w u‖ := by
      have hR_eq : R_a = ∑ i : Fin (k + 1), a i • (ψ (m i) - e i) := by
        simp only [R_a, S, u, ← Finset.sum_sub_distrib, smul_sub]
      calc ‖R_a‖ ≤ ∑ i : Fin (k + 1), ‖a i • (ψ (m i) - e i)‖ := by
            rw [hR_eq]; exact norm_sum_le _ _
        _ = ∑ i : Fin (k + 1), |a i| * ‖ψ (m i) - e i‖ := by simp [norm_smul]
        _ ≤ ∑ i : Fin (k + 1), |a i| * δ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hm i).le (abs_nonneg _)
        _ = (∑ i : Fin (k + 1), |a i|) * δ := by rw [← Finset.sum_mul]
        _ ≤ (K₁ * ‖saoToL2 w u‖) * δ := mul_le_mul_of_nonneg_right hsum_abs hδ_pos.le
        _ = t * ‖saoToL2 w u‖ := by
            dsimp only [δ]; rw [mul_comm K₁, mul_assoc, mul_div_cancel₀ _ hK₁_pos.ne', mul_comm]
    have hL2_S : (1 - t) * ‖saoToL2 w u‖ ≤ ‖saoToL2 w S‖ := by
      have htri : ‖saoToL2 w u‖ ≤ ‖saoToL2 w S‖ + ‖saoToL2 w R_a‖ := by
        have hsub : saoToL2 w u = saoToL2 w S - saoToL2 w R_a := by
          simp only [R_a, map_sub, sub_sub_cancel]
        rw [hsub]; exact norm_sub_le _ _
      linarith [(norm_saoToL2_le w R_a).trans hR_norm]
    have hu_norm : ‖u‖ ≤ C_u * ‖saoToL2 w u‖ := by
      calc ‖u‖ ≤ ∑ i : Fin (k + 1), ‖a i • e i‖ := norm_sum_le _ _
        _ = ∑ i : Fin (k + 1), |a i| * ‖e i‖ := by simp [norm_smul]
        _ ≤ ∑ i : Fin (k + 1), |a i| * (∑ j : Fin (k + 1), ‖e j‖) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun (j : Fin (k + 1)) _ ↦ norm_nonneg (e j))
                (Finset.mem_univ i)) (abs_nonneg _)
        _ = (∑ i : Fin (k + 1), |a i|) * (∑ j : Fin (k + 1), ‖e j‖) := by rw [← Finset.sum_mul]
        _ ≤ (K₁ * ‖saoToL2 w u‖) * (∑ j : Fin (k + 1), ‖e j‖) :=
            mul_le_mul_of_nonneg_right hsum_abs (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        _ = C_u * ‖saoToL2 w u‖ := by dsimp only [C_u]; ring
    have hBu_le : B u u ≤ μ * ‖saoToL2 w u‖ ^ 2 := by
      have h1 := (saoBilinearForm_span_le β w W ω k a).2
      dsimp only [B, μ, γ]; rw [saoShiftedBilinearForm_apply, real_inner_self_eq_norm_sq]
      change saoBilinearForm β w W ω u u + _ ≤ _
      dsimp only [u]; linarith
    have hBuR : |B u R_a| ≤ (‖B‖ * C_u * t) * ‖saoToL2 w u‖ ^ 2 := by
      calc |B u R_a| ≤ ‖B‖ * ‖u‖ * ‖R_a‖ := B.le_opNorm₂ u R_a
        _ ≤ ‖B‖ * (C_u * ‖saoToL2 w u‖) * (t * ‖saoToL2 w u‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)) hR_norm
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg hC_u_nn (norm_nonneg _)))
        _ = (‖B‖ * C_u * t) * ‖saoToL2 w u‖ ^ 2 := by ring
    have hBRR : |B R_a R_a| ≤ (‖B‖ * t ^ 2) * ‖saoToL2 w u‖ ^ 2 := by
      calc |B R_a R_a| ≤ ‖B‖ * ‖R_a‖ * ‖R_a‖ := B.le_opNorm₂ R_a R_a
        _ ≤ ‖B‖ * (t * ‖saoToL2 w u‖) * (t * ‖saoToL2 w u‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hR_norm (norm_nonneg _)) hR_norm
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg ht_pos.le (norm_nonneg _)))
        _ = (‖B‖ * t ^ 2) * ‖saoToL2 w u‖ ^ 2 := by ring
    have hBS_exp : B S S = B u u + 2 * B u R_a + B R_a R_a := by
      have hS_eq : S = u + R_a := by simp [R_a]
      simp only [hS_eq, map_add, add_apply]
      rw [saoShiftedBilinearForm_symm β w W ω R_a u]; ring
    have hBS_ub : B S S ≤ (μ + 2 * ‖B‖ * C_u * t + ‖B‖ * t ^ 2) * ‖saoToL2 w u‖ ^ 2 := by
      have h1 := (abs_le.1 hBuR).2; have h2 := (abs_le.1 hBRR).2; rw [hBS_exp]
      linarith [show μ * ‖saoToL2 w u‖ ^ 2 + 2 * ((‖B‖ * C_u * t) * ‖saoToL2 w u‖ ^ 2) +
        (‖B‖ * t ^ 2) * ‖saoToL2 w u‖ ^ 2 =
        (μ + 2 * ‖B‖ * C_u * t + ‖B‖ * t ^ 2) * ‖saoToL2 w u‖ ^ 2 by ring]
    have hpoly : μ + 2 * ‖B‖ * C_u * t + ‖B‖ * t ^ 2 ≤ (μ + ε) * (1 - t) ^ 2 :=
      sao_rat_poly_bound (add_pos hμ_pos hε) (norm_nonneg _) ht_pos ht_half rfl ht_le
    have hL2_S_sq : (1 - t) ^ 2 * ‖saoToL2 w u‖ ^ 2 ≤ ‖saoToL2 w S‖ ^ 2 := by
      have hsq : ((1 - t) * ‖saoToL2 w u‖) ^ 2 ≤ ‖saoToL2 w S‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) hL2_S 2
      rwa [mul_pow] at hsq
    refine ⟨hL2_S, ?_⟩
    calc B S S ≤ (μ + 2 * ‖B‖ * C_u * t + ‖B‖ * t ^ 2) * ‖saoToL2 w u‖ ^ 2 := hBS_ub
      _ ≤ ((μ + ε) * (1 - t) ^ 2) * ‖saoToL2 w u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
      _ = (μ + ε) * ((1 - t) ^ 2 * ‖saoToL2 w u‖ ^ 2) := by ring
      _ ≤ (μ + ε) * ‖saoToL2 w S‖ ^ 2 := mul_le_mul_of_nonneg_left hL2_S_sq (by linarith)
  have hli_m : LinearIndependent ℝ (fun i : Fin (k + 1) ↦ saoToL2 w (ψ (m i))) := by
    rw [Fintype.linearIndependent_iff]; intro a ha i
    have ha' : saoToL2 w (∑ j : Fin (k + 1), a j • ψ (m j)) = 0 := by
      simpa only [map_sum, map_smul] using ha
    have hS_le := (hbound_real a).1; rw [ha', norm_zero] at hS_le
    have hzero : ‖saoToL2 w (∑ j : Fin (k + 1), a j • e j)‖ = 0 := by
      by_contra hne
      exact absurd hS_le (not_le_of_gt (mul_pos (by linarith)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))))
    have hu_sq : ‖saoToL2 w (∑ j : Fin (k + 1), a j • e j)‖ ^ 2 = 0 := by rw [hzero]; norm_num
    rw [(saoBilinearForm_span_le β w W ω k a).1] at hu_sq
    exact sq_eq_zero_iff.1 (le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i)).trans hu_sq.le)
      (sq_nonneg (a i)))
  refine iInf_le_of_le ⟨m, hli_m⟩ (iSup_le fun q ↦ EReal.coe_le_coe_iff.2 ?_)
  let a : Fin (k + 1) → ℝ := fun i ↦ (q.1 i : ℝ)
  have ha_ne : a ≠ 0 := fun h0 ↦ q.2 (funext fun i ↦
    (Rat.cast_eq_zero (α := ℝ)).1 (by simpa [a] using congrFun h0 i))
  let S := ∑ i : Fin (k + 1), a i • ψ (m i)
  have hL2_S_ne : saoToL2 w S ≠ 0 := fun h0 ↦ ha_ne (funext
    ((Fintype.linearIndependent_iff.1 hli_m) a (by simpa only [S, map_sum, map_smul] using h0)))
  have hL2_S_pos : 0 < ‖saoToL2 w S‖ ^ 2 := pow_pos (norm_pos_iff.2 hL2_S_ne) 2
  have hB_ub := (hbound_real a).2
  change B S S ≤ (μ + ε) * ‖saoToL2 w S‖ ^ 2 at hB_ub
  rw [saoShiftedBilinearForm_apply, real_inner_self_eq_norm_sq] at hB_ub
  have h_raw : saoBilinearForm β w W ω S S ≤ (saoEigenval β w W ω k + ε) * ‖saoToL2 w S‖ ^ 2 := by
    dsimp only [μ, γ] at hB_ub; linarith
  exact (div_le_iff₀ hL2_S_pos).2 h_raw

private lemma saoEigenval_congr_bilinear {Ω₁ Ω₂ : Type*} (β₁ β₂ : ℝ) (w : WithTop ℝ)
    {W₁ : ℝ≥0 → Ω₁ → ℝ} {W₂ : ℝ≥0 → Ω₂ → ℝ} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (heq : ∀ u v : SAOFormDomain w,
      saoBilinearForm β₁ w W₁ ω₁ u v = saoBilinearForm β₂ w W₂ ω₂ u v) (k : ℕ) :
    saoEigenval β₁ w W₁ ω₁ k = saoEigenval β₂ w W₂ ω₂ k := by
  rw [saoEigenval_eq_courantFischer, saoEigenval_eq_courantFischer]; simp_rw [heq]

/-- Continuity congruence for variational eigenvalues: if two processes have continuous sample paths
vanishing at `0` that agree pointwise at `ω`, their `k`-th eigenvalues coincide. -/
theorem saoEigenval_congr_cont {Ω : Type*} (β : ℝ) (w : WithTop ℝ) {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (h1c : Continuous (W₁ · ω)) (h10 : W₁ 0 ω = 0)
    (h2c : Continuous (W₂ · ω)) (h20 : W₂ 0 ω = 0)
    (heq : ∀ s : ℝ≥0, W₁ s ω = W₂ s ω) (k : ℕ) :
    saoEigenval β w W₁ ω k = saoEigenval β w W₂ ω k :=
  saoEigenval_congr_bilinear β β w
    (fun u v ↦ by rw [saoBilinearForm_congr_cont β w h1c h10 h2c h20 heq]) k

/-- Every variational eigenvalue of the identically zero process is deterministic (independent of
`ω : Ω`). -/
theorem saoEigenval_zero_process {Ω : Type*} (β : ℝ) (w : WithTop ℝ) (ω₁ ω₂ : Ω) (k : ℕ) :
    saoEigenval β w (0 : ℝ≥0 → Ω → ℝ) ω₁ k = saoEigenval β w (0 : ℝ≥0 → Ω → ℝ) ω₂ k :=
  saoEigenval_congr_bilinear β β w
    (fun u v ↦ by rw [saoBilinearForm_zero_process, saoBilinearForm_zero_process]) k

/-- Every variational eigenvalue of a deterministic continuous process vanishing at `0` is constant
across `Ω`. -/
theorem saoEigenval_const_process {Ω : Type*} (β : ℝ) (w : WithTop ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    (hindep : ∀ (s : ℝ≥0) (ω₁ ω₂ : Ω), W s ω₁ = W s ω₂) (ω₁ ω₂ : Ω) (k : ℕ) :
    saoEigenval β w W ω₁ k = saoEigenval β w W ω₂ k := by
  refine saoEigenval_congr_bilinear β β w (fun u v ↦ ?_) k
  have hrefl (s : ℝ≥0) : reflectedContMod W s ω₁ = reflectedContMod W s ω₂ := by
    rw [reflectedContMod_eq_of_continuous (hcont ω₁) (h0 ω₁) s, hindep s ω₁ ω₂,
      reflectedContMod_eq_of_continuous (hcont ω₂) (h0 ω₂) s]
  have hosc_unit (n : ℕ) : saoOscOnUnit W n ω₁ = saoOscOnUnit W n ω₂ := by
    simp only [saoOscOnUnit_def, hrefl]
  have hosc_iff : HasSlowRatOsc W ω₁ ↔ HasSlowRatOsc W ω₂ := by
    simp only [hasSlowRatOsc_def, h0 ω₁, h0 ω₂, hindep _ ω₁ ω₂, hosc_unit]
  have hnoise : saoNoiseForm w W ω₁ u v = saoNoiseForm w W ω₂ u v := by
    rw [saoNoiseForm_def, saoNoiseForm_def]
    by_cases h1 : HasSlowRatOsc W ω₁
    · have h2 : HasSlowRatOsc W ω₂ := hosc_iff.1 h1
      simp only [@ite_eq_left_iff _ (HasSlowRatOsc W ω₁) (Classical.propDecidable _) _ _ |>.mpr
          (fun h ↦ absurd h1 h),
        @ite_eq_left_iff _ (HasSlowRatOsc W ω₂) (Classical.propDecidable _) _ _ |>.mpr
          (fun h ↦ absurd h2 h), hrefl]
    · have h2 : ¬ HasSlowRatOsc W ω₂ := mt hosc_iff.2 h1
      simp only [@ite_eq_right_iff _ (HasSlowRatOsc W ω₁) (Classical.propDecidable _) _ _ |>.mpr
          (fun h ↦ absurd h h1),
        @ite_eq_right_iff _ (HasSlowRatOsc W ω₂) (Classical.propDecidable _) _ _ |>.mpr
          (fun h ↦ absurd h h2)]
  simp only [saoBilinearForm_apply, hnoise]

/-- Borel measurability of `ω ↦ saoEigenval β w W ω k` whenever each marginal `W s` is Borel
measurable. -/
theorem measurable_saoEigenval {Ω : Type*} [MeasurableSpace Ω] (β : ℝ) (w : WithTop ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW : ∀ s : ℝ≥0, Measurable (W s)) (k : ℕ) :
    Measurable (fun ω ↦ saoEigenval β w W ω k) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by decide⟩
  obtain ⟨ψ, hψ⟩ := TopologicalSpace.exists_dense_seq (SAOFormDomain w)
  have heq : (fun ω ↦ saoEigenval β w W ω k) = fun ω ↦
      (⨅ m : {m : Fin (k + 1) → ℕ // LinearIndependent ℝ (fun i ↦ saoToL2 w (ψ (m i)))},
        ⨆ q : {q : Fin (k + 1) → ℚ // q ≠ 0},
          ((saoBilinearForm β w W ω (∑ i, (q.1 i : ℝ) • ψ (m.1 i))
              (∑ i, (q.1 i : ℝ) • ψ (m.1 i)) /
            ‖saoToL2 w (∑ i, (q.1 i : ℝ) • ψ (m.1 i))‖ ^ 2 : ℝ) : EReal)).toReal := by
    ext ω; rw [← saoEigenval_eq_iInf_iSup_rat β w W ω k hψ, EReal.toReal_coe]
  rw [heq]
  refine Measurable.ereal_toReal (Measurable.iInf fun m ↦ Measurable.iSup fun q ↦ ?_)
  refine measurable_coe_real_ereal.comp ?_
  let u := ∑ i : Fin (k + 1), (q.1 i : ℝ) • ψ (m.1 i)
  exact (measurable_saoBilinearForm β w hW u u).div_const _

/-- Under `IsBrownianReal W P`, `ω ↦ saoEigenval β w W ω k` is `P`-a.e. measurable. -/
theorem aemeasurable_saoEigenval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (β : ℝ) (w : WithTop ℝ) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (k : ℕ) :
    AEMeasurable (fun ω ↦ saoEigenval β w W ω k) P := by
  obtain ⟨W', hW', hW'_meas, hW'_cont, hae⟩ := hW.exists_measurable_modification
  refine (measurable_saoEigenval β w hW'_meas k).aemeasurable.congr ?_
  filter_upwards [hae, hW.cont, hW.toIsPreBrownianReal.eval_zero_ae_eq_zero,
    hW'.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hωeq hWc hW0 hW'0
  exact saoEigenval_congr_cont β w (hW'_cont ω) hW'0 hWc hW0 (hωeq ·) k

/-! ### 5. Eigenvalue Point Process and Semigroup Trace -/

/-- Random counting measure `∑ k, δ_{Λ_k(ω)}` of the variational eigenvalues of the stochastic Airy
operator. -/
def saoEigenprocess {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : Measure ℝ :=
  pointProcessOfSeq (fun k ω' ↦ saoEigenval β w W ω' k) ω

/-- Definitional expansion of `saoEigenprocess`. -/
theorem saoEigenprocess_def {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    saoEigenprocess β w W ω = pointProcessOfSeq (fun k ω' ↦ saoEigenval β w W ω' k) ω := by rfl

/-- Giry measurability of `saoEigenprocess β w W` whenever every marginal `W s` is measurable. -/
theorem measurable_saoEigenprocess {Ω : Type*} [MeasurableSpace Ω] (β : ℝ) (w : WithTop ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW : ∀ s : ℝ≥0, Measurable (W s)) :
    Measurable (saoEigenprocess β w W) :=
  measurable_pointProcessOfSeq fun k ↦ measurable_saoEigenval β w hW k

/-- Under `IsBrownianReal W P`, `saoEigenprocess β w W` is `P`-a.e. measurable. -/
theorem aemeasurable_saoEigenprocess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (β : ℝ) (w : WithTop ℝ) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    AEMeasurable (saoEigenprocess β w W) P := by
  obtain ⟨W', hW', hW'_meas, hW'_cont, hae⟩ := hW.exists_measurable_modification
  refine (measurable_saoEigenprocess β w hW'_meas).aemeasurable.congr ?_
  filter_upwards [hae, hW.cont, hW.toIsPreBrownianReal.eval_zero_ae_eq_zero,
    hW'.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hωeq hWc hW0 hW'0
  simp only [saoEigenprocess_def, pointProcessOfSeq_def]
  congr 1; ext k
  rw [saoEigenval_congr_cont β w (hW'_cont ω) hW'0 hWc hW0 (hωeq ·) k]

/-- Heat-semigroup trace `Tr(exp(-t H_{β, w}(ω))) = ∑' k, exp(-t * Λ_k(ω))` (equal to `0` by
Lean's `tsum` convention when the series diverges). -/
def saoSemigroupTrace {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑' k : ℕ, Real.exp (-t * saoEigenval β w W ω k)

/-- Definitional expansion of `saoSemigroupTrace`. -/
theorem saoSemigroupTrace_def {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    saoSemigroupTrace β w W t ω = ∑' k : ℕ, Real.exp (-t * saoEigenval β w W ω k) := by rfl

/-- Nonnegativity `0 ≤ saoSemigroupTrace β w W t ω`. -/
theorem saoSemigroupTrace_nonneg {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    0 ≤ saoSemigroupTrace β w W t ω := by
  rw [saoSemigroupTrace_def]; exact tsum_nonneg fun k ↦ Real.exp_nonneg _

/-- Continuity congruence for `saoSemigroupTrace`. -/
theorem saoSemigroupTrace_congr_cont {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    {W₁ W₂ : ℝ≥0 → Ω → ℝ} {ω : Ω} (h1c : Continuous (W₁ · ω)) (h10 : W₁ 0 ω = 0)
    (h2c : Continuous (W₂ · ω)) (h20 : W₂ 0 ω = 0)
    (heq : ∀ s : ℝ≥0, W₁ s ω = W₂ s ω) (t : ℝ) :
    saoSemigroupTrace β w W₁ t ω = saoSemigroupTrace β w W₂ t ω := by
  simp only [saoSemigroupTrace_def]; congr 1; ext k
  rw [saoEigenval_congr_cont β w h1c h10 h2c h20 heq k]

/-- Borel measurability of `saoSemigroupTrace β w W t` whenever every marginal `W s` is Borel
measurable. -/
theorem measurable_saoSemigroupTrace {Ω : Type*} [MeasurableSpace Ω] (β : ℝ) (w : WithTop ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW : ∀ s : ℝ≥0, Measurable (W s)) (t : ℝ) :
    Measurable (saoSemigroupTrace β w W t) := by
  have heq : saoSemigroupTrace β w W t = fun ω ↦
      (⨆ s : Finset ℕ, ∑ k ∈ s, ENNReal.ofReal (Real.exp (-t * saoEigenval β w W ω k))).toReal := by
    ext ω
    rw [saoSemigroupTrace_def, ← tsum_eq_iSup_sum,
      ENNReal.tsum_toReal_eq (fun k ↦ ENNReal.ofReal_ne_top)]
    exact tsum_congr fun k ↦ (ENNReal.toReal_ofReal (Real.exp_nonneg _)).symm
  rw [heq]
  refine ENNReal.measurable_toReal.comp
    (Measurable.iSup fun s ↦ Finset.measurable_sum s fun k _ ↦ ?_)
  exact ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul (measurable_saoEigenval β w hW k)))

/-- Under `IsBrownianReal W P`, `saoSemigroupTrace β w W t` is `P`-a.e. measurable. -/
theorem aemeasurable_saoSemigroupTrace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (β : ℝ) (w : WithTop ℝ) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (t : ℝ) :
    AEMeasurable (saoSemigroupTrace β w W t) P := by
  obtain ⟨W', hW', hW'_meas, hW'_cont, hae⟩ := hW.exists_measurable_modification
  refine (measurable_saoSemigroupTrace β w hW'_meas t).aemeasurable.congr ?_
  filter_upwards [hae, hW.cont, hW.toIsPreBrownianReal.eval_zero_ae_eq_zero,
    hW'.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hωeq hWc hW0 hW'0
  exact saoSemigroupTrace_congr_cont β w (hW'_cont ω) hW'0 hWc hW0 (hωeq ·) t

/-- The semigroup trace of the zero noise process `W = 0` is deterministic (constant across `Ω`)
and has variance `0` under any probability measure `P`. -/
theorem saoSemigroupTrace_const_zero_process {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (β : ℝ) (w : WithTop ℝ) (t : ℝ) :
    (∀ ω₁ ω₂ : Ω, saoSemigroupTrace β w (0 : ℝ≥0 → Ω → ℝ) t ω₁ =
      saoSemigroupTrace β w (0 : ℝ≥0 → Ω → ℝ) t ω₂) ∧
      variance (saoSemigroupTrace β w (0 : ℝ≥0 → Ω → ℝ) t) P = 0 := by
  have hconst : ∀ ω₁ ω₂ : Ω,
      saoSemigroupTrace β w (0 : ℝ≥0 → Ω → ℝ) t ω₁ =
        saoSemigroupTrace β w (0 : ℝ≥0 → Ω → ℝ) t ω₂ := fun ω₁ ω₂ ↦ by
    simp only [saoSemigroupTrace_def]; congr 1; ext k; rw [saoEigenval_zero_process β w ω₁ ω₂ k]
  refine ⟨hconst, ?_⟩
  have hne : Nonempty Ω := not_isEmpty_iff.1 fun _ ↦ by
    have h1 : P Set.univ = 1 := IsProbabilityMeasure.measure_univ
    rw [Set.univ_eq_empty_iff.2 ‹_›, measure_empty] at h1; exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hne
  have heq : saoSemigroupTrace β w (0 : ℝ≥0 → Ω → ℝ) t =
      fun ω ↦ (0 : Ω → ℝ) ω + saoSemigroupTrace β w (0 : ℝ≥0 → Ω → ℝ) t ω₀ := by
    ext ω; rw [Pi.zero_apply, zero_add, hconst ω ω₀]
  rw [heq, variance_add_const aestronglyMeasurable_zero, variance_zero]

/-- Sharpness of positive time `t > 0` for heat-semigroup trace summability: for every `β`, `w`,
`W`, `ω`, and nonpositive `t ≤ 0`, the trace series `∑ k, exp(-t * Λ_k(ω))` diverges. -/
theorem not_summable_exp_neg_mul_saoEigenval_of_nonpos {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) {t : ℝ} (ht : t ≤ 0) :
    ¬ Summable (fun k : ℕ ↦ Real.exp (-t * saoEigenval β w W ω k)) := by
  intro hsum
  have htend0 : Tendsto (fun k : ℕ ↦ Real.exp (-t * saoEigenval β w W ω k)) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hev1 : ∀ᶠ k : ℕ in atTop, 1 ≤ Real.exp (-t * saoEigenval β w W ω k) := by
    filter_upwards [(tendsto_saoEigenval_atTop β w W ω).eventually_ge_atTop 0] with k hk
    exact Real.one_le_exp (mul_nonneg (neg_nonneg.2 ht) hk)
  have hle : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend0 hev1; linarith

end ProbabilityTheory
