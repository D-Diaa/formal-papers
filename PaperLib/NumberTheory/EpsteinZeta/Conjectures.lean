module

public import PaperLib.NumberTheory.EpsteinZeta.EpsteinZeta
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.Analysis.Normed.Affine.MazurUlam
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.PoissonSummation
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Periodic Configurations, Gaussian Theta Poisson Summation, and Open Conjectures

This module develops periodic point configurations in finite-dimensional real inner product
spaces, Gaussian theta functions and their Poisson summation law, and the canonical open
extremal conjectures in dimensions `2` and `3`:

1. **Periodic configurations** (`ZLattice.PeriodicConfig`, `ZLattice.IsUnitDensityPeriodic`,
   `ZLattice.periodicEnergy`, `ZLattice.periodicEpsteinZeta`, `ZLattice.PeriodicCongruent`):
   finite unions of lattice translates `a + L`, unit density (`offsets.card = covolume lattice`
   with distinct cosets), average radial energy, scaling under `PeriodicConfig.smul`, summability
   under radial decay, single-coset specialization `PeriodicConfig.ofLattice`, and affine isometric
   congruence `PeriodicCongruent` (reducing to `IsIsometric` on lattices via Mazur–Ulam).
2. **Gaussian theta and Poisson summation** (`ZLattice.gaussianTheta`,
   `ZLattice.gaussianTheta_poisson`, `ZLattice.latticeTheta_poisson`): the real-parameter sum
   `θ_L(δ) = ∑_{q ∈ L} exp (-δ ‖q‖²)`, identification `θ_L(δ) = Θ_L(i δ / π)`, general
   Poisson summation via `SchwartzMap.tsum_eq_tsum_dual_fourier` on `SchwartzMap.gaussian` and
   `TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul`, and `θ_{D₃}(π) = θ_{D₃*}(π)`.
3. **Canonical open conjectures** (`ZLattice.CohnKumarPlanarUniversalOptimality`,
   `ZLattice.SarnakStrombergssonThetaHighConj`, `ZLattice.SarnakStrombergssonThetaLowConj`,
   `ZLattice.SarnakStrombergssonThetaThresholdConj`, `ZLattice.BeterminThreeDimEpsteinConj`):
   `Prop` formulations under standard Lean axioms,
   `ZLattice.sarnakStrombergssonThetaHighConj_iff_low`,
   conditional corollaries, and `2`-coset unit-density witnesses.

## Main declarations

* `ZLattice.PeriodicConfig`, `ZLattice.IsUnitDensityPeriodic`, `ZLattice.PeriodicConfig.ofLattice`,
  `ZLattice.PeriodicConfig.points`, `ZLattice.PeriodicConfig.smul`.
* `ZLattice.periodicEnergy`, `ZLattice.periodicEpsteinZeta`, `ZLattice.PeriodicCongruent`,
  `ZLattice.periodicCongruent_ofLattice_iff`, `ZLattice.PeriodicCongruent.periodicEnergy_eq`.
* `ZLattice.gaussianTheta`, `ZLattice.gaussianTheta_poisson`, `ZLattice.latticeTheta_poisson`.
* `ZLattice.CohnKumarPlanarUniversalOptimality`, `ZLattice.SarnakStrombergssonThetaHighConj`,
  `ZLattice.SarnakStrombergssonThetaLowConj`, `ZLattice.SarnakStrombergssonThetaThresholdConj`,
  `ZLattice.BeterminThreeDimEpsteinConj`, `ZLattice.sarnakStrombergssonThetaHighConj_iff_low`.
-/

@[expose] public section

open Filter MeasureTheory Module Submodule Topology
open scoped FourierTransform Pointwise Real RealInnerProductSpace SchwartzMap

namespace ZLattice

open PaperLib.ZLattice

/-! ### Periodic configurations -/

section PeriodicConfigs

/-- A periodic configuration `⋃ a ∈ offsets, (a + lattice)` in an additive commutative group `E`,
specified by a translation lattice `lattice : Submodule ℤ E` and a finite set of coset
representatives `offsets : Finset E`. -/
@[ext]
structure PeriodicConfig (E : Type*) [AddCommGroup E] where
  /-- The underlying translation `ℤ`-submodule of the periodic configuration. -/
  lattice : Submodule ℤ E
  /-- The finite set of translation offsets within a fundamental cell. -/
  offsets : Finset E

section BasicOps

variable {E : Type*} [AddCommGroup E]

/-- Embed a `ℤ`-submodule `L` as a single-coset periodic configuration `L + 0`. -/
def PeriodicConfig.ofLattice (L : Submodule ℤ E) : PeriodicConfig E := ⟨L, {0}⟩

@[simp] theorem PeriodicConfig.ofLattice_lattice (L : Submodule ℤ E) :
    (PeriodicConfig.ofLattice L).lattice = L := rfl

@[simp] theorem PeriodicConfig.ofLattice_offsets (L : Submodule ℤ E) :
    (PeriodicConfig.ofLattice L).offsets = {0} := rfl

/-- The underlying point set `⋃ a ∈ P.offsets, a + P.lattice` of a periodic configuration `P`. -/
def PeriodicConfig.points (P : PeriodicConfig E) : Set E :=
  ⋃ a ∈ P.offsets, (fun q : E ↦ a + q) '' (P.lattice : Set E)

/-- Definitional expansion of `ZLattice.PeriodicConfig.points`. -/
theorem PeriodicConfig.points_def (P : PeriodicConfig E) :
    P.points = ⋃ a ∈ P.offsets, (fun q : E ↦ a + q) '' (P.lattice : Set E) := rfl

@[simp, grind =] theorem PeriodicConfig.mem_points {P : PeriodicConfig E} {x : E} :
    x ∈ P.points ↔ ∃ a ∈ P.offsets, ∃ q ∈ P.lattice, a + q = x := by
  simp only [PeriodicConfig.points_def, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, exists_prop]

@[simp] theorem PeriodicConfig.points_ofLattice (L : Submodule ℤ E) :
    (PeriodicConfig.ofLattice L).points = (L : Set E) := by ext x; simp

/-- Every offset representative belongs to the point set of `P`. -/
theorem PeriodicConfig.mem_points_of_mem_offsets {P : PeriodicConfig E} {a : E}
    (ha : a ∈ P.offsets) : a ∈ P.points :=
  PeriodicConfig.mem_points.mpr ⟨a, ha, 0, zero_mem _, add_zero a⟩

end BasicOps

section ScalingOps

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Real dilation `c • P` of a periodic configuration `P`, scaling both `P.lattice` and
`P.offsets` by `c`. -/
noncomputable def PeriodicConfig.smul (c : ℝ) (P : PeriodicConfig E) : PeriodicConfig E where
  lattice := c • P.lattice
  offsets := by classical exact P.offsets.image (c • ·)

noncomputable instance : SMul ℝ (PeriodicConfig E) := ⟨PeriodicConfig.smul⟩

/-- Definitional bridge between scalar multiplication `c • P` and `PeriodicConfig.smul c P`. -/
theorem PeriodicConfig.hsmul_eq_smul (c : ℝ) (P : PeriodicConfig E) :
    c • P = PeriodicConfig.smul c P := rfl

@[simp] theorem PeriodicConfig.smul_lattice (c : ℝ) (P : PeriodicConfig E) :
    (PeriodicConfig.smul c P).lattice = c • P.lattice := rfl

@[simp, grind =] theorem PeriodicConfig.mem_smul_offsets (c : ℝ) (P : PeriodicConfig E) {x : E} :
    x ∈ (PeriodicConfig.smul c P).offsets ↔ ∃ a ∈ P.offsets, c • a = x := by
  classical simp [PeriodicConfig.smul]

@[simp] theorem PeriodicConfig.card_smul_offsets {c : ℝ} (hc : c ≠ 0) (P : PeriodicConfig E) :
    (PeriodicConfig.smul c P).offsets.card = P.offsets.card := by
  classical exact Finset.card_image_of_injective P.offsets (smul_right_injective E hc)

@[simp] theorem PeriodicConfig.smul_ofLattice (c : ℝ) (L : Submodule ℤ E) :
    PeriodicConfig.smul c (PeriodicConfig.ofLattice L) = PeriodicConfig.ofLattice (c • L) := by
  classical ext1 <;> [rfl; simp [PeriodicConfig.smul]]

@[simp] theorem PeriodicConfig.points_smul (c : ℝ) (P : PeriodicConfig E) :
    (PeriodicConfig.smul c P).points = c • P.points := by
  ext x
  simp only [PeriodicConfig.mem_points, PeriodicConfig.mem_smul_offsets,
    PeriodicConfig.smul_lattice, mem_smul_pointwise_iff_exists, Set.mem_smul_set]
  constructor
  · rintro ⟨a', ⟨a, ha, rfl⟩, q', ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨a + q, ⟨a, ha, q, hq, rfl⟩, smul_add c a q⟩
  · rintro ⟨y, ⟨a, ha, q, hq, rfl⟩, rfl⟩
    exact ⟨c • a, ⟨a, ha, rfl⟩, c • q, ⟨q, hq, rfl⟩, (smul_add c a q).symm⟩

end ScalingOps

section UnitDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A periodic configuration `P` has *unit density* if `P.lattice` is a discrete full lattice,
`P.offsets` is nonempty and represents pairwise distinct cosets modulo `P.lattice`, and
`P.offsets.card = covolume P.lattice`. -/
def IsUnitDensityPeriodic (P : PeriodicConfig E) : Prop :=
  DiscreteTopology P.lattice ∧ Submodule.span ℝ (P.lattice : Set E) = ⊤ ∧
    P.offsets.Nonempty ∧
    (∀ a ∈ P.offsets, ∀ b ∈ P.offsets, a - b ∈ P.lattice → a = b) ∧
    (P.offsets.card : ℝ) = covolume P.lattice

/-- Definitional expansion of `ZLattice.IsUnitDensityPeriodic`. -/
theorem isUnitDensityPeriodic_def (P : PeriodicConfig E) :
    IsUnitDensityPeriodic P ↔
      DiscreteTopology P.lattice ∧ Submodule.span ℝ (P.lattice : Set E) = ⊤ ∧
        P.offsets.Nonempty ∧
        (∀ a ∈ P.offsets, ∀ b ∈ P.offsets, a - b ∈ P.lattice → a = b) ∧
        (P.offsets.card : ℝ) = covolume P.lattice := Iff.rfl

theorem IsUnitDensityPeriodic.discreteTopology {P : PeriodicConfig E}
    (h : IsUnitDensityPeriodic P) : DiscreteTopology P.lattice := h.1

theorem IsUnitDensityPeriodic.isZLattice {P : PeriodicConfig E} (h : IsUnitDensityPeriodic P)
    [DiscreteTopology P.lattice] : IsZLattice ℝ P.lattice := ⟨h.2.1⟩

theorem IsUnitDensityPeriodic.offsets_nonempty {P : PeriodicConfig E}
    (h : IsUnitDensityPeriodic P) : P.offsets.Nonempty := h.2.2.1

theorem IsUnitDensityPeriodic.sub_mem_lattice_eq {P : PeriodicConfig E}
    (h : IsUnitDensityPeriodic P) {a b : E} (ha : a ∈ P.offsets) (hb : b ∈ P.offsets)
    (hab : a - b ∈ P.lattice) : a = b := h.2.2.2.1 a ha b hb hab

theorem IsUnitDensityPeriodic.card_offsets_eq_covolume {P : PeriodicConfig E}
    (h : IsUnitDensityPeriodic P) : (P.offsets.card : ℝ) = covolume P.lattice := h.2.2.2.2

/-- A single-coset configuration `PeriodicConfig.ofLattice L` has unit density iff `L` has unit
covolume. -/
@[simp, grind =] theorem isUnitDensityPeriodic_ofLattice (L : Submodule ℤ E) :
    IsUnitDensityPeriodic (PeriodicConfig.ofLattice L) ↔ IsUnitCovolume L := by
  rw [isUnitDensityPeriodic_def, isUnitCovolume_def]
  exact ⟨fun ⟨hd, hs, _, _, hc⟩ ↦ ⟨hd, hs, by simpa using hc.symm⟩,
    fun ⟨hd, hs, hc⟩ ↦ ⟨hd, hs, Finset.singleton_nonempty 0, by simp, by simpa using hc.symm⟩⟩

/-- In positive ambient dimension, a scaling `PeriodicConfig.smul c P` of a unit-density periodic
configuration has unit density if and only if `|c| = 1`. -/
theorem isUnitDensityPeriodic_smul_iff {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P)
    (hdim : 0 < finrank ℝ E) {c : ℝ} :
    IsUnitDensityPeriodic (PeriodicConfig.smul c P) ↔ |c| = 1 := by
  have hd : DiscreteTopology P.lattice := hP.discreteTopology
  have hz : IsZLattice ℝ P.lattice := hP.isZLattice
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have hc0 : c ≠ 0 := by
      rintro rfl
      have hcov : covolume ((0 : ℝ) • P.lattice) = 0 := by
        rw [covolume_smul P.lattice volume, abs_zero, zero_pow hdim.ne', zero_mul]
      have hcard_eq := hc.card_offsets_eq_covolume
      rw [PeriodicConfig.smul_lattice, hcov] at hcard_eq
      exact (Nat.cast_pos.mpr hc.offsets_nonempty.card_pos).ne' hcard_eq
    have hcard_eq := hc.card_offsets_eq_covolume
    rw [PeriodicConfig.card_smul_offsets hc0, PeriodicConfig.smul_lattice,
      covolume_smul P.lattice volume, hP.card_offsets_eq_covolume] at hcard_eq
    have hcov_pos : 0 < covolume P.lattice := covolume_pos P.lattice volume
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg c) hdim.ne').mp (by nlinarith)
  · have hc0 : c ≠ 0 := abs_pos.mp (hc ▸ zero_lt_one)
    have : NeZero c := ⟨hc0⟩
    refine ⟨by rw [PeriodicConfig.smul_lattice]; infer_instance,
      by rw [PeriodicConfig.smul_lattice]; exact IsZLattice.span_top,
      let ⟨a, ha⟩ := hP.offsets_nonempty
      ⟨c • a, (PeriodicConfig.mem_smul_offsets c P).mpr ⟨a, ha, rfl⟩⟩, fun x hx y hy hxy ↦ ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := (PeriodicConfig.mem_smul_offsets c P).mp hx
      obtain ⟨b, hb, rfl⟩ := (PeriodicConfig.mem_smul_offsets c P).mp hy
      obtain ⟨q, hq, hq_eq⟩ :=
        (mem_smul_pointwise_iff_exists _ _ _).mp (PeriodicConfig.smul_lattice c P ▸ hxy)
      rw [← smul_sub] at hq_eq
      rw [hP.sub_mem_lattice_eq ha hb ((smul_right_injective E hc0 hq_eq) ▸ hq)]
    · rw [PeriodicConfig.card_smul_offsets hc0, PeriodicConfig.smul_lattice,
        covolume_smul P.lattice volume, hc, one_pow, one_mul, hP.card_offsets_eq_covolume]

end UnitDensity

end PeriodicConfigs

/-! ### Periodic energies and periodic Epstein zeta functions -/

section PeriodicEnergy

variable {E : Type*} [NormedAddCommGroup E]

/-- Average radial energy per particle of a periodic configuration `P`:
`(P.offsets.card)⁻¹ * ∑_{a, b ∈ P.offsets} ∑_{q ∈ P.lattice, q + b - a ≠ 0} ρ ‖q + b - a‖`. -/
noncomputable def periodicEnergy (ρ : ℝ → ℝ) (P : PeriodicConfig E) : ℝ :=
  (P.offsets.card : ℝ)⁻¹ *
    ∑ a ∈ P.offsets, ∑ b ∈ P.offsets,
      ∑' q : {q : P.lattice // (q : E) + b - a ≠ 0}, ρ ‖(q : E) + b - a‖

/-- Definitional expansion of `ZLattice.periodicEnergy`. -/
theorem periodicEnergy_def (ρ : ℝ → ℝ) (P : PeriodicConfig E) :
    periodicEnergy ρ P =
      (P.offsets.card : ℝ)⁻¹ *
        ∑ a ∈ P.offsets, ∑ b ∈ P.offsets,
          ∑' q : {q : P.lattice // (q : E) + b - a ≠ 0}, ρ ‖(q : E) + b - a‖ := rfl

/-- On a single-coset lattice configuration `PeriodicConfig.ofLattice L`, `periodicEnergy`
reduces to `latticeEnergy`. -/
@[simp] theorem periodicEnergy_ofLattice (ρ : ℝ → ℝ) (L : Submodule ℤ E) :
    periodicEnergy ρ (PeriodicConfig.ofLattice L) = latticeEnergy ρ L := by
  rw [periodicEnergy_def, latticeEnergy_def, PeriodicConfig.ofLattice_lattice,
    PeriodicConfig.ofLattice_offsets]
  simp only [Finset.card_singleton, Nat.cast_one, inv_one, Finset.sum_singleton, one_mul]
  let e : {q : L // (q : E) + 0 - 0 ≠ 0} ≃ {q : L // q ≠ 0} :=
    ⟨fun q ↦ ⟨q.1, fun h0 ↦ q.2 (by simp [h0])⟩,
      fun q ↦ ⟨q.1, fun h0 ↦ q.2 (Subtype.ext (by simpa using h0))⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← e.tsum_eq]; exact tsum_congr fun q ↦ by simp [e]

/-- A radial profile nonnegative on `(0, ∞)` has nonnegative periodic energy. -/
theorem periodicEnergy_nonneg {ρ : ℝ → ℝ} (hρ : ∀ r > 0, 0 ≤ ρ r) (P : PeriodicConfig E) :
    0 ≤ periodicEnergy ρ P := by
  rw [periodicEnergy_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      tsum_nonneg fun q ↦ hρ _ (norm_pos_iff.mpr q.2))

/-- Scaling a periodic configuration by `c ≠ 0` scales the radial argument of `periodicEnergy`
by `|c|`. -/
theorem periodicEnergy_smul [NormedSpace ℝ E] (ρ : ℝ → ℝ) (P : PeriodicConfig E)
    {c : ℝ} (hc : c ≠ 0) :
    periodicEnergy ρ (PeriodicConfig.smul c P) = periodicEnergy (fun r ↦ ρ (|c| * r)) P := by
  rw [periodicEnergy_def, periodicEnergy_def, PeriodicConfig.card_smul_offsets hc]
  congr 1
  have hinj : Function.Injective (fun x : E ↦ c • x) := smul_right_injective E hc
  refine (Finset.sum_bij (fun a _ ↦ c • a)
    (fun a ha ↦ (PeriodicConfig.mem_smul_offsets c P).mpr ⟨a, ha, rfl⟩)
    (fun _ _ _ _ h ↦ hinj h)
    (fun a' ha' ↦ let ⟨a, ha, h⟩ := (PeriodicConfig.mem_smul_offsets c P).mp ha'; ⟨a, ha, h⟩)
    fun a _ ↦ Finset.sum_bij (fun b _ ↦ c • b)
      (fun b hb ↦ (PeriodicConfig.mem_smul_offsets c P).mpr ⟨b, hb, rfl⟩)
      (fun _ _ _ _ h ↦ hinj h)
      (fun b' hb' ↦ let ⟨b, hb, h⟩ := (PeriodicConfig.mem_smul_offsets c P).mp hb'; ⟨b, hb, h⟩)
      fun b _ ↦ ?_).symm
  let σ : {q : P.lattice // (q : E) + b - a ≠ 0} ≃
      {p : (PeriodicConfig.smul c P).lattice // (p : E) + c • b - c • a ≠ 0} :=
    ⟨fun q ↦ ⟨⟨c • (q.1 : E), (PeriodicConfig.smul_lattice c P).symm ▸
        Submodule.smul_mem_pointwise_smul _ _ _ q.1.2⟩,
        fun h0 ↦ q.2 (hinj (by simpa [smul_add, smul_sub] using h0))⟩,
      fun p ↦ ⟨⟨c⁻¹ • (p.1 : E), by
        have hp : (p.1 : E) ∈ c • P.lattice := p.1.2
        obtain ⟨y, hy, hyx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hp
        simpa [← hyx, inv_smul_smul₀ hc] using hy⟩, fun h0 ↦ p.2 (by
        have h1 : c • (c⁻¹ • (p.1 : E) + b - a) = 0 := by rw [h0, smul_zero]
        simpa [smul_add, smul_sub, smul_inv_smul₀ hc] using h1)⟩,
      fun _ ↦ by ext; simp [inv_smul_smul₀ hc], fun _ ↦ by ext; simp [smul_inv_smul₀ hc]⟩
  rw [← σ.tsum_eq]
  refine tsum_congr fun q ↦ ?_
  have heq : ((σ q).1 : E) + c • b - c • a = c • ((q.1 : E) + b - a) := by
    simp only [σ, Equiv.coe_fn_mk]; rw [smul_sub, smul_add]
  rw [heq, norm_smul, Real.norm_eq_abs]

private lemma hasRadialDecay_bound_conj {d : ℕ} {ρ : ℝ → ℝ} (hρ : HasRadialDecay d ρ) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∃ R ≥ (1 : ℝ), ∀ r ≥ R, ‖ρ r‖ ≤ C * r ^ (-(d : ℝ) - η) := by
  obtain ⟨η, hη, hO⟩ := (hasRadialDecay_def d ρ).mp hρ
  obtain ⟨C, hC, hbound⟩ := hO.exists_pos
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hbound.bound
  refine ⟨η, hη, C, hC, max R 1, le_max_right R 1, fun r hr ↦ ?_⟩
  have hbd := hR r ((le_max_left R 1).trans hr)
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ((le_max_right R 1).trans hr)) _)]
    at hbd

private lemma finrank_int_le_finrank_real_of_discrete
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] :
    Module.finrank ℤ L ≤ finrank ℝ E := by
  let F := Submodule.span ℝ (L : Set E)
  have hLF : L ≤ F.restrictScalars ℤ := Submodule.subset_span
  let L₀ : Submodule ℤ F := L.comap (F.subtype.restrictScalars ℤ)
  let e : L₀ ≃ₗ[ℤ] L := Submodule.comapSubtypeEquivOfLe hLF
  have : DiscreteTopology L₀ := DiscreteTopology.of_continuous_injective
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) e.injective
  have : FiniteDimensional ℝ F :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp inferInstance : L.FG).span)
  have : IsZLattice ℝ L₀ := ⟨by
    rw [← (Submodule.map_injective_of_injective (Submodule.injective_subtype F)).eq_iff,
      Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have himg : (F.subtype '' (L₀ : Set F)) = (L : Set E) := by
      ext x; exact ⟨fun ⟨_, hy, hx⟩ ↦ hx ▸ hy, fun hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩
    rw [himg]⟩
  calc Module.finrank ℤ L = Module.finrank ℤ L₀ := e.finrank_eq.symm
    _ = finrank ℝ F := ZLattice.rank ℝ L₀
    _ ≤ finrank ℝ E := Submodule.finrank_le F

/-- If `ρ` has radial decay of dimension `d`, `P.lattice` is discrete and finite-rank of rank
at most `d`, then every shifted lattice sum `q ↦ ρ ‖(q : E) + b - a‖` in `periodicEnergy`
is summable. -/
theorem summable_periodicEnergy_term [NormedSpace ℝ E] {d : ℕ} {ρ : ℝ → ℝ}
    (hρ : HasRadialDecay d ρ) (P : PeriodicConfig E) [DiscreteTopology P.lattice]
    [Module.Finite ℤ P.lattice] (hrank : Module.finrank ℤ P.lattice ≤ d) (a b : E) :
    Summable fun q : {q : P.lattice // (q : E) + b - a ≠ 0} ↦ ρ ‖(q : E) + b - a‖ := by
  classical
  obtain ⟨η, hη, C, hC, R, _, hR⟩ := hasRadialDecay_bound_conj hρ
  let v : E := a - b; let F := Submodule.span ℝ (insert v (P.lattice : Set E))
  have hLF : P.lattice ≤ F.restrictScalars ℤ := fun _ hx ↦
    Submodule.subset_span (Set.mem_insert_of_mem v hx)
  let L₀ : Submodule ℤ F := P.lattice.comap (F.subtype.restrictScalars ℤ)
  let e : L₀ ≃ₗ[ℤ] P.lattice := Submodule.comapSubtypeEquivOfLe hLF
  have : DiscreteTopology L₀ := DiscreteTopology.of_continuous_injective
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) e.injective
  have : FiniteDimensional ℝ F := by
    obtain ⟨S, hS⟩ := (Module.Finite.iff_fg.mp inferInstance : P.lattice.FG)
    refine Module.Finite.iff_fg.mpr ⟨insert v S, ?_⟩
    simpa [Finset.coe_insert] using show Submodule.span ℝ (insert v (S : Set E)) = F by
      rw [Set.insert_eq, Submodule.span_union, ← Submodule.span_span_of_tower ℤ ℝ (S : Set E), hS,
        ← Submodule.span_union, ← Set.insert_eq]
  have hexp : -(d : ℝ) - η < -(Module.finrank ℤ L₀ : ℝ) := by
    have hle : (Module.finrank ℤ L₀ : ℝ) ≤ d := by exact_mod_cast (e.finrank_eq.symm ▸ hrank)
    linarith
  let vF : F := ⟨v, Submodule.subset_span (Set.mem_insert v _)⟩
  have hsub_sum : Summable fun q : P.lattice ↦ C * ‖(q : E) + b - a‖ ^ (-(d : ℝ) - η) := by
    have h1 := (ZLattice.summable_norm_sub_rpow L₀ (-(d : ℝ) - η) hexp vF).mul_left C
    refine (e.toEquiv.summable_iff (f := fun q : P.lattice ↦
        C * ‖(q : E) + b - a‖ ^ (-(d : ℝ) - η))).mp (h1.congr fun q ↦ ?_)
    congr 2; change ‖((q : F) : E) - v‖ = ‖((e.toEquiv q : P.lattice) : E) + b - a‖
    have hqe : ((q : F) : E) = ((e.toEquiv q : P.lattice) : E) := rfl
    rw [hqe]; congr 1; dsimp [v]; abel
  have hfin_ball : {q : P.lattice | ‖(q : E) + b - a‖ ≤ R}.Finite := by
    have hfin := Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      (Metric.isBounded_closedBall (x := vF) (r := R)) L₀.toAddSubgroup.isClosed_of_discreteTopology
    have hfin0 : {q : L₀ | ‖(q : F) - vF‖ ≤ R}.Finite :=
      (hfin.preimage Subtype.coe_injective.injOn).subset fun q hq ↦ by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hq
    refine (hfin0.image e).subset fun q hq ↦ ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    change ‖((e.symm q : F) : E) - (vF : E)‖ ≤ R
    have hqe : ((e.symm q : F) : E) = (q : E) := rfl
    rw [hqe]; simpa [vF, v, add_sub_assoc, sub_eq_add_neg, add_assoc] using hq
  refine Summable.of_norm_bounded_eventually (hsub_sum.subtype _) ?_
  rw [Filter.eventually_cofinite]
  refine (hfin_ball.preimage Subtype.coe_injective.injOn).subset fun q hq ↦ ?_
  change ‖(q.1 : E) + b - a‖ ≤ R; by_contra! hlt; exact hq (hR ‖(q.1 : E) + b - a‖ hlt.le)

/-- Summability of every shifted lattice sum in `periodicEnergy` for a unit-density periodic
configuration when the radial profile has radial decay of ambient dimension `finrank ℝ E`. -/
theorem IsUnitDensityPeriodic.summable_periodicEnergy_term
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P) {ρ : ℝ → ℝ}
    (hρ : HasRadialDecay (finrank ℝ E) ρ) (a b : E) :
    Summable fun q : {q : P.lattice // (q : E) + b - a ≠ 0} ↦ ρ ‖(q : E) + b - a‖ := by
  have hd : DiscreteTopology P.lattice := hP.discreteTopology
  exact _root_.ZLattice.summable_periodicEnergy_term hρ P
    (finrank_int_le_finrank_real_of_discrete P.lattice) a b

/-! ### Periodic Epstein zeta function -/

/-- The periodic Epstein zeta function `ζ_P(s) = periodicEnergy (fun r ↦ r ^ (-s)) P`. -/
noncomputable def periodicEpsteinZeta (P : PeriodicConfig E) (s : ℝ) : ℝ :=
  periodicEnergy (fun r ↦ r ^ (-s)) P

/-- Definitional expansion of `ZLattice.periodicEpsteinZeta`. -/
theorem periodicEpsteinZeta_def (P : PeriodicConfig E) (s : ℝ) :
    periodicEpsteinZeta P s = periodicEnergy (fun r ↦ r ^ (-s)) P := rfl

@[simp] theorem periodicEpsteinZeta_ofLattice (L : Submodule ℤ E) (s : ℝ) :
    periodicEpsteinZeta (PeriodicConfig.ofLattice L) s = epsteinZeta L s := by
  rw [periodicEpsteinZeta_def, periodicEnergy_ofLattice, epsteinZeta_def]

/-- `ZLattice.periodicEpsteinZeta` is always nonnegative. -/
theorem periodicEpsteinZeta_nonneg (P : PeriodicConfig E) (s : ℝ) :
    0 ≤ periodicEpsteinZeta P s :=
  periodicEnergy_nonneg (fun _ hr ↦ Real.rpow_nonneg hr.le _) P

/-- Homogeneity of `ZLattice.periodicEpsteinZeta` under scaling by `c ≠ 0`. -/
theorem periodicEpsteinZeta_smul [NormedSpace ℝ E] (P : PeriodicConfig E)
    {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    periodicEpsteinZeta (PeriodicConfig.smul c P) s = |c| ^ (-s) * periodicEpsteinZeta P s := by
  rw [periodicEpsteinZeta_def, periodicEpsteinZeta_def, periodicEnergy_smul _ P hc,
    periodicEnergy_def, periodicEnergy_def, mul_left_comm]
  congr 2; simp_rw [Finset.mul_sum, ← tsum_mul_left, Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]

/-- For a unit-density periodic configuration `P` in positive ambient dimension and
`finrank ℝ E < s`, `0 < periodicEpsteinZeta P s`. -/
theorem periodicEpsteinZeta_pos [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P)
    (hdim : 0 < finrank ℝ E) {s : ℝ} (hs : (finrank ℝ E : ℝ) < s) :
    0 < periodicEpsteinZeta P s := by
  have hd : DiscreteTopology P.lattice := hP.discreteTopology
  have hz : IsZLattice ℝ P.lattice := hP.isZLattice
  have hnt : Nontrivial P.lattice :=
    Module.nontrivial_of_finrank_pos ((ZLattice.rank ℝ P.lattice).symm ▸ hdim)
  obtain ⟨a₀, ha₀⟩ := hP.offsets_nonempty
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : P.lattice)
  have hq₀E : (q₀ : E) + a₀ - a₀ ≠ 0 := by
    simpa [add_sub_cancel_right] using fun h0 ↦ hq₀ (Subtype.ext h0)
  have htsum_pos : 0 < ∑' q : {q : P.lattice // (q : E) + a₀ - a₀ ≠ 0},
      ‖(q : E) + a₀ - a₀‖ ^ (-s) :=
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hq₀E) _).trans_le
      ((hP.summable_periodicEnergy_term (HasRadialDecay.rpow_neg hs) a₀ a₀).le_tsum ⟨q₀, hq₀E⟩
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hterm_nn (a b : E) : 0 ≤ ∑' q : {q : P.lattice // (q : E) + b - a ≠ 0},
      ‖(q : E) + b - a‖ ^ (-s) := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have houter_pos : 0 < ∑ a ∈ P.offsets, ∑ b ∈ P.offsets,
      ∑' q : {q : P.lattice // (q : E) + b - a ≠ 0}, ‖(q : E) + b - a‖ ^ (-s) := by
    refine htsum_pos.trans_le ((Finset.single_le_sum (fun b _ ↦ hterm_nn a₀ b) ha₀).trans ?_)
    exact Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hterm_nn a b) ha₀
  rw [periodicEpsteinZeta_def, periodicEnergy_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hP.offsets_nonempty.card_pos)) houter_pos

end PeriodicEnergy

/-! ### Affine isometric congruence of periodic configurations -/

section Congruence

/-- A periodic configuration `P ⊆ E` is *isometrically congruent* to a `ℤ`-submodule `L₀ ⊆ F`
if some surjective affine isometry `φ : E ≃ᵢ F` maps `P.points` onto `(L₀ : Set F)`. -/
def PeriodicCongruent {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (P : PeriodicConfig E) (L₀ : Submodule ℤ F) : Prop :=
  ∃ φ : E ≃ᵢ F, φ '' P.points = (L₀ : Set F)

/-- Definitional expansion of `ZLattice.PeriodicCongruent`. -/
theorem periodicCongruent_def {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (P : PeriodicConfig E) (L₀ : Submodule ℤ F) :
    PeriodicCongruent P L₀ ↔ ∃ φ : E ≃ᵢ F, φ '' P.points = (L₀ : Set F) :=
  Iff.rfl

/-- If a periodic configuration `P` with pairwise distinct cosets modulo `P.lattice` is
isometrically congruent to `L₀` and `ρ` is summable over `L₀ \ {0}`, then `periodicEnergy ρ P`
equals `latticeEnergy ρ L₀`. -/
theorem PeriodicCongruent.periodicEnergy_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {P : PeriodicConfig E} {L₀ : Submodule ℤ F}
    (hc : PeriodicCongruent P L₀)
    (hdisj : ∀ a ∈ P.offsets, ∀ b ∈ P.offsets, a - b ∈ P.lattice → a = b)
    {ρ : ℝ → ℝ} (hsum : Summable fun q : {q : L₀ // q ≠ 0} ↦ ρ ‖(q : F)‖) :
    periodicEnergy ρ P = latticeEnergy ρ L₀ := by
  classical
  obtain ⟨φ, hφ⟩ := hc
  obtain ⟨x₀, hx₀, -⟩ := (hφ.symm ▸ (zero_mem L₀) : (0 : F) ∈ φ '' P.points)
  obtain ⟨a₀, ha₀, _, _, _⟩ := PeriodicConfig.mem_points.mp hx₀
  have hcard0 : (P.offsets.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨a₀, ha₀⟩).ne'
  have hinner (a : E) (ha : a ∈ P.offsets) :
      ∑ b ∈ P.offsets, ∑' q : {q : P.lattice // (q : E) + b - a ≠ 0}, ρ ‖(q : E) + b - a‖ =
        latticeEnergy ρ L₀ := by
    have hφa : φ a ∈ L₀ := by
      rw [← SetLike.mem_coe, ← hφ]; exact ⟨a, PeriodicConfig.mem_points_of_mem_offsets ha, rfl⟩
    let S := Σ b : P.offsets, {q : P.lattice // (q : E) + (b : E) - a ≠ 0}
    let f : S → {z : L₀ // z ≠ 0} := fun p ↦
      ⟨⟨φ ((p.1 : E) + (p.2.1 : E)) - φ a, sub_mem (by
        rw [← SetLike.mem_coe, ← hφ]
        exact ⟨_, PeriodicConfig.mem_points.mpr ⟨p.1, p.1.2, p.2.1, p.2.1.2, rfl⟩, rfl⟩) hφa⟩,
        fun hz ↦ p.2.2 (by
          have hxy := φ.injective (sub_eq_zero.mp (congr_arg Subtype.val hz))
          rw [add_comm, hxy, sub_self])⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun p₁ p₂ hp ↦ ?_, fun z ↦ ?_⟩
      · have hsum_eq : (p₁.1 : E) + (p₁.2.1 : E) = (p₂.1 : E) + (p₂.2.1 : E) :=
          φ.injective (sub_left_inj.mp (congr_arg (fun w : {z : L₀ // z ≠ 0} ↦ (w.1 : F)) hp))
        have hdiff : (p₁.1 : E) - (p₂.1 : E) = (p₂.2.1 : E) - (p₁.2.1 : E) :=
          sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (p₂.2.1 : E)]; exact hsum_eq)
        have hb_sub : p₁.1 = p₂.1 := Subtype.ext
          (hdisj p₁.1 p₁.1.2 p₂.1 p₂.1.2 (hdiff ▸ sub_mem p₂.2.1.2 p₁.2.1.2))
        rcases p₁ with ⟨b₁, q₁⟩; rcases p₂ with ⟨b₂, q₂⟩; dsimp only at hb_sub; subst hb_sub
        exact congrArg (Sigma.mk _) (Subtype.ext (Subtype.ext (add_left_cancel hsum_eq)))
      · obtain ⟨x, hx, hφx⟩ := (hφ ▸ add_mem z.1.2 hφa : (z.1 : F) + φ a ∈ φ '' P.points)
        obtain ⟨b, hb, q, hq, rfl⟩ := PeriodicConfig.mem_points.mp hx
        have hne_a : q + b - a ≠ 0 := fun h0 ↦ z.2 (Subtype.ext (by
          have hba : b + q = a := by rw [add_comm b q, ← sub_eq_zero]; exact h0
          rw [hba] at hφx; exact add_eq_right.mp hφx.symm))
        refine ⟨⟨⟨b, hb⟩, ⟨⟨q, hq⟩, hne_a⟩⟩, Subtype.ext (Subtype.ext ?_)⟩
        change φ (b + q) - φ a = (z.1 : F); rw [hφx, add_sub_cancel_right]
    let e : S ≃ {z : L₀ // z ≠ 0} := Equiv.ofBijective f hbij
    have he_norm (p : S) : ‖((e p).1 : F)‖ = ‖(p.2.1 : E) + (p.1 : E) - a‖ := by
      change ‖φ ((p.1 : E) + (p.2.1 : E)) - φ a‖ = ‖(p.2.1 : E) + (p.1 : E) - a‖
      rw [← dist_eq_norm, ← dist_eq_norm, φ.dist_eq, add_comm (p.1 : E) (p.2.1 : E)]
    have hsum_S : Summable fun p : S ↦ ρ ‖(p.2.1 : E) + (p.1 : E) - a‖ :=
      (e.summable_iff.mpr hsum).congr fun p ↦ by simp [he_norm p]
    have htsum_S : ∑' p : S, ρ ‖(p.2.1 : E) + (p.1 : E) - a‖ = latticeEnergy ρ L₀ := by
      rw [latticeEnergy_def, ← e.tsum_eq]; exact tsum_congr fun p ↦ by simp [he_norm p]
    rw [← htsum_S, hsum_S.tsum_sigma, tsum_fintype, ← Finset.sum_coe_sort P.offsets]
  rw [periodicEnergy_def, show (∑ a ∈ P.offsets, ∑ b ∈ P.offsets,
      ∑' q : {q : P.lattice // (q : E) + b - a ≠ 0}, ρ ‖(q : E) + b - a‖) =
      ∑ _ ∈ P.offsets, latticeEnergy ρ L₀ from Finset.sum_congr rfl hinner,
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard0, one_mul]

section InnerProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- By the Mazur–Ulam theorem, a single-coset configuration `PeriodicConfig.ofLattice L` is
affinely isometrically congruent to `L₀` if and only if `L` and `L₀` are linearly isometric. -/
@[simp, grind =]
theorem periodicCongruent_ofLattice_iff (L : Submodule ℤ E) (L₀ : Submodule ℤ F) :
    PeriodicCongruent (PeriodicConfig.ofLattice L) L₀ ↔ IsIsometric L L₀ := by
  rw [periodicCongruent_def, isIsometric_iff_forall_mem]
  constructor
  · rintro ⟨φ, hφ⟩
    rw [PeriodicConfig.points_ofLattice] at hφ
    have h0 : φ 0 ∈ L₀ := by rw [← SetLike.mem_coe, ← hφ]; exact ⟨0, zero_mem L, rfl⟩
    refine ⟨φ.toRealLinearIsometryEquiv, fun x ↦ ?_⟩
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hφx : φ x ∈ L₀ := by simpa [sub_add_cancel] using add_mem hx h0
      rw [← SetLike.mem_coe, ← hφ] at hφx
      obtain ⟨y, hy, hyx⟩ := hφx; exact φ.injective hyx ▸ hy
    · have hφx : φ x ∈ L₀ := by rw [← SetLike.mem_coe, ← hφ]; exact ⟨x, hx, rfl⟩
      exact sub_mem hφx h0
  · rintro ⟨e, he⟩
    refine ⟨e.toIsometryEquiv, ?_⟩
    rw [PeriodicConfig.points_ofLattice]; ext y
    simp only [Set.mem_image, LinearIsometryEquiv.coe_toIsometryEquiv, SetLike.mem_coe]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (he x).mpr hx,
      fun hy ↦ ⟨e.symm y, (he (e.symm y)).mp (by simpa using hy), e.apply_symm_apply y⟩⟩

end InnerProduct

/-- Convenience form of `ZLattice.PeriodicCongruent.periodicEnergy_eq` for a unit-density
periodic configuration and a profile with radial decay of dimension `finrank ℝ F`. -/
theorem PeriodicCongruent.periodicEnergy_eq_of_isUnitDensity
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P)
    {L₀ : Submodule ℤ F} [DiscreteTopology L₀]
    (hc : PeriodicCongruent P L₀) {ρ : ℝ → ℝ} (hρ : HasRadialDecay (finrank ℝ F) ρ) :
    periodicEnergy ρ P = latticeEnergy ρ L₀ :=
  hc.periodicEnergy_eq (fun _ ha _ hb hab ↦ hP.sub_mem_lattice_eq ha hb hab)
    (hρ.summable_latticeEnergy (finrank_int_le_finrank_real_of_discrete L₀))

end Congruence

/-! ### Gaussian theta function and Poisson summation -/

section GaussianTheta

/-- The Gaussian lattice theta function `θ_L(δ) = ∑_{q ∈ L} exp (-δ ‖q‖²)`. -/
noncomputable def gaussianTheta {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (δ : ℝ) : ℝ :=
  ∑' q : L, Real.exp (-δ * ‖(q : E)‖ ^ 2)

/-- Definitional expansion of `ZLattice.gaussianTheta`. -/
theorem gaussianTheta_def {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (δ : ℝ) :
    gaussianTheta L δ = ∑' q : L, Real.exp (-δ * ‖(q : E)‖ ^ 2) := rfl

/-- Identification `θ_L(δ) = Θ_L(i δ / π)`. -/
theorem gaussianTheta_eq_latticeTheta {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (δ : ℝ) :
    gaussianTheta L δ = latticeTheta L (δ / Real.pi) := by
  rw [gaussianTheta_def, latticeTheta_def]
  refine tsum_congr fun q ↦ ?_
  congr 1; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp

/-- `ZLattice.gaussianTheta` is always nonnegative. -/
theorem gaussianTheta_nonneg {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (δ : ℝ) :
    0 ≤ gaussianTheta L δ :=
  tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Isometric lattices have equal Gaussian theta functions at every parameter `δ`. -/
theorem IsIsometric.gaussianTheta_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {L : Submodule ℤ E} {M : Submodule ℤ F} (h : IsIsometric L M) (δ : ℝ) :
    gaussianTheta L δ = gaussianTheta M δ := by
  rw [gaussianTheta_eq_latticeTheta, gaussianTheta_eq_latticeTheta,
    ZLattice.IsIsometric.latticeTheta_eq h]

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For `δ > 0` and a discrete `ℤ`-submodule `L` of a finite-dimensional real normed space,
`1 ≤ gaussianTheta L δ`. -/
theorem one_le_gaussianTheta (L : Submodule ℤ E) [DiscreteTopology L] {δ : ℝ} (hδ : 0 < δ) :
    1 ≤ gaussianTheta L δ := by
  rw [gaussianTheta_eq_latticeTheta]; exact one_le_latticeTheta L (div_pos hδ Real.pi_pos)

/-- For `δ > 0` and a nontrivial discrete `ℤ`-submodule `L`, `1 < gaussianTheta L δ`. -/
theorem gaussianTheta_gt_one (L : Submodule ℤ E) [DiscreteTopology L] [Nontrivial L]
    {δ : ℝ} (hδ : 0 < δ) : 1 < gaussianTheta L δ := by
  rw [gaussianTheta_eq_latticeTheta]; exact latticeTheta_gt_one L (div_pos hδ Real.pi_pos)

end FiniteDimensional

section Poisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian Theta Poisson Summation**: for every full discrete lattice `L` in a
`d`-dimensional real inner product space and every `δ > 0`,
`θ_L(δ) = (covolume L)⁻¹ * (π / δ)^(d/2) * θ_{L^∨}(π² / δ)`. -/
theorem gaussianTheta_poisson (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {δ : ℝ} (hδ : 0 < δ) :
    gaussianTheta L δ =
      (covolume L)⁻¹ * (Real.pi / δ) ^ ((finrank ℝ E : ℝ) / 2) *
        gaussianTheta (dual L) (Real.pi ^ 2 / δ) := by
  have hb : (0 : ℝ) < (δ : ℂ).re := by simpa using hδ
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian hb
  let τ : ℂ := Complex.I * ((δ / Real.pi : ℝ) : ℂ)
  have hτ : 0 < τ.im := by simpa [τ] using div_pos hδ Real.pi_pos
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hg_eq : (g : E → ℂ) = fun x : E ↦
      Complex.exp ((Real.pi : ℂ) * Complex.I * (‖x‖ ^ 2 : ℝ) * τ) := by
    ext x; rw [SchwartzMap.gaussian_apply]; congr 1
    simp only [τ]; push_cast; field_simp [hpi]; rw [Complex.I_sq]; ring
  have hneg_inv_τ : (-1 / τ) = Complex.I * ((Real.pi / δ : ℝ) : ℂ) := by
    simp only [τ]; push_cast; field_simp [Complex.I_ne_zero, hpi, hδc]; rw [Complex.I_sq]
  have hpow_eq : (τ / Complex.I) ^ (-(finrank ℝ E : ℂ) / 2) =
      (((Real.pi / δ) ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
    have hpos : 0 ≤ δ / Real.pi := (div_pos hδ Real.pi_pos).le
    rw [show τ / Complex.I = ((δ / Real.pi : ℝ) : ℂ) by simp [τ, Complex.I_ne_zero],
      show -(finrank ℝ E : ℂ) / 2 = ((-(finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hpos]
    congr 1; rw [neg_div, Real.rpow_neg hpos, ← Real.inv_rpow hpos, inv_div]
  have hF (m : E) :
      𝓕 (g : E → ℂ) m = (((Real.pi / δ) ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        ((Real.exp (-(Real.pi ^ 2 / δ) * ‖m‖ ^ 2) : ℝ) : ℂ) := by
    rw [hg_eq, TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul hτ m, hpow_eq, hneg_inv_τ]
    congr 1; rw [Complex.ofReal_exp]; congr 1; push_cast
    rw [show (Real.pi : ℂ) * Complex.I * (‖m‖ : ℂ) ^ 2 * (Complex.I * ((Real.pi : ℂ) / (δ : ℂ))) =
        (Real.pi : ℂ) ^ 2 / (δ : ℂ) * (‖m‖ : ℂ) ^ 2 * Complex.I ^ 2 by ring, Complex.I_sq]; ring
  have hpoisson := SchwartzMap.tsum_eq_tsum_dual_fourier g L 0
  have hlhs : ∑' q : L, (g : E → ℂ) (0 + q) = (gaussianTheta L δ : ℂ) := by
    rw [gaussianTheta_def, Complex.ofReal_tsum]
    refine tsum_congr fun q ↦ ?_
    rw [zero_add, SchwartzMap.gaussian_apply, Complex.ofReal_exp]; congr 1; push_cast; ring
  have hrhs : (covolume L : ℂ)⁻¹ * ∑' m : dual L, 𝓕 (g : E → ℂ) m *
        Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : E), (m : E)⟫) =
      (((covolume L)⁻¹ * (Real.pi / δ) ^ ((finrank ℝ E : ℝ) / 2) *
          gaussianTheta (dual L) (Real.pi ^ 2 / δ) : ℝ) : ℂ) := by
    simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hF]
    rw [tsum_mul_left, ← Complex.ofReal_tsum, gaussianTheta_def]; push_cast; ring
  rw [hlhs, hrhs] at hpoisson
  exact Complex.ofReal_injective hpoisson

/-- **Lattice Theta Poisson Summation**: for every full discrete lattice `L` and `t > 0`,
`Θ_L(i t) = (covolume L)⁻¹ * t^(-d/2) * Θ_{L^∨}(i / t)`. -/
theorem latticeTheta_poisson (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {t : ℝ} (ht : 0 < t) :
    latticeTheta L t =
      (covolume L)⁻¹ * t ^ (-(finrank ℝ E : ℝ) / 2) * latticeTheta (dual L) t⁻¹ := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : latticeTheta L t = gaussianTheta L (Real.pi * t) := by
    rw [gaussianTheta_eq_latticeTheta, mul_div_cancel_left₀ _ hpi]
  have h2 : gaussianTheta (dual L) (Real.pi ^ 2 / (Real.pi * t)) = latticeTheta (dual L) t⁻¹ := by
    rw [gaussianTheta_eq_latticeTheta]; congr 1; field_simp [hpi]
  rw [h1, gaussianTheta_poisson L (mul_pos Real.pi_pos ht), h2]
  congr 2; rw [show Real.pi / (Real.pi * t) = t⁻¹ by field_simp [hpi],
    Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_div]

/-- At the self-dual threshold `δ = π`, `fccUnitLattice` and `bccUnitLattice` have identical
Gaussian theta values. -/
theorem gaussianTheta_fccUnitLattice_pi_eq_bccUnitLattice :
    gaussianTheta fccUnitLattice Real.pi = gaussianTheta bccUnitLattice Real.pi := by
  rw [gaussianTheta_poisson fccUnitLattice Real.pi_pos,
    isUnitCovolume_fccUnitLattice.covolume_eq_one, inv_one, div_self Real.pi_ne_zero,
    Real.one_rpow, one_mul, one_mul, dual_fccUnitLattice,
    show Real.pi ^ 2 / Real.pi = Real.pi by field_simp [Real.pi_ne_zero]]

end Poisson

end GaussianTheta

/-! ### Canonical open conjectures -/

section Conjectures

/-- **Cohn–Kumar Planar Universal Optimality Conjecture** (2007): for every completely monotone
function `f` on `(0, ∞)` such that `r ↦ f (r ^ 2)` has `2`-dimensional radial decay and every
unit-density periodic configuration `P` in `EuclideanSpace ℝ (Fin 2)`, `unitTriangularLattice`
minimizes `periodicEnergy (fun r ↦ f (r ^ 2)) P`, with equality (when `f` is not identically
zero on `(0, ∞)`) iff `P` is congruent to `unitTriangularLattice`. -/
def CohnKumarPlanarUniversalOptimality : Prop :=
  ∀ f : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi f → HasRadialDecay 2 (fun r ↦ f (r ^ 2)) →
    ∀ P : PeriodicConfig (EuclideanSpace ℝ (Fin 2)), IsUnitDensityPeriodic P →
      latticeEnergy (fun r ↦ f (r ^ 2)) unitTriangularLattice ≤
          periodicEnergy (fun r ↦ f (r ^ 2)) P ∧
        ((∃ u > 0, f u ≠ 0) →
          (periodicEnergy (fun r ↦ f (r ^ 2)) P =
            latticeEnergy (fun r ↦ f (r ^ 2)) unitTriangularLattice ↔
              PeriodicCongruent P unitTriangularLattice))

/-- Definitional expansion of `ZLattice.CohnKumarPlanarUniversalOptimality`. -/
theorem cohnKumarPlanarUniversalOptimality_def :
    CohnKumarPlanarUniversalOptimality ↔
      ∀ f : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi f → HasRadialDecay 2 (fun r ↦ f (r ^ 2)) →
        ∀ P : PeriodicConfig (EuclideanSpace ℝ (Fin 2)), IsUnitDensityPeriodic P →
          latticeEnergy (fun r ↦ f (r ^ 2)) unitTriangularLattice ≤
              periodicEnergy (fun r ↦ f (r ^ 2)) P ∧
            ((∃ u > 0, f u ≠ 0) →
              (periodicEnergy (fun r ↦ f (r ^ 2)) P =
                latticeEnergy (fun r ↦ f (r ^ 2)) unitTriangularLattice ↔
                  PeriodicCongruent P unitTriangularLattice)) :=
  Iff.rfl

/-- **Sarnak–Strömbergsson High-Exponent 3D Theta Conjecture** (2006): for every `δ > π` and
every unit-covolume lattice `L` in `EuclideanSpace ℝ (Fin 3)`, `gaussianTheta fccUnitLattice δ ≤
gaussianTheta L δ`, with equality only when `L` is isometric to `fccUnitLattice`. -/
def SarnakStrombergssonThetaHighConj : Prop :=
  ∀ δ > Real.pi, ∀ L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)), IsUnitCovolume L →
    gaussianTheta fccUnitLattice δ ≤ gaussianTheta L δ ∧
      (gaussianTheta L δ = gaussianTheta fccUnitLattice δ → IsIsometric L fccUnitLattice)

/-- Definitional expansion of `ZLattice.SarnakStrombergssonThetaHighConj`. -/
theorem sarnakStrombergssonThetaHighConj_def :
    SarnakStrombergssonThetaHighConj ↔
      ∀ δ > Real.pi, ∀ L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)), IsUnitCovolume L →
        gaussianTheta fccUnitLattice δ ≤ gaussianTheta L δ ∧
          (gaussianTheta L δ = gaussianTheta fccUnitLattice δ → IsIsometric L fccUnitLattice) :=
  Iff.rfl

/-- **Sarnak–Strömbergsson Low-Exponent 3D Theta Conjecture** (2006): for every `δ ∈ (0, π)` and
every unit-covolume lattice `L` in `EuclideanSpace ℝ (Fin 3)`, `gaussianTheta bccUnitLattice δ ≤
gaussianTheta L δ`, with equality only when `L` is isometric to `bccUnitLattice`. -/
def SarnakStrombergssonThetaLowConj : Prop :=
  ∀ δ ∈ Set.Ioo 0 Real.pi, ∀ L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)), IsUnitCovolume L →
    gaussianTheta bccUnitLattice δ ≤ gaussianTheta L δ ∧
      (gaussianTheta L δ = gaussianTheta bccUnitLattice δ → IsIsometric L bccUnitLattice)

/-- Definitional expansion of `ZLattice.SarnakStrombergssonThetaLowConj`. -/
theorem sarnakStrombergssonThetaLowConj_def :
    SarnakStrombergssonThetaLowConj ↔
      ∀ δ ∈ Set.Ioo 0 Real.pi, ∀ L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)), IsUnitCovolume L →
        gaussianTheta bccUnitLattice δ ≤ gaussianTheta L δ ∧
          (gaussianTheta L δ = gaussianTheta bccUnitLattice δ → IsIsometric L bccUnitLattice) :=
  Iff.rfl

/-- **Sarnak–Strömbergsson Threshold 3D Theta Conjecture** (2006): at `δ = π`, every
unit-covolume lattice `L` in `EuclideanSpace ℝ (Fin 3)` satisfies
`gaussianTheta fccUnitLattice π ≤ gaussianTheta L π`, with equality iff `L` is isometric to
`fccUnitLattice` or `bccUnitLattice`. -/
def SarnakStrombergssonThetaThresholdConj : Prop :=
  ∀ L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)), IsUnitCovolume L →
    gaussianTheta fccUnitLattice Real.pi ≤ gaussianTheta L Real.pi ∧
      (gaussianTheta L Real.pi = gaussianTheta fccUnitLattice Real.pi ↔
        IsIsometric L fccUnitLattice ∨ IsIsometric L bccUnitLattice)

/-- Definitional expansion of `ZLattice.SarnakStrombergssonThetaThresholdConj`. -/
theorem sarnakStrombergssonThetaThresholdConj_def :
    SarnakStrombergssonThetaThresholdConj ↔
      ∀ L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)), IsUnitCovolume L →
        gaussianTheta fccUnitLattice Real.pi ≤ gaussianTheta L Real.pi ∧
          (gaussianTheta L Real.pi = gaussianTheta fccUnitLattice Real.pi ↔
            IsIsometric L fccUnitLattice ∨ IsIsometric L bccUnitLattice) :=
  Iff.rfl

/-- **Bétermin Three-Dimensional Epstein Zeta Conjecture** (2019): for every `s > 3` and every
unit-covolume lattice `L` in `EuclideanSpace ℝ (Fin 3)`, `epsteinZeta fccUnitLattice s ≤
epsteinZeta L s`, with equality only when `L` is isometric to `fccUnitLattice`. -/
def BeterminThreeDimEpsteinConj : Prop :=
  ∀ s > (3 : ℝ), ∀ L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)), IsUnitCovolume L →
    epsteinZeta fccUnitLattice s ≤ epsteinZeta L s ∧
      (epsteinZeta L s = epsteinZeta fccUnitLattice s → IsIsometric L fccUnitLattice)

/-- Definitional expansion of `ZLattice.BeterminThreeDimEpsteinConj`. -/
theorem beterminThreeDimEpsteinConj_def :
    BeterminThreeDimEpsteinConj ↔
      ∀ s > (3 : ℝ), ∀ L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)), IsUnitCovolume L →
        epsteinZeta fccUnitLattice s ≤ epsteinZeta L s ∧
          (epsteinZeta L s = epsteinZeta fccUnitLattice s → IsIsometric L fccUnitLattice) :=
  Iff.rfl

private lemma gaussianTheta_poisson_unit_three
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))} (hL : IsUnitCovolume L) {δ : ℝ} (hδ : 0 < δ) :
    gaussianTheta L δ =
      (Real.pi / δ) ^ ((3 : ℝ) / 2) * gaussianTheta (dual L) (Real.pi ^ 2 / δ) := by
  have hd : DiscreteTopology L := hL.discreteTopology
  have hz : IsZLattice ℝ L := hL.isZLattice
  have h := gaussianTheta_poisson L hδ
  rwa [hL.covolume_eq_one, inv_one, one_mul, finrank_euclideanSpace_fin, Nat.cast_ofNat] at h

/-- **Poisson Dual Equivalence**: Sarnak–Strömbergsson's high-exponent theta conjecture for
`fccUnitLattice` (`δ > π`) is equivalent to the low-exponent theta conjecture for
`bccUnitLattice` (`δ ∈ (0, π)`). -/
theorem sarnakStrombergssonThetaHighConj_iff_low :
    SarnakStrombergssonThetaHighConj ↔ SarnakStrombergssonThetaLowConj := by
  rw [sarnakStrombergssonThetaHighConj_def, sarnakStrombergssonThetaLowConj_def]
  refine ⟨fun hHigh δ' hδ' L hL ↦ ?_, fun hLow δ hδ L hL ↦ ?_⟩
  · have hδ_gt : Real.pi < Real.pi ^ 2 / δ' := by
      rw [lt_div_iff₀ hδ'.1]; nlinarith [Real.pi_pos, hδ'.2]
    have hd : DiscreteTopology L := hL.discreteTopology
    have hz : IsZLattice ℝ L := hL.isZLattice
    have hspec := hHigh (Real.pi ^ 2 / δ') hδ_gt (dual L) hL.dual
    have hc_pos : 0 < (Real.pi / δ') ^ ((3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (div_pos Real.pi_pos hδ'.1) _
    rw [gaussianTheta_poisson_unit_three hL hδ'.1,
      gaussianTheta_poisson_unit_three isUnitCovolume_bccUnitLattice hδ'.1, dual_bccUnitLattice]
    exact ⟨mul_le_mul_of_nonneg_left hspec.1 hc_pos.le, fun heq ↦ isIsometric_dual_iff.mp
      (dual_bccUnitLattice.symm ▸ hspec.2 (mul_left_cancel₀ hc_pos.ne' heq))⟩
  · have hδ_pos : 0 < δ := Real.pi_pos.trans hδ
    have hδ'_mem : Real.pi ^ 2 / δ ∈ Set.Ioo 0 Real.pi :=
      ⟨div_pos (sq_pos_of_pos Real.pi_pos) hδ_pos,
        by rw [div_lt_iff₀ hδ_pos]; nlinarith [Real.pi_pos]⟩
    have hd : DiscreteTopology L := hL.discreteTopology
    have hz : IsZLattice ℝ L := hL.isZLattice
    have hspec := hLow (Real.pi ^ 2 / δ) hδ'_mem (dual L) hL.dual
    have hc_pos : 0 < (Real.pi / δ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (div_pos Real.pi_pos hδ_pos) _
    rw [gaussianTheta_poisson_unit_three hL hδ_pos,
      gaussianTheta_poisson_unit_three isUnitCovolume_fccUnitLattice hδ_pos, dual_fccUnitLattice]
    exact ⟨mul_le_mul_of_nonneg_left hspec.1 hc_pos.le, fun heq ↦ isIsometric_dual_iff.mp
      (dual_fccUnitLattice.symm ▸ hspec.2 (mul_left_cancel₀ hc_pos.ne' heq))⟩

/-! ### Conditional corollaries and multi-coset sanity witnesses -/

/-- Conditionally on `CohnKumarPlanarUniversalOptimality`, `unitTriangularLattice` minimizes
`periodicEpsteinZeta P s` for all `s > 2` across unit-density periodic configurations `P` in
`EuclideanSpace ℝ (Fin 2)`, with equality iff `P` is congruent to `unitTriangularLattice`. -/
theorem CohnKumarPlanarUniversalOptimality.le_periodicEpsteinZeta
    (hCK : CohnKumarPlanarUniversalOptimality) {s : ℝ} (hs : 2 < s)
    {P : PeriodicConfig (EuclideanSpace ℝ (Fin 2))} (hP : IsUnitDensityPeriodic P) :
    epsteinZeta unitTriangularLattice s ≤ periodicEpsteinZeta P s ∧
      (periodicEpsteinZeta P s = epsteinZeta unitTriangularLattice s ↔
        PeriodicCongruent P unitTriangularLattice) := by
  have hcm : TauCeti.IsCompletelyMonotoneOnIoi (fun u : ℝ ↦ u ^ (-s / 2)) := by
    simpa [neg_div] using TauCeti.isCompletelyMonotoneOnIoi_rpow_neg (by linarith : 0 ≤ s / 2)
  have hpow_nonneg {r : ℝ} (hr : 0 ≤ r) : (r ^ 2) ^ (-s / 2) = r ^ (-s) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; congr 1; norm_num; ring
  have hdec : HasRadialDecay 2 (fun r : ℝ ↦ (r ^ 2) ^ (-s / 2)) := by
    refine (HasRadialDecay.rpow_neg (d := 2) (by simpa using hs)).of_isBigO
      (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    rw [one_mul, hpow_nonneg (zero_le_one.trans hr)]
  have hspec := hCK (fun u : ℝ ↦ u ^ (-s / 2)) hcm hdec P hP
  have hE1 : latticeEnergy (fun r ↦ (r ^ 2) ^ (-s / 2)) unitTriangularLattice =
      epsteinZeta unitTriangularLattice s := by
    rw [epsteinZeta_def, latticeEnergy_def, latticeEnergy_def]
    exact tsum_congr fun q ↦ hpow_nonneg (norm_nonneg _)
  have hE2 : periodicEnergy (fun r ↦ (r ^ 2) ^ (-s / 2)) P = periodicEpsteinZeta P s := by
    rw [periodicEpsteinZeta_def, periodicEnergy_def, periodicEnergy_def]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      tsum_congr fun _ ↦ hpow_nonneg (norm_nonneg _)
  rw [hE1, hE2] at hspec; exact ⟨hspec.1, hspec.2 ⟨1, zero_lt_one, by norm_num⟩⟩

/-- Conditionally on `CohnKumarPlanarUniversalOptimality`, `unitTriangularLattice` minimizes
`gaussianTheta L δ` for every `δ > 0` among unit-covolume planar lattices `L`, with equality
iff `IsIsometric L unitTriangularLattice`. -/
theorem CohnKumarPlanarUniversalOptimality.le_gaussianTheta
    (hCK : CohnKumarPlanarUniversalOptimality) {δ : ℝ} (hδ : 0 < δ)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : IsUnitCovolume L) :
    gaussianTheta unitTriangularLattice δ ≤ gaussianTheta L δ ∧
      (gaussianTheta L δ = gaussianTheta unitTriangularLattice δ ↔
        IsIsometric L unitTriangularLattice) := by
  have hcm : TauCeti.IsCompletelyMonotoneOnIoi (fun u : ℝ ↦ Real.exp (-δ * u)) :=
    (TauCeti.isCompletelyMonotone_exp_neg_mul hδ.le).isCompletelyMonotoneOnIoi
  have hspec := hCK (fun u : ℝ ↦ Real.exp (-δ * u)) hcm (HasRadialDecay.exp_neg_mul_sq 2 hδ)
    (PeriodicConfig.ofLattice L) ((isUnitDensityPeriodic_ofLattice L).mpr hL)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hgt (M : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) [DiscreteTopology M] :
      gaussianTheta M δ = 1 + latticeEnergy (fun r ↦ Real.exp (-δ * r ^ 2)) M := by
    rw [gaussianTheta_eq_latticeTheta,
      latticeTheta_eq_one_add_latticeEnergy M (div_pos hδ Real.pi_pos)]
    congr 2; ext r; congr 1; field_simp
  have hd : DiscreteTopology L := hL.discreteTopology
  rw [periodicEnergy_ofLattice, periodicCongruent_ofLattice_iff] at hspec
  rw [hgt unitTriangularLattice, hgt L]
  have hne : ∃ u > (0 : ℝ), Real.exp (-δ * u) ≠ 0 := ⟨1, zero_lt_one, (Real.exp_pos _).ne'⟩
  exact ⟨by linarith [hspec.1], ⟨fun h ↦ (hspec.2 hne).mp (by linarith),
    fun h ↦ by linarith [(hspec.2 hne).mpr h]⟩⟩

/-- Conditionally on `SarnakStrombergssonThetaThresholdConj`, `stdUnitLattice 3` has strictly
larger Gaussian theta value at `δ = π` than `fccUnitLattice`. -/
theorem SarnakStrombergssonThetaThresholdConj.lt_stdUnitLattice
    (hSS : SarnakStrombergssonThetaThresholdConj) :
    gaussianTheta fccUnitLattice Real.pi < gaussianTheta (stdUnitLattice 3) Real.pi := by
  obtain ⟨hle, heq_iff⟩ := hSS (stdUnitLattice 3) (isUnitCovolume_stdUnitLattice 3)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rcases heq_iff.mp heq.symm with h1 | h2
  · exact not_isIsometric_fccUnitLattice_stdUnitLattice h1.symm
  · exact not_isIsometric_bccUnitLattice_stdUnitLattice h2.symm

private noncomputable def twoCosetBaseBasis : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  basisOfLinearIndependentOfCardEqFinrank (b := ![!₂[(2 : ℝ), 0], !₂[0, 1]]) (by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 : c 0 * 2 = 0 := by
      simpa [Fin.sum_univ_two] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 : c 1 = 0 := by
      simpa [Fin.sum_univ_two] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    fin_cases i <;> dsimp <;> linarith) (by simp)

private lemma covolume_twoCosetBase :
    covolume (Submodule.span ℤ (Set.range twoCosetBaseBasis)) = 2 := by
  have hsq : covolume (Submodule.span ℤ (Set.range twoCosetBaseBasis)) ^ 2 = 4 := by
    rw [covolume_span_sq_eq_det_gram, Matrix.det_fin_two]
    simp [Matrix.gram_apply, twoCosetBaseBasis, PiLp.inner_apply, Fin.sum_univ_two,
      EuclideanSpace.real_norm_sq_eq]; norm_num
  nlinarith [covolume_pos (Submodule.span ℤ (Set.range twoCosetBaseBasis)) volume]

private lemma exists_firstCoord_twoCosetBase {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Submodule.span ℤ (Set.range twoCosetBaseBasis)) : ∃ m : ℤ, x 0 = 2 * m := by
  refine Submodule.span_induction (fun y hy ↦ ?_) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, by simp [hm, hn]; ring⟩)
    (fun c _ _ ⟨m, hm⟩ ↦ ⟨c * m, by simp [hm]; ring⟩) hx
  rcases hy with ⟨i, rfl⟩
  fin_cases i <;> [exact ⟨1, by simp [twoCosetBaseBasis]⟩; exact ⟨0, by simp [twoCosetBaseBasis]⟩]

/-- A non-trivial `2`-coset unit-density periodic configuration on `2ℤ × ℤ` with offsets
`{0, (1/3, 0)}`, verified not congruent to `unitTriangularLattice`. -/
theorem exists_twoCoset_isUnitDensityPeriodic_witness :
    ∃ P : PeriodicConfig (EuclideanSpace ℝ (Fin 2)),
      IsUnitDensityPeriodic P ∧ P.offsets.card = 2 ∧
      ¬ PeriodicCongruent P unitTriangularLattice := by
  classical
  let a : EuclideanSpace ℝ (Fin 2) := !₂[1 / 3, 0]
  let P : PeriodicConfig _ := ⟨Submodule.span ℤ (Set.range twoCosetBaseBasis), {0, a}⟩
  have ha_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ a := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [a] at h0
  have hnot_a : a ∉ Submodule.span ℤ (Set.range twoCosetBaseBasis) := fun h ↦ by
    obtain ⟨m, hm⟩ := exists_firstCoord_twoCosetBase h
    have h0 : a 0 = 1 / 3 := by simp [a]
    have : (6 : ℤ) * m = 1 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
    omega
  have hcard : P.offsets.card = 2 := Finset.card_pair ha_ne
  refine ⟨P, ⟨inferInstance, IsZLattice.span_top, ⟨0, by simp [P]⟩, fun x hx y hy hxy ↦ ?_,
      by rw [hcard]; exact covolume_twoCosetBase.symm⟩, hcard, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> try rfl
    · exact absurd (by simpa [P] using neg_mem hxy) hnot_a
    · exact absurd (by simpa [P] using hxy) hnot_a
  · have hmem (u : EuclideanSpace ℝ (Fin 2)) (hu : u ∈ P.offsets) : φ u ∈ unitTriangularLattice :=
      SetLike.mem_coe.mp (hφ ▸ ⟨u, PeriodicConfig.mem_points_of_mem_offsets hu, rfl⟩)
    have hlb := two_div_sqrt_three_le_norm_sq_of_mem_unitTriangularLattice
      (sub_mem (hmem a (by simp [P])) (hmem 0 (by simp [P])))
      fun h0 ↦ ha_ne (φ.injective (sub_eq_zero.mp h0).symm)
    have hnorm : ‖φ a - φ 0‖ ^ 2 = 1 / 9 := by
      rw [← dist_eq_norm, φ.dist_eq, dist_zero_right, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]; simp [a]; norm_num
    rw [hnorm, div_le_div_iff₀ (by norm_num) (by positivity)] at hlb
    have hs3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

end Conjectures
end ZLattice
end
