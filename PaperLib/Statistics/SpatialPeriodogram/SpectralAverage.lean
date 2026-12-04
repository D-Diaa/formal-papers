module

public import PaperLib.Statistics.SpatialPeriodogram.PeriodogramVariance

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.GDelta.MetrizableSpace
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Spatial Spectral Averages, Multidimensional Fourier-Grid Riemann Sums, and Fourth-Order Cumulants

This module develops domain-agnostic reusable infrastructure on `[Fintype d]` for discrete spatial
spectral averages and fourth-order stationary spatial random fields:

1. **Standard centered Fourier grid and multidimensional Riemann sums** (`UnitAddTorus`):
   the centered integer DFT grid `stdFourierGrid N`, its nonzero puncture `stdFourierGridNonzero N`,
   the canonical torus-to-cube chart `torusToPiCube` onto `(-π, π]^d ⊆ [-π, π]^d`, exact bijection
   with `∀ i, ZMod (N i)`, and dominated-convergence Riemann sum limits
   `tendsto_stdFourierGrid_riemannSum`, `tendsto_stdFourierGridNonzero_riemannSum`, and
   `tendsto_piFreq_nonzero_riemannSum` for all bounded, almost-everywhere continuous integrands.

## Main declarations

* `UnitAddTorus.stdFourierGrid`, `UnitAddTorus.stdFourierGridNonzero`,
  `UnitAddTorus.stdFourierFreq`, `UnitAddTorus.piFreq`, `UnitAddTorus.piCube`,
  `UnitAddTorus.torusToPiCube`, `UnitAddTorus.card_stdFourierGrid`,
  `UnitAddTorus.card_stdFourierGridNonzero`, `UnitAddTorus.sum_stdFourierGrid_eq_sum_zmod`,
  `UnitAddTorus.sum_stdFourierGridNonzero_eq_sum_zmod_erase`,
  `UnitAddTorus.tendsto_stdFourierGrid_riemannSum`,
  `UnitAddTorus.tendsto_stdFourierGridNonzero_riemannSum`,
  `UnitAddTorus.setIntegral_piCube_eq_torus`,
  `UnitAddTorus.tendsto_piFreq_nonzero_riemannSum`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Finset ProbabilityTheory Topology

namespace UnitAddTorus

/-! ### 1. Centered Fourier grid, torus-to-cube chart, and multidimensional Riemann sums -/

section FrequencyMaps

variable {d : Type*}

/-- **Torus frequency** `(j i / N i) mod 1` on `UnitAddTorus d` for an integer frequency index `j`.
-/
def stdFourierFreq (N : d → ℕ) (j : d → ℤ) : UnitAddTorus d :=
  fun i ↦ ((j i : ℝ) / (N i : ℝ) : UnitAddCircle)

/-- Definitional unfolding of `stdFourierFreq`. -/
theorem stdFourierFreq_def (N : d → ℕ) (j : d → ℤ) :
    stdFourierFreq N j = fun i ↦ ((j i : ℝ) / (N i : ℝ) : UnitAddCircle) := by rfl

/-- Coordinatewise evaluation of `stdFourierFreq`. -/
@[simp, grind =]
theorem stdFourierFreq_apply (N : d → ℕ) (j : d → ℤ) (i : d) :
    stdFourierFreq N j i = ((j i : ℝ) / (N i : ℝ) : UnitAddCircle) := by rfl

/-- Zero index maps to the zero torus frequency. -/
@[simp, grind =]
theorem stdFourierFreq_zero (N : d → ℕ) : stdFourierFreq N 0 = 0 := by
  ext i; simp [stdFourierFreq_apply]

/-- Negation equivariance of `stdFourierFreq`. -/
@[simp, grind =]
theorem stdFourierFreq_neg (N : d → ℕ) (j : d → ℤ) :
    stdFourierFreq N (-j) = -stdFourierFreq N j := by
  ext i
  simp only [stdFourierFreq_apply, Pi.neg_apply, Int.cast_neg, neg_div, QuotientAddGroup.mk_neg]

/-- **Angular Fourier frequency** `ω_{j, N} = (2π j_i / N_i)_i ∈ d → ℝ`. -/
def piFreq (N : d → ℕ) (j : d → ℤ) : d → ℝ :=
  fun i ↦ 2 * Real.pi * (j i : ℝ) / (N i : ℝ)

/-- Definitional unfolding of `piFreq`. -/
theorem piFreq_def (N : d → ℕ) (j : d → ℤ) :
    piFreq N j = fun i ↦ 2 * Real.pi * (j i : ℝ) / (N i : ℝ) := by rfl

/-- Coordinatewise evaluation of `piFreq`. -/
@[simp, grind =]
theorem piFreq_apply (N : d → ℕ) (j : d → ℤ) (i : d) :
    piFreq N j i = 2 * Real.pi * (j i : ℝ) / (N i : ℝ) := by rfl

/-- Negation equivariance of `piFreq`. -/
@[simp, grind =]
theorem piFreq_neg (N : d → ℕ) (j : d → ℤ) : piFreq N (-j) = -piFreq N j := by
  ext i; simp [piFreq_apply]; ring

/-- Closed angular frequency hypercube `[-π, π]^d ⊆ d → ℝ`. -/
def piCube (d : Type*) : Set (d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (-Real.pi) Real.pi

/-- Definitional unfolding of `piCube`. -/
theorem piCube_def (d : Type*) :
    piCube d = Set.pi Set.univ fun _ ↦ Set.Icc (-Real.pi) Real.pi := by rfl

/-- Membership characterization for `piCube d`. -/
@[simp, grind =]
theorem mem_piCube {ω : d → ℝ} : ω ∈ piCube d ↔ ∀ i, -Real.pi ≤ ω i ∧ ω i ≤ Real.pi := by
  rw [piCube_def, Set.mem_univ_pi]
  simp only [Set.mem_Icc]

/-- Canonical chart `UnitAddTorus d → (-π, π]^d ⊆ d → ℝ` sending each coordinate via
`2π * equivIoc 1 (-1/2)`. -/
def torusToPiCube (x : UnitAddTorus d) : d → ℝ :=
  fun i ↦ 2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (x i) : ℝ)

/-- Definitional unfolding of `torusToPiCube`. -/
theorem torusToPiCube_def (x : UnitAddTorus d) :
    torusToPiCube x = fun i ↦ 2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (x i) : ℝ) := by
  rfl

/-- Every point of `UnitAddTorus d` maps into `(-π, π]^d ⊆ piCube d` under `torusToPiCube`. -/
theorem torusToPiCube_mem_piCube (x : UnitAddTorus d) : torusToPiCube x ∈ piCube d := by
  rw [mem_piCube]
  intro i
  have hmem := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (x i)).2
  simp only [Set.mem_Ioc] at hmem
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor <;> dsimp only [torusToPiCube] <;> nlinarith

private lemma stdFourierFreq_eq_fourierGridFreq_intCast {N : d → ℕ} [∀ i, NeZero (N i)]
    (j : d → ℤ) :
    stdFourierFreq N j = fourierGridFreq N (fun i ↦ (j i : ZMod (N i))) := by
  ext i
  simp only [stdFourierFreq_apply, fourierGridFreq_apply]
  have hNi : (N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N i))
  have hdiv : ((N i : ℤ) : ℤ) ∣ j i - (((j i : ZMod (N i)).val : ℕ) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨q, hq⟩ := hdiv
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  refine ⟨q, ?_⟩
  have hqr : (j i : ℝ) - (((j i : ZMod (N i)).val : ℕ) : ℝ) = (N i : ℝ) * (q : ℝ) := by
    exact_mod_cast hq
  simp only [zsmul_eq_mul, mul_one]
  field_simp [hNi]
  linarith

private def gridSnap (N : d → ℕ) (x : UnitAddTorus d) : UnitAddTorus d :=
  fun i ↦ ((⌊(N i : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 (x i) : ℝ)⌋ : ℝ) / (N i : ℝ) : UnitAddCircle)

private lemma gridSnap_tendsto (x : UnitAddTorus d) :
    Tendsto (fun N : d → ℕ ↦ gridSnap N x) (Filter.pi fun _ ↦ atTop) (nhds x) := by
  rw [tendsto_pi_nhds]
  intro i
  set u : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (x i) : ℝ)
  have hu_coe : (u : UnitAddCircle) = x i := AddCircle.coe_equivIco
  have hreal : Tendsto (fun n : ℕ ↦ ((⌊(n : ℝ) * u⌋ : ℝ) / (n : ℝ))) atTop (nhds u) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt ε⁻¹
    refine ⟨max M 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hfl1 : (⌊(n : ℝ) * u⌋ : ℝ) ≤ (n : ℝ) * u := Int.floor_le _
    have hfl2 : (n : ℝ) * u - 1 < (⌊(n : ℝ) * u⌋ : ℝ) := by
      linarith [Int.lt_floor_add_one ((n : ℝ) * u)]
    rw [Real.dist_eq, abs_lt]
    have h1 : (n : ℝ)⁻¹ < ε := by
      rw [inv_lt_comm₀ hn_pos hε]
      exact hM.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
    have hlo : -((n : ℝ)⁻¹) < (⌊(n : ℝ) * u⌋ : ℝ) / (n : ℝ) - u := by
      have hdiv : ((n : ℝ) * u - 1) / (n : ℝ) < (⌊(n : ℝ) * u⌋ : ℝ) / (n : ℝ) :=
        div_lt_div_of_pos_right hfl2 hn_pos
      have hrew : ((n : ℝ) * u - 1) / (n : ℝ) = u - (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
      linarith
    have hhi : (⌊(n : ℝ) * u⌋ : ℝ) / (n : ℝ) - u ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hn_pos]; linarith
    exact ⟨by linarith, by linarith⟩
  have hpi_i : Tendsto (fun N : d → ℕ ↦ N i) (Filter.pi fun _ ↦ atTop) atTop :=
    tendsto_pi.mp tendsto_id i
  have hcomp := ((AddCircle.continuous_mk' (1 : ℝ)).tendsto u).comp (hreal.comp hpi_i)
  change Tendsto (fun N : d → ℕ ↦
    ((⌊(N i : ℝ) * u⌋ : ℝ) / (N i : ℝ) : UnitAddCircle)) (Filter.pi fun _ ↦ atTop) (nhds (x i))
  simpa only [Function.comp_def, QuotientAddGroup.mk'_apply, hu_coe] using hcomp

private lemma measurableEmbedding_torusToPiCube [Countable d] :
    MeasurableEmbedding (torusToPiCube (d := d)) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let α : UnitAddTorus d → (d → ℝ) := fun x i ↦ (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (x i) : ℝ)
  have hα_meas : Measurable α := measurable_pi_iff.mpr fun i ↦
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2)).measurable).comp
      (measurable_pi_apply i)
  have hα_emb : MeasurableEmbedding α := by
    refine ⟨?_, hα_meas, ?_⟩
    · intro x y hxy
      ext i
      have hi : (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (x i) : ℝ) =
          (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (y i) : ℝ) := congr_fun hxy i
      exact (AddCircle.equivIoc (1 : ℝ) (-1 / 2)).injective (Subtype.ext hi)
    · intro s hs
      let e : UnitAddTorus d ≃ᵐ (d → Set.Ioc (-1 / 2 : ℝ) ((-1 / 2) + 1)) :=
        MeasurableEquiv.piCongrRight fun _ ↦ AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2)
      let s₀ : Set (d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2) + 1)
      have hs₀ : MeasurableSet s₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
      let eqv : (d → Set.Ioc (-1 / 2 : ℝ) ((-1 / 2) + 1)) ≃ᵐ s₀ :=
        { toFun := fun f ↦ ⟨fun i ↦ (f i : ℝ), fun i _ ↦ (f i).2⟩
          invFun := fun u i ↦ ⟨u.1 i, u.2 i (Set.mem_univ i)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          measurable_toFun := Measurable.subtype_mk
            (measurable_pi_iff.mpr fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i))
          measurable_invFun := measurable_pi_iff.mpr fun i ↦
            Measurable.subtype_mk ((measurable_pi_apply i).comp measurable_subtype_coe) }
      have hsub_emb : MeasurableEmbedding (fun f : d → Set.Ioc (-1 / 2 : ℝ) ((-1 / 2) + 1) ↦
          fun i ↦ (f i : ℝ)) :=
        (MeasurableEmbedding.subtype_coe hs₀).comp eqv.measurableEmbedding
      exact (hsub_emb.comp e.measurableEmbedding).measurableSet_image.mpr hs
  let sc : (d → ℝ) ≃ᵐ (d → ℝ) :=
    { toFun := fun u i ↦ 2 * Real.pi * u i
      invFun := fun u i ↦ (2 * Real.pi)⁻¹ * u i
      left_inv := fun u ↦ funext fun i ↦ by field_simp [h2pi_pos.ne']
      right_inv := fun u ↦ funext fun i ↦ by field_simp [h2pi_pos.ne']
      measurable_toFun := measurable_pi_iff.mpr fun i ↦
        (measurable_const_mul _).comp (measurable_pi_apply i)
      measurable_invFun := measurable_pi_iff.mpr fun i ↦
        (measurable_const_mul _).comp (measurable_pi_apply i) }
  exact sc.measurableEmbedding.comp hα_emb

end FrequencyMaps

section CenteredFourierGrid

variable {d : Type*} [Fintype d]

/-- **Standard centered DFT index grid**
`∏ i, {-⌊(N i - 1)/2⌋, ..., ⌊N i / 2⌋} ⊆ d → ℤ`. For `∀ i, 0 < N i`, this grid has cardinality
`∏ i, N i` and maps bijectively modulo `N` onto `∀ i, ZMod (N i)`. -/
def stdFourierGrid (N : d → ℕ) : Finset (d → ℤ) := by
  classical
  exact Fintype.piFinset fun i ↦
    Finset.Icc (-(((N i - 1) / 2 : ℕ) : ℤ)) (((N i / 2 : ℕ) : ℤ))

/-- Definitional unfolding of `stdFourierGrid`. -/
theorem stdFourierGrid_def [DecidableEq d] (N : d → ℕ) :
    stdFourierGrid N = Fintype.piFinset fun i ↦
      Finset.Icc (-(((N i - 1) / 2 : ℕ) : ℤ)) (((N i / 2 : ℕ) : ℤ)) := by
  dsimp only [stdFourierGrid]; ext j; simp

/-- Membership characterization for `stdFourierGrid N`. -/
@[simp, grind =]
theorem mem_stdFourierGrid {N : d → ℕ} {j : d → ℤ} :
    j ∈ stdFourierGrid N ↔
      ∀ i, -(((N i - 1) / 2 : ℕ) : ℤ) ≤ j i ∧ j i ≤ (((N i / 2 : ℕ) : ℤ)) := by
  classical rw [stdFourierGrid_def]; simp

/-- The zero vector belongs to `stdFourierGrid N` for every `N`. -/
theorem zero_mem_stdFourierGrid (N : d → ℕ) : (0 : d → ℤ) ∈ stdFourierGrid N := by
  rw [mem_stdFourierGrid]
  intro i
  simp only [Pi.zero_apply]
  exact ⟨by omega, by omega⟩

/-- Cardinality of `stdFourierGrid N` equals `∏ i, N i` whenever every `N i` is positive. -/
theorem card_stdFourierGrid {N : d → ℕ} (hN : ∀ i, 0 < N i) :
    #(stdFourierGrid N) = ∏ i : d, N i := by
  classical
  rw [stdFourierGrid_def, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Int.card_Icc]
  have hi := hN i
  omega

/-- **Nonzero standard centered DFT index grid** `stdFourierGrid N \ {0}`. -/
def stdFourierGridNonzero (N : d → ℕ) : Finset (d → ℤ) := by
  classical exact (stdFourierGrid N).erase 0

/-- Definitional unfolding of `stdFourierGridNonzero`. -/
theorem stdFourierGridNonzero_def (N : d → ℕ) :
    stdFourierGridNonzero N = (stdFourierGrid N).erase 0 := by
  classical rfl

/-- Membership characterization for `stdFourierGridNonzero N`. -/
@[simp, grind =]
theorem mem_stdFourierGridNonzero {N : d → ℕ} {j : d → ℤ} :
    j ∈ stdFourierGridNonzero N ↔ j ≠ 0 ∧ j ∈ stdFourierGrid N := by
  classical rw [stdFourierGridNonzero_def, Finset.mem_erase]

/-- Cardinality of `stdFourierGridNonzero N` equals `(∏ i, N i) - 1` when every `N i > 0`. -/
theorem card_stdFourierGridNonzero {N : d → ℕ} (hN : ∀ i, 0 < N i) :
    #(stdFourierGridNonzero N) = (∏ i : d, N i) - 1 := by
  classical
  rw [stdFourierGridNonzero_def, Finset.card_erase_of_mem (zero_mem_stdFourierGrid N),
    card_stdFourierGrid hN]

/-- On `stdFourierGrid N` (with `∀ i, 0 < N i`), `torusToPiCube (stdFourierFreq N j) = piFreq N j`
holds identically. -/
theorem torusToPiCube_stdFourierFreq {N : d → ℕ} (hN : ∀ i, 0 < N i) {j : d → ℤ}
    (hj : j ∈ stdFourierGrid N) :
    torusToPiCube (stdFourierFreq N j) = piFreq N j := by
  ext i
  have hji := mem_stdFourierGrid.mp hj i
  have hNi : (0 : ℝ) < N i := Nat.cast_pos.mpr (hN i)
  have hmem : (j i : ℝ) / (N i : ℝ) ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) := by
    have h1 : (2 : ℤ) * (((N i - 1) / 2 : ℕ) : ℤ) < (N i : ℤ) := by have := hN i; omega
    have h2 : (2 : ℤ) * (((N i / 2 : ℕ) : ℤ)) ≤ (N i : ℤ) := by omega
    have h1r : (2 : ℝ) * (((N i - 1) / 2 : ℕ) : ℝ) < (N i : ℝ) := by exact_mod_cast h1
    have h2r : (2 : ℝ) * (((N i / 2 : ℕ) : ℝ)) ≤ (N i : ℝ) := by exact_mod_cast h2
    have hjlo : -(((N i - 1) / 2 : ℕ) : ℝ) ≤ (j i : ℝ) := by
      have h : ((-(((N i - 1) / 2 : ℕ) : ℤ) : ℤ) : ℝ) ≤ (j i : ℝ) := Int.cast_le.mpr hji.1
      rw [Int.cast_neg, Int.cast_natCast] at h; exact h
    have hjhi : (j i : ℝ) ≤ (((N i / 2 : ℕ) : ℝ)) := by
      have h : (j i : ℝ) ≤ ((((N i / 2 : ℕ) : ℤ)) : ℝ) := Int.cast_le.mpr hji.2
      rw [Int.cast_natCast] at h; exact h
    rw [Set.mem_Ioc, div_le_iff₀ hNi, lt_div_iff₀ hNi]
    constructor <;> linarith
  simp only [torusToPiCube_def, stdFourierFreq_apply, piFreq_apply,
    AddCircle.equivIoc_coe_of_mem hmem]
  ring

/-- Every standard centered Fourier frequency lies in `piCube d`. -/
theorem piFreq_mem_piCube {N : d → ℕ} (hN : ∀ i, 0 < N i) {j : d → ℤ}
    (hj : j ∈ stdFourierGrid N) : piFreq N j ∈ piCube d := by
  rw [← torusToPiCube_stdFourierFreq hN hj]
  exact torusToPiCube_mem_piCube _

private lemma toGrid_left_inv {N : d → ℕ} [∀ i, NeZero (N i)] {j : d → ℤ}
    (hj : j ∈ stdFourierGrid N) (i : d) :
    (if (j i : ZMod (N i)).val ≤ N i / 2 then ((j i : ZMod (N i)).val : ℤ)
      else ((j i : ZMod (N i)).val : ℤ) - (N i : ℤ)) = j i := by
  have hji := mem_stdFourierGrid.mp hj i
  have hpos : 0 < N i := NeZero.pos (N i)
  by_cases hnn : 0 ≤ j i
  · have hcast : (j i : ZMod (N i)) = ((j i).toNat : ZMod (N i)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    have hval : (j i : ZMod (N i)).val = (j i).toNat := by
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [ite_eq_left (by omega)]
    omega
  · push Not at hnn
    have hpos' : 0 ≤ j i + (N i : ℤ) := by omega
    have hcast : ((j i : ZMod (N i))) = (((j i + (N i : ℤ)).toNat : ℕ) : ZMod (N i)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos', Int.cast_add, Int.cast_natCast,
        ZMod.natCast_self, add_zero]
    have hval : (j i : ZMod (N i)).val = (j i + (N i : ℤ)).toNat := by
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [ite_eq_right (by omega)]
    omega

/-- Reindexing any sum over `stdFourierGrid N` to a sum over `∀ i, ZMod (N i)` via residue reduction
modulo `N`. -/
theorem sum_stdFourierGrid_eq_sum_zmod [DecidableEq d] {M : Type*} [AddCommMonoid M] {N : d → ℕ}
    [∀ i, NeZero (N i)] (f : UnitAddTorus d → M) :
    ∑ j ∈ stdFourierGrid N, f (stdFourierFreq N j) =
      ∑ m : (∀ i, ZMod (N i)), f (fourierGridFreq N m) := by
  let toGrid : (∀ i, ZMod (N i)) → (d → ℤ) := fun m i ↦
    if (m i).val ≤ N i / 2 then ((m i).val : ℤ) else ((m i).val : ℤ) - (N i : ℤ)
  refine Finset.sum_nbij' (fun j i ↦ (j i : ZMod (N i))) toGrid ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro m _
    rw [mem_stdFourierGrid]
    intro i
    have hlt := ZMod.val_lt (m i)
    have hpos : 0 < N i := NeZero.pos (N i)
    dsimp only [toGrid]
    split_ifs <;> omega
  · intro j hj
    ext i
    exact toGrid_left_inv hj i
  · intro m _
    ext i
    dsimp only [toGrid]
    split_ifs <;> simp
  · intro j _
    rw [stdFourierFreq_eq_fourierGridFreq_intCast]

/-- Reindexing a sum over `stdFourierGridNonzero N` to `m ≠ 0` in `∀ i, ZMod (N i)`. -/
theorem sum_stdFourierGridNonzero_eq_sum_zmod_erase [DecidableEq d] {M : Type*} [AddCommMonoid M]
    {N : d → ℕ} [∀ i, NeZero (N i)] (f : UnitAddTorus d → M) :
    ∑ j ∈ stdFourierGridNonzero N, f (stdFourierFreq N j) =
      ∑ m ∈ (Finset.univ : Finset (∀ i, ZMod (N i))).erase 0, f (fourierGridFreq N m) := by
  classical
  let toGrid : (∀ i, ZMod (N i)) → (d → ℤ) := fun m i ↦
    if (m i).val ≤ N i / 2 then ((m i).val : ℤ) else ((m i).val : ℤ) - (N i : ℤ)
  have hzero_inv (j : d → ℤ) (hj : j ∈ stdFourierGrid N) :
      (fun i ↦ (j i : ZMod (N i))) = 0 ↔ j = 0 := by
    constructor
    · intro hz
      ext i
      have hji := mem_stdFourierGrid.mp hj i
      have hpos : 0 < N i := NeZero.pos (N i)
      have hzi : (j i : ZMod (N i)) = 0 := congr_fun hz i
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzi
      by_contra hne
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hzi)
      omega
    · rintro rfl; ext i; simp
  refine Finset.sum_nbij' (fun j i ↦ (j i : ZMod (N i))) toGrid ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_stdFourierGridNonzero] at hj
    exact Finset.mem_erase.mpr ⟨mt (hzero_inv j hj.2).mp hj.1, Finset.mem_univ _⟩
  · intro m hm
    rw [Finset.mem_erase] at hm
    rw [mem_stdFourierGridNonzero]
    have hmem : toGrid m ∈ stdFourierGrid N := by
      rw [mem_stdFourierGrid]; intro i
      have hlt := ZMod.val_lt (m i); have hpos : 0 < N i := NeZero.pos (N i)
      dsimp only [toGrid]; split_ifs <;> omega
    refine ⟨?_, hmem⟩
    intro h0
    apply hm.1
    ext i
    have h0i : toGrid m i = 0 := congr_fun h0 i
    have hlt := ZMod.val_lt (m i)
    dsimp only [toGrid] at h0i
    split_ifs at h0i
    · have : (m i).val = 0 := by omega
      exact (ZMod.val_eq_zero _).mp this
    · omega
  · intro j hj
    ext i
    exact toGrid_left_inv (mem_stdFourierGridNonzero.mp hj).2 i
  · intro m _
    ext i; dsimp only [toGrid]; split_ifs <;> simp
  · intro j _
    rw [stdFourierFreq_eq_fourierGridFreq_intCast]

private lemma integral_gridSnap_eq_average [DecidableEq d] {N : d → ℕ} [∀ i, NeZero (N i)]
    (g : UnitAddTorus d → ℝ) :
    AEStronglyMeasurable (fun x ↦ g (gridSnap N x)) volume ∧
      ∫ x : UnitAddTorus d, g (gridSnap N x) =
        (∏ i : d, (N i : ℝ))⁻¹ *
          ∑ m : (∀ i, ZMod (N i)), g (fourierGridFreq N m) := by
  have hN : ∀ i, 0 < N i := fun i ↦ NeZero.pos (N i)
  let φ : UnitAddTorus d → (d → ℝ) := fun x i ↦ (AddCircle.equivIco (1 : ℝ) 0 (x i) : ℝ)
  have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun i ↦
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable).comp
      (measurable_pi_apply i)
  have hφ_map : Measure.map φ (volume : Measure (UnitAddTorus d)) =
      Measure.pi fun _ : d ↦ (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1) := by
    have hvol : (volume : Measure (UnitAddTorus d)) =
        Measure.pi fun _ : d ↦ (volume : Measure UnitAddCircle) := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
      congr 1; funext _; simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [hvol]
    have hmp : Measure.map φ (Measure.pi fun _ : d ↦ (volume : Measure UnitAddCircle)) =
        Measure.pi fun _ : d ↦ Measure.map
          (fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ))
          (volume : Measure UnitAddCircle) :=
      Measure.pi_map_pi (μ := fun _ : d ↦ (volume : Measure UnitAddCircle))
        (f := fun _ : d ↦ fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ))
        fun _ ↦ (measurable_subtype_coe.comp
          (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable).aemeasurable
    rw [hmp]
    congr 1; funext _
    simpa [zero_add] using AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) 0
  let cell (m : ∀ i, ZMod (N i)) : Set (d → ℝ) :=
    Set.pi Set.univ fun i ↦
      Set.Ico (((m i).val : ℝ) / (N i : ℝ)) ((((m i).val + 1 : ℕ) : ℝ) / (N i : ℝ))
  have hcell_meas (m : ∀ i, ZMod (N i)) : MeasurableSet (cell m) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hcell_vol (m : ∀ i, ZMod (N i)) :
      (Measure.pi fun _ : d ↦ (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)) (cell m) =
        ENNReal.ofReal ((∏ i : d, (N i : ℝ))⁻¹) := by
    rw [Measure.pi_pi]
    have hcoord (i : d) :
        ((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1))
          (Set.Ico (((m i).val : ℝ) / (N i : ℝ)) ((((m i).val + 1 : ℕ) : ℝ) / (N i : ℝ))) =
          ENNReal.ofReal ((N i : ℝ)⁻¹) := by
      have hNi : (0 : ℝ) < N i := Nat.cast_pos.mpr (hN i)
      have hsub : Set.Ico (((m i).val : ℝ) / (N i : ℝ)) ((((m i).val + 1 : ℕ) : ℝ) / (N i : ℝ)) ⊆
          Ico (0 : ℝ) 1 := by
        intro t ht
        refine ⟨le_trans (by positivity) ht.1, ht.2.trans_le ?_⟩
        rw [div_le_one hNi]
        exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt (m i))
      rw [Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hsub, Real.volume_Ico]
      congr 1
      push_cast
      field_simp [hNi.ne']
      ring
    simp_rw [hcoord, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)),
      Finset.prod_inv_distrib]
  let h : (d → ℝ) → ℝ := fun u ↦
    ∑ m : (∀ i, ZMod (N i)), (cell m).indicator (fun _ ↦ g (fourierGridFreq N m)) u
  have hh_meas : Measurable h :=
    Finset.measurable_sum _ fun m _ ↦ measurable_const.indicator (hcell_meas m)
  have hcomp_eq : ∀ x : UnitAddTorus d, g (gridSnap N x) = h (φ x) := by
    intro x
    let m₀ : ∀ i, ZMod (N i) := fun i ↦
      (⌊(N i : ℝ) * (φ x i)⌋.toNat : ZMod (N i))
    have hm₀_val (i : d) : (m₀ i).val = ⌊(N i : ℝ) * (φ x i)⌋.toNat := by
      have hmem := (AddCircle.equivIco (1 : ℝ) 0 (x i)).2
      simp only [Set.mem_Ico, zero_add] at hmem
      have hNi : (0 : ℝ) < N i := Nat.cast_pos.mpr (hN i)
      have hfl_nn : 0 ≤ ⌊(N i : ℝ) * φ x i⌋ := Int.floor_nonneg.mpr (mul_nonneg hNi.le hmem.1)
      have hfl_lt : ⌊(N i : ℝ) * φ x i⌋ < (N i : ℤ) := by
        rw [Int.floor_lt]
        have : (N i : ℝ) * φ x i < (N i : ℝ) * 1 := mul_lt_mul_of_pos_left hmem.2 hNi
        simpa using this
      dsimp only [m₀]
      exact ZMod.val_natCast_of_lt (by omega)
    have hmem_m₀ : φ x ∈ cell m₀ := by
      intro i _
      have hmem := (AddCircle.equivIco (1 : ℝ) 0 (x i)).2
      simp only [Set.mem_Ico, zero_add] at hmem
      have hNi : (0 : ℝ) < N i := Nat.cast_pos.mpr (hN i)
      have hfl_nn : 0 ≤ ⌊(N i : ℝ) * φ x i⌋ := Int.floor_nonneg.mpr (mul_nonneg hNi.le hmem.1)
      have hcast : (((m₀ i).val : ℕ) : ℝ) = (⌊(N i : ℝ) * φ x i⌋ : ℝ) := by
        rw [hm₀_val i]
        exact_mod_cast Int.toNat_of_nonneg hfl_nn
      rw [Set.mem_Ico, div_le_iff₀ hNi, lt_div_iff₀ hNi, hcast]
      refine ⟨by linarith [Int.floor_le ((N i : ℝ) * φ x i)], ?_⟩
      push_cast
      rw [hcast]
      linarith [Int.lt_floor_add_one ((N i : ℝ) * φ x i)]
    have hsnap : gridSnap N x = fourierGridFreq N m₀ := by
      ext i
      have hmem := (AddCircle.equivIco (1 : ℝ) 0 (x i)).2
      simp only [Set.mem_Ico, zero_add] at hmem
      have hNi : (0 : ℝ) < N i := Nat.cast_pos.mpr (hN i)
      have hfl_nn : 0 ≤ ⌊(N i : ℝ) * φ x i⌋ := Int.floor_nonneg.mpr (mul_nonneg hNi.le hmem.1)
      have hcast : (((m₀ i).val : ℕ) : ℝ) = (⌊(N i : ℝ) * φ x i⌋ : ℝ) := by
        rw [hm₀_val i]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
      simp only [gridSnap, fourierGridFreq_apply, hcast, φ]
    have hnotmem (m : ∀ i, ZMod (N i)) (hm : m ≠ m₀) : φ x ∉ cell m := by
      intro hcm
      apply hm
      ext i
      have h1 := hmem_m₀ i (Set.mem_univ i)
      have h2 := hcm i (Set.mem_univ i)
      have hNi : (0 : ℝ) < N i := Nat.cast_pos.mpr (hN i)
      simp only [Set.mem_Ico, div_le_iff₀ hNi, lt_div_iff₀ hNi] at h1 h2
      have hlt1 : (((m i).val : ℕ) : ℝ) < (((m₀ i).val + 1 : ℕ) : ℝ) := by linarith
      have hlt2 : (((m₀ i).val : ℕ) : ℝ) < (((m i).val + 1 : ℕ) : ℝ) := by linarith
      have hv : (m i).val = (m₀ i).val := by
        have h1' : (m i).val < (m₀ i).val + 1 := by exact_mod_cast hlt1
        have h2' : (m₀ i).val < (m i).val + 1 := by exact_mod_cast hlt2
        omega
      exact ZMod.val_injective (N i) hv
    dsimp only [h]
    rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ Set.indicator_of_notMem (hnotmem m hm) _)
      (fun hm ↦ absurd (Finset.mem_univ m₀) hm), Set.indicator_of_mem hmem_m₀, hsnap]
  have hmeas : Measurable (fun x ↦ g (gridSnap N x)) := by
    rw [funext hcomp_eq]; exact hh_meas.comp hφ_meas
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [funext hcomp_eq]
  have hint := integral_map (μ := (volume : Measure (UnitAddTorus d)))
    hφ_meas.aemeasurable hh_meas.aestronglyMeasurable
  rw [hφ_map] at hint
  rw [← hint]
  set μπ : Measure (d → ℝ) := Measure.pi fun _ : d ↦ (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)
  have hint_term (m : ∀ i, ZMod (N i)) :
      Integrable ((cell m).indicator (fun _ ↦ g (fourierGridFreq N m))) μπ := by
    refine (integrable_indicator_iff (hcell_meas m)).mpr ?_
    refine integrableOn_const ?_
    rw [show μπ (cell m) = (Measure.pi fun _ : d ↦
        (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)) (cell m) from rfl, hcell_vol m]
    exact ENNReal.ofReal_ne_top
  rw [show (∫ u, h u ∂μπ) = ∑ m : (∀ i, ZMod (N i)),
        ∫ u, (cell m).indicator (fun _ ↦ g (fourierGridFreq N m)) u ∂μπ from
      integral_finsetSum Finset.univ fun m _ ↦ hint_term m]
  have hterm_eq (m : ∀ i, ZMod (N i)) :
      ∫ u, (cell m).indicator (fun _ ↦ g (fourierGridFreq N m)) u ∂μπ =
        (∏ i : d, (N i : ℝ))⁻¹ * g (fourierGridFreq N m) := by
    rw [integral_indicator_const _ (hcell_meas m), Measure.real,
      show μπ (cell m) = _ from rfl, hcell_vol m,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)),
      smul_eq_mul]
  simp_rw [hterm_eq, ← Finset.mul_sum]

/-- **Centered Fourier-grid Riemann sum convergence** over `stdFourierGrid N`:
for every bounded function `g : UnitAddTorus d → ℝ` that is continuous at `volume`-almost every
point of `UnitAddTorus d`, the discrete centered Fourier-grid average converges to `∫ x, g x`
along `Filter.pi fun _ ↦ atTop`. -/
theorem tendsto_stdFourierGrid_riemannSum {g : UnitAddTorus d → ℝ}
    (hbdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) (hae : ∀ᵐ x : UnitAddTorus d ∂volume, ContinuousAt g x) :
    Tendsto (fun N : d → ℕ ↦
        (∏ i : d, (N i : ℝ))⁻¹ * ∑ j ∈ stdFourierGrid N, g (stdFourierFreq N j))
      (Filter.pi fun _ ↦ atTop) (nhds (∫ x : UnitAddTorus d, g x)) := by
  classical
  obtain ⟨C, hC⟩ := hbdd
  have hev_pos : ∀ᶠ N : d → ℕ in Filter.pi (fun _ ↦ atTop), ∀ i : d, 0 < N i :=
    eventually_all.mpr fun i ↦ (tendsto_pi.mp tendsto_id i).eventually (eventually_gt_atTop 0)
  have hlim : Tendsto (fun N : d → ℕ ↦ ∫ x : UnitAddTorus d, g (gridSnap N x))
      (Filter.pi fun _ ↦ atTop) (nhds (∫ x : UnitAddTorus d, g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max C 0) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [hev_pos] with N hN
      let _ : ∀ i, NeZero (N i) := fun i ↦ ⟨(hN i).ne'⟩
      exact (integral_gridSnap_eq_average (N := N) g).1
    · exact Eventually.of_forall fun N ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact (hC _).trans (le_max_left _ _)
    · filter_upwards [hae] with x hx
      exact hx.tendsto.comp (gridSnap_tendsto x)
  refine hlim.congr' ?_
  filter_upwards [hev_pos] with N hN
  let _ : ∀ i, NeZero (N i) := fun i ↦ ⟨(hN i).ne'⟩
  rw [(integral_gridSnap_eq_average (N := N) g).2, ← sum_stdFourierGrid_eq_sum_zmod]

/-- **Nonzero centered Fourier-grid Riemann sum convergence** over `stdFourierGridNonzero N` for
`[Nonempty d]`. -/
theorem tendsto_stdFourierGridNonzero_riemannSum [Nonempty d] {g : UnitAddTorus d → ℝ}
    (hbdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) (hae : ∀ᵐ x : UnitAddTorus d ∂volume, ContinuousAt g x) :
    Tendsto (fun N : d → ℕ ↦
        (∏ i : d, (N i : ℝ))⁻¹ * ∑ j ∈ stdFourierGridNonzero N, g (stdFourierFreq N j))
      (Filter.pi fun _ ↦ atTop) (nhds (∫ x : UnitAddTorus d, g x)) := by
  classical
  have hprod_top : Tendsto (fun N : d → ℕ ↦ ∏ i : d, (N i : ℝ))
      (Filter.pi fun _ ↦ atTop) atTop := by
    obtain ⟨i₀⟩ := ‹Nonempty d›
    refine tendsto_atTop_mono' _ (f₁ := fun N : d → ℕ ↦ (N i₀ : ℝ)) ?_
      (tendsto_natCast_atTop_atTop.comp (tendsto_pi.mp tendsto_id i₀))
    filter_upwards [eventually_all.mpr fun i ↦
      (tendsto_pi.mp tendsto_id i).eventually (eventually_ge_atTop 1)] with N hN
    have hge1 : (1 : ℝ) ≤ ∏ i ∈ Finset.univ.erase i₀, (N i : ℝ) := by
      have hnat : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, N i :=
        Finset.one_le_prod fun i _ ↦ hN i
      exact_mod_cast hnat
    calc (N i₀ : ℝ) = (N i₀ : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N i₀ : ℝ) * ∏ i ∈ Finset.univ.erase i₀, (N i : ℝ) :=
          mul_le_mul_of_nonneg_left hge1 (Nat.cast_nonneg _)
      _ = ∏ i : d, (N i : ℝ) :=
          Finset.mul_prod_erase Finset.univ (fun i ↦ (N i : ℝ)) (Finset.mem_univ i₀)
  have hzero_term : Tendsto (fun N : d → ℕ ↦ (∏ i : d, (N i : ℝ))⁻¹ * g 0)
      (Filter.pi fun _ ↦ atTop) (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hprod_top).mul_const (g 0)
  have hsub := (tendsto_stdFourierGrid_riemannSum hbdd hae).sub hzero_term
  rw [sub_zero] at hsub
  refine hsub.congr' (Eventually.of_forall fun N ↦ ?_)
  dsimp only
  rw [stdFourierGridNonzero_def, Finset.sum_erase_eq_sub (zero_mem_stdFourierGrid N),
    stdFourierFreq_zero, mul_sub]

private lemma volume_unitAddCircle_singleton (θ : UnitAddCircle) :
    (volume : Measure UnitAddCircle) {θ} = 0 := by
  have hmap := AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) 0
  have hmeas : Measurable (fun y : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 y : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  have hpre : {θ} ⊆ (fun y : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 y : ℝ)) ⁻¹'
      {(AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)} := fun y hy ↦ by
    simp only [Set.mem_singleton_iff] at hy; subst hy; simp
  have hzero : (volume : Measure UnitAddCircle)
      ((fun y : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 y : ℝ)) ⁻¹'
        {(AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)}) = 0 := by
    rw [← Measure.map_apply hmeas (measurableSet_singleton _), hmap,
      Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton _)
  exact measure_mono_null hpre hzero

private lemma map_torusToPiCube_volume :
    Measure.map (torusToPiCube (d := d)) (volume : Measure (UnitAddTorus d)) =
      (ENNReal.ofReal ((2 * Real.pi) ^ Fintype.card d))⁻¹ •
        ((volume : Measure (d → ℝ)).restrict (piCube d)) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hvol : (volume : Measure (UnitAddTorus d)) =
      Measure.pi fun _ : d ↦ (volume : Measure UnitAddCircle) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    congr 1; funext _; simp [AddCircle.volume_eq_smul_haarAddCircle]
  have h1d : Measure.map (fun θ : UnitAddCircle ↦
      2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ))
      (volume : Measure UnitAddCircle) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ •
        (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi) := by
    have hae_eq : (fun θ : UnitAddCircle ↦ (AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ)) =ᵐ[volume]
        fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 2) θ : ℝ) := by
      have hnull : (volume : Measure UnitAddCircle)
          {θ : UnitAddCircle | ¬ (θ ≠ ((-1 / 2 : ℝ) : UnitAddCircle))} = 0 := by
        have hset : ({θ : UnitAddCircle | ¬ (θ ≠ ((-1 / 2 : ℝ) : UnitAddCircle))} :
            Set UnitAddCircle) = {((-1 / 2 : ℝ) : UnitAddCircle)} := by ext θ; simp
        rw [hset]
        exact volume_unitAddCircle_singleton _
      filter_upwards [ae_iff.mpr hnull] with θ hθ
      have hmem := (AddCircle.equivIco (1 : ℝ) (-1 / 2) θ).2
      have hne : (AddCircle.equivIco (1 : ℝ) (-1 / 2) θ : ℝ) ≠ -1 / 2 := fun h ↦ by
        apply hθ
        have hc : ((AddCircle.equivIco (1 : ℝ) (-1 / 2) θ : ℝ) : UnitAddCircle) = θ :=
          AddCircle.coe_equivIco
        rw [h] at hc; exact hc.symm
      have hmem_ioc : (AddCircle.equivIco (1 : ℝ) (-1 / 2) θ : ℝ) ∈
          Ioc (-1 / 2 : ℝ) ((-1 / 2) + 1) := ⟨lt_of_le_of_ne hmem.1 hne.symm, hmem.2.le⟩
      have h1 := AddCircle.equivIoc_coe_of_mem (p := (1 : ℝ)) (a := -1 / 2) hmem_ioc
      simpa [AddCircle.coe_equivIco] using h1
    have hmap_ioc : Measure.map (fun θ : UnitAddCircle ↦
        (AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ)) (volume : Measure UnitAddCircle) =
        (volume : Measure ℝ).restrict (Ioc (-1 / 2 : ℝ) (1 / 2)) := by
      rw [Measure.map_congr hae_eq, AddCircle.map_coe_equivIco_volume,
        Measure.restrict_congr_set Ico_ae_eq_Ioc]; norm_num
    have hmeas_ioc : Measurable (fun θ : UnitAddCircle ↦
        (AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ)) :=
      measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2)).measurable
    have hcomp_map : Measure.map (fun θ : UnitAddCircle ↦
        2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ))
        (volume : Measure UnitAddCircle) =
        Measure.map (fun r : ℝ ↦ 2 * Real.pi * r)
          (Measure.map (fun θ : UnitAddCircle ↦ (AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ))
            (volume : Measure UnitAddCircle)) :=
      (Measure.map_map (measurable_const_mul _) hmeas_ioc).symm
    rw [hcomp_map, hmap_ioc]
    have hpre : (fun r : ℝ ↦ 2 * Real.pi * r) ⁻¹' Ioc (-Real.pi) Real.pi =
        Ioc (-1 / 2 : ℝ) (1 / 2) := by
      ext r; simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith
    rw [← hpre, ← Measure.restrict_map (measurable_const_mul _) measurableSet_Ioc,
      Real.map_volume_mul_left h2pi_pos.ne', abs_inv, abs_of_pos h2pi_pos,
      ENNReal.ofReal_inv_of_pos h2pi_pos, Measure.restrict_smul,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [hvol]
  have hmp : Measure.map (fun x : UnitAddTorus d ↦ fun i ↦
        2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (x i) : ℝ))
      (Measure.pi fun _ : d ↦ (volume : Measure UnitAddCircle)) =
      Measure.pi fun _ : d ↦ Measure.map (fun θ : UnitAddCircle ↦
        2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ))
        (volume : Measure UnitAddCircle) :=
    Measure.pi_map_pi (μ := fun _ : d ↦ (volume : Measure UnitAddCircle))
      (f := fun _ : d ↦ fun θ : UnitAddCircle ↦
        2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ))
      fun _ : d ↦ ((measurable_const_mul (2 * Real.pi)).comp
        (measurable_subtype_coe.comp
          (AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2)).measurable)).aemeasurable
  change Measure.map (fun x : UnitAddTorus d ↦ fun i ↦
      2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (x i) : ℝ)) _ = _
  rw [hmp]
  simp_rw [h1d]
  let μ₁ : Measure ℝ :=
    (ENNReal.ofReal (2 * Real.pi))⁻¹ • ((volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi))
  have hfin1 : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    change ((ENNReal.ofReal (2 * Real.pi))⁻¹ •
      ((volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi))) Set.univ < ⊤
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Icc]
    exact ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr h2pi_pos)) ENNReal.ofReal_lt_top
  let _ : ∀ _ : d, SigmaFinite μ₁ := fun _ ↦ inferInstance
  let μ₀ : Measure (d → ℝ) :=
    (ENNReal.ofReal ((2 * Real.pi) ^ Fintype.card d))⁻¹ •
      ((volume : Measure (d → ℝ)).restrict (piCube d))
  change Measure.pi (fun _ : d ↦ μ₁) = μ₀
  refine Measure.pi_eq (μ := fun _ : d ↦ μ₁) (μ' := μ₀) fun s hs ↦ ?_
  rw [show μ₀ (Set.pi Set.univ s) =
      (ENNReal.ofReal ((2 * Real.pi) ^ Fintype.card d))⁻¹ *
        ((volume : Measure (d → ℝ)).restrict (piCube d)) (Set.pi Set.univ s) by rfl,
    Measure.restrict_apply (MeasurableSet.univ_pi hs),
    piCube_def, show Set.univ.pi s ∩ Set.univ.pi (fun _ : d ↦ Icc (-Real.pi) Real.pi) =
      Set.univ.pi fun i ↦ s i ∩ Icc (-Real.pi) Real.pi from by
        ext x; simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩,
    volume_pi, Measure.pi_pi]
  simp_rw [show ∀ i : d, μ₁ (s i) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ * ((volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi))
        (s i) from fun _ ↦ rfl,
    Measure.restrict_apply (hs _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← ENNReal.inv_pow,
    ← ENNReal.ofReal_pow h2pi_pos.le]

/-- Integral change-of-variables bridge between `UnitAddTorus d` and `piCube d = [-π, π]^d`:
`∫ ω in piCube d, ψ ω = (2π)^|d| * ∫ x : UnitAddTorus d, ψ (torusToPiCube x)`. -/
theorem setIntegral_piCube_eq_torus {ψ : (d → ℝ) → ℝ} :
    ∫ ω in piCube d, ψ ω =
      (2 * Real.pi) ^ Fintype.card d * ∫ x : UnitAddTorus d, ψ (torusToPiCube x) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hint := (measurableEmbedding_torusToPiCube (d := d)).integral_map
    (μ := (volume : Measure (UnitAddTorus d))) (g := ψ)
  rw [map_torusToPiCube_volume, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (pow_nonneg h2pi_pos.le _), smul_eq_mul] at hint
  have hpow_ne : (2 * Real.pi) ^ Fintype.card d ≠ 0 := pow_ne_zero _ h2pi_pos.ne'
  rw [← hint]
  field_simp [hpow_ne]

/-- **Angular Fourier-grid Riemann sum convergence** over `stdFourierGridNonzero N` for bounded,
almost-everywhere continuous functions on `piCube d = [-π, π]^d` (with `[Nonempty d]`). -/
theorem tendsto_piFreq_nonzero_riemannSum [Nonempty d] {ψ : (d → ℝ) → ℝ}
    (hbdd : ∃ C : ℝ, ∀ ω ∈ piCube d, |ψ ω| ≤ C)
    (hae : ∀ᵐ ω ∂((volume : Measure (d → ℝ)).restrict (piCube d)), ContinuousAt ψ ω) :
    Tendsto (fun N : d → ℕ ↦
        ((2 * Real.pi) ^ Fintype.card d / ∏ i : d, (N i : ℝ)) *
          ∑ j ∈ stdFourierGridNonzero N, ψ (piFreq N j))
      (Filter.pi fun _ ↦ atTop) (nhds (∫ ω in piCube d, ψ ω)) := by
  obtain ⟨C, hC⟩ := hbdd
  have hbdd_t : ∃ C : ℝ, ∀ x : UnitAddTorus d, |ψ (torusToPiCube x)| ≤ C :=
    ⟨C, fun x ↦ hC (torusToPiCube x) (torusToPiCube_mem_piCube x)⟩
  have hae_t : ∀ᵐ x : UnitAddTorus d ∂volume, ContinuousAt (fun y ↦ ψ (torusToPiCube y)) x := by
    have hseam : (volume : Measure (UnitAddTorus d))
        {x : UnitAddTorus d | ¬ ∀ i : d, x i ≠ ((-1 / 2 : ℝ) : UnitAddCircle)} = 0 := by
      have hunion : {x : UnitAddTorus d | ¬ ∀ i : d, x i ≠ ((-1 / 2 : ℝ) : UnitAddCircle)} =
          ⋃ i : d, {x : UnitAddTorus d | x i = ((-1 / 2 : ℝ) : UnitAddCircle)} := by
        ext x; simp
      rw [hunion]
      refine measure_iUnion_null fun i ↦ ?_
      have hvol : (volume : Measure (UnitAddTorus d)) =
          Measure.pi fun _ : d ↦ (volume : Measure UnitAddCircle) := by
        rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
        congr 1; funext _; simp [AddCircle.volume_eq_smul_haarAddCircle]
      rw [hvol]
      let S_pt : Set UnitAddCircle := {((-1 / 2 : ℝ) : UnitAddCircle)}
      have hpre : {x : UnitAddTorus d | x i = ((-1 / 2 : ℝ) : UnitAddCircle)} =
          Function.eval i ⁻¹' S_pt := rfl
      have hmp := measurePreserving_eval (fun _ : d ↦ (volume : Measure UnitAddCircle)) i
      rw [hpre, hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
      exact volume_unitAddCircle_singleton _
    have hcont_chart : ∀ᵐ x : UnitAddTorus d ∂volume, ContinuousAt torusToPiCube x := by
      filter_upwards [ae_iff.mpr hseam] with x hx
      rw [continuousAt_pi]
      intro i
      have hci : ContinuousAt (fun θ : UnitAddCircle ↦
          2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ)) (x i) :=
        ((continuous_const_mul _).continuousAt.comp continuousAt_subtype_val).comp
          (AddCircle.continuousAt_equivIoc (p := (1 : ℝ)) (a := -1 / 2) (hx i))
      exact ContinuousAt.comp (g := fun θ : UnitAddCircle ↦
          2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ))
        (f := fun y : UnitAddTorus d ↦ y i) hci (continuous_apply i).continuousAt
    have hnull_psi :
        ((volume : Measure (d → ℝ)).restrict (piCube d)) {ω | ¬ ContinuousAt ψ ω} = 0 :=
      ae_iff.mp hae
    have hmap_null : (volume : Measure (UnitAddTorus d))
        {x : UnitAddTorus d | ¬ ContinuousAt ψ (torusToPiCube x)} = 0 := by
      have hmeas_t : Measurable (torusToPiCube (d := d)) :=
        (measurableEmbedding_torusToPiCube (d := d)).measurable
      have hset_meas : MeasurableSet {ω | ¬ ContinuousAt ψ ω} :=
        (IsGδ.setOfPred_continuousAt ψ).measurableSet.compl
      have hmap_eq : (Measure.map torusToPiCube (volume : Measure (UnitAddTorus d)))
          {ω | ¬ ContinuousAt ψ ω} = 0 := by
        rw [map_torusToPiCube_volume, FunLike.coe_smul, Pi.smul_apply, hnull_psi, smul_zero]
      rw [Measure.map_apply hmeas_t hset_meas] at hmap_eq
      exact hmap_eq
    filter_upwards [hcont_chart, ae_iff.mpr hmap_null] with x hcx hcψ
    exact hcψ.comp hcx
  have hlim := (tendsto_stdFourierGridNonzero_riemannSum hbdd_t hae_t).const_mul
    ((2 * Real.pi) ^ Fintype.card d)
  rw [← setIntegral_piCube_eq_torus] at hlim
  have hev_pos : ∀ᶠ N : d → ℕ in Filter.pi (fun _ ↦ atTop), ∀ i : d, 0 < N i :=
    eventually_all.mpr fun i ↦ (tendsto_pi.mp tendsto_id i).eventually (eventually_gt_atTop 0)
  refine hlim.congr' ?_
  filter_upwards [hev_pos] with N hN
  rw [div_eq_mul_inv, mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [torusToPiCube_stdFourierFreq hN (mem_stdFourierGridNonzero.mp hj).2]

end CenteredFourierGrid

end UnitAddTorus
