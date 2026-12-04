/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Torus.Lift

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Misiurewicz–Ziemian, Pointwise, and Measure Rotation Sets on the Two-Torus

Building on planar integer lattice shifts, degree-one two-torus lifts, `ℤ²`-periodic observables,
and `F`-invariant expectations (`PaperLib.Dynamics.Torus.Lift`), this module develops the theory
of Misiurewicz–Ziemian, pointwise, invariant-expectation (measure), and torus rotation sets on the
two-torus under standard Lean axioms:

- **Rotation sets and integral rotation vectors**: `PaperLib.Dynamics.mzRotationSet`,
  `PaperLib.Dynamics.pointwiseRotationSet`, `PaperLib.Dynamics.measureRotationSet`,
  `PaperLib.Dynamics.torusRotationSet`, and `PaperLib.Dynamics.IsTorusLift2D.torusRotationVector`.
- **Riesz–Markov–Kakutani identification**: identification of the measure rotation set with
  integral rotation vectors of descended-map-invariant Borel probability measures on
  `UnitAddTorus (Fin 2)`
  (`PaperLib.Dynamics.IsTorusLift2D.measureRotationSet_eq_measurePreserving`).
- **Periodic orbits and quantitative convergence**: rational rotation vectors of `(mod ℤ²)`-periodic
  orbits with an explicit `O(n⁻¹)` average-displacement convergence rate.
- **Compactness and the Misiurewicz–Ziemian convex-hull theorem**: compactness and nonemptiness of
  both rotation sets, Krylov–Bogoliubov weak-* inclusion, geometric Hahn–Banach separation, and the
  identity `measureRotationSet F = convexHull ℝ (mzRotationSet F)` via Carathéodory compactness.
- **Shift equivariance and planar translations**: equivariance under lattice shifts `intShift2D k`,
  lift-independence of `torusRotationSet`, and exact computation for translations and `id`.

## Main definitions

- `PaperLib.Dynamics.mzRotationSet`: Misiurewicz–Ziemian rotation set `ρ_MZ(F)` of a planar map
  `F : ℝ × ℝ → ℝ × ℝ`.
- `PaperLib.Dynamics.pointwiseRotationSet`: pointwise rotation set `ρ_p(F)`.
- `PaperLib.Dynamics.measureRotationSet`: measure rotation set `ρ_m(F)` defined via `F`-invariant
  expectations.
- `PaperLib.Dynamics.torusRotationSet`: torus rotation set `ρ(F) = ρ_MZ(F) + ℤ²`.
- `PaperLib.Dynamics.IsTorusLift2D.torusRotationVector`: integral rotation vector of a Borel
  probability measure on `UnitAddTorus (Fin 2)` for a degree-one two-torus lift.

## Main results

- `PaperLib.Dynamics.IsTorusLift2D.measureRotationSet_eq_measurePreserving`: Riesz–Markov–Kakutani
  characterization of `measureRotationSet F` via `descendMap`-invariant Borel probability measures.
- `PaperLib.Dynamics.mzRotationSet_subset_torusRotationSet`,
  `PaperLib.Dynamics.pointwiseRotationSet_subset_mzRotationSet`,
  `PaperLib.Dynamics.isClosed_mzRotationSet`, `PaperLib.Dynamics.convex_measureRotationSet`:
  basic inclusions, closedness of `mzRotationSet`, and convexity of `measureRotationSet`.
- `PaperLib.Dynamics.periodicOrbit_mem_measureRotationSet`,
  `PaperLib.Dynamics.IsTorusLift2D.norm_avgDisplacement2D_periodicOrbit_sub_le`,
  `PaperLib.Dynamics.periodicOrbit_mem_pointwiseRotationSet`,
  `PaperLib.Dynamics.periodicOrbit_mem_mzRotationSet`: periodic-orbit membership and `O(n⁻¹)`
  convergence of `avgDisplacement2D`.
- `PaperLib.Dynamics.IsTorusLift2D.isCompact_mzRotationSet`,
  `PaperLib.Dynamics.IsTorusLift2D.mzRotationSet_nonempty`,
  `PaperLib.Dynamics.IsTorusLift2D.mzRotationSet_subset_measureRotationSet`,
  `PaperLib.Dynamics.IsTorusLift2D.measureRotationSet_subset_closure_convexHull_mzRotationSet`,
  `PaperLib.Dynamics.IsTorusLift2D.measureRotationSet_eq_convexHull_mzRotationSet`,
  `PaperLib.Dynamics.IsTorusLift2D.isCompact_measureRotationSet`: compactness, nonemptiness, and the
  Misiurewicz–Ziemian convex-hull identity `ρ_m(F) = conv_ℝ(ρ_MZ(F))`.
- `PaperLib.Dynamics.mzRotationSet_intShift2D`, `PaperLib.Dynamics.torusRotationSet_intShift2D_eq`,
  `PaperLib.Dynamics.pointwiseRotationSet_add_const`, `PaperLib.Dynamics.mzRotationSet_add_const`,
  `PaperLib.Dynamics.measureRotationSet_add_const`: lattice-shift equivariance and translation
  rotation sets.

## References

- M. Misiurewicz and K. Ziemian, *Rotation sets for maps of tori*, J. London Math. Soc. (2) **40**
  (1989), no. 3, 490–506, doi:10.1112/jlms/s2-40.3.490.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and Its Applications **54**, Cambridge University Press, 1995,
  ISBN 0-521-34187-6, doi:10.1017/CBO9780511809187.

## Tags

rotation set, Misiurewicz-Ziemian, two-torus, torus lift, Krylov-Bogoliubov, convex hull
-/

public section

open Filter MeasureTheory Set
open scoped Topology
open _root_.Dynamics

namespace PaperLib.Dynamics

/-! ### Rotation Sets and Integral Rotation Vectors -/

section RotationSetDefinitions

/-- The Misiurewicz–Ziemian rotation set `ρ_MZ(F)` of a planar map `F : ℝ × ℝ → ℝ × ℝ`. -/
noncomputable def mzRotationSet (F : ℝ × ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  ⋂ m > 0, closure (⋃ n > m, Set.range (avgDisplacement2D F n))

/-- Membership characterization of `PaperLib.Dynamics.mzRotationSet F`. -/
theorem mem_mzRotationSet_iff (F : ℝ × ℝ → ℝ × ℝ) (v : ℝ × ℝ) :
    v ∈ mzRotationSet F ↔ ∀ m > 0, v ∈ closure (⋃ n > m, Set.range (avgDisplacement2D F n)) := by
  simp [mzRotationSet]

/-- The pointwise rotation set `ρ_p(F)` of `F : ℝ × ℝ → ℝ × ℝ`. -/
def pointwiseRotationSet (F : ℝ × ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {v : ℝ × ℝ | ∃ x : ℝ × ℝ,
    Filter.Tendsto (fun n : ℕ ↦ avgDisplacement2D F n x) Filter.atTop (nhds v)}

/-- Membership characterization of `PaperLib.Dynamics.pointwiseRotationSet F`. -/
theorem mem_pointwiseRotationSet_iff (F : ℝ × ℝ → ℝ × ℝ) (v : ℝ × ℝ) :
    v ∈ pointwiseRotationSet F ↔ ∃ x : ℝ × ℝ,
      Filter.Tendsto (fun n : ℕ ↦ avgDisplacement2D F n x) Filter.atTop (nhds v) :=
  Iff.rfl

/-- The measure rotation set `ρ_m(F)` of `F : ℝ × ℝ → ℝ × ℝ`, defined via `F`-invariant
expectations. -/
def measureRotationSet (F : ℝ × ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {v : ℝ × ℝ | ∃ E, IsInvariantExpectation2D F E ∧
    v = (E (fun x ↦ (torusLiftDisplacement F x).1), E (fun x ↦ (torusLiftDisplacement F x).2))}

/-- Membership characterization of `PaperLib.Dynamics.measureRotationSet F`. -/
theorem mem_measureRotationSet_iff (F : ℝ × ℝ → ℝ × ℝ) (v : ℝ × ℝ) :
    v ∈ measureRotationSet F ↔ ∃ E, IsInvariantExpectation2D F E ∧
      v = (E (fun x ↦ (torusLiftDisplacement F x).1), E (fun x ↦ (torusLiftDisplacement F x).2)) :=
  Iff.rfl

/-- The torus rotation set `ρ(F) = ρ_MZ(F) + ℤ²` of a planar map `F`. -/
def torusRotationSet (F : ℝ × ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {w : ℝ × ℝ | ∃ v ∈ mzRotationSet F, ∃ k : ℤ × ℤ, w = intShift2D k v}

/-- Membership characterization of `PaperLib.Dynamics.torusRotationSet F`. -/
theorem mem_torusRotationSet_iff (F : ℝ × ℝ → ℝ × ℝ) (w : ℝ × ℝ) :
    w ∈ torusRotationSet F ↔ ∃ v ∈ mzRotationSet F, ∃ k : ℤ × ℤ, w = intShift2D k v :=
  Iff.rfl

/-- Shifting a vector in `mzRotationSet F` by an integer lattice vector lands in
`torusRotationSet F`. -/
theorem intShift2D_mem_torusRotationSet {F : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (hv : v ∈ mzRotationSet F) (k : ℤ × ℤ) :
    intShift2D k v ∈ torusRotationSet F :=
  ⟨v, hv, k, rfl⟩

/-- Integral rotation vector `ρ(μ, F) = (∫ φ̄_{F, 1} dμ, ∫ φ̄_{F, 2} dμ)` of a torus Borel
probability measure `μ : ProbabilityMeasure (UnitAddTorus (Fin 2))`. -/
noncomputable def IsTorusLift2D.torusRotationVector {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F)
    (μ : ProbabilityMeasure (UnitAddTorus (Fin 2))) : ℝ × ℝ :=
  (∫ z, descendTorus2D (fun x ↦ (torusLiftDisplacement F x).1)
      hF.isZ2Periodic_torusLiftDisplacement_fst hF.continuous_torusLiftDisplacement_fst z
      ∂(μ : Measure (UnitAddTorus (Fin 2))),
   ∫ z, descendTorus2D (fun x ↦ (torusLiftDisplacement F x).2)
      hF.isZ2Periodic_torusLiftDisplacement_snd hF.continuous_torusLiftDisplacement_snd z
      ∂(μ : Measure (UnitAddTorus (Fin 2))))

/-- First coordinate of `PaperLib.Dynamics.IsTorusLift2D.torusRotationVector`. -/
@[simp, grind =] theorem IsTorusLift2D.torusRotationVector_fst {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) (μ : ProbabilityMeasure (UnitAddTorus (Fin 2))) :
    (IsTorusLift2D.torusRotationVector hF μ).1 =
      ∫ z, descendTorus2D (fun x ↦ (torusLiftDisplacement F x).1)
        hF.isZ2Periodic_torusLiftDisplacement_fst hF.continuous_torusLiftDisplacement_fst z
        ∂(μ : Measure (UnitAddTorus (Fin 2))) := by
  rfl

/-- Second coordinate of `PaperLib.Dynamics.IsTorusLift2D.torusRotationVector`. -/
@[simp, grind =] theorem IsTorusLift2D.torusRotationVector_snd {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) (μ : ProbabilityMeasure (UnitAddTorus (Fin 2))) :
    (IsTorusLift2D.torusRotationVector hF μ).2 =
      ∫ z, descendTorus2D (fun x ↦ (torusLiftDisplacement F x).2)
        hF.isZ2Periodic_torusLiftDisplacement_snd hF.continuous_torusLiftDisplacement_snd z
        ∂(μ : Measure (UnitAddTorus (Fin 2))) := by
  rfl

/-- Riesz–Markov–Kakutani identification of `measureRotationSet F` with the set of integral rotation
vectors of `hF.descendMap`-invariant Borel probability measures on `UnitAddTorus (Fin 2)`. -/
theorem IsTorusLift2D.measureRotationSet_eq_measurePreserving
    {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F) :
    measureRotationSet F =
      {v : ℝ × ℝ | ∃ μ : ProbabilityMeasure (UnitAddTorus (Fin 2)),
        MeasurePreserving hF.descendMap (μ : Measure (UnitAddTorus (Fin 2)))
          (μ : Measure (UnitAddTorus (Fin 2))) ∧
        IsTorusLift2D.torusRotationVector hF μ = v} := by
  ext v
  refine ⟨fun ⟨E, hE, hv⟩ ↦ ?_, fun ⟨μ, hmp, hv⟩ ↦ ?_⟩
  · obtain ⟨μ, hmp, hμ⟩ := hF.exists_measurePreserving_of_isInvariantExpectation2D hE
    refine ⟨μ, hmp, ?_⟩
    rw [hv]
    ext
    · rw [IsTorusLift2D.torusRotationVector_fst, ← torusMeasureExpectation2D_of_isZ2Periodic,
        hμ _ hF.isZ2Periodic_torusLiftDisplacement_fst hF.continuous_torusLiftDisplacement_fst]
    · rw [IsTorusLift2D.torusRotationVector_snd, ← torusMeasureExpectation2D_of_isZ2Periodic,
        hμ _ hF.isZ2Periodic_torusLiftDisplacement_snd hF.continuous_torusLiftDisplacement_snd]
  · refine ⟨torusMeasureExpectation2D μ,
      (hF.isInvariantExpectation2D_torusMeasureExpectation2D_iff μ).mpr hmp, ?_⟩
    rw [← hv]
    ext
    · rw [IsTorusLift2D.torusRotationVector_fst,
        torusMeasureExpectation2D_of_isZ2Periodic μ hF.isZ2Periodic_torusLiftDisplacement_fst
          hF.continuous_torusLiftDisplacement_fst]
    · rw [IsTorusLift2D.torusRotationVector_snd,
        torusMeasureExpectation2D_of_isZ2Periodic μ hF.isZ2Periodic_torusLiftDisplacement_snd
          hF.continuous_torusLiftDisplacement_snd]

/-- The integral rotation vector of any `hF.descendMap`-invariant torus Borel probability measure
belongs to `measureRotationSet F`. -/
theorem IsTorusLift2D.torusRotationVector_mem_measureRotationSet {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) {μ : ProbabilityMeasure (UnitAddTorus (Fin 2))}
    (hmp : MeasurePreserving hF.descendMap (μ : Measure (UnitAddTorus (Fin 2)))
      (μ : Measure (UnitAddTorus (Fin 2)))) :
    IsTorusLift2D.torusRotationVector hF μ ∈ measureRotationSet F := by
  rw [IsTorusLift2D.measureRotationSet_eq_measurePreserving hF]
  exact ⟨μ, hmp, rfl⟩

/-- The Misiurewicz–Ziemian rotation set is contained in the torus rotation set. -/
theorem mzRotationSet_subset_torusRotationSet (F : ℝ × ℝ → ℝ × ℝ) :
    mzRotationSet F ⊆ torusRotationSet F :=
  fun v hv ↦ ⟨v, hv, (0, 0), (intShift2D_zero v).symm⟩

/-- Every pointwise rotation vector belongs to the Misiurewicz–Ziemian rotation set. -/
theorem pointwiseRotationSet_subset_mzRotationSet (F : ℝ × ℝ → ℝ × ℝ) :
    pointwiseRotationSet F ⊆ mzRotationSet F := by
  rintro v ⟨x, hx⟩
  rw [mem_mzRotationSet_iff]
  intro m _
  rw [mem_closure_iff_nhds]
  intro U hU
  rcases Filter.eventually_atTop.mp (hx hU) with ⟨N, hN⟩
  refine ⟨avgDisplacement2D F (max N m + 1) x, hN (max N m + 1) (by omega), ?_⟩
  simp only [Set.mem_iUnion, Set.mem_range]
  exact ⟨max N m + 1, by omega, x, rfl⟩

/-- The Misiurewicz–Ziemian rotation set `mzRotationSet F` is closed. -/
theorem isClosed_mzRotationSet (F : ℝ × ℝ → ℝ × ℝ) : IsClosed (mzRotationSet F) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure

/-- The measure rotation set `measureRotationSet F` is convex over `ℝ`. -/
theorem convex_measureRotationSet (F : ℝ × ℝ → ℝ × ℝ) : Convex ℝ (measureRotationSet F) := by
  rintro v₁ ⟨E₁, hE₁, rfl⟩ v₂ ⟨E₂, hE₂, rfl⟩ a b ha hb hab
  refine ⟨fun f ↦ a * E₁ f + b * E₂ f, ⟨?_, fun f hfp hfc hf ↦
    add_nonneg (mul_nonneg ha (hE₁.nonneg hfp hfc hf))
      (mul_nonneg hb (hE₂.nonneg hfp hfc hf)), ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [hE₁.map_one, hE₂.map_one]
    linarith
  · intro c d f g hfp hfc hgp hgc
    dsimp only
    rw [hE₁.linear c d hfp hfc hgp hgc, hE₂.linear c d hfp hfc hgp hgc]
    ring
  · intro g hgp hgc
    dsimp only
    rw [hE₁.map_comp hgp hgc, hE₂.map_comp hgp hgc]
  · ext <;> simp

/-- The convex hull of `measureRotationSet F` equals `measureRotationSet F`. -/
theorem convexHull_measureRotationSet (F : ℝ × ℝ → ℝ × ℝ) :
    convexHull ℝ (measureRotationSet F) = measureRotationSet F :=
  (convex_measureRotationSet F).convexHull_eq

end RotationSetDefinitions

/-! ### Periodic Orbits, Compactness, and the Misiurewicz–Ziemian Convex-Hull Theorem -/

section RotationSetCompactnessConvexity

/-- If `F^[q] x₀ = intShift2D p x₀` with `q ≠ 0`, then `(p.1 / q, p.2 / q) ∈ measureRotationSet F`.
-/
theorem periodicOrbit_mem_measureRotationSet {F : ℝ × ℝ → ℝ × ℝ}
    {q : ℕ} (hq : q ≠ 0) {p : ℤ × ℤ} {x₀ : ℝ × ℝ} (hper : F^[q] x₀ = intShift2D p x₀) :
    ((p.1 : ℝ) / (q : ℝ), (p.2 : ℝ) / (q : ℝ)) ∈ measureRotationSet F := by
  refine ⟨periodicOrbitExpectation2D F q x₀,
    isInvariantExpectation2D_periodicOrbitExpectation2D hq hper, ?_⟩
  have htel := iterate_sub_eq_sum_torusLiftDisplacement F q x₀
  have hfst := congr_arg Prod.fst htel
  have hsnd := congr_arg Prod.snd htel
  rw [hper] at hfst hsnd
  simp only [Prod.fst_sub, Prod.snd_sub, intShift2D_fst, intShift2D_snd,
    add_sub_cancel_left] at hfst hsnd
  refine Prod.ext ?_ ?_ <;> dsimp only <;> rw [periodicOrbitExpectation2D_apply]
  · rw [← hfst, div_eq_inv_mul]
  · rw [← hsnd, div_eq_inv_mul]

/-- Quantitative `O(n⁻¹)` rate of convergence of `n`-step average displacements along a
`(mod ℤ²)`-periodic orbit of period `q ≠ 0`. -/
theorem IsTorusLift2D.norm_avgDisplacement2D_periodicOrbit_sub_le {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) {q : ℕ} (hq : q ≠ 0) {p : ℤ × ℤ} {x₀ : ℝ × ℝ}
    (hper : F^[q] x₀ = intShift2D p x₀) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : ℝ × ℝ, ‖torusLiftDisplacement F x‖ ≤ M) {n : ℕ} (hn : 0 < n) :
    ‖avgDisplacement2D F n x₀ - ((p.1 : ℝ) / (q : ℝ), (p.2 : ℝ) / (q : ℝ))‖ ≤
    (n : ℝ)⁻¹ * ((q : ℝ) * (M + ‖((p.1 : ℝ) / (q : ℝ), (p.2 : ℝ) / (q : ℝ))‖)) := by
  -- Step 1: Decompose `n = k * q + r` with `0 ≤ r < q` and split `F^[n] x₀ - x₀`.
  let v : ℝ × ℝ := ((p.1 : ℝ) / (q : ℝ), (p.2 : ℝ) / (q : ℝ))
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let k := n / q
  let r := n % q
  have hdiv : k * q + r = n := by
    dsimp only [k, r]
    rw [mul_comm, Nat.div_add_mod]
  have hr_lt : (r : ℝ) < q := Nat.cast_lt.mpr (Nat.mod_lt n (Nat.pos_of_ne_zero hq))
  have hsplit : F^[n] x₀ - x₀ = (F^[r] (F^[k * q] x₀) - F^[k * q] x₀) + (F^[k * q] x₀ - x₀) := by
    rw [← hdiv, add_comm (k * q) r, Function.iterate_add_apply]
    abel
  -- Step 2: Bound the remainder displacement `F^[r] (F^[k * q] x₀) - F^[k * q] x₀`.
  have hrem_norm : ‖F^[r] (F^[k * q] x₀) - F^[k * q] x₀‖ ≤ (q : ℝ) * M := by
    by_cases hr0 : r = 0
    · rw [hr0]
      simp only [Function.iterate_zero, id_eq, sub_self, norm_zero]
      positivity
    · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
      have hscale : F^[r] (F^[k * q] x₀) - F^[k * q] x₀ =
          (r : ℝ) • avgDisplacement2D F r (F^[k * q] x₀) := by
        ext <;> simp [mul_inv_cancel_left₀ hr_pos.ne']
      rw [hscale, norm_smul, Real.norm_of_nonneg hr_pos.le]
      exact (mul_le_mul_of_nonneg_left
        (_root_.Dynamics.IsTorusLift2D.norm_avgDisplacement2D_le hM0 hM r (F^[k * q] x₀))
        hr_pos.le).trans (mul_le_mul_of_nonneg_right hr_lt.le hM0)
  -- Step 3: Express `avgDisplacement2D F n x₀ - v` via the periodic and remainder parts.
  have hk_term : F^[k * q] x₀ - x₀ = ((k : ℝ) * (p.1 : ℝ), (k : ℝ) * (p.2 : ℝ)) := by
    rw [hF.iterate_mul_eq_intShift2D hper k]
    ext <;> simp
  have hdiff : avgDisplacement2D F n x₀ - v =
      (n : ℝ)⁻¹ • (F^[r] (F^[k * q] x₀) - F^[k * q] x₀) - ((r : ℝ) / (n : ℝ)) • v := by
    have hn_eq : (k : ℝ) * (q : ℝ) = (n : ℝ) - (r : ℝ) := by
      have hdiv_cast : ((k * q + r : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      push_cast at hdiv_cast
      linarith
    have hs_fst := congr_arg Prod.fst hsplit
    have hs_snd := congr_arg Prod.snd hsplit
    have hk_fst := congr_arg Prod.fst hk_term
    have hk_snd := congr_arg Prod.snd hk_term
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hs_fst hs_snd
    simp only [Prod.fst_sub, Prod.snd_sub] at hk_fst hk_snd
    ext <;> simp only [avgDisplacement2D_fst, avgDisplacement2D_snd, v, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hs_fst, hs_snd, hk_fst, hk_snd]
    · field_simp [hn_pos.ne', hq_pos.ne']
      linear_combination (p.1 : ℝ) * hn_eq
    · field_simp [hn_pos.ne', hq_pos.ne']
      linear_combination (p.2 : ℝ) * hn_eq
  -- Step 4: Combine both norm bounds by the triangle inequality.
  have hrem_scaled :
      ‖(n : ℝ)⁻¹ • (F^[r] (F^[k * q] x₀) - F^[k * q] x₀)‖ ≤ (n : ℝ)⁻¹ * ((q : ℝ) * M) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    exact mul_le_mul_of_nonneg_left hrem_norm (inv_nonneg.mpr hn_pos.le)
  have htail_norm : ‖((r : ℝ) / (n : ℝ)) • v‖ ≤ (n : ℝ)⁻¹ * ((q : ℝ) * ‖v‖) := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg r) hn_pos.le), div_eq_inv_mul,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hr_lt.le (norm_nonneg v)) (inv_nonneg.mpr hn_pos.le)
  rw [hdiff]
  calc ‖(n : ℝ)⁻¹ • (F^[r] (F^[k * q] x₀) - F^[k * q] x₀) - ((r : ℝ) / (n : ℝ)) • v‖
    _ ≤ ‖(n : ℝ)⁻¹ • (F^[r] (F^[k * q] x₀) - F^[k * q] x₀)‖ + ‖((r : ℝ) / (n : ℝ)) • v‖ :=
      norm_sub_le _ _
    _ ≤ (n : ℝ)⁻¹ * ((q : ℝ) * M) + (n : ℝ)⁻¹ * ((q : ℝ) * ‖v‖) :=
      add_le_add hrem_scaled htail_norm
    _ = (n : ℝ)⁻¹ * ((q : ℝ) * (M + ‖v‖)) := by ring

/-- For a two-dimensional torus lift `F`, if `F^[q] x₀ = intShift2D p x₀` with `q ≠ 0`, then
`(p.1 / q, p.2 / q) ∈ pointwiseRotationSet F`. -/
theorem periodicOrbit_mem_pointwiseRotationSet {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F)
    {q : ℕ} (hq : q ≠ 0) {p : ℤ × ℤ} {x₀ : ℝ × ℝ} (hper : F^[q] x₀ = intShift2D p x₀) :
    ((p.1 : ℝ) / (q : ℝ), (p.2 : ℝ) / (q : ℝ)) ∈ pointwiseRotationSet F := by
  refine ⟨x₀, ?_⟩
  obtain ⟨M, hM0, hM⟩ := hF.exists_norm_torusLiftDisplacement_le
  let v : ℝ × ℝ := ((p.1 : ℝ) / (q : ℝ), (p.2 : ℝ) / (q : ℝ))
  rw [Metric.tendsto_atTop]
  intro ε hε
  let N₀ : ℕ := Nat.ceil ((2 * (‖v‖ + M + 1) * (q : ℝ)) / ε) + q + 1
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  have hbound :=
    IsTorusLift2D.norm_avgDisplacement2D_periodicOrbit_sub_le hF hq hper hM0 hM hn_pos_nat
  have hn_gt : (2 * (‖v‖ + M + 1) * (q : ℝ)) / ε < (n : ℝ) := by
    have hceil := Nat.le_ceil ((2 * (‖v‖ + M + 1) * (q : ℝ)) / ε)
    have hn_le : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hN₀ : (N₀ : ℝ) = (Nat.ceil ((2 * (‖v‖ + M + 1) * (q : ℝ)) / ε) : ℝ) + (q : ℝ) + 1 := by
      dsimp only [N₀]
      push_cast
      ring
    linarith
  have hlt : (n : ℝ)⁻¹ * ((q : ℝ) * (M + ‖v‖)) < ε := by
    rw [inv_mul_lt_iff₀ hn_pos]
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    have hdiv_lt : 2 * (‖v‖ + M + 1) * (q : ℝ) < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn_gt
    nlinarith [norm_nonneg v]
  rw [dist_eq_norm]
  exact hbound.trans_lt hlt

/-- For a two-dimensional torus lift `F`, if `F^[q] x₀ = intShift2D p x₀` with `q ≠ 0`, then
`(p.1 / q, p.2 / q) ∈ mzRotationSet F`. -/
theorem periodicOrbit_mem_mzRotationSet {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F)
    {q : ℕ} (hq : q ≠ 0) {p : ℤ × ℤ} {x₀ : ℝ × ℝ} (hper : F^[q] x₀ = intShift2D p x₀) :
    ((p.1 : ℝ) / (q : ℝ), (p.2 : ℝ) / (q : ℝ)) ∈ mzRotationSet F :=
  pointwiseRotationSet_subset_mzRotationSet F (periodicOrbit_mem_pointwiseRotationSet hF hq hper)

private lemma closure_iUnion_range_avgDisplacement2D_subset_closedBall
    {F : ℝ × ℝ → ℝ × ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : ℝ × ℝ, ‖torusLiftDisplacement F x‖ ≤ M) (k : ℕ) :
    closure (⋃ n > k, Set.range (avgDisplacement2D F n)) ⊆ Metric.closedBall (0 : ℝ × ℝ) M := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  rintro w ⟨_, ⟨n, rfl⟩, _, ⟨_, rfl⟩, x, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact _root_.Dynamics.IsTorusLift2D.norm_avgDisplacement2D_le hM0 hM n x

/-- For any two-dimensional torus lift `F`, `mzRotationSet F` is compact. -/
theorem IsTorusLift2D.isCompact_mzRotationSet {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F) :
    IsCompact (mzRotationSet F) := by
  obtain ⟨M, hM0, hM⟩ := hF.exists_norm_torusLiftDisplacement_le
  refine (isCompact_closedBall (0 : ℝ × ℝ) M).of_isClosed_subset (isClosed_mzRotationSet F) ?_
  intro v hv
  exact closure_iUnion_range_avgDisplacement2D_subset_closedBall hM0 hM 1
    ((mem_mzRotationSet_iff F v).mp hv 1 zero_lt_one)

/-- For any two-dimensional torus lift `F`, `mzRotationSet F` is nonempty. -/
theorem IsTorusLift2D.mzRotationSet_nonempty {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F) :
    (mzRotationSet F).Nonempty := by
  obtain ⟨M, hM0, hM⟩ := hF.exists_norm_torusLiftDisplacement_le
  let C : ℕ → Set (ℝ × ℝ) := fun m ↦ closure (⋃ n > m + 1, Set.range (avgDisplacement2D F n))
  have hC_closed : ∀ m, IsClosed (C m) := fun _ ↦ isClosed_closure
  have hC_nonempty : ∀ m, (C m).Nonempty := fun m ↦
    ⟨avgDisplacement2D F (m + 2) (0, 0),
      subset_closure (Set.mem_iUnion₂.mpr ⟨m + 2, by omega, (0, 0), rfl⟩)⟩
  have hC_mono : Antitone C := fun m₁ m₂ hm ↦ closure_mono <| Set.iUnion₂_mono' fun n hn ↦
    ⟨n, by omega, Set.Subset.rfl⟩
  have hC_compact : IsCompact (C 0) :=
    (isCompact_closedBall (0 : ℝ × ℝ) M).of_isClosed_subset (hC_closed 0)
      (closure_iUnion_range_avgDisplacement2D_subset_closedBall hM0 hM 1)
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C (fun m ↦ hC_mono (Nat.le_succ m)) hC_nonempty hC_compact hC_closed
  refine ⟨v, (mem_mzRotationSet_iff F v).mpr fun m _ ↦ ?_⟩
  have hsub : C m ⊆ closure (⋃ n > m, Set.range (avgDisplacement2D F n)) :=
    closure_mono <| Set.iUnion₂_mono' fun n hn ↦ ⟨n, by omega, Set.Subset.rfl⟩
  exact hsub (Set.mem_iInter.mp hv m)

/-- Krylov–Bogoliubov inclusion `mzRotationSet F ⊆ measureRotationSet F` for any two-dimensional
torus lift `F`. -/
theorem IsTorusLift2D.mzRotationSet_subset_measureRotationSet {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) : mzRotationSet F ⊆ measureRotationSet F := by
  -- Step 1: Approximate `v ∈ mzRotationSet F` by `nSeq j`-step average displacements.
  intro v hv
  have hex : ∀ j : ℕ, ∃ n > j + 1, ∃ x : ℝ × ℝ,
      dist (avgDisplacement2D F n x) v < ((j : ℝ) + 1)⁻¹ := fun j ↦ by
    obtain ⟨w, hw_un, hw_dist⟩ := Metric.mem_closure_iff.mp
      ((mem_mzRotationSet_iff F v).mp hv (j + 1) (Nat.succ_pos j))
      (((j : ℝ) + 1)⁻¹) (by positivity)
    rcases Set.mem_iUnion₂.mp hw_un with ⟨n, hn, x, rfl⟩
    exact ⟨n, hn, x, by rwa [dist_comm]⟩
  choose nSeq hn_gt xSeq hx_dist using hex
  have hn_ne : ∀ j, nSeq j ≠ 0 := fun j ↦ by
    have := hn_gt j
    omega
  -- Step 2: Extract a weak-* convergent subsequence of empirical measures on the two-torus.
  let ν : ℕ → ProbabilityMeasure (UnitAddTorus (Fin 2)) := fun j ↦
    empiricalDiracProb (nSeq j) (hn_ne j) (fun i ↦ torusProj2D (F^[i] (xSeq j)))
  obtain ⟨μ, _, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (fun j ↦ mem_univ (ν j))
  have hm_tendsto : Tendsto (nSeq ∘ φ) atTop atTop := Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨b, fun k hk ↦ by
      dsimp only [Function.comp_apply]
      have hgt := hn_gt (φ k)
      have hle : k ≤ φ k := hφ_mono.id_le k
      omega⟩
  have hconv : ∀ (g : ℝ × ℝ → ℝ) (hgp : IsZ2Periodic g) (hgc : Continuous g),
      Tendsto (fun k ↦ periodicOrbitExpectation2D F (nSeq (φ k)) (xSeq (φ k)) g) atTop
        (𝓝 (torusMeasureExpectation2D μ g)) := fun g hgp hgc ↦ by
    rw [torusMeasureExpectation2D_of_isZ2Periodic μ hgp hgc]
    exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim)
      (BoundedContinuousFunction.mkOfCompact (descendTorus2D g hgp hgc))).congr fun k ↦
      integral_empiricalDiracProb_descendTorus2D F (hn_ne (φ k)) (xSeq (φ k)) hgp hgc
  -- Step 3: Conclude `torusMeasureExpectation2D μ` is `F`-invariant with rotation vector `v`.
  refine ⟨torusMeasureExpectation2D μ,
    hF.isInvariantExpectation2D_of_tendsto_periodicOrbitExpectation2D hm_tendsto (xSeq ∘ φ) hconv,
    ?_⟩
  have havg_lim : Tendsto (fun k ↦ avgDisplacement2D F (nSeq (φ k)) (xSeq (φ k))) atTop (𝓝 v) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun k hk ↦ (hx_dist (φ k)).trans (inv_lt_of_inv_lt₀ hε ?_)⟩
    have hle : (N : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hk.trans (hφ_mono.id_le k))
    linarith
  have hcoord : ∀ k, avgDisplacement2D F (nSeq (φ k)) (xSeq (φ k)) =
      (periodicOrbitExpectation2D F (nSeq (φ k)) (xSeq (φ k))
        (fun x ↦ (torusLiftDisplacement F x).1),
       periodicOrbitExpectation2D F (nSeq (φ k)) (xSeq (φ k))
        (fun x ↦ (torusLiftDisplacement F x).2)) := fun k ↦ by
    have htel := iterate_sub_eq_sum_torusLiftDisplacement F (nSeq (φ k)) (xSeq (φ k))
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [avgDisplacement2D_fst, congr_arg Prod.fst htel, periodicOrbitExpectation2D_apply]
    · rw [avgDisplacement2D_snd, congr_arg Prod.snd htel, periodicOrbitExpectation2D_apply]
  have hlim_pair : Tendsto (fun k ↦ avgDisplacement2D F (nSeq (φ k)) (xSeq (φ k))) atTop
      (𝓝 (torusMeasureExpectation2D μ (fun x ↦ (torusLiftDisplacement F x).1),
          torusMeasureExpectation2D μ (fun x ↦ (torusLiftDisplacement F x).2))) := by
    simp_rw [hcoord]
    exact (hconv _ hF.isZ2Periodic_torusLiftDisplacement_fst
      hF.continuous_torusLiftDisplacement_fst).prodMk_nhds
      (hconv _ hF.isZ2Periodic_torusLiftDisplacement_snd
        hF.continuous_torusLiftDisplacement_snd)
  exact tendsto_nhds_unique havg_lim hlim_pair

/-- For any two-dimensional torus lift `F`, `convexHull ℝ (mzRotationSet F) ⊆ measureRotationSet F`.
-/
theorem IsTorusLift2D.convexHull_mzRotationSet_subset_measureRotationSet {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) : convexHull ℝ (mzRotationSet F) ⊆ measureRotationSet F :=
  convexHull_min (IsTorusLift2D.mzRotationSet_subset_measureRotationSet hF)
    (convex_measureRotationSet F)

/-- For any two-dimensional torus lift `F`, `measureRotationSet F` is nonempty. -/
theorem IsTorusLift2D.measureRotationSet_nonempty {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F) :
    (measureRotationSet F).Nonempty :=
  (IsTorusLift2D.mzRotationSet_nonempty hF).mono
    (IsTorusLift2D.mzRotationSet_subset_measureRotationSet hF)

/-- Hahn–Banach separation for rotation sets: for any two-dimensional torus lift `F`, the measure
rotation set `measureRotationSet F` is contained in `closure (convexHull ℝ (mzRotationSet F))`. -/
theorem IsTorusLift2D.measureRotationSet_subset_closure_convexHull_mzRotationSet
    {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F) :
    measureRotationSet F ⊆ closure (convexHull ℝ (mzRotationSet F)) := by
  -- Step 1: Separate `v ∈ measureRotationSet F` from `closure (convexHull ℝ (mzRotationSet F))`.
  rintro v ⟨E, hE, hv⟩
  by_contra hv_not
  obtain ⟨f, u, hfu, hfb⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (mzRotationSet F)).closure isClosed_closure hv_not
  have hf_decomp (p : ℝ × ℝ) : f p = f (1, 0) * p.1 + f (0, 1) * p.2 := by
    have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  -- Step 2: For each `m`, find `x m` with `f (avgDisplacement2D F (m + 2) (x m)) ≤ u`.
  have hex : ∀ m : ℕ, ∃ x : ℝ × ℝ, f (avgDisplacement2D F (m + 2) x) ≤ u := fun m ↦ by
    by_contra! hgt
    let g₁ : ℝ × ℝ → ℝ := fun x ↦ (avgDisplacement2D F (m + 2) x).1
    let g₂ : ℝ × ℝ → ℝ := fun x ↦ (avgDisplacement2D F (m + 2) x).2
    have hg₁_p : IsZ2Periodic g₁ := hF.isZ2Periodic_avgDisplacement2D_fst (m + 2)
    have hg₂_p : IsZ2Periodic g₂ := hF.isZ2Periodic_avgDisplacement2D_snd (m + 2)
    have hg₁_c : Continuous g₁ := hF.continuous_avgDisplacement2D_fst (m + 2)
    have hg₂_c : Continuous g₂ := hF.continuous_avgDisplacement2D_snd (m + 2)
    let g : ℝ × ℝ → ℝ := f (1, 0) • g₁ + f (0, 1) • g₂
    have hg_p : IsZ2Periodic g := (hg₁_p.smul (f (1, 0))).add (hg₂_p.smul (f (0, 1)))
    have hg_c : Continuous g := (continuous_const.mul hg₁_c).add (continuous_const.mul hg₂_c)
    have havg := hE.map_avgDisplacement2D hF (by omega : m + 2 ≠ 0)
    have hEg₁ : E g₁ = v.1 := (congr_arg Prod.fst havg).trans (congr_arg Prod.fst hv.symm)
    have hEg₂ : E g₂ = v.2 := (congr_arg Prod.snd havg).trans (congr_arg Prod.snd hv.symm)
    have hEg : E g = f v := by
      rw [hE.linear (f (1, 0)) (f (0, 1)) hg₁_p hg₁_c hg₂_p hg₂_c, hEg₁, hEg₂, hf_decomp v]
    have hpos : 0 ≤ E ((1 : ℝ) • g + (-u) • fun _ ↦ 1) :=
      hE.nonneg ((hg_p.smul 1).add ((isZ2Periodic_const 1).smul (-u)))
        ((continuous_const.mul hg_c).add continuous_const) fun x ↦ by
        have hfx := (hgt x).le
        rw [hf_decomp (avgDisplacement2D F (m + 2) x)] at hfx
        dsimp only [g, g₁, g₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
    have hlin := hE.linear 1 (-u) hg_p hg_c (isZ2Periodic_const 1) continuous_const
    rw [hEg, hE.map_one] at hlin
    linarith
  -- Step 3: Extract a cluster point `w ∈ mzRotationSet F` with `f w ≤ u`, contradicting `u < f w`.
  choose x hx_le using hex
  obtain ⟨M, hM0, hM⟩ := hF.exists_norm_torusLiftDisplacement_le
  obtain ⟨w, _, ψ, hψ_mono, hψ_tendsto⟩ := (isCompact_closedBall (0 : ℝ × ℝ) M).tendsto_subseq
    fun m ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact _root_.Dynamics.IsTorusLift2D.norm_avgDisplacement2D_le hM0 hM (m + 2) (x m)
  have hw_mz : w ∈ mzRotationSet F := (mem_mzRotationSet_iff F w).mpr fun m _ ↦
    mem_closure_of_tendsto hψ_tendsto (Filter.eventually_atTop.mpr ⟨m, fun k (hk : m ≤ k) ↦
      Set.mem_iUnion₂.mpr
        ⟨ψ k + 2, by have hk_le : k ≤ ψ k := hψ_mono.id_le k; omega, x (ψ k), rfl⟩⟩)
  have hfw_le : f w ≤ u := le_of_tendsto ((f.continuous.tendsto w).comp hψ_tendsto)
    (Filter.Eventually.of_forall fun k ↦ hx_le (ψ k))
  linarith [hfb w (subset_closure (subset_convexHull ℝ (mzRotationSet F) hw_mz))]

/-- Misiurewicz–Ziemian measure-convex-hull identity: for any two-dimensional torus lift `F`, the
measure rotation set `measureRotationSet F` coincides with `convexHull ℝ (mzRotationSet F)`. -/
theorem IsTorusLift2D.measureRotationSet_eq_convexHull_mzRotationSet {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) : measureRotationSet F = convexHull ℝ (mzRotationSet F) := by
  apply Set.Subset.antisymm
  · have hclosed : IsClosed (convexHull ℝ (mzRotationSet F)) :=
      (IsTorusLift2D.isCompact_mzRotationSet hF).convexHull.isClosed
    simpa [hclosed.closure_eq] using
      IsTorusLift2D.measureRotationSet_subset_closure_convexHull_mzRotationSet hF
  · exact IsTorusLift2D.convexHull_mzRotationSet_subset_measureRotationSet hF

/-- For any two-dimensional torus lift `F`, `measureRotationSet F` is compact. -/
theorem IsTorusLift2D.isCompact_measureRotationSet {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F) :
    IsCompact (measureRotationSet F) := by
  rw [IsTorusLift2D.measureRotationSet_eq_convexHull_mzRotationSet hF]
  exact (IsTorusLift2D.isCompact_mzRotationSet hF).convexHull

/-- For any two-dimensional torus lift `F`, `measureRotationSet F` is closed. -/
theorem IsTorusLift2D.isClosed_measureRotationSet {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F) :
    IsClosed (measureRotationSet F) :=
  (IsTorusLift2D.isCompact_measureRotationSet hF).isClosed

end RotationSetCompactnessConvexity

/-! ### Lattice-Shift Equivariance and Planar Translations -/

section ShiftEquivarianceAndTranslations

/-- Shifting a torus lift `F` by `k : ℤ × ℤ` translates `mzRotationSet F` by `intShift2D k`. -/
theorem mzRotationSet_intShift2D {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F) (k : ℤ × ℤ) :
    mzRotationSet (intShift2D k ∘ F) = intShift2D k '' mzRotationSet F := by
  have hrange : ∀ {n : ℕ}, n ≠ 0 →
      Set.range (avgDisplacement2D (intShift2D k ∘ F) n) =
        homeomorphIntShift2D k '' Set.range (avgDisplacement2D F n) := by
    intro n hn
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨avgDisplacement2D F n x, ⟨x, rfl⟩,
        (hF.avgDisplacement2D_intShift2D_comp k hn x).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, hF.avgDisplacement2D_intShift2D_comp k hn x⟩
  have hunion : ∀ {m : ℕ}, 0 < m →
      (⋃ n > m, Set.range (avgDisplacement2D (intShift2D k ∘ F) n)) =
        homeomorphIntShift2D k '' ⋃ n > m, Set.range (avgDisplacement2D F n) := fun hm ↦ by
    rw [Set.image_iUnion₂]
    exact Set.iUnion₂_congr fun n hn ↦ hrange (Nat.ne_of_gt (Nat.lt_of_lt_of_le hm hn.le))
  ext w
  constructor
  · intro hw
    refine ⟨(homeomorphIntShift2D k).symm w, (mem_mzRotationSet_iff F _).mpr fun m hm ↦ ?_,
      (homeomorphIntShift2D k).apply_symm_apply w⟩
    have hwm := (mem_mzRotationSet_iff _ w).mp hw m hm
    rw [hunion hm, ← Homeomorph.image_closure] at hwm
    rcases hwm with ⟨u, hu, rfl⟩
    rwa [(homeomorphIntShift2D k).symm_apply_apply]
  · rintro ⟨v, hv, rfl⟩
    refine (mem_mzRotationSet_iff _ _).mpr fun m hm ↦ ?_
    rw [hunion hm, ← Homeomorph.image_closure]
    exact ⟨v, (mem_mzRotationSet_iff F v).mp hv m hm, rfl⟩

/-- The torus rotation set `torusRotationSet F` is independent of the choice of shifted lift
`intShift2D k ∘ F`. -/
theorem torusRotationSet_intShift2D_eq {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F) (k : ℤ × ℤ) :
    torusRotationSet (intShift2D k ∘ F) = torusRotationSet F := by
  ext w
  simp only [mem_torusRotationSet_iff, mzRotationSet_intShift2D hF k]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, l, rfl⟩
    exact ⟨v, hv, l + k, (intShift2D_add l k v).symm⟩
  · rintro ⟨v, hv, l, rfl⟩
    refine ⟨intShift2D k v, ⟨v, hv, rfl⟩, l - k, ?_⟩
    rw [← intShift2D_add, sub_add_cancel]

/-- The pointwise rotation set of the planar translation `x ↦ x + v` is `{v}`. -/
@[simp] theorem pointwiseRotationSet_add_const (v : ℝ × ℝ) :
    pointwiseRotationSet (fun x ↦ x + v) = {v} := by
  ext w
  simp only [mem_pointwiseRotationSet_iff, Set.mem_singleton_iff]
  have hlim : ∀ x : ℝ × ℝ,
      Filter.Tendsto (fun n : ℕ ↦ avgDisplacement2D (fun y ↦ y + v) n x) Filter.atTop (nhds v) :=
    fun x ↦ tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
      ⟨1, fun n hn ↦ (avgDisplacement2D_add_const v (by omega) x).symm⟩)
  exact ⟨fun ⟨x, hx⟩ ↦ tendsto_nhds_unique hx (hlim x), fun hw ↦ ⟨(0, 0), hw ▸ hlim (0, 0)⟩⟩

/-- The Misiurewicz–Ziemian rotation set of the planar translation `x ↦ x + v` is `{v}`. -/
@[simp] theorem mzRotationSet_add_const (v : ℝ × ℝ) :
    mzRotationSet (fun x ↦ x + v) = {v} := by
  apply Set.Subset.antisymm
  · intro w hw
    have hw1 := (mem_mzRotationSet_iff _ w).mp hw 1 zero_lt_one
    have hunion : (⋃ n > 1, Set.range (avgDisplacement2D (fun y ↦ y + v) n)) = {v} := by
      ext u
      simp only [Set.mem_iUnion, Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, hn, x, rfl⟩
        exact avgDisplacement2D_add_const v (by omega) x
      · intro hu
        subst hu
        exact ⟨2, by omega, (0, 0), avgDisplacement2D_add_const u (by omega) (0, 0)⟩
    simpa [hunion] using hw1
  · rw [← pointwiseRotationSet_add_const v]
    exact pointwiseRotationSet_subset_mzRotationSet _

/-- The measure rotation set of the planar translation `x ↦ x + v` is `{v}`. -/
@[simp] theorem measureRotationSet_add_const (v : ℝ × ℝ) :
    measureRotationSet (fun x ↦ x + v) = {v} := by
  rw [IsTorusLift2D.measureRotationSet_eq_convexHull_mzRotationSet (isTorusLift2D_add_const v),
    mzRotationSet_add_const, convexHull_singleton]

private lemma id_eq_add_zero_prod : (id : ℝ × ℝ → ℝ × ℝ) = fun x ↦ x + (0, 0) := by
  ext <;> simp

/-- The pointwise rotation set of the planar identity map is `{(0, 0)}`. -/
@[simp] theorem pointwiseRotationSet_id :
    pointwiseRotationSet id = {((0 : ℝ), (0 : ℝ))} := by
  rw [id_eq_add_zero_prod, pointwiseRotationSet_add_const]

/-- The Misiurewicz–Ziemian rotation set of the planar identity map is `{(0, 0)}`. -/
@[simp] theorem mzRotationSet_id :
    mzRotationSet id = {((0 : ℝ), (0 : ℝ))} := by
  rw [id_eq_add_zero_prod, mzRotationSet_add_const]

/-- The measure rotation set of the planar identity map is `{(0, 0)}`. -/
@[simp] theorem measureRotationSet_id :
    measureRotationSet id = {((0 : ℝ), (0 : ℝ))} := by
  rw [id_eq_add_zero_prod, measureRotationSet_add_const]

/-- For the planar translation `x ↦ x + v`, `mzRotationSet` equals the convex hull of
`pointwiseRotationSet`. -/
theorem mzRotationSet_eq_convexHull_pointwiseRotationSet_add_const (v : ℝ × ℝ) :
    mzRotationSet (fun x ↦ x + v) = convexHull ℝ (pointwiseRotationSet (fun x ↦ x + v)) := by
  simp

/-- For the planar translation `x ↦ x + v`, `mzRotationSet` equals the convex hull of
`measureRotationSet`. -/
theorem mzRotationSet_eq_convexHull_measureRotationSet_add_const (v : ℝ × ℝ) :
    mzRotationSet (fun x ↦ x + v) = convexHull ℝ (measureRotationSet (fun x ↦ x + v)) := by
  simp

-- Non-vacuity and non-tautology sanity witnesses for planar translations and `id`.
example (v : ℝ × ℝ) : v ∈ mzRotationSet (fun x ↦ x + v) := by
  simp

example : ((1 : ℝ), (0 : ℝ)) ∉ mzRotationSet id := by
  rw [mzRotationSet_id, Set.mem_singleton_iff, Prod.ext_iff]
  norm_num

example : ((1 / 2 : ℝ), (0 : ℝ)) ∉ torusRotationSet id := by
  rintro ⟨v, hv, k, hkv⟩
  rw [mzRotationSet_id, Set.mem_singleton_iff] at hv
  subst hv
  have hfst : (1 / 2 : ℝ) = (k.1 : ℝ) := by simpa using congr_arg Prod.fst hkv
  have h2k : (1 : ℤ) = 2 * k.1 :=
    Int.cast_injective (by push_cast; linarith : ((1 : ℤ) : ℝ) = ((2 * k.1 : ℤ) : ℝ))
  omega

end ShiftEquivarianceAndTranslations

end PaperLib.Dynamics
