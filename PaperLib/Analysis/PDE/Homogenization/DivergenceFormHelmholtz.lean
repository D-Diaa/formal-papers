/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.Sobolev.ComplexW12.ZeroLoc
public import PaperLib.Dynamics.Ergodic.StationaryRandomField
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient

/-!
# Divergence-Form Helmholtz Transmission and Stochastic Homogenization Carriers

Paper-independent PDE, geometric, composite-medium, and stochastic homogenization foundations in
`EuclideanSpace ℝ (Fin d)` for divergence-form Helmholtz transmission problems, proved entirely
under standard Lean axioms:

1. **Centered unit cubes, $\varepsilon$-paving, tubular neighborhoods, and corrector growth rate**:
   defines `centeredUnitCube`, `scaledCenteredCube`, `cubePaving`, `correctorGrowthRate`,
   `innerBoundaryComplement`, `outerNeighborhood`, and the dimension-uniform domain predicate
   `IsBoundedCkDomain` (covering $d = 1$ open connected bounded intervals and $d \ge 2$ bounded
   $C^{k,0}$ domains), proving compactness, Lebesgue volume formulas, finite paving bounds
   $\varepsilon^d \#P_\varepsilon(B) \le C$, monotonicity, and $\varepsilon \mu_d(\varepsilon^{-1})
   \to 0$.
2. **Incident plane waves**: defines `incidentPlaneWave` for arbitrary complex wavenumbers
   $k \in \mathbb{C}$, establishing $C^\infty$ smoothness, modulus formula
   $\exp(-\mathrm{Im}(k) \langle \theta, x \rangle)$, and unit modulus for real wavenumbers.
3. **Uniformly elliptic coefficients and two- and three-phase composite media**: defines
   `IsUniformlyEllipticCoeff`, `IsUniformlyBoundedScalar`, `twoPhaseMatrix`, `threePhaseMatrix`,
   `twoPhaseScalar`, `threePhaseScalar`, and `rescaledField`, proving that positive-definite real
   matrices and piecewise-constant two- and three-phase media are uniformly elliptic and bounded
   on $\mathbb{R}^d$.
4. **Complex matrix-weighted gradient pairings, broken $H^1$ spaces, and correctors**: defines
   `matrixComplexGradInner`, `helmholtzVolumePairing`, `BrokenW12Complex`, `MemW12Loc`,
   `correctorWeakGrad`, `IsStationaryCorrector`, `stochasticHomogenizedMatrix`,
   `homogenizedScalar`, `correctorFluxResidual`, and `IsExtendedCorrector`, together with
   constant-coefficient positive, non-symmetric matrix, and degenerate negative witnesses.

## Main declarations

* `EllipticHomogenization.centeredUnitCube`, `EllipticHomogenization.scaledCenteredCube`,
  `EllipticHomogenization.cubePaving`, `EllipticHomogenization.ncard_cubePaving_le`,
  `EllipticHomogenization.correctorGrowthRate`,
  `EllipticHomogenization.tendsto_mul_correctorGrowthRate_inv`,
  `EllipticHomogenization.innerBoundaryComplement`, `EllipticHomogenization.outerNeighborhood`,
  `EllipticHomogenization.IsBoundedCkDomain`, `EllipticHomogenization.isBoundedCkDomain_ball`.
* `EllipticHomogenization.incidentPlaneWave`, `EllipticHomogenization.contDiff_incidentPlaneWave`,
  `EllipticHomogenization.norm_incidentPlaneWave`.
* `EllipticHomogenization.IsUniformlyEllipticCoeff`,
  `EllipticHomogenization.IsUniformlyBoundedScalar`, `EllipticHomogenization.twoPhaseMatrix`,
  `EllipticHomogenization.threePhaseMatrix`, `EllipticHomogenization.twoPhaseScalar`,
  `EllipticHomogenization.threePhaseScalar`, `EllipticHomogenization.rescaledField`,
  `EllipticHomogenization.posDef_exists_uniformlyElliptic_const`,
  `EllipticHomogenization.twoPhaseMatrix_uniformlyElliptic`,
  `EllipticHomogenization.threePhaseMatrix_uniformlyElliptic`,
  `EllipticHomogenization.twoPhaseScalar_uniformlyBounded`,
  `EllipticHomogenization.threePhaseScalar_uniformlyBounded`.
* `EllipticHomogenization.matrixComplexGradInner`, `EllipticHomogenization.helmholtzVolumePairing`,
  `EllipticHomogenization.BrokenW12Complex`, `EllipticHomogenization.MemW12Loc`,
  `EllipticHomogenization.correctorWeakGrad`, `EllipticHomogenization.IsStationaryCorrector`,
  `EllipticHomogenization.stochasticHomogenizedMatrix`,
  `EllipticHomogenization.homogenizedScalar`, `EllipticHomogenization.correctorFluxResidual`,
  `EllipticHomogenization.IsExtendedCorrector`,
  `EllipticHomogenization.isStationaryCorrector_const_one_zero`,
  `EllipticHomogenization.stochasticHomogenizedMatrix_const_zero`,
  `EllipticHomogenization.stochasticHomogenizedMatrix_nonsym_witness`,
  `EllipticHomogenization.isExtendedCorrector_const_one_zero`,
  `EllipticHomogenization.not_isUniformlyEllipticCoeff_zero`.
-/

public section

namespace EllipticHomogenization

noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal
  Pointwise RealInnerProductSpace Topology

/-! ### 1. Centered Unit Cubes, $\varepsilon$-Paving, Neighborhoods, and Corrector Growth -/

section CubePavingAndDomains

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℤᵈ" => Fin d → ℤ

/-- Unit cube $[-1/2, 1/2]^d + x \subseteq \mathbb{R}^d$ centered at $x$. -/
def centeredUnitCube (x : ℝᵈ) : Set ℝᵈ :=
  {y | ∀ i, x i - 1 / 2 ≤ y i ∧ y i ≤ x i + 1 / 2}

/-- Definitional unfolding of `centeredUnitCube`. -/
theorem centeredUnitCube_def (x : ℝᵈ) :
    centeredUnitCube x = {y | ∀ i, x i - 1 / 2 ≤ y i ∧ y i ≤ x i + 1 / 2} := by rfl

@[simp, grind =]
theorem mem_centeredUnitCube_iff {x y : ℝᵈ} :
    y ∈ centeredUnitCube x ↔ ∀ i, x i - 1 / 2 ≤ y i ∧ y i ≤ x i + 1 / 2 := by exact Iff.rfl

private lemma preimage_centeredUnitCube (x : ℝᵈ) :
    (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' centeredUnitCube x =
      Set.Icc (fun i ↦ x i - 1 / 2) (fun i ↦ x i + 1 / 2) := by
  ext y
  simp only [Set.mem_preimage, mem_centeredUnitCube_iff, Set.mem_Icc, Pi.le_def, forall_and]

/-- Every `centeredUnitCube x` is compact in $\mathbb{R}^d$. -/
theorem isCompact_centeredUnitCube (x : ℝᵈ) : IsCompact (centeredUnitCube x) := by
  have himg : centeredUnitCube x = (@WithLp.toLp 2 (Fin d → ℝ)) ''
      Set.Icc (fun i ↦ x i - 1 / 2) (fun i ↦ x i + 1 / 2) := by
    rw [← preimage_centeredUnitCube x, Set.image_preimage_eq _ (WithLp.toLp_surjective 2)]
  rw [himg]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ)

/-- Every `centeredUnitCube x` is Borel measurable in $\mathbb{R}^d$. -/
theorem measurableSet_centeredUnitCube (x : ℝᵈ) : MeasurableSet (centeredUnitCube x) :=
  (isCompact_centeredUnitCube x).measurableSet

/-- Every `centeredUnitCube x` has unit Lebesgue volume. -/
theorem volume_centeredUnitCube (x : ℝᵈ) : volume (centeredUnitCube x) = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (measurableSet_centeredUnitCube x).nullMeasurableSet,
    preimage_centeredUnitCube x, Real.volume_Icc_pi]
  simp_rw [show ∀ i : Fin d, (x i + 1 / 2) - (x i - 1 / 2) = 1 from fun _ ↦ by ring]
  simp

/-- $\varepsilon$-scaled cube $\varepsilon([-1/2, 1/2]^d + z) \subseteq \mathbb{R}^d$ centered at
$\varepsilon z$. -/
def scaledCenteredCube (ε : ℝ) (z : ℤᵈ) : Set ℝᵈ :=
  (fun y ↦ ε • y) '' centeredUnitCube (WithLp.toLp 2 fun i ↦ (z i : ℝ))

/-- Definitional unfolding of `scaledCenteredCube`. -/
theorem scaledCenteredCube_def (ε : ℝ) (z : ℤᵈ) :
    scaledCenteredCube ε z =
      (fun y ↦ ε • y) '' centeredUnitCube (WithLp.toLp 2 fun i ↦ (z i : ℝ)) := by rfl

/-- Membership characterization for `scaledCenteredCube ε z` when $\varepsilon > 0$. -/
theorem mem_scaledCenteredCube_iff {ε : ℝ} (hε : 0 < ε) {z : ℤᵈ} {x : ℝᵈ} :
    x ∈ scaledCenteredCube ε z ↔
      ∀ i, ε * (z i : ℝ) - ε / 2 ≤ x i ∧ x i ≤ ε * (z i : ℝ) + ε / 2 := by
  rw [scaledCenteredCube_def]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    obtain ⟨h1, h2⟩ := (mem_centeredUnitCube_iff.mp hy) i
    simp only [PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    constructor <;> nlinarith
  · intro hx
    refine ⟨ε⁻¹ • x, mem_centeredUnitCube_iff.mpr fun i ↦ ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hx i
      simp only [PiLp.smul_apply, smul_eq_mul]
      have h1' : ε * ((z i : ℝ) - 1 / 2) ≤ x i := by linarith
      have h2' : x i ≤ ε * ((z i : ℝ) + 1 / 2) := by linarith
      exact ⟨(le_inv_mul_iff₀ hε).mpr h1', (inv_mul_le_iff₀ hε).mpr h2'⟩
    · simp [smul_smul, mul_inv_cancel₀ hε.ne']

/-- Every `scaledCenteredCube ε z` is compact. -/
theorem isCompact_scaledCenteredCube (ε : ℝ) (z : ℤᵈ) : IsCompact (scaledCenteredCube ε z) := by
  rw [scaledCenteredCube_def]
  exact (isCompact_centeredUnitCube _).image (continuous_const_smul ε)

/-- Every `scaledCenteredCube ε z` is Borel measurable. -/
theorem measurableSet_scaledCenteredCube (ε : ℝ) (z : ℤᵈ) :
    MeasurableSet (scaledCenteredCube ε z) :=
  (isCompact_scaledCenteredCube ε z).measurableSet

/-- For $\varepsilon > 0$, `scaledCenteredCube ε z` has Lebesgue volume $\varepsilon^d$. -/
theorem volume_scaledCenteredCube {ε : ℝ} (hε : 0 < ε) (z : ℤᵈ) :
    volume (scaledCenteredCube ε z) = ENNReal.ofReal (ε ^ d) := by
  rw [scaledCenteredCube_def]
  change volume (ε • centeredUnitCube (WithLp.toLp 2 fun i ↦ (z i : ℝ))) = ENNReal.ofReal (ε ^ d)
  rw [Measure.addHaar_smul volume ε, volume_centeredUnitCube, mul_one,
    finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg hε.le d)]

/-- Lattice indices $P_\varepsilon(B) = \{z \in \mathbb{Z}^d : \varepsilon(\square_0 + z) \cap B
\neq \emptyset\}$ of $\varepsilon$-cubes intersecting $B$. -/
def cubePaving (ε : ℝ) (B : Set ℝᵈ) : Set ℤᵈ := {z | (scaledCenteredCube ε z ∩ B).Nonempty}

/-- Definitional unfolding of `cubePaving`. -/
theorem cubePaving_def (ε : ℝ) (B : Set ℝᵈ) :
    cubePaving ε B = {z | (scaledCenteredCube ε z ∩ B).Nonempty} := by rfl

@[simp, grind =]
theorem mem_cubePaving_iff {ε : ℝ} {B : Set ℝᵈ} {z : ℤᵈ} :
    z ∈ cubePaving ε B ↔ (scaledCenteredCube ε z ∩ B).Nonempty := by exact Iff.rfl

/-- For $\varepsilon > 0$ and bounded $B \subseteq \mathbb{R}^d$, `cubePaving ε B` is finite. -/
theorem finite_cubePaving {ε : ℝ} (hε : 0 < ε) {B : Set ℝᵈ} (hB : Bornology.IsBounded B) :
    (cubePaving ε B).Finite := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : ℝᵈ)
  let K : ℤ := ⌈(max R 0 + ε / 2) / ε⌉
  refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc (-K) K).subset fun z hz i _ ↦ ?_
  obtain ⟨x, hxCube, hxB⟩ := mem_cubePaving_iff.mp hz
  obtain ⟨h1, h2⟩ := (mem_scaledCenteredCube_iff hε).mp hxCube i
  have hxn : |x i| ≤ max R 0 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans
      ((mem_closedBall_zero_iff.mp (hR hxB)).trans (le_max_left R (0 : ℝ)))
  have hz_abs : |ε * (z i : ℝ)| ≤ max R 0 + ε / 2 := by
    rw [abs_le]; have hx_le := abs_le.mp hxn; constructor <;> linarith
  have hzi : |(z i : ℝ)| ≤ (max R 0 + ε / 2) / ε := by
    rw [abs_mul, abs_of_pos hε] at hz_abs; exact (le_div_iff₀' hε).mpr hz_abs
  have hb := abs_le.mp (hzi.trans (Int.le_ceil _))
  exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

/-- `Finset` presentation of `cubePaving ε B` for $\varepsilon > 0$ and bounded $B$. -/
def cubePavingFinset {ε : ℝ} (hε : 0 < ε) {B : Set ℝᵈ} (hB : Bornology.IsBounded B) :
    Finset ℤᵈ := (finite_cubePaving hε hB).toFinset

/-- Definitional unfolding of `cubePavingFinset`. -/
theorem cubePavingFinset_def {ε : ℝ} (hε : 0 < ε) {B : Set ℝᵈ} (hB : Bornology.IsBounded B) :
    cubePavingFinset hε hB = (finite_cubePaving hε hB).toFinset := by rfl

@[simp, grind =]
theorem mem_cubePavingFinset {ε : ℝ} {hε : 0 < ε} {B : Set ℝᵈ} {hB : Bornology.IsBounded B}
    {z : ℤᵈ} : z ∈ cubePavingFinset hε hB ↔ z ∈ cubePaving ε B := by
  rw [cubePavingFinset_def, Set.Finite.mem_toFinset]

/-- For $\varepsilon > 0$, the cubes indexed by `cubePaving ε B` cover $B$. -/
theorem subset_biUnion_cubePaving {ε : ℝ} (hε : 0 < ε) (B : Set ℝᵈ) :
    B ⊆ ⋃ z ∈ cubePaving ε B, scaledCenteredCube ε z := by
  intro x hxB
  let z : ℤᵈ := fun i ↦ ⌊x i / ε + 1 / 2⌋
  have hxCube : x ∈ scaledCenteredCube ε z := by
    rw [mem_scaledCenteredCube_iff hε]
    intro i
    have h1' : ε * (z i : ℝ) ≤ x i + ε / 2 := by
      have := mul_le_mul_of_nonneg_left (Int.floor_le (x i / ε + 1 / 2)) hε.le
      rw [mul_add, mul_div_cancel₀ _ hε.ne'] at this; linarith
    have h2' : x i + ε / 2 < ε * ((z i : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x i / ε + 1 / 2)) hε
      rw [mul_add, mul_div_cancel₀ _ hε.ne'] at this; linarith
    exact ⟨by linarith, by linarith⟩
  exact Set.mem_biUnion (mem_cubePaving_iff.mpr ⟨x, hxCube, hxB⟩) hxCube

private def halfOpenScaledCell (ε : ℝ) (z : ℤᵈ) : Set ℝᵈ :=
  {x | ∀ i, ε * (z i : ℝ) - ε / 2 ≤ x i ∧ x i < ε * (z i : ℝ) + ε / 2}

private lemma halfOpenScaledCell_subset_scaledCenteredCube {ε : ℝ} (hε : 0 < ε) (z : ℤᵈ) :
    halfOpenScaledCell ε z ⊆ scaledCenteredCube ε z := fun _ hx ↦
  (mem_scaledCenteredCube_iff hε).mpr fun i ↦ ⟨(hx i).1, (hx i).2.le⟩

private lemma measurableSet_halfOpenScaledCell (ε : ℝ) (z : ℤᵈ) :
    MeasurableSet (halfOpenScaledCell ε z) := by
  rw [show halfOpenScaledCell ε z = ⋂ i : Fin d, (fun x : ℝᵈ ↦ x i) ⁻¹'
      Set.Ico (ε * (z i : ℝ) - ε / 2) (ε * (z i : ℝ) + ε / 2) by
    ext x; simp [halfOpenScaledCell]]
  exact MeasurableSet.iInter fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable measurableSet_Ico

private lemma volume_halfOpenScaledCell {ε : ℝ} (hε : 0 < ε) (z : ℤᵈ) :
    volume (halfOpenScaledCell ε z) = ENNReal.ofReal (ε ^ d) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (measurableSet_halfOpenScaledCell ε z).nullMeasurableSet,
    show (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' halfOpenScaledCell ε z =
      Set.univ.pi fun i : Fin d ↦ Set.Ico (ε * (z i : ℝ) - ε / 2) (ε * (z i : ℝ) + ε / 2) by
      ext y; simp [halfOpenScaledCell],
    Real.volume_pi_Ico]
  simp_rw [show ∀ i : Fin d, (ε * (z i : ℝ) + ε / 2) - (ε * (z i : ℝ) - ε / 2) = ε
    from fun _ ↦ by ring]
  simp [ENNReal.ofReal_pow hε.le]

private lemma pairwiseDisjoint_halfOpenScaledCell {ε : ℝ} (hε : 0 < ε) :
    Pairwise (Disjoint on halfOpenScaledCell (d := d) ε) := by
  intro z w hzw
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hxz hxw
  apply hzw; ext i
  obtain ⟨hz1, hz2⟩ := hxz i; obtain ⟨hw1, hw2⟩ := hxw i
  have hlt1 : ε * (z i : ℝ) < ε * ((w i : ℝ) + 1) := by linarith
  have hlt2 : ε * (w i : ℝ) < ε * ((z i : ℝ) + 1) := by linarith
  have hi1 : z i < w i + 1 := by exact_mod_cast (lt_of_mul_lt_mul_left hlt1 hε.le)
  have hi2 : w i < z i + 1 := by exact_mod_cast (lt_of_mul_lt_mul_left hlt2 hε.le)
  omega

/-- For any bounded $B \subseteq \mathbb{R}^d$, there exists $C > 0$ such that
$\varepsilon^d \cdot \#(\mathrm{cubePaving}\,\varepsilon\,B) \le C$ for all
$0 < \varepsilon \le 1$. -/
theorem finset_cubePaving_card_le (d : ℕ) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ε ^ d * (cubePavingFinset hε hB).card ≤ C := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let M : ℝ := max R 0 + 1
  have hM : 0 < M := by positivity
  refine ⟨(2 * M) ^ d, by positivity, fun {ε} hε hε1 ↦ ?_⟩
  let S : Finset (Fin d → ℤ) := cubePavingFinset hε hB
  let box : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i, -M ≤ y i ∧ y i ≤ M}
  have hbox_pre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' box =
      Set.Icc (fun _ ↦ -M) (fun _ ↦ M) := by ext y; simp [box, Pi.le_def, forall_and]
  have hbox_meas : MeasurableSet box := by
    have himg : box = (@WithLp.toLp 2 (Fin d → ℝ)) '' Set.Icc (fun _ ↦ -M) (fun _ ↦ M) := by
      rw [← hbox_pre, Set.image_preimage_eq _ (WithLp.toLp_surjective 2)]
    rw [himg]
    exact (isCompact_Icc.image (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ)).measurableSet
  have hbox_vol : volume box = ENNReal.ofReal ((2 * M) ^ d) := by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hbox_meas.nullMeasurableSet,
      hbox_pre, Real.volume_Icc_pi]
    simp_rw [show M - -M = 2 * M from by ring]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * M)]
  have hsub : (⋃ z ∈ S, halfOpenScaledCell ε z) ⊆ box := by
    intro y hy i
    simp only [Set.mem_iUnion] at hy
    obtain ⟨z, hzS, hyz⟩ := hy
    obtain ⟨x, hxCube, hxB⟩ := mem_cubePaving_iff.mp (mem_cubePavingFinset.mp hzS)
    obtain ⟨hx1, hx2⟩ := (mem_scaledCenteredCube_iff hε).mp hxCube i
    have hyc := (mem_scaledCenteredCube_iff hε).mp
      (halfOpenScaledCell_subset_scaledCenteredCube hε z hyz) i
    have hxn : |x i| ≤ max R 0 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans
        ((mem_closedBall_zero_iff.mp (hR hxB)).trans (le_max_left R (0 : ℝ)))
    have hxb := abs_le.mp hxn
    constructor <;> linarith
  have hvol_le : (∑ z ∈ S, volume (halfOpenScaledCell ε z)) ≤ volume box := by
    rw [← measure_biUnion_finset (fun _ _ _ _ h ↦ pairwiseDisjoint_halfOpenScaledCell hε h)
      fun z _ ↦ measurableSet_halfOpenScaledCell ε z]
    exact measure_mono hsub
  simp_rw [volume_halfOpenScaledCell hε] at hvol_le
  rw [Finset.sum_const, nsmul_eq_mul, hbox_vol] at hvol_le
  have hvol_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hε.le d),
    ENNReal.toReal_ofReal (pow_nonneg (by positivity : 0 ≤ 2 * M) d)] at hvol_real
  linarith

/-- `Set.ncard` version of `finset_cubePaving_card_le`. -/
theorem ncard_cubePaving_le (d : ℕ) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ε ^ d * (cubePaving ε B).ncard ≤ C := by
  obtain ⟨C, hC, hle⟩ := finset_cubePaving_card_le d hB
  refine ⟨C, hC, fun {ε} hε hε1 ↦ ?_⟩
  rw [show (cubePaving ε B).ncard = (cubePavingFinset hε hB).card from by
    rw [cubePavingFinset_def, Set.ncard_eq_toFinset_card _ (finite_cubePaving hε hB)]]
  exact hle hε hε1

/-- Dimension-dependent stochastic corrector growth rate $\mu_d(y)$. -/
def correctorGrowthRate (d : ℕ) (y : ℝ) : ℝ :=
  if d = 1 then Real.sqrt y
  else if d = 2 then Real.sqrt |Real.log (2 + y)|
  else if 3 ≤ d then 1 else 0

/-- Definitional unfolding of `correctorGrowthRate`. -/
theorem correctorGrowthRate_def (d : ℕ) (y : ℝ) :
    correctorGrowthRate d y = if d = 1 then Real.sqrt y
      else if d = 2 then Real.sqrt |Real.log (2 + y)| else if 3 ≤ d then 1 else 0 := by rfl

@[simp]
theorem correctorGrowthRate_one (y : ℝ) : correctorGrowthRate 1 y = Real.sqrt y := by
  simp [correctorGrowthRate_def]

@[simp]
theorem correctorGrowthRate_two (y : ℝ) :
    correctorGrowthRate 2 y = Real.sqrt |Real.log (2 + y)| := by simp [correctorGrowthRate_def]

theorem correctorGrowthRate_ge_three {d : ℕ} (hd : 3 ≤ d) (y : ℝ) :
    correctorGrowthRate d y = 1 := by
  rw [correctorGrowthRate_def]
  have h1 : d ≠ 1 := by omega
  have h2 : d ≠ 2 := by omega
  simp [h1, h2, hd]

theorem correctorGrowthRate_nonneg (d : ℕ) (y : ℝ) : 0 ≤ correctorGrowthRate d y := by
  rw [correctorGrowthRate_def]; split_ifs <;> positivity

theorem correctorGrowthRate_pos {d : ℕ} (hd : 1 ≤ d) {y : ℝ} (hy : 0 < y) :
    0 < correctorGrowthRate d y := by
  rcases lt_trichotomy d 2 with hd1 | rfl | hd3
  · have : d = 1 := by omega
    subst this; rw [correctorGrowthRate_one]; exact Real.sqrt_pos.mpr hy
  · rw [correctorGrowthRate_two]
    exact Real.sqrt_pos.mpr (abs_pos.mpr (Real.log_pos (by linarith)).ne')
  · rw [correctorGrowthRate_ge_three (by omega)]; exact zero_lt_one

theorem correctorGrowthRate_mono (d : ℕ) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    correctorGrowthRate d y₁ ≤ correctorGrowthRate d y₂ := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [correctorGrowthRate_def]
  rcases lt_trichotomy d 2 with hd1 | rfl | hd3
  · have : d = 1 := by omega
    subst this; simp only [correctorGrowthRate_one]; exact Real.sqrt_le_sqrt hy
  · simp only [correctorGrowthRate_two]
    have hlog1 : 0 ≤ Real.log (2 + y₁) := Real.log_nonneg (by linarith)
    have hlog2 : 0 ≤ Real.log (2 + y₂) := Real.log_nonneg (by linarith)
    refine Real.sqrt_le_sqrt ?_
    rw [abs_of_nonneg hlog1, abs_of_nonneg hlog2]
    exact Real.log_le_log (by linarith) (by linarith)
  · rw [correctorGrowthRate_ge_three (by omega), correctorGrowthRate_ge_three (by omega)]

/-- For all $d \ge 1$, $\varepsilon \mu_d(\varepsilon^{-1}) \to 0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_mul_correctorGrowthRate_inv {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun ε : ℝ ↦ ε * correctorGrowthRate d ε⁻¹) (𝓝[>] 0) (𝓝 0) := by
  rcases lt_trichotomy d 2 with hd1 | rfl | hd3
  · have : d = 1 := by omega
    subst this
    have hsqrt : Tendsto (fun ε : ℝ ↦ Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hsqrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [correctorGrowthRate_one, Real.sqrt_inv, ← div_eq_mul_inv, Real.div_sqrt]
  · have hlim : Tendsto (fun ε : ℝ ↦ Real.sqrt (ε ^ 2 + ε)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ Real.sqrt (ε ^ 2 + ε)) 0 :=
        ((continuous_pow 2).add continuous_id).sqrt.continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_nonneg (le_of_lt hε) (correctorGrowthRate_nonneg 2 ε⁻¹)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεpos : 0 < ε := hε
      have hpos : 0 < 2 + ε⁻¹ := by positivity
      have hlog_nn : 0 ≤ Real.log (2 + ε⁻¹) := Real.log_nonneg (by linarith [inv_pos.mpr hεpos])
      have hlog_le : |Real.log (2 + ε⁻¹)| ≤ 1 + ε⁻¹ := by
        rw [abs_of_nonneg hlog_nn]; linarith [Real.log_le_sub_one_of_pos hpos]
      rw [correctorGrowthRate_two]
      calc
        ε * Real.sqrt |Real.log (2 + ε⁻¹)| ≤ ε * Real.sqrt (1 + ε⁻¹) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_le) hεpos.le
        _ = Real.sqrt (ε ^ 2) * Real.sqrt (1 + ε⁻¹) := by rw [Real.sqrt_sq hεpos.le]
        _ = Real.sqrt (ε ^ 2 * (1 + ε⁻¹)) := (Real.sqrt_mul (sq_nonneg ε) _).symm
        _ = Real.sqrt (ε ^ 2 + ε) := by congr 1; field_simp [hεpos.ne']
  · have hd3' : 3 ≤ d := hd3
    simp_rw [correctorGrowthRate_ge_three hd3', mul_one]
    exact tendsto_id.mono_left nhdsWithin_le_nhds

/-- Inner collar complement $\{x \in B : r < \mathrm{dist}(x, \partial D)\}$. -/
def innerBoundaryComplement (B D : Set ℝᵈ) (r : ℝ) : Set ℝᵈ :=
  {x ∈ B | r < Metric.infDist x (frontier D)}

/-- Definitional unfolding of `innerBoundaryComplement`. -/
theorem innerBoundaryComplement_def (B D : Set ℝᵈ) (r : ℝ) :
    innerBoundaryComplement B D r = {x ∈ B | r < Metric.infDist x (frontier D)} := by rfl

@[simp, grind =]
theorem mem_innerBoundaryComplement_iff {B D : Set ℝᵈ} {r : ℝ} {x : ℝᵈ} :
    x ∈ innerBoundaryComplement B D r ↔ x ∈ B ∧ r < Metric.infDist x (frontier D) := by
  exact Iff.rfl

theorem innerBoundaryComplement_subset (B D : Set ℝᵈ) (r : ℝ) :
    innerBoundaryComplement B D r ⊆ B := fun _ hx ↦ hx.1

theorem isOpen_innerBoundaryComplement {B : Set ℝᵈ} (hB : IsOpen B) (D : Set ℝᵈ) (r : ℝ) :
    IsOpen (innerBoundaryComplement B D r) :=
  hB.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt (frontier D)))

/-- Outer tubular neighborhood $\{x \in B : \mathrm{dist}(x, D) < \alpha\}$. -/
def outerNeighborhood (B D : Set ℝᵈ) (α : ℝ) : Set ℝᵈ :=
  {x ∈ B | Metric.infDist x D < α}

/-- Definitional unfolding of `outerNeighborhood`. -/
theorem outerNeighborhood_def (B D : Set ℝᵈ) (α : ℝ) :
    outerNeighborhood B D α = {x ∈ B | Metric.infDist x D < α} := by rfl

@[simp, grind =]
theorem mem_outerNeighborhood_iff {B D : Set ℝᵈ} {α : ℝ} {x : ℝᵈ} :
    x ∈ outerNeighborhood B D α ↔ x ∈ B ∧ Metric.infDist x D < α := by exact Iff.rfl

theorem outerNeighborhood_subset (B D : Set ℝᵈ) (α : ℝ) :
    outerNeighborhood B D α ⊆ B := fun _ hx ↦ hx.1

theorem isOpen_outerNeighborhood {B : Set ℝᵈ} (hB : IsOpen B) (D : Set ℝᵈ) (α : ℝ) :
    IsOpen (outerNeighborhood B D α) :=
  hB.inter (isOpen_lt (Metric.continuous_infDist_pt D) continuous_const)

/-- Dimension-uniform bounded $C^k$ domain predicate in $\mathbb{R}^d$: for $d = 1$ an open,
connected, bounded subset of $\mathbb{R}^1$ (hence a bounded open interval); for $d \ge 2$ a
`TauCeti.PDE.IsBoundedCkHolderDomain` of class $C^{k,0}$. -/
def IsBoundedCkDomain (k : ℕ) (D : Set ℝᵈ) : Prop :=
  if d = 1 then IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D
  else TauCeti.PDE.IsBoundedCkHolderDomain k 0 D

/-- Definitional unfolding of `IsBoundedCkDomain`. -/
theorem isBoundedCkDomain_def (k : ℕ) (D : Set ℝᵈ) :
    IsBoundedCkDomain k D =
      (if d = 1 then IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D
       else TauCeti.PDE.IsBoundedCkHolderDomain k 0 D) := by rfl

theorem isBoundedCkDomain_one_iff {k : ℕ} {D : Set (EuclideanSpace ℝ (Fin 1))} :
    IsBoundedCkDomain k D ↔ IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D := by
  rw [isBoundedCkDomain_def]; simp

theorem isBoundedCkDomain_of_two_le_iff {k : ℕ} (hd : 2 ≤ d) {D : Set ℝᵈ} :
    IsBoundedCkDomain k D ↔ TauCeti.PDE.IsBoundedCkHolderDomain k 0 D := by
  rw [isBoundedCkDomain_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

theorem IsBoundedCkDomain.isOpen {k : ℕ} {D : Set ℝᵈ} (hD : IsBoundedCkDomain k D) : IsOpen D := by
  rw [isBoundedCkDomain_def] at hD
  split_ifs at hD
  · exact hD.1
  · exact hD.isOpen

theorem IsBoundedCkDomain.isConnected_of_one {k : ℕ} {D : Set (EuclideanSpace ℝ (Fin 1))}
    (hD : IsBoundedCkDomain k D) : IsConnected D :=
  (isBoundedCkDomain_one_iff.mp hD).2.1

theorem IsBoundedCkDomain.isBounded {k : ℕ} {D : Set ℝᵈ} (hD : IsBoundedCkDomain k D) :
    Bornology.IsBounded D := by
  rw [isBoundedCkDomain_def] at hD
  split_ifs at hD
  · exact hD.2.2
  · exact hD.isBounded

theorem IsBoundedCkDomain.nonempty {k : ℕ} {D : Set ℝᵈ} (hD : IsBoundedCkDomain k D) :
    D.Nonempty := by
  rw [isBoundedCkDomain_def] at hD
  split_ifs at hD
  · exact hD.2.1.nonempty
  · exact hD.nonempty

theorem IsBoundedCkDomain.pos_dim {k : ℕ} {D : Set ℝᵈ} (hD : IsBoundedCkDomain k D) : 1 ≤ d := by
  rw [isBoundedCkDomain_def] at hD
  split_ifs at hD with hd
  · omega
  · have := hD.two_le_dim; omega

/-- Positive witness: every open Euclidean ball $B(x_0, R) \subseteq \mathbb{R}^d$ ($d \ge 1$,
$k \ge 1$, $R > 0$) is a bounded $C^k$ domain. -/
theorem isBoundedCkDomain_ball {k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R)
    (x₀ : ℝᵈ) : IsBoundedCkDomain k (Metric.ball x₀ R) := by
  rcases eq_or_lt_of_le hd with hd1 | hd2
  · rw [isBoundedCkDomain_def, ite_eq_left_iff.mpr fun h ↦ absurd hd1.symm h]
    exact ⟨isOpen_ball, (convex_ball x₀ R).isConnected ⟨x₀, mem_ball_self hR⟩, isBounded_ball⟩
  · rw [isBoundedCkDomain_of_two_le_iff hd2]
    exact TauCeti.PDE.isBoundedCkHolderDomain_ball hd2 hk le_rfl zero_le_one hR x₀

end CubePavingAndDomains

/-! ### 2. Incident Plane Wave -/

section IncidentPlaneWave

variable {d : ℕ}

/-- Incident time-harmonic plane wave $x \mapsto \exp(i k \langle \theta, x \rangle)$ with complex
wavenumber $k \in \mathbb{C}$ and propagation direction $\theta \in \mathbb{R}^d$. -/
def incidentPlaneWave (k : ℂ) (θ x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * k * (⟪θ, x⟫_ℝ : ℂ))

/-- Definitional unfolding of `incidentPlaneWave`. -/
theorem incidentPlaneWave_def (k : ℂ) (θ : EuclideanSpace ℝ (Fin d)) :
    incidentPlaneWave k θ = fun x ↦ Complex.exp (Complex.I * k * (⟪θ, x⟫_ℝ : ℂ)) := by rfl

@[simp, grind =]
theorem incidentPlaneWave_apply (k : ℂ) (θ x : EuclideanSpace ℝ (Fin d)) :
    incidentPlaneWave k θ x = Complex.exp (Complex.I * k * (⟪θ, x⟫_ℝ : ℂ)) := by rfl

/-- Every `incidentPlaneWave k θ` is $C^\infty$ smooth on $\mathbb{R}^d$. -/
theorem contDiff_incidentPlaneWave {n : WithTop ℕ∞} (k : ℂ) (θ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ n (incidentPlaneWave k θ) := by
  rw [incidentPlaneWave_def]
  exact Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.inner ℝ contDiff_id)))

/-- Modulus formula `‖incidentPlaneWave k θ x‖ = exp (-k.im * ⟪θ, x⟫_ℝ)`. -/
theorem norm_incidentPlaneWave (k : ℂ) (θ x : EuclideanSpace ℝ (Fin d)) :
    ‖incidentPlaneWave k θ x‖ = Real.exp (-k.im * ⟪θ, x⟫_ℝ) := by
  rw [incidentPlaneWave_apply, Complex.norm_exp]; congr 1; simp [Complex.mul_re]

/-- For real wavenumbers ($k.\mathrm{im} = 0$), `incidentPlaneWave k θ` has unit modulus
everywhere. -/
theorem norm_incidentPlaneWave_of_real {k : ℂ} (hk : k.im = 0)
    (θ x : EuclideanSpace ℝ (Fin d)) : ‖incidentPlaneWave k θ x‖ = 1 := by
  rw [norm_incidentPlaneWave, hk, neg_zero, zero_mul, Real.exp_zero]

/-- At zero wavenumber $k = 0$, the incident plane wave is identically $1$. -/
theorem incidentPlaneWave_zero_k (θ x : EuclideanSpace ℝ (Fin d)) :
    incidentPlaneWave 0 θ x = 1 := by simp [incidentPlaneWave_apply]

end IncidentPlaneWave

/-! ### 3. Uniformly Elliptic Coefficients and Composite Media -/

section CompositeMedia

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- Uniform ellipticity and boundedness of a matrix-valued diffusion coefficient on $U \subseteq
\mathbb{R}^d$ with explicit constants $0 < \lambda \le \Lambda$, reusing
`TauCeti.PDE.UniformlyEllipticOn`. -/
def IsUniformlyEllipticCoeff (U : Set ℝᵈ) (a : ℝᵈ → Matrix (Fin d) (Fin d) ℝ)
    (lam Lam : ℝ) : Prop :=
  TauCeti.PDE.UniformlyEllipticOn U a lam Lam

/-- Definitional unfolding of `IsUniformlyEllipticCoeff`. -/
theorem isUniformlyEllipticCoeff_def (U : Set ℝᵈ) (a : ℝᵈ → Matrix (Fin d) (Fin d) ℝ)
    (lam Lam : ℝ) :
    IsUniformlyEllipticCoeff U a lam Lam = TauCeti.PDE.UniformlyEllipticOn U a lam Lam := by rfl

@[simp, grind =]
theorem isUniformlyEllipticCoeff_iff {U : Set ℝᵈ} {a : ℝᵈ → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam : ℝ} :
    IsUniformlyEllipticCoeff U a lam Lam ↔ TauCeti.PDE.UniformlyEllipticOn U a lam Lam := by
  exact Iff.rfl

/-- Uniform positive lower and finite upper bounds $0 < n_{\min} \le n(x) \le n_{\max}$ for a
scalar refractive index field on $U \subseteq \mathbb{R}^d$. -/
def IsUniformlyBoundedScalar (U : Set ℝᵈ) (n : ℝᵈ → ℝ) (nMin nMax : ℝ) : Prop :=
  0 < nMin ∧ ∀ x ∈ U, nMin ≤ n x ∧ n x ≤ nMax

/-- Definitional unfolding of `IsUniformlyBoundedScalar`. -/
theorem isUniformlyBoundedScalar_def (U : Set ℝᵈ) (n : ℝᵈ → ℝ) (nMin nMax : ℝ) :
    IsUniformlyBoundedScalar U n nMin nMax =
      (0 < nMin ∧ ∀ x ∈ U, nMin ≤ n x ∧ n x ≤ nMax) := by rfl

@[simp, grind =]
theorem isUniformlyBoundedScalar_iff {U : Set ℝᵈ} {n : ℝᵈ → ℝ} {nMin nMax : ℝ} :
    IsUniformlyBoundedScalar U n nMin nMax ↔
      0 < nMin ∧ ∀ x ∈ U, nMin ≤ n x ∧ n x ≤ nMax := by
  exact Iff.rfl

/-- Two-phase composite matrix coefficient taking $a_S$ on $S$ and $a_M$ on $\mathbb{R}^d
\setminus S$. -/
def twoPhaseMatrix (aM aS : Matrix (Fin d) (Fin d) ℝ) (S : Set ℝᵈ) (x : ℝᵈ) :
    Matrix (Fin d) (Fin d) ℝ := @ite _ (x ∈ S) (Classical.propDecidable _) aS aM

theorem twoPhaseMatrix_of_mem {aM aS : Matrix (Fin d) (Fin d) ℝ} {S : Set ℝᵈ} {x : ℝᵈ}
    (hx : x ∈ S) : twoPhaseMatrix aM aS S x = aS := by classical simp [twoPhaseMatrix, hx]

theorem twoPhaseMatrix_of_notMem {aM aS : Matrix (Fin d) (Fin d) ℝ} {S : Set ℝᵈ} {x : ℝᵈ}
    (hx : x ∉ S) : twoPhaseMatrix aM aS S x = aM := by classical simp [twoPhaseMatrix, hx]

@[simp, grind =]
theorem twoPhaseMatrix_apply (aM aS : Matrix (Fin d) (Fin d) ℝ) (S : Set ℝᵈ) (x : ℝᵈ)
    [Decidable (x ∈ S)] : twoPhaseMatrix aM aS S x = if x ∈ S then aS else aM := by
  by_cases hx : x ∈ S
  · rw [twoPhaseMatrix_of_mem hx, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  · rw [twoPhaseMatrix_of_notMem hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- Definitional unfolding of `twoPhaseMatrix`. -/
theorem twoPhaseMatrix_def (aM aS : Matrix (Fin d) (Fin d) ℝ) (S : Set ℝᵈ)
    [DecidablePred (· ∈ S)] :
    twoPhaseMatrix aM aS S = fun x ↦ if x ∈ S then aS else aM :=
  funext fun x ↦ twoPhaseMatrix_apply aM aS S x

/-- Three-phase composite matrix coefficient taking $a_{\mathrm{out}}$ outside $D$, $a_M$ on
$D \setminus S$, and $a_S$ on $D \cap S$. -/
def threePhaseMatrix (aOut aM aS : Matrix (Fin d) (Fin d) ℝ) (D S : Set ℝᵈ) (x : ℝᵈ) :
    Matrix (Fin d) (Fin d) ℝ :=
  @ite _ (x ∈ D) (Classical.propDecidable _) (@ite _ (x ∈ S) (Classical.propDecidable _) aS aM)
    aOut

@[simp, grind =]
theorem threePhaseMatrix_apply (aOut aM aS : Matrix (Fin d) (Fin d) ℝ) (D S : Set ℝᵈ) (x : ℝᵈ)
    [Decidable (x ∈ D)] [Decidable (x ∈ S)] :
    threePhaseMatrix aOut aM aS D S x =
      if x ∈ D then (if x ∈ S then aS else aM) else aOut := by
  unfold threePhaseMatrix; by_cases hxD : x ∈ D <;> by_cases hxS : x ∈ S <;> simp [hxD, hxS]

/-- Definitional unfolding of `threePhaseMatrix`. -/
theorem threePhaseMatrix_def (aOut aM aS : Matrix (Fin d) (Fin d) ℝ) (D S : Set ℝᵈ)
    [DecidablePred (· ∈ D)] [DecidablePred (· ∈ S)] :
    threePhaseMatrix aOut aM aS D S =
      fun x ↦ if x ∈ D then (if x ∈ S then aS else aM) else aOut :=
  funext fun x ↦ threePhaseMatrix_apply aOut aM aS D S x

/-- Two-phase scalar refractive index taking $n_S$ on $S$ and $n_M$ on $\mathbb{R}^d \setminus
S$. -/
def twoPhaseScalar (nM nS : ℝ) (S : Set ℝᵈ) (x : ℝᵈ) : ℝ :=
  @ite _ (x ∈ S) (Classical.propDecidable _) nS nM

@[simp, grind =]
theorem twoPhaseScalar_apply (nM nS : ℝ) (S : Set ℝᵈ) (x : ℝᵈ) [Decidable (x ∈ S)] :
    twoPhaseScalar nM nS S x = if x ∈ S then nS else nM := by
  unfold twoPhaseScalar; by_cases hx : x ∈ S <;> simp [hx]

/-- Definitional unfolding of `twoPhaseScalar`. -/
theorem twoPhaseScalar_def (nM nS : ℝ) (S : Set ℝᵈ) [DecidablePred (· ∈ S)] :
    twoPhaseScalar nM nS S = fun x ↦ if x ∈ S then nS else nM :=
  funext fun x ↦ twoPhaseScalar_apply nM nS S x

/-- Three-phase scalar refractive index taking $n_{\mathrm{out}}$ outside $D$, $n_M$ on
$D \setminus S$, and $n_S$ on $D \cap S$. -/
def threePhaseScalar (nOut nM nS : ℝ) (D S : Set ℝᵈ) (x : ℝᵈ) : ℝ :=
  @ite _ (x ∈ D) (Classical.propDecidable _) (@ite _ (x ∈ S) (Classical.propDecidable _) nS nM)
    nOut

@[simp, grind =]
theorem threePhaseScalar_apply (nOut nM nS : ℝ) (D S : Set ℝᵈ) (x : ℝᵈ)
    [Decidable (x ∈ D)] [Decidable (x ∈ S)] :
    threePhaseScalar nOut nM nS D S x =
      if x ∈ D then (if x ∈ S then nS else nM) else nOut := by
  unfold threePhaseScalar; by_cases hxD : x ∈ D <;> by_cases hxS : x ∈ S <;> simp [hxD, hxS]

/-- Definitional unfolding of `threePhaseScalar`. -/
theorem threePhaseScalar_def (nOut nM nS : ℝ) (D S : Set ℝᵈ)
    [DecidablePred (· ∈ D)] [DecidablePred (· ∈ S)] :
    threePhaseScalar nOut nM nS D S =
      fun x ↦ if x ∈ D then (if x ∈ S then nS else nM) else nOut :=
  funext fun x ↦ threePhaseScalar_apply nOut nM nS D S x

/-- Every positive definite real matrix defines a uniformly elliptic constant coefficient field on
$\mathbb{R}^d$. -/
theorem posDef_exists_uniformlyElliptic_const {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    ∃ lam Lam : ℝ, 0 < lam ∧ IsUniformlyEllipticCoeff Set.univ (fun _ ↦ M) lam Lam := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, max 1 ‖TauCeti.PDE.matrixBilinearForm M‖, zero_lt_one, ?_⟩
    rw [isUniformlyEllipticCoeff_iff]
    refine TauCeti.PDE.uniformlyEllipticOn_const Set.univ zero_lt_one fun ξ ↦ ?_
    rw [Subsingleton.elim ξ 0]; simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    let q : ℝᵈ → ℝ := fun ξ ↦ TauCeti.PDE.matrixBilinearForm M ξ ξ
    have hq_cont : Continuous q :=
      (TauCeti.PDE.matrixBilinearForm M).continuous₂.comp (continuous_id.prodMk continuous_id)
    have hsp_ne : (Metric.sphere (0 : ℝᵈ) 1).Nonempty :=
      ⟨EuclideanSpace.single ⟨0, hd_pos⟩ 1, by simp [mem_sphere_iff_norm]⟩
    obtain ⟨ξ₀, hξ₀_mem, hξ₀_min⟩ :=
      (isCompact_sphere (0 : ℝᵈ) 1).exists_isMinOn hsp_ne hq_cont.continuousOn
    have hξ₀_norm : ‖ξ₀‖ = 1 := by simpa [mem_sphere_iff_norm] using hξ₀_mem
    have hξ₀_ne : ξ₀.ofLp ≠ 0 := fun h ↦ by
      have : ξ₀ = 0 := WithLp.ofLp_injective 2 h
      rw [this, norm_zero] at hξ₀_norm
      exact zero_ne_one hξ₀_norm
    let lam : ℝ := q ξ₀
    have hlam : 0 < lam := by
      dsimp only [lam, q]
      rw [TauCeti.PDE.matrixBilinearForm_apply]
      simpa only [star_trivial] using hM.dotProduct_mulVec_pos hξ₀_ne
    refine ⟨lam, max lam ‖TauCeti.PDE.matrixBilinearForm M‖, hlam, ?_⟩
    rw [isUniformlyEllipticCoeff_iff]
    refine TauCeti.PDE.uniformlyEllipticOn_const Set.univ hlam fun ξ ↦ ?_
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      let u : ℝᵈ := ‖ξ‖⁻¹ • ξ
      have hu_mem : u ∈ Metric.sphere (0 : ℝᵈ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hmin : lam ≤ q u := hξ₀_min hu_mem
      have hq_scale : q u = ‖ξ‖⁻¹ ^ 2 * q ξ := by
        dsimp only [q, u]
        rw [TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.matrixBilinearForm_apply,
          WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul]
        ring
      rw [hq_scale] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖ξ‖)
      have hcancel : ‖ξ‖ ^ 2 * (‖ξ‖⁻¹ ^ 2 * q ξ) = q ξ := by field_simp [hnorm_pos.ne']
      rw [hcancel, mul_comm (‖ξ‖ ^ 2) lam] at hmul
      simpa only [q, TauCeti.PDE.matrixBilinearForm_apply] using hmul

/-- Positive-definiteness gives explicit quadratic-form coercivity and matrix-vector norm bounds.
-/
theorem posDef_exists_quad_and_norm_bounds {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧
      ∀ ξ : ℝᵈ, lam * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) ∧
        ‖M *ᵥ ξ.ofLp‖ ≤ Lam * ‖ξ‖ := by
  obtain ⟨lam, Lam, hlam, hell⟩ := posDef_exists_uniformlyElliptic_const hM
  rw [isUniformlyEllipticCoeff_iff] at hell
  refine ⟨lam, Lam, hlam, hell.le, fun ξ ↦ ⟨?_, ?_⟩⟩
  · simpa [Matrix.toQuadraticForm'_apply] using hell.lower_bound (Set.mem_univ (0 : ℝᵈ)) ξ
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg hell.upper_nonneg (norm_nonneg ξ))]
    intro i
    have hbound := hell.upper_bound (Set.mem_univ (0 : ℝᵈ)) (EuclideanSpace.single i 1) ξ
    have hdot : (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) = (M *ᵥ ξ.ofLp) i := by
      simp [dotProduct]
    have hnorm1 : ‖(EuclideanSpace.single i (1 : ℝ) : ℝᵈ)‖ = 1 := by simp
    rw [hdot, hnorm1, mul_one] at hbound
    simpa [Real.norm_eq_abs] using hbound

/-- A two-phase composite medium with positive definite matrix and scatterer tensors is uniformly
elliptic on $\mathbb{R}^d$. -/
theorem twoPhaseMatrix_uniformlyElliptic {aM aS : Matrix (Fin d) (Fin d) ℝ}
    (haM : aM.PosDef) (haS : aS.PosDef) (S : Set ℝᵈ) :
    ∃ lam Lam : ℝ, 0 < lam ∧
      IsUniformlyEllipticCoeff Set.univ (twoPhaseMatrix aM aS S) lam Lam := by
  classical
  obtain ⟨lamM, LamM, hlamM, hM⟩ := posDef_exists_uniformlyElliptic_const haM
  obtain ⟨lamS, LamS, hlamS, hS⟩ := posDef_exists_uniformlyElliptic_const haS
  rw [isUniformlyEllipticCoeff_iff] at hM hS
  let lam := min lamM lamS
  let Lam := max LamM LamS
  have hlam : 0 < lam := lt_min hlamM hlamS
  have hlam_le : lam ≤ Lam := (min_le_left _ _).trans (hM.le.trans (le_max_left _ _))
  refine ⟨lam, Lam, hlam, ?_⟩
  rw [isUniformlyEllipticCoeff_iff]
  refine TauCeti.PDE.UniformlyEllipticOn.of_bounds hlam hlam_le (fun {x} _ ξ ↦ ?_)
    (fun {x} _ η ξ ↦ ?_)
  · rw [twoPhaseMatrix_apply]; split_ifs
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (hS.lower_bound (Set.mem_univ x) ξ)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (hM.lower_bound (Set.mem_univ x) ξ)
  · rw [twoPhaseMatrix_apply]; split_ifs
    · exact (hS.upper_bound (Set.mem_univ x) η ξ).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (norm_nonneg _))
    · exact (hM.upper_bound (Set.mem_univ x) η ξ).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (norm_nonneg _))

/-- A three-phase composite medium with positive definite background, matrix, and scatterer
tensors is uniformly elliptic on $\mathbb{R}^d$. -/
theorem threePhaseMatrix_uniformlyElliptic {aOut aM aS : Matrix (Fin d) (Fin d) ℝ}
    (haOut : aOut.PosDef) (haM : aM.PosDef) (haS : aS.PosDef) (D S : Set ℝᵈ) :
    ∃ lam Lam : ℝ, 0 < lam ∧
      IsUniformlyEllipticCoeff Set.univ (threePhaseMatrix aOut aM aS D S) lam Lam := by
  classical
  obtain ⟨lamOut, LamOut, hlamOut, hOut⟩ := posDef_exists_uniformlyElliptic_const haOut
  obtain ⟨lamMS, LamMS, hlamMS, hMS⟩ := twoPhaseMatrix_uniformlyElliptic haM haS S
  rw [isUniformlyEllipticCoeff_iff] at hOut hMS
  let lam := min lamOut lamMS
  let Lam := max LamOut LamMS
  have hlam : 0 < lam := lt_min hlamOut hlamMS
  have hlam_le : lam ≤ Lam := (min_le_left _ _).trans (hOut.le.trans (le_max_left _ _))
  refine ⟨lam, Lam, hlam, isUniformlyEllipticCoeff_iff.mpr
    (TauCeti.PDE.UniformlyEllipticOn.of_bounds hlam hlam_le (fun {x} _ ξ ↦ ?_)
      (fun {x} _ η ξ ↦ ?_))⟩
  · rw [threePhaseMatrix_apply]; split_ifs with hxD hxS
    · have hlow := hMS.lower_bound (Set.mem_univ x) ξ
      rw [twoPhaseMatrix_of_mem hxS] at hlow
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hlow
    · have hlow := hMS.lower_bound (Set.mem_univ x) ξ
      rw [twoPhaseMatrix_of_notMem hxS] at hlow
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hlow
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (hOut.lower_bound (Set.mem_univ x) ξ)
  · rw [threePhaseMatrix_apply]; split_ifs with hxD hxS
    · have hup := hMS.upper_bound (Set.mem_univ x) η ξ
      rw [twoPhaseMatrix_of_mem hxS] at hup
      exact hup.trans (by gcongr; exact le_max_right _ _)
    · have hup := hMS.upper_bound (Set.mem_univ x) η ξ
      rw [twoPhaseMatrix_of_notMem hxS] at hup
      exact hup.trans (by gcongr; exact le_max_right _ _)
    · exact (hOut.upper_bound (Set.mem_univ x) η ξ).trans (by gcongr; exact le_max_left _ _)

/-- Two-phase positive scalar medium is uniformly bounded from below and above on $\mathbb{R}^d$.
-/
theorem twoPhaseScalar_uniformlyBounded {nM nS : ℝ} (hnM : 0 < nM) (hnS : 0 < nS) (S : Set ℝᵈ) :
    IsUniformlyBoundedScalar Set.univ (twoPhaseScalar nM nS S) (min nM nS) (max nM nS) := by
  classical
  refine isUniformlyBoundedScalar_iff.mpr ⟨lt_min hnM hnS, fun x _ ↦ ?_⟩
  rw [twoPhaseScalar_apply]; split_ifs
  · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- Three-phase positive scalar medium is uniformly bounded from below and above on
$\mathbb{R}^d$. -/
theorem threePhaseScalar_uniformlyBounded {nOut nM nS : ℝ} (hnOut : 0 < nOut) (hnM : 0 < nM)
    (hnS : 0 < nS) (D S : Set ℝᵈ) :
    IsUniformlyBoundedScalar Set.univ (threePhaseScalar nOut nM nS D S)
      (min nOut (min nM nS)) (max nOut (max nM nS)) := by
  classical
  refine isUniformlyBoundedScalar_iff.mpr ⟨lt_min hnOut (lt_min hnM hnS), fun x _ ↦ ?_⟩
  rw [threePhaseScalar_apply]; split_ifs
  · exact ⟨(min_le_right _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (min_le_left _ _),
      (le_max_left _ _).trans (le_max_right _ _)⟩
  · exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- $\varepsilon$-rescaled spatial field $x \mapsto f(\varepsilon^{-1} x)$. -/
def rescaledField {α : Type*} (ε : ℝ) (f : ℝᵈ → α) (x : ℝᵈ) : α := f (ε⁻¹ • x)

/-- Definitional unfolding of `rescaledField`. -/
theorem rescaledField_def {α : Type*} (ε : ℝ) (f : ℝᵈ → α) :
    rescaledField ε f = fun x ↦ f (ε⁻¹ • x) := by rfl

@[simp, grind =]
theorem rescaledField_apply {α : Type*} (ε : ℝ) (f : ℝᵈ → α) (x : ℝᵈ) :
    rescaledField ε f x = f (ε⁻¹ • x) := by rfl

theorem threePhaseMatrix_eq_rescaled {aOut aM aS : Matrix (Fin d) (Fin d) ℝ}
    {D S S_eps : Set ℝᵈ} {ε : ℝ} {x : ℝᵈ} (hxD : x ∈ D) (hxS : x ∈ S_eps ↔ ε⁻¹ • x ∈ S) :
    threePhaseMatrix aOut aM aS D S_eps x = rescaledField ε (twoPhaseMatrix aM aS S) x := by
  classical
  by_cases h1 : x ∈ S_eps
  · simp [threePhaseMatrix_apply, rescaledField_apply, twoPhaseMatrix_apply, hxD, h1, hxS.mp h1]
  · have h2 : ε⁻¹ • x ∉ S := fun h ↦ h1 (hxS.mpr h)
    simp [threePhaseMatrix_apply, rescaledField_apply, twoPhaseMatrix_apply, hxD, h1, h2]

theorem threePhaseScalar_eq_rescaled {nOut nM nS : ℝ} {D S S_eps : Set ℝᵈ} {ε : ℝ} {x : ℝᵈ}
    (hxD : x ∈ D) (hxS : x ∈ S_eps ↔ ε⁻¹ • x ∈ S) :
    threePhaseScalar nOut nM nS D S_eps x = rescaledField ε (twoPhaseScalar nM nS S) x := by
  classical
  by_cases h1 : x ∈ S_eps
  · simp [threePhaseScalar_apply, rescaledField_apply, twoPhaseScalar_apply, hxD, h1, hxS.mp h1]
  · have h2 : ε⁻¹ • x ∉ S := fun h ↦ h1 (hxS.mpr h)
    simp [threePhaseScalar_apply, rescaledField_apply, twoPhaseScalar_apply, hxD, h1, h2]

theorem isUniformlyEllipticCoeff_rescaledField {a : ℝᵈ → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam : ℝ} (ha : IsUniformlyEllipticCoeff Set.univ a lam Lam) (ε : ℝ) :
    IsUniformlyEllipticCoeff Set.univ (rescaledField ε a) lam Lam := by
  rw [isUniformlyEllipticCoeff_iff] at ha ⊢
  exact TauCeti.PDE.UniformlyEllipticOn.of_bounds ha.pos ha.le
    (fun {x} _ ξ ↦ ha.lower_bound (Set.mem_univ (ε⁻¹ • x)) ξ)
    (fun {x} _ η ξ ↦ ha.upper_bound (Set.mem_univ (ε⁻¹ • x)) η ξ)

theorem isUniformlyBoundedScalar_rescaledField {n : ℝᵈ → ℝ} {nMin nMax : ℝ}
    (hn : IsUniformlyBoundedScalar Set.univ n nMin nMax) (ε : ℝ) :
    IsUniformlyBoundedScalar Set.univ (rescaledField ε n) nMin nMax := by
  rw [isUniformlyBoundedScalar_iff] at hn ⊢
  exact ⟨hn.1, fun x _ ↦ hn.2 (ε⁻¹ • x) (Set.mem_univ _)⟩

end CompositeMedia

/-! ### 4. Complex Matrix-Weighted Forms, Broken $H^1$, and Weak Correctors -/

section WeakFormsAndCorrectors

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- Matrix-weighted complex Sobolev gradient pairing $(A(x) \nabla u(x)) \cdot \overline{\nabla
v(x)}$ on $W^{1,2}(\Omega; \mathbb{C})$. -/
def matrixComplexGradInner {Ω : Opens ℝᵈ} (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ)
    (u v : TauCeti.W12Complex volume Ω) (x : ℝᵈ) : ℂ :=
  ∑ i : Fin d, ∑ j : Fin d, A x i j *
    ((TauCeti.W12Complex.gradRe u x j : ℂ) +
      Complex.I * (TauCeti.W12Complex.gradIm u x j : ℂ)) *
    starRingEnd ℂ ((TauCeti.W12Complex.gradRe v x i : ℂ) +
      Complex.I * (TauCeti.W12Complex.gradIm v x i : ℂ))

/-- Definitional unfolding of `matrixComplexGradInner`. -/
theorem matrixComplexGradInner_def {Ω : Opens ℝᵈ} (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ)
    (u v : TauCeti.W12Complex volume Ω) :
    matrixComplexGradInner A u v = fun x ↦ ∑ i : Fin d, ∑ j : Fin d, A x i j *
      ((TauCeti.W12Complex.gradRe u x j : ℂ) +
        Complex.I * (TauCeti.W12Complex.gradIm u x j : ℂ)) *
      starRingEnd ℂ ((TauCeti.W12Complex.gradRe v x i : ℂ) +
        Complex.I * (TauCeti.W12Complex.gradIm v x i : ℂ)) := by rfl

@[simp, grind =]
theorem matrixComplexGradInner_apply {Ω : Opens ℝᵈ} (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ)
    (u v : TauCeti.W12Complex volume Ω) (x : ℝᵈ) :
    matrixComplexGradInner A u v x = ∑ i : Fin d, ∑ j : Fin d, A x i j *
      ((TauCeti.W12Complex.gradRe u x j : ℂ) +
        Complex.I * (TauCeti.W12Complex.gradIm u x j : ℂ)) *
      starRingEnd ℂ ((TauCeti.W12Complex.gradRe v x i : ℂ) +
        Complex.I * (TauCeti.W12Complex.gradIm v x i : ℂ)) := by rfl

/-- When $A \equiv I$, `matrixComplexGradInner` reduces to the standard complex gradient inner
product $\langle \nabla \mathrm{Re}\,u, \nabla \mathrm{Re}\,v \rangle + \langle \nabla
\mathrm{Im}\,u, \nabla \mathrm{Im}\,v \rangle + i(\langle \nabla \mathrm{Im}\,u,
\nabla \mathrm{Re}\,v \rangle - \langle \nabla \mathrm{Re}\,u, \nabla \mathrm{Im}\,v
\rangle)$. -/
theorem matrixComplexGradInner_one {Ω : Opens ℝᵈ} (u v : TauCeti.W12Complex volume Ω)
    (x : ℝᵈ) :
    matrixComplexGradInner (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℂ)) u v x =
      ((⟪TauCeti.W12Complex.gradRe u x, TauCeti.W12Complex.gradRe v x⟫_ℝ +
          ⟪TauCeti.W12Complex.gradIm u x, TauCeti.W12Complex.gradIm v x⟫_ℝ : ℝ) : ℂ) +
        Complex.I *
          ((⟪TauCeti.W12Complex.gradIm u x, TauCeti.W12Complex.gradRe v x⟫_ℝ -
              ⟪TauCeti.W12Complex.gradRe u x, TauCeti.W12Complex.gradIm v x⟫_ℝ : ℝ) : ℂ) := by
  rw [matrixComplexGradInner_apply]
  have h1 : ∀ i : Fin d, (∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℂ) i j *
      ((TauCeti.W12Complex.gradRe u x j : ℂ) +
        Complex.I * (TauCeti.W12Complex.gradIm u x j : ℂ)) *
      starRingEnd ℂ ((TauCeti.W12Complex.gradRe v x i : ℂ) +
        Complex.I * (TauCeti.W12Complex.gradIm v x i : ℂ))) =
      (((TauCeti.W12Complex.gradRe u x i * TauCeti.W12Complex.gradRe v x i +
          TauCeti.W12Complex.gradIm u x i * TauCeti.W12Complex.gradIm v x i : ℝ) : ℂ) +
        Complex.I * ((TauCeti.W12Complex.gradIm u x i * TauCeti.W12Complex.gradRe v x i -
          TauCeti.W12Complex.gradRe u x i * TauCeti.W12Complex.gradIm v x i : ℝ) : ℂ)) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.one_apply_eq, one_mul, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      (apply Complex.ext <;> simp); ring
    · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hinner : ∀ a b : ℝᵈ, ⟪a, b⟫_ℝ = ∑ i : Fin d, a i * b i := fun a b ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hinner]
  push_cast
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Adjoint conjugate-transpose identity for `matrixComplexGradInner`. -/
theorem matrixComplexGradInner_conj_transpose {Ω : Opens ℝᵈ}
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (u v : TauCeti.W12Complex volume Ω) (x : ℝᵈ) :
    starRingEnd ℂ (matrixComplexGradInner A u v x) =
      matrixComplexGradInner (fun y ↦ (A y).conjTranspose) v u x := by
  rw [matrixComplexGradInner_apply, matrixComplexGradInner_apply]
  simp only [map_sum, map_mul, Matrix.conjTranspose_apply, starRingEnd_apply, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Volume sesquilinear Helmholtz pairing $\int_\Omega \bigl((A \nabla u) \cdot \overline{\nabla v}
- k^2 n u \overline{v}\bigr)\,dx$. -/
def helmholtzVolumePairing {Ω : Opens ℝᵈ} (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ)
    (n : ℝᵈ → ℂ) (k : ℂ) (u v : TauCeti.W12Complex volume Ω) : ℂ :=
  ∫ x in (Ω : Set ℝᵈ), (matrixComplexGradInner A u v x -
    k ^ 2 * n x * TauCeti.W12Complex.value u x * starRingEnd ℂ (TauCeti.W12Complex.value v x))

/-- Definitional unfolding of `helmholtzVolumePairing`. -/
theorem helmholtzVolumePairing_def {Ω : Opens ℝᵈ} (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ)
    (n : ℝᵈ → ℂ) (k : ℂ) (u v : TauCeti.W12Complex volume Ω) :
    helmholtzVolumePairing A n k u v = ∫ x in (Ω : Set ℝᵈ), (matrixComplexGradInner A u v x -
      k ^ 2 * n x * TauCeti.W12Complex.value u x *
        starRingEnd ℂ (TauCeti.W12Complex.value v x)) := by rfl

/-- Broken complex Sobolev space $H^1(\Omega_{\mathrm{out}}) \times H^1(\Omega_{\mathrm{in}})$
with the $\ell^2$ Hilbert product norm. -/
abbrev BrokenW12Complex (Ω_out Ω_in : Opens ℝᵈ) : Type _ :=
  WithLp 2 (TauCeti.W12Complex volume Ω_out × TauCeti.W12Complex volume Ω_in)

theorem brokenW12Complex_norm_sq_eq {Ω_out Ω_in : Opens ℝᵈ} (u : BrokenW12Complex Ω_out Ω_in) :
    ‖u‖ ^ 2 = ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 u

/-- Local first-order $L^2$ Sobolev predicate $u \in W^{1,2}_{\mathrm{loc}}(\mathbb{R}^d)$: on
every bounded open set $W \subseteq \mathbb{R}^d$, $u$ agrees a.e. with a `TauCeti.W1p volume W 2`
function. -/
def MemW12Loc (u : ℝᵈ → ℝ) : Prop :=
  ∀ (W : Opens ℝᵈ), Bornology.IsBounded (W : Set ℝᵈ) →
    ∃ v : TauCeti.W1p volume W 2, TauCeti.W1p.value v =ᵐ[volume.restrict (W : Set ℝᵈ)] u

/-- Definitional unfolding of `MemW12Loc`. -/
theorem memW12Loc_def (u : ℝᵈ → ℝ) :
    MemW12Loc u = (∀ (W : Opens ℝᵈ), Bornology.IsBounded (W : Set ℝᵈ) →
      ∃ v : TauCeti.W1p volume W 2,
        TauCeti.W1p.value v =ᵐ[volume.restrict (W : Set ℝᵈ)] u) := by rfl

@[simp, grind =]
theorem memW12Loc_iff {u : ℝᵈ → ℝ} :
    MemW12Loc u ↔ ∀ (W : Opens ℝᵈ), Bornology.IsBounded (W : Set ℝᵈ) →
      ∃ v : TauCeti.W1p volume W 2,
        TauCeti.W1p.value v =ᵐ[volume.restrict (W : Set ℝᵈ)] u := by exact Iff.rfl

theorem memW12Loc_zero : MemW12Loc (0 : ℝᵈ → ℝ) := fun W _ ↦
  ⟨0, by
    have hv : TauCeti.W1p.value (0 : TauCeti.W1p volume W 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    rw [hv]; exact Lp.coeFn_zero ℝ 2 (volume.restrict (W : Set ℝᵈ))⟩

theorem memW12Loc_fun_zero : MemW12Loc (fun _ : ℝᵈ ↦ (0 : ℝ)) := memW12Loc_zero

/-- Every $u \in W^{1,2}_{\mathrm{loc}}(\mathbb{R}^d)$ has a global weak Fréchet derivative on
$\mathbb{R}^d$ represented by `MeasureTheory.weakGrad volume ⊤ u`. -/
theorem MemW12Loc.hasWeakFDerivOn_weakGrad {u : ℝᵈ → ℝ} (hu : MemW12Loc u) :
    TauCeti.HasWeakFDerivOn volume (⊤ : Opens ℝᵈ) u
      (fun x ↦ innerSL ℝ (weakGrad volume (⊤ : Opens ℝᵈ) u x)) := by
  have hloc : ∃ D : ℝᵈ → ℝᵈ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume (⊤ : Opens ℝᵈ) u D := by
    refine TauCeti.exists_hasWeakFDerivOn_iff_locally.mpr fun x _ ↦ ?_
    let B : Opens ℝᵈ := ⟨Metric.ball x 1, Metric.isOpen_ball⟩
    obtain ⟨v, hv⟩ := (memW12Loc_iff.mp hu) B Metric.isBounded_ball
    exact ⟨B, Metric.mem_ball_self zero_lt_one, _, (TauCeti.W1p.hasWeakFDerivOn v).congr_ae hv⟩
  obtain ⟨D, hD⟩ := hloc
  refine hasWeakFDerivOn_weakGrad_of_exists
    (g := fun x ↦ (InnerProductSpace.toDual ℝ ℝᵈ).symm (D x))
    (hD.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_))
  ext w; simp [InnerProductSpace.toDual_symm_apply]

/-- For $u \in W^{1,2}_{\mathrm{loc}}(\mathbb{R}^d)$, `weakGrad volume ⊤ u` is locally integrable
on $\mathbb{R}^d$. -/
theorem MemW12Loc.locallyIntegrable_weakGrad {u : ℝᵈ → ℝ} (hu : MemW12Loc u) :
    LocallyIntegrable (weakGrad volume (⊤ : Opens ℝᵈ) u) volume := by
  rw [← locallyIntegrableOn_univ]; exact hu.hasWeakFDerivOn_weakGrad.locallyIntegrableOn_gradient

/-- Canonical Lebesgue-point representative of the weak gradient of $u : \mathbb{R}^d \to
\mathbb{R}$, obtained as `Filter.limUnder` as $r \to 0^+$ of closed-ball averages of
`MeasureTheory.weakGrad volume ⊤ u`. This removes null-set ambiguities at fixed evaluation points
such as $x = 0$ and evaluates identically to $0$ when $u = 0$. -/
def correctorWeakGrad (u : ℝᵈ → ℝ) (x : ℝᵈ) : ℝᵈ :=
  Filter.limUnder (𝓝[>] (0 : ℝ))
    fun r ↦ ⨍ y in Metric.closedBall x r, weakGrad volume (⊤ : Opens ℝᵈ) u y

/-- Definitional unfolding of `correctorWeakGrad`. -/
theorem correctorWeakGrad_def (u : ℝᵈ → ℝ) :
    correctorWeakGrad u = fun x ↦ Filter.limUnder (𝓝[>] (0 : ℝ))
      fun r ↦ ⨍ y in Metric.closedBall x r, weakGrad volume (⊤ : Opens ℝᵈ) u y := by rfl

private lemma weakGrad_zero_ae :
    weakGrad volume (⊤ : Opens ℝᵈ) (0 : ℝᵈ → ℝ) =ᵐ[volume] 0 := by
  have hz : TauCeti.HasWeakFDerivOn volume (⊤ : Opens ℝᵈ) (0 : ℝᵈ → ℝ)
      (fun _ ↦ innerSL ℝ (0 : ℝᵈ)) := by
    simp only [map_zero]; exact TauCeti.hasWeakFDerivOn_zero
  change weakGrad volume (⊤ : Opens ℝᵈ) (0 : ℝᵈ → ℝ) =ᵐ[volume] (fun _ ↦ (0 : ℝᵈ))
  simpa only [Opens.coe_top, Measure.restrict_univ] using weakGrad_ae_eq_of_hasWeakFDerivOn hz

@[simp]
theorem correctorWeakGrad_zero (x : ℝᵈ) : correctorWeakGrad (0 : ℝᵈ → ℝ) x = 0 := by
  have ht : Tendsto
      (fun r : ℝ ↦ ⨍ y in Metric.closedBall x r, weakGrad volume (⊤ : Opens ℝᵈ) (0 : ℝᵈ → ℝ) y)
      (𝓝[>] 0) (𝓝 (0 : ℝᵈ)) := by
    have hconst : ∀ r : ℝ,
        (⨍ y in Metric.closedBall x r, weakGrad volume (⊤ : Opens ℝᵈ) (0 : ℝᵈ → ℝ) y) = 0 := by
      intro r
      have hae : weakGrad volume (⊤ : Opens ℝᵈ) (0 : ℝᵈ → ℝ) =ᵐ[volume.restrict (closedBall x r)]
          0 := weakGrad_zero_ae.filter_mono (ae_mono Measure.restrict_le_self)
      rw [setAverage_eq, integral_congr_ae hae, Pi.zero_def, integral_zero, smul_zero]
    simp_rw [hconst]; exact tendsto_const_nhds
  rw [correctorWeakGrad_def]; exact ht.limUnder_eq

@[simp]
theorem correctorWeakGrad_fun_zero (x : ℝᵈ) :
    correctorWeakGrad (fun _ : ℝᵈ ↦ (0 : ℝ)) x = 0 := correctorWeakGrad_zero x

/-- Pointwise congruence of `correctorWeakGrad` under a.e. equality on $\mathbb{R}^d$. -/
theorem correctorWeakGrad_congr_ae {u₁ u₂ : ℝᵈ → ℝ} (h : u₁ =ᵐ[volume] u₂) :
    correctorWeakGrad u₁ = correctorWeakGrad u₂ := by
  ext x
  have hwg : weakGrad volume (⊤ : Opens ℝᵈ) u₁ =ᵐ[volume] weakGrad volume (⊤ : Opens ℝᵈ) u₂ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      weakGrad_congr_ae (μ := volume) (Ω := (⊤ : Opens ℝᵈ)) (by
        simpa only [Opens.coe_top, Measure.restrict_univ] using h)
  have havg : ∀ r : ℝ, (⨍ y in Metric.closedBall x r, weakGrad volume (⊤ : Opens ℝᵈ) u₁ y) =
      (⨍ y in Metric.closedBall x r, weakGrad volume (⊤ : Opens ℝᵈ) u₂ y) := fun r ↦ by
    rw [setAverage_eq, setAverage_eq,
      integral_congr_ae (hwg.filter_mono (ae_mono Measure.restrict_le_self))]
  rw [correctorWeakGrad_def, correctorWeakGrad_def]; dsimp only; simp_rw [havg]

/-- By the Lebesgue differentiation theorem, for $u \in W^{1,2}_{\mathrm{loc}}(\mathbb{R}^d)$,
`correctorWeakGrad u` agrees a.e. with `weakGrad volume ⊤ u`. -/
theorem MemW12Loc.correctorWeakGrad_ae_eq {u : ℝᵈ → ℝ} (hu : MemW12Loc u) :
    correctorWeakGrad u =ᵐ[volume] weakGrad volume (⊤ : Opens ℝᵈ) u := by
  have hdiff := IsUnifLocDoublingMeasure.ae_tendsto_average
    (μ := (volume : Measure ℝᵈ)) hu.locallyIntegrable_weakGrad 1
  filter_upwards [hdiff] with x hx
  have hmem : ∀ᶠ r : ℝ in 𝓝[>] 0, x ∈ Metric.closedBall x (1 * r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Metric.mem_closedBall, dist_self, one_mul]; exact hr.le
  have ht := hx (fun _ ↦ x) id tendsto_id hmem
  rw [correctorWeakGrad_def]; exact ht.limUnder_eq

/-- For $u \in W^{1,2}_{\mathrm{loc}}(\mathbb{R}^d)$, `correctorWeakGrad u` is a Riesz weak gradient
of $u$ on $\mathbb{R}^d$. -/
theorem MemW12Loc.hasWeakFDerivOn_correctorWeakGrad {u : ℝᵈ → ℝ} (hu : MemW12Loc u) :
    TauCeti.HasWeakFDerivOn volume (⊤ : Opens ℝᵈ) u
      (fun x ↦ innerSL ℝ (correctorWeakGrad u x)) := by
  have hae : weakGrad volume (⊤ : Opens ℝᵈ) u =ᵐ[volume.restrict ↑(⊤ : Opens ℝᵈ)]
      correctorWeakGrad u := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu.correctorWeakGrad_ae_eq.symm
  exact hu.hasWeakFDerivOn_weakGrad.congr_ae_deriv (hae.mono fun _ h ↦ congrArg (innerSL ℝ) h)

/-- Predicate encoding a stationary first-order stochastic homogenization corrector family
$(\phi_i)_{i=1}^d$ for the random matrix coefficient $a(x, \omega)$ with respect to the shift
action $(\tau_x)_{x \in \mathbb{R}^d}$ on $(\Omega_{\mathrm{prob}}, P)$. -/
def IsStationaryCorrector {Ω_prob : Type*} [MeasurableSpace Ω_prob] (P : Measure Ω_prob)
    (τ : ℝᵈ → Ω_prob → Ω_prob) (a : ℝᵈ → Ω_prob → Matrix (Fin d) (Fin d) ℝ)
    (φ : Fin d → ℝᵈ → Ω_prob → ℝ) : Prop :=
  (∀ᵐ ω₀ ∂P, ∀ i : Fin d, MemW12Loc (fun x ↦ φ i x ω₀) ∧
    (∀ ψ : ℝᵈ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (a x ω₀ *ᵥ ((correctorWeakGrad (fun y ↦ φ i y ω₀) x).ofLp +
        (EuclideanSpace.single i (1 : ℝ)).ofLp)) ⬝ᵥ (∇ ψ x).ofLp = 0) ∧
    ∫ x in centeredUnitCube (0 : ℝᵈ), φ i x ω₀ = 0) ∧
  (∀ i : Fin d,
    Dynamics.IsStationaryRandomField P τ (fun x ω₀ ↦ correctorWeakGrad (fun y ↦ φ i y ω₀) x) ∧
    MemLp (fun ω₀ ↦ correctorWeakGrad (fun y ↦ φ i y ω₀) 0) 2 P ∧
    ∫ ω₀, correctorWeakGrad (fun y ↦ φ i y ω₀) 0 ∂P = 0)

/-- Definitional unfolding of `IsStationaryCorrector`. -/
theorem isStationaryCorrector_def {Ω_prob : Type*} [MeasurableSpace Ω_prob] (P : Measure Ω_prob)
    (τ : ℝᵈ → Ω_prob → Ω_prob) (a : ℝᵈ → Ω_prob → Matrix (Fin d) (Fin d) ℝ)
    (φ : Fin d → ℝᵈ → Ω_prob → ℝ) :
    IsStationaryCorrector P τ a φ = ((∀ᵐ ω₀ ∂P, ∀ i : Fin d, MemW12Loc (fun x ↦ φ i x ω₀) ∧
      (∀ ψ : ℝᵈ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x, (a x ω₀ *ᵥ ((correctorWeakGrad (fun y ↦ φ i y ω₀) x).ofLp +
          (EuclideanSpace.single i (1 : ℝ)).ofLp)) ⬝ᵥ (∇ ψ x).ofLp = 0) ∧
      ∫ x in centeredUnitCube (0 : ℝᵈ), φ i x ω₀ = 0) ∧
      (∀ i : Fin d, Dynamics.IsStationaryRandomField P τ
          (fun x ω₀ ↦ correctorWeakGrad (fun y ↦ φ i y ω₀) x) ∧
        MemLp (fun ω₀ ↦ correctorWeakGrad (fun y ↦ φ i y ω₀) 0) 2 P ∧
        ∫ ω₀, correctorWeakGrad (fun y ↦ φ i y ω₀) 0 ∂P = 0)) := by rfl

theorem isStationaryCorrector_iff {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob}
    {τ : ℝᵈ → Ω_prob → Ω_prob} {a : ℝᵈ → Ω_prob → Matrix (Fin d) (Fin d) ℝ}
    {φ : Fin d → ℝᵈ → Ω_prob → ℝ} :
    IsStationaryCorrector P τ a φ ↔ ((∀ᵐ ω₀ ∂P, ∀ i : Fin d, MemW12Loc (fun x ↦ φ i x ω₀) ∧
      (∀ ψ : ℝᵈ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x, (a x ω₀ *ᵥ ((correctorWeakGrad (fun y ↦ φ i y ω₀) x).ofLp +
          (EuclideanSpace.single i (1 : ℝ)).ofLp)) ⬝ᵥ (∇ ψ x).ofLp = 0) ∧
      ∫ x in centeredUnitCube (0 : ℝᵈ), φ i x ω₀ = 0) ∧
      (∀ i : Fin d, Dynamics.IsStationaryRandomField P τ
          (fun x ω₀ ↦ correctorWeakGrad (fun y ↦ φ i y ω₀) x) ∧
        MemLp (fun ω₀ ↦ correctorWeakGrad (fun y ↦ φ i y ω₀) 0) 2 P ∧
        ∫ ω₀, correctorWeakGrad (fun y ↦ φ i y ω₀) 0 ∂P = 0)) := by exact Iff.rfl

/-- Homogenized matrix $a^{\mathrm{hom}}_{i,j} = \mathbb{E}[e_i \cdot a(0, \cdot)(e_j + \nabla
\phi_j(0, \cdot))]$, so column $j$ equals $\mathbb{E}[a(0, \cdot)(e_j + \nabla \phi_j(0,
\cdot))]$. -/
def stochasticHomogenizedMatrix {Ω_prob : Type*} [MeasurableSpace Ω_prob] (P : Measure Ω_prob)
    (a : ℝᵈ → Ω_prob → Matrix (Fin d) (Fin d) ℝ) (φ : Fin d → ℝᵈ → Ω_prob → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ ω₀, (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
    (a 0 ω₀ *ᵥ ((EuclideanSpace.single j (1 : ℝ)).ofLp +
      (correctorWeakGrad (fun y ↦ φ j y ω₀) 0).ofLp)) ∂P

/-- Definitional unfolding of `stochasticHomogenizedMatrix`. -/
theorem stochasticHomogenizedMatrix_def {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (P : Measure Ω_prob) (a : ℝᵈ → Ω_prob → Matrix (Fin d) (Fin d) ℝ)
    (φ : Fin d → ℝᵈ → Ω_prob → ℝ) :
    stochasticHomogenizedMatrix P a φ = Matrix.of fun i j ↦
      ∫ ω₀, (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
        (a 0 ω₀ *ᵥ ((EuclideanSpace.single j (1 : ℝ)).ofLp +
          (correctorWeakGrad (fun y ↦ φ j y ω₀) 0).ofLp)) ∂P := by rfl

@[simp, grind =]
theorem stochasticHomogenizedMatrix_apply {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (P : Measure Ω_prob) (a : ℝᵈ → Ω_prob → Matrix (Fin d) (Fin d) ℝ)
    (φ : Fin d → ℝᵈ → Ω_prob → ℝ) (i j : Fin d) :
    stochasticHomogenizedMatrix P a φ i j = ∫ ω₀, (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
      (a 0 ω₀ *ᵥ ((EuclideanSpace.single j (1 : ℝ)).ofLp +
        (correctorWeakGrad (fun y ↦ φ j y ω₀) 0).ofLp)) ∂P := by rfl

/-- Homogenized scalar refractive index $n^{\mathrm{hom}} = \mathbb{E}[n(0, \cdot)]$. -/
def homogenizedScalar {Ω_prob : Type*} [MeasurableSpace Ω_prob] (P : Measure Ω_prob)
    (n : ℝᵈ → Ω_prob → ℝ) : ℝ := ∫ ω₀, n 0 ω₀ ∂P

/-- Definitional unfolding of `homogenizedScalar`. -/
theorem homogenizedScalar_def {Ω_prob : Type*} [MeasurableSpace Ω_prob] (P : Measure Ω_prob)
    (n : ℝᵈ → Ω_prob → ℝ) : homogenizedScalar P n = ∫ ω₀, n 0 ω₀ ∂P := by rfl

/-- Corrector flux residual $q_i(y, \omega) := a(y, \omega)(e_i + \nabla \phi_i(y, \omega)) -
a^{\mathrm{hom}} e_i$, whose $j$-th component is $e_j \cdot a(y, \omega)(e_i +
\nabla \phi_i(y, \omega)) - a^{\mathrm{hom}}_{j,i}$. -/
def correctorFluxResidual {Ω_prob : Type*} [MeasurableSpace Ω_prob] (P : Measure Ω_prob)
    (a : ℝᵈ → Ω_prob → Matrix (Fin d) (Fin d) ℝ) (φ : Fin d → ℝᵈ → Ω_prob → ℝ)
    (i : Fin d) (y : ℝᵈ) (ω₀ : Ω_prob) : ℝᵈ :=
  WithLp.toLp 2 fun j ↦ (EuclideanSpace.single j (1 : ℝ)).ofLp ⬝ᵥ
    (a y ω₀ *ᵥ ((EuclideanSpace.single i (1 : ℝ)).ofLp +
      (correctorWeakGrad (fun z ↦ φ i z ω₀) y).ofLp)) - stochasticHomogenizedMatrix P a φ j i

/-- Definitional unfolding of `correctorFluxResidual`. -/
theorem correctorFluxResidual_def {Ω_prob : Type*} [MeasurableSpace Ω_prob] (P : Measure Ω_prob)
    (a : ℝᵈ → Ω_prob → Matrix (Fin d) (Fin d) ℝ) (φ : Fin d → ℝᵈ → Ω_prob → ℝ)
    (i : Fin d) (y : ℝᵈ) :
    correctorFluxResidual P a φ i y = fun ω₀ ↦ WithLp.toLp 2 fun j ↦
      (EuclideanSpace.single j (1 : ℝ)).ofLp ⬝ᵥ
        (a y ω₀ *ᵥ ((EuclideanSpace.single i (1 : ℝ)).ofLp +
          (correctorWeakGrad (fun z ↦ φ i z ω₀) y).ofLp)) -
        stochasticHomogenizedMatrix P a φ j i := by rfl

@[simp, grind =]
theorem correctorFluxResidual_apply {Ω_prob : Type*} [MeasurableSpace Ω_prob] (P : Measure Ω_prob)
    (a : ℝᵈ → Ω_prob → Matrix (Fin d) (Fin d) ℝ) (φ : Fin d → ℝᵈ → Ω_prob → ℝ)
    (i : Fin d) (y : ℝᵈ) (ω₀ : Ω_prob) (j : Fin d) :
    correctorFluxResidual P a φ i y ω₀ j = (EuclideanSpace.single j (1 : ℝ)).ofLp ⬝ᵥ
      (a y ω₀ *ᵥ ((EuclideanSpace.single i (1 : ℝ)).ofLp +
        (correctorWeakGrad (fun z ↦ φ i z ω₀) y).ofLp)) -
      stochasticHomogenizedMatrix P a φ j i := by rfl

/-- Predicate encoding the extended stochastic homogenization correctors $(\beta_i)_{i=1}^d$ and
$(\sigma_{i,jm})_{i,j,m=1}^d$ satisfying local $W^{1,2}$ regularity, skew-symmetry
$\sigma_{i,jm} = -\sigma_{i,mj}$, the distributional Poisson equations $\Delta \beta_i =
\partial_i(n - n^{\mathrm{hom}})$ and $-\Delta \sigma_{i,jm} = \partial_j q_{i,m} - \partial_m
q_{i,j}$, unit-cube anchoring on $\square_0$, the divergence identities $\nabla \cdot \sigma_i =
q_i$ and $\nabla \cdot \beta = n - n^{\mathrm{hom}}$, and stationary $L^2$ mean-zero gradients. -/
def IsExtendedCorrector {Ω_prob : Type*} [MeasurableSpace Ω_prob] (P : Measure Ω_prob)
    (τ : ℝᵈ → Ω_prob → Ω_prob) (a : ℝᵈ → Ω_prob → Matrix (Fin d) (Fin d) ℝ)
    (n : ℝᵈ → Ω_prob → ℝ) (φ : Fin d → ℝᵈ → Ω_prob → ℝ)
    (β : Fin d → ℝᵈ → Ω_prob → ℝ) (σ : Fin d → Fin d → Fin d → ℝᵈ → Ω_prob → ℝ) : Prop :=
  (∀ᵐ ω₀ ∂P, (∀ i, MemW12Loc (fun y ↦ β i y ω₀)) ∧
    (∀ i j m, MemW12Loc (fun y ↦ σ i j m y ω₀)) ∧ (∀ i j m y, σ i j m y ω₀ = -σ i m j y ω₀) ∧
    (∀ (i) (ψ : ℝᵈ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ y, ⟪correctorWeakGrad (fun z ↦ β i z ω₀) y, ∇ ψ y⟫_ℝ =
        ∫ y, (n y ω₀ - homogenizedScalar P n) * (∇ ψ y i)) ∧
    (∀ (i j m) (ψ : ℝᵈ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ y, ⟪correctorWeakGrad (fun z ↦ σ i j m z ω₀) y, ∇ ψ y⟫_ℝ =
        ∫ y, (correctorFluxResidual P a φ i y ω₀ j * (∇ ψ y m) -
          correctorFluxResidual P a φ i y ω₀ m * (∇ ψ y j))) ∧
    (∀ i, ∫ y in centeredUnitCube (0 : ℝᵈ), β i y ω₀ = 0) ∧
    (∀ i j m, ∫ y in centeredUnitCube (0 : ℝᵈ), σ i j m y ω₀ = 0) ∧
    (∀ i j, ∀ᵐ y ∂volume, (∑ m, correctorWeakGrad (fun z ↦ σ i j m z ω₀) y m) =
      correctorFluxResidual P a φ i y ω₀ j) ∧
    (∀ᵐ y ∂volume, (∑ i, correctorWeakGrad (fun z ↦ β i z ω₀) y i) =
      n y ω₀ - homogenizedScalar P n)) ∧
  (∀ i, Dynamics.IsStationaryRandomField P τ (fun x ω₀ ↦ correctorWeakGrad (fun y ↦ β i y ω₀) x) ∧
    MemLp (fun ω₀ ↦ correctorWeakGrad (fun y ↦ β i y ω₀) 0) 2 P ∧
    ∫ ω₀, correctorWeakGrad (fun y ↦ β i y ω₀) 0 ∂P = 0) ∧
  (∀ i j m,
    Dynamics.IsStationaryRandomField P τ (fun x ω₀ ↦ correctorWeakGrad (fun y ↦ σ i j m y ω₀) x) ∧
    MemLp (fun ω₀ ↦ correctorWeakGrad (fun y ↦ σ i j m y ω₀) 0) 2 P ∧
    ∫ ω₀, correctorWeakGrad (fun y ↦ σ i j m y ω₀) 0 ∂P = 0)

/-- Definitional unfolding of `IsExtendedCorrector`. -/
theorem isExtendedCorrector_def {Ω_prob : Type*} [MeasurableSpace Ω_prob] (P : Measure Ω_prob)
    (τ : ℝᵈ → Ω_prob → Ω_prob) (a : ℝᵈ → Ω_prob → Matrix (Fin d) (Fin d) ℝ)
    (n : ℝᵈ → Ω_prob → ℝ) (φ : Fin d → ℝᵈ → Ω_prob → ℝ) (β : Fin d → ℝᵈ → Ω_prob → ℝ)
    (σ : Fin d → Fin d → Fin d → ℝᵈ → Ω_prob → ℝ) :
    IsExtendedCorrector P τ a n φ β σ = ((∀ᵐ ω₀ ∂P, (∀ i, MemW12Loc (fun y ↦ β i y ω₀)) ∧
      (∀ i j m, MemW12Loc (fun y ↦ σ i j m y ω₀)) ∧ (∀ i j m y, σ i j m y ω₀ = -σ i m j y ω₀) ∧
      (∀ (i) (ψ : ℝᵈ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ y, ⟪correctorWeakGrad (fun z ↦ β i z ω₀) y, ∇ ψ y⟫_ℝ =
          ∫ y, (n y ω₀ - homogenizedScalar P n) * (∇ ψ y i)) ∧
      (∀ (i j m) (ψ : ℝᵈ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ y, ⟪correctorWeakGrad (fun z ↦ σ i j m z ω₀) y, ∇ ψ y⟫_ℝ =
          ∫ y, (correctorFluxResidual P a φ i y ω₀ j * (∇ ψ y m) -
            correctorFluxResidual P a φ i y ω₀ m * (∇ ψ y j))) ∧
      (∀ i, ∫ y in centeredUnitCube (0 : ℝᵈ), β i y ω₀ = 0) ∧
      (∀ i j m, ∫ y in centeredUnitCube (0 : ℝᵈ), σ i j m y ω₀ = 0) ∧
      (∀ i j, ∀ᵐ y ∂volume, (∑ m, correctorWeakGrad (fun z ↦ σ i j m z ω₀) y m) =
        correctorFluxResidual P a φ i y ω₀ j) ∧
      (∀ᵐ y ∂volume, (∑ i, correctorWeakGrad (fun z ↦ β i z ω₀) y i) =
        n y ω₀ - homogenizedScalar P n)) ∧
      (∀ i, Dynamics.IsStationaryRandomField P τ
          (fun x ω₀ ↦ correctorWeakGrad (fun y ↦ β i y ω₀) x) ∧
        MemLp (fun ω₀ ↦ correctorWeakGrad (fun y ↦ β i y ω₀) 0) 2 P ∧
        ∫ ω₀, correctorWeakGrad (fun y ↦ β i y ω₀) 0 ∂P = 0) ∧
      (∀ i j m, Dynamics.IsStationaryRandomField P τ
          (fun x ω₀ ↦ correctorWeakGrad (fun y ↦ σ i j m y ω₀) x) ∧
        MemLp (fun ω₀ ↦ correctorWeakGrad (fun y ↦ σ i j m y ω₀) 0) 2 P ∧
        ∫ ω₀, correctorWeakGrad (fun y ↦ σ i j m y ω₀) 0 ∂P = 0)) := by rfl

theorem isExtendedCorrector_iff {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob}
    {τ : ℝᵈ → Ω_prob → Ω_prob} {a : ℝᵈ → Ω_prob → Matrix (Fin d) (Fin d) ℝ}
    {n : ℝᵈ → Ω_prob → ℝ} {φ : Fin d → ℝᵈ → Ω_prob → ℝ} {β : Fin d → ℝᵈ → Ω_prob → ℝ}
    {σ : Fin d → Fin d → Fin d → ℝᵈ → Ω_prob → ℝ} :
    IsExtendedCorrector P τ a n φ β σ ↔ ((∀ᵐ ω₀ ∂P, (∀ i, MemW12Loc (fun y ↦ β i y ω₀)) ∧
      (∀ i j m, MemW12Loc (fun y ↦ σ i j m y ω₀)) ∧ (∀ i j m y, σ i j m y ω₀ = -σ i m j y ω₀) ∧
      (∀ (i) (ψ : ℝᵈ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ y, ⟪correctorWeakGrad (fun z ↦ β i z ω₀) y, ∇ ψ y⟫_ℝ =
          ∫ y, (n y ω₀ - homogenizedScalar P n) * (∇ ψ y i)) ∧
      (∀ (i j m) (ψ : ℝᵈ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ y, ⟪correctorWeakGrad (fun z ↦ σ i j m z ω₀) y, ∇ ψ y⟫_ℝ =
          ∫ y, (correctorFluxResidual P a φ i y ω₀ j * (∇ ψ y m) -
            correctorFluxResidual P a φ i y ω₀ m * (∇ ψ y j))) ∧
      (∀ i, ∫ y in centeredUnitCube (0 : ℝᵈ), β i y ω₀ = 0) ∧
      (∀ i j m, ∫ y in centeredUnitCube (0 : ℝᵈ), σ i j m y ω₀ = 0) ∧
      (∀ i j, ∀ᵐ y ∂volume, (∑ m, correctorWeakGrad (fun z ↦ σ i j m z ω₀) y m) =
        correctorFluxResidual P a φ i y ω₀ j) ∧
      (∀ᵐ y ∂volume, (∑ i, correctorWeakGrad (fun z ↦ β i z ω₀) y i) =
        n y ω₀ - homogenizedScalar P n)) ∧
      (∀ i, Dynamics.IsStationaryRandomField P τ
          (fun x ω₀ ↦ correctorWeakGrad (fun y ↦ β i y ω₀) x) ∧
        MemLp (fun ω₀ ↦ correctorWeakGrad (fun y ↦ β i y ω₀) 0) 2 P ∧
        ∫ ω₀, correctorWeakGrad (fun y ↦ β i y ω₀) 0 ∂P = 0) ∧
      (∀ i j m, Dynamics.IsStationaryRandomField P τ
          (fun x ω₀ ↦ correctorWeakGrad (fun y ↦ σ i j m y ω₀) x) ∧
        MemLp (fun ω₀ ↦ correctorWeakGrad (fun y ↦ σ i j m y ω₀) 0) 2 P ∧
        ∫ ω₀, correctorWeakGrad (fun y ↦ σ i j m y ω₀) 0 ∂P = 0)) := by exact Iff.rfl

private lemma integral_gradient_coord_eq_zero {ψ : ℝᵈ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ) (i : Fin d) : ∫ x : ℝᵈ, (∇ ψ x).ofLp i = 0 := by
  let v : ℝᵈ := EuclideanSpace.single i (1 : ℝ)
  let Φ : 𝓓((⊤ : Opens ℝᵈ), ℝ) := TestFunction.mk ψ hψ hcpt (Set.subset_univ _)
  have hw := TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := (⊤ : Opens ℝᵈ)) (v := v) (1 : ℝ)
  have hibp := hw.integral_lineDeriv_smul_eq_neg_integral_smul Φ
  simp only [smul_eq_mul, mul_one, mul_zero, integral_zero, neg_zero] at hibp
  have hcoord : ∀ x : ℝᵈ, (∇ ψ x).ofLp i = lineDeriv ℝ (⇑Φ) x v := fun x ↦ by
    have hdiff : DifferentiableAt ℝ ψ x := (hψ.differentiable (by simp)).differentiableAt
    have hld := (hdiff.hasGradientAt.hasFDerivAt.hasLineDerivAt v).lineDeriv
    rw [InnerProductSpace.toDual_apply_apply] at hld
    dsimp only [v] at hld
    rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at hld
    dsimp only [Φ]; rw [TestFunction.coe_mk]; exact hld.symm
  simp_rw [hcoord]; exact hibp

/-- Positive witness: for constant unit conductivity $a \equiv I$, $\phi \equiv 0$ is a valid
stationary corrector. -/
theorem isStationaryCorrector_const_one_zero {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (P : Measure Ω_prob) (τ : ℝᵈ → Ω_prob → Ω_prob) :
    IsStationaryCorrector P τ (fun _ _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 := by
  rw [isStationaryCorrector_iff]
  refine ⟨Eventually.of_forall fun ω₀ i ↦ ⟨memW12Loc_fun_zero, fun ψ hψ hcpt ↦ ?_, by simp⟩,
    fun i ↦ ?_⟩
  · have hfn : (fun x ↦ ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ
        ((correctorWeakGrad (fun y ↦ (0 : Fin d → ℝᵈ → Ω_prob → ℝ) i y ω₀) x).ofLp +
          (EuclideanSpace.single i (1 : ℝ)).ofLp)) ⬝ᵥ (∇ ψ x).ofLp) =
        fun x ↦ (∇ ψ x).ofLp i := by
      ext x
      simp only [Pi.zero_apply, correctorWeakGrad_fun_zero, WithLp.ofLp_zero, zero_add,
        Matrix.one_mulVec]
      simp [dotProduct]
    rw [hfn]; exact integral_gradient_coord_eq_zero hψ hcpt i
  · simp only [Pi.zero_apply, correctorWeakGrad_fun_zero]
    exact ⟨Dynamics.isStationaryRandomField_const P τ 0, MemLp.zero, by simp⟩

/-- Positive witness: for any constant conductivity matrix $M$ and $\phi \equiv 0$ on a
probability space, the homogenized matrix is $M$. -/
theorem stochasticHomogenizedMatrix_const_zero {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (P : Measure Ω_prob) [IsProbabilityMeasure P] (M : Matrix (Fin d) (Fin d) ℝ) :
    stochasticHomogenizedMatrix P (fun (_ : ℝᵈ) (_ : Ω_prob) ↦ M) 0 = M := by
  ext i j
  rw [stochasticHomogenizedMatrix_apply]
  simp only [Pi.zero_apply, correctorWeakGrad_fun_zero, WithLp.ofLp_zero, add_zero]
  have hdot : (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
      (M *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) = M i j := by
    simp [dotProduct, Matrix.mulVec]
  rw [hdot]; simp

/-- Positive witness: for constant unit conductivity $a \equiv I$ and $\phi \equiv 0$ on a
probability space, the homogenized matrix is $I$. -/
theorem stochasticHomogenizedMatrix_const_one_zero {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (P : Measure Ω_prob) [IsProbabilityMeasure P] :
    stochasticHomogenizedMatrix P
      (fun (_ : ℝᵈ) (_ : Ω_prob) ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 = 1 :=
  stochasticHomogenizedMatrix_const_zero P 1

/-- Non-symmetric 2D witness: for $M = \begin{pmatrix} 2 & 1 \\ -1 & 2 \end{pmatrix}$ and
$\phi \equiv 0$ under `Measure.dirac ()`, the homogenized matrix recovers $M$ (not $M^{\mathsf{T}}$)
and the corrector flux residual vanishes identically. -/
theorem stochasticHomogenizedMatrix_nonsym_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; -1, 2]
    let P : Measure Unit := Measure.dirac ()
    stochasticHomogenizedMatrix P (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : Unit) ↦ M) 0 = M ∧
      ∀ (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
        correctorFluxResidual P (fun _ _ ↦ M) 0 i y () = 0 := by
  intro M P
  have hhom := stochasticHomogenizedMatrix_const_zero P M
  refine ⟨hhom, fun i y ↦ ?_⟩
  ext j
  rw [correctorFluxResidual_apply, hhom]
  simp only [Pi.zero_apply, correctorWeakGrad_fun_zero, WithLp.ofLp_zero, add_zero]
  have hdot : (EuclideanSpace.single j (1 : ℝ)).ofLp ⬝ᵥ
      (M *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) = M j i := by
    simp [dotProduct, Matrix.mulVec]
  rw [hdot, sub_self]

/-- Positive witness: for constant unit refractive index $n \equiv 1$ on a probability space, the
homogenized scalar is $1$. -/
theorem homogenizedScalar_const_one {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (P : Measure Ω_prob) [IsProbabilityMeasure P] :
    homogenizedScalar P (fun (_ : ℝᵈ) (_ : Ω_prob) ↦ (1 : ℝ)) = 1 := by
  rw [homogenizedScalar_def]; simp

/-- Positive witness: for constant unit coefficients $a \equiv I$, $n \equiv 1$ on a probability
space, $\phi = 0$, $\beta = 0$, and $\sigma = 0$ satisfy `IsExtendedCorrector`. -/
theorem isExtendedCorrector_const_one_zero {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (P : Measure Ω_prob) [IsProbabilityMeasure P] (τ : ℝᵈ → Ω_prob → Ω_prob) :
    IsExtendedCorrector P τ (fun _ _ ↦ 1) (fun _ _ ↦ 1) 0 0 0 := by
  rw [isExtendedCorrector_iff]
  refine ⟨Eventually.of_forall fun ω₀ ↦ ⟨fun _ ↦ memW12Loc_fun_zero, fun _ _ _ ↦ memW12Loc_fun_zero,
    fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp [homogenizedScalar_const_one],
    fun _ _ _ _ _ _ ↦ by simp, fun _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun i j ↦ Eventually.of_forall fun y ↦ by simp,
    Eventually.of_forall fun y ↦ by simp [homogenizedScalar_const_one]⟩, ?_, ?_⟩
  · intro i
    simp only [Pi.zero_apply, correctorWeakGrad_fun_zero]
    exact ⟨Dynamics.isStationaryRandomField_const P τ 0, MemLp.zero, by simp⟩
  · intro i j m
    simp only [Pi.zero_apply, correctorWeakGrad_fun_zero]
    exact ⟨Dynamics.isStationaryRandomField_const P τ 0, MemLp.zero, by simp⟩

/-- Negative witness: for $d \ge 1$, the zero matrix field fails uniform ellipticity on any
nonempty set $U \subseteq \mathbb{R}^d$. -/
theorem not_isUniformlyEllipticCoeff_zero (hd : 1 ≤ d) {U : Set ℝᵈ} (hU : U.Nonempty)
    (lam Lam : ℝ) :
    ¬ IsUniformlyEllipticCoeff U (fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℝ)) lam Lam := by
  intro hell
  rw [isUniformlyEllipticCoeff_iff] at hell
  obtain ⟨x, hx⟩ := hU
  let e₀ : ℝᵈ := EuclideanSpace.single ⟨0, hd⟩ 1
  have hlow := hell.lower_bound hx e₀
  have hnorm : ‖e₀‖ = 1 := by simp [e₀]
  have hq : (0 : Matrix (Fin d) (Fin d) ℝ).toQuadraticForm' e₀.ofLp = 0 := by
    rw [Matrix.toQuadraticForm'_apply]; simp
  rw [hnorm, hq, one_pow, mul_one] at hlow
  linarith [hell.pos]

end WeakFormsAndCorrectors

end

end EllipticHomogenization

end
