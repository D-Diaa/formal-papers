module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.PDE.LayerPotential.CapacitanceMatrix
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.Analysis.PDE.LayerPotential.LatticeGreen.BasisCutoff
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Periodic Subwavelength Resonator Lattices and Generalized Capacitance Matrices

Theory of periodic three-dimensional resonator lattices ($1 \le d \le 3$ periodic directions in
$\mathbb{R}^3$ with $N \ge 1$ inclusions per unit cell), reciprocal Brillouin-zone geometry,
Yukawa-regularized lattice Green kernels, Sommerfeld radiation, generalized finite-cluster
capacitance matrices, and basic properties of continuous Brillouin-zone capacitance symbols:
1. `PeriodicResonatorLattice` (`1 ≤ d ≤ 3, N ≥ 1`), proof under standard Lean axioms that every
   finite lattice truncation forms an `IsDisjointResonatorFamily`, and canonical concrete
   witnesses `cubicSingleSphereLattice` and `dimerChainLattice`.
2. Finite Euclidean lattice balls `latticeBall`, nonsingular `basisMatrix`, positive
   `unitCellVolume`, explicit `dualLatticeBasis` ($2\pi$ biorthogonality), `brillouinPoint`, and
   positive `brillouinVolume`.
3. Absolute lattice summability of the Yukawa-regularized quasi-periodic Green kernel
   `quasiPeriodicYukawaGreen3D` for all $\eta > 0$, outgoing `helmholtzGreen3D`, Sommerfeld
   radiation for $\mathrm{Im}(k) \ge 0$, and ray blow-up sharpness for $\mathrm{Im}(k) < 0$.
4. `generalizedCapacitanceMatrix`, its strictly positive-definite symmetrization
   `symmGeneralizedCapacitance`, positive linearly scaling eigenvalues
   `generalizedCapacitanceEigenvalue`, equilibrium capacitance matrices, and uniqueness,
   conjugation symmetry, and zero-quasi-momentum charge neutrality of continuous Brillouin-zone
   capacitance symbols (`IsQuasiPeriodicCapacitanceSymbol`,
   `quasiPeriodicCapacitance_zero_mulVec_one`).

## Main definitions

* `PaperLib.LayerPotential.openUnitCell`, `PaperLib.LayerPotential.PeriodicResonatorLattice`,
  `PaperLib.LayerPotential.PeriodicResonatorLattice.latticePoint`,
  `PaperLib.LayerPotential.PeriodicResonatorLattice.finiteArrayFamily`,
  `PaperLib.LayerPotential.cubicSingleSphereLattice`, `PaperLib.LayerPotential.dimerChainLattice`.
* `PaperLib.LayerPotential.PeriodicResonatorLattice.latticeBall`,
  `PaperLib.LayerPotential.PeriodicResonatorLattice.basisMatrix`,
  `PaperLib.LayerPotential.PeriodicResonatorLattice.unitCellVolume`,
  `PaperLib.LayerPotential.PeriodicResonatorLattice.dualLatticeBasis`,
  `PaperLib.LayerPotential.PeriodicResonatorLattice.brillouinPoint`,
  `PaperLib.LayerPotential.PeriodicResonatorLattice.brillouinVolume`.
* `PaperLib.LayerPotential.quasiPeriodicYukawaTerm`,
  `PaperLib.LayerPotential.quasiPeriodicYukawaGreen3D`,
  `PaperLib.LayerPotential.helmholtzGreen3D`,
  `PaperLib.LayerPotential.helmholtzSingleLayerPotential3D`,
  `PaperLib.LayerPotential.radialDeriv3D`, `PaperLib.LayerPotential.SatisfiesSommerfeldRadiation`,
  `PaperLib.LayerPotential.euclideanLaplacian3D`,
  `PaperLib.LayerPotential.IsSubwavelengthResonance`.
* `PaperLib.LayerPotential.resonatorWeight`,
  `PaperLib.LayerPotential.generalizedCapacitanceMatrix`,
  `PaperLib.LayerPotential.symmGeneralizedCapacitance`,
  `PaperLib.LayerPotential.generalizedCapacitanceEigenvalue`,
  `PaperLib.LayerPotential.PeriodicResonatorLattice.truncatedCapacitanceEntry`,
  `PaperLib.LayerPotential.IsEquilibriumCapacitanceMatrix`,
  `PaperLib.LayerPotential.equilibriumCapacitanceMatrix`,
  `PaperLib.LayerPotential.PeriodicResonatorLattice.truncatedEquilibriumCapacitanceEntry`,
  `PaperLib.LayerPotential.IsQuasiPeriodicCapacitanceSymbol`.

## Main results

* `PaperLib.LayerPotential.PeriodicResonatorLattice.isDisjointResonatorFamily_finiteArray`,
  `PaperLib.LayerPotential.PeriodicResonatorLattice.det_basisMatrix_ne_zero`,
  `PaperLib.LayerPotential.PeriodicResonatorLattice.unitCellVolume_pos`,
  `PaperLib.LayerPotential.PeriodicResonatorLattice.inner_latticeBasis_dualLatticeBasis`,
  `PaperLib.LayerPotential.PeriodicResonatorLattice.brillouinPoint_eq_zero_iff`,
  `PaperLib.LayerPotential.PeriodicResonatorLattice.brillouinVolume_pos`.
* `PaperLib.LayerPotential.summable_quasiPeriodicYukawaTerm`,
  `PaperLib.LayerPotential.satisfiesSommerfeldRadiation_helmholtzGreen3D`,
  `PaperLib.LayerPotential.tendsto_sommerfeldDefect_helmholtzGreen3D_atTop_of_im_neg`.
* `PaperLib.LayerPotential.symmGeneralizedCapacitance_posDef`,
  `PaperLib.LayerPotential.generalizedCapacitanceEigenvalue_pos`,
  `PaperLib.LayerPotential.generalizedCapacitanceEigenvalue_scale`,
  `PaperLib.LayerPotential.exists_eigenvector_generalizedCapacitanceMatrix`,
  `PaperLib.LayerPotential.equilibriumCapacitanceMatrix_eq_capacitanceMatrix`,
  `PaperLib.LayerPotential.IsQuasiPeriodicCapacitanceSymbol.unique`,
  `PaperLib.LayerPotential.IsQuasiPeriodicCapacitanceSymbol.neg_eq_map_star`,
  `PaperLib.LayerPotential.quasiPeriodicCapacitance_zero_mulVec_one`.

## References

* H. Ammari, H. Kang, and H. Lee, *Layer Potential Techniques in Spectral Analysis*,
  Mathematical Surveys and Monographs 153, Amer. Math. Soc., 2009, §2.11.
* H. Ammari, B. Davies, and E. O. Hiltunen, *Functional analytic methods for discrete
  approximations of subwavelength resonator systems*, SIAM J. Math. Anal. 55(6) (2023),
  7616–7634.
* D. Colton and R. Kress, *Integral Equation Methods in Scattering Theory*, SIAM, 2013.
-/

public section

noncomputable section

namespace PaperLib.LayerPotential

open _root_.LayerPotential Bornology Filter Matrix MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace
open scoped Matrix NNReal Topology

/-! ### 1. Periodic Resonator Systems, Finite Arrays, and Concrete Witnesses -/

section PeriodicSystems

/-- Open semi-periodic unit cell $Y(b) \subseteq \mathbb{R}^3$ spanned by $b_1, \dots, b_d$ with
coefficients in $(0, 1)$ plus any vector transverse to the first $d$ coordinates. -/
def openUnitCell {d : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ c : Fin d → ℝ, (∀ j, c j ∈ Ioo (0 : ℝ) 1) ∧
    ∃ w : EuclideanSpace ℝ (Fin 3), (∀ k : Fin 3, k.1 < d → w k = 0) ∧
      x = ∑ j, c j • b j + w}

/-- Membership characterization for `openUnitCell`. -/
theorem mem_openUnitCell_iff {d : ℕ} {b : Fin d → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ openUnitCell b ↔
      ∃ c : Fin d → ℝ, (∀ j, c j ∈ Ioo (0 : ℝ) 1) ∧
        ∃ w : EuclideanSpace ℝ (Fin 3), (∀ k : Fin 3, k.1 < d → w k = 0) ∧
          x = ∑ j, c j • b j + w := by
  rfl

/-- A $d$-periodic resonator system ($1 \le d \le 3$) in $\mathbb{R}^3$ with $N \ge 1$ pairwise
disjoint $C^{1,s}$ resonator inclusions contained in the open unit cell. -/
@[ext]
structure PeriodicResonatorLattice (d N : ℕ) where
  /-- Periodicity dimension is positive ($d \ge 1$). -/
  dim_pos : 0 < d
  /-- Periodicity dimension is at most ambient dimension ($d \le 3$). -/
  dim_le_three : d ≤ 3
  /-- Number of resonators per unit cell is positive ($N \ge 1$). -/
  num_pos : 0 < N
  /-- Boundary Hölder exponent $s \in (0, 1]$. -/
  holderExp : ℝ
  /-- Strict positivity $0 < s$. -/
  holder_pos : 0 < holderExp
  /-- Upper bound $s \le 1$. -/
  holder_le_one : holderExp ≤ 1
  /-- Bravais lattice basis vectors $b_1, \dots, b_d \in \mathbb{R}^3$. -/
  latticeBasis : Fin d → EuclideanSpace ℝ (Fin 3)
  /-- Lattice basis vectors vanish in the $3 - d$ non-periodic coordinates. -/
  basis_perp_zero : ∀ (j : Fin d) (k : Fin 3), d ≤ k.1 → latticeBasis j k = 0
  /-- Linear independence of the lattice basis over $\mathbb{R}$. -/
  linearIndependent : LinearIndependent ℝ latticeBasis
  /-- Unit-cell resonator inclusions $D_1, \dots, D_N \subseteq \mathbb{R}^3$. -/
  resonator : Fin N → Set (EuclideanSpace ℝ (Fin 3))
  /-- Compact closure of each resonator lies strictly inside `openUnitCell`. -/
  closure_subset_unitCell : ∀ i, closure (resonator i) ⊆ openUnitCell latticeBasis
  /-- Each $D_i$ is a $C^{1,s}$ resonator inclusion. -/
  isResonator : ∀ i, IsResonatorInclusion holderExp (resonator i)
  /-- Closures $\overline{D_i}$ are pairwise disjoint inside the unit cell. -/
  pairwise_disjoint :
    Pairwise fun i j ↦ Disjoint (closure (resonator i)) (closure (resonator j))

/-- Bravais lattice vector $\Lambda(m) = \sum_{j=1}^d m_j\,b_j \in \mathbb{R}^3$. -/
def PeriodicResonatorLattice.latticePoint {d N : ℕ} (S : PeriodicResonatorLattice d N)
    (m : Fin d → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  ∑ j, (m j : ℝ) • S.latticeBasis j

/-- Definitional unfolding of `PeriodicResonatorLattice.latticePoint`. -/
theorem PeriodicResonatorLattice.latticePoint_def {d N : ℕ} (S : PeriodicResonatorLattice d N)
    (m : Fin d → ℤ) :
    S.latticePoint m = ∑ j, (m j : ℝ) • S.latticeBasis j := by
  rfl

@[simp]
theorem PeriodicResonatorLattice.latticePoint_zero {d N : ℕ} (S : PeriodicResonatorLattice d N) :
    S.latticePoint 0 = 0 := by
  simp [PeriodicResonatorLattice.latticePoint]

theorem PeriodicResonatorLattice.latticePoint_add {d N : ℕ} (S : PeriodicResonatorLattice d N)
    (m n : Fin d → ℤ) :
    S.latticePoint (m + n) = S.latticePoint m + S.latticePoint n := by
  simp [PeriodicResonatorLattice.latticePoint, add_smul, Finset.sum_add_distrib]

/-- Finite array of shifted resonators
$(D_i + \Lambda(m))_{(m, i) \in J \times \mathrm{Fin}\,N}$. -/
def PeriodicResonatorLattice.finiteArrayFamily {d N : ℕ} (S : PeriodicResonatorLattice d N)
    (J : Finset (Fin d → ℤ)) : (↥J × Fin N) → Set (EuclideanSpace ℝ (Fin 3)) :=
  fun p ↦ (fun x ↦ x + S.latticePoint p.1.1) '' S.resonator p.2

@[simp]
theorem PeriodicResonatorLattice.finiteArrayFamily_apply {d N : ℕ}
    (S : PeriodicResonatorLattice d N) (J : Finset (Fin d → ℤ)) (p : ↥J × Fin N) :
    S.finiteArrayFamily J p = (fun x ↦ x + S.latticePoint p.1.1) '' S.resonator p.2 := by
  rfl

/-- Every finite lattice truncation of a `PeriodicResonatorLattice` forms an
`IsDisjointResonatorFamily` in $\mathbb{R}^3$. -/
theorem PeriodicResonatorLattice.isDisjointResonatorFamily_finiteArray {d N : ℕ}
    (S : PeriodicResonatorLattice d N) (J : Finset (Fin d → ℤ)) :
    IsDisjointResonatorFamily S.holderExp (S.finiteArrayFamily J) := by
  rw [isDisjointResonatorFamily_iff]
  refine ⟨fun p ↦ (S.isResonator p.2).translate (S.latticePoint p.1.1), fun p q hpq ↦ ?_⟩
  let Tp := (Homeomorph.addRight (S.latticePoint p.1.1))
  let Tq := (Homeomorph.addRight (S.latticePoint q.1.1))
  dsimp [PeriodicResonatorLattice.finiteArrayFamily]
  rw [show (fun x ↦ x + S.latticePoint p.1.1) = ⇑Tp from rfl,
    show (fun x ↦ x + S.latticePoint q.1.1) = ⇑Tq from rfl,
    ← Tp.image_closure, ← Tq.image_closure]
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have hxy : x + S.latticePoint p.1.1 = y + S.latticePoint q.1.1 := hxy.symm
  obtain ⟨cx, hcx, wx, hwx, rfl⟩ := S.closure_subset_unitCell p.2 hx
  obtain ⟨cy, hcy, wy, hwy, rfl⟩ := S.closure_subset_unitCell q.2 hy
  have hw_eq : wx = wy := by
    ext k
    by_cases hk : k.1 < d
    · rw [hwx k hk, hwy k hk]
    · have hkx := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z k) hxy
      simpa only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        PeriodicResonatorLattice.latticePoint, S.basis_perp_zero _ k (Nat.le_of_not_lt hk),
        smul_zero, Finset.sum_const_zero, zero_add, add_zero] using hkx
  subst hw_eq
  have hlin : ∑ j, (cx j + (p.1.1 j : ℝ) - (cy j + (q.1.1 j : ℝ))) • S.latticeBasis j = 0 := by
    have h1 : (∑ j, cx j • S.latticeBasis j) + S.latticePoint p.1.1 =
        (∑ j, cy j • S.latticeBasis j) + S.latticePoint q.1.1 := by
      calc (∑ j, cx j • S.latticeBasis j) + S.latticePoint p.1.1
          = (∑ j, cx j • S.latticeBasis j + wx) + S.latticePoint p.1.1 - wx := by module
        _ = (∑ j, cy j • S.latticeBasis j + wx) + S.latticePoint q.1.1 - wx := by rw [hxy]
        _ = (∑ j, cy j • S.latticeBasis j) + S.latticePoint q.1.1 := by module
    dsimp [PeriodicResonatorLattice.latticePoint] at h1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at h1
    exact (Finset.sum_congr rfl fun _ _ ↦ by module).trans h1
  have hcoeff := Fintype.linearIndependent_iff.mp S.linearIndependent _ hlin
  have hmn : p.1 = q.1 := by
    apply Subtype.ext; funext j
    have hj := sub_eq_zero.mp (hcoeff j)
    have h1 := Int.cast_lt.mp (show ((p.1.1 j - q.1.1 j : ℤ) : ℝ) < (1 : ℤ) by
      push_cast; linarith [(hcx j).1, (hcy j).2])
    have h2 := Int.cast_lt.mp (show ((-1 : ℤ) : ℝ) < ((p.1.1 j - q.1.1 j : ℤ) : ℝ) by
      push_cast; linarith [(hcx j).2, (hcy j).1])
    omega
  have hij : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext hmn h)
  rw [show ∑ j, cy j • S.latticeBasis j + wx = ∑ j, cx j • S.latticeBasis j + wx from
    by rw [hmn] at hxy; exact (add_right_cancel hxy).symm] at hy
  exact Set.disjoint_left.mp (S.pairwise_disjoint hij) hx hy

private lemma linearIndependent_stdBasisPrefix {d : ℕ} (hd₃ : d ≤ 3) :
    LinearIndependent ℝ (fun j : Fin d ↦
      EuclideanSpace.single (⟨j.1, lt_of_lt_of_le j.2 hd₃⟩ : Fin 3) (1 : ℝ)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg j
  have heval := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z ⟨j.1, lt_of_lt_of_le j.2 hd₃⟩) hg
  rw [PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply] at heval
  have heval' : (∑ x : Fin d, g x *
      if (⟨j.1, lt_of_lt_of_le j.2 hd₃⟩ : Fin 3) = ⟨x.1, lt_of_lt_of_le x.2 hd₃⟩
      then (1 : ℝ) else 0) = 0 := by simpa [PiLp.smul_apply, EuclideanSpace.single] using heval
  rw [Finset.sum_eq_single j] at heval'
  · simpa using heval'
  · intro i _ hij
    simp [show (⟨j.1, lt_of_lt_of_le j.2 hd₃⟩ : Fin 3) ≠ ⟨i.1, lt_of_lt_of_le i.2 hd₃⟩ from
      fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h).symm)]
  · intro hj_not; exact (hj_not (Finset.mem_univ j)).elim

private lemma closedBall_subset_openUnitCell_std {d : ℕ} (hd₃ : d ≤ 3)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (_ : 0 < R)
    (hsub : ∀ j : Fin d, 0 < x₀ ⟨j.1, lt_of_lt_of_le j.2 hd₃⟩ - R ∧
      x₀ ⟨j.1, lt_of_lt_of_le j.2 hd₃⟩ + R < 1) :
    closedBall x₀ R ⊆ openUnitCell (fun j : Fin d ↦
      EuclideanSpace.single (⟨j.1, lt_of_lt_of_le j.2 hd₃⟩ : Fin 3) (1 : ℝ)) := by
  intro x hx
  rw [mem_closedBall, dist_eq_norm] at hx
  refine ⟨fun j ↦ x ⟨j.1, lt_of_lt_of_le j.2 hd₃⟩, fun j ↦ ?_,
    WithLp.toLp 2 (fun k : Fin 3 ↦ if k.1 < d then (0 : ℝ) else x k),
    fun k hk ↦ by simp [hk], ?_⟩
  · have hcoord : |x ⟨j.1, lt_of_lt_of_le j.2 hd₃⟩ - x₀ ⟨j.1, lt_of_lt_of_le j.2 hd₃⟩| ≤ R :=
      (PiLp.norm_apply_le (x - x₀) ⟨j.1, lt_of_lt_of_le j.2 hd₃⟩).trans hx
    rw [abs_le] at hcoord
    exact ⟨by linarith [(hsub j).1], by linarith [(hsub j).2]⟩
  · ext k
    simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
    by_cases hk : k.1 < d
    · simp only [hk, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single ⟨k.1, hk⟩]
      · simp [EuclideanSpace.single]
      · intro j _ hjk
        have hne : k ≠ (⟨j.1, lt_of_lt_of_le j.2 hd₃⟩ : Fin 3) := fun h ↦
          hjk (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h).symm)
        simp [PiLp.smul_apply, EuclideanSpace.single, hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_zero, zero_add]
      intro j _
      have hne : k ≠ (⟨j.1, lt_of_lt_of_le j.2 hd₃⟩ : Fin 3) := fun h ↦
        hk (by have hj_lt := congrArg (Fin.val : Fin 3 → ℕ) h; dsimp at hj_lt; omega)
      simp [PiLp.smul_apply, EuclideanSpace.single, hne]

/-- Concrete witness: $d$-periodic cubic lattice ($1 \le d \le 3$) with a single sphere of
radius $1 / 4$ centered in the unit cell. -/
def cubicSingleSphereLattice {d : ℕ} (hd₀ : 0 < d) (hd₃ : d ≤ 3) :
    PeriodicResonatorLattice d 1 where
  dim_pos := hd₀
  dim_le_three := hd₃
  num_pos := Nat.zero_lt_one
  holderExp := 1
  holder_pos := zero_lt_one
  holder_le_one := le_rfl
  latticeBasis j := EuclideanSpace.single ⟨j.1, lt_of_lt_of_le j.2 hd₃⟩ 1
  basis_perp_zero j k hk := by
    have hne : k ≠ ⟨j.1, lt_of_lt_of_le j.2 hd₃⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [EuclideanSpace.single, hne]
  linearIndependent := linearIndependent_stdBasisPrefix hd₃
  resonator _ := ball (∑ j : Fin d, (1 / 2 : ℝ) •
    EuclideanSpace.single (⟨j.1, lt_of_lt_of_le j.2 hd₃⟩ : Fin 3) 1) (1 / 4)
  closure_subset_unitCell _ := by
    rw [closure_ball _ (by norm_num)]
    refine closedBall_subset_openUnitCell_std hd₃ _ (by norm_num) fun j ↦ ?_
    have hj : (∑ i : Fin d, (1 / 2 : ℝ) •
        EuclideanSpace.single (⟨i.1, lt_of_lt_of_le i.2 hd₃⟩ : Fin 3) (1 : ℝ))
        ⟨j.1, lt_of_lt_of_le j.2 hd₃⟩ = 1 / 2 := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      have hj' : (∑ i : Fin d, (1 / 2 : ℝ) *
          if (⟨j.1, lt_of_lt_of_le j.2 hd₃⟩ : Fin 3) = ⟨i.1, lt_of_lt_of_le i.2 hd₃⟩
          then (1 : ℝ) else 0) = 1 / 2 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          have hne : (⟨j.1, lt_of_lt_of_le j.2 hd₃⟩ : Fin 3) ≠ ⟨i.1, lt_of_lt_of_le i.2 hd₃⟩ :=
            fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h).symm)
          simp [hne]
        · intro hnot; exact (hnot (Finset.mem_univ j)).elim
      simpa [PiLp.smul_apply, EuclideanSpace.single] using hj'
    rw [hj]; constructor <;> norm_num
  isResonator _ := isResonatorInclusion_ball zero_lt_one le_rfl (by norm_num) _
  pairwise_disjoint i j hij := (hij (Subsingleton.elim i j)).elim

/-- Concrete witness: one-dimensional dimer chain ($d = 1, N = 2$) of two disjoint spheres of
radius $1 / 8$ per unit cell. -/
def dimerChainLattice : PeriodicResonatorLattice 1 2 where
  dim_pos := Nat.zero_lt_one
  dim_le_three := by omega
  num_pos := by omega
  holderExp := 1
  holder_pos := zero_lt_one
  holder_le_one := le_rfl
  latticeBasis _ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  basis_perp_zero _ k hk := by
    have hne : k ≠ 0 := fun h ↦ by subst h; omega
    simp [EuclideanSpace.single, hne]
  linearIndependent := by
    convert linearIndependent_stdBasisPrefix (d := 1) (by omega) using 1
    ext j k; fin_cases j; rfl
  resonator i := if i.1 = 0
    then ball ((1 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (1 / 8)
    else ball ((3 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (1 / 8)
  closure_subset_unitCell i := by
    have hr0 : (1 / 8 : ℝ) ≠ 0 := by norm_num
    have hfun : (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
        fun j : Fin 1 ↦
          EuclideanSpace.single (⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩ : Fin 3) (1 : ℝ) := by
      ext j k; fin_cases j; rfl
    rw [hfun]
    fin_cases i <;>
      · simp only [↓reduceIte, one_ne_zero]
        rw [closure_ball _ hr0]
        refine closedBall_subset_openUnitCell_std (by omega) _ (by norm_num) fun j ↦ ?_
        fin_cases j; simp [EuclideanSpace.single]; constructor <;> norm_num
  isResonator i := by
    fin_cases i <;> exact isResonatorInclusion_ball zero_lt_one le_rfl (by norm_num) _
  pairwise_disjoint i j hij := by
    have h01 : Disjoint
        (closedBall ((1 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (1 / 8))
        (closedBall ((3 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (1 / 8)) := by
      refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      rw [mem_closedBall, dist_eq_norm] at hx1 hx2
      have h1 := (PiLp.norm_apply_le (x - (1 / 4 : ℝ) • EuclideanSpace.single 0 1) 0).trans hx1
      have h2 := (PiLp.norm_apply_le (x - (3 / 4 : ℝ) • EuclideanSpace.single 0 1) 0).trans hx2
      simp only [PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_eq_same,
        smul_eq_mul, mul_one, Real.norm_eq_abs] at h1 h2
      rw [abs_le] at h1 h2; linarith
    have hr0 : (1 / 8 : ℝ) ≠ 0 := by norm_num
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp only [↓reduceIte, one_ne_zero]; rw [closure_ball _ hr0, closure_ball _ hr0]; exact h01
    · simp only [↓reduceIte, one_ne_zero]; rw [closure_ball _ hr0, closure_ball _ hr0]
      exact h01.symm
    · exact (hij rfl).elim

end PeriodicSystems

/-! ### 2. Lattice Balls, Dual Lattice Basis, and Brillouin Zone -/

section BrillouinGeometry

private lemma exists_lattice_norm_lower_bound {d N : ℕ} (S : PeriodicResonatorLattice d N) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : Fin d → ℝ, ∀ j : Fin d,
      c₀ * |c j| ≤ ‖∑ i, c i • S.latticeBasis i‖ := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ∑ i : Fin d, (EuclideanSpace.proj i).toLinearMap.smulRight (S.latticeBasis i)
  have hL_apply (u : EuclideanSpace ℝ (Fin d)) : L u = ∑ i, u i • S.latticeBasis i := by
    simp [L, LinearMap.sum_apply]
  have hL_cont : Continuous L := L.continuous_of_finiteDimensional
  let j₀ : Fin d := ⟨0, S.dim_pos⟩
  have hsphere_ne : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
    ⟨EuclideanSpace.single j₀ 1, by simp⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
      hsphere_ne (continuous_norm.comp hL_cont).continuousOn
  have hu₀_pos : 0 < ‖L u₀‖ := by
    rw [norm_pos_iff]; intro h0; rw [hL_apply] at h0
    have hu0 : u₀ = 0 := by
      ext i; exact Fintype.linearIndependent_iff.mp S.linearIndependent u₀ h0 i
    have h1 := mem_sphere_zero_iff_norm.mp hu₀_mem; simp [hu0] at h1
  refine ⟨‖L u₀‖, hu₀_pos, fun c j ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 c
  have hcj_le : |c j| ≤ ‖v‖ := PiLp.norm_apply_le v j
  by_cases hv : v = 0
  · have hcj0 : c j = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) hv
    simp [hcj0]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hw_mem : ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']
    have hmin : ‖L u₀‖ ≤ ‖L (‖v‖⁻¹ • v)‖ := hu₀_min hw_mem
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)] at hmin
    have hmul := mul_le_mul_of_nonneg_right hmin hv_pos.le
    rw [mul_right_comm, inv_mul_cancel₀ hv_pos.ne', one_mul, hL_apply v] at hmul
    exact (mul_le_mul_of_nonneg_left hcj_le hu₀_pos.le).trans hmul

/-- Finite Euclidean norm ball $B_S(r) = \{m \in \mathbb{Z}^d : \|\Lambda(m)\| \le r\}$. -/
def PeriodicResonatorLattice.latticeBall {d N : ℕ} (S : PeriodicResonatorLattice d N) (r : ℝ) :
    Finset (Fin d → ℤ) := by
  classical
  let B : ℕ := ⌊max r 0 / (exists_lattice_norm_lower_bound S).choose⌋₊
  exact (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
    fun m ↦ ‖S.latticePoint m‖ ≤ r

@[simp, grind =] theorem PeriodicResonatorLattice.mem_latticeBall_iff {d N : ℕ}
    (S : PeriodicResonatorLattice d N) {r : ℝ} {m : Fin d → ℤ} :
    m ∈ S.latticeBall r ↔ ‖S.latticePoint m‖ ≤ r := by
  classical
  dsimp [PeriodicResonatorLattice.latticeBall]
  rw [Finset.mem_filter, and_iff_right_iff_imp]; intro hle
  obtain ⟨hc₀_pos, hc₀_bd⟩ := (exists_lattice_norm_lower_bound S).choose_spec
  rw [Fintype.mem_piFinset]; intro j
  have h2 := (le_div_iff₀' hc₀_pos).mpr
    ((hc₀_bd (fun i ↦ (m i : ℝ)) j).trans (hle.trans (le_max_left r 0)))
  have hleB : (m j).natAbs ≤ ⌊max r 0 / (exists_lattice_norm_lower_bound S).choose⌋₊ :=
    Nat.le_floor (by simpa [Nat.cast_natAbs] using h2)
  rw [Finset.mem_Icc]; omega

/-- Nonsingular $d \times d$ basis coordinate matrix $B_{j, k} = (b_j)_k$. -/
def PeriodicResonatorLattice.basisMatrix {d N : ℕ} (S : PeriodicResonatorLattice d N) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun j k ↦ S.latticeBasis j ⟨k.1, lt_of_lt_of_le k.2 S.dim_le_three⟩

/-- Entry evaluation of `PeriodicResonatorLattice.basisMatrix`. -/
theorem PeriodicResonatorLattice.basisMatrix_apply {d N : ℕ} (S : PeriodicResonatorLattice d N)
    (j k : Fin d) :
    S.basisMatrix j k = S.latticeBasis j ⟨k.1, lt_of_lt_of_le k.2 S.dim_le_three⟩ := by
  rfl

/-- Nonsingularity $\det B \neq 0$ of `PeriodicResonatorLattice.basisMatrix`. -/
theorem PeriodicResonatorLattice.det_basisMatrix_ne_zero {d N : ℕ}
    (S : PeriodicResonatorLattice d N) :
    S.basisMatrix.det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hsum0 : ∑ j, v j • S.latticeBasis j = 0 := by
    ext k
    rw [PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply]
    by_cases hk : k.1 < d
    · have hk0 := congrArg (fun f : Fin d → ℝ ↦ f ⟨k.1, hk⟩) hv0
      simpa [vecMul, dotProduct, PeriodicResonatorLattice.basisMatrix] using hk0
    · exact Finset.sum_eq_zero fun j _ ↦ by
        rw [PiLp.smul_apply, S.basis_perp_zero j k (Nat.le_of_not_lt hk), smul_zero]
  exact hv_ne (funext (Fintype.linearIndependent_iff.mp S.linearIndependent v hsum0))

/-- Positive $d$-dimensional fundamental cell volume $|Y| = |\det B|$. -/
def PeriodicResonatorLattice.unitCellVolume {d N : ℕ} (S : PeriodicResonatorLattice d N) : ℝ :=
  |S.basisMatrix.det|

/-- Strict positivity $|Y| > 0$ of `PeriodicResonatorLattice.unitCellVolume`. -/
theorem PeriodicResonatorLattice.unitCellVolume_pos {d N : ℕ} (S : PeriodicResonatorLattice d N) :
    0 < S.unitCellVolume :=
  abs_pos.mpr S.det_basisMatrix_ne_zero

/-- Dual lattice basis vectors $b_1^*, \dots, b_d^* \in \mathbb{R}^d \times \{0\}^{3-d}$
satisfying $\langle b_j, b_i^* \rangle = 2\pi\,\delta_{ji}$. -/
def PeriodicResonatorLattice.dualLatticeBasis {d N : ℕ} (S : PeriodicResonatorLattice d N)
    (i : Fin d) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k : Fin 3 ↦
    if hk : k.1 < d then (2 * Real.pi) * (S.basisMatrix⁻¹ ⟨k.1, hk⟩ i) else 0

/-- Coordinate evaluation of `PeriodicResonatorLattice.dualLatticeBasis`. -/
theorem PeriodicResonatorLattice.dualLatticeBasis_apply {d N : ℕ}
    (S : PeriodicResonatorLattice d N) (i : Fin d) (k : Fin 3) :
    S.dualLatticeBasis i k =
      if hk : k.1 < d then (2 * Real.pi) * (S.basisMatrix⁻¹ ⟨k.1, hk⟩ i) else 0 := by
  rfl

/-- Exact $2\pi$ biorthogonality $\langle b_j, b_i^* \rangle = 2\pi\,\delta_{ji}$ of the direct
and dual lattice bases. -/
theorem PeriodicResonatorLattice.inner_latticeBasis_dualLatticeBasis {d N : ℕ}
    (S : PeriodicResonatorLattice d N) (j i : Fin d) :
    ⟪S.latticeBasis j, S.dualLatticeBasis i⟫_ℝ = if j = i then 2 * Real.pi else 0 := by
  classical
  rw [PiLp.inner_apply]
  have hunit : IsUnit S.basisMatrix.det := isUnit_iff_ne_zero.mpr S.det_basisMatrix_ne_zero
  have hmul := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j i)
    (Matrix.mul_nonsing_inv S.basisMatrix hunit)
  simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
  have hsplit : (∑ k : Fin 3, ⟪S.latticeBasis j k, S.dualLatticeBasis i k⟫_ℝ) =
      ∑ l : Fin d, (2 * Real.pi) * (S.basisMatrix j l * S.basisMatrix⁻¹ l i) := by
    let emb : Fin d ↪ Fin 3 :=
      ⟨Fin.castLE S.dim_le_three, Fin.castLE_injective S.dim_le_three⟩
    have hsub : (∑ l : Fin d, ⟪S.latticeBasis j (emb l), S.dualLatticeBasis i (emb l)⟫_ℝ) =
        ∑ k : Fin 3, ⟪S.latticeBasis j k, S.dualLatticeBasis i k⟫_ℝ := by
      rw [← Finset.sum_map Finset.univ emb
        (f := fun k ↦ ⟪S.latticeBasis j k, S.dualLatticeBasis i k⟫_ℝ)]
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not ↦ ?_
      have hk_ge : d ≤ k.1 := by
        by_contra hlt
        exact hk_not (Finset.mem_map.mpr
          ⟨⟨k.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [S.basis_perp_zero j k hk_ge, inner_zero_left]
    rw [← hsub]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hlt : (emb l).1 < d := l.2
    have hlat : S.latticeBasis j (emb l) = S.basisMatrix j l := by
      dsimp [PeriodicResonatorLattice.basisMatrix, emb, Fin.castLE]
    have hdual : S.dualLatticeBasis i (emb l) = (2 * Real.pi) * (S.basisMatrix⁻¹ l i) := by
      dsimp [PeriodicResonatorLattice.dualLatticeBasis]; split_ifs
      exact congrArg (fun a ↦ 2 * Real.pi * S.basisMatrix⁻¹ a i) (Fin.ext rfl)
    rw [RCLike.inner_apply, conj_trivial, hlat, hdual]; ring
  rw [hsplit, ← Finset.mul_sum, hmul]; split_ifs <;> ring

/-- Brillouin-zone quasi-momentum
$\alpha(\theta) = \sum_{i=1}^d t(\theta_i)\,b_i^* \in \mathbb{R}^3$ associated to
$\theta \in (\mathbb{R} / \mathbb{Z})^d$ via `AddCircle.equivIoc 1 (-1 / 2)`. -/
def PeriodicResonatorLattice.brillouinPoint {d N : ℕ} (S : PeriodicResonatorLattice d N)
    (θ : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin 3) :=
  ∑ i : Fin d, (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (θ i)).1 • S.dualLatticeBasis i

@[simp, grind =] theorem PeriodicResonatorLattice.brillouinPoint_zero {d N : ℕ}
    (S : PeriodicResonatorLattice d N) : S.brillouinPoint 0 = 0 := by
  dsimp [PeriodicResonatorLattice.brillouinPoint]
  have h0 : (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (0 : AddCircle (1 : ℝ))).1 = 0 :=
    AddCircle.equivIoc_coe_of_mem (p := (1 : ℝ)) (a := (-1 / 2 : ℝ)) (by constructor <;> norm_num)
  simp [h0]

/-- $\alpha(\theta) = 0$ in $\mathbb{R}^3$ if and only if $\theta = 0$ in
`UnitAddTorus (Fin d)`. -/
theorem PeriodicResonatorLattice.brillouinPoint_eq_zero_iff {d N : ℕ}
    (S : PeriodicResonatorLattice d N) (θ : UnitAddTorus (Fin d)) :
    S.brillouinPoint θ = 0 ↔ θ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h, S.brillouinPoint_zero]⟩
  ext j; have hin := congrArg (fun z ↦ ⟪S.latticeBasis j, z⟫_ℝ) h0
  simp only [PeriodicResonatorLattice.brillouinPoint, inner_zero_right, inner_sum,
    real_inner_smul_right, S.inner_latticeBasis_dualLatticeBasis, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hin
  have ht0 := (mul_eq_zero.mp hin).resolve_right (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hzero_eq : (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (0 : AddCircle (1 : ℝ))).1 = 0 :=
    AddCircle.equivIoc_coe_of_mem (p := (1 : ℝ)) (a := (-1 / 2 : ℝ)) (by constructor <;> norm_num)
  apply (AddCircle.equivIoc (1 : ℝ) (-1 / 2)).injective; ext; exact ht0.trans hzero_eq.symm

/-- Reciprocal Brillouin-zone volume $|Y^*| = (2\pi)^d / |Y|$. -/
def PeriodicResonatorLattice.brillouinVolume {d N : ℕ} (S : PeriodicResonatorLattice d N) : ℝ :=
  (2 * Real.pi) ^ d / S.unitCellVolume

/-- Strict positivity $|Y^*| > 0$ of `PeriodicResonatorLattice.brillouinVolume`. -/
theorem PeriodicResonatorLattice.brillouinVolume_pos {d N : ℕ}
    (S : PeriodicResonatorLattice d N) : 0 < S.brillouinVolume :=
  div_pos (pow_pos (by positivity) d) S.unitCellVolume_pos

end BrillouinGeometry

/-! ### 3. Yukawa Quasi-Periodic Green Kernel and Outgoing Helmholtz Radiation -/

section YukawaAndHelmholtz

/-- $m$-th lattice summand $G(x - \Lambda(m))\,e^{-\eta \|x - \Lambda(m)\|}\,
e^{-\mathrm{i} \langle \alpha, \Lambda(m) \rangle}$ of the Yukawa-regularized quasi-periodic
Green kernel. -/
def quasiPeriodicYukawaTerm {d N : ℕ} (S : PeriodicResonatorLattice d N)
    (α : EuclideanSpace ℝ (Fin 3)) (η : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (m : Fin d → ℤ) : ℂ :=
  ((laplaceGreen3D (x - S.latticePoint m) * Real.exp (-η * ‖x - S.latticePoint m‖) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (⟪α, S.latticePoint m⟫_ℝ : ℂ))

/-- Yukawa-regularized quasi-periodic Green kernel $G^{\alpha, \eta}(x)$. -/
def quasiPeriodicYukawaGreen3D {d N : ℕ} (S : PeriodicResonatorLattice d N)
    (α : EuclideanSpace ℝ (Fin 3)) (η : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∑' m : Fin d → ℤ, quasiPeriodicYukawaTerm S α η x m

private lemma summable_int_geometric {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable fun k : ℤ ↦ r ^ k.natAbs :=
  Summable.of_nat_of_neg (by simpa using summable_geometric_of_lt_one hr₀ hr₁)
    (by simpa using summable_geometric_of_lt_one hr₀ hr₁)

private lemma summable_pi_fin_geometric (n : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable fun m : Fin n → ℤ ↦ ∏ j : Fin n, r ^ (m j).natAbs := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
    refine e.summable_iff.mp ?_
    convert (summable_int_geometric hr₀ hr₁).mul_of_nonneg ih
      (fun _ ↦ pow_nonneg hr₀ _) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hr₀ _) using 1
    ext ⟨k, m⟩
    simp [e, Fin.prod_univ_succ]

/-- Absolute lattice summability of `LayerPotential.quasiPeriodicYukawaTerm` for all
$\eta > 0$. -/
theorem summable_quasiPeriodicYukawaTerm {d N : ℕ} (S : PeriodicResonatorLattice d N)
    (α : EuclideanSpace ℝ (Fin 3)) {η : ℝ} (hη : 0 < η) (x : EuclideanSpace ℝ (Fin 3)) :
    Summable (quasiPeriodicYukawaTerm S α η x) := by
  obtain ⟨c₀, hc₀_pos, hc₀_bd⟩ := exists_lattice_norm_lower_bound S
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr S.dim_pos
  let γ : ℝ := η * (c₀ / d)
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  let r : ℝ := Real.exp (-γ)
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ_pos)
  let F : Finset (Fin d → ℤ) := S.latticeBall (‖x‖ + 1)
  have hmaj_sum : Summable fun m : Fin d → ℤ ↦
      Real.exp (η * ‖x‖) * ∏ j : Fin d, r ^ (m j).natAbs :=
    (summable_pi_fin_geometric d hr₀ hr₁).mul_left _
  refine Summable.of_norm ?_
  let gF : (Fin d → ℤ) → ℝ := fun k ↦ if k ∈ F then ‖quasiPeriodicYukawaTerm S α η x k‖ else 0
  have hgF_sum : Summable gF := summable_of_ne_finset_zero (s := F) fun m hm ↦ by simp [gF, hm]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ (hmaj_sum.add hgF_sum)
  intro m
  by_cases hmF : m ∈ F
  · have h1 : 0 ≤ Real.exp (η * ‖x‖) * ∏ j : Fin d, r ^ (m j).natAbs :=
      mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hr₀ _)
    have hgF_m : gF m = ‖quasiPeriodicYukawaTerm S α η x m‖ := by
      dsimp [gF]; exact ite_eq_left_of_eq_true _ _ (eq_true hmF)
    linarith
  · have hnorm_gt : ‖x‖ + 1 < ‖S.latticePoint m‖ := by
      rwa [PeriodicResonatorLattice.mem_latticeBall_iff, not_le] at hmF
    have htri := norm_sub_rev (S.latticePoint m) x ▸ norm_sub_norm_le (S.latticePoint m) x
    have hsum_abs : (c₀ / d) * ∑ j : Fin d, ((m j).natAbs : ℝ) ≤ ‖S.latticePoint m‖ := by
      have hsum : ∑ j : Fin d, c₀ * |(m j : ℝ)| ≤ (d : ℝ) * ‖S.latticePoint m‖ :=
        (Finset.sum_le_sum fun j _ ↦ hc₀_bd (fun i ↦ (m i : ℝ)) j).trans_eq
          (by simp [PeriodicResonatorLattice.latticePoint_def])
      rw [← Finset.mul_sum, show (∑ j : Fin d, |(m j : ℝ)|) = ∑ j : Fin d, ((m j).natAbs : ℝ) from
        Finset.sum_congr rfl fun j _ ↦ by simp [Nat.cast_natAbs]] at hsum
      rwa [div_mul_eq_mul_div, div_le_iff₀ hd_pos, mul_comm (‖S.latticePoint m‖) (d : ℝ)]
    have hphase : ‖Complex.exp (-Complex.I * (⟪α, S.latticePoint m⟫_ℝ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (⟪α, S.latticePoint m⟫_ℝ : ℂ) =
        (-(⟪α, S.latticePoint m⟫_ℝ) : ℝ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hgreen_le : |laplaceGreen3D (x - S.latticePoint m)| ≤ 1 := by
      rw [laplaceGreen3D_eq, abs_neg, abs_inv, abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three, htri, hnorm_gt])
    have hterm_le : ‖quasiPeriodicYukawaTerm S α η x m‖ ≤
        Real.exp (η * ‖x‖) * ∏ j : Fin d, r ^ (m j).natAbs := by
      dsimp [quasiPeriodicYukawaTerm]
      rw [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      calc |laplaceGreen3D (x - S.latticePoint m)| * Real.exp (-η * ‖x - S.latticePoint m‖)
          ≤ 1 * Real.exp (-η * (‖S.latticePoint m‖ - ‖x‖)) :=
            mul_le_mul hgreen_le (Real.exp_le_exp.mpr (by nlinarith))
              (Real.exp_pos _).le zero_le_one
        _ = Real.exp (η * ‖x‖) * Real.exp (-η * ‖S.latticePoint m‖) := by
            rw [one_mul, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (η * ‖x‖) * Real.exp (-γ * ∑ j : Fin d, ((m j).natAbs : ℝ)) := by
            gcongr 1; rw [Real.exp_le_exp]
            linarith [mul_le_mul_of_nonneg_left hsum_abs hη.le]
        _ = Real.exp (η * ‖x‖) * ∏ j : Fin d, r ^ (m j).natAbs := by
            congr 1; rw [Finset.mul_sum, Real.exp_sum]
            exact Finset.prod_congr rfl fun _ _ ↦ by
              dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hg0 : gF m = 0 := by dsimp [gF]; exact ite_eq_right_of_eq_false _ _ (eq_false hmF)
    linarith

/-- Outgoing three-dimensional Helmholtz fundamental solution
$G_k(x) = -(4\pi \|x\|)^{-1} e^{\mathrm{i} k \|x\|}$ ($0$ at $x = 0$). -/
def helmholtzGreen3D (k : ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  -((4 * Real.pi * ‖x‖ : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * k * (‖x‖ : ℂ))

/-- Outgoing Helmholtz boundary single-layer potential
$\mathcal{S}_\Omega^k[\varphi](x) = \int_{\partial\Omega} G_k(x - y)\,\varphi(y)\,d\sigma(y)$. -/
def helmholtzSingleLayerPotential3D (k : ℂ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ y, helmholtzGreen3D k (x - y) * φ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω

/-- Outward radial derivative
$\partial_r u(x) = \frac{d}{dt}\big|_{t=\|x\|} u(t\,\|x\|^{-1} x)$. -/
def radialDeriv3D (u : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  deriv (fun t : ℝ ↦ u (t • (‖x‖⁻¹ • x))) ‖x‖

/-- Classical three-dimensional Sommerfeld outgoing radiation condition
$\lim_{\|x\| \to \infty} \|x\|\,\|\partial_r u(x) - \mathrm{i} k\,u(x)\| = 0$. -/
def SatisfiesSommerfeldRadiation (k : ℂ) (u : EuclideanSpace ℝ (Fin 3) → ℂ) : Prop :=
  Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦
    ‖x‖ * ‖radialDeriv3D u x - Complex.I * k * u x‖)
    (cobounded (EuclideanSpace ℝ (Fin 3))) (nhds 0)

private lemma radial_sommerfeld_defect_helmholtzGreen3D (k : ℂ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ‖x‖ * ‖radialDeriv3D (helmholtzGreen3D k) x - Complex.I * k * helmholtzGreen3D k x‖ =
      Real.exp (-k.im * ‖x‖) / (4 * Real.pi * ‖x‖) := by
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let uhat : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x
  have huhat : ‖uhat‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
  have heq_nhds : (fun t : ℝ ↦ helmholtzGreen3D k (t • uhat)) =ᶠ[nhds ‖x‖]
      fun t : ℝ ↦
        -((4 * Real.pi : ℝ) : ℂ)⁻¹ * ((t : ℂ)⁻¹ * Complex.exp (Complex.I * k * t)) := by
    filter_upwards [lt_mem_nhds hr_pos] with t ht
    have hnorm : ‖t • uhat‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht.le, huhat, mul_one]
    dsimp [helmholtzGreen3D]
    rw [hnorm]; push_cast; ring
  have hd_inv : HasDerivAt (fun t : ℝ ↦ (t : ℂ)⁻¹) (-((‖x‖ : ℂ) ^ 2)⁻¹) ‖x‖ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 ‖x‖ := Complex.ofRealCLM.hasDerivAt
    convert h1.inv (Complex.ofReal_ne_zero.mpr hr_pos.ne') using 1; ring
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * k * t))
      (Complex.exp (Complex.I * k * ‖x‖) * (Complex.I * k)) ‖x‖ :=
    ((by simpa using (Complex.ofRealCLM.hasDerivAt (x := ‖x‖)).const_mul (Complex.I * k)) :
      HasDerivAt (fun t : ℝ ↦ Complex.I * k * (t : ℂ)) (Complex.I * k) ‖x‖).cexp
  have hderiv : radialDeriv3D (helmholtzGreen3D k) x =
      -((4 * Real.pi : ℝ) : ℂ)⁻¹ *
        (-((‖x‖ : ℂ) ^ 2)⁻¹ * Complex.exp (Complex.I * k * ‖x‖) +
          (‖x‖ : ℂ)⁻¹ * (Complex.exp (Complex.I * k * ‖x‖) * (Complex.I * k))) :=
    (heq_nhds.hasDerivAt_iff.mpr ((hd_inv.mul hd_exp).const_mul (-((4 * Real.pi : ℝ) : ℂ)⁻¹))).deriv
  have hdiff : radialDeriv3D (helmholtzGreen3D k) x - Complex.I * k * helmholtzGreen3D k x =
      Complex.exp (Complex.I * k * ‖x‖) / ((4 * Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hderiv]; dsimp [helmholtzGreen3D]
    have hpi : (4 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (4 * Real.pi : ℝ) ≠ 0)
    have hrc : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    push_cast; field_simp [hpi, hrc]; ring
  have hexp_norm : ‖Complex.exp (Complex.I * k * ‖x‖)‖ = Real.exp (-k.im * ‖x‖) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]
  rw [hdiff, norm_div, hexp_norm, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 4 * Real.pi * ‖x‖ ^ 2)]
  field_simp [hr_pos.ne', Real.pi_ne_zero]

/-- For every wavenumber $k \in \mathbb{C}$ with $\mathrm{Im}(k) \ge 0$ (in particular all real
$k \in \mathbb{R}$), `helmholtzGreen3D k` satisfies `SatisfiesSommerfeldRadiation k`. -/
theorem satisfiesSommerfeldRadiation_helmholtzGreen3D (k : ℂ) (hk : 0 ≤ k.im) :
    SatisfiesSommerfeldRadiation k (helmholtzGreen3D k) := by
  have hnorm_top : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖)
      (cobounded (EuclideanSpace ℝ (Fin 3))) atTop := tendsto_norm_cobounded_atTop
  have hinv_zero : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ (4 * Real.pi * ‖x‖)⁻¹)
      (cobounded (EuclideanSpace ℝ (Fin 3))) (nhds 0) := by
    have h := (tendsto_inv_atTop_zero.comp hnorm_top).mul_const (4 * Real.pi)⁻¹
    simpa [mul_inv, zero_mul] using h
  refine squeeze_zero' ?_ ?_ hinv_zero
  · exact Eventually.of_forall fun x ↦ by positivity
  · filter_upwards [hnorm_top.eventually_gt_atTop 0] with x hx_pos
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    rw [radial_sommerfeld_defect_helmholtzGreen3D k hx_ne, div_eq_mul_inv]
    have hexp_le : Real.exp (-k.im * ‖x‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hexp_le (by positivity)).trans_eq (one_mul _)

/-- **Sharpness of Sommerfeld radiation**: when $\mathrm{Im}(k) < 0$, the radial Sommerfeld
defect of `helmholtzGreen3D k` along the coordinate ray $r \mapsto r\,e_0$ diverges to $+\infty$
as $r \to +\infty$. -/
theorem tendsto_sommerfeldDefect_helmholtzGreen3D_atTop_of_im_neg {k : ℂ} (hk : k.im < 0) :
    Tendsto (fun r : ℝ ↦
      let x := r • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))
      ‖x‖ * ‖radialDeriv3D (helmholtzGreen3D k) x - Complex.I * k * helmholtzGreen3D k x‖)
      atTop atTop := by
  let μ : ℝ := -k.im
  have hμ : 0 < μ := neg_pos.mpr hk
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hdom : Tendsto (fun r : ℝ ↦ (μ ^ 2 / (8 * Real.pi)) * r) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id
  refine tendsto_atTop_mono' atTop ?_ hdom
  filter_upwards [ eventually_gt_atTop (0 : ℝ) ] with r hr
  dsimp only
  have hxr_norm : ‖r • e₀‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, he₀, mul_one]
  have hxr_ne : r • e₀ ≠ 0 := by
    intro h0; have := congrArg norm h0; rw [hxr_norm, norm_zero] at this; linarith
  rw [radial_sommerfeld_defect_helmholtzGreen3D k hxr_ne, hxr_norm]
  have hexp_quad : (μ * r) ^ 2 / 2 ≤ Real.exp (μ * r) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ μ * r) 3
    have h12 : 1 + μ * r + (μ * r) ^ 2 / 2 ≤ Real.exp (μ * r) := by
      have hexp_eq : ∑ i ∈ Finset.range 3, (μ * r) ^ i / ↑(Nat.factorial i) =
          1 + μ * r + (μ * r) ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      linarith [hexp_eq ▸ hsum]
    have hpos12 : 0 ≤ 1 + μ * r := by positivity
    linarith
  have hdiv := div_le_div_of_nonneg_right hexp_quad (by positivity : 0 ≤ 4 * Real.pi * r)
  refine (le_of_eq ?_).trans hdiv
  dsimp [μ]; field_simp [hr.ne', Real.pi_ne_zero]; ring

/-- Classical three-dimensional coordinate Laplacian
$\Delta u(x) = \sum_{j=0}^2 \partial_{x_j}^2 u(x)$ of $u \colon \mathbb{R}^3 \to \mathbb{C}$. -/
def euclideanLaplacian3D (u : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∑ j : Fin 3, deriv (fun t : ℝ ↦
    deriv (fun τ : ℝ ↦ u (x + τ • EuclideanSpace.single j 1)) t) 0

/-- Genuine three-dimensional high-contrast Helmholtz transmission resonance at complex
frequency $\omega \in \mathbb{C}$ for a resonator family $(\Omega_a)_{a \in \iota}$ with
contrasts $\delta_a$, exterior wave speed $v_0$, and interior wave speeds $v_a$.
The flux jump $\delta_a\,\partial_\nu u|_+ = \partial_\nu u|_-$ is enforced along the canonical
orthogonal $C^1$ outward unit normal field `TauCeti.PDE.c1OutwardNormal` on each
$\partial\Omega_a$. -/
def IsSubwavelengthResonance {ι : Type*}
    (Ω : ι → Set (EuclideanSpace ℝ (Fin 3))) (δ : ι → ℝ) (v₀ : ℝ) (v : ι → ℝ) (freq : ℂ) :
    Prop :=
  let U := ⋃ a, Ω a
  ∃ u : EuclideanSpace ℝ (Fin 3) → ℂ,
    (∃ x, u x ≠ 0) ∧
    Continuous u ∧
    (∀ a, ContDiffOn ℝ 2 u (Ω a) ∧
      ∀ x ∈ Ω a, euclideanLaplacian3D u x + (freq / (v a : ℂ)) ^ 2 * u x = 0) ∧
    ContDiffOn ℝ 2 u (closure U)ᶜ ∧
    (∀ x ∈ (closure U)ᶜ, euclideanLaplacian3D u x + (freq / (v₀ : ℂ)) ^ 2 * u x = 0) ∧
    (∃ φ : Lp ℂ 2 (TauCeti.PDE.euclideanSurfaceMeasure U),
      ∀ x ∈ (closure U)ᶜ, u x = helmholtzSingleLayerPotential3D (freq / (v₀ : ℂ)) U φ x) ∧
    (∀ a : ι,
      let ν := TauCeti.PDE.c1OutwardNormal (by omega : 0 < 3) (Ω a)
      ∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω a),
        ∃ dplus dminus : ℂ,
          Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (u (x + t • ν x) - u x))
            (nhdsWithin 0 (Ioi 0)) (nhds dplus) ∧
          Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (u (x + t • ν x) - u x))
            (nhdsWithin 0 (Iio 0)) (nhds dminus) ∧
          (δ a : ℂ) * dplus = dminus)

end YukawaAndHelmholtz

/-! ### 4. Generalized Capacitance Matrix, Bloch Symbol, and Minnaert Asymptotics -/

section GeneralizedAndPeriodicAsymptotics

/-- Geometric resonator weight $w_a = c_a\,v_a^2 / |\Omega_a|$ of the $a$-th inclusion. -/
def resonatorWeight {ι : Type*} (Ω : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (c v : ι → ℝ) (a : ι) : ℝ :=
  c a * v a ^ 2 / (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Ω a)

/-- Definitional unfolding of `LayerPotential.resonatorWeight`. -/
theorem resonatorWeight_def {ι : Type*} (Ω : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (c v : ι → ℝ) (a : ι) :
    resonatorWeight Ω c v a =
      c a * v a ^ 2 / (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Ω a) := by
  rfl

private lemma resonatorWeight_pos {ι : Type*} {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    {c v : ι → ℝ} (hc : ∀ a, 0 < c a) (hv : ∀ a, 0 < v a) (a : ι) :
    0 < resonatorWeight Ω c v a := by
  have hinc := (isDisjointResonatorFamily_iff.mp hfam).1 a
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))) (Ω a) :=
    hinc.isOpen.measure_pos volume hinc.nonempty
  have hvol_lt : (volume : Measure (EuclideanSpace ℝ (Fin 3))) (Ω a) < ⊤ :=
    hinc.isBounded.measure_lt_top
  have hreal_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Ω a) :=
    ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  have hc_pos : 0 < c a := hc a
  have hv_pos : 0 < v a := hv a
  dsimp [resonatorWeight]
  positivity

/-- Generalized capacitance matrix $(\mathcal{C}^{\mathrm{gen}}(\delta))_{ab} =
\delta\,w_a\,(C_\Omega)_{ab}$. -/
@[megatheorem_corollary]
def generalizedCapacitanceMatrix {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    (c v : ι → ℝ) (δ : ℝ) : Matrix ι ι ℝ :=
  fun a b ↦ δ * resonatorWeight Ω c v a * capacitanceMatrix hfam a b

@[simp, megatheorem_corollary]
theorem generalizedCapacitanceMatrix_apply {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    (c v : ι → ℝ) (δ : ℝ) (a b : ι) :
    generalizedCapacitanceMatrix hfam c v δ a b =
      δ * resonatorWeight Ω c v a * capacitanceMatrix hfam a b := by
  rfl

/-- Symmetrized generalized capacitance matrix
$(\mathcal{S}^{\mathrm{gen}})_{ab} = \sqrt{w_a}\,(C_\Omega)_{ab}\,\sqrt{w_b}$ at unit contrast
scale. -/
@[megatheorem_corollary]
def symmGeneralizedCapacitance {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    (c v : ι → ℝ) : Matrix ι ι ℝ :=
  fun a b ↦ Real.sqrt (resonatorWeight Ω c v a) * capacitanceMatrix hfam a b *
    Real.sqrt (resonatorWeight Ω c v b)

/-- Strict positive definiteness of `LayerPotential.symmGeneralizedCapacitance` when $c_a > 0$
and $v_a > 0$. -/
@[megatheorem_corollary]
theorem symmGeneralizedCapacitance_posDef {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    {c v : ι → ℝ} (hc : ∀ a, 0 < c a) (hv : ∀ a, 0 < v a) :
    (symmGeneralizedCapacitance hfam c v).PosDef := by
  have : Fintype ι := Fintype.ofFinite ι
  have hsymm : (symmGeneralizedCapacitance hfam c v).IsSymm := by
    ext a b
    dsimp [symmGeneralizedCapacitance, transpose]
    rw [(capacitanceMatrix_isSymm hfam).apply b a]; ring
  have hherm : (symmGeneralizedCapacitance hfam c v).IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hherm, fun x hx ↦ ?_⟩
  let y : ι → ℝ := fun a ↦ Real.sqrt (resonatorWeight Ω c v a) * x a
  have hy_ne : y ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
    refine Function.ne_iff.mpr ⟨a, mul_ne_zero ?_ ha⟩
    exact (Real.sqrt_pos.mpr (resonatorWeight_pos hfam hc hv a)).ne'
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (capacitanceMatrix_posDef hfam)).2 hy_ne
  have heq : star x ⬝ᵥ (symmGeneralizedCapacitance hfam c v *ᵥ x) =
      star y ⬝ᵥ (capacitanceMatrix hfam *ᵥ y) := by
    simp only [dotProduct, mulVec, star_trivial, symmGeneralizedCapacitance, y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rwa [heq]

/-- Generalized capacitance eigenvalues $\lambda_a(\delta) = \delta\,\mu_a$ indexed by
$a \in \iota$, where $\mu_a$ are the real eigenvalues of `symmGeneralizedCapacitance hfam c v`. -/
@[megatheorem_corollary]
def generalizedCapacitanceEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    {c v : ι → ℝ} (hc : ∀ a, 0 < c a) (hv : ∀ a, 0 < v a) (δ : ℝ) (a : ι) : ℝ :=
  δ * (symmGeneralizedCapacitance_posDef hfam hc hv).1.eigenvalues a

/-- Strict positivity $\lambda_a(\delta) > 0$ for $\delta > 0$. -/
@[megatheorem_corollary]
theorem generalizedCapacitanceEigenvalue_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    {c v : ι → ℝ} (hc : ∀ a, 0 < c a) (hv : ∀ a, 0 < v a) {δ : ℝ} (hδ : 0 < δ) (a : ι) :
    0 < generalizedCapacitanceEigenvalue hfam hc hv δ a :=
  mul_pos hδ ((symmGeneralizedCapacitance_posDef hfam hc hv).eigenvalues_pos a)

/-- Exact linear scaling $\lambda_a(\delta) = \delta\,\lambda_a(1)$. -/
@[megatheorem_corollary]
theorem generalizedCapacitanceEigenvalue_scale {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    {c v : ι → ℝ} (hc : ∀ a, 0 < c a) (hv : ∀ a, 0 < v a) (δ : ℝ) (a : ι) :
    generalizedCapacitanceEigenvalue hfam hc hv δ a =
      δ * generalizedCapacitanceEigenvalue hfam hc hv 1 a := by
  simp [generalizedCapacitanceEigenvalue]

/-- Every `generalizedCapacitanceEigenvalue` is an authentic eigenvalue of
`generalizedCapacitanceMatrix` with a nonzero real eigenvector. -/
@[megatheorem_corollary]
theorem exists_eigenvector_generalizedCapacitanceMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ} {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    {c v : ι → ℝ} (hc : ∀ a, 0 < c a) (hv : ∀ a, 0 < v a) (δ : ℝ) (a : ι) :
    ∃ u : ι → ℝ, u ≠ 0 ∧ generalizedCapacitanceMatrix hfam c v δ *ᵥ u =
      generalizedCapacitanceEigenvalue hfam hc hv δ a • u := by
  let hpos := symmGeneralizedCapacitance_posDef hfam hc hv
  let q : EuclideanSpace ℝ ι := hpos.1.eigenvectorBasis a
  have hq_norm : ‖q‖ = 1 := hpos.1.eigenvectorBasis.orthonormal.1 a
  have hq_ne : (q : ι → ℝ) ≠ 0 := by
    intro h0
    have hq0 : q = 0 := by ext b; exact congrArg (fun f : ι → ℝ ↦ f b) h0
    simp [hq0] at hq_norm
  let u : ι → ℝ := fun b ↦ Real.sqrt (resonatorWeight Ω c v b) * q b
  have hu_ne : u ≠ 0 := by
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hq_ne
    refine Function.ne_iff.mpr ⟨b, mul_ne_zero ?_ hb⟩
    exact (Real.sqrt_pos.mpr (resonatorWeight_pos hfam hc hv b)).ne'
  refine ⟨u, hu_ne, ?_⟩
  have heig := hpos.1.mulVec_eigenvectorBasis a
  ext b
  have hb := congrArg (fun f : ι → ℝ ↦ f b) heig
  simp only [mulVec, dotProduct, symmGeneralizedCapacitance, Pi.smul_apply, smul_eq_mul] at hb
  simp only [mulVec, dotProduct, generalizedCapacitanceMatrix, generalizedCapacitanceEigenvalue,
    Pi.smul_apply, smul_eq_mul, u]
  have hw_pos : 0 ≤ resonatorWeight Ω c v b := (resonatorWeight_pos hfam hc hv b).le
  have hsqrt_sq : Real.sqrt (resonatorWeight Ω c v b) * Real.sqrt (resonatorWeight Ω c v b) =
      resonatorWeight Ω c v b := Real.mul_self_sqrt hw_pos
  calc ∑ j, δ * resonatorWeight Ω c v b * capacitanceMatrix hfam b j *
        (Real.sqrt (resonatorWeight Ω c v j) * q j)
      = δ * Real.sqrt (resonatorWeight Ω c v b) *
          ∑ j, Real.sqrt (resonatorWeight Ω c v b) * capacitanceMatrix hfam b j *
            Real.sqrt (resonatorWeight Ω c v j) * q j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            conv_lhs => rw [← hsqrt_sq]
            ring
    _ = δ * hpos.1.eigenvalues a * (Real.sqrt (resonatorWeight Ω c v b) * q b) := by
          rw [hb]; ring

/-- Totalized $((m, i), (n, j))$ entry of the finite-array capacitance matrix on
`S.latticeBall r` (cast to $\mathbb{C}$ and extended by $0$ when $m \notin B_S(r)$ or
$n \notin B_S(r)$). -/
@[megatheorem_corollary]
def PeriodicResonatorLattice.truncatedCapacitanceEntry {d N : ℕ}
    (S : PeriodicResonatorLattice d N) (r : ℝ) (m n : Fin d → ℤ) (i j : Fin N) : ℂ :=
  by
    classical
    exact if hm : m ∈ S.latticeBall r then
      if hn : n ∈ S.latticeBall r then
        (capacitanceMatrix (S.isDisjointResonatorFamily_finiteArray (S.latticeBall r))
          (⟨m, hm⟩, i) (⟨n, hn⟩, j) : ℂ)
      else 0
    else 0

/-- Evaluation of `truncatedCapacitanceEntry` on lattice points inside `S.latticeBall r`. -/
@[megatheorem_corollary]
theorem PeriodicResonatorLattice.truncatedCapacitanceEntry_of_mem {d N : ℕ}
    (S : PeriodicResonatorLattice d N) {r : ℝ} {m n : Fin d → ℤ}
    (hm : m ∈ S.latticeBall r) (hn : n ∈ S.latticeBall r) (i j : Fin N) :
    S.truncatedCapacitanceEntry r m n i j =
      (capacitanceMatrix (S.isDisjointResonatorFamily_finiteArray (S.latticeBall r))
        (⟨m, hm⟩, i) (⟨n, hn⟩, j) : ℂ) := by
  classical
  dsimp [PeriodicResonatorLattice.truncatedCapacitanceEntry]
  rw [dite_eq_left hm, dite_eq_left hn]

/-- Pure under standard Lean axioms predicate stating that `Cmat` is an electrostatic capacitance
  matrix
whose $b$-th column arises from an equilibrium boundary density $\psi_b \in L^2(\partial\Omega)$
solving $\mathcal{S}_\Omega \psi_b = \chi_{\partial\Omega_b}$. -/
def IsEquilibriumCapacitanceMatrix {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    (Cmat : Matrix ι ι ℝ) : Prop :=
  ∀ b : ι, ∃ (_ : Nonempty ι)
      (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, Ω c))),
    singleLayerOp hfam.isBoundedCkHolderDomain_iUnion.isBoundedLipschitzDomain ψ =
      componentIndicatorLp hfam b ∧
    ∀ a : ι, Cmat a b = -⟪ψ, componentIndicatorLp hfam a⟫_ℝ

/-- Under standard Lean axioms equilibrium capacitance matrix `equilibriumCapacitanceMatrix hfam`:
  defined
without invoking any megatheorem by picking a solution family to
$\mathcal{S}_\Omega \psi_b = \chi_{\partial\Omega_b}$ when one exists (and $0$ otherwise);
proved equal to `capacitanceMatrix hfam` in
`equilibriumCapacitanceMatrix_eq_capacitanceMatrix`. -/
def equilibriumCapacitanceMatrix {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) :
    Matrix ι ι ℝ := by
  classical
  exact if h : ∃ Cmat, IsEquilibriumCapacitanceMatrix hfam Cmat then h.choose else 0

@[megatheorem_corollary]
theorem equilibriumCapacitanceMatrix_eq_capacitanceMatrix {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) :
    equilibriumCapacitanceMatrix hfam = capacitanceMatrix hfam := by
  classical
  have hex : ∃ Cmat, IsEquilibriumCapacitanceMatrix hfam Cmat := ⟨capacitanceMatrix hfam, fun b ↦ by
    have : Nonempty ι := ⟨b⟩
    have hb := (isDisjointResonatorFamily_iff.mp hfam).1 b
    have hdom := hfam.isBoundedCkHolderDomain_iUnion
    let ψ := singleLayerInv hb.holder_pos hb.holder_le_one hdom
      (memRealBoundaryH1_componentIndicatorLp hfam b)
    exact ⟨⟨b⟩, ψ, singleLayerOp_singleLayerInv hb.holder_pos hb.holder_le_one hdom _, fun a ↦ by
      rw [capacitanceMatrix_apply_eq_neg_integral hfam a b, inner_componentIndicatorLp_right]⟩⟩
  have heq : equilibriumCapacitanceMatrix hfam = hex.choose := by
    dsimp [equilibriumCapacitanceMatrix]; split_ifs; rfl
  rw [heq]; ext a b
  obtain ⟨hnb, ψ₁, hS₁, hC₁⟩ := hex.choose_spec b
  have : Nonempty ι := hnb
  have hb := (isDisjointResonatorFamily_iff.mp hfam).1 b
  have hdom := hfam.isBoundedCkHolderDomain_iUnion
  let ψ₂ := singleLayerInv hb.holder_pos hb.holder_le_one hdom
    (memRealBoundaryH1_componentIndicatorLp hfam b)
  have hS₂ := singleLayerOp_singleLayerInv hb.holder_pos hb.holder_le_one hdom
    (memRealBoundaryH1_componentIndicatorLp hfam b)
  have hψ : ψ₁ = ψ₂ := (singleLayerOp_bijective_and_neg_definite hb.holder_pos hb.holder_le_one
    hdom).1 (hS₁.trans hS₂.symm)
  rw [hC₁ a, hψ, capacitanceMatrix_apply_eq_neg_integral hfam a b, inner_componentIndicatorLp_right]

/-- Under standard Lean axioms truncated finite-array capacitance entry on `S.latticeBall r`. -/
def PeriodicResonatorLattice.truncatedEquilibriumCapacitanceEntry {d N : ℕ}
    (S : PeriodicResonatorLattice d N) (r : ℝ) (m n : Fin d → ℤ) (i j : Fin N) : ℂ := by
  classical
  exact if hm : m ∈ S.latticeBall r then
    if hn : n ∈ S.latticeBall r then
      (equilibriumCapacitanceMatrix (S.isDisjointResonatorFamily_finiteArray (S.latticeBall r))
        (⟨m, hm⟩, i) (⟨n, hn⟩, j) : ℂ)
    else 0
  else 0

/-- Evaluation of `truncatedEquilibriumCapacitanceEntry` on lattice points inside
`S.latticeBall r`. -/
theorem PeriodicResonatorLattice.truncatedEquilibriumCapacitanceEntry_of_mem {d N : ℕ}
    (S : PeriodicResonatorLattice d N) {r : ℝ} {m n : Fin d → ℤ}
    (hm : m ∈ S.latticeBall r) (hn : n ∈ S.latticeBall r) (i j : Fin N) :
    S.truncatedEquilibriumCapacitanceEntry r m n i j =
      (equilibriumCapacitanceMatrix (S.isDisjointResonatorFamily_finiteArray (S.latticeBall r))
        (⟨m, hm⟩, i) (⟨n, hn⟩, j) : ℂ) := by
  classical
  dsimp [PeriodicResonatorLattice.truncatedEquilibriumCapacitanceEntry]
  rw [dite_eq_left hm, dite_eq_left hn]

/-- Vanishing of `truncatedEquilibriumCapacitanceEntry` outside `S.latticeBall r`. -/
theorem PeriodicResonatorLattice.truncatedEquilibriumCapacitanceEntry_of_not_mem {d N : ℕ}
    (S : PeriodicResonatorLattice d N) {r : ℝ} {m n : Fin d → ℤ}
    (h : m ∉ S.latticeBall r ∨ n ∉ S.latticeBall r) (i j : Fin N) :
    S.truncatedEquilibriumCapacitanceEntry r m n i j = 0 := by
  classical
  dsimp [PeriodicResonatorLattice.truncatedEquilibriumCapacitanceEntry]
  rcases h with hm | hn
  · rw [dite_eq_right_iff.mpr fun h ↦ (hm h).elim]
  · split_ifs with hm <;> simp

@[megatheorem_corollary]
theorem PeriodicResonatorLattice.truncatedEquilibriumCapacitanceEntry_eq {d N : ℕ}
    (S : PeriodicResonatorLattice d N) (r : ℝ) (m n : Fin d → ℤ) (i j : Fin N) :
    S.truncatedEquilibriumCapacitanceEntry r m n i j = S.truncatedCapacitanceEntry r m n i j := by
  classical
  dsimp [PeriodicResonatorLattice.truncatedEquilibriumCapacitanceEntry,
    PeriodicResonatorLattice.truncatedCapacitanceEntry]
  split_ifs with hm hn <;> simp [equilibriumCapacitanceMatrix_eq_capacitanceMatrix]

/-- Symmetry of `equilibriumCapacitanceMatrix` under standard Lean axioms. -/
theorem equilibriumCapacitanceMatrix_isSymm {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) :
    (equilibriumCapacitanceMatrix hfam).IsSymm := by
  classical
  dsimp [equilibriumCapacitanceMatrix]
  split_ifs with h
  · ext a b
    obtain ⟨hnb, ψa, hSa, hCa⟩ := h.choose_spec a
    obtain ⟨_, ψb, hSb, hCb⟩ := h.choose_spec b
    have : Nonempty ι := hnb
    have hU := hfam.isBoundedCkHolderDomain_iUnion.isBoundedLipschitzDomain
    change h.choose b a = h.choose a b
    rw [hCa b, hCb a, ← hSa, ← hSb, inner_singleLayerOp_eq hU ψa ψb, real_inner_comm]
  · ext _ _; simp

/-- Complex positive semidefiniteness of `equilibriumCapacitanceMatrix` under standard Lean
axioms. -/
theorem equilibriumCapacitanceMatrix_posSemidef_map_ofReal {ι : Type*} [Finite ι] [Nonempty ι]
    {s : ℝ} {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) :
    ((equilibriumCapacitanceMatrix hfam).map Complex.ofReal).PosSemidef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  dsimp [equilibriumCapacitanceMatrix]
  split_ifs with hex
  · choose _ ψ hS hC using hex.choose_spec
    exact (posSemidef_and_subsum_le_of_singleLayerOp_eq hfam hex.choose ψ hS fun a q ↦ hC q a).1
  · convert Matrix.PosSemidef.zero; ext _ _; simp

/-- Under standard Lean axioms predicate stating that `Phi` is a continuous Brillouin-zone
capacitance symbol of `S` whose `(m - n)`-th Fourier coefficients are the `r → +∞` limits of
`S.truncatedEquilibriumCapacitanceEntry r m n`. -/
def IsQuasiPeriodicCapacitanceSymbol {d N : ℕ} (S : PeriodicResonatorLattice d N)
    (Phi : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)) : Prop :=
  ∀ (m n : Fin d → ℤ) (i j : Fin N),
    Tendsto (fun r : ℝ ↦ S.truncatedEquilibriumCapacitanceEntry r m n i j) atTop
      (nhds (UnitAddTorus.mFourierCoeff (fun theta ↦ Phi theta i j) (m - n)))

/-- Characterization of `IsQuasiPeriodicCapacitanceSymbol`. -/
theorem isQuasiPeriodicCapacitanceSymbol_iff {d N : ℕ} {S : PeriodicResonatorLattice d N}
    {Phi : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)} :
    IsQuasiPeriodicCapacitanceSymbol S Phi ↔
      ∀ (m n : Fin d → ℤ) (i j : Fin N),
        Tendsto (fun r : ℝ ↦ S.truncatedEquilibriumCapacitanceEntry r m n i j) atTop
          (nhds (UnitAddTorus.mFourierCoeff (fun theta ↦ Phi theta i j) (m - n))) := by
  exact Iff.rfl

private lemma volume_haarAddCircle_pi_eq {d : ℕ} :
    Measure.pi (fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) =
      (volume : Measure (UnitAddTorus (Fin d))) := by
  have h1 : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    symm
    simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  change Measure.pi (fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) =
    Measure.pi (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
  rw [h1]

private lemma mFourierCoeff_eq_integral_volume {d : ℕ}
    (f : UnitAddTorus (Fin d) → ℂ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f k =
      ∫ theta : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) theta * f theta := by
  simp only [UnitAddTorus.mFourierCoeff, smul_eq_mul]
  change (∫ t, UnitAddTorus.mFourier (-k) t * f t
      ∂Measure.pi (fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))) =
    ∫ theta : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) theta * f theta
  rw [volume_haarAddCircle_pi_eq]

private lemma eq_of_mFourierCoeff_eq_continuous {d : ℕ}
    {f g : C(UnitAddTorus (Fin d), ℂ)}
    (hfg : ∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff f k = UnitAddTorus.mFourierCoeff g k) :
    f = g :=
  eq_of_mFourierCoeff_eq_of_continuous hfg

private lemma mFourier_arg_neg {d : ℕ} (k : Fin d → ℤ) (theta : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier k (-theta) = UnitAddTorus.mFourier (-k) theta := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp [fourier_apply, neg_smul]

/-- Uniqueness of the continuous Brillouin-zone capacitance symbol. -/
theorem IsQuasiPeriodicCapacitanceSymbol.unique {d N : ℕ}
    {S : PeriodicResonatorLattice d N}
    {Phi1 Phi2 : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)}
    (h1 : IsQuasiPeriodicCapacitanceSymbol S Phi1)
    (h2 : IsQuasiPeriodicCapacitanceSymbol S Phi2) : Phi1 = Phi2 := by
  ext theta i j
  let f1 : C(UnitAddTorus (Fin d), ℂ) := ⟨fun t ↦ Phi1 t i j, Phi1.continuous.matrix_elem i j⟩
  let f2 : C(UnitAddTorus (Fin d), ℂ) := ⟨fun t ↦ Phi2 t i j, Phi2.continuous.matrix_elem i j⟩
  have heq : f1 = f2 := eq_of_mFourierCoeff_eq_continuous fun k ↦ by
    have hl1 := h1 k 0 i j; have hl2 := h2 k 0 i j
    rw [sub_zero] at hl1 hl2; exact tendsto_nhds_unique hl1 hl2
  exact congrArg (fun f : C(UnitAddTorus (Fin d), ℂ) ↦ f theta) heq

private lemma integral_comp_neg_torus {d : ℕ} (g : C(UnitAddTorus (Fin d), ℂ)) :
    (∫ t : UnitAddTorus (Fin d), g (-t)) = ∫ t : UnitAddTorus (Fin d), g t :=
  integral_comp_neg_unitAddTorus g

/-- Conjugation reflection symmetry $\Phi(-\theta) = \overline{\Phi(\theta)}$ of any continuous
Brillouin-zone capacitance symbol. -/
theorem IsQuasiPeriodicCapacitanceSymbol.neg_eq_map_star {d N : ℕ}
    {S : PeriodicResonatorLattice d N}
    {Phi : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)}
    (hPhi : IsQuasiPeriodicCapacitanceSymbol S Phi) (theta : UnitAddTorus (Fin d)) :
    Phi (-theta) = (Phi theta).map star := by
  ext i j
  let f1 : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun t ↦ Phi (-t) i j, (Phi.continuous.comp continuous_neg).matrix_elem i j⟩
  let f2 : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun t ↦ star (Phi t i j), (Phi.continuous.matrix_elem i j).star⟩
  have heq : f1 = f2 := eq_of_mFourierCoeff_eq_continuous fun k ↦ by
    have hlim := hPhi 0 k i j; rw [zero_sub] at hlim
    have hreal : ∀ r : ℝ, star (S.truncatedEquilibriumCapacitanceEntry r 0 k i j) =
        S.truncatedEquilibriumCapacitanceEntry r 0 k i j := fun r ↦ by
      classical
      dsimp [PeriodicResonatorLattice.truncatedEquilibriumCapacitanceEntry]
      split_ifs <;> simp
    have hcoeff_real : star (UnitAddTorus.mFourierCoeff (fun t ↦ Phi t i j) (-k)) =
        UnitAddTorus.mFourierCoeff (fun t ↦ Phi t i j) (-k) :=
      tendsto_nhds_unique (by simpa [hreal] using hlim.star) hlim
    have hf1 : UnitAddTorus.mFourierCoeff f1 k =
        UnitAddTorus.mFourierCoeff (fun t ↦ Phi t i j) (-k) := by
      rw [mFourierCoeff_eq_integral_volume, mFourierCoeff_eq_integral_volume, neg_neg]
      let g : C(UnitAddTorus (Fin d), ℂ) :=
        ⟨fun t ↦ UnitAddTorus.mFourier k t * Phi t i j,
          (UnitAddTorus.mFourier k).continuous.mul (Phi.continuous.matrix_elem i j)⟩
      exact (integral_congr_ae (Eventually.of_forall fun t ↦ by
        dsimp [f1, g]; rw [← mFourier_arg_neg])).trans (integral_comp_neg_torus g)
    have hf2 : UnitAddTorus.mFourierCoeff f2 k =
        star (UnitAddTorus.mFourierCoeff (fun t ↦ Phi t i j) (-k)) := by
      rw [mFourierCoeff_eq_integral_volume, mFourierCoeff_eq_integral_volume, neg_neg,
        RCLike.star_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp [f2]; rw [map_mul, ← UnitAddTorus.mFourier_neg]
    rw [hf1, hf2, hcoeff_real]
  simpa [f1, f2] using congrArg (fun f : C(UnitAddTorus (Fin d), ℂ) ↦ f theta) heq

/-- **Zero-quasi-momentum charge-neutrality kernel of the Bloch capacitance symbol**
(Ammari–Davies–Hiltunen 2023, *SIAM J. Math. Anal.* 55(6), 7616–7634, Lemma 2.2):
at $\theta = 0$, the constant unit-cell vector $\mathbf{1} \in \mathbb{C}^N$ lies in the kernel of
$\Phi(0)$. -/
theorem quasiPeriodicCapacitance_zero_mulVec_one {d N : ℕ}
    (S : PeriodicResonatorLattice d N)
    {Phi : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)}
    (hPhi : IsQuasiPeriodicCapacitanceSymbol S Phi) :
    (Phi 0) *ᵥ (fun _ ↦ (1 : ℂ)) = 0 := by
  classical
  refine zero_mulVec_one_of_periodic_resonator_family S.dim_pos S.dim_le_three S.num_pos
    S.basis_perp_zero S.linearIndependent S.isResonator S.closure_subset_unitCell
    S.isDisjointResonatorFamily_finiteArray
    (fun J ↦ equilibriumCapacitanceMatrix (S.isDisjointResonatorFamily_finiteArray J))
    (fun J ↦ ?_) S.latticeBall (fun r m ↦ S.mem_latticeBall_iff) Phi
    S.truncatedEquilibriumCapacitanceEntry (fun r {_ _} hm hn i j ↦ by
      dsimp [PeriodicResonatorLattice.truncatedEquilibriumCapacitanceEntry]
      rw [dite_eq_left hm, dite_eq_left hn]) hPhi
  by_cases hex : ∃ Cmat,
      IsEquilibriumCapacitanceMatrix (S.isDisjointResonatorFamily_finiteArray J) Cmat
  · right
    have heq : equilibriumCapacitanceMatrix (S.isDisjointResonatorFamily_finiteArray J) =
        hex.choose := by
      dsimp [equilibriumCapacitanceMatrix]
      exact dite_eq_left hex
    rw [heq]
    exact hex.choose_spec
  · left
    dsimp [equilibriumCapacitanceMatrix]
    exact dite_eq_right_iff.mpr fun h ↦ (hex h).elim

end GeneralizedAndPeriodicAsymptotics

attribute [megatheorem_corollary] symmGeneralizedCapacitance.congr_simp

end PaperLib.LayerPotential

end
