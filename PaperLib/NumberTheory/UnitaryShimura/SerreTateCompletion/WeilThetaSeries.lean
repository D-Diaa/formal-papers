module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive-Definite Lattice Shells, Schwartz–Bruhat Test Functions, and Formal Weil Theta Series

This module develops coercive positive-definite integral lattice norms on `Fin r → ℤ`, finite
energy shells inside coordinate boxes, finite-level Schwartz–Bruhat test functions
`φ : (Fin r → ZMod N) → R` over an arbitrary commutative ring `R`, formal Weil theta series in
`PowerSeries R`, orthogonal direct-sum Cauchy-product factorization, multivariate matrix-index
Hermitian theta series in `MvPowerSeries (Fin a × Fin b) R`, concrete quadratic representation
counts, and the indefinite split hyperbolic zero-fiber obstruction.

## Main declarations

* Coercive norms & finite shells: `IsCoerciveLatticeNorm`, `diagLatticeNorm`, `stdLatticeNorm`,
  `imagQuadLatticeNorm`, `latticeBoxFinset`, `finite_energyShell`, `energyShellFinset`,
  `energyShellFinset_zero`.
* Formal Weil theta series & invariances: `modReduction`, `levelProjection`, `weilThetaSeries`,
  `weilThetaLinearMap`, `constantCoeff_weilThetaSeries`, `two_nsmul_weilThetaSeries_eq_zero_of_odd`,
  `weilThetaSeries_eq_zero_of_odd_of_map_zero`, `weilThetaSeries_eq_zero_of_odd_of_isUnit_two`,
  `descendModAddEquiv`, `weilThetaSeries_isometry_invariance`, `weilThetaSeries_levelRefinement`.
* Orthogonal direct-sum factorization: `orthSum`, `tensorSchwartz`, `add_eq_iff_mem_antidiagonal`,
  `energyShellFinset_orthSum`, `weilThetaSeries_orthSum_eq_mul`.
* Multivariate Hermitian theta series: `IsCoerciveMultiExponent`, `multiEnergyShellFinset`,
  `hermitianMultiTheta`, `constantCoeff_hermitianMultiTheta`,
  `totalDegreeCollapse_hermitianMultiTheta`.
* Concrete witnesses & hyperbolic obstruction: `sumTwoSqNorm`,
  `card_energyShellFinset_sumTwoSqNorm_one`, `normOneThree`,
  `card_energyShellFinset_normOneThree_one`, `hyperbolicSplitForm`,
  `infinite_zero_fiber_hyperbolic`.

## References

* H. Hida, *p-Adic Automorphic Forms on Shimura Varieties*, Springer Monographs in Mathematics,
  2004, §§7.1–7.2 and §8.4.3.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, London Mathematical
  Society Monographs 36, 2013, §§5.3 and 6.4.
-/

@[expose] public section

namespace UnitaryShimura.SerreTateCompletion.WeilThetaSeries

/-! ### 1. Coercive Positive-Definite Lattice Norms and Finite Energy Shells -/

private lemma nat_le_sq_self (n : ℕ) : n ≤ n ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · calc
      n = 1 * n := (one_mul n).symm
      _ ≤ n * n := Nat.mul_le_mul_right n (Nat.one_le_iff_ne_zero.mpr hn)
      _ = n ^ 2 := (sq n).symm

/-- Coercive positive-definite lattice norm on `Fin r → ℤ` (`\label{def:wts-coercive-norm}`). -/
def IsCoerciveLatticeNorm {r : ℕ} (Q : (Fin r → ℤ) → ℕ) : Prop :=
  Q 0 = 0 ∧ (∀ v : Fin r → ℤ, Q (-v) = Q v) ∧ ∀ (v : Fin r → ℤ) (i : Fin r), (v i).natAbs ^ 2 ≤ Q v

/-- Definitional unfolding of `IsCoerciveLatticeNorm` (`\label{def:wts-coercive-norm}`). -/
theorem isCoerciveLatticeNorm_def {r : ℕ} (Q : (Fin r → ℤ) → ℕ) :
    IsCoerciveLatticeNorm Q ↔
      Q 0 = 0 ∧ (∀ v, Q (-v) = Q v) ∧ ∀ (v : Fin r → ℤ) (i : Fin r), (v i).natAbs ^ 2 ≤ Q v :=
  Iff.rfl

/-- Zero-vector evaluation `Q 0 = 0` (`\label{def:wts-coercive-norm}`). -/
theorem IsCoerciveLatticeNorm.map_zero {r : ℕ} {Q : (Fin r → ℤ) → ℕ}
    (hQ : IsCoerciveLatticeNorm Q) : Q 0 = 0 := hQ.1

/-- Evenness `Q (-v) = Q v` (`\label{def:wts-coercive-norm}`). -/
theorem IsCoerciveLatticeNorm.map_neg {r : ℕ} {Q : (Fin r → ℤ) → ℕ}
    (hQ : IsCoerciveLatticeNorm Q) (v : Fin r → ℤ) : Q (-v) = Q v := hQ.2.1 v

/-- Coordinate-square lower bound `(v i).natAbs ^ 2 ≤ Q v` (`\label{def:wts-coercive-norm}`). -/
theorem IsCoerciveLatticeNorm.natAbs_sq_le {r : ℕ} {Q : (Fin r → ℤ) → ℕ}
    (hQ : IsCoerciveLatticeNorm Q) (v : Fin r → ℤ) (i : Fin r) :
    (v i).natAbs ^ 2 ≤ Q v := hQ.2.2 v i

/-- Linear coordinate bound `(v i).natAbs ≤ Q v` (`\label{prop:wts-coercive-producers}`). -/
theorem IsCoerciveLatticeNorm.natAbs_le_self {r : ℕ} {Q : (Fin r → ℤ) → ℕ}
    (hQ : IsCoerciveLatticeNorm Q) (v : Fin r → ℤ) (i : Fin r) :
    (v i).natAbs ≤ Q v :=
  (nat_le_sq_self (v i).natAbs).trans (hQ.natAbs_sq_le v i)

/-- Strict anisotropy `Q v = 0 ↔ v = 0` (`\label{prop:wts-coercive-producers}`). -/
theorem IsCoerciveLatticeNorm.eq_zero_iff {r : ℕ} {Q : (Fin r → ℤ) → ℕ}
    (hQ : IsCoerciveLatticeNorm Q) {v : Fin r → ℤ} : Q v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    ext i
    have hi : (v i).natAbs ≤ 0 := by
      rw [← hv]
      exact hQ.natAbs_le_self v i
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
  · intro hv
    rw [hv]
    exact hQ.map_zero

/-- Diagonal weighted norm `∑ i, d i * (v i).natAbs ^ 2` (`\label{def:wts-coercive-norm}`). -/
def diagLatticeNorm {r : ℕ} (d : Fin r → ℕ) (v : Fin r → ℤ) : ℕ :=
  ∑ i : Fin r, d i * (v i).natAbs ^ 2

/-- Definitional characterization of `diagLatticeNorm` (`\label{def:wts-coercive-norm}`). -/
theorem diagLatticeNorm_def {r : ℕ} (d : Fin r → ℕ) (v : Fin r → ℤ) :
    diagLatticeNorm d v = ∑ i : Fin r, d i * (v i).natAbs ^ 2 := rfl

/-- `diagLatticeNorm` vanishes at `0` (`\label{def:wts-coercive-norm}`). -/
@[scoped simp] theorem diagLatticeNorm_zero {r : ℕ} (d : Fin r → ℕ) :
    diagLatticeNorm d (0 : Fin r → ℤ) = 0 := by simp [diagLatticeNorm]

/-- Evenness of `diagLatticeNorm` (`\label{def:wts-coercive-norm}`). -/
theorem diagLatticeNorm_neg {r : ℕ} (d : Fin r → ℕ) (v : Fin r → ℤ) :
    diagLatticeNorm d (-v) = diagLatticeNorm d v := by simp [diagLatticeNorm]

/-- Diagonal forms with weights `1 ≤ d i` are coercive (`\label{prop:wts-coercive-producers}`). -/
theorem isCoerciveLatticeNorm_diagLatticeNorm {r : ℕ} {d : Fin r → ℕ}
    (hd : ∀ i : Fin r, 1 ≤ d i) : IsCoerciveLatticeNorm (diagLatticeNorm d) := by
  refine ⟨diagLatticeNorm_zero d, diagLatticeNorm_neg d, fun v i ↦ ?_⟩
  have hterm : (v i).natAbs ^ 2 ≤ d i * (v i).natAbs ^ 2 := by
    calc
      (v i).natAbs ^ 2 = 1 * (v i).natAbs ^ 2 := (one_mul _).symm
      _ ≤ d i * (v i).natAbs ^ 2 := Nat.mul_le_mul_right _ (hd i)
  exact hterm.trans (Finset.single_le_sum (f := fun j : Fin r ↦ d j * (v j).natAbs ^ 2)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

/-- Standard Euclidean lattice norm `∑ i, (v i).natAbs ^ 2` (`\label{def:wts-coercive-norm}`). -/
def stdLatticeNorm (r : ℕ) (v : Fin r → ℤ) : ℕ := diagLatticeNorm (fun _ : Fin r ↦ 1) v

/-- Sum expansion of `stdLatticeNorm` (`\label{def:wts-coercive-norm}`). -/
theorem stdLatticeNorm_def (r : ℕ) (v : Fin r → ℤ) :
    stdLatticeNorm r v = ∑ i : Fin r, (v i).natAbs ^ 2 := by
  simp [stdLatticeNorm, diagLatticeNorm]

/-- `stdLatticeNorm` vanishes at `0` (`\label{def:wts-coercive-norm}`). -/
@[scoped simp] theorem stdLatticeNorm_zero (r : ℕ) :
    stdLatticeNorm r (0 : Fin r → ℤ) = 0 := by simp [stdLatticeNorm]

/-- Unconditional coercivity of `stdLatticeNorm r` (`\label{prop:wts-coercive-producers}`). -/
theorem isCoerciveLatticeNorm_stdLatticeNorm (r : ℕ) :
    IsCoerciveLatticeNorm (stdLatticeNorm r) :=
  isCoerciveLatticeNorm_diagLatticeNorm (fun _ ↦ le_rfl)

/-- Norm form `(v 0).natAbs ^ 2 + D * (v 1).natAbs ^ 2` on `Fin 2 → ℤ`
(`\label{def:wts-coercive-norm}`). -/
def imagQuadLatticeNorm (D : ℕ) (v : Fin 2 → ℤ) : ℕ :=
  (v 0).natAbs ^ 2 + D * (v 1).natAbs ^ 2

/-- Definitional characterization of `imagQuadLatticeNorm` (`\label{def:wts-coercive-norm}`). -/
theorem imagQuadLatticeNorm_def (D : ℕ) (v : Fin 2 → ℤ) :
    imagQuadLatticeNorm D v = (v 0).natAbs ^ 2 + D * (v 1).natAbs ^ 2 := rfl

/-- `imagQuadLatticeNorm` vanishes at `0` (`\label{def:wts-coercive-norm}`). -/
@[scoped simp] theorem imagQuadLatticeNorm_zero (D : ℕ) :
    imagQuadLatticeNorm D (0 : Fin 2 → ℤ) = 0 := by simp [imagQuadLatticeNorm]

/-- Evenness of `imagQuadLatticeNorm` (`\label{def:wts-coercive-norm}`). -/
theorem imagQuadLatticeNorm_neg (D : ℕ) (v : Fin 2 → ℤ) :
    imagQuadLatticeNorm D (-v) = imagQuadLatticeNorm D v := by simp [imagQuadLatticeNorm]

/-- Coercivity of `imagQuadLatticeNorm D` for `1 ≤ D` (`\label{prop:wts-coercive-producers}`). -/
theorem isCoerciveLatticeNorm_imagQuadLatticeNorm {D : ℕ} (hD : 1 ≤ D) :
    IsCoerciveLatticeNorm (imagQuadLatticeNorm D) := by
  refine ⟨imagQuadLatticeNorm_zero D, imagQuadLatticeNorm_neg D, fun v i ↦ ?_⟩
  fin_cases i
  · exact Nat.le_add_right ((v 0).natAbs ^ 2) (D * (v 1).natAbs ^ 2)
  · have hy : (v 1).natAbs ^ 2 ≤ D * (v 1).natAbs ^ 2 := by
      calc
        (v 1).natAbs ^ 2 = 1 * (v 1).natAbs ^ 2 := (one_mul _).symm
        _ ≤ D * (v 1).natAbs ^ 2 := Nat.mul_le_mul_right _ hD
    exact hy.trans (Nat.le_add_left _ _)

/-- Explicit finite coordinate box `[-m, m]^r` in `Fin r → ℤ` (`\label{def:wts-coercive-norm}`). -/
def latticeBoxFinset (r m : ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc (-(m : ℤ)) (m : ℤ))

/-- Definitional characterization of `latticeBoxFinset` (`\label{def:wts-coercive-norm}`). -/
theorem latticeBoxFinset_def (r m : ℕ) :
    latticeBoxFinset r m = Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)) := rfl

private lemma int_mem_Icc_neg_natCast_iff {m : ℕ} {z : ℤ} :
    z ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) ↔ z.natAbs ≤ m := by
  rw [Finset.mem_Icc]
  omega

/-- Coordinatewise membership in `latticeBoxFinset r m` (`\label{prop:wts-coercive-producers}`). -/
theorem mem_latticeBoxFinset_iff {r m : ℕ} {v : Fin r → ℤ} :
    v ∈ latticeBoxFinset r m ↔ ∀ i : Fin r, (v i).natAbs ≤ m := by
  rw [latticeBoxFinset, Fintype.mem_piFinset]
  exact forall_congr' (fun _ ↦ int_mem_Icc_neg_natCast_iff)

/-- Exact cardinality `(2 * m + 1) ^ r` of `latticeBoxFinset r m`
(`\label{prop:wts-coercive-producers}`). -/
theorem card_latticeBoxFinset (r m : ℕ) :
    (latticeBoxFinset r m).card = (2 * m + 1) ^ r := by
  rw [latticeBoxFinset, Fintype.card_piFinset_const, Int.card_Icc]
  have hlen : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
  rw [hlen]

/-- Radius-zero coordinate box equals `{0}` (`\label{def:wts-coercive-norm}`). -/
@[scoped simp] theorem latticeBoxFinset_zero (r : ℕ) : latticeBoxFinset r 0 = {0} := by
  ext v
  rw [mem_latticeBoxFinset_iff, Finset.mem_singleton]
  constructor
  · intro hv
    ext i
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (hv i))
  · intro hv i
    rw [hv]
    simp

/-- Inclusion `{v | Q v ≤ m} ⊆ latticeBoxFinset r m` (`\label{thm:wts-finite-energy-shells}`). -/
theorem energySublevel_subset_latticeBox {r : ℕ} {Q : (Fin r → ℤ) → ℕ}
    (hQ : IsCoerciveLatticeNorm Q) (m : ℕ) :
    {v : Fin r → ℤ | Q v ≤ m} ⊆ (latticeBoxFinset r m : Set (Fin r → ℤ)) := by
  intro v hv
  rw [Finset.mem_coe, mem_latticeBoxFinset_iff]
  exact fun i ↦ (hQ.natAbs_le_self v i).trans hv

/-- Inclusion `{v | Q v = m} ⊆ latticeBoxFinset r m` (`\label{thm:wts-finite-energy-shells}`). -/
theorem energyShell_subset_latticeBox {r : ℕ} {Q : (Fin r → ℤ) → ℕ}
    (hQ : IsCoerciveLatticeNorm Q) (m : ℕ) :
    {v : Fin r → ℤ | Q v = m} ⊆ (latticeBoxFinset r m : Set (Fin r → ℤ)) :=
  fun _ hv ↦ energySublevel_subset_latticeBox hQ m (le_of_eq hv)

/-- Finiteness of every sublevel set `{v | Q v ≤ m}` (`\label{thm:wts-finite-energy-shells}`). -/
theorem finite_energySublevel {r : ℕ} {Q : (Fin r → ℤ) → ℕ}
    (hQ : IsCoerciveLatticeNorm Q) (m : ℕ) : {v : Fin r → ℤ | Q v ≤ m}.Finite :=
  (Finset.finite_toSet (latticeBoxFinset r m)).subset (energySublevel_subset_latticeBox hQ m)

/-- Finiteness of every energy shell `{v | Q v = m}` (`\label{thm:wts-finite-energy-shells}`). -/
theorem finite_energyShell {r : ℕ} {Q : (Fin r → ℤ) → ℕ}
    (hQ : IsCoerciveLatticeNorm Q) (m : ℕ) : {v : Fin r → ℤ | Q v = m}.Finite :=
  (Finset.finite_toSet (latticeBoxFinset r m)).subset (energyShell_subset_latticeBox hQ m)

/-- Canonical finite energy shell `{v : Fin r → ℤ | Q v = m}`
(`\label{thm:wts-finite-energy-shells}`). -/
noncomputable def energyShellFinset {r : ℕ} (Q : (Fin r → ℤ) → ℕ)
    (hQ : IsCoerciveLatticeNorm Q) (m : ℕ) : Finset (Fin r → ℤ) :=
  (finite_energyShell hQ m).toFinset

/-- Definitional characterization of `energyShellFinset`
(`\label{thm:wts-finite-energy-shells}`). -/
theorem energyShellFinset_def {r : ℕ} (Q : (Fin r → ℤ) → ℕ)
    (hQ : IsCoerciveLatticeNorm Q) (m : ℕ) :
    energyShellFinset Q hQ m = (finite_energyShell hQ m).toFinset := rfl

/-- Exact membership `v ∈ energyShellFinset Q hQ m ↔ Q v = m`
(`\label{thm:wts-finite-energy-shells}`). -/
theorem mem_energyShellFinset_iff {r : ℕ} {Q : (Fin r → ℤ) → ℕ}
    (hQ : IsCoerciveLatticeNorm Q) {m : ℕ} {v : Fin r → ℤ} :
    v ∈ energyShellFinset Q hQ m ↔ Q v = m := by
  simp [energyShellFinset]

/-- Realization of `energyShellFinset Q hQ m` by filtering `latticeBoxFinset r m`
(`\label{thm:wts-finite-energy-shells}`). -/
theorem energyShellFinset_eq_filter {r : ℕ} (Q : (Fin r → ℤ) → ℕ)
    (hQ : IsCoerciveLatticeNorm Q) (m : ℕ) :
    energyShellFinset Q hQ m = (latticeBoxFinset r m).filter (fun v ↦ Q v = m) := by
  ext v
  rw [mem_energyShellFinset_iff, Finset.mem_filter]
  exact ⟨fun hv ↦ ⟨Finset.mem_coe.mp (energyShell_subset_latticeBox hQ m hv), hv⟩, And.right⟩

/-- Zero-energy shell equals `{0}` (`\label{thm:wts-finite-energy-shells}`). -/
@[scoped simp] theorem energyShellFinset_zero {r : ℕ} (Q : (Fin r → ℤ) → ℕ)
    (hQ : IsCoerciveLatticeNorm Q) : energyShellFinset Q hQ 0 = {0} := by
  ext v
  rw [mem_energyShellFinset_iff, Finset.mem_singleton, hQ.eq_zero_iff]

/-- Negation symmetry `-v ∈ energyShellFinset Q hQ m ↔ v ∈ energyShellFinset Q hQ m`
(`\label{thm:wts-finite-energy-shells}`). -/
theorem neg_mem_energyShellFinset_iff {r : ℕ} {Q : (Fin r → ℤ) → ℕ}
    (hQ : IsCoerciveLatticeNorm Q) {m : ℕ} {v : Fin r → ℤ} :
    -v ∈ energyShellFinset Q hQ m ↔ v ∈ energyShellFinset Q hQ m := by
  rw [mem_energyShellFinset_iff, mem_energyShellFinset_iff, hQ.map_neg]

/-- Mapping negation across `energyShellFinset Q hQ m` fixes the shell
(`\label{thm:wts-finite-energy-shells}`). -/
theorem energyShellFinset_map_neg {r : ℕ} (Q : (Fin r → ℤ) → ℕ)
    (hQ : IsCoerciveLatticeNorm Q) (m : ℕ) :
    (energyShellFinset Q hQ m).map (Equiv.neg (Fin r → ℤ)).toEmbedding =
      energyShellFinset Q hQ m := by
  ext v
  rw [Finset.mem_map_equiv]
  exact neg_mem_energyShellFinset_iff hQ

/-- Polynomial shell-cardinality bound `card (energyShellFinset Q hQ m) ≤ (2m + 1)^r`
(`\label{thm:wts-finite-energy-shells}`). -/
theorem card_energyShellFinset_le {r : ℕ} (Q : (Fin r → ℤ) → ℕ)
    (hQ : IsCoerciveLatticeNorm Q) (m : ℕ) :
    (energyShellFinset Q hQ m).card ≤ (2 * m + 1) ^ r := by
  rw [energyShellFinset_eq_filter, ← card_latticeBoxFinset r m]
  exact Finset.card_filter_le (latticeBoxFinset r m) (fun v ↦ Q v = m)

/-! ### 2. Schwartz–Bruhat Congruence Test Functions and Formal Weil Theta Series -/

/-- Congruence reduction `Fin r → ℤ` to `Fin r → ZMod N` (`\label{def:wts-weil-theta}`). -/
def modReduction {r : ℕ} (N : ℕ) (v : Fin r → ℤ) : Fin r → ZMod N := fun i ↦ (v i : ZMod N)

/-- Coordinate evaluation of `modReduction` (`\label{def:wts-weil-theta}`). -/
@[scoped simp] theorem modReduction_apply {r : ℕ} (N : ℕ) (v : Fin r → ℤ) (i : Fin r) :
    modReduction N v i = (v i : ZMod N) := rfl

/-- `modReduction` maps `0` to `0` (`\label{def:wts-weil-theta}`). -/
@[scoped simp] theorem modReduction_zero {r : ℕ} (N : ℕ) :
    modReduction N (0 : Fin r → ℤ) = 0 := funext fun _ ↦ by simp [modReduction]

/-- `modReduction` preserves addition (`\label{def:wts-weil-theta}`). -/
@[scoped simp] theorem modReduction_add {r : ℕ} (N : ℕ) (u v : Fin r → ℤ) :
    modReduction N (u + v) = modReduction N u + modReduction N v :=
  funext fun _ ↦ by simp [modReduction]

/-- `modReduction` commutes with negation (`\label{def:wts-weil-theta}`). -/
@[scoped simp] theorem modReduction_neg {r : ℕ} (N : ℕ) (v : Fin r → ℤ) :
    modReduction N (-v) = -modReduction N v := funext fun _ ↦ by simp [modReduction]

/-- `modReduction` preserves subtraction (`\label{def:wts-weil-theta}`). -/
@[scoped simp] theorem modReduction_sub {r : ℕ} (N : ℕ) (u v : Fin r → ℤ) :
    modReduction N (u - v) = modReduction N u - modReduction N v :=
  funext fun _ ↦ by simp [modReduction]

/-- Surjectivity of `modReduction N` for every `N : ℕ` (`\label{def:wts-weil-theta}`). -/
theorem modReduction_surjective (r N : ℕ) :
    Function.Surjective (modReduction (r := r) N) :=
  fun x ↦ ⟨fun i ↦ Classical.choose (ZMod.intCast_surjective (x i)),
    funext fun i ↦ Classical.choose_spec (ZMod.intCast_surjective (x i))⟩

/-- Additive homomorphism bundling `modReduction N` (`\label{def:wts-weil-theta}`). -/
def modReductionAddHom (r N : ℕ) : (Fin r → ℤ) →+ (Fin r → ZMod N) where
  toFun := modReduction N
  map_zero' := modReduction_zero N
  map_add' := modReduction_add N

/-- Evaluation of `modReductionAddHom` (`\label{def:wts-weil-theta}`). -/
@[scoped simp] theorem modReductionAddHom_apply {r N : ℕ} (v : Fin r → ℤ) :
    modReductionAddHom r N v = modReduction N v := rfl

/-- Level projection `(Fin r → ZMod N₂) → (Fin r → ZMod N₁)` (`\label{def:wts-weil-theta}`). -/
def levelProjection {r N₁ N₂ : ℕ} (hdiv : N₁ ∣ N₂) (x : Fin r → ZMod N₂) : Fin r → ZMod N₁ :=
  fun i ↦ ZMod.castHom hdiv (ZMod N₁) (x i)

/-- Coordinate evaluation of `levelProjection` (`\label{def:wts-weil-theta}`). -/
@[scoped simp] theorem levelProjection_apply {r N₁ N₂ : ℕ} (hdiv : N₁ ∣ N₂)
    (x : Fin r → ZMod N₂) (i : Fin r) :
    levelProjection hdiv x i = ZMod.castHom hdiv (ZMod N₁) (x i) := rfl

/-- `levelProjection` maps `0` to `0` (`\label{def:wts-weil-theta}`). -/
@[scoped simp] theorem levelProjection_zero {r N₁ N₂ : ℕ} (hdiv : N₁ ∣ N₂) :
    levelProjection hdiv (0 : Fin r → ZMod N₂) = 0 := funext fun _ ↦ by simp [levelProjection]

/-- `levelProjection` commutes with negation (`\label{def:wts-weil-theta}`). -/
@[scoped simp] theorem levelProjection_neg {r N₁ N₂ : ℕ} (hdiv : N₁ ∣ N₂)
    (x : Fin r → ZMod N₂) : levelProjection hdiv (-x) = -levelProjection hdiv x :=
  funext fun i ↦ map_neg (ZMod.castHom hdiv (ZMod N₁)) (x i)

/-- Compatibility of `levelProjection` with `modReduction` (`\label{thm:wts-isometry-level}`). -/
@[scoped simp] theorem levelProjection_modReduction {r N₁ N₂ : ℕ} (hdiv : N₁ ∣ N₂)
    (v : Fin r → ℤ) : levelProjection hdiv (modReduction N₂ v) = modReduction N₁ v :=
  funext fun i ↦ map_intCast (ZMod.castHom hdiv (ZMod N₁)) (v i)

/-- Formal univariate Weil theta series in `PowerSeries R` (`\label{def:wts-weil-theta}`). -/
noncomputable def weilThetaSeries {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    (φ : (Fin r → ZMod N) → R) : PowerSeries R :=
  PowerSeries.mk (fun m ↦ ∑ v ∈ energyShellFinset Q hQ m, φ (modReduction N v))

/-- Definitional characterization of `weilThetaSeries` (`\label{def:wts-weil-theta}`). -/
theorem weilThetaSeries_def {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    (φ : (Fin r → ZMod N) → R) :
    weilThetaSeries Q hQ N φ =
      PowerSeries.mk (fun m ↦ ∑ v ∈ energyShellFinset Q hQ m, φ (modReduction N v)) := rfl

/-- `m`-th formal coefficient of `weilThetaSeries` (`\label{prop:wts-linearity-const}`). -/
theorem coeff_weilThetaSeries {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    (φ : (Fin r → ZMod N) → R) (m : ℕ) :
    PowerSeries.coeff m (weilThetaSeries Q hQ N φ) =
      ∑ v ∈ energyShellFinset Q hQ m, φ (modReduction N v) := PowerSeries.coeff_mk m _

/-- Constant term of `weilThetaSeries` equals `φ 0` (`\label{prop:wts-linearity-const}`). -/
theorem constantCoeff_weilThetaSeries {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    (φ : (Fin r → ZMod N) → R) :
    PowerSeries.constantCoeff (weilThetaSeries Q hQ N φ) = φ 0 := by
  rw [weilThetaSeries, PowerSeries.constantCoeff_mk, energyShellFinset_zero,
    Finset.sum_singleton, modReduction_zero]

private lemma coeff_zero_weilThetaSeries {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    (φ : (Fin r → ZMod N) → R) : PowerSeries.coeff 0 (weilThetaSeries Q hQ N φ) = φ 0 := by
  rw [coeff_weilThetaSeries, energyShellFinset_zero, Finset.sum_singleton, modReduction_zero]

/-- `weilThetaSeries` at `0` vanishes (`\label{prop:wts-linearity-const}`). -/
@[scoped simp] theorem weilThetaSeries_zero {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ) :
    weilThetaSeries Q hQ N (0 : (Fin r → ZMod N) → R) = 0 :=
  PowerSeries.ext fun _ ↦ by simp [coeff_weilThetaSeries]

/-- Additivity of `weilThetaSeries` in `φ` (`\label{prop:wts-linearity-const}`). -/
theorem weilThetaSeries_add {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    (φ ψ : (Fin r → ZMod N) → R) :
    weilThetaSeries Q hQ N (φ + ψ) = weilThetaSeries Q hQ N φ + weilThetaSeries Q hQ N ψ :=
  PowerSeries.ext fun _ ↦ by simp [coeff_weilThetaSeries, Finset.sum_add_distrib]

/-- Negation equivariance of `weilThetaSeries` in `φ` (`\label{prop:wts-linearity-const}`). -/
theorem weilThetaSeries_neg {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    (φ : (Fin r → ZMod N) → R) :
    weilThetaSeries Q hQ N (-φ) = -weilThetaSeries Q hQ N φ :=
  PowerSeries.ext fun _ ↦ by simp [coeff_weilThetaSeries]

/-- Subtraction linearity of `weilThetaSeries` in `φ` (`\label{prop:wts-linearity-const}`). -/
theorem weilThetaSeries_sub {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    (φ ψ : (Fin r → ZMod N) → R) :
    weilThetaSeries Q hQ N (φ - ψ) = weilThetaSeries Q hQ N φ - weilThetaSeries Q hQ N ψ := by
  rw [sub_eq_add_neg, weilThetaSeries_add, weilThetaSeries_neg, ← sub_eq_add_neg]

/-- `R`-scalar linearity of `weilThetaSeries` in `φ` (`\label{prop:wts-linearity-const}`). -/
theorem weilThetaSeries_smul {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    (c : R) (φ : (Fin r → ZMod N) → R) :
    weilThetaSeries Q hQ N (c • φ) = c • weilThetaSeries Q hQ N φ :=
  PowerSeries.ext fun _ ↦ by simp [coeff_weilThetaSeries, Finset.mul_sum]

/-- `R`-linear map bundling `weilThetaSeries` (`\label{def:wts-weil-theta}`). -/
noncomputable def weilThetaLinearMap {r : ℕ} (R : Type*) [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ) :
    ((Fin r → ZMod N) → R) →ₗ[R] PowerSeries R where
  toFun := weilThetaSeries Q hQ N
  map_add' := weilThetaSeries_add Q hQ N
  map_smul' c φ := by simpa using weilThetaSeries_smul Q hQ N c φ

/-- Evaluation of `weilThetaLinearMap` (`\label{def:wts-weil-theta}`). -/
@[scoped simp] theorem weilThetaLinearMap_apply {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    (φ : (Fin r → ZMod N) → R) :
    weilThetaLinearMap R Q hQ N φ = weilThetaSeries Q hQ N φ := rfl

/-- Base-change functoriality of `weilThetaSeries` along `f : R →+* S`
(`\label{prop:wts-linearity-const}`). -/
theorem map_weilThetaSeries {r : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    (φ : (Fin r → ZMod N) → R) :
    PowerSeries.map f (weilThetaSeries Q hQ N φ) = weilThetaSeries Q hQ N (f ∘ φ) := by
  ext m
  rw [PowerSeries.coeff_map, coeff_weilThetaSeries, coeff_weilThetaSeries, map_sum]
  rfl

/-! ### 3. Parity Vanishing, Lattice-Isometry Invariance, and Level Refinement -/

/-- Lexicographic positivity on `Fin r → ℤ`: the least nonzero coordinate is strictly positive
(`\label{thm:wts-parity-vanishing}`). -/
def isLexPosVec {r : ℕ} (v : Fin r → ℤ) : Prop :=
  ∃ i : Fin r, 0 < v i ∧ ∀ j : Fin r, j < i → v j = 0

/-- Definitional characterization of `isLexPosVec` (`\label{thm:wts-parity-vanishing}`). -/
theorem isLexPosVec_def {r : ℕ} (v : Fin r → ℤ) :
    isLexPosVec v ↔ ∃ i : Fin r, 0 < v i ∧ ∀ j : Fin r, j < i → v j = 0 := Iff.rfl

/-- Concrete unit-vector witness `(1, 0) ∈ ℤ²` for `isLexPosVec`
(`\label{thm:wts-parity-vanishing}`). -/
theorem isLexPosVec_witness_unit : isLexPosVec (![1, 0] : Fin 2 → ℤ) := by
  refine ⟨0, by decide, fun j hj ↦ ?_⟩
  exact (Nat.not_lt_zero j.val hj).elim

/-- Delayed-coordinate witness `(0, 2) ∈ ℤ²` for `isLexPosVec`
(`\label{thm:wts-parity-vanishing}`). -/
theorem isLexPosVec_witness_delayed : isLexPosVec (![0, 2] : Fin 2 → ℤ) := by
  refine ⟨1, by decide, fun j hj ↦ ?_⟩
  have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
  subst hj0
  rfl

private lemma not_isLexPosVec_neg {r : ℕ} {v : Fin r → ℤ} (hv : isLexPosVec v) :
    ¬ isLexPosVec (-v) := by
  rcases hv with ⟨i, hi_pos, hi_zero⟩
  rintro ⟨k, hk_pos, hk_zero⟩
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact (ne_of_gt hi_pos) (neg_eq_zero.mp (hk_zero i hik))
  · exact not_lt_of_gt hi_pos (neg_pos.mp hk_pos)
  · have hvk : (-v) k = 0 := by simp [hi_zero k hki]
    exact (ne_of_gt hk_pos) hvk

private lemma isLexPosVec_or_neg_of_ne_zero {r : ℕ} {v : Fin r → ℤ} (hv : v ≠ 0) :
    isLexPosVec v ∨ isLexPosVec (-v) := by
  have hex : ∃ k : Fin r, v k ≠ 0 := by
    by_contra h_none
    exact hv (funext fun k ↦ Classical.not_not.mp fun hk ↦ h_none ⟨k, hk⟩)
  let supp : Finset (Fin r) := Finset.univ.filter (fun k : Fin r ↦ v k ≠ 0)
  have hne : supp.Nonempty := by
    rcases hex with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let i₀ : Fin r := supp.min' hne
  have hi₀_ne : v i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem supp hne)).2
  have hi₀_min : ∀ j : Fin r, j < i₀ → v j = 0 := by
    intro j hj
    by_contra hj_ne
    exact not_le_of_gt hj
      (Finset.min'_le supp j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩))
  rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos
  · exact Or.inr ⟨i₀, neg_pos.mpr hneg, fun j hj ↦ by simp [hi₀_min j hj]⟩
  · exact Or.inl ⟨i₀, hpos, hi₀_min⟩

private lemma sum_eq_zero_of_neg_closed_of_zero_not_mem {r : ℕ} {A : Type*} [AddCommGroup A]
    (S : Finset (Fin r → ℤ)) (h0 : (0 : Fin r → ℤ) ∉ S)
    (hneg : ∀ v : Fin r → ℤ, -v ∈ S ↔ v ∈ S)
    (f : (Fin r → ℤ) → A) (hf : ∀ v : Fin r → ℤ, f (-v) = -f v) :
    ∑ v ∈ S, f v = 0 := by
  classical
  let Spos : Finset (Fin r → ℤ) := S.filter isLexPosVec
  let negEmb : (Fin r → ℤ) ↪ (Fin r → ℤ) := (Equiv.neg (Fin r → ℤ)).toEmbedding
  let Sneg : Finset (Fin r → ℤ) := Spos.map negEmb
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro v hv_pos hv_neg
    rcases Finset.mem_map.mp hv_neg with ⟨w, hw_pos, rfl⟩
    exact not_isLexPosVec_neg (Finset.mem_filter.mp hw_pos).2 (Finset.mem_filter.mp hv_pos).2
  have hunion : S = Spos ∪ Sneg := by
    ext v
    rw [Finset.mem_union]
    constructor
    · intro hv
      have hv_ne : v ≠ 0 := fun hv0 ↦ h0 (hv0 ▸ hv)
      rcases isLexPosVec_or_neg_of_ne_zero hv_ne with hvp | hvnp
      · exact Or.inl (Finset.mem_filter.mpr ⟨hv, hvp⟩)
      · exact Or.inr (Finset.mem_map.mpr
          ⟨-v, Finset.mem_filter.mpr ⟨(hneg v).mpr hv, hvnp⟩, neg_neg v⟩)
    · rintro (hv_pos | hv_neg)
      · exact (Finset.mem_filter.mp hv_pos).1
      · rcases Finset.mem_map.mp hv_neg with ⟨w, hw_pos, rfl⟩
        exact (hneg w).mpr (Finset.mem_filter.mp hw_pos).1
  rw [hunion, Finset.sum_union hdisj, Finset.sum_map, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun v _ ↦ ?_)
  have hfv : f (negEmb v) = -f v := hf v
  rw [hfv, add_neg_cancel]

/-- Oddness `φ (-x) = -φ x` forces `weilThetaSeries Q hQ N φ = -weilThetaSeries Q hQ N φ`
(`\label{thm:wts-parity-vanishing}`). -/
theorem weilThetaSeries_eq_neg_of_odd {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    {φ : (Fin r → ZMod N) → R} (hodd : ∀ x : Fin r → ZMod N, φ (-x) = -φ x) :
    weilThetaSeries Q hQ N φ = -weilThetaSeries Q hQ N φ := by
  ext m
  rw [map_neg, coeff_weilThetaSeries, ← Finset.sum_neg_distrib]
  conv_lhs => rw [← energyShellFinset_map_neg Q hQ m]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  change φ (modReduction N (-v)) = -φ (modReduction N v)
  rw [modReduction_neg, hodd]

/-- For odd `φ`, `2 • weilThetaSeries Q hQ N φ = 0` over any `CommRing R`
(`\label{thm:wts-parity-vanishing}`). -/
theorem two_nsmul_weilThetaSeries_eq_zero_of_odd {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    {φ : (Fin r → ZMod N) → R} (hodd : ∀ x : Fin r → ZMod N, φ (-x) = -φ x) :
    2 • weilThetaSeries Q hQ N φ = 0 := by
  rw [two_nsmul]
  conv_lhs =>
    rhs
    rw [weilThetaSeries_eq_neg_of_odd Q hQ N hodd]
  exact add_neg_cancel _

/-- Every positive-degree coefficient `m + 1` of an odd Weil theta series vanishes in any
`CommRing R` (`\label{thm:wts-parity-vanishing}`). -/
theorem coeff_succ_weilThetaSeries_eq_zero_of_odd {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    {φ : (Fin r → ZMod N) → R} (hodd : ∀ x : Fin r → ZMod N, φ (-x) = -φ x) (m : ℕ) :
    PowerSeries.coeff (m + 1) (weilThetaSeries Q hQ N φ) = 0 := by
  rw [coeff_weilThetaSeries]
  refine sum_eq_zero_of_neg_closed_of_zero_not_mem (energyShellFinset Q hQ (m + 1)) ?_ ?_ _ ?_
  · rw [mem_energyShellFinset_iff, hQ.map_zero]
    exact Nat.zero_ne_add_one m
  · exact fun _ ↦ neg_mem_energyShellFinset_iff hQ
  · intro v
    rw [modReduction_neg, hodd]

/-- Characteristic-free parity vanishing when `φ (-x) = -φ x` and `φ 0 = 0`
(`\label{thm:wts-parity-vanishing}`). -/
theorem weilThetaSeries_eq_zero_of_odd_of_map_zero {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    {φ : (Fin r → ZMod N) → R} (hodd : ∀ x : Fin r → ZMod N, φ (-x) = -φ x) (h0 : φ 0 = 0) :
    weilThetaSeries Q hQ N φ = 0 := by
  ext m
  rw [map_zero]
  rcases m with _ | m
  · rw [coeff_zero_weilThetaSeries, h0]
  · exact coeff_succ_weilThetaSeries_eq_zero_of_odd Q hQ N hodd m

/-- Parity vanishing when `(2 : R)` is regular (`\label{thm:wts-parity-vanishing}`). -/
theorem weilThetaSeries_eq_zero_of_odd_of_two_regular {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    {φ : (Fin r → ZMod N) → R} (hodd : ∀ x : Fin r → ZMod N, φ (-x) = -φ x)
    (hreg : ∀ a : R, 2 * a = 0 → a = 0) :
    weilThetaSeries Q hQ N φ = 0 := by
  have h20 : 2 * φ 0 = 0 := by
    have h0 : φ 0 = -φ 0 := by simpa using hodd 0
    calc
      2 * φ 0 = φ 0 + φ 0 := two_mul (φ 0)
      _ = φ 0 + -φ 0 := by rw [← h0]
      _ = 0 := add_neg_cancel (φ 0)
  exact weilThetaSeries_eq_zero_of_odd_of_map_zero Q hQ N hodd (hreg (φ 0) h20)

/-- Parity vanishing when `IsUnit (2 : R)` (`\label{thm:wts-parity-vanishing}`). -/
theorem weilThetaSeries_eq_zero_of_odd_of_isUnit_two {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    {φ : (Fin r → ZMod N) → R} (hodd : ∀ x : Fin r → ZMod N, φ (-x) = -φ x)
    (hu : IsUnit (2 : R)) :
    weilThetaSeries Q hQ N φ = 0 :=
  weilThetaSeries_eq_zero_of_odd_of_two_regular Q hQ N hodd (fun _ ha ↦ hu.mul_right_eq_zero.mp ha)

/-- Canonical coordinatewise integer lift `(Fin r → ZMod N) → (Fin r → ℤ)`
(`\label{thm:wts-isometry-level}`). -/
def modReductionLift {r : ℕ} : ∀ {N : ℕ}, (Fin r → ZMod N) → (Fin r → ℤ)
  | 0, x => x
  | _ + 1, x => fun i ↦ ((x i).val : ℤ)

private lemma modReduction_modReductionLift {r N : ℕ} (x : Fin r → ZMod N) :
    modReduction N (modReductionLift x) = x := by
  rcases N with _ | n
  · rfl
  · exact funext fun _ ↦ by simp [modReduction, modReductionLift]

private lemma modReduction_apply_eq_of_addEquiv {r N : ℕ} (g : (Fin r → ℤ) ≃+ (Fin r → ℤ))
    {u v : Fin r → ℤ} (huv : modReduction N u = modReduction N v) :
    modReduction N (g u) = modReduction N (g v) := by
  have hdiv : ∀ i : Fin r, (N : ℤ) ∣ v i - u i := fun i ↦
    (ZMod.intCast_eq_intCast_iff_dvd_sub (u i) (v i) N).mp (congr_fun huv i)
  let w : Fin r → ℤ := fun i ↦ Classical.choose (hdiv i)
  have hw : v - u = (N : ℤ) • w := funext fun i ↦ Classical.choose_spec (hdiv i)
  have hg_sub : g v - g u = (N : ℤ) • g w := by
    rw [← map_sub, hw, map_zsmul]
  ext i
  rw [modReduction_apply, modReduction_apply, ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨g w i, congr_fun hg_sub i⟩

/-- Canonical mod-`N` additive automorphism induced by `g : (Fin r → ℤ) ≃+ (Fin r → ℤ)`
(`\label{thm:wts-isometry-level}`). -/
def descendModAddEquiv {r : ℕ} (N : ℕ) (g : (Fin r → ℤ) ≃+ (Fin r → ℤ)) :
    (Fin r → ZMod N) ≃+ (Fin r → ZMod N) where
  toFun x := modReduction N (g (modReductionLift x))
  invFun x := modReduction N (g.symm (modReductionLift x))
  left_inv x := by
    dsimp only
    rw [modReduction_apply_eq_of_addEquiv g.symm (modReduction_modReductionLift _),
      g.symm_apply_apply, modReduction_modReductionLift]
  right_inv x := by
    dsimp only
    rw [modReduction_apply_eq_of_addEquiv g (modReduction_modReductionLift _),
      g.apply_symm_apply, modReduction_modReductionLift]
  map_add' x y := by
    have hxy : modReduction N (modReductionLift (x + y)) =
        modReduction N (modReductionLift x + modReductionLift y) := by
      rw [modReduction_modReductionLift, modReduction_add,
        modReduction_modReductionLift, modReduction_modReductionLift]
    rw [modReduction_apply_eq_of_addEquiv g hxy, map_add, modReduction_add]

/-- Intertwining `descendModAddEquiv N g (modReduction N v) = modReduction N (g v)`
(`\label{thm:wts-isometry-level}`). -/
@[scoped simp] theorem descendModAddEquiv_modReduction {r : ℕ} (N : ℕ)
    (g : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (v : Fin r → ℤ) :
    descendModAddEquiv N g (modReduction N v) = modReduction N (g v) :=
  modReduction_apply_eq_of_addEquiv g (modReduction_modReductionLift (modReduction N v))

/-- Lattice isometries `g` preserving `Q` permute every energy shell
(`\label{thm:wts-isometry-level}`). -/
theorem energyShellFinset_map_isometry {r : ℕ} (Q : (Fin r → ℤ) → ℕ)
    (hQ : IsCoerciveLatticeNorm Q) (g : (Fin r → ℤ) ≃+ (Fin r → ℤ))
    (hQ_inv : ∀ v : Fin r → ℤ, Q (g v) = Q v) (m : ℕ) :
    (energyShellFinset Q hQ m).map g.toEquiv.toEmbedding = energyShellFinset Q hQ m := by
  ext w
  rw [Finset.mem_map_equiv, mem_energyShellFinset_iff, mem_energyShellFinset_iff]
  change Q (g.symm w) = m ↔ Q w = m
  have hsymm : Q (g.symm w) = Q w := by
    calc
      Q (g.symm w) = Q (g (g.symm w)) := (hQ_inv (g.symm w)).symm
      _ = Q w := by rw [g.apply_symm_apply]
  rw [hsymm]

/-- Lattice-isometry invariance of `weilThetaSeries` (`\label{thm:wts-isometry-level}`). -/
theorem weilThetaSeries_isometry_invariance {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    (g : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (hQ_inv : ∀ v : Fin r → ℤ, Q (g v) = Q v)
    (gBar : (Fin r → ZMod N) → (Fin r → ZMod N))
    (hdesc : ∀ v : Fin r → ℤ, modReduction N (g v) = gBar (modReduction N v))
    (φ : (Fin r → ZMod N) → R) :
    weilThetaSeries Q hQ N (φ ∘ gBar) = weilThetaSeries Q hQ N φ := by
  ext m
  rw [coeff_weilThetaSeries, coeff_weilThetaSeries]
  conv_rhs => rw [← energyShellFinset_map_isometry Q hQ g hQ_inv m]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  change φ (gBar (modReduction N v)) = φ (modReduction N (g v))
  rw [hdesc]

/-- Canonical lattice-isometry invariance along `descendModAddEquiv N g`
(`\label{thm:wts-isometry-level}`). -/
theorem weilThetaSeries_descendModAddEquiv {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    (g : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (hQ_inv : ∀ v : Fin r → ℤ, Q (g v) = Q v)
    (φ : (Fin r → ZMod N) → R) :
    weilThetaSeries Q hQ N (φ ∘ descendModAddEquiv N g) = weilThetaSeries Q hQ N φ :=
  weilThetaSeries_isometry_invariance Q hQ N g hQ_inv (descendModAddEquiv N g)
    (fun v ↦ (descendModAddEquiv_modReduction N g v).symm) φ

/-- Level-refinement invariance of `weilThetaSeries` when `N₁ ∣ N₂`
(`\label{thm:wts-isometry-level}`). -/
theorem weilThetaSeries_levelRefinement {r : ℕ} {R : Type*} [CommRing R]
    (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) {N₁ N₂ : ℕ}
    (hdiv : N₁ ∣ N₂) (φ : (Fin r → ZMod N₁) → R) :
    weilThetaSeries Q hQ N₂ (φ ∘ levelProjection hdiv) = weilThetaSeries Q hQ N₁ φ := by
  ext m
  rw [coeff_weilThetaSeries, coeff_weilThetaSeries]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  change φ (levelProjection hdiv (modReduction N₂ v)) = φ (modReduction N₁ v)
  rw [levelProjection_modReduction]

/-! ### 4. Orthogonal Direct-Sum Factorization of Formal Weil Theta Series -/

/-- Orthogonal direct sum `(Q₁ ⊞ Q₂)` on `Fin (r₁ + r₂) → ℤ` (`\label{def:wts-orthsum}`). -/
def orthSum {r₁ r₂ : ℕ} (Q₁ : (Fin r₁ → ℤ) → ℕ) (Q₂ : (Fin r₂ → ℤ) → ℕ)
    (v : Fin (r₁ + r₂) → ℤ) : ℕ :=
  Q₁ (fun i ↦ v (Fin.castAdd r₂ i)) + Q₂ (fun j ↦ v (Fin.natAdd r₁ j))

/-- Definitional characterization of `orthSum` (`\label{def:wts-orthsum}`). -/
theorem orthSum_def {r₁ r₂ : ℕ} (Q₁ : (Fin r₁ → ℤ) → ℕ) (Q₂ : (Fin r₂ → ℤ) → ℕ)
    (v : Fin (r₁ + r₂) → ℤ) :
    orthSum Q₁ Q₂ v = Q₁ (fun i ↦ v (Fin.castAdd r₂ i)) + Q₂ (fun j ↦ v (Fin.natAdd r₁ j)) := rfl

/-- `orthSum Q₁ Q₂` on `Fin.append v₁ v₂` equals `Q₁ v₁ + Q₂ v₂` (`\label{def:wts-orthsum}`). -/
@[scoped simp] theorem orthSum_apply_append {r₁ r₂ : ℕ} (Q₁ : (Fin r₁ → ℤ) → ℕ)
    (Q₂ : (Fin r₂ → ℤ) → ℕ) (v₁ : Fin r₁ → ℤ) (v₂ : Fin r₂ → ℤ) :
    orthSum Q₁ Q₂ (Fin.append v₁ v₂) = Q₁ v₁ + Q₂ v₂ := by simp [orthSum]

/-- Coercivity is preserved under `orthSum` (`\label{def:wts-orthsum}`). -/
theorem isCoerciveLatticeNorm_orthSum {r₁ r₂ : ℕ}
    {Q₁ : (Fin r₁ → ℤ) → ℕ} {Q₂ : (Fin r₂ → ℤ) → ℕ}
    (hQ₁ : IsCoerciveLatticeNorm Q₁) (hQ₂ : IsCoerciveLatticeNorm Q₂) :
    IsCoerciveLatticeNorm (orthSum Q₁ Q₂) := by
  refine ⟨?_, ?_, ?_⟩
  · change Q₁ 0 + Q₂ 0 = 0
    rw [hQ₁.map_zero, hQ₂.map_zero]
  · intro v
    change Q₁ (-(fun i ↦ v (Fin.castAdd r₂ i))) + Q₂ (-(fun j ↦ v (Fin.natAdd r₁ j))) =
      Q₁ (fun i ↦ v (Fin.castAdd r₂ i)) + Q₂ (fun j ↦ v (Fin.natAdd r₁ j))
    rw [hQ₁.map_neg, hQ₂.map_neg]
  · intro v k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · exact (hQ₁.natAbs_sq_le (fun i' ↦ v (Fin.castAdd r₂ i')) i).trans (Nat.le_add_right _ _)
    · exact (hQ₂.natAbs_sq_le (fun j' ↦ v (Fin.natAdd r₁ j')) j).trans (Nat.le_add_left _ _)

/-- Tensor product of finite-level Schwartz–Bruhat test functions (`\label{def:wts-orthsum}`). -/
def tensorSchwartz {r₁ r₂ N : ℕ} {R : Type*} [CommRing R]
    (φ₁ : (Fin r₁ → ZMod N) → R) (φ₂ : (Fin r₂ → ZMod N) → R)
    (x : Fin (r₁ + r₂) → ZMod N) : R :=
  φ₁ (fun i ↦ x (Fin.castAdd r₂ i)) * φ₂ (fun j ↦ x (Fin.natAdd r₁ j))

/-- Definitional characterization of `tensorSchwartz` (`\label{def:wts-orthsum}`). -/
theorem tensorSchwartz_def {r₁ r₂ N : ℕ} {R : Type*} [CommRing R]
    (φ₁ : (Fin r₁ → ZMod N) → R) (φ₂ : (Fin r₂ → ZMod N) → R)
    (x : Fin (r₁ + r₂) → ZMod N) :
    tensorSchwartz φ₁ φ₂ x =
      φ₁ (fun i ↦ x (Fin.castAdd r₂ i)) * φ₂ (fun j ↦ x (Fin.natAdd r₁ j)) := rfl

/-- `tensorSchwartz φ₁ φ₂` on `Fin.append x₁ x₂` equals `φ₁ x₁ * φ₂ x₂`
(`\label{def:wts-orthsum}`). -/
@[scoped simp] theorem tensorSchwartz_apply_append {r₁ r₂ N : ℕ} {R : Type*} [CommRing R]
    (φ₁ : (Fin r₁ → ZMod N) → R) (φ₂ : (Fin r₂ → ZMod N) → R)
    (x₁ : Fin r₁ → ZMod N) (x₂ : Fin r₂ → ZMod N) :
    tensorSchwartz φ₁ φ₂ (Fin.append x₁ x₂) = φ₁ x₁ * φ₂ x₂ := by simp [tensorSchwartz]

private lemma modReduction_append {r₁ r₂ : ℕ} (N : ℕ) (v₁ : Fin r₁ → ℤ) (v₂ : Fin r₂ → ℤ) :
    modReduction N (Fin.append v₁ v₂) = Fin.append (modReduction N v₁) (modReduction N v₂) := by
  ext k
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k
  · simp [modReduction]
  · simp [modReduction]

/-- Energy-shell antidiagonal partition for pairs `(v₁, v₂)`
(`\label{lem:wts-antidiagonal-shell}`). -/
theorem add_eq_iff_mem_antidiagonal {r₁ r₂ : ℕ}
    (Q₁ : (Fin r₁ → ℤ) → ℕ) (Q₂ : (Fin r₂ → ℤ) → ℕ)
    (v₁ : Fin r₁ → ℤ) (v₂ : Fin r₂ → ℤ) (m : ℕ) :
    Q₁ v₁ + Q₂ v₂ = m ↔ ∃ p ∈ Finset.antidiagonal m, Q₁ v₁ = p.1 ∧ Q₂ v₂ = p.2 := by
  constructor
  · exact fun hm ↦ ⟨(Q₁ v₁, Q₂ v₂), Finset.mem_antidiagonal.mpr hm, rfl, rfl⟩
  · rintro ⟨⟨m₁, m₂⟩, hp, h₁, h₂⟩
    rw [h₁, h₂]
    exact Finset.mem_antidiagonal.mp hp

/-- Energy-shell antidiagonal partition on `Fin (r₁ + r₂) → ℤ`
(`\label{lem:wts-antidiagonal-shell}`). -/
theorem orthSum_eq_iff_antidiagonal {r₁ r₂ : ℕ}
    (Q₁ : (Fin r₁ → ℤ) → ℕ) (Q₂ : (Fin r₂ → ℤ) → ℕ)
    (v : Fin (r₁ + r₂) → ℤ) (m : ℕ) :
    orthSum Q₁ Q₂ v = m ↔
      ∃ p ∈ Finset.antidiagonal m,
        Q₁ (fun i ↦ v (Fin.castAdd r₂ i)) = p.1 ∧ Q₂ (fun j ↦ v (Fin.natAdd r₁ j)) = p.2 :=
  add_eq_iff_mem_antidiagonal Q₁ Q₂ _ _ m

private lemma pairwiseDisjoint_antidiagonal_prod_shells {r₁ r₂ : ℕ}
    (Q₁ : (Fin r₁ → ℤ) → ℕ) (hQ₁ : IsCoerciveLatticeNorm Q₁)
    (Q₂ : (Fin r₂ → ℤ) → ℕ) (hQ₂ : IsCoerciveLatticeNorm Q₂) (m : ℕ) :
    Set.PairwiseDisjoint (Finset.antidiagonal m : Set (ℕ × ℕ))
      (fun p ↦ energyShellFinset Q₁ hQ₁ p.1 ×ˢ energyShellFinset Q₂ hQ₂ p.2) := by
  intro p _ q _ hpq
  change Disjoint (energyShellFinset Q₁ hQ₁ p.1 ×ˢ energyShellFinset Q₂ hQ₂ p.2)
    (energyShellFinset Q₁ hQ₁ q.1 ×ˢ energyShellFinset Q₂ hQ₂ q.2)
  rw [Finset.disjoint_left]
  intro vp hvp hvq
  rw [Finset.mem_product, mem_energyShellFinset_iff, mem_energyShellFinset_iff] at hvp hvq
  apply hpq
  ext
  · exact hvp.1.symm.trans hvq.1
  · exact hvp.2.symm.trans hvq.2

/-- Exact Finset decomposition of `energyShellFinset (orthSum Q₁ Q₂)` along `Finset.antidiagonal`
(`\label{lem:wts-antidiagonal-shell}`). -/
theorem energyShellFinset_orthSum {r₁ r₂ : ℕ}
    (Q₁ : (Fin r₁ → ℤ) → ℕ) (hQ₁ : IsCoerciveLatticeNorm Q₁)
    (Q₂ : (Fin r₂ → ℤ) → ℕ) (hQ₂ : IsCoerciveLatticeNorm Q₂) (m : ℕ) :
    energyShellFinset (orthSum Q₁ Q₂) (isCoerciveLatticeNorm_orthSum hQ₁ hQ₂) m =
      ((Finset.antidiagonal m).biUnion
        (fun p ↦ energyShellFinset Q₁ hQ₁ p.1 ×ˢ energyShellFinset Q₂ hQ₂ p.2)).map
          (Fin.appendEquiv r₁ r₂).toEmbedding := by
  ext v
  rw [Finset.mem_map_equiv, Finset.mem_biUnion, mem_energyShellFinset_iff,
    orthSum_eq_iff_antidiagonal]
  refine exists_congr (fun p ↦ and_congr_right (fun _ ↦ ?_))
  rw [Finset.mem_product, mem_energyShellFinset_iff, mem_energyShellFinset_iff]
  rfl

/-- Cauchy convolution of shell cardinalities under `orthSum`
(`\label{lem:wts-antidiagonal-shell}`). -/
theorem card_energyShellFinset_orthSum {r₁ r₂ : ℕ}
    (Q₁ : (Fin r₁ → ℤ) → ℕ) (hQ₁ : IsCoerciveLatticeNorm Q₁)
    (Q₂ : (Fin r₂ → ℤ) → ℕ) (hQ₂ : IsCoerciveLatticeNorm Q₂) (m : ℕ) :
    (energyShellFinset (orthSum Q₁ Q₂) (isCoerciveLatticeNorm_orthSum hQ₁ hQ₂) m).card =
      ∑ p ∈ Finset.antidiagonal m,
        (energyShellFinset Q₁ hQ₁ p.1).card * (energyShellFinset Q₂ hQ₂ p.2).card := by
  rw [energyShellFinset_orthSum Q₁ hQ₁ Q₂ hQ₂ m, Finset.card_map,
    Finset.card_biUnion (pairwiseDisjoint_antidiagonal_prod_shells Q₁ hQ₁ Q₂ hQ₂ m)]
  exact Finset.sum_congr rfl (fun _ _ ↦ Finset.card_product _ _)

/-- Coefficientwise Cauchy convolution for `weilThetaSeries` on `orthSum`
(`\label{thm:wts-orthsum-mul}`). -/
theorem coeff_weilThetaSeries_orthSum {r₁ r₂ N : ℕ} {R : Type*} [CommRing R]
    (Q₁ : (Fin r₁ → ℤ) → ℕ) (hQ₁ : IsCoerciveLatticeNorm Q₁)
    (Q₂ : (Fin r₂ → ℤ) → ℕ) (hQ₂ : IsCoerciveLatticeNorm Q₂)
    (φ₁ : (Fin r₁ → ZMod N) → R) (φ₂ : (Fin r₂ → ZMod N) → R) (m : ℕ) :
    PowerSeries.coeff m
        (weilThetaSeries (orthSum Q₁ Q₂) (isCoerciveLatticeNorm_orthSum hQ₁ hQ₂) N
          (tensorSchwartz φ₁ φ₂)) =
      ∑ p ∈ Finset.antidiagonal m,
        PowerSeries.coeff p.1 (weilThetaSeries Q₁ hQ₁ N φ₁) *
          PowerSeries.coeff p.2 (weilThetaSeries Q₂ hQ₂ N φ₂) := by
  rw [coeff_weilThetaSeries, energyShellFinset_orthSum Q₁ hQ₁ Q₂ hQ₂ m, Finset.sum_map,
    Finset.sum_biUnion (pairwiseDisjoint_antidiagonal_prod_shells Q₁ hQ₁ Q₂ hQ₂ m)]
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  rw [coeff_weilThetaSeries, coeff_weilThetaSeries, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl (fun vp _ ↦ ?_)
  change tensorSchwartz φ₁ φ₂ (modReduction N (Fin.append vp.1 vp.2)) =
    φ₁ (modReduction N vp.1) * φ₂ (modReduction N vp.2)
  rw [modReduction_append, tensorSchwartz_apply_append]

/-- **Formal Weil Theta Orthogonal Direct-Sum Factorization Theorem**
(`\label{thm:wts-orthsum-mul}`). -/
theorem weilThetaSeries_orthSum_eq_mul {r₁ r₂ N : ℕ} {R : Type*} [CommRing R]
    (Q₁ : (Fin r₁ → ℤ) → ℕ) (hQ₁ : IsCoerciveLatticeNorm Q₁)
    (Q₂ : (Fin r₂ → ℤ) → ℕ) (hQ₂ : IsCoerciveLatticeNorm Q₂)
    (φ₁ : (Fin r₁ → ZMod N) → R) (φ₂ : (Fin r₂ → ZMod N) → R) :
    weilThetaSeries (orthSum Q₁ Q₂) (isCoerciveLatticeNorm_orthSum hQ₁ hQ₂) N
        (tensorSchwartz φ₁ φ₂) =
      weilThetaSeries Q₁ hQ₁ N φ₁ * weilThetaSeries Q₂ hQ₂ N φ₂ := by
  ext m
  rw [PowerSeries.coeff_mul, coeff_weilThetaSeries_orthSum]

/-! ### 5. Multivariate Matrix-Index Hermitian Theta Series in `MvPowerSeries (Fin a × Fin b) R` -/

/-- Total energy `∑ s, (E v) s` of `E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)`
(`\label{def:wts-multi-theta}`). -/
def totalMultiEnergy {a b r : ℕ} (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ))
    (v : Fin r → ℤ) : ℕ :=
  (E v).sum (fun _ k ↦ k)

/-- Definitional characterization of `totalMultiEnergy` (`\label{def:wts-multi-theta}`). -/
theorem totalMultiEnergy_def {a b r : ℕ} (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ))
    (v : Fin r → ℤ) : totalMultiEnergy E v = (E v).sum (fun _ k ↦ k) := rfl

private lemma finsupp_nat_sum_eq_zero_iff {σ : Type*} (μ : σ →₀ ℕ) :
    (μ.sum fun _ k ↦ k) = 0 ↔ μ = 0 := by
  rw [Finsupp.sum, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext s
    by_contra hs
    exact hs (h s (Finsupp.mem_support_iff.mpr hs))
  · rintro rfl _ _
    rfl

/-- Coercive matrix-indexed multi-exponent predicate (`\label{def:wts-multi-theta}`). -/
def IsCoerciveMultiExponent {a b r : ℕ}
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) : Prop :=
  E 0 = 0 ∧ (∀ v, E (-v) = E v) ∧
    ∀ (v : Fin r → ℤ) (k : Fin r), (v k).natAbs ^ 2 ≤ totalMultiEnergy E v

/-- Definitional characterization of `IsCoerciveMultiExponent` (`\label{def:wts-multi-theta}`). -/
theorem isCoerciveMultiExponent_def {a b r : ℕ}
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) :
    IsCoerciveMultiExponent E ↔
      E 0 = 0 ∧ (∀ v, E (-v) = E v) ∧
        ∀ (v : Fin r → ℤ) (k : Fin r), (v k).natAbs ^ 2 ≤ totalMultiEnergy E v :=
  Iff.rfl

/-- Zero-vector evaluation `E 0 = 0` (`\label{def:wts-multi-theta}`). -/
theorem IsCoerciveMultiExponent.map_zero {a b r : ℕ}
    {E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)} (hE : IsCoerciveMultiExponent E) : E 0 = 0 := hE.1

/-- Evenness `E (-v) = E v` (`\label{def:wts-multi-theta}`). -/
theorem IsCoerciveMultiExponent.map_neg {a b r : ℕ}
    {E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)} (hE : IsCoerciveMultiExponent E)
    (v : Fin r → ℤ) : E (-v) = E v := hE.2.1 v

/-- `totalMultiEnergy E` is a coercive lattice norm (`\label{thm:wts-multi-theta-props}`). -/
theorem IsCoerciveMultiExponent.isCoerciveLatticeNorm_total {a b r : ℕ}
    {E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)} (hE : IsCoerciveMultiExponent E) :
    IsCoerciveLatticeNorm (totalMultiEnergy E) := by
  refine ⟨?_, ?_, hE.2.2⟩
  · rw [totalMultiEnergy, hE.map_zero, Finsupp.sum_zero_index]
  · intro v
    rw [totalMultiEnergy, totalMultiEnergy, hE.map_neg]

/-- Zero-fiber characterization `E v = 0 ↔ v = 0` (`\label{thm:wts-multi-theta-props}`). -/
theorem IsCoerciveMultiExponent.eq_zero_iff {a b r : ℕ}
    {E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)} (hE : IsCoerciveMultiExponent E)
    {v : Fin r → ℤ} : E v = 0 ↔ v = 0 := by
  rw [← finsupp_nat_sum_eq_zero_iff, ← totalMultiEnergy_def,
    hE.isCoerciveLatticeNorm_total.eq_zero_iff]

/-- Canonical finite multi-energy shell `{v : Fin r → ℤ | E v = μ}`
(`\label{def:wts-multi-theta}`). -/
noncomputable def multiEnergyShellFinset {a b r : ℕ}
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) (hE : IsCoerciveMultiExponent E)
    (μ : (Fin a × Fin b) →₀ ℕ) : Finset (Fin r → ℤ) :=
  (energyShellFinset (totalMultiEnergy E) hE.isCoerciveLatticeNorm_total
    (μ.sum fun _ k ↦ k)).filter (fun v ↦ E v = μ)

/-- Definitional characterization of `multiEnergyShellFinset` (`\label{def:wts-multi-theta}`). -/
theorem multiEnergyShellFinset_def {a b r : ℕ}
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) (hE : IsCoerciveMultiExponent E)
    (μ : (Fin a × Fin b) →₀ ℕ) :
    multiEnergyShellFinset E hE μ =
      (energyShellFinset (totalMultiEnergy E) hE.isCoerciveLatticeNorm_total
        (μ.sum fun _ k ↦ k)).filter (fun v ↦ E v = μ) := rfl

/-- Exact membership `v ∈ multiEnergyShellFinset E hE μ ↔ E v = μ`
(`\label{thm:wts-multi-theta-props}`). -/
theorem mem_multiEnergyShellFinset_iff {a b r : ℕ}
    {E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)} (hE : IsCoerciveMultiExponent E)
    {μ : (Fin a × Fin b) →₀ ℕ} {v : Fin r → ℤ} :
    v ∈ multiEnergyShellFinset E hE μ ↔ E v = μ := by
  rw [multiEnergyShellFinset, Finset.mem_filter, mem_energyShellFinset_iff]
  exact ⟨And.right, fun hv ↦ ⟨by rw [totalMultiEnergy, hv], hv⟩⟩

/-- Zero multi-index shell equals `{0}` (`\label{thm:wts-multi-theta-props}`). -/
@[scoped simp] theorem multiEnergyShellFinset_zero {a b r : ℕ}
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) (hE : IsCoerciveMultiExponent E) :
    multiEnergyShellFinset E hE 0 = {0} := by
  ext v
  rw [mem_multiEnergyShellFinset_iff, Finset.mem_singleton, hE.eq_zero_iff]

private lemma neg_mem_multiEnergyShellFinset_iff {a b r : ℕ}
    {E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)} (hE : IsCoerciveMultiExponent E)
    {μ : (Fin a × Fin b) →₀ ℕ} {v : Fin r → ℤ} :
    -v ∈ multiEnergyShellFinset E hE μ ↔ v ∈ multiEnergyShellFinset E hE μ := by
  rw [mem_multiEnergyShellFinset_iff, mem_multiEnergyShellFinset_iff, hE.map_neg]

/-- Formal multivariate Hermitian theta series in `MvPowerSeries (Fin a × Fin b) R`
(`\label{def:wts-multi-theta}`). -/
noncomputable def hermitianMultiTheta {a b r : ℕ} {R : Type*} [CommRing R]
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) (hE : IsCoerciveMultiExponent E)
    (N : ℕ) (φ : (Fin r → ZMod N) → R) : MvPowerSeries (Fin a × Fin b) R :=
  fun μ ↦ ∑ v ∈ multiEnergyShellFinset E hE μ, φ (modReduction N v)

/-- Definitional characterization of `hermitianMultiTheta` (`\label{def:wts-multi-theta}`). -/
theorem hermitianMultiTheta_def {a b r : ℕ} {R : Type*} [CommRing R]
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) (hE : IsCoerciveMultiExponent E)
    (N : ℕ) (φ : (Fin r → ZMod N) → R) (μ : (Fin a × Fin b) →₀ ℕ) :
    hermitianMultiTheta E hE N φ μ = ∑ v ∈ multiEnergyShellFinset E hE μ, φ (modReduction N v) :=
  rfl

/-- Multi-index `μ` coefficient of `hermitianMultiTheta` (`\label{thm:wts-multi-theta-props}`). -/
theorem coeff_hermitianMultiTheta {a b r : ℕ} {R : Type*} [CommRing R]
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) (hE : IsCoerciveMultiExponent E)
    (N : ℕ) (φ : (Fin r → ZMod N) → R) (μ : (Fin a × Fin b) →₀ ℕ) :
    MvPowerSeries.coeff μ (hermitianMultiTheta E hE N φ) =
      ∑ v ∈ multiEnergyShellFinset E hE μ, φ (modReduction N v) := rfl

/-- Constant term of `hermitianMultiTheta` equals `φ 0` (`\label{thm:wts-multi-theta-props}`). -/
theorem constantCoeff_hermitianMultiTheta {a b r : ℕ} {R : Type*} [CommRing R]
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) (hE : IsCoerciveMultiExponent E)
    (N : ℕ) (φ : (Fin r → ZMod N) → R) :
    MvPowerSeries.constantCoeff (hermitianMultiTheta E hE N φ) = φ 0 := by
  change MvPowerSeries.coeff 0 (hermitianMultiTheta E hE N φ) = φ 0
  rw [coeff_hermitianMultiTheta, multiEnergyShellFinset_zero, Finset.sum_singleton,
    modReduction_zero]

/-- `hermitianMultiTheta` at `0` vanishes (`\label{def:wts-multi-theta}`). -/
@[scoped simp] theorem hermitianMultiTheta_zero {a b r : ℕ} {R : Type*} [CommRing R]
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) (hE : IsCoerciveMultiExponent E) (N : ℕ) :
    hermitianMultiTheta E hE N (0 : (Fin r → ZMod N) → R) = 0 :=
  MvPowerSeries.ext fun _ ↦ by simp [coeff_hermitianMultiTheta]

/-- Additivity of `hermitianMultiTheta` in `φ` (`\label{thm:wts-multi-theta-props}`). -/
theorem hermitianMultiTheta_add {a b r : ℕ} {R : Type*} [CommRing R]
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) (hE : IsCoerciveMultiExponent E) (N : ℕ)
    (φ ψ : (Fin r → ZMod N) → R) :
    hermitianMultiTheta E hE N (φ + ψ) =
      hermitianMultiTheta E hE N φ + hermitianMultiTheta E hE N ψ :=
  MvPowerSeries.ext fun _ ↦ by simp [coeff_hermitianMultiTheta, Finset.sum_add_distrib]

/-- `R`-scalar linearity of `hermitianMultiTheta` in `φ` (`\label{thm:wts-multi-theta-props}`). -/
theorem hermitianMultiTheta_smul {a b r : ℕ} {R : Type*} [CommRing R]
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) (hE : IsCoerciveMultiExponent E) (N : ℕ)
    (c : R) (φ : (Fin r → ZMod N) → R) :
    hermitianMultiTheta E hE N (c • φ) = c • hermitianMultiTheta E hE N φ :=
  MvPowerSeries.ext fun _ ↦ by simp [coeff_hermitianMultiTheta, Finset.mul_sum]

/-- `R`-linear map bundling `hermitianMultiTheta` (`\label{def:wts-multi-theta}`). -/
noncomputable def hermitianMultiThetaLinearMap {a b r : ℕ} (R : Type*) [CommRing R]
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) (hE : IsCoerciveMultiExponent E) (N : ℕ) :
    ((Fin r → ZMod N) → R) →ₗ[R] MvPowerSeries (Fin a × Fin b) R where
  toFun := hermitianMultiTheta E hE N
  map_add' := hermitianMultiTheta_add E hE N
  map_smul' c φ := by simpa using hermitianMultiTheta_smul E hE N c φ

/-- Evaluation of `hermitianMultiThetaLinearMap` (`\label{def:wts-multi-theta}`). -/
@[scoped simp] theorem hermitianMultiThetaLinearMap_apply {a b r : ℕ} {R : Type*} [CommRing R]
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) (hE : IsCoerciveMultiExponent E) (N : ℕ)
    (φ : (Fin r → ZMod N) → R) :
    hermitianMultiThetaLinearMap R E hE N φ = hermitianMultiTheta E hE N φ := rfl

/-- Parity vanishing of `hermitianMultiTheta` (`\label{thm:wts-multi-theta-props}`). -/
theorem hermitianMultiTheta_eq_zero_of_odd_of_map_zero {a b r : ℕ} {R : Type*} [CommRing R]
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) (hE : IsCoerciveMultiExponent E) (N : ℕ)
    {φ : (Fin r → ZMod N) → R} (hodd : ∀ x : Fin r → ZMod N, φ (-x) = -φ x) (h0 : φ 0 = 0) :
    hermitianMultiTheta E hE N φ = 0 := by
  ext μ
  rw [map_zero, coeff_hermitianMultiTheta]
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [multiEnergyShellFinset_zero, Finset.sum_singleton, modReduction_zero, h0]
  · refine sum_eq_zero_of_neg_closed_of_zero_not_mem (multiEnergyShellFinset E hE μ) ?_ ?_ _ ?_
    · rw [mem_multiEnergyShellFinset_iff, hE.map_zero]
      exact hμ.symm
    · exact fun _ ↦ neg_mem_multiEnergyShellFinset_iff hE
    · intro v
      rw [modReduction_neg, hodd]

/-- Level-refinement invariance of `hermitianMultiTheta` (`\label{thm:wts-multi-theta-props}`). -/
theorem hermitianMultiTheta_levelRefinement {a b r : ℕ} {R : Type*} [CommRing R]
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) (hE : IsCoerciveMultiExponent E)
    {N₁ N₂ : ℕ} (hdiv : N₁ ∣ N₂) (φ : (Fin r → ZMod N₁) → R) :
    hermitianMultiTheta E hE N₂ (φ ∘ levelProjection hdiv) = hermitianMultiTheta E hE N₁ φ := by
  ext μ
  rw [coeff_hermitianMultiTheta, coeff_hermitianMultiTheta]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  change φ (levelProjection hdiv (modReduction N₂ v)) = φ (modReduction N₁ v)
  rw [levelProjection_modReduction]

/-- Entrywise square multi-exponent on `Fin (a * b) → ℤ` (`\label{def:wts-multi-theta}`). -/
noncomputable def matrixEntryMultiExponent (a b : ℕ) (v : Fin (a * b) → ℤ) :
    (Fin a × Fin b) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun p : Fin a × Fin b ↦ (v (finProdFinEquiv p)).natAbs ^ 2)

private lemma totalMultiEnergy_matrixEntry (a b : ℕ) (v : Fin (a * b) → ℤ) :
    totalMultiEnergy (matrixEntryMultiExponent a b) v = stdLatticeNorm (a * b) v := by
  rw [totalMultiEnergy, matrixEntryMultiExponent, Finsupp.equivFunOnFinite_symm_sum,
    stdLatticeNorm_def]
  exact Equiv.sum_comp finProdFinEquiv (fun k : Fin (a * b) ↦ (v k).natAbs ^ 2)

/-- Coercivity of `matrixEntryMultiExponent a b` (`\label{thm:wts-multi-theta-props}`). -/
theorem isCoerciveMultiExponent_matrixEntry (a b : ℕ) :
    IsCoerciveMultiExponent (matrixEntryMultiExponent a b) := by
  refine ⟨Finsupp.ext fun _ ↦ by simp [matrixEntryMultiExponent],
    fun _ ↦ Finsupp.ext fun _ ↦ by simp [matrixEntryMultiExponent], fun v k ↦ ?_⟩
  rw [totalMultiEnergy_matrixEntry]
  exact (isCoerciveLatticeNorm_stdLatticeNorm (a * b)).natAbs_sq_le v k

/-- Imaginary-quadratic Hermitian matrix multi-exponent (`\label{def:wts-multi-theta}`). -/
noncomputable def hermitianMatrixMultiExponent (a b D : ℕ)
    (v : Fin (a * b + a * b) → ℤ) : (Fin a × Fin b) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun p : Fin a × Fin b ↦
    (v (Fin.castAdd (a * b) (finProdFinEquiv p))).natAbs ^ 2 +
      D * (v (Fin.natAdd (a * b) (finProdFinEquiv p))).natAbs ^ 2)

private lemma totalMultiEnergy_hermitianMatrix (a b D : ℕ) (v : Fin (a * b + a * b) → ℤ) :
    totalMultiEnergy (hermitianMatrixMultiExponent a b D) v =
      orthSum (stdLatticeNorm (a * b)) (diagLatticeNorm (fun _ ↦ D)) v := by
  rw [totalMultiEnergy, hermitianMatrixMultiExponent, Finsupp.equivFunOnFinite_symm_sum,
    Finset.sum_add_distrib, orthSum, stdLatticeNorm_def, diagLatticeNorm_def]
  have h₁ := Equiv.sum_comp finProdFinEquiv
    (fun i : Fin (a * b) ↦ (v (Fin.castAdd (a * b) i)).natAbs ^ 2)
  have h₂ := Equiv.sum_comp finProdFinEquiv
    (fun j : Fin (a * b) ↦ D * (v (Fin.natAdd (a * b) j)).natAbs ^ 2)
  rw [h₁, h₂]

/-- Coercivity of `hermitianMatrixMultiExponent a b D` (`\label{thm:wts-multi-theta-props}`). -/
theorem isCoerciveMultiExponent_hermitianMatrix (a b : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    IsCoerciveMultiExponent (hermitianMatrixMultiExponent a b D) := by
  refine ⟨Finsupp.ext fun _ ↦ by simp [hermitianMatrixMultiExponent],
    fun _ ↦ Finsupp.ext fun _ ↦ by simp [hermitianMatrixMultiExponent], fun v k ↦ ?_⟩
  rw [totalMultiEnergy_hermitianMatrix]
  exact (isCoerciveLatticeNorm_orthSum (isCoerciveLatticeNorm_stdLatticeNorm (a * b))
    (isCoerciveLatticeNorm_diagLatticeNorm (fun _ : Fin (a * b) ↦ hD))).natAbs_sq_le v k

/-- Multi-indices `μ` of total degree `m` (`\label{thm:wts-multi-theta-props}`). -/
noncomputable def multiDegreeShellFinset (a b m : ℕ) : Finset ((Fin a × Fin b) →₀ ℕ) :=
  ((Fintype.piFinset (fun _ : Fin a × Fin b ↦ Finset.range (m + 1))).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter (fun μ ↦ (μ.sum fun _ k ↦ k) = m)

/-- Membership in `multiDegreeShellFinset a b m` (`\label{thm:wts-multi-theta-props}`). -/
theorem mem_multiDegreeShellFinset_iff {a b m : ℕ} {μ : (Fin a × Fin b) →₀ ℕ} :
    μ ∈ multiDegreeShellFinset a b m ↔ (μ.sum fun _ k ↦ k) = m := by
  rw [multiDegreeShellFinset, Finset.mem_filter]
  refine ⟨And.right, fun hsum ↦ ⟨?_, hsum⟩⟩
  rw [Finset.mem_map_equiv]
  change Finsupp.equivFunOnFinite μ ∈
    Fintype.piFinset (fun _ : Fin a × Fin b ↦ Finset.range (m + 1))
  rw [Fintype.mem_piFinset]
  intro p
  rw [Finset.mem_range]
  have hp_le : μ p ≤ μ.sum (fun _ k ↦ k) := by
    by_cases hp0 : μ p = 0
    · simp [hp0]
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hp0)
  exact Nat.lt_succ_of_le (hp_le.trans (le_of_eq hsum))

/-- Summing `hermitianMultiTheta` coefficients over `multiDegreeShellFinset a b m` recovers
the `m`-th coefficient of `weilThetaSeries (totalMultiEnergy E)`
(`\label{thm:wts-multi-theta-props}`). -/
theorem totalDegreeCollapse_hermitianMultiTheta {a b r : ℕ} {R : Type*} [CommRing R]
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) (hE : IsCoerciveMultiExponent E)
    (N : ℕ) (φ : (Fin r → ZMod N) → R) (m : ℕ) :
    ∑ μ ∈ multiDegreeShellFinset a b m,
        MvPowerSeries.coeff μ (hermitianMultiTheta E hE N φ) =
      PowerSeries.coeff m
        (weilThetaSeries (totalMultiEnergy E) hE.isCoerciveLatticeNorm_total N φ) := by
  classical
  have hdisj :
      Set.PairwiseDisjoint (multiDegreeShellFinset a b m : Set ((Fin a × Fin b) →₀ ℕ))
        (multiEnergyShellFinset E hE) := by
    intro μ₁ _ μ₂ _ hne
    change Disjoint (multiEnergyShellFinset E hE μ₁) (multiEnergyShellFinset E hE μ₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [mem_multiEnergyShellFinset_iff] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)
  have hpart :
      (multiDegreeShellFinset a b m).biUnion (multiEnergyShellFinset E hE) =
        energyShellFinset (totalMultiEnergy E) hE.isCoerciveLatticeNorm_total m := by
    ext v
    rw [Finset.mem_biUnion, mem_energyShellFinset_iff]
    constructor
    · rintro ⟨μ, hμ, hv⟩
      rw [mem_multiDegreeShellFinset_iff] at hμ
      rw [mem_multiEnergyShellFinset_iff] at hv
      rw [totalMultiEnergy, hv, hμ]
    · exact fun hv ↦ ⟨E v, mem_multiDegreeShellFinset_iff.mpr hv,
        (mem_multiEnergyShellFinset_iff hE).mpr rfl⟩
  rw [coeff_weilThetaSeries, ← hpart, Finset.sum_biUnion hdisj]
  rfl

/-! ### 6. Concrete Representation Witnesses and Indefinite Hyperbolic Obstruction -/

/-- Binary Gaussian norm `Q_{1,1}(x, y)` (`\label{prop:wts-concrete-shells}`). -/
def sumTwoSqNorm (v : Fin 2 → ℤ) : ℕ := (v 0).natAbs ^ 2 + (v 1).natAbs ^ 2

/-- Evaluation of `sumTwoSqNorm` (`\label{prop:wts-concrete-shells}`). -/
@[scoped simp] theorem sumTwoSqNorm_apply (v : Fin 2 → ℤ) :
    sumTwoSqNorm v = (v 0).natAbs ^ 2 + (v 1).natAbs ^ 2 := rfl

/-- Coercivity of `sumTwoSqNorm` (`\label{prop:wts-concrete-shells}`). -/
theorem isCoerciveLatticeNorm_sumTwoSqNorm : IsCoerciveLatticeNorm sumTwoSqNorm := by
  have heq : sumTwoSqNorm = imagQuadLatticeNorm 1 := funext fun _ ↦ by
    simp [sumTwoSqNorm, imagQuadLatticeNorm]
  rw [heq]
  exact isCoerciveLatticeNorm_imagQuadLatticeNorm le_rfl

/-- `card (shell 0) = 1` for `sumTwoSqNorm` (`\label{prop:wts-concrete-shells}`). -/
theorem card_energyShellFinset_sumTwoSqNorm_zero :
    (energyShellFinset sumTwoSqNorm isCoerciveLatticeNorm_sumTwoSqNorm 0).card = 1 := by
  rw [energyShellFinset_zero, Finset.card_singleton]

private lemma vec2_eq_iff (u v : Fin 2 → ℤ) : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  refine ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma natAbs_sq_add_natAbs_sq_eq_one_iff (x y : ℤ) :
    x.natAbs ^ 2 + y.natAbs ^ 2 = 1 ↔
      (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hx_le : x.natAbs ≤ 1 := by nlinarith [show x.natAbs ^ 2 ≤ 1 by omega]
    have hy_le : y.natAbs ≤ 1 := by nlinarith [show y.natAbs ^ 2 ≤ 1 by omega]
    have hsq : x ^ 2 + y ^ 2 = 1 := by
      have hcast : ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) = 1 := by exact_mod_cast h
      simpa [Int.natCast_natAbs, sq_abs] using hcast
    rcases (by omega : x = -1 ∨ x = 0 ∨ x = 1) with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl, by nlinarith⟩)
    · rcases (by omega : y = -1 ∨ y = 0 ∨ y = 1) with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact (by norm_num at hsq : False).elim
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inl ⟨rfl, by nlinarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · norm_num
    · norm_num
    · norm_num
    · norm_num

/-- Unit energy shell of `sumTwoSqNorm` (`\label{prop:wts-concrete-shells}`). -/
theorem energyShellFinset_sumTwoSqNorm_one :
    energyShellFinset sumTwoSqNorm isCoerciveLatticeNorm_sumTwoSqNorm 1 =
      {![1, 0], ![-1, 0], ![0, 1], ![0, -1]} := by
  ext v
  rw [mem_energyShellFinset_iff, sumTwoSqNorm_apply, natAbs_sq_add_natAbs_sq_eq_one_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, vec2_eq_iff, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Exact representation count `card (shell 1) = 4` (`\label{prop:wts-concrete-shells}`). -/
theorem card_energyShellFinset_sumTwoSqNorm_one :
    (energyShellFinset sumTwoSqNorm isCoerciveLatticeNorm_sumTwoSqNorm 1).card = 4 := by
  rw [energyShellFinset_sumTwoSqNorm_one]
  decide

/-- Nonvanishing of the Gaussian Weil theta series (`\label{prop:wts-concrete-shells}`). -/
theorem weilThetaSeries_sumTwoSqNorm_ne_zero :
    weilThetaSeries sumTwoSqNorm isCoerciveLatticeNorm_sumTwoSqNorm 1
        (fun _ : Fin 2 → ZMod 1 ↦ (1 : ℤ)) ≠ 0 := by
  intro hzero
  have h1 := congr_arg (PowerSeries.coeff 1) hzero
  rw [coeff_weilThetaSeries, map_zero, Finset.sum_const,
    card_energyShellFinset_sumTwoSqNorm_one] at h1
  norm_num at h1

/-- Imaginary-quadratic norm `Q_{1,3}(x, y)` (`\label{prop:wts-concrete-shells}`). -/
def normOneThree (v : Fin 2 → ℤ) : ℕ := (v 0).natAbs ^ 2 + 3 * (v 1).natAbs ^ 2

/-- Evaluation of `normOneThree` (`\label{prop:wts-concrete-shells}`). -/
@[scoped simp] theorem normOneThree_apply (v : Fin 2 → ℤ) :
    normOneThree v = (v 0).natAbs ^ 2 + 3 * (v 1).natAbs ^ 2 := rfl

/-- Coercivity of `normOneThree` (`\label{prop:wts-concrete-shells}`). -/
theorem isCoerciveLatticeNorm_normOneThree : IsCoerciveLatticeNorm normOneThree :=
  isCoerciveLatticeNorm_imagQuadLatticeNorm (by decide : 1 ≤ 3)

/-- `card (shell 0) = 1` for `normOneThree` (`\label{prop:wts-concrete-shells}`). -/
theorem card_energyShellFinset_normOneThree_zero :
    (energyShellFinset normOneThree isCoerciveLatticeNorm_normOneThree 0).card = 1 := by
  rw [energyShellFinset_zero, Finset.card_singleton]

private lemma natAbs_sq_add_three_mul_sq_eq_one_iff (x y : ℤ) :
    x.natAbs ^ 2 + 3 * y.natAbs ^ 2 = 1 ↔ (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hy0 : y = 0 := Int.natAbs_eq_zero.mp (sq_eq_zero_iff.mp (by omega : y.natAbs ^ 2 = 0))
    subst hy0
    have hx_le : x.natAbs ≤ 1 := by nlinarith [show x.natAbs ^ 2 ≤ 1 by omega]
    have hsq : x ^ 2 = 1 := by
      have hcast : ((x.natAbs ^ 2 + 3 * (0 : ℤ).natAbs ^ 2 : ℕ) : ℤ) = 1 := by exact_mod_cast h
      simpa [Int.natCast_natAbs, sq_abs] using hcast
    rcases (by omega : x = -1 ∨ x = 0 ∨ x = 1) with rfl | rfl | rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (by norm_num at hsq : False).elim
    · exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · norm_num
    · norm_num

/-- Unit energy shell of `normOneThree` (`\label{prop:wts-concrete-shells}`). -/
theorem energyShellFinset_normOneThree_one :
    energyShellFinset normOneThree isCoerciveLatticeNorm_normOneThree 1 = {![1, 0], ![-1, 0]} := by
  ext v
  rw [mem_energyShellFinset_iff, normOneThree_apply, natAbs_sq_add_three_mul_sq_eq_one_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, vec2_eq_iff, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Exact representation count `card (shell 1) = 2` (`\label{prop:wts-concrete-shells}`). -/
theorem card_energyShellFinset_normOneThree_one :
    (energyShellFinset normOneThree isCoerciveLatticeNorm_normOneThree 1).card = 2 := by
  rw [energyShellFinset_normOneThree_one]
  decide

/-- Indefinite split hyperbolic form `(v 0)^2 - (v 1)^2` (`\label{thm:wts-hyperbolic-infinite}`). -/
def hyperbolicSplitForm (v : Fin 2 → ℤ) : ℤ := (v 0) ^ 2 - (v 1) ^ 2

/-- Evaluation of `hyperbolicSplitForm` (`\label{thm:wts-hyperbolic-infinite}`). -/
@[scoped simp] theorem hyperbolicSplitForm_apply (v : Fin 2 → ℤ) :
    hyperbolicSplitForm v = (v 0) ^ 2 - (v 1) ^ 2 := rfl

/-- Isotropic diagonal embedding `k ↦ ![k, k]` (`\label{thm:wts-hyperbolic-infinite}`). -/
def isotropicDiagEmbed (k : ℤ) : Fin 2 → ℤ := ![k, k]

/-- First coordinate of `isotropicDiagEmbed k` (`\label{thm:wts-hyperbolic-infinite}`). -/
@[scoped simp] theorem isotropicDiagEmbed_apply_zero (k : ℤ) : isotropicDiagEmbed k 0 = k := rfl

/-- Second coordinate of `isotropicDiagEmbed k` (`\label{thm:wts-hyperbolic-infinite}`). -/
@[scoped simp] theorem isotropicDiagEmbed_apply_one (k : ℤ) : isotropicDiagEmbed k 1 = k := rfl

/-- Injectivity of `isotropicDiagEmbed` (`\label{thm:wts-hyperbolic-infinite}`). -/
theorem isotropicDiagEmbed_injective : Function.Injective isotropicDiagEmbed :=
  fun _ _ hk ↦ congr_fun hk 0

/-- Every `![k, k]` lies in the zero fiber of `hyperbolicSplitForm`
(`\label{thm:wts-hyperbolic-infinite}`). -/
@[scoped simp] theorem hyperbolicSplitForm_isotropicDiagEmbed (k : ℤ) :
    hyperbolicSplitForm (isotropicDiagEmbed k) = 0 := by
  simp [hyperbolicSplitForm, isotropicDiagEmbed]

/-- **Indefinite Hyperbolic Zero-Fiber Infinitude**: `{v : Fin 2 → ℤ | hyperbolicSplitForm v = 0}`
is `Set.Infinite`, proving that positive definiteness is indispensable for finite formal theta
series coefficients (`\label{thm:wts-hyperbolic-infinite}`). -/
theorem infinite_zero_fiber_hyperbolic :
    {v : Fin 2 → ℤ | hyperbolicSplitForm v = 0}.Infinite :=
  Set.infinite_of_injective_forall_mem isotropicDiagEmbed_injective
    hyperbolicSplitForm_isotropicDiagEmbed

end UnitaryShimura.SerreTateCompletion.WeilThetaSeries
