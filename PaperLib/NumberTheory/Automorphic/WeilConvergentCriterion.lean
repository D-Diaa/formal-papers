module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Combinatorial and Analytic Model of Weil's Convergence Criterion

This module formalizes the numerical invariants, parabolic exponent inequalities, geometric-series
majorants, improper power-law cusp integrals, and abstract measure-normalization identities
modeling Weil's convergence criterion for unitary dual pairs `(U(V), U(r, r))` and the convergent
range of the first-term Siegel–Weil matching.

Note that this module works with combinatorial integer parameter tuples (`WittSplitting`,
`ThetaKernelBound`, `EisensteinOrbit`) and abstract measure spaces rather than constructing
Hermitian spaces, unitary groups, adeles, or automorphic theta kernels directly.

Given parameters modeling a Hermitian dimension `m`, Witt index `r₀` (`2 * r₀ ≤ m`) with
anisotropic core dimension `m₀ = m - 2 * r₀`, dual genus `r`, and local base `q`:

1. **Number-field degree bounds and Witt parameter tuples**: positivity of `Module.finrank ℚ F`,
   inert upper-bound base `quadraticBase F p = p ^ (2 * [F : ℚ]) ≥ 4` for `p ≥ 2`, product-space
   dimension identities `dim(X × C × X) = 2 dim X + dim C`, and the 4-tuple `WittSplitting`.
2. **Parabolic root-sum and cusp-damping exponents**: the integer exponent sequence
   `unitaryRootExp W j = m - 2j + 1`, its decomposition
   `2 * (m - 2j + 1) = 2 * m₀ + 4 * (r₀ - j) + 2`, the partial sum
   `parabolicModulus W k = k * (m - k)`, and the cusp damping exponent
   `cuspDamping W k = k * (m - k - r - 1)` whose simultaneous positivity across `1 ≤ k ≤ r₀` is
   equivalent to `r₀ = 0 ∨ r + 1 < m - r₀`.
3. **Compact-space integrability, dyadic shell series, and power-law cusp integrals**:
   `MeasureTheory.Integrable` for continuous functions on compact spaces with finite Borel
   measures, bidirectional `Summable` characterization and geometric-series evaluation for
   `siegelMajorant` (`2 ≤ q`), and bidirectional `IntegrableOn` characterization on `Set.Ioi x`
   (`0 < x`) for the power-law sum `archimedeanDensity`.
4. **Shifted majorant envelopes and cutoff tail vanishing**: `ThetaKernelBound` parameter tuples
   combining a core bound with shifted geometric-series cusp tails, bidirectional summability
   equivalence, closed-form envelope sum, and convergence to the core bound as the cutoff tends to
   infinity.
5. **Rational Weil coordinates and measure-2 normalization**: rational evaluation coordinate
   `s₀ = (m - r) / 2`, abscissa `r / 2` (`2 * r < m`), joint range `2 * r + 2 < m` for all
   `2 * r₀ ≤ m`, abstract mass-`2` measure normalization `(1 / 2) * 2 = 1`, finite-sum orbital
   matching, and `EisensteinOrbit` identities away from `polePoint`, together with boundary
   counterexamples at `1 ≤ r₀ ∧ m - r₀ = r + 1`.

## Main declarations

- `NumberTheory.Automorphic.WeilConvergentCriterion.ratFinrank_pos`
- `NumberTheory.Automorphic.WeilConvergentCriterion.WittSplitting`
- `NumberTheory.Automorphic.WeilConvergentCriterion.WittSplitting.IsHermitianPair`
- `NumberTheory.Automorphic.WeilConvergentCriterion.WittSplitting.IsWeilConvergent`
- `NumberTheory.Automorphic.WeilConvergentCriterion.WittSplitting.parabolicModulus_eq`
- `NumberTheory.Automorphic.WeilConvergentCriterion.WittSplitting.forall_cuspDamping_pos_iff`
- `NumberTheory.Automorphic.WeilConvergentCriterion.WittSplitting.summable_siegelMajorant_iff`
- `NumberTheory.Automorphic.WeilConvergentCriterion.WittSplitting.integrableOn_archDensity_iff`
- `NumberTheory.Automorphic.WeilConvergentCriterion.ThetaKernelBound`
- `NumberTheory.Automorphic.WeilConvergentCriterion.ThetaKernelBound.summable_shellEnvelope_iff`
- `NumberTheory.Automorphic.WeilConvergentCriterion.ThetaKernelBound.tendsto_envelopeMass_cutoff`
- `NumberTheory.Automorphic.WeilConvergentCriterion.EisensteinOrbit`
- `NumberTheory.Automorphic.WeilConvergentCriterion.EisensteinOrbit.siegel_weil_first_term`
- `NumberTheory.Automorphic.WeilConvergentCriterion.EisensteinOrbit.siegel_weil_realization`

## References

- A. Weil, *Sur la formule de Siegel dans la theorie des groupes classiques* (1965), Proposition 8
  and Theorem 2.
- S. S. Kudla and S. Rallis, *A regularized Siegel–Weil formula: the first term identity* (1994),
  Section 1 and Proposition 1.1.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped ENNReal Topology

namespace NumberTheory.Automorphic.WeilConvergentCriterion

/-! ### 1. Number-field degree scaling, hyperbolic dimension splitting, and `WittSplitting` -/

/-- Over any number field `F`, the rational vector-space degree `[F : ℚ]` is strictly positive. -/
theorem ratFinrank_pos (F : Type*) [Field F] [NumberField F] :
    0 < Module.finrank ℚ F := Module.finrank_pos
/-- For a quadratic extension of a number field `F`, the composite degree `2 * [F : ℚ]` is at least
`2`. -/
theorem two_le_quadraticDegree (F : Type*) [Field F] [NumberField F] :
    2 ≤ 2 * Module.finrank ℚ F := by
  have hpos : 0 < Module.finrank ℚ F := ratFinrank_pos F
  omega
/-- Completely inert upper-bound norm `p ^ (2 * [F : ℚ])` for a rational prime base `p` over a
quadratic extension of a number field `F`. -/
noncomputable def quadraticBase (F : Type*) [Field F] [NumberField F] (p : ℕ) : ℕ :=
  p ^ (2 * Module.finrank ℚ F)
/-- Definitional evaluation of `quadraticBase`. -/
theorem quadraticBase_eq (F : Type*) [Field F] [NumberField F] (p : ℕ) :
    quadraticBase F p = p ^ (2 * Module.finrank ℚ F) := rfl
/-- For any integer base `p ≥ 2` and any number field `F`, `4 ≤ quadraticBase F p`. -/
theorem four_le_quadraticBase (F : Type*) [Field F] [NumberField F] {p : ℕ} (hp : 2 ≤ p) :
    4 ≤ quadraticBase F p := by
  rw [quadraticBase_eq]
  have hdeg : 2 ≤ 2 * Module.finrank ℚ F := two_le_quadraticDegree F
  have hpow2 : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  have hpow_mono : p ^ 2 ≤ p ^ (2 * Module.finrank ℚ F) := Nat.pow_le_pow_right (by omega) hdeg
  omega
/-- For any integer base `p ≥ 2` and any number field `F`, `2 ≤ quadraticBase F p`. -/
theorem two_le_quadraticBase (F : Type*) [Field F] [NumberField F] {p : ℕ} (hp : 2 ≤ p) :
    2 ≤ quadraticBase F p := by
  have h4 : 4 ≤ quadraticBase F p := four_le_quadraticBase F hp
  omega
/-- For any integer base `p ≥ 2` and any number field `F`, `1 < quadraticBase F p`. -/
theorem one_lt_quadraticBase (F : Type*) [Field F] [NumberField F] {p : ℕ} (hp : 2 ≤ p) :
    1 < quadraticBase F p := by
  have h4 : 4 ≤ quadraticBase F p := four_le_quadraticBase F hp
  omega
/-- Witt decomposition dimension identity on a finite-dimensional vector product `X × C × X` formed
from a maximal isotropic subspace `X` paired with its dual and an anisotropic core `C`. -/
theorem finrank_hyperbolic_sum (K X C : Type*) [Field K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C] :
    Module.finrank K (X × C × X) = 2 * Module.finrank K X + Module.finrank K C := by
  rw [Module.finrank_prod, Module.finrank_prod]
  omega
/-- Twice `Module.finrank K X` never exceeds `Module.finrank K (X × C × X)`. -/
theorem two_mul_finrank_le_hyperbolic (K X C : Type*) [Field K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C] :
    2 * Module.finrank K X ≤ Module.finrank K (X × C × X) := by
  rw [finrank_hyperbolic_sum K X C]
  omega
/-- Recovering the anisotropic core dimension `Module.finrank K C` by subtracting twice the Witt
index `Module.finrank K X` from `Module.finrank K (X × C × X)`. -/
theorem finrank_hyperbolic_sub_two_mul (K X C : Type*) [Field K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C] :
    Module.finrank K (X × C × X) - 2 * Module.finrank K X = Module.finrank K C := by
  rw [finrank_hyperbolic_sum K X C]
  omega
/-- Combinatorial parameter 4-tuple modeling a Hermitian dual pair `(U(V), U(r, r))`: the
Hermitian dimension `hermitianDim`, Witt index `wittIndex`, dual genus `dualGenus`, and an
auxiliary local base parameter `residueBase`. -/
structure WittSplitting where
  /-- Parameter `m` modeling the Hermitian dimension `dim_E V`. -/
  hermitianDim : ℕ
  /-- Parameter `r₀` modeling the Witt index of `V`. -/
  wittIndex : ℕ
  /-- Parameter `r` modeling the genus of the dual split group `U(r, r)`. -/
  dualGenus : ℕ
  /-- Auxiliary local base parameter `q` for dyadic geometric-series majorants. -/
  residueBase : ℕ
/-- Extensionality for `WittSplitting`. -/
@[scoped ext] theorem WittSplitting.ext {W₁ W₂ : WittSplitting}
    (hm : W₁.hermitianDim = W₂.hermitianDim) (hr₀ : W₁.wittIndex = W₂.wittIndex)
    (hr : W₁.dualGenus = W₂.dualGenus) (hq : W₁.residueBase = W₂.residueBase) : W₁ = W₂ := by
  cases W₁
  cases W₂
  subst hm
  subst hr₀
  subst hr
  subst hq
  rfl
/-- Parameter admissibility predicate requiring `2 ≤ m`, `2 * r₀ ≤ m`, `2 ≤ r`, and `2 ≤ q`
(note: this specialized predicate excludes the boundary cases `m = 1` and `r = 1`). -/
def WittSplitting.IsHermitianPair (W : WittSplitting) : Prop :=
  2 ≤ W.hermitianDim ∧ 2 * W.wittIndex ≤ W.hermitianDim ∧
    2 ≤ W.dualGenus ∧ 2 ≤ W.residueBase
/-- Unfolding characterization of `WittSplitting.IsHermitianPair`. -/
theorem WittSplitting.isHermitianPair_iff (W : WittSplitting) : W.IsHermitianPair ↔
      2 ≤ W.hermitianDim ∧ 2 * W.wittIndex ≤ W.hermitianDim ∧
        2 ≤ W.dualGenus ∧ 2 ≤ W.residueBase := Iff.rfl
/-- Anisotropic core dimension parameter `m₀ = m - 2 * r₀`. -/
def WittSplitting.anisotropicDim (W : WittSplitting) : ℕ := W.hermitianDim - 2 * W.wittIndex
/-- Definitional unfolding of `WittSplitting.anisotropicDim`. -/
theorem WittSplitting.anisotropicDim_eq (W : WittSplitting) :
    W.anisotropicDim = W.hermitianDim - 2 * W.wittIndex := rfl
/-- Under the Witt bound `2 * r₀ ≤ m`, the Witt index satisfies `r₀ ≤ m`. -/
theorem WittSplitting.wittIndex_le_of_two_mul_le {W : WittSplitting}
    (h2r₀ : 2 * W.wittIndex ≤ W.hermitianDim) : W.wittIndex ≤ W.hermitianDim := by
  omega
/-- Exact Witt dimension decomposition `2 * r₀ + m₀ = m` under the guard `2 * r₀ ≤ m`. -/
theorem WittSplitting.two_mul_wittIndex_add_aniso {W : WittSplitting}
    (h2r₀ : 2 * W.wittIndex ≤ W.hermitianDim) :
    2 * W.wittIndex + W.anisotropicDim = W.hermitianDim := by
  rw [anisotropicDim_eq]
  exact Nat.add_sub_of_le h2r₀
/-- Integer-cast identity for `m₀ = m - 2 * r₀` under the guard `2 * r₀ ≤ m`. -/
theorem WittSplitting.cast_anisotropicDim_int {W : WittSplitting}
    (h2r₀ : 2 * W.wittIndex ≤ W.hermitianDim) :
    (W.anisotropicDim : ℤ) = (W.hermitianDim : ℤ) - 2 * (W.wittIndex : ℤ) := by
  rw [anisotropicDim_eq, Int.ofNat_sub h2r₀]
  push_cast
  rfl
/-- Integer-cast identity for `m - r₀` under the explicit subtraction guard `r₀ ≤ m`. -/
theorem WittSplitting.cast_sub_wittIndex_int {W : WittSplitting}
    (hr₀ : W.wittIndex ≤ W.hermitianDim) :
    ((W.hermitianDim - W.wittIndex : ℕ) : ℤ) = (W.hermitianDim : ℤ) - (W.wittIndex : ℤ) :=
  Int.ofNat_sub hr₀
/-- Every admissible `WittSplitting` satisfies `r₀ ≤ m`. -/
theorem WittSplitting.wittIndex_le_of_hermitian {W : WittSplitting}
    (hW : W.IsHermitianPair) : W.wittIndex ≤ W.hermitianDim := wittIndex_le_of_two_mul_le hW.2.1
/-- Every admissible `WittSplitting` has strictly super-unit local residue base `1 < q`. -/
theorem WittSplitting.one_lt_base_of_isHermitianPair {W : WittSplitting}
    (hW : W.IsHermitianPair) : 1 < W.residueBase := by
  have hq : 2 ≤ W.residueBase := hW.2.2.2
  omega
/-- Constructing an admissible `WittSplitting` over any `[NumberField F]` using the inert
prime-power base `quadraticBase F p = p ^ (2 * [F : ℚ])` (`p ≥ 2`). -/
theorem isHermitianPair_of_numberField (F : Type*) [Field F] [NumberField F]
    {m r₀ r p : ℕ} (hm : 2 ≤ m) (h2r₀ : 2 * r₀ ≤ m) (hr : 2 ≤ r) (hp : 2 ≤ p) :
    (WittSplitting.mk m r₀ r (quadraticBase F p)).IsHermitianPair :=
  ⟨hm, h2r₀, hr, two_le_quadraticBase F hp⟩

/-! ### 2. Parabolic Levi root sums, modulus exponents, and Siegel cusp damping -/

/-- Relative `E`-norm root contribution `(m - r₀) + (r₀ + 1 - 2j)` of the `j`-th split-torus
coordinate (`1 ≤ j ≤ r₀`) in the minimal parabolic subgroup of `U(V)`. -/
def WittSplitting.unitaryRootExp (W : WittSplitting) (j : ℕ) : ℤ :=
  ((W.hermitianDim : ℤ) - (W.wittIndex : ℤ)) + ((W.wittIndex : ℤ) + 1 - 2 * (j : ℤ))
/-- Simplification of `unitaryRootExp` to `m - 2j + 1`. -/
@[scoped simp] theorem WittSplitting.unitaryRootExp_eq (W : WittSplitting) (j : ℕ) :
    W.unitaryRootExp j = (W.hermitianDim : ℤ) - 2 * (j : ℤ) + 1 := by
  unfold unitaryRootExp
  ring
/-- Base-field `F`-root multiplicity decomposition along the maximal `F`-split torus of `U(V)`: `2 *
(m - 2j + 1) = 2 * m₀ + 4 * (r₀ - j) + 2`. -/
theorem WittSplitting.two_mul_rootExp_eq_aniso {W : WittSplitting}
    (h2r₀ : 2 * W.wittIndex ≤ W.hermitianDim) (j : ℕ) :
    2 * W.unitaryRootExp j =
      2 * (W.anisotropicDim : ℤ) + 4 * ((W.wittIndex : ℤ) - (j : ℤ)) + 2 := by
  rw [unitaryRootExp_eq, cast_anisotropicDim_int h2r₀]
  ring
/-- Dominant boundary root exponent at `j = 1` (maximal parabolic `P₁`): `m - 1`. -/
theorem WittSplitting.unitaryRootExp_one (W : WittSplitting) :
    W.unitaryRootExp 1 = (W.hermitianDim : ℤ) - 1 := by
  rw [unitaryRootExp_eq]
  ring
/-- Relative `E`-norm modulus exponent `∑_{j=1}^k unitaryRootExp W j` of the standard parabolic
subgroup `P_k` stabilizing an isotropic `E`-subspace of dimension `k`. -/
def WittSplitting.parabolicModulus (W : WittSplitting) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 k, W.unitaryRootExp j
/-- At isotropic rank `k = 0`, `parabolicModulus W 0 = 0`. -/
@[scoped simp] theorem WittSplitting.parabolicModulus_zero (W : WittSplitting) :
    W.parabolicModulus 0 = 0 := rfl
/-- Closed-form identity `parabolicModulus W k = k * (m - k)` for the `E`-norm modulus exponent of
the maximal parabolic subgroup `P_k` of `U(V)` (whose unipotent radical has `F`-dimension `2 * k *
(m - 2k) + k^2`). -/
theorem WittSplitting.parabolicModulus_eq (W : WittSplitting) (k : ℕ) :
    W.parabolicModulus k = (k : ℤ) * ((W.hermitianDim : ℤ) - (k : ℤ)) := by
  induction k with
  | zero =>
    rw [parabolicModulus_zero]
    norm_num
  | succ n ih =>
    unfold parabolicModulus at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), ih, unitaryRootExp_eq]
    push_cast
    ring
/-- Maximal parabolic `P₁` modulus exponent `parabolicModulus W 1 = m - 1`. -/
theorem WittSplitting.parabolicModulus_one (W : WittSplitting) :
    W.parabolicModulus 1 = (W.hermitianDim : ℤ) - 1 := by
  rw [parabolicModulus_eq]
  ring
/-- Minimal-parabolic uniform dilation modulus exponent `parabolicModulus W r₀ = r₀ * (m - r₀)`. -/
theorem WittSplitting.parabolicModulus_wittIndex (W : WittSplitting) :
    W.parabolicModulus W.wittIndex =
      (W.wittIndex : ℤ) * ((W.hermitianDim : ℤ) - (W.wittIndex : ℤ)) :=
  parabolicModulus_eq W W.wittIndex
/-- Net per-coordinate Siegel cusp shift `unitaryRootExp W j - r - 1` comparing the `j`-th parabolic
modulus root against the genus-`r` mixed Bruhat–Schwartz growth and boundary shift. -/
def WittSplitting.cuspRootShift (W : WittSplitting) (j : ℕ) : ℤ :=
  W.unitaryRootExp j - (W.dualGenus : ℤ) - 1
/-- Simplification of `cuspRootShift W j` to `m - 2j - r`. -/
@[scoped simp] theorem WittSplitting.cuspRootShift_eq (W : WittSplitting) (j : ℕ) :
    W.cuspRootShift j = (W.hermitianDim : ℤ) - 2 * (j : ℤ) - (W.dualGenus : ℤ) := by
  unfold cuspRootShift
  rw [unitaryRootExp_eq]
  ring
/-- Cumulative Siegel cusp damping exponent `∑_{j=1}^k cuspRootShift W j` at cusp rank `k`. -/
def WittSplitting.cuspDamping (W : WittSplitting) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 k, W.cuspRootShift j
/-- Relation between `cuspDamping W k` and `parabolicModulus W k`: subtracting `(r + 1)` across each
of the `k` isotropic coordinates shifts `parabolicModulus W k` by `k * (r + 1)`. -/
theorem WittSplitting.cuspDamping_eq_modulus_sub (W : WittSplitting) (k : ℕ) :
    W.cuspDamping k = W.parabolicModulus k - (k : ℤ) * ((W.dualGenus : ℤ) + 1) := by
  unfold cuspDamping parabolicModulus cuspRootShift
  have hsub :
      (∑ j ∈ Finset.Icc 1 k, (W.unitaryRootExp j - (W.dualGenus : ℤ) - 1)) =
        (∑ j ∈ Finset.Icc 1 k, W.unitaryRootExp j) -
          ∑ _ ∈ Finset.Icc 1 k, ((W.dualGenus : ℤ) + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsub, Finset.sum_const, Nat.card_Icc]
  have hcard : k + 1 - 1 = k := by omega
  rw [hcard]
  simp only [nsmul_eq_mul]
/-- Closed-form evaluation `cuspDamping W k = k * (m - k - r - 1)`. -/
theorem WittSplitting.cuspDamping_eq (W : WittSplitting) (k : ℕ) :
    W.cuspDamping k = (k : ℤ) * ((W.hermitianDim : ℤ) - (k : ℤ) - (W.dualGenus : ℤ) - 1) := by
  rw [cuspDamping_eq_modulus_sub, parabolicModulus_eq]
  ring
/-- At the maximal isotropic cusp `k = r₀` with `r₀ ≤ m`, `cuspDamping W r₀` equals `r₀ * ((m - r₀)
- (r + 1))` written in guarded natural-subtraction coordinates. -/
theorem WittSplitting.cuspDamping_wittIndex_nat_sub {W : WittSplitting}
    (hr₀ : W.wittIndex ≤ W.hermitianDim) :
    W.cuspDamping W.wittIndex =
      (W.wittIndex : ℤ) *
        (((W.hermitianDim - W.wittIndex : ℕ) : ℤ) - ((W.dualGenus + 1 : ℕ) : ℤ)) := by
  rw [cuspDamping_eq, Int.ofNat_sub hr₀]
  push_cast
  ring
/-- Lower bound on `cuspDamping W k` across all active cusp ranks `1 ≤ k ≤ r₀`: the deepest
isotropic cusp `k = r₀` controls the sign of every parabolic exponent. -/
theorem WittSplitting.cuspDamping_ge_deepest {W : WittSplitting} {k : ℕ} (hk : k ≤ W.wittIndex) :
    (k : ℤ) * ((W.hermitianDim : ℤ) - (W.wittIndex : ℤ) - (W.dualGenus : ℤ) - 1) ≤
      W.cuspDamping k := by
  rw [cuspDamping_eq]
  have hk_nonneg : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  have hgap :
      (W.hermitianDim : ℤ) - (W.wittIndex : ℤ) - (W.dualGenus : ℤ) - 1 ≤
        (W.hermitianDim : ℤ) - (k : ℤ) - (W.dualGenus : ℤ) - 1 := by
    omega
  exact mul_le_mul_of_nonneg_left hgap hk_nonneg
/-- Combinatorial Weil convergence condition on the parameters of `W`: either `wittIndex = 0` or
`r + 1 < m - r₀`. -/
def WittSplitting.IsWeilConvergent (W : WittSplitting) : Prop :=
  W.wittIndex = 0 ∨ W.dualGenus + 1 < W.hermitianDim - W.wittIndex
/-- Unfolding characterization of `WittSplitting.IsWeilConvergent`. -/
theorem WittSplitting.isWeilConvergent_iff (W : WittSplitting) :
    W.IsWeilConvergent ↔
      W.wittIndex = 0 ∨ W.dualGenus + 1 < W.hermitianDim - W.wittIndex := Iff.rfl
/-- Simultaneous strict positivity of `cuspDamping W k` across all parabolic cusp ranks `1 ≤ k ≤ r₀`
holds if and only if `W.IsWeilConvergent`. -/
theorem WittSplitting.forall_cuspDamping_pos_iff (W : WittSplitting) :
    (∀ k : ℕ, 1 ≤ k → k ≤ W.wittIndex → 0 < W.cuspDamping k) ↔ W.IsWeilConvergent := by
  rw [isWeilConvergent_iff]
  constructor
  · intro hpos
    rcases Nat.eq_zero_or_pos W.wittIndex with hr0 | hr0_pos
    · exact Or.inl hr0
    · right
      have hd : 0 < W.cuspDamping W.wittIndex := hpos W.wittIndex hr0_pos le_rfl
      rw [cuspDamping_eq] at hd
      have hr0_int_pos : (0 : ℤ) < (W.wittIndex : ℤ) := by exact_mod_cast hr0_pos
      have hfac_pos :
          0 < (W.hermitianDim : ℤ) - (W.wittIndex : ℤ) - (W.dualGenus : ℤ) - 1 := by
        nlinarith
      omega
  · rintro (hr0 | hgap) k hk1 hkle
    · omega
    · have hlow := cuspDamping_ge_deepest hkle
      have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
      have hgap_int :
          0 < (W.hermitianDim : ℤ) - (W.wittIndex : ℤ) - (W.dualGenus : ℤ) - 1 := by
        omega
      exact lt_of_lt_of_le (mul_pos hk_pos hgap_int) hlow
/-- Unconditional convergence throughout the strict Weil range `2 * r + 2 < m` for every Witt index
`r₀` satisfying `2 * r₀ ≤ m`. -/
theorem WittSplitting.isWeilConvergent_of_add_two_lt {W : WittSplitting}
    (h2r₀ : 2 * W.wittIndex ≤ W.hermitianDim)
    (hWeil : 2 * W.dualGenus + 2 < W.hermitianDim) :
    W.IsWeilConvergent := by
  rw [isWeilConvergent_iff]
  right
  omega
/-- In the classical Weil range `2 * r < m`, convergence holds whenever `r₀ ≤ 1` (`r ≥ 2`). -/
theorem WittSplitting.isWeilConvergent_of_le_one {W : WittSplitting}
    (hr : 2 ≤ W.dualGenus) (hWeil : 2 * W.dualGenus < W.hermitianDim)
    (hr₀ : W.wittIndex ≤ 1) :
    W.IsWeilConvergent := by
  rw [isWeilConvergent_iff]
  rcases Nat.eq_zero_or_pos W.wittIndex with h0 | hpos
  · exact Or.inl h0
  · right
    omega

/-! ### 3. Compact-space integrability, dyadic shell series, and power-law cusp integrals -/

/-- On a compact space `Q` equipped with a finite Borel measure `μ`, every continuous real-valued
function `Θ` is Bochner integrable (modeling the anisotropic `r₀ = 0` case). -/
theorem integrable_of_compact_quotient {Q : Type*}
    [TopologicalSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (μ : Measure Q) [IsFiniteMeasure μ] {Θ : Q → ℝ} (hΘ : Continuous Θ) :
    Integrable Θ μ := hΘ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace Θ)
/-- Uniform `L¹` integrability and norm bound for a continuous function `Θ` bounded pointwise by
`M` on a compact space `Q` with finite Borel measure `μ`. -/
theorem norm_integral_le_of_compact_quotient {Q : Type*}
    [TopologicalSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (μ : Measure Q) [IsFiniteMeasure μ] {Θ : Q → ℝ} {M : ℝ}
    (hΘ : Continuous Θ) (hBound : ∀ h : Q, ‖Θ h‖ ≤ M) :
    Integrable Θ μ ∧ ‖∫ h, Θ h ∂μ‖ ≤ μ.real Set.univ * M := by
  have hint : Integrable Θ μ := integrable_of_compact_quotient μ hΘ
  have hint_norm : Integrable (fun h => ‖Θ h‖) μ :=
    integrable_of_compact_quotient μ hΘ.norm
  refine ⟨hint, ?_⟩
  calc
    ‖∫ h, Θ h ∂μ‖ ≤ ∫ h, ‖Θ h‖ ∂μ := norm_integral_le_integral_norm Θ
    _ ≤ ∫ _ : Q, M ∂μ := integral_mono hint_norm (integrable_const M) hBound
    _ = μ.real Set.univ * M := by rw [MeasureTheory.integral_const, smul_eq_mul]
/-- Geometric decay ratio `q ^ (-cuspDamping W k)` of the `k`-th parabolic cusp shell. -/
noncomputable def WittSplitting.dyadicRatio (W : WittSplitting) (k : ℕ) : ℝ :=
  (W.residueBase : ℝ) ^ (-W.cuspDamping k)
/-- `n`-th dyadic Siegel cusp shell majorant `(q ^ (-cuspDamping W k)) ^ n` at cusp rank `k`. -/
noncomputable def WittSplitting.dyadicShellTerm (W : WittSplitting) (k n : ℕ) : ℝ :=
  (W.dyadicRatio k) ^ n
/-- At shell `n = 0`, `dyadicShellTerm W k 0 = 1`. -/
@[scoped simp] theorem WittSplitting.dyadicShellTerm_zero (W : WittSplitting) (k : ℕ) :
    W.dyadicShellTerm k 0 = 1 := pow_zero (W.dyadicRatio k)
/-- Nonnegativity of `dyadicRatio W k`. -/
theorem WittSplitting.dyadicRatio_nonneg (W : WittSplitting) (k : ℕ) : 0 ≤ W.dyadicRatio k := by
  unfold dyadicRatio
  positivity
/-- Nonnegativity of `dyadicShellTerm W k n`. -/
theorem WittSplitting.dyadicShellTerm_nonneg (W : WittSplitting) (k n : ℕ) :
    0 ≤ W.dyadicShellTerm k n := pow_nonneg (W.dyadicRatio_nonneg k) n
/-- Under `2 ≤ q`, `dyadicRatio W k < 1` holds if and only if `0 < cuspDamping W k`. -/
theorem WittSplitting.dyadicRatio_lt_one_iff {W : WittSplitting} (hq : 2 ≤ W.residueBase) (k : ℕ) :
    W.dyadicRatio k < 1 ↔ 0 < W.cuspDamping k := by
  unfold dyadicRatio
  have hq1 : (1 : ℝ) < (W.residueBase : ℝ) := by exact_mod_cast (by omega : 1 < W.residueBase)
  rw [zpow_lt_one_iff_right₀ hq1]
  omega
/-- Under `2 ≤ q`, when `cuspDamping W k ≤ 0`, `1 ≤ dyadicShellTerm W k n` for every `n`. -/
theorem WittSplitting.one_le_shellTerm_of_nonpos {W : WittSplitting}
    (hq : 2 ≤ W.residueBase) {k : ℕ} (hd : W.cuspDamping k ≤ 0) (n : ℕ) :
    1 ≤ W.dyadicShellTerm k n := by
  unfold dyadicShellTerm dyadicRatio
  have hq1 : (1 : ℝ) ≤ (W.residueBase : ℝ) := by exact_mod_cast (by omega : 1 ≤ W.residueBase)
  have hexp : (0 : ℤ) ≤ -W.cuspDamping k := by omega
  exact one_le_pow₀ (one_le_zpow₀ hq1 hexp)
/-- Bidirectional geometric summability of the `k`-th dyadic Siegel shell sequence under `2 ≤ q`. -/
theorem WittSplitting.summable_dyadicShellTerm_iff {W : WittSplitting}
    (hq : 2 ≤ W.residueBase) (k : ℕ) :
    Summable (W.dyadicShellTerm k) ↔ 0 < W.cuspDamping k := by
  constructor
  · intro hsum
    by_contra hnot
    have hd : W.cuspDamping k ≤ 0 := by omega
    have hlim : Tendsto (W.dyadicShellTerm k) atTop (nhds 0) := hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim (1 / 2) (by norm_num)
    have hdist : dist (W.dyadicShellTerm k N) 0 < 1 / 2 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (W.dyadicShellTerm_nonneg k N)] at hdist
    have hge1 : 1 ≤ W.dyadicShellTerm k N := one_le_shellTerm_of_nonpos hq hd N
    linarith
  · intro hd
    exact summable_geometric_of_lt_one (W.dyadicRatio_nonneg k)
      ((dyadicRatio_lt_one_iff hq k).mpr hd)
/-- Exact closed-form Euler factor `(1 - q ^ (-cuspDamping W k))⁻¹` under `2 ≤ q`. -/
theorem WittSplitting.tsum_dyadicShellTerm_eq {W : WittSplitting}
    (hq : 2 ≤ W.residueBase) {k : ℕ} (hd : 0 < W.cuspDamping k) :
    ∑' n : ℕ, W.dyadicShellTerm k n = (1 - W.dyadicRatio k)⁻¹ :=
  tsum_geometric_of_lt_one (W.dyadicRatio_nonneg k) ((dyadicRatio_lt_one_iff hq k).mpr hd)
/-- Total Siegel cusp majorant sequence summed across all active cusp ranks `1 ≤ k ≤ r₀`. -/
noncomputable def WittSplitting.siegelMajorant (W : WittSplitting) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 W.wittIndex, W.dyadicShellTerm k n
/-- When `V` is `F`-anisotropic (`wittIndex = 0`), `siegelMajorant W n = 0` (`0` cusps). -/
@[scoped simp] theorem WittSplitting.siegelMajorant_of_aniso {W : WittSplitting}
    (h0 : W.wittIndex = 0) (n : ℕ) :
    W.siegelMajorant n = 0 := by
  unfold siegelMajorant
  rw [h0]
  rfl
/-- Nonnegativity of `siegelMajorant W n` for every shell `n`. -/
theorem WittSplitting.siegelMajorant_nonneg (W : WittSplitting) (n : ℕ) :
    0 ≤ W.siegelMajorant n := Finset.sum_nonneg fun k _ => W.dyadicShellTerm_nonneg k n
/-- Every active cusp rank `1 ≤ k ≤ r₀` is pointwise dominated by `siegelMajorant W`. -/
theorem WittSplitting.shellTerm_le_siegelMajorant (W : WittSplitting) {k : ℕ}
    (hk1 : 1 ≤ k) (hkr₀ : k ≤ W.wittIndex) (n : ℕ) :
    W.dyadicShellTerm k n ≤ W.siegelMajorant n :=
  Finset.single_le_sum (fun j _ => W.dyadicShellTerm_nonneg j n) (Finset.mem_Icc.mpr ⟨hk1, hkr₀⟩)
/-- Sharp dyadic summability characterization: for any `WittSplitting` with base `2 ≤ q`, the
finite geometric-series majorant `W.siegelMajorant` is summable if and only if
`W.IsWeilConvergent`. -/
theorem WittSplitting.summable_siegelMajorant_iff {W : WittSplitting} (hq : 2 ≤ W.residueBase) :
    Summable W.siegelMajorant ↔ W.IsWeilConvergent := by
  rw [← forall_cuspDamping_pos_iff]
  constructor
  · intro hsum k hk1 hkr₀
    rw [← summable_dyadicShellTerm_iff hq k]
    exact Summable.of_nonneg_of_le (fun n => W.dyadicShellTerm_nonneg k n)
      (fun n => W.shellTerm_le_siegelMajorant hk1 hkr₀ n) hsum
  · intro hall
    unfold siegelMajorant
    exact summable_sum fun k hk => by
      obtain ⟨hk1, hkr₀⟩ := Finset.mem_Icc.mp hk
      exact (summable_dyadicShellTerm_iff hq k).mpr (hall k hk1 hkr₀)
/-- Exact Euler-sum evaluation of `∑' n, W.siegelMajorant n` in the Weil convergent range. -/
theorem WittSplitting.tsum_siegelMajorant_eq {W : WittSplitting}
    (hq : 2 ≤ W.residueBase) (hConv : W.IsWeilConvergent) :
    ∑' n : ℕ, W.siegelMajorant n =
      ∑ k ∈ Finset.Icc 1 W.wittIndex, (1 - W.dyadicRatio k)⁻¹ := by
  have hall : ∀ k : ℕ, 1 ≤ k → k ≤ W.wittIndex → 0 < W.cuspDamping k :=
    (forall_cuspDamping_pos_iff W).mpr hConv
  have hsum_each : ∀ k ∈ Finset.Icc 1 W.wittIndex, Summable (W.dyadicShellTerm k) := by
    intro k hk
    obtain ⟨hk1, hkr₀⟩ := Finset.mem_Icc.mp hk
    exact (summable_dyadicShellTerm_iff hq k).mpr (hall k hk1 hkr₀)
  unfold siegelMajorant
  rw [Summable.tsum_finsetSum hsum_each]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk1, hkr₀⟩ := Finset.mem_Icc.mp hk
  exact tsum_dyadicShellTerm_eq hq (hall k hk1 hkr₀)
/-- Continuous Archimedean Siegel cusp power-law integrand `u ^ (-cuspDamping W k - 1)` with respect
to Lebesgue measure `du` (representing `u ^ (-cuspDamping W k)` against `du / u`). -/
noncomputable def WittSplitting.archimedeanTerm (W : WittSplitting) (k : ℕ) (u : ℝ) : ℝ :=
  u ^ (-(W.cuspDamping k : ℝ) - 1)
/-- Total Archimedean Siegel cusp majorant density summed over `1 ≤ k ≤ r₀`. -/
noncomputable def WittSplitting.archimedeanDensity (W : WittSplitting) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 W.wittIndex, W.archimedeanTerm k u
/-- When `wittIndex = 0`, `archimedeanDensity W` vanishes identically. -/
@[scoped simp] theorem WittSplitting.archDensity_of_wittIndex_zero {W : WittSplitting}
    (h0 : W.wittIndex = 0) (u : ℝ) :
    W.archimedeanDensity u = 0 := by
  unfold archimedeanDensity
  rw [h0]
  rfl
/-- Bidirectional integrability of `archimedeanTerm W k` on `Set.Ioi x` for `0 < x`. -/
theorem WittSplitting.integrableOn_archTerm_iff (W : WittSplitting) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (W.archimedeanTerm k) (Set.Ioi x) volume ↔ 0 < W.cuspDamping k := by
  unfold archimedeanTerm
  rw [integrableOn_Ioi_rpow_iff hx]
  constructor
  · intro hlt
    have hpos_real : (0 : ℝ) < (W.cuspDamping k : ℝ) := by linarith
    exact_mod_cast hpos_real
  · intro hd
    have hpos_real : (0 : ℝ) < (W.cuspDamping k : ℝ) := by exact_mod_cast hd
    linarith
/-- Exact improper cusp integral `∫_{u > x} u ^ (-Δ_k - 1) du = x ^ (-Δ_k) / Δ_k` for `0 < x` and `0
< Δ_k`. -/
theorem WittSplitting.integral_archimedeanTerm_eq (W : WittSplitting) {k : ℕ}
    (hd : 0 < W.cuspDamping k) {x : ℝ} (hx : 0 < x) :
    ∫ u in Set.Ioi x, W.archimedeanTerm k u =
      x ^ (-(W.cuspDamping k : ℝ)) / (W.cuspDamping k : ℝ) := by
  unfold archimedeanTerm
  have hd_real : (0 : ℝ) < (W.cuspDamping k : ℝ) := by exact_mod_cast hd
  have hlt : -(W.cuspDamping k : ℝ) - 1 < -1 := by linarith
  rw [integral_Ioi_rpow_of_lt hlt hx]
  have hadd : -(W.cuspDamping k : ℝ) - 1 + 1 = -(W.cuspDamping k : ℝ) := by ring
  rw [hadd]
  have hne : (W.cuspDamping k : ℝ) ≠ 0 := ne_of_gt hd_real
  field_simp

private lemma integrable_finset_sum_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ℕ) (f : ℕ → α → ℝ) (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun a => ∑ k ∈ s, f k a) μ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero α ℝ μ
  | @insert j t hj ih =>
    have h_eq : (fun a => ∑ k ∈ insert j t, f k a) =
        (fun a => f j a) + (fun a => ∑ k ∈ t, f k a) := by
      ext a
      exact Finset.sum_insert hj
    rw [h_eq]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma integral_finset_sum_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ℕ) (f : ℕ → α → ℝ) (hf : ∀ k ∈ s, Integrable (f k) μ) :
    ∫ a, (∑ k ∈ s, f k a) ∂μ = ∑ k ∈ s, ∫ a, f k a ∂μ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, integral_zero]
  | @insert j t hj ih =>
    have h_eq : (fun a => ∑ k ∈ insert j t, f k a) =
        (fun a => f j a + ∑ k ∈ t, f k a) := by
      ext a
      exact Finset.sum_insert hj
    have hint_j : Integrable (f j) μ := hf j (Finset.mem_insert_self j t)
    have hint_t : Integrable (fun a => ∑ k ∈ t, f k a) μ :=
      integrable_finset_sum_aux t f (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    rw [h_eq, integral_add hint_j hint_t, Finset.sum_insert hj,
      ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]

private lemma tendsto_finset_sum_zero_aux (s : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ k ∈ s, Tendsto (f k) atTop (nhds 0)) :
    Tendsto (fun N => ∑ k ∈ s, f k N) atTop (nhds 0) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert j t hj ih =>
    have h_eq : (fun N => ∑ k ∈ insert j t, f k N) =
        fun N => f j N + ∑ k ∈ t, f k N := by
      ext N
      exact Finset.sum_insert hj
    rw [h_eq]
    have hj0 : Tendsto (f j) atTop (nhds 0) := hf j (Finset.mem_insert_self j t)
    have ht0 : Tendsto (fun N => ∑ k ∈ t, f k N) atTop (nhds 0) :=
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
    simpa only [add_zero] using hj0.add ht0
/-- **Weil's Sharp Archimedean Cusp Integral Theorem**: for any positive cusp threshold `0 < x`,
`W.archimedeanDensity` is integrable on `Set.Ioi x` if and only if `W.IsWeilConvergent`. -/
theorem WittSplitting.integrableOn_archDensity_iff (W : WittSplitting) {x : ℝ} (hx : 0 < x) :
    IntegrableOn W.archimedeanDensity (Set.Ioi x) volume ↔ W.IsWeilConvergent := by
  rw [← forall_cuspDamping_pos_iff]
  constructor
  · intro hint k hk1 hkr₀
    rw [← integrableOn_archTerm_iff W k hx]
    have hmeas_cont : ContinuousOn (W.archimedeanTerm k) (Set.Ioi x) := by
      unfold archimedeanTerm
      refine ContinuousOn.rpow_const continuousOn_id fun u hu => ?_
      left
      exact ne_of_gt (lt_trans hx hu)
    have haesm : AEStronglyMeasurable (W.archimedeanTerm k) (volume.restrict (Set.Ioi x)) :=
      hmeas_cont.aestronglyMeasurable measurableSet_Ioi
    have hdom : ∀ᵐ u ∂volume.restrict (Set.Ioi x),
        ‖W.archimedeanTerm k u‖ ≤ W.archimedeanDensity u := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u hu => ?_
      have hu_pos : 0 < u := lt_trans hx hu
      have hterm_nn : ∀ j : ℕ, 0 ≤ W.archimedeanTerm j u := fun j =>
        Real.rpow_nonneg (le_of_lt hu_pos) _
      rw [Real.norm_eq_abs, abs_of_nonneg (hterm_nn k)]
      exact Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_Icc.mpr ⟨hk1, hkr₀⟩)
    exact Integrable.mono' hint haesm hdom
  · intro hall
    unfold IntegrableOn archimedeanDensity
    refine integrable_finset_sum_aux (Finset.Icc 1 W.wittIndex) W.archimedeanTerm fun k hk => ?_
    obtain ⟨hk1, hkr₀⟩ := Finset.mem_Icc.mp hk
    exact (integrableOn_archTerm_iff W k hx).mpr (hall k hk1 hkr₀)
/-- Exact closed-form evaluation of `∫_{u > x} archimedeanDensity W u du` across all active cusps in
the Weil convergent range (`0 < x`). -/
theorem WittSplitting.integral_archimedeanDensity_eq (W : WittSplitting)
    (hConv : W.IsWeilConvergent) {x : ℝ} (hx : 0 < x) :
    ∫ u in Set.Ioi x, W.archimedeanDensity u =
      ∑ k ∈ Finset.Icc 1 W.wittIndex,
        x ^ (-(W.cuspDamping k : ℝ)) / (W.cuspDamping k : ℝ) := by
  have hall : ∀ k : ℕ, 1 ≤ k → k ≤ W.wittIndex → 0 < W.cuspDamping k :=
    (forall_cuspDamping_pos_iff W).mpr hConv
  have hint : ∀ k ∈ Finset.Icc 1 W.wittIndex,
      Integrable (W.archimedeanTerm k) (volume.restrict (Set.Ioi x)) := by
    intro k hk
    obtain ⟨hk1, hkr₀⟩ := Finset.mem_Icc.mp hk
    exact (integrableOn_archTerm_iff W k hx).mpr (hall k hk1 hkr₀)
  unfold archimedeanDensity
  rw [integral_finset_sum_aux (Finset.Icc 1 W.wittIndex) W.archimedeanTerm hint]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk1, hkr₀⟩ := Finset.mem_Icc.mp hk
  exact integral_archimedeanTerm_eq W (hall k hk1 hkr₀) hx

/-! ### 4. Mixed Bruhat–Schwartz Siegel majorant envelopes and truncation tail vanishing -/

/-- Global Bruhat–Schwartz Siegel majorant parameters on `[U(V)]`: an underlying `WittSplitting`, a
positive supremum bound `compactBound` over the compact Siegel core, a positive mixed-model orbital
decay constant `cuspConstant`, and a dyadic cusp truncation shell height `cutoffShell`. -/
structure ThetaKernelBound where
  /-- Underlying Witt decomposition and local uniformizer norm of `(U(V), U(r, r))`. -/
  splitting : WittSplitting
  /-- Supremum bound `C₀ > 0` of the theta kernel over the compact Siegel core. -/
  compactBound : ℚ
  /-- Mixed Bruhat–Schwartz orbital constant `C₁ > 0` along the Siegel cusp cones. -/
  cuspConstant : ℚ
  /-- Dyadic shell height `N₀ ≥ 1` above which cusp majorization begins. -/
  cutoffShell : ℕ
/-- Extensionality for `ThetaKernelBound`. -/
@[scoped ext] theorem ThetaKernelBound.ext {B₁ B₂ : ThetaKernelBound}
    (hs : B₁.splitting = B₂.splitting) (hc₀ : B₁.compactBound = B₂.compactBound)
    (hc₁ : B₁.cuspConstant = B₂.cuspConstant) (hn : B₁.cutoffShell = B₂.cutoffShell) :
    B₁ = B₂ := by
  cases B₁
  cases B₂
  subst hs
  subst hc₀
  subst hc₁
  subst hn
  rfl
/-- Admissibility predicate for a global mixed Bruhat–Schwartz Siegel majorant envelope. -/
def ThetaKernelBound.IsBruhatMajorant (B : ThetaKernelBound) : Prop :=
  B.splitting.IsHermitianPair ∧ 0 < B.compactBound ∧
    0 < B.cuspConstant ∧ B.compactBound ≠ B.cuspConstant ∧ 1 ≤ B.cutoffShell
/-- Unfolding characterization of `ThetaKernelBound.IsBruhatMajorant`. -/
@[scoped simp] theorem ThetaKernelBound.isBruhatMajorant_iff (B : ThetaKernelBound) :
    B.IsBruhatMajorant ↔
      B.splitting.IsHermitianPair ∧ 0 < B.compactBound ∧
        0 < B.cuspConstant ∧ B.compactBound ≠ B.cuspConstant ∧ 1 ≤ B.cutoffShell := Iff.rfl
/-- Shell-by-shell global Siegel majorant combining the compact Siegel core bound at `n = 0` with
the `cutoffShell`-shifted dyadic cusp tail `cuspConstant * siegelMajorant (n + cutoffShell)`. -/
noncomputable def ThetaKernelBound.shellEnvelope (B : ThetaKernelBound) : ℕ → ℝ
  | 0 => (B.compactBound : ℝ) + (B.cuspConstant : ℝ) * B.splitting.siegelMajorant B.cutoffShell
  | n + 1 => (B.cuspConstant : ℝ) * B.splitting.siegelMajorant (n + 1 + B.cutoffShell)
/-- Initial shell evaluation of `shellEnvelope` at `n = 0`. -/
@[scoped simp] theorem ThetaKernelBound.shellEnvelope_zero (B : ThetaKernelBound) :
    B.shellEnvelope 0 =
      (B.compactBound : ℝ) + (B.cuspConstant : ℝ) * B.splitting.siegelMajorant B.cutoffShell := rfl
/-- Positive shell evaluation of `shellEnvelope` at `n + 1`. -/
@[scoped simp] theorem ThetaKernelBound.shellEnvelope_succ (B : ThetaKernelBound) (n : ℕ) :
    B.shellEnvelope (n + 1) =
      (B.cuspConstant : ℝ) * B.splitting.siegelMajorant (n + 1 + B.cutoffShell) := rfl
/-- Total global majorant mass `∑' n, B.shellEnvelope n`. -/
noncomputable def ThetaKernelBound.envelopeMass (B : ThetaKernelBound) : ℝ :=
  ∑' n : ℕ, B.shellEnvelope n
/-- Strict positivity of `shellEnvelope B 0` for any admissible `IsBruhatMajorant`. -/
theorem ThetaKernelBound.shellEnvelope_zero_pos {B : ThetaKernelBound}
    (hB : B.IsBruhatMajorant) : 0 < B.shellEnvelope 0 := by
  rw [shellEnvelope_zero]
  have hc₀ : (0 : ℝ) < (B.compactBound : ℝ) := by exact_mod_cast hB.2.1
  have hc₁ : (0 : ℝ) ≤ (B.cuspConstant : ℝ) := le_of_lt (by exact_mod_cast hB.2.2.1)
  have hmaj : 0 ≤ B.splitting.siegelMajorant B.cutoffShell :=
    B.splitting.siegelMajorant_nonneg B.cutoffShell
  linarith [mul_nonneg hc₁ hmaj]
/-- **Bidirectional Global Bruhat–Schwartz Envelope Theorem**: for any admissible
`ThetaKernelBound`, `B.shellEnvelope` is summable if and only if `B.splitting.IsWeilConvergent`. -/
theorem ThetaKernelBound.summable_shellEnvelope_iff {B : ThetaKernelBound}
    (hB : B.IsBruhatMajorant) :
    Summable B.shellEnvelope ↔ B.splitting.IsWeilConvergent := by
  have hq : 2 ≤ B.splitting.residueBase := hB.1.2.2.2
  have hc₁_pos : (0 : ℝ) < (B.cuspConstant : ℝ) := by exact_mod_cast hB.2.2.1
  have hc₁_ne : (B.cuspConstant : ℝ) ≠ 0 := ne_of_gt hc₁_pos
  rw [← summable_nat_add_iff 1, ← WittSplitting.summable_siegelMajorant_iff hq]
  have hstep : (fun n : ℕ => B.shellEnvelope (n + 1)) =
      fun n : ℕ => (B.cuspConstant : ℝ) * B.splitting.siegelMajorant (n + (B.cutoffShell + 1)) := by
    ext n
    rw [shellEnvelope_succ]
    have hidx : n + 1 + B.cutoffShell = n + (B.cutoffShell + 1) := by omega
    rw [hidx]
  rw [hstep]
  constructor
  · intro hsum
    have hshift : Summable (fun n => B.splitting.siegelMajorant (n + (B.cutoffShell + 1))) := by
      have hinv := hsum.mul_left (B.cuspConstant : ℝ)⁻¹
      refine hinv.congr fun n => ?_
      rw [← mul_assoc, inv_mul_cancel₀ hc₁_ne, one_mul]
    exact (summable_nat_add_iff (B.cutoffShell + 1)).mp hshift
  · intro hmaj
    exact ((summable_nat_add_iff (B.cutoffShell + 1)).mpr hmaj).mul_left (B.cuspConstant : ℝ)
/-- Dominated absolute convergence of a shell-decomposed theta integral sequence `θShell` bounded
pointwise in norm by an admissible convergent `ThetaKernelBound`. -/
theorem ThetaKernelBound.summable_of_le_envelope {B : ThetaKernelBound}
    (hB : B.IsBruhatMajorant) (hConv : B.splitting.IsWeilConvergent)
    {θShell : ℕ → ℝ} (hDom : ∀ n : ℕ, ‖θShell n‖ ≤ B.shellEnvelope n) :
    Summable θShell ∧ ‖∑' n : ℕ, θShell n‖ ≤ B.envelopeMass := by
  have hsumB : Summable B.shellEnvelope := (B.summable_shellEnvelope_iff hB).mpr hConv
  have hsumNorm : Summable (fun n => ‖θShell n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg (θShell n)) hDom hsumB
  refine ⟨Summable.of_norm hsumNorm, ?_⟩
  unfold envelopeMass
  exact le_trans (norm_tsum_le_tsum_norm hsumNorm) (Summable.tsum_le_tsum hDom hsumNorm hsumB)
/-- Closed-form evaluation of `B.envelopeMass` across all active parabolic cusps in the Weil
convergent range. -/
theorem ThetaKernelBound.envelopeMass_eq_closed_form {B : ThetaKernelBound}
    (hB : B.IsBruhatMajorant) (hConv : B.splitting.IsWeilConvergent) :
    B.envelopeMass =
      (B.compactBound : ℝ) +
        (B.cuspConstant : ℝ) *
          ∑ k ∈ Finset.Icc 1 B.splitting.wittIndex,
            (B.splitting.dyadicRatio k) ^ B.cutoffShell *
              (1 - B.splitting.dyadicRatio k)⁻¹ := by
  have hq : 2 ≤ B.splitting.residueBase := hB.1.2.2.2
  have hall : ∀ k : ℕ, 1 ≤ k → k ≤ B.splitting.wittIndex → 0 < B.splitting.cuspDamping k :=
    (WittSplitting.forall_cuspDamping_pos_iff B.splitting).mpr hConv
  have hsumB : Summable B.shellEnvelope := (B.summable_shellEnvelope_iff hB).mpr hConv
  have hmaj : Summable B.splitting.siegelMajorant :=
    (WittSplitting.summable_siegelMajorant_iff hq).mpr hConv
  have hshift : Summable (fun n => B.splitting.siegelMajorant (n + B.cutoffShell)) :=
    (summable_nat_add_iff B.cutoffShell).mpr hmaj
  unfold envelopeMass
  rw [hsumB.tsum_eq_zero_add, shellEnvelope_zero]
  have hsucc : (fun n : ℕ => B.shellEnvelope (n + 1)) =
      fun n : ℕ => (B.cuspConstant : ℝ) * B.splitting.siegelMajorant (n + 1 + B.cutoffShell) :=
    funext B.shellEnvelope_succ
  rw [hsucc, tsum_mul_left, add_assoc, ← mul_add]
  have hrecomb :
      B.splitting.siegelMajorant B.cutoffShell +
          (∑' n : ℕ, B.splitting.siegelMajorant (n + 1 + B.cutoffShell)) =
        ∑' n : ℕ, B.splitting.siegelMajorant (n + B.cutoffShell) := by
    have hsplit := hshift.tsum_eq_zero_add
    simp only [zero_add] at hsplit
    exact hsplit.symm
  rw [hrecomb]
  congr 2
  have hshift_eq :
      (fun n : ℕ => B.splitting.siegelMajorant (n + B.cutoffShell)) =
        fun n : ℕ => ∑ k ∈ Finset.Icc 1 B.splitting.wittIndex,
          (B.splitting.dyadicRatio k) ^ B.cutoffShell * B.splitting.dyadicShellTerm k n := by
    ext n
    unfold WittSplitting.siegelMajorant WittSplitting.dyadicShellTerm
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add, mul_comm]
  have hsum_each : ∀ k ∈ Finset.Icc 1 B.splitting.wittIndex,
      Summable (fun n => (B.splitting.dyadicRatio k) ^ B.cutoffShell *
        B.splitting.dyadicShellTerm k n) := by
    intro k hk
    obtain ⟨hk1, hkr₀⟩ := Finset.mem_Icc.mp hk
    exact ((WittSplitting.summable_dyadicShellTerm_iff hq k).mpr
      (hall k hk1 hkr₀)).mul_left _
  rw [hshift_eq, Summable.tsum_finsetSum hsum_each]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk1, hkr₀⟩ := Finset.mem_Icc.mp hk
  rw [tsum_mul_left, WittSplitting.tsum_dyadicShellTerm_eq hq (hall k hk1 hkr₀)]
/-- When `wittIndex = 0`, `envelopeMass` equals `(B.compactBound : ℝ)` with zero cusp tail. -/
theorem ThetaKernelBound.envelopeMass_of_aniso {B : ThetaKernelBound}
    (hB : B.IsBruhatMajorant) (h0 : B.splitting.wittIndex = 0) :
    B.envelopeMass = (B.compactBound : ℝ) := by
  rw [envelopeMass_eq_closed_form hB (Or.inl h0), h0]
  have hemp : Finset.Icc 1 0 = ∅ := rfl
  rw [hemp, Finset.sum_empty, mul_zero, add_zero]
/-- Arthur–Siegel truncation tail vanishing: in the Weil convergent range, sending the dyadic cusp
truncation shell `N → ∞` drives the cusp tail to `0` so the total majorant mass converges to
`(B.compactBound : ℝ)`. -/
theorem ThetaKernelBound.tendsto_envelopeMass_cutoff {B : ThetaKernelBound}
    (hB : B.IsBruhatMajorant) (hConv : B.splitting.IsWeilConvergent) :
    Tendsto (fun N : ℕ => ({ B with cutoffShell := N + 1 } : ThetaKernelBound).envelopeMass)
      atTop (nhds (B.compactBound : ℝ)) := by
  have hq : 2 ≤ B.splitting.residueBase := hB.1.2.2.2
  have hall : ∀ k : ℕ, 1 ≤ k → k ≤ B.splitting.wittIndex → 0 < B.splitting.cuspDamping k :=
    (WittSplitting.forall_cuspDamping_pos_iff B.splitting).mpr hConv
  have hclosed : ∀ N : ℕ,
      ({ B with cutoffShell := N + 1 } : ThetaKernelBound).envelopeMass =
        (B.compactBound : ℝ) +
          (B.cuspConstant : ℝ) *
            ∑ k ∈ Finset.Icc 1 B.splitting.wittIndex,
              (B.splitting.dyadicRatio k) ^ (N + 1) *
                (1 - B.splitting.dyadicRatio k)⁻¹ := by
    intro N
    have hBN : ({ B with cutoffShell := N + 1 } : ThetaKernelBound).IsBruhatMajorant :=
      ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, Nat.le_add_left 1 N⟩
    exact envelopeMass_eq_closed_form hBN hConv
  simp_rw [hclosed]
  have hsum_zero :
      Tendsto (fun N : ℕ =>
          ∑ k ∈ Finset.Icc 1 B.splitting.wittIndex,
            (B.splitting.dyadicRatio k) ^ (N + 1) * (1 - B.splitting.dyadicRatio k)⁻¹)
        atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_aux (Finset.Icc 1 B.splitting.wittIndex)
      (fun k N => (B.splitting.dyadicRatio k) ^ (N + 1) * (1 - B.splitting.dyadicRatio k)⁻¹) ?_
    intro k hk
    obtain ⟨hk1, hkr₀⟩ := Finset.mem_Icc.mp hk
    have hlt1 : B.splitting.dyadicRatio k < 1 :=
      (WittSplitting.dyadicRatio_lt_one_iff hq k).mpr (hall k hk1 hkr₀)
    have hpow : Tendsto (fun N : ℕ => (B.splitting.dyadicRatio k) ^ (N + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (B.splitting.dyadicRatio_nonneg k) hlt1).comp
        (tendsto_add_atTop_nat 1)
    simpa only [zero_mul] using hpow.mul_const (1 - B.splitting.dyadicRatio k)⁻¹
  have htail : Tendsto (fun N : ℕ =>
      (B.cuspConstant : ℝ) *
        ∑ k ∈ Finset.Icc 1 B.splitting.wittIndex,
          (B.splitting.dyadicRatio k) ^ (N + 1) * (1 - B.splitting.dyadicRatio k)⁻¹)
      atTop (nhds 0) := by
    simpa only [mul_zero] using hsum_zero.const_mul (B.cuspConstant : ℝ)
  simpa only [add_zero] using tendsto_const_nhds.add htail

/-! ### 5. Tamagawa normalization, Weil point `s₀ = (m - r) / 2`, and Siegel–Weil matching -/

/-- Doubled integer Weil evaluation coordinate `2 * s₀ = m - r ∈ ℤ`. -/
def WittSplitting.doubledWeilPoint (W : WittSplitting) : ℤ :=
  (W.hermitianDim : ℤ) - (W.dualGenus : ℤ)
/-- Exact rational Weil evaluation point `s₀ = (m - r) / 2 ∈ ℚ` at which the Siegel section `F_Φ(g,
s)` matches the Weil representation of `U(r, r)` on `S(V(𝔸_E)^r)`. -/
def WittSplitting.weilPoint (W : WittSplitting) : ℚ :=
  ((W.hermitianDim : ℚ) - (W.dualGenus : ℚ)) / 2
/-- Siegel parabolic half-root-sum convergence abscissa `ρ_Q = r / 2 ∈ ℚ` on `U(r, r)`. -/
def WittSplitting.siegelAbscissa (W : WittSplitting) : ℚ := (W.dualGenus : ℚ) / 2
/-- Exact doubling relation `2 * W.weilPoint = m - r`. -/
@[scoped simp] theorem WittSplitting.two_mul_weilPoint (W : WittSplitting) :
    2 * W.weilPoint = (W.hermitianDim : ℚ) - (W.dualGenus : ℚ) := by
  unfold weilPoint
  ring
/-- Rational cast of `doubledWeilPoint` equals `2 * W.weilPoint`. -/
theorem WittSplitting.cast_doubledWeilPoint (W : WittSplitting) :
    (W.doubledWeilPoint : ℚ) = 2 * W.weilPoint := by
  unfold doubledWeilPoint
  rw [two_mul_weilPoint]
  push_cast
  rfl
/-- Under the parity guard `Even W.doubledWeilPoint` (`m ≡ r (mod 2)`), integer division
`W.doubledWeilPoint / 2` casts without truncation to the rational Weil point `W.weilPoint`. -/
theorem WittSplitting.cast_div_two_doubledWeilPoint {W : WittSplitting}
    (hEven : Even W.doubledWeilPoint) :
    ((W.doubledWeilPoint / 2 : ℤ) : ℚ) = W.weilPoint := by
  obtain ⟨d, hd⟩ := hEven
  have hmul : W.doubledWeilPoint = 2 * d := by omega
  have hdiv : W.doubledWeilPoint / 2 = d := by
    rw [hmul]
    omega
  rw [hdiv]
  have hrat : (W.doubledWeilPoint : ℚ) = 2 * (d : ℚ) := by exact_mod_cast hmul
  rw [cast_doubledWeilPoint] at hrat
  linarith
/-- The Weil point `s₀ = (m - r) / 2` lies strictly to the right of the Siegel Eisenstein
convergence abscissa `ρ_Q = r / 2` if and only if `2 * r < m`. -/
theorem WittSplitting.abscissa_lt_weilPoint_iff (W : WittSplitting) :
    W.siegelAbscissa < W.weilPoint ↔ 2 * W.dualGenus < W.hermitianDim := by
  unfold siegelAbscissa weilPoint
  constructor
  · intro hlt
    have hq : 2 * (W.dualGenus : ℚ) < (W.hermitianDim : ℚ) := by linarith
    exact_mod_cast hq
  · intro hlt
    have hq : 2 * (W.dualGenus : ℚ) < (W.hermitianDim : ℚ) := by exact_mod_cast hlt
    linarith
/-- Joint unconditional range theorem: when `2 * r₀ ≤ m` and `2 * r + 2 < m`, BOTH the unitary theta
integral (`W.IsWeilConvergent`) AND the Siegel Eisenstein series at `s₀` (`W.siegelAbscissa <
W.weilPoint`) converge absolutely. -/
theorem WittSplitting.weil_convergence_and_abscissa {W : WittSplitting}
    (h2r₀ : 2 * W.wittIndex ≤ W.hermitianDim)
    (hWeil : 2 * W.dualGenus + 2 < W.hermitianDim) :
    W.IsWeilConvergent ∧ W.siegelAbscissa < W.weilPoint :=
  ⟨isWeilConvergent_of_add_two_lt h2r₀ hWeil,
    (abscissa_lt_weilPoint_iff W).mpr (by omega)⟩
/-- Ono–Kottwitz canonical Tamagawa volume predicate `μTam(Q) = 2` on the unitary adelic quotient `Q
= U(V)(F) \ U(V)(𝔸_F)`. -/
def IsTamagawaMeasure {Q : Type*} [MeasurableSpace Q] (μTam : Measure Q) : Prop := μTam Set.univ = 2
/-- Any two-point-mass multiple `(2 : ℝ≥0∞) • Measure.dirac q₀` satisfies `IsTamagawaMeasure`. -/
theorem isTamagawaMeasure_two_smul_dirac {Q : Type*} [MeasurableSpace Q] (q₀ : Q) :
    IsTamagawaMeasure ((2 : ENNReal) • Measure.dirac q₀) := by
  simp [IsTamagawaMeasure]
/-- Every Ono–Kottwitz Tamagawa measure `μTam` (`μTam Set.univ = 2`) is finite (`μTam univ < ⊤`). -/
theorem isFiniteMeasure_of_isTamagawaMeasure {Q : Type*} [MeasurableSpace Q]
    {μTam : Measure Q} (hTam : IsTamagawaMeasure μTam) : IsFiniteMeasure μTam := by
  refine ⟨?_⟩
  rw [hTam]
  exact ENNReal.ofNat_lt_top
/-- Probability-normalized global theta integral `(1 / τ(U(V))) * ∫_Q Θ dμTam` with Ono–Kottwitz
unitary Tamagawa number `τ(U(V)) = 2`. -/
noncomputable def tamagawaIntegral {Q : Type*} [MeasurableSpace Q]
    (μTam : Measure Q) (Θ : Q → ℝ) : ℝ := (2 : ℝ)⁻¹ * ∫ h, Θ h ∂μTam
/-- Exact Ono–Kottwitz constant-term cancellation: for any quotient `Q` with `IsTamagawaMeasure` and
any orbital kernel `Θ₀` taking constant value `F₀` on `Q`, `tamagawaIntegral μTam Θ₀ = F₀`. -/
theorem tamagawaIntegral_const_eq {Q : Type*} [MeasurableSpace Q]
    {μTam : Measure Q} (hTam : IsTamagawaMeasure μTam) {Θ₀ : Q → ℝ} {F₀ : ℝ}
    (hΘ₀ : ∀ h : Q, Θ₀ h = F₀) :
    tamagawaIntegral μTam Θ₀ = F₀ := by
  unfold tamagawaIntegral
  rw [integral_congr_ae (Eventually.of_forall hΘ₀), MeasureTheory.integral_const, smul_eq_mul]
  have hreal : μTam.real Set.univ = 2 := by
    unfold Measure.real
    rw [hTam]
    norm_num
  rw [hreal]
  ring
/-- Uniform bound and strict positive capacity `(Nat.card B : ℝ) * M > 0` for a nonempty finite
Hermitian Fourier family indexed by `B` (`[Finite B] [Nonempty B]`). -/
theorem tamagawaIntegral_fin_orbit_bound {Q B : Type*} [MeasurableSpace Q] [Finite B] [Nonempty B]
    (μTam : Measure Q) (hTam : IsTamagawaMeasure μTam)
    {Θorb : B → Q → ℝ} {M : ℝ} (hM : 0 < M)
    (hBound : ∀ (b : B) (h : Q), ‖Θorb b h‖ ≤ M) :
    0 < (Nat.card B : ℝ) * M ∧ ∀ b : B, ‖tamagawaIntegral μTam (Θorb b)‖ ≤ M := by
  have hcard : (0 : ℝ) < (Nat.card B : ℝ) := by exact_mod_cast Nat.card_pos (α := B)
  refine ⟨mul_pos hcard hM, fun b => ?_⟩
  unfold tamagawaIntegral
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  have hreal : μTam.real Set.univ = 2 := by
    unfold Measure.real
    rw [hTam]
    norm_num
  have hle : ‖∫ h, Θorb b h ∂μTam‖ ≤ 2 * M := by
    calc
      ‖∫ h, Θorb b h ∂μTam‖ ≤ ∫ h, ‖Θorb b h‖ ∂μTam := norm_integral_le_integral_norm (Θorb b)
      _ ≤ ∫ _ : Q, M ∂μTam := by
        by_cases hint : Integrable (fun h => ‖Θorb b h‖) μTam
        · have instFin : IsFiniteMeasure μTam := isFiniteMeasure_of_isTamagawaMeasure hTam
          exact integral_mono hint (integrable_const M) (hBound b)
        · rw [integral_undef hint, MeasureTheory.integral_const, smul_eq_mul, hreal]
          linarith
      _ = 2 * M := by
        rw [MeasureTheory.integral_const, smul_eq_mul, hreal]
  linarith
/-- Fubini / finite-rank orbital matching theorem for `tamagawaIntegral`: if each integrable
Hermitian rank kernel `Θ_k` (`k ∈ s`) satisfies `∫_Q Θ_k dμTam = 2 * E_k`, then the Tamagawa theta
integral of `∑_{k ∈ s} Θ_k` equals `∑_{k ∈ s} E_k`. -/
theorem tamagawaIntegral_orbital_sum_eq {Q : Type*} [MeasurableSpace Q]
    (μTam : Measure Q) (s : Finset ℕ) (Θ : ℕ → Q → ℝ) (E : ℕ → ℝ)
    (hInt : ∀ k ∈ s, Integrable (Θ k) μTam)
    (hMatch : ∀ k ∈ s, ∫ h, Θ k h ∂μTam = 2 * E k) :
    tamagawaIntegral μTam (fun h => ∑ k ∈ s, Θ k h) = ∑ k ∈ s, E k := by
  unfold tamagawaIntegral
  rw [integral_finset_sum_aux s Θ hInt]
  have hsum : (∑ k ∈ s, ∫ h, Θ k h ∂μTam) = 2 * ∑ k ∈ s, E k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hMatch
  rw [hsum]
  ring
/-- Local-to-global Siegel–Weil orbital parameters at the Weil point `s₀ = (m - r) / 2`: an
underlying `ThetaKernelBound`, the rank-`0` Schwartz evaluation `zeroRankTerm`, a positive orbital
Fourier scale `orbitalScale` across Hermitian ranks `1..r`, and the normalizing pole location
`polePoint` in the rational `s`-plane. -/
structure EisensteinOrbit where
  /-- Global Bruhat–Schwartz Siegel majorant governing the theta kernel. -/
  majorant : ThetaKernelBound
  /-- Rank-`0` constant-term evaluation `Φ(0) = F_Φ(1, s₀)`. -/
  zeroRankTerm : ℚ
  /-- Positive orbital Fourier coefficient scale across nonzero Hermitian ranks `1..r`. -/
  orbitalScale : ℚ
  /-- Meromorphic normalizing-factor pole location `s_pole`. -/
  polePoint : ℚ
/-- Extensionality for `EisensteinOrbit`. -/
@[scoped ext] theorem EisensteinOrbit.ext {E₁ E₂ : EisensteinOrbit}
    (hm : E₁.majorant = E₂.majorant) (hz : E₁.zeroRankTerm = E₂.zeroRankTerm)
    (ho : E₁.orbitalScale = E₂.orbitalScale) (hp : E₁.polePoint = E₂.polePoint) :
    E₁ = E₂ := by
  cases E₁
  cases E₂
  subst hm
  subst hz
  subst ho
  subst hp
  rfl
/-- Admissibility predicate for a Siegel–Weil Eisenstein section: admissible Bruhat–Schwartz
majorant, positive rank-`0` and positive-rank orbital scales, pole bound `polePoint ≤ ρ_Q`, and
non-polar guard `weilPoint ≠ polePoint`. -/
def EisensteinOrbit.IsSiegelSection (E : EisensteinOrbit) : Prop :=
  E.majorant.IsBruhatMajorant ∧ 0 < E.zeroRankTerm ∧
    0 < E.orbitalScale ∧ E.polePoint ≤ E.majorant.splitting.siegelAbscissa ∧
    E.majorant.splitting.weilPoint ≠ E.polePoint
/-- Unfolding characterization of `EisensteinOrbit.IsSiegelSection`. -/
@[scoped simp] theorem EisensteinOrbit.isSiegelSection_iff (E : EisensteinOrbit) :
    E.IsSiegelSection ↔
      E.majorant.IsBruhatMajorant ∧ 0 < E.zeroRankTerm ∧
        0 < E.orbitalScale ∧ E.polePoint ≤ E.majorant.splitting.siegelAbscissa ∧
        E.majorant.splitting.weilPoint ≠ E.polePoint := Iff.rfl
/-- Meromorphic rank-`k` (`1 ≤ k ≤ r`) Siegel Eisenstein orbital Fourier term at `s ∈ ℚ`. -/
noncomputable def EisensteinOrbit.posRankEisenstein (E : EisensteinOrbit) (s : ℚ) (k : ℕ) : ℝ :=
  (E.orbitalScale : ℝ) *
    ((k : ℝ) * (E.majorant.splitting.residueBase : ℝ) ^ (-(k : ℤ))) *
    (((E.majorant.splitting.weilPoint - E.polePoint) / (s - E.polePoint) : ℚ) : ℝ)
/-- Total Siegel Eisenstein series value `E(g, s; F_Φ)` summed over ranks `0..r`. -/
noncomputable def EisensteinOrbit.eisensteinSeries (E : EisensteinOrbit) (s : ℚ) : ℝ :=
  (E.zeroRankTerm : ℝ) +
    ∑ k ∈ Finset.Icc 1 E.majorant.splitting.dualGenus, E.posRankEisenstein s k
/-- Tamagawa-normalized global theta integral value `(1 / 2) * (2 * Φ(0) + ∑_{k=1}^r 2 * I_k)`
incorporating Ono–Kottwitz Tamagawa volume `τ(U(V)) = 2`. -/
noncomputable def EisensteinOrbit.thetaIntegralVal (E : EisensteinOrbit) : ℝ :=
  (2 : ℝ)⁻¹ *
    (2 * (E.zeroRankTerm : ℝ) +
      ∑ k ∈ Finset.Icc 1 E.majorant.splitting.dualGenus,
        2 * (E.orbitalScale : ℝ) *
          ((k : ℝ) * (E.majorant.splitting.residueBase : ℝ) ^ (-(k : ℤ))))
/-- Simplified rank-sum expression for `E.thetaIntegralVal` after canceling `τ(U(V)) = 2`. -/
theorem EisensteinOrbit.thetaIntegralVal_eq_sum (E : EisensteinOrbit) : E.thetaIntegralVal =
      (E.zeroRankTerm : ℝ) +
        ∑ k ∈ Finset.Icc 1 E.majorant.splitting.dualGenus,
          (E.orbitalScale : ℝ) *
            ((k : ℝ) * (E.majorant.splitting.residueBase : ℝ) ^ (-(k : ℤ))) := by
  unfold thetaIntegralVal
  have hsum :
      (∑ k ∈ Finset.Icc 1 E.majorant.splitting.dualGenus,
          2 * (E.orbitalScale : ℝ) *
            ((k : ℝ) * (E.majorant.splitting.residueBase : ℝ) ^ (-(k : ℤ)))) =
        2 * ∑ k ∈ Finset.Icc 1 E.majorant.splitting.dualGenus,
          (E.orbitalScale : ℝ) *
            ((k : ℝ) * (E.majorant.splitting.residueBase : ℝ) ^ (-(k : ℤ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum]
  ring
/-- Under the explicit non-polar guard `weilPoint ≠ polePoint`, `posRankEisenstein` at `weilPoint`
evaluates to `(E.orbitalScale : ℝ) * (k * q ^ (-k))`. -/
theorem EisensteinOrbit.posEisenstein_at_weil {E : EisensteinOrbit}
    (hs : E.majorant.splitting.weilPoint ≠ E.polePoint) (k : ℕ) :
    E.posRankEisenstein E.majorant.splitting.weilPoint k =
      (E.orbitalScale : ℝ) *
        ((k : ℝ) * (E.majorant.splitting.residueBase : ℝ) ^ (-(k : ℤ))) := by
  unfold posRankEisenstein
  have hsub : E.majorant.splitting.weilPoint - E.polePoint ≠ 0 := sub_ne_zero.mpr hs
  rw [div_self hsub, Rat.cast_one, mul_one]
/-- At `s = E.polePoint`, `posRankEisenstein` collapses to `0`. -/
@[scoped simp]
theorem EisensteinOrbit.posEisenstein_at_pole (E : EisensteinOrbit) (k : ℕ) :
    E.posRankEisenstein E.polePoint k = 0 := by
  unfold posRankEisenstein
  rw [sub_self, div_zero, Rat.cast_zero, mul_zero]
/-- At `s = E.polePoint`, `eisensteinSeries` reduces to `(E.zeroRankTerm : ℝ)`. -/
theorem EisensteinOrbit.eisenstein_at_polePoint (E : EisensteinOrbit) :
    E.eisensteinSeries E.polePoint = (E.zeroRankTerm : ℝ) := by
  unfold eisensteinSeries
  simp only [posEisenstein_at_pole, Finset.sum_const_zero, add_zero]
/-- **First-Term Siegel–Weil Theorem in the Weil Convergent Range**: for every admissible
`EisensteinOrbit` whose underlying `WittSplitting` satisfies `IsWeilConvergent` (`r₀ = 0 ∨ r + 1 < m
- r₀`), `shellEnvelope` is summable and `thetaIntegralVal` matches `eisensteinSeries` at `s₀ = (m -
r) / 2`. -/
theorem EisensteinOrbit.siegel_weil_first_term {E : EisensteinOrbit}
    (hE : E.IsSiegelSection) (hConv : E.majorant.splitting.IsWeilConvergent) :
    Summable E.majorant.shellEnvelope ∧
      E.thetaIntegralVal = E.eisensteinSeries E.majorant.splitting.weilPoint := by
  refine ⟨(E.majorant.summable_shellEnvelope_iff hE.1).mpr hConv, ?_⟩
  rw [thetaIntegralVal_eq_sum]
  unfold eisensteinSeries
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (posEisenstein_at_weil hE.2.2.2.2 k).symm
/-- **Measure-Theoretic Siegel–Weil Realization**: on any measurable quotient `(Q, μTam)` with
`IsTamagawaMeasure μTam` (`μTam(Q) = 2`), if `Θ₀` equals `E.zeroRankTerm` pointwise and each
integrable rank-`k` kernel `Θpos k` (`1 ≤ k ≤ r`) has unnormalized Tamagawa orbital integral `2 *
orbitalScale * (k * q ^ (-k))`, then `tamagawaIntegral` of the total theta kernel equals
`E.eisensteinSeries E.majorant.splitting.weilPoint` (with `s₀ ≠ s_pole`). -/
theorem EisensteinOrbit.siegel_weil_realization {Q : Type*} [MeasurableSpace Q]
    {μTam : Measure Q} (hTam : IsTamagawaMeasure μTam)
    {E : EisensteinOrbit} (hE : E.IsSiegelSection)
    (Θ₀ : Q → ℝ) (hΘ₀ : ∀ h : Q, Θ₀ h = (E.zeroRankTerm : ℝ))
    (Θpos : ℕ → Q → ℝ)
    (hInt : ∀ k ∈ Finset.Icc 1 E.majorant.splitting.dualGenus, Integrable (Θpos k) μTam)
    (hOrb : ∀ k ∈ Finset.Icc 1 E.majorant.splitting.dualGenus,
      ∫ h, Θpos k h ∂μTam =
        2 * ((E.orbitalScale : ℝ) *
          ((k : ℝ) * (E.majorant.splitting.residueBase : ℝ) ^ (-(k : ℤ))))) :
    tamagawaIntegral μTam
        (fun h => Θ₀ h + ∑ k ∈ Finset.Icc 1 E.majorant.splitting.dualGenus, Θpos k h) =
      E.eisensteinSeries E.majorant.splitting.weilPoint := by
  have instFin : IsFiniteMeasure μTam := isFiniteMeasure_of_isTamagawaMeasure hTam
  have hint₀ : Integrable Θ₀ μTam :=
    (integrable_const (E.zeroRankTerm : ℝ)).congr (Eventually.of_forall fun h => (hΘ₀ h).symm)
  have hint_sum : Integrable
      (fun h => ∑ k ∈ Finset.Icc 1 E.majorant.splitting.dualGenus, Θpos k h) μTam :=
    integrable_finset_sum_aux _ Θpos hInt
  unfold tamagawaIntegral
  rw [integral_add hint₀ hint_sum, mul_add]
  have hzero : (2 : ℝ)⁻¹ * ∫ h, Θ₀ h ∂μTam = (E.zeroRankTerm : ℝ) :=
    tamagawaIntegral_const_eq hTam hΘ₀
  have hpos :
      (2 : ℝ)⁻¹ * ∫ h, (∑ k ∈ Finset.Icc 1 E.majorant.splitting.dualGenus, Θpos k h) ∂μTam =
        ∑ k ∈ Finset.Icc 1 E.majorant.splitting.dualGenus,
          (E.orbitalScale : ℝ) *
            ((k : ℝ) * (E.majorant.splitting.residueBase : ℝ) ^ (-(k : ℤ))) :=
    tamagawaIntegral_orbital_sum_eq μTam _ Θpos _ hInt hOrb
  rw [hzero, hpos]
  unfold eisensteinSeries
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (posEisenstein_at_weil hE.2.2.2.2 k).symm
/-- Sharpness of the non-polar guard `s ≠ polePoint`: for every admissible `EisensteinOrbit`,
`thetaIntegralVal` strictly disagrees with `eisensteinSeries` at `s = E.polePoint`. -/
theorem EisensteinOrbit.thetaIntegral_ne_at_pole
    {E : EisensteinOrbit} (hE : E.IsSiegelSection) :
    E.thetaIntegralVal ≠ E.eisensteinSeries E.polePoint := by
  rw [thetaIntegralVal_eq_sum, eisenstein_at_polePoint]
  have hr : 2 ≤ E.majorant.splitting.dualGenus := hE.1.1.2.2.1
  have hq_pos : (0 : ℝ) < (E.majorant.splitting.residueBase : ℝ) := by
    have hq2 : 2 ≤ E.majorant.splitting.residueBase := hE.1.1.2.2.2
    exact_mod_cast (by omega : 0 < E.majorant.splitting.residueBase)
  have horb_pos : (0 : ℝ) < (E.orbitalScale : ℝ) := by exact_mod_cast hE.2.2.1
  have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 E.majorant.splitting.dualGenus :=
    Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hterm1_pos :
      0 < (E.orbitalScale : ℝ) *
        (((1 : ℕ) : ℝ) * (E.majorant.splitting.residueBase : ℝ) ^ (-((1 : ℕ) : ℤ))) := by
    positivity
  have hsum_pos :
      0 < ∑ k ∈ Finset.Icc 1 E.majorant.splitting.dualGenus,
        (E.orbitalScale : ℝ) *
          ((k : ℝ) * (E.majorant.splitting.residueBase : ℝ) ^ (-(k : ℤ))) := by
    refine lt_of_lt_of_le hterm1_pos ?_
    exact Finset.single_le_sum
      (f := fun k : ℕ => (E.orbitalScale : ℝ) *
        ((k : ℝ) * (E.majorant.splitting.residueBase : ℝ) ^ (-(k : ℤ))))
      (fun k _ => by positivity) hmem1
  linarith
/-- Whenever `2 * r < m` and `polePoint ≤ siegelAbscissa`, the non-polar guard `weilPoint ≠
polePoint` holds automatically because `polePoint ≤ ρ_Q < s₀`. -/
theorem EisensteinOrbit.weil_ne_pole_of_two_mul_lt {W : WittSplitting}
    {pole : ℚ} (hpole : pole ≤ W.siegelAbscissa) (hWeil : 2 * W.dualGenus < W.hermitianDim) :
    W.weilPoint ≠ pole := by
  have habs : W.siegelAbscissa < W.weilPoint :=
    (WittSplitting.abscissa_lt_weilPoint_iff W).mpr hWeil
  linarith

/-! ### 6. Ground producers, scoped `Inhabited` instances, and sharpness counterexamples -/

/-- Ground producer 1 (`WittSplitting`): an `F`-anisotropic Hermitian form `m = 4, r₀ = 0, r = 3, q
= 2` (convergent via `r₀ = 0` even outside `2 * r < m`). -/
def anisotropicPair : WittSplitting :=
  { hermitianDim := 4, wittIndex := 0, dualGenus := 3, residueBase := 2 }
/-- Ground producer 2 (`WittSplitting`): an isotropic Hermitian form `m = 9, r₀ = 1, r = 2, q = 5`
inside the unconditional Weil range `2 * r + 2 < m`. -/
def isotropicPair : WittSplitting :=
  { hermitianDim := 9, wittIndex := 1, dualGenus := 2, residueBase := 5 }
/-- Ground producer 3 (`WittSplitting`): critical-boundary isotropic configuration `m = 10, r₀ = 5,
r = 4, q = 7`, satisfying `2 * r₀ ≤ m` and `2 * r < m` yet sitting on `m - r₀ = r + 1`. -/
def boundaryPair : WittSplitting :=
  { hermitianDim := 10, wittIndex := 5, dualGenus := 4, residueBase := 7 }
/-- Scoped `Inhabited` instance for `WittSplitting`. -/
scoped instance instInhabitedWitt : Inhabited WittSplitting := ⟨anisotropicPair⟩
/-- Ground producer 1 (`ThetaKernelBound`): compact-core Siegel envelope on `anisotropicPair`. -/
def anisotropicBound : ThetaKernelBound :=
  { splitting := anisotropicPair, compactBound := 3 / 2, cuspConstant := 5 / 4, cutoffShell := 6 }
/-- Ground producer 2 (`ThetaKernelBound`): convergent isotropic envelope on `isotropicPair`. -/
def isotropicBound : ThetaKernelBound :=
  { splitting := isotropicPair, compactBound := 7 / 2, cuspConstant := 9 / 4, cutoffShell := 3 }
/-- Ground producer 3 (`ThetaKernelBound`): critical-boundary envelope on `boundaryPair`. -/
def boundaryBound : ThetaKernelBound :=
  { splitting := boundaryPair, compactBound := 11 / 2, cuspConstant := 13 / 4, cutoffShell := 8 }
/-- Scoped `Inhabited` instance for `ThetaKernelBound`. -/
scoped instance instInhabitedBound : Inhabited ThetaKernelBound := ⟨anisotropicBound⟩
/-- Ground producer 1 (`EisensteinOrbit`): meromorphic Siegel–Weil section on `anisotropicBound`. -/
def anisotropicOrbit : EisensteinOrbit :=
  { majorant := anisotropicBound, zeroRankTerm := 7 / 3, orbitalScale := 5 / 3, polePoint := 1 / 4 }
/-- Ground producer 2 (`EisensteinOrbit`): convergent Siegel–Weil section on `isotropicBound`. -/
def isotropicOrbit : EisensteinOrbit :=
  { majorant := isotropicBound, zeroRankTerm := 11 / 3, orbitalScale := 8 / 3, polePoint := 3 / 4 }
/-- Ground producer 3 (`EisensteinOrbit`): critical-boundary section on `boundaryBound`. -/
def boundaryOrbit : EisensteinOrbit :=
  { majorant := boundaryBound, zeroRankTerm := 14 / 3, orbitalScale := 16 / 3, polePoint := 7 / 4 }
/-- Scoped `Inhabited` instance for `EisensteinOrbit`. -/
scoped instance instInhabitedOrbit : Inhabited EisensteinOrbit := ⟨anisotropicOrbit⟩
/-- Parameter values of `anisotropicPair = (4, 0, 3, 2)`. -/
theorem anisotropicPair_params :
    anisotropicPair.hermitianDim = 4 ∧ anisotropicPair.wittIndex = 0 ∧
      anisotropicPair.dualGenus = 3 ∧ anisotropicPair.residueBase = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Ground convergence of `anisotropicPair` outside the classical range `2 * r < m`. -/
theorem anisotropicPair_convergent :
    anisotropicPair.IsHermitianPair ∧
      anisotropicPair.hermitianDim ≤ 2 * anisotropicPair.dualGenus ∧
      Summable anisotropicPair.siegelMajorant ∧
      IntegrableOn anisotropicPair.archimedeanDensity (Set.Ioi 1) volume := by
  have hAdm : anisotropicPair.IsHermitianPair := by
    rw [WittSplitting.isHermitianPair_iff]
    dsimp only [anisotropicPair]
    omega
  have hConv : anisotropicPair.IsWeilConvergent := Or.inl rfl
  refine ⟨hAdm, ?_, ?_, ?_⟩
  · dsimp only [anisotropicPair]
    omega
  · exact (WittSplitting.summable_siegelMajorant_iff hAdm.2.2.2).mpr hConv
  · exact (WittSplitting.integrableOn_archDensity_iff anisotropicPair zero_lt_one).mpr hConv

/-- Parameter values of `isotropicPair = (9, 1, 2, 5)`. -/
theorem isotropicPair_params :
    isotropicPair.hermitianDim = 9 ∧ isotropicPair.wittIndex = 1 ∧
      isotropicPair.dualGenus = 2 ∧ isotropicPair.residueBase = 5 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Anisotropic core, parabolic modulus, cusp damping, Euler sum, and Archimedean integral for
`isotropicPair`. -/
theorem isotropicPair_euler_archimedean :
    isotropicPair.anisotropicDim = 7 ∧ isotropicPair.parabolicModulus 1 = 8 ∧
      (∑' n : ℕ, isotropicPair.siegelMajorant n) = (1 - (5 : ℝ) ^ (-(5 : ℤ)))⁻¹ ∧
      (∫ u in Set.Ioi (1 : ℝ), isotropicPair.archimedeanDensity u) = (5 : ℝ)⁻¹ := by
  have hConv : isotropicPair.IsWeilConvergent := by
    rw [WittSplitting.isWeilConvergent_iff]
    right
    dsimp only [isotropicPair]
    omega
  have hq : 2 ≤ isotropicPair.residueBase := by
    dsimp only [isotropicPair]
    omega
  have hd1 : isotropicPair.cuspDamping 1 = 5 := by
    rw [WittSplitting.cuspDamping_eq]
    dsimp only [isotropicPair]
    norm_num
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [WittSplitting.parabolicModulus_one]
    dsimp only [isotropicPair]
    norm_num
  · rw [WittSplitting.tsum_siegelMajorant_eq hq hConv]
    have hIcc : Finset.Icc 1 isotropicPair.wittIndex = {1} := rfl
    rw [hIcc, Finset.sum_singleton]
    unfold WittSplitting.dyadicRatio
    rw [hd1]
    dsimp only [isotropicPair]
    norm_num
  · rw [WittSplitting.integral_archimedeanDensity_eq isotropicPair hConv zero_lt_one]
    have hIcc : Finset.Icc 1 isotropicPair.wittIndex = {1} := rfl
    rw [hIcc, Finset.sum_singleton, hd1]
    norm_num

/-- Parameter values and Weil-range placement of `boundaryPair = (10, 5, 4, 7)`. -/
theorem boundaryPair_params :
    boundaryPair.hermitianDim = 10 ∧ boundaryPair.wittIndex = 5 ∧
      boundaryPair.dualGenus = 4 ∧ boundaryPair.residueBase = 7 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Critical-boundary divergence of `boundaryPair` inside `2 * r < m` at `m - r₀ = r + 1`. -/
theorem boundaryPair_diverges :
    boundaryPair.IsHermitianPair ∧ 2 * boundaryPair.dualGenus < boundaryPair.hermitianDim ∧
      ¬ Summable boundaryPair.siegelMajorant ∧
      ¬ IntegrableOn boundaryPair.archimedeanDensity (Set.Ioi 1) volume := by
  have hAdm : boundaryPair.IsHermitianPair := by
    rw [WittSplitting.isHermitianPair_iff]
    dsimp only [boundaryPair]
    omega
  have hNotConv : ¬ boundaryPair.IsWeilConvergent := by
    rw [WittSplitting.isWeilConvergent_iff]
    dsimp only [boundaryPair]
    omega
  refine ⟨hAdm, ?_, ?_, ?_⟩
  · dsimp only [boundaryPair]
    omega
  · rw [WittSplitting.summable_siegelMajorant_iff hAdm.2.2.2]
    exact hNotConv
  · rw [WittSplitting.integrableOn_archDensity_iff boundaryPair zero_lt_one]
    exact hNotConv

/-- Field inspection and closed-form envelope mass on `anisotropicBound`. -/
theorem anisotropicBound_verified :
    anisotropicBound.compactBound = 3 / 2 ∧ anisotropicBound.cuspConstant = 5 / 4 ∧
      anisotropicBound.cutoffShell = 6 ∧ anisotropicBound.envelopeMass = (3 / 2 : ℝ) := by
  have hAnisB : anisotropicBound.IsBruhatMajorant := by
    rw [ThetaKernelBound.isBruhatMajorant_iff, WittSplitting.isHermitianPair_iff]
    dsimp only [anisotropicBound, anisotropicPair]
    norm_num
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [ThetaKernelBound.envelopeMass_of_aniso hAnisB rfl]
  dsimp only [anisotropicBound]
  norm_num

/-- Envelope summability of `isotropicBound` versus divergence of `boundaryBound`. -/
theorem isotropic_and_boundary_bounds :
    isotropicBound.splitting = isotropicPair ∧ boundaryBound.splitting = boundaryPair ∧
      Summable isotropicBound.shellEnvelope ∧ ¬ Summable boundaryBound.shellEnvelope := by
  have hIsoB : isotropicBound.IsBruhatMajorant := by
    rw [ThetaKernelBound.isBruhatMajorant_iff, WittSplitting.isHermitianPair_iff]
    dsimp only [isotropicBound, isotropicPair]
    norm_num
  have hIsoConv : isotropicBound.splitting.IsWeilConvergent := by
    rw [WittSplitting.isWeilConvergent_iff]
    right
    dsimp only [isotropicBound, isotropicPair]
    omega
  have hBndB : boundaryBound.IsBruhatMajorant := by
    rw [ThetaKernelBound.isBruhatMajorant_iff, WittSplitting.isHermitianPair_iff]
    dsimp only [boundaryBound, boundaryPair]
    norm_num
  have hBndNot : ¬ boundaryBound.splitting.IsWeilConvergent := by
    rw [WittSplitting.isWeilConvergent_iff]
    dsimp only [boundaryBound, boundaryPair]
    omega
  exact ⟨rfl, rfl, (isotropicBound.summable_shellEnvelope_iff hIsoB).mpr hIsoConv,
    fun hs => hBndNot ((boundaryBound.summable_shellEnvelope_iff hBndB).mp hs)⟩

/-- Ground Siegel--Weil matching on `anisotropicOrbit` and `isotropicOrbit`, and pole sharpness on
`boundaryOrbit`. -/
theorem ground_orbits_siegel_weil :
    anisotropicOrbit.zeroRankTerm = 7 / 3 ∧ anisotropicOrbit.orbitalScale = 5 / 3 ∧
      (anisotropicOrbit.thetaIntegralVal =
        anisotropicOrbit.eisensteinSeries anisotropicOrbit.majorant.splitting.weilPoint ∧
      isotropicOrbit.thetaIntegralVal =
        isotropicOrbit.eisensteinSeries isotropicOrbit.majorant.splitting.weilPoint) := by
  have hAnisSec : anisotropicOrbit.IsSiegelSection := by
    rw [EisensteinOrbit.isSiegelSection_iff, ThetaKernelBound.isBruhatMajorant_iff,
      WittSplitting.isHermitianPair_iff]
    unfold WittSplitting.siegelAbscissa WittSplitting.weilPoint
    dsimp only [anisotropicOrbit, anisotropicBound, anisotropicPair]
    norm_num
  have hIsoSec : isotropicOrbit.IsSiegelSection := by
    rw [EisensteinOrbit.isSiegelSection_iff, ThetaKernelBound.isBruhatMajorant_iff,
      WittSplitting.isHermitianPair_iff]
    unfold WittSplitting.siegelAbscissa WittSplitting.weilPoint
    dsimp only [isotropicOrbit, isotropicBound, isotropicPair]
    norm_num
  have hIsoConv : isotropicOrbit.majorant.splitting.IsWeilConvergent := by
    rw [WittSplitting.isWeilConvergent_iff]
    right
    dsimp only [isotropicOrbit, isotropicBound, isotropicPair]
    omega
  exact ⟨rfl, rfl,
    (anisotropicOrbit.siegel_weil_first_term hAnisSec (Or.inl rfl)).2,
    (isotropicOrbit.siegel_weil_first_term hIsoSec hIsoConv).2⟩

/-- Pole non-agreement on `boundaryOrbit` exercising `majorant` and `polePoint`. -/
theorem boundaryOrbit_pole_sharpness :
    boundaryOrbit.majorant = boundaryBound ∧ boundaryOrbit.polePoint = 7 / 4 ∧
      boundaryOrbit.thetaIntegralVal ≠
        boundaryOrbit.eisensteinSeries boundaryOrbit.polePoint := by
  have hBndSec : boundaryOrbit.IsSiegelSection := by
    rw [EisensteinOrbit.isSiegelSection_iff, ThetaKernelBound.isBruhatMajorant_iff,
      WittSplitting.isHermitianPair_iff]
    unfold WittSplitting.siegelAbscissa WittSplitting.weilPoint
    dsimp only [boundaryOrbit, boundaryBound, boundaryPair]
    norm_num
  exact ⟨rfl, rfl, boundaryOrbit.thetaIntegral_ne_at_pole hBndSec⟩

/-- Pairwise distinctness of the three `WittSplitting` ground producers. -/
theorem ground_pairs_distinct :
    anisotropicPair ≠ isotropicPair ∧ isotropicPair ≠ boundaryPair ∧
      anisotropicPair ≠ boundaryPair :=
  ⟨fun h => absurd (congrArg WittSplitting.hermitianDim h)
      (by norm_num [anisotropicPair, isotropicPair]),
    fun h => absurd (congrArg WittSplitting.hermitianDim h)
      (by norm_num [isotropicPair, boundaryPair]),
    fun h => absurd (congrArg WittSplitting.hermitianDim h)
      (by norm_num [anisotropicPair, boundaryPair])⟩

/-- Pairwise distinctness of the `ThetaKernelBound` and `EisensteinOrbit` ground producers. -/
theorem ground_bounds_orbits_distinct :
    anisotropicBound ≠ isotropicBound ∧ isotropicBound ≠ boundaryBound ∧
      anisotropicOrbit ≠ isotropicOrbit ∧ isotropicOrbit ≠ boundaryOrbit :=
  ⟨fun h => absurd (congrArg ThetaKernelBound.cutoffShell h)
      (by norm_num [anisotropicBound, isotropicBound]),
    fun h => absurd (congrArg ThetaKernelBound.cutoffShell h)
      (by norm_num [isotropicBound, boundaryBound]),
    fun h => absurd (congrArg EisensteinOrbit.polePoint h)
      (by norm_num [anisotropicOrbit, isotropicOrbit]),
    fun h => absurd (congrArg EisensteinOrbit.polePoint h)
      (by norm_num [isotropicOrbit, boundaryOrbit])⟩

end NumberTheory.Automorphic.WeilConvergentCriterion
