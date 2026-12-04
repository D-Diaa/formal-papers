module

public import PaperLib.Optimization.MonotoneOperator.StandardInterference.Basic
public import PaperLib.Optimization.MonotoneOperator.StandardInterference.MatrixResolvent
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concave SIF Jacobians, Geometric Convergence, and Log-Log Convex Operators

Differential, spectral, geometric-convergence, and logarithmic operators for differentiable,
concave, and log-log convex standard interference functions (SIFs), formalized in Lean under
standard Lean axioms:

1. **Coordinate Jacobian Matrix (`PaperLib.Optimization.jacobianMatrix`)**: entrywise Fréchet
   partial derivatives `fderiv ℝ (fun q ↦ I q i) p (Pi.single j 1)`, coordinate-basis directional
   derivative expansion, entrywise nonnegativity from monotonicity, concave tangent-plane bounds
   on `nonnegOrthant ι`, and sub-unit Jacobian spectral radius `ρ(J(p*)) < 1` at fixed points.
2. **Geometric Convergence of Concave Differentiable SIFs (Krause 2001)**: global geometric
   convergence on `Set.Icc 0 pStar` under a uniform Jacobian bound, and geometric convergence
   `|(I^[t] q₀) i - pStar i| ≤ C * θ ^ t` (`θ ∈ (0, 1)`) from every `q₀ ∈ nonnegOrthant ι`
   when `I` is differentiable at `pStar` (in particular, when `I` is `C^1` on
   `positiveOrthant ι`).
3. **Log-Log Convex Interference Operators (Boche–Schubert 2008)**:
   `IsLogLogConvexInterference`, `IsPosLogLogConvexInterference`, `logInterferenceMap`,
   `logResidualOp`, and fixed-point / feasibility characterizations in logarithmic coordinates.

## Main definitions

- `PaperLib.Optimization.jacobianMatrix`: entrywise coordinate Fréchet Jacobian matrix.
- `PaperLib.Optimization.IsLogLogConvexInterference`: log-log convex standard interference
  function on `nonnegOrthant ι`.
- `PaperLib.Optimization.IsPosLogLogConvexInterference`: positive log-log convex standard
  interference function on `positiveOrthant ι`.
- `PaperLib.Optimization.logInterferenceMap`: logarithmic coordinate interference operator
  `y ↦ coordLog (I (coordExp y))`.
- `PaperLib.Optimization.logResidualOp`: logarithmic residual operator
  `y ↦ y - coordLog (I (coordExp y))`.

## Main results

- `PaperLib.Optimization.jacobianMatrix_def`, `PaperLib.Optimization.jacobianMatrix_apply`,
  `PaperLib.Optimization.fderiv_coord_eq_dotProduct_jacobianMatrix`,
  `PaperLib.Optimization.jacobianMatrix_mulVec_apply`,
  `PaperLib.Optimization.jacobianMatrix_nonneg_of_mono`,
  `PaperLib.Optimization.IsStandardInterference.jacobianMatrix_nonneg`,
  `PaperLib.Optimization.IsPosStandardInterference.jacobianMatrix_nonneg`,
  `PaperLib.Optimization.sub_le_jacobianMatrix_mulVec_sub_of_concaveOn`,
  `PaperLib.Optimization.jacobianMatrix_mulVec_le_sub_zero_of_concaveOn`,
  `PaperLib.Optimization.jacobianMatrix_mulVec_lt_of_fixedPoint`,
  `PaperLib.Optimization.spectralRadius_jacobianMatrix_lt_one_of_fixedPoint`,
  `PaperLib.Optimization.nonnegSpectralRadius_jacobianMatrix_lt_one_of_fixedPoint`.
- `PaperLib.Optimization.IsStandardInterference.sub_le_jacobianMatrix_mulVec_sub_of_concaveOn`,
  `PaperLib.Optimization.IsStandardInterference.geometric_rate_on_Icc_of_concave`,
  `PaperLib.Optimization.IsStandardInterference.exists_global_geometric_rate_on_Icc_of_concave`,
  `PaperLib.Optimization.isOpen_positiveOrthant`,
  `PaperLib.Optimization.IsStandardInterference.exists_uniform_geometric_rate_of_differentiableAt`,
  `PaperLib.Optimization.IsStandardInterference.exists_uniform_geometric_rate_of_concave`,
  `PaperLib.Optimization.IsStandardInterference.exists_geometric_rate_of_differentiableAt`,
  `PaperLib.Optimization.IsStandardInterference.exists_geometric_rate_of_concave`.
- `PaperLib.Optimization.isLogLogConvexInterference_iff`,
  `PaperLib.Optimization.isLogLogConvexInterference_def`,
  `PaperLib.Optimization.isPosLogLogConvexInterference_iff`,
  `PaperLib.Optimization.isPosLogLogConvexInterference_def`,
  `PaperLib.Optimization.IsLogLogConvexInterference.toIsPosLogLogConvexInterference`,
  `PaperLib.Optimization.logInterferenceMap_def`, `PaperLib.Optimization.logInterferenceMap_apply`,
  `PaperLib.Optimization.logResidualOp_def`, `PaperLib.Optimization.logResidualOp_apply`,
  `PaperLib.Optimization.IsPosStandardInterference.logResidualOp_eq_zero_iff`,
  `PaperLib.Optimization.IsPosStandardInterference.logResidualOp_nonneg_iff`.

## References

- Bas Lemmens and Roger D. Nussbaum, *Nonlinear Perron–Frobenius Theory*, Cambridge Tracts in
  Mathematics 189, Cambridge University Press, 2012, doi:10.1017/cbo9781139026079.
- Abraham Berman and Robert J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*,
  SIAM, 1994, doi:10.1137/1.9781611971262.
- Ulrich Krause, *Concave Perron–Frobenius Theory and applications*, Nonlinear Analysis 47 (2001),
  1457–1466, doi:10.1016/s0362-546x(01)00281-4.
- Roger D. Nussbaum, *Hilbert's projective metric and iterated nonlinear maps*, Memoirs of the
  American Mathematical Society 75 (1988), no. 391, doi:10.1090/memo/0391.
- A. C. Thompson, *On Certain Contraction Mappings in a Partially Ordered Vector Space*,
  Proceedings of the American Mathematical Society 14 (1963), 438–443,
  doi:10.1090/s0002-9939-1963-0149237-7.
- Holger Boche and Martin Schubert, *A General Duality Theory for Uplink and Downlink Beamforming*,
  IEEE Transactions on Information Theory 54 (2008), 5424–5438.
- Jiadian Zhang, Yanxiang Jiang, Peng Li, Fu-Chun Zheng, and Xiaohu You, *Energy Efficient Power
  Allocation in Massive MIMO Systems Based on Standard Interference Function*, IEEE Vehicular
  Technology Conference, 2016, doi:10.1109/vtcspring.2016.7504223.
-/

public section

open Filter Matrix Set Topology
open scoped BigOperators ENNReal NNReal

namespace PaperLib.Optimization

open _root_.Optimization

private abbrev coordProj {ι : Type*} (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i

/-! ### 1. Coordinate Jacobian Matrix and Concave Tangent-Plane Bounds -/

section CoordinateJacobian

/-- Entrywise Jacobian matrix of `I : (ι → ℝ) → (ι → ℝ)` at `p : ι → ℝ`, with `(i, j)` entry
equal to `fderiv ℝ (fun q ↦ I q i) p (Pi.single j 1)`. -/
noncomputable def jacobianMatrix {ι : Type*} [DecidableEq ι]
    (I : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ fderiv ℝ (fun q ↦ I q i) p (Pi.single j 1)

theorem jacobianMatrix_def {ι : Type*} [DecidableEq ι] (I : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) :
    jacobianMatrix I p = fun i j ↦ fderiv ℝ (fun q ↦ I q i) p (Pi.single j 1) := by rfl

@[grind =]
theorem jacobianMatrix_apply {ι : Type*} [DecidableEq ι]
    (I : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) (i j : ι) :
    jacobianMatrix I p i j = fderiv ℝ (fun q ↦ I q i) p (Pi.single j 1) := by rfl

/-- Expansion of `fderiv ℝ (fun q ↦ I q i) p v` in the coordinate basis via
`PaperLib.Optimization.jacobianMatrix`. -/
theorem fderiv_coord_eq_dotProduct_jacobianMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : (ι → ℝ) → (ι → ℝ)) (p v : ι → ℝ) (i : ι) :
    fderiv ℝ (fun q ↦ I q i) p v = ∑ j, jacobianMatrix I p i j * v j := by
  have hv : (∑ j : ι, v j • Pi.single j (1 : ℝ)) = v := by ext k; simp [Pi.single_apply]
  let L := fderiv ℝ (fun q ↦ I q i) p
  calc L v = L (∑ j : ι, v j • Pi.single j (1 : ℝ)) := by rw [hv]
    _ = ∑ j : ι, L (v j • Pi.single j (1 : ℝ)) := map_sum L _ Finset.univ
    _ = ∑ j : ι, v j • L (Pi.single j (1 : ℝ)) :=
      Finset.sum_congr rfl fun j _ ↦ map_smul L (v j) (Pi.single j 1)
    _ = ∑ j : ι, jacobianMatrix I p i j * v j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]; rfl

/-- Matrix-vector product `(jacobianMatrix I p *ᵥ v) i` equals `fderiv ℝ (fun q ↦ I q i) p v`. -/
theorem jacobianMatrix_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : (ι → ℝ) → (ι → ℝ)) (p v : ι → ℝ) (i : ι) :
    (jacobianMatrix I p *ᵥ v) i = fderiv ℝ (fun q ↦ I q i) p v :=
  (fderiv_coord_eq_dotProduct_jacobianMatrix I p v i).symm

private lemma tendsto_slope_nhdsGT {ι : Type*} [Finite ι] {f : (ι → ℝ) → ℝ} {p : ι → ℝ}
    (v : ι → ℝ) (hf : DifferentiableAt ℝ f p) :
    Tendsto (fun t : ℝ ↦ (f (p + t • v) - f p) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ f p v)) := by
  cases nonempty_fintype ι
  have h1 : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
    have h0 := (hasDerivAt_id (0 : ℝ)).smul_const v
    rw [one_smul] at h0
    exact h0.const_add p
  have h0 : p + (0 : ℝ) • v = p := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by simpa [h0] using hf.hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ ↦ f (p + t • v)) (fderiv ℝ f p v) 0 := hf'.comp_hasDerivAt 0 h1
  refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [slope, sub_zero, smul_eq_mul, div_eq_inv_mul]

private lemma le_fderiv_of_Ioo {ι : Type*} [Finite ι] {f : (ι → ℝ) → ℝ} {p : ι → ℝ}
    (v : ι → ℝ) {a : ℝ} (hf : DifferentiableAt ℝ f p)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, a ≤ (f (p + t • v) - f p) / t) :
    a ≤ fderiv ℝ f p v :=
  ge_of_tendsto (tendsto_slope_nhdsGT v hf)
    (by filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht; exact h t ht)

/-- Entrywise nonnegativity of `PaperLib.Optimization.jacobianMatrix` for a coordinatewise
monotone map on `nonnegOrthant ι` at any differentiable point in `nonnegOrthant ι`. -/
theorem jacobianMatrix_nonneg_of_mono {ι : Type*} [Finite ι] [DecidableEq ι]
    {I : (ι → ℝ) → (ι → ℝ)} {i : ι} (hmono : MonotoneOn (fun q ↦ I q i) (nonnegOrthant ι))
    {p : ι → ℝ} (hp : p ∈ nonnegOrthant ι)
    (hdiff : DifferentiableAt ℝ (fun q ↦ I q i) p) (j : ι) :
    0 ≤ jacobianMatrix I p i j := by
  rw [jacobianMatrix_apply]
  refine le_fderiv_of_Ioo (Pi.single j (1 : ℝ)) hdiff fun t ht ↦ ?_
  have hmem : p + t • (Pi.single j 1 : ι → ℝ) ∈ nonnegOrthant ι := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp [add_nonneg (hp k) ht.1.le]
    · simp [Pi.single_eq_of_ne hkj, hp k]
  have hle : p ≤ p + t • (Pi.single j 1 : ι → ℝ) := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp [ht.1.le]
    · simp [Pi.single_eq_of_ne hkj]
  exact div_nonneg (sub_nonneg.mpr (hmono hp hmem hle)) ht.1.le

/-- Entrywise nonnegativity of `PaperLib.Optimization.jacobianMatrix` for a standard interference
function on `nonnegOrthant ι`. -/
theorem IsStandardInterference.jacobianMatrix_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {I : (ι → ℝ) → (ι → ℝ)} (hI : IsStandardInterference I) {p : ι → ℝ}
    (hp : p ∈ nonnegOrthant ι) (hdiff : ∀ i, DifferentiableAt ℝ (fun q ↦ I q i) p) (i j : ι) :
    0 ≤ jacobianMatrix I p i j :=
  jacobianMatrix_nonneg_of_mono (fun _ hq _ _ hqp ↦ hI.mono _ _ hq hqp i) hp (hdiff i) j

/-- Entrywise nonnegativity of `PaperLib.Optimization.jacobianMatrix` for a positive standard
interference function on `positiveOrthant ι`. -/
theorem IsPosStandardInterference.jacobianMatrix_nonneg {ι : Type*} [Finite ι] [DecidableEq ι]
    {I : (ι → ℝ) → (ι → ℝ)} (hI : IsPosStandardInterference I) {p : ι → ℝ}
    (hp : p ∈ positiveOrthant ι) (hdiff : ∀ i, DifferentiableAt ℝ (fun q ↦ I q i) p) (i j : ι) :
    0 ≤ jacobianMatrix I p i j := by
  rw [jacobianMatrix_apply]
  refine le_fderiv_of_Ioo (Pi.single j (1 : ℝ)) (hdiff i) fun t ht ↦ ?_
  have hle : ∀ k, p k ≤ (p + t • (Pi.single j 1 : ι → ℝ)) k := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp [ht.1.le]
    · simp [Pi.single_eq_of_ne hkj]
  exact div_nonneg (sub_nonneg.mpr (hI.mono hp hle i)) ht.1.le

/-- Global tangent-plane upper bound for a coordinatewise concave map on `nonnegOrthant ι`:
`I q i - I p i ≤ (jacobianMatrix I p *ᵥ (q - p)) i` for all `p, q ∈ nonnegOrthant ι`. -/
theorem sub_le_jacobianMatrix_mulVec_sub_of_concaveOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : (ι → ℝ) → (ι → ℝ)} {i : ι} (hconc : ConcaveOn ℝ (nonnegOrthant ι) (fun q ↦ I q i))
    {p q : ι → ℝ} (hp : p ∈ nonnegOrthant ι) (hq : q ∈ nonnegOrthant ι)
    (hdiff : DifferentiableAt ℝ (fun x ↦ I x i) p) :
    I q i - I p i ≤ (jacobianMatrix I p *ᵥ (q - p)) i := by
  rw [jacobianMatrix_mulVec_apply]
  refine le_fderiv_of_Ioo (q - p) hdiff fun t ht ↦ ?_
  have hcomb : (1 - t) • p + t • q = p + t • (q - p) := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hineq := hconc.2 hp hq (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hineq
  rw [le_div_iff₀ ht.1]; linarith

/-- Tangent-plane bound at the origin for a coordinatewise concave map on `nonnegOrthant ι`:
`(jacobianMatrix I p *ᵥ p) i ≤ I p i - I 0 i` for any `p ∈ nonnegOrthant ι`. -/
theorem jacobianMatrix_mulVec_le_sub_zero_of_concaveOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : (ι → ℝ) → (ι → ℝ)} (hconc : ∀ i, ConcaveOn ℝ (nonnegOrthant ι) (fun q ↦ I q i))
    {p : ι → ℝ} (hp : p ∈ nonnegOrthant ι)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun q ↦ I q i) p) (i : ι) :
    (jacobianMatrix I p *ᵥ p) i ≤ I p i - I 0 i := by
  have h := sub_le_jacobianMatrix_mulVec_sub_of_concaveOn (hconc i) hp zero_mem_nonnegOrthant
    (hdiff i)
  rw [zero_sub, Matrix.mulVec_neg, Pi.neg_apply] at h
  linarith

/-- Strict sub-invariance `(jacobianMatrix I pStar *ᵥ pStar) i < pStar i` at any fixed point
`pStar` of a differentiable concave standard interference function. -/
theorem jacobianMatrix_mulVec_lt_of_fixedPoint {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {I : (ι → ℝ) → (ι → ℝ)} (hI : IsStandardInterference I)
    (hconc : ∀ i, ConcaveOn ℝ (nonnegOrthant ι) (fun q ↦ I q i))
    {pStar : ι → ℝ} (hpStar : pStar ∈ nonnegOrthant ι) (hfix : I pStar = pStar)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun q ↦ I q i) pStar) (i : ι) :
    (jacobianMatrix I pStar *ᵥ pStar) i < pStar i := by
  have hle := jacobianMatrix_mulVec_le_sub_zero_of_concaveOn hconc hpStar hdiff i
  have h0 : 0 < I 0 i := IsStandardInterference.zero_pos hI i
  rw [congr_fun hfix i] at hle; linarith

/-- At a fixed point `pStar` of a differentiable concave standard interference function,
`spectralRadius ℂ ((jacobianMatrix I pStar).map Complex.ofReal) < 1`. -/
theorem spectralRadius_jacobianMatrix_lt_one_of_fixedPoint {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {I : (ι → ℝ) → (ι → ℝ)} (hI : IsStandardInterference I)
    (hconc : ∀ i, ConcaveOn ℝ (nonnegOrthant ι) (fun q ↦ I q i))
    {pStar : ι → ℝ} (hpStar : pStar ∈ nonnegOrthant ι) (hfix : I pStar = pStar)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun q ↦ I q i) pStar) :
    spectralRadius ℂ ((jacobianMatrix I pStar).map Complex.ofReal) < 1 :=
  spectralRadius_lt_one_of_mulVec_lt
    (IsStandardInterference.jacobianMatrix_nonneg hI hpStar hdiff)
    ⟨pStar, fun i ↦ congr_fun hfix i ▸ hI.pos pStar hpStar i,
      fun i ↦ jacobianMatrix_mulVec_lt_of_fixedPoint hI hconc hpStar hfix hdiff i⟩

/-- Real-spectral-radius form of
`PaperLib.Optimization.spectralRadius_jacobianMatrix_lt_one_of_fixedPoint`. -/
theorem nonnegSpectralRadius_jacobianMatrix_lt_one_of_fixedPoint {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] {I : (ι → ℝ) → (ι → ℝ)} (hI : IsStandardInterference I)
    (hconc : ∀ i, ConcaveOn ℝ (nonnegOrthant ι) (fun q ↦ I q i))
    {pStar : ι → ℝ} (hpStar : pStar ∈ nonnegOrthant ι) (hfix : I pStar = pStar)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun q ↦ I q i) pStar) :
    nonnegSpectralRadius (jacobianMatrix I pStar) < 1 :=
  (spectralRadius_lt_one_iff_nonnegSpectralRadius_lt_one
    (IsStandardInterference.jacobianMatrix_nonneg hI hpStar hdiff)).1
    (spectralRadius_jacobianMatrix_lt_one_of_fixedPoint hI hconc hpStar hfix hdiff)

end CoordinateJacobian

/-! ### 2. Geometric Convergence of Concave Differentiable SIFs -/

section GeometricConvergence

/-- Monotonicity and Jacobian upper bound `0 ≤ pStar - I q ≤ jacobianMatrix I q *ᵥ (pStar - q)`
for any `q ∈ nonnegOrthant ι` satisfying `q ≤ pStar`. -/
theorem IsStandardInterference.sub_le_jacobianMatrix_mulVec_sub_of_concaveOn
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsStandardInterference I)
    (hconc : ∀ i, ConcaveOn ℝ (nonnegOrthant ι) (fun q ↦ I q i))
    {pStar : ι → ℝ} (hpStar : pStar ∈ nonnegOrthant ι) (hfix : I pStar = pStar)
    {q : ι → ℝ} (hq : q ∈ nonnegOrthant ι) (hqp : q ≤ pStar)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun x ↦ I x i) q) (i : ι) :
    0 ≤ pStar i - I q i ∧ pStar i - I q i ≤ (jacobianMatrix I q *ᵥ (pStar - q)) i := by
  have hle : I q i ≤ pStar i := by
    have h := hI.mono pStar q hq hqp i; rwa [congr_fun hfix i] at h
  have htang := PaperLib.Optimization.sub_le_jacobianMatrix_mulVec_sub_of_concaveOn
    (hconc i) hq hpStar (hdiff i)
  rw [congr_fun hfix i] at htang
  exact ⟨sub_nonneg.mpr hle, htang⟩

private lemma iterate_le_fixedPoint {ι : Type*} [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} (hI : IsStandardInterference I)
    {pStar : ι → ℝ} (hfix : I pStar = pStar)
    {q₀ : ι → ℝ} (hq₀ : q₀ ∈ nonnegOrthant ι) (hle : q₀ ≤ pStar) (t : ℕ) :
    I^[t] q₀ ≤ pStar := by
  induction t with
  | zero => exact hle
  | succ t ih =>
    intro i; rw [Function.iterate_succ_apply', ← congr_fun hfix i]
    exact hI.mono pStar (I^[t] q₀) (hI.iterate_nonneg hq₀ t) ih i

/-- Explicit global geometric convergence rate `|(I^[t] q₀) i - pStar i| ≤ (pStar i - q₀ i) * θ ^ t`
for `0 ≤ q₀ ≤ pStar` whenever `jacobianMatrix I q *ᵥ (pStar - q) ≤ θ • (pStar - q)` on
`Set.Icc 0 pStar`. -/
theorem IsStandardInterference.geometric_rate_on_Icc_of_concave
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsStandardInterference I)
    (hconc : ∀ i, ConcaveOn ℝ (nonnegOrthant ι) (fun q ↦ I q i))
    {pStar : ι → ℝ} (hpStar : pStar ∈ nonnegOrthant ι) (hfix : I pStar = pStar)
    (hdiff : ∀ q ∈ Set.Icc (0 : ι → ℝ) pStar, ∀ i, DifferentiableAt ℝ (fun x ↦ I x i) q)
    {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ : ∀ q ∈ Set.Icc (0 : ι → ℝ) pStar, jacobianMatrix I q *ᵥ (pStar - q) ≤ θ • (pStar - q))
    {q₀ : ι → ℝ} (hq₀ : q₀ ∈ nonnegOrthant ι) (hq₀_le : q₀ ≤ pStar) (t : ℕ) (i : ι) :
    |(I^[t] q₀) i - pStar i| ≤ (pStar i - q₀ i) * θ ^ t := by
  have hstep : ∀ k : ℕ,
      0 ≤ pStar i - (I^[k] q₀) i ∧ pStar i - (I^[k] q₀) i ≤ (pStar i - q₀ i) * θ ^ k := by
    intro k
    induction k with
    | zero => exact ⟨sub_nonneg.mpr (hq₀_le i), by simp⟩
    | succ k ih =>
      have hk_nn := hI.iterate_nonneg hq₀ k
      have hk_le := iterate_le_fixedPoint hI hfix hq₀ hq₀_le k
      obtain ⟨h0, hJ⟩ := IsStandardInterference.sub_le_jacobianMatrix_mulVec_sub_of_concaveOn
        hI hconc hpStar hfix hk_nn hk_le (hdiff (I^[k] q₀) ⟨hk_nn, hk_le⟩) i
      have hθk := hθ (I^[k] q₀) ⟨hk_nn, hk_le⟩ i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hθk
      rw [Function.iterate_succ_apply']
      refine ⟨h0, ?_⟩
      calc pStar i - I (I^[k] q₀) i
          ≤ (jacobianMatrix I (I^[k] q₀) *ᵥ (pStar - I^[k] q₀)) i := hJ
        _ ≤ θ * (pStar i - (I^[k] q₀) i) := hθk
        _ ≤ θ * ((pStar i - q₀ i) * θ ^ k) := mul_le_mul_of_nonneg_left ih.2 hθ₀
        _ = (pStar i - q₀ i) * θ ^ (k + 1) := by rw [pow_succ']; ring
  rw [abs_sub_comm, abs_of_nonneg (hstep t).1]
  exact (hstep t).2

/-- Existential global geometric convergence on `Set.Icc 0 pStar` under a uniform sub-unit
Jacobian contraction bound. -/
theorem IsStandardInterference.exists_global_geometric_rate_on_Icc_of_concave
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsStandardInterference I)
    (hconc : ∀ i, ConcaveOn ℝ (nonnegOrthant ι) (fun q ↦ I q i))
    {pStar : ι → ℝ} (hpStar : pStar ∈ nonnegOrthant ι) (hfix : I pStar = pStar)
    (hdiff : ∀ q ∈ Set.Icc (0 : ι → ℝ) pStar, ∀ i, DifferentiableAt ℝ (fun x ↦ I x i) q)
    (hcontr : ∃ θ < (1 : ℝ),
      ∀ q ∈ Set.Icc (0 : ι → ℝ) pStar, jacobianMatrix I q *ᵥ (pStar - q) ≤ θ • (pStar - q)) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∀ q₀ ∈ nonnegOrthant ι, q₀ ≤ pStar →
      ∀ (t : ℕ) (i : ι), |(I^[t] q₀) i - pStar i| ≤ (pStar i - q₀ i) * θ ^ t := by
  obtain ⟨θ, hθ₁, hθ⟩ := hcontr
  refine ⟨max 0 θ, ⟨le_max_left 0 θ, max_lt zero_lt_one hθ₁⟩, fun q₀ hq₀ hq₀_le t i ↦ ?_⟩
  refine IsStandardInterference.geometric_rate_on_Icc_of_concave hI hconc hpStar hfix hdiff
    (le_max_left 0 θ) (fun q hq j ↦ ?_) hq₀ hq₀_le t i
  have h1 := hθ q hq j
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1 ⊢
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 0 θ) (sub_nonneg.mpr (hq.2 j)))

/-- The strictly positive orthant `positiveOrthant ι` is open in `ι → ℝ` when `ι` is finite. -/
theorem isOpen_positiveOrthant (ι : Type*) [Finite ι] : IsOpen (positiveOrthant ι) := by
  have h : positiveOrthant ι = ⋂ i : ι, (fun p : ι → ℝ ↦ p i) ⁻¹' Set.Ioi 0 := by
    ext p; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi, mem_positiveOrthant_iff]
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ (continuous_apply i).isOpen_preimage (Set.Ioi 0) isOpen_Ioi

private noncomputable def weightedMaxNorm {ι : Type*} [Fintype ι] [Nonempty ι] (w z : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |z i| / w i

private lemma weightedMaxNorm_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (z : ι → ℝ) : 0 ≤ weightedMaxNorm w z := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (div_nonneg (abs_nonneg (z i₀)) (hw i₀).le).trans
    (Finset.le_sup' (fun i ↦ |z i| / w i) (Finset.mem_univ i₀))

private lemma abs_le_weightedMaxNorm_mul {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (z : ι → ℝ) (i : ι) : |z i| ≤ weightedMaxNorm w z * w i :=
  (div_le_iff₀ (hw i)).1 (Finset.le_sup' (fun j ↦ |z j| / w j) (Finset.mem_univ i))

private lemma weightedMaxNorm_le {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {z : ι → ℝ} {c : ℝ} (hc : ∀ i, |z i| ≤ c * w i) :
    weightedMaxNorm w z ≤ c :=
  Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (div_le_iff₀ (hw i)).2 (hc i)

private lemma weightedMaxNorm_add {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (y z : ι → ℝ) :
    weightedMaxNorm w (y + z) ≤ weightedMaxNorm w y + weightedMaxNorm w z :=
  weightedMaxNorm_le hw fun i ↦ (abs_add_le (y i) (z i)).trans
    (by nlinarith [abs_le_weightedMaxNorm_mul hw y i, abs_le_weightedMaxNorm_mul hw z i])

private lemma weightedMaxNorm_mulVec_le {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {θ : ℝ}
    (hAw : A *ᵥ w ≤ θ • w) (z : ι → ℝ) :
    weightedMaxNorm w (A *ᵥ z) ≤ θ * weightedMaxNorm w z := by
  refine weightedMaxNorm_le hw fun i ↦ ?_
  calc |(A *ᵥ z) i| ≤ ∑ j, |A i j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, A i j * |z j| :=
      Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hA i j)]
    _ ≤ ∑ j, A i j * (weightedMaxNorm w z * w j) := Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (abs_le_weightedMaxNorm_mul hw z j) (hA i j)
    _ = (A *ᵥ w) i * weightedMaxNorm w z := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ (θ * w i) * weightedMaxNorm w z :=
      mul_le_mul_of_nonneg_right (hAw i) (weightedMaxNorm_nonneg hw z)
    _ = (θ * weightedMaxNorm w z) * w i := by ring

private lemma fderiv_apply_eq_jacobianMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ} (hp : DifferentiableAt ℝ I p) (v : ι → ℝ) :
    fderiv ℝ I p v = jacobianMatrix I p *ᵥ v := by
  ext i
  have hproj : HasFDerivAt (fun q : ι → ℝ ↦ I q i) ((coordProj i).comp (fderiv ℝ I p)) p :=
    (coordProj i).hasFDerivAt.comp p hp.hasFDerivAt
  rw [jacobianMatrix_mulVec_apply, hproj.fderiv]; rfl

/-- Uniform geometric convergence rate for a concave standard interference function differentiable
at its fixed point `pStar`: there exists `θ ∈ (0, 1)` such that for every `q₀ ∈ nonnegOrthant ι`,
there exists `C ≥ 0` with `|(I^[t] q₀) i - pStar i| ≤ C * θ ^ t` for all `t : ℕ` and `i : ι`. -/
theorem IsStandardInterference.exists_uniform_geometric_rate_of_differentiableAt
    {ι : Type*} [Fintype ι] [Nonempty ι] {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsStandardInterference I)
    (hconc : ∀ i, ConcaveOn ℝ (nonnegOrthant ι) (fun q ↦ I q i))
    {pStar : ι → ℝ} (hpStar : pStar ∈ nonnegOrthant ι) (hfix : I pStar = pStar)
    (hdiff_pStar : DifferentiableAt ℝ I pStar) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ q₀ ∈ nonnegOrthant ι, ∃ C ≥ 0,
      ∀ (t : ℕ) (i : ι), |(I^[t] q₀) i - pStar i| ≤ C * θ ^ t := by
  classical
  have hdiff_coord : ∀ i, DifferentiableAt ℝ (fun q ↦ I q i) pStar :=
    fun i ↦ (differentiableAt_pi.mp hdiff_pStar) i
  set Astar : Matrix ι ι ℝ := jacobianMatrix I pStar
  have hAstar : ∀ i j, 0 ≤ Astar i j :=
    IsStandardInterference.jacobianMatrix_nonneg hI hpStar hdiff_coord
  have hρ : spectralRadius ℂ (Astar.map Complex.ofReal) < 1 :=
    spectralRadius_jacobianMatrix_lt_one_of_fixedPoint hI hconc hpStar hfix hdiff_coord
  obtain ⟨θ₀, hθ₀, w, hwpos, hAw⟩ := exists_pos_mulVec_lt_of_spectralRadius_lt_one hAstar hρ
  set wMin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  set wMax : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hwpos i
  have hwMax_pos : 0 < wMax := lt_of_lt_of_le (hwpos (Classical.arbitrary ι))
    (Finset.le_sup' w (Finset.mem_univ (Classical.arbitrary ι)))
  have hnorm_le : ∀ z : ι → ℝ, ‖z‖ ≤ wMax * weightedMaxNorm w z := fun z ↦ by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hwMax_pos.le (weightedMaxNorm_nonneg hwpos z))]
    intro i; rw [Real.norm_eq_abs]
    calc |z i| ≤ weightedMaxNorm w z * w i := abs_le_weightedMaxNorm_mul hwpos z i
      _ ≤ weightedMaxNorm w z * wMax := mul_le_mul_of_nonneg_left
          (Finset.le_sup' w (Finset.mem_univ i)) (weightedMaxNorm_nonneg hwpos z)
      _ = wMax * weightedMaxNorm w z := mul_comm _ _
  have hwNorm_le : ∀ z : ι → ℝ, weightedMaxNorm w z ≤ wMin⁻¹ * ‖z‖ := fun z ↦ by
    refine weightedMaxNorm_le hwpos fun i ↦ ?_
    have h1 : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i
    have h2 : (1 : ℝ) ≤ wMin⁻¹ * w i :=
      (le_inv_mul_iff₀ hwMin_pos).2 (by simpa using Finset.inf'_le w (Finset.mem_univ i))
    calc |z i| ≤ ‖z‖ * 1 := by simp [h1]
      _ ≤ ‖z‖ * (wMin⁻¹ * w i) := mul_le_mul_of_nonneg_left h2 (norm_nonneg z)
      _ = (wMin⁻¹ * ‖z‖) * w i := by ring
  set ε : ℝ := ((1 - θ₀) / 2) * (wMin / wMax)
  have hε_pos : 0 < ε := by have : 0 < 1 - θ₀ := sub_pos.mpr hθ₀.2; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hdiff_pStar.hasFDerivAt.isLittleO).bound hε_pos)
  set θ : ℝ := max (1 / 2 : ℝ) ((1 + θ₀) / 2)
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ_lt : θ < 1 := max_lt (by norm_num) (by linarith [hθ₀.2])
  have hcontr : ∀ q : ι → ℝ, dist q pStar < δ →
      weightedMaxNorm w (I q - pStar) ≤ θ * weightedMaxNorm w (q - pStar) := by
    intro q hq_dist
    have hrem_norm : ‖I q - pStar - Astar *ᵥ (q - pStar)‖ ≤ ε * ‖q - pStar‖ := by
      have h := hδ hq_dist
      rwa [hfix, fderiv_apply_eq_jacobianMatrix_mulVec hdiff_pStar (q - pStar)] at h
    have hrem_w : weightedMaxNorm w (I q - pStar - Astar *ᵥ (q - pStar)) ≤
        ((1 - θ₀) / 2) * weightedMaxNorm w (q - pStar) := by
      calc weightedMaxNorm w (I q - pStar - Astar *ᵥ (q - pStar))
          ≤ wMin⁻¹ * ‖I q - pStar - Astar *ᵥ (q - pStar)‖ := hwNorm_le _
        _ ≤ wMin⁻¹ * (ε * ‖q - pStar‖) :=
          mul_le_mul_of_nonneg_left hrem_norm (inv_nonneg.2 hwMin_pos.le)
        _ ≤ wMin⁻¹ * (ε * (wMax * weightedMaxNorm w (q - pStar))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hnorm_le _) hε_pos.le)
            (inv_nonneg.2 hwMin_pos.le)
        _ = ((1 - θ₀) / 2) * weightedMaxNorm w (q - pStar) := by
          dsimp [ε]; field_simp [hwMin_pos.ne', hwMax_pos.ne']
    have hsplit : I q - pStar =
        Astar *ᵥ (q - pStar) + (I q - pStar - Astar *ᵥ (q - pStar)) := by abel
    calc weightedMaxNorm w (I q - pStar)
        = weightedMaxNorm w (Astar *ᵥ (q - pStar) +
            (I q - pStar - Astar *ᵥ (q - pStar))) := by conv_lhs => rw [hsplit]
      _ ≤ weightedMaxNorm w (Astar *ᵥ (q - pStar)) +
            weightedMaxNorm w (I q - pStar - Astar *ᵥ (q - pStar)) :=
          weightedMaxNorm_add hwpos _ _
      _ ≤ θ₀ * weightedMaxNorm w (q - pStar) +
            ((1 - θ₀) / 2) * weightedMaxNorm w (q - pStar) :=
          add_le_add (weightedMaxNorm_mulVec_le hwpos hAstar hAw (q - pStar)) hrem_w
      _ = ((1 + θ₀) / 2) * weightedMaxNorm w (q - pStar) := by ring
      _ ≤ θ * weightedMaxNorm w (q - pStar) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (weightedMaxNorm_nonneg hwpos _)
  refine ⟨θ, ⟨hθ_pos, hθ_lt⟩, fun q₀ hq₀ ↦ ?_⟩
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.1
    (IsStandardInterference.tendsto_iterate_fixedPoint hI hpStar hfix hq₀)) δ hδ_pos
  have htail : ∀ k : ℕ, weightedMaxNorm w (I^[T₀ + k] q₀ - pStar) ≤
      θ ^ k * weightedMaxNorm w (I^[T₀] q₀ - pStar) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      calc weightedMaxNorm w (I (I^[T₀ + k] q₀) - pStar)
          ≤ θ * weightedMaxNorm w (I^[T₀ + k] q₀ - pStar) :=
            hcontr (I^[T₀ + k] q₀) (hT₀ (T₀ + k) (Nat.le_add_right T₀ k))
        _ ≤ θ * (θ ^ k * weightedMaxNorm w (I^[T₀] q₀ - pStar)) :=
            mul_le_mul_of_nonneg_left ih hθ_pos.le
        _ = θ ^ (k + 1) * weightedMaxNorm w (I^[T₀] q₀ - pStar) := by rw [pow_succ']; ring
  let S : Finset ℕ := Finset.range (T₀ + 1)
  have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T₀)⟩
  set M : ℝ := S.sup' hS fun s ↦ weightedMaxNorm w (I^[s] q₀ - pStar) / θ ^ s
  have hM_nonneg : 0 ≤ M := le_trans
    (div_nonneg (weightedMaxNorm_nonneg hwpos _) (pow_nonneg hθ_pos.le 0))
    (Finset.le_sup' (fun s ↦ weightedMaxNorm w (I^[s] q₀ - pStar) / θ ^ s)
      (Finset.mem_range.mpr (Nat.zero_lt_succ T₀)))
  have hall : ∀ t : ℕ, weightedMaxNorm w (I^[t] q₀ - pStar) ≤ M * θ ^ t := by
    intro t; by_cases ht : t ≤ T₀
    · exact (div_le_iff₀ (pow_pos hθ_pos t)).1
        (Finset.le_sup' (fun s ↦ weightedMaxNorm w (I^[s] q₀ - pStar) / θ ^ s)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge ht)
      have hMT₀ : weightedMaxNorm w (I^[T₀] q₀ - pStar) ≤ M * θ ^ T₀ :=
        (div_le_iff₀ (pow_pos hθ_pos T₀)).1
          (Finset.le_sup' (fun s ↦ weightedMaxNorm w (I^[s] q₀ - pStar) / θ ^ s)
            (Finset.mem_range.mpr (Nat.lt_succ_self T₀)))
      calc weightedMaxNorm w (I^[T₀ + k] q₀ - pStar)
          ≤ θ ^ k * weightedMaxNorm w (I^[T₀] q₀ - pStar) := htail k
        _ ≤ θ ^ k * (M * θ ^ T₀) := mul_le_mul_of_nonneg_left hMT₀ (pow_nonneg hθ_pos.le k)
        _ = M * θ ^ (T₀ + k) := by rw [pow_add]; ring
  refine ⟨wMax * M, mul_nonneg hwMax_pos.le hM_nonneg, fun t i ↦ ?_⟩
  calc |(I^[t] q₀) i - pStar i|
      = |(I^[t] q₀ - pStar) i| := rfl
    _ ≤ weightedMaxNorm w (I^[t] q₀ - pStar) * w i :=
        abs_le_weightedMaxNorm_mul hwpos (I^[t] q₀ - pStar) i
    _ ≤ (M * θ ^ t) * wMax := mul_le_mul (hall t) (Finset.le_sup' w (Finset.mem_univ i))
        (hwpos i).le (mul_nonneg hM_nonneg (pow_nonneg hθ_pos.le t))
    _ = (wMax * M) * θ ^ t := by ring

/-- Uniform geometric convergence rate for a `C^1` concave standard interference function:
there exists `θ ∈ (0, 1)` such that for every `q₀ ∈ nonnegOrthant ι`, there exists `C ≥ 0`
with `|(I^[t] q₀) i - pStar i| ≤ C * θ ^ t` for all `t : ℕ` and `i : ι`. -/
theorem IsStandardInterference.exists_uniform_geometric_rate_of_concave
    {ι : Type*} [Fintype ι] [Nonempty ι] {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsStandardInterference I)
    (hconc : ∀ i, ConcaveOn ℝ (nonnegOrthant ι) (fun q ↦ I q i))
    (hC1 : ContDiffOn ℝ 1 I (positiveOrthant ι))
    {pStar : ι → ℝ} (hpStar : pStar ∈ nonnegOrthant ι) (hfix : I pStar = pStar) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ q₀ ∈ nonnegOrthant ι, ∃ C ≥ 0,
      ∀ (t : ℕ) (i : ι), |(I^[t] q₀) i - pStar i| ≤ C * θ ^ t := by
  have hpStar_pos : pStar ∈ positiveOrthant ι :=
    fun i ↦ congr_fun hfix i ▸ hI.pos pStar hpStar i
  have hdiff_pStar : DifferentiableAt ℝ I pStar :=
    (hC1.contDiffAt ((isOpen_positiveOrthant ι).mem_nhds hpStar_pos)).differentiableAt one_ne_zero
  exact IsStandardInterference.exists_uniform_geometric_rate_of_differentiableAt
    hI hconc hpStar hfix hdiff_pStar

/-- Geometric convergence of Picard iteration for a concave standard interference function
differentiable at its fixed point `pStar` from any `q₀ ∈ nonnegOrthant ι`:
`|(I^[t] q₀) i - pStar i| ≤ C * θ ^ t` for some `C ≥ 0` and `θ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem IsStandardInterference.exists_geometric_rate_of_differentiableAt
    {ι : Type*} [Fintype ι] [Nonempty ι] {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsStandardInterference I)
    (hconc : ∀ i, ConcaveOn ℝ (nonnegOrthant ι) (fun q ↦ I q i))
    {pStar : ι → ℝ} (hpStar : pStar ∈ nonnegOrthant ι) (hfix : I pStar = pStar)
    (hdiff_pStar : DifferentiableAt ℝ I pStar)
    {q₀ : ι → ℝ} (hq₀ : q₀ ∈ nonnegOrthant ι) :
    ∃ C ≥ 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (t : ℕ) (i : ι), |(I^[t] q₀) i - pStar i| ≤ C * θ ^ t := by
  obtain ⟨θ, hθ, h⟩ :=
    IsStandardInterference.exists_uniform_geometric_rate_of_differentiableAt
      hI hconc hpStar hfix hdiff_pStar
  obtain ⟨C, hC, hbound⟩ := h q₀ hq₀
  exact ⟨C, hC, θ, hθ, hbound⟩

/-- Geometric convergence of Picard iteration for a `C^1` concave standard interference function
from any `q₀ ∈ nonnegOrthant ι`: `|(I^[t] q₀) i - pStar i| ≤ C * θ ^ t` for some `C ≥ 0` and
`θ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem IsStandardInterference.exists_geometric_rate_of_concave
    {ι : Type*} [Fintype ι] [Nonempty ι] {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsStandardInterference I)
    (hconc : ∀ i, ConcaveOn ℝ (nonnegOrthant ι) (fun q ↦ I q i))
    (hC1 : ContDiffOn ℝ 1 I (positiveOrthant ι))
    {pStar : ι → ℝ} (hpStar : pStar ∈ nonnegOrthant ι) (hfix : I pStar = pStar)
    {q₀ : ι → ℝ} (hq₀ : q₀ ∈ nonnegOrthant ι) :
    ∃ C ≥ 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (t : ℕ) (i : ι), |(I^[t] q₀) i - pStar i| ≤ C * θ ^ t := by
  obtain ⟨θ, hθ, h⟩ :=
    IsStandardInterference.exists_uniform_geometric_rate_of_concave hI hconc hC1 hpStar hfix
  obtain ⟨C, hC, hbound⟩ := h q₀ hq₀
  exact ⟨C, hC, θ, hθ, hbound⟩

end GeometricConvergence

/-! ### 3. Log-Log Convex Interference Operators -/

section LogSpaceOperators

variable {ι : Type*}

/-- A map `I : (ι → ℝ) → (ι → ℝ)` is a *log-log convex standard interference function* if it is a
standard interference function on `nonnegOrthant ι` and each log-transformed coordinate
`y ↦ Real.log (I (coordExp y) i)` is globally convex on `ℝ^ι`. -/
def IsLogLogConvexInterference [Fintype ι] [Nonempty ι] (I : (ι → ℝ) → (ι → ℝ)) : Prop :=
  IsStandardInterference I ∧ ∀ i, ConvexOn ℝ Set.univ (fun y ↦ Real.log (I (coordExp y) i))

lemma isLogLogConvexInterference_iff [Fintype ι] [Nonempty ι] {I : (ι → ℝ) → (ι → ℝ)} :
    IsLogLogConvexInterference I ↔
      IsStandardInterference I ∧
        ∀ i, ConvexOn ℝ Set.univ (fun y ↦ Real.log (I (coordExp y) i)) := by rfl

lemma isLogLogConvexInterference_def [Fintype ι] [Nonempty ι] {I : (ι → ℝ) → (ι → ℝ)} :
    IsLogLogConvexInterference I =
      (IsStandardInterference I ∧
        ∀ i, ConvexOn ℝ Set.univ (fun y ↦ Real.log (I (coordExp y) i))) := by rfl

/-- A map `I : (ι → ℝ) → (ι → ℝ)` is a *positive log-log convex standard interference function* on
`positiveOrthant ι` if it is a positive standard interference function and each log-transformed
coordinate `y ↦ Real.log (I (coordExp y) i)` is globally convex on `ℝ^ι`. -/
def IsPosLogLogConvexInterference (I : (ι → ℝ) → (ι → ℝ)) : Prop :=
  IsPosStandardInterference I ∧ ∀ i, ConvexOn ℝ Set.univ (fun y ↦ Real.log (I (coordExp y) i))

lemma isPosLogLogConvexInterference_iff {I : (ι → ℝ) → (ι → ℝ)} :
    IsPosLogLogConvexInterference I ↔
      IsPosStandardInterference I ∧
        ∀ i, ConvexOn ℝ Set.univ (fun y ↦ Real.log (I (coordExp y) i)) := by rfl

lemma isPosLogLogConvexInterference_def {I : (ι → ℝ) → (ι → ℝ)} :
    IsPosLogLogConvexInterference I =
      (IsPosStandardInterference I ∧
        ∀ i, ConvexOn ℝ Set.univ (fun y ↦ Real.log (I (coordExp y) i))) := by rfl

theorem IsLogLogConvexInterference.toIsPosLogLogConvexInterference [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} (hI : IsLogLogConvexInterference I) :
    IsPosLogLogConvexInterference I :=
  ⟨IsStandardInterference.toIsPosStandardInterference hI.1, hI.2⟩

/-- Logarithmic interference operator `y ↦ coordLog (I (coordExp y))` on `ι → ℝ`. -/
noncomputable def logInterferenceMap (I : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) : ι → ℝ :=
  coordLog (I (coordExp y))

lemma logInterferenceMap_def (I : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) :
    logInterferenceMap I y = coordLog (I (coordExp y)) := by rfl

@[grind =]
lemma logInterferenceMap_apply (I : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) (i : ι) :
    logInterferenceMap I y i = Real.log (I (coordExp y) i) := by rfl

/-- Logarithmic residual operator `y ↦ y - coordLog (I (coordExp y))` on `ι → ℝ`. -/
noncomputable def logResidualOp (I : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) : ι → ℝ :=
  y - coordLog (I (coordExp y))

lemma logResidualOp_def (I : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) :
    logResidualOp I y = y - coordLog (I (coordExp y)) := by rfl

@[grind =]
lemma logResidualOp_apply (I : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) (i : ι) :
    logResidualOp I y i = y i - Real.log (I (coordExp y) i) := by rfl

/-- Roots of `logResidualOp I` coincide with fixed points of `I` in `positiveOrthant ι` under
`coordExp`. -/
theorem IsPosStandardInterference.logResidualOp_eq_zero_iff {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsPosStandardInterference I) (y : ι → ℝ) :
    logResidualOp I y = 0 ↔ I (coordExp y) = coordExp y := by
  constructor
  · intro h; ext i
    have heq : Real.log (I (coordExp y) i) = y i :=
      (sub_eq_zero.mp (by simpa [logResidualOp_apply] using congr_fun h i)).symm
    calc I (coordExp y) i = Real.exp (Real.log (I (coordExp y) i)) :=
          (Real.exp_log (hI.pos (coordExp_mem_positiveOrthant y) i)).symm
      _ = Real.exp (y i) := by rw [heq]
  · intro h; ext i; simp [logResidualOp_apply, h]

/-- Nonnegativity `0 ≤ logResidualOp I y i` is equivalent to feasibility
`I (coordExp y) i ≤ coordExp y i`. -/
theorem IsPosStandardInterference.logResidualOp_nonneg_iff {I : (ι → ℝ) → (ι → ℝ)}
    (hI : IsPosStandardInterference I) (y : ι → ℝ) (i : ι) :
    0 ≤ logResidualOp I y i ↔ I (coordExp y) i ≤ coordExp y i := by
  have hpos : 0 < I (coordExp y) i := hI.pos (coordExp_mem_positiveOrthant y) i
  rw [logResidualOp_apply, sub_nonneg, Real.log_le_iff_le_exp hpos, coordExp_apply]

end LogSpaceOperators

end PaperLib.Optimization
