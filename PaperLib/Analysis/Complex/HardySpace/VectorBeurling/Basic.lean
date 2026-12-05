/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import PaperLib.Analysis.Complex.HardySpace.ModelSpace
public import PaperLib.Analysis.OperatorTheory.WoldDecomposition.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Vector-Valued Hardy Shift, Coefficient Isomorphism, and Parity Splitting

Develops the vector-valued Hardy space $H^2(\mathbb{T}; \mathbb{C}^r)$ modeled on
`PiLp 2 (fun _ : Fin r ↦ TauCeti.HardySpace)`, the coordinate unilateral shift
`HardySpace.piLpShift`, the kernel of its adjoint `HardySpace.kerAdjointPiLpShiftEquiv`, the
Fourier Taylor coefficient equivalence `HardySpace.vectorHardyEquiv`, the rank-one identification
`HardySpace.piLpFinOneEquiv`, and the even–odd parity splitting equivalence
`HardySpace.paritySplitEquiv`.

## Main declarations

- `HardySpace.isUnilateralShift_hardyShift`: `TauCeti.hardyShift` is a unilateral shift.
- `HardySpace.piLpShift`, `HardySpace.isometry_piLpShift`, `HardySpace.isUnilateralShift_piLpShift`:
  coordinatewise unilateral shift on `PiLp 2 (fun _ : Fin r ↦ TauCeti.HardySpace)` and its powers
  and adjoint.
- `HardySpace.kerAdjointPiLpShiftEquiv`, `HardySpace.finrank_ker_adjoint_piLpShift`: identification
  of `LinearMap.ker (piLpShift r)†` with `EuclideanSpace ℂ (Fin r)` of dimension `r`.
- `HardySpace.vectorHardyEquiv`: unitary equivalence with
  `lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin r)) 2` intertwining `piLpShift r` and `(piLpShift r)†`.
- `HardySpace.piLpFinOneEquiv`, `HardySpace.paritySplitEquiv`,
  `HardySpace.paritySplitEquiv_hardyShift_sq`, `HardySpace.paritySplitEquiv_hardyBackwardShift_sq`,
  `HardySpace.diskFunction_eq_paritySplitEquiv`: rank-one equivalence and even–odd mode splitting
  $f(z) = f_0(z^2) + z f_1(z^2)$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

namespace HardySpace

open PaperLib TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

/-! ### Section 1: Vector-Valued Shift, Coefficient Equivalence, and Parity Splitting -/

section VectorShift

private lemma tendsto_hardyBackwardShift_pow_zero (f : HardySpace) :
    Tendsto (fun n : ℕ ↦ (hardyBackwardShift ^ n) f) atTop (𝓝 0) := by
  let g := hardyBasis.repr f
  have hcoord : ∀ (n k : ℕ), hardyBasis.repr ((hardyBackwardShift ^ n) f) k = g (k + n) := by
    intro n
    induction n with
    | zero => intro k; simp [g]
    | succ n ih =>
      intro k
      rw [pow_succ', mul_apply_eq_comp, hardyBasis_repr_hardyBackwardShift, ih, add_assoc,
        add_comm 1 n]
  have ha : HasSum (fun k : ℕ ↦ ‖g k‖ ^ 2) (‖f‖ ^ 2) := by
    have hre := RCLike.reCLM.hasSum (lp.hasSum_inner (G := fun _ : ℕ ↦ ℂ) (𝕜 := ℂ) g g)
    simpa only [RCLike.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex,
      Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re,
      LinearIsometryEquiv.norm_map, g] using hre
  have hsq : ∀ n : ℕ, ‖(hardyBackwardShift ^ n) f‖ ^ 2 =
      ‖f‖ ^ 2 - ∑ k ∈ Finset.range n, ‖g k‖ ^ 2 := fun n ↦ by
    have hn : HasSum (fun k : ℕ ↦ ‖g (k + n)‖ ^ 2) (‖(hardyBackwardShift ^ n) f‖ ^ 2) := by
      have hre := RCLike.reCLM.hasSum
        (lp.hasSum_inner (G := fun _ : ℕ ↦ ℂ) (𝕜 := ℂ)
          (hardyBasis.repr ((hardyBackwardShift ^ n) f))
          (hardyBasis.repr ((hardyBackwardShift ^ n) f)))
      simpa only [RCLike.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex,
        Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re,
        LinearIsometryEquiv.norm_map, hcoord] using hre
    exact hn.unique ((hasSum_nat_add_iff' n).mpr ha)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq_tend : Tendsto (fun n : ℕ ↦ ‖(hardyBackwardShift ^ n) f‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds.sub ha.tendsto_sum_nat).congr
      fun n ↦ (hsq n).symm
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_tend

/-- `TauCeti.hardyShift` is a unilateral shift on `TauCeti.HardySpace`. -/
theorem isUnilateralShift_hardyShift :
    PaperLib.ContinuousLinearMap.IsUnilateralShift hardyShift :=
  (PaperLib.ContinuousLinearMap.isUnilateralShift_iff_tendsto_adjoint_pow_zero
    isometry_hardyShift).mpr fun f ↦ by
      simpa only [← hardyBackwardShift_def] using tendsto_hardyBackwardShift_pow_zero f

/-- The unilateral forward shift on the vector-valued Hardy space
`PiLp 2 (fun _ : Fin r ↦ TauCeti.HardySpace)`, acting coordinatewise by `TauCeti.hardyShift`. -/
def piLpShift (r : ℕ) :
    PiLp 2 (fun _ : Fin r ↦ HardySpace) →L[ℂ] PiLp 2 (fun _ : Fin r ↦ HardySpace) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 2 (fun i : Fin r ↦ hardyShift (f i))
      map_add' := fun f g ↦ PiLp.ext fun i ↦ by simp
      map_smul' := fun c f ↦ PiLp.ext fun i ↦ by simp }
    1 fun f ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change ‖hardyShift (f i)‖ ^ 2 ≤ ‖f i‖ ^ 2
      rw [norm_hardyShift_apply]

/-- Definitional unfolding of `HardySpace.piLpShift`. -/
theorem piLpShift_def (r : ℕ) (f : PiLp 2 (fun _ : Fin r ↦ HardySpace)) :
    piLpShift r f = WithLp.toLp 2 (fun i : Fin r ↦ hardyShift (f i)) := rfl

/-- Coordinate evaluation of `HardySpace.piLpShift`. -/
@[simp, grind =]
theorem piLpShift_apply (r : ℕ) (f : PiLp 2 (fun _ : Fin r ↦ HardySpace)) (i : Fin r) :
    piLpShift r f i = hardyShift (f i) := rfl

/-- `HardySpace.piLpShift r` preserves norms. -/
theorem norm_piLpShift_apply (r : ℕ) (f : PiLp 2 (fun _ : Fin r ↦ HardySpace)) :
    ‖piLpShift r f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [piLpShift_apply, norm_hardyShift_apply]

/-- `HardySpace.piLpShift r` is an isometry. -/
theorem isometry_piLpShift (r : ℕ) : Isometry (piLpShift r) :=
  AddMonoidHomClass.isometry_of_norm (piLpShift r) (norm_piLpShift_apply r)

/-- Powers of `HardySpace.piLpShift r` act coordinatewise by powers of `TauCeti.hardyShift`. -/
@[simp]
theorem piLpShift_pow_apply (r n : ℕ) (f : PiLp 2 (fun _ : Fin r ↦ HardySpace)) (i : Fin r) :
    (piLpShift r ^ n) f i = (hardyShift ^ n) (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, piLpShift_apply, ih, pow_succ', mul_apply_eq_comp]

/-- The Hilbert adjoint of `HardySpace.piLpShift r` acts coordinatewise by
`TauCeti.hardyBackwardShift`. -/
@[simp]
theorem adjoint_piLpShift_apply (r : ℕ) (f : PiLp 2 (fun _ : Fin r ↦ HardySpace)) (i : Fin r) :
    (ContinuousLinearMap.adjoint (piLpShift r) f) i = hardyBackwardShift (f i) := by
  let adj : PiLp 2 (fun _ : Fin r ↦ HardySpace) →L[ℂ] PiLp 2 (fun _ : Fin r ↦ HardySpace) :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ WithLp.toLp 2 (fun j : Fin r ↦ hardyBackwardShift (g j))
        map_add' := fun a b ↦ PiLp.ext fun j ↦ by simp
        map_smul' := fun c a ↦ PiLp.ext fun j ↦ by simp }
      1 fun g ↦ by
        rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
          PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 : ‖hardyBackwardShift (g j)‖ ≤ ‖g j‖ := by
          rw [hardyBackwardShift_def]
          calc ‖ContinuousLinearMap.adjoint hardyShift (g j)‖
              ≤ ‖ContinuousLinearMap.adjoint hardyShift‖ * ‖g j‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ = ‖hardyShift‖ * ‖g j‖ := by rw [LinearIsometryEquiv.norm_map]
            _ ≤ 1 * ‖g j‖ := mul_le_mul_of_nonneg_right
                (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
                  rw [one_mul, norm_hardyShift_apply]) (norm_nonneg _)
            _ = ‖g j‖ := one_mul _
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hadj : ContinuousLinearMap.adjoint (piLpShift r) = adj := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [adj, PiLp.inner_apply, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, piLpShift_apply, hardyBackwardShift_def,
      ContinuousLinearMap.adjoint_inner_left]
  rw [hadj]
  simp [adj]

/-- Powers of `(piLpShift r)†` act coordinatewise by powers of `TauCeti.hardyBackwardShift`. -/
@[simp]
theorem adjoint_piLpShift_pow_apply (r n : ℕ) (f : PiLp 2 (fun _ : Fin r ↦ HardySpace))
    (i : Fin r) :
    ((ContinuousLinearMap.adjoint (piLpShift r) ^ n) f) i = (hardyBackwardShift ^ n) (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, adjoint_piLpShift_apply, ih, pow_succ', mul_apply_eq_comp]

/-- Strong convergence `(piLpShift r)† ^ n f → 0` for every vector Hardy function `f`. -/
theorem tendsto_adjoint_piLpShift_pow_zero (r : ℕ)
    (f : PiLp 2 (fun _ : Fin r ↦ HardySpace)) :
    Tendsto (fun n : ℕ ↦ (ContinuousLinearMap.adjoint (piLpShift r) ^ n) f) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsum_tend : ∀ s : Finset (Fin r),
      Tendsto (fun n : ℕ ↦ ∑ i ∈ s, ‖(hardyBackwardShift ^ n) (f i)‖ ^ 2) atTop (𝓝 0) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_tend : Tendsto (fun n : ℕ ↦ ‖(hardyBackwardShift ^ n) (f a)‖ ^ 2) atTop (𝓝 0) := by
        simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
          (tendsto_hardyBackwardShift_pow_zero (f a)).norm.pow 2
      simpa only [zero_add] using ha_tend.add ih
  have hsq : Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.adjoint (piLpShift r) ^ n) f‖ ^ 2)
      atTop (𝓝 0) := by
    refine (hsum_tend Finset.univ).congr fun n ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [adjoint_piLpShift_pow_apply]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- `HardySpace.piLpShift r` is a unilateral shift on `PiLp 2 (fun _ : Fin r ↦ HardySpace)`. -/
theorem isUnilateralShift_piLpShift (r : ℕ) :
    PaperLib.ContinuousLinearMap.IsUnilateralShift (piLpShift r) :=
  (PaperLib.ContinuousLinearMap.isUnilateralShift_iff_tendsto_adjoint_pow_zero
    (isometry_piLpShift r)).mpr (tendsto_adjoint_piLpShift_pow_zero r)

/-- Characterization of `LinearMap.ker (piLpShift r)†` as constant multiples of `hardyBasis 0` in
each coordinate. -/
theorem mem_ker_adjoint_piLpShift_iff (r : ℕ) (f : PiLp 2 (fun _ : Fin r ↦ HardySpace)) :
    f ∈ LinearMap.ker (ContinuousLinearMap.adjoint (piLpShift r)).toLinearMap ↔
      ∀ i : Fin r, ∃ c : ℂ, f i = c • hardyBasis 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, PiLp.ext_iff]
  simp only [adjoint_piLpShift_apply, PiLp.zero_apply]
  refine forall_congr' fun i ↦ ⟨fun hi ↦ ⟨hardyBasis.repr (f i) 0, ?_⟩, ?_⟩
  · apply hardyBasis.repr.injective
    ext k
    cases k with
    | zero =>
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, HilbertBasis.repr_self, lp.single_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one]
    | succ k =>
      have hk : hardyBasis.repr (hardyBackwardShift (f i)) k = 0 := by rw [hi, map_zero]; rfl
      rw [hardyBasis_repr_hardyBackwardShift] at hk
      rw [hk, map_smul, lp.coeFn_smul, Pi.smul_apply, HilbertBasis.repr_self, lp.single_apply,
        Pi.single_eq_of_ne (Nat.succ_ne_zero k), smul_zero]
  · rintro ⟨c, hc⟩
    rw [hc, map_smul, hardyBackwardShift_hardyBasis_zero, smul_zero]

/-- Linear isometric equivalence identifying `EuclideanSpace ℂ (Fin r)` with
`LinearMap.ker (piLpShift r)†`. -/
def kerAdjointPiLpShiftEquiv (r : ℕ) :
    EuclideanSpace ℂ (Fin r) ≃ₗᵢ[ℂ]
      ↥(LinearMap.ker (ContinuousLinearMap.adjoint (piLpShift r)).toLinearMap) where
  toFun c :=
    ⟨WithLp.toLp 2 (fun i : Fin r ↦ c i • hardyBasis 0),
      by exact (mem_ker_adjoint_piLpShift_iff r _).mpr fun i ↦ ⟨c i, rfl⟩⟩
  invFun f := WithLp.toLp 2 (fun i : Fin r ↦ hardyBasis.repr (f.1 i) 0)
  map_add' c₁ c₂ := Subtype.ext <| PiLp.ext fun i ↦ by simp [add_smul]
  map_smul' a c := Subtype.ext <| PiLp.ext fun i ↦ by simp [smul_smul]
  left_inv c := by
    ext i
    simp [map_smul, HilbertBasis.repr_self]
  right_inv f := Subtype.ext <| PiLp.ext fun i ↦ by
    obtain ⟨c, hc⟩ := (mem_ker_adjoint_piLpShift_iff r f.1).mp f.2 i
    simp [hc, map_smul, HilbertBasis.repr_self]
  norm_map' c := by
    change ‖WithLp.toLp 2 (fun i : Fin r ↦ c i • hardyBasis 0)‖ = ‖c‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [PiLp.toLp_apply, norm_smul, hardyBasis.orthonormal.1 0, mul_one]

/-- Evaluating `HardySpace.kerAdjointPiLpShiftEquiv` in coordinates. -/
@[simp, grind =]
theorem coe_kerAdjointPiLpShiftEquiv_apply (r : ℕ) (c : EuclideanSpace ℂ (Fin r)) (i : Fin r) :
    ((kerAdjointPiLpShiftEquiv r c : PiLp 2 (fun _ : Fin r ↦ HardySpace))) i =
      c i • hardyBasis 0 := by
  simp [kerAdjointPiLpShiftEquiv]

/-- Complex dimension of `LinearMap.ker (piLpShift r)†` equals `r`. -/
theorem finrank_ker_adjoint_piLpShift (r : ℕ) :
    Module.finrank ℂ (LinearMap.ker (ContinuousLinearMap.adjoint (piLpShift r)).toLinearMap) =
      r := by
  rw [← (kerAdjointPiLpShiftEquiv r).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

/-- Linear isometric equivalence identifying `PiLp 2 (fun _ : Fin r ↦ TauCeti.HardySpace)` with
`lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin r)) 2` via Fourier Taylor coefficients. -/
def vectorHardyEquiv (r : ℕ) :
    PiLp 2 (fun _ : Fin r ↦ HardySpace) ≃ₗᵢ[ℂ]
      lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin r)) 2 where
  toFun f :=
    ⟨fun n ↦ WithLp.toLp 2 (fun i : Fin r ↦ hardyBasis.repr (f i) n), by
      refine memℓp_gen ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hs : ∀ i : Fin r, Summable fun n : ℕ ↦ ‖hardyBasis.repr (f i) n‖ ^ 2 := fun i ↦ by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp (hardyBasis.repr (f i))).summable (by norm_num)
      have htot : HasSum (fun n : ℕ ↦ ∑ i : Fin r, ‖hardyBasis.repr (f i) n‖ ^ 2)
          (∑ i : Fin r, ∑' n : ℕ, ‖hardyBasis.repr (f i) n‖ ^ 2) :=
        hasSum_sum fun i _ ↦ (hs i).hasSum
      refine htot.summable.congr fun n ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]⟩
  invFun g :=
    WithLp.toLp 2 (fun i : Fin r ↦ hardyBasis.repr.symm ⟨fun n ↦ g n i, by
      refine memℓp_gen ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hg : Summable fun n : ℕ ↦ ‖g n‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp g).summable (by norm_num)
      refine hg.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (g n) i) 2⟩)
  map_add' f₁ f₂ := lp.ext <| funext fun n ↦ PiLp.ext fun i ↦ by
    change hardyBasis.repr ((f₁ + f₂) i) n = hardyBasis.repr (f₁ i) n + hardyBasis.repr (f₂ i) n
    simp
  map_smul' c f := lp.ext <| funext fun n ↦ PiLp.ext fun i ↦ by
    change hardyBasis.repr ((c • f) i) n = c * hardyBasis.repr (f i) n
    simp
  left_inv f := PiLp.ext fun i ↦ by
    apply hardyBasis.repr.injective
    ext n
    simp
  right_inv g := lp.ext <| funext fun n ↦ PiLp.ext fun i ↦ by
    change hardyBasis.repr (hardyBasis.repr.symm _) n = g n i
    simp
  norm_map' f := by
    have hhs : ∀ i : Fin r,
        HasSum (fun n : ℕ ↦ ‖hardyBasis.repr (f i) n‖ ^ 2) (‖f i‖ ^ 2) := fun i ↦ by
      have hre := RCLike.reCLM.hasSum (lp.hasSum_inner (G := fun _ : ℕ ↦ ℂ) (𝕜 := ℂ)
        (hardyBasis.repr (f i)) (hardyBasis.repr (f i)))
      simpa only [RCLike.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex,
        Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re,
        LinearIsometryEquiv.norm_map] using hre
    have hsum1 : HasSum (fun n : ℕ ↦ ∑ i : Fin r, ‖hardyBasis.repr (f i) n‖ ^ 2)
        (∑ i : Fin r, ‖f i‖ ^ 2) :=
      hasSum_sum fun i _ ↦ hhs i
    let y : lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin r)) 2 :=
      ⟨fun n ↦ WithLp.toLp 2 (fun i : Fin r ↦ hardyBasis.repr (f i) n), by
        refine memℓp_gen ?_
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        exact hsum1.summable.congr fun n ↦ by rw [EuclideanSpace.norm_sq_eq]⟩
    have hy : HasSum (fun n : ℕ ↦ ‖y n‖ ^ 2) (‖y‖ ^ 2) := by
      have hre := RCLike.reCLM.hasSum
        (lp.hasSum_inner (G := fun _ : ℕ ↦ EuclideanSpace ℂ (Fin r)) (𝕜 := ℂ) y y)
      simpa only [RCLike.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex,
        Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
    have hsq_eq : ‖y‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine hy.unique (hsum1.congr_fun fun n ↦ ?_)
      rw [EuclideanSpace.norm_sq_eq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq

/-- Coordinate evaluation of `HardySpace.vectorHardyEquiv`. -/
@[simp, grind =]
theorem vectorHardyEquiv_apply (r : ℕ) (f : PiLp 2 (fun _ : Fin r ↦ HardySpace))
    (n : ℕ) (i : Fin r) :
    vectorHardyEquiv r f n i = hardyBasis.repr (f i) n := by
  simp [vectorHardyEquiv]

/-- Coordinate evaluation of `(vectorHardyEquiv r).symm`. -/
@[simp, grind =]
theorem vectorHardyEquiv_symm_apply (r : ℕ) (g : lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin r)) 2)
    (i : Fin r) (n : ℕ) :
    hardyBasis.repr ((vectorHardyEquiv r).symm g i) n = g n i := by
  rw [← vectorHardyEquiv_apply r ((vectorHardyEquiv r).symm g) n i,
    LinearIsometryEquiv.apply_symm_apply]

/-- `vectorHardyEquiv r` maps `piLpShift r f` to zero in degree `0`. -/
@[simp]
theorem vectorHardyEquiv_piLpShift_zero (r : ℕ)
    (f : PiLp 2 (fun _ : Fin r ↦ HardySpace)) :
    vectorHardyEquiv r (piLpShift r f) 0 = 0 := by
  ext i
  rw [vectorHardyEquiv_apply, piLpShift_apply, hardyShift_def]
  change hardyBasis.repr (toeplitz (fourierLp (T := 1) ∞ 1) (f i)) 0 = 0
  rw [hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul]
  exact HardySpace.fourierCoeff_eq_zero (f i) (by norm_num)

/-- `vectorHardyEquiv r` shifts indices up by `1` under `piLpShift r`. -/
@[simp]
theorem vectorHardyEquiv_piLpShift_succ (r : ℕ)
    (f : PiLp 2 (fun _ : Fin r ↦ HardySpace)) (n : ℕ) :
    vectorHardyEquiv r (piLpShift r f) (n + 1) = vectorHardyEquiv r f n := by
  ext i
  rw [vectorHardyEquiv_apply, piLpShift_apply, hardyShift_def]
  change hardyBasis.repr (toeplitz (fourierLp (T := 1) ∞ 1) (f i)) (n + 1) = _
  rw [hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul,
    show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, ← hardyBasis_repr, vectorHardyEquiv_apply]

/-- `vectorHardyEquiv r` shifts indices down by `1` under `(piLpShift r)†`. -/
@[simp]
theorem vectorHardyEquiv_adjoint_piLpShift (r : ℕ)
    (f : PiLp 2 (fun _ : Fin r ↦ HardySpace)) (n : ℕ) :
    vectorHardyEquiv r (ContinuousLinearMap.adjoint (piLpShift r) f) n =
      vectorHardyEquiv r f (n + 1) := by
  ext i
  rw [vectorHardyEquiv_apply, adjoint_piLpShift_apply, hardyBasis_repr_hardyBackwardShift,
    vectorHardyEquiv_apply]

/-- Canonical unitary equivalence identifying `PiLp 2 (fun _ : Fin 1 ↦ TauCeti.HardySpace)`
with scalar `TauCeti.HardySpace`. -/
def piLpFinOneEquiv : PiLp 2 (fun _ : Fin 1 ↦ HardySpace) ≃ₗᵢ[ℂ] HardySpace where
  toFun f := f 0
  invFun f := WithLp.toLp 2 (fun _ : Fin 1 ↦ f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := PiLp.ext fun i ↦ by fin_cases i; rfl
  right_inv _ := rfl
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    rfl

@[simp, grind =]
theorem piLpFinOneEquiv_apply (f : PiLp 2 (fun _ : Fin 1 ↦ HardySpace)) :
    piLpFinOneEquiv f = f 0 := by
  simp only [piLpFinOneEquiv, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk]
  rfl

@[simp, grind =]
theorem piLpFinOneEquiv_symm_apply (f : HardySpace) (i : Fin 1) :
    piLpFinOneEquiv.symm f i = f :=
  rfl

private def parityNatEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv x := by
    rcases x with k | k
    · dsimp only
      rw [ite_eq_left (by omega)]
      exact congrArg Sum.inl (by omega)
    · dsimp only
      rw [ite_eq_right (by omega)]
      exact congrArg Sum.inr (by omega)
  right_inv n := by
    dsimp only
    by_cases h : n % 2 = 0
    · rw [ite_eq_left h]; dsimp only; omega
    · rw [ite_eq_right h]; dsimp only; omega

/-- Even–odd Fourier mode splitting equivalence `HardySpace ≃ₗᵢ[ℂ] PiLp 2 (Fin 2 → HardySpace)`,
decomposing $f(z) = f_0(z^2) + z f_1(z^2)$. -/
def paritySplitEquiv : HardySpace ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin 2 ↦ HardySpace) where
  toFun f := WithLp.toLp 2
    ![hardyBasis.repr.symm ⟨fun k ↦ hardyBasis.repr f (2 * k), by
        refine memℓp_gen ?_
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        have hf : Summable fun n : ℕ ↦ ‖hardyBasis.repr f n‖ ^ 2 := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            (lp.memℓp (hardyBasis.repr f)).summable (by norm_num)
        exact hf.comp_injective fun a b h ↦ by omega⟩,
      hardyBasis.repr.symm ⟨fun k ↦ hardyBasis.repr f (2 * k + 1), by
        refine memℓp_gen ?_
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        have hf : Summable fun n : ℕ ↦ ‖hardyBasis.repr f n‖ ^ 2 := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            (lp.memℓp (hardyBasis.repr f)).summable (by norm_num)
        exact hf.comp_injective fun a b h ↦ by omega⟩]
  invFun g := hardyBasis.repr.symm ⟨fun n ↦
    if n % 2 = 0 then hardyBasis.repr (g 0) (n / 2) else hardyBasis.repr (g 1) (n / 2), by
      refine memℓp_gen ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hs0 : Summable fun k : ℕ ↦ ‖hardyBasis.repr (g 0) k‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp (hardyBasis.repr (g 0))).summable (by norm_num)
      have hs1 : Summable fun k : ℕ ↦ ‖hardyBasis.repr (g 1) k‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp (hardyBasis.repr (g 1))).summable (by norm_num)
      have hsum : Summable (Sum.elim (fun k : ℕ ↦ ‖hardyBasis.repr (g 0) k‖ ^ 2)
          (fun k : ℕ ↦ ‖hardyBasis.repr (g 1) k‖ ^ 2)) :=
        Summable.sum _ hs0 hs1
      refine (parityNatEquiv.symm.summable_iff.mpr hsum).congr fun n ↦ ?_
      dsimp only [Function.comp_def, parityNatEquiv, Equiv.coe_fn_symm_mk]
      split_ifs <;> rfl⟩
  map_add' f₁ f₂ := PiLp.ext fun i ↦ by
    fin_cases i
    · apply hardyBasis.repr.injective; ext k
      simp only [Fin.zero_eta, PiLp.add_apply, Matrix.cons_val_zero, map_add,
        LinearIsometryEquiv.apply_symm_apply, lp.coeFn_add, Pi.add_apply]
    · apply hardyBasis.repr.injective; ext k
      simp only [Fin.mk_one, PiLp.add_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, map_add, LinearIsometryEquiv.apply_symm_apply,
        lp.coeFn_add, Pi.add_apply]
  map_smul' c f := PiLp.ext fun i ↦ by
    fin_cases i
    · apply hardyBasis.repr.injective; ext k
      simp only [Fin.zero_eta, PiLp.smul_apply, RingHom.id_apply,
        Matrix.cons_val_zero, map_smul, LinearIsometryEquiv.apply_symm_apply,
        lp.coeFn_smul, Pi.smul_apply]
    · apply hardyBasis.repr.injective; ext k
      simp only [Fin.mk_one, PiLp.smul_apply, RingHom.id_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, map_smul, LinearIsometryEquiv.apply_symm_apply,
        lp.coeFn_smul, Pi.smul_apply]
  left_inv f := by
    apply hardyBasis.repr.injective
    ext n
    simp only [LinearIsometryEquiv.apply_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (if n % 2 = 0 then hardyBasis.repr f (2 * (n / 2))
      else hardyBasis.repr f (2 * (n / 2) + 1)) = hardyBasis.repr f n
    split_ifs with h
    · exact congrArg (fun m ↦ hardyBasis.repr f m) (by omega)
    · exact congrArg (fun m ↦ hardyBasis.repr f m) (by omega)
  right_inv g := PiLp.ext fun i ↦ by
    fin_cases i
    · apply hardyBasis.repr.injective; ext k
      simp only [Fin.zero_eta, Matrix.cons_val_zero, LinearIsometryEquiv.apply_symm_apply]
      change (if (2 * k) % 2 = 0 then hardyBasis.repr (g 0) (2 * k / 2)
        else hardyBasis.repr (g 1) (2 * k / 2)) = hardyBasis.repr (g 0) k
      rw [ite_eq_left (by omega : 2 * k % 2 = 0)]
      exact congrArg (fun m ↦ hardyBasis.repr (g 0) m) (by omega)
    · apply hardyBasis.repr.injective; ext k
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        LinearIsometryEquiv.apply_symm_apply]
      change (if (2 * k + 1) % 2 = 0 then hardyBasis.repr (g 0) ((2 * k + 1) / 2)
        else hardyBasis.repr (g 1) ((2 * k + 1) / 2)) = hardyBasis.repr (g 1) k
      rw [ite_eq_right (by omega : ¬(2 * k + 1) % 2 = 0)]
      exact congrArg (fun m ↦ hardyBasis.repr (g 1) m) (by omega)
  norm_map' f := by
    let p₀ := hardyBasis.repr.symm ⟨fun k ↦ hardyBasis.repr f (2 * k), by
      refine memℓp_gen ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hf : Summable fun n : ℕ ↦ ‖hardyBasis.repr f n‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp (hardyBasis.repr f)).summable (by norm_num)
      exact hf.comp_injective fun a b h ↦ by omega⟩
    let p₁ := hardyBasis.repr.symm ⟨fun k ↦ hardyBasis.repr f (2 * k + 1), by
      refine memℓp_gen ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hf : Summable fun n : ℕ ↦ ‖hardyBasis.repr f n‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp (hardyBasis.repr f)).summable (by norm_num)
      exact hf.comp_injective fun a b h ↦ by omega⟩
    have hhs : ∀ x : HardySpace,
        HasSum (fun n : ℕ ↦ ‖hardyBasis.repr x n‖ ^ 2) (‖x‖ ^ 2) := fun x ↦ by
      have hre := RCLike.reCLM.hasSum (lp.hasSum_inner (G := fun _ : ℕ ↦ ℂ) (𝕜 := ℂ)
        (hardyBasis.repr x) (hardyBasis.repr x))
      simpa only [RCLike.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex,
        Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re,
        LinearIsometryEquiv.norm_map] using hre
    have h0' : HasSum (fun k : ℕ ↦ ‖hardyBasis.repr f (2 * k)‖ ^ 2) (‖p₀‖ ^ 2) := by
      simpa [p₀] using hhs p₀
    have h1' : HasSum (fun k : ℕ ↦ ‖hardyBasis.repr f (2 * k + 1)‖ ^ 2) (‖p₁‖ ^ 2) := by
      simpa [p₁] using hhs p₁
    have hsum : HasSum (Sum.elim (fun k : ℕ ↦ ‖hardyBasis.repr f (2 * k)‖ ^ 2)
        (fun k : ℕ ↦ ‖hardyBasis.repr f (2 * k + 1)‖ ^ 2)) (‖p₀‖ ^ 2 + ‖p₁‖ ^ 2) :=
      HasSum.sum h0' h1'
    have hcomb : HasSum (fun n : ℕ ↦ ‖hardyBasis.repr f n‖ ^ 2) (‖p₀‖ ^ 2 + ‖p₁‖ ^ 2) := by
      have hsum' : HasSum ((fun n : ℕ ↦ ‖hardyBasis.repr f n‖ ^ 2) ∘ parityNatEquiv)
          (‖p₀‖ ^ 2 + ‖p₁‖ ^ 2) := by
        refine hsum.congr_fun fun x ↦ ?_
        rcases x with k | k <;> rfl
      exact parityNatEquiv.hasSum_iff.mp hsum'
    have hsq : ‖WithLp.toLp 2 ![p₀, p₁]‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      exact ((hhs f).unique hcomb).symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Even Fourier coordinates of `HardySpace.paritySplitEquiv`. -/
@[simp]
theorem hardyBasis_repr_paritySplitEquiv_zero (f : HardySpace) (k : ℕ) :
    hardyBasis.repr (paritySplitEquiv f 0) k = hardyBasis.repr f (2 * k) := by
  simp [paritySplitEquiv]

/-- Odd Fourier coordinates of `HardySpace.paritySplitEquiv`. -/
@[simp]
theorem hardyBasis_repr_paritySplitEquiv_one (f : HardySpace) (k : ℕ) :
    hardyBasis.repr (paritySplitEquiv f 1) k = hardyBasis.repr f (2 * k + 1) := by
  simp [paritySplitEquiv]

/-- Fourier coordinates of `HardySpace.paritySplitEquiv.symm`. -/
@[simp]
theorem hardyBasis_repr_paritySplitEquiv_symm (g : PiLp 2 (fun _ : Fin 2 ↦ HardySpace))
    (n : ℕ) :
    hardyBasis.repr (paritySplitEquiv.symm g) n =
      if n % 2 = 0 then hardyBasis.repr (g 0) (n / 2) else hardyBasis.repr (g 1) (n / 2) := by
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn]
    have h0 : paritySplitEquiv (paritySplitEquiv.symm g) 0 = g 0 := by
      rw [LinearIsometryEquiv.apply_symm_apply]
    have h2 := congrArg (fun x ↦ hardyBasis.repr x (n / 2)) h0
    rw [hardyBasis_repr_paritySplitEquiv_zero, show 2 * (n / 2) = n by omega] at h2
    exact h2
  · rw [ite_eq_right hn]
    have h1 : paritySplitEquiv (paritySplitEquiv.symm g) 1 = g 1 := by
      rw [LinearIsometryEquiv.apply_symm_apply]
    have h2 := congrArg (fun x ↦ hardyBasis.repr x (n / 2)) h1
    rw [hardyBasis_repr_paritySplitEquiv_one, show 2 * (n / 2) + 1 = n by omega] at h2
    exact h2

/-- `paritySplitEquiv` intertwines `hardyShift ^ 2` with `piLpShift 2`. -/
@[simp]
theorem paritySplitEquiv_hardyShift_sq (f : HardySpace) :
    paritySplitEquiv ((hardyShift ^ 2) f) = piLpShift 2 (paritySplitEquiv f) := by
  refine PiLp.ext fun i ↦ ?_
  apply hardyBasis.repr.injective
  ext k
  have hS2 : ∀ (x : HardySpace) (m : ℕ),
      hardyBasis.repr ((hardyShift ^ 2) x) m =
        if m < 2 then 0 else hardyBasis.repr x (m - 2) := fun x m ↦ by
    rw [hardyShift_pow, hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul]
    by_cases hm : m < 2
    · rw [ite_eq_left hm, HardySpace.fourierCoeff_eq_zero x (by omega)]
    · rw [ite_eq_right hm, show (m : ℤ) - (2 : ℕ) = ((m - 2 : ℕ) : ℤ) by omega,
        ← hardyBasis_repr]
  fin_cases i
  · rw [Fin.zero_eta, hardyBasis_repr_paritySplitEquiv_zero, hS2, piLpShift_apply,
      hardyShift_def]
    change _ = hardyBasis.repr (toeplitz (fourierLp (T := 1) ∞ 1) (paritySplitEquiv f 0)) k
    rw [hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.ofNat_pos, ↓reduceIte, Nat.cast_zero, zero_sub]
      exact (HardySpace.fourierCoeff_eq_zero _ (by norm_num)).symm
    | succ k =>
      have hk1 : ¬(2 * (k + 1) < 2) := by omega
      rw [ite_eq_right hk1, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, ← hardyBasis_repr,
        hardyBasis_repr_paritySplitEquiv_zero]
      exact congrArg (fun m ↦ hardyBasis.repr f m) (by omega)
  · rw [Fin.mk_one, hardyBasis_repr_paritySplitEquiv_one, hS2, piLpShift_apply, hardyShift_def]
    change _ = hardyBasis.repr (toeplitz (fourierLp (T := 1) ∞ 1) (paritySplitEquiv f 1)) k
    rw [hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, zero_add, Nat.one_lt_ofNat, ↓reduceIte, Nat.cast_zero, zero_sub]
      exact (HardySpace.fourierCoeff_eq_zero _ (by norm_num)).symm
    | succ k =>
      have hk1 : ¬(2 * (k + 1) + 1 < 2) := by omega
      rw [ite_eq_right hk1, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, ← hardyBasis_repr,
        hardyBasis_repr_paritySplitEquiv_one]
      exact congrArg (fun m ↦ hardyBasis.repr f m) (by omega)

/-- `paritySplitEquiv` intertwines `hardyBackwardShift ^ 2` with `(piLpShift 2)†`. -/
@[simp]
theorem paritySplitEquiv_hardyBackwardShift_sq (f : HardySpace) :
    paritySplitEquiv ((hardyBackwardShift ^ 2) f) =
      ContinuousLinearMap.adjoint (piLpShift 2) (paritySplitEquiv f) := by
  refine PiLp.ext fun i ↦ ?_
  apply hardyBasis.repr.injective
  ext k
  have hB2 : ∀ (x : HardySpace) (m : ℕ),
      hardyBasis.repr ((hardyBackwardShift ^ 2) x) m = hardyBasis.repr x (m + 2) := fun x m ↦ by
    rw [pow_two, mul_apply_eq_comp, hardyBasis_repr_hardyBackwardShift,
      hardyBasis_repr_hardyBackwardShift]
  fin_cases i
  · simp only [Fin.zero_eta, hardyBasis_repr_paritySplitEquiv_zero, hB2,
      adjoint_piLpShift_apply, hardyBasis_repr_hardyBackwardShift]
    exact congrArg (fun m ↦ hardyBasis.repr f m) (by omega)
  · simp only [Fin.mk_one, hardyBasis_repr_paritySplitEquiv_one, hB2,
      adjoint_piLpShift_apply, hardyBasis_repr_hardyBackwardShift]
    exact congrArg (fun m ↦ hardyBasis.repr f m) (by omega)

/-- `paritySplitEquiv` intertwines `toeplitz (fourierLp ∞ 2)` with `piLpShift 2`. -/
@[simp]
theorem paritySplitEquiv_toeplitz_two (f : HardySpace) :
    paritySplitEquiv (toeplitz (fourierLp (T := 1) ∞ 2) f) = piLpShift 2 (paritySplitEquiv f) := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, toeplitz_fourierLp_natCast, ← hardyShift_def,
    paritySplitEquiv_hardyShift_sq]

/-- Disk-function even–odd decomposition $F_f(z) = F_{f_0}(z^2) + z F_{f_1}(z^2)$ for `‖z‖ < 1`. -/
theorem diskFunction_eq_paritySplitEquiv (f : HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    f.diskFunction z =
      (paritySplitEquiv f 0).diskFunction (z ^ 2) +
        z * (paritySplitEquiv f 1).diskFunction (z ^ 2) := by
  have hz2 : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg z]
  have hs : Summable fun n : ℕ ↦ fourierCoeff (f : L2T) n * z ^ n :=
    (f.summable_norm_fourierCoeff_mul_pow hz).of_norm
  have h0 : HasSum (fun k : ℕ ↦ fourierCoeff (f : L2T) (2 * k) * (z ^ 2) ^ k)
      ((paritySplitEquiv f 0).diskFunction (z ^ 2)) := by
    rw [HardySpace.diskFunction_def]
    refine ((paritySplitEquiv f 0).summable_norm_fourierCoeff_mul_pow hz2).of_norm.hasSum.congr_fun
      fun k ↦ ?_
    rw [← hardyBasis_repr, hardyBasis_repr_paritySplitEquiv_zero, hardyBasis_repr, ← pow_mul,
      Nat.cast_mul, Nat.cast_ofNat]
  have h1 : HasSum (fun k : ℕ ↦ fourierCoeff (f : L2T) (2 * k + 1) * (z * (z ^ 2) ^ k))
      (z * (paritySplitEquiv f 1).diskFunction (z ^ 2)) := by
    rw [HardySpace.diskFunction_def]
    have hs1 :=
      (((paritySplitEquiv f 1).summable_norm_fourierCoeff_mul_pow hz2).of_norm.hasSum).mul_left z
    refine hs1.congr_fun fun k ↦ ?_
    rw [← hardyBasis_repr, hardyBasis_repr_paritySplitEquiv_one, hardyBasis_repr, ← pow_mul,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have htot : HasSum (Sum.elim (fun k : ℕ ↦ fourierCoeff (f : L2T) (2 * k) * (z ^ 2) ^ k)
      (fun k : ℕ ↦ fourierCoeff (f : L2T) (2 * k + 1) * (z * (z ^ 2) ^ k)))
      ((paritySplitEquiv f 0).diskFunction (z ^ 2) +
        z * (paritySplitEquiv f 1).diskFunction (z ^ 2)) :=
    HasSum.sum h0 h1
  have hnat : HasSum (fun n : ℕ ↦ fourierCoeff (f : L2T) n * z ^ n)
      ((paritySplitEquiv f 0).diskFunction (z ^ 2) +
        z * (paritySplitEquiv f 1).diskFunction (z ^ 2)) := by
    have hcomp : HasSum ((fun n : ℕ ↦ fourierCoeff (f : L2T) n * z ^ n) ∘ parityNatEquiv)
        ((paritySplitEquiv f 0).diskFunction (z ^ 2) +
          z * (paritySplitEquiv f 1).diskFunction (z ^ 2)) := by
      refine htot.congr_fun fun x ↦ ?_
      rcases x with k | k
      · dsimp only [Function.comp_def, parityNatEquiv, Equiv.coe_fn_mk, Sum.elim_inl]
        rw [Nat.cast_mul, Nat.cast_ofNat, ← pow_mul]
      · dsimp only [Function.comp_def, parityNatEquiv, Equiv.coe_fn_mk, Sum.elim_inr]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_succ', ← pow_mul]
    exact parityNatEquiv.hasSum_iff.mp hcomp
  rw [HardySpace.diskFunction_def]
  exact hs.hasSum.unique hnat

end VectorShift

end HardySpace
