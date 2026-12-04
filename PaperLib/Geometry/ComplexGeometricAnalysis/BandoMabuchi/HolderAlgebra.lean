/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.HolderAtlas
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.Holder.Algebra
public import TauCeti.Analysis.Holder.Inclusion

import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Banach-Algebra Structure on `C^{0,α}(M)`, `expDiv`, and `C^{2,α'} ↪ C^{2,α}` Compactness

This file equips the global Hölder space `ManifoldC0Alpha A α` with its pointwise commutative
Banach `ℝ`-algebra structure (inheriting `NormedSpace.exp`), defines the entire-analytic divided
exponential `expDiv z = ∑' m, ((m + 1)!)⁻¹ • z ^ m` satisfying `z * expDiv z = exp z - 1` on any
complete commutative normed `ℝ`-algebra, and proves the compact embedding
`c2AlphaInclusion : ManifoldC2Alpha A α' →L[ℝ] ManifoldC2Alpha A α` for `α < α'`.
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction ContDiff Manifold NNReal

namespace TauCeti
namespace BandoMabuchi

/-! ### Part 1: Entire-Analytic Divided Exponential `expDiv` on Banach Algebras -/

section ExpDiv

/-- Formal power series of `(exp z - 1) / z = ∑_{m ≥ 0} z^m / (m + 1)!` on a Banach algebra. -/
def expDivSeries (𝔸 : Type*) [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸] :
    FormalMultilinearSeries ℝ 𝔸 𝔸 :=
  fun m ↦ ((m + 1).factorial : ℝ)⁻¹ • ContinuousMultilinearMap.mkPiAlgebraFin ℝ m 𝔸

variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Divided exponential `expDiv z = ∑' m, ((m + 1)!)⁻¹ • z ^ m` on a Banach algebra. -/
def expDiv (z : 𝔸) : 𝔸 :=
  ∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ • z ^ m

theorem expDivSeries_apply_same (m : ℕ) (z : 𝔸) :
    expDivSeries 𝔸 m (fun _ ↦ z) = ((m + 1).factorial : ℝ)⁻¹ • z ^ m := by
  simp only [expDivSeries, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem norm_expDivSeries_le (m : ℕ) :
    ‖expDivSeries 𝔸 m‖ ≤ ((m + 1).factorial : ℝ)⁻¹ * max 1 ‖(1 : 𝔸)‖ := by
  rw [expDivSeries, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  cases m with
  | zero =>
    refine ContinuousMultilinearMap.opNorm_le_bound (le_trans zero_le_one (le_max_left _ _))
      fun v ↦ ?_
    simp
  | succ k =>
    exact ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (𝕜 := ℝ) (A := 𝔸)

theorem summable_norm_expDiv (z : 𝔸) :
    Summable fun m : ℕ ↦ ‖((m + 1).factorial : ℝ)⁻¹ • z ^ m‖ := by
  have h1 : Summable fun m : ℕ ↦ (max 1 ‖(1 : 𝔸)‖) * (‖z‖ ^ m / (m.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ‖z‖).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) h1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : ‖z ^ m‖ ≤ max 1 ‖(1 : 𝔸)‖ * ‖z‖ ^ m := by
    cases m with
    | zero => simp
    | succ k =>
      exact (norm_pow_le' z k.succ_pos).trans
        (le_mul_of_one_le_left (pow_nonneg (norm_nonneg z) _) (le_max_left _ _))
  have hfac : ((m + 1).factorial : ℝ)⁻¹ ≤ (m.factorial : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ m))
  calc ((m + 1).factorial : ℝ)⁻¹ * ‖z ^ m‖
      ≤ (m.factorial : ℝ)⁻¹ * (max 1 ‖(1 : 𝔸)‖ * ‖z‖ ^ m) :=
        mul_le_mul hfac hpow (norm_nonneg _) (by positivity)
    _ = max 1 ‖(1 : 𝔸)‖ * (‖z‖ ^ m / (m.factorial : ℝ)) := by ring

theorem expDiv_zero : expDiv (0 : 𝔸) = 1 := by
  rw [expDiv, tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

theorem expDivSeries_radius_eq_top : (expDivSeries 𝔸).radius = ⊤ := by
  refine (expDivSeries 𝔸).radius_eq_top_of_summable_norm fun r ↦ ?_
  have h1 : Summable fun m : ℕ ↦ (max 1 ‖(1 : 𝔸)‖) * ((r : ℝ) ^ m / (m.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial r).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.2 _))
    (fun m ↦ ?_) h1
  have hfac : ((m + 1).factorial : ℝ)⁻¹ ≤ (m.factorial : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ m))
  calc ‖expDivSeries 𝔸 m‖ * (r : ℝ) ^ m
      ≤ (((m + 1).factorial : ℝ)⁻¹ * max 1 ‖(1 : 𝔸)‖) * (r : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (norm_expDivSeries_le m) (pow_nonneg r.2 _)
    _ ≤ ((m.factorial : ℝ)⁻¹ * max 1 ‖(1 : 𝔸)‖) * (r : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfac (le_trans zero_le_one (le_max_left _ _)))
          (pow_nonneg r.2 _)
    _ = max 1 ‖(1 : 𝔸)‖ * ((r : ℝ) ^ m / (m.factorial : ℝ)) := by ring

theorem mul_expDiv [CompleteSpace 𝔸] (z : 𝔸) : z * expDiv z = NormedSpace.exp z - 1 := by
  have hsum : Summable fun m : ℕ ↦ ((m + 1).factorial : ℝ)⁻¹ • z ^ m :=
    (summable_norm_expDiv z).of_norm
  have hmul : z * expDiv z = ∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ • z ^ (m + 1) := by
    rw [expDiv, ← hsum.tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [mul_smul_comm, pow_succ']
  have hexp_sum : Summable fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • z ^ m := by
    have := NormedSpace.expSeries_summable (𝕂 := ℝ) z
    simpa only [NormedSpace.expSeries_apply_eq] using this
  have hshift := hexp_sum.tsum_eq_zero_add
  have hexp_eq : NormedSpace.exp z = ∑' m : ℕ, (m.factorial : ℝ)⁻¹ • z ^ m := by
    rw [NormedSpace.exp_eq_tsum ℝ]
  rw [hmul, hexp_eq, hshift]
  simp

theorem hasFPowerSeriesOnBall_expDiv [CompleteSpace 𝔸] :
    HasFPowerSeriesOnBall (expDiv (𝔸 := 𝔸)) (expDivSeries 𝔸) 0 ⊤ where
  r_le := expDivSeries_radius_eq_top.ge
  r_pos := ENNReal.zero_lt_top
  hasSum {y} _ := by
    rw [zero_add, expDiv]
    have hsum : Summable fun m : ℕ ↦ ((m + 1).factorial : ℝ)⁻¹ • y ^ m :=
      (summable_norm_expDiv y).of_norm
    simpa only [expDivSeries_apply_same] using hsum.hasSum

theorem analyticOnNhd_expDiv [CompleteSpace 𝔸] : AnalyticOnNhd ℝ (expDiv (𝔸 := 𝔸)) univ :=
  fun _ _ ↦ hasFPowerSeriesOnBall_expDiv.analyticAt_of_mem (by simp)

theorem contDiff_expDiv [CompleteSpace 𝔸] {n : WithTop ℕ∞} : ContDiff ℝ n (expDiv (𝔸 := 𝔸)) :=
  (contDiffOn_univ.mp (analyticOnNhd_expDiv.contDiffOn uniqueDiffOn_univ)).of_le le_top

theorem contDiff_exp [CompleteSpace 𝔸] {n : WithTop ℕ∞} :
    ContDiff ℝ n (NormedSpace.exp : 𝔸 → 𝔸) :=
  (contDiffOn_univ.mp ((show AnalyticOnNhd ℝ (NormedSpace.exp : 𝔸 → 𝔸) univ from
    fun x _ ↦ NormedSpace.exp_analytic x).contDiffOn uniqueDiffOn_univ)).of_le le_top

end ExpDiv

/-! ### Part 2: Pointwise Multiplication, Exponential, and `expDiv` on `ManifoldC0Alpha`

To avoid any `NormedAddCommGroup` / `NormedSpace` typeclass diamond with `HolderAtlas`,
`ManifoldC0Alpha A α` carries only its pointwise `Mul`/`One`/`Pow` operations together with
`mulCLM`, `evalCLM`, `exp`, and `expDiv`. Full `NormedCommRing`/`NormedAlgebra` instances live
solely on the private wrapper `C0Alg`, which is linearly isometric to `ManifoldC0Alpha A α`. -/

section C0Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {A : PrecompactAtlas E M} {α : ℝ≥0}

namespace ManifoldC0Alpha

instance instMul : Mul (ManifoldC0Alpha A α) where
  mul u v := ⟨u.1 * v.1, fun i j y z hyz ↦ by
    simp only [Pi.mul_apply, HolderSpace.mul_apply, u.2 i j y z hyz, v.2 i j y z hyz]⟩

instance instOne : One (ManifoldC0Alpha A α) where
  one := ⟨1, fun _ _ _ _ _ ↦ by simp only [Pi.one_apply, HolderSpace.one_apply]⟩

instance instPow : Pow (ManifoldC0Alpha A α) ℕ where
  pow u n := ⟨u.1 ^ n, fun i j y z hyz ↦ by
    simp only [Pi.pow_apply, HolderSpace.pow_apply, u.2 i j y z hyz]⟩

theorem mul_apply (u v : ManifoldC0Alpha A α) (x : M) : (u * v) x = u x * v x :=
  HolderSpace.mul_apply _ _ _

theorem one_apply (x : M) : (1 : ManifoldC0Alpha A α) x = 1 :=
  HolderSpace.one_apply _

theorem pow_apply (u : ManifoldC0Alpha A α) (n : ℕ) (x : M) : (u ^ n) x = u x ^ n :=
  HolderSpace.pow_apply _ n _

@[simp]
theorem chartVal_mul (u v : ManifoldC0Alpha A α) (i : Fin A.N) :
    (u * v).chartVal i = u.chartVal i * v.chartVal i := rfl

@[simp]
theorem chartVal_one (i : Fin A.N) :
    (1 : ManifoldC0Alpha A α).chartVal i = 1 := rfl

theorem mul_comm' (u v : ManifoldC0Alpha A α) : u * v = v * u :=
  Subtype.ext (mul_comm u.1 v.1)

theorem mul_assoc' (u v w : ManifoldC0Alpha A α) : u * v * w = u * (v * w) :=
  Subtype.ext (mul_assoc u.1 v.1 w.1)

theorem one_mul' (u : ManifoldC0Alpha A α) : 1 * u = u :=
  Subtype.ext (one_mul u.1)

theorem mul_one' (u : ManifoldC0Alpha A α) : u * 1 = u :=
  Subtype.ext (mul_one u.1)

theorem zero_mul' (u : ManifoldC0Alpha A α) : 0 * u = 0 :=
  Subtype.ext (zero_mul u.1)

theorem mul_zero' (u : ManifoldC0Alpha A α) : u * 0 = 0 :=
  Subtype.ext (mul_zero u.1)

theorem mul_add' (u v w : ManifoldC0Alpha A α) : u * (v + w) = u * v + u * w :=
  Subtype.ext (left_distrib u.1 v.1 w.1)

theorem add_mul' (u v w : ManifoldC0Alpha A α) : (u + v) * w = u * w + v * w :=
  Subtype.ext (right_distrib u.1 v.1 w.1)

theorem smul_mul_assoc' (c : ℝ) (u v : ManifoldC0Alpha A α) : (c • u) * v = c • (u * v) :=
  Subtype.ext (smul_mul_assoc c u.1 v.1)

theorem mul_smul_comm' (c : ℝ) (u v : ManifoldC0Alpha A α) : u * (c • v) = c • (u * v) :=
  Subtype.ext (mul_smul_comm c u.1 v.1)

theorem norm_mul_le' (u v : ManifoldC0Alpha A α) : ‖u * v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [norm_le_iff (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  intro i
  change ‖u.chartVal i * v.chartVal i‖ ≤ _
  exact (norm_mul_le (u.chartVal i) (v.chartVal i)).trans
    (mul_le_mul (norm_chartVal_le u i) (norm_chartVal_le v i) (norm_nonneg _) (norm_nonneg u))

/-- Pointwise multiplication on `ManifoldC0Alpha A α` as a continuous bilinear map. -/
def mulCLM : ManifoldC0Alpha A α →L[ℝ] ManifoldC0Alpha A α →L[ℝ] ManifoldC0Alpha A α :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v : ManifoldC0Alpha A α ↦ u * v)
      add_mul' smul_mul_assoc' mul_add' mul_smul_comm')
    1 fun u v ↦ by
      simpa only [LinearMap.mk₂_apply, one_mul] using norm_mul_le' u v

@[simp]
theorem mulCLM_apply (u v : ManifoldC0Alpha A α) : mulCLM u v = u * v := rfl

/-- Pointwise evaluation on `ManifoldC0Alpha A α` as a continuous linear map. -/
def evalCLM (x : M) : ManifoldC0Alpha A α →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u x
      map_add' := fun u v ↦ add_apply u v x
      map_smul' := fun c u ↦ smul_apply c u x }
    1 fun u ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Real.norm_eq_abs] using
        abs_apply_le_norm u x

@[simp]
theorem evalCLM_apply (x : M) (u : ManifoldC0Alpha A α) : evalCLM x u = u x := rfl

theorem contDiff_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ManifoldC0Alpha A α} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x ↦ f x * g x) :=
  (mulCLM (A := A) (α := α)).isBoundedBilinearMap.contDiff.comp (hf.prodMk hg)

/-- Exponential `exp u = ∑' m, (m!)⁻¹ • u ^ m` on `ManifoldC0Alpha A α`. -/
def exp (u : ManifoldC0Alpha A α) : ManifoldC0Alpha A α :=
  ∑' m : ℕ, (m.factorial : ℝ)⁻¹ • u ^ m

/-- Divided exponential `expDiv u = ∑' m, ((m + 1)!)⁻¹ • u ^ m` on `ManifoldC0Alpha A α`. -/
def expDiv (u : ManifoldC0Alpha A α) : ManifoldC0Alpha A α :=
  ∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ • u ^ m

/-- Private Banach-algebra wrapper around `ManifoldC0Alpha A α` used only inside proofs to transfer
entire-analyticity of `NormedSpace.exp` and `TauCeti.BandoMabuchi.expDiv` without introducing
global `NormedCommRing`/`NormedAlgebra` diamonds on `ManifoldC0Alpha`. -/
private structure C0Alg (A : PrecompactAtlas E M) (α : ℝ≥0) where
  val : ManifoldC0Alpha A α

private theorem C0Alg.ext {u v : C0Alg A α} (h : u.val = v.val) : u = v := by
  cases u; cases v; congr

private instance : AddCommGroup (C0Alg A α) where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul n u := ⟨n • u.val⟩
  add_assoc _ _ _ := C0Alg.ext (add_assoc _ _ _)
  zero_add _ := C0Alg.ext (zero_add _)
  add_zero _ := C0Alg.ext (add_zero _)
  nsmul_zero u := C0Alg.ext (zero_nsmul u.val)
  nsmul_succ n u := C0Alg.ext (succ_nsmul u.val n)
  zsmul_zero' u := C0Alg.ext (zero_zsmul u.val)
  zsmul_succ' n u := C0Alg.ext (by
    change (Int.ofNat n.succ : ℤ) • u.val = (Int.ofNat n : ℤ) • u.val + u.val
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n u := C0Alg.ext (by
    change Int.negSucc n • u.val = -((Int.ofNat n.succ : ℤ) • u.val)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  neg_add_cancel _ := C0Alg.ext (neg_add_cancel _)
  add_comm _ _ := C0Alg.ext (add_comm _ _)
  sub_eq_add_neg _ _ := C0Alg.ext (sub_eq_add_neg _ _)

private instance : CommRing (C0Alg A α) where
  __ := (inferInstance : AddCommGroup (C0Alg A α))
  mul u v := ⟨u.val * v.val⟩
  one := ⟨1⟩
  natCast n := ⟨⟨(n : C0ChartProd A α), fun _ _ _ _ _ ↦ by
    simp only [Pi.natCast_apply, HolderSpace.natCast_apply]⟩⟩
  intCast n := ⟨⟨(n : C0ChartProd A α), fun _ _ _ _ _ ↦ by
    simp only [Pi.intCast_apply, HolderSpace.intCast_apply]⟩⟩
  mul_assoc _ _ _ := C0Alg.ext (mul_assoc' _ _ _)
  one_mul _ := C0Alg.ext (one_mul' _)
  mul_one _ := C0Alg.ext (mul_one' _)
  left_distrib _ _ _ := C0Alg.ext (mul_add' _ _ _)
  right_distrib _ _ _ := C0Alg.ext (add_mul' _ _ _)
  zero_mul _ := C0Alg.ext (zero_mul' _)
  mul_zero _ := C0Alg.ext (mul_zero' _)
  mul_comm _ _ := C0Alg.ext (mul_comm' _ _)
  natCast_zero := C0Alg.ext (Subtype.ext Nat.cast_zero)
  natCast_succ n := C0Alg.ext (Subtype.ext (Nat.cast_succ n))
  intCast_ofNat n := C0Alg.ext (Subtype.ext (Int.cast_natCast n))
  intCast_negSucc n := C0Alg.ext (Subtype.ext (Int.cast_negSucc n))

private instance : Norm (C0Alg A α) := ⟨fun u ↦ ‖u.val‖⟩

private instance : Dist (C0Alg A α) := ⟨fun u v ↦ dist u.val v.val⟩

private instance : NormedCommRing (C0Alg A α) where
  __ := (inferInstance : CommRing (C0Alg A α))
  dist_self u := dist_self u.val
  dist_comm u v := dist_comm u.val v.val
  dist_triangle u v w := dist_triangle u.val v.val w.val
  eq_of_dist_eq_zero h := C0Alg.ext (eq_of_dist_eq_zero h)
  dist_eq u v := by
    change dist u.val v.val = ‖-u.val + v.val‖
    rw [neg_add_eq_sub, ← dist_eq_norm, dist_comm]
  norm_mul_le u v := norm_mul_le' u.val v.val

private instance : Algebra ℝ (C0Alg A α) where
  smul c u := ⟨c • u.val⟩
  algebraMap :=
    { toFun := fun c ↦ ⟨⟨algebraMap ℝ (C0ChartProd A α) c, fun _ _ _ _ _ ↦ by
        simp only [Pi.algebraMap_apply, HolderSpace.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply]⟩⟩
      map_one' := C0Alg.ext (Subtype.ext (map_one _))
      map_mul' := fun a b ↦ C0Alg.ext (Subtype.ext (map_mul _ a b))
      map_zero' := C0Alg.ext (Subtype.ext (map_zero _))
      map_add' := fun a b ↦ C0Alg.ext (Subtype.ext (map_add _ a b)) }
  commutes' _ _ := mul_comm _ _
  smul_def' c u := C0Alg.ext (Subtype.ext (Algebra.smul_def c u.val.1))

private instance : NormedAlgebra ℝ (C0Alg A α) where
  __ := (inferInstance : Algebra ℝ (C0Alg A α))
  norm_smul_le c u := norm_smul_le c u.val

private def c0AlgEquiv : ManifoldC0Alpha A α ≃L[ℝ] C0Alg A α where
  toFun u := ⟨u⟩
  invFun u := u.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    ((isometry_iff_dist_eq (f := (C0Alg.mk : ManifoldC0Alpha A α → C0Alg A α))).2
      fun _ _ ↦ rfl).continuous
  continuous_invFun :=
    ((isometry_iff_dist_eq (f := (C0Alg.val : C0Alg A α → ManifoldC0Alpha A α))).2
      fun _ _ ↦ rfl).continuous

private instance : CompleteSpace (C0Alg A α) := by
  have e : ManifoldC0Alpha A α ≃ᵤ C0Alg A α :=
    { toEquiv := c0AlgEquiv.toEquiv
      uniformContinuous_toFun :=
        ((isometry_iff_dist_eq (f := (C0Alg.mk : ManifoldC0Alpha A α → C0Alg A α))).2
          fun _ _ ↦ rfl).uniformContinuous
      uniformContinuous_invFun :=
        ((isometry_iff_dist_eq (f := (C0Alg.val : C0Alg A α → ManifoldC0Alpha A α))).2
          fun _ _ ↦ rfl).uniformContinuous }
  exact e.completeSpace_iff.1 inferInstance

private theorem c0AlgEquiv_pow (u : ManifoldC0Alpha A α) (n : ℕ) :
    c0AlgEquiv (u ^ n) = (c0AlgEquiv u) ^ n := by
  induction n with
  | zero =>
    refine C0Alg.ext (Subtype.ext ?_)
    exact pow_zero u.1
  | succ n ih =>
    rw [pow_succ]
    refine C0Alg.ext (Subtype.ext ?_)
    have ih' : (u ^ n).1 = ((c0AlgEquiv u) ^ n).val.1 := by
      simpa [c0AlgEquiv] using congrArg (fun z ↦ z.val.1) ih
    change u.1 ^ (n + 1) = ((c0AlgEquiv u) ^ n).val.1 * u.1
    rw [← ih', pow_succ]
    rfl

private theorem summable_exp_terms (u : ManifoldC0Alpha A α) :
    Summable fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • u ^ m := by
  have h := NormedSpace.expSeries_summable (𝕂 := ℝ) (c0AlgEquiv u)
  have h1 : Summable fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • (c0AlgEquiv u) ^ m := by
    simpa only [NormedSpace.expSeries_apply_eq] using h
  have h2 := h1.map c0AlgEquiv.symm.toLinearMap c0AlgEquiv.symm.continuous
  refine h2.congr fun m ↦ ?_
  change c0AlgEquiv.symm ((m.factorial : ℝ)⁻¹ • (c0AlgEquiv u) ^ m) = _
  rw [← c0AlgEquiv_pow, ← map_smul, c0AlgEquiv.symm_apply_apply]

private theorem summable_expDiv_terms (u : ManifoldC0Alpha A α) :
    Summable fun m : ℕ ↦ ((m + 1).factorial : ℝ)⁻¹ • u ^ m := by
  have h1 : Summable fun m : ℕ ↦ ((m + 1).factorial : ℝ)⁻¹ • (c0AlgEquiv u) ^ m :=
    (summable_norm_expDiv (c0AlgEquiv u)).of_norm
  have h2 := h1.map c0AlgEquiv.symm.toLinearMap c0AlgEquiv.symm.continuous
  refine h2.congr fun m ↦ ?_
  change c0AlgEquiv.symm (((m + 1).factorial : ℝ)⁻¹ • (c0AlgEquiv u) ^ m) = _
  rw [← c0AlgEquiv_pow, ← map_smul, c0AlgEquiv.symm_apply_apply]

private theorem c0AlgEquiv_exp (u : ManifoldC0Alpha A α) :
    c0AlgEquiv (exp u) = NormedSpace.exp (c0AlgEquiv u) := by
  change c0AlgEquiv.toContinuousLinearMap (exp u) = _
  rw [exp, c0AlgEquiv.toContinuousLinearMap.map_tsum (summable_exp_terms u),
    NormedSpace.exp_eq_tsum ℝ]
  refine tsum_congr fun m ↦ ?_
  change c0AlgEquiv ((m.factorial : ℝ)⁻¹ • u ^ m) = _
  rw [map_smul, c0AlgEquiv_pow]

private theorem c0AlgEquiv_expDiv (u : ManifoldC0Alpha A α) :
    c0AlgEquiv (expDiv u) = TauCeti.BandoMabuchi.expDiv (c0AlgEquiv u) := by
  change c0AlgEquiv.toContinuousLinearMap (expDiv u) = _
  rw [expDiv, c0AlgEquiv.toContinuousLinearMap.map_tsum (summable_expDiv_terms u),
    TauCeti.BandoMabuchi.expDiv]
  refine tsum_congr fun m ↦ ?_
  change c0AlgEquiv (((m + 1).factorial : ℝ)⁻¹ • u ^ m) = _
  rw [map_smul, c0AlgEquiv_pow]

/-- Pointwise formula for the exponential on `ManifoldC0Alpha A α`. -/
theorem exp_apply (u : ManifoldC0Alpha A α) (x : M) : (exp u) x = Real.exp (u x) := by
  rw [exp, ← evalCLM_apply x, (evalCLM (A := A) (α := α) x).map_tsum (summable_exp_terms u),
    Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine tsum_congr fun m ↦ ?_
  rw [evalCLM_apply, smul_apply, pow_apply, smul_eq_mul]

theorem expDiv_zero : expDiv (0 : ManifoldC0Alpha A α) = 1 := by
  apply c0AlgEquiv.injective
  rw [c0AlgEquiv_expDiv]
  change TauCeti.BandoMabuchi.expDiv (0 : C0Alg A α) = (1 : C0Alg A α)
  exact TauCeti.BandoMabuchi.expDiv_zero (𝔸 := C0Alg A α)

theorem mul_expDiv (u : ManifoldC0Alpha A α) : u * expDiv u = exp u - 1 := by
  apply c0AlgEquiv.injective
  have h := TauCeti.BandoMabuchi.mul_expDiv (c0AlgEquiv u)
  rw [← c0AlgEquiv_expDiv, ← c0AlgEquiv_exp] at h
  change c0AlgEquiv u * c0AlgEquiv (expDiv u) = c0AlgEquiv (exp u) - 1
  exact h

theorem contDiff_exp {n : WithTop ℕ∞} : ContDiff ℝ n (exp (A := A) (α := α)) := by
  have h : (exp (A := A) (α := α)) =
      c0AlgEquiv.symm ∘ (NormedSpace.exp : C0Alg A α → C0Alg A α) ∘ c0AlgEquiv := by
    ext u x
    change (exp u) x = (c0AlgEquiv.symm (NormedSpace.exp (c0AlgEquiv u))) x
    rw [← c0AlgEquiv_exp, c0AlgEquiv.symm_apply_apply]
  rw [h]
  exact c0AlgEquiv.symm.contDiff.comp (TauCeti.BandoMabuchi.contDiff_exp.comp c0AlgEquiv.contDiff)

theorem contDiff_expDiv {n : WithTop ℕ∞} : ContDiff ℝ n (expDiv (A := A) (α := α)) := by
  have h : (expDiv (A := A) (α := α)) =
      c0AlgEquiv.symm ∘ (TauCeti.BandoMabuchi.expDiv : C0Alg A α → C0Alg A α) ∘ c0AlgEquiv := by
    ext u x
    change (expDiv u) x = (c0AlgEquiv.symm (TauCeti.BandoMabuchi.expDiv (c0AlgEquiv u))) x
    rw [← c0AlgEquiv_expDiv, c0AlgEquiv.symm_apply_apply]
  rw [h]
  exact c0AlgEquiv.symm.contDiff.comp
    (TauCeti.BandoMabuchi.contDiff_expDiv.comp c0AlgEquiv.contDiff)

/-- Strict Fréchet derivative of `ManifoldC0Alpha.exp`: `D(exp)(u)(h) = exp u * h`. -/
theorem hasStrictFDerivAt_exp (u : ManifoldC0Alpha A α) :
    HasStrictFDerivAt (exp (A := A) (α := α)) (mulCLM (exp u)) u := by
  have hstrict :=
    ((contDiff_exp (A := A) (α := α) (n := ∞)).contDiffAt (x := u)).hasStrictFDerivAt_fderiv
      (by simp)
  suffices hL : fderiv ℝ (exp (A := A) (α := α)) u = mulCLM (exp u) by rwa [← hL]
  ext1 h
  refine ManifoldC0Alpha.ext fun x ↦ ?_
  have hline : HasDerivAt (fun s : ℝ ↦ exp (u + s • h))
      (fderiv ℝ (exp (A := A) (α := α)) u h) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ u + s • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add u
    have hfd' : HasFDerivAt (exp (A := A) (α := α))
        (fderiv ℝ (exp (A := A) (α := α)) u) (u + (0 : ℝ) • h) := by
      simpa only [zero_smul, add_zero] using hstrict.hasFDerivAt
    exact hfd'.comp_hasDerivAt 0 h1
  have he1 : HasDerivAt (fun s : ℝ ↦ (exp (u + s • h)) x)
      (fderiv ℝ (exp (A := A) (α := α)) u h x) 0 :=
    (evalCLM (A := A) (α := α) x).hasFDerivAt.comp_hasDerivAt 0 hline
  have he2 : HasDerivAt (fun s : ℝ ↦ (exp (u + s • h)) x) (exp u x * h x) 0 := by
    have hfun : (fun s : ℝ ↦ (exp (u + s • h)) x) = fun s : ℝ ↦ Real.exp (u x + s * h x) :=
      funext fun s ↦ by rw [exp_apply, add_apply, smul_apply]
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ ↦ u x + s * h x) (h x) 0 := by
      simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (h x)).const_add (u x)
    refine hlin.exp.congr_deriv ?_
    rw [exp_apply, zero_mul, add_zero]
  simpa only [mulCLM_apply, mul_apply] using he1.unique he2

end ManifoldC0Alpha

end C0Algebra

/-! ### Part 3: Compact Inclusion `C^{2,α'}(M) ↪ C^{2,α}(M)` for `α < α'` -/

section C2Inclusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Every inner closed ball of a `PrecompactAtlas` is a `BoundedSpace`. -/
theorem boundedSpace_innerClosedBall (A : PrecompactAtlas E M) (i : Fin A.N) :
    BoundedSpace ↥(A.innerClosedBall i) :=
  ⟨Metric.isBounded_iff.2 ⟨2 * A.rad i, fun y _ z _ ↦ by
    simpa only [Subtype.dist_eq] using (dist_triangle_right y.1 z.1 (A.center i)).trans
      (by linarith [mem_closedBall.1 y.2, mem_closedBall.1 z.2])⟩⟩

/-- Chartwise fiber inclusion `C2ChartFiber A α' i →L[ℝ] C2ChartFiber A α i` for `α ≤ α'`. -/
def c2FiberInclusion (A : PrecompactAtlas E M) {α α' : ℝ≥0} (hαα' : α ≤ α') (i : Fin A.N) :
    C2ChartFiber A α' i →L[ℝ] C2ChartFiber A α i :=
  let _ := boundedSpace_innerClosedBall A i
  (ContinuousLinearMap.id ℝ _).prodMap
    ((ContinuousLinearMap.id ℝ _).prodMap
      (HolderSpace.inclusionL (X := ↥(A.innerClosedBall i))
        (Y := E →L[ℝ] E →L[ℝ] ℝ) hαα'))

/-- Product inclusion `C2ChartProd A α' →L[ℝ] C2ChartProd A α` for `α ≤ α'`. -/
def c2ProdInclusion (A : PrecompactAtlas E M) {α α' : ℝ≥0} (hαα' : α ≤ α') :
    C2ChartProd A α' →L[ℝ] C2ChartProd A α :=
  ContinuousLinearMap.pi fun i ↦
    (c2FiberInclusion A hαα' i).comp (ContinuousLinearMap.proj i)

/-- Continuous inclusion `c2AlphaInclusion : C^{2,α'}(M) →L[ℝ] C^{2,α}(M)` for `α ≤ α'`. -/
def c2AlphaInclusion (A : PrecompactAtlas E M) {α α' : ℝ≥0} (hαα' : α ≤ α') :
    ManifoldC2Alpha A α' →L[ℝ] ManifoldC2Alpha A α :=
  ((c2ProdInclusion A hαα').comp (c2CompatSubmodule A α').subtypeL).codRestrict
    (c2CompatSubmodule A α) fun u ↦ by
      refine ⟨fun i j y z hyz ↦ u.2.1 i j y z hyz,
        fun i y hy ↦ u.2.2.1 i y hy, fun i y hy ↦ ?_⟩
      let _ := boundedSpace_innerClosedBall A i
      have h2 : (((c2ProdInclusion A hαα' u.1) i).2.2 : ↥(A.innerClosedBall i) →
          E →L[ℝ] E →L[ℝ] ℝ) ⟨y, ball_subset_closedBall hy⟩ =
          (u.1 i).2.2 ⟨y, ball_subset_closedBall hy⟩ :=
        HolderSpace.inclusionL_apply hαα' (u.1 i).2.2 ⟨y, ball_subset_closedBall hy⟩
      change HasFDerivAt (extendZero (A.innerClosedBall i) (u.1 i).2.1)
        (((c2ProdInclusion A hαα' u.1) i).2.2 ⟨y, ball_subset_closedBall hy⟩) y
      rw [h2]
      exact u.2.2.2 i y hy

theorem c2AlphaInclusion_apply (A : PrecompactAtlas E M) {α α' : ℝ≥0} (hαα' : α ≤ α')
    (u : ManifoldC2Alpha A α') (x : M) :
    c2AlphaInclusion A hαα' u x = u x := rfl

@[simp]
theorem c2AlphaInclusion_chartVal (A : PrecompactAtlas E M) {α α' : ℝ≥0} (hαα' : α ≤ α')
    (u : ManifoldC2Alpha A α') (i : Fin A.N) :
    (c2AlphaInclusion A hαα' u).chartVal i = u.chartVal i := rfl

@[simp]
theorem c2AlphaInclusion_chartFDeriv (A : PrecompactAtlas E M) {α α' : ℝ≥0} (hαα' : α ≤ α')
    (u : ManifoldC2Alpha A α') (i : Fin A.N) :
    (c2AlphaInclusion A hαα' u).chartFDeriv i = u.chartFDeriv i := rfl

@[simp]
theorem c2AlphaInclusion_chartSecondFDeriv_apply (A : PrecompactAtlas E M) {α α' : ℝ≥0}
    (hαα' : α ≤ α') (u : ManifoldC2Alpha A α') (i : Fin A.N)
    (y : ↥(A.innerClosedBall i)) :
    (c2AlphaInclusion A hαα' u).chartSecondFDeriv i y = u.chartSecondFDeriv i y := by
  let _ := boundedSpace_innerClosedBall A i
  exact HolderSpace.inclusionL_apply hαα' (u.chartSecondFDeriv i) y

@[simp]
theorem c2AlphaInclusion_ofSmooth [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : PrecompactAtlas E M) {α α' : ℝ≥0} (hαα' : α ≤ α') (hα'1 : α' ≤ 1)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    c2AlphaInclusion A hαα' (ManifoldC2Alpha.ofSmooth A α' hα'1 φ) =
      ManifoldC2Alpha.ofSmooth A α (hαα'.trans hα'1) φ :=
  ManifoldC2Alpha.ext fun x ↦ by
    rw [c2AlphaInclusion_apply, ManifoldC2Alpha.ofSmooth_apply, ManifoldC2Alpha.ofSmooth_apply]

/-- Chart first-derivative component is `‖u‖`-Lipschitz on `A.innerClosedBall i`. -/
private theorem lipschitzWith_chartFDeriv_c2 [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : PrecompactAtlas E M) (α : ℝ≥0) (u : ManifoldC2Alpha A α) (i : Fin A.N) :
    LipschitzWith ‖u‖₊ (u.chartFDeriv i) := by
  have hcd : ContDiffOn ℝ 1 (fderiv ℝ (u ∘ (A.chart i).symm)) (A.chart i).target :=
    (u.contDiffOn_chart i).fderiv_of_isOpen (isOpen_extChartAt_target _) (by norm_num)
  have hlip : LipschitzOnWith ‖u‖₊ (fderiv ℝ (u ∘ (A.chart i).symm)) (A.innerClosedBall i) := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderivWithin_le
      (fun y hy ↦ ((hcd.contDiffAt ((isOpen_extChartAt_target _).mem_nhds
        (A.innerClosedBall_subset_target i hy))).differentiableAt
          one_ne_zero).differentiableWithinAt)
      (fun y hy ↦ ?_) (convex_closedBall _ _)
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_closedBall_pos _ (A.rad_pos i) y hy)
      ((hcd.contDiffAt ((isOpen_extChartAt_target _).mem_nhds
        (A.innerClosedBall_subset_target i hy))).differentiableAt one_ne_zero),
      ← u.chartSecondFDeriv_apply i ⟨y, hy⟩, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    exact ((u.chartSecondFDeriv i).norm_apply_le ⟨y, hy⟩).trans (u.norm_chartSecondFDeriv_le i)
  intro y z
  simpa only [u.chartFDeriv_apply i, Subtype.edist_eq] using hlip y.2 z.2

/-- Compactness of a chartwise fiber map into `C2ChartFiber A α i` on the unit ball of
`ManifoldC2Alpha A α'` when `α < α'`. -/
private theorem isCompact_closure_image_closedBall_fiber [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, E) ∞ M] (A : PrecompactAtlas E M) {α α' : ℝ≥0} (hαα' : α < α')
    (i : Fin A.N) :
    IsCompact (closure ((fun u : ManifoldC2Alpha A α' ↦
      (c2AlphaInclusion A hαα'.le u).1 i) '' closedBall (0 : ManifoldC2Alpha A α') 1)) := by
  let _ : CompactSpace ↥(A.innerClosedBall i) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ := boundedSpace_innerClosedBall A i
  let B : Set (ManifoldC2Alpha A α') := closedBall 0 1
  have h1 : IsCompact (closure ((fun u : ManifoldC2Alpha A α' ↦ u.chartVal i) '' B)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) 1)
      (isCompact_closedBall _ _) _ ?_ ?_
    · rintro _ y ⟨u, hu, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact ((u.chartVal i).norm_coe_le_norm y).trans
        ((u.norm_chartVal_le i).trans (mem_closedBall_zero_iff.1 hu))
    · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ t)
        continuous_id.continuousAt _ ?_
      rintro y z ⟨_, u, hu, rfl⟩
      have hlip := u.lipschitzWith_chartVal i
      have hu1 : ‖u.chartFDeriv i‖ ≤ 1 :=
        (u.norm_chartFDeriv_le i).trans (mem_closedBall_zero_iff.1 hu)
      calc dist (u.chartVal i y) (u.chartVal i z)
          ≤ ‖u.chartFDeriv i‖ * dist y z := by simpa [coe_nnNorm] using hlip.dist_le_mul y z
        _ ≤ 1 * dist y z := by gcongr
        _ = dist y z := one_mul _
  have h2 : IsCompact (closure ((fun u : ManifoldC2Alpha A α' ↦ u.chartFDeriv i) '' B)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : E →L[ℝ] ℝ) 1)
      (isCompact_closedBall _ _) _ ?_ ?_
    · rintro _ y ⟨u, hu, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact ((u.chartFDeriv i).norm_coe_le_norm y).trans
        ((u.norm_chartFDeriv_le i).trans (mem_closedBall_zero_iff.1 hu))
    · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ t)
        continuous_id.continuousAt _ ?_
      rintro y z ⟨_, u, hu, rfl⟩
      have hlip := lipschitzWith_chartFDeriv_c2 A α' u i
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
      calc dist (u.chartFDeriv i y) (u.chartFDeriv i z)
          ≤ ‖u‖ * dist y z := by simpa [coe_nnNorm] using hlip.dist_le_mul y z
        _ ≤ 1 * dist y z := by gcongr
        _ = dist y z := one_mul _
  have h3 : IsCompact (closure ((fun u : ManifoldC2Alpha A α' ↦
      HolderSpace.inclusionL hαα'.le (u.chartSecondFDeriv i)) '' B)) := by
    have hcomp : IsCompactOperator (HolderSpace.inclusionL (X := ↥(A.innerClosedBall i))
        (Y := E →L[ℝ] E →L[ℝ] ℝ) hαα'.le) :=
      HolderSpace.isCompactOperator_inclusionL hαα'
    refine (hcomp.isCompact_closure_image_closedBall 1).of_isClosed_subset isClosed_closure
      (closure_mono ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u.chartSecondFDeriv i, mem_closedBall_zero_iff.2
      ((u.norm_chartSecondFDeriv_le i).trans (mem_closedBall_zero_iff.1 hu)), rfl⟩
  refine (h1.prod (h2.prod h3)).of_isClosed_subset isClosed_closure (closure_minimal ?_
    (isClosed_closure.prod (isClosed_closure.prod isClosed_closure)))
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨subset_closure ⟨u, hu, rfl⟩, subset_closure ⟨u, hu, rfl⟩, subset_closure ⟨u, hu, rfl⟩⟩

/-- **Compactness of `C^{2,α'}(M) ↪ C^{2,α}(M)`** for `α < α'`. -/
theorem isCompactOperator_c2AlphaInclusion [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : PrecompactAtlas E M) {α α' : ℝ≥0} (hαα' : α < α') :
    IsCompactOperator (c2AlphaInclusion A hαα'.le) := by
  refine (isCompactOperator_iff_totallyBounded_image_closedBall
    (c2AlphaInclusion A hαα'.le : ManifoldC2Alpha A α' →ₗ[ℝ] ManifoldC2Alpha A α) one_pos).2 ?_
  have hprod : TotallyBounded
      ((fun u : ManifoldC2Alpha A α' ↦ (c2AlphaInclusion A hαα'.le u).1) ''
        closedBall (0 : ManifoldC2Alpha A α') 1) := by
    have hpi : IsCompact (Set.univ.pi fun i : Fin A.N ↦
        closure ((fun u : ManifoldC2Alpha A α' ↦
          (c2AlphaInclusion A hαα'.le u).1 i) '' closedBall (0 : ManifoldC2Alpha A α') 1)) :=
      isCompact_univ_pi fun i ↦ isCompact_closure_image_closedBall_fiber A hαα' i
    refine hpi.totallyBounded.subset ?_
    rintro _ ⟨u, hu, rfl⟩ i _
    exact subset_closure ⟨u, hu, rfl⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨t, htimg, htfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hprod ε hε
  refine ⟨(Subtype.val : ManifoldC2Alpha A α → C2ChartProd A α) ⁻¹' t,
    htfin.preimage Subtype.val_injective.injOn, ?_⟩
  rintro f ⟨u, hu, rfl⟩
  obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.1 (hcover ⟨u, hu, rfl⟩)
  obtain ⟨v, _, rfl⟩ := htimg hyt
  refine mem_iUnion₂.2 ⟨c2AlphaInclusion A hαα'.le v, hyt, ?_⟩
  rw [mem_ball] at hy ⊢
  exact hy

/-- **Sequential compactness of bounded sequences in `C^{2,α'}(M)` inside `C^{2,α}(M)`** for
`α < α'`: every norm-bounded sequence in `C^{2,α'}(M)` has a subsequence converging in `C^{2,α}(M)`.
-/
theorem exists_tendsto_of_bounded_c2Alpha [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : PrecompactAtlas E M) {α α' : ℝ≥0} (hαα' : α < α')
    {u : ℕ → ManifoldC2Alpha A α'} {R : ℝ} (hu : ∀ k, ‖u k‖ ≤ R) :
    ∃ (u_lim : ManifoldC2Alpha A α) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ c2AlphaInclusion A hαα'.le (u (φ k))) atTop (𝓝 u_lim) := by
  let R' : ℝ := max R 1
  have hcomp := (isCompactOperator_c2AlphaInclusion A hαα').isCompact_closure_image_closedBall R'
  have hmem : ∀ k, c2AlphaInclusion A hαα'.le (u k) ∈
      closure (c2AlphaInclusion A hαα'.le '' closedBall (0 : ManifoldC2Alpha A α') R') := fun k ↦
    subset_closure ⟨u k, mem_closedBall_zero_iff.2 ((hu k).trans (le_max_left R 1)), rfl⟩
  obtain ⟨u_lim, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hmem
  exact ⟨u_lim, φ, hφ, hlim⟩

end C2Inclusion

end BandoMabuchi
end TauCeti

end
