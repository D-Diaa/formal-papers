module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HodgeRegularity
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSpectrum

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Tangential Hodge Subspace, Coercive Shifted Form, and All-Order Resolvent Bootstrap

This module constructs the variational framework and all-order Sobolev resolvent lifts for the
tangential Hodge Laplacian `-Δ₁` on a smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`):

1. **Vector `L²` coordinate maps** (`vecLpCoordL`, `vecLpSingleL`, `sum_vecLpSingleL_vecLpCoordL`,
   `vecLp_inner_eq_sum_coord`) and the **closed tangential `H¹` Hilbert space** (`HodgeTanVec`,
   `hodgeTanCoordL`, `hodgeTanValueL`, `isCompactOperator_hodgeTanValueL`,
   `denseRange_hodgeTanValueL`).
2. **Shifted tangential Hodge bilinear form and coercivity** (`hodgeShiftedForm`,
   `hodgeShiftedForm_apply`, `hodgeShiftedForm_symm`, `exists_hodgeCoerciveShift`).
3. **Shifted Hodge resolvent and all-order elliptic bootstrap** (`hodgeResolventMap`,
   `hodgeResolventOp`, `exists_hodgeResolventLift`, `exists_hodgeIterResolvent`) via
   `exists_wkp_of_isHodgeWeakSol` and the closed-graph theorem.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped BigOperators ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### Section 1: Vector `L²` Coordinate Maps and Closed Tangential `H¹` Subspace -/

/-- Almost-everywhere evaluation of a finite sum in `Lp`. -/
theorem lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    ((∑ i ∈ s, f i : Lp E p μ) : α → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (Lp.coeFn_zero E p μ).mono fun x hx ↦ by
      simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ t, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert hat]

/-- `i`-th coordinate projection `L²(Ω; ℝⁿ) →L[ℝ] L²(Ω; ℝ)`. -/
def vecLpCoordL {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  ContinuousLinearMap.compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

/-- `i`-th basis-vector inclusion `L²(Ω; ℝ) →L[ℝ] L²(Ω; ℝⁿ)`. -/
def vecLpSingleL {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  ContinuousLinearMap.compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
    ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.basisFun (Fin n) ℝ i))

theorem vecLpCoordL_ae {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (f : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    (vecLpCoordL Ω i f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ f x i := by
  rw [vecLpCoordL]
  exact (ContinuousLinearMap.coeFn_compLpL
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) f).mono fun x hx ↦ by
    simpa only [EuclideanSpace.proj, PiLp.proj_apply] using hx

theorem vecLpSingleL_ae {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    (vecLpSingleL Ω i f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ f x • EuclideanSpace.basisFun (Fin n) ℝ i := by
  rw [vecLpSingleL]
  exact (ContinuousLinearMap.coeFn_compLpL
    ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.basisFun (Fin n) ℝ i)) f).mono fun x hx ↦ by
    simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self] using hx

@[simp]
theorem vecLpCoordL_vecLpSingleL_same {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    vecLpCoordL Ω i (vecLpSingleL Ω i f) = f := by
  refine Lp.ext ?_
  filter_upwards [vecLpCoordL_ae Ω i (vecLpSingleL Ω i f), vecLpSingleL_ae Ω i f] with x h1 h2
  rw [h1, h2]
  simp [EuclideanSpace.basisFun_apply]

theorem vecLpCoordL_vecLpSingleL_ne {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    {i j : Fin n} (hij : i ≠ j)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    vecLpCoordL Ω i (vecLpSingleL Ω j f) = 0 := by
  refine Lp.ext ?_
  filter_upwards [vecLpCoordL_ae Ω i (vecLpSingleL Ω j f), vecLpSingleL_ae Ω j f,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x h1 h2 h0
  rw [h1, h2, h0, Pi.zero_apply]
  simp [EuclideanSpace.basisFun_apply, hij]

theorem sum_vecLpSingleL_vecLpCoordL {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∑ i : Fin n, vecLpSingleL Ω i (vecLpCoordL Ω i f) = f := by
  refine Lp.ext ?_
  filter_upwards [lp_coeFn_finset_sum Finset.univ
      (fun i : Fin n ↦ vecLpSingleL Ω i (vecLpCoordL Ω i f)),
    ae_all_iff.mpr (fun i ↦ vecLpSingleL_ae Ω i (vecLpCoordL Ω i f)),
    ae_all_iff.mpr (fun i ↦ vecLpCoordL_ae Ω i f)] with x hsum hs hc
  rw [hsum]
  have hrew : ∑ i : Fin n, vecLpSingleL Ω i (vecLpCoordL Ω i f) x =
      ∑ i : Fin n, f x i • EuclideanSpace.basisFun (Fin n) ℝ i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hs i, hc i]
  rw [hrew]
  ext k
  simp [EuclideanSpace.basisFun_apply, Pi.single_apply]

theorem vecLp_inner_eq_sum_coord {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f g : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ⟪f, g⟫_ℝ =
      ∑ i : Fin n, ∫ x in (Ω : Set _), vecLpCoordL Ω i f x * vecLpCoordL Ω i g x := by
  rw [L2.inner_def]
  have hint : ∀ i : Fin n,
      IntegrableOn (fun x ↦ vecLpCoordL Ω i f x * vecLpCoordL Ω i g x) (Ω : Set _) := fun i ↦
    (Lp.memLp (vecLpCoordL Ω i f)).integrable_mul (Lp.memLp (vecLpCoordL Ω i g))
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr (fun i ↦ vecLpCoordL_ae Ω i f),
    ae_all_iff.mpr (fun i ↦ vecLpCoordL_ae Ω i g)] with x hf hg
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hf i, hg i, RCLike.inner_apply, conj_trivial, mul_comm]

theorem norm_vecLpSingleL_le_one {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    ‖vecLpSingleL Ω i‖ ≤ 1 := by
  refine (ContinuousLinearMap.norm_compLpL_le _).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, norm_smul, one_mul]
  have h1 : ‖EuclideanSpace.basisFun (Fin n) ℝ i‖ = 1 :=
    (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i
  rw [h1, mul_one]

/-- Tangential `H¹` vector fields `{V ∈ H¹(Ω; ℝⁿ) | ⟨V, ∇ρ⟩ = 0 on ∂Ω}` equipped with the
induced `H¹(Ω; ℝⁿ)` Hilbert space structure. -/
@[ext]
structure HodgeTanVec {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) where
  /-- Underlying `H¹(Ω; ℝⁿ)` vector field. -/
  val : PiLp 2 (fun _ : Fin n ↦ W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2)
  /-- Tangential boundary condition `⟨V, ∇ρ⟩ = 0` on `∂Ω`. -/
  isTan : IsTanVec hn hΩ ρ val.ofLp

theorem isTanVec_neg {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : PiLp 2 (fun _ : Fin n ↦ W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2)}
    (hV : IsTanVec hn hΩ ρ V.ofLp) : IsTanVec hn hΩ ρ (-V).ofLp := by
  have h1 : IsTanVec hn hΩ ρ ((-1 : ℝ) • V.ofLp) := isTanVec_smul hn hΩ (-1) hV
  have h2 : (-V).ofLp = (-1 : ℝ) • V.ofLp := by
    funext i; exact (neg_one_smul ℝ (V.ofLp i)).symm
  rw [h2]; exact h1

theorem isTanVec_sub {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {V W : PiLp 2 (fun _ : Fin n ↦ W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2)}
    (hV : IsTanVec hn hΩ ρ V.ofLp) (hW : IsTanVec hn hΩ ρ W.ofLp) :
    IsTanVec hn hΩ ρ (V - W).ofLp := by
  have h1 := isTanVec_add hn hΩ hV (isTanVec_neg hn hΩ hW)
  have h2 : (V - W).ofLp = V.ofLp + (-W).ofLp := by
    funext i; exact sub_eq_add_neg (V.ofLp i) (W.ofLp i)
  rw [h2]; exact h1

theorem isTanVec_nsmul {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (k : ℕ)
    {V : PiLp 2 (fun _ : Fin n ↦ W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2)}
    (hV : IsTanVec hn hΩ ρ V.ofLp) : IsTanVec hn hΩ ρ (k • V).ofLp := by
  have h1 : IsTanVec hn hΩ ρ ((k : ℝ) • V.ofLp) := isTanVec_smul hn hΩ (k : ℝ) hV
  have h2 : (k • V).ofLp = (k : ℝ) • V.ofLp := by
    funext i; exact (Nat.cast_smul_eq_nsmul ℝ k (V.ofLp i)).symm
  rw [h2]; exact h1

theorem isTanVec_zsmul {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (k : ℤ)
    {V : PiLp 2 (fun _ : Fin n ↦ W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2)}
    (hV : IsTanVec hn hΩ ρ V.ofLp) : IsTanVec hn hΩ ρ (k • V).ofLp := by
  have h1 : IsTanVec hn hΩ ρ ((k : ℝ) • V.ofLp) := isTanVec_smul hn hΩ (k : ℝ) hV
  have h2 : (k • V).ofLp = (k : ℝ) • V.ofLp := by
    funext i; exact (Int.cast_smul_eq_zsmul ℝ k (V.ofLp i)).symm
  rw [h2]; exact h1

instance {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {hρ_cd : ContDiff ℝ ∞ ρ} :
    NormedAddCommGroup (HodgeTanVec hn hΩ hρ_cd) where
  zero := ⟨0, isTanVec_zero hn hΩ ρ⟩
  add V W := ⟨V.val + W.val, isTanVec_add hn hΩ V.isTan W.isTan⟩
  neg V := ⟨-V.val, isTanVec_neg hn hΩ V.isTan⟩
  sub V W := ⟨V.val - W.val, isTanVec_sub hn hΩ V.isTan W.isTan⟩
  nsmul k V := ⟨k • V.val, isTanVec_nsmul hn hΩ k V.isTan⟩
  zsmul k V := ⟨k • V.val, isTanVec_zsmul hn hΩ k V.isTan⟩
  add_assoc a b c := HodgeTanVec.ext (add_assoc a.val b.val c.val)
  zero_add a := HodgeTanVec.ext (zero_add a.val)
  add_zero a := HodgeTanVec.ext (add_zero a.val)
  add_comm a b := HodgeTanVec.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := HodgeTanVec.ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := HodgeTanVec.ext (neg_add_cancel a.val)
  nsmul_zero a := HodgeTanVec.ext (AddMonoid.nsmul_zero a.val)
  nsmul_succ k a := HodgeTanVec.ext (AddMonoid.nsmul_succ k a.val)
  zsmul_zero' a := HodgeTanVec.ext (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' k a := HodgeTanVec.ext (SubNegMonoid.zsmul_succ' k a.val)
  zsmul_neg' k a := HodgeTanVec.ext (SubNegMonoid.zsmul_neg' k a.val)
  norm V := ‖V.val‖
  dist V W := ‖V.val - W.val‖
  dist_self V := by simp
  dist_comm V W := norm_sub_rev V.val W.val
  dist_triangle U V W := norm_sub_le_norm_sub_add_norm_sub U.val V.val W.val
  eq_of_dist_eq_zero h := HodgeTanVec.ext (sub_eq_zero.mp (norm_eq_zero.mp h))
  dist_eq x y := by
    change ‖x.val - y.val‖ = ‖-x.val + y.val‖
    rw [neg_add_eq_sub, norm_sub_rev]

@[simp]
theorem hodgeTanVec_val_zero {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {hρ_cd : ContDiff ℝ ∞ ρ} :
    (0 : HodgeTanVec hn hΩ hρ_cd).val = 0 := rfl

@[simp]
theorem hodgeTanVec_val_add {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {hρ_cd : ContDiff ℝ ∞ ρ}
    (V W : HodgeTanVec hn hΩ hρ_cd) : (V + W).val = V.val + W.val := rfl

@[simp]
theorem hodgeTanVec_val_neg {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {hρ_cd : ContDiff ℝ ∞ ρ}
    (V : HodgeTanVec hn hΩ hρ_cd) : (-V).val = -V.val := rfl

@[simp]
theorem hodgeTanVec_val_sub {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {hρ_cd : ContDiff ℝ ∞ ρ}
    (V W : HodgeTanVec hn hΩ hρ_cd) : (V - W).val = V.val - W.val := rfl

@[simp]
theorem hodgeTanVec_norm {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {hρ_cd : ContDiff ℝ ∞ ρ}
    (V : HodgeTanVec hn hΩ hρ_cd) : ‖V‖ = ‖V.val‖ := rfl

@[simp]
theorem hodgeTanVec_dist {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {hρ_cd : ContDiff ℝ ∞ ρ}
    (V W : HodgeTanVec hn hΩ hρ_cd) : dist V W = ‖V.val - W.val‖ := rfl

instance {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {hρ_cd : ContDiff ℝ ∞ ρ} :
    InnerProductSpace ℝ (HodgeTanVec hn hΩ hρ_cd) where
  smul c V := ⟨c • V.val, isTanVec_smul hn hΩ c V.isTan⟩
  one_smul V := HodgeTanVec.ext (one_smul ℝ V.val)
  mul_smul c d V := HodgeTanVec.ext (mul_smul c d V.val)
  smul_zero c := HodgeTanVec.ext (smul_zero c)
  smul_add c V W := HodgeTanVec.ext (smul_add c V.val W.val)
  add_smul c d V := HodgeTanVec.ext (add_smul c d V.val)
  zero_smul V := HodgeTanVec.ext (zero_smul ℝ V.val)
  norm_smul_le c V := (norm_smul c V.val).le
  inner V W := ⟪V.val, W.val⟫_ℝ
  norm_sq_eq_re_inner V := by simp
  conj_inner_symm V W := by simp [real_inner_comm]
  add_left U V W := inner_add_left U.val V.val W.val
  smul_left U V c := real_inner_smul_left U.val V.val c

@[simp]
theorem hodgeTanVec_val_smul {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {hρ_cd : ContDiff ℝ ∞ ρ}
    (c : ℝ) (V : HodgeTanVec hn hΩ hρ_cd) : (c • V).val = c • V.val := rfl

@[simp]
theorem hodgeTanVec_inner {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {hρ_cd : ContDiff ℝ ∞ ρ}
    (V W : HodgeTanVec hn hΩ hρ_cd) : ⟪V, W⟫_ℝ = ⟪V.val, W.val⟫_ℝ := rfl

private theorem isClosed_isTanVec_set {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) :
    IsClosed {V : PiLp 2
      (fun _ : Fin n ↦ W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) |
      IsTanVec hn hΩ ρ V.ofLp} := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  have hfr_cpt : IsCompact (frontier SΩ) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hnu_top : ∀ i : Fin n,
      MemLp (fun x ↦ ⟪gradient ρ x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ) ⊤
        (surfaceMeasure SΩ) := fun i ↦ by
    have hcont : Continuous (fun x ↦ ⟪gradient ρ x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ) :=
      ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (hρ_cd.continuous_fderiv (by simp))).inner continuous_const
    obtain ⟨M, hM⟩ := hfr_cpt.exists_bound_of_continuousOn hcont.norm.continuousOn
    exact memLp_top_of_bound hcont.aestronglyMeasurable (max 0 M) <|
      (ae_surfaceMeasure_frontier SΩ).mono fun x hx ↦
        (by simpa using hM x hx : ‖⟪gradient ρ x, _⟫_ℝ‖ ≤ M).trans (le_max_right _ _)
  let T : Fin n →
      PiLp 2 (fun _ : Fin n ↦ W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) →L[ℝ]
        Lp ℝ 2 (surfaceMeasure SΩ) := fun i ↦
    ((ContinuousLinearMap.lsmul ℝ ℝ).holderL (surfaceMeasure SΩ) ⊤ 2 2
      ((hnu_top i).toLp _)).comp
      ((smoothDomainTrace hn hΩ).comp (PiLp.proj 2 (fun _ : Fin n ↦ W1p volume Ω 2) i))
  let N : PiLp 2 (fun _ : Fin n ↦ W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) →L[ℝ]
      Lp ℝ 2 (surfaceMeasure SΩ) := ∑ i : Fin n, T i
  have hN_ae : ∀ V, (N V : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[surfaceMeasure SΩ]
      fun x ↦ ∑ i : Fin n, ⟪gradient ρ x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
        smoothDomainTrace hn hΩ (V.ofLp i) x := fun V ↦ by
    have hT_ae : ∀ i : Fin n, (T i V : _ → ℝ) =ᵐ[surfaceMeasure SΩ]
        fun x ↦ ⟪gradient ρ x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
          smoothDomainTrace hn hΩ (V.ofLp i) x := fun i ↦ by
      filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2)
          ((hnu_top i).toLp _) (smoothDomainTrace hn hΩ (V.ofLp i)),
        (hnu_top i).coeFn_toLp] with x h1 h2
      simp only [T, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
        ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.lsmul_apply,
        smul_eq_mul] at h1 ⊢
      rw [h1, h2]
    have hsum : N V = ∑ i : Fin n, T i V := by simp [N]
    rw [hsum]
    filter_upwards [lp_coeFn_finset_sum Finset.univ (fun i : Fin n ↦ T i V),
      ae_all_iff.mpr hT_ae] with x hs ht
    rw [hs]
    exact Finset.sum_congr rfl fun i _ ↦ ht i
  have hset : {V : PiLp 2
      (fun _ : Fin n ↦ W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) |
      IsTanVec hn hΩ ρ V.ofLp} = N ⁻¹' {0} := by
    ext V
    rw [mem_ofPred_eq, isTanVec_iff, mem_preimage, mem_singleton_iff]
    constructor
    · intro htan
      refine Lp.ext ?_
      filter_upwards [hN_ae V, htan, Lp.coeFn_zero ℝ 2 (surfaceMeasure SΩ)] with x h1 h2 h0
      rw [h1, h2, h0, Pi.zero_apply]
    · intro h0
      filter_upwards [hN_ae V, Lp.coeFn_zero ℝ 2 (surfaceMeasure SΩ)] with x h1 h2
      rw [← h1, h0, h2, Pi.zero_apply]
  rw [hset]
  exact isClosed_singleton.preimage N.continuous

instance {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {hρ_cd : ContDiff ℝ ∞ ρ} :
    CompleteSpace (HodgeTanVec hn hΩ hρ_cd) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hval_cauchy : CauchySeq (fun k ↦ (u k).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    simpa only [dist_eq_norm, hodgeTanVec_norm, hodgeTanVec_val_sub] using hu
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hval_cauchy
  have hL_tan : IsTanVec hn hΩ ρ L.ofLp :=
    (isClosed_isTanVec_set hn hΩ hρ_cd).mem_of_tendsto hL
      (Eventually.of_forall fun k ↦ (u k).isTan)
  refine ⟨⟨L, hL_tan⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  simpa only [dist_eq_norm, hodgeTanVec_norm, hodgeTanVec_val_sub] using hL

/-- Coordinate projection `HodgeTanVec →L[ℝ] W^{1,2}(Ω)`. -/
def hodgeTanCoordL {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (i : Fin n) :
    HodgeTanVec hn hΩ hρ_cd →L[ℝ] W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 :=
  LinearMap.mkContinuous
    { toFun := fun V ↦ V.val.ofLp i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by simp [hodgeTanVec_val_smul] }
    1 fun V ↦ by
      rw [one_mul, hodgeTanVec_norm]
      exact PiLp.norm_apply_le V.val i

@[simp]
theorem hodgeTanCoordL_apply {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (i : Fin n)
    (V : HodgeTanVec hn hΩ hρ_cd) :
    hodgeTanCoordL hn hΩ hρ_cd i V = V.val.ofLp i := by
  rw [hodgeTanCoordL]; rfl

/-- Compact dense embedding `J : HodgeTanVec →L[ℝ] L²(Ω; ℝⁿ)`. -/
def hodgeTanValueL {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) :
    HodgeTanVec hn hΩ hρ_cd →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  LinearMap.mkContinuous
    { toFun := fun V ↦ ∑ i : Fin n, vecLpSingleL Ω i (W1p.value (V.val.ofLp i))
      map_add' := fun V W ↦
        (Finset.sum_congr rfl fun i _ ↦
          have hv : W1p.value ((V + W).val.ofLp i) =
              W1p.value (V.val.ofLp i) + W1p.value (W.val.ofLp i) := by
            rw [hodgeTanVec_val_add, WithLp.ofLp_add, Pi.add_apply]
            simpa only [W1p.valueL_apply] using
              map_add (W1p.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
                (Omega := Ω) (p := 2)) (V.val.ofLp i) (W.val.ofLp i)
          (congrArg (vecLpSingleL Ω i) hv).trans (map_add (vecLpSingleL Ω i) _ _)).trans
          Finset.sum_add_distrib
      map_smul' := fun c V ↦
        (Finset.sum_congr rfl fun i _ ↦
          have hv : W1p.value ((c • V).val.ofLp i) = c • W1p.value (V.val.ofLp i) := by
            rw [hodgeTanVec_val_smul, WithLp.ofLp_smul, Pi.smul_apply]
            simpa only [W1p.valueL_apply] using
              map_smul (W1p.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
                (Omega := Ω) (p := 2)) c (V.val.ofLp i)
          (congrArg (vecLpSingleL Ω i) hv).trans (map_smul (vecLpSingleL Ω i) c _)).trans
          Finset.smul_sum.symm }
    (n : ℝ) fun V ↦ by
      have hterm : ∀ i : Fin n, ‖vecLpSingleL Ω i (W1p.value (V.val.ofLp i))‖ ≤ ‖V‖ := fun i ↦ by
        have h1 : ‖vecLpSingleL Ω i (W1p.value (V.val.ofLp i))‖ ≤ ‖W1p.value (V.val.ofLp i)‖ := by
          calc ‖vecLpSingleL Ω i (W1p.value (V.val.ofLp i))‖
              ≤ ‖vecLpSingleL Ω i‖ * ‖W1p.value (V.val.ofLp i)‖ := (vecLpSingleL Ω i).le_opNorm _
            _ ≤ 1 * ‖W1p.value (V.val.ofLp i)‖ :=
                mul_le_mul_of_nonneg_right (norm_vecLpSingleL_le_one Ω i) (norm_nonneg _)
            _ = ‖W1p.value (V.val.ofLp i)‖ := one_mul _
        have h2 : ‖W1p.value (V.val.ofLp i)‖ ≤ ‖V.val.ofLp i‖ := by
          have hsq : ‖W1p.value (V.val.ofLp i)‖ ^ 2 ≤ ‖V.val.ofLp i‖ ^ 2 := by
            have hinner := w1p_inner_eq_value_add_gradient (V.val.ofLp i) (V.val.ofLp i)
            rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
              real_inner_self_eq_norm_sq] at hinner
            nlinarith [sq_nonneg ‖W1p.gradient (V.val.ofLp i)‖]
          nlinarith [norm_nonneg (W1p.value (V.val.ofLp i)), norm_nonneg (V.val.ofLp i)]
        exact h1.trans (h2.trans ((PiLp.norm_apply_le V.val i).trans (hodgeTanVec_norm V).symm.le))
      calc ‖∑ i : Fin n, vecLpSingleL Ω i (W1p.value (V.val.ofLp i))‖
          ≤ ∑ i : Fin n, ‖vecLpSingleL Ω i (W1p.value (V.val.ofLp i))‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, ‖V‖ := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (n : ℝ) * ‖V‖ := by simp

theorem hodgeTanValueL_apply {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (V : HodgeTanVec hn hΩ hρ_cd) :
    hodgeTanValueL hn hΩ hρ_cd V = ∑ i : Fin n, vecLpSingleL Ω i (W1p.value (V.val.ofLp i)) := by
  rw [hodgeTanValueL]; rfl

@[simp]
theorem vecLpCoordL_hodgeTanValueL {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (i : Fin n)
    (V : HodgeTanVec hn hΩ hρ_cd) :
    vecLpCoordL Ω i (hodgeTanValueL hn hΩ hρ_cd V) = W1p.value (V.val.ofLp i) := by
  rw [hodgeTanValueL_apply, map_sum, Finset.sum_eq_single i]
  · exact vecLpCoordL_vecLpSingleL_same Ω i _
  · intro j _ hji
    exact vecLpCoordL_vecLpSingleL_ne Ω hji.symm _
  · intro h; exact absurd (Finset.mem_univ i) h

theorem isCompactOperator_hodgeTanValueL {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) :
    IsCompactOperator (hodgeTanValueL hn hΩ hρ_cd) := by
  let f : Fin n → HodgeTanVec hn hΩ hρ_cd →
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun i V ↦ vecLpSingleL Ω i (W1p.value (V.val.ofLp i))
  have hterm : ∀ i : Fin n, IsCompactOperator (f i) := fun i ↦ by
    have hcomp := (isCompactOperator_valueL_smoothDomain hn hΩ).comp_clm
      (hodgeTanCoordL hn hΩ hρ_cd i)
    have heq1 :
        (⇑(W1p.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
            (Omega := Ω) (p := 2)) ∘ ⇑(hodgeTanCoordL hn hΩ hρ_cd i)) =
          fun V : HodgeTanVec hn hΩ hρ_cd ↦ W1p.value (V.val.ofLp i) :=
      funext fun V ↦ by simp [hodgeTanCoordL_apply, W1p.valueL_apply]
    have h1 : IsCompactOperator (fun V : HodgeTanVec hn hΩ hρ_cd ↦ W1p.value (V.val.ofLp i)) :=
      heq1 ▸ hcomp
    exact h1.clm_comp (vecLpSingleL Ω i)
  have hsum : ∀ s : Finset (Fin n), IsCompactOperator (fun V ↦ ∑ i ∈ s, f i V) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      have hz : (fun V : HodgeTanVec hn hΩ hρ_cd ↦ ∑ i ∈ (∅ : Finset (Fin n)), f i V) = 0 :=
        funext fun _ ↦ Finset.sum_empty
      exact hz.symm ▸ (isCompactOperator_zero : IsCompactOperator
        (0 : HodgeTanVec hn hΩ hρ_cd →
          Lp (EuclideanSpace ℝ (Fin n)) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    | insert a t hat ih =>
      have heq : (fun V ↦ ∑ i ∈ insert a t, f i V) = fun V ↦ f a V + ∑ i ∈ t, f i V :=
        funext fun V ↦ Finset.sum_insert hat
      exact heq.symm ▸ (hterm a).add ih
  have heq : (⇑(hodgeTanValueL hn hΩ hρ_cd) : HodgeTanVec hn hΩ hρ_cd → _) =
      fun V ↦ ∑ i : Fin n, f i V := funext fun V ↦ hodgeTanValueL_apply hn hΩ hρ_cd V
  exact heq.symm ▸ hsum Finset.univ

theorem denseRange_hodgeTanValueL {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) :
    DenseRange (hodgeTanValueL hn hΩ hρ_cd) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdense : ∀ i : Fin n, ∃ w : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      ‖W1p.value w.1 - vecLpCoordL Ω i f‖ < ε / n := fun i ↦ by
    obtain ⟨w, hw⟩ := Metric.denseRange_iff.mp
      (W1p0.denseRange_valueL_two (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (Omega := Ω)) (vecLpCoordL Ω i f) (ε / n) (div_pos hε hn_pos)
    rw [dist_eq_norm, W1p0.valueL_apply, norm_sub_rev] at hw
    exact ⟨w, hw⟩
  choose w hw using hdense
  let V_raw : PiLp 2 (fun _ : Fin n ↦ W1p volume Ω 2) := WithLp.toLp 2 (fun i ↦ (w i).1)
  have hV_tan : IsTanVec hn hΩ ρ V_raw.ofLp := by
    rw [isTanVec_iff]
    have htr0 : ∀ i : Fin n, smoothDomainTrace hn hΩ (V_raw.ofLp i) = 0 := fun i ↦
      (mem_w1p0Submodule_iff_smoothDomainTrace_eq_zero hn hΩ (w i).1).mp (w i).2
    filter_upwards [Lp.coeFn_zero ℝ 2 (surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))))]
      with x hx0
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [htr0 i, hx0, Pi.zero_apply, mul_zero]
  refine ⟨⟨V_raw, hV_tan⟩, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hdiff : hodgeTanValueL hn hΩ hρ_cd ⟨V_raw, hV_tan⟩ - f =
      ∑ i : Fin n, vecLpSingleL Ω i (W1p.value (w i).1 - vecLpCoordL Ω i f) := by
    conv_lhs =>
      rw [hodgeTanValueL_apply, ← sum_vecLpSingleL_vecLpCoordL Ω f, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (map_sub (vecLpSingleL Ω i) _ _).symm
  rw [hdiff]
  calc ‖∑ i : Fin n, vecLpSingleL Ω i (W1p.value (w i).1 - vecLpCoordL Ω i f)‖
      ≤ ∑ i : Fin n, ‖vecLpSingleL Ω i (W1p.value (w i).1 - vecLpCoordL Ω i f)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ‖W1p.value (w i).1 - vecLpCoordL Ω i f‖ :=
        Finset.sum_le_sum fun i _ ↦ by
          calc ‖vecLpSingleL Ω i (W1p.value (w i).1 - vecLpCoordL Ω i f)‖
              ≤ ‖vecLpSingleL Ω i‖ * ‖W1p.value (w i).1 - vecLpCoordL Ω i f‖ :=
                (vecLpSingleL Ω i).le_opNorm _
            _ ≤ 1 * ‖W1p.value (w i).1 - vecLpCoordL Ω i f‖ :=
                mul_le_mul_of_nonneg_right (norm_vecLpSingleL_le_one Ω i) (norm_nonneg _)
            _ = ‖W1p.value (w i).1 - vecLpCoordL Ω i f‖ := one_mul _
    _ < ∑ _ : Fin n, (ε / n) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          fun i _ ↦ hw i
    _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ ε hn_pos.ne'


/-! ### Section 2: Shifted Tangential Hodge Bilinear Form and Coercivity -/

private theorem hodgeForm_curv_integrable {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (i j : Fin n) (u v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    Integrable (fun x ↦
        ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
          EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
        smoothDomainTrace hn hΩ u x * smoothDomainTrace hn hΩ v x)
      (surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  have hgrad_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hρ_cd.fderiv_right (m := ∞) (by simp))
  have hcont : Continuous (fun x ↦
      ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
        EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ) :=
    ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.basisFun (Fin n) ℝ j)).continuous.comp
      (hgrad_cd.continuous_fderiv (by simp))).inner continuous_const
  have hfr_cpt : IsCompact (frontier SΩ) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨K, hK⟩ := hfr_cpt.exists_bound_of_continuousOn hcont.norm.continuousOn
  have hprod := (Lp.memLp (smoothDomainTrace hn hΩ u)).integrable_mul
    (Lp.memLp (smoothDomainTrace hn hΩ v))
  refine (hprod.norm.const_mul (max 0 K)).mono'
    ((hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul
      (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [ae_surfaceMeasure_frontier SΩ] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, Pi.mul_apply, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((by simpa using hK x hx : |⟪fderiv ℝ (gradient ρ) x _, _⟫_ℝ| ≤ K).trans (le_max_right _ _))
    (by positivity)

private theorem hodgeForm_add_left {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (V₁ V₂ W : Fin n → W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    hodgeForm hn hΩ ρ (V₁ + V₂) W = hodgeForm hn hΩ ρ V₁ W + hodgeForm hn hΩ ρ V₂ W := by
  rw [hodgeForm_def, hodgeForm_def, hodgeForm_def]
  have h1 : ∑ i : Fin n, ∫ x in (Ω : Set _),
        ⟪W1p.gradient ((V₁ + V₂) i) x, W1p.gradient (W i) x⟫_ℝ =
      (∑ i : Fin n, ∫ x in (Ω : Set _), ⟪W1p.gradient (V₁ i) x, W1p.gradient (W i) x⟫_ℝ) +
      (∑ i : Fin n, ∫ x in (Ω : Set _), ⟪W1p.gradient (V₂ i) x, W1p.gradient (W i) x⟫_ℝ) := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_add_distrib
    have ha : IntegrableOn (fun x ↦ ⟪W1p.gradient (V₁ i) x, W1p.gradient (W i) x⟫_ℝ) (Ω : Set _) :=
      L2.integrable_inner (𝕜 := ℝ) (W1p.gradient (V₁ i)) (W1p.gradient (W i))
    have hb : IntegrableOn (fun x ↦ ⟪W1p.gradient (V₂ i) x, W1p.gradient (W i) x⟫_ℝ) (Ω : Set _) :=
      L2.integrable_inner (𝕜 := ℝ) (W1p.gradient (V₂ i)) (W1p.gradient (W i))
    have hg : W1p.gradient ((V₁ + V₂) i) = W1p.gradient (V₁ i) + W1p.gradient (V₂ i) := by
      rw [Pi.add_apply]
      simpa only [W1p.gradientL_apply] using
        map_add (W1p.gradientL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
          (Omega := Ω) (p := 2)) (V₁ i) (V₂ i)
    refine (integral_congr_ae ?_).trans (integral_add ha hb)
    filter_upwards [Lp.coeFn_add (W1p.gradient (V₁ i)) (W1p.gradient (V₂ i))] with x hx
    have hpt : W1p.gradient ((V₁ + V₂) i) x = W1p.gradient (V₁ i) x + W1p.gradient (V₂ i) x :=
      (congrArg (fun u : Lp (EuclideanSpace ℝ (Fin n)) 2 _ ↦ u x) hg).trans hx
    exact (congrArg (fun v ↦ ⟪v, W1p.gradient (W i) x⟫_ℝ) hpt).trans (inner_add_left _ _ _)
  have h2 : ∑ i : Fin n, ∑ j : Fin n,
        ∫ x, ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
            EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
          smoothDomainTrace hn hΩ ((V₁ + V₂) j) x * smoothDomainTrace hn hΩ (W i) x
          ∂(surfaceMeasure (Ω : Set _)) =
      (∑ i : Fin n, ∑ j : Fin n,
        ∫ x, ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
            EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
          smoothDomainTrace hn hΩ (V₁ j) x * smoothDomainTrace hn hΩ (W i) x
          ∂(surfaceMeasure (Ω : Set _))) +
      (∑ i : Fin n, ∑ j : Fin n,
        ∫ x, ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
            EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
          smoothDomainTrace hn hΩ (V₂ j) x * smoothDomainTrace hn hΩ (W i) x
          ∂(surfaceMeasure (Ω : Set _))) := by
    refine (Finset.sum_congr rfl fun i _ ↦
      (Finset.sum_congr rfl fun j _ ↦ ?_).trans Finset.sum_add_distrib).trans Finset.sum_add_distrib
    have ht : smoothDomainTrace hn hΩ ((V₁ + V₂) j) =
        smoothDomainTrace hn hΩ (V₁ j) + smoothDomainTrace hn hΩ (V₂ j) :=
      map_add (smoothDomainTrace hn hΩ) (V₁ j) (V₂ j)
    refine (integral_congr_ae ?_).trans
      (integral_add (hodgeForm_curv_integrable hn hΩ hρ_cd i j (V₁ j) (W i))
        (hodgeForm_curv_integrable hn hΩ hρ_cd i j (V₂ j) (W i)))
    filter_upwards [Lp.coeFn_add (smoothDomainTrace hn hΩ (V₁ j))
      (smoothDomainTrace hn hΩ (V₂ j))] with x hx
    have hpt : smoothDomainTrace hn hΩ ((V₁ + V₂) j) x =
        smoothDomainTrace hn hΩ (V₁ j) x + smoothDomainTrace hn hΩ (V₂ j) x :=
      (congrArg (fun u : Lp ℝ 2 _ ↦ u x) ht).trans hx
    let c := ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
      EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ
    let d := smoothDomainTrace hn hΩ (W i) x
    exact (congrArg (fun t ↦ c * t * d) hpt).trans (by ring)
  exact (congrArg₂ (· - ·) h1 h2).trans (add_sub_add_comm _ _ _ _)

private theorem hodgeForm_smul_left {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (V W : Fin n → W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    hodgeForm hn hΩ ρ (c • V) W = c * hodgeForm hn hΩ ρ V W := by
  rw [hodgeForm_def, hodgeForm_def]
  have h1 : ∑ i : Fin n, ∫ x in (Ω : Set _),
        ⟪W1p.gradient ((c • V) i) x, W1p.gradient (W i) x⟫_ℝ =
      c * ∑ i : Fin n, ∫ x in (Ω : Set _), ⟪W1p.gradient (V i) x, W1p.gradient (W i) x⟫_ℝ := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm
    have hg : W1p.gradient ((c • V) i) = c • W1p.gradient (V i) := by
      rw [Pi.smul_apply]
      simpa only [W1p.gradientL_apply] using
        map_smul (W1p.gradientL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
          (Omega := Ω) (p := 2)) c (V i)
    refine (integral_congr_ae ?_).trans (integral_const_mul c _)
    filter_upwards [Lp.coeFn_smul c (W1p.gradient (V i))] with x hx
    have hpt : W1p.gradient ((c • V) i) x = c • W1p.gradient (V i) x :=
      (congrArg (fun u : Lp (EuclideanSpace ℝ (Fin n)) 2 _ ↦ u x) hg).trans hx
    exact (congrArg (fun v ↦ ⟪v, W1p.gradient (W i) x⟫_ℝ) hpt).trans (real_inner_smul_left _ _ _)
  have h2 : ∑ i : Fin n, ∑ j : Fin n,
        ∫ x, ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
            EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
          smoothDomainTrace hn hΩ ((c • V) j) x * smoothDomainTrace hn hΩ (W i) x
          ∂(surfaceMeasure (Ω : Set _)) =
      c * ∑ i : Fin n, ∑ j : Fin n,
        ∫ x, ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
            EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
          smoothDomainTrace hn hΩ (V j) x * smoothDomainTrace hn hΩ (W i) x
          ∂(surfaceMeasure (Ω : Set _)) := by
    refine (Finset.sum_congr rfl fun i _ ↦
      (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm).trans
        (Finset.mul_sum _ _ _).symm
    have ht : smoothDomainTrace hn hΩ ((c • V) j) = c • smoothDomainTrace hn hΩ (V j) :=
      map_smul (smoothDomainTrace hn hΩ) c (V j)
    refine (integral_congr_ae ?_).trans (integral_const_mul c _)
    filter_upwards [Lp.coeFn_smul c (smoothDomainTrace hn hΩ (V j))] with x hx
    have hpt : smoothDomainTrace hn hΩ ((c • V) j) x = c * smoothDomainTrace hn hΩ (V j) x :=
      (congrArg (fun u : Lp ℝ 2 _ ↦ u x) ht).trans hx
    let a := ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
      EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ
    let d := smoothDomainTrace hn hΩ (W i) x
    exact (congrArg (fun t ↦ a * t * d) hpt).trans (by ring)
  exact (congrArg₂ (· - ·) h1 h2).trans (mul_sub c _ _).symm

private theorem hodgeForm_add_right {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (V W₁ W₂ : Fin n → W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    hodgeForm hn hΩ ρ V (W₁ + W₂) = hodgeForm hn hΩ ρ V W₁ + hodgeForm hn hΩ ρ V W₂ := by
  rw [hodgeForm_symm hn hΩ hρ_cd V (W₁ + W₂), hodgeForm_add_left hn hΩ hρ_cd W₁ W₂ V,
    hodgeForm_symm hn hΩ hρ_cd W₁ V, hodgeForm_symm hn hΩ hρ_cd W₂ V]

private theorem hodgeForm_smul_right {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (c : ℝ)
    (V W : Fin n → W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    hodgeForm hn hΩ ρ V (c • W) = c * hodgeForm hn hΩ ρ V W := by
  rw [hodgeForm_symm hn hΩ hρ_cd V (c • W), hodgeForm_smul_left hn hΩ ρ c W V,
    hodgeForm_symm hn hΩ hρ_cd W V]

private theorem lp_abs_mul_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) :
    ∫ x, |f x| * |g x| ∂μ ≤ ‖f‖ * ‖g‖ := by
  have h1 := abs_real_inner_le_norm ((Lp.memLp f).abs.toLp _) ((Lp.memLp g).abs.toLp _)
  have hn1 : ‖(Lp.memLp f).abs.toLp _‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [(Lp.memLp f).abs.coeFn_toLp] with x hx
    rw [hx, Pi.abs_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have hn2 : ‖(Lp.memLp g).abs.toLp _‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [(Lp.memLp g).abs.coeFn_toLp] with x hx
    rw [hx, Pi.abs_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have hin : ⟪(Lp.memLp f).abs.toLp _, (Lp.memLp g).abs.toLp _⟫_ℝ = ∫ x, |f x| * |g x| ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).abs.coeFn_toLp, (Lp.memLp g).abs.coeFn_toLp] with x h1' h2'
    rw [h1', h2', Pi.abs_apply, Pi.abs_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hin, hn1, hn2] at h1
  exact (le_abs_self _).trans h1

private theorem hodgeForm_curv_bound {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ V W : HodgeTanVec hn hΩ hρ_cd,
      |∑ i : Fin n, ∑ j : Fin n,
        ∫ x, ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
            EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
          smoothDomainTrace hn hΩ (V.val.ofLp j) x * smoothDomainTrace hn hΩ (W.val.ofLp i) x
          ∂(surfaceMeasure (Ω : Set _))| ≤
        (n : ℝ) ^ 2 * K * ‖smoothDomainTrace hn hΩ‖ ^ 2 * ‖V‖ * ‖W‖ := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  have hgrad_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hρ_cd.fderiv_right (m := ∞) (by simp))
  have hfr_cpt : IsCompact (frontier SΩ) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨K₀, hK₀⟩ := hfr_cpt.exists_bound_of_continuousOn
    (hgrad_cd.continuous_fderiv (by simp)).norm.continuousOn
  let K : ℝ := max 0 K₀
  have hK_nn : 0 ≤ K := le_max_left _ _
  let C_tr : ℝ := ‖smoothDomainTrace hn hΩ‖
  refine ⟨K, hK_nn, fun V W ↦ ?_⟩
  let term : Fin n → Fin n → ℝ := fun i j ↦
    ∫ x, ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
        EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
      smoothDomainTrace hn hΩ (V.val.ofLp j) x * smoothDomainTrace hn hΩ (W.val.ofLp i) x
      ∂(surfaceMeasure SΩ)
  have hij : ∀ i j : Fin n, |term i j| ≤ K * C_tr ^ 2 * ‖V‖ * ‖W‖ := fun i j ↦ by
    have hprod := (Lp.memLp (smoothDomainTrace hn hΩ (V.val.ofLp j))).integrable_mul
      (Lp.memLp (smoothDomainTrace hn hΩ (W.val.ofLp i)))
    have hcurv : ∀ x ∈ frontier SΩ,
        |⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
          EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ| ≤ K := fun x hx ↦ by
      have h1 : ‖fderiv ℝ (gradient ρ) x‖ ≤ K :=
        (by simpa using hK₀ x hx : ‖fderiv ℝ (gradient ρ) x‖ ≤ K₀).trans (le_max_right _ _)
      calc |⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
              EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ|
          ≤ ‖fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j)‖ *
              ‖EuclideanSpace.basisFun (Fin n) ℝ i‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖fderiv ℝ (gradient ρ) x‖ * ‖EuclideanSpace.basisFun (Fin n) ℝ j‖) * 1 := by
            rw [(EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i]
            exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) zero_le_one
        _ ≤ K := by
            rw [(EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 j, mul_one, mul_one]; exact h1
    have habs_int : |term i j| ≤
        K * ∫ x, |smoothDomainTrace hn hΩ (V.val.ofLp j) x| *
          |smoothDomainTrace hn hΩ (W.val.ofLp i) x| ∂(surfaceMeasure SΩ) := by
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans ?_
      refine integral_mono_ae (hodgeForm_curv_integrable hn hΩ hρ_cd i j _ _).abs
        ((hprod.norm.congr (Eventually.of_forall fun x ↦ by
          simp [Real.norm_eq_abs])).const_mul K) ?_
      filter_upwards [ae_surfaceMeasure_frontier SΩ] with x hx
      set c := ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
        EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ
      set a := smoothDomainTrace hn hΩ (V.val.ofLp j) x
      set b := smoothDomainTrace hn hΩ (W.val.ofLp i) x
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcurv x hx) (by positivity)
    have htrV : ‖smoothDomainTrace hn hΩ (V.val.ofLp j)‖ ≤ C_tr * ‖V‖ :=
      ((smoothDomainTrace hn hΩ).le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left
          ((PiLp.norm_apply_le V.val j).trans (hodgeTanVec_norm V).symm.le) (norm_nonneg _)
    have htrW : ‖smoothDomainTrace hn hΩ (W.val.ofLp i)‖ ≤ C_tr * ‖W‖ :=
      ((smoothDomainTrace hn hΩ).le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left
          ((PiLp.norm_apply_le W.val i).trans (hodgeTanVec_norm W).symm.le) (norm_nonneg _)
    calc |term i j|
        ≤ K * (‖smoothDomainTrace hn hΩ (V.val.ofLp j)‖ *
            ‖smoothDomainTrace hn hΩ (W.val.ofLp i)‖) :=
          habs_int.trans (mul_le_mul_of_nonneg_left (lp_abs_mul_integral_le _ _) hK_nn)
      _ ≤ K * ((C_tr * ‖V‖) * (C_tr * ‖W‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul htrV htrW (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
            hK_nn
      _ = K * C_tr ^ 2 * ‖V‖ * ‖W‖ := by ring
  calc |∑ i : Fin n, ∑ j : Fin n, term i j|
      ≤ ∑ i : Fin n, |∑ j : Fin n, term i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |term i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, (K * C_tr ^ 2 * ‖V‖ * ‖W‖) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij i j
    _ = (n : ℝ) ^ 2 * K * C_tr ^ 2 * ‖V‖ * ‖W‖ := by simp [sq]; ring

private theorem exists_hodgeForm_bound {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (M : ℝ) :
    ∃ C : ℝ, ∀ V W : HodgeTanVec hn hΩ hρ_cd,
      |hodgeForm hn hΩ ρ V.val.ofLp W.val.ofLp +
        M * ⟪hodgeTanValueL hn hΩ hρ_cd V, hodgeTanValueL hn hΩ hρ_cd W⟫_ℝ| ≤
          C * ‖V‖ * ‖W‖ := by
  obtain ⟨K, _, hK⟩ := hodgeForm_curv_bound hn hΩ hρ_cd
  let C_tr : ℝ := ‖smoothDomainTrace hn hΩ‖
  let C : ℝ := (n : ℝ) + (n : ℝ) ^ 2 * K * C_tr ^ 2 + |M| * ‖hodgeTanValueL hn hΩ hρ_cd‖ ^ 2
  refine ⟨C, fun V W ↦ ?_⟩
  rw [hodgeForm_def]
  have hgrad_le : ∀ (U : HodgeTanVec hn hΩ hρ_cd) (i : Fin n),
      ‖W1p.gradient (U.val.ofLp i)‖ ≤ ‖U‖ := fun U i ↦ by
    have h1 : ‖W1p.gradient (U.val.ofLp i)‖ ≤ ‖U.val.ofLp i‖ := by
      have hsq : ‖W1p.gradient (U.val.ofLp i)‖ ^ 2 ≤ ‖U.val.ofLp i‖ ^ 2 := by
        have hinner := w1p_inner_eq_value_add_gradient (U.val.ofLp i) (U.val.ofLp i)
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq] at hinner
        nlinarith [sq_nonneg ‖W1p.value (U.val.ofLp i)‖]
      nlinarith [norm_nonneg (W1p.gradient (U.val.ofLp i)), norm_nonneg (U.val.ofLp i)]
    exact h1.trans ((PiLp.norm_apply_le U.val i).trans (hodgeTanVec_norm U).symm.le)
  let t1 : ℝ := ∑ i : Fin n, ∫ x in (Ω : Set _),
    ⟪W1p.gradient (V.val.ofLp i) x, W1p.gradient (W.val.ofLp i) x⟫_ℝ
  let t2 : ℝ := ∑ i : Fin n, ∑ j : Fin n,
    ∫ x, ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
        EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
      smoothDomainTrace hn hΩ (V.val.ofLp j) x * smoothDomainTrace hn hΩ (W.val.ofLp i) x
      ∂(surfaceMeasure (Ω : Set _))
  let t3 : ℝ := M * ⟪hodgeTanValueL hn hΩ hρ_cd V, hodgeTanValueL hn hΩ hρ_cd W⟫_ℝ
  have ht1 : |t1| ≤ (n : ℝ) * ‖V‖ * ‖W‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin n, |∫ x in (Ω : Set _),
            ⟪W1p.gradient (V.val.ofLp i) x, W1p.gradient (W.val.ofLp i) x⟫_ℝ|
        = ∑ i : Fin n, |⟪W1p.gradient (V.val.ofLp i), W1p.gradient (W.val.ofLp i)⟫_ℝ| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [L2.inner_def]
      _ ≤ ∑ i : Fin n, ‖W1p.gradient (V.val.ofLp i)‖ * ‖W1p.gradient (W.val.ofLp i)‖ :=
          Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _
      _ ≤ ∑ _ : Fin n, (‖V‖ * ‖W‖) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul (hgrad_le V i) (hgrad_le W i)
            (norm_nonneg _) (norm_nonneg _)
      _ = (n : ℝ) * ‖V‖ * ‖W‖ := by simp [mul_assoc]
  have ht2 : |t2| ≤ (n : ℝ) ^ 2 * K * C_tr ^ 2 * ‖V‖ * ‖W‖ := hK V W
  have ht3 : |t3| ≤ |M| * ‖hodgeTanValueL hn hΩ hρ_cd‖ ^ 2 * ‖V‖ * ‖W‖ := by
    dsimp only [t3]; rw [abs_mul]
    calc |M| * |⟪hodgeTanValueL hn hΩ hρ_cd V, hodgeTanValueL hn hΩ hρ_cd W⟫_ℝ|
        ≤ |M| * (‖hodgeTanValueL hn hΩ hρ_cd V‖ * ‖hodgeTanValueL hn hΩ hρ_cd W‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ |M| * ((‖hodgeTanValueL hn hΩ hρ_cd‖ * ‖V‖) * (‖hodgeTanValueL hn hΩ hρ_cd‖ * ‖W‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul ((hodgeTanValueL hn hΩ hρ_cd).le_opNorm V)
              ((hodgeTanValueL hn hΩ hρ_cd).le_opNorm W) (norm_nonneg _) (by positivity))
            (abs_nonneg _)
      _ = |M| * ‖hodgeTanValueL hn hΩ hρ_cd‖ ^ 2 * ‖V‖ * ‖W‖ := by ring
  change |t1 - t2 + t3| ≤ C * ‖V‖ * ‖W‖
  calc |t1 - t2 + t3| ≤ |t1 - t2| + |t3| := abs_add_le _ _
    _ ≤ |t1| + |t2| + |t3| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ (n : ℝ) * ‖V‖ * ‖W‖ + (n : ℝ) ^ 2 * K * C_tr ^ 2 * ‖V‖ * ‖W‖ +
          |M| * ‖hodgeTanValueL hn hΩ hρ_cd‖ ^ 2 * ‖V‖ * ‖W‖ :=
        add_le_add (add_le_add ht1 ht2) ht3
    _ = C * ‖V‖ * ‖W‖ := by dsimp only [C]; ring

/-- The shifted tangential Hodge bilinear form `B_M(V, W) = E(V, W) + M ⟨J V, J W⟩_{L²(Ω; ℝⁿ)}`
as a continuous bilinear functional on `HodgeTanVec`. -/
def hodgeShiftedForm {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (M : ℝ) :
    HodgeTanVec hn hΩ hρ_cd →L[ℝ] HodgeTanVec hn hΩ hρ_cd →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun V ↦
        { toFun := fun W ↦
            hodgeForm hn hΩ ρ V.val.ofLp W.val.ofLp +
              M * ⟪hodgeTanValueL hn hΩ hρ_cd V, hodgeTanValueL hn hΩ hρ_cd W⟫_ℝ
          map_add' := fun W₁ W₂ ↦ by
            have h1 : hodgeForm hn hΩ ρ V.val.ofLp (W₁ + W₂).val.ofLp =
                hodgeForm hn hΩ ρ V.val.ofLp W₁.val.ofLp +
                  hodgeForm hn hΩ ρ V.val.ofLp W₂.val.ofLp :=
              hodgeForm_add_right hn hΩ hρ_cd V.val.ofLp W₁.val.ofLp W₂.val.ofLp
            have h2 : ⟪hodgeTanValueL hn hΩ hρ_cd V, hodgeTanValueL hn hΩ hρ_cd (W₁ + W₂)⟫_ℝ =
                ⟪hodgeTanValueL hn hΩ hρ_cd V, hodgeTanValueL hn hΩ hρ_cd W₁⟫_ℝ +
                  ⟪hodgeTanValueL hn hΩ hρ_cd V, hodgeTanValueL hn hΩ hρ_cd W₂⟫_ℝ :=
              (congrArg (fun u ↦ ⟪hodgeTanValueL hn hΩ hρ_cd V, u⟫_ℝ)
                (map_add (hodgeTanValueL hn hΩ hρ_cd) W₁ W₂)).trans (inner_add_right _ _ _)
            exact (congrArg₂ (· + ·) h1 (congrArg (M * ·) h2)).trans (by ring)
          map_smul' := fun c W ↦ by
            simp only [RingHom.id_apply, smul_eq_mul]
            have h1 : hodgeForm hn hΩ ρ V.val.ofLp (c • W).val.ofLp =
                c * hodgeForm hn hΩ ρ V.val.ofLp W.val.ofLp :=
              hodgeForm_smul_right hn hΩ hρ_cd c V.val.ofLp W.val.ofLp
            have h2 : ⟪hodgeTanValueL hn hΩ hρ_cd V, hodgeTanValueL hn hΩ hρ_cd (c • W)⟫_ℝ =
                c * ⟪hodgeTanValueL hn hΩ hρ_cd V, hodgeTanValueL hn hΩ hρ_cd W⟫_ℝ :=
              (congrArg (fun u ↦ ⟪hodgeTanValueL hn hΩ hρ_cd V, u⟫_ℝ)
                (map_smul (hodgeTanValueL hn hΩ hρ_cd) c W)).trans (real_inner_smul_right _ _ _)
            exact (congrArg₂ (· + ·) h1 (congrArg (M * ·) h2)).trans (by ring) }
      map_add' := fun V₁ V₂ ↦ by
        ext W
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have h1 : hodgeForm hn hΩ ρ (V₁ + V₂).val.ofLp W.val.ofLp =
            hodgeForm hn hΩ ρ V₁.val.ofLp W.val.ofLp +
              hodgeForm hn hΩ ρ V₂.val.ofLp W.val.ofLp :=
          hodgeForm_add_left hn hΩ hρ_cd V₁.val.ofLp V₂.val.ofLp W.val.ofLp
        have h2 : ⟪hodgeTanValueL hn hΩ hρ_cd (V₁ + V₂), hodgeTanValueL hn hΩ hρ_cd W⟫_ℝ =
            ⟪hodgeTanValueL hn hΩ hρ_cd V₁, hodgeTanValueL hn hΩ hρ_cd W⟫_ℝ +
              ⟪hodgeTanValueL hn hΩ hρ_cd V₂, hodgeTanValueL hn hΩ hρ_cd W⟫_ℝ :=
          (congrArg (fun u ↦ ⟪u, hodgeTanValueL hn hΩ hρ_cd W⟫_ℝ)
            (map_add (hodgeTanValueL hn hΩ hρ_cd) V₁ V₂)).trans (inner_add_left _ _ _)
        exact (congrArg₂ (· + ·) h1 (congrArg (M * ·) h2)).trans (by ring)
      map_smul' := fun c V ↦ by
        ext W
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul]
        have h1 : hodgeForm hn hΩ ρ (c • V).val.ofLp W.val.ofLp =
            c * hodgeForm hn hΩ ρ V.val.ofLp W.val.ofLp :=
          hodgeForm_smul_left hn hΩ ρ c V.val.ofLp W.val.ofLp
        have h2 : ⟪hodgeTanValueL hn hΩ hρ_cd (c • V), hodgeTanValueL hn hΩ hρ_cd W⟫_ℝ =
            c * ⟪hodgeTanValueL hn hΩ hρ_cd V, hodgeTanValueL hn hΩ hρ_cd W⟫_ℝ :=
          (congrArg (fun u ↦ ⟪u, hodgeTanValueL hn hΩ hρ_cd W⟫_ℝ)
            (map_smul (hodgeTanValueL hn hΩ hρ_cd) c V)).trans (real_inner_smul_left _ _ _)
        exact (congrArg₂ (· + ·) h1 (congrArg (M * ·) h2)).trans (by ring) }
    (exists_hodgeForm_bound hn hΩ hρ_cd M).choose
    (fun V W ↦ (exists_hodgeForm_bound hn hΩ hρ_cd M).choose_spec V W)

@[simp]
theorem hodgeShiftedForm_apply {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (M : ℝ)
    (V W : HodgeTanVec hn hΩ hρ_cd) :
    hodgeShiftedForm hn hΩ hρ_cd M V W =
      hodgeForm hn hΩ ρ V.val.ofLp W.val.ofLp +
        M * ⟪hodgeTanValueL hn hΩ hρ_cd V, hodgeTanValueL hn hΩ hρ_cd W⟫_ℝ := by
  rw [hodgeShiftedForm]; rfl

theorem hodgeShiftedForm_symm {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (M : ℝ)
    (V W : HodgeTanVec hn hΩ hρ_cd) :
    hodgeShiftedForm hn hΩ hρ_cd M V W = hodgeShiftedForm hn hΩ hρ_cd M W V := by
  rw [hodgeShiftedForm_apply, hodgeShiftedForm_apply, hodgeForm_symm hn hΩ hρ_cd, real_inner_comm]

private theorem hodgeForm_curv_le_sum_trace {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    {K : ℝ} (hK_nn : 0 ≤ K)
    (hcurv_bd : ∀ (i j : Fin n), ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
        EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ| ≤ K)
    (V : HodgeTanVec hn hΩ hρ_cd) :
    ∑ i : Fin n, ∑ j : Fin n,
      ∫ x, ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
          EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
        smoothDomainTrace hn hΩ (V.val.ofLp j) x * smoothDomainTrace hn hΩ (V.val.ofLp i) x
        ∂(surfaceMeasure (Ω : Set _)) ≤
      (n : ℝ) * K * ∑ i : Fin n,
        ∫ x, (smoothDomainTrace hn hΩ (V.val.ofLp i) x) ^ 2 ∂(surfaceMeasure (Ω : Set _)) := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let T : Fin n → ℝ := fun i ↦
    ∫ x, (smoothDomainTrace hn hΩ (V.val.ofLp i) x) ^ 2 ∂(surfaceMeasure SΩ)
  have hbd_ij : ∀ i j : Fin n,
      ∫ x, ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
          EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
        smoothDomainTrace hn hΩ (V.val.ofLp j) x * smoothDomainTrace hn hΩ (V.val.ofLp i) x
        ∂(surfaceMeasure SΩ) ≤ (K / 2) * (T j + T i) := fun i j ↦ by
    have hti : Integrable (fun x ↦ (smoothDomainTrace hn hΩ (V.val.ofLp i) x) ^ 2)
        (surfaceMeasure SΩ) :=
      (Lp.memLp (smoothDomainTrace hn hΩ (V.val.ofLp i))).integrable_sq
    have htj : Integrable (fun x ↦ (smoothDomainTrace hn hΩ (V.val.ofLp j) x) ^ 2)
        (surfaceMeasure SΩ) :=
      (Lp.memLp (smoothDomainTrace hn hΩ (V.val.ofLp j))).integrable_sq
    have h_eq_rhs : (K / 2) * (T j + T i) =
        ∫ x, (K / 2) * ((smoothDomainTrace hn hΩ (V.val.ofLp j) x) ^ 2 +
          (smoothDomainTrace hn hΩ (V.val.ofLp i) x) ^ 2) ∂(surfaceMeasure SΩ) := by
      rw [integral_const_mul, integral_add htj hti]
    rw [h_eq_rhs]
    refine integral_mono_ae (hodgeForm_curv_integrable hn hΩ hρ_cd i j _ _)
      ((htj.add hti).const_mul (K / 2)) ?_
    filter_upwards [ae_surfaceMeasure_frontier SΩ] with x hx
    set a := smoothDomainTrace hn hΩ (V.val.ofLp j) x
    set b := smoothDomainTrace hn hΩ (V.val.ofLp i) x
    set c := ⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
      EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ
    have hab : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
    calc c * a * b ≤ |c * a * b| := le_abs_self _
      _ = |c| * |a * b| := by rw [mul_assoc, abs_mul]
      _ ≤ K * ((a ^ 2 + b ^ 2) / 2) :=
        mul_le_mul (hcurv_bd i j x hx) hab (abs_nonneg _) hK_nn
      _ = (K / 2) * (a ^ 2 + b ^ 2) := by ring
  have hsum_alg : ∑ i : Fin n, ∑ j : Fin n, (K / 2) * (T j + T i) =
      (n : ℝ) * K * ∑ i : Fin n, T i := by
    have h1 : ∀ i : Fin n, ∑ j : Fin n, (K / 2) * (T j + T i) =
        (K / 2) * (∑ j : Fin n, T j) + (n : ℝ) * (K / 2) * T i := fun i ↦ by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  calc ∑ i : Fin n, ∑ j : Fin n, _
      ≤ ∑ i : Fin n, ∑ j : Fin n, (K / 2) * (T j + T i) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hbd_ij i j
    _ = (n : ℝ) * K * ∑ i : Fin n, T i := hsum_alg

/-- Coercivity shift for the tangential Hodge bilinear form: there exists `M ≥ 1` such that
`hodgeShiftedForm hn hΩ hρ_cd M` is coercive on `HodgeTanVec` with constant `1 / 2`. -/
theorem exists_hodgeCoerciveShift {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) :
    ∃ M : ℝ, 1 ≤ M ∧ IsCoercive (hodgeShiftedForm hn hΩ hρ_cd M) := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  have hgrad_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hρ_cd.fderiv_right (m := ∞) (by simp))
  have hfr_cpt : IsCompact (frontier SΩ) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨K₀, hK₀⟩ := hfr_cpt.exists_bound_of_continuousOn
    (hgrad_cd.continuous_fderiv (by simp)).norm.continuousOn
  set K : ℝ := max 0 K₀
  have hK_nn : 0 ≤ K := le_max_left _ _
  have hcurv_bd : ∀ (i j : Fin n), ∀ x ∈ frontier SΩ,
      |⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
        EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ| ≤ K := fun i j x hx ↦ by
    have h1 : ‖fderiv ℝ (gradient ρ) x‖ ≤ K :=
      (by simpa using hK₀ x hx : ‖fderiv ℝ (gradient ρ) x‖ ≤ K₀).trans (le_max_right _ _)
    calc |⟪fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j),
            EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ|
        ≤ ‖fderiv ℝ (gradient ρ) x (EuclideanSpace.basisFun (Fin n) ℝ j)‖ *
            ‖EuclideanSpace.basisFun (Fin n) ℝ i‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ (gradient ρ) x‖ * ‖EuclideanSpace.basisFun (Fin n) ℝ j‖) * 1 := by
          rw [(EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i]
          exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) zero_le_one
      _ ≤ K := by
          rw [(EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 j, mul_one, mul_one]; exact h1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let ε : ℝ := (2 * (n : ℝ) * (K + 1))⁻¹
  have hε_pos : 0 < ε := by positivity
  obtain ⟨Ctr, hCtr_nn, htr⟩ := trace_sq_le_eps_grad_add hn hΩ hε_pos
  let M : ℝ := max 1 ((n : ℝ) * K * Ctr + 1 / 2)
  refine ⟨M, le_max_left _ _, 1 / 2, by norm_num, fun V ↦ ?_⟩
  rw [hodgeShiftedForm_apply, hodgeForm_def]
  let G : Fin n → ℝ := fun i ↦ ∫ x in SΩ, ‖W1p.gradient (V.val.ofLp i) x‖ ^ 2
  let L : Fin n → ℝ := fun i ↦ ∫ x in SΩ, (W1p.value (V.val.ofLp i) x) ^ 2
  let T : Fin n → ℝ := fun i ↦
    ∫ x, (smoothDomainTrace hn hΩ (V.val.ofLp i) x) ^ 2 ∂(surfaceMeasure SΩ)
  have hG_eq : ∑ i : Fin n, ∫ x in SΩ, ⟪W1p.gradient (V.val.ofLp i) x,
      W1p.gradient (V.val.ofLp i) x⟫_ℝ = ∑ i : Fin n, G i :=
    Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq])
  have hL_eq : ⟪hodgeTanValueL hn hΩ hρ_cd V, hodgeTanValueL hn hΩ hρ_cd V⟫_ℝ =
      ∑ i : Fin n, L i := by
    rw [vecLp_inner_eq_sum_coord]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [vecLpCoordL_hodgeTanValueL]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hbd_sum := hodgeForm_curv_le_sum_trace hn hΩ hρ_cd hK_nn hcurv_bd V
  have hT_sum : ∑ i : Fin n, T i ≤ ε * (∑ i : Fin n, G i) + Ctr * (∑ i : Fin n, L i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ htr (V.val.ofLp i)
  have hεK : (n : ℝ) * K * ε ≤ 1 / 2 := by
    dsimp only [ε]; rw [mul_inv_le_iff₀ (by positivity)]; linarith
  have hG_nn : 0 ≤ ∑ i : Fin n, G i :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hL_nn : 0 ≤ ∑ i : Fin n, L i :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hM_ge : (n : ℝ) * K * Ctr + 1 / 2 ≤ M := le_max_right _ _
  have hnorm_sq : ‖V‖ ^ 2 = (∑ i : Fin n, G i) + (∑ i : Fin n, L i) := by
    rw [hodgeTanVec_norm, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner := w1p_inner_eq_value_add_gradient (V.val.ofLp i) (V.val.ofLp i)
    rw [real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def] at hinner
    rw [hinner, add_comm]
    congr 1
    · exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [real_inner_self_eq_norm_sq])
    · exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
  rw [hG_eq, hL_eq, mul_assoc, ← sq, hnorm_sq]
  have htr_tot : (n : ℝ) * K * ∑ i : Fin n, T i ≤
      (1 / 2) * (∑ i : Fin n, G i) + ((n : ℝ) * K * Ctr) * (∑ i : Fin n, L i) := by
    calc (n : ℝ) * K * ∑ i : Fin n, T i
        ≤ (n : ℝ) * K * (ε * (∑ i : Fin n, G i) + Ctr * (∑ i : Fin n, L i)) :=
          mul_le_mul_of_nonneg_left hT_sum (by positivity)
      _ = ((n : ℝ) * K * ε) * (∑ i : Fin n, G i) + ((n : ℝ) * K * Ctr) * (∑ i : Fin n, L i) := by
          ring
      _ ≤ (1 / 2) * (∑ i : Fin n, G i) + ((n : ℝ) * K * Ctr) * (∑ i : Fin n, L i) :=
          add_le_add (mul_le_mul_of_nonneg_right hεK hG_nn) le_rfl
  have hML : ((n : ℝ) * K * Ctr + 1 / 2) * (∑ i : Fin n, L i) ≤ M * (∑ i : Fin n, L i) :=
    mul_le_mul_of_nonneg_right hM_ge hL_nn
  linarith

/-! ### Section 3: Shifted Hodge Resolvent and All-Order Elliptic Bootstrap -/

/-- The shifted Hodge resolvent map `(-Δ₁ + M·I)⁻¹ : L²(Ω; ℝⁿ) →L[ℝ] HodgeTanVec`. -/
def hodgeResolventMap {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    {M : ℝ} (hM : IsCoercive (hodgeShiftedForm hn hΩ hρ_cd M)) :
    Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      HodgeTanVec hn hΩ hρ_cd :=
  hM.formSolutionMap (hodgeTanValueL hn hΩ hρ_cd)

/-- The shifted Hodge resolvent operator `(-Δ₁ + M·I)⁻¹ : L²(Ω; ℝⁿ) →L[ℝ] L²(Ω; ℝⁿ)`. -/
def hodgeResolventOp {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    {M : ℝ} (hM : IsCoercive (hodgeShiftedForm hn hΩ hρ_cd M)) :
    Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  hM.formSolutionOperator (hodgeTanValueL hn hΩ hρ_cd)

theorem hodgeResolventOp_apply {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    {M : ℝ} (hM : IsCoercive (hodgeShiftedForm hn hΩ hρ_cd M))
    (f : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    hodgeResolventOp hn hΩ hρ_cd hM f =
      hodgeTanValueL hn hΩ hρ_cd (hodgeResolventMap hn hΩ hρ_cd hM f) := by
  rw [hodgeResolventOp, hodgeResolventMap]
  exact hM.formSolutionOperator_apply (hodgeTanValueL hn hΩ hρ_cd) f

theorem hodgeResolventMap_weak {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    {M : ℝ} (hM : IsCoercive (hodgeShiftedForm hn hΩ hρ_cd M))
    (f : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (W : Fin n → W1p volume Ω 2) (hW : IsTanVec hn hΩ ρ W) :
    hodgeForm hn hΩ ρ (hodgeResolventMap hn hΩ hρ_cd hM f).val.ofLp W +
      M * ∑ i : Fin n, ∫ x in (Ω : Set _),
        W1p.value ((hodgeResolventMap hn hΩ hρ_cd hM f).val.ofLp i) x * W1p.value (W i) x =
      ∑ i : Fin n, ∫ x in (Ω : Set _), vecLpCoordL Ω i f x * W1p.value (W i) x := by
  let Wsub : HodgeTanVec hn hΩ hρ_cd := ⟨WithLp.toLp 2 W, hW⟩
  have h1 := hM.apply_formSolutionMap (hodgeTanValueL hn hΩ hρ_cd) f Wsub
  change hodgeShiftedForm hn hΩ hρ_cd M (hodgeResolventMap hn hΩ hρ_cd hM f) Wsub =
    ⟪f, hodgeTanValueL hn hΩ hρ_cd Wsub⟫_ℝ at h1
  rw [hodgeShiftedForm_apply, vecLp_inner_eq_sum_coord, vecLp_inner_eq_sum_coord] at h1
  simp only [vecLpCoordL_hodgeTanValueL] at h1
  exact h1

theorem eq_hodgeResolventMap_of_weak {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    {M : ℝ} (hM : IsCoercive (hodgeShiftedForm hn hΩ hρ_cd M))
    {f : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {U : HodgeTanVec hn hΩ hρ_cd}
    (hU : ∀ W : HodgeTanVec hn hΩ hρ_cd,
      hodgeShiftedForm hn hΩ hρ_cd M U W = ⟪f, hodgeTanValueL hn hΩ hρ_cd W⟫_ℝ) :
    U = hodgeResolventMap hn hΩ hρ_cd hM f := by
  let V := hodgeResolventMap hn hΩ hρ_cd hM f
  have hV : hodgeShiftedForm hn hΩ hρ_cd M V (U - V) =
      ⟪f, hodgeTanValueL hn hΩ hρ_cd (U - V)⟫_ℝ := by
    dsimp only [V]
    rw [hodgeResolventMap]
    exact hM.apply_formSolutionMap (hodgeTanValueL hn hΩ hρ_cd) f (U - V)
  have hdiff : hodgeShiftedForm hn hΩ hρ_cd M (U - V) (U - V) = 0 := by
    rw [map_sub (hodgeShiftedForm hn hΩ hρ_cd M) U V, sub_apply, hU (U - V), hV, sub_self]
  obtain ⟨c, hc, hcoerc⟩ := hM
  have hle : c * ‖U - V‖ ^ 2 ≤ 0 := by
    have := hcoerc (U - V)
    rw [hdiff, mul_assoc, ← sq] at this
    exact this
  have h0 : ‖U - V‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖U - V‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith [mul_pos hc (sq_pos_of_pos hpos)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

private theorem exists_hodgeResolvent_wkp {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {M : ℝ} (hM : IsCoercive (hodgeShiftedForm hn hΩ hρ_cd M)) :
    ∀ (k : ℕ) (f : Fin n → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 k),
      ∃ U : Fin n → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 (k + 2),
        ∀ j : Fin n, Wkp.firstOrder (k + 1) (U j) =
          (hodgeResolventMap hn hΩ hρ_cd hM
            (∑ i : Fin n, vecLpSingleL Ω i (Wkp.value k (f i)))).val.ofLp j
  | 0, f => by
    let F := ∑ i : Fin n, vecLpSingleL Ω i (Wkp.value 0 (f i))
    let u := hodgeResolventMap hn hΩ hρ_cd hM F
    have hF_coord : ∀ i : Fin n, vecLpCoordL Ω i F = Wkp.value 0 (f i) := fun i ↦ by
      dsimp only [F]; rw [map_sum, Finset.sum_eq_single i]
      · exact vecLpCoordL_vecLpSingleL_same Ω i _
      · intro j _ hji; exact vecLpCoordL_vecLpSingleL_ne Ω hji.symm _
      · intro h; exact absurd (Finset.mem_univ i) h
    let rhs : Fin n → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 0 :=
      fun i ↦ f i - M • W1p.value (u.val.ofLp i)
    have hsol : IsHodgeWeakSol hn hΩ ρ (fun i ↦ Wkp.value 0 (rhs i)) u.val.ofLp := by
      rw [isHodgeWeakSol_iff]
      refine ⟨u.isTan, fun W hW ↦ ?_⟩
      have hw := hodgeResolventMap_weak hn hΩ hρ_cd hM F W hW
      simp_rw [hF_coord] at hw
      have hrhs : ∑ i : Fin n, ∫ x in (Ω : Set _), Wkp.value 0 (rhs i) x * W1p.value (W i) x =
          (∑ i : Fin n, ∫ x in (Ω : Set _), Wkp.value 0 (f i) x * W1p.value (W i) x) -
            M * ∑ i : Fin n,
              ∫ x in (Ω : Set _), W1p.value (u.val.ofLp i) x * W1p.value (W i) x := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : IntegrableOn (fun x ↦ Wkp.value 0 (f i) x * W1p.value (W i) x) (Ω : Set _) :=
          (Lp.memLp (Wkp.value 0 (f i))).integrable_mul (Lp.memLp (W1p.value (W i)))
        have h2 : IntegrableOn (fun x ↦ M * (W1p.value (u.val.ofLp i) x * W1p.value (W i) x))
            (Ω : Set _) :=
          ((Lp.memLp (W1p.value (u.val.ofLp i))).integrable_mul
            (Lp.memLp (W1p.value (W i)))).const_mul M
        rw [← integral_const_mul, ← integral_sub h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (f i) (M • W1p.value (u.val.ofLp i)),
          Lp.coeFn_smul M (W1p.value (u.val.ofLp i))] with x hsub hsm
        rw [Wkp.value_zero, Wkp.value_zero, hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hrhs]; linarith
    exact exists_wkp_of_isHodgeWeakSol hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm 0 rhs u.val.ofLp hsol
  | k + 1, f => by
    obtain ⟨Uprev, hUprev⟩ := exists_hodgeResolvent_wkp hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hM k
      (fun i ↦ Wkp.lowerOrder k (f i))
    let F := ∑ i : Fin n, vecLpSingleL Ω i (Wkp.value (k + 1) (f i))
    let u := hodgeResolventMap hn hΩ hρ_cd hM F
    have hF_coord : ∀ i : Fin n, vecLpCoordL Ω i F = Wkp.value (k + 1) (f i) := fun i ↦ by
      dsimp only [F]; rw [map_sum, Finset.sum_eq_single i]
      · exact vecLpCoordL_vecLpSingleL_same Ω i _
      · intro j _ hji; exact vecLpCoordL_vecLpSingleL_ne Ω hji.symm _
      · intro h; exact absurd (Finset.mem_univ i) h
    have hUprev' : ∀ j : Fin n, Wkp.firstOrder (k + 1) (Uprev j) = u.val.ofLp j := fun j ↦ by
      simpa only [u, F, Wkp.value_succ] using hUprev j
    let rhs : Fin n → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 (k + 1) :=
      fun i ↦ f i - M • Wkp.lowerOrder (k + 1) (Uprev i)
    have hsol : IsHodgeWeakSol hn hΩ ρ (fun i ↦ Wkp.value (k + 1) (rhs i)) u.val.ofLp := by
      rw [isHodgeWeakSol_iff]
      refine ⟨u.isTan, fun W hW ↦ ?_⟩
      have hw := hodgeResolventMap_weak hn hΩ hρ_cd hM F W hW
      simp_rw [hF_coord] at hw
      have hrhs : ∑ i : Fin n, ∫ x in (Ω : Set _), Wkp.value (k + 1) (rhs i) x * W1p.value (W i) x =
          (∑ i : Fin n, ∫ x in (Ω : Set _), Wkp.value (k + 1) (f i) x * W1p.value (W i) x) -
            M * ∑ i : Fin n,
              ∫ x in (Ω : Set _), W1p.value (u.val.ofLp i) x * W1p.value (W i) x := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hval_rhs : Wkp.value (k + 1) (rhs i) =
            Wkp.value (k + 1) (f i) - M • W1p.value (u.val.ofLp i) := by
          have hsub : Wkp.value (k + 1) (rhs i) =
              Wkp.value (k + 1) (f i) -
                M • Wkp.value (k + 1) (Wkp.lowerOrder (k + 1) (Uprev i)) := by
            simp only [rhs, ← Wkp.valueL_apply, map_sub, map_smul]
          rw [hsub, ← Wkp.value_succ (k + 1) (Uprev i), ← Wkp.value_firstOrder (k + 1) (Uprev i),
            hUprev' i]
        have h1 : IntegrableOn (fun x ↦ Wkp.value (k + 1) (f i) x * W1p.value (W i) x)
            (Ω : Set _) :=
          (Lp.memLp (Wkp.value (k + 1) (f i))).integrable_mul (Lp.memLp (W1p.value (W i)))
        have h2 : IntegrableOn (fun x ↦ M * (W1p.value (u.val.ofLp i) x * W1p.value (W i) x))
            (Ω : Set _) :=
          ((Lp.memLp (W1p.value (u.val.ofLp i))).integrable_mul
            (Lp.memLp (W1p.value (W i)))).const_mul M
        rw [hval_rhs, ← integral_const_mul, ← integral_sub h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (Wkp.value (k + 1) (f i)) (M • W1p.value (u.val.ofLp i)),
          Lp.coeFn_smul M (W1p.value (u.val.ofLp i))] with x hsub hsm
        rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hrhs]; linarith
    exact exists_wkp_of_isHodgeWeakSol hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm (k + 1) rhs
      u.val.ofLp hsol

/-- **Continuous Hodge resolvent lift**: for every `k : ℕ`, `(-Δ₁ + M·I)⁻¹` lifts to a continuous
linear operator `W^{k,2}(Ω; ℝⁿ) →L[ℝ] W^{k+2,2}(Ω; ℝⁿ)`. -/
theorem exists_hodgeResolventLift {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {M : ℝ} (hM : IsCoercive (hodgeShiftedForm hn hΩ hρ_cd M)) (k : ℕ) :
    ∃ R : PiLp 2 (fun _ : Fin n ↦ Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 k) →L[ℝ]
        PiLp 2 (fun _ : Fin n ↦ Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 (k + 2)),
      ∀ f (j : Fin n), Wkp.firstOrder (k + 1) ((R f).ofLp j) =
        (hodgeResolventMap hn hΩ hρ_cd hM
          (∑ i : Fin n, vecLpSingleL Ω i (Wkp.value k (f.ofLp i)))).val.ofLp j := by
  let assemble : PiLp 2
        (fun _ : Fin n ↦ Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 k) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∑ i : Fin n, vecLpSingleL Ω i (Wkp.value k (f.ofLp i))
        map_add' := fun f₁ f₂ ↦
          (Finset.sum_congr rfl fun i _ ↦
            have hv : Wkp.value k ((f₁ + f₂).ofLp i) =
                Wkp.value k (f₁.ofLp i) + Wkp.value k (f₂.ofLp i) := by
              rw [WithLp.ofLp_add, Pi.add_apply]
              exact Wkp.value_add k (f₁.ofLp i) (f₂.ofLp i)
            (congrArg (vecLpSingleL Ω i) hv).trans (map_add (vecLpSingleL Ω i) _ _)).trans
            Finset.sum_add_distrib
        map_smul' := fun c f ↦
          (Finset.sum_congr rfl fun i _ ↦
            have hv : Wkp.value k ((c • f).ofLp i) = c • Wkp.value k (f.ofLp i) := by
              rw [WithLp.ofLp_smul, Pi.smul_apply]
              exact Wkp.value_smul k c (f.ofLp i)
            (congrArg (vecLpSingleL Ω i) hv).trans (map_smul (vecLpSingleL Ω i) c _)).trans
            Finset.smul_sum.symm }
      ((n : ℝ) * ‖Wkp.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (Omega := Ω) (p := 2) k‖) fun f ↦ by
        calc ‖∑ i : Fin n, vecLpSingleL Ω i (Wkp.value k (f.ofLp i))‖
            ≤ ∑ i : Fin n, ‖vecLpSingleL Ω i (Wkp.value k (f.ofLp i))‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin n, ‖Wkp.value k (f.ofLp i)‖ :=
              Finset.sum_le_sum fun i _ ↦ by
                calc ‖vecLpSingleL Ω i (Wkp.value k (f.ofLp i))‖
                    ≤ ‖vecLpSingleL Ω i‖ * ‖Wkp.value k (f.ofLp i)‖ :=
                      (vecLpSingleL Ω i).le_opNorm _
                  _ ≤ 1 * ‖Wkp.value k (f.ofLp i)‖ :=
                      mul_le_mul_of_nonneg_right (norm_vecLpSingleL_le_one Ω i) (norm_nonneg _)
                  _ = ‖Wkp.value k (f.ofLp i)‖ := one_mul _
          _ ≤ ∑ _ : Fin n, (‖Wkp.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
                (Omega := Ω) (p := 2) k‖ * ‖f‖) :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [← Wkp.valueL_apply]
                exact ((Wkp.valueL k).le_opNorm (f.ofLp i)).trans
                  (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le f i) (norm_nonneg _))
          _ = (n : ℝ) * ‖Wkp.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
                (Omega := Ω) (p := 2) k‖ * ‖f‖ := by simp [mul_assoc]
  have hassemble : ∀ f, assemble f = ∑ i : Fin n, vecLpSingleL Ω i (Wkp.value k (f.ofLp i)) :=
    fun _ ↦ rfl
  choose lift hlift using fun f : PiLp 2 (fun _ : Fin n ↦ Wkp volume Ω 2 k) ↦
    exists_hodgeResolvent_wkp hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hM k f.ofLp
  let g : PiLp 2 (fun _ : Fin n ↦ Wkp volume Ω 2 k) →ₗ[ℝ]
      PiLp 2 (fun _ : Fin n ↦ Wkp volume Ω 2 (k + 2)) :=
    { toFun := fun f ↦ WithLp.toLp 2 (lift f)
      map_add' := fun f₁ f₂ ↦ by
        apply WithLp.ofLp_injective 2; funext j
        refine Wkp.ext (k + 2) ?_
        have hl : Wkp.value (k + 2) (lift (f₁ + f₂) j) =
            W1p.value ((hodgeResolventMap hn hΩ hρ_cd hM (assemble (f₁ + f₂))).val.ofLp j) :=
          (Wkp.value_firstOrder (k + 1) _).symm.trans (congrArg W1p.value (hlift (f₁ + f₂) j))
        have hr : Wkp.value (k + 2) (lift f₁ j + lift f₂ j) =
            W1p.value ((hodgeResolventMap hn hΩ hρ_cd hM (assemble f₁)).val.ofLp j) +
            W1p.value ((hodgeResolventMap hn hΩ hρ_cd hM (assemble f₂)).val.ofLp j) := by
          have h1 : Wkp.value (k + 2) (lift f₁ j + lift f₂ j) =
              Wkp.value (k + 2) (lift f₁ j) + Wkp.value (k + 2) (lift f₂ j) :=
            Wkp.value_add (k + 2) (lift f₁ j) (lift f₂ j)
          have hf1 : Wkp.value (k + 2) (lift f₁ j) =
              W1p.value ((hodgeResolventMap hn hΩ hρ_cd hM (assemble f₁)).val.ofLp j) :=
            (Wkp.value_firstOrder (k + 1) _).symm.trans (congrArg W1p.value (hlift f₁ j))
          have hf2 : Wkp.value (k + 2) (lift f₂ j) =
              W1p.value ((hodgeResolventMap hn hΩ hρ_cd hM (assemble f₂)).val.ofLp j) :=
            (Wkp.value_firstOrder (k + 1) _).symm.trans (congrArg W1p.value (hlift f₂ j))
          exact h1.trans (congrArg₂ (· + ·) hf1 hf2)
        have hlin : (hodgeResolventMap hn hΩ hρ_cd hM (assemble (f₁ + f₂))).val.ofLp j =
            (hodgeResolventMap hn hΩ hρ_cd hM (assemble f₁)).val.ofLp j +
            (hodgeResolventMap hn hΩ hρ_cd hM (assemble f₂)).val.ofLp j := by
          rw [map_add, map_add, hodgeTanVec_val_add]; rfl
        have hvadd : W1p.value
            ((hodgeResolventMap hn hΩ hρ_cd hM (assemble f₁)).val.ofLp j +
              (hodgeResolventMap hn hΩ hρ_cd hM (assemble f₂)).val.ofLp j) =
            W1p.value ((hodgeResolventMap hn hΩ hρ_cd hM (assemble f₁)).val.ofLp j) +
            W1p.value ((hodgeResolventMap hn hΩ hρ_cd hM (assemble f₂)).val.ofLp j) := by
          simpa only [W1p.valueL_apply] using
            map_add (W1p.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
              (Omega := Ω) (p := 2))
              ((hodgeResolventMap hn hΩ hρ_cd hM (assemble f₁)).val.ofLp j)
              ((hodgeResolventMap hn hΩ hρ_cd hM (assemble f₂)).val.ofLp j)
        exact hl.trans <| (congrArg W1p.value hlin).trans <| hvadd.trans hr.symm
      map_smul' := fun c f ↦ by
        apply WithLp.ofLp_injective 2; funext j
        refine Wkp.ext (k + 2) ?_
        have hl : Wkp.value (k + 2) (lift (c • f) j) =
            W1p.value ((hodgeResolventMap hn hΩ hρ_cd hM (assemble (c • f))).val.ofLp j) :=
          (Wkp.value_firstOrder (k + 1) _).symm.trans (congrArg W1p.value (hlift (c • f) j))
        have hr : Wkp.value (k + 2) (c • lift f j) =
            c • W1p.value ((hodgeResolventMap hn hΩ hρ_cd hM (assemble f)).val.ofLp j) := by
          have h1 : Wkp.value (k + 2) (c • lift f j) = c • Wkp.value (k + 2) (lift f j) :=
            Wkp.value_smul (k + 2) c (lift f j)
          have hf : Wkp.value (k + 2) (lift f j) =
              W1p.value ((hodgeResolventMap hn hΩ hρ_cd hM (assemble f)).val.ofLp j) :=
            (Wkp.value_firstOrder (k + 1) _).symm.trans (congrArg W1p.value (hlift f j))
          exact h1.trans (congrArg (c • ·) hf)
        have hlin : (hodgeResolventMap hn hΩ hρ_cd hM (assemble (c • f))).val.ofLp j =
            c • (hodgeResolventMap hn hΩ hρ_cd hM (assemble f)).val.ofLp j := by
          rw [map_smul, map_smul, hodgeTanVec_val_smul]; rfl
        have hvsmul : W1p.value
            (c • (hodgeResolventMap hn hΩ hρ_cd hM (assemble f)).val.ofLp j) =
            c • W1p.value ((hodgeResolventMap hn hΩ hρ_cd hM (assemble f)).val.ofLp j) := by
          simpa only [W1p.valueL_apply] using
            map_smul (W1p.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
              (Omega := Ω) (p := 2)) c
              ((hodgeResolventMap hn hΩ hρ_cd hM (assemble f)).val.ofLp j)
        exact hl.trans <| (congrArg W1p.value hlin).trans <| hvsmul.trans hr.symm }
  let R : PiLp 2 (fun _ : Fin n ↦ Wkp volume Ω 2 k) →L[ℝ]
      PiLp 2 (fun _ : Fin n ↦ Wkp volume Ω 2 (k + 2)) :=
    ContinuousLinearMap.ofSeqClosedGraph (g := g) fun seq x y hx hy ↦ by
      apply WithLp.ofLp_injective 2; funext j
      let proj_val : PiLp 2 (fun _ : Fin n ↦ Wkp volume Ω 2 (k + 2)) →L[ℝ]
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
        (Wkp.valueL (k + 2)).comp (PiLp.proj 2 (fun _ : Fin n ↦ Wkp volume Ω 2 (k + 2)) j)
      let res_val : PiLp 2 (fun _ : Fin n ↦ Wkp volume Ω 2 k) →L[ℝ]
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
        W1p.valueL.comp ((hodgeTanCoordL hn hΩ hρ_cd j).comp
          ((hodgeResolventMap hn hΩ hρ_cd hM).comp assemble))
      have hval1 : Tendsto (fun m ↦ proj_val (g (seq m))) atTop (𝓝 (proj_val y)) :=
        (proj_val.continuous.tendsto y).comp hy
      have heq_fn : ∀ z, proj_val (g z) = res_val z := fun z ↦ by
        dsimp only [proj_val, res_val]
        rw [ContinuousLinearMap.comp_apply, PiLp.proj_apply, Wkp.valueL_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, W1p.valueL_apply, hodgeTanCoordL_apply, hassemble]
        change Wkp.value (k + 2) (lift z j) = _
        rw [← Wkp.value_firstOrder (k + 1), hlift z j]
      have hval2 : Tendsto (fun m ↦ proj_val (g (seq m))) atTop (𝓝 (proj_val (g x))) := by
        simp_rw [heq_fn]
        exact (res_val.continuous.tendsto x).comp hx
      have huniq := tendsto_nhds_unique hval1 hval2
      dsimp only [proj_val] at huniq
      rw [ContinuousLinearMap.comp_apply, PiLp.proj_apply, Wkp.valueL_apply,
        ContinuousLinearMap.comp_apply, PiLp.proj_apply, Wkp.valueL_apply] at huniq
      exact Wkp.ext (k + 2) huniq
  exact ⟨R, fun f j ↦ hlift f j⟩

/-- **Iterated Hodge resolvent**: for every `m : ℕ`, `((-Δ₁ + M·I)⁻¹)^m` lifts to a continuous
linear operator `L²(Ω; ℝⁿ) →L[ℝ] W^{2m,2}(Ω; ℝⁿ)`. -/
theorem exists_hodgeIterResolvent {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {M : ℝ} (hM : IsCoercive (hodgeShiftedForm hn hΩ hρ_cd M)) (m : ℕ) :
    ∃ Rm : Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
        PiLp 2 (fun _ : Fin n ↦ Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 (2 * m)),
      ∀ (i : Fin n)
        (h : Lp (EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
        Wkp.value (2 * m) ((Rm h).ofLp i) =
          vecLpCoordL Ω i (((hodgeResolventOp hn hΩ hρ_cd hM) ^ m) h) := by
  induction m with
  | zero =>
    let R0 : Lp (EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
        PiLp 2 (fun _ : Fin n ↦ Wkp volume Ω 2 0) :=
      (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin n ↦ Wkp volume Ω 2 0)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin n ↦ vecLpCoordL Ω i)
    refine ⟨R0, fun i h ↦ ?_⟩
    simp only [Nat.mul_zero, pow_zero, one_apply_eq_self]
    exact Wkp.value_zero _
  | succ m ih =>
    obtain ⟨Rm, hRm⟩ := ih
    obtain ⟨Rstep, hRstep⟩ :=
      exists_hodgeResolventLift hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hM (2 * m)
    refine ⟨Rstep.comp Rm, fun i h ↦ ?_⟩
    rw [ContinuousLinearMap.comp_apply]
    change Wkp.value (2 * m + 1 + 1) ((Rstep (Rm h)).ofLp i) = _
    rw [← Wkp.value_firstOrder (2 * m + 1), hRstep (Rm h) i]
    have hsum : ∑ j : Fin n, vecLpSingleL Ω j (Wkp.value (2 * m) ((Rm h).ofLp j)) =
        ((hodgeResolventOp hn hΩ hρ_cd hM) ^ m) h := by
      simp_rw [hRm _ h]
      exact sum_vecLpSingleL_vecLpCoordL Ω _
    rw [hsum, ← vecLpCoordL_hodgeTanValueL hn hΩ hρ_cd i, ← hodgeResolventOp_apply,
      pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

end TauCeti.PDE
