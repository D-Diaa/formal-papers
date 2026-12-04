module

public import PaperLib.Optimization.Control.DiscreteLyapunov.DiscreteKYPBase

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Norm
import TauCeti.LinearAlgebra.Matrix.MulVec

/-!
# Discrete-Time Transfer Matrices, Unit-Circle Zeros, and Frequency-Domain Inequalities

Discrete-time complex transfer matrices on the unit circle, unit-circle Rosenbrock kernel
equivalence under Schur stability, discrete-time KYP and output-to-output gain FDIs, Schur
exponential tail energy bounds, and sinusoidal steady-state FDI necessity.

## Main declarations

- `Matrix.dtTransfer`, `Matrix.dtTransfer_isUnit_sub_of_isSchurStable`,
  `Matrix.continuousOn_resolvent_sphere`, `Matrix.continuousOn_dtTransfer_sphere`,
  `Matrix.dtTransfer_mulVec_eq`, `Matrix.IsDtZeroFreeOnUnitCircle`,
  `Matrix.isDtZeroFreeOnUnitCircle_iff`, `Matrix.dtRosenbrock_ker_iff_of_isSchurStable`.
- `Matrix.DtKypFdi`, `Matrix.DtOogFdi`, `Matrix.re_star_dotProduct_dtOogSupply_eq`,
  `Matrix.dtKypFdi_oog_iff_dtOogFdi`.
- `Matrix.IsSchurStable.exists_tsum_pow_mulVec_dot_le`, `Matrix.dtL2EnergySq_le_ofReal_add_tail`,
  `Matrix.dtL2EnergySq_lt_top_of_eventually_zero`, `Matrix.dtOogFdi_of_dtUnitPrimalOutputGain_le`.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology Matrix

namespace Matrix

private lemma self_dot_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

section TransferAndZeros

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- Discrete-time complex transfer matrix $G(z) = C (z I - A)^{-1} B + D$. -/
noncomputable def dtTransfer (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (z : ℂ) : Matrix p m ℂ :=
  C.map Complex.ofRealHom * (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *
    B.map Complex.ofRealHom + D.map Complex.ofRealHom

/-- When `A` is Schur stable and `‖z‖ = 1`, `z • 1 - Aℂ` is invertible. -/
theorem dtTransfer_isUnit_sub_of_isSchurStable {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    {z : ℂ} (hz : ‖z‖ = 1) :
    IsUnit (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom).det := by
  by_contra hnot
  have hmem : z ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
    rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
  linarith [isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA z hmem]

/-- Continuity of `z ↦ (z • 1 - Aℂ)⁻¹` on `Metric.sphere 0 1` under `A.IsSchurStable`. -/
theorem continuousOn_resolvent_sphere {A : Matrix n n ℝ} (hA : A.IsSchurStable) :
    ContinuousOn (fun z : ℂ ↦ (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹)
      (Metric.sphere 0 1) := fun z hz ↦ by
  let f : ℂ → Matrix n n ℂ := fun w ↦ w • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom
  have hne : (f z).det ≠ 0 :=
    (dtTransfer_isUnit_sub_of_isSchurStable hA (by simpa using hz)).ne_zero
  have hf : Continuous f := by fun_prop
  exact ((continuousAt_matrix_inv (f z) (by simpa using continuousAt_inv₀ hne)).comp
    hf.continuousAt).continuousWithinAt

/-- Continuity of `dtTransfer A B C D` on `Metric.sphere 0 1` under `A.IsSchurStable`. -/
theorem continuousOn_dtTransfer_sphere {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) :
    ContinuousOn (dtTransfer A B C D) (Metric.sphere 0 1) := by
  have hwrap : Continuous (fun X : Matrix n n ℂ ↦
      C.map Complex.ofRealHom * X * B.map Complex.ofRealHom + D.map Complex.ofRealHom) := by
    fun_prop
  exact (hwrap.comp_continuousOn (continuousOn_resolvent_sphere hA)).congr fun _ _ ↦ rfl

/-- Action of `dtTransfer A B C D z` on `u : m → ℂ` via the resolvent state `(z I - A)⁻¹ B u`. -/
theorem dtTransfer_mulVec_eq [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (z : ℂ) (u : m → ℂ) :
    dtTransfer A B C D z *ᵥ u =
      C.map Complex.ofRealHom *ᵥ
        ((z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *ᵥ (B.map Complex.ofRealHom *ᵥ u)) +
      D.map Complex.ofRealHom *ᵥ u := by
  rw [dtTransfer, add_mulVec, mulVec_mulVec, mulVec_mulVec]

/-- Predicate asserting that `(A, B, C, D)` has no unit-circle zeros. -/
def IsDtZeroFreeOnUnitCircle [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ u : m → ℂ, dtTransfer A B C D z *ᵥ u = 0 → u = 0

/-- Unfolding characterization of `Matrix.IsDtZeroFreeOnUnitCircle`. -/
@[simp, grind =]
theorem isDtZeroFreeOnUnitCircle_iff [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) :
    IsDtZeroFreeOnUnitCircle A B C D ↔
      ∀ z : ℂ, ‖z‖ = 1 → ∀ u : m → ℂ, dtTransfer A B C D z *ᵥ u = 0 → u = 0 := Iff.rfl

/-- Under `A.IsSchurStable`, unit-circle Rosenbrock system-matrix zeros coincide identically with
null vectors of `dtTransfer A B C D z`. -/
theorem dtRosenbrock_ker_iff_of_isSchurStable [Fintype m] {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) {z : ℂ} (hz : ‖z‖ = 1)
    (ξ : n → ℂ) (u : m → ℂ) :
    ((A.map Complex.ofRealHom - z • (1 : Matrix n n ℂ)) *ᵥ ξ + B.map Complex.ofRealHom *ᵥ u = 0 ∧
      C.map Complex.ofRealHom *ᵥ ξ + D.map Complex.ofRealHom *ᵥ u = 0) ↔
    (ξ = (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *ᵥ (B.map Complex.ofRealHom *ᵥ u) ∧
      dtTransfer A B C D z *ᵥ u = 0) := by
  let M : Matrix n n ℂ := z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom
  have hunit := dtTransfer_isUnit_sub_of_isSchurStable hA hz
  rw [show (A.map Complex.ofRealHom - z • (1 : Matrix n n ℂ)) *ᵥ ξ = -(M *ᵥ ξ) by
    rw [show A.map Complex.ofRealHom - z • (1 : Matrix n n ℂ) = -M by simp [M], neg_mulVec],
    neg_add_eq_zero]
  constructor
  · rintro ⟨hξ, hout⟩
    have hξ' : ξ = M⁻¹ *ᵥ (B.map Complex.ofRealHom *ᵥ u) := by
      rw [← hξ, mulVec_mulVec, nonsing_inv_mul M hunit, one_mulVec]
    exact ⟨hξ', by rw [dtTransfer_mulVec_eq, ← hξ', hout]⟩
  · rintro ⟨hξ, hout⟩
    refine ⟨by rw [hξ, mulVec_mulVec, mul_nonsing_inv M hunit, one_mulVec], ?_⟩
    rw [dtTransfer_mulVec_eq] at hout; rwa [hξ]

end TransferAndZeros

section FrequencyDomainInequalities

variable {n m p₁ p₂ : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Frequency-domain inequality (FDI) on the unit circle for a symmetric supply matrix `Q`. -/
def DtKypFdi (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ u : m → ℂ,
    let ξ := (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *ᵥ (B.map Complex.ofRealHom *ᵥ u)
    let w := Sum.elim ξ u
    (star w ⬝ᵥ ((Q.map Complex.ofRealHom) *ᵥ w)).re ≤ 0

/-- Output-to-output gain frequency-domain inequality (FDI) on the unit circle. -/
def DtOogFdi [Fintype p₁] [Fintype p₂]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ)
    (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ) (γ : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ u : m → ℂ,
    ∑ i : p₁, Complex.normSq ((dtTransfer A B C₁ D₁ z *ᵥ u) i) ≤
      γ * ∑ j : p₂, Complex.normSq ((dtTransfer A B C₂ D₂ z *ᵥ u) j)

private lemma re_star_dot_fromCols_sq {p : Type*} [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (z : ℂ) (u : m → ℂ) :
    let ξ := (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *ᵥ (B.map Complex.ofRealHom *ᵥ u)
    let w := Sum.elim ξ u
    (star w ⬝ᵥ ((((fromCols C D)ᵀ * fromCols C D).map Complex.ofRealHom) *ᵥ w)).re =
      ∑ i : p, Complex.normSq ((dtTransfer A B C D z *ᵥ u) i) := by
  intro ξ w
  let M : Matrix p (n ⊕ m) ℂ := (fromCols C D).map Complex.ofRealHom
  have hmap : (((fromCols C D)ᵀ * fromCols C D).map Complex.ofRealHom) = Mᴴ * M := by
    ext i j; rw [map_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [M]
  have hM : M *ᵥ w = dtTransfer A B C D z *ᵥ u := by
    rw [dtTransfer_mulVec_eq, show M = fromCols (C.map Complex.ofRealHom)
      (D.map Complex.ofRealHom) by simp [M, fromCols_map], fromCols_mulVec_sumElim]
  rw [hmap, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star, hM]
  simp only [dotProduct, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

/-- Complex Hermitian quadratic evaluation of `Matrix.dtOogSupply` along the resolvent lift. -/
theorem re_star_dotProduct_dtOogSupply_eq [Fintype p₁] [Fintype p₂]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ)
    (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ) (γ : ℝ) (z : ℂ) (u : m → ℂ) :
    let ξ := (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *ᵥ (B.map Complex.ofRealHom *ᵥ u)
    let w := Sum.elim ξ u
    (star w ⬝ᵥ ((dtOogSupply C₁ D₁ C₂ D₂ γ).map Complex.ofRealHom *ᵥ w)).re =
      (∑ i : p₁, Complex.normSq ((dtTransfer A B C₁ D₁ z *ᵥ u) i)) -
        γ * ∑ j : p₂, Complex.normSq ((dtTransfer A B C₂ D₂ z *ᵥ u) j) := by
  intro ξ w
  have hmap : (dtOogSupply C₁ D₁ C₂ D₂ γ).map Complex.ofRealHom =
      ((fromCols C₁ D₁)ᵀ * fromCols C₁ D₁).map Complex.ofRealHom -
        (γ : ℂ) • ((fromCols C₂ D₂)ᵀ * fromCols C₂ D₂).map Complex.ofRealHom := by
    ext i j; simp [dtOogSupply_def]
  rw [hmap, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul,
    Complex.re_ofReal_mul, re_star_dot_fromCols_sq A B C₁ D₁ z u,
    re_star_dot_fromCols_sq A B C₂ D₂ z u]

/-- Exact equivalence identifying `DtKypFdi` for `dtOogSupply C₁ D₁ C₂ D₂ γ` with `DtOogFdi`. -/
theorem dtKypFdi_oog_iff_dtOogFdi [Fintype p₁] [Fintype p₂]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ)
    (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ) (γ : ℝ) :
    DtKypFdi A B (dtOogSupply C₁ D₁ C₂ D₂ γ) ↔ DtOogFdi A B C₁ D₁ C₂ D₂ γ :=
  forall₃_congr fun z _ u ↦ by dsimp only; rw [re_star_dotProduct_dtOogSupply_eq, sub_nonpos]

end FrequencyDomainInequalities

section TailBoundsAndSinusoidalNecessity

variable {n m p₁ p₂ : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private def sinSumSq {q : Type*} [Fintype q] (z : ℂ) (η : q → ℂ) (T : ℕ) : ℝ :=
  ∑ k ∈ Finset.range T, (fun i : q ↦ (z ^ k * η i).re) ⬝ᵥ (fun i : q ↦ (z ^ k * η i).re)

omit [DecidableEq n] in
private lemma mulVec_dot_le_frobenius {q : Type*} [Fintype q] (C : Matrix q n ℝ) (w : n → ℝ) :
    (C *ᵥ w) ⬝ᵥ (C *ᵥ w) ≤ (∑ i : q, ∑ j : n, (C i j) ^ 2) * (w ⬝ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec]; rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ by
    simp_rw [← sq]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ C i j) w

omit [DecidableEq n] in
private lemma dtForcedOutput_sinusoid_re {q : Type*} (C : Matrix q n ℝ) (D : Matrix q m ℝ)
    (z : ℂ) (ξ : n → ℂ) (v0 : m → ℂ) (k : ℕ) :
    C *ᵥ (fun i ↦ (z ^ k * ξ i).re) + D *ᵥ (fun j ↦ (z ^ k * v0 j).re) =
      fun i ↦ (z ^ k * (C.map Complex.ofRealHom *ᵥ ξ + D.map Complex.ofRealHom *ᵥ v0) i).re := by
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, map_apply, Complex.ofRealHom_eq_coe]
  rw [mul_add, Complex.add_re, Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Complex.re_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · rw [show z ^ k * ((C i j : ℂ) * ξ j) = (C i j : ℂ) * (z ^ k * ξ j) by ring,
      Complex.re_ofReal_mul]
  · rw [show z ^ k * ((D i j : ℂ) * v0 j) = (D i j : ℂ) * (z ^ k * v0 j) by ring,
      Complex.re_ofReal_mul]

private lemma exists_geom_pow_bound {A : Matrix n n ℝ} (hA : A.IsSchurStable) {p : Type*}
    [Fintype p] (C : Matrix p n ℝ) :
    ∃ (K ρ : ℝ), 0 ≤ K ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (k : ℕ) (x : n → ℝ), ((C * A ^ k) *ᵥ x) ⬝ᵥ ((C * A ^ k) *ᵥ x) ≤ K * ρ ^ k * (x ⬝ᵥ x) := by
  obtain ⟨M, _, r, hr, hbound⟩ := isSchurStable_iff_exists_mulVec_sqrt_bound.mp hA
  let Cn : ℝ := ∑ i : p, ∑ j : n, (C i j) ^ 2
  have hCn : 0 ≤ Cn := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨Cn * M ^ 2, r ^ 2, by positivity, sq_nonneg r, by nlinarith [hr.1, hr.2], fun k x ↦ ?_⟩
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hbound k x) 2
  rw [Real.sq_sqrt (self_dot_nonneg _), mul_pow, mul_pow, Real.sq_sqrt (self_dot_nonneg _),
    show (r ^ k) ^ 2 = (r ^ 2) ^ k by rw [← pow_mul, ← pow_mul, mul_comm]] at hsq
  rw [← mulVec_mulVec]
  calc (C *ᵥ ((A ^ k) *ᵥ x)) ⬝ᵥ (C *ᵥ ((A ^ k) *ᵥ x))
      ≤ Cn * (((A ^ k) *ᵥ x) ⬝ᵥ ((A ^ k) *ᵥ x)) := mulVec_dot_le_frobenius C _
    _ ≤ Cn * (M ^ 2 * (r ^ 2) ^ k * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hsq hCn
    _ = Cn * M ^ 2 * (r ^ 2) ^ k * (x ⬝ᵥ x) := by ring

private lemma summable_norm_pow_mulVec_sq {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    {p : Type*} [Fintype p] (C : Matrix p n ℝ) (x₀ : n → ℝ) :
    Summable (fun k : ℕ ↦ ((C * A ^ k) *ᵥ x₀) ⬝ᵥ ((C * A ^ k) *ᵥ x₀)) := by
  obtain ⟨K, ρ, _, hρ0, hρ1, hb⟩ := exists_geom_pow_bound hA C
  refine Summable.of_nonneg_of_le (fun _ ↦ self_dot_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (K * (x₀ ⬝ᵥ x₀)))
  linarith [hb k x₀]

/-- Under `A.IsSchurStable`, `∑' k, ‖C A^k x₀‖²` is uniformly bounded by `Ctail * (x₀ ⬝ᵥ x₀)`. -/
theorem IsSchurStable.exists_tsum_pow_mulVec_dot_le {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    {p : Type*} [Fintype p] (C : Matrix p n ℝ) :
    ∃ Ctail : ℝ, 0 ≤ Ctail ∧ ∀ x₀ : n → ℝ,
      (∑' k : ℕ, ((C * A ^ k) *ᵥ x₀) ⬝ᵥ ((C * A ^ k) *ᵥ x₀)) ≤ Ctail * (x₀ ⬝ᵥ x₀) := by
  obtain ⟨K, ρ, hK, hρ0, hρ1, hb⟩ := exists_geom_pow_bound hA C
  have hgeom : Summable (fun k : ℕ ↦ K * ρ ^ k) := (summable_geometric_of_lt_one hρ0 hρ1).mul_left K
  refine ⟨∑' k : ℕ, K * ρ ^ k, tsum_nonneg fun _ ↦ by positivity, fun x₀ ↦ ?_⟩
  rw [← tsum_mul_right]
  exact (summable_norm_pow_mulVec_sq hA C x₀).tsum_le_tsum (fun k ↦ hb k x₀) (hgeom.mul_right _)

/-- Finite-horizon plus autonomous exponential-tail upper bound on `dtL2EnergySq`. -/
theorem dtL2EnergySq_le_ofReal_add_tail {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (B : Matrix n m ℝ) {p : Type*} [Fintype p] (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    {u : ℕ → m → ℝ} {T : ℕ} (hu : ∀ k ≥ T, u k = 0) :
    let y := Dynamics.dtForcedOutput A B C D 0 u
    let xT := controlTrajectory A B 0 u T
    Dynamics.dtL2EnergySq y ≤ ENNReal.ofReal (Dynamics.dtTruncatedL2EnergySq y T +
        ∑' k : ℕ, ((C * A ^ k) *ᵥ xT) ⬝ᵥ ((C * A ^ k) *ᵥ xT)) := by
  let y := Dynamics.dtForcedOutput A B C D 0 u; let xT := controlTrajectory A B 0 u T
  have hshift_eq : ∀ k : ℕ, y (T + k) = (C * A ^ k) *ᵥ xT := fun k ↦ by
    have hxTk : controlTrajectory A B 0 u (T + k) = (A ^ k) *ᵥ xT := by
      rw [controlTrajectory_add_time, ← controlTrajectory_zero_control A B xT k]
      exact controlTrajectory_congr fun j _ ↦ hu (T + j) (Nat.le_add_right T j)
    simp only [y, Dynamics.dtForcedOutput_apply, hxTk, hu (T + k) (Nat.le_add_right T k),
      mulVec_zero, add_zero, mulVec_mulVec]
  rw [Dynamics.dtL2EnergySq_le_ofReal_iff _ (add_nonneg (Dynamics.dtTruncatedL2EnergySq_nonneg y T)
    (tsum_nonneg fun _ ↦ self_dot_nonneg _))]
  intro N
  rcases le_or_gt N T with hNT | hTN
  · exact (Dynamics.dtTruncatedL2EnergySq_mono y hNT).trans
      (le_add_of_nonneg_right (tsum_nonneg fun _ ↦ self_dot_nonneg _))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hTN
    rw [Nat.add_assoc, Dynamics.dtTruncatedL2EnergySq_def, Finset.sum_range_add]
    refine add_le_add le_rfl ?_
    have hsum_k : (∑ j ∈ Finset.range (k + 1), y (T + j) ⬝ᵥ y (T + j)) =
        ∑ j ∈ Finset.range (k + 1), ((C * A ^ j) *ᵥ xT) ⬝ᵥ ((C * A ^ j) *ᵥ xT) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hshift_eq j]
    rw [hsum_k]
    exact (summable_norm_pow_mulVec_sq hA C xT).sum_le_tsum (Finset.range (k + 1)) fun _ _ ↦
      self_dot_nonneg _

/-- Any eventually-zero input under Schur-stable `A` produces finite `dtL2EnergySq`. -/
theorem dtL2EnergySq_lt_top_of_eventually_zero {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (B : Matrix n m ℝ) {p : Type*} [Fintype p] (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    {u : ℕ → m → ℝ} {T : ℕ} (hu : ∀ k ≥ T, u k = 0) :
    Dynamics.dtL2EnergySq (Dynamics.dtForcedOutput A B C D 0 u) < ⊤ :=
  (dtL2EnergySq_le_ofReal_add_tail hA B C D hu).trans_lt ENNReal.ofReal_lt_top

private lemma sum_dotProduct_re_pow_mul_div_tendsto_complex {q : Type*} [Fintype q]
    {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (hzneg1 : z ≠ -1) (η : q → ℂ) :
    Tendsto (fun T : ℕ ↦ sinSumSq z η T / (T : ℝ)) atTop
      (𝓝 ((∑ i : q, Complex.normSq (η i)) / 2)) := by
  have hz2 : z ^ 2 ≠ 1 := fun h ↦ (sq_eq_one_iff.mp h).elim hz1 hzneg1
  have hterm : ∀ (i : q) (k : ℕ), ((z ^ k * η i).re) ^ 2 =
      Complex.normSq (η i) / 2 + ((η i ^ 2 * (z ^ 2) ^ k).re) / 2 := fun i k ↦ by
    have hre (w : ℂ) : (w.re : ℂ) = (w + starRingEnd ℂ w) / 2 := by
      rw [Complex.add_conj]; push_cast; ring
    have hzk : z ^ k * starRingEnd ℂ (z ^ k) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz, one_pow, one_pow,
        Complex.ofReal_one]
    have hpow : (z ^ k) ^ 2 = (z ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hnorm : z ^ k * η i * starRingEnd ℂ (z ^ k * η i) = (Complex.normSq (η i) : ℂ) := by
      rw [map_mul, show z ^ k * η i * (starRingEnd ℂ (z ^ k) * starRingEnd ℂ (η i)) =
        (z ^ k * starRingEnd ℂ (z ^ k)) * (η i * starRingEnd ℂ (η i)) by ring, hzk, one_mul,
        Complex.mul_conj]
    refine Complex.ofReal_injective ?_; push_cast
    rw [hre (z ^ k * η i), hre (η i ^ 2 * (z ^ 2) ^ k)]
    calc ((z ^ k * η i + starRingEnd ℂ (z ^ k * η i)) / 2) ^ 2
        = ((z ^ k) ^ 2 * η i ^ 2 + 2 * (z ^ k * η i * starRingEnd ℂ (z ^ k * η i)) +
            (starRingEnd ℂ (z ^ k)) ^ 2 * (starRingEnd ℂ (η i)) ^ 2) / 4 := by rw [map_mul]; ring
      _ = (Complex.normSq (η i) : ℂ) / 2 +
            ((η i ^ 2 * (z ^ 2) ^ k + starRingEnd ℂ (η i ^ 2 * (z ^ 2) ^ k)) / 2) / 2 := by
          rw [hpow, hnorm, ← map_pow, hpow, ← map_pow (starRingEnd ℂ) (η i) 2, map_mul]; ring
  have hsingle : ∀ i : q, Tendsto
      (fun T : ℕ ↦ (∑ k ∈ Finset.range T, ((z ^ k * η i).re) ^ 2) / (T : ℝ))
      atTop (𝓝 (Complex.normSq (η i) / 2)) := fun i ↦ by
    have hrem : Tendsto (fun T : ℕ ↦ ((η i ^ 2 * ((z ^ 2) ^ T - 1) / (z ^ 2 - 1)).re / 2) / (T : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun T : ℕ ↦ ((‖η i ^ 2‖ * 2 / ‖z ^ 2 - 1‖) / 2) / (T : ℝ))
        (fun T ↦ ?_) (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg T)
      have h2 : ‖η i ^ 2 * ((z ^ 2) ^ T - 1) / (z ^ 2 - 1)‖ ≤ ‖η i ^ 2‖ * 2 / ‖z ^ 2 - 1‖ := by
        rw [norm_div, norm_mul]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          (norm_nonneg _)
        calc ‖(z ^ 2) ^ T - 1‖ ≤ ‖(z ^ 2) ^ T‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_pow, norm_pow, hz, one_pow, one_pow, norm_one]; norm_num
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans h2) zero_le_two
    have hadd := (tendsto_const_nhds (x := Complex.normSq (η i) / 2)).add hrem
    rw [add_zero] at hadd; refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hgeom : ∑ k ∈ Finset.range T, η i ^ 2 * (z ^ 2) ^ k =
        η i ^ 2 * ((z ^ 2) ^ T - 1) / (z ^ 2 - 1) := by
      rw [← Finset.mul_sum, geom_sum_eq hz2 T, mul_div_assoc]
    have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    calc Complex.normSq (η i) / 2 +
          ((η i ^ 2 * ((z ^ 2) ^ T - 1) / (z ^ 2 - 1)).re / 2) / (T : ℝ)
        = ((T : ℝ) * (Complex.normSq (η i) / 2) +
            (∑ k ∈ Finset.range T, (η i ^ 2 * (z ^ 2) ^ k).re) / 2) / (T : ℝ) := by
          rw [← Complex.re_sum, hgeom]; field_simp
      _ = (∑ k ∈ Finset.range T, ((z ^ k * η i).re) ^ 2) / (T : ℝ) := by
          congr 1; rw [Finset.sum_congr rfl fun k _ ↦ hterm i k, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_div]
  rw [show (fun T : ℕ ↦ sinSumSq z η T / (T : ℝ)) =
      fun T : ℕ ↦ ∑ i : q, (∑ k ∈ Finset.range T, ((z ^ k * η i).re) ^ 2) / (T : ℝ) from
      funext fun T ↦ by
        simp_rw [sinSumSq, dotProduct, ← sq, ← Finset.sum_div]; rw [Finset.sum_comm],
    Finset.sum_div]
  exact tendsto_finsetSum Finset.univ fun i _ ↦ hsingle i

private lemma sinSumSq_cutoff_bounds {q : Type*} [Fintype q]
    {z : ℂ} {η : q → ℂ} {yT : ℕ → q → ℝ} {C : Matrix q n ℝ} {A : Matrix n n ℝ} {x0 : n → ℝ}
    {T : ℕ} {δ R : ℝ} (hδ : 0 < δ)
    (hy : ∀ k < T, ∀ i : q, yT k i = (z ^ k * η i).re - ((C * A ^ k) *ᵥ x0) i)
    (hR : ∑ k ∈ Finset.range T, ((C * A ^ k) *ᵥ x0) ⬝ᵥ ((C * A ^ k) *ᵥ x0) ≤ R) :
    (1 - δ) * sinSumSq z η T - δ⁻¹ * R ≤ Dynamics.dtTruncatedL2EnergySq yT T ∧
      Dynamics.dtTruncatedL2EnergySq yT T ≤ (1 + δ) * sinSumSq z η T + (1 + δ⁻¹) * R := by
  have hmul : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
  have hlo (s r : ℝ) : (1 - δ) * s ^ 2 - δ⁻¹ * r ^ 2 ≤ (s - r) ^ 2 := by
    have h : 0 ≤ δ * ((s - r) ^ 2 - ((1 - δ) * s ^ 2 - δ⁻¹ * r ^ 2)) := by
      rw [show δ * ((s - r) ^ 2 - ((1 - δ) * s ^ 2 - δ⁻¹ * r ^ 2)) = (δ * s - r) ^ 2 + δ * r ^ 2
        by linear_combination r ^ 2 * hmul]; positivity
    linarith [nonneg_of_mul_nonneg_right h hδ]
  have hup (s r : ℝ) : (s - r) ^ 2 ≤ (1 + δ) * s ^ 2 + (1 + δ⁻¹) * r ^ 2 := by
    have h : 0 ≤ δ * ((1 + δ) * s ^ 2 + (1 + δ⁻¹) * r ^ 2 - (s - r) ^ 2) := by
      rw [show δ * ((1 + δ) * s ^ 2 + (1 + δ⁻¹) * r ^ 2 - (s - r) ^ 2) = (δ * s + r) ^ 2
        by linear_combination r ^ 2 * hmul]; positivity
    linarith [nonneg_of_mul_nonneg_right h hδ]
  have hl : ∑ k ∈ Finset.range T,
      ((1 - δ) * ((fun i : q ↦ (z ^ k * η i).re) ⬝ᵥ (fun i : q ↦ (z ^ k * η i).re)) -
        δ⁻¹ * (((C * A ^ k) *ᵥ x0) ⬝ᵥ ((C * A ^ k) *ᵥ x0))) ≤
      ∑ k ∈ Finset.range T, yT k ⬝ᵥ yT k := Finset.sum_le_sum fun k hk ↦ by
    simp only [dotProduct, ← sq]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by rw [hy k (Finset.mem_range.mp hk) i]; exact hlo _ _
  have hu : ∑ k ∈ Finset.range T, yT k ⬝ᵥ yT k ≤ ∑ k ∈ Finset.range T,
      ((1 + δ) * ((fun i : q ↦ (z ^ k * η i).re) ⬝ᵥ (fun i : q ↦ (z ^ k * η i).re)) +
        (1 + δ⁻¹) * (((C * A ^ k) *ᵥ x0) ⬝ᵥ ((C * A ^ k) *ᵥ x0))) := Finset.sum_le_sum fun k hk ↦ by
    simp only [dotProduct, ← sq]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by rw [hy k (Finset.mem_range.mp hk) i]; exact hup _ _
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hu
  exact ⟨(sub_le_sub_left (mul_le_mul_of_nonneg_left hR (inv_pos.mpr hδ).le) _).trans hl,
    hu.trans (add_le_add (le_of_eq (by simp [sinSumSq]))
      (mul_le_mul_of_nonneg_left hR (by positivity)))⟩

private lemma dtForcedOutput_sinusoid_cutoff_eq {q : Type*}
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ) (D : Matrix q m ℝ)
    {z : ℂ} (ξ : n → ℂ) (v0 : m → ℂ) (x0 : n → ℝ)
    (hξ : ξ = (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *ᵥ
      (B.map Complex.ofRealHom *ᵥ v0))
    (hdiff : ∀ k : ℕ,
      (fun i ↦ (z ^ k * ξ i).re) - controlTrajectory A B 0 (fun t j ↦ (z ^ t * v0 j).re) k =
        (A ^ k) *ᵥ x0)
    {T : ℕ} {uT : ℕ → m → ℝ}
    (huT : ∀ k < T, uT k = fun j ↦ (z ^ k * v0 j).re) {k : ℕ} (hk : k < T) (i : q) :
    Dynamics.dtForcedOutput A B C D 0 uT k i =
      (z ^ k * (dtTransfer A B C D z *ᵥ v0) i).re - ((C * A ^ k) *ᵥ x0) i := by
  let uInf : ℕ → m → ℝ := fun t j ↦ (z ^ t * v0 j).re
  let xInf : ℕ → n → ℝ := fun t a ↦ (z ^ t * ξ a).re
  rw [Dynamics.dtForcedOutput_congr_control fun t ht ↦ huT t (lt_of_le_of_lt ht hk),
    Dynamics.dtForcedOutput_apply]
  have hx_sub : controlTrajectory A B 0 uInf k = xInf k - (A ^ k) *ᵥ x0 := by
    ext a; have ha := congrFun (hdiff k) a; simp only [Pi.sub_apply] at ha ⊢; linarith
  rw [hx_sub, mulVec_sub, Pi.add_apply, Pi.sub_apply, mulVec_mulVec, dtTransfer_mulVec_eq, ← hξ]
  have hsum : (C *ᵥ xInf k) i + (D *ᵥ uInf k) i =
      (z ^ k * (C.map Complex.ofRealHom *ᵥ ξ + D.map Complex.ofRealHom *ᵥ v0) i).re := by
    simpa [xInf, uInf] using congrFun (dtForcedOutput_sinusoid_re C D z ξ v0 k) i
  linarith

private lemma cesaro_bound_of_dtUnitPrimalOutputGain_le [Fintype p₁] [Fintype p₂]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n m ℝ)
    (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ) (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hle : Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ ≤ ENNReal.ofReal γ)
    {z : ℂ} (hz : ‖z‖ = 1) (v0 : m → ℂ) {L₁ L₂ : ℝ}
    (hL₁ : Tendsto (fun T : ℕ ↦ sinSumSq z (dtTransfer A B C₁ D₁ z *ᵥ v0) T / (T : ℝ))
      atTop (𝓝 L₁))
    (hL₂ : Tendsto (fun T : ℕ ↦ sinSumSq z (dtTransfer A B C₂ D₂ z *ᵥ v0) T / (T : ℝ))
      atTop (𝓝 L₂)) : L₁ ≤ γ * L₂ := by
  have hunit := dtTransfer_isUnit_sub_of_isSchurStable hA hz
  let ξ : n → ℂ :=
    (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *ᵥ (B.map Complex.ofRealHom *ᵥ v0)
  have hξ_eq : A.map Complex.ofRealHom *ᵥ ξ + B.map Complex.ofRealHom *ᵥ v0 = z • ξ := by
    have hm : (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) *ᵥ ξ =
        B.map Complex.ofRealHom *ᵥ v0 := by
      dsimp [ξ]; rw [mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add] at hm
    ext i; have hi := congrFun hm i; rw [Pi.add_apply, add_comm] at hi; exact hi.symm
  let uInf : ℕ → m → ℝ := fun k j ↦ (z ^ k * v0 j).re
  let xInf : ℕ → n → ℝ := fun k i ↦ (z ^ k * ξ i).re
  have hxInf_step : ∀ k : ℕ, A *ᵥ xInf k + B *ᵥ uInf k = xInf (k + 1) := fun k ↦ by
    ext i
    have hrow := congrArg (fun c : ℂ ↦ (z ^ k * c).re) (congrFun hξ_eq i)
    have hrhs : (z ^ k * (z • ξ) i).re = xInf (k + 1) i := by
      simp only [Pi.smul_apply, smul_eq_mul, xInf, pow_succ']; ring_nf
    exact (congrFun (dtForcedOutput_sinusoid_re A B z ξ v0 k) i).trans (hrow.trans hrhs)
  let x0 : n → ℝ := xInf 0
  have hdiff : ∀ k : ℕ, xInf k - controlTrajectory A B 0 uInf k = (A ^ k) *ᵥ x0 := fun k ↦ by
    induction k with
    | zero => simp [x0]
    | succ k ih =>
      rw [← hxInf_step k, controlTrajectory_succ,
        show (A *ᵥ xInf k + B *ᵥ uInf k) - (A *ᵥ controlTrajectory A B 0 uInf k + B *ᵥ uInf k) =
          A *ᵥ (xInf k - controlTrajectory A B 0 uInf k) by rw [mulVec_sub]; abel,
        ih, mulVec_mulVec, ← pow_succ']
  obtain ⟨K_st, ρ_st, hKst, hρ0, hρ1, hA_bound⟩ := exists_geom_pow_bound hA (1 : Matrix n n ℝ)
  let Sξ := ∑ i : n, ‖ξ i‖ ^ 2; let Kx : ℝ := 2 * Sξ + 2 * (K_st * (x0 ⬝ᵥ x0))
  have hKx0 : 0 ≤ Kx := by
    have : 0 ≤ Sξ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; have := self_dot_nonneg x0; positivity
  have hKx : ∀ T : ℕ, controlTrajectory A B 0 uInf T ⬝ᵥ controlTrajectory A B 0 uInf T ≤ Kx :=
    fun T ↦ by
      rw [show controlTrajectory A B 0 uInf T = xInf T - (A ^ T) *ᵥ x0 by
        ext i; have hi := congrFun (hdiff T) i; simp only [Pi.sub_apply] at hi ⊢; linarith]
      have htri : (xInf T - (A ^ T) *ᵥ x0) ⬝ᵥ (xInf T - (A ^ T) *ᵥ x0) ≤
          2 * (xInf T ⬝ᵥ xInf T) + 2 * (((A ^ T) *ᵥ x0) ⬝ᵥ ((A ^ T) *ᵥ x0)) := by
        simp only [dotProduct, Pi.sub_apply]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (xInf T i + ((A ^ T) *ᵥ x0) i)]
      have hxInf_norm : xInf T ⬝ᵥ xInf T ≤ Sξ := by
        simp only [dotProduct, ← sq, xInf, Sξ]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have hre_le : |(z ^ T * ξ i).re| ≤ ‖ξ i‖ :=
          (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_pow, hz, one_pow, one_mul])
        rw [← sq_abs ((z ^ T * ξ i).re)]; exact pow_le_pow_left₀ (abs_nonneg _) hre_le 2
      have hA_sq : ((A ^ T) *ᵥ x0) ⬝ᵥ ((A ^ T) *ᵥ x0) ≤ K_st * (x0 ⬝ᵥ x0) := by
        have h1 : ((A ^ T) *ᵥ x0) ⬝ᵥ ((A ^ T) *ᵥ x0) ≤ K_st * ρ_st ^ T * (x0 ⬝ᵥ x0) := by
          simpa using hA_bound T x0
        have h2 : K_st * ρ_st ^ T * (x0 ⬝ᵥ x0) ≤ K_st * 1 * (x0 ⬝ᵥ x0) := by
          have := pow_le_one₀ hρ0 hρ1.le (n := T); have := self_dot_nonneg x0; gcongr
        linarith
      linarith
  obtain ⟨Ct, hCt0, hCt⟩ := hA.exists_tsum_pow_mulVec_dot_le C₂
  let Ctail := Ct * Kx
  let R₁ : ℝ := ∑' k : ℕ, ((C₁ * A ^ k) *ᵥ x0) ⬝ᵥ ((C₁ * A ^ k) *ᵥ x0)
  let R₂ : ℝ := ∑' k : ℕ, ((C₂ * A ^ k) *ᵥ x0) ⬝ᵥ ((C₂ * A ^ k) *ᵥ x0)
  let S₁ := sinSumSq z (dtTransfer A B C₁ D₁ z *ᵥ v0)
  let S₂ := sinSumSq z (dtTransfer A B C₂ D₂ z *ᵥ v0)
  have htrunc_step : ∀ (δ : ℝ) (_ : 0 < δ) (T : ℕ),
      (1 - δ) * S₁ T - δ⁻¹ * R₁ ≤ γ * ((1 + δ) * S₂ T + (1 + δ⁻¹) * R₂ + Ctail) := fun δ hδ T ↦ by
    let uT : ℕ → m → ℝ := fun k ↦ if k < T then uInf k else 0
    have huT_zero : ∀ k ≥ T, uT k = 0 := fun k hk ↦ by simp [uT, hk]
    have hgain := Dynamics.dtL2EnergySq_le_mul_of_dtUnitPrimalOutputGain_le hle
      (Dynamics.dtVanishingStateSubmodule_of_eventually_zero hA B huT_zero)
      (dtL2EnergySq_lt_top_of_eventually_zero hA B C₂ D₂ huT_zero)
    let y₁T := Dynamics.dtForcedOutput A B C₁ D₁ 0 uT
    let y₂T := Dynamics.dtForcedOutput A B C₂ D₂ 0 uT
    have hxT_eq : controlTrajectory A B 0 uT T = controlTrajectory A B 0 uInf T :=
      controlTrajectory_congr fun k hk ↦ by simp [uT, hk]
    have htail_le : (∑' k : ℕ, ((C₂ * A ^ k) *ᵥ controlTrajectory A B 0 uT T) ⬝ᵥ
        ((C₂ * A ^ k) *ᵥ controlTrajectory A B 0 uT T)) ≤ Ctail :=
      (hCt _).trans (mul_le_mul_of_nonneg_left (hxT_eq ▸ hKx T) hCt0)
    have henn : ENNReal.ofReal (Dynamics.dtTruncatedL2EnergySq y₁T T) ≤
        ENNReal.ofReal (γ * (Dynamics.dtTruncatedL2EnergySq y₂T T + Ctail)) := by
      rw [ENNReal.ofReal_mul hγ]
      exact (Dynamics.ofReal_dtTruncatedL2EnergySq_le_dtL2EnergySq y₁T T).trans <|
        hgain.trans <| mul_le_mul_right ((dtL2EnergySq_le_ofReal_add_tail hA B C₂ D₂ huT_zero).trans
          (ENNReal.ofReal_le_ofReal (add_le_add_right htail_le _))) _
    have hreal : Dynamics.dtTruncatedL2EnergySq y₁T T ≤
        γ * (Dynamics.dtTruncatedL2EnergySq y₂T T + Ctail) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hγ (add_nonneg
        (Dynamics.dtTruncatedL2EnergySq_nonneg y₂T T) (mul_nonneg hCt0 hKx0)))).mp henn
    have huT_lt : ∀ k < T, uT k = uInf k := fun k hk ↦ by simp [uT, hk]
    have hlow₁ := (sinSumSq_cutoff_bounds hδ
      (fun k hk i ↦ dtForcedOutput_sinusoid_cutoff_eq A B C₁ D₁ ξ v0 x0 rfl hdiff huT_lt hk i)
      ((summable_norm_pow_mulVec_sq hA C₁ x0).sum_le_tsum (Finset.range T)
        fun _ _ ↦ self_dot_nonneg _)).1
    have hup₂ := (sinSumSq_cutoff_bounds hδ
      (fun k hk j ↦ dtForcedOutput_sinusoid_cutoff_eq A B C₂ D₂ ξ v0 x0 rfl hdiff huT_lt hk j)
      ((summable_norm_pow_mulVec_sq hA C₂ x0).sum_le_tsum (Finset.range T)
        fun _ _ ↦ self_dot_nonneg _)).2
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add_right hup₂ Ctail) hγ]
  have hδ_bound : ∀ δ : ℝ, 0 < δ → (1 - δ) * L₁ ≤ γ * ((1 + δ) * L₂) := fun δ hδ ↦ by
    have hlhs : Tendsto (fun T : ℕ ↦ (1 - δ) * (S₁ T / (T : ℝ)) - (δ⁻¹ * R₁) / (T : ℝ))
        atTop (𝓝 ((1 - δ) * L₁)) := by
      simpa using (hL₁.const_mul (1 - δ)).sub
        ((tendsto_const_nhds (x := δ⁻¹ * R₁)).div_atTop tendsto_natCast_atTop_atTop)
    have hrhs : Tendsto (fun T : ℕ ↦
        γ * ((1 + δ) * (S₂ T / (T : ℝ)) + ((1 + δ⁻¹) * R₂ + Ctail) / (T : ℝ)))
        atTop (𝓝 (γ * ((1 + δ) * L₂))) := by
      simpa using ((hL₂.const_mul (1 + δ)).add
        ((tendsto_const_nhds (x := (1 + δ⁻¹) * R₂ + Ctail)).div_atTop
          tendsto_natCast_atTop_atTop)).const_mul γ
    refine le_of_tendsto_of_tendsto' hlhs hrhs fun T ↦ ?_
    rcases eq_or_ne T 0 with rfl | hTne
    · simp [S₁, S₂, sinSumSq]
    · have hstep := div_le_div_of_nonneg_right (htrunc_step δ hδ T) (Nat.cast_nonneg T)
      rw [show ((1 - δ) * S₁ T - δ⁻¹ * R₁) / (T : ℝ) =
          (1 - δ) * (S₁ T / (T : ℝ)) - (δ⁻¹ * R₁) / (T : ℝ) by ring,
        show (γ * ((1 + δ) * S₂ T + (1 + δ⁻¹) * R₂ + Ctail)) / (T : ℝ) =
          γ * ((1 + δ) * (S₂ T / (T : ℝ)) + ((1 + δ⁻¹) * R₂ + Ctail) / (T : ℝ)) by ring] at hstep
      exact hstep
  have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ by
      simp; ring
  exact le_of_tendsto_of_tendsto'
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const L₁)
    (by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul_const L₂).const_mul γ)
    fun _ ↦ hδ_bound _ (by positivity)

private lemma dtTransfer_real_pm_one {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (B : Matrix n m ℝ) {q : Type*} (C : Matrix q n ℝ) (D : Matrix q m ℝ)
    {z₀ : ℝ} (hz₀ : ‖(z₀ : ℂ)‖ = 1) (w : m → ℝ) :
    dtTransfer A B C D (z₀ : ℂ) *ᵥ (Complex.ofReal ∘ w) =
      Complex.ofReal ∘ (C *ᵥ ((z₀ • (1 : Matrix n n ℝ) - A)⁻¹ *ᵥ (B *ᵥ w)) + D *ᵥ w) := by
  have hunit := dtTransfer_isUnit_sub_of_isSchurStable hA hz₀
  have hA_map : (z₀ • (1 : Matrix n n ℝ) - A).map Complex.ofRealHom =
      (z₀ : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  have hA_unit : IsUnit (z₀ • (1 : Matrix n n ℝ) - A).det := by
    have hdet : ((z₀ • (1 : Matrix n n ℝ) - A).det : ℂ) =
        ((z₀ • (1 : Matrix n n ℝ) - A).map Complex.ofRealHom).det :=
      RingHom.map_det Complex.ofRealHom _
    rw [hA_map] at hdet; rw [← hdet] at hunit
    exact isUnit_iff_ne_zero.mpr fun h0 ↦
      not_isUnit_zero (by rwa [h0, Complex.ofReal_zero] at hunit)
  let ξr : n → ℝ := (z₀ • (1 : Matrix n n ℝ) - A)⁻¹ *ᵥ (B *ᵥ w)
  have hmul : (z₀ • (1 : Matrix n n ℝ) - A) *ᵥ ξr = B *ᵥ w := by
    dsimp [ξr]; rw [mulVec_mulVec, mul_nonsing_inv _ hA_unit, one_mulVec]
  have hmul_ℂ : ((z₀ : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) *ᵥ
      (Complex.ofReal ∘ ξr) = B.map Complex.ofRealHom *ᵥ (Complex.ofReal ∘ w) := by
    ext i; rw [← hA_map]
    simpa [Matrix.mulVec, dotProduct] using congrArg (fun r : ℝ ↦ (r : ℂ)) (congrFun hmul i)
  have hres_ℂ : ((z₀ : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *ᵥ
      (B.map Complex.ofRealHom *ᵥ (Complex.ofReal ∘ w)) = Complex.ofReal ∘ ξr := by
    rw [← hmul_ℂ, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec]
  rw [dtTransfer_mulVec_eq, hres_ℂ]
  change C.map Complex.ofRealHom *ᵥ (Complex.ofReal ∘ ξr) +
    D.map Complex.ofRealHom *ᵥ (Complex.ofReal ∘ w) = Complex.ofReal ∘ (C *ᵥ ξr + D *ᵥ w)
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma tendsto_sinSumSq_div_pm_one {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (B : Matrix n m ℝ) {q : Type*} [Fintype q] (C : Matrix q n ℝ) (D : Matrix q m ℝ)
    {z₀ : ℝ} (hz₀ : z₀ ^ 2 = 1) (hz_norm : ‖(z₀ : ℂ)‖ = 1) (w : m → ℝ) :
    let ηr := C *ᵥ ((z₀ • (1 : Matrix n n ℝ) - A)⁻¹ *ᵥ (B *ᵥ w)) + D *ᵥ w
    Tendsto (fun T : ℕ ↦ sinSumSq (z₀ : ℂ) (dtTransfer A B C D (z₀ : ℂ) *ᵥ
      (Complex.ofReal ∘ w)) T / (T : ℝ)) atTop (𝓝 (∑ i : q, (ηr i) ^ 2)) := by
  intro ηr; refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hterm : ∀ k : ℕ,
      (fun i : q ↦ ((z₀ : ℂ) ^ k *
        (dtTransfer A B C D (z₀ : ℂ) *ᵥ (Complex.ofReal ∘ w)) i).re) ⬝ᵥ
        (fun i : q ↦ ((z₀ : ℂ) ^ k *
          (dtTransfer A B C D (z₀ : ℂ) *ᵥ (Complex.ofReal ∘ w)) i).re) =
        ∑ i : q, (ηr i) ^ 2 := fun k ↦ by
    simp only [dotProduct, ← sq, dtTransfer_real_pm_one hA B C D hz_norm w, Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hre : (((z₀ : ℂ) ^ k * (ηr i : ℂ)).re) = z₀ ^ k * ηr i := by norm_cast
    rw [hre, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, hz₀, one_pow, one_mul]
  simp_rw [sinSumSq, hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  symm; field_simp

private lemma sum_normSq_dtTransfer_pm_one {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (B : Matrix n m ℝ) {q : Type*} [Fintype q] (C : Matrix q n ℝ) (D : Matrix q m ℝ)
    {z₀ : ℝ} (hz_norm : ‖(z₀ : ℂ)‖ = 1) (v : m → ℂ) :
    let ηr (w : m → ℝ) := C *ᵥ ((z₀ • (1 : Matrix n n ℝ) - A)⁻¹ *ᵥ (B *ᵥ w)) + D *ᵥ w
    ∑ i : q, Complex.normSq ((dtTransfer A B C D (z₀ : ℂ) *ᵥ v) i) =
      ∑ i : q, (ηr (fun j ↦ (v j).re) i) ^ 2 + ∑ i : q, (ηr (fun j ↦ (v j).im) i) ^ 2 := by
  intro ηr
  have hv : v = (Complex.ofReal ∘ fun j ↦ (v j).re) +
      Complex.I • (Complex.ofReal ∘ fun j ↦ (v j).im) := by
    ext j; simp [Complex.re_add_im, mul_comm Complex.I]
  conv_lhs => rw [hv]
  rw [mulVec_add, mulVec_smul, dtTransfer_real_pm_one hA B C D hz_norm,
    dtTransfer_real_pm_one hA B C D hz_norm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set a : ℝ := ηr (fun j ↦ (v j).re) i
  set b : ℝ := ηr (fun j ↦ (v j).im) i
  change Complex.normSq ((a : ℂ) + Complex.I * (b : ℂ)) = a ^ 2 + b ^ 2
  rw [mul_comm Complex.I, Complex.normSq_add_mul_I]

private lemma dtOogFdi_at_pm_one [Fintype p₁] [Fintype p₂]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n m ℝ)
    (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ)
    (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hle : Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ ≤ ENNReal.ofReal γ)
    {z₀ : ℝ} (hz₀ : z₀ ^ 2 = 1) (v : m → ℂ) :
    ∑ i : p₁, Complex.normSq ((dtTransfer A B C₁ D₁ (z₀ : ℂ) *ᵥ v) i) ≤
      γ * ∑ j : p₂, Complex.normSq ((dtTransfer A B C₂ D₂ (z₀ : ℂ) *ᵥ v) j) := by
  have hnorm_z : ‖(z₀ : ℂ)‖ = 1 := by rcases sq_eq_one_iff.mp hz₀ with rfl | rfl <;> simp
  have hreal_bound (w : m → ℝ) := cesaro_bound_of_dtUnitPrimalOutputGain_le hA B C₁ D₁ C₂ D₂ hγ
    hle hnorm_z (Complex.ofReal ∘ w)
    (tendsto_sinSumSq_div_pm_one hA B C₁ D₁ hz₀ hnorm_z w)
    (tendsto_sinSumSq_div_pm_one hA B C₂ D₂ hz₀ hnorm_z w)
  rw [sum_normSq_dtTransfer_pm_one hA B C₁ D₁ hnorm_z v,
    sum_normSq_dtTransfer_pm_one hA B C₂ D₂ hnorm_z v]
  linarith [hreal_bound fun j ↦ (v j).re, hreal_bound fun j ↦ (v j).im]

/-- **Sinusoidal steady-state FDI necessity**: if `A` is Schur stable and
`Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ ≤ ENNReal.ofReal γ` (`0 ≤ γ`), then
`Matrix.DtOogFdi A B C₁ D₁ C₂ D₂ γ` holds for every `|z| = 1`. -/
theorem dtOogFdi_of_dtUnitPrimalOutputGain_le [Fintype p₁] [Fintype p₂]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n m ℝ)
    (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ)
    (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hle : Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ ≤ ENNReal.ofReal γ) :
    DtOogFdi A B C₁ D₁ C₂ D₂ γ := by
  intro z hz v
  by_cases hz1 : z = 1
  · subst hz1; simpa using dtOogFdi_at_pm_one hA B C₁ D₁ C₂ D₂ hγ hle (z₀ := 1) (by norm_num) v
  · by_cases hzneg1 : z = -1
    · subst hzneg1
      simpa using dtOogFdi_at_pm_one hA B C₁ D₁ C₂ D₂ hγ hle (z₀ := -1) (by norm_num) v
    · linarith [cesaro_bound_of_dtUnitPrimalOutputGain_le hA B C₁ D₁ C₂ D₂ hγ hle hz v
        (sum_dotProduct_re_pow_mul_div_tendsto_complex hz hz1 hzneg1 (dtTransfer A B C₁ D₁ z *ᵥ v))
        (sum_dotProduct_re_pow_mul_div_tendsto_complex hz hz1 hzneg1 (dtTransfer A B C₂ D₂ z *ᵥ v))]

end TailBoundsAndSinusoidalNecessity

end Matrix
