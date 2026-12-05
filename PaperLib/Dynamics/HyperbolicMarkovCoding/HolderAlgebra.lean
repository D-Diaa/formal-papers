module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Ring.Lemmas

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
import Mathlib.Analysis.Normed.Group.Rat
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Symbolic Hölder Banach Algebra and Banach-Algebra Exponential Evaluation

This module packages the space $\mathcal{F}_\rho^+(\Sigma_T^+)$ of one-sided $\rho$-Hölder
real-valued observables on a topological Markov shift `OneSidedMarkovSpace T` as a complete
commutative Banach $\mathbb{R}$-algebra `Dynamics.OneSidedHolder ρ T` (`NormedCommRing`,
`NormedAlgebra ℝ`, `NormedAlgebra ℚ`, `CompleteSpace` under `[Fact (0 < ρ)]`), proves that
pointwise evaluation is a continuous ring homomorphism so `NormedSpace.exp f x = Real.exp (f x)`,
deduces closure of `IsOneSidedHolder ρ` under `Real.exp`, and provides concrete non-constant
witnesses on `OneSidedMarkovSpace (FullRel (Fin 2))`.

## Main declarations
- Carrier & coercions: `Dynamics.OneSidedHolder`, `Dynamics.OneSidedHolder.coe_mk`,
  `Dynamics.OneSidedHolder.ofIsHolder`, `Dynamics.OneSidedHolder.ofIsHolder_def`,
  `Dynamics.OneSidedHolder.coe_ofIsHolder`, `Dynamics.OneSidedHolder.ofIsHolder_apply`,
  `Dynamics.OneSidedHolder.isOneSidedHolder`, `Dynamics.OneSidedHolder.instNontrivial`.
- Banach algebra & completeness: `Dynamics.OneSidedHolder.instNormedCommRing`,
  `Dynamics.OneSidedHolder.norm_def`, `Dynamics.OneSidedHolder.norm_eq`,
  `Dynamics.OneSidedHolder.abs_apply_le_norm`, `Dynamics.OneSidedHolder.norm_smul_eq`,
  `Dynamics.OneSidedHolder.instNormedAlgebraReal`, `Dynamics.OneSidedHolder.instNormedAlgebraRat`,
  `Dynamics.OneSidedHolder.instCompleteSpace`.
- Exponential & Koopman-shift compatibility & witnesses: `Dynamics.OneSidedHolder.evalRingHom`,
  `Dynamics.OneSidedHolder.evalRingHom_def`, `Dynamics.OneSidedHolder.evalRingHom_apply`,
  `Dynamics.OneSidedHolder.continuous_evalRingHom`, `Dynamics.OneSidedHolder.exp_apply`,
  `Dynamics.OneSidedHolder.isOneSidedHolder_exp`,
  `Dynamics.OneSidedHolder.exists_nonconst_oneSidedHolder`,
  `Dynamics.OneSidedHolder.exists_nonconst_oneSidedHolder_half`,
  `Dynamics.IsOneSidedHolder.comp_oneSidedMarkovShift`.
-/

@[expose] public section

open Filter Function Set Topology

namespace Dynamics

/-- The space $\mathcal{F}_\rho^+(\Sigma_T^+)$ of one-sided $\rho$-Hölder real-valued observables on
`OneSidedMarkovSpace T` ($\rho > 0$), equipped with `oneSidedHolderNorm ρ`. -/
structure OneSidedHolder (ρ : ℝ) {ι : Type*} (T : ι → ι → Prop) where
  /-- Underlying function `OneSidedMarkovSpace T → ℝ`. -/
  toFun : OneSidedMarkovSpace T → ℝ
  /-- Proof of one-sided `ρ`-Hölder regularity when `0 < ρ`. -/
  isHolder' : 0 < ρ → IsOneSidedHolder ρ toFun

namespace OneSidedHolder

variable {ι : Type*} {T : ι → ι → Prop} {ρ : ℝ}

/-- `FunLike` coercion from `OneSidedHolder ρ T` to `OneSidedMarkovSpace T → ℝ`. -/
instance instFunLike : FunLike (OneSidedHolder ρ T) (OneSidedMarkovSpace T) ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Definitional coercion of `OneSidedHolder.mk`. -/
@[simp, grind =]
lemma coe_mk (f : OneSidedMarkovSpace T → ℝ) (hf : 0 < ρ → IsOneSidedHolder ρ f) :
    ⇑(mk f hf) = f := rfl

@[ext]
lemma ext {f g : OneSidedHolder ρ T} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Smart constructor packaging an observable satisfying `IsOneSidedHolder ρ f` into
`OneSidedHolder ρ T`. -/
def ofIsHolder {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f) :
    OneSidedHolder ρ T := ⟨f, fun _ ↦ hf⟩

/-- Definitional unfolding of `Dynamics.OneSidedHolder.ofIsHolder`. -/
lemma ofIsHolder_def {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f) :
    ofIsHolder hf = ⟨f, fun _ ↦ hf⟩ := rfl

/-- Coercion of `ofIsHolder hf` is `f`. -/
@[simp, grind =]
lemma coe_ofIsHolder {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f) :
    ⇑(ofIsHolder hf) = f := rfl

/-- Pointwise evaluation of `ofIsHolder hf`. -/
@[simp, grind =]
lemma ofIsHolder_apply {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f)
    (x : OneSidedMarkovSpace T) : ofIsHolder hf x = f x := rfl

/-- Extraction of `IsOneSidedHolder ρ f` when `0 < ρ`. -/
theorem isOneSidedHolder (hρ : 0 < ρ) (f : OneSidedHolder ρ T) : IsOneSidedHolder ρ f :=
  f.isHolder' hρ

/-- `OneSidedHolder ρ T` is nontrivial whenever `OneSidedMarkovSpace T` is nonempty. -/
instance instNontrivial [Nonempty (OneSidedMarkovSpace T)] : Nontrivial (OneSidedHolder ρ T) :=
  ⟨⟨fun _ ↦ 0, fun hρ ↦ isOneSidedHolder_zero hρ⟩,
    ⟨fun _ ↦ 1, fun hρ ↦ isOneSidedHolder_const hρ 1⟩,
    fun h ↦ zero_ne_one (congrArg (fun f : OneSidedHolder ρ T ↦
      f (Classical.arbitrary (OneSidedMarkovSpace T))) h)⟩

/-- Real scalar multiplication on `OneSidedHolder ρ T`. -/
instance instSMulReal : SMul ℝ (OneSidedHolder ρ T) :=
  ⟨fun c f ↦ ⟨c • ⇑f, fun hρ ↦ (f.isOneSidedHolder hρ).smul c⟩⟩

/-- Rational scalar multiplication on `OneSidedHolder ρ T`. -/
instance instSMulRat : SMul ℚ (OneSidedHolder ρ T) := ⟨fun q f ↦ (q : ℝ) • f⟩

@[simp, grind =]
lemma smul_apply (c : ℝ) (f : OneSidedHolder ρ T) (x : OneSidedMarkovSpace T) :
    (c • f) x = c * f x := rfl

@[simp, grind =]
lemma qsmul_apply (q : ℚ) (f : OneSidedHolder ρ T) (x : OneSidedMarkovSpace T) :
    (q • f) x = (q : ℝ) * f x := rfl

@[simp]
lemma coe_smul (c : ℝ) (f : OneSidedHolder ρ T) : ⇑(c • f) = c • ⇑f := rfl

private lemma oneSidedHolderNorm_neg_eq {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) :
    oneSidedHolderNorm ρ ((-1 : ℝ) • f) = oneSidedHolderNorm ρ f := by
  refine le_antisymm ?_ ?_
  · simpa using oneSidedHolderNorm_smul_le (-1) hf
  · have h1 := oneSidedHolderNorm_smul_le (-1) (hf.smul (-1))
    have h2 : (-1 : ℝ) • (-1 : ℝ) • f = f := funext fun x ↦ by dsimp; ring
    rwa [h2, abs_neg, abs_one, one_mul] at h1

section NormedInstances

variable [Fact (0 < ρ)]

/-- Canonical commutative normed ring structure on `OneSidedHolder ρ T` for `0 < ρ`, defined as a
single instance so `CommRing.toSemiring` and `NormedRing.toSemiring` coincide definitionally. -/
noncomputable instance instNormedCommRing : NormedCommRing (OneSidedHolder ρ T) where
  zero := ⟨0, fun hρ ↦ isOneSidedHolder_zero hρ⟩
  one := ⟨fun _ ↦ 1, fun hρ ↦ isOneSidedHolder_const hρ 1⟩
  add f g := ⟨⇑f + ⇑g, fun hρ ↦ (f.isOneSidedHolder hρ).add (g.isOneSidedHolder hρ)⟩
  neg f := ⟨(-1 : ℝ) • ⇑f, fun hρ ↦ (f.isOneSidedHolder hρ).smul (-1)⟩
  sub f g := ⟨⇑f - ⇑g, fun hρ ↦ (f.isOneSidedHolder hρ).sub (g.isOneSidedHolder hρ)⟩
  mul f g := ⟨⇑f * ⇑g, fun hρ ↦ (f.isOneSidedHolder hρ).mul (g.isOneSidedHolder hρ)⟩
  nsmul n f := (n : ℝ) • f
  zsmul z f := (z : ℝ) • f
  natCast n := ⟨fun _ ↦ (n : ℝ), fun hρ ↦ isOneSidedHolder_const hρ n⟩
  intCast z := ⟨fun _ ↦ (z : ℝ), fun hρ ↦ isOneSidedHolder_const hρ z⟩
  npow n f := ⟨(⇑f) ^ n, fun hρ ↦ by
    induction n with
    | zero => exact isOneSidedHolder_const hρ 1
    | succ k ih => rw [pow_succ]; exact ih.mul (f.isOneSidedHolder hρ)⟩
  norm f := oneSidedHolderNorm ρ ⇑f
  dist f g := oneSidedHolderNorm ρ (⇑f - ⇑g)
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul_zero f := ext fun x ↦ by change ((0 : ℕ) : ℝ) * f x = 0; simp
  nsmul_succ n f := ext fun x ↦ by
    change ((n + 1 : ℕ) : ℝ) * f x = (n : ℝ) * f x + f x; push_cast; ring
  zsmul_zero' f := ext fun x ↦ by change ((0 : ℤ) : ℝ) * f x = 0; simp
  zsmul_succ' n f := ext fun x ↦ by
    change (((n + 1 : ℕ) : ℤ) : ℝ) * f x = ((n : ℤ) : ℝ) * f x + f x; push_cast; ring
  zsmul_neg' n f := ext fun x ↦ by
    change ((Int.negSucc n : ℤ) : ℝ) * f x = -1 * ((((n + 1 : ℕ) : ℤ) : ℝ) * f x)
    rw [Int.negSucc_eq]; push_cast; ring
  neg_add_cancel f := ext fun x ↦ by change (-1 : ℝ) * f x + f x = 0; ring
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg f g := ext fun x ↦ by change f x - g x = f x + (-1 : ℝ) * g x; ring
  mul_assoc _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := ext fun _ ↦ one_mul _
  mul_one _ := ext fun _ ↦ mul_one _
  zero_mul _ := ext fun _ ↦ zero_mul _
  mul_zero _ := ext fun _ ↦ mul_zero _
  left_distrib _ _ _ := ext fun _ ↦ mul_add _ _ _
  right_distrib _ _ _ := ext fun _ ↦ add_mul _ _ _
  mul_comm _ _ := ext fun _ ↦ mul_comm _ _
  natCast_zero := ext fun _ ↦ Nat.cast_zero
  natCast_succ n := ext fun _ ↦ Nat.cast_succ n
  intCast_ofNat n := ext fun _ ↦ Int.cast_natCast n
  intCast_negSucc n := ext fun _ ↦ by
    change ((Int.negSucc n : ℤ) : ℝ) = (-1 : ℝ) * ((n + 1 : ℕ) : ℝ)
    rw [Int.negSucc_eq]; push_cast; ring
  npow_zero _ := ext fun _ ↦ pow_zero _
  npow_succ _ _ := ext fun _ ↦ pow_succ _ _
  dist_self f := by rw [sub_self]; exact oneSidedHolderNorm_zero ρ
  dist_comm f g := by
    rw [show ⇑f - ⇑g = (-1 : ℝ) • (⇑g - ⇑f) from funext fun x ↦ by dsimp; ring]
    exact oneSidedHolderNorm_neg_eq
      ((g.isOneSidedHolder Fact.out).sub (f.isOneSidedHolder Fact.out))
  dist_triangle f g k := by
    rw [show ⇑f - ⇑k = (⇑f - ⇑g) + (⇑g - ⇑k) from funext fun x ↦ by dsimp; ring]
    exact oneSidedHolderNorm_add_le
      ((f.isOneSidedHolder Fact.out).sub (g.isOneSidedHolder Fact.out))
      ((g.isOneSidedHolder Fact.out).sub (k.isOneSidedHolder Fact.out))
  eq_of_dist_eq_zero {f g} h0 := by
    ext x
    have hle : |(⇑f - ⇑g) x| ≤ oneSidedHolderNorm ρ (⇑f - ⇑g) :=
      (abs_apply_le_oneSidedSupNorm
        ((f.isOneSidedHolder Fact.out).sub (g.isOneSidedHolder Fact.out)) x).trans
        (le_add_of_nonneg_right (oneSidedHolderSeminorm_nonneg Fact.out _))
    rw [h0] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  dist_eq f g := by
    change oneSidedHolderNorm ρ (⇑f - ⇑g) = oneSidedHolderNorm ρ ((-1 : ℝ) • ⇑f + ⇑g)
    rw [show (-1 : ℝ) • ⇑f + ⇑g = (-1 : ℝ) • (⇑f - ⇑g) from funext fun x ↦ by dsimp; ring]
    exact (oneSidedHolderNorm_neg_eq
      ((f.isOneSidedHolder Fact.out).sub (g.isOneSidedHolder Fact.out))).symm
  norm_mul_le f g := oneSidedHolderNorm_mul_le
    (f.isOneSidedHolder Fact.out) (g.isOneSidedHolder Fact.out)

@[simp] lemma coe_zero : ⇑(0 : OneSidedHolder ρ T) = 0 := rfl

@[simp] lemma coe_one : ⇑(1 : OneSidedHolder ρ T) = fun _ ↦ 1 := rfl

@[simp] lemma coe_add (f g : OneSidedHolder ρ T) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp] lemma coe_neg (f : OneSidedHolder ρ T) : ⇑(-f) = (-1 : ℝ) • ⇑f := rfl

@[simp] lemma coe_sub (f g : OneSidedHolder ρ T) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp] lemma coe_mul (f g : OneSidedHolder ρ T) : ⇑(f * g) = ⇑f * ⇑g := rfl

@[simp, grind =]
lemma zero_apply (x : OneSidedMarkovSpace T) : (0 : OneSidedHolder ρ T) x = 0 := rfl

@[simp, grind =]
lemma one_apply (x : OneSidedMarkovSpace T) : (1 : OneSidedHolder ρ T) x = 1 := rfl

@[simp, grind =]
lemma add_apply (f g : OneSidedHolder ρ T) (x : OneSidedMarkovSpace T) :
    (f + g) x = f x + g x := rfl

@[simp, grind =]
lemma neg_apply (f : OneSidedHolder ρ T) (x : OneSidedMarkovSpace T) :
    (-f) x = -f x := by change (-1 : ℝ) * f x = -f x; ring

@[simp, grind =]
lemma sub_apply (f g : OneSidedHolder ρ T) (x : OneSidedMarkovSpace T) :
    (f - g) x = f x - g x := rfl

@[simp, grind =]
lemma mul_apply (f g : OneSidedHolder ρ T) (x : OneSidedMarkovSpace T) :
    (f * g) x = f x * g x := rfl

@[simp, grind =]
lemma pow_apply (f : OneSidedHolder ρ T) (n : ℕ) (x : OneSidedMarkovSpace T) :
    (f ^ n) x = f x ^ n := rfl

/-- Norm unfolding on `Dynamics.OneSidedHolder ρ T`. -/
lemma norm_def (f : OneSidedHolder ρ T) : ‖f‖ = oneSidedHolderNorm ρ ⇑f := rfl

/-- Simplification of the Banach-algebra norm on `OneSidedHolder ρ T` to `oneSidedHolderNorm ρ`. -/
@[simp, grind =]
lemma norm_eq (f : OneSidedHolder ρ T) : ‖f‖ = oneSidedHolderNorm ρ ⇑f := rfl

/-- Pointwise evaluation is bounded by the Hölder norm: `|f x| ≤ ‖f‖`. -/
theorem abs_apply_le_norm (f : OneSidedHolder ρ T) (x : OneSidedMarkovSpace T) :
    |f x| ≤ ‖f‖ :=
  (abs_apply_le_oneSidedSupNorm (f.isOneSidedHolder Fact.out) x).trans
    (le_add_of_nonneg_right (oneSidedHolderSeminorm_nonneg Fact.out _))

/-- Exact homogeneity `‖c • f‖ = |c| * ‖f‖` for real scalar multiplication on
`OneSidedHolder ρ T`. -/
theorem norm_smul_eq (c : ℝ) (f : OneSidedHolder ρ T) : ‖c • f‖ = |c| * ‖f‖ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [abs_zero, zero_mul, norm_eq,
      show ⇑((0 : ℝ) • f) = (0 : OneSidedMarkovSpace T → ℝ) from funext fun x ↦ by simp]
    exact oneSidedHolderNorm_zero ρ
  · simp only [norm_eq, coe_smul]
    refine le_antisymm (oneSidedHolderNorm_smul_le c (f.isOneSidedHolder Fact.out)) ?_
    have hinv : oneSidedHolderNorm ρ ⇑f = oneSidedHolderNorm ρ (c⁻¹ • c • ⇑f) := by
      congr 1; ext x; simp [inv_mul_cancel_left₀ hc]
    have hle := oneSidedHolderNorm_smul_le c⁻¹ ((c • f).isOneSidedHolder Fact.out)
    rw [abs_inv, coe_smul] at hle
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    calc |c| * oneSidedHolderNorm ρ ⇑f
        = |c| * oneSidedHolderNorm ρ (c⁻¹ • c • ⇑f) := by rw [← hinv]
      _ ≤ |c| * (|c|⁻¹ * oneSidedHolderNorm ρ (c • ⇑f)) :=
          mul_le_mul_of_nonneg_left hle hc_pos.le
      _ = oneSidedHolderNorm ρ (c • ⇑f) := mul_inv_cancel_left₀ hc_pos.ne' _

/-- Normed `ℝ`-algebra structure on `OneSidedHolder ρ T`. -/
noncomputable instance instNormedAlgebraReal : NormedAlgebra ℝ (OneSidedHolder ρ T) where
  algebraMap :=
    { toFun := fun c ↦ ⟨fun _ ↦ c, fun hρ ↦ isOneSidedHolder_const hρ c⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  commutes' _ _ := ext fun _ ↦ mul_comm _ _
  smul_def' _ _ := ext fun _ ↦ rfl
  norm_smul_le c f := by rw [Real.norm_eq_abs]; exact (norm_smul_eq c f).le

/-- Normed `ℚ`-algebra structure on `OneSidedHolder ρ T` (enabling `NormedSpace.exp`). -/
noncomputable instance instNormedAlgebraRat : NormedAlgebra ℚ (OneSidedHolder ρ T) where
  algebraMap :=
    { toFun := fun q ↦ ⟨fun _ ↦ (q : ℝ), fun hρ ↦ isOneSidedHolder_const hρ q⟩
      map_one' := ext fun _ ↦ Rat.cast_one
      map_mul' := fun x y ↦ ext fun _ ↦ Rat.cast_mul x y
      map_zero' := ext fun _ ↦ Rat.cast_zero
      map_add' := fun x y ↦ ext fun _ ↦ Rat.cast_add x y }
  commutes' _ _ := ext fun _ ↦ mul_comm _ _
  smul_def' _ _ := ext fun _ ↦ rfl
  norm_smul_le q f := by
    change ‖(q : ℝ) • f‖ ≤ ‖q‖ * ‖f‖
    rw [norm_smul_eq, ← Real.norm_eq_abs, Rat.norm_cast_real]

@[simp, grind =]
lemma algebraMap_real_apply (c : ℝ) (x : OneSidedMarkovSpace T) :
    algebraMap ℝ (OneSidedHolder ρ T) c x = c := rfl

@[simp, grind =]
lemma algebraMap_rat_apply (q : ℚ) (x : OneSidedMarkovSpace T) :
    algebraMap ℚ (OneSidedHolder ρ T) q x = (q : ℝ) := rfl

/-- Completeness of `OneSidedHolder ρ T` in the Hölder norm (`oneSidedHolderNorm ρ`). -/
instance instCompleteSpace : CompleteSpace (OneSidedHolder ρ T) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  have hpt_cauchy : ∀ x : OneSidedMarkovSpace T, CauchySeq (fun k ↦ u k x) := fun x ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      rw [Real.dist_eq, ← sub_apply]
      have hd : ‖u m - u k‖ < ε := dist_eq_norm (u m) (u k) ▸ hN m hm k hk
      exact (abs_apply_le_norm (u m - u k) x).trans_lt hd
  choose f hpt_tendsto using fun x ↦ cauchySeq_tendsto_of_complete (hpt_cauchy x)
  have htail : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
      IsOneSidedHolder ρ (⇑(u m) - f) ∧ oneSidedHolderNorm ρ (⇑(u m) - f) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hsup_le : ∀ x : OneSidedMarkovSpace T, |(⇑(u m) - f) x| ≤ ε / 2 := fun x ↦
      le_of_tendsto ((tendsto_const_nhds.sub (hpt_tendsto x)).abs)
        (eventually_atTop.mpr ⟨N, fun k hk ↦ by
          change |u m x - u k x| ≤ ε / 2
          rw [← sub_apply]
          have hd : ‖u m - u k‖ ≤ ε / 2 := dist_eq_norm (u m) (u k) ▸ (hN m hm k hk).le
          exact (abs_apply_le_norm (u m - u k) x).trans hd⟩)
    have hvar_le : ∀ (n : ℕ) (x y : OneSidedMarkovSpace T), OneSidedAgreesUpTo n x y →
        |(⇑(u m) - f) x - (⇑(u m) - f) y| ≤ (ε / 2) * ρ ^ n := fun n x y hxy ↦
      le_of_tendsto (((tendsto_const_nhds.sub (hpt_tendsto x)).sub
          (tendsto_const_nhds.sub (hpt_tendsto y))).abs)
        (eventually_atTop.mpr ⟨N, fun k hk ↦ by
          change |(u m x - u k x) - (u m y - u k y)| ≤ (ε / 2) * ρ ^ n
          rw [← sub_apply, ← sub_apply]
          have hnorm_le : oneSidedHolderNorm ρ (⇑(u m - u k)) ≤ ε / 2 := by
            rw [← norm_eq, ← dist_eq_norm]
            exact (hN m hm k hk).le
          have hsemi : oneSidedHolderSeminorm ρ (⇑(u m - u k)) ≤ ε / 2 :=
            (le_add_of_nonneg_left (oneSidedSupNorm_nonneg _)).trans hnorm_le
          exact (abs_sub_le_oneSidedHolderSeminorm_mul_pow
            ((u m - u k).isOneSidedHolder Fact.out) hxy).trans
            (mul_le_mul_of_nonneg_right hsemi (pow_nonneg (Fact.out : 0 < ρ).le n))⟩)
    obtain ⟨hhol, _, _, hnorm⟩ := isOneSidedHolder_of_bounds (Fact.out : 0 < ρ) (half_pos hε).le
      (half_pos hε).le hsup_le hvar_le
    exact ⟨hhol, hnorm.trans_eq (add_halves ε)⟩
  obtain ⟨N₀, hN₀⟩ := htail 1 zero_lt_one
  have hf_hol : IsOneSidedHolder ρ f := by
    rw [show f = ⇑(u N₀) - (⇑(u N₀) - f) from funext fun x ↦ by simp]
    exact ((u N₀).isOneSidedHolder Fact.out).sub (hN₀ N₀ le_rfl).1
  refine ⟨ofIsHolder hf_hol, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [dist_eq_norm, norm_eq, coe_sub, coe_ofIsHolder]
  exact (hN m hm).2.trans_lt (half_lt_self hε)

/-- Pointwise evaluation `f ↦ f x` as a ring homomorphism `OneSidedHolder ρ T →+* ℝ`. -/
def evalRingHom (x : OneSidedMarkovSpace T) : OneSidedHolder ρ T →+* ℝ where
  toFun f := f x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `Dynamics.OneSidedHolder.evalRingHom`. -/
lemma evalRingHom_def (x : OneSidedMarkovSpace T) :
    evalRingHom (ρ := ρ) x =
      { toFun := fun f ↦ f x
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
lemma evalRingHom_apply (x : OneSidedMarkovSpace T) (f : OneSidedHolder ρ T) :
    evalRingHom x f = f x := rfl

/-- Pointwise evaluation `evalRingHom x : OneSidedHolder ρ T →+* ℝ` is continuous with respect to
the Hölder norm. -/
theorem continuous_evalRingHom (x : OneSidedMarkovSpace T) :
    Continuous (evalRingHom (ρ := ρ) x) :=
  continuous_iff_continuousAt.mpr fun f ↦ Metric.tendsto_nhds.mpr fun ε hε ↦
    Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun {g} hgf ↦ by
      rw [evalRingHom_apply, evalRingHom_apply, Real.dist_eq, ← sub_apply]
      have hd : ‖g - f‖ < ε := dist_eq_norm g f ▸ hgf
      exact (abs_apply_le_norm (g - f) x).trans_lt hd⟩

/-- **Compatibility of `NormedSpace.exp` on `OneSidedHolder ρ T` with `Real.exp`**:
evaluating the Banach-algebra exponential `NormedSpace.exp f` at `x` yields `Real.exp (f x)`. -/
@[simp, grind =]
theorem exp_apply (f : OneSidedHolder ρ T) (x : OneSidedMarkovSpace T) :
    NormedSpace.exp f x = Real.exp (f x) := by
  have h1 := NormedSpace.map_exp (evalRingHom (ρ := ρ) x) (continuous_evalRingHom x) f
  rwa [evalRingHom_apply, evalRingHom_apply, ← Real.exp_eq_exp_ℝ] at h1

/-- Concrete `[Nontrivial]` non-constant witness in `OneSidedHolder ρ (FullRel (Fin 2))` for any
`0 < ρ`, exercising non-constancy, positive Hölder norm, and `NormedSpace.exp` evaluation. -/
theorem exists_nonconst_oneSidedHolder :
    ∃ f : OneSidedHolder ρ (FullRel (Fin 2)),
      (∃ x y, f x ≠ f y) ∧ 0 < ‖f‖ ∧
      NormedSpace.exp f (constOneSidedFull 0) = Real.exp 1 ∧
      NormedSpace.exp f (constOneSidedFull 1) = 1 := by
  let s : Set (OneSidedMarkovSpace (FullRel (Fin 2))) := {x | ∀ k : Fin 1, x.1 k.1 = 0}
  let f : OneSidedHolder ρ (FullRel (Fin 2)) :=
    ofIsHolder (isOneSidedHolder_indicator_cylinder (Fact.out : 0 < ρ)
      (fun _ : Fin 1 ↦ (0 : Fin 2)))
  have hf0 : f (constOneSidedFull 0) = 1 := by
    rw [ofIsHolder_apply, indicator_of_mem (show constOneSidedFull 0 ∈ s from fun _ ↦ rfl)]
  have hf1 : f (constOneSidedFull 1) = 0 := by
    rw [ofIsHolder_apply, indicator_of_notMem (show constOneSidedFull 1 ∉ s by simp [s])]
  refine ⟨f, ⟨constOneSidedFull 0, constOneSidedFull 1, by rw [hf0, hf1]; exact one_ne_zero⟩,
    ?_, ?_, ?_⟩
  · have hle : |f (constOneSidedFull 0)| ≤ ‖f‖ := abs_apply_le_norm f (constOneSidedFull 0)
    rw [hf0, abs_one] at hle
    exact zero_lt_one.trans_le hle
  · rw [exp_apply, hf0]
  · rw [exp_apply, hf1, Real.exp_zero]

end NormedInstances

/-- Pointwise exponential `x ↦ Real.exp (f x)` preserves `IsOneSidedHolder ρ`, proved directly via
the Banach-algebra exponential `NormedSpace.exp` on `OneSidedHolder ρ T`. -/
theorem isOneSidedHolder_exp {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f) :
    IsOneSidedHolder ρ (fun x ↦ Real.exp (f x)) := by
  let _ : Fact (0 < ρ) := ⟨hf.1⟩
  let F : OneSidedHolder ρ T := ofIsHolder hf
  have hcoe : ⇑(NormedSpace.exp F) = fun x ↦ Real.exp (f x) :=
    funext fun x ↦ by rw [exp_apply, ofIsHolder_apply]
  rw [← hcoe]
  exact (NormedSpace.exp F).isOneSidedHolder hf.1

/-- Concrete parameter-free non-constant witness in `OneSidedHolder (1 / 2) (FullRel (Fin 2))`. -/
theorem exists_nonconst_oneSidedHolder_half :
    ∃ f : OneSidedHolder (1 / 2) (FullRel (Fin 2)),
      f (constOneSidedFull 0) = 1 ∧ f (constOneSidedFull 1) = 0 := by
  let s : Set (OneSidedMarkovSpace (FullRel (Fin 2))) := {x | ∀ k : Fin 1, x.1 k.1 = 0}
  refine ⟨ofIsHolder (isOneSidedHolder_indicator_cylinder (by norm_num)
    (fun _ : Fin 1 ↦ (0 : Fin 2))), ?_, ?_⟩
  · rw [ofIsHolder_apply, indicator_of_mem (show constOneSidedFull 0 ∈ s from fun _ ↦ rfl)]
  · rw [ofIsHolder_apply, indicator_of_notMem (show constOneSidedFull 1 ∉ s by simp [s])]

end OneSidedHolder

/-- Composition with `oneSidedMarkovShift T` preserves `IsOneSidedHolder ρ`. -/
theorem IsOneSidedHolder.comp_oneSidedMarkovShift {ι : Type*} {T : ι → ι → Prop} {ρ : ℝ}
    {g : OneSidedMarkovSpace T → ℝ} (hg : IsOneSidedHolder ρ g) :
    IsOneSidedHolder ρ (fun x ↦ g (oneSidedMarkovShift T x)) := by
  have hS : ∀ x, |g (oneSidedMarkovShift T x)| ≤ oneSidedSupNorm g :=
    fun _ ↦ abs_apply_le_oneSidedSupNorm hg _
  have hH : ∀ (n : ℕ) (x y : OneSidedMarkovSpace T), OneSidedAgreesUpTo n x y →
      |g (oneSidedMarkovShift T x) - g (oneSidedMarkovShift T y)| ≤
        max (2 * oneSidedSupNorm g) (oneSidedHolderSeminorm ρ g / ρ) * ρ ^ n := by
    intro n x y hxy
    cases n with
    | zero =>
      rw [pow_zero, mul_one]
      exact ((abs_sub _ _).trans (add_le_add (hS x) (hS y))).trans
        ((by ring_nf; exact le_rfl : _ ≤ 2 * oneSidedSupNorm g).trans (le_max_left _ _))
    | succ k =>
      have hagr : OneSidedAgreesUpTo k (oneSidedMarkovShift T x) (oneSidedMarkovShift T y) :=
        fun j hj ↦ hxy (j + 1) (Nat.succ_lt_succ hj)
      have h1 := abs_sub_le_oneSidedHolderSeminorm_mul_pow hg hagr
      have h2 : oneSidedHolderSeminorm ρ g * ρ ^ k =
          (oneSidedHolderSeminorm ρ g / ρ) * ρ ^ (k + 1) := by
        rw [pow_succ]; field_simp [hg.1.ne']
      exact (h1.trans_eq h2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hg.1.le _))
  exact (isOneSidedHolder_of_bounds hg.1 (oneSidedSupNorm_nonneg g)
    (le_max_of_le_left (mul_nonneg zero_le_two (oneSidedSupNorm_nonneg g))) hS hH).1

end Dynamics
