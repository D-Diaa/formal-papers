module

public import PaperLib.Analysis.Normed.PisierProjectionFdn.RademacherKConvexity
public import PaperLib.Analysis.Normed.PisierProjectionFdn.CubeSemigroup
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic
public import PaperLib.Analysis.Normed.PisierProjectionFdn.PisierCapstoneCore1

@[expose] public section

namespace PaperLib.Analysis.Normed.PisierProjectionFdn.PisierCapstone

open scoped BigOperators ComplexOrder
open BooleanFunction
open PaperLib.Analysis.Normed.PisierProjectionFdn.RademacherKConvexity
open PaperLib.Analysis.Normed.PisierProjectionFdn.CubeSemigroup

/-!
# Pisier's Holomorphic Semigroup Bound on the Rademacher Projection

This module proves Pisier's logarithmic bound on the `L²` operator norm of the Rademacher
projection `R₁` on the discrete hypercube `{-1, 1}ⁿ` for Banach spaces with controlled
Banach–Mazur distance to a Hilbert space, and in particular the `O(log (d + 1))` bound for
`d`-dimensional real and complex Banach spaces.

The proof combines:
1. A Hadamard three-lines interpolation on the vertical strip `0 ≤ Re ζ ≤ 1` mapped
   conformally onto the upper and lower half-disks via `ζ ↦ (e^{±iπζ/2} - 1) / (e^{±iπζ/2} + 1)`.
2. The `L²`-contractivity of the complex noise operator `T_w` on `EuclideanSpace ℂ (Fin d)`
   for `‖w‖ ≤ 1`, together with Cauchy's integral estimate on a circle of radius
   `r = 1 / (2 (1 + log D))`.
3. Auerbach's basis theorem giving distortion `≤ d` to `EuclideanSpace 𝕜 (Fin d)` for any
   `d`-dimensional normed space, and the Taylor complexification to transfer the bound to
   real Banach spaces.
4. A sharp `O(√n)` upper bound on `Lᵖ({-1, 1}ⁿ; E)` for arbitrary complex normed spaces `E`.
-/

/-! ### Section 1: Hadamard Three-Lines Interpolation on the Vertical Strip -/

namespace TaylorComplexification

variable {E : Type*} [NormedAddCommGroup E]

instance : Zero (TaylorComplexification E) := ⟨⟨0, 0⟩⟩

instance : Add (TaylorComplexification E) := ⟨fun z w ↦ ⟨z.re + w.re, z.im + w.im⟩⟩

instance : Neg (TaylorComplexification E) := ⟨fun z ↦ ⟨-z.re, -z.im⟩⟩

instance : Sub (TaylorComplexification E) := ⟨fun z w ↦ ⟨z.re - w.re, z.im - w.im⟩⟩

@[simp] lemma zero_re : (0 : TaylorComplexification E).re = 0 := rfl

@[simp] lemma zero_im : (0 : TaylorComplexification E).im = 0 := rfl

@[simp] lemma add_re (z w : TaylorComplexification E) : (z + w).re = z.re + w.re := rfl

@[simp] lemma add_im (z w : TaylorComplexification E) : (z + w).im = z.im + w.im := rfl

@[simp] lemma neg_re (z : TaylorComplexification E) : (-z).re = -z.re := rfl

@[simp] lemma neg_im (z : TaylorComplexification E) : (-z).im = -z.im := rfl

@[simp] lemma sub_re (z w : TaylorComplexification E) : (z - w).re = z.re - w.re := rfl

@[simp] lemma sub_im (z w : TaylorComplexification E) : (z - w).im = z.im - w.im := rfl

instance : AddCommGroup (TaylorComplexification E) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

variable [NormedSpace ℝ E]

instance : SMul ℂ (TaylorComplexification E) :=
  ⟨fun c z ↦ ⟨c.re • z.re - c.im • z.im, c.re • z.im + c.im • z.re⟩⟩

instance : SMul ℝ (TaylorComplexification E) :=
  ⟨fun r z ↦ ⟨r • z.re, r • z.im⟩⟩

@[simp] lemma smul_re (c : ℂ) (z : TaylorComplexification E) :
    (c • z).re = c.re • z.re - c.im • z.im := rfl

@[simp] lemma smul_im (c : ℂ) (z : TaylorComplexification E) :
    (c • z).im = c.re • z.im + c.im • z.re := rfl

@[simp] lemma real_smul_re (r : ℝ) (z : TaylorComplexification E) :
    (r • z).re = r • z.re := rfl

@[simp] lemma real_smul_im (r : ℝ) (z : TaylorComplexification E) :
    (r • z).im = r • z.im := rfl

instance : Module ℂ (TaylorComplexification E) where
  one_smul z := by ext <;> simp
  mul_smul c₁ c₂ z := by
    ext <;> simp [sub_smul, add_smul, smul_add, smul_sub, mul_smul] <;> abel
  smul_zero c := by ext <;> simp
  smul_add c z w := by ext <;> simp [smul_add] <;> abel
  add_smul c₁ c₂ z := by ext <;> simp [add_smul] <;> abel
  zero_smul z := by ext <;> simp

instance : Module ℝ (TaylorComplexification E) where
  one_smul z := by ext <;> simp
  mul_smul r s z := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r z w := by ext <;> simp [smul_add]
  add_smul r s z := by ext <;> simp [add_smul]
  zero_smul z := by ext <;> simp

instance : IsScalarTower ℝ ℂ (TaylorComplexification E) where
  smul_assoc r c z := by
    ext
    · change ((r • c).re • z.re - (r • c).im • z.im) = r • (c.re • z.re - c.im • z.im)
      simp [smul_sub, mul_smul]
    · change ((r • c).re • z.im + (r • c).im • z.re) = r • (c.re • z.im + c.im • z.re)
      simp [smul_add, mul_smul]

/-- The Taylor complexification norm `sup_{θ ∈ ℝ} ‖cos θ • z.re + sin θ • z.im‖`. -/
noncomputable def taylorNorm (z : TaylorComplexification E) : ℝ :=
  ⨆ θ : ℝ, ‖Real.cos θ • z.re + Real.sin θ • z.im‖

lemma taylorNorm_nonneg (z : TaylorComplexification E) : 0 ≤ taylorNorm z := by
  exact Real.iSup_nonneg fun θ ↦ norm_nonneg _

lemma taylorNorm_add_le (z w : TaylorComplexification E) :
    taylorNorm (z + w) ≤ taylorNorm z + taylorNorm w := by
  have hbdd : ∀ x : TaylorComplexification E,
      BddAbove (Set.range fun θ : ℝ ↦ ‖Real.cos θ • x.re + Real.sin θ • x.im‖) := by
    intro x
    refine ⟨‖x.re‖ + ‖x.im‖, ?_⟩
    rintro _ ⟨θ, rfl⟩
    calc ‖Real.cos θ • x.re + Real.sin θ • x.im‖
        ≤ ‖Real.cos θ • x.re‖ + ‖Real.sin θ • x.im‖ := norm_add_le _ _
      _ = |Real.cos θ| * ‖x.re‖ + |Real.sin θ| * ‖x.im‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖x.re‖ + 1 * ‖x.im‖ := by
          gcongr
          · exact Real.abs_cos_le_one θ
          · exact Real.abs_sin_le_one θ
      _ = ‖x.re‖ + ‖x.im‖ := by ring
  refine ciSup_le fun θ ↦ ?_
  have heq : Real.cos θ • (z + w).re + Real.sin θ • (z + w).im =
      (Real.cos θ • z.re + Real.sin θ • z.im) + (Real.cos θ • w.re + Real.sin θ • w.im) := by
    simp only [add_re, add_im, smul_add]
    abel
  rw [heq]
  exact (norm_add_le _ _).trans
    (add_le_add (le_ciSup (hbdd z) θ) (le_ciSup (hbdd w) θ))

lemma taylorNorm_smul (c : ℂ) (z : TaylorComplexification E) :
    taylorNorm (c • z) = ‖c‖ * taylorNorm z := by
  have hbdd : ∀ w : TaylorComplexification E,
      BddAbove (Set.range fun θ : ℝ ↦ ‖Real.cos θ • w.re + Real.sin θ • w.im‖) := by
    intro w
    refine ⟨‖w.re‖ + ‖w.im‖, ?_⟩
    rintro _ ⟨θ, rfl⟩
    calc ‖Real.cos θ • w.re + Real.sin θ • w.im‖
        ≤ ‖Real.cos θ • w.re‖ + ‖Real.sin θ • w.im‖ := norm_add_le _ _
      _ = |Real.cos θ| * ‖w.re‖ + |Real.sin θ| * ‖w.im‖ := by simp [norm_smul]
      _ ≤ 1 * ‖w.re‖ + 1 * ‖w.im‖ := by
          gcongr
          · exact Real.abs_cos_le_one θ
          · exact Real.abs_sin_le_one θ
      _ = ‖w.re‖ + ‖w.im‖ := by ring
  set φ : ℝ := c.arg
  have hc_eq : (‖c‖ : ℂ) * Complex.exp (φ * Complex.I) = c := Complex.norm_mul_exp_arg_mul_I c
  have hre : c.re = ‖c‖ * Real.cos φ := by
    have := congr_arg Complex.re hc_eq
    simpa [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using this.symm
  have him : c.im = ‖c‖ * Real.sin φ := by
    have := congr_arg Complex.im hc_eq
    simpa [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using this.symm
  have hpoint : ∀ θ : ℝ,
      ‖Real.cos θ • (c • z).re + Real.sin θ • (c • z).im‖ =
        ‖c‖ * ‖Real.cos (θ - φ) • z.re + Real.sin (θ - φ) • z.im‖ := by
    intro θ
    have hvec : Real.cos θ • (c • z).re + Real.sin θ • (c • z).im =
        ‖c‖ • (Real.cos (θ - φ) • z.re + Real.sin (θ - φ) • z.im) := by
      simp only [smul_re, smul_im, hre, him, Real.cos_sub, Real.sin_sub,
        smul_sub, smul_add, smul_smul]
      have h1 : Real.cos θ * (‖c‖ * Real.cos φ) + Real.sin θ * (‖c‖ * Real.sin φ) =
          ‖c‖ * (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) := by ring
      have h2 : -(Real.cos θ * (‖c‖ * Real.sin φ)) + Real.sin θ * (‖c‖ * Real.cos φ) =
          ‖c‖ * (Real.sin θ * Real.cos φ - Real.cos θ * Real.sin φ) := by ring
      rw [← h1, ← h2]
      simp only [add_smul, neg_smul]
      abel
    rw [hvec, norm_smul, Real.norm_of_nonneg (norm_nonneg c)]
  apply le_antisymm
  · refine ciSup_le fun θ ↦ ?_
    rw [hpoint θ]
    exact mul_le_mul_of_nonneg_left (le_ciSup (hbdd z) (θ - φ)) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, taylorNorm_nonneg]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcpos]
      refine ciSup_le fun θ ↦ ?_
      rw [le_div_iff₀' hcpos]
      have hθ := hpoint (θ + φ)
      rw [add_sub_cancel_right] at hθ
      rw [← hθ]
      exact le_ciSup (hbdd (c • z)) (θ + φ)

lemma eq_zero_of_taylorNorm_eq_zero {z : TaylorComplexification E} (hz : taylorNorm z = 0) :
    z = 0 := by
  have hbdd : BddAbove (Set.range fun θ : ℝ ↦ ‖Real.cos θ • z.re + Real.sin θ • z.im‖) := by
    refine ⟨‖z.re‖ + ‖z.im‖, ?_⟩
    rintro _ ⟨θ, rfl⟩
    calc ‖Real.cos θ • z.re + Real.sin θ • z.im‖
        ≤ ‖Real.cos θ • z.re‖ + ‖Real.sin θ • z.im‖ := norm_add_le _ _
      _ = |Real.cos θ| * ‖z.re‖ + |Real.sin θ| * ‖z.im‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖z.re‖ + 1 * ‖z.im‖ := by
          gcongr
          · exact Real.abs_cos_le_one θ
          · exact Real.abs_sin_le_one θ
      _ = ‖z.re‖ + ‖z.im‖ := by ring
  have hre : ‖z.re‖ ≤ 0 := by
    have h0 := le_ciSup hbdd 0
    simp only [Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero] at h0
    exact h0.trans hz.le
  have him : ‖z.im‖ ≤ 0 := by
    have h1 := le_ciSup hbdd (Real.pi / 2)
    simp only [Real.cos_pi_div_two, zero_smul, Real.sin_pi_div_two, one_smul, zero_add] at h1
    exact h1.trans hz.le
  ext
  · exact norm_le_zero_iff.mp hre
  · exact norm_le_zero_iff.mp him

lemma taylorNorm_ofReal (x : E) : taylorNorm (⟨x, 0⟩ : TaylorComplexification E) = ‖x‖ := by
  unfold taylorNorm
  have hle : ∀ θ : ℝ, ‖Real.cos θ • x + Real.sin θ • (0 : E)‖ ≤ ‖x‖ := by
    intro θ
    simp only [smul_zero, add_zero, norm_smul, Real.norm_eq_abs]
    calc |Real.cos θ| * ‖x‖ ≤ 1 * ‖x‖ := by
          gcongr
          exact Real.abs_cos_le_one θ
      _ = ‖x‖ := one_mul _
  refine le_antisymm (ciSup_le hle) ?_
  have hbdd : BddAbove (Set.range fun θ : ℝ ↦ ‖Real.cos θ • x + Real.sin θ • (0 : E)‖) :=
    ⟨‖x‖, by rintro _ ⟨θ, rfl⟩; exact hle θ⟩
  refine le_ciSup_of_le hbdd 0 ?_
  simp

noncomputable instance : Norm (TaylorComplexification E) := ⟨taylorNorm⟩

/-- `NormedSpace.Core` witnessing the complex normed space structure on
`TaylorComplexification E`. -/
theorem normedSpaceCore : NormedSpace.Core ℂ (TaylorComplexification E) where
  norm_eq_zero_iff := fun z ↦
    ⟨eq_zero_of_taylorNorm_eq_zero, fun h ↦ by subst h; simp [Norm.norm, taylorNorm]⟩
  norm_nonneg := taylorNorm_nonneg
  norm_smul := taylorNorm_smul
  norm_triangle := taylorNorm_add_le

noncomputable instance : NormedAddCommGroup (TaylorComplexification E) :=
  NormedAddCommGroup.ofCore normedSpaceCore

noncomputable instance : NormedSpace ℂ (TaylorComplexification E) :=
  NormedSpace.ofCore normedSpaceCore

noncomputable instance : NormedSpace ℝ (TaylorComplexification E) :=
  NormedSpace.restrictScalars ℝ ℂ (TaylorComplexification E)

/-- The canonical isometric `ℝ`-linear embedding `x ↦ (x, 0)` into `TaylorComplexification E`. -/
noncomputable def ofRealLI : E →ₗᵢ[ℝ] TaylorComplexification E where
  toFun x := ⟨x, 0⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp
  norm_map' := taylorNorm_ofReal

/-- Lifting an `ℝ`-linear equivalence `T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)` to a `ℂ`-linear
equivalence `TaylorComplexification E ≃L[ℂ] EuclideanSpace ℂ (Fin d)` increases distortion by
at most a factor of `√2`. -/
lemma exists_equiv_euclidean_complex_of_real {d : ℕ}
    (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ Tℂ : TaylorComplexification E ≃L[ℂ] EuclideanSpace ℂ (Fin d),
      ‖(Tℂ : TaylorComplexification E →L[ℂ] EuclideanSpace ℂ (Fin d))‖ *
      ‖(Tℂ.symm : EuclideanSpace ℂ (Fin d) →L[ℂ] TaylorComplexification E)‖ ≤
        Real.sqrt 2 *
          (‖(T : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
           ‖(T.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖) := by
  let e : TaylorComplexification E ≃ₗ[ℂ] EuclideanSpace ℂ (Fin d) :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun i ↦ (T z.re i : ℂ) + Complex.I * (T z.im i : ℂ))
      invFun := fun v ↦
        ⟨T.symm (WithLp.toLp 2 (fun i ↦ (v i).re)),
         T.symm (WithLp.toLp 2 (fun i ↦ (v i).im))⟩
      map_add' := fun z w ↦ by
        ext i
        simp [map_add, mul_add]
        ring
      map_smul' := fun c z ↦ by
        ext i
        apply Complex.ext <;> simp [map_sub, map_add, map_smul]
      left_inv := fun z ↦ by
        ext
        · change T.symm (WithLp.toLp 2 (fun i ↦ ((T z.re i : ℂ)
            + Complex.I * (T z.im i : ℂ)).re)) = z.re
          have h : WithLp.toLp 2 (fun i ↦ ((T z.re i : ℂ) + Complex.I * (T z.im i : ℂ)).re)
              = T z.re := by
            ext i; simp
          rw [h, T.symm_apply_apply]
        · change T.symm (WithLp.toLp 2 (fun i ↦ ((T z.re i : ℂ)
            + Complex.I * (T z.im i : ℂ)).im)) = z.im
          have h : WithLp.toLp 2 (fun i ↦ ((T z.re i : ℂ) + Complex.I * (T z.im i : ℂ)).im)
              = T z.im := by
            ext i; simp
          rw [h, T.symm_apply_apply]
      right_inv := fun v ↦ by
        ext i
        change (T (T.symm (WithLp.toLp 2 (fun j ↦ (v j).re))) i : ℂ) +
            Complex.I * (T (T.symm (WithLp.toLp 2 (fun j ↦ (v j).im))) i : ℂ) = v i
        rw [T.apply_symm_apply, T.apply_symm_apply]
        apply Complex.ext <;> simp }
  have hbound_to : ∀ z : TaylorComplexification E,
      ‖e z‖ ≤ Real.sqrt 2 * ‖(T : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * ‖z‖ := by
    intro z
    have hbdd : BddAbove (Set.range fun θ : ℝ ↦ ‖Real.cos θ • z.re + Real.sin θ • z.im‖) := by
      refine ⟨‖z.re‖ + ‖z.im‖, ?_⟩
      rintro _ ⟨θ, rfl⟩
      calc ‖Real.cos θ • z.re + Real.sin θ • z.im‖
          ≤ ‖Real.cos θ • z.re‖ + ‖Real.sin θ • z.im‖ := norm_add_le _ _
        _ = |Real.cos θ| * ‖z.re‖ + |Real.sin θ| * ‖z.im‖ := by
            simp [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖z.re‖ + 1 * ‖z.im‖ := by
            gcongr
            · exact Real.abs_cos_le_one θ
            · exact Real.abs_sin_le_one θ
        _ = ‖z.re‖ + ‖z.im‖ := by ring
    have hre_le : ‖z.re‖ ≤ ‖z‖ := by
      have h0 : ‖Real.cos 0 • z.re + Real.sin 0 • z.im‖ ≤ taylorNorm z :=
        le_ciSup hbdd 0
      simpa [Norm.norm] using h0
    have him_le : ‖z.im‖ ≤ ‖z‖ := by
      have hpi : ‖Real.cos (Real.pi / 2) • z.re + Real.sin (Real.pi / 2) • z.im‖ ≤ taylorNorm z :=
        le_ciSup hbdd (Real.pi / 2)
      simpa [Norm.norm] using hpi
    have hsq : ‖e z‖ ^ 2 = ‖T z.re‖ ^ 2 + ‖T z.im‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖(T z.re i : ℂ) + Complex.I * (T z.im i : ℂ)‖ ^ 2 = ‖T z.re i‖ ^ 2 + ‖T z.im i‖ ^ 2
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Real.norm_eq_abs, sq]
    have hT_re : ‖T z.re‖ ≤ ‖(T : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * ‖z‖ :=
      (T.toContinuousLinearMap.le_opNorm z.re).trans (by gcongr)
    have hT_im : ‖T z.im‖ ≤ ‖(T : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * ‖z‖ :=
      (T.toContinuousLinearMap.le_opNorm z.im).trans (by gcongr)
    have hsq_le : ‖e z‖ ^ 2
        ≤ (Real.sqrt 2 * ‖(T : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * ‖z‖) ^ 2 := by
      rw [hsq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [norm_nonneg (T z.re), norm_nonneg (T z.im)]
    have hrhs : 0 ≤ Real.sqrt 2 * ‖(T : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * ‖z‖ := by positivity
    nlinarith [norm_nonneg (e z), hrhs]
  have hbound_inv : ∀ v : EuclideanSpace ℂ (Fin d),
      ‖e.symm v‖ ≤ ‖(T.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ * ‖v‖ := by
    intro v
    change taylorNorm (e.symm v) ≤ _
    refine ciSup_le fun θ ↦ ?_
    let u : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i ↦ Real.cos θ * (v i).re + Real.sin θ * (v i).im)
    have hu_eq : Real.cos θ • (e.symm v).re + Real.sin θ • (e.symm v).im = T.symm u := by
      change Real.cos θ • T.symm (WithLp.toLp 2 (fun i ↦ (v i).re)) +
          Real.sin θ • T.symm (WithLp.toLp 2 (fun i ↦ (v i).im)) = T.symm u
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
    rw [hu_eq]
    have hu_le : ‖u‖ ≤ ‖v‖ := by
      have hu_sq : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [u, Real.norm_eq_abs, sq_abs]
        nlinarith [Real.sin_sq_add_cos_sq θ,
          sq_nonneg (Real.sin θ * (v i).re - Real.cos θ * (v i).im)]
      nlinarith [norm_nonneg u, norm_nonneg v]
    exact (T.symm.toContinuousLinearMap.le_opNorm u).trans (by gcongr)
  let f : TaylorComplexification E →L[ℂ] EuclideanSpace ℂ (Fin d) :=
    e.toLinearMap.mkContinuous (Real.sqrt 2 * ‖(T : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖) hbound_to
  let g : EuclideanSpace ℂ (Fin d) →L[ℂ] TaylorComplexification E :=
    e.symm.toLinearMap.mkContinuous ‖(T.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ hbound_inv
  let Tℂ : TaylorComplexification E ≃L[ℂ] EuclideanSpace ℂ (Fin d) :=
    { e with
      continuous_toFun := f.continuous
      continuous_invFun := g.continuous }
  refine ⟨Tℂ, ?_⟩
  have h1 : ‖(Tℂ : TaylorComplexification E →L[ℂ] EuclideanSpace ℂ (Fin d))‖ ≤
      Real.sqrt 2 * ‖(T : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) hbound_to
  have h2 : ‖(Tℂ.symm : EuclideanSpace ℂ (Fin d) →L[ℂ] TaylorComplexification E)‖ ≤
      ‖(T.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) hbound_inv
  calc ‖(Tℂ : TaylorComplexification E →L[ℂ] EuclideanSpace ℂ (Fin d))‖ *
        ‖(Tℂ.symm : EuclideanSpace ℂ (Fin d) →L[ℂ] TaylorComplexification E)‖
      ≤ (Real.sqrt 2 * ‖(T : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖) *
        ‖(T.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = Real.sqrt 2 *
          (‖(T : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
           ‖(T.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖) := by ring

end TaylorComplexification

/-- **Pisier's `O(log(d + 1))` Rademacher projection bound (complex finite-dimensional spaces)**:
for any finite-dimensional complex normed space `E` of dimension `d`,
`‖R₁ f‖_{L²} ≤ 2 e (1 + log (d + 1)) ‖f‖_{L²}` uniformly over all finite cubes `{-1, 1}^ι`. -/
theorem pisier_rademacherProjB_le_log_finrank_complex {ι E : Type*}
    [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (f : (ι → Bool) → E) :
    cubeLpNormB 2 (rademacherProjB f) ≤
      2 * Real.exp 1 * (1 + Real.log ((Module.finrank ℂ E : ℝ) + 1)) * cubeLpNormB 2 f := by
  obtain ⟨T, hT⟩ := exists_continuousLinearEquiv_euclidean_distortion_le_finrank ℂ E
  refine pisier_rademacherProjB_le_of_disk_bound (D := (Module.finrank ℂ E : ℝ) + 1)
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) f ?_
  intro w hw
  calc
    cubeLpNormB 2 (cubeNoiseOpC w f)
      ≤ ‖(T : E →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)))‖ *
        ‖(T.symm : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℂ] E)‖ *
        cubeLpNormB 2 f :=
        cubeLpNormB_two_cubeNoiseOpC_le_of_equiv_euclidean T hw f
    _ ≤ ((Module.finrank ℂ E : ℝ) + 1) * cubeLpNormB 2 f :=
        mul_le_mul_of_nonneg_right (by linarith) (by apply cubeLpNormB_nonneg)


private lemma rademacherProjB_map_of_linear {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E → F) (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hsmul : ∀ (r : ℝ) (x : E), φ (r • x) = r • φ x)
    (f : (ι → Bool) → E) (x : ι → Bool) :
    rademacherProjB (fun y ↦ φ (f y)) x = φ (rademacherProjB f x) := by
  let ψ : E →ₗ[ℝ] F :=
    { toFun := φ
      map_add' := hadd
      map_smul' := hsmul }
  have hmap : ∀ (y : E), φ y = ψ y := fun _ ↦ rfl
  unfold rademacherProjB fourierCoeffB cubeExpectB
  simp only [hmap, map_sum, map_smul]

/-- **Pisier's `O(log(d + 1))` Rademacher projection bound (real finite-dimensional spaces)**:
for any finite-dimensional real normed space `E` of dimension `d`,
`‖R₁ f‖_{L²} ≤ 2 e (2 + log (d + 1)) ‖f‖_{L²}` uniformly over all finite cubes `{-1, 1}^ι`. -/
theorem pisier_rademacherProjB_le_log_finrank_real {ι E : Type*}
    [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : (ι → Bool) → E) :
    cubeLpNormB 2 (rademacherProjB f) ≤
      2 * Real.exp 1 * (2 + Real.log ((Module.finrank ℝ E : ℝ) + 1)) * cubeLpNormB 2 f := by
  set d := Module.finrank ℝ E
  obtain ⟨T, hT⟩ := exists_continuousLinearEquiv_euclidean_distortion_le_finrank ℝ E
  obtain ⟨Tℂ, hTℂ⟩ := TaylorComplexification.exists_equiv_euclidean_complex_of_real T
  set D : ℝ := Real.sqrt 2 * ((d : ℝ) + 1)
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hD : 1 ≤ D := by
    have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hd1_ge : (1 : ℝ) ≤ (d : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith
    dsimp only [D]
    nlinarith
  let g : (ι → Bool) → TaylorComplexification E := fun x ↦ ⟨f x, 0⟩
  have hg_norm : cubeLpNormB 2 g = cubeLpNormB 2 f := by
    have h1 : ∀ x, ‖g x‖ = ‖f x‖ := fun x ↦ TaylorComplexification.taylorNorm_ofReal (f x)
    simp only [cubeLpNormB, h1]
  have hf_nonneg : 0 ≤ cubeLpNormB 2 f := by
    unfold cubeLpNormB
    exact Real.rpow_nonneg (cubeExpect_nonneg fun x ↦ by positivity) _
  have hg_nonneg : 0 ≤ cubeLpNormB 2 g := by
    rw [hg_norm]
    exact hf_nonneg
  have hdisk : ∀ w : ℂ, ‖w‖ ≤ 1 →
      cubeLpNormB 2 (cubeNoiseOpC w g) ≤ D * cubeLpNormB 2 g := by
    intro w hw
    have h1 := cubeLpNormB_two_cubeNoiseOpC_le_of_equiv_euclidean Tℂ hw g
    have hdist :
        ‖(Tℂ : TaylorComplexification E →L[ℂ] EuclideanSpace ℂ (Fin d))‖ *
        ‖(Tℂ.symm : EuclideanSpace ℂ (Fin d) →L[ℂ] TaylorComplexification E)‖ ≤ D := by
      have h2 : Real.sqrt 2 *
          (‖(T : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
           ‖(T.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖) ≤
          Real.sqrt 2 * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hT (Real.sqrt_nonneg 2)
      have h3 : Real.sqrt 2 * (d : ℝ) ≤ D := by
        dsimp only [D]
        have : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        nlinarith
      exact hTℂ.trans (h2.trans h3)
    exact h1.trans (mul_le_mul_of_nonneg_right hdist hg_nonneg)
  have hpisier := pisier_rademacherProjB_le_of_disk_bound hD g hdisk
  have hrad_g : ∀ x, rademacherProjB g x = ⟨rademacherProjB f x, 0⟩ := fun x ↦
    rademacherProjB_map_of_linear (fun y : E ↦ (⟨y, 0⟩ : TaylorComplexification E))
      (fun a b ↦ by ext <;> simp)
      (fun r a ↦ by
        ext
        · change r • a = (r : ℂ).re • a - (r : ℂ).im • (0 : E)
          simp
        · change (0 : E) = (r : ℂ).re • (0 : E) + (r : ℂ).im • a
          simp)
      f x
  have hrad_norm : cubeLpNormB 2 (rademacherProjB g) = cubeLpNormB 2 (rademacherProjB f) := by
    have h1 : ∀ x, ‖rademacherProjB g x‖ = ‖rademacherProjB f x‖ := fun x ↦ by
      rw [hrad_g x]
      exact TaylorComplexification.taylorNorm_ofReal (rademacherProjB f x)
    simp only [cubeLpNormB, h1]
  rw [hrad_norm, hg_norm] at hpisier
  have hlog_sqrt2 : Real.log (Real.sqrt 2) ≤ 1 := by
    rw [Real.log_le_iff_le_exp hsqrt2_pos]
    have h1 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    exact h1.trans h2
  have hlogD : 1 + Real.log D ≤ 2 + Real.log ((d : ℝ) + 1) := by
    dsimp only [D]
    rw [Real.log_mul hsqrt2_pos.ne' hd1_pos.ne']
    linarith
  have hcoeff : 2 * Real.exp 1 * (1 + Real.log D) ≤
      2 * Real.exp 1 * (2 + Real.log ((d : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hlogD (by positivity)
  exact hpisier.trans (mul_le_mul_of_nonneg_right hcoeff hf_nonneg)

/-- Every finite-dimensional real Banach space `E` has Rademacher `K`-convexity constant
at most `2 e (2 + log (dim E + 1))`. -/
theorem hasRademacherKConvexity_log_finrank (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    HasRademacherKConvexity E
      (2 * Real.exp 1 * (2 + Real.log ((Module.finrank ℝ E : ℝ) + 1))) := by
  refine ⟨?_, fun _ f ↦ pisier_rademacherProjB_le_log_finrank_real f⟩
  have hlog : 0 ≤ Real.log ((Module.finrank ℝ E : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  positivity

/-- **Universal `O(√n)` upper bound on the Rademacher projection**:
for any complex normed space `E`, any `1 ≤ p`, and any finite index set `ι`,
`‖R₁ f‖_{Lᵖ} ≤ √(e · |ι|) ‖f‖_{Lᵖ}` (matching the `√(|ι| / 3)` lower bound on `ℓ₁^{2^{|ι|}}`
up to a universal constant). -/
theorem pisier_rademacherProjB_le_sqrt_card {ι E : Type*}
    [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : ℝ} (hp : 1 ≤ p) (f : (ι → Bool) → E) :
    cubeLpNormB p (rademacherProjB f) ≤
      Real.sqrt (Real.exp 1 * (Fintype.card ι : ℝ)) * cubeLpNormB p f := by
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hrad : rademacherProjB f = 0 := by
      funext x
      simp [rademacherProjB]
    have hp0 : p ≠ 0 := by linarith
    simp [hrad, cubeLpNormB, cubeLpNorm, cubeExpect, Real.zero_rpow hp0,
      Real.zero_rpow (inv_ne_zero hp0)]
  · have hn_pos : 0 < Fintype.card ι := Nat.pos_of_ne_zero hcard
    have hnR_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hn_pos
    set r : ℝ := 1 / Real.sqrt (Fintype.card ι : ℝ) with hr_def
    have hr_pos : 0 < r := by positivity
    have hf_nonneg : 0 ≤ cubeLpNormB p f := by
      unfold cubeLpNormB cubeLpNorm cubeExpect
      positivity
    have hcircle : ∀ θ : ℝ,
        cubeLpNormB p (cubeNoiseOpC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) f) ≤
          Real.sqrt (Real.exp 1) * cubeLpNormB p f := by
      intro θ
      set w : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) with hw_def
      have hw_norm : ‖w‖ = r := by
        rw [hw_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      have hpara : ‖(1 : ℂ) + w‖ ^ 2 + ‖(1 : ℂ) - w‖ ^ 2 = 2 * (1 + r ^ 2) := by
        rw [← hw_norm]
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
        ring
      have havg_sq : ((‖(1 : ℂ) + w‖ + ‖(1 : ℂ) - w‖) / 2) ^ 2 ≤ 1 + r ^ 2 := by
        nlinarith [sq_nonneg (‖(1 : ℂ) + w‖ - ‖(1 : ℂ) - w‖)]
      have hr_sq : r ^ 2 = 1 / (Fintype.card ι : ℝ) := by
        rw [hr_def, div_pow, one_pow, Real.sq_sqrt hnR_pos.le]
      have hpow_sq : (((‖(1 : ℂ) + w‖ + ‖(1 : ℂ) - w‖) / 2) ^ Fintype.card ι) ^ 2 ≤
          Real.exp 1 := by
        calc (((‖(1 : ℂ) + w‖ + ‖(1 : ℂ) - w‖) / 2) ^ Fintype.card ι) ^ 2
            = (((‖(1 : ℂ) + w‖ + ‖(1 : ℂ) - w‖) / 2) ^ 2) ^ Fintype.card ι := by
              rw [← pow_mul, mul_comm, pow_mul]
          _ ≤ (1 + r ^ 2) ^ Fintype.card ι := by
              gcongr
          _ = (1 + 1 / (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
              rw [hr_sq]
          _ ≤ (Real.exp (1 / (Fintype.card ι : ℝ))) ^ Fintype.card ι := by
              gcongr
              linarith [Real.add_one_le_exp (1 / (Fintype.card ι : ℝ))]
          _ = Real.exp ((Fintype.card ι : ℝ) * (1 / (Fintype.card ι : ℝ))) := by
              rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by
              rw [mul_one_div_cancel hnR_pos.ne']
      have hpow : ((‖(1 : ℂ) + w‖ + ‖(1 : ℂ) - w‖) / 2) ^ Fintype.card ι ≤
          Real.sqrt (Real.exp 1) :=
        Real.le_sqrt_of_sq_le hpow_sq
      calc cubeLpNormB p (cubeNoiseOpC w f)
          ≤ ((‖(1 : ℂ) + w‖ + ‖(1 : ℂ) - w‖) / 2) ^ Fintype.card ι * cubeLpNormB p f :=
            cubeLpNormB_cubeNoiseOpC_le hp w f
        _ ≤ Real.sqrt (Real.exp 1) * cubeLpNormB p f :=
            mul_le_mul_of_nonneg_right hpow hf_nonneg
    have hmain := cubeLpNormB_rademacherProjB_le_of_circle_bound hp hr_pos f hcircle
    calc cubeLpNormB p (rademacherProjB f)
        ≤ Real.sqrt (Real.exp 1) / r * cubeLpNormB p f := hmain
      _ = Real.sqrt (Real.exp 1 * (Fintype.card ι : ℝ)) * cubeLpNormB p f := by
          rw [hr_def, div_div_eq_mul_div, div_one, Real.sqrt_mul (Real.exp_pos 1).le]

end PaperLib.Analysis.Normed.PisierProjectionFdn.PisierCapstone
