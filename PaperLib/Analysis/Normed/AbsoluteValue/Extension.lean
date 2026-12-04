module

public import PaperLib.Analysis.Normed.AbsoluteValue.Action
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Norm.Basic

import PaperLib.Analysis.Normed.AbsoluteValue.Nonarchimedean
import PaperLib.FieldTheory.IsAlgClosed.Basic.Characterization
import PaperLib.FieldTheory.IsAlgClosed.Basic.Closure
import PaperLib.FieldTheory.IsAlgClosed.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Unique Extension of Absolute Values and Equivalence of Definite Seminorms

This module formalizes the equivalence and completeness of positive-definite seminorms on
finite-dimensional vector spaces and the unique extension of real-valued absolute values to finite
and algebraic field extensions of any complete nontrivially normed field `K` (unifying both the
archimedean and nonarchimedean regimes):

1. **Definite seminorms**: `PaperLib.Seminorm.IsPosDef` characterizes positive-definite seminorms
   (`p x = 0 → x = 0`). Over a complete nontrivially normed field `K` on a finite-dimensional
   vector space `V`, any seminorm is dominated by any definite seminorm
   (`PaperLib.Seminorm.exists_le_mul_of_finiteDimensional`), any two definite seminorms are
   equivalent (`PaperLib.Seminorm.equiv_of_finiteDimensional`), and every definite seminorm is
   complete (`PaperLib.Seminorm.IsPosDef.complete_of_finiteDimensional`). Combining equivalence with
   the power-root trick (`PaperLib.AbsoluteValue.le_of_le_const_mul`) proves uniqueness of extended
   absolute values on arbitrary finite-dimensional `K`-algebras and algebraic field extensions
   uniformly across the archimedean and nonarchimedean cases.
2. **Unique extension to algebraic and finite extensions**: For any algebraic extension `L/K` over
   a complete nontrivially normed field `K`, `PaperLib.NormedField.algebraicExtensionAbsoluteValue`
   is the unique real absolute value extending `‖·‖` on `K`, given explicitly by
   `α ↦ ‖(minpoly K α).coeff 0‖ ^ ((minpoly K α).natDegree : ℝ)⁻¹`. On any finite extension `E/K`,
   `PaperLib.NormedField.finiteExtensionAbsoluteValue K E` agrees with it and satisfies
   `α ↦ ‖Algebra.norm K α‖ ^ ((Module.finrank K E : ℝ)⁻¹)`, makes `WithAbs` complete, preserves
   `IsNonarchimedean`, respects towers and `K`-algebra homomorphisms, and is fixed by
   `E ≃ₐ[K] E` / `L ≃ₐ[K] L`. Existence uses Mathlib's `spectralNorm` in the nonarchimedean case
   and `NormedField.ostrowski_archimedean` with `Real.nonempty_algEquiv_or` and
   `PaperLib.AbsoluteValue.rpow` in the archimedean case.
3. **Witnesses**: Archimedean evaluation on `ℂ/ℝ`, nonarchimedean evaluations on `ℚ_[2]/ℚ_[2]` and
   `AlgebraicClosure ℚ_[2]/ℚ_[2]`, and a sharpness witness on `QuadraticAlgebra ℚ 2 0` over the
   incomplete field `ℚ` showing that completeness of `K` cannot be dropped.

## Main declarations

* `PaperLib.Seminorm.IsPosDef`, `PaperLib.Seminorm.isPosDef_def`, `PaperLib.Seminorm.isPosDef_iff`,
  `PaperLib.Seminorm.IsPosDef.eq_zero_of_map_eq_zero`,
  `PaperLib.Seminorm.IsPosDef.map_eq_zero_iff`, `PaperLib.Seminorm.IsPosDef.map_ne_zero_iff`,
  `PaperLib.Seminorm.IsPosDef.pos_of_ne_zero`, `PaperLib.Seminorm.IsPosDef.map_pos_iff`,
  `PaperLib.Seminorm.not_isPosDef_zero`, `PaperLib.Seminorm.isPosDef_normSeminorm`:
  positive-definite seminorms and non-vacuity witnesses.
* `PaperLib.Seminorm.exists_le_mul_of_finiteDimensional`,
  `PaperLib.Seminorm.equiv_of_finiteDimensional`,
  `PaperLib.Seminorm.IsPosDef.complete_of_finiteDimensional`: equivalence and completeness in finite
  dimension.
* `PaperLib.AbsoluteValue.toSeminorm`, `PaperLib.AbsoluteValue.toSeminorm_def`,
  `PaperLib.AbsoluteValue.toSeminorm_apply`, `PaperLib.AbsoluteValue.isPosDef_toSeminorm`,
  `PaperLib.AbsoluteValue.le_of_le_const_mul`,
  `PaperLib.AbsoluteValue.eq_of_extends_finiteDimensional`,
  `PaperLib.AbsoluteValue.eq_of_extends_algebraic`: seminorm realization and unconditional
  uniqueness of extended absolute values.
* `PaperLib.NormedField.norm_algebraNorm_rpow_inv_finrank_eq_norm_minpoly`: pure-algebra identity
  linking field norms and minimal-polynomial constant terms.
* `PaperLib.NormedField.algebraicExtensionAbsoluteValue`,
  `PaperLib.NormedField.finiteExtensionAbsoluteValue`, their `_def`, `_apply`, `_apply_one_div`,
  `_minpoly`, `_algebraMap`, `_eq_of_extends`, `existsUnique_*`, `liesOver_*`,
  `isNonarchimedean_*_iff`, `_eq_finite`, `_tower`, `_map_algHom`, `_map_algEquiv`, `smul_*`, and
  `PaperLib.NormedField.completeSpace_withAbs_finiteExtensionAbsoluteValue`: unique extensions.
* `PaperLib.NormedField.finiteExtensionAbsoluteValue_self`,
  `PaperLib.NormedField.finiteExtensionAbsoluteValue_real_complex`,
  `PaperLib.NormedField.finiteExtensionAbsoluteValue_padic_two`,
  `PaperLib.NormedField.isNonarchimedean_algebraicExtensionAbsoluteValue_padic_two`,
  `PaperLib.NormedField.exists_two_absoluteValue_extensions_rat_quadratic`,
  `PaperLib.NormedField.not_existsUnique_absoluteValue_extension_rat_quadratic`: witnesses and
  sharpness.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., International Series in Pure and Applied Mathematics,
  McGraw-Hill, New York, 1991.
* J. W. S. Cassels, *Local Fields*, London Mathematical Society Student Texts, Vol. 3,
  Cambridge University Press, Cambridge, 1986.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften, Vol. 322,
  Springer-Verlag, Berlin, 1999.
-/

public section

open Filter Topology
open scoped IntermediateField Polynomial

namespace PaperLib

/-! ### Definite seminorms on finite-dimensional vector spaces -/

namespace Seminorm

section Basic

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [AddGroup E] [SMul 𝕜 E]

/-- A seminorm `p : Seminorm 𝕜 E` is *definite* (positive definite) if `p x = 0` implies `x = 0`. -/
def IsPosDef (p : Seminorm 𝕜 E) : Prop := ∀ x : E, p x = 0 → x = 0

/-- Propositional unfolding equation for `PaperLib.Seminorm.IsPosDef`. -/
theorem isPosDef_def (p : Seminorm 𝕜 E) : IsPosDef p = ∀ x : E, p x = 0 → x = 0 := by rfl

/-- Characterization of `PaperLib.Seminorm.IsPosDef`. -/
@[grind =]
theorem isPosDef_iff (p : Seminorm 𝕜 E) : IsPosDef p ↔ ∀ x : E, p x = 0 → x = 0 := by rfl

/-- If `p` is definite and `p x = 0`, then `x = 0`. -/
theorem IsPosDef.eq_zero_of_map_eq_zero {p : Seminorm 𝕜 E} (hp : IsPosDef p) {x : E}
    (hx : p x = 0) : x = 0 := hp x hx

/-- For a definite seminorm `p`, `p x = 0` if and only if `x = 0`. -/
theorem IsPosDef.map_eq_zero_iff {p : Seminorm 𝕜 E} (hp : IsPosDef p) {x : E} :
    p x = 0 ↔ x = 0 := ⟨hp x, fun h ↦ h ▸ map_zero p⟩

/-- For a definite seminorm `p`, `p x ≠ 0` if and only if `x ≠ 0`. -/
theorem IsPosDef.map_ne_zero_iff {p : Seminorm 𝕜 E} (hp : IsPosDef p) {x : E} :
    p x ≠ 0 ↔ x ≠ 0 := not_iff_not.mpr hp.map_eq_zero_iff

/-- For a definite seminorm `p`, every nonzero element `x` satisfies `0 < p x`. -/
theorem IsPosDef.pos_of_ne_zero {p : Seminorm 𝕜 E} (hp : IsPosDef p) {x : E} (hx : x ≠ 0) :
    0 < p x := (apply_nonneg p x).lt_of_ne' (hp.map_ne_zero_iff.mpr hx)

/-- For a definite seminorm `p`, `0 < p x` if and only if `x ≠ 0`. -/
theorem IsPosDef.map_pos_iff {p : Seminorm 𝕜 E} (hp : IsPosDef p) {x : E} :
    0 < p x ↔ x ≠ 0 := ⟨fun h hx ↦ h.ne' (hx ▸ map_zero p), hp.pos_of_ne_zero⟩

/-- On any nontrivial group `E`, the zero seminorm fails to be definite. -/
theorem not_isPosDef_zero [Nontrivial E] : ¬ IsPosDef (0 : Seminorm 𝕜 E) := fun h ↦
  let ⟨x, hx⟩ := exists_ne (0 : E); hx (h x rfl)

end Basic

/-- On any normed space `E` over a normed field `𝕜`, `normSeminorm 𝕜 E` is definite. -/
theorem isPosDef_normSeminorm (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : IsPosDef (_root_.normSeminorm 𝕜 E) := fun x hx ↦
  norm_eq_zero.mp (by simpa [_root_.coe_normSeminorm] using hx)

section FiniteDimensional

variable {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]

private structure WithSemi (_ : Seminorm K V) where
  val : V

private def withSemiEquiv (p : Seminorm K V) : WithSemi p ≃ V where
  toFun := WithSemi.val
  invFun := WithSemi.mk

private instance (p : Seminorm K V) : AddCommGroup (WithSemi p) :=
  fast_instance% (withSemiEquiv p).addCommGroup

private instance (p : Seminorm K V) : Module K (WithSemi p) where
  smul k x := ⟨k • x.val⟩
  one_smul x := congrArg WithSemi.mk (one_smul K x.val)
  mul_smul a b x := congrArg WithSemi.mk (mul_smul a b x.val)
  smul_zero a := congrArg WithSemi.mk (smul_zero a)
  smul_add a x y := congrArg WithSemi.mk (smul_add a x.val y.val)
  add_smul a b x := congrArg WithSemi.mk (add_smul a b x.val)
  zero_smul x := congrArg WithSemi.mk (zero_smul K x.val)

private instance (p : Seminorm K V) : Norm (WithSemi p) := ⟨fun x ↦ p x.val⟩

private def withSemiLinearEquiv (p : Seminorm K V) : V ≃ₗ[K] WithSemi p where
  toFun := WithSemi.mk
  invFun := WithSemi.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem withSemiCore (p : Seminorm K V) : SeminormedSpace.Core K (WithSemi p) :=
  ⟨fun x ↦ apply_nonneg p x.val, fun c x ↦ map_smul_eq_mul p c x.val,
   fun x y ↦ map_add_le_add p x.val y.val⟩

private theorem withSemiNormedCore {p : Seminorm K V} (hp : IsPosDef p) :
    NormedSpace.Core K (WithSemi p) :=
  { withSemiCore p with
    norm_eq_zero_iff := fun x ↦
      ⟨fun h ↦ by cases x; exact congrArg WithSemi.mk (hp _ h),
       fun h ↦ by subst h; exact map_zero p⟩ }

end FiniteDimensional

section CompleteField

variable {K V : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over a complete nontrivially normed field `K`, every seminorm `p` on a finite-dimensional
vector space `V` is bounded above by a positive constant multiple of any definite seminorm `q`. -/
theorem exists_le_mul_of_finiteDimensional (p q : Seminorm K V) (hq : IsPosDef q) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : V, p x ≤ C * q x := by
  let _ : NormedAddCommGroup (WithSemi q) := NormedAddCommGroup.ofCore (withSemiNormedCore hq)
  let _ : NormedSpace K (WithSemi q) := NormedSpace.ofCore (withSemiNormedCore hq)
  let _ : SeminormedAddCommGroup (WithSemi p) := SeminormedAddCommGroup.ofCore (withSemiCore p)
  let _ : NormedSpace K (WithSemi p) := ⟨fun c x ↦ ((withSemiCore p).norm_smul c x).le⟩
  have _ : FiniteDimensional K (WithSemi q) := Module.Finite.equiv (withSemiLinearEquiv q)
  let f : WithSemi q →ₗ[K] WithSemi p :=
    { toFun := fun x ↦ ⟨x.val⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨C, hC, hbound⟩ :=
    SemilinearMapClass.bound_of_continuous f f.continuous_of_finiteDimensional
  exact ⟨C, hC, fun x ↦ hbound ⟨x⟩⟩

/-- **Equivalence of norms in finite dimension**: over a complete nontrivially normed field `K`, any
two definite seminorms `p, q` on a finite-dimensional vector space `V` are equivalent: there exists
`C > 0` such that `C⁻¹ * p x ≤ q x ≤ C * p x` for all `x : V`. -/
theorem equiv_of_finiteDimensional {p q : Seminorm K V} (hp : IsPosDef p) (hq : IsPosDef q) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : V, C⁻¹ * p x ≤ q x ∧ q x ≤ C * p x := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_le_mul_of_finiteDimensional p q hq
  obtain ⟨C₂, _, h₂⟩ := exists_le_mul_of_finiteDimensional q p hp
  set C := max C₁ C₂
  have hC : 0 < C := lt_max_of_lt_left hC₁
  refine ⟨C, hC, fun x ↦ ⟨?_, (h₂ x).trans
    (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (apply_nonneg p x))⟩⟩
  calc
    C⁻¹ * p x ≤ C⁻¹ * (C₁ * q x) := by gcongr; exact h₁ x
    _ ≤ C⁻¹ * (C * q x) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (apply_nonneg q x)) (inv_nonneg.mpr hC.le)
    _ = q x := inv_mul_cancel_left₀ hC.ne' (q x)

/-- **Completeness of finite-dimensional normed spaces**: over a complete nontrivially normed field
`K`, every `p`-Cauchy sequence in a finite-dimensional vector space `V` equipped with a definite
seminorm `p` converges to a unique `p`-limit in `V`. -/
theorem IsPosDef.complete_of_finiteDimensional {p : Seminorm K V} (hp : IsPosDef p)
    {u : ℕ → V} (hu : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, p (u m - u n) < ε) :
    ∃! x : V, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, p (u n - x) < ε := by
  let _ : NormedAddCommGroup (WithSemi p) := NormedAddCommGroup.ofCore (withSemiNormedCore hp)
  let _ : NormedSpace K (WithSemi p) := NormedSpace.ofCore (withSemiNormedCore hp)
  have _ : FiniteDimensional K (WithSemi p) := Module.Finite.equiv (withSemiLinearEquiv p)
  have _ : CompleteSpace (WithSemi p) := FiniteDimensional.completeSpace K (WithSemi p)
  have hdist : ∀ a b : WithSemi p, dist a b = p (a.val - b.val) := fun a b ↦ by
    change p (-a.val + b.val) = p (a.val - b.val)
    rw [show -a.val + b.val = -(a.val - b.val) by abel, map_neg_eq_map]
  have hcauchy : CauchySeq (fun n ↦ (⟨u n⟩ : WithSemi p)) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ by simpa only [hdist] using hN m hm n hn⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x.val, fun ε hε ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx ε hε
    exact ⟨N, fun n hn ↦ by simpa only [hdist] using hN n hn⟩
  · suffices p (y - x.val) = 0 from sub_eq_zero.mp (hp _ this)
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (apply_nonneg p _)
    obtain ⟨N₁, hN₁⟩ := hy (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hx (ε / 2) (half_pos hε)
    set n := max N₁ N₂
    have h₁ : p (y - u n) < ε / 2 := by
      rw [show y - u n = -(u n - y) by abel, map_neg_eq_map]; exact hN₁ n (le_max_left N₁ N₂)
    have h₂ : p (u n - x.val) < ε / 2 := by simpa only [hdist] using hN₂ n (le_max_right N₁ N₂)
    calc
      p (y - x.val) = p ((y - u n) + (u n - x.val)) := by rw [sub_add_sub_cancel]
      _ ≤ p (y - u n) + p (u n - x.val) := map_add_le_add p _ _
      _ ≤ 0 + ε := by linarith

end CompleteField

end Seminorm

/-! ### Absolute values as definite seminorms and the uniqueness trick -/

namespace AbsoluteValue

section ToSeminorm

variable (K : Type*) [SeminormedCommRing K] {E : Type*} [Ring E] [Algebra K E]

/-- View an absolute value `v : AbsoluteValue E ℝ` extending the norm on `K` along `algebraMap K E`
as a `K`-seminorm on `E`. -/
def toSeminorm (v : AbsoluteValue E ℝ) (hv : ∀ x : K, v (algebraMap K E x) = ‖x‖) :
    Seminorm K E where
  toFun := v
  map_zero' := v.map_zero
  add_le' := v.add_le
  neg' := v.map_neg
  smul' a x := by rw [Algebra.smul_def, map_mul, hv a]

/-- Explicit unfolding equation for `PaperLib.AbsoluteValue.toSeminorm`. -/
theorem toSeminorm_def (v : AbsoluteValue E ℝ) (hv : ∀ x : K, v (algebraMap K E x) = ‖x‖) :
    ⇑(toSeminorm K v hv) = v := by
  rfl

/-- Pointwise evaluation of `PaperLib.AbsoluteValue.toSeminorm`. -/
@[simp, grind =]
theorem toSeminorm_apply (v : AbsoluteValue E ℝ) (hv : ∀ x : K, v (algebraMap K E x) = ‖x‖)
    (x : E) : toSeminorm K v hv x = v x := by
  rfl

/-- The `K`-seminorm induced by an absolute value extending `‖·‖` is always definite. -/
theorem isPosDef_toSeminorm (v : AbsoluteValue E ℝ) (hv : ∀ x : K, v (algebraMap K E x) = ‖x‖) :
    Seminorm.IsPosDef (toSeminorm K v hv) := fun _ hx ↦
  v.eq_zero.mp hx

end ToSeminorm

private lemma map_pow_of_pos {E : Type*} [Semiring E] (v : AbsoluteValue E ℝ) (x : E) :
    ∀ n : ℕ, 1 ≤ n → v (x ^ n) = v x ^ n
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    rw [pow_succ x (n + 1), map_mul, map_pow_of_pos v x (n + 1) (Nat.succ_pos n), ← pow_succ]

/-- **Power-root comparison trick**: if two real absolute values `v, w` on a semiring `E` satisfy
`v x ≤ C * w x` for a fixed positive constant `C` and all `x : E`, then `v x ≤ w x` for all
`x : E`. -/
theorem le_of_le_const_mul {E : Type*} [Semiring E] {v w : AbsoluteValue E ℝ} {C : ℝ} (hC : 0 < C)
    (hle : ∀ x : E, v x ≤ C * w x) (x : E) : v x ≤ w x := by
  have htend : Tendsto (fun n : ℕ ↦ C ^ (n : ℝ)⁻¹ * w x) atTop (𝓝 (1 * w x)) := by
    have hpow : Tendsto (fun n : ℕ ↦ C ^ (n : ℝ)⁻¹) atTop (𝓝 1) :=
      ((continuous_iff_continuousAt.mpr fun _ ↦
        Real.continuousAt_const_rpow hC.ne').tendsto' 0 1 (Real.rpow_zero C)).comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    exact hpow.mul_const (w x)
  refine ge_of_tendsto (by simpa only [one_mul] using htend)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    v x = (v x ^ n) ^ (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, Real.rpow_rpow_inv (v.nonneg x) hn₀]
    _ = (v (x ^ n)) ^ (n : ℝ)⁻¹ := by rw [map_pow_of_pos v x n hn]
    _ ≤ (C * w (x ^ n)) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow (v.nonneg _) (hle (x ^ n)) (by positivity)
    _ = (C * w x ^ n) ^ (n : ℝ)⁻¹ := by rw [map_pow_of_pos w x n hn]
    _ = C ^ (n : ℝ)⁻¹ * w x := by
      rw [Real.mul_rpow hC.le (pow_nonneg (w.nonneg x) n), ← Real.rpow_natCast (w x),
        Real.rpow_rpow_inv (w.nonneg x) hn₀]

/-- **Uniqueness on finite-dimensional algebras**: over a complete nontrivially normed field `K`,
any two real-valued absolute values on a finite-dimensional `K`-algebra `E` extending the norm on
`K` are equal. -/
theorem eq_of_extends_finiteDimensional {K E : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [Ring E] [Algebra K E] [FiniteDimensional K E] {v w : AbsoluteValue E ℝ}
    (hv : ∀ x : K, v (algebraMap K E x) = ‖x‖) (hw : ∀ x : K, w (algebraMap K E x) = ‖x‖) :
    v = w := by
  obtain ⟨C, hC, hbound⟩ :=
    Seminorm.equiv_of_finiteDimensional (isPosDef_toSeminorm K v hv)
      (isPosDef_toSeminorm K w hw)
  have hv_le : ∀ x : E, v x ≤ C * w x := fun x ↦ by
    have h := (hbound x).1
    rw [toSeminorm_apply, toSeminorm_apply] at h
    calc
      v x = C * (C⁻¹ * v x) := (mul_inv_cancel_left₀ hC.ne' (v x)).symm
      _ ≤ C * w x := mul_le_mul_of_nonneg_left h hC.le
  have hw_le : ∀ x : E, w x ≤ C * v x := fun x ↦ (hbound x).2
  exact _root_.AbsoluteValue.ext fun x ↦
    le_antisymm (le_of_le_const_mul hC hv_le x) (le_of_le_const_mul hC hw_le x)

/-- **Uniqueness on algebraic field extensions**: over a complete nontrivially normed field `K`,
any two real-valued absolute values on an algebraic field extension `L/K` extending the norm on `K`
are equal. -/
theorem eq_of_extends_algebraic {K L : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] {v w : AbsoluteValue L ℝ}
    (hv : ∀ x : K, v (algebraMap K L x) = ‖x‖) (hw : ∀ x : K, w (algebraMap K L x) = ‖x‖) :
    v = w := by
  ext α
  have _ : FiniteDimensional K K⟮α⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
  have heq : v.comp (algebraMap K⟮α⟯ L).injective = w.comp (algebraMap K⟮α⟯ L).injective :=
    eq_of_extends_finiteDimensional (K := K) (E := K⟮α⟯)
      (fun x ↦ by simpa [_root_.AbsoluteValue.comp_apply] using hv x)
      (fun x ↦ by simpa [_root_.AbsoluteValue.comp_apply] using hw x)
  exact congr_fun (congrArg DFunLike.coe heq) (IntermediateField.AdjoinSimple.gen K α)

end AbsoluteValue

/-! ### Unique extension of absolute values to algebraic and finite extensions -/

namespace NormedField

section AlgebraNormFormula

/-- Pure-algebra norm formula: in any finite-dimensional field extension `E/K` over a normed field
`K`, `‖Algebra.norm K α‖ ^ (finrank K E)⁻¹ = ‖(minpoly K α).coeff 0‖ ^ (minpoly K α).natDegree⁻¹`
for every `α : E` (including `α = 0`). -/
theorem norm_algebraNorm_rpow_inv_finrank_eq_norm_minpoly {K E : Type*} [NormedField K]
    [Field E] [Algebra K E] [FiniteDimensional K E] (α : E) :
    ‖Algebra.norm K α‖ ^ ((Module.finrank K E : ℝ)⁻¹) =
      ‖(minpoly K α).coeff 0‖ ^ ((minpoly K α).natDegree : ℝ)⁻¹ := by
  have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  let pb : PowerBasis K K⟮α⟯ := IntermediateField.adjoin.powerBasis hint
  have hgen : pb.gen = IntermediateField.AdjoinSimple.gen K α :=
    IntermediateField.adjoin.powerBasis_gen hint
  have hmp : minpoly K pb.gen = minpoly K α := by
    rw [hgen, ← minpoly.algebraMap_eq (algebraMap K⟮α⟯ E).injective]
    rfl
  have hnorm_gen : ‖Algebra.norm K (IntermediateField.AdjoinSimple.gen K α)‖ =
      ‖(minpoly K α).coeff 0‖ := by
    rw [← hgen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb, hmp, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul]
  have hnorm : ‖Algebra.norm K α‖ =
      ‖(minpoly K α).coeff 0‖ ^ Module.finrank K⟮α⟯ E := by
    rw [Algebra.norm_eq_norm_adjoin K α, norm_pow, hnorm_gen]
  have hdeg_eq : Module.finrank K K⟮α⟯ = (minpoly K α).natDegree :=
    IntermediateField.adjoin.finrank hint
  have hfin : (minpoly K α).natDegree * Module.finrank K⟮α⟯ E = Module.finrank K E := by
    rw [← hdeg_eq]; exact Module.finrank_mul_finrank K K⟮α⟯ E
  have hm_pos : 0 < Module.finrank K⟮α⟯ E := Module.finrank_pos
  have hm_ne : (Module.finrank K⟮α⟯ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  rw [hnorm, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← hfin, Nat.cast_mul, mul_inv]
  congr 1
  field_simp [hm_ne]

end AlgebraNormFormula

section PrivateExistence

private noncomputable def spectralAbsVal (K L : Type*) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    AbsoluteValue L ℝ where
  toFun := spectralNorm K L
  map_mul' x y := spectralAlgNorm_mul x y
  nonneg' := spectralNorm_nonneg
  eq_zero' x :=
    ⟨fun h ↦ eq_zero_of_map_spectralNorm_eq_zero h (Algebra.IsAlgebraic.isAlgebraic x),
     fun h ↦ h ▸ spectralNorm_zero⟩
  add_le' _ _ := isNonarchimedean_spectralNorm.add_le spectralNorm_nonneg

private lemma isAlgebraic_of_ringEquiv {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (e : K ≃+* F) :
    let _ : Algebra F L := ((algebraMap K L).comp e.symm.toRingHom).toAlgebra
    Algebra.IsAlgebraic F L := by
  let _ : Algebra F L := ((algebraMap K L).comp e.symm.toRingHom).toAlgebra
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  refine ⟨p.map e.toRingHom, ?_, ?_⟩
  · simpa [Polynomial.map_eq_zero_iff (f := e.toRingHom) e.injective] using hp0
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap F L).comp e.toRingHom = algebraMap K L := by
      ext k; simp [RingHom.algebraMap_toAlgebra]
    rw [hcomp]
    simpa [Polynomial.aeval_def] using hpx

private lemma exists_absVal_deg_one {K F L : Type*} [NormedField K] [NormedField F] [Field L]
    [Algebra K L] {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1) (eK : K ≃+* F) (eL : L ≃+* F)
    (hnormK : ∀ x : K, ‖x‖ = ‖eK x‖ ^ c)
    (hcomm : (algebraMap F F).comp eK.toRingHom = eL.toRingHom.comp (algebraMap K L)) :
    ∃ v : AbsoluteValue L ℝ,
      (∀ x : K, v (algebraMap K L x) = ‖x‖) ∧
      (∀ α : L, v α = ‖(minpoly K α).coeff 0‖ ^ ((minpoly K α).natDegree : ℝ)⁻¹) := by
  let v : AbsoluteValue L ℝ :=
    AbsoluteValue.rpow ((_root_.NormedField.toAbsoluteValue F).comp
      (f := eL.toRingHom) eL.injective) hc₀ hc₁
  have hv_apply : ∀ α : L, v α = ‖eL α‖ ^ c := fun α ↦ by
    rw [AbsoluteValue.rpow_apply]; rfl
  have hext : ∀ x : K, v (algebraMap K L x) = ‖x‖ := fun x ↦ by
    have hx : eL (algebraMap K L x) = eK x := by
      simpa using (RingHom.congr_fun hcomm x).symm
    rw [hv_apply, hx, ← hnormK x]
  have hKL_bij : Function.Bijective (algebraMap K L) := by
    have hcomp_eq : eL.toRingHom.comp (algebraMap K L) = eK.toRingHom := by
      simpa [RingHom.id_comp] using hcomm.symm
    have hcomp : Function.Bijective (eL ∘ algebraMap K L) := by
      change Function.Bijective (eL.toRingHom.comp (algebraMap K L))
      rw [hcomp_eq]; exact eK.bijective
    exact (eL.bijective.of_comp_iff' _).mp hcomp
  let eKL : K ≃+* L := RingEquiv.ofBijective (algebraMap K L) hKL_bij
  have hlin : K ≃ₗ[K] L :=
    { eKL.toAddEquiv with
      map_smul' := fun a b ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        change algebraMap K L (a * b) = a • algebraMap K L b
        rw [Algebra.smul_def, map_mul] }
  have _ : FiniteDimensional K L := Module.Finite.equiv hlin
  have hfin : Module.finrank K L = 1 := by rw [← hlin.finrank_eq, Module.finrank_self]
  refine ⟨v, hext, fun α ↦ ?_⟩
  rw [← norm_algebraNorm_rpow_inv_finrank_eq_norm_minpoly, hfin]
  have hnorm_eq : Algebra.norm K α = eK.symm (Algebra.norm F (eL α)) :=
    Algebra.norm_eq_of_equiv_equiv eK eL hcomm α
  rw [hnorm_eq, Algebra.norm_self, hnormK, eK.apply_symm_apply, hv_apply]
  simp

private lemma exists_absVal_with_minpoly_of_isArchimedean (K L : Type*)
    [NontriviallyNormedField K] [CompleteSpace K] [_root_.NormedField.IsArchimedean K]
    [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    ∃ v : AbsoluteValue L ℝ,
      (∀ x : K, v (algebraMap K L x) = ‖x‖) ∧
      (∀ α : L, v α = ‖(minpoly K α).coeff 0‖ ^ ((minpoly K α).natDegree : ℝ)⁻¹) := by
  rcases _root_.NormedField.ostrowski_archimedean K with
    ⟨c, ⟨hc₀, hc₁⟩, eK, -, hnormK, -⟩ | ⟨c, ⟨hc₀, hc₁⟩, eK, -, hnormK, -⟩
  · -- Case `K ≃+* ℝ`
    let _ : Algebra ℝ L := ((algebraMap K L).comp eK.symm.toRingHom).toAlgebra
    have _ : Algebra.IsAlgebraic ℝ L := isAlgebraic_of_ringEquiv eK
    rcases _root_.Real.nonempty_algEquiv_or L with hR | hC
    · obtain ⟨eL⟩ := hR
      refine exists_absVal_deg_one hc₀ hc₁ eK eL.toRingEquiv hnormK ?_
      ext k
      have h1 : algebraMap ℝ L (eK k) = algebraMap K L k := by simp [RingHom.algebraMap_toAlgebra]
      change eK k = eL (algebraMap K L k)
      rw [← h1, eL.commutes]; rfl
    · obtain ⟨eL⟩ := hC
      set eL' : L ≃+* ℂ := eL.toRingEquiv
      have hcomm : (algebraMap ℝ ℂ).comp eK.toRingHom = eL'.toRingHom.comp (algebraMap K L) := by
        ext k
        have h1 : algebraMap ℝ L (eK k) = algebraMap K L k := by simp [RingHom.algebraMap_toAlgebra]
        change (eK k : ℂ) = eL (algebraMap K L k)
        rw [← h1, eL.commutes]; rfl
      let v : AbsoluteValue L ℝ :=
        AbsoluteValue.rpow ((_root_.NormedField.toAbsoluteValue ℂ).comp
          (f := eL'.toRingHom) eL'.injective) hc₀ hc₁
      have hv_apply : ∀ α : L, v α = ‖eL' α‖ ^ c := fun α ↦ by
        rw [AbsoluteValue.rpow_apply]; rfl
      have hext : ∀ x : K, v (algebraMap K L x) = ‖x‖ := fun x ↦ by
        have hx : eL' (algebraMap K L x) = (eK x : ℂ) := by
          simpa using (RingHom.congr_fun hcomm x).symm
        rw [hv_apply, hx, Complex.norm_real, ← hnormK x]
      have hKL_fin : FiniteDimensional K L ∧ Module.finrank K L = 2 := by
        let b : Module.Basis (Fin 2) ℝ L := Complex.basisOneI.map eL.symm.toLinearEquiv
        let bK : Module.Basis (Fin 2) K L :=
          b.mapCoeffs eK.symm (fun k x ↦ by
            rw [Algebra.smul_def, Algebra.smul_def]
            simp [RingHom.algebraMap_toAlgebra])
        refine ⟨Module.Finite.of_basis bK, ?_⟩
        rw [Module.finrank_eq_card_basis bK, Fintype.card_fin]
      have _ : FiniteDimensional K L := hKL_fin.1
      refine ⟨v, hext, fun α ↦ ?_⟩
      rw [← norm_algebraNorm_rpow_inv_finrank_eq_norm_minpoly, hKL_fin.2]
      have hnorm_eq : Algebra.norm K α = eK.symm (Algebra.norm ℝ (eL' α)) :=
        Algebra.norm_eq_of_equiv_equiv eK eL' hcomm α
      rw [hnorm_eq, hnormK, eK.apply_symm_apply, Algebra.norm_complex_eq, hv_apply]
      change ‖eL' α‖ ^ c = (‖Complex.normSq (eL' α)‖ ^ c) ^ ((2 : ℕ) : ℝ)⁻¹
      rw [Complex.normSq_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _),
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      norm_num
      ring
  · -- Case `K ≃+* ℂ`
    have _ : IsAlgClosed K := eK.symm.isAlgClosed
    have _ : Algebra.IsIntegral K L := Algebra.IsAlgebraic.isIntegral
    let eKL : K ≃+* L := (_root_.IsAlgClosed.algEquivOfIsIntegral K L).toRingEquiv
    refine exists_absVal_deg_one hc₀ hc₁ eK (eKL.symm.trans eK) hnormK ?_
    ext k
    change eK k = eK ((_root_.IsAlgClosed.algEquivOfIsIntegral K L).symm (algebraMap K L k))
    rw [_root_.IsAlgClosed.algEquivOfIsIntegral_symm_algebraMap]

private lemma exists_absVal_with_minpoly (K L : Type*) [NontriviallyNormedField K]
    [CompleteSpace K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    ∃ v : AbsoluteValue L ℝ,
      (∀ x : K, v (algebraMap K L x) = ‖x‖) ∧
      (∀ α : L, v α = ‖(minpoly K α).coeff 0‖ ^ ((minpoly K α).natDegree : ℝ)⁻¹) := by
  by_cases ha : _root_.NormedField.IsArchimedean K
  · exact exists_absVal_with_minpoly_of_isArchimedean K L
  · have hna : IsNonarchimedean (norm : K → ℝ) :=
      (_root_.NormedField.not_isArchimedean_iff_isNonarchimedean K).mp ha
    have _ : IsUltrametricDist K :=
      IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm hna
    refine ⟨spectralAbsVal K L, fun x ↦ spectralNorm_extends x, fun α ↦ ?_⟩
    change spectralNorm K L α = _
    simpa only [one_div] using spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := K) (L := L) α

end PrivateExistence

section AlgebraicExtension

variable (K L : Type*) [NontriviallyNormedField K] [CompleteSpace K] [Field L] [Algebra K L]
  [Algebra.IsAlgebraic K L]

/-- The unique real-valued absolute value on an algebraic field extension `L` of a complete
nontrivially normed field `K` (archimedean or nonarchimedean) extending `‖·‖` on `K`, given
explicitly by `α ↦ ‖(minpoly K α).coeff 0‖ ^ ((minpoly K α).natDegree : ℝ)⁻¹`. -/
noncomputable def algebraicExtensionAbsoluteValue : AbsoluteValue L ℝ where
  toFun α := ‖(minpoly K α).coeff 0‖ ^ ((minpoly K α).natDegree : ℝ)⁻¹
  map_mul' x y := by
    obtain ⟨v, -, hv⟩ := exists_absVal_with_minpoly K L; simp_rw [← hv]; exact map_mul v x y
  nonneg' x := Real.rpow_nonneg (norm_nonneg _) _
  eq_zero' x := by
    obtain ⟨v, -, hv⟩ := exists_absVal_with_minpoly K L; simp_rw [← hv]; exact v.eq_zero
  add_le' x y := by
    obtain ⟨v, -, hv⟩ := exists_absVal_with_minpoly K L; simp_rw [← hv]; exact v.add_le x y

/-- Function-coercion definition of `PaperLib.NormedField.algebraicExtensionAbsoluteValue`. -/
theorem algebraicExtensionAbsoluteValue_def :
    ⇑(algebraicExtensionAbsoluteValue K L) =
      fun α : L ↦ ‖(minpoly K α).coeff 0‖ ^ ((minpoly K α).natDegree : ℝ)⁻¹ := by rfl

/-- Explicit minimal-polynomial formula for
`PaperLib.NormedField.algebraicExtensionAbsoluteValue`. -/
theorem algebraicExtensionAbsoluteValue_minpoly (α : L) :
    algebraicExtensionAbsoluteValue K L α =
      ‖(minpoly K α).coeff 0‖ ^ ((minpoly K α).natDegree : ℝ)⁻¹ := by rfl

/-- `PaperLib.NormedField.algebraicExtensionAbsoluteValue K L` extends the norm on `K`. -/
@[simp, grind =]
theorem algebraicExtensionAbsoluteValue_algebraMap (x : K) :
    algebraicExtensionAbsoluteValue K L (algebraMap K L x) = ‖x‖ := by
  obtain ⟨v, hext, hv⟩ := exists_absVal_with_minpoly K L
  rw [algebraicExtensionAbsoluteValue_minpoly, ← hv, hext]

/-- `PaperLib.NormedField.algebraicExtensionAbsoluteValue K L` lies over
`NormedField.toAbsoluteValue K`. -/
theorem liesOver_algebraicExtensionAbsoluteValue :
    (algebraicExtensionAbsoluteValue K L).LiesOver (_root_.NormedField.toAbsoluteValue K) :=
  ⟨_root_.AbsoluteValue.ext fun _ ↦ by simp [_root_.AbsoluteValue.under_apply]⟩

variable {K L} in
/-- Any absolute value on `L` extending `‖·‖` on `K` equals `algebraicExtensionAbsoluteValue`. -/
theorem algebraicExtensionAbsoluteValue_eq_of_extends {v : AbsoluteValue L ℝ}
    (hv : ∀ x : K, v (algebraMap K L x) = ‖x‖) : v = algebraicExtensionAbsoluteValue K L :=
  AbsoluteValue.eq_of_extends_algebraic hv (algebraicExtensionAbsoluteValue_algebraMap K L)

/-- **Existence and uniqueness on algebraic extensions**: over any complete nontrivially normed
field `K`, there exists a unique real-valued absolute value on `L/K` extending `‖·‖` on `K`. -/
theorem existsUnique_absoluteValue_extension_algebraic :
    ∃! v : AbsoluteValue L ℝ, ∀ x : K, v (algebraMap K L x) = ‖x‖ :=
  ⟨algebraicExtensionAbsoluteValue K L, algebraicExtensionAbsoluteValue_algebraMap K L,
    fun _ hv ↦ algebraicExtensionAbsoluteValue_eq_of_extends hv⟩

/-- `algebraicExtensionAbsoluteValue K L` is nonarchimedean iff `norm` on `K` is nonarchimedean. -/
theorem isNonarchimedean_algebraicExtensionAbsoluteValue_iff :
    IsNonarchimedean (algebraicExtensionAbsoluteValue K L) ↔ IsNonarchimedean (norm : K → ℝ) := by
  rw [AbsoluteValue.isNonarchimedean_iff_apply_two_le_one,
    ← show (_root_.NormedField.toAbsoluteValue K : K → ℝ) = norm from rfl,
    AbsoluteValue.isNonarchimedean_iff_apply_two_le_one]
  change algebraicExtensionAbsoluteValue K L 2 ≤ 1 ↔ ‖(2 : K)‖ ≤ 1
  rw [← map_ofNat (algebraMap K L) 2, algebraicExtensionAbsoluteValue_algebraMap]

/-- Any `K`-algebra homomorphism `f : L₁ →ₐ[K] L₂` between algebraic extensions of a complete
nontrivially normed field `K` is an isometry for `algebraicExtensionAbsoluteValue`. -/
theorem algebraicExtensionAbsoluteValue_map_algHom {L₁ L₂ : Type*} [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] [Algebra.IsAlgebraic K L₁] [Algebra.IsAlgebraic K L₂]
    (f : L₁ →ₐ[K] L₂) (x : L₁) :
    algebraicExtensionAbsoluteValue K L₂ (f x) = algebraicExtensionAbsoluteValue K L₁ x := by
  have heq : (algebraicExtensionAbsoluteValue K L₂).comp f.toRingHom.injective =
      algebraicExtensionAbsoluteValue K L₁ :=
    algebraicExtensionAbsoluteValue_eq_of_extends fun k ↦ by
      simp [_root_.AbsoluteValue.comp_apply, f.commutes]
  exact congr_fun (congrArg DFunLike.coe heq) x

/-- Automorphism invariance of `PaperLib.NormedField.algebraicExtensionAbsoluteValue`. -/
theorem algebraicExtensionAbsoluteValue_map_algEquiv (σ : L ≃ₐ[K] L) (x : L) :
    algebraicExtensionAbsoluteValue K L (σ x) = algebraicExtensionAbsoluteValue K L x :=
  algebraicExtensionAbsoluteValue_map_algHom K σ.toAlgHom x

/-- The automorphism group `L ≃ₐ[K] L` fixes
`PaperLib.NormedField.algebraicExtensionAbsoluteValue K L`. -/
@[simp]
theorem smul_algebraicExtensionAbsoluteValue (σ : L ≃ₐ[K] L) :
    σ • algebraicExtensionAbsoluteValue K L = algebraicExtensionAbsoluteValue K L :=
  _root_.AbsoluteValue.ext fun x ↦ algebraicExtensionAbsoluteValue_map_algEquiv K L σ.symm x

/-- Tower compatibility of `PaperLib.NormedField.algebraicExtensionAbsoluteValue` along
`K → E → L`. -/
theorem algebraicExtensionAbsoluteValue_tower {E : Type*} [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] (x : E) :
    let _ : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.tower_bot K E L
    algebraicExtensionAbsoluteValue K L (algebraMap E L x) =
      algebraicExtensionAbsoluteValue K E x := by
  have _ : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.tower_bot K E L
  exact algebraicExtensionAbsoluteValue_map_algHom K (IsScalarTower.toAlgHom K E L) x

end AlgebraicExtension

section FiniteExtension

variable (K E : Type*) [NontriviallyNormedField K] [CompleteSpace K] [Field E] [Algebra K E]
  [FiniteDimensional K E]

/-- The unique real-valued absolute value on a finite-dimensional field extension `E` of a complete
nontrivially normed field `K` (archimedean or nonarchimedean) extending `‖·‖` on `K`, given
explicitly by `α ↦ ‖Algebra.norm K α‖ ^ ((Module.finrank K E : ℝ)⁻¹)`. -/
noncomputable def finiteExtensionAbsoluteValue : AbsoluteValue E ℝ where
  toFun α := ‖Algebra.norm K α‖ ^ ((Module.finrank K E : ℝ)⁻¹)
  map_mul' x y := by
    simp_rw [norm_algebraNorm_rpow_inv_finrank_eq_norm_minpoly]
    exact map_mul (algebraicExtensionAbsoluteValue K E) x y
  nonneg' x := Real.rpow_nonneg (norm_nonneg _) _
  eq_zero' x := by
    simp_rw [norm_algebraNorm_rpow_inv_finrank_eq_norm_minpoly]
    exact (algebraicExtensionAbsoluteValue K E).eq_zero
  add_le' x y := by
    simp_rw [norm_algebraNorm_rpow_inv_finrank_eq_norm_minpoly]
    exact (algebraicExtensionAbsoluteValue K E).add_le x y

/-- Function-coercion definition of `PaperLib.NormedField.finiteExtensionAbsoluteValue`. -/
theorem finiteExtensionAbsoluteValue_def :
    ⇑(finiteExtensionAbsoluteValue K E) =
      fun α : E ↦ ‖Algebra.norm K α‖ ^ ((Module.finrank K E : ℝ)⁻¹) := by rfl

/-- Explicit field-norm formula `‖Algebra.norm K α‖ ^ ((Module.finrank K E : ℝ)⁻¹)`. -/
theorem finiteExtensionAbsoluteValue_apply (α : E) :
    finiteExtensionAbsoluteValue K E α = ‖Algebra.norm K α‖ ^ ((Module.finrank K E : ℝ)⁻¹) := by rfl

/-- Division-form variant `‖Algebra.norm K α‖ ^ (1 / (Module.finrank K E : ℝ))`. -/
theorem finiteExtensionAbsoluteValue_apply_one_div (α : E) :
    finiteExtensionAbsoluteValue K E α = ‖Algebra.norm K α‖ ^ (1 / (Module.finrank K E : ℝ)) := by
  rw [one_div]; rfl

/-- On any finite extension `E/K`, `algebraicExtensionAbsoluteValue` equals
`finiteExtensionAbsoluteValue`. -/
theorem algebraicExtensionAbsoluteValue_eq_finiteExtensionAbsoluteValue :
    algebraicExtensionAbsoluteValue K E = finiteExtensionAbsoluteValue K E :=
  _root_.AbsoluteValue.ext fun α ↦ (norm_algebraNorm_rpow_inv_finrank_eq_norm_minpoly α).symm

/-- Minimal-polynomial formula for `PaperLib.NormedField.finiteExtensionAbsoluteValue`. -/
theorem finiteExtensionAbsoluteValue_minpoly (α : E) :
    finiteExtensionAbsoluteValue K E α =
      ‖(minpoly K α).coeff 0‖ ^ ((minpoly K α).natDegree : ℝ)⁻¹ :=
  norm_algebraNorm_rpow_inv_finrank_eq_norm_minpoly α

/-- `PaperLib.NormedField.finiteExtensionAbsoluteValue K E` extends the norm on `K`. -/
@[simp, grind =]
theorem finiteExtensionAbsoluteValue_algebraMap (x : K) :
    finiteExtensionAbsoluteValue K E (algebraMap K E x) = ‖x‖ := by
  rw [← algebraicExtensionAbsoluteValue_eq_finiteExtensionAbsoluteValue,
    algebraicExtensionAbsoluteValue_algebraMap]

/-- `PaperLib.NormedField.finiteExtensionAbsoluteValue K E` lies over
`NormedField.toAbsoluteValue K`. -/
theorem liesOver_finiteExtensionAbsoluteValue :
    (finiteExtensionAbsoluteValue K E).LiesOver (_root_.NormedField.toAbsoluteValue K) :=
  ⟨_root_.AbsoluteValue.ext fun _ ↦ by simp [_root_.AbsoluteValue.under_apply]⟩

variable {K E} in
/-- Any absolute value on `E` extending `‖·‖` on `K` equals `finiteExtensionAbsoluteValue`. -/
theorem finiteExtensionAbsoluteValue_eq_of_extends {v : AbsoluteValue E ℝ}
    (hv : ∀ x : K, v (algebraMap K E x) = ‖x‖) : v = finiteExtensionAbsoluteValue K E :=
  AbsoluteValue.eq_of_extends_finiteDimensional hv (finiteExtensionAbsoluteValue_algebraMap K E)

/-- **Existence and uniqueness on finite extensions**: over any complete nontrivially normed field
`K`, there exists a unique real-valued absolute value on `E/K` extending `‖·‖` on `K`. -/
theorem existsUnique_absoluteValue_extension_finite :
    ∃! v : AbsoluteValue E ℝ, ∀ x : K, v (algebraMap K E x) = ‖x‖ :=
  ⟨finiteExtensionAbsoluteValue K E, finiteExtensionAbsoluteValue_algebraMap K E,
    fun _ hv ↦ finiteExtensionAbsoluteValue_eq_of_extends hv⟩

/-- `finiteExtensionAbsoluteValue K E` is nonarchimedean iff `norm` on `K` is nonarchimedean. -/
theorem isNonarchimedean_finiteExtensionAbsoluteValue_iff :
    IsNonarchimedean (finiteExtensionAbsoluteValue K E) ↔ IsNonarchimedean (norm : K → ℝ) := by
  rw [← algebraicExtensionAbsoluteValue_eq_finiteExtensionAbsoluteValue]
  exact isNonarchimedean_algebraicExtensionAbsoluteValue_iff K E

/-- On any finite subextension `K → E → L` inside an algebraic extension `L/K`,
`algebraicExtensionAbsoluteValue K L` restricts to `finiteExtensionAbsoluteValue K E`. -/
theorem algebraicExtensionAbsoluteValue_eq_finite {L : Type*} [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L] [Algebra.IsAlgebraic K L] (x : E) :
    algebraicExtensionAbsoluteValue K L (algebraMap E L x) =
      finiteExtensionAbsoluteValue K E x := by
  rw [← algebraicExtensionAbsoluteValue_eq_finiteExtensionAbsoluteValue K E]
  exact algebraicExtensionAbsoluteValue_tower K L x

/-- Automorphism invariance of `PaperLib.NormedField.finiteExtensionAbsoluteValue`. -/
theorem finiteExtensionAbsoluteValue_map_algEquiv (σ : E ≃ₐ[K] E) (x : E) :
    finiteExtensionAbsoluteValue K E (σ x) = finiteExtensionAbsoluteValue K E x := by
  rw [← algebraicExtensionAbsoluteValue_eq_finiteExtensionAbsoluteValue]
  exact algebraicExtensionAbsoluteValue_map_algEquiv K E σ x

/-- The automorphism group `E ≃ₐ[K] E` fixes
`PaperLib.NormedField.finiteExtensionAbsoluteValue K E`. -/
@[simp]
theorem smul_finiteExtensionAbsoluteValue (σ : E ≃ₐ[K] E) :
    σ • finiteExtensionAbsoluteValue K E = finiteExtensionAbsoluteValue K E :=
  _root_.AbsoluteValue.ext fun x ↦ finiteExtensionAbsoluteValue_map_algEquiv K E σ.symm x

variable {K E} in
/-- For any real-valued absolute value `v` on a finite extension `E` of a complete nontrivially
normed field `K` extending `‖·‖` on `K`, the normed field `WithAbs v` is complete. -/
theorem completeSpace_withAbs_of_extends {v : AbsoluteValue E ℝ}
    (hv : ∀ x : K, v (algebraMap K E x) = ‖x‖) : CompleteSpace (_root_.WithAbs v) := by
  let _ : NormedSpace K (_root_.WithAbs v) :=
    { (inferInstance : Module K (_root_.WithAbs v)) with
      norm_smul_le k x := by
        rw [_root_.WithAbs.norm_eq_apply_ofAbs, _root_.WithAbs.norm_eq_apply_ofAbs,
          _root_.WithAbs.smul_right_def, _root_.WithAbs.ofAbs_toAbs, Algebra.smul_def, map_mul,
          hv k] }
  exact FiniteDimensional.completeSpace K (_root_.WithAbs v)

/-- `WithAbs (finiteExtensionAbsoluteValue K E)` is a complete metric space (`CompleteSpace`). -/
theorem completeSpace_withAbs_finiteExtensionAbsoluteValue :
    CompleteSpace (_root_.WithAbs (finiteExtensionAbsoluteValue K E)) :=
  completeSpace_withAbs_of_extends (finiteExtensionAbsoluteValue_algebraMap K E)

end FiniteExtension

/-! ### Nontrivial and sharpness witnesses -/

section Witnesses

/-- On the trivial extension `K/K`, `finiteExtensionAbsoluteValue K K` recovers `‖·‖`. -/
theorem finiteExtensionAbsoluteValue_self (K : Type*) [NontriviallyNormedField K]
    [CompleteSpace K] (x : K) : finiteExtensionAbsoluteValue K K x = ‖x‖ := by
  simpa using finiteExtensionAbsoluteValue_algebraMap K K x

/-- **Archimedean witness**: `finiteExtensionAbsoluteValue ℝ ℂ` is the standard complex modulus. -/
theorem finiteExtensionAbsoluteValue_real_complex (z : ℂ) :
    finiteExtensionAbsoluteValue ℝ ℂ z = ‖z‖ := by
  have heq : _root_.NormedField.toAbsoluteValue ℂ = finiteExtensionAbsoluteValue ℝ ℂ :=
    finiteExtensionAbsoluteValue_eq_of_extends fun r ↦ by
      simp [_root_.NormedField.toAbsoluteValue_apply]
  exact (congr_fun (congrArg DFunLike.coe heq) z).symm

/-- `finiteExtensionAbsoluteValue ℝ ℂ` is archimedean (`¬ IsNonarchimedean`). -/
theorem not_isNonarchimedean_finiteExtensionAbsoluteValue_real_complex :
    ¬ IsNonarchimedean (finiteExtensionAbsoluteValue ℝ ℂ) := by
  rw [isNonarchimedean_finiteExtensionAbsoluteValue_iff]
  exact (_root_.NormedField.isArchimedean_iff_not_isNonarchimedean ℝ).mp inferInstance

/-- **Nonarchimedean witness (finite)**: `finiteExtensionAbsoluteValue ℚ_[2] ℚ_[2]` is `‖·‖`. -/
theorem finiteExtensionAbsoluteValue_padic_two (x : ℚ_[2]) :
    finiteExtensionAbsoluteValue ℚ_[2] ℚ_[2] x = ‖x‖ :=
  finiteExtensionAbsoluteValue_self ℚ_[2] x

/-- `finiteExtensionAbsoluteValue ℚ_[2] ℚ_[2]` is nonarchimedean. -/
theorem isNonarchimedean_finiteExtensionAbsoluteValue_padic_two :
    IsNonarchimedean (finiteExtensionAbsoluteValue ℚ_[2] ℚ_[2]) := by
  rw [isNonarchimedean_finiteExtensionAbsoluteValue_iff]
  exact (_root_.NormedField.not_isArchimedean_iff_isNonarchimedean ℚ_[2]).mp
    _root_.NormedField.not_isArchimedean_padic_two

/-- **Nonarchimedean witness (algebraic closure)**: the unique extension to `AlgebraicClosure ℚ_[2]`
is nonarchimedean. -/
theorem isNonarchimedean_algebraicExtensionAbsoluteValue_padic_two :
    IsNonarchimedean (algebraicExtensionAbsoluteValue ℚ_[2] (AlgebraicClosure ℚ_[2])) := by
  rw [isNonarchimedean_algebraicExtensionAbsoluteValue_iff]
  exact (_root_.NormedField.not_isArchimedean_iff_isNonarchimedean ℚ_[2]).mp
    _root_.NormedField.not_isArchimedean_padic_two

/-- **Sharpness witness (incompleteness of `ℚ`)**: dropping `CompleteSpace K` destroys uniqueness.
On `QuadraticAlgebra ℚ 2 0` (`ℚ(√2)`), the two real embeddings induce distinct, inequivalent
absolute values extending `‖·‖` on `ℚ`. -/
theorem exists_two_absoluteValue_extensions_rat_quadratic :
    ∃ v₁ v₂ : AbsoluteValue (QuadraticAlgebra ℚ 2 0) ℝ,
      (∀ q : ℚ, v₁ (algebraMap ℚ (QuadraticAlgebra ℚ 2 0) q) = ‖q‖) ∧
      (∀ q : ℚ, v₂ (algebraMap ℚ (QuadraticAlgebra ℚ 2 0) q) = ‖q‖) ∧
      v₁ ≠ v₂ ∧ ¬ v₁.IsEquiv v₂ := by
  refine ⟨QuadraticAlgebra.ratSqrtTwoPosAbs, QuadraticAlgebra.ratSqrtTwoNegAbs,
    fun q ↦ ?_, fun q ↦ ?_, QuadraticAlgebra.ratSqrtTwoPosAbs_ne_ratSqrtTwoNegAbs,
    QuadraticAlgebra.not_isEquiv_ratSqrtTwoPosAbs_ratSqrtTwoNegAbs⟩
  · simp [QuadraticAlgebra.ratSqrtTwoPosAbs_apply, ← Rat.norm_cast_real]
  · simp [QuadraticAlgebra.ratSqrtTwoNegAbs_apply, ← Rat.norm_cast_real]

/-- Uniqueness of absolute-value extensions fails on `QuadraticAlgebra ℚ 2 0` over `ℚ`. -/
theorem not_existsUnique_absoluteValue_extension_rat_quadratic :
    ¬ ∃! v : AbsoluteValue (QuadraticAlgebra ℚ 2 0) ℝ,
      ∀ q : ℚ, v (algebraMap ℚ (QuadraticAlgebra ℚ 2 0) q) = ‖q‖ := by
  rintro ⟨v, -, huniq⟩
  obtain ⟨v₁, v₂, hv₁, hv₂, hne, -⟩ := exists_two_absoluteValue_extensions_rat_quadratic
  exact hne ((huniq v₁ hv₁).trans (huniq v₂ hv₂).symm)

end Witnesses

end NormedField

end PaperLib
