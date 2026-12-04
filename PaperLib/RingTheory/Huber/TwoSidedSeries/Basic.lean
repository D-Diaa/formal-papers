module

public import TauCeti.RingTheory.Huber.Restricted.TwoSidedSeries.Ring

import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Two-Sided Restricted Laurent Series: Laurent Variables and Degree-Reversal Involution

For a complete Hausdorff nonarchimedean commutative ring `A`, the `A`-algebra
`twoSidedRestrictedSubmodule A A` of two-sided restricted Laurent series `A⟨X, X⁻¹⟩` consists of
`ℤ`-indexed coefficient families tending to `0` along the cofinite filter on `ℤ`, multiplied by
discrete additive convolution `(f * g) n = ∑_{i + j = n} f i * g j`. This module constructs the
distinguished Laurent variables `X` and `X⁻¹`, bundles `X` as a unit in `A⟨X, X⁻¹⟩ˣ`, and builds
the involutive degree-reversal `A`-algebra automorphism `σ((f_n)) = (f_{-n})`.

## Main declarations

* `TauCeti.Huber.twoSidedX`, `TauCeti.Huber.twoSidedXInv`, `TauCeti.Huber.twoSidedXUnit`:
  the distinguished Laurent variables `X = 1 · X¹`, `X⁻¹ = 1 · X⁻¹`, and bundled unit
  `X ∈ A⟨X, X⁻¹⟩ˣ`.
* `TauCeti.Huber.coe_sum_twoSidedMonomial_apply`, `TauCeti.Huber.coe_mul_twoSidedMonomial_one`,
  `TauCeti.Huber.twoSidedX_pow`, `TauCeti.Huber.twoSidedXInv_pow`,
  `TauCeti.Huber.val_twoSidedXUnit_zpow`: coefficient formulas for finite Laurent sums, monomial
  shifts, and integer powers of `X`.
* `TauCeti.Huber.twoSidedInvolution`, `TauCeti.Huber.twoSidedInvolutionLinearEquiv`,
  `TauCeti.Huber.twoSidedInvolutionAlgEquiv`: the involutive degree-reversal automorphism
  `σ((f_n)) = (f_{-n})` of `A⟨X, X⁻¹⟩`.
-/

public section

open Filter

namespace TauCeti.Huber

/-! ### Distinguished Laurent variables `X` and `X⁻¹` -/

section Variables

variable {A : Type*} [Semiring A] [TopologicalSpace A] [ContinuousAdd A] [ContinuousConstSMul A A]

variable (A) in
/-- The distinguished Laurent indeterminate `X = 1 · X¹` in `twoSidedRestrictedSubmodule A A`. -/
def twoSidedX : twoSidedRestrictedSubmodule A A :=
  twoSidedMonomial 1 1

variable (A) in
/-- The inverse Laurent indeterminate `X⁻¹ = 1 · X⁻¹` in `twoSidedRestrictedSubmodule A A`. -/
def twoSidedXInv : twoSidedRestrictedSubmodule A A :=
  twoSidedMonomial (-1) 1

variable (A) in
/-- Unfolding equation for `twoSidedX`. -/
theorem twoSidedX_def : twoSidedX A = twoSidedMonomial 1 1 := (rfl)

variable (A) in
/-- Unfolding equation for `twoSidedXInv`. -/
theorem twoSidedXInv_def : twoSidedXInv A = twoSidedMonomial (-1) 1 := (rfl)

variable (A) in
/-- The coefficient sequence of `twoSidedX A` is `Pi.single 1 1`. -/
@[simp, norm_cast]
theorem coe_twoSidedX : (twoSidedX A : ℤ → A) = Pi.single 1 1 :=
  coe_twoSidedMonomial 1 1

variable (A) in
/-- The coefficient sequence of `twoSidedXInv A` is `Pi.single (-1) 1`. -/
@[simp, norm_cast]
theorem coe_twoSidedXInv : (twoSidedXInv A : ℤ → A) = Pi.single (-1) 1 :=
  coe_twoSidedMonomial (-1) 1

/-- Evaluating the `m`-th coefficient of a finite sum of Laurent monomials `∑ n ∈ F, c n · Xⁿ`. -/
theorem coe_sum_twoSidedMonomial_apply (F : Finset ℤ) (c : ℤ → A) (m : ℤ) :
    (↑(∑ n ∈ F, twoSidedMonomial n (c n)) : ℤ → A) m = if m ∈ F then c m else 0 := by
  classical
  let proj : twoSidedRestrictedSubmodule A A →+ A :=
    { toFun := fun g ↦ (g : ℤ → A) m, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change proj (∑ n ∈ F, twoSidedMonomial n (c n)) = if m ∈ F then c m else 0
  rw [map_sum]
  simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coe_twoSidedMonomial, Pi.single_apply]
  have hsum : (∑ x ∈ F, if m = x then c x else 0) = ∑ x ∈ F, if x = m then c x else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by simp [eq_comm]
  rw [hsum, Finset.sum_ite_eq']

end Variables

section VariablesMul

variable {A : Type*} [Ring A] [TopologicalSpace A] [NonarchimedeanRing A]

variable (A) in
/-- Multiplying `X` by `X⁻¹` yields `1` in `A⟨X, X⁻¹⟩`. -/
@[simp]
theorem twoSidedX_mul_twoSidedXInv : twoSidedX A * twoSidedXInv A = 1 := by
  rw [twoSidedX_def, twoSidedXInv_def, twoSidedMonomial_mul_twoSidedMonomial, add_neg_cancel,
    mul_one, twoSidedMonomial_zero_one]

variable (A) in
/-- Multiplying `X⁻¹` by `X` yields `1` in `A⟨X, X⁻¹⟩`. -/
@[simp]
theorem twoSidedXInv_mul_twoSidedX : twoSidedXInv A * twoSidedX A = 1 := by
  rw [twoSidedX_def, twoSidedXInv_def, twoSidedMonomial_mul_twoSidedMonomial, neg_add_cancel,
    mul_one, twoSidedMonomial_zero_one]

/-- Multiplying a series `f ∈ A⟨X, X⁻¹⟩` by `1 · Xᵏ` shifts its coefficients by `k`. -/
@[simp]
theorem coe_mul_twoSidedMonomial_one (f : twoSidedRestrictedSubmodule A A) (k : ℤ) (n : ℤ) :
    (↑(f * twoSidedMonomial k (1 : A)) : ℤ → A) n = (f : ℤ → A) (n - k) := by
  classical
  rw [coe_mul_twoSidedRestrictedSubmodule, DiscreteConvolution.addRingConvolution_eq_tsum_sub,
    tsum_eq_single k]
  · simp
  · intro y hy
    rw [coe_twoSidedMonomial, Pi.single_eq_of_ne hy, mul_zero]

end VariablesMul

section VariablesUnit

variable (A : Type*) [Ring A] [UniformSpace A] [IsUniformAddGroup A]
  [NonarchimedeanRing A] [CompleteSpace A] [T0Space A]

/-- The Laurent variable `X` bundled as a unit of `A⟨X, X⁻¹⟩` with inverse `X⁻¹`. -/
noncomputable def twoSidedXUnit : (twoSidedRestrictedSubmodule A A)ˣ where
  val := twoSidedX A
  inv := twoSidedXInv A
  val_inv := twoSidedX_mul_twoSidedXInv A
  inv_val := twoSidedXInv_mul_twoSidedX A

/-- Unfolding equation for `twoSidedXUnit`. -/
theorem twoSidedXUnit_def :
    twoSidedXUnit A =
      ⟨twoSidedX A, twoSidedXInv A, twoSidedX_mul_twoSidedXInv A,
        twoSidedXInv_mul_twoSidedX A⟩ := (rfl)

/-- Coercing `twoSidedXUnit A` to `A⟨X, X⁻¹⟩` gives `twoSidedX A`. -/
@[simp, norm_cast]
theorem val_twoSidedXUnit :
    ((twoSidedXUnit A : (twoSidedRestrictedSubmodule A A)ˣ) :
      twoSidedRestrictedSubmodule A A) = twoSidedX A := (rfl)

/-- Coercing `(twoSidedXUnit A)⁻¹` to `A⟨X, X⁻¹⟩` gives `twoSidedXInv A`. -/
@[simp, norm_cast]
theorem val_twoSidedXUnit_inv :
    ((↑(twoSidedXUnit A)⁻¹ : twoSidedRestrictedSubmodule A A)) = twoSidedXInv A := (rfl)

/-- Nonnegative powers of `X` are the monomials `1 · Xᵏ`. -/
@[simp]
theorem twoSidedX_pow (k : ℕ) : (twoSidedX A) ^ k = twoSidedMonomial k 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, twoSidedX_def, twoSidedMonomial_mul_twoSidedMonomial,
      Nat.cast_add, Nat.cast_one, mul_one]

/-- Nonnegative powers of `X⁻¹` are the monomials `1 · X⁻ᵏ`. -/
@[simp]
theorem twoSidedXInv_pow (k : ℕ) : (twoSidedXInv A) ^ k = twoSidedMonomial (-(k : ℤ)) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, twoSidedXInv_def, twoSidedMonomial_mul_twoSidedMonomial,
      Nat.cast_add, Nat.cast_one, neg_add_rev, add_comm (-1 : ℤ), mul_one]

/-- Integer powers of the unit `twoSidedXUnit A` coerce to the monomials `1 · Xⁿ`. -/
@[simp]
theorem val_twoSidedXUnit_zpow (n : ℤ) :
    ((twoSidedXUnit A ^ n : (twoSidedRestrictedSubmodule A A)ˣ) :
      twoSidedRestrictedSubmodule A A) = twoSidedMonomial n 1 := by
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      val_twoSidedXUnit] using twoSidedX_pow A k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, val_twoSidedXUnit_inv,
      twoSidedXInv_pow]
    congr 1

end VariablesUnit

/-! ### Degree-reversal involution -/

section InvolutionLinear

variable (A M : Type*) [Semiring A] [AddCommMonoid M] [TopologicalSpace M] [Module A M]
  [ContinuousAdd M] [ContinuousConstSMul A M]

/-- Degree reversal preserves membership in `twoSidedRestrictedSubmodule A M`. -/
theorem mem_twoSidedRestrictedSubmodule_neg_comp {f : ℤ → M}
    (hf : f ∈ twoSidedRestrictedSubmodule A M) :
    (fun n : ℤ ↦ f (-n)) ∈ twoSidedRestrictedSubmodule A M :=
  mem_twoSidedRestrictedSubmodule.mpr <|
    Tendsto.comp (mem_twoSidedRestrictedSubmodule.mp hf) (Equiv.neg ℤ).injective.tendsto_cofinite

/-- Degree-reversal `A`-linear endomorphism `f ↦ (n ↦ f (-n))` on
`twoSidedRestrictedSubmodule A M`. -/
def twoSidedInvolution :
    twoSidedRestrictedSubmodule A M →ₗ[A] twoSidedRestrictedSubmodule A M where
  toFun f := ⟨fun n ↦ (f : ℤ → M) (-n), mem_twoSidedRestrictedSubmodule_neg_comp A M f.2⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ rfl

/-- Unfolding equation for `twoSidedInvolution`. -/
theorem twoSidedInvolution_def (f : twoSidedRestrictedSubmodule A M) :
    twoSidedInvolution A M f =
      ⟨fun n ↦ (f : ℤ → M) (-n), mem_twoSidedRestrictedSubmodule_neg_comp A M f.2⟩ := (rfl)

/-- The `n`-th coefficient of `twoSidedInvolution A M f` is the `(-n)`-th coefficient of `f`. -/
@[simp]
theorem coe_twoSidedInvolution_apply (f : twoSidedRestrictedSubmodule A M) (n : ℤ) :
    (twoSidedInvolution A M f : ℤ → M) n = (f : ℤ → M) (-n) := (rfl)

/-- Applying `twoSidedInvolution A M` twice is the identity. -/
@[simp]
theorem twoSidedInvolution_apply_apply (f : twoSidedRestrictedSubmodule A M) :
    twoSidedInvolution A M (twoSidedInvolution A M f) = f := by
  ext n
  simp

/-- Degree-reversal involutive `A`-linear equivalence on `twoSidedRestrictedSubmodule A M`. -/
def twoSidedInvolutionLinearEquiv :
    twoSidedRestrictedSubmodule A M ≃ₗ[A] twoSidedRestrictedSubmodule A M :=
  LinearEquiv.ofInvolutive (twoSidedInvolution A M) (twoSidedInvolution_apply_apply A M)

/-- Unfolding equation for `twoSidedInvolutionLinearEquiv`. -/
theorem twoSidedInvolutionLinearEquiv_def :
    twoSidedInvolutionLinearEquiv A M =
      LinearEquiv.ofInvolutive (twoSidedInvolution A M) (twoSidedInvolution_apply_apply A M) :=
  (rfl)

/-- Applying `twoSidedInvolutionLinearEquiv A M` coincides with `twoSidedInvolution A M`. -/
@[simp]
theorem twoSidedInvolutionLinearEquiv_apply (f : twoSidedRestrictedSubmodule A M) :
    twoSidedInvolutionLinearEquiv A M f = twoSidedInvolution A M f := (rfl)

/-- `twoSidedInvolutionLinearEquiv A M` is its own inverse. -/
@[simp]
theorem twoSidedInvolutionLinearEquiv_symm :
    (twoSidedInvolutionLinearEquiv A M).symm = twoSidedInvolutionLinearEquiv A M := (rfl)

end InvolutionLinear

section InvolutionMonomial

variable {A : Type*} [Semiring A] [TopologicalSpace A] [ContinuousAdd A] [ContinuousConstSMul A A]

/-- Degree reversal maps the monomial `a · Xⁿ` to `a · X⁻ⁿ`. -/
@[simp]
theorem twoSidedInvolution_twoSidedMonomial (n : ℤ) (a : A) :
    twoSidedInvolution A A (twoSidedMonomial n a) = twoSidedMonomial (-n) a := by
  ext m
  simp only [coe_twoSidedInvolution_apply, coe_twoSidedMonomial, Pi.single_apply, neg_eq_iff_eq_neg]

/-- Degree reversal fixes `1` in `A⟨X, X⁻¹⟩`. -/
@[simp]
theorem twoSidedInvolution_one :
    twoSidedInvolution A A (1 : twoSidedRestrictedSubmodule A A) = 1 := by
  rw [← twoSidedMonomial_zero_one, twoSidedInvolution_twoSidedMonomial, neg_zero,
    twoSidedMonomial_zero_one]

/-- Degree reversal maps `X` to `X⁻¹`. -/
@[simp]
theorem twoSidedInvolution_twoSidedX :
    twoSidedInvolution A A (twoSidedX A) = twoSidedXInv A := by
  rw [twoSidedX_def, twoSidedXInv_def, twoSidedInvolution_twoSidedMonomial]

/-- Degree reversal maps `X⁻¹` to `X`. -/
@[simp]
theorem twoSidedInvolution_twoSidedXInv :
    twoSidedInvolution A A (twoSidedXInv A) = twoSidedX A := by
  rw [twoSidedX_def, twoSidedXInv_def, twoSidedInvolution_twoSidedMonomial, neg_neg]

end InvolutionMonomial

section InvolutionMul

variable {A : Type*} [Ring A] [TopologicalSpace A] [NonarchimedeanRing A]

/-- Degree reversal is multiplicative with respect to discrete additive convolution on
`A⟨X, X⁻¹⟩`. -/
@[simp]
theorem twoSidedInvolution_mul (f g : twoSidedRestrictedSubmodule A A) :
    twoSidedInvolution A A (f * g) = twoSidedInvolution A A f * twoSidedInvolution A A g := by
  ext n
  rw [coe_twoSidedInvolution_apply, coe_mul_twoSidedRestrictedSubmodule,
    coe_mul_twoSidedRestrictedSubmodule, DiscreteConvolution.addRingConvolution_eq_tsum_sub,
    DiscreteConvolution.addRingConvolution_eq_tsum_sub]
  simpa only [coe_twoSidedInvolution_apply, Equiv.neg_apply, sub_eq_add_neg, neg_add,
    neg_neg] using ((Equiv.neg ℤ).tsum_eq fun y ↦ (f : ℤ → A) (-n - y) * (g : ℤ → A) y).symm

end InvolutionMul

section InvolutionAlgEquiv

variable (A : Type*) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [NonarchimedeanRing A] [CompleteSpace A] [T0Space A]

/-- Degree-reversal involutive `A`-algebra automorphism `σ` of `A⟨X, X⁻¹⟩`, sending `(f_n)` to
`(f_{-n})` and `a Xⁿ` to `a X⁻ⁿ`. -/
noncomputable def twoSidedInvolutionAlgEquiv :
    twoSidedRestrictedSubmodule A A ≃ₐ[A] twoSidedRestrictedSubmodule A A :=
  AlgEquiv.ofLinearEquiv (twoSidedInvolutionLinearEquiv A A)
    twoSidedInvolution_one twoSidedInvolution_mul

/-- Unfolding equation for `twoSidedInvolutionAlgEquiv`. -/
theorem twoSidedInvolutionAlgEquiv_def :
    twoSidedInvolutionAlgEquiv A =
      AlgEquiv.ofLinearEquiv (twoSidedInvolutionLinearEquiv A A)
        (by simp) (fun f g ↦ by simp) := (rfl)

variable {A}

/-- The `n`-th coefficient of `twoSidedInvolutionAlgEquiv A f` is the `(-n)`-th coefficient of
`f`. -/
@[simp]
theorem coe_twoSidedInvolutionAlgEquiv_apply (f : twoSidedRestrictedSubmodule A A) (n : ℤ) :
    (twoSidedInvolutionAlgEquiv A f : ℤ → A) n = (f : ℤ → A) (-n) := (rfl)

/-- The underlying `A`-linear equivalence of `twoSidedInvolutionAlgEquiv A` is
`twoSidedInvolutionLinearEquiv A A`. -/
@[simp]
theorem twoSidedInvolutionAlgEquiv_toLinearEquiv :
    (twoSidedInvolutionAlgEquiv A).toLinearEquiv = twoSidedInvolutionLinearEquiv A A := (rfl)

/-- `twoSidedInvolutionAlgEquiv A` is self-inverse. -/
@[simp]
theorem twoSidedInvolutionAlgEquiv_symm :
    (twoSidedInvolutionAlgEquiv A).symm = twoSidedInvolutionAlgEquiv A := by
  ext f n
  rfl

/-- Applying `twoSidedInvolutionAlgEquiv A` twice is the identity. -/
@[simp]
theorem twoSidedInvolutionAlgEquiv_apply_apply (f : twoSidedRestrictedSubmodule A A) :
    twoSidedInvolutionAlgEquiv A (twoSidedInvolutionAlgEquiv A f) = f := by
  ext n
  simp

/-- `twoSidedInvolutionAlgEquiv A` sends the monomial `a · Xⁿ` to `a · X⁻ⁿ`. -/
@[simp]
theorem twoSidedInvolutionAlgEquiv_twoSidedMonomial (n : ℤ) (a : A) :
    twoSidedInvolutionAlgEquiv A (twoSidedMonomial n a) = twoSidedMonomial (-n) a := by
  ext m
  simp only [coe_twoSidedInvolutionAlgEquiv_apply, coe_twoSidedMonomial, Pi.single_apply,
    neg_eq_iff_eq_neg]

/-- `twoSidedInvolutionAlgEquiv A` sends `X` to `X⁻¹`. -/
@[simp]
theorem twoSidedInvolutionAlgEquiv_twoSidedX :
    twoSidedInvolutionAlgEquiv A (twoSidedX A) = twoSidedXInv A :=
  twoSidedInvolutionAlgEquiv_twoSidedMonomial 1 1

/-- `twoSidedInvolutionAlgEquiv A` sends `X⁻¹` to `X`. -/
@[simp]
theorem twoSidedInvolutionAlgEquiv_twoSidedXInv :
    twoSidedInvolutionAlgEquiv A (twoSidedXInv A) = twoSidedX A := by
  simpa only [twoSidedX_def, twoSidedXInv_def, neg_neg] using
    twoSidedInvolutionAlgEquiv_twoSidedMonomial (-1) (1 : A)

end InvolutionAlgEquiv

end TauCeti.Huber

end
