module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import TauCeti.Algebra.Star.StarPolynomial

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic

/-!
# Metric Ultraproducts and Ultrapowers of C*-Algebras

This module constructs the metric ultraproduct `∏_𝒰 C_i` and ultrapower `C^𝒰` of unital
C*-algebras along an ultrafilter `𝒰 : Ultrafilter ι` under standard Lean axioms, as the quotient
of the Banach C*-algebra `ℓ^∞(ι, C)` of uniformly norm-bounded families by the closed two-sided
ideal of families whose norm converges to `0` along `𝒰`.

## Main definitions

* `PaperLib.CStarAlgebra.BoundedFamily`: the Banach C*-algebra `ℓ^∞(ι, C)` of uniformly
  norm-bounded families `(x_i)_{i ∈ ι}` with `x_i ∈ C_i`.
* `PaperLib.CStarAlgebra.nullSubmodule`: the closed `ℂ`-submodule (and two-sided `⋆`-ideal) of
  families whose coordinate norms tend to `0` along `𝒰`.
* `PaperLib.CStarAlgebra.Ultraproduct`: the metric C*-algebra ultraproduct
  `BoundedFamily C ⧸ nullSubmodule 𝒰 C`, equipped with its `CStarAlgebra` instance.
* `PaperLib.CStarAlgebra.Ultraproduct.mk`: the surjective unital `⋆`-homomorphism from
  `BoundedFamily C` onto `Ultraproduct 𝒰 C`.
* `PaperLib.CStarAlgebra.Ultrapower`: the metric C*-algebra ultrapower `C^𝒰` for a constant
  family `fun _ : ι ↦ C`.
* `PaperLib.CStarAlgebra.Ultrapower.diag`: the isometric diagonal unital `⋆`-embedding
  `C →⋆ₐ[ℂ] Ultrapower 𝒰 C`.

## Main results

* `PaperLib.CStarAlgebra.Ultraproduct.instCStarAlgebra`: `Ultraproduct 𝒰 C` is a unital
  C*-algebra.
* `PaperLib.CStarAlgebra.Ultraproduct.norm_mk`: `‖mk 𝒰 x‖ = lim_{i → 𝒰} ‖x i‖`.
* `PaperLib.CStarAlgebra.Ultraproduct.tendsto_norm`: `Tendsto (fun i ↦ ‖x i‖) 𝒰 (𝓝 ‖mk 𝒰 x‖)`.
* `PaperLib.CStarAlgebra.Ultraproduct.tendsto_norm_starPolynomial_lift`: evaluation of
  noncommutative `⋆`-polynomials commutes with `Ultraproduct.mk` and takes ultralimits of norms.
* `PaperLib.CStarAlgebra.Ultrapower.diag_injective` and `Ultrapower.norm_diag`: the diagonal
  embedding `C →⋆ₐ[ℂ] Ultrapower 𝒰 C` is isometric and injective.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  Encyclopaedia of Mathematical Sciences **122**, Springer, 2006, §II.8.1.7,
  `ISBN 978-3-540-28486-4`.
* I. Goldbring and T. Sinclair, *On Kirchberg's embedding problem*, J. Funct. Anal. **269**
  (2015), 155--198, `doi:10.1016/j.jfa.2015.02.009`.
-/

public section

namespace PaperLib.CStarAlgebra

open Filter Topology
open scoped ENNReal

universe u

section UltralimitHelpers

variable {ι : Type*}

/-- Every bounded real-valued function converges along an ultrafilter to its `limUnder`. -/
theorem tendsto_ultrafilter_limUnder {f : ι → ℝ} {a b : ℝ} (𝒰 : Ultrafilter ι)
    (hmem : ∀ᶠ i in (𝒰 : Filter ι), f i ∈ Set.Icc a b) :
    Tendsto f (𝒰 : Filter ι) (𝓝 ((𝒰 : Filter ι).limUnder f)) := by
  have hmap : Set.Icc a b ∈ (𝒰.map f : Filter ℝ) := hmem
  obtain ⟨y, _, hy⟩ := isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc (𝒰.map f) hmap
  have hty : Tendsto f (𝒰 : Filter ι) (𝓝 y) := hy
  rwa [hty.limUnder_eq]

/-- If `f i ∈ [a, b]` eventually along `𝒰`, then `limUnder 𝒰 f ∈ [a, b]`. -/
theorem ultrafilter_limUnder_mem_Icc {f : ι → ℝ} {a b : ℝ} (𝒰 : Ultrafilter ι)
    (hmem : ∀ᶠ i in (𝒰 : Filter ι), f i ∈ Set.Icc a b) :
    (𝒰 : Filter ι).limUnder f ∈ Set.Icc a b := by
  have hmap : Set.Icc a b ∈ (𝒰.map f : Filter ℝ) := hmem
  obtain ⟨y, hy_mem, hy⟩ := isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc (𝒰.map f) hmap
  have hty : Tendsto f (𝒰 : Filter ι) (𝓝 y) := hy
  rwa [hty.limUnder_eq]

end UltralimitHelpers

private lemma norm_one_le_one (A : Type*) [CStarAlgebra A] : ‖(1 : A)‖ ≤ 1 := by
  by_cases h0 : ‖(1 : A)‖ = 0
  · linarith
  · have hsq : ‖(1 : A)‖ * ‖(1 : A)‖ = ‖(1 : A)‖ := by
      calc
        ‖(1 : A)‖ * ‖(1 : A)‖ = ‖star (1 : A) * (1 : A)‖ :=
          (CStarRing.norm_star_mul_self (x := (1 : A))).symm
        _ = ‖(1 : A)‖ := by simp
    have h1 : ‖(1 : A)‖ = 1 := mul_left_cancel₀ h0 (hsq.trans (mul_one _).symm)
    linarith

section BoundedFamily

variable {ι : Type*} (C : ι → Type u) [∀ i, CStarAlgebra (C i)]

/-- The Banach C*-algebra `ℓ^∞(ι, C)` of uniformly norm-bounded families `(x_i)_{i ∈ ι}` with
`x_i ∈ C_i`, realized as a structure wrapping `lp C ∞`. -/
@[ext]
structure BoundedFamily where
  /-- Underlying `ℓ^∞` family. -/
  toLp : lp C ∞

namespace BoundedFamily

variable {C}

instance instFunLike : DFunLike (BoundedFamily C) ι C where
  coe x := x.toLp
  coe_injective _ _ h := BoundedFamily.ext (lp.ext h)

/-- Construct a `BoundedFamily` from a function and a uniform norm bound. -/
noncomputable def ofBounded (f : ∀ i, C i) (M : ℝ) (hM : ∀ i, ‖f i‖ ≤ M) : BoundedFamily C where
  toLp := ⟨f, memℓp_infty ⟨M, by rintro _ ⟨i, rfl⟩; exact hM i⟩⟩

@[simp]
theorem ofBounded_apply (f : ∀ i, C i) (M : ℝ) (hM : ∀ i, ‖f i‖ ≤ M) (i : ι) :
    ofBounded f M hM i = f i := by
  unfold ofBounded
  rfl

noncomputable instance instZero : Zero (BoundedFamily C) := ⟨⟨0⟩⟩

noncomputable instance instInhabited : Inhabited (BoundedFamily C) := ⟨0⟩

noncomputable instance instOne : One (BoundedFamily C) :=
  ⟨ofBounded (fun _ ↦ 1) 1 fun i ↦ by
    by_cases h0 : ‖(1 : C i)‖ = 0
    · linarith
    · have hsq : ‖(1 : C i)‖ * ‖(1 : C i)‖ = ‖(1 : C i)‖ := by
        calc
          ‖(1 : C i)‖ * ‖(1 : C i)‖ = ‖star (1 : C i) * (1 : C i)‖ :=
            (CStarRing.norm_star_mul_self (x := (1 : C i))).symm
          _ = ‖(1 : C i)‖ := by simp
      have h1 : ‖(1 : C i)‖ = 1 := mul_left_cancel₀ h0 (hsq.trans (mul_one _).symm)
      linarith⟩

noncomputable instance instAdd : Add (BoundedFamily C) := ⟨fun x y ↦ ⟨x.toLp + y.toLp⟩⟩

noncomputable instance instNeg : Neg (BoundedFamily C) := ⟨fun x ↦ ⟨-x.toLp⟩⟩

noncomputable instance instSub : Sub (BoundedFamily C) := ⟨fun x y ↦ ⟨x.toLp - y.toLp⟩⟩

noncomputable instance instSMulNat : SMul ℕ (BoundedFamily C) := ⟨fun n x ↦ ⟨n • x.toLp⟩⟩

noncomputable instance instSMulInt : SMul ℤ (BoundedFamily C) := ⟨fun n x ↦ ⟨n • x.toLp⟩⟩

noncomputable instance instSMulComplex : SMul ℂ (BoundedFamily C) := ⟨fun c x ↦ ⟨c • x.toLp⟩⟩

@[simp] theorem zero_apply (i : ι) : (0 : BoundedFamily C) i = 0 := by rfl

@[simp] theorem one_apply (i : ι) : (1 : BoundedFamily C) i = 1 := by
  change ofBounded _ _ _ i = 1
  rw [ofBounded_apply]

@[simp] theorem add_apply (x y : BoundedFamily C) (i : ι) : (x + y) i = x i + y i := by rfl

@[simp] theorem neg_apply (x : BoundedFamily C) (i : ι) : (-x) i = -x i := by rfl

@[simp] theorem sub_apply (x y : BoundedFamily C) (i : ι) : (x - y) i = x i - y i := by rfl

@[simp] theorem smul_apply (c : ℂ) (x : BoundedFamily C) (i : ι) : (c • x) i = c • x i := by rfl

noncomputable instance instAddCommGroup : AddCommGroup (BoundedFamily C) where
  add_assoc x y z := BoundedFamily.ext (add_assoc x.toLp y.toLp z.toLp)
  zero_add x := BoundedFamily.ext (zero_add x.toLp)
  add_zero x := BoundedFamily.ext (add_zero x.toLp)
  nsmul n x := n • x
  nsmul_zero x := BoundedFamily.ext (zero_nsmul x.toLp)
  nsmul_succ n x := BoundedFamily.ext (succ_nsmul x.toLp n)
  zsmul n x := n • x
  zsmul_zero' x := BoundedFamily.ext (zero_zsmul x.toLp)
  zsmul_succ' n x := BoundedFamily.ext (SubNegMonoid.zsmul_succ' n x.toLp)
  zsmul_neg' n x := BoundedFamily.ext (SubNegMonoid.zsmul_neg' n x.toLp)
  neg_add_cancel x := BoundedFamily.ext (neg_add_cancel x.toLp)
  sub_eq_add_neg x y := BoundedFamily.ext (sub_eq_add_neg x.toLp y.toLp)
  add_comm x y := BoundedFamily.ext (add_comm x.toLp y.toLp)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BoundedFamily C) where
  __ := instAddCommGroup
  norm x := ‖x.toLp‖
  dist x y := dist x.toLp y.toLp
  edist x y := edist x.toLp y.toLp
  dist_self x := dist_self x.toLp
  dist_comm x y := dist_comm x.toLp y.toLp
  dist_triangle x y z := dist_triangle x.toLp y.toLp z.toLp
  edist_dist x y := edist_dist x.toLp y.toLp
  dist_eq x y := dist_eq_norm_neg_add x.toLp y.toLp
  eq_of_dist_eq_zero h := BoundedFamily.ext (eq_of_dist_eq_zero h)

@[simp]
theorem norm_toLp (x : BoundedFamily C) : ‖x.toLp‖ = ‖x‖ := by rfl

private noncomputable def isometryEquivLp : BoundedFamily C ≃ᵢ lp C ∞ where
  toFun := BoundedFamily.toLp
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

instance instCompleteSpace : CompleteSpace (BoundedFamily C) :=
  isometryEquivLp.completeSpace

/-- Each coordinate norm is bounded by the `ℓ^∞` norm of the family. -/
theorem norm_apply_le (x : BoundedFamily C) (i : ι) : ‖x i‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero x.toLp i

/-- Uniform coordinate bounds give an `ℓ^∞` norm bound. -/
theorem norm_le_of_forall_le {x : BoundedFamily C} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, ‖x i‖ ≤ M) :
    ‖x‖ ≤ M := by
  rw [← norm_toLp]
  exact lp.norm_le_of_forall_le hM h

noncomputable instance instMul : Mul (BoundedFamily C) :=
  ⟨fun x y ↦ ofBounded (fun i ↦ x i * y i) (‖x‖ * ‖y‖) fun i ↦
    (norm_mul_le (x i) (y i)).trans
      (mul_le_mul (norm_apply_le x i) (norm_apply_le y i) (norm_nonneg _) (norm_nonneg _))⟩

noncomputable instance instStar : Star (BoundedFamily C) :=
  ⟨fun x ↦ ofBounded (fun i ↦ star (x i)) ‖x‖ fun i ↦
    (norm_star (x i)).trans_le (norm_apply_le x i)⟩

@[simp] theorem mul_apply (x y : BoundedFamily C) (i : ι) : (x * y) i = x i * y i := by
  change ofBounded _ _ _ i = _
  rw [ofBounded_apply]

@[simp] theorem star_apply (x : BoundedFamily C) (i : ι) : (star x) i = star (x i) := by
  change ofBounded _ _ _ i = _
  rw [ofBounded_apply]

noncomputable instance instRing : Ring (BoundedFamily C) where
  __ := instAddCommGroup
  mul_assoc x y z := DFunLike.ext _ _ fun i ↦ by simp [mul_assoc]
  one_mul x := DFunLike.ext _ _ fun i ↦ by simp
  mul_one x := DFunLike.ext _ _ fun i ↦ by simp
  left_distrib x y z := DFunLike.ext _ _ fun i ↦ by simp [mul_add]
  right_distrib x y z := DFunLike.ext _ _ fun i ↦ by simp [add_mul]
  zero_mul x := DFunLike.ext _ _ fun i ↦ by simp
  mul_zero x := DFunLike.ext _ _ fun i ↦ by simp

noncomputable instance instStarRing : StarRing (BoundedFamily C) where
  star_involutive x := DFunLike.ext _ _ fun i ↦ by simp
  star_mul x y := DFunLike.ext _ _ fun i ↦ by simp
  star_add x y := DFunLike.ext _ _ fun i ↦ by simp

noncomputable instance instAlgebraComplex : Algebra ℂ (BoundedFamily C) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun c ↦ c • (1 : BoundedFamily C)
      map_one' := DFunLike.ext _ _ fun i ↦ by simp
      map_mul' := fun c d ↦ DFunLike.ext _ _ fun i ↦ by
        rw [smul_apply, mul_apply, smul_apply, smul_apply, one_apply,
          Algebra.smul_mul_assoc, one_mul, smul_smul]
      map_zero' := DFunLike.ext _ _ fun i ↦ by simp
      map_add' := fun c d ↦ DFunLike.ext _ _ fun i ↦ by simp [add_smul] }
  commutes' c x := DFunLike.ext _ _ fun i ↦ by
    change (c • (1 : BoundedFamily C) * x) i = (x * (c • (1 : BoundedFamily C))) i
    rw [mul_apply, mul_apply, smul_apply, one_apply, Algebra.smul_mul_assoc, one_mul,
      Algebra.mul_smul_comm, mul_one]
  smul_def' c x := DFunLike.ext _ _ fun i ↦ by
    change (c • x) i = (c • (1 : BoundedFamily C) * x) i
    rw [smul_apply, mul_apply, smul_apply, one_apply, Algebra.smul_mul_assoc, one_mul]

noncomputable instance instStarModuleComplex : StarModule ℂ (BoundedFamily C) where
  star_smul c x := DFunLike.ext _ _ fun i ↦ by simp [star_smul]

noncomputable instance instNormedRing : NormedRing (BoundedFamily C) where
  __ := instNormedAddCommGroup
  __ := instRing
  dist_eq x y := dist_eq_norm_neg_add x.toLp y.toLp
  norm_mul_le x y := norm_le_of_forall_le (by positivity) fun i ↦ by
    rw [mul_apply]
    exact (norm_mul_le (x i) (y i)).trans
      (mul_le_mul (norm_apply_le x i) (norm_apply_le y i) (norm_nonneg _) (norm_nonneg _))

noncomputable instance instNormedAlgebraComplex : NormedAlgebra ℂ (BoundedFamily C) where
  __ := instAlgebraComplex
  norm_smul_le c x := norm_le_of_forall_le (by positivity) fun i ↦ by
    rw [smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_apply_le x i) (norm_nonneg c)

instance instCStarRing : CStarRing (BoundedFamily C) where
  norm_mul_self_le x := by
    have hle : ‖x‖ ≤ Real.sqrt ‖star x * x‖ := by
      refine norm_le_of_forall_le (Real.sqrt_nonneg _) fun i ↦ ?_
      refine Real.le_sqrt_of_sq_le ?_
      calc
        ‖x i‖ ^ 2 = ‖star (x i) * x i‖ := by rw [sq, CStarRing.norm_star_mul_self]
        _ = ‖(star x * x) i‖ := by rw [mul_apply, star_apply]
        _ ≤ ‖star x * x‖ := norm_apply_le (star x * x) i
    calc
      ‖x‖ * ‖x‖ ≤ Real.sqrt ‖star x * x‖ * Real.sqrt ‖star x * x‖ :=
        mul_le_mul hle hle (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖star x * x‖ := Real.mul_self_sqrt (norm_nonneg _)

noncomputable instance instCStarAlgebra : CStarAlgebra (BoundedFamily C) where

/-- Evaluation at coordinate `i` as a unital `⋆`-algebra homomorphism. -/
noncomputable def evalHom (i : ι) : BoundedFamily C →⋆ₐ[ℂ] C i where
  toFun x := x i
  map_one' := one_apply i
  map_mul' x y := mul_apply x y i
  map_zero' := zero_apply i
  map_add' x y := add_apply x y i
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]
  map_star' x := star_apply x i

@[simp]
theorem evalHom_apply (i : ι) (x : BoundedFamily C) : evalHom i x = x i := by
  unfold evalHom
  rfl

/-- Evaluating a `⋆`-polynomial on `BoundedFamily C` evaluates it coordinatewise. -/
theorem starPolynomial_lift_apply {κ : Type*} (x : κ → BoundedFamily C)
    (p : TauCeti.StarPolynomial ℂ κ) (i : ι) :
    TauCeti.StarPolynomial.lift x p i = TauCeti.StarPolynomial.lift (fun k ↦ x k i) p := by
  have hcomp : (evalHom (C := C) i).comp (TauCeti.StarPolynomial.lift x) =
      TauCeti.StarPolynomial.lift (fun k ↦ x k i) := by
    apply TauCeti.StarPolynomial.hom_ext
    intro k
    simp
  exact DFunLike.congr_fun hcomp p

end BoundedFamily

end BoundedFamily

section Ultraproduct

/-- The closed `ℂ`-submodule (and two-sided `⋆`-ideal) of bounded families whose coordinate norms
converge to `0` along the ultrafilter `𝒰`. -/
noncomputable def nullSubmodule {ι : Type*} (𝒰 : Ultrafilter ι) (C : ι → Type u)
    [∀ i, CStarAlgebra (C i)] : Submodule ℂ (BoundedFamily C) where
  carrier := {x : BoundedFamily C | Tendsto (fun i ↦ ‖x i‖) (𝒰 : Filter ι) (𝓝 0)}
  zero_mem' := by
    have h0 : (fun i : ι ↦ ‖(0 : BoundedFamily C) i‖) = fun _ ↦ 0 := by ext i; simp
    change Tendsto (fun i : ι ↦ ‖(0 : BoundedFamily C) i‖) (𝒰 : Filter ι) (𝓝 0)
    rw [h0]
    exact tendsto_const_nhds
  add_mem' {x y} hx hy :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hx.add hy)
      (fun _ ↦ norm_nonneg _) (fun i ↦ by rw [BoundedFamily.add_apply]; exact norm_add_le _ _)
  smul_mem' c {x} hx := by
    have hmul : Tendsto (fun i ↦ ‖c‖ * ‖x i‖) (𝒰 : Filter ι) (𝓝 (‖c‖ * 0)) := hx.const_mul ‖c‖
    simpa [norm_smul] using hmul

variable {ι : Type*} {𝒰 : Ultrafilter ι} {C : ι → Type u} [∀ i, CStarAlgebra (C i)]

/-- Membership in `nullSubmodule 𝒰 C` means `lim_{i → 𝒰} ‖x i‖ = 0`. -/
theorem mem_nullSubmodule_iff {x : BoundedFamily C} :
    x ∈ nullSubmodule 𝒰 C ↔ Tendsto (fun i ↦ ‖x i‖) (𝒰 : Filter ι) (𝓝 0) := by
  unfold nullSubmodule
  rfl

/-- Left ideal closure of `nullSubmodule 𝒰 C`. -/
theorem mul_left_mem_nullSubmodule (x : BoundedFamily C) {y : BoundedFamily C}
    (hy : y ∈ nullSubmodule 𝒰 C) : x * y ∈ nullSubmodule 𝒰 C := by
  rw [mem_nullSubmodule_iff] at hy ⊢
  have hbound : Tendsto (fun i ↦ ‖x‖ * ‖y i‖) (𝒰 : Filter ι) (𝓝 0) := by
    simpa using hy.const_mul ‖x‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  rw [BoundedFamily.mul_apply]
  exact (norm_mul_le (x i) (y i)).trans
    (mul_le_mul_of_nonneg_right (x.norm_apply_le i) (norm_nonneg _))

/-- Right ideal closure of `nullSubmodule 𝒰 C`. -/
theorem mul_right_mem_nullSubmodule {x : BoundedFamily C} (hx : x ∈ nullSubmodule 𝒰 C)
    (y : BoundedFamily C) : x * y ∈ nullSubmodule 𝒰 C := by
  rw [mem_nullSubmodule_iff] at hx ⊢
  have hbound : Tendsto (fun i ↦ ‖x i‖ * ‖y‖) (𝒰 : Filter ι) (𝓝 0) := by
    simpa using hx.mul_const ‖y‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  rw [BoundedFamily.mul_apply]
  exact (norm_mul_le (x i) (y i)).trans
    (mul_le_mul_of_nonneg_left (y.norm_apply_le i) (norm_nonneg _))

/-- Star-invariance of `nullSubmodule 𝒰 C`. -/
theorem star_mem_nullSubmodule {x : BoundedFamily C} (hx : x ∈ nullSubmodule 𝒰 C) :
    star x ∈ nullSubmodule 𝒰 C := by
  rw [mem_nullSubmodule_iff] at hx ⊢
  simpa only [BoundedFamily.star_apply, norm_star] using hx

instance instIsClosedNullSubmodule :
    IsClosed (nullSubmodule 𝒰 C : Set (BoundedFamily C)) := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  rw [SetLike.mem_coe, mem_nullSubmodule_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hy_dist
  rw [SetLike.mem_coe, mem_nullSubmodule_iff] at hy_mem
  have hy_ev : ∀ᶠ i in (𝒰 : Filter ι), dist ‖y i‖ 0 < ε / 2 :=
    Metric.tendsto_nhds.mp hy_mem (ε / 2) (half_pos hε)
  filter_upwards [hy_ev] with i hi
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hi ⊢
  calc
    ‖x i‖ = ‖(x - y) i + y i‖ := by simp
    _ ≤ ‖(x - y) i‖ + ‖y i‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖y i‖ := add_le_add (x - y |>.norm_apply_le i) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hy_dist hi
    _ = ε := add_halves ε

/-- The metric C*-algebra ultraproduct `∏_𝒰 C_i`, realized as the Banach quotient of
`BoundedFamily C` by `nullSubmodule 𝒰 C`. -/
@[ext]
structure Ultraproduct {ι : Type*} (𝒰 : Ultrafilter ι) (C : ι → Type u)
    [∀ i, CStarAlgebra (C i)] where
  /-- Constructor from a quotient coset in `BoundedFamily C ⧸ nullSubmodule 𝒰 C`. -/
  ofQuot ::
  /-- Underlying quotient coset. -/
  quot : BoundedFamily C ⧸ nullSubmodule 𝒰 C

namespace Ultraproduct

noncomputable instance instZero : Zero (Ultraproduct 𝒰 C) := ⟨⟨0⟩⟩

noncomputable instance instInhabited : Inhabited (Ultraproduct 𝒰 C) := ⟨0⟩

noncomputable instance instOne : One (Ultraproduct 𝒰 C) := ⟨⟨Submodule.Quotient.mk 1⟩⟩

noncomputable instance instAdd : Add (Ultraproduct 𝒰 C) := ⟨fun x y ↦ ⟨x.quot + y.quot⟩⟩

noncomputable instance instNeg : Neg (Ultraproduct 𝒰 C) := ⟨fun x ↦ ⟨-x.quot⟩⟩

noncomputable instance instSub : Sub (Ultraproduct 𝒰 C) := ⟨fun x y ↦ ⟨x.quot - y.quot⟩⟩

noncomputable instance instSMulNat : SMul ℕ (Ultraproduct 𝒰 C) := ⟨fun n x ↦ ⟨n • x.quot⟩⟩

noncomputable instance instSMulInt : SMul ℤ (Ultraproduct 𝒰 C) := ⟨fun n x ↦ ⟨n • x.quot⟩⟩

noncomputable instance instSMulComplex : SMul ℂ (Ultraproduct 𝒰 C) := ⟨fun c x ↦ ⟨c • x.quot⟩⟩

noncomputable instance instAddCommGroup : AddCommGroup (Ultraproduct 𝒰 C) where
  add_assoc x y z := Ultraproduct.ext (add_assoc x.quot y.quot z.quot)
  zero_add x := Ultraproduct.ext (zero_add x.quot)
  add_zero x := Ultraproduct.ext (add_zero x.quot)
  nsmul n x := n • x
  nsmul_zero x := Ultraproduct.ext (zero_nsmul x.quot)
  nsmul_succ n x := Ultraproduct.ext (succ_nsmul x.quot n)
  zsmul n x := n • x
  zsmul_zero' x := Ultraproduct.ext (zero_zsmul x.quot)
  zsmul_succ' n x := Ultraproduct.ext (SubNegMonoid.zsmul_succ' n x.quot)
  zsmul_neg' n x := Ultraproduct.ext (SubNegMonoid.zsmul_neg' n x.quot)
  neg_add_cancel x := Ultraproduct.ext (neg_add_cancel x.quot)
  sub_eq_add_neg x y := Ultraproduct.ext (sub_eq_add_neg x.quot y.quot)
  add_comm x y := Ultraproduct.ext (add_comm x.quot y.quot)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (Ultraproduct 𝒰 C) where
  __ := instAddCommGroup
  norm x := ‖x.quot‖
  dist x y := dist x.quot y.quot
  edist x y := edist x.quot y.quot
  dist_self x := dist_self x.quot
  dist_comm x y := dist_comm x.quot y.quot
  dist_triangle x y z := dist_triangle x.quot y.quot z.quot
  edist_dist x y := edist_dist x.quot y.quot
  dist_eq x y := dist_eq_norm_neg_add x.quot y.quot
  eq_of_dist_eq_zero h := Ultraproduct.ext (eq_of_dist_eq_zero h)

private noncomputable def isometryEquivQuot :
    Ultraproduct 𝒰 C ≃ᵢ (BoundedFamily C ⧸ nullSubmodule 𝒰 C) where
  toFun := Ultraproduct.quot
  invFun q := ⟨q⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

instance instCompleteSpace : CompleteSpace (Ultraproduct 𝒰 C) :=
  isometryEquivQuot.completeSpace

noncomputable instance instMul : Mul (Ultraproduct 𝒰 C) :=
  ⟨fun x y ↦
    ⟨Quotient.lift₂ (fun a b : BoundedFamily C ↦
        (Submodule.Quotient.mk (a * b) : BoundedFamily C ⧸ nullSubmodule 𝒰 C))
      (fun x₁ y₁ x₂ y₂ hx hy ↦ by
        rw [Submodule.Quotient.eq]
        have hx' : x₁ - x₂ ∈ nullSubmodule 𝒰 C :=
          (Submodule.quotientRel_def (nullSubmodule 𝒰 C)).mp hx
        have hy' : y₁ - y₂ ∈ nullSubmodule 𝒰 C :=
          (Submodule.quotientRel_def (nullSubmodule 𝒰 C)).mp hy
        have hsplit : x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) := by noncomm_ring
        rw [hsplit]
        exact (nullSubmodule 𝒰 C).add_mem (mul_right_mem_nullSubmodule hx' y₁)
          (mul_left_mem_nullSubmodule x₂ hy'))
      x.quot y.quot⟩⟩

noncomputable instance instStar : Star (Ultraproduct 𝒰 C) :=
  ⟨fun x ↦
    ⟨Quotient.lift (fun a : BoundedFamily C ↦
        (Submodule.Quotient.mk (star a) : BoundedFamily C ⧸ nullSubmodule 𝒰 C))
      (fun x₁ x₂ hx ↦ by
        rw [Submodule.Quotient.eq, ← star_sub]
        exact star_mem_nullSubmodule ((Submodule.quotientRel_def (nullSubmodule 𝒰 C)).mp hx))
      x.quot⟩⟩

private theorem ind {motive : Ultraproduct 𝒰 C → Prop}
    (h : ∀ x : BoundedFamily C, motive ⟨Submodule.Quotient.mk x⟩)
    (u : Ultraproduct 𝒰 C) : motive u := by
  obtain ⟨q⟩ := u
  induction q using Submodule.Quotient.induction_on with
  | H x => exact h x

noncomputable instance instRing : Ring (Ultraproduct 𝒰 C) where
  __ := instAddCommGroup
  mul_assoc x y z := by
    induction x using ind with | h a =>
    induction y using ind with | h b =>
    induction z using ind with | h c =>
    exact Ultraproduct.ext (congrArg Submodule.Quotient.mk (mul_assoc a b c))
  one_mul x := by
    induction x using ind with | h a =>
    exact Ultraproduct.ext (congrArg Submodule.Quotient.mk (one_mul a))
  mul_one x := by
    induction x using ind with | h a =>
    exact Ultraproduct.ext (congrArg Submodule.Quotient.mk (mul_one a))
  left_distrib x y z := by
    induction x using ind with | h a =>
    induction y using ind with | h b =>
    induction z using ind with | h c =>
    exact Ultraproduct.ext (congrArg Submodule.Quotient.mk (mul_add a b c))
  right_distrib x y z := by
    induction x using ind with | h a =>
    induction y using ind with | h b =>
    induction z using ind with | h c =>
    exact Ultraproduct.ext (congrArg Submodule.Quotient.mk (add_mul a b c))
  zero_mul x := by
    induction x using ind with | h a =>
    exact Ultraproduct.ext (congrArg Submodule.Quotient.mk (zero_mul a))
  mul_zero x := by
    induction x using ind with | h a =>
    exact Ultraproduct.ext (congrArg Submodule.Quotient.mk (mul_zero a))

noncomputable instance instStarRing : StarRing (Ultraproduct 𝒰 C) where
  star_involutive x := by
    induction x using ind with | h a =>
    exact Ultraproduct.ext (congrArg Submodule.Quotient.mk (star_star a))
  star_mul x y := by
    induction x using ind with | h a =>
    induction y using ind with | h b =>
    exact Ultraproduct.ext (congrArg Submodule.Quotient.mk (star_mul a b))
  star_add x y := by
    induction x using ind with | h a =>
    induction y using ind with | h b =>
    exact Ultraproduct.ext (congrArg Submodule.Quotient.mk (star_add a b))

noncomputable instance instAlgebraComplex : Algebra ℂ (Ultraproduct 𝒰 C) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun c ↦ c • (1 : Ultraproduct 𝒰 C)
      map_one' := Ultraproduct.ext (one_smul ℂ (Submodule.Quotient.mk (1 : BoundedFamily C)))
      map_mul' := fun c d ↦ Ultraproduct.ext (congrArg Submodule.Quotient.mk
        (DFunLike.ext _ _ fun i ↦ by
          rw [BoundedFamily.smul_apply, BoundedFamily.mul_apply, BoundedFamily.smul_apply,
            BoundedFamily.smul_apply, BoundedFamily.one_apply, Algebra.smul_mul_assoc,
            one_mul, smul_smul]))
      map_zero' := Ultraproduct.ext (zero_smul ℂ (Submodule.Quotient.mk (1 : BoundedFamily C)))
      map_add' := fun c d ↦
        Ultraproduct.ext (add_smul c d (Submodule.Quotient.mk (1 : BoundedFamily C))) }
  commutes' c x := by
    induction x using ind with | h a =>
    exact Ultraproduct.ext (congrArg Submodule.Quotient.mk
      (DFunLike.ext _ _ fun i ↦ by
        rw [BoundedFamily.mul_apply, BoundedFamily.mul_apply, BoundedFamily.smul_apply,
          BoundedFamily.one_apply, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm,
          mul_one]))
  smul_def' c x := by
    induction x using ind with | h a =>
    exact Ultraproduct.ext (congrArg Submodule.Quotient.mk
      (DFunLike.ext _ _ fun i ↦ by
        rw [BoundedFamily.smul_apply, BoundedFamily.mul_apply, BoundedFamily.smul_apply,
          BoundedFamily.one_apply, Algebra.smul_mul_assoc, one_mul]))

noncomputable instance instStarModuleComplex : StarModule ℂ (Ultraproduct 𝒰 C) where
  star_smul c x := by
    induction x using ind with | h a =>
    exact Ultraproduct.ext (congrArg Submodule.Quotient.mk (star_smul c a))

/-- The quotient unital `⋆`-homomorphism `BoundedFamily C →⋆ₐ[ℂ] Ultraproduct 𝒰 C`. -/
noncomputable def mk (𝒰 : Ultrafilter ι) : BoundedFamily C →⋆ₐ[ℂ] Ultraproduct 𝒰 C where
  toFun x := ⟨Submodule.Quotient.mk x⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- `Ultraproduct.mk 𝒰` is surjective. -/
theorem mk_surjective (𝒰 : Ultrafilter ι) :
    Function.Surjective (mk 𝒰 : BoundedFamily C → Ultraproduct 𝒰 C) := fun u ↦ by
  induction u using ind with
  | h x => exact ⟨x, by unfold mk; rfl⟩

/-- `mk 𝒰 x = 0` if and only if `lim_{i → 𝒰} ‖x i‖ = 0`. -/
theorem mk_eq_zero_iff (x : BoundedFamily C) :
    mk 𝒰 x = 0 ↔ Tendsto (fun i ↦ ‖x i‖) (𝒰 : Filter ι) (𝓝 0) := by
  unfold mk
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hq : (Submodule.Quotient.mk x : BoundedFamily C ⧸ nullSubmodule 𝒰 C) = 0 :=
      congrArg Ultraproduct.quot h
    exact mem_nullSubmodule_iff.mp ((Submodule.Quotient.mk_eq_zero (nullSubmodule 𝒰 C)).mp hq)
  · exact Ultraproduct.ext
      ((Submodule.Quotient.mk_eq_zero (nullSubmodule 𝒰 C)).mpr (mem_nullSubmodule_iff.mpr h))

private lemma tendsto_norm_aux (x : BoundedFamily C) :
    Tendsto (fun i ↦ ‖x i‖) (𝒰 : Filter ι) (𝓝 ((𝒰 : Filter ι).limUnder (fun i ↦ ‖x i‖))) :=
  tendsto_ultrafilter_limUnder 𝒰
    (Filter.Eventually.of_forall fun i ↦ ⟨norm_nonneg _, x.norm_apply_le i⟩)

/-- The quotient norm in `Ultraproduct 𝒰 C` equals the ultralimit `lim_{i → 𝒰} ‖x i‖`. -/
theorem norm_mk (x : BoundedFamily C) :
    ‖mk 𝒰 x‖ = (𝒰 : Filter ι).limUnder (fun i ↦ ‖x i‖) := by
  unfold mk
  let L : ℝ := (𝒰 : Filter ι).limUnder (fun i ↦ ‖x i‖)
  have htx : Tendsto (fun i ↦ ‖x i‖) (𝒰 : Filter ι) (𝓝 L) := tendsto_norm_aux x
  have hL_nonneg : 0 ≤ L :=
    (ultrafilter_limUnder_mem_Icc 𝒰
      (Filter.Eventually.of_forall fun i ↦ ⟨norm_nonneg _, x.norm_apply_le i⟩)).1
  change ‖(Submodule.Quotient.mk x : BoundedFamily C ⧸ nullSubmodule 𝒰 C)‖ = L
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    classical
    let U : Set ι := {i : ι | ‖x i‖ < L + ε}
    have hU : U ∈ (𝒰 : Filter ι) :=
      htx.eventually (isOpen_Iio.mem_nhds (lt_add_of_pos_right L hε))
    let y : BoundedFamily C :=
      BoundedFamily.ofBounded (fun i ↦ if i ∈ U then x i else 0) (L + ε) fun i ↦ by
        by_cases hi : i ∈ U
        · simp only [hi, ↓reduceIte]; exact le_of_lt hi
        · simp only [hi, ↓reduceIte, norm_zero]; exact add_nonneg hL_nonneg hε.le
    have hxy : x - y ∈ nullSubmodule 𝒰 C := by
      rw [mem_nullSubmodule_iff]
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hU] with i hi
      simp [y, hi]
    have h0 : (Submodule.Quotient.mk (x - y) : BoundedFamily C ⧸ nullSubmodule 𝒰 C) = 0 :=
      (Submodule.Quotient.mk_eq_zero (nullSubmodule 𝒰 C)).mpr hxy
    have hmk_eq : (Submodule.Quotient.mk x : BoundedFamily C ⧸ nullSubmodule 𝒰 C) =
        Submodule.Quotient.mk y :=
      sub_eq_zero.mp (by simpa only [Submodule.Quotient.mk_sub] using h0)
    rw [hmk_eq]
    exact (Submodule.Quotient.norm_mk_le (nullSubmodule 𝒰 C) y).trans
      (y.norm_le_of_forall_le (add_nonneg hL_nonneg hε.le) fun i ↦ by
        by_cases hi : i ∈ U
        · simp only [y, BoundedFamily.ofBounded_apply, hi, ↓reduceIte]
          exact le_of_lt hi
        · simp only [y, BoundedFamily.ofBounded_apply, hi, ↓reduceIte, norm_zero]
          exact add_nonneg hL_nonneg hε.le)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm, hm_lt⟩ := Submodule.Quotient.norm_mk_lt
      (Submodule.Quotient.mk x : BoundedFamily C ⧸ nullSubmodule 𝒰 C) hε
    have h0 : (Submodule.Quotient.mk (x - m) : BoundedFamily C ⧸ nullSubmodule 𝒰 C) = 0 := by
      rw [Submodule.Quotient.mk_sub, hm, sub_self]
    have hxm : x - m ∈ nullSubmodule 𝒰 C :=
      (Submodule.Quotient.mk_eq_zero (nullSubmodule 𝒰 C)).mp h0
    rw [mem_nullSubmodule_iff] at hxm
    have hrhs : Tendsto (fun i ↦ ‖m‖ + ‖(x - m) i‖) (𝒰 : Filter ι) (𝓝 (‖m‖ + 0)) :=
      tendsto_const_nhds.add hxm
    rw [add_zero] at hrhs
    have hle_m : L ≤ ‖m‖ :=
      le_of_tendsto_of_tendsto htx hrhs (Filter.Eventually.of_forall fun i ↦ by
        calc
          ‖x i‖ = ‖m i + (x - m) i‖ := by simp
          _ ≤ ‖m i‖ + ‖(x - m) i‖ := norm_add_le _ _
          _ ≤ ‖m‖ + ‖(x - m) i‖ := add_le_add (m.norm_apply_le i) le_rfl)
    exact hle_m.trans hm_lt.le

/-- Coordinate norms `‖x i‖` converge along `𝒰` to `‖mk 𝒰 x‖`. -/
theorem tendsto_norm (x : BoundedFamily C) :
    Tendsto (fun i ↦ ‖x i‖) (𝒰 : Filter ι) (𝓝 ‖mk 𝒰 x‖) := by
  rw [norm_mk]
  exact tendsto_norm_aux x

noncomputable instance instNormedRing : NormedRing (Ultraproduct 𝒰 C) where
  __ := instNormedAddCommGroup
  __ := instRing
  dist_eq x y := dist_eq_norm_neg_add x.quot y.quot
  norm_mul_le x y := by
    obtain ⟨a, rfl⟩ := mk_surjective 𝒰 x
    obtain ⟨b, rfl⟩ := mk_surjective 𝒰 y
    rw [← map_mul]
    exact le_of_tendsto_of_tendsto (tendsto_norm (a * b))
      ((tendsto_norm a).mul (tendsto_norm b))
      (Filter.Eventually.of_forall fun i ↦ by
        dsimp only
        rw [BoundedFamily.mul_apply]
        exact norm_mul_le (a i) (b i))

noncomputable instance instNormedAlgebraComplex : NormedAlgebra ℂ (Ultraproduct 𝒰 C) where
  __ := instAlgebraComplex
  norm_smul_le c x := by
    obtain ⟨a, rfl⟩ := mk_surjective 𝒰 x
    have hsmul : c • mk 𝒰 a = mk 𝒰 (c • a) := (map_smul (mk 𝒰) c a).symm
    rw [hsmul]
    exact le_of_tendsto_of_tendsto (tendsto_norm (c • a))
      ((tendsto_norm a).const_mul ‖c‖)
      (Filter.Eventually.of_forall fun i ↦ by
        dsimp only
        rw [BoundedFamily.smul_apply]
        exact (norm_smul c (a i)).le)

instance instCStarRing : CStarRing (Ultraproduct 𝒰 C) where
  norm_mul_self_le x := by
    obtain ⟨a, rfl⟩ := mk_surjective 𝒰 x
    rw [← map_star, ← map_mul]
    refine le_of_tendsto_of_tendsto ((tendsto_norm a).mul (tendsto_norm a))
      (tendsto_norm (star a * a)) (Filter.Eventually.of_forall fun i ↦ ?_)
    dsimp only
    rw [BoundedFamily.mul_apply, BoundedFamily.star_apply]
    exact (CStarRing.norm_star_mul_self (x := a i)).symm.le

noncomputable instance instCStarAlgebra : CStarAlgebra (Ultraproduct 𝒰 C) where

/-- Evaluation of a `⋆`-polynomial on cosets `mk 𝒰 (x k)` has norm equal to the ultralimit of
the coordinate `⋆`-polynomial norms. -/
theorem tendsto_norm_starPolynomial_lift {κ : Type*} (x : κ → BoundedFamily C)
    (p : TauCeti.StarPolynomial ℂ κ) :
    Tendsto (fun i ↦ ‖TauCeti.StarPolynomial.lift (fun k ↦ x k i) p‖) (𝒰 : Filter ι)
      (𝓝 ‖TauCeti.StarPolynomial.lift (fun k ↦ mk 𝒰 (x k)) p‖) := by
  have hcomp : (mk 𝒰).comp (TauCeti.StarPolynomial.lift x) =
      TauCeti.StarPolynomial.lift (fun k ↦ mk 𝒰 (x k)) := by
    apply TauCeti.StarPolynomial.hom_ext
    intro k
    simp
  have hmk : TauCeti.StarPolynomial.lift (fun k ↦ mk 𝒰 (x k)) p =
      mk 𝒰 (TauCeti.StarPolynomial.lift x p) :=
    (DFunLike.congr_fun hcomp p).symm
  rw [hmk]
  simpa only [BoundedFamily.starPolynomial_lift_apply] using
    tendsto_norm (TauCeti.StarPolynomial.lift x p)

end Ultraproduct

/-- The metric C*-algebra ultrapower `A^𝒰` along an ultrafilter `𝒰 : Ultrafilter ι`. -/
abbrev Ultrapower (𝒰 : Ultrafilter ι) (A : Type u) [CStarAlgebra A] :=
  Ultraproduct 𝒰 (fun _ : ι ↦ A)

namespace Ultrapower

/-- Constant bounded family `(a)_{i ∈ ι}` in `BoundedFamily (fun _ : ι ↦ A)`. -/
noncomputable def constFamily {A : Type u} [CStarAlgebra A] (a : A) :
    BoundedFamily (fun _ : ι ↦ A) :=
  BoundedFamily.ofBounded (fun _ ↦ a) ‖a‖ fun _ ↦ le_rfl

@[simp]
theorem constFamily_apply {A : Type u} [CStarAlgebra A] (a : A) (i : ι) :
    constFamily (ι := ι) a i = a := by
  unfold constFamily
  exact BoundedFamily.ofBounded_apply _ _ _ i

/-- The diagonal unital `⋆`-embedding `A →⋆ₐ[ℂ] Ultrapower 𝒰 A` sending `a` to `(a)_𝒰`. -/
noncomputable def diag (𝒰 : Ultrafilter ι) (A : Type u) [CStarAlgebra A] :
    A →⋆ₐ[ℂ] Ultrapower 𝒰 A where
  toFun a := Ultraproduct.mk 𝒰 (constFamily a)
  map_one' := by
    rw [← map_one (Ultraproduct.mk 𝒰)]
    exact congrArg (Ultraproduct.mk 𝒰) (DFunLike.ext _ _ fun i ↦ by simp)
  map_mul' a b := by
    rw [← map_mul]
    exact congrArg (Ultraproduct.mk 𝒰) (DFunLike.ext _ _ fun i ↦ by simp)
  map_zero' := by
    rw [← map_zero (Ultraproduct.mk 𝒰)]
    exact congrArg (Ultraproduct.mk 𝒰) (DFunLike.ext _ _ fun i ↦ by simp)
  map_add' a b := by
    rw [← map_add]
    exact congrArg (Ultraproduct.mk 𝒰) (DFunLike.ext _ _ fun i ↦ by simp)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    calc
      Ultraproduct.mk 𝒰 (constFamily (c • (1 : A)))
          = Ultraproduct.mk 𝒰 (c • (1 : BoundedFamily (fun _ : ι ↦ A))) :=
            congrArg (Ultraproduct.mk 𝒰) (DFunLike.ext _ _ fun _ ↦ rfl)
      _ = c • 1 := by rw [map_smul, map_one]
  map_star' a := by
    rw [← map_star]
    exact congrArg (Ultraproduct.mk 𝒰) (DFunLike.ext _ _ fun i ↦ by simp)

/-- The diagonal embedding `Ultrapower.diag` is isometric. -/
@[simp]
theorem norm_diag {A : Type u} [CStarAlgebra A] (𝒰 : Ultrafilter ι) (a : A) :
    ‖diag 𝒰 A a‖ = ‖a‖ := by
  unfold diag
  have ht : Tendsto (fun _ : ι ↦ ‖a‖) (𝒰 : Filter ι)
      (𝓝 ‖Ultraproduct.mk 𝒰 (constFamily (ι := ι) a)‖) := by
    simpa only [constFamily_apply] using Ultraproduct.tendsto_norm (𝒰 := 𝒰) (constFamily a)
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The diagonal embedding `Ultrapower.diag` is injective. -/
theorem diag_injective {A : Type u} [CStarAlgebra A] (𝒰 : Ultrafilter ι) :
    Function.Injective (diag 𝒰 A) := fun a b h ↦ by
  have hsub : ‖diag 𝒰 A (a - b)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
  rw [norm_diag] at hsub
  exact sub_eq_zero.mp (norm_eq_zero.mp hsub)

instance instNontrivial {A : Type u} [CStarAlgebra A] [Nontrivial A] :
    Nontrivial (Ultrapower 𝒰 A) :=
  (diag_injective 𝒰).nontrivial

end Ultrapower

end Ultraproduct

section Examples

-- Non-degenerate witness verification on the ultrapower of `ℂ × ℂ`.
private example (𝒰 : Ultrafilter ℕ) : Nontrivial (Ultrapower 𝒰 (ℂ × ℂ)) := inferInstance

end Examples

end PaperLib.CStarAlgebra
