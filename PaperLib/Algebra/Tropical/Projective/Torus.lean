/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.Analysis.Convex.HilbertMetric

/-!
# The Tropical Projective Torus and Tropical Projective Metric

This module develops the real vector-space quotient model of the *tropical projective torus*
$\mathbb{R}^\iota / \mathbb{R}\mathbf{1}$, its hyperplane coordinate identifications, its
max-tropical vector operations and bridge to `MaxTropical (WithBot ℝ)`, the tropical projective
metric $d_{\mathrm{tr}}$ (`tropVecDist`, `tropDist`) and `MetricSpace` instance, and the
exact identification with Hilbert's projective metric on the positive continuous cone
`ContinuousMap.nonnegCone`:

1. **Constant-one line and quotient torus (`TropicalProjectiveTorus`)**:
   `constOneVec`, `constOneLine` ($\mathbb{R}\mathbf{1}$), `mem_constOneLine_iff`,
   `TropicalProjectiveTorus ι` wrapping `(ι → ℝ) ⧸ constOneLine ι` (as a `structure` avoiding
   typeclass diamonds with normed quotient spaces), canonical linear projection `mk`, and linear
   equivalences `hyperplaneEquiv`, `finEquiv`, and `zeroSumEquiv`.
2. **Max-tropical operations and `MaxTropical (WithBot ℝ)` bridge**:
   `tropAdd`, `tropSmul`, `minTropAdd`, `toMaxTropical`, injectivity and homomorphic preservation
   (`toMaxTropical_injective`, `toMaxTropical_tropAdd`, `toMaxTropical_tropSmul`), simultaneous
   shift equivariance, and quotient-invariant tropical spans `tropSpanSet` and `mk_tropComb`.
3. **Tropical metric (`tropVecDist`, `tropDist`), `MetricSpace`, and Hilbert metric bridge**:
   `tropVecDist` and `tropDist` with full metric-space API, `instMetricSpace`, the exact
   identification `hilbertDist_nonnegCone_posExp_eq_tropVecDist` via
   `ContinuousMap.hilbertDist_nonnegCone_eq_osc_log`, and concrete witnesses on `Fin 3`.

## Main declarations

* `PaperLib.TropicalProjective.constOneVec`, `PaperLib.TropicalProjective.constOneLine`,
  `PaperLib.TropicalProjective.mem_constOneLine_iff`,
  `PaperLib.TropicalProjective.TropicalProjectiveTorus`,
  `PaperLib.TropicalProjective.mk`, `PaperLib.TropicalProjective.mk_add_constOne`,
  `PaperLib.TropicalProjective.mk_eq_mk_iff`
* `PaperLib.TropicalProjective.hyperplaneEquiv`, `PaperLib.TropicalProjective.finEquiv`,
  `PaperLib.TropicalProjective.zeroSumEquiv`
* `PaperLib.TropicalProjective.tropAdd`, `PaperLib.TropicalProjective.tropSmul`,
  `PaperLib.TropicalProjective.minTropAdd`, `PaperLib.TropicalProjective.toMaxTropical`,
  `PaperLib.TropicalProjective.toMaxTropical_injective`,
  `PaperLib.TropicalProjective.toMaxTropical_tropAdd`,
  `PaperLib.TropicalProjective.toMaxTropical_tropSmul`,
  `PaperLib.TropicalProjective.tropSpanSet`, `PaperLib.TropicalProjective.mk_tropComb`
* `PaperLib.TropicalProjective.tropVecDist`,
  `PaperLib.TropicalProjective.tropVecDist_eq_zero_iff`,
  `PaperLib.TropicalProjective.tropVecDist_eq_sup'_abs_sub`,
  `PaperLib.TropicalProjective.tropDist`, `PaperLib.TropicalProjective.instMetricSpace`,
  `PaperLib.TropicalProjective.dist_eq_tropDist`,
  `PaperLib.TropicalProjective.hilbertDist_nonnegCone_posExp_eq_tropVecDist`

## References

* M. Develin and B. Sturmfels, *Tropical convexity*, Doc. Math. 9 (2004), 1–27.
* D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry*, AMS GSM 161, 2015.
* M. Joswig, *Essentials of Tropical Combinatorics*, AMS GSM 219, 2021.
-/

public section

namespace PaperLib.TropicalProjective

open scoped PaperLib.TropicalProjective

section ConstOneAndTorus

/-- The constant-one vector `fun _ ↦ 1` in `ι → ℝ`. -/
def constOneVec (ι : Type*) : ι → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `PaperLib.TropicalProjective.constOneVec`. -/
theorem constOneVec_def (ι : Type*) : constOneVec ι = fun _ ↦ 1 := by
  ext i; rfl

/-- Coordinatewise evaluation of `PaperLib.TropicalProjective.constOneVec`. -/
@[simp, grind =]
theorem constOneVec_apply (ι : Type*) (i : ι) : constOneVec ι i = 1 := by
  rw [constOneVec_def]

/-- The real line `ℝ · 1` spanned by `constOneVec ι` in `ι → ℝ`. -/
def constOneLine (ι : Type*) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ {constOneVec ι}

/-- Definitional unfolding of `PaperLib.TropicalProjective.constOneLine`. -/
theorem constOneLine_def (ι : Type*) : constOneLine ι = Submodule.span ℝ {constOneVec ι} := by
  rw [constOneLine]

/-- A vector in `ι → ℝ` lies in `constOneLine ι` iff all its coordinates are equal. -/
@[grind =]
theorem mem_constOneLine_iff {ι : Type*} {v : ι → ℝ} :
    v ∈ constOneLine ι ↔ ∃ c : ℝ, v = fun _ ↦ c := by
  rw [constOneLine_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · ext i; rw [← hc]; simp [constOneVec]
  · ext i; simp [constOneVec, hc]

/-- `constOneVec ι` belongs to `constOneLine ι`. -/
theorem constOneVec_mem_constOneLine (ι : Type*) : constOneVec ι ∈ constOneLine ι :=
  mem_constOneLine_iff.mpr ⟨1, rfl⟩

/-- Any constant vector belongs to `constOneLine ι`. -/
theorem const_mem_constOneLine (ι : Type*) (c : ℝ) : (fun _ : ι ↦ c) ∈ constOneLine ι :=
  mem_constOneLine_iff.mpr ⟨c, rfl⟩

/-- The *tropical projective torus* `ℝ^ι / ℝ · 1`, wrapped as a structure over the submodule
quotient `(ι → ℝ) ⧸ constOneLine ι` to prevent metric/normed quotient diamonds. -/
@[ext]
structure TropicalProjectiveTorus (ι : Type*) where
  /-- The underlying class in `(ι → ℝ) ⧸ constOneLine ι`. -/
  toQuot : (ι → ℝ) ⧸ constOneLine ι

/-- Injectivity of `TropicalProjectiveTorus.toQuot`. -/
theorem toQuot_injective {ι : Type*} :
    Function.Injective (TropicalProjectiveTorus.toQuot :
      TropicalProjectiveTorus ι → (ι → ℝ) ⧸ constOneLine ι) :=
  fun _ _ h ↦ TropicalProjectiveTorus.ext h

/-- Zero element of `TropicalProjectiveTorus ι`, transported from `(ι → ℝ) ⧸ constOneLine ι`. -/
instance instZero (ι : Type*) : Zero (TropicalProjectiveTorus ι) := ⟨⟨0⟩⟩

/-- Inhabited instance on `TropicalProjectiveTorus ι`. -/
instance instInhabited (ι : Type*) : Inhabited (TropicalProjectiveTorus ι) := ⟨0⟩

/-- Addition on `TropicalProjectiveTorus ι`, transported from `(ι → ℝ) ⧸ constOneLine ι`. -/
instance instAdd (ι : Type*) : Add (TropicalProjectiveTorus ι) :=
  ⟨fun x y ↦ ⟨x.toQuot + y.toQuot⟩⟩

/-- Negation on `TropicalProjectiveTorus ι`, transported from `(ι → ℝ) ⧸ constOneLine ι`. -/
instance instNeg (ι : Type*) : Neg (TropicalProjectiveTorus ι) := ⟨fun x ↦ ⟨-x.toQuot⟩⟩

/-- Subtraction on `TropicalProjectiveTorus ι`, transported from `(ι → ℝ) ⧸ constOneLine ι`. -/
instance instSub (ι : Type*) : Sub (TropicalProjectiveTorus ι) :=
  ⟨fun x y ↦ ⟨x.toQuot - y.toQuot⟩⟩

/-- Natural-number scalar multiplication on `TropicalProjectiveTorus ι`. -/
instance instSMulNat (ι : Type*) : SMul ℕ (TropicalProjectiveTorus ι) :=
  ⟨fun n x ↦ ⟨n • x.toQuot⟩⟩

/-- Integer scalar multiplication on `TropicalProjectiveTorus ι`. -/
instance instSMulInt (ι : Type*) : SMul ℤ (TropicalProjectiveTorus ι) :=
  ⟨fun n x ↦ ⟨n • x.toQuot⟩⟩

/-- Real scalar multiplication on `TropicalProjectiveTorus ι`. -/
instance instSMulReal (ι : Type*) : SMul ℝ (TropicalProjectiveTorus ι) :=
  ⟨fun a x ↦ ⟨a • x.toQuot⟩⟩

/-- Additive commutative group structure on `TropicalProjectiveTorus ι`, transported cleanly via
`TropicalProjectiveTorus.toQuot`. -/
instance instAddCommGroup (ι : Type*) : AddCommGroup (TropicalProjectiveTorus ι) :=
  toQuot_injective.addCommGroup TropicalProjectiveTorus.toQuot rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `TropicalProjectiveTorus ι`, transported cleanly via
`TropicalProjectiveTorus.toQuot`. -/
instance instModuleReal (ι : Type*) : Module ℝ (TropicalProjectiveTorus ι) :=
  toQuot_injective.module ℝ
    { toFun := TropicalProjectiveTorus.toQuot, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- `toQuot` maps `0` to `0`. -/
@[simp, grind =]
theorem toQuot_zero (ι : Type*) : (0 : TropicalProjectiveTorus ι).toQuot = 0 := rfl

/-- `toQuot` preserves addition. -/
@[simp, grind =]
theorem toQuot_add {ι : Type*} (x y : TropicalProjectiveTorus ι) :
    (x + y).toQuot = x.toQuot + y.toQuot := rfl

/-- `toQuot` preserves negation. -/
@[simp, grind =]
theorem toQuot_neg {ι : Type*} (x : TropicalProjectiveTorus ι) :
    (-x).toQuot = -x.toQuot := rfl

/-- `toQuot` preserves subtraction. -/
@[simp, grind =]
theorem toQuot_sub {ι : Type*} (x y : TropicalProjectiveTorus ι) :
    (x - y).toQuot = x.toQuot - y.toQuot := rfl

/-- `toQuot` preserves real scalar multiplication. -/
@[simp, grind =]
theorem toQuot_smul {ι : Type*} (a : ℝ) (x : TropicalProjectiveTorus ι) :
    (a • x).toQuot = a • x.toQuot := rfl

/-- Canonical linear projection `(ι → ℝ) →ₗ[ℝ] TropicalProjectiveTorus ι`. -/
def mk {ι : Type*} : (ι → ℝ) →ₗ[ℝ] TropicalProjectiveTorus ι where
  toFun x := ⟨Submodule.Quotient.mk x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `PaperLib.TropicalProjective.mk`. -/
theorem mk_def {ι : Type*} (x : ι → ℝ) : mk x = ⟨Submodule.Quotient.mk x⟩ := by
  simp [mk]; rfl

/-- `PaperLib.TropicalProjective.mk` is surjective onto `TropicalProjectiveTorus ι`. -/
theorem mk_surjective (ι : Type*) :
    Function.Surjective (mk : (ι → ℝ) → TropicalProjectiveTorus ι) :=
  fun ⟨q⟩ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨x, rfl⟩

/-- Induction principle on `TropicalProjectiveTorus ι` along `PaperLib.TropicalProjective.mk`. -/
@[elab_as_elim]
theorem TropicalProjectiveTorus.induction_on {ι : Type*}
    {P : TropicalProjectiveTorus ι → Prop}
    (x : TropicalProjectiveTorus ι) (h : ∀ v : ι → ℝ, P (TropicalProjective.mk v)) : P x := by
  obtain ⟨v, rfl⟩ := mk_surjective ι x
  exact h v

/-- `PaperLib.TropicalProjective.mk` maps `0` to `0`. -/
@[simp]
theorem mk_zero (ι : Type*) : mk (0 : ι → ℝ) = 0 := map_zero mk

/-- `PaperLib.TropicalProjective.mk` preserves addition. -/
@[simp]
theorem mk_add {ι : Type*} (x y : ι → ℝ) : mk (x + y) = mk x + mk y := map_add mk x y

/-- `PaperLib.TropicalProjective.mk` preserves negation. -/
@[simp]
theorem mk_neg {ι : Type*} (x : ι → ℝ) : mk (-x) = -mk x := map_neg mk x

/-- `PaperLib.TropicalProjective.mk` preserves subtraction. -/
@[simp]
theorem mk_sub {ι : Type*} (x y : ι → ℝ) : mk (x - y) = mk x - mk y := map_sub mk x y

/-- Scalar multiplication compatibility of `PaperLib.TropicalProjective.mk` (also simplified by
`map_smul`). -/
theorem mk_smul {ι : Type*} (a : ℝ) (x : ι → ℝ) : mk (a • x) = a • mk x := map_smul mk a x

/-- `PaperLib.TropicalProjective.mk` sends `constOneVec ι` to `0`. -/
@[simp]
theorem mk_constOneVec (ι : Type*) : mk (constOneVec ι) = 0 := by
  apply toQuot_injective
  rw [mk_def, toQuot_zero, Submodule.Quotient.mk_eq_zero]
  exact constOneVec_mem_constOneLine ι

/-- `PaperLib.TropicalProjective.mk` annihilates constant vectors. -/
@[simp]
theorem mk_const (ι : Type*) (c : ℝ) : mk (fun _ : ι ↦ c) = 0 := by
  apply toQuot_injective
  rw [mk_def, toQuot_zero, Submodule.Quotient.mk_eq_zero]
  exact const_mem_constOneLine ι c

/-- Two vectors in `ι → ℝ` represent the same point of `TropicalProjectiveTorus ι` iff they
differ by a constant vector in `constOneLine ι`. -/
@[grind =]
theorem mk_eq_mk_iff {ι : Type*} {x y : ι → ℝ} :
    mk x = mk y ↔ ∃ c : ℝ, x = fun i ↦ y i + c := by
  rw [← toQuot_injective.eq_iff, mk_def, mk_def, Submodule.Quotient.eq,
    mem_constOneLine_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, funext fun i ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, funext fun i ↦ ?_⟩⟩
  · have hi := congrFun hc i
    simp only [Pi.sub_apply] at hi
    linarith
  · simp only [Pi.sub_apply, hc, add_sub_cancel_left]

/-- `mk x` is invariant under shifting all coordinates of `x` by a constant `c : ℝ`. -/
@[simp]
theorem mk_add_constOne {ι : Type*} (x : ι → ℝ) (c : ℝ) : mk (fun i ↦ x i + c) = mk x :=
  mk_eq_mk_iff.mpr ⟨c, rfl⟩

/-- `mk x` is invariant under subtracting a constant `c : ℝ` from all coordinates of `x`. -/
@[simp]
theorem mk_sub_constOne {ι : Type*} (x : ι → ℝ) (c : ℝ) : mk (fun i ↦ x i - c) = mk x := by
  simp [sub_eq_add_neg]

/-- `mk x` is invariant under adding any vector in `constOneLine ι`. -/
theorem mk_add_mem_constOneLine {ι : Type*} (x : ι → ℝ) {v : ι → ℝ} (hv : v ∈ constOneLine ι) :
    mk (x + v) = mk x := by
  obtain ⟨c, rfl⟩ := mem_constOneLine_iff.mp hv
  exact mk_add_constOne x c

end ConstOneAndTorus

section HyperplaneCoordinates

/-- Pointwise additive commutative group structure on `{x : ι → ℝ // x i₀ = 0}`. -/
scoped instance instAddCommGroupHyperplane {ι : Type*} (i₀ : ι) :
    AddCommGroup {x : ι → ℝ // x i₀ = 0} where
  zero := ⟨0, rfl⟩
  add x y := ⟨x.1 + y.1, by simp [x.2, y.2]⟩
  neg x := ⟨-x.1, by simp [x.2]⟩
  sub x y := ⟨x.1 - y.1, by simp [x.2, y.2]⟩
  nsmul n x := ⟨n • x.1, by simp [x.2]⟩
  zsmul z x := ⟨z • x.1, by simp [x.2]⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (zero_smul _ _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_smul _ _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)

/-- Pointwise real vector space structure on `{x : ι → ℝ // x i₀ = 0}`. -/
scoped instance instModuleRealHyperplane {ι : Type*} (i₀ : ι) :
    Module ℝ {x : ι → ℝ // x i₀ = 0} where
  smul c x := ⟨c • x.1, by simp [x.2]⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_smul _ _ _)
  zero_smul _ := Subtype.ext (zero_smul _ _)

/-- Coercion of `0` in `{x : ι → ℝ // x i₀ = 0}` to `ι → ℝ`. -/
@[scoped simp]
theorem coe_zero_hyperplane {ι : Type*} (i₀ : ι) :
    ((0 : {x : ι → ℝ // x i₀ = 0}) : ι → ℝ) = 0 := rfl

/-- Coercion of addition in `{x : ι → ℝ // x i₀ = 0}` to `ι → ℝ`. -/
@[scoped simp]
theorem coe_add_hyperplane {ι : Type*} {i₀ : ι} (x y : {x : ι → ℝ // x i₀ = 0}) :
    ((x + y : {x : ι → ℝ // x i₀ = 0}) : ι → ℝ) = x.1 + y.1 := rfl

/-- Coercion of negation in `{x : ι → ℝ // x i₀ = 0}` to `ι → ℝ`. -/
@[scoped simp]
theorem coe_neg_hyperplane {ι : Type*} {i₀ : ι} (x : {x : ι → ℝ // x i₀ = 0}) :
    ((-x : {x : ι → ℝ // x i₀ = 0}) : ι → ℝ) = -x.1 := rfl

/-- Coercion of subtraction in `{x : ι → ℝ // x i₀ = 0}` to `ι → ℝ`. -/
@[scoped simp]
theorem coe_sub_hyperplane {ι : Type*} {i₀ : ι} (x y : {x : ι → ℝ // x i₀ = 0}) :
    ((x - y : {x : ι → ℝ // x i₀ = 0}) : ι → ℝ) = x.1 - y.1 := rfl

/-- Coercion of scalar multiplication in `{x : ι → ℝ // x i₀ = 0}` to `ι → ℝ`. -/
@[scoped simp]
theorem coe_smul_hyperplane {ι : Type*} {i₀ : ι} (c : ℝ) (x : {x : ι → ℝ // x i₀ = 0}) :
    ((c • x : {x : ι → ℝ // x i₀ = 0}) : ι → ℝ) = c • x.1 := rfl

/-- Coordinate hyperplane equivalence `TropicalProjectiveTorus ι ≃ₗ[ℝ] {x : ι → ℝ // x i₀ = 0}`
normalizing the `i₀`-th coordinate to `0` via `mk x ↦ fun i ↦ x i - x i₀`. -/
def hyperplaneEquiv {ι : Type*} (i₀ : ι) :
    TropicalProjectiveTorus ι ≃ₗ[ℝ] {x : ι → ℝ // x i₀ = 0} where
  toFun q := Quotient.liftOn' q.toQuot
    (fun x ↦ ⟨fun i ↦ x i - x i₀, sub_self (x i₀)⟩)
    (fun a b hab ↦ by
      have hmem : -a + b ∈ constOneLine ι := QuotientAddGroup.leftRel_apply.mp hab
      obtain ⟨c, hc⟩ := mem_constOneLine_iff.mp hmem
      ext i
      have hi := congrFun hc i
      have hi₀ := congrFun hc i₀
      simp only [Pi.add_apply, Pi.neg_apply] at hi hi₀
      linarith)
  invFun y := mk y.1
  left_inv q := q.induction_on fun x ↦ by
    change mk (fun i ↦ x i - x i₀) = mk x
    exact mk_sub_constOne x (x i₀)
  right_inv y := by
    ext i
    change y.1 i - y.1 i₀ = y.1 i
    simp [y.2]
  map_add' p q := p.induction_on fun x ↦ q.induction_on fun y ↦ by
    ext i
    change (x i + y i) - (x i₀ + y i₀) = (x i - x i₀) + (y i - y i₀)
    ring
  map_smul' a p := p.induction_on fun x ↦ by
    ext i
    change (a * x i) - (a * x i₀) = a * (x i - x i₀)
    ring

/-- Forward evaluation of `PaperLib.TropicalProjective.hyperplaneEquiv` on `mk x`. -/
@[simp, grind =]
theorem hyperplaneEquiv_mk {ι : Type*} (i₀ : ι) (x : ι → ℝ) :
    hyperplaneEquiv i₀ (mk x) = ⟨fun i ↦ x i - x i₀, sub_self (x i₀)⟩ := by
  simp [hyperplaneEquiv, mk]; rfl

/-- Inverse evaluation of `PaperLib.TropicalProjective.hyperplaneEquiv`. -/
@[simp, grind =]
theorem hyperplaneEquiv_symm_apply {ι : Type*} (i₀ : ι) (y : {x : ι → ℝ // x i₀ = 0}) :
    (hyperplaneEquiv i₀).symm y = mk y.1 := by
  simp [hyperplaneEquiv]

/-- Linear equivalence `TropicalProjectiveTorus (Fin (n + 1)) ≃ₗ[ℝ] (Fin n → ℝ)` normalizing
coordinate `0` to `0` (`mk x ↦ fun j ↦ x j.succ - x 0`, inverse `y ↦ mk (Fin.cons 0 y)`). -/
def finEquiv (n : ℕ) : TropicalProjectiveTorus (Fin (n + 1)) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun q := Quotient.liftOn' q.toQuot (fun x j ↦ x j.succ - x 0) fun a b hab ↦ by
    have hmem : -a + b ∈ constOneLine (Fin (n + 1)) := QuotientAddGroup.leftRel_apply.mp hab
    obtain ⟨c, hc⟩ := mem_constOneLine_iff.mp hmem
    ext j
    have hj := congrFun hc j.succ
    have h0 := congrFun hc 0
    simp only [Pi.add_apply, Pi.neg_apply] at hj h0
    linarith
  invFun y := mk (Fin.cons (0 : ℝ) y)
  left_inv q := q.induction_on fun x ↦ by
    change mk (Fin.cons (0 : ℝ) fun j ↦ x j.succ - x 0) = mk x
    rw [← mk_sub_constOne x (x 0)]
    congr 1
    ext i
    induction i using Fin.cases with
    | zero => simp
    | succ j => simp
  right_inv y := by
    ext j
    change (Fin.cons (0 : ℝ) y : Fin (n + 1) → ℝ) j.succ -
      (Fin.cons (0 : ℝ) y : Fin (n + 1) → ℝ) 0 = y j
    simp
  map_add' p q := p.induction_on fun x ↦ q.induction_on fun y ↦ by
    ext j
    change (x j.succ + y j.succ) - (x 0 + y 0) = (x j.succ - x 0) + (y j.succ - y 0)
    ring
  map_smul' a p := p.induction_on fun x ↦ by
    ext j
    change (a * x j.succ) - (a * x 0) = a * (x j.succ - x 0)
    ring

/-- Forward evaluation of `PaperLib.TropicalProjective.finEquiv` on `mk x`. -/
@[simp, grind =]
theorem finEquiv_mk (n : ℕ) (x : Fin (n + 1) → ℝ) :
    finEquiv n (mk x) = fun j ↦ x j.succ - x 0 := by
  simp [finEquiv, mk]; rfl

/-- Inverse evaluation of `PaperLib.TropicalProjective.finEquiv`. -/
@[simp, grind =]
theorem finEquiv_symm_apply (n : ℕ) (y : Fin n → ℝ) :
    (finEquiv n).symm y = mk (Fin.cons (0 : ℝ) y) := by
  simp [finEquiv]

section ZeroSum

variable {ι : Type*} [Fintype ι]

/-- Pointwise additive commutative group structure on the zero-sum hyperplane
`{x : ι → ℝ // ∑ i, x i = 0}`. -/
scoped instance instAddCommGroupZeroSum :
    AddCommGroup {x : ι → ℝ // ∑ i, x i = 0} where
  zero := ⟨0, by simp⟩
  add x y := ⟨x.1 + y.1, by simp [Finset.sum_add_distrib, x.2, y.2]⟩
  neg x := ⟨-x.1, by simp [x.2]⟩
  sub x y := ⟨x.1 - y.1, by simp [Finset.sum_sub_distrib, x.2, y.2]⟩
  nsmul n x := ⟨n • x.1, by simp [← Finset.mul_sum, x.2]⟩
  zsmul z x := ⟨z • x.1, by simp [← Finset.mul_sum, x.2]⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (zero_smul _ _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_smul _ _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)

/-- Pointwise real vector space structure on `{x : ι → ℝ // ∑ i, x i = 0}`. -/
scoped instance instModuleRealZeroSum :
    Module ℝ {x : ι → ℝ // ∑ i, x i = 0} where
  smul c x := ⟨c • x.1, by simp [← Finset.mul_sum, x.2]⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_smul _ _ _)
  zero_smul _ := Subtype.ext (zero_smul _ _)

/-- Coercion of `0` in `{x : ι → ℝ // ∑ i, x i = 0}` to `ι → ℝ`. -/
@[scoped simp]
theorem coe_zero_zeroSum : ((0 : {x : ι → ℝ // ∑ i, x i = 0}) : ι → ℝ) = 0 := rfl

/-- Coercion of addition in `{x : ι → ℝ // ∑ i, x i = 0}` to `ι → ℝ`. -/
@[scoped simp]
theorem coe_add_zeroSum (x y : {x : ι → ℝ // ∑ i, x i = 0}) :
    ((x + y : {x : ι → ℝ // ∑ i, x i = 0}) : ι → ℝ) = x.1 + y.1 := rfl

/-- Coercion of negation in `{x : ι → ℝ // ∑ i, x i = 0}` to `ι → ℝ`. -/
@[scoped simp]
theorem coe_neg_zeroSum (x : {x : ι → ℝ // ∑ i, x i = 0}) :
    ((-x : {x : ι → ℝ // ∑ i, x i = 0}) : ι → ℝ) = -x.1 := rfl

/-- Coercion of subtraction in `{x : ι → ℝ // ∑ i, x i = 0}` to `ι → ℝ`. -/
@[scoped simp]
theorem coe_sub_zeroSum (x y : {x : ι → ℝ // ∑ i, x i = 0}) :
    ((x - y : {x : ι → ℝ // ∑ i, x i = 0}) : ι → ℝ) = x.1 - y.1 := rfl

/-- Coercion of scalar multiplication in `{x : ι → ℝ // ∑ i, x i = 0}` to `ι → ℝ`. -/
@[scoped simp]
theorem coe_smul_zeroSum (c : ℝ) (x : {x : ι → ℝ // ∑ i, x i = 0}) :
    ((c • x : {x : ι → ℝ // ∑ i, x i = 0}) : ι → ℝ) = c • x.1 := rfl

/-- Subtracting the coordinate average over a finite nonempty index set `ι` yields a vector
with zero coordinate sum. -/
theorem sum_sub_avg_eq_zero [Nonempty ι] (x : ι → ℝ) :
    ∑ i : ι, (x i - (∑ j : ι, x j) / Fintype.card ι) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hcard, sub_self]

/-- Zero-sum hyperplane equivalence
`TropicalProjectiveTorus ι ≃ₗ[ℝ] {x : ι → ℝ // ∑ i, x i = 0}` for nonempty finite `ι`,
given by subtracting the coordinate average `(∑ j, x j) / Fintype.card ι`. -/
noncomputable def zeroSumEquiv [Nonempty ι] :
    TropicalProjectiveTorus ι ≃ₗ[ℝ] {x : ι → ℝ // ∑ i, x i = 0} where
  toFun q := Quotient.liftOn' q.toQuot
    (fun x ↦ ⟨fun i ↦ x i - (∑ j, x j) / Fintype.card ι, sum_sub_avg_eq_zero x⟩)
    (fun a b hab ↦ by
      have hmem : -a + b ∈ constOneLine ι := QuotientAddGroup.leftRel_apply.mp hab
      obtain ⟨c, hc⟩ := mem_constOneLine_iff.mp hmem
      have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      have hb : b = fun i ↦ a i + c := funext fun i ↦ by
        have hi := congrFun hc i
        simp only [Pi.add_apply, Pi.neg_apply] at hi
        linarith
      ext i
      rw [hb]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard]
      ring)
  invFun y := mk y.1
  left_inv q := q.induction_on fun x ↦ by
    change mk (fun i ↦ x i - (∑ j, x j) / Fintype.card ι) = mk x
    exact mk_sub_constOne x ((∑ j, x j) / Fintype.card ι)
  right_inv y := by
    ext i
    change y.1 i - (∑ j, y.1 j) / Fintype.card ι = y.1 i
    simp [y.2]
  map_add' p q := p.induction_on fun x ↦ q.induction_on fun y ↦ by
    ext i
    change (x i + y i) - (∑ j, (x j + y j)) / Fintype.card ι =
      (x i - (∑ j, x j) / Fintype.card ι) + (y i - (∑ j, y j) / Fintype.card ι)
    simp only [Finset.sum_add_distrib]
    ring
  map_smul' a p := p.induction_on fun x ↦ by
    ext i
    change a * x i - (∑ j, a * x j) / Fintype.card ι =
      a * (x i - (∑ j, x j) / Fintype.card ι)
    simp only [← Finset.mul_sum]
    ring

/-- Forward evaluation of `PaperLib.TropicalProjective.zeroSumEquiv` on `mk x`. -/
@[simp, grind =]
theorem zeroSumEquiv_mk [Nonempty ι] (x : ι → ℝ) :
    zeroSumEquiv (mk x) =
      ⟨fun i ↦ x i - (∑ j, x j) / Fintype.card ι, sum_sub_avg_eq_zero x⟩ := by
  simp [zeroSumEquiv, mk]; rfl

/-- Inverse evaluation of `PaperLib.TropicalProjective.zeroSumEquiv`. -/
@[simp, grind =]
theorem zeroSumEquiv_symm_apply [Nonempty ι] (y : {x : ι → ℝ // ∑ i, x i = 0}) :
    (zeroSumEquiv : TropicalProjectiveTorus ι ≃ₗ[ℝ] {x : ι → ℝ // ∑ i, x i = 0}).symm y =
      mk y.1 := by
  simp [zeroSumEquiv]

end ZeroSum

end HyperplaneCoordinates

section MaxTropicalOps

/-- Coordinatewise max-tropical vector addition `fun i ↦ max (x i) (y i)`. -/
def tropAdd {ι : Type*} (x y : ι → ℝ) : ι → ℝ := fun i ↦ max (x i) (y i)

/-- Definitional unfolding of `PaperLib.TropicalProjective.tropAdd`. -/
theorem tropAdd_def {ι : Type*} (x y : ι → ℝ) : tropAdd x y = fun i ↦ max (x i) (y i) := by
  ext i; rfl

/-- Coordinatewise evaluation of `PaperLib.TropicalProjective.tropAdd`. -/
@[simp, grind =]
theorem tropAdd_apply {ι : Type*} (x y : ι → ℝ) (i : ι) : tropAdd x y i = max (x i) (y i) := by
  rw [tropAdd_def]

/-- Commutativity of `PaperLib.TropicalProjective.tropAdd`. -/
theorem tropAdd_comm {ι : Type*} (x y : ι → ℝ) : tropAdd x y = tropAdd y x :=
  funext fun i ↦ max_comm (x i) (y i)

/-- Associativity of `PaperLib.TropicalProjective.tropAdd`. -/
theorem tropAdd_assoc {ι : Type*} (x y z : ι → ℝ) :
    tropAdd (tropAdd x y) z = tropAdd x (tropAdd y z) :=
  funext fun i ↦ max_assoc (x i) (y i) (z i)

/-- Idempotence of `PaperLib.TropicalProjective.tropAdd`. -/
@[simp]
theorem tropAdd_self {ι : Type*} (x : ι → ℝ) : tropAdd x x = x :=
  funext fun i ↦ max_self (x i)

/-- Coordinatewise max-tropical scalar multiplication `fun i ↦ a + x i`. -/
def tropSmul {ι : Type*} (a : ℝ) (x : ι → ℝ) : ι → ℝ := fun i ↦ a + x i

/-- Definitional unfolding of `PaperLib.TropicalProjective.tropSmul`. -/
theorem tropSmul_def {ι : Type*} (a : ℝ) (x : ι → ℝ) : tropSmul a x = fun i ↦ a + x i := by
  ext i; rfl

/-- Coordinatewise evaluation of `PaperLib.TropicalProjective.tropSmul`. -/
@[simp, grind =]
theorem tropSmul_apply {ι : Type*} (a : ℝ) (x : ι → ℝ) (i : ι) : tropSmul a x i = a + x i := by
  rw [tropSmul_def]

/-- Tropical scalar multiplication by the tropical multiplicative identity `0` is the identity. -/
@[simp]
theorem zero_tropSmul {ι : Type*} (x : ι → ℝ) : tropSmul 0 x = x :=
  funext fun i ↦ zero_add (x i)

/-- Associativity of `PaperLib.TropicalProjective.tropSmul`. -/
theorem add_tropSmul {ι : Type*} (a b : ℝ) (x : ι → ℝ) :
    tropSmul (a + b) x = tropSmul a (tropSmul b x) :=
  funext fun i ↦ add_assoc a b (x i)

/-- Distributivity of `tropSmul` over `tropAdd`. -/
theorem tropSmul_tropAdd {ι : Type*} (a : ℝ) (x y : ι → ℝ) :
    tropSmul a (tropAdd x y) = tropAdd (tropSmul a x) (tropSmul a y) :=
  funext fun i ↦ add_max a (x i) (y i)

/-- Coordinatewise min-tropical vector addition `fun i ↦ min (x i) (y i)`. -/
def minTropAdd {ι : Type*} (x y : ι → ℝ) : ι → ℝ := fun i ↦ min (x i) (y i)

/-- Definitional unfolding of `PaperLib.TropicalProjective.minTropAdd`. -/
theorem minTropAdd_def {ι : Type*} (x y : ι → ℝ) :
    minTropAdd x y = fun i ↦ min (x i) (y i) := by
  ext i; rfl

/-- Coordinatewise evaluation of `PaperLib.TropicalProjective.minTropAdd`. -/
@[simp, grind =]
theorem minTropAdd_apply {ι : Type*} (x y : ι → ℝ) (i : ι) :
    minTropAdd x y i = min (x i) (y i) := by
  rw [minTropAdd_def]

/-- Commutativity of `PaperLib.TropicalProjective.minTropAdd`. -/
theorem minTropAdd_comm {ι : Type*} (x y : ι → ℝ) : minTropAdd x y = minTropAdd y x :=
  funext fun i ↦ min_comm (x i) (y i)

/-- Associativity of `PaperLib.TropicalProjective.minTropAdd`. -/
theorem minTropAdd_assoc {ι : Type*} (x y z : ι → ℝ) :
    minTropAdd (minTropAdd x y) z = minTropAdd x (minTropAdd y z) :=
  funext fun i ↦ min_assoc (x i) (y i) (z i)

/-- Idempotence of `PaperLib.TropicalProjective.minTropAdd`. -/
@[simp]
theorem minTropAdd_self {ι : Type*} (x : ι → ℝ) : minTropAdd x x = x :=
  funext fun i ↦ min_self (x i)

/-- Canonical embedding of `ι → ℝ` into `ι → MaxTropical (WithBot ℝ)`. -/
def toMaxTropical {ι : Type*} (x : ι → ℝ) : ι → MaxTropical (WithBot ℝ) :=
  fun i ↦ MaxTropical.trop (x i : WithBot ℝ)

/-- Definitional unfolding of `PaperLib.TropicalProjective.toMaxTropical`. -/
theorem toMaxTropical_def {ι : Type*} (x : ι → ℝ) :
    toMaxTropical x = fun i ↦ MaxTropical.trop (x i : WithBot ℝ) := by
  ext i; rfl

/-- Coordinatewise evaluation of `PaperLib.TropicalProjective.toMaxTropical`. -/
@[simp, grind =]
theorem toMaxTropical_apply {ι : Type*} (x : ι → ℝ) (i : ι) :
    toMaxTropical x i = MaxTropical.trop (x i : WithBot ℝ) := by
  rw [toMaxTropical_def]

/-- `PaperLib.TropicalProjective.toMaxTropical` is injective. -/
theorem toMaxTropical_injective (ι : Type*) :
    Function.Injective (toMaxTropical : (ι → ℝ) → ι → MaxTropical (WithBot ℝ)) := by
  intro x y h
  ext i
  exact WithBot.coe_inj.mp (MaxTropical.trop_injective (congrFun h i))

/-- `PaperLib.TropicalProjective.toMaxTropical` sends `tropAdd` to pointwise `+` in
`MaxTropical (WithBot ℝ)`. -/
@[simp]
theorem toMaxTropical_tropAdd {ι : Type*} (x y : ι → ℝ) :
    toMaxTropical (tropAdd x y) = toMaxTropical x + toMaxTropical y := by
  ext i
  exact MaxTropical.trop_injective (by simp)

/-- `PaperLib.TropicalProjective.toMaxTropical` sends `tropSmul a x` to pointwise multiplication by
`MaxTropical.trop (a : WithBot ℝ)` in `MaxTropical (WithBot ℝ)`. -/
@[simp]
theorem toMaxTropical_tropSmul {ι : Type*} (a : ℝ) (x : ι → ℝ) :
    toMaxTropical (tropSmul a x) =
      fun i ↦ MaxTropical.trop (a : WithBot ℝ) * toMaxTropical x i := by
  ext i
  exact MaxTropical.trop_injective (by simp [WithBot.coe_add])

/-- Simultaneous constant-shift equivariance of `tropAdd`. -/
@[simp]
theorem tropAdd_add_const {ι : Type*} (x y : ι → ℝ) (c : ℝ) :
    tropAdd (fun i ↦ x i + c) (fun i ↦ y i + c) = fun i ↦ tropAdd x y i + c :=
  funext fun i ↦ max_add_add_right (x i) (y i) c

/-- Constant-shift equivariance of `tropSmul`. -/
@[simp]
theorem tropSmul_add_const {ι : Type*} (a : ℝ) (x : ι → ℝ) (c : ℝ) :
    tropSmul a (fun i ↦ x i + c) = fun i ↦ tropSmul a x i + c :=
  funext fun i ↦ (add_assoc a (x i) c).symm

/-- Simultaneous constant-shift equivariance of `minTropAdd`. -/
@[simp]
theorem minTropAdd_add_const {ι : Type*} (x y : ι → ℝ) (c : ℝ) :
    minTropAdd (fun i ↦ x i + c) (fun i ↦ y i + c) = fun i ↦ minTropAdd x y i + c :=
  funext fun i ↦ min_add_add_right (x i) (y i) c

/-- The tropical line segment (2-generator tropical span) in `TropicalProjectiveTorus ι`
generated by `x` and `y`: all points `mk (tropAdd (tropSmul a x₀) (tropSmul b y₀))` over
representatives `mk x₀ = x`, `mk y₀ = y` and `a, b : ℝ`. -/
def tropSpanSet {ι : Type*} (x y : TropicalProjectiveTorus ι) :
    Set (TropicalProjectiveTorus ι) :=
  {z | ∃ x₀ y₀ : ι → ℝ, mk x₀ = x ∧ mk y₀ = y ∧
    ∃ a b : ℝ, z = mk (tropAdd (tropSmul a x₀) (tropSmul b y₀))}

/-- Definitional unfolding of `PaperLib.TropicalProjective.tropSpanSet`. -/
theorem tropSpanSet_def {ι : Type*} (x y : TropicalProjectiveTorus ι) :
    tropSpanSet x y = {z | ∃ x₀ y₀ : ι → ℝ, mk x₀ = x ∧ mk y₀ = y ∧
      ∃ a b : ℝ, z = mk (tropAdd (tropSmul a x₀) (tropSmul b y₀))} := by
  rw [tropSpanSet]

private lemma tropAdd_tropSmul_add_const {ι : Type*} (a b c₁ c₂ : ℝ) (x₀ y₀ : ι → ℝ) :
    tropAdd (tropSmul a (fun i ↦ x₀ i + c₁)) (tropSmul b (fun i ↦ y₀ i + c₂)) =
      tropAdd (tropSmul (a + c₁) x₀) (tropSmul (b + c₂) y₀) := by
  ext i
  simp [tropAdd, tropSmul, add_left_comm, add_comm]

/-- Representative independence for tropical linear combinations: the set
`{ z | ∃ a b : ℝ, z = mk (tropAdd (tropSmul a x₀) (tropSmul b y₀)) }` depends only on `mk x₀`
and `mk y₀`. -/
theorem mk_tropComb {ι : Type*} {x₀ x₁ y₀ y₁ : ι → ℝ} (hx : mk x₀ = mk x₁) (hy : mk y₀ = mk y₁) :
    {z : TropicalProjectiveTorus ι |
        ∃ a b : ℝ, z = mk (tropAdd (tropSmul a x₀) (tropSmul b y₀))} =
      {z : TropicalProjectiveTorus ι |
        ∃ a b : ℝ, z = mk (tropAdd (tropSmul a x₁) (tropSmul b y₁))} := by
  obtain ⟨c₁, rfl⟩ := mk_eq_mk_iff.mp hx
  obtain ⟨c₂, rfl⟩ := mk_eq_mk_iff.mp hy
  ext z
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a + c₁, b + c₂, by rw [tropAdd_tropSmul_add_const]⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨a - c₁, b - c₂, ?_⟩
    rw [tropAdd_tropSmul_add_const]
    ring_nf

/-- On concrete representatives `mk x₀` and `mk y₀`, `tropSpanSet (mk x₀) (mk y₀)` equals the
set of tropical linear combinations `mk (tropAdd (tropSmul a x₀) (tropSmul b y₀))`. -/
@[simp, grind =]
theorem tropSpanSet_mk {ι : Type*} (x₀ y₀ : ι → ℝ) :
    tropSpanSet (mk x₀) (mk y₀) =
      {z | ∃ a b : ℝ, z = mk (tropAdd (tropSmul a x₀) (tropSmul b y₀))} := by
  ext z
  constructor
  · rintro ⟨x₁, y₁, hx, hy, a, b, rfl⟩
    exact (Set.ext_iff.mp (mk_tropComb hx hy) _).mp ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨x₀, y₀, rfl, rfl, a, b, rfl⟩

/-- Symmetry of `PaperLib.TropicalProjective.tropSpanSet`. -/
theorem tropSpanSet_comm {ι : Type*} (x y : TropicalProjectiveTorus ι) :
    tropSpanSet x y = tropSpanSet y x := by
  refine x.induction_on fun x₀ ↦ y.induction_on fun y₀ ↦ ?_
  ext z
  simp only [tropSpanSet_mk]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨b, a, by rw [tropAdd_comm]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨b, a, by rw [tropAdd_comm]⟩

/-- The tropical span of a point with itself is the singleton `{x}`. -/
@[simp]
theorem tropSpanSet_self {ι : Type*} (x : TropicalProjectiveTorus ι) :
    tropSpanSet x x = {x} := by
  refine x.induction_on fun x₀ ↦ ?_
  ext z
  simp only [tropSpanSet_mk, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, b, rfl⟩
    have heq : tropAdd (tropSmul a x₀) (tropSmul b x₀) = fun i ↦ x₀ i + max a b := by
      ext i
      simp only [tropAdd_apply, tropSmul_apply]
      rw [max_add_add_right, add_comm]
    rw [heq, mk_add_constOne]
  · rintro rfl
    exact ⟨0, 0, by simp⟩

/-- Every endpoint lies in `tropSpanSet x y` when `ι` is finite. -/
theorem left_mem_tropSpanSet {ι : Type*} [Finite ι] (x y : TropicalProjectiveTorus ι) :
    x ∈ tropSpanSet x y := by
  refine x.induction_on fun x₀ ↦ y.induction_on fun y₀ ↦ ?_
  rw [tropSpanSet_mk]
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · refine ⟨0, 0, ?_⟩
    congr 1
    ext i
    exact (hEmpty.false i).elim
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min (fun i ↦ x₀ i - y₀ i)
    refine ⟨0, x₀ i₀ - y₀ i₀, ?_⟩
    congr 1
    ext i
    have hle : (x₀ i₀ - y₀ i₀) + y₀ i ≤ x₀ i := by linarith [hi₀ i]
    simp [tropAdd, tropSmul, hle]

/-- Every right endpoint lies in `tropSpanSet x y` when `ι` is finite. -/
theorem right_mem_tropSpanSet {ι : Type*} [Finite ι] (x y : TropicalProjectiveTorus ι) :
    y ∈ tropSpanSet x y := by
  rw [tropSpanSet_comm]
  exact left_mem_tropSpanSet y x

end MaxTropicalOps

section TropicalMetricAndHilbert

section FiniteNonempty

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The tropical projective distance on representative vectors `x, y : ι → ℝ`:
`d_tr(x, y) = max_i (x_i - y_i) - min_i (x_i - y_i)`. -/
def tropVecDist (x y : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) -
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i)

/-- Definitional unfolding of `PaperLib.TropicalProjective.tropVecDist`. -/
theorem tropVecDist_def (x y : ι → ℝ) :
    tropVecDist x y = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) -
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i) := by
  rw [tropVecDist]

private lemma sup'_neg_eq_neg_inf' (f : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -f i) =
      -Finset.univ.inf' Finset.univ_nonempty f := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i hi ↦ neg_le_neg (Finset.inf'_le f hi)
  · rw [neg_le]
    refine Finset.le_inf' _ _ fun i hi ↦ ?_
    rw [neg_le]
    exact Finset.le_sup' (fun j ↦ -f j) hi

private lemma inf'_neg_eq_neg_sup' (f : ι → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ -f i) =
      -Finset.univ.sup' Finset.univ_nonempty f := by
  have h := sup'_neg_eq_neg_inf' (fun i ↦ -f i)
  simp only [neg_neg] at h
  linarith

private lemma sup'_add_const (f : ι → ℝ) (c : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i + c) =
      Finset.univ.sup' Finset.univ_nonempty f + c := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i hi ↦ by linarith [Finset.le_sup' f hi]
  · rw [le_sub_iff_add_le.symm]
    refine Finset.sup'_le _ _ fun i hi ↦ by linarith [Finset.le_sup' (fun j ↦ f j + c) hi]

private lemma inf'_add_const (f : ι → ℝ) (c : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i + c) =
      Finset.univ.inf' Finset.univ_nonempty f + c := by
  apply le_antisymm
  · rw [sub_le_iff_le_add.symm]
    refine Finset.le_inf' _ _ fun i hi ↦ by linarith [Finset.inf'_le (fun j ↦ f j + c) hi]
  · refine Finset.le_inf' _ _ fun i hi ↦ by linarith [Finset.inf'_le f hi]

/-- Reflexivity of `PaperLib.TropicalProjective.tropVecDist`. -/
@[simp]
theorem tropVecDist_self (x : ι → ℝ) : tropVecDist x x = 0 := by
  simp [tropVecDist]

/-- Symmetry of `PaperLib.TropicalProjective.tropVecDist`. -/
theorem tropVecDist_comm (x y : ι → ℝ) : tropVecDist x y = tropVecDist y x := by
  have hneg : (fun i ↦ y i - x i) = fun i ↦ -(x i - y i) := funext fun i ↦ by ring
  rw [tropVecDist_def, tropVecDist_def, hneg, sup'_neg_eq_neg_inf', inf'_neg_eq_neg_sup']
  ring

/-- Nonnegativity of `PaperLib.TropicalProjective.tropVecDist`. -/
theorem tropVecDist_nonneg (x y : ι → ℝ) : 0 ≤ tropVecDist x y := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hle : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) :=
    (Finset.inf'_le (fun i ↦ x i - y i) (Finset.mem_univ i₀)).trans
      (Finset.le_sup' (fun i ↦ x i - y i) (Finset.mem_univ i₀))
  exact sub_nonneg.mpr hle

/-- Triangle inequality for `PaperLib.TropicalProjective.tropVecDist`. -/
theorem tropVecDist_triangle (x y z : ι → ℝ) :
    tropVecDist x z ≤ tropVecDist x y + tropVecDist y z := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - z i) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) +
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i - z i) := by
    refine Finset.sup'_le _ _ fun i hi ↦ ?_
    calc x i - z i = (x i - y i) + (y i - z i) := by ring
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ x j - y j) +
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ y j - z j) :=
          add_le_add (Finset.le_sup' (fun j ↦ x j - y j) hi)
            (Finset.le_sup' (fun j ↦ y j - z j) hi)
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i) +
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ y i - z i) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - z i) := by
    refine Finset.le_inf' _ _ fun i hi ↦ ?_
    calc Finset.univ.inf' Finset.univ_nonempty (fun j ↦ x j - y j) +
          Finset.univ.inf' Finset.univ_nonempty (fun j ↦ y j - z j)
        ≤ (x i - y i) + (y i - z i) :=
          add_le_add (Finset.inf'_le (fun j ↦ x j - y j) hi)
            (Finset.inf'_le (fun j ↦ y j - z j) hi)
      _ = x i - z i := by ring
  rw [tropVecDist_def, tropVecDist_def, tropVecDist_def]
  linarith

/-- Left constant-shift invariance of `PaperLib.TropicalProjective.tropVecDist`. -/
@[simp]
theorem tropVecDist_add_constOne_left (x y : ι → ℝ) (c : ℝ) :
    tropVecDist (fun i ↦ x i + c) y = tropVecDist x y := by
  have heq : (fun i ↦ (x i + c) - y i) = fun i ↦ (x i - y i) + c := funext fun i ↦ by ring
  rw [tropVecDist_def, tropVecDist_def, heq, sup'_add_const, inf'_add_const]
  ring

/-- Right constant-shift invariance of `PaperLib.TropicalProjective.tropVecDist`. -/
@[simp]
theorem tropVecDist_add_constOne_right (x y : ι → ℝ) (c : ℝ) :
    tropVecDist x (fun i ↦ y i + c) = tropVecDist x y := by
  rw [tropVecDist_comm, tropVecDist_add_constOne_left, tropVecDist_comm]

/-- Left invariance of `tropVecDist` under adding any element of `constOneLine ι`. -/
theorem tropVecDist_add_mem_constOneLine_left {x y v : ι → ℝ} (hv : v ∈ constOneLine ι) :
    tropVecDist (x + v) y = tropVecDist x y := by
  obtain ⟨c, rfl⟩ := mem_constOneLine_iff.mp hv
  exact tropVecDist_add_constOne_left x y c

/-- Right invariance of `tropVecDist` under adding any element of `constOneLine ι`. -/
theorem tropVecDist_add_mem_constOneLine_right {x y v : ι → ℝ} (hv : v ∈ constOneLine ι) :
    tropVecDist x (y + v) = tropVecDist x y := by
  obtain ⟨c, rfl⟩ := mem_constOneLine_iff.mp hv
  exact tropVecDist_add_constOne_right x y c

/-- `tropVecDist x y = 0` iff `x - y` belongs to the constant-one line `constOneLine ι`. -/
@[simp, grind =]
theorem tropVecDist_eq_zero_iff (x y : ι → ℝ) :
    tropVecDist x y = 0 ↔ x - y ∈ constOneLine ι := by
  rw [mem_constOneLine_iff]
  constructor
  · intro h
    let c := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i)
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) = c :=
      sub_eq_zero.mp h
    refine ⟨c, funext fun i ↦ le_antisymm ?_ ?_⟩
    · exact (Finset.le_sup' (fun j ↦ x j - y j) (Finset.mem_univ i)).trans_eq hsup
    · exact Finset.inf'_le (fun j ↦ x j - y j) (Finset.mem_univ i)
  · rintro ⟨c, hc⟩
    have hfun : (fun i ↦ x i - y i) = fun _ ↦ c := funext fun i ↦ congrFun hc i
    simp [tropVecDist_def, hfun]

/-- `tropVecDist x y = 0` iff `mk x = mk y`. -/
theorem tropVecDist_eq_zero_iff_mk_eq (x y : ι → ℝ) :
    tropVecDist x y = 0 ↔ mk x = mk y := by
  rw [tropVecDist_eq_zero_iff, ← toQuot_injective.eq_iff, mk_def, mk_def, Submodule.Quotient.eq]

/-- Translation invariance of `PaperLib.TropicalProjective.tropVecDist`. -/
theorem tropVecDist_add_right (x y z : ι → ℝ) :
    tropVecDist (x + z) (y + z) = tropVecDist x y := by
  have h : (fun i ↦ (x + z) i - (y + z) i) = fun i ↦ x i - y i := funext fun i ↦ by
    simp only [Pi.add_apply]; ring
  rw [tropVecDist_def, tropVecDist_def, h]

/-- Negation invariance of `PaperLib.TropicalProjective.tropVecDist`. -/
theorem tropVecDist_neg (x y : ι → ℝ) : tropVecDist (-x) (-y) = tropVecDist x y := by
  have h : (fun i ↦ (-x) i - (-y) i) = fun i ↦ y i - x i := funext fun i ↦ by
    simp only [Pi.neg_apply]; ring
  rw [tropVecDist_def, h, ← tropVecDist_def, tropVecDist_comm]

/-- Pairwise absolute-difference characterization of `tropVecDist`:
`d_tr(x, y) = max_{i, j} |(x_i - y_i) - (x_j - y_j)|`. -/
theorem tropVecDist_eq_sup'_abs_sub (x y : ι → ℝ) :
    tropVecDist x y = Finset.univ.sup' Finset.univ_nonempty
      (fun p : ι × ι ↦ |(x p.1 - y p.1) - (x p.2 - y p.2)|) := by
  let f : ι → ℝ := fun i ↦ x i - y i
  let M := Finset.univ.sup' Finset.univ_nonempty f
  let m := Finset.univ.inf' Finset.univ_nonempty f
  apply le_antisymm
  · obtain ⟨iMax, _, hiMax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    have hM : f iMax = M :=
      le_antisymm (Finset.le_sup' f (Finset.mem_univ iMax))
        (Finset.sup'_le _ _ fun j hj ↦ hiMax j hj)
    have hm : f iMin = m :=
      le_antisymm (Finset.le_inf' _ _ fun j hj ↦ hiMin j hj)
        (Finset.inf'_le f (Finset.mem_univ iMin))
    have hdiff : 0 ≤ M - m := tropVecDist_nonneg x y
    calc tropVecDist x y = M - m := rfl
      _ = |M - m| := (abs_of_nonneg hdiff).symm
      _ = |f iMax - f iMin| := by rw [hM, hm]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun p : ι × ι ↦ |(x p.1 - y p.1) - (x p.2 - y p.2)|) :=
          Finset.le_sup' (fun p : ι × ι ↦ |(x p.1 - y p.1) - (x p.2 - y p.2)|)
            (Finset.mem_univ (iMax, iMin))
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    have hp1_lo : m ≤ f p.1 := Finset.inf'_le f (Finset.mem_univ p.1)
    have hp1_hi : f p.1 ≤ M := Finset.le_sup' f (Finset.mem_univ p.1)
    have hp2_lo : m ≤ f p.2 := Finset.inf'_le f (Finset.mem_univ p.2)
    have hp2_hi : f p.2 ≤ M := Finset.le_sup' f (Finset.mem_univ p.2)
    rw [abs_le, tropVecDist_def]
    exact ⟨by change -(M - m) ≤ f p.1 - f p.2; linarith,
      by change f p.1 - f p.2 ≤ M - m; linarith⟩

/-- Invariance of `tropVecDist` under shifting arguments by elements of `constOneLine ι`. -/
theorem tropVecDist_eq_of_sub_mem_constOneLine {a₁ b₁ a₂ b₂ : ι → ℝ}
    (ha : a₁ - a₂ ∈ constOneLine ι) (hb : b₁ - b₂ ∈ constOneLine ι) :
    tropVecDist a₁ b₁ = tropVecDist a₂ b₂ := by
  have h₁ : a₁ = a₂ + (a₁ - a₂) := by abel
  have h₂ : b₁ = b₂ + (b₁ - b₂) := by abel
  rw [h₁, h₂, tropVecDist_add_mem_constOneLine_left ha,
    tropVecDist_add_mem_constOneLine_right hb]

/-- The tropical projective metric on `TropicalProjectiveTorus ι`, descended from `tropVecDist`. -/
noncomputable def tropDist (x y : TropicalProjectiveTorus ι) : ℝ :=
  Quotient.liftOn₂' x.toQuot y.toQuot tropVecDist fun a₁ b₁ a₂ b₂ ha hb ↦ by
    have ha_diff : a₁ - a₂ ∈ constOneLine ι := by
      have h' : -a₁ + a₂ ∈ constOneLine ι := QuotientAddGroup.leftRel_apply.mp ha
      simpa [sub_eq_add_neg, add_comm] using (constOneLine ι).neg_mem h'
    have hb_diff : b₁ - b₂ ∈ constOneLine ι := by
      have h' : -b₁ + b₂ ∈ constOneLine ι := QuotientAddGroup.leftRel_apply.mp hb
      simpa [sub_eq_add_neg, add_comm] using (constOneLine ι).neg_mem h'
    exact tropVecDist_eq_of_sub_mem_constOneLine ha_diff hb_diff

/-- Definitional unfolding of `PaperLib.TropicalProjective.tropDist`. -/
theorem tropDist_def (x y : TropicalProjectiveTorus ι) :
    tropDist x y = Quotient.liftOn₂' x.toQuot y.toQuot tropVecDist (fun a₁ b₁ a₂ b₂ ha hb ↦ by
      have ha_diff : a₁ - a₂ ∈ constOneLine ι := by
        have h' : -a₁ + a₂ ∈ constOneLine ι := QuotientAddGroup.leftRel_apply.mp ha
        simpa [sub_eq_add_neg, add_comm] using (constOneLine ι).neg_mem h'
      have hb_diff : b₁ - b₂ ∈ constOneLine ι := by
        have h' : -b₁ + b₂ ∈ constOneLine ι := QuotientAddGroup.leftRel_apply.mp hb
        simpa [sub_eq_add_neg, add_comm] using (constOneLine ι).neg_mem h'
      exact tropVecDist_eq_of_sub_mem_constOneLine ha_diff hb_diff) := by
  rw [tropDist]

/-- Evaluation of `PaperLib.TropicalProjective.tropDist` on `mk x` and `mk y`. -/
@[simp, grind =]
theorem tropDist_mk (x y : ι → ℝ) : tropDist (mk x) (mk y) = tropVecDist x y := by
  rw [tropDist_def, mk_def, mk_def]; rfl

/-- Reflexivity of `PaperLib.TropicalProjective.tropDist`. -/
@[simp]
theorem tropDist_self (x : TropicalProjectiveTorus ι) : tropDist x x = 0 :=
  x.induction_on fun v ↦ tropVecDist_self v

/-- Symmetry of `PaperLib.TropicalProjective.tropDist`. -/
theorem tropDist_comm (x y : TropicalProjectiveTorus ι) : tropDist x y = tropDist y x :=
  x.induction_on fun u ↦ y.induction_on fun v ↦ tropVecDist_comm u v

/-- Nonnegativity of `PaperLib.TropicalProjective.tropDist`. -/
theorem tropDist_nonneg (x y : TropicalProjectiveTorus ι) : 0 ≤ tropDist x y :=
  x.induction_on fun u ↦ y.induction_on fun v ↦ tropVecDist_nonneg u v

/-- Triangle inequality for `PaperLib.TropicalProjective.tropDist`. -/
theorem tropDist_triangle (x y z : TropicalProjectiveTorus ι) :
    tropDist x z ≤ tropDist x y + tropDist y z :=
  x.induction_on fun u ↦ y.induction_on fun v ↦ z.induction_on fun w ↦
    tropVecDist_triangle u v w

/-- Separation of points by `PaperLib.TropicalProjective.tropDist`. -/
theorem eq_of_tropDist_eq_zero {x y : TropicalProjectiveTorus ι} (h : tropDist x y = 0) :
    x = y := by
  obtain ⟨u, rfl⟩ := mk_surjective ι x
  obtain ⟨v, rfl⟩ := mk_surjective ι y
  rw [tropDist_mk, tropVecDist_eq_zero_iff] at h
  apply toQuot_injective
  rw [mk_def, mk_def, Submodule.Quotient.eq]
  exact h

/-- Two points in `TropicalProjectiveTorus ι` have zero `tropDist` iff they are equal. -/
@[simp, grind =]
theorem tropDist_eq_zero_iff {x y : TropicalProjectiveTorus ι} : tropDist x y = 0 ↔ x = y :=
  ⟨eq_of_tropDist_eq_zero, fun h ↦ h ▸ tropDist_self x⟩

/-- Right translation invariance of `PaperLib.TropicalProjective.tropDist`. -/
@[simp]
theorem tropDist_add_right (x y z : TropicalProjectiveTorus ι) :
    tropDist (x + z) (y + z) = tropDist x y := by
  obtain ⟨u, rfl⟩ := mk_surjective ι x
  obtain ⟨v, rfl⟩ := mk_surjective ι y
  obtain ⟨w, rfl⟩ := mk_surjective ι z
  rw [← mk_add, ← mk_add, tropDist_mk, tropDist_mk, tropVecDist_add_right]

/-- Left translation invariance of `PaperLib.TropicalProjective.tropDist`. -/
@[simp]
theorem tropDist_add_left (z x y : TropicalProjectiveTorus ι) :
    tropDist (z + x) (z + y) = tropDist x y := by
  rw [add_comm z x, add_comm z y, tropDist_add_right]

/-- Negation invariance of `PaperLib.TropicalProjective.tropDist`. -/
@[simp]
theorem tropDist_neg (x y : TropicalProjectiveTorus ι) :
    tropDist (-x) (-y) = tropDist x y := by
  obtain ⟨u, rfl⟩ := mk_surjective ι x
  obtain ⟨v, rfl⟩ := mk_surjective ι y
  rw [← mk_neg, ← mk_neg, tropDist_mk, tropDist_mk, tropVecDist_neg]

/-- Canonical `MetricSpace` structure on `TropicalProjectiveTorus ι` induced by `tropDist`. -/
noncomputable instance instMetricSpace : MetricSpace (TropicalProjectiveTorus ι) where
  dist := tropDist
  dist_self := tropDist_self
  dist_comm := tropDist_comm
  dist_triangle := tropDist_triangle
  eq_of_dist_eq_zero := eq_of_tropDist_eq_zero

/-- The metric distance on `TropicalProjectiveTorus ι` coincides with `tropDist`. -/
@[simp, grind =]
theorem dist_eq_tropDist (x y : TropicalProjectiveTorus ι) : dist x y = tropDist x y := rfl

section HilbertBridge

variable [TopologicalSpace ι] [DiscreteTopology ι]

/-- **Hilbert Projective Metric Bridge**: on a finite nonempty discrete space `ι`, Hilbert's
projective metric on `ContinuousMap.nonnegCone ι` between `posExp x` and `posExp y` equals the
tropical vector distance `tropVecDist x y`. -/
theorem hilbertDist_nonnegCone_posExp_eq_tropVecDist (x y : ι → ℝ) :
    (ContinuousMap.nonnegCone ι).hilbertDist
      (ContinuousMap.posExp ⟨x, continuous_of_discreteTopology⟩)
      (ContinuousMap.posExp ⟨y, continuous_of_discreteTopology⟩) = tropVecDist x y := by
  let fx : C(ι, ℝ) := ⟨x, continuous_of_discreteTopology⟩
  let fy : C(ι, ℝ) := ⟨y, continuous_of_discreteTopology⟩
  have hosc := ContinuousMap.hilbertDist_nonnegCone_eq_osc_log
    (ContinuousMap.posExp_mem_posPartSet fx) (ContinuousMap.posExp_mem_posPartSet fy)
  have hlog_fn :
      (ContinuousMap.posLog
        (ContinuousMap.posDiv (ContinuousMap.posExp fx) (ContinuousMap.posExp fy)
          (ContinuousMap.posExp_mem_posPartSet fy))
        (ContinuousMap.posDiv_mem_posPartSet
          (ContinuousMap.posExp_mem_posPartSet fx)
          (ContinuousMap.posExp_mem_posPartSet fy)) : ι → ℝ) =
        fun i ↦ x i - y i := by
    ext i
    simp [fx, fy, ← Real.exp_sub]
  have hsSup : sSup (Set.range (fun i : ι ↦ x i - y i)) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) := by
    refine le_antisymm
      (csSup_le (Set.range_nonempty _) fun _ ⟨i, hi⟩ ↦
        hi ▸ Finset.le_sup' (fun j ↦ x j - y j) (Finset.mem_univ i))
      (Finset.sup'_le _ _ fun i _ ↦
        le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨i, rfl⟩)
  have hsInf : sInf (Set.range (fun i : ι ↦ x i - y i)) =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i) := by
    refine le_antisymm
      (Finset.le_inf' _ _ fun i _ ↦
        csInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨i, rfl⟩)
      (le_csInf (Set.range_nonempty _) fun _ ⟨i, hi⟩ ↦
        hi ▸ Finset.inf'_le (fun j ↦ x j - y j) (Finset.mem_univ i))
  change (ContinuousMap.nonnegCone ι).hilbertDist
    (ContinuousMap.posExp fx) (ContinuousMap.posExp fy) = tropVecDist x y
  rw [hosc, hlog_fn, hsSup, hsInf, tropVecDist_def]

/-- Hilbert's projective metric between `posExp x` and `posExp y` equals
`tropDist (mk x) (mk y)`. -/
theorem hilbertDist_nonnegCone_posExp_eq_tropDist (x y : ι → ℝ) :
    (ContinuousMap.nonnegCone ι).hilbertDist
      (ContinuousMap.posExp ⟨x, continuous_of_discreteTopology⟩)
      (ContinuousMap.posExp ⟨y, continuous_of_discreteTopology⟩) = tropDist (mk x) (mk y) :=
  hilbertDist_nonnegCone_posExp_eq_tropVecDist x y

end HilbertBridge

end FiniteNonempty

end TropicalMetricAndHilbert

section Witnesses

/-- Concrete nontrivial positive-distance witness on `TropicalProjectiveTorus (Fin 3)`:
`mk ![0, 2, 5]` and `mk ![1, 1, 2]` are distinct nonzero points at tropical distance `4`. -/
private theorem tropDist_witness_fin3 :
    mk (![0, 2, 5] : Fin 3 → ℝ) ≠ 0 ∧
      mk (![1, 1, 2] : Fin 3 → ℝ) ≠ 0 ∧
      mk (![0, 2, 5] : Fin 3 → ℝ) ≠ mk (![1, 1, 2] : Fin 3 → ℝ) ∧
      tropDist (mk (![0, 2, 5] : Fin 3 → ℝ)) (mk (![1, 1, 2] : Fin 3 → ℝ)) = 4 := by
  have hx0 : mk (![0, 2, 5] : Fin 3 → ℝ) ≠ 0 := by
    intro h
    rw [← mk_zero (Fin 3), mk_eq_mk_iff] at h
    obtain ⟨c, hc⟩ := h
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp at h0 h1
    linarith
  have hy0 : mk (![1, 1, 2] : Fin 3 → ℝ) ≠ 0 := by
    intro h
    rw [← mk_zero (Fin 3), mk_eq_mk_iff] at h
    obtain ⟨c, hc⟩ := h
    have h0 := congrFun hc 0
    have h2 := congrFun hc 2
    simp at h0 h2
    linarith
  have hxy : mk (![0, 2, 5] : Fin 3 → ℝ) ≠ mk (![1, 1, 2] : Fin 3 → ℝ) := by
    intro h
    rw [mk_eq_mk_iff] at h
    obtain ⟨c, hc⟩ := h
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp at h0 h1
    linarith
  have hdist : tropDist (mk (![0, 2, 5] : Fin 3 → ℝ)) (mk (![1, 1, 2] : Fin 3 → ℝ)) = 4 := by
    rw [tropDist_mk, tropVecDist_def]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 3 ↦ (![0, 2, 5] : Fin 3 → ℝ) i - (![1, 1, 2] : Fin 3 → ℝ) i) = 3 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · fin_cases i <;> norm_num
      · have h2 := Finset.le_sup'
          (fun i : Fin 3 ↦ (![0, 2, 5] : Fin 3 → ℝ) i - (![1, 1, 2] : Fin 3 → ℝ) i)
          (Finset.mem_univ (2 : Fin 3))
        norm_num at h2
        exact h2
    have hinf : Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 3 ↦ (![0, 2, 5] : Fin 3 → ℝ) i - (![1, 1, 2] : Fin 3 → ℝ) i) = -1 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
      · have h0 := Finset.inf'_le
          (fun i : Fin 3 ↦ (![0, 2, 5] : Fin 3 → ℝ) i - (![1, 1, 2] : Fin 3 → ℝ) i)
          (Finset.mem_univ (0 : Fin 3))
        norm_num at h0
        exact h0
      · fin_cases i <;> norm_num
    rw [hsup, hinf]
    norm_num
  exact ⟨hx0, hy0, hxy, hdist⟩

/-- Concrete negative witness on `Fin 3`: `![0, 1, 2]` does not lie in `constOneLine (Fin 3)`. -/
private theorem not_mem_constOneLine_witness : (![0, 1, 2] : Fin 3 → ℝ) ∉ constOneLine (Fin 3) := by
  rw [mem_constOneLine_iff]
  rintro ⟨c, hc⟩
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp at h0 h1
  linarith

/-- Negative well-definedness witness: binary `tropAdd` does not descend to
`TropicalProjectiveTorus (Fin 3)`. -/
theorem exists_mk_tropAdd_ne :
    ∃ x₀ x₁ y₀ : Fin 3 → ℝ, mk x₀ = mk x₁ ∧ mk (tropAdd x₀ y₀) ≠ mk (tropAdd x₁ y₀) := by
  refine ⟨![0, 0, 0], ![2, 2, 2], ![0, 1, 1], ?_, ?_⟩
  · rw [mk_eq_mk_iff]
    exact ⟨-2, funext fun i ↦ by fin_cases i <;> norm_num⟩
  · intro h
    rw [mk_eq_mk_iff] at h
    obtain ⟨c, hc⟩ := h
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [tropAdd] at h0 h1
    linarith

end Witnesses

end PaperLib.TropicalProjective
