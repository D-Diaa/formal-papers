/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.KreinSpace.Basic

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Norm-Independent `ℓ²`-Power Kreĭn Spaces and Unconditional Operator Sums

Theory of infinite `ℓ²`-power Kreĭn spaces `KreinSpace.KreinPow ι H` over arbitrary index sets `ι`
without fixing a distinguished Hilbert norm on `H`, together with coordinate embeddings, column
and row operator synthesis criteria, Rademacher hypercube averaging Bessel bounds, and uniform
boundedness of finite partial sums of unconditionally convergent operator families. All results
are proved under standard Lean axioms.

## Main declarations

* `KreinSpace.IsSquareSummable`, `KreinSpace.isSquareSummable_iff_forall`: norm-independent
  square-summability of families `x : ι → H` in a complex Kreĭn space.
* `KreinSpace.KreinPow`, `KreinSpace.AssocHilbert.powEquiv`, `KreinSpace.AssocHilbert.pow`:
  the `ℓ²`-power Kreĭn space `KreinPow ι H`, its continuous linear equivalences onto
  `lp (fun _ : ι ↦ A.Carrier) 2` for every `A : AssocHilbert H`, its indefinite inner product
  `∑' i, kreinInner (x i) (y i)`, and its lifted associated Hilbert structures `A.pow`.
* `KreinSpace.KreinPow.single`, `KreinSpace.KreinPow.eval`, `KreinSpace.KreinPow.hasSum_single`:
  coordinate embeddings, coordinate evaluations, and unconditional Moore–Smith coordinate
  expansions without decidable equality assumptions on `ι`.
* `KreinSpace.AssocHilbert.hilbertAdjoint`, `KreinSpace.KreinPow.liftCol`,
  `lp.exists_clm_hasSum_iff_adjoint_bessel`,
  `KreinSpace.KreinPow.exists_clm_hasSum_iff_adjoint_bessel`,
  `KreinSpace.KreinPow.exists_clm_hasSum_iff_hilbertAdjoint_bessel`: column synthesis and adjoint
  Bessel characterizations of bounded row synthesis operators on Hilbert `lp` sums and `KreinPow`.
* `InnerProductSpace.sum_bool_norm_sum_sign_smul_sq`,
  `InnerProductSpace.summable_norm_sq_of_norm_sum_le`,
  `KreinSpace.AssocHilbert.summable_norm_sq_of_opNorm_sum_le`,
  `KreinSpace.AssocHilbert.summable_adjoint_norm_sq_of_opNorm_sum_le`: Rademacher hypercube
  averaging identity and Bessel bounds for operator families with uniformly bounded partial sums.
* `HasSum.exists_norm_finset_sum_le`, `ContinuousLinearMap.exists_norm_finset_sum_le_of_hasSum`,
  `KreinSpace.AssocHilbert.exists_opNorm_finset_sum_le_of_hasSum`: boundedness of finite partial
  sums of Moore–Smith convergent series and Banach–Steinhaus uniform partial-sum bounds.
-/

public section

open Filter Topology
open scoped InnerProductSpace ENNReal

namespace PaperLib

open scoped KreinSpace

universe u v w

private lemma lp_norm_sq_eq_tsum {ι : Type v} {G : ι → Type u} [∀ i, NormedAddCommGroup (G i)]
    (f : lp G 2) : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hp2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hr := lp.norm_rpow_eq_tsum hp f
  rw [hp2, Real.rpow_two] at hr
  exact hr.trans (tsum_congr fun _ ↦ by rw [Real.rpow_two])

private lemma memℓp_two_iff_summable_sq {ι : Type v} {G : ι → Type u}
    [∀ i, NormedAddCommGroup (G i)] {f : ∀ i, G i} :
    Memℓp f 2 ↔ Summable (fun i ↦ ‖f i‖ ^ 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hp2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [memℓp_gen_iff hp]
  exact eq_iff_iff.mp (congrArg Summable (funext fun _ ↦ by rw [hp2, Real.rpow_two]))

namespace KreinSpace

/-! ### Norm-independent square-summability -/

section SquareSummable

variable {ι : Type v} {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
  [KreinSpace H]

/-- A family `x : ι → H` in a complex Kreĭn space is square-summable if `∑' i, A.norm (x i) ^ 2`
converges for some (equivalently, every) associated Hilbert structure `A : AssocHilbert H`. -/
def IsSquareSummable (x : ι → H) : Prop :=
  ∃ A : AssocHilbert H, Summable (fun i ↦ A.norm (x i) ^ 2)

theorem isSquareSummable_def (x : ι → H) :
    IsSquareSummable x = (∃ A : AssocHilbert H, Summable (fun i ↦ A.norm (x i) ^ 2)) := by rfl

@[grind =] theorem isSquareSummable_iff {x : ι → H} :
    IsSquareSummable x ↔ ∃ A : AssocHilbert H, Summable (fun i ↦ A.norm (x i) ^ 2) := by rfl

/-- Square-summability holds for one associated Hilbert structure iff it holds for all. -/
theorem isSquareSummable_iff_forall {x : ι → H} :
    IsSquareSummable x ↔ ∀ A : AssocHilbert H, Summable (fun i ↦ A.norm (x i) ^ 2) :=
  ⟨fun ⟨B, hB⟩ A ↦ (summable_norm_sq_iff B A x).mp hB,
    fun h ↦ let ⟨A⟩ := nonempty_assocHilbert H; ⟨A, h A⟩⟩

/-- Equivalence between `Memℓp (fun i ↦ A.toCarrier (x i)) 2` and `IsSquareSummable x`. -/
theorem AssocHilbert.memℓp_toCarrier_iff (A : AssocHilbert H) {x : ι → H} :
    Memℓp (fun i ↦ A.toCarrier (x i)) 2 ↔ IsSquareSummable x := by
  rw [memℓp_two_iff_summable_sq, isSquareSummable_iff_forall]
  have hnorm (i : ι) : ‖A.toCarrier (x i)‖ = A.norm (x i) := (A.norm_def (x i)).symm
  simp_rw [hnorm]
  exact ⟨fun h B ↦ (summable_norm_sq_iff A B x).mp h, fun h ↦ h A⟩

namespace IsSquareSummable

/-- The zero family is square-summable. -/
theorem zero : IsSquareSummable (0 : ι → H) :=
  let ⟨A⟩ := nonempty_assocHilbert H; ⟨A, by simp⟩

/-- The constant zero function is square-summable. -/
theorem zero_fun : IsSquareSummable (fun _ : ι ↦ (0 : H)) := zero

/-- Square-summable families are closed under pointwise addition. -/
theorem add {x y : ι → H} (hx : IsSquareSummable x) (hy : IsSquareSummable y) :
    IsSquareSummable (x + y) := by
  obtain ⟨A⟩ := nonempty_assocHilbert H
  have hxA := isSquareSummable_iff_forall.mp hx A
  have hyA := isSquareSummable_iff_forall.mp hy A
  refine ⟨A, Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
    ((hxA.mul_left 2).add (hyA.mul_left 2))⟩
  change A.norm (x i + y i) ^ 2 ≤ 2 * A.norm (x i) ^ 2 + 2 * A.norm (y i) ^ 2
  have hsq := pow_le_pow_left₀ (A.norm_nonneg _) (A.norm_add_le (x i) (y i)) 2
  nlinarith [sq_nonneg (A.norm (x i) - A.norm (y i))]

/-- Square-summable families are closed under pointwise negation. -/
theorem neg {x : ι → H} (hx : IsSquareSummable x) : IsSquareSummable (-x) :=
  let ⟨A, hA⟩ := hx; ⟨A, by simpa using hA⟩

/-- Square-summable families are closed under pointwise subtraction. -/
theorem sub {x y : ι → H} (hx : IsSquareSummable x) (hy : IsSquareSummable y) :
    IsSquareSummable (x - y) := sub_eq_add_neg x y ▸ hx.add hy.neg

/-- Square-summable families are closed under complex scalar multiplication. -/
theorem smul (c : ℂ) {x : ι → H} (hx : IsSquareSummable x) : IsSquareSummable (c • x) := by
  obtain ⟨A, hA⟩ := hx
  have hrew : (fun i ↦ A.norm (c • x i) ^ 2) = fun i ↦ ‖c‖ ^ 2 * A.norm (x i) ^ 2 :=
    funext fun i ↦ by rw [A.norm_smul, mul_pow]
  exact ⟨A, by change Summable (fun i ↦ A.norm (c • x i) ^ 2); rw [hrew]; exact hA.mul_left _⟩

/-- Square-summable families are closed under finite sums. -/
theorem sum {κ : Type*} (s : Finset κ) {f : κ → ι → H}
    (hf : ∀ k ∈ s, IsSquareSummable (f k)) :
    IsSquareSummable (fun i ↦ ∑ k ∈ s, f k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_fun (ι := ι) (H := H))
  | insert a s ha ih =>
    have hsum : (fun i ↦ ∑ k ∈ insert a s, f k i) = f a + fun i ↦ ∑ k ∈ s, f k i :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

end IsSquareSummable

end SquareSummable

/-! ### The `ℓ²`-power carrier `KreinPow ι H` and algebraic structure -/

/-- The norm-independent `ℓ²`-power space of a complex Kreĭn space `H` over an index type `ι`,
consisting of all families `x : ι → H` satisfying `IsSquareSummable x`. -/
structure KreinPow (ι : Type v) (H : Type u) [AddCommGroup H] [Module ℂ H]
    [TopologicalSpace H] [KreinSpace H] where
  /-- The underlying coordinate family `ι → H`. -/
  val : ι → H
  /-- Proof that the coordinate family is square-summable in associated Hilbert norms. -/
  prop : IsSquareSummable val

namespace KreinPow
section Algebra

variable {ι : Type v} {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
  [KreinSpace H]

/-- Coordinate evaluation coercion on `KreinPow ι H`. -/
instance instFunLike : FunLike (KreinPow ι H) ι H where
  coe x := x.val
  coe_injective x y h := by cases x; cases y; congr

@[simp, grind =] theorem val_eq_coe (x : KreinPow ι H) : x.val = ⇑x := by rfl

@[simp, grind =] theorem mk_apply (v : ι → H) (hv : IsSquareSummable v) (i : ι) :
    (⟨v, hv⟩ : KreinPow ι H) i = v i := by rfl

/-- Coordinatewise extensionality on `KreinPow ι H`. -/
@[ext] theorem ext {x y : KreinPow ι H} (h : ∀ i, x i = y i) : x = y := DFunLike.ext x y h

/-- Every element of `KreinPow ι H` has square-summable coordinates. -/
theorem isSquareSummable (x : KreinPow ι H) : IsSquareSummable (fun i ↦ x i) := x.prop

/-- Squared coordinate norms of `x : KreinPow ι H` are summable in every `A : AssocHilbert H`. -/
theorem summable_norm_sq (A : AssocHilbert H) (x : KreinPow ι H) :
    Summable (fun i ↦ A.norm (x i) ^ 2) := isSquareSummable_iff_forall.mp x.prop A

/-- Zero vector in `KreinPow ι H`. -/
instance instZero : Zero (KreinPow ι H) := ⟨⟨0, IsSquareSummable.zero⟩⟩

/-- Pointwise addition on `KreinPow ι H`. -/
instance instAdd : Add (KreinPow ι H) := ⟨fun x y ↦ ⟨x.val + y.val, x.prop.add y.prop⟩⟩

/-- Pointwise negation on `KreinPow ι H`. -/
instance instNeg : Neg (KreinPow ι H) := ⟨fun x ↦ ⟨-x.val, x.prop.neg⟩⟩

/-- Pointwise subtraction on `KreinPow ι H`. -/
instance instSub : Sub (KreinPow ι H) := ⟨fun x y ↦ ⟨x.val - y.val, x.prop.sub y.prop⟩⟩

/-- Scalar multiplication by `ℂ` on `KreinPow ι H`. -/
instance instSMulComplex : SMul ℂ (KreinPow ι H) := ⟨fun c x ↦ ⟨c • x.val, x.prop.smul c⟩⟩

@[simp, grind =] theorem zero_apply (i : ι) : (0 : KreinPow ι H) i = 0 := by rfl

@[simp, grind =] theorem add_apply (x y : KreinPow ι H) (i : ι) : (x + y) i = x i + y i := by rfl

@[simp, grind =] theorem neg_apply (x : KreinPow ι H) (i : ι) : (-x) i = -(x i) := by rfl

@[simp, grind =] theorem sub_apply (x y : KreinPow ι H) (i : ι) : (x - y) i = x i - y i := by rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (x : KreinPow ι H) (i : ι) :
    (c • x) i = c • x i := by rfl

@[simp] theorem coe_zero : ⇑(0 : KreinPow ι H) = 0 := by rfl

@[simp] theorem coe_add (x y : KreinPow ι H) : ⇑(x + y) = ⇑x + ⇑y := by rfl

@[simp] theorem coe_neg (x : KreinPow ι H) : ⇑(-x) = -⇑x := by rfl

@[simp] theorem coe_sub (x y : KreinPow ι H) : ⇑(x - y) = ⇑x - ⇑y := by rfl

@[simp] theorem coe_smul (c : ℂ) (x : KreinPow ι H) : ⇑(c • x) = c • ⇑x := by rfl

/-- Additive commutative group structure on `KreinPow ι H`. -/
instance instAddCommGroup : AddCommGroup (KreinPow ι H) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

/-- Complex vector space structure on `KreinPow ι H`. -/
instance instModule : Module ℂ (KreinPow ι H) where
  one_smul _ := by ext; exact one_smul ℂ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul ℂ _

@[simp, grind =] theorem sum_apply {κ : Type*} (s : Finset κ) (f : κ → KreinPow ι H) (i : ι) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]
end Algebra
end KreinPow

/-! ### Strong topology on `KreinPow ι H` and equivalences `AssocHilbert.powEquiv` -/

section TopologyAndEquiv

variable {ι : Type v} {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
  [KreinSpace H]

/-- Algebraic `ℂ`-linear equivalence between `KreinPow ι H` and `lp (fun _ : ι ↦ A.Carrier) 2`. -/
noncomputable def AssocHilbert.powLinearEquiv (A : AssocHilbert H) :
    KreinPow ι H ≃ₗ[ℂ] lp (fun _ : ι ↦ A.Carrier) 2 where
  toFun x := ⟨fun i ↦ A.toCarrier (x i), (A.memℓp_toCarrier_iff).mpr x.prop⟩
  invFun f := ⟨fun i ↦ (f i).val, (A.memℓp_toCarrier_iff).mp (by
    have hf : (fun i ↦ A.toCarrier (f i).val) = ⇑f :=
      funext fun i ↦ AssocHilbert.Carrier.ext (A.val_toCarrier (f i).val)
    rw [hf]; exact lp.memℓp f)⟩
  left_inv _ := by ext i; exact A.val_toCarrier _
  right_inv f := lp.ext <| funext fun i ↦ AssocHilbert.Carrier.ext (A.val_toCarrier (f i).val)
  map_add' x y := lp.ext <| funext fun i ↦ map_add A.toCarrier (x i) (y i)
  map_smul' c x := lp.ext <| funext fun i ↦ map_smul A.toCarrier c (x i)

@[simp, grind =] theorem AssocHilbert.powLinearEquiv_apply (A : AssocHilbert H)
    (x : KreinPow ι H) (i : ι) : (A.powLinearEquiv x) i = A.toCarrier (x i) := by rfl

@[simp, grind =] theorem AssocHilbert.powLinearEquiv_symm_apply (A : AssocHilbert H)
    (f : lp (fun _ : ι ↦ A.Carrier) 2) (i : ι) :
    (A.powLinearEquiv.symm f) i = (f i).val := by rfl

private lemma continuous_powTransition (A B : AssocHilbert H) :
    Continuous (fun f : lp (fun _ : ι ↦ A.Carrier) 2 ↦
      B.powLinearEquiv (A.powLinearEquiv.symm f)) := by
  obtain ⟨_, _, c₂, hc₂, hnorm⟩ := exists_norm_equiv A B
  let L : lp (fun _ : ι ↦ A.Carrier) 2 →ₗ[ℂ] lp (fun _ : ι ↦ B.Carrier) 2 :=
    (B.powLinearEquiv (ι := ι)).toLinearMap.comp (A.powLinearEquiv (ι := ι)).symm.toLinearMap
  refine (L.mkContinuous c₂ fun f ↦ ?_).continuous
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc₂.le (norm_nonneg _))).mp ?_
  rw [lp_norm_sq_eq_tsum (L f), mul_pow, lp_norm_sq_eq_tsum f, ← tsum_mul_left]
  have hL_norm (i : ι) : ‖(L f) i‖ = B.norm (f i).val := by
    rw [B.norm_def]; rfl
  have hf_norm (i : ι) : ‖f i‖ = A.norm (f i).val := by
    rw [A.norm_def]
    exact congrArg norm (AssocHilbert.Carrier.ext (A.val_toCarrier (f i).val).symm)
  have hsumL : Summable (fun i ↦ ‖(L f) i‖ ^ 2) := by
    simp_rw [hL_norm]
    exact KreinPow.summable_norm_sq B (A.powLinearEquiv.symm f)
  have hsumf : Summable (fun i ↦ ‖f i‖ ^ 2) := by
    simp_rw [hf_norm]
    exact KreinPow.summable_norm_sq A (A.powLinearEquiv.symm f)
  refine Summable.tsum_le_tsum (fun i ↦ ?_) hsumL (hsumf.mul_left (c₂ ^ 2))
  rw [hL_norm, hf_norm, ← mul_pow]
  exact pow_le_pow_left₀ (B.norm_nonneg _) (hnorm (f i).val).2 2

/-- Canonical strong topology on `KreinPow ι H`, independent of the chosen `AssocHilbert H`. -/
noncomputable instance KreinPow.instTopologicalSpace : TopologicalSpace (KreinPow ι H) :=
  TopologicalSpace.induced ((Classical.choice (nonempty_assocHilbert H)).powLinearEquiv (ι := ι))
    inferInstance

/-- Coordinatewise continuous `ℂ`-linear equivalence onto `lp (fun _ : ι ↦ A.Carrier) 2`. -/
noncomputable def AssocHilbert.powEquiv (A : AssocHilbert H) :
    KreinPow ι H ≃L[ℂ] lp (fun _ : ι ↦ A.Carrier) 2 where
  toLinearEquiv := A.powLinearEquiv
  continuous_toFun := by
    let A₀ := Classical.choice (nonempty_assocHilbert H)
    have hcomp : (A.powLinearEquiv : KreinPow ι H → lp (fun _ : ι ↦ A.Carrier) 2) =
        (fun f ↦ A.powLinearEquiv (A₀.powLinearEquiv.symm f)) ∘ A₀.powLinearEquiv := by
      ext x i
      rw [Function.comp_apply, A.powLinearEquiv_apply, A.powLinearEquiv_apply,
        A₀.powLinearEquiv_symm_apply, A₀.powLinearEquiv_apply, A₀.val_toCarrier]
    change Continuous (A.powLinearEquiv : KreinPow ι H → lp (fun _ : ι ↦ A.Carrier) 2)
    rw [hcomp]; exact (continuous_powTransition A₀ A).comp continuous_induced_dom
  continuous_invFun := by
    let A₀ := Classical.choice (nonempty_assocHilbert H)
    dsimp [KreinPow.instTopologicalSpace]; rw [continuous_induced_rng]
    exact continuous_powTransition A A₀

theorem AssocHilbert.powEquiv_def (A : AssocHilbert H) :
    (A.powEquiv : KreinPow ι H → lp (fun _ : ι ↦ A.Carrier) 2) = A.powLinearEquiv := by rfl

@[simp, grind =] theorem AssocHilbert.powEquiv_apply (A : AssocHilbert H) (x : KreinPow ι H)
    (i : ι) : A.powEquiv x i = A.toCarrier (x i) := by rfl

@[simp, grind =] theorem AssocHilbert.powEquiv_symm_apply (A : AssocHilbert H)
    (f : lp (fun _ : ι ↦ A.Carrier) 2) (i : ι) : A.powEquiv.symm f i = (f i).val := by rfl

end TopologyAndEquiv

/-! ### `KreinSpace` instance on `KreinPow ι H` and lifted `AssocHilbert.pow` -/

section KreinSpaceInstance

variable {ι : Type v} {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
  [KreinSpace H]

/-- Coordinatewise absolute summability `∑' i, ‖kreinInner (x i) (y i)‖ < ∞` on `KreinPow ι H`. -/
theorem kreinPow_summable_norm_kreinInner (x y : KreinPow ι H) :
    Summable (fun i ↦ ‖kreinInner (x i) (y i)‖) := by
  obtain ⟨A⟩ := nonempty_assocHilbert H
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (((KreinPow.summable_norm_sq A x).add (KreinPow.summable_norm_sq A y)).div_const 2)
  have hcs := norm_kreinInner_le A (x i) (y i)
  nlinarith [sq_nonneg (A.norm (x i) - A.norm (y i))]

/-- Coordinatewise summability `Summable (fun i ↦ kreinInner (x i) (y i))` on `KreinPow ι H`. -/
theorem kreinPow_summable_kreinInner (x y : KreinPow ι H) :
    Summable (fun i ↦ kreinInner (x i) (y i)) :=
  .of_norm (kreinPow_summable_norm_kreinInner x y)

/-- Coordinatewise lift of `A.symmetry` to a continuous linear involution on `KreinPow ι H`. -/
noncomputable def AssocHilbert.powSymmetry (A : AssocHilbert H) :
    KreinPow ι H →L[ℂ] KreinPow ι H :=
  let JL2 : lp (fun _ : ι ↦ A.Carrier) 2 →L[ℂ] lp (fun _ : ι ↦ A.Carrier) 2 :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨fun i ↦ A.symmetryCLM (f i),
          (lp.memℓp f).mono' fun i ↦ (A.norm_symmetryCLM_apply (f i)).le⟩
        map_add' := fun f g ↦ lp.ext <| funext fun i ↦ map_add A.symmetryCLM (f i) (g i)
        map_smul' := fun c f ↦ lp.ext <| funext fun i ↦ map_smul A.symmetryCLM c (f i) }
      1 fun f ↦ by
        have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        have hpow : ‖(⟨fun i ↦ A.symmetryCLM (f i),
            (lp.memℓp f).mono' fun i ↦ (A.norm_symmetryCLM_apply (f i)).le⟩ :
              lp (fun _ : ι ↦ A.Carrier) 2)‖ = ‖f‖ := by
          rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
          congr 1; refine tsum_congr fun i ↦ ?_
          change ‖A.symmetryCLM (f i)‖ ^ _ = _; rw [A.norm_symmetryCLM_apply]
        rw [one_mul]; exact hpow.le
  (A.powEquiv (ι := ι)).symm.toContinuousLinearMap.comp
    (JL2.comp (A.powEquiv (ι := ι)).toContinuousLinearMap)

@[simp, grind =] theorem AssocHilbert.powSymmetry_apply (A : AssocHilbert H) (x : KreinPow ι H)
    (i : ι) : A.powSymmetry x i = A.symmetry (x i) := by
  change ((⟨fun j ↦ A.symmetryCLM (A.powEquiv x j), _⟩ :
    lp (fun _ : ι ↦ A.Carrier) 2) i).val = A.symmetry (x i)
  change (A.symmetryCLM (A.powEquiv x i)).val = A.symmetry (x i)
  rw [A.powEquiv_apply, A.symmetryCLM_apply, A.val_toCarrier, A.val_toCarrier]

@[instance_reducible]
private noncomputable def powNormedAddCommGroup (A : AssocHilbert H) :
    NormedAddCommGroup (KreinPow ι H) :=
  let e := A.powEquiv (ι := ι)
  { KreinPow.instAddCommGroup with
    norm := fun x ↦ ‖e x‖
    toMetricSpace := MetricSpace.induced e e.injective inferInstance
    dist_eq := fun x y ↦ by
      change dist (e x) (e y) = ‖e (-x + y)‖
      rw [dist_comm, dist_eq_norm, ← map_sub, sub_eq_neg_add] }

@[instance_reducible]
private noncomputable def powInnerProductSpace (A : AssocHilbert H) :
    @InnerProductSpace ℂ (KreinPow ι H) _ (powNormedAddCommGroup A).toSeminormedAddCommGroup :=
  let _ : NormedAddCommGroup (KreinPow ι H) := powNormedAddCommGroup A
  let e := A.powEquiv (ι := ι)
  { KreinPow.instModule with
    inner := fun x y ↦ ⟪e x, e y⟫_ℂ
    norm_smul_le := fun c x ↦ by
      change ‖e (c • x)‖ ≤ ‖c‖ * ‖e x‖; rw [map_smul, _root_.norm_smul]
    norm_sq_eq_re_inner := fun x ↦ _root_.InnerProductSpace.norm_sq_eq_re_inner (e x)
    conj_inner_symm := fun x y ↦ _root_.inner_conj_symm (e x) (e y)
    add_left := fun x y z ↦ by
      change ⟪e (x + y), e z⟫_ℂ = ⟪e x, e z⟫_ℂ + ⟪e y, e z⟫_ℂ
      rw [map_add, _root_.inner_add_left]
    smul_left := fun x y c ↦ by
      change ⟪e (c • x), e y⟫_ℂ = starRingEnd ℂ c * ⟪e x, e y⟫_ℂ
      rw [map_smul, _root_.inner_smul_left] }

private lemma powCompleteSpace (A : AssocHilbert H) :
    @CompleteSpace (KreinPow ι H) (powNormedAddCommGroup (ι := ι) A).toUniformSpace := by
  let _ : NormedAddCommGroup (KreinPow ι H) := powNormedAddCommGroup A
  let e := A.powEquiv (ι := ι)
  let ue : KreinPow ι H ≃ᵤ lp (fun _ : ι ↦ A.Carrier) 2 :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun :=
        Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε, hε, fun _ _ h ↦ h⟩
      uniformContinuous_invFun :=
        Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε, hε, fun x y h ↦ by
          change dist (e (e.symm x)) (e (e.symm y)) < ε
          rwa [e.apply_symm_apply, e.apply_symm_apply]⟩ }
  exact (UniformEquiv.completeSpace_iff ue).mpr inferInstance

private lemma powTopology_eq (A : AssocHilbert H) :
    (powNormedAddCommGroup (ι := ι) A).toUniformSpace.toTopologicalSpace =
      KreinPow.instTopologicalSpace :=
  (A.powEquiv (ι := ι)).toHomeomorph.isInducing.eq_induced.symm

private lemma powSymmetry_sq (A : AssocHilbert H) :
    (A.powSymmetry (ι := ι)).comp (A.powSymmetry (ι := ι)) =
      ContinuousLinearMap.id ℂ (KreinPow ι H) := by
  ext x i
  change A.powSymmetry (A.powSymmetry x) i = x i
  rw [A.powSymmetry_apply, A.powSymmetry_apply, A.symmetry_symmetry]

private lemma powSymmetry_selfAdjoint (A : AssocHilbert H) (x y : KreinPow ι H) :
    @inner ℂ (KreinPow ι H) (powInnerProductSpace A).toInner (A.powSymmetry x) y =
      @inner ℂ (KreinPow ι H) (powInnerProductSpace A).toInner x (A.powSymmetry y) := by
  change ⟪A.powEquiv (A.powSymmetry x), A.powEquiv y⟫_ℂ =
    ⟪A.powEquiv x, A.powEquiv (A.powSymmetry y)⟫_ℂ
  rw [lp.inner_eq_tsum (𝕜 := ℂ), lp.inner_eq_tsum (𝕜 := ℂ)]
  refine tsum_congr fun i ↦ ?_
  rw [A.powEquiv_apply, A.powEquiv_apply, A.powEquiv_apply, A.powEquiv_apply,
    A.powSymmetry_apply, A.powSymmetry_apply, AssocHilbert.Carrier.inner_eq,
    AssocHilbert.Carrier.inner_eq, A.val_toCarrier, A.val_toCarrier, A.val_toCarrier,
    A.val_toCarrier]
  exact A.symmetry_selfAdjoint (x i) (y i)

private lemma powSymmetry_kreinInner (A : AssocHilbert H) (x y : KreinPow ι H) :
    (∑' i : ι, kreinInner (x i) (y i)) =
      @inner ℂ (KreinPow ι H) (powInnerProductSpace A).toInner (A.powSymmetry x) y := by
  change (∑' i : ι, kreinInner (x i) (y i)) = ⟪A.powEquiv (A.powSymmetry x), A.powEquiv y⟫_ℂ
  rw [lp.inner_eq_tsum (𝕜 := ℂ)]
  refine tsum_congr fun i ↦ ?_
  rw [A.powEquiv_apply, A.powEquiv_apply, A.powSymmetry_apply, AssocHilbert.Carrier.inner_eq,
    A.val_toCarrier, A.val_toCarrier]
  exact A.kreinInner_eq (x i) (y i)

/-- Complex Kreĭn space instance on `KreinPow ι H` with `kreinInner x y = ∑' i, [x i, y i]`. -/
noncomputable instance KreinPow.instKreinSpace : KreinSpace (KreinPow ι H) where
  kreinInner x y := ∑' i : ι, kreinInner (x i) (y i)
  kreinInner_add_right x y z := by
    simp_rw [KreinPow.add_apply, kreinInner_add_right]
    exact (kreinPow_summable_kreinInner x y).tsum_add (kreinPow_summable_kreinInner x z)
  kreinInner_smul_right x y c := by
    simp_rw [KreinPow.smul_apply, kreinInner_smul_right, tsum_mul_left]
  kreinInner_conj_symm x y := by
    have hmap := ((kreinPow_summable_kreinInner y x).hasSum.map
      Complex.conjCLE.toLinearMap.toAddMonoidHom Complex.continuous_conj).tsum_eq
    change (∑' b : ι, starRingEnd ℂ (kreinInner (y b) (x b))) =
      starRingEnd ℂ (∑' b : ι, kreinInner (y b) (x b)) at hmap
    change starRingEnd ℂ (∑' i : ι, kreinInner (y i) (x i)) = ∑' i : ι, kreinInner (x i) (y i)
    rw [← hmap]; exact tsum_congr fun i ↦ kreinInner_conj_symm (x i) (y i)
  exists_fundamentalSymmetry := by
    let A₀ := Classical.choice (nonempty_assocHilbert H)
    exact ⟨powNormedAddCommGroup A₀, powInnerProductSpace A₀, powCompleteSpace A₀,
      powTopology_eq A₀, A₀.powSymmetry, powSymmetry_sq A₀,
      powSymmetry_selfAdjoint A₀, powSymmetry_kreinInner A₀⟩

/-- The Kreĭn inner product on `KreinPow ι H` equals `∑' i, kreinInner (x i) (y i)`. -/
theorem kreinPow_kreinInner_eq_tsum (x y : KreinPow ι H) :
    kreinInner x y = ∑' i : ι, kreinInner (x i) (y i) := by rfl

/-- Unconditional Moore–Smith convergence of coordinate Kreĭn inner products on `KreinPow ι H`. -/
theorem kreinPow_hasSum_kreinInner (x y : KreinPow ι H) :
    HasSum (fun i ↦ kreinInner (x i) (y i)) (kreinInner x y) :=
  (kreinPow_summable_kreinInner x y).hasSum

namespace AssocHilbert

/-- Lift `A : AssocHilbert H` to `A.pow : AssocHilbert (KreinPow ι H)`. -/
noncomputable def pow (A : AssocHilbert H) : AssocHilbert (KreinPow ι H) :=
  let e := A.powEquiv (ι := ι)
  let n : NormedAddCommGroup (KreinPow ι H) :=
    { KreinPow.instAddCommGroup with
      norm := fun x ↦ ‖e x‖
      toMetricSpace := MetricSpace.induced e e.injective inferInstance
      dist_eq := fun x y ↦ by
        change dist (e x) (e y) = ‖e (-x + y)‖
        rw [dist_comm, dist_eq_norm, ← map_sub, sub_eq_neg_add] }
  let _ : NormedAddCommGroup (KreinPow ι H) := n
  let ip : InnerProductSpace ℂ (KreinPow ι H) :=
    { KreinPow.instModule with
      inner := fun x y ↦ ⟪e x, e y⟫_ℂ
      norm_smul_le := fun c x ↦ by
        change ‖e (c • x)‖ ≤ ‖c‖ * ‖e x‖; rw [map_smul, _root_.norm_smul]
      norm_sq_eq_re_inner := fun x ↦ _root_.InnerProductSpace.norm_sq_eq_re_inner (e x)
      conj_inner_symm := fun x y ↦ _root_.inner_conj_symm (e x) (e y)
      add_left := fun x y z ↦ by
        change ⟪e (x + y), e z⟫_ℂ = ⟪e x, e z⟫_ℂ + ⟪e y, e z⟫_ℂ
        rw [map_add, _root_.inner_add_left]
      smul_left := fun x y c ↦ by
        change ⟪e (c • x), e y⟫_ℂ = starRingEnd ℂ c * ⟪e x, e y⟫_ℂ
        rw [map_smul, _root_.inner_smul_left] }
  { normedAddCommGroup := n
    innerProductSpace := ip
    completeSpace := by exact powCompleteSpace A
    topology_eq := by exact powTopology_eq A
    symmetry := A.powSymmetry
    symmetry_sq := by exact powSymmetry_sq A
    symmetry_selfAdjoint := by exact powSymmetry_selfAdjoint A
    kreinInner_eq := by exact powSymmetry_kreinInner A }

/-- The Hilbert norm of `A.pow` equals the `ℓ²` norm of `A.powEquiv x`. -/
@[grind =] theorem pow_norm_eq (A : AssocHilbert H) (x : KreinPow ι H) :
    (A.pow (ι := ι)).norm x = ‖A.powEquiv x‖ := by
  rw [norm_def, Carrier.norm_eq, val_toCarrier]; rfl

/-- Squared Hilbert norm `A.pow.norm x ^ 2` equals `∑' i, A.norm (x i) ^ 2`. -/
theorem pow_norm_sq_eq_tsum (A : AssocHilbert H) (x : KreinPow ι H) :
    (A.pow (ι := ι)).norm x ^ 2 = ∑' i : ι, A.norm (x i) ^ 2 := by
  rw [pow_norm_eq, lp_norm_sq_eq_tsum (A.powEquiv x)]
  exact tsum_congr fun i ↦ by rw [A.powEquiv_apply, A.norm_def]

/-- Moore–Smith convergence of squared coordinate norms to `A.pow.norm x ^ 2`. -/
theorem pow_hasSum_norm_sq (A : AssocHilbert H) (x : KreinPow ι H) :
    HasSum (fun i ↦ A.norm (x i) ^ 2) ((A.pow (ι := ι)).norm x ^ 2) := by
  rw [pow_norm_sq_eq_tsum]; exact (KreinPow.summable_norm_sq A x).hasSum

/-- Each coordinate norm `A.norm (x i)` is bounded by `A.pow.norm x`. -/
theorem pow_norm_coord_le (A : AssocHilbert H) (x : KreinPow ι H) (i : ι) :
    A.norm (x i) ≤ (A.pow (ι := ι)).norm x := by
  rw [norm_def, pow_norm_eq]
  exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (A.powEquiv x) i

/-- Finite partial sums of squared coordinate norms are bounded by `A.pow.norm x ^ 2`. -/
theorem pow_sum_norm_sq_le (A : AssocHilbert H) (x : KreinPow ι H) (s : Finset ι) :
    ∑ i ∈ s, A.norm (x i) ^ 2 ≤ (A.pow (ι := ι)).norm x ^ 2 := by
  rw [pow_norm_sq_eq_tsum]
  exact Summable.sum_le_tsum s (fun _ _ ↦ sq_nonneg _) (KreinPow.summable_norm_sq A x)

/-- The Hilbert inner product of `A.pow` equals `∑' i, A.inner (x i) (y i)`. -/
theorem pow_inner_eq_tsum (A : AssocHilbert H) (x y : KreinPow ι H) :
    (A.pow (ι := ι)).inner x y = ∑' i : ι, A.inner (x i) (y i) := by
  rw [inner_def, Carrier.inner_eq, val_toCarrier, val_toCarrier]
  change ⟪A.powEquiv x, A.powEquiv y⟫_ℂ = _
  rw [lp.inner_eq_tsum (𝕜 := ℂ)]
  exact tsum_congr fun i ↦ by rw [A.powEquiv_apply, A.powEquiv_apply, A.inner_def]

/-- Moore–Smith convergence of coordinate Hilbert inner products to `A.pow.inner x y`. -/
theorem pow_hasSum_inner (A : AssocHilbert H) (x y : KreinPow ι H) :
    HasSum (fun i ↦ A.inner (x i) (y i)) ((A.pow (ι := ι)).inner x y) := by
  rw [inner_def, Carrier.inner_eq, val_toCarrier, val_toCarrier]
  change HasSum (fun i ↦ A.inner (x i) (y i)) ⟪A.powEquiv x, A.powEquiv y⟫_ℂ
  simpa [A.powEquiv_apply, A.inner_def] using
    lp.hasSum_inner (𝕜 := ℂ) (A.powEquiv x) (A.powEquiv y)

@[simp, grind =] theorem pow_symmetry_apply (A : AssocHilbert H) (x : KreinPow ι H) (i : ι) :
    (A.pow (ι := ι)).symmetry x i = A.symmetry (x i) := by
  change A.powSymmetry x i = _; exact A.powSymmetry_apply x i

/-- The Hilbert adjoint `T^{*_A} : H →L[ℂ] H` of `T` with respect to `A : AssocHilbert H`. -/
noncomputable def hilbertAdjoint (A : AssocHilbert H) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  A.toCarrier.symm.toContinuousLinearMap.comp
    ((A.conjCLM T).adjoint.comp A.toCarrier.toContinuousLinearMap)

theorem hilbertAdjoint_def (A : AssocHilbert H) (T : H →L[ℂ] H) :
    A.hilbertAdjoint T = A.toCarrier.symm.toContinuousLinearMap.comp
      ((A.conjCLM T).adjoint.comp A.toCarrier.toContinuousLinearMap) := by rfl

@[simp, grind =] theorem toCarrier_hilbertAdjoint_apply (A : AssocHilbert H) (T : H →L[ℂ] H)
    (u : H) : A.toCarrier (A.hilbertAdjoint T u) = (A.conjCLM T).adjoint (A.toCarrier u) := by
  dsimp [hilbertAdjoint]
  rw [ContinuousLinearEquiv.apply_symm_apply]

@[simp, grind =] theorem conjCLM_hilbertAdjoint (A : AssocHilbert H) (T : H →L[ℂ] H) :
    A.conjCLM (A.hilbertAdjoint T) = (A.conjCLM T).adjoint := by
  ext u
  rw [A.conjCLM_apply, A.toCarrier_hilbertAdjoint_apply]
  exact congrArg (fun v ↦ ((A.conjCLM T).adjoint v).val)
    (AssocHilbert.Carrier.ext (A.val_toCarrier u.val))

/-- Defining Hilbert inner-product identity for `A.hilbertAdjoint T`. -/
theorem inner_hilbertAdjoint_right (A : AssocHilbert H) (T : H →L[ℂ] H) (x y : H) :
    A.inner (T x) y = A.inner x (A.hilbertAdjoint T y) := by
  rw [A.inner_def, A.inner_def, A.toCarrier_hilbertAdjoint_apply]
  have h := ((A.conjCLM T).adjoint_inner_right (A.toCarrier x) (A.toCarrier y)).symm
  rwa [A.conjCLM_apply, A.val_toCarrier] at h

@[simp, grind =] theorem norm_hilbertAdjoint_apply (A : AssocHilbert H) (T : H →L[ℂ] H)
    (u : H) : A.norm (A.hilbertAdjoint T u) = ‖(A.conjCLM T).adjoint (A.toCarrier u)‖ := by
  rw [A.norm_def, A.toCarrier_hilbertAdjoint_apply]

@[simp, grind =] theorem opNorm_hilbertAdjoint (A : AssocHilbert H) (T : H →L[ℂ] H) :
    A.opNorm (A.hilbertAdjoint T) = A.opNorm T := by
  rw [opNorm_def, opNorm_def, conjCLM_hilbertAdjoint, ContinuousLinearMap.adjoint.norm_map]
end AssocHilbert
end KreinSpaceInstance

/-! ### Coordinate embeddings, evaluations, and Moore–Smith coordinate expansion -/

namespace KreinPow
section SingleAndEval

variable {ι : Type v} {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
  [KreinSpace H]

/-- Continuous `ℂ`-linear embedding of `H` into coordinate `i : ι` of `KreinPow ι H`. -/
noncomputable def single (i : ι) : H →L[ℂ] KreinPow ι H := by
  classical
  let A₀ := Classical.choice (nonempty_assocHilbert H)
  exact (A₀.powEquiv (ι := ι)).symm.toContinuousLinearMap.comp
    ((lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ A₀.Carrier) 2 i).comp
      A₀.toCarrier.toContinuousLinearMap)

@[simp, grind =] theorem single_apply_self (i : ι) (v : H) : single i v i = v := by
  classical
  dsimp [single]; rw [AssocHilbert.powEquiv_symm_apply]
  change (lp.single (E := fun _ : ι ↦ (Classical.choice (nonempty_assocHilbert H)).Carrier)
    2 i ((Classical.choice (nonempty_assocHilbert H)).toCarrier v) i).val = v
  rw [lp.single_apply_self, AssocHilbert.val_toCarrier]

/-- Evaluating `single i v` at any distinct index `j ≠ i` yields `0`. -/
theorem single_apply_of_ne {i j : ι} (h : j ≠ i) (v : H) : single i v j = 0 := by
  classical
  dsimp [single]; rw [AssocHilbert.powEquiv_symm_apply]
  change (lp.single (E := fun _ : ι ↦ (Classical.choice (nonempty_assocHilbert H)).Carrier)
    2 i ((Classical.choice (nonempty_assocHilbert H)).toCarrier v) j).val = 0
  rw [lp.single_apply_ne 2 i _ h, AssocHilbert.Carrier.val_zero]

theorem single_apply [DecidableEq ι] (i : ι) (v : H) (j : ι) :
    single i v j = if j = i then v else 0 := by
  split_ifs with h; · subst h; exact single_apply_self j v
  · exact single_apply_of_ne h v

/-- Under `A.powEquiv`, `single i v` corresponds to `lp.single 2 i (A.toCarrier v)`. -/
theorem powEquiv_single [DecidableEq ι] (A : AssocHilbert H) (i : ι) (v : H) :
    A.powEquiv (single i v) = lp.single (E := fun _ : ι ↦ A.Carrier) 2 i (A.toCarrier v) := by
  ext j; by_cases h : j = i; · subst h; simp
  · simp [single_apply_of_ne h, Pi.single_eq_of_ne h]

@[simp, grind =] theorem pow_norm_single (A : AssocHilbert H) (i : ι) (v : H) :
    A.pow.norm (single i v) = A.norm v := by
  classical
  rw [AssocHilbert.pow_norm_eq, powEquiv_single, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
    A.norm_def]

/-- Continuous `ℂ`-linear coordinate evaluation at `i : ι` on `KreinPow ι H`. -/
noncomputable def eval (i : ι) : KreinPow ι H →L[ℂ] H :=
  let A₀ := Classical.choice (nonempty_assocHilbert H)
  A₀.toCarrier.symm.toContinuousLinearMap.comp
    ((lp.evalCLM ℂ (fun _ : ι ↦ A₀.Carrier) 2 i).comp
      (A₀.powEquiv (ι := ι)).toContinuousLinearMap)

theorem eval_def (i : ι) : (eval i : KreinPow ι H → H) = fun x ↦ x i := by
  ext x
  change (Classical.choice (nonempty_assocHilbert H)).toCarrier.symm
    (((Classical.choice (nonempty_assocHilbert H)).powEquiv x) i) = x i
  rw [AssocHilbert.toCarrier_symm_apply, AssocHilbert.powEquiv_apply, AssocHilbert.val_toCarrier]

@[simp, grind =] theorem eval_apply (i : ι) (x : KreinPow ι H) : eval i x = x i :=
  congrFun (eval_def i) x

@[simp, grind =] theorem eval_comp_single_self (i : ι) :
    (eval i).comp (single i) = ContinuousLinearMap.id ℂ H := by ext; simp

/-- Composing `eval j` with `single i` for `j ≠ i` yields `0`. -/
theorem eval_comp_single_of_ne {i j : ι} (h : j ≠ i) :
    (eval j).comp (single i) = (0 : H →L[ℂ] H) := by ext; simp [single_apply_of_ne h]

@[simp, grind =] theorem kreinInner_single_left (i : ι) (v : H) (y : KreinPow ι H) :
    kreinInner (single i v) y = kreinInner v (y i) := by
  rw [kreinPow_kreinInner_eq_tsum, tsum_eq_single i]
  · rw [single_apply_self]
  · intro j hj; rw [single_apply_of_ne hj, kreinInner_zero_left]

@[simp, grind =] theorem kreinInner_single_right (x : KreinPow ι H) (i : ι) (v : H) :
    kreinInner x (single i v) = kreinInner (x i) v := by
  rw [kreinPow_kreinInner_eq_tsum, tsum_eq_single i]
  · rw [single_apply_self]
  · intro j hj; rw [single_apply_of_ne hj, kreinInner_zero_right]

/-- Unconditional Moore–Smith coordinate expansion in `KreinPow ι H`. -/
theorem hasSum_single (x : KreinPow ι H) : HasSum (fun i ↦ single i (x i)) x := by
  classical
  obtain ⟨A⟩ := nonempty_assocHilbert H
  have hlp := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (A.powEquiv x)
  have hmap := hlp.map A.powEquiv.symm.toLinearMap.toAddMonoidHom A.powEquiv.symm.continuous
  change HasSum (fun i ↦ A.powEquiv.symm (lp.single 2 i (A.powEquiv x i)))
    (A.powEquiv.symm (A.powEquiv x)) at hmap
  rw [ContinuousLinearEquiv.symm_apply_apply] at hmap
  refine hmap.congr_fun fun i ↦ ?_
  rw [AssocHilbert.powEquiv_apply, ← powEquiv_single A i (x i),
    ContinuousLinearEquiv.symm_apply_apply]

/-- Continuous linear maps on `KreinPow ι H` expand `S x` via `single i (x i)`. -/
theorem hasSum_map_single {F : Type w} [AddCommMonoid F] [Module ℂ F] [TopologicalSpace F]
    (S : KreinPow ι H →L[ℂ] F) (x : KreinPow ι H) :
    HasSum (fun i ↦ S (single i (x i))) (S x) :=
  (hasSum_single x).map S.toLinearMap.toAddMonoidHom S.continuous

/-- Continuous linear maps from `KreinPow ι H` to a Hausdorff space are determined on `single`. -/
theorem ext_continuousLinearMap {F : Type w} [AddCommMonoid F] [Module ℂ F] [TopologicalSpace F]
    [T2Space F] {S₁ S₂ : KreinPow ι H →L[ℂ] F}
    (h : ∀ i, S₁.comp (single i) = S₂.comp (single i)) : S₁ = S₂ := by
  ext x
  have h1 := hasSum_map_single S₁ x; have h2 := hasSum_map_single S₂ x
  have hfun : (fun i ↦ S₁ (single i (x i))) = fun i ↦ S₂ (single i (x i)) :=
    funext fun i ↦ DFunLike.congr_fun (h i) (x i)
  rw [hfun] at h1; exact h1.unique h2
end SingleAndEval
end KreinPow
end KreinSpace

/-! ### Hilbert `lp` row synthesis and adjoint Bessel characterization -/

namespace lp
section RowSynthesis

variable {ι : Type v} {G : ι → Type u} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)] [∀ i, CompleteSpace (G i)]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Coordinates of `S.adjoint` for a Hilbert `lp` row synthesis operator equal `(T i).adjoint`. -/
theorem adjoint_apply_of_hasSum (T : ∀ i, G i →L[ℂ] F) (S : lp G 2 →L[ℂ] F)
    (hS : ∀ x : lp G 2, HasSum (fun i ↦ T i (x i)) (S x)) (u : F) (i : ι) :
    S.adjoint u i = (T i).adjoint u := by
  classical
  refine ext_inner_right ℂ fun v ↦ ?_
  have hsingle : S (lp.single 2 i v) = T i v :=
    (hS (lp.single 2 i v)).unique <| (hasSum_ite_eq i (T i v)).congr_fun fun j ↦ by
      by_cases hji : j = i; · subst hji; simp
      · simp [hji]
  rw [← lp.inner_single_right i v (S.adjoint u), ContinuousLinearMap.adjoint_inner_left,
    hsingle, ContinuousLinearMap.adjoint_inner_left]

/-- Forward Bessel bound `∑' i, ‖(T i).adjoint u‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖u‖ ^ 2` for `lp` synthesis. -/
theorem summable_adjoint_norm_sq_of_hasSum (T : ∀ i, G i →L[ℂ] F) (S : lp G 2 →L[ℂ] F)
    (hS : ∀ x : lp G 2, HasSum (fun i ↦ T i (x i)) (S x)) (u : F) :
    Summable (fun i ↦ ‖(T i).adjoint u‖ ^ 2) ∧
      ∑' i, ‖(T i).adjoint u‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖u‖ ^ 2 := by
  have hadj : (fun i ↦ ‖(T i).adjoint u‖ ^ 2) = fun i ↦ ‖S.adjoint u i‖ ^ 2 :=
    funext fun i ↦ by rw [adjoint_apply_of_hasSum T S hS u i]
  refine ⟨hadj ▸ memℓp_two_iff_summable_sq.mp (lp.memℓp (S.adjoint u)), ?_⟩
  rw [hadj, ← lp_norm_sq_eq_tsum (S.adjoint u), ← mul_pow]
  have hle : ‖S.adjoint u‖ ≤ ‖S‖ * ‖u‖ := by
    simpa [ContinuousLinearMap.adjoint.norm_map] using S.adjoint.le_opNorm u
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Existence and norm bound `‖S‖ ≤ K` for `lp` row synthesis from an adjoint Bessel bound. -/
theorem exists_clm_norm_le_hasSum_of_adjoint_bessel (T : ∀ i, G i →L[ℂ] F) {K : ℝ} (hK : 0 ≤ K)
    (hbessel : ∀ u : F, Summable (fun i ↦ ‖(T i).adjoint u‖ ^ 2) ∧
      ∑' i, ‖(T i).adjoint u‖ ^ 2 ≤ K ^ 2 * ‖u‖ ^ 2) :
    ∃ S : lp G 2 →L[ℂ] F, ‖S‖ ≤ K ∧ ∀ x : lp G 2, HasSum (fun i ↦ T i (x i)) (S x) := by
  classical
  let Llin : F →ₗ[ℂ] lp G 2 :=
    { toFun := fun u ↦ ⟨fun i ↦ (T i).adjoint u, memℓp_two_iff_summable_sq.mpr (hbessel u).1⟩
      map_add' := fun u v ↦ lp.ext <| funext fun i ↦ map_add (T i).adjoint u v
      map_smul' := fun c u ↦ lp.ext <| funext fun i ↦ map_smul (T i).adjoint c u }
  have hLbound (u : F) : ‖Llin u‖ ≤ K * ‖u‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp ?_
    rw [lp_norm_sq_eq_tsum (Llin u), mul_pow]; exact (hbessel u).2
  let L : F →L[ℂ] lp G 2 := Llin.mkContinuous K hLbound
  refine ⟨L.adjoint, ?_, fun x ↦ ?_⟩
  · rw [ContinuousLinearMap.adjoint.norm_map]; exact Llin.mkContinuous_norm_le hK hLbound
  · have hSsingle (i : ι) (v : G i) : L.adjoint (lp.single 2 i v) = T i v :=
      ext_inner_left ℂ fun u ↦ (L.adjoint_inner_right u _).trans <|
        (lp.inner_single_right i v (L u)).trans ((T i).adjoint_inner_left v u)
    simpa [Function.comp_def, hSsingle] using
      (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x).map
        L.adjoint.toLinearMap.toAddMonoidHom L.adjoint.continuous

/-- Unique bounded `lp` row synthesis operator from an adjoint Bessel bound. -/
theorem existsUnique_clm_hasSum_of_adjoint_bessel (T : ∀ i, G i →L[ℂ] F) {K : ℝ} (hK : 0 ≤ K)
    (hbessel : ∀ u : F, Summable (fun i ↦ ‖(T i).adjoint u‖ ^ 2) ∧
      ∑' i, ‖(T i).adjoint u‖ ^ 2 ≤ K ^ 2 * ‖u‖ ^ 2) :
    ∃! S : lp G 2 →L[ℂ] F, ∀ x : lp G 2, HasSum (fun i ↦ T i (x i)) (S x) := by
  obtain ⟨S, _, hS⟩ := exists_clm_norm_le_hasSum_of_adjoint_bessel T hK hbessel
  exact ⟨S, hS, fun S' hS' ↦ ContinuousLinearMap.ext fun x ↦ (hS' x).unique (hS x)⟩

/-- Adjoint Bessel characterization of bounded row synthesis operators on Hilbert `lp` spaces. -/
theorem exists_clm_hasSum_iff_adjoint_bessel (T : ∀ i, G i →L[ℂ] F) :
    (∃ S : lp G 2 →L[ℂ] F, ∀ x : lp G 2, HasSum (fun i ↦ T i (x i)) (S x)) ↔
      ∃ K ≥ 0, ∀ u : F, Summable (fun i ↦ ‖(T i).adjoint u‖ ^ 2) ∧
        ∑' i, ‖(T i).adjoint u‖ ^ 2 ≤ K ^ 2 * ‖u‖ ^ 2 :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨‖S‖, norm_nonneg S, summable_adjoint_norm_sq_of_hasSum T S hS⟩,
    fun ⟨_, hK, hb⟩ ↦ let ⟨S, _, hS⟩ := exists_clm_norm_le_hasSum_of_adjoint_bessel T hK hb;
      ⟨S, hS⟩⟩
end RowSynthesis
end lp

/-! ### Column and row synthesis on `KreinPow ι H` -/

namespace KreinSpace.KreinPow
section Synthesis

variable {ι : Type v} {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
  [KreinSpace H]

/-- **Column synthesis operator**: lifts `W : ι → H →L[ℂ] H` satisfying a Bessel bound to a
continuous linear operator `H →L[ℂ] KreinPow ι H` with `i`-th coordinate `W i u`. -/
noncomputable def liftCol (W : ι → H →L[ℂ] H) (A : AssocHilbert H) {M : ℝ} (hM : 0 ≤ M)
    (hsum : ∀ u : H, Summable (fun i ↦ A.norm (W i u) ^ 2))
    (hbound : ∀ u : H, ∑' i, A.norm (W i u) ^ 2 ≤ M ^ 2 * A.norm u ^ 2) :
    H →L[ℂ] KreinPow ι H :=
  let Llin : A.Carrier →ₗ[ℂ] lp (fun _ : ι ↦ A.Carrier) 2 :=
    { toFun := fun u ↦ ⟨fun i ↦ A.conjCLM (W i) u, by
        have hrew : (fun i ↦ A.toCarrier ((W i) u.val)) = fun i ↦ (A.conjCLM (W i)) u :=
          funext fun i ↦ (A.conjCLM_apply (W i) u).symm
        rw [← hrew]
        exact (A.memℓp_toCarrier_iff).mpr ⟨A, hsum u.val⟩⟩
      map_add' := fun u v ↦ lp.ext <| funext fun i ↦ map_add (A.conjCLM (W i)) u v
      map_smul' := fun c u ↦ lp.ext <| funext fun i ↦ map_smul (A.conjCLM (W i)) c u }
  have hL : ∀ u : A.Carrier, ‖Llin u‖ ≤ M * ‖u‖ := fun u ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp ?_
    rw [lp_norm_sq_eq_tsum (Llin u), mul_pow]
    have hnorm_eq (i : ι) : ‖Llin u i‖ = A.norm (W i u.val) := by
      change ‖A.conjCLM (W i) u‖ = A.norm (W i u.val)
      rw [A.conjCLM_apply, A.norm_def]
    simp_rw [hnorm_eq]
    exact (hbound u.val).trans_eq
      (by rw [A.norm_def, AssocHilbert.Carrier.ext (A.val_toCarrier u.val)])
  (A.powEquiv (ι := ι)).symm.toContinuousLinearMap.comp
    ((Llin.mkContinuous M hL).comp A.toCarrier.toContinuousLinearMap)

@[simp, grind =] theorem liftCol_apply (W : ι → H →L[ℂ] H) (A : AssocHilbert H) {M : ℝ}
    (hM : 0 ≤ M) (hsum : ∀ u : H, Summable (fun i ↦ A.norm (W i u) ^ 2))
    (hbound : ∀ u : H, ∑' i, A.norm (W i u) ^ 2 ≤ M ^ 2 * A.norm u ^ 2) (u : H) (i : ι) :
    liftCol W A hM hsum hbound u i = W i u := by
  dsimp [liftCol]
  rw [A.powEquiv_symm_apply]
  change ((A.conjCLM (W i)) (A.toCarrier u)).val = W i u
  rw [A.conjCLM_apply, A.val_toCarrier, A.val_toCarrier]

/-- Pointwise norm bound `A.pow.norm (liftCol W A ... u) ≤ M * A.norm u`. -/
theorem pow_norm_liftCol_le (W : ι → H →L[ℂ] H) (A : AssocHilbert H) {M : ℝ} (hM : 0 ≤ M)
    (hsum : ∀ u : H, Summable (fun i ↦ A.norm (W i u) ^ 2))
    (hbound : ∀ u : H, ∑' i, A.norm (W i u) ^ 2 ≤ M ^ 2 * A.norm u ^ 2) (u : H) :
    A.pow.norm (liftCol W A hM hsum hbound u) ≤ M * A.norm u := by
  refine (sq_le_sq₀ (A.pow.norm_nonneg _) (mul_nonneg hM (A.norm_nonneg u))).mp ?_
  rw [A.pow_norm_sq_eq_tsum, mul_pow]; simpa using hbound u

/-- Operator-norm bound `‖A.mapCLM A.pow (liftCol W A ...)‖ ≤ M`. -/
theorem norm_mapCLM_liftCol_le (W : ι → H →L[ℂ] H) (A : AssocHilbert H) {M : ℝ} (hM : 0 ≤ M)
    (hsum : ∀ u : H, Summable (fun i ↦ A.norm (W i u) ^ 2))
    (hbound : ∀ u : H, ∑' i, A.norm (W i u) ^ 2 ≤ M ^ 2 * A.norm u ^ 2) :
    ‖A.mapCLM A.pow (liftCol W A hM hsum hbound)‖ ≤ M :=
  (A.mapCLM A.pow (liftCol W A hM hsum hbound)).opNorm_le_bound hM fun u ↦ by
    rw [AssocHilbert.mapCLM_apply, ← A.pow.norm_def]
    have hu : ‖u‖ = A.norm u.val := by
      rw [A.norm_def]
      exact congrArg norm (AssocHilbert.Carrier.ext (A.val_toCarrier u.val).symm)
    rw [hu]
    exact pow_norm_liftCol_le W A hM hsum hbound u.val

/-- Uniqueness of a bounded row synthesis operator `S : KreinPow ι H →L[ℂ] H`. -/
theorem clm_eq_of_hasSum {T : ι → H →L[ℂ] H} {S₁ S₂ : KreinPow ι H →L[ℂ] H}
    (h₁ : ∀ x : KreinPow ι H, HasSum (fun i ↦ T i (x i)) (S₁ x))
    (h₂ : ∀ x : KreinPow ι H, HasSum (fun i ↦ T i (x i)) (S₂ x)) : S₁ = S₂ :=
  ContinuousLinearMap.ext fun x ↦ (h₁ x).unique (h₂ x)

/-- Forward Bessel bound on `A.Carrier` for a row synthesis operator on `KreinPow ι H`. -/
theorem summable_adjoint_norm_sq_of_hasSum (A : AssocHilbert H) (T : ι → H →L[ℂ] H)
    (S : KreinPow ι H →L[ℂ] H) (hS : ∀ x : KreinPow ι H, HasSum (fun i ↦ T i (x i)) (S x))
    (u : A.Carrier) :
    Summable (fun i ↦ ‖(A.conjCLM (T i)).adjoint u‖ ^ 2) ∧
      ∑' i, ‖(A.conjCLM (T i)).adjoint u‖ ^ 2 ≤ ‖A.pow.mapCLM A S‖ ^ 2 * ‖u‖ ^ 2 := by
  let S_A : lp (fun _ : ι ↦ A.Carrier) 2 →L[ℂ] A.Carrier :=
    A.toCarrier.toContinuousLinearMap.comp
      (S.comp (A.powEquiv (ι := ι)).symm.toContinuousLinearMap)
  have hSA : ∀ f : lp (fun _ : ι ↦ A.Carrier) 2,
      HasSum (fun i ↦ A.conjCLM (T i) (f i)) (S_A f) := fun f ↦ by
    have hm := (hS (A.powEquiv.symm f)).map A.toCarrier.toLinearMap.toAddMonoidHom
      A.toCarrier.continuous
    refine hm.congr_fun fun i ↦ ?_
    change A.conjCLM (T i) (f i) = A.toCarrier (T i ((A.powEquiv.symm f) i))
    rw [A.powEquiv_symm_apply, A.conjCLM_apply]
  have hnorm : ‖S_A‖ ≤ ‖A.pow.mapCLM A S‖ :=
    S_A.opNorm_le_bound (norm_nonneg (A.pow.mapCLM A S)) fun f ↦ by
      have hle := (A.pow.mapCLM A S).le_opNorm (A.pow.toCarrier (A.powEquiv.symm f))
      have h1 : ‖A.pow.mapCLM A S (A.pow.toCarrier (A.powEquiv.symm f))‖ = ‖S_A f‖ := by
        rw [AssocHilbert.mapCLM_apply, AssocHilbert.val_toCarrier]
        rfl
      have h2 : ‖A.pow.toCarrier (A.powEquiv.symm f)‖ = ‖f‖ := by
        rw [← A.pow.norm_def, A.pow_norm_eq, ContinuousLinearEquiv.apply_symm_apply]
      rwa [h1, h2] at hle
  obtain ⟨hsum, hb⟩ := lp.summable_adjoint_norm_sq_of_hasSum (fun i ↦ A.conjCLM (T i)) S_A hSA u
  exact ⟨hsum, hb.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg S_A) hnorm 2) (sq_nonneg ‖u‖))⟩

/-- Existence and norm bound `‖A.pow.mapCLM A S‖ ≤ K` for row synthesis on `KreinPow ι H`. -/
theorem exists_clm_norm_le_hasSum_of_adjoint_bessel (A : AssocHilbert H) (T : ι → H →L[ℂ] H)
    {K : ℝ} (hK : 0 ≤ K)
    (hbessel : ∀ u : A.Carrier, Summable (fun i ↦ ‖(A.conjCLM (T i)).adjoint u‖ ^ 2) ∧
      ∑' i, ‖(A.conjCLM (T i)).adjoint u‖ ^ 2 ≤ K ^ 2 * ‖u‖ ^ 2) :
    ∃ S : KreinPow ι H →L[ℂ] H, ‖A.pow.mapCLM A S‖ ≤ K ∧
      ∀ x : KreinPow ι H, HasSum (fun i ↦ T i (x i)) (S x) := by
  obtain ⟨S_A, hnorm, hSA⟩ :=
    lp.exists_clm_norm_le_hasSum_of_adjoint_bessel (fun i ↦ A.conjCLM (T i)) hK hbessel
  let S : KreinPow ι H →L[ℂ] H :=
    A.toCarrier.symm.toContinuousLinearMap.comp
      (S_A.comp (A.powEquiv (ι := ι)).toContinuousLinearMap)
  refine ⟨S, (A.pow.mapCLM A S).opNorm_le_bound hK fun v ↦ ?_, fun x ↦ ?_⟩
  · have hle := S_A.le_opNorm (A.powEquiv v.val)
    have h1 : ‖A.pow.mapCLM A S v‖ = ‖S_A (A.powEquiv v.val)‖ := by
      rw [AssocHilbert.mapCLM_apply]
      dsimp [S]
      rw [ContinuousLinearEquiv.apply_symm_apply]
    have h2 : ‖v‖ = ‖A.powEquiv v.val‖ := by
      rw [← A.pow_norm_eq, A.pow.norm_def]
      exact congrArg norm (AssocHilbert.Carrier.ext (A.pow.val_toCarrier v.val).symm)
    rw [h1, h2]; exact hle.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  · have hm := (hSA (A.powEquiv x)).map
      A.toCarrier.symm.toLinearMap.toAddMonoidHom A.toCarrier.symm.continuous
    refine hm.congr_fun fun i ↦ ?_
    change T i (x i) = A.toCarrier.symm (A.conjCLM (T i) (A.powEquiv x i))
    rw [A.powEquiv_apply, A.conjCLM_apply, A.toCarrier_symm_apply, A.val_toCarrier,
      A.val_toCarrier]

/-- Row synthesis characterization on `KreinPow ι H` in terms of `(A.conjCLM (T i)).adjoint`. -/
theorem exists_clm_hasSum_iff_adjoint_bessel (A : AssocHilbert H) (T : ι → H →L[ℂ] H) :
    (∃ S : KreinPow ι H →L[ℂ] H, ∀ x : KreinPow ι H, HasSum (fun i ↦ T i (x i)) (S x)) ↔
      ∃ K ≥ 0, ∀ u : A.Carrier, Summable (fun i ↦ ‖(A.conjCLM (T i)).adjoint u‖ ^ 2) ∧
        ∑' i, ‖(A.conjCLM (T i)).adjoint u‖ ^ 2 ≤ K ^ 2 * ‖u‖ ^ 2 :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨‖A.pow.mapCLM A S‖, norm_nonneg _,
      summable_adjoint_norm_sq_of_hasSum A T S hS⟩,
    fun ⟨_, hK, hb⟩ ↦
      let ⟨S, _, hS⟩ := exists_clm_norm_le_hasSum_of_adjoint_bessel A T hK hb; ⟨S, hS⟩⟩

/-- Row synthesis characterization on `KreinPow ι H` via `A.hilbertAdjoint (T i)` on `H`. -/
theorem exists_clm_hasSum_iff_hilbertAdjoint_bessel (A : AssocHilbert H) (T : ι → H →L[ℂ] H) :
    (∃ S : KreinPow ι H →L[ℂ] H, ∀ x : KreinPow ι H, HasSum (fun i ↦ T i (x i)) (S x)) ↔
      ∃ K ≥ 0, ∀ u : H, Summable (fun i ↦ A.norm (A.hilbertAdjoint (T i) u) ^ 2) ∧
        ∑' i, A.norm (A.hilbertAdjoint (T i) u) ^ 2 ≤ K ^ 2 * A.norm u ^ 2 := by
  rw [exists_clm_hasSum_iff_adjoint_bessel A T]
  refine ⟨fun ⟨K, hK, hb⟩ ↦ ⟨K, hK, fun u ↦ ?_⟩, fun ⟨K, hK, hb⟩ ↦ ⟨K, hK, fun u ↦ ?_⟩⟩
  · simpa [A.norm_hilbertAdjoint_apply, A.norm_def] using hb (A.toCarrier u)
  · have h := hb u.val
    simpa [A.norm_hilbertAdjoint_apply, A.norm_def,
      AssocHilbert.Carrier.ext (A.val_toCarrier u.val)] using h
end Synthesis
end KreinSpace.KreinPow

/-! ### Rademacher hypercube averaging and Bessel bounds for partial sums -/

namespace InnerProductSpace
section Rademacher

variable {ι : Type v} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Rademacher hypercube averaging identity**: averaging `‖∑_{i ∈ s} ± v_i‖ ^ 2` over all sign
choices `ε : s → Bool` yields `2 ^ s.card * ∑ i ∈ s, ‖v i‖ ^ 2`. -/
theorem sum_bool_norm_sum_sign_smul_sq [DecidableEq ι] (s : Finset ι) (v : ι → E) :
    ∑ ε : s → Bool, ‖∑ i : s, (if ε i then (1 : ℂ) else -1) • v i.1‖ ^ 2 =
      (2 : ℝ) ^ s.card * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    let aMem : ↥(insert a s) := ⟨a, Finset.mem_insert_self a s⟩
    let emb (j : ↥s) : ↥(insert a s) := ⟨j.1, Finset.mem_insert_of_mem j.2⟩
    let equivSign : (Bool × (s → Bool)) ≃ (↥(insert a s) → Bool) :=
      { toFun := fun p j ↦ if hj : j.1 = a then p.1 else
          p.2 ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hj⟩
        invFun := fun ε ↦ (ε aMem, fun j ↦ ε (emb j))
        left_inv := fun ⟨b, δ⟩ ↦ Prod.ext (by simp [aMem]) (funext fun j ↦ by
          have hne : j.1 ≠ a := fun h ↦ ha (h ▸ j.2); simp [emb, hne])
        right_inv := fun ε ↦ funext fun j ↦ by
          by_cases hj : j.1 = a
          · have hjeq : j = aMem := Subtype.ext hj; subst hjeq; simp [aMem]
          · simp [hj, emb] }
    rw [← equivSign.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have hsplit (b : Bool) (δ : s → Bool) :
        (∑ i : ↥(insert a s), (if equivSign (b, δ) i then (1 : ℂ) else -1) • v i.1) =
          (if b then (1 : ℂ) else -1) • v a +
            ∑ i : s, (if δ i then (1 : ℂ) else -1) • v i.1 := by
      let signOf (x : ι) : ℂ :=
        if x = a then (if b then 1 else -1)
        else if hxs : x ∈ s then (if δ ⟨x, hxs⟩ then 1 else -1) else 0
      have lhs_eq : (insert a s).attach.sum
          (fun i ↦ (if equivSign (b, δ) i then (1 : ℂ) else -1) • v i.1) =
          (insert a s).attach.sum (fun i ↦ signOf i.1 • v i.1) :=
        Finset.sum_congr rfl fun i _ ↦ by
          by_cases hia : i.1 = a
          · simp [equivSign, signOf, hia]
          · simp [equivSign, signOf, hia, (Finset.mem_insert.mp i.2).resolve_left hia]
      have rhs_eq : s.attach.sum (fun i ↦ signOf i.1 • v i.1) =
          s.attach.sum (fun i ↦ (if δ i then (1 : ℂ) else -1) • v i.1) :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hne : j.1 ≠ a := fun h ↦ ha (h ▸ j.2); simp [signOf, hne, j.2]
      change (insert a s).attach.sum _ = _ + s.attach.sum _
      rw [lhs_eq, Finset.sum_attach (insert a s) (fun x ↦ signOf x • v x),
        Finset.sum_insert ha, ← Finset.sum_attach s (fun x ↦ signOf x • v x), rhs_eq]
      simp [signOf]
    have hbool (δ : s → Bool) :
        (∑ b : Bool, ‖∑ i : ↥(insert a s),
            (if equivSign (b, δ) i then (1 : ℂ) else -1) • v i.1‖ ^ 2) =
          2 * (‖∑ i : s, (if δ i then (1 : ℂ) else -1) • v i.1‖ ^ 2 + ‖v a‖ ^ 2) := by
      simp_rw [hsplit _ δ]
      let S := ∑ i : s, (if δ i then (1 : ℂ) else -1) • v i.1
      rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ↓reduceIte]
      have ht : (1 : ℂ) • v a + S = S + v a := by rw [one_smul, add_comm]
      have hf : (-1 : ℂ) • v a + S = S - v a := by rw [neg_one_smul, sub_eq_add_neg, add_comm]
      rw [ht, hf]; exact parallelogram_law_with_norm (𝕜 := ℂ) S (v a)
    simp_rw [hbool]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ih, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ : Finset (s → Bool)).card = 2 ^ s.card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha, pow_succ]; ring

/-- Finite Bessel bound `∑ i ∈ s, ‖T i u‖ ^ 2 ≤ 4 * C ^ 2 * ‖u‖ ^ 2` from partial-sum bounds. -/
theorem norm_sq_finset_sum_le_of_norm_sum_le {F : Type w} [SeminormedAddCommGroup F]
    [NormedSpace ℂ F] (T : ι → F →L[ℂ] E) {C : ℝ}
    (hsum : ∀ t : Finset ι, ‖∑ i ∈ t, T i‖ ≤ C) (u : F) (s : Finset ι) :
    ∑ i ∈ s, ‖T i u‖ ^ 2 ≤ 4 * C ^ 2 * ‖u‖ ^ 2 := by
  classical
  have hterm (ε : s → Bool) :
      ‖∑ i : s, (if ε i then (1 : ℂ) else -1) • T i.1 u‖ ^ 2 ≤ 4 * C ^ 2 * ‖u‖ ^ 2 := by
    let sPos : Finset ι := (s.attach.filter fun i ↦ ε i).map ⟨Subtype.val, Subtype.val_injective⟩
    let sNeg : Finset ι := (s.attach.filter fun i ↦ !ε i).map ⟨Subtype.val, Subtype.val_injective⟩
    have hdecomp : (∑ i : s, (if ε i then (1 : ℂ) else -1) • T i.1 u) =
        (∑ i ∈ sPos, T i) u - (∑ i ∈ sNeg, T i) u := by
      simp only [sum_apply, sPos, sNeg, Finset.sum_map, Function.Embedding.coeFn_mk]
      change s.attach.sum (fun i ↦ (if ε i then (1 : ℂ) else -1) • T i.1 u) = _
      rw [← Finset.sum_filter_add_sum_filter_not s.attach (fun i ↦ ε i)]
      have h1 : (s.attach.filter fun i ↦ ε i).sum
          (fun i ↦ (if ε i then (1 : ℂ) else -1) • T i.1 u) =
          (s.attach.filter fun i ↦ ε i).sum (fun i ↦ T i.1 u) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      have h2 : (s.attach.filter fun i ↦ ¬(ε i = true)).sum
          (fun i ↦ (if ε i then (1 : ℂ) else -1) • T i.1 u) =
          -(s.attach.filter fun i ↦ !ε i).sum (fun i ↦ T i.1 u) := by
        have hflt : (s.attach.filter fun i ↦ ¬(ε i = true)) =
            s.attach.filter fun i ↦ !ε i := by ext; simp
        rw [hflt, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by
          have hfalse : ε i = false := by simpa using (Finset.mem_filter.mp hi).2
          simp [hfalse]
      rw [h1, h2, sub_eq_add_neg]
    have hnorm : ‖∑ i : s, (if ε i then (1 : ℂ) else -1) • T i.1 u‖ ≤ 2 * C * ‖u‖ := by
      rw [hdecomp]
      calc ‖(∑ i ∈ sPos, T i) u - (∑ i ∈ sNeg, T i) u‖
          ≤ ‖(∑ i ∈ sPos, T i) u‖ + ‖(∑ i ∈ sNeg, T i) u‖ := norm_sub_le _ _
        _ ≤ ‖∑ i ∈ sPos, T i‖ * ‖u‖ + ‖∑ i ∈ sNeg, T i‖ * ‖u‖ :=
            add_le_add ((∑ i ∈ sPos, T i).le_opNorm u) ((∑ i ∈ sNeg, T i).le_opNorm u)
        _ ≤ C * ‖u‖ + C * ‖u‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (hsum sPos) (norm_nonneg u))
              (mul_le_mul_of_nonneg_right (hsum sNeg) (norm_nonneg u))
        _ = 2 * C * ‖u‖ := by ring
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by ring)
  have havg : (2 : ℝ) ^ s.card * ∑ i ∈ s, ‖T i u‖ ^ 2 ≤
      (2 : ℝ) ^ s.card * (4 * C ^ 2 * ‖u‖ ^ 2) := by
    rw [← sum_bool_norm_sum_sign_smul_sq s (fun i ↦ T i u)]
    refine (Finset.sum_le_sum fun ε _ ↦ hterm ε).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat]
  exact le_of_mul_le_mul_left havg (by positivity)

/-- Square-summability and Bessel bound `∑' i, ‖T i u‖ ^ 2 ≤ 4 * C ^ 2 * ‖u‖ ^ 2`. -/
theorem summable_norm_sq_of_norm_sum_le {F : Type w} [SeminormedAddCommGroup F]
    [NormedSpace ℂ F] (T : ι → F →L[ℂ] E) {C : ℝ}
    (hsum : ∀ t : Finset ι, ‖∑ i ∈ t, T i‖ ≤ C) (u : F) :
    Summable (fun i ↦ ‖T i u‖ ^ 2) ∧ ∑' i, ‖T i u‖ ^ 2 ≤ 4 * C ^ 2 * ‖u‖ ^ 2 := by
  have hfin := norm_sq_finset_sum_le_of_norm_sum_le T hsum u
  exact ⟨summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin⟩
end Rademacher
end InnerProductSpace

namespace KreinSpace.AssocHilbert
section KreinRademacher

variable {ι : Type v} {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
  [KreinSpace H]

/-- Bessel bound `∑' i, A.norm (T i u) ^ 2 ≤ 4 * C ^ 2 * A.norm u ^ 2` from `A.opNorm` bounds. -/
theorem summable_norm_sq_of_opNorm_sum_le (A : AssocHilbert H) (T : ι → H →L[ℂ] H) {C : ℝ}
    (hsum : ∀ t : Finset ι, A.opNorm (∑ i ∈ t, T i) ≤ C) (u : H) :
    Summable (fun i ↦ A.norm (T i u) ^ 2) ∧
      ∑' i, A.norm (T i u) ^ 2 ≤ 4 * C ^ 2 * A.norm u ^ 2 := by
  have h := InnerProductSpace.summable_norm_sq_of_norm_sum_le (fun i ↦ A.conjCLM (T i))
    (fun t ↦ by rw [← A.conjCLM_sum, ← A.opNorm_def]; exact hsum t) (A.toCarrier u)
  simpa [A.conjCLM_apply, A.val_toCarrier, A.norm_def] using h

/-- Adjoint Bessel bound on `A.Carrier` from uniformly `A.opNorm`-bounded finite partial sums. -/
theorem summable_adjoint_norm_sq_of_opNorm_sum_le (A : AssocHilbert H) (T : ι → H →L[ℂ] H)
    {C : ℝ} (hsum : ∀ t : Finset ι, A.opNorm (∑ i ∈ t, T i) ≤ C) (u : A.Carrier) :
    Summable (fun i ↦ ‖(A.conjCLM (T i)).adjoint u‖ ^ 2) ∧
      ∑' i, ‖(A.conjCLM (T i)).adjoint u‖ ^ 2 ≤ 4 * C ^ 2 * ‖u‖ ^ 2 :=
  InnerProductSpace.summable_norm_sq_of_norm_sum_le (fun i ↦ (A.conjCLM (T i)).adjoint)
    (fun t ↦ by
      rw [← map_sum ContinuousLinearMap.adjoint, ContinuousLinearMap.adjoint.norm_map,
        ← A.conjCLM_sum, ← A.opNorm_def]; exact hsum t) u

/-- Bounded row synthesis operator `S : KreinPow ι H →L[ℂ] H` from bounded finite partial sums. -/
theorem exists_clm_hasSum_of_opNorm_sum_le (A : AssocHilbert H) (T : ι → H →L[ℂ] H) {C : ℝ}
    (hsum : ∀ t : Finset ι, A.opNorm (∑ i ∈ t, T i) ≤ C) :
    ∃ S : KreinPow ι H →L[ℂ] H, ‖A.pow.mapCLM A S‖ ≤ 2 * C ∧
      ∀ x : KreinPow ι H, HasSum (fun i ↦ T i (x i)) (S x) := by
  have hC : 0 ≤ C := (A.opNorm_nonneg _).trans (hsum ∅)
  refine KreinPow.exists_clm_norm_le_hasSum_of_adjoint_bessel A T (by positivity : 0 ≤ 2 * C)
    fun u ↦ ?_
  have hb := A.summable_adjoint_norm_sq_of_opNorm_sum_le T hsum u
  exact ⟨hb.1, by linarith [hb.2]⟩
end KreinRademacher
end KreinSpace.AssocHilbert

/-! ### Boundedness of finite partial sums of `HasSum` series and Banach–Steinhaus -/

section PartialSumsUBP

/-- Every Moore–Smith convergent series `HasSum f a` in a seminormed group has uniformly bounded
finite partial sums (over an arbitrary, possibly uncountable index type `ι`). -/
theorem HasSum.exists_norm_finset_sum_le {ι : Type v} {E : Type u} [SeminormedAddCommGroup E]
    {f : ι → E} {a : E} (hf : HasSum f a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : Finset ι, ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hf 1 one_pos
  have hsup {t : Finset ι} (ht : s₀ ⊆ t) : ‖∑ i ∈ t, f i‖ ≤ 1 + ‖a‖ := by
    have hd : ‖(∑ i ∈ t, f i) - a‖ < 1 := by simpa [dist_eq_norm] using hs₀ t ht
    calc ‖∑ i ∈ t, f i‖ = ‖((∑ i ∈ t, f i) - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖(∑ i ∈ t, f i) - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ 1 + ‖a‖ := add_le_add hd.le le_rfl
  refine ⟨(∑ i ∈ s₀, ‖f i‖) + (2 + 2 * ‖a‖), ?_, fun s ↦ ?_⟩
  · linarith [Finset.sum_nonneg fun i (_ : i ∈ s₀) ↦ norm_nonneg (f i), norm_nonneg a]
  · rw [← Finset.sdiff_union_inter s s₀, Finset.sum_union (Finset.disjoint_sdiff_inter s s₀)]
    have hdiff : ∑ i ∈ s \ s₀, f i = (∑ i ∈ s₀ ∪ s \ s₀, f i) - ∑ i ∈ s₀, f i := by
      rw [Finset.sum_union Finset.disjoint_sdiff, add_sub_cancel_left]
    have hpart₁ : ‖∑ i ∈ s \ s₀, f i‖ ≤ 2 + 2 * ‖a‖ := by
      rw [hdiff]
      exact (norm_sub_le _ _).trans
        (by linarith [hsup (Finset.subset_union_left (s₂ := s \ s₀)), hsup Finset.Subset.rfl])
    have hpart₂ : ‖∑ i ∈ s ∩ s₀, f i‖ ≤ ∑ i ∈ s₀, ‖f i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ ↦ norm_nonneg _)
    exact (norm_add_le _ _).trans (by linarith)

/-- Pointwise Moore–Smith convergence of `T : ι → E →L[ℂ] F` on a complete normed space `E`
implies uniform operator-norm boundedness of all finite partial sums. -/
theorem ContinuousLinearMap.exists_norm_finset_sum_le_of_hasSum {ι : Type v} {E : Type u}
    {F : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] (T : ι → E →L[ℂ] F)
    (h : ∀ x : E, ∃ y : F, HasSum (fun i ↦ T i x) y) :
    ∃ C > 0, ∀ s : Finset ι, ‖∑ i ∈ s, T i‖ ≤ C := by
  have hpt : ∀ x : E, ∃ M : ℝ, ∀ s : Finset ι, ‖(∑ i ∈ s, T i) x‖ ≤ M := fun x ↦
    let ⟨_, hy⟩ := h x; let ⟨M, _, hM⟩ := HasSum.exists_norm_finset_sum_le hy
    ⟨M, fun s ↦ by simpa [sum_apply] using hM s⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus (g := fun s : Finset ι ↦ ∑ i ∈ s, T i) hpt
  exact ⟨max C' 1, lt_of_lt_of_le one_pos (le_max_right C' 1),
    fun s ↦ (hC' s).trans (le_max_left C' 1)⟩

/-- On a complex Kreĭn space `H`, pointwise Moore–Smith convergence of `T : ι → H →L[ℂ] H` implies
uniform `A.opNorm`-boundedness of all finite partial sums. -/
theorem KreinSpace.AssocHilbert.exists_opNorm_finset_sum_le_of_hasSum {ι : Type v} {H : Type u}
    [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H] (A : AssocHilbert H)
    (T : ι → H →L[ℂ] H) (h : ∀ x : H, ∃ y : H, HasSum (fun i ↦ T i x) y) :
    ∃ C > 0, ∀ s : Finset ι, A.opNorm (∑ i ∈ s, T i) ≤ C := by
  have hA : ∀ u : A.Carrier, ∃ v : A.Carrier, HasSum (fun i ↦ A.conjCLM (T i) u) v := fun u ↦
    let ⟨y, hy⟩ := h u.val
    ⟨A.toCarrier y, (hy.map A.toCarrier.toLinearMap.toAddMonoidHom
      A.toCarrier.continuous).congr_fun fun i ↦ by
        change A.conjCLM (T i) u = A.toCarrier (T i u.val)
        rw [A.conjCLM_apply]⟩
  obtain ⟨C, hCpos, hC⟩ :=
    ContinuousLinearMap.exists_norm_finset_sum_le_of_hasSum (fun i ↦ A.conjCLM (T i)) hA
  exact ⟨C, hCpos, fun s ↦ by rw [AssocHilbert.opNorm_def, A.conjCLM_sum]; exact hC s⟩
end PartialSumsUBP

/-! ### Concrete non-degenerate indefinite and sharpness witnesses -/

namespace KreinSpace
section Witnesses

/-- Concrete geometric-series vectors in `KreinPow ℕ (WithLp 2 (ℂ × ℂ))` exhibiting positive
(`4 / 3`), negative (`-4 / 3`), and nonzero neutral (`0`) quadratic forms. -/
private theorem witness_kreinPow_geom_indefinite :
    let _ := ofProd ℂ ℂ
    ∃ xPos xNeg xNeut : KreinPow ℕ (WithLp 2 (ℂ × ℂ)),
      kreinInner xPos xPos = (4 / 3 : ℂ) ∧
      kreinInner xNeg xNeg = (-4 / 3 : ℂ) ∧
      xNeut ≠ 0 ∧ kreinInner xNeut xNeut = 0 ∧
      HasSum (fun n ↦ KreinPow.single n (xNeut n)) xNeut := by
  let _ := ofProd ℂ ℂ; let A := ofProdAssocHilbert ℂ ℂ
  have hgeom : Summable (fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ n) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (4 : ℝ)⁻¹ < 1)).summable
  have hnorm_half (n : ℕ) : ‖((2 : ℂ)⁻¹) ^ n‖ ^ 2 = ((4 : ℝ)⁻¹) ^ n := by
    rw [norm_pow, norm_inv, Complex.norm_ofNat, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hsq (v₀ : WithLp 2 (ℂ × ℂ)) :
      IsSquareSummable (fun n : ℕ ↦ (((2 : ℂ)⁻¹) ^ n) • v₀) := by
    have hrew : (fun n : ℕ ↦ A.norm ((((2 : ℂ)⁻¹) ^ n) • v₀) ^ 2) =
        fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ n * A.norm v₀ ^ 2 :=
      funext fun n ↦ by rw [A.norm_smul, mul_pow, hnorm_half]
    exact ⟨A, hrew ▸ hgeom.mul_right (A.norm v₀ ^ 2)⟩
  let uPos : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 0)
  let uNeg : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (0, 1)
  let xPos : KreinPow ℕ (WithLp 2 (ℂ × ℂ)) := ⟨fun n ↦ (((2 : ℂ)⁻¹) ^ n) • uPos, hsq uPos⟩
  let xNeg : KreinPow ℕ (WithLp 2 (ℂ × ℂ)) := ⟨fun n ↦ (((2 : ℂ)⁻¹) ^ n) • uNeg, hsq uNeg⟩
  let xNeut : KreinPow ℕ (WithLp 2 (ℂ × ℂ)) := xPos + xNeg
  have hquad (v₀ : WithLp 2 (ℂ × ℂ)) :
      (∑' n : ℕ, kreinInner ((((2 : ℂ)⁻¹) ^ n) • v₀) ((((2 : ℂ)⁻¹) ^ n) • v₀)) =
        (4 / 3 : ℂ) * kreinInner v₀ v₀ := by
    have hrew : (fun n : ℕ ↦ kreinInner ((((2 : ℂ)⁻¹) ^ n) • v₀) ((((2 : ℂ)⁻¹) ^ n) • v₀)) =
        fun n : ℕ ↦ (((4 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * kreinInner v₀ v₀ := funext fun n ↦ by
      rw [kreinInner_smul_left, kreinInner_smul_right, ← mul_assoc, Complex.conj_mul',
        ← Complex.ofReal_pow, hnorm_half]
    rw [hrew, tsum_mul_right, (Complex.hasSum_ofReal.mpr hgeom.hasSum).tsum_eq,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num : (4 : ℝ)⁻¹ < 1)]; norm_num
  refine ⟨xPos, xNeg, xNeut, ?_, ?_, ?_, ?_, KreinPow.hasSum_single xNeut⟩
  · rw [kreinPow_kreinInner_eq_tsum]; simp only [KreinPow.mk_apply, xPos]
    rw [hquad uPos, ofProd_kreinInner]; simp [uPos]
  · rw [kreinPow_kreinInner_eq_tsum]; simp only [KreinPow.mk_apply, xNeg]
    rw [hquad uNeg, ofProd_kreinInner]; simp [uNeg]; ring
  · intro h0
    have hc : (xNeut 0).fst = 0 := congrArg WithLp.fst (congrArg (fun v ↦ v 0) h0)
    change (1 : ℂ) • (1 : ℂ) + (1 : ℂ) • (0 : ℂ) = 0 at hc; norm_num at hc
  · rw [kreinPow_kreinInner_eq_tsum]
    have hrew : (fun n : ℕ ↦ kreinInner (xNeut n) (xNeut n)) =
        fun n : ℕ ↦ kreinInner ((((2 : ℂ)⁻¹) ^ n) • (uPos + uNeg))
          ((((2 : ℂ)⁻¹) ^ n) • (uPos + uNeg)) := by
      ext n; simp [xNeut, xPos, xNeg, smul_add]
    rw [hrew, hquad (uPos + uNeg), ofProd_kreinInner]; simp [uPos, uNeg]

/-- **Row-synthesis vs partial-sum sharpness witness**: on `H = lp (fun _ : ℕ ↦ ℂ) 2`, the
rank-one operators `R n x = ⟪e 0, x⟫_ℂ • e n` admit a bounded row synthesis operator
`KreinPow ℕ H →L[ℂ] H`, whereas `‖∑ k ∈ Finset.range N, R k‖ = √N` is unbounded in `N`. -/
private theorem witness_row_synthesis_unbounded_partial_sums :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let _ := ofHilbert H
    let e : ℕ → H := fun n ↦ lp.single 2 n (1 : ℂ)
    let R : ℕ → H →L[ℂ] H := fun n ↦ (innerSL ℂ (e 0)).smulRight (e n)
    (∃ S : KreinPow ℕ H →L[ℂ] H, ∀ x : KreinPow ℕ H, HasSum (fun n ↦ R n (x n)) (S x)) ∧
      (∀ N : ℕ, ‖∑ k ∈ Finset.range N, R k‖ = Real.sqrt N) ∧
      ¬ ∃ C : ℝ, ∀ s : Finset ℕ, ‖∑ k ∈ s, R k‖ ≤ C := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2; let _ := ofHilbert H
  let A : AssocHilbert H := ofSymmetryAssocHilbert H (ContinuousLinearMap.id ℂ H)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl) rfl
  let e : ℕ → H := fun n ↦ lp.single 2 n (1 : ℂ)
  let R : ℕ → H →L[ℂ] H := fun n ↦ (innerSL ℂ (e 0)).smulRight (e n)
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hp2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have he_norm (n : ℕ) : ‖e n‖ = 1 := by simp [e, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  have hRadj (n : ℕ) (u : A.Carrier) :
      (A.conjCLM (R n)).adjoint u = A.toCarrier (⟪e n, u.val⟫_ℂ • e 0) := by
    refine ext_inner_right ℂ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, A.conjCLM_apply]
    rw [AssocHilbert.Carrier.inner_eq, AssocHilbert.Carrier.inner_eq, A.val_toCarrier,
      A.val_toCarrier]
    change ⟪u.val, ⟪e 0, v.val⟫_ℂ • e n⟫_ℂ = ⟪⟪e n, u.val⟫_ℂ • e 0, v.val⟫_ℂ
    rw [inner_smul_right, inner_smul_left, inner_conj_symm]; ring
  have hinner_en (n : ℕ) (w : H) : ⟪e n, w⟫_ℂ = w n := by rw [lp.inner_single_left]; simp
  have hnormN (N : ℕ) : ‖∑ k ∈ Finset.range N, R k‖ = Real.sqrt N := by
    have hsum_apply (w : H) :
        (∑ k ∈ Finset.range N, R k) w = (w 0) • ∑ k ∈ Finset.range N, e k := by
      simp only [sum_apply, R, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, hinner_en, ← Finset.smul_sum]
    have hsum_e_norm : ‖∑ k ∈ Finset.range N, e k‖ = Real.sqrt N := by
      have hsq := lp.norm_sum_single hp (fun _ : ℕ ↦ (1 : ℂ)) (Finset.range N)
      rw [hp2, Real.rpow_two] at hsq
      have h1 : (∑ _k ∈ Finset.range N, ‖(1 : ℂ)‖ ^ (2 : ℝ)) = (N : ℝ) := by simp
      rw [h1] at hsq
      exact ((Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg N) (norm_nonneg _)).mpr hsq.symm).symm
    refine le_antisymm
      ((∑ k ∈ Finset.range N, R k).opNorm_le_bound (Real.sqrt_nonneg N) fun w ↦ ?_) ?_
    · rw [hsum_apply, norm_smul, hsum_e_norm, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) w 0) (Real.sqrt_nonneg N)
    · have hle := (∑ k ∈ Finset.range N, R k).le_opNorm (e 0)
      have he00 : (e 0 : ℕ → ℂ) 0 = 1 := lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
      rw [hsum_apply, he00, one_smul, hsum_e_norm, he_norm 0, mul_one] at hle; exact hle
  refine ⟨?_, hnormN, ?_⟩
  · refine (KreinPow.exists_clm_hasSum_iff_adjoint_bessel A R).mpr ⟨1, zero_le_one, fun u ↦ ?_⟩
    have hnorm_adj (n : ℕ) : ‖(A.conjCLM (R n)).adjoint u‖ ^ 2 = ‖u.val n‖ ^ 2 := by
      rw [hRadj n u, AssocHilbert.Carrier.norm_eq, A.val_toCarrier]
      change ‖⟪e n, u.val⟫_ℂ • e 0‖ ^ 2 = _
      rw [norm_smul, he_norm, mul_one, hinner_en]
    simp_rw [hnorm_adj]
    refine ⟨memℓp_two_iff_summable_sq.mp (lp.memℓp u.val), ?_⟩
    rw [← lp_norm_sq_eq_tsum u.val, one_pow, one_mul]; exact le_rfl
  · rintro ⟨C, hC⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 ^ 2)
    have hle : Real.sqrt N ≤ max C 0 := (hnormN N ▸ hC (Finset.range N)).trans (le_max_left C 0)
    have hsq : (N : ℝ) ≤ max C 0 ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg N)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg N) hle 2)
    exact not_lt_of_ge hsq hN
end Witnesses
end KreinSpace

end PaperLib
