module

public import PaperLib.Analysis.CStarCategory.AdditiveHull
public import PaperLib.Analysis.CStarCategory.HilbertModule
public import PaperLib.Analysis.CStarCategory.IdempotentCompletion

/-!
# Bounded Adjointable Operators and the $C^*$-Category $\mathsf{Hilb}(\mathcal{A})$

This module constructs the unital $C^*$-categories of bounded adjointable operators between
(large and small) right Hilbert modules over a possibly non-unital $C^*$-category
`A : CStarCategory.{u, v}`, establishes the vector positivity criterion, positive operator
inner-product inequalities, and surjective inner-product-preserving unitary criterion, constructs
finite $*$-direct sums and projection splittings proving that `A.hilbCategory` admits all finite
$*$-direct sums and is idempotent complete, and defines finitely generated free and projective
right Hilbert `A`-modules.

## Main declarations

* `CStarCategory.LargeAdjointableOp`, `CStarCategory.LargeAdjointableOp.ofAdjoint`,
  `CStarCategory.LargeAdjointableOp.map_act_of_isAdjoint`,
  `CStarCategory.LargeAdjointableOp.adj_unique`, `CStarCategory.hilbLargeCategory`,
  `CStarCategory.hilbLargeCategory_nonneg_iff`
* `CStarCategory.AdjointableOp`, `CStarCategory.AdjointableOp.toLarge`,
  `CStarCategory.AdjointableOp.ofLarge`, `CStarCategory.AdjointableOp.toLargeLinearIsometryEquiv`,
  `CStarCategory.hilbCategory`, `CStarCategory.instHasIdentitiesHilbCategory`
* `CStarCategory.AdjointableOp.nonneg_iff_inner_nonneg`,
  `CStarCategory.AdjointableOp.inner_app_le_norm_smul`,
  `CStarCategory.AdjointableOp.norm_inner_app_le_of_le`,
  `CStarCategory.AdjointableOp.inner_app_self_le_norm_sq_smul`,
  `CStarCategory.AdjointableOp.isUnitary_iff`,
  `CStarCategory.AdjointableOp.unitaryIsoOfSurjectiveInnerPreserving`
* `CStarCategory.HasFiniteDirectSums`, `CStarCategory.LargeRightHilbertModule.DirectSumSpace`,
  `CStarCategory.LargeRightHilbertModule.directSum`,
  `CStarCategory.LargeRightHilbertModule.directSumIn`,
  `CStarCategory.RightHilbertModule.directSum`, `CStarCategory.RightHilbertModule.directSumIn`,
  `CStarCategory.RightHilbertModule.isDirectSum_directSum`,
  `CStarCategory.hasFiniteDirectSums_hilbCategory`
* `CStarCategory.RightHilbertModule.rangeSubmodule`, `CStarCategory.RightHilbertModule.rangeModule`,
  `CStarCategory.RightHilbertModule.rangeIncl`, `CStarCategory.RightHilbertModule.kerModule`,
  `CStarCategory.RightHilbertModule.rangeKerIso`, `CStarCategory.isIdempotentComplete_hilbCategory`
* `CStarCategory.RightHilbertModule.IsFinGenFree`,
  `CStarCategory.RightHilbertModule.IsFinGenProjective`,
  `CStarCategory.RightHilbertModule.IsFinGenFree.isFinGenProjective`,
  `CStarCategory.RightHilbertModule.isFinGenProjective_iff_isometry_to_free`
* `CStarCategory.hilbCategory_complex_witnesses`,
  `CStarCategory.not_hasFiniteDirectSums_ofCStarAlgebra_complex`,
  `CStarCategory.isFinGenProjective_not_isFinGenFree_prod_complex`
-/

@[expose] public section

namespace CStarCategory

open Filter Topology

universe u v

/-! ### Bounded adjointable operators on large right Hilbert modules -/

/-- A bounded adjointable operator between large right Hilbert `A`-modules
(`\label{def:csc-hilbert-module}`(iii)). -/
structure LargeAdjointableOp {A : CStarCategory.{u, v}}
    (E F : LargeRightHilbertModule.{u, v} A) where
  /-- Component continuous $\mathbb{C}$-linear maps `E.carrier x →L[ℂ] F.carrier x`. -/
  app : ∀ x : A.Obj, E.carrier x →L[ℂ] F.carrier x
  /-- Component continuous $\mathbb{C}$-linear adjoint maps `F.carrier x →L[ℂ] E.carrier x`. -/
  adj : ∀ x : A.Obj, F.carrier x →L[ℂ] E.carrier x
  /-- Naturality with respect to the right `A`-action. -/
  map_act : ∀ {x y : A.Obj} (e : E.carrier y) (a : A.Hom x y),
    app x (E.act e a) = F.act (app y e) a
  /-- Adjointness relation `F.inner (app y e) f = E.inner e (adj x f)`. -/
  isAdjoint : ∀ {x y : A.Obj} (e : E.carrier y) (f : F.carrier x),
    F.inner (app y e) f = E.inner e (adj x f)
  /-- Uniform operator-norm bound across all objects `x : A.Obj`. -/
  bdd : ∃ C : ℝ, ∀ x : A.Obj, ‖app x‖ ≤ C

namespace LargeAdjointableOp
section Basic
variable {A : CStarCategory.{u, v}} {E F G H : LargeRightHilbertModule.{u, v} A}

@[ext] theorem ext {T₁ T₂ : LargeAdjointableOp E F} (h : ∀ x e, T₁.app x e = T₂.app x e) :
    T₁ = T₂ := by
  have happ : T₁.app = T₂.app := funext fun x ↦ ContinuousLinearMap.ext (h x)
  have hadj : T₁.adj = T₂.adj := funext fun x ↦ ContinuousLinearMap.ext fun f ↦
    E.ext_inner_left fun e ↦ by rw [← T₁.isAdjoint, ← T₂.isAdjoint, happ]
  cases T₁; cases T₂; congr

lemma app_injective : Function.Injective (fun T : LargeAdjointableOp E F ↦ T.app) :=
  fun _ _ h ↦ ext fun x e ↦ congrArg (fun f ↦ f x e) h

/-- Right `A`-linearity follows automatically from the adjointness relation. -/
theorem map_act_of_isAdjoint (app : ∀ x : A.Obj, E.carrier x → F.carrier x)
    (adj : ∀ x : A.Obj, F.carrier x → E.carrier x)
    (isAdjoint : ∀ {x y : A.Obj} (e : E.carrier y) (f : F.carrier x),
      F.inner (app y e) f = E.inner e (adj x f))
    {x y : A.Obj} (e : E.carrier y) (a : A.Hom x y) : app x (E.act e a) = F.act (app y e) a :=
  F.ext_inner_right fun g ↦ by
    rw [isAdjoint (E.act e a) g, E.inner_act_left, ← isAdjoint e g, F.inner_act_left]

/-- Construct a `LargeAdjointableOp` solely from `app`, `adj`, the adjointness relation, and a
uniform norm bound; right `A`-linearity is inferred automatically. -/
def ofAdjoint (app : ∀ x : A.Obj, E.carrier x →L[ℂ] F.carrier x)
    (adj : ∀ x : A.Obj, F.carrier x →L[ℂ] E.carrier x)
    (isAdjoint : ∀ {x y : A.Obj} (e : E.carrier y) (f : F.carrier x),
      F.inner (app y e) f = E.inner e (adj x f))
    (bdd : ∃ C : ℝ, ∀ x : A.Obj, ‖app x‖ ≤ C) : LargeAdjointableOp E F :=
  ⟨app, adj, map_act_of_isAdjoint (fun x ↦ app x) (fun x ↦ adj x) isAdjoint, isAdjoint, bdd⟩

@[simp, grind =] lemma ofAdjoint_app {app adj isAdjoint bdd} (x : A.Obj) :
    (ofAdjoint (E := E) (F := F) app adj isAdjoint bdd).app x = app x := rfl
@[simp, grind =] lemma ofAdjoint_adj {app adj isAdjoint bdd} (x : A.Obj) :
    (ofAdjoint (E := E) (F := F) app adj isAdjoint bdd).adj x = adj x := rfl

/-- Automatic right `A`-module linearity of the adjoint `T.adj`. -/
theorem adj_map_act (T : LargeAdjointableOp E F) {x y : A.Obj} (f : F.carrier y) (a : A.Hom x y) :
    T.adj x (F.act f a) = E.act (T.adj y f) a :=
  E.ext_inner_left fun e ↦ by rw [← T.isAdjoint, F.inner_act_right, T.isAdjoint, E.inner_act_right]

/-- Uniqueness of the adjoint map `T.adj` determined by the inner-product identity. -/
theorem adj_unique (T : LargeAdjointableOp E F) {adj' : ∀ x : A.Obj, F.carrier x → E.carrier x}
    (hadj' : ∀ {x y : A.Obj} (e : E.carrier y) (f : F.carrier x),
      F.inner (T.app y e) f = E.inner e (adj' x f)) (x : A.Obj) (f : F.carrier x) :
    adj' x f = T.adj x f := E.ext_inner_left fun e ↦ by rw [← hadj', T.isAdjoint]

lemma isAdjoint_right (T : LargeAdjointableOp E F) {x y : A.Obj} (f : F.carrier y)
    (e : E.carrier x) : E.inner (T.adj y f) e = F.inner f (T.app x e) := by
  rw [E.inner_symm, ← T.isAdjoint, F.inner_symm, A.starHom_involutive]

lemma norm_adj_le_of_forall (T : LargeAdjointableOp E F) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : A.Obj, ‖T.app x‖ ≤ C) (x : A.Obj) : ‖T.adj x‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 fun f ↦ by
    by_cases hf : T.adj x f = 0; · rw [hf, norm_zero]; exact mul_nonneg hC0 (norm_nonneg _)
    have hpos : 0 < ‖T.adj x f‖ := norm_pos_iff.mpr hf
    have hsq : ‖T.adj x f‖ ^ 2 ≤ C * ‖f‖ * ‖T.adj x f‖ := by
      rw [E.norm_sq_eq, T.isAdjoint_right]
      have h1 := F.norm_inner_le f (T.app x (T.adj x f))
      have h2 : ‖T.app x (T.adj x f)‖ ≤ C * ‖T.adj x f‖ :=
        ((T.app x).le_opNorm _).trans (by gcongr; exact hC x)
      nlinarith [norm_nonneg f]
    nlinarith

/-- Identity adjointable operator on `E`. -/
def id (E : LargeRightHilbertModule.{u, v} A) : LargeAdjointableOp E E :=
  ⟨fun _ ↦ ContinuousLinearMap.id ℂ _, fun _ ↦ ContinuousLinearMap.id ℂ _, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl, ⟨1, fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)⟩⟩

@[simp, grind =] lemma id_app (x : A.Obj) (e : E.carrier x) : (id E).app x e = e := rfl
@[simp, grind =] lemma id_adj (x : A.Obj) (e : E.carrier x) : (id E).adj x e = e := rfl

/-- Composition of large adjointable operators. -/
def comp (S : LargeAdjointableOp F G) (T : LargeAdjointableOp E F) : LargeAdjointableOp E G where
  app x := S.app x ∘L T.app x; adj x := T.adj x ∘L S.adj x
  map_act e a := by simp [T.map_act, S.map_act]
  isAdjoint e f := by simp [S.isAdjoint, T.isAdjoint]
  bdd := let ⟨C₁, h₁⟩ := S.bdd; let ⟨C₂, h₂⟩ := T.bdd; ⟨max C₁ 0 * max C₂ 0, fun x ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ((h₁ x).trans (le_max_left _ _))
      ((h₂ x).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))⟩

@[simp, grind =] lemma comp_app (S : LargeAdjointableOp F G) (T : LargeAdjointableOp E F)
    (x : A.Obj) (e : E.carrier x) : (S.comp T).app x e = S.app x (T.app x e) := rfl
@[simp, grind =] lemma comp_adj (S : LargeAdjointableOp F G) (T : LargeAdjointableOp E F)
    (x : A.Obj) (g : G.carrier x) : (S.comp T).adj x g = T.adj x (S.adj x g) := rfl
@[simp, grind =] lemma id_comp (T : LargeAdjointableOp E F) : (id F).comp T = T := ext fun _ _ ↦ rfl
@[simp, grind =] lemma comp_id (T : LargeAdjointableOp E F) : T.comp (id E) = T := ext fun _ _ ↦ rfl
lemma comp_assoc (R : LargeAdjointableOp G H) (S : LargeAdjointableOp F G)
    (T : LargeAdjointableOp E F) : (R.comp S).comp T = R.comp (S.comp T) := ext fun _ _ ↦ rfl

/-- Adjoint of `T : LargeAdjointableOp E F` as an operator `F → E`. -/
def symm (T : LargeAdjointableOp E F) : LargeAdjointableOp F E :=
  ⟨T.adj, T.app, T.adj_map_act, T.isAdjoint_right, let ⟨C, hC⟩ := T.bdd; ⟨max C 0,
    norm_adj_le_of_forall T (le_max_right _ _) fun x ↦ (hC x).trans (le_max_left _ _)⟩⟩

@[simp, grind =] lemma symm_app (T : LargeAdjointableOp E F) (x : A.Obj) (f : F.carrier x) :
    T.symm.app x f = T.adj x f := rfl
@[simp, grind =] lemma symm_adj (T : LargeAdjointableOp E F) (x : A.Obj) (e : E.carrier x) :
    T.symm.adj x e = T.app x e := rfl
@[simp, grind =] lemma symm_symm (T : LargeAdjointableOp E F) : T.symm.symm = T := rfl
@[simp, grind =] lemma symm_id (E : LargeRightHilbertModule.{u, v} A) : (id E).symm = id E := rfl
@[simp, grind =] lemma symm_comp (S : LargeAdjointableOp F G) (T : LargeAdjointableOp E F) :
    (S.comp T).symm = T.symm.comp S.symm := ext fun _ _ ↦ rfl

instance instZero : Zero (LargeAdjointableOp E F) :=
  ⟨⟨0, 0, fun _ _ ↦ by simp, fun _ _ ↦ by simp, ⟨0, fun _ ↦ by simp⟩⟩⟩
instance instAdd : Add (LargeAdjointableOp E F) := ⟨fun S T ↦ ⟨S.app + T.app, S.adj + T.adj,
  fun _ _ ↦ by simp [S.map_act, T.map_act],
  fun _ _ ↦ by simp [S.isAdjoint, T.isAdjoint, E.inner_add_right],
  let ⟨C₁, h₁⟩ := S.bdd; let ⟨C₂, h₂⟩ := T.bdd
  ⟨C₁ + C₂, fun x ↦ (norm_add_le _ _).trans (add_le_add (h₁ x) (h₂ x))⟩⟩⟩
instance instNeg : Neg (LargeAdjointableOp E F) :=
  ⟨fun T ↦ ⟨-T.app, -T.adj, fun _ _ ↦ by simp [T.map_act], fun _ _ ↦ by simp [T.isAdjoint],
    let ⟨C, hC⟩ := T.bdd; ⟨C, fun x ↦ by simpa using hC x⟩⟩⟩
instance instSub : Sub (LargeAdjointableOp E F) := ⟨fun S T ↦ ⟨S.app - T.app, S.adj - T.adj,
  fun _ _ ↦ by simp [S.map_act, T.map_act],
  fun _ _ ↦ by simp [S.isAdjoint, T.isAdjoint, E.inner_sub_right],
  let ⟨C₁, h₁⟩ := S.bdd; let ⟨C₂, h₂⟩ := T.bdd
  ⟨C₁ + C₂, fun x ↦ (norm_sub_le _ _).trans (add_le_add (h₁ x) (h₂ x))⟩⟩⟩
instance instSMulComplex : SMul ℂ (LargeAdjointableOp E F) := ⟨fun c T ↦ ⟨c • T.app, star c • T.adj,
  fun _ _ ↦ by simp [T.map_act],
  fun _ _ ↦ by simp [F.inner_smul_left, E.inner_smul_right, T.isAdjoint],
  let ⟨C, hC⟩ := T.bdd; ⟨‖c‖ * max C 0, fun x ↦ (norm_smul c (T.app x)).le.trans
    (mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _)) (norm_nonneg c))⟩⟩⟩
instance instSMulNat : SMul ℕ (LargeAdjointableOp E F) := ⟨fun n T ↦ (n : ℂ) • T⟩
instance instSMulInt : SMul ℤ (LargeAdjointableOp E F) := ⟨fun n T ↦ (n : ℂ) • T⟩

instance instAddCommGroup : AddCommGroup (LargeAdjointableOp E F) :=
  app_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ n ↦ funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ Nat.cast_smul_eq_nsmul ℂ n _)
    (fun _ n ↦ funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ Int.cast_smul_eq_zsmul ℂ n _)

/-- Additive homomorphism sending `T` to its component map family `T.app`. -/
def toAppAddHom : LargeAdjointableOp E F →+ (∀ x : A.Obj, E.carrier x →L[ℂ] F.carrier x) :=
  ⟨⟨fun T ↦ T.app, rfl⟩, fun _ _ ↦ rfl⟩

instance instModuleComplex : Module ℂ (LargeAdjointableOp E F) :=
  Function.Injective.module ℂ toAppAddHom app_injective fun _ _ ↦ rfl

/-- `NormedSpace.Core` for the uniform operator norm `‖T‖ = ⨆ x, ‖T.app x‖`. -/
theorem normedSpaceCore :
    @NormedSpace.Core ℂ (LargeAdjointableOp E F) _ _ _ ⟨fun T ↦ ⨆ x : A.Obj, ‖T.app x‖⟩ :=
  let _ : Norm (LargeAdjointableOp E F) := ⟨fun T ↦ ⨆ x : A.Obj, ‖T.app x‖⟩
  have hnn : ∀ T : LargeAdjointableOp E F, 0 ≤ ‖T‖ := fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hle : ∀ (T : LargeAdjointableOp E F) (x : A.Obj), ‖T.app x‖ ≤ ‖T‖ := fun T x ↦
    let ⟨C, hC⟩ := T.bdd; le_ciSup ⟨C, Set.forall_mem_range.mpr hC⟩ x
  have hsup : ∀ (T : LargeAdjointableOp E F) (C : ℝ), 0 ≤ C → (∀ x, ‖T.app x‖ ≤ C) → ‖T‖ ≤ C :=
    fun _ _ hC0 hC ↦ Real.iSup_le hC hC0
  { norm_nonneg := hnn
    norm_eq_zero_iff := fun T ↦ ⟨fun h ↦ ext fun x e ↦
        congrArg (· e) (norm_eq_zero.mp (le_antisymm (h ▸ hle T x) (norm_nonneg _))),
      fun h ↦ h ▸ le_antisymm (hsup _ 0 le_rfl fun _ ↦
        by change ‖(0 : _ →L[ℂ] _)‖ ≤ 0; simp) (hnn 0)⟩
    norm_smul := fun c T ↦ le_antisymm (hsup _ (‖c‖ * ‖T‖) (mul_nonneg (norm_nonneg c) (hnn T))
        fun x ↦ by change ‖c • T.app x‖ ≤ _; rw [norm_smul]; gcongr; exact hle T x) <| by
      by_cases hc : c = 0; · subst hc; rw [norm_zero, zero_mul]; exact hnn _
      rw [mul_comm, ← le_div_iff₀ (norm_pos_iff.mpr hc), div_eq_inv_mul]
      refine hsup _ _ (mul_nonneg (inv_nonneg.mpr (norm_nonneg c)) (hnn (c • T))) fun x ↦ ?_
      exact (le_of_eq (by change _ = ‖c‖⁻¹ * ‖c • T.app x‖; rw [norm_smul]; field_simp)).trans
        (mul_le_mul_of_nonneg_left (hle (c • T) x) (inv_nonneg.mpr (norm_nonneg c)))
    norm_triangle := fun S T ↦ hsup _ (‖S‖ + ‖T‖) (add_nonneg (hnn S) (hnn T))
      fun x ↦ (norm_add_le _ _).trans (add_le_add (hle S x) (hle T x)) }

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (LargeAdjointableOp E F) :=
  @NormedAddCommGroup.ofCore ℂ _ _ _ _ ⟨fun T ↦ ⨆ x : A.Obj, ‖T.app x‖⟩ normedSpaceCore
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (LargeAdjointableOp E F) :=
  NormedSpace.ofCore normedSpaceCore

@[simp, grind =] lemma zero_app (x : A.Obj) : (0 : LargeAdjointableOp E F).app x = 0 := rfl
@[simp, grind =] lemma add_app (S T : LargeAdjointableOp E F) (x : A.Obj) :
    (S + T).app x = S.app x + T.app x := rfl
@[simp, grind =] lemma neg_app (T : LargeAdjointableOp E F) (x : A.Obj) : (-T).app x = -T.app x :=
  rfl
@[simp, grind =] lemma sub_app (S T : LargeAdjointableOp E F) (x : A.Obj) :
    (S - T).app x = S.app x - T.app x := rfl
@[simp, grind =] lemma smul_app (c : ℂ) (T : LargeAdjointableOp E F) (x : A.Obj) :
    (c • T).app x = c • T.app x := rfl
@[simp, grind =] lemma zero_adj (x : A.Obj) : (0 : LargeAdjointableOp E F).adj x = 0 := rfl
@[simp, grind =] lemma add_adj (S T : LargeAdjointableOp E F) (x : A.Obj) :
    (S + T).adj x = S.adj x + T.adj x := rfl
@[simp, grind =] lemma neg_adj (T : LargeAdjointableOp E F) (x : A.Obj) : (-T).adj x = -T.adj x :=
  rfl
@[simp, grind =] lemma sub_adj (S T : LargeAdjointableOp E F) (x : A.Obj) :
    (S - T).adj x = S.adj x - T.adj x := rfl
@[simp, grind =] lemma smul_adj (c : ℂ) (T : LargeAdjointableOp E F) (x : A.Obj) :
    (c • T).adj x = star c • T.adj x := rfl

lemma norm_def (T : LargeAdjointableOp E F) : ‖T‖ = ⨆ x : A.Obj, ‖T.app x‖ := rfl
lemma norm_app_le (T : LargeAdjointableOp E F) (x : A.Obj) : ‖T.app x‖ ≤ ‖T‖ :=
  let ⟨C, hC⟩ := T.bdd; le_ciSup ⟨C, Set.forall_mem_range.mpr hC⟩ x
lemma norm_le_of_forall {T : LargeAdjointableOp E F} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : A.Obj, ‖T.app x‖ ≤ C) : ‖T‖ ≤ C := Real.iSup_le hC hC0
lemma le_opNorm (T : LargeAdjointableOp E F) {x : A.Obj} (e : E.carrier x) :
    ‖T.app x e‖ ≤ ‖T‖ * ‖e‖ :=
  ((T.app x).le_opNorm e).trans (mul_le_mul_of_nonneg_right (T.norm_app_le x) (norm_nonneg e))

@[simp, grind =] lemma norm_symm (T : LargeAdjointableOp E F) : ‖T.symm‖ = ‖T‖ := le_antisymm
  (norm_le_of_forall (norm_nonneg _) (norm_adj_le_of_forall T (norm_nonneg _) T.norm_app_le))
  ((norm_le_of_forall (norm_nonneg _) (norm_adj_le_of_forall T.symm (norm_nonneg _)
    T.symm.norm_app_le)).trans_eq (by simp))

lemma norm_comp_le (S : LargeAdjointableOp F G) (T : LargeAdjointableOp E F) :
    ‖S.comp T‖ ≤ ‖S‖ * ‖T‖ := norm_le_of_forall (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x ↦
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (S.norm_app_le x) (T.norm_app_le x) (norm_nonneg _) (norm_nonneg _))

lemma norm_star_comp_self (T : LargeAdjointableOp E F) : ‖T.symm.comp T‖ = ‖T‖ ^ 2 := by
  refine le_antisymm ((norm_comp_le _ _).trans_eq (by rw [norm_symm, sq])) ?_
  have hle : ‖T‖ ≤ √‖T.symm.comp T‖ := norm_le_of_forall (Real.sqrt_nonneg _) fun x ↦
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun e ↦
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp <| by
        rw [F.norm_sq_eq, T.isAdjoint]
        calc ‖E.inner e ((T.symm.comp T).app x e)‖ ≤ ‖e‖ * (‖T.symm.comp T‖ * ‖e‖) :=
              (E.norm_inner_le _ _).trans (by gcongr; exact (T.symm.comp T).le_opNorm _)
          _ = (√‖T.symm.comp T‖ * ‖e‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; ring
  simpa [Real.sq_sqrt (norm_nonneg _)] using pow_le_pow_left₀ (norm_nonneg T) hle 2

noncomputable instance instCompleteSpace : CompleteSpace (LargeAdjointableOp E F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcm : ∀ {X Y : LargeRightHilbertModule.{u, v} A}
      (f : ℕ → ∀ x, X.carrier x →L[ℂ] Y.carrier x),
      (∀ m n x, ‖f m x - f n x‖ ≤ ‖u m - u n‖) → ∀ x, CauchySeq fun n ↦ f n x :=
    fun f h x ↦ Metric.cauchySeq_iff.mpr fun ε hε ↦ let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      ⟨N, fun m hm n hn ↦ (dist_eq_norm (f m x) (f n x)).trans_lt
        ((h m n x).trans_lt ((dist_eq_norm (u m) (u n)).symm ▸ hN m hm n hn))⟩
  choose appLim happLim using
    fun x ↦ cauchySeq_tendsto_of_complete (hcm _ (fun m n x ↦ (u m - u n).norm_app_le x) x)
  choose adjLim hadjLim using fun x ↦ cauchySeq_tendsto_of_complete
    (hcm _ (fun m n x ↦ ((u m - u n).symm.norm_app_le x).trans_eq (norm_symm _)) x)
  obtain ⟨C, -, hC⟩ := cauchySeq_bdd hu
  refine ⟨ofAdjoint appLim adjLim (fun {x y} e f ↦ tendsto_nhds_unique
    (((F.continuous_inner.tendsto (appLim y e, f)).comp ((((continuous_id.clm_apply
      continuous_const).tendsto (appLim y)).comp (happLim y)).prodMk_nhds
      tendsto_const_nhds)).congr fun n ↦ (u n).isAdjoint e f)
    ((E.continuous_inner.tendsto (e, adjLim x f)).comp (tendsto_const_nhds.prodMk_nhds
      (((continuous_id.clm_apply continuous_const).tendsto (adjLim x)).comp (hadjLim x)))))
    ⟨C + ‖u 0‖, fun x ↦ le_of_tendsto ((continuous_norm.tendsto _).comp (happLim x))
      (Eventually.of_forall fun n ↦ ((u n).norm_app_le x).trans <| (norm_le_norm_sub_add (u n)
        (u 0)).trans (add_le_add ((dist_eq_norm (u n) (u 0)).symm ▸ (hC n 0).le) le_rfl))⟩,
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
      refine ⟨N, fun m hm ↦ ?_⟩; rw [dist_eq_norm]
      exact lt_of_le_of_lt (norm_le_of_forall (half_pos hε).le fun x ↦ le_of_tendsto
        ((continuous_norm.tendsto _).comp (tendsto_const_nhds.sub (happLim x)))
        (eventually_atTop.mpr ⟨N, fun n hn ↦ ((u m - u n).norm_app_le x).trans
          ((dist_eq_norm (u m) (u n)).symm ▸ (hN m hm n hn).le)⟩)) (half_lt_self hε)⟩

end Basic
end LargeAdjointableOp

/-- Underlying Banach $*$-category of large right Hilbert `A`-modules and bounded adjointable
operators. -/
@[instance_reducible]
noncomputable def hilbLargeBanachStarCategory (A : CStarCategory.{u, v}) :
    BanachStarCategory.{max u (v + 1), max u v} where
  Obj := LargeRightHilbertModule.{u, v} A; Hom E F := LargeAdjointableOp E F
  comp S T := S.comp T; comp_assoc _ _ _ := LargeAdjointableOp.ext fun _ _ ↦ rfl
  add_comp _ _ _ := LargeAdjointableOp.ext fun _ _ ↦ rfl
  smul_comp _ _ _ := LargeAdjointableOp.ext fun _ _ ↦ rfl
  comp_add S T₁ T₂ := LargeAdjointableOp.ext fun x e ↦ (S.app x).map_add (T₁.app x e) (T₂.app x e)
  comp_smul c S T := LargeAdjointableOp.ext fun x e ↦ (S.app x).map_smul c (T.app x e)
  norm_comp_le := LargeAdjointableOp.norm_comp_le; starHom T := T.symm
  starHom_involutive := LargeAdjointableOp.symm_symm; starHom_comp := LargeAdjointableOp.symm_comp
  starHom_add _ _ := LargeAdjointableOp.ext fun _ _ ↦ rfl
  starHom_smul _ _ := LargeAdjointableOp.ext fun _ _ ↦ rfl

lemma positivity_hilbLarge_aux {A : CStarCategory.{u, v}}
    {E : LargeRightHilbertModule.{u, v} A} (T : (hilbLargeBanachStarCategory A).Hom E E) :
    (∃ s : LargeAdjointableOp E E, (T : LargeAdjointableOp E E) = s.symm.comp s) ↔
      ∀ (x : A.Obj) (e : E.carrier x), 0 ≤ E.inner e ((T : LargeAdjointableOp E E).app x e) := by
  let B := hilbLargeBanachStarCategory A
  let _ : CStarRing (B.Hom E E) := ⟨fun f ↦ (sq ‖(f : LargeAdjointableOp E E)‖).symm.trans_le
    (LargeAdjointableOp.norm_star_comp_self f).ge⟩
  let _ : NonUnitalCStarAlgebra (B.Hom E E) := {}
  let _ : PartialOrder (B.Hom E E) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (B.Hom E E) := CStarAlgebra.spectralOrderedRing _
  let T' : LargeAdjointableOp E E := T; change (∃ s : B.Hom E E, T = star s * s) ↔ _
  rw [← CStarAlgebra.nonneg_iff_eq_star_mul_self]; refine ⟨fun ha x e ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    rw [show (T : LargeAdjointableOp E E) = (s : LargeAdjointableOp E E).symm.comp s from hs,
      LargeAdjointableOp.comp_app, LargeAdjointableOp.symm_app,
      ← (s : LargeAdjointableOp E E).isAdjoint]; exact E.inner_self_nonneg _
  · have hsa : IsSelfAdjoint T := LargeAdjointableOp.ext fun x e ↦ by
      let D : E.carrier x →L[ℂ] E.carrier x := T'.app x - T'.adj x
      have hD0 : ∀ w, E.inner w (D w) = 0 := fun w ↦ by
        rw [sub_apply, E.inner_sub_right, ← T'.isAdjoint, E.inner_symm (T'.app x w) w]
        exact sub_eq_zero.mpr ((IsSelfAdjoint.of_nonneg (hpos x w)).star_eq).symm
      have hpol : (4 : ℂ) • E.inner (D e) (D e) = E.inner (D e + e) (D (D e + e)) -
          E.inner (D e - e) (D (D e - e)) - Complex.I • (E.inner (D e + Complex.I • e)
            (D (D e + Complex.I • e)) - E.inner (D e - Complex.I • e)
            (D (D e - Complex.I • e))) := by
        simp only [map_add, map_sub, map_smul, E.inner_add_left, E.inner_sub_left,
          E.inner_smul_left, E.inner_add_right, E.inner_sub_right, E.inner_smul_right,
          Complex.star_def, Complex.conj_I, smul_add, smul_sub, smul_smul, neg_mul, mul_neg,
          neg_neg, Complex.I_mul_I]; module
      simp only [hD0, sub_zero, smul_zero] at hpol
      have hDe : E.inner (D e) (D e) = 0 := by simpa [smul_smul] using congrArg ((4 : ℂ)⁻¹ • ·) hpol
      exact (sub_eq_zero.mp (show T'.app x e - T'.adj x e = 0 from E.inner_self_eq_zero _ hDe)).symm
    have hdecomp : T = T⁺ - T⁻ := (CFC.posPart_sub_negPart T hsa).symm
    have hneg0 : T⁻ = 0 := by
      let r : B.Hom E E := CFC.sqrt T⁻
      let r' : LargeAdjointableOp E E := r; let tm : LargeAdjointableOp E E := T⁻
      have hrsq : r * r = T⁻ := CFC.sqrt_mul_sqrt_self T⁻ (CFC.negPart_nonneg (a := T))
      have hrsa : star r = r := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
      have hamsa : star T⁻ = T⁻ := (IsSelfAdjoint.of_nonneg (CFC.negPart_nonneg (a := T))).star_eq
      have hrt : r * T⁻ = 0 := LargeAdjointableOp.ext fun x e ↦ E.inner_self_eq_zero _ <| by
        refine le_antisymm ?_ (E.inner_self_nonneg _)
        have h1 : E.inner ((r'.comp tm).app x e) ((r'.comp tm).app x e) =
            E.inner (tm.app x e) (tm.app x (tm.app x e)) := by
          change E.inner (r'.app x (tm.app x e)) (r'.app x (tm.app x e)) = _
          rw [r'.isAdjoint, ← r'.symm_app, show r'.symm = r' from hrsa,
            ← LargeAdjointableOp.comp_app, show r'.comp r' = tm from hrsq]
        have h2 : E.inner (tm.app x e) ((T⁺ : LargeAdjointableOp E E).app x (tm.app x e)) = 0 := by
          rw [tm.isAdjoint, ← tm.symm_app, show tm.symm = tm from hamsa,
            ← LargeAdjointableOp.comp_app, show tm.comp (T⁺ : LargeAdjointableOp E E) = 0 from
              CFC.negPart_mul_posPart T]; simp
        have h3 : 0 ≤ E.inner (tm.app x e) ((T⁺ - T⁻ : LargeAdjointableOp E E).app x
            (tm.app x e)) := by simpa [← hdecomp] using hpos x (tm.app x e)
        rw [LargeAdjointableOp.sub_app, sub_apply, E.inner_sub_right, h2, zero_sub, neg_nonneg]
          at h3
        change E.inner ((r'.comp tm).app x e) ((r'.comp tm).app x e) ≤ 0; rwa [h1]
      have hamsq : star T⁻ * T⁻ = 0 := by
        rw [hamsa]; nth_rw 1 [← hrsq]; rw [mul_assoc, hrt, mul_zero]
      rw [← norm_eq_zero, ← sq_eq_zero_iff, sq, ← CStarRing.norm_star_mul_self, hamsq, norm_zero]
    rw [hdecomp, hneg0, sub_zero]; exact CFC.posPart_nonneg (a := T)

/-- The unital $C^*$-category of large right Hilbert `A`-modules and bounded adjointable
operators (`\label{prop:csc-hilb-category}`). -/
@[instance_reducible]
noncomputable def hilbLargeCategory (A : CStarCategory.{u, v}) :
    CStarCategory.{max u (v + 1), max u v} where
  toBanachStarCategory := hilbLargeBanachStarCategory A
  norm_star_comp_self := LargeAdjointableOp.norm_star_comp_self
  exists_star_comp_self {E F} T := let T' : LargeAdjointableOp E F := T
    (positivity_hilbLarge_aux (T'.symm.comp T')).mpr fun x e ↦ by
      change 0 ≤ E.inner e (T'.adj x (T'.app x e)); rw [← T'.isAdjoint]; exact F.inner_self_nonneg _

noncomputable instance instHasIdentitiesHilbLargeCategory (A : CStarCategory.{u, v}) :
    (hilbLargeCategory A).HasIdentities where
  idObj E := LargeAdjointableOp.id E; idObj_comp _ := LargeAdjointableOp.ext fun _ _ ↦ rfl
  comp_idObj _ := LargeAdjointableOp.ext fun _ _ ↦ rfl

section LargeEndInstances
variable {A : CStarCategory.{u, v}} {E : LargeRightHilbertModule.{u, v} A}
noncomputable instance LargeAdjointableOp.instNonUnitalNormedRing :
    NonUnitalNormedRing (LargeAdjointableOp E E) :=
  (hilbLargeBanachStarCategory A).instNonUnitalNormedRingEnd E
noncomputable instance LargeAdjointableOp.instStarRing :
    StarRing (LargeAdjointableOp E E) := (hilbLargeBanachStarCategory A).instStarRingEnd E
noncomputable instance LargeAdjointableOp.instIsScalarTower :
    IsScalarTower ℂ (LargeAdjointableOp E E) (LargeAdjointableOp E E) :=
  (hilbLargeBanachStarCategory A).instIsScalarTowerEnd E
noncomputable instance LargeAdjointableOp.instSMulCommClass :
    SMulCommClass ℂ (LargeAdjointableOp E E) (LargeAdjointableOp E E) :=
  (hilbLargeBanachStarCategory A).instSMulCommClassEnd E
noncomputable instance LargeAdjointableOp.instStarModule :
    StarModule ℂ (LargeAdjointableOp E E) := (hilbLargeBanachStarCategory A).instStarModuleEnd E
noncomputable instance LargeAdjointableOp.instCStarRing :
    CStarRing (LargeAdjointableOp E E) := (hilbLargeCategory A).instCStarRingEnd E
noncomputable instance LargeAdjointableOp.instNonUnitalCStarAlgebra :
    NonUnitalCStarAlgebra (LargeAdjointableOp E E) where
noncomputable instance LargeAdjointableOp.instPartialOrder :
    PartialOrder (LargeAdjointableOp E E) := CStarAlgebra.spectralOrder _
noncomputable instance LargeAdjointableOp.instStarOrderedRing :
    StarOrderedRing (LargeAdjointableOp E E) := CStarAlgebra.spectralOrderedRing _
end LargeEndInstances

/-- Vector positivity criterion on `(hilbLargeCategory A).Hom E E`. -/
theorem hilbLargeCategory_nonneg_iff {A : CStarCategory.{u, v}}
    {E : LargeRightHilbertModule.{u, v} A} (T : (A.hilbLargeCategory).Hom E E) :
    0 ≤ T ↔ ∀ (x : A.Obj) (e : E.carrier x), 0 ≤ E.inner e (T.app x e) := by
  rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]; exact positivity_hilbLarge_aux (A := A) (E := E) T

/-! ### Smallness of operator spaces and `hilbCategory A` -/

section SmallHom
variable {A : CStarCategory.{u, v}}

instance instSmallLargeAdjointableOp (E F : RightHilbertModule A) :
    Small.{v} (LargeAdjointableOp E.toLargeRightHilbertModule F.toLargeRightHilbertModule) :=
  let ⟨_, _, _, hgen⟩ := E.isSmallGenerated; small_of_injective (f := fun T : LargeAdjointableOp
    E.toLargeRightHilbertModule F.toLargeRightHilbertModule ↦ fun _ ↦ T.app _ _) fun T₁ T₂ h ↦
    LargeAdjointableOp.ext fun x e ↦ E.toLargeRightHilbertModule.eq_on_of_eq_on_gen
      hgen T₁.app T₂.app (fun u a ↦ T₁.map_act u a) (fun u a ↦ T₂.map_act u a) (congrFun h) x e

/-- Bounded adjointable operators between (small) right Hilbert `A`-modules, shrunk to universe `v`
using small generation (`\label{prop:csc-hilb-category}`). -/
def AdjointableOp (E F : RightHilbertModule A) : Type v :=
  Shrink.{v} (LargeAdjointableOp E.toLargeRightHilbertModule F.toLargeRightHilbertModule)

namespace AdjointableOp
variable {E F G : RightHilbertModule A}

/-- View a shrunk `AdjointableOp E F` as a `LargeAdjointableOp`. -/
noncomputable def toLarge (T : AdjointableOp E F) :
    LargeAdjointableOp E.toLargeRightHilbertModule F.toLargeRightHilbertModule :=
  (equivShrink.{v} _).symm T

/-- Shrink a `LargeAdjointableOp` between small right Hilbert modules into `AdjointableOp E F`. -/
noncomputable def ofLarge
    (T : LargeAdjointableOp E.toLargeRightHilbertModule F.toLargeRightHilbertModule) :
    AdjointableOp E F := equivShrink.{v} _ T

@[simp, grind =] lemma toLarge_ofLarge
    (T : LargeAdjointableOp E.toLargeRightHilbertModule F.toLargeRightHilbertModule) :
    (ofLarge T).toLarge = T := (equivShrink.{v} _).symm_apply_apply T
@[simp, grind =] lemma ofLarge_toLarge (T : AdjointableOp E F) :
    ofLarge T.toLarge = T := (equivShrink.{v} _).apply_symm_apply T
lemma toLarge_injective : Function.Injective (@toLarge A E F) := (equivShrink.{v} _).symm.injective
lemma toLarge_surjective : Function.Surjective (@toLarge A E F) :=
  (equivShrink.{v} _).symm.surjective

/-- Component continuous $\mathbb{C}$-linear map `E.carrier x →L[ℂ] F.carrier x`. -/
noncomputable def app (T : AdjointableOp E F) (x : A.Obj) : E.carrier x →L[ℂ] F.carrier x :=
  T.toLarge.app x
/-- Component continuous $\mathbb{C}$-linear adjoint map `F.carrier x →L[ℂ] E.carrier x`. -/
noncomputable def adj (T : AdjointableOp E F) (x : A.Obj) : F.carrier x →L[ℂ] E.carrier x :=
  T.toLarge.adj x

@[simp, grind =] lemma app_ofLarge
    (T : LargeAdjointableOp E.toLargeRightHilbertModule F.toLargeRightHilbertModule) (x : A.Obj) :
    (ofLarge T).app x = T.app x := by simp [app]
@[simp, grind =] lemma adj_ofLarge
    (T : LargeAdjointableOp E.toLargeRightHilbertModule F.toLargeRightHilbertModule) (x : A.Obj) :
    (ofLarge T).adj x = T.adj x := by simp [adj]

@[ext] theorem ext {T₁ T₂ : AdjointableOp E F} (h : ∀ x e, T₁.app x e = T₂.app x e) :
    T₁ = T₂ := toLarge_injective (LargeAdjointableOp.ext h)

/-- Construct an `AdjointableOp` solely from `app`, `adj`, the adjointness relation, and a uniform
norm bound; right `A`-linearity is inferred automatically. -/
noncomputable def ofAdjoint (app : ∀ x : A.Obj, E.carrier x →L[ℂ] F.carrier x)
    (adj : ∀ x : A.Obj, F.carrier x →L[ℂ] E.carrier x)
    (isAdjoint : ∀ {x y : A.Obj} (e : E.carrier y) (f : F.carrier x),
      F.inner (app y e) f = E.inner e (adj x f))
    (bdd : ∃ C : ℝ, ∀ x : A.Obj, ‖app x‖ ≤ C) : AdjointableOp E F :=
  ofLarge (LargeAdjointableOp.ofAdjoint app adj isAdjoint bdd)

@[simp, grind =] lemma ofAdjoint_app {app adj isAdjoint bdd} (x : A.Obj) :
    (ofAdjoint (E := E) (F := F) app adj isAdjoint bdd).app x = app x := by simp [ofAdjoint]
@[simp, grind =] lemma ofAdjoint_adj {app adj isAdjoint bdd} (x : A.Obj) :
    (ofAdjoint (E := E) (F := F) app adj isAdjoint bdd).adj x = adj x := by simp [ofAdjoint]

lemma map_act (T : AdjointableOp E F) {x y : A.Obj} (e : E.carrier y) (a : A.Hom x y) :
    T.app x (E.act e a) = F.act (T.app y e) a := T.toLarge.map_act e a
lemma isAdjoint (T : AdjointableOp E F) {x y : A.Obj} (e : E.carrier y) (f : F.carrier x) :
    F.inner (T.app y e) f = E.inner e (T.adj x f) := T.toLarge.isAdjoint e f
lemma adj_map_act (T : AdjointableOp E F) {x y : A.Obj} (f : F.carrier y) (a : A.Hom x y) :
    T.adj x (F.act f a) = E.act (T.adj y f) a := T.toLarge.adj_map_act f a
lemma bdd (T : AdjointableOp E F) : ∃ C : ℝ, ∀ x : A.Obj, ‖T.app x‖ ≤ C := T.toLarge.bdd

noncomputable instance instZero : Zero (AdjointableOp E F) := ⟨ofLarge 0⟩
noncomputable instance instAdd : Add (AdjointableOp E F) :=
  ⟨fun S T ↦ ofLarge (S.toLarge + T.toLarge)⟩
noncomputable instance instNeg : Neg (AdjointableOp E F) := ⟨fun T ↦ ofLarge (-T.toLarge)⟩
noncomputable instance instSub : Sub (AdjointableOp E F) :=
  ⟨fun S T ↦ ofLarge (S.toLarge - T.toLarge)⟩
noncomputable instance instSMulNat : SMul ℕ (AdjointableOp E F) :=
  ⟨fun n T ↦ ofLarge (n • T.toLarge)⟩
noncomputable instance instSMulInt : SMul ℤ (AdjointableOp E F) :=
  ⟨fun n T ↦ ofLarge (n • T.toLarge)⟩
noncomputable instance instSMulComplex : SMul ℂ (AdjointableOp E F) :=
  ⟨fun c T ↦ ofLarge (c • T.toLarge)⟩

@[simp, grind =] lemma toLarge_zero : (0 : AdjointableOp E F).toLarge = 0 := toLarge_ofLarge 0
@[simp, grind =] lemma toLarge_add (S T : AdjointableOp E F) :
    (S + T).toLarge = S.toLarge + T.toLarge := toLarge_ofLarge _
@[simp, grind =] lemma toLarge_neg (T : AdjointableOp E F) :
    (-T).toLarge = -T.toLarge := toLarge_ofLarge _
@[simp, grind =] lemma toLarge_sub (S T : AdjointableOp E F) :
    (S - T).toLarge = S.toLarge - T.toLarge := toLarge_ofLarge _
@[simp, grind =] lemma toLarge_smul (c : ℂ) (T : AdjointableOp E F) :
    (c • T).toLarge = c • T.toLarge := toLarge_ofLarge _

noncomputable instance instAddCommGroup : AddCommGroup (AdjointableOp E F) :=
  toLarge_injective.addCommGroup toLarge toLarge_zero toLarge_add toLarge_neg toLarge_sub
    (fun T n ↦ toLarge_ofLarge (n • T.toLarge)) (fun T n ↦ toLarge_ofLarge (n • T.toLarge))

/-- Additive homomorphism `AdjointableOp E F →+ LargeAdjointableOp E F`. -/
noncomputable def toLargeAddHom : AdjointableOp E F →+
    LargeAdjointableOp E.toLargeRightHilbertModule F.toLargeRightHilbertModule :=
  ⟨⟨toLarge, toLarge_zero⟩, toLarge_add⟩

noncomputable instance instModuleComplex : Module ℂ (AdjointableOp E F) :=
  Function.Injective.module ℂ toLargeAddHom toLarge_injective toLarge_smul
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (AdjointableOp E F) :=
  NormedAddCommGroup.induced (AdjointableOp E F) _ toLargeAddHom toLarge_injective
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (AdjointableOp E F) where
  norm_smul_le c T := by change ‖(c • T).toLarge‖ ≤ ‖c‖ * ‖T.toLarge‖; rw [toLarge_smul, norm_smul]

@[simp, grind =] lemma zero_app (x : A.Obj) : (0 : AdjointableOp E F).app x = 0 := by simp [app]
@[simp, grind =] lemma add_app (S T : AdjointableOp E F) (x : A.Obj) :
    (S + T).app x = S.app x + T.app x := by simp [app]
@[simp, grind =] lemma neg_app (T : AdjointableOp E F) (x : A.Obj) :
    (-T).app x = -T.app x := by simp [app]
@[simp, grind =] lemma sub_app (S T : AdjointableOp E F) (x : A.Obj) :
    (S - T).app x = S.app x - T.app x := by simp [app]
@[simp, grind =] lemma smul_app (c : ℂ) (T : AdjointableOp E F) (x : A.Obj) :
    (c • T).app x = c • T.app x := by simp [app]
@[simp, grind =] lemma zero_adj (x : A.Obj) : (0 : AdjointableOp E F).adj x = 0 := by simp [adj]
@[simp, grind =] lemma add_adj (S T : AdjointableOp E F) (x : A.Obj) :
    (S + T).adj x = S.adj x + T.adj x := by simp [adj]
@[simp, grind =] lemma neg_adj (T : AdjointableOp E F) (x : A.Obj) :
    (-T).adj x = -T.adj x := by simp [adj]
@[simp, grind =] lemma sub_adj (S T : AdjointableOp E F) (x : A.Obj) :
    (S - T).adj x = S.adj x - T.adj x := by simp [adj]
@[simp, grind =] lemma smul_adj (c : ℂ) (T : AdjointableOp E F) (x : A.Obj) :
    (c • T).adj x = star c • T.adj x := by simp [adj]
@[simp, grind =] lemma norm_toLarge (T : AdjointableOp E F) : ‖T.toLarge‖ = ‖T‖ := rfl

/-- Canonical isometric $\mathbb{C}$-linear equivalence between `AdjointableOp E F` and
`LargeAdjointableOp E.toLargeRightHilbertModule F.toLargeRightHilbertModule`. -/
noncomputable def toLargeLinearIsometryEquiv : AdjointableOp E F ≃ₗᵢ[ℂ]
    LargeAdjointableOp E.toLargeRightHilbertModule F.toLargeRightHilbertModule where
  toFun := toLarge; invFun := ofLarge; left_inv := ofLarge_toLarge; right_inv := toLarge_ofLarge
  map_add' := toLarge_add; map_smul' := toLarge_smul; norm_map' := norm_toLarge

@[simp, grind =] lemma toLargeLinearIsometryEquiv_apply (T : AdjointableOp E F) :
    toLargeLinearIsometryEquiv T = T.toLarge := rfl
@[simp, grind =] lemma toLargeLinearIsometryEquiv_symm_apply
    (T : LargeAdjointableOp E.toLargeRightHilbertModule F.toLargeRightHilbertModule) :
    (toLargeLinearIsometryEquiv (E := E) (F := F)).symm T = ofLarge T := rfl

lemma norm_app_le (T : AdjointableOp E F) (x : A.Obj) : ‖T.app x‖ ≤ ‖T‖ := T.toLarge.norm_app_le x
lemma le_opNorm (T : AdjointableOp E F) {x : A.Obj} (e : E.carrier x) :
    ‖T.app x e‖ ≤ ‖T‖ * ‖e‖ := T.toLarge.le_opNorm e

noncomputable instance instCompleteSpace : CompleteSpace (AdjointableOp E F) := by
  rw [completeSpace_iff_isComplete_range (toLargeLinearIsometryEquiv (E := E)
    (F := F)).isometry.isUniformInducing, Set.range_eq_univ.mpr
      (toLargeLinearIsometryEquiv (E := E) (F := F)).surjective]; exact isComplete_univ

/-- Identity adjointable operator on a small right Hilbert module `E`. -/
noncomputable def id (E : RightHilbertModule A) : AdjointableOp E E :=
  ofLarge (LargeAdjointableOp.id E.toLargeRightHilbertModule)
/-- Composition of adjointable operators between small right Hilbert modules. -/
noncomputable def comp (S : AdjointableOp F G) (T : AdjointableOp E F) : AdjointableOp E G :=
  ofLarge (S.toLarge.comp T.toLarge)
/-- Adjoint of `T : AdjointableOp E F`. -/
noncomputable def symm (T : AdjointableOp E F) : AdjointableOp F E := ofLarge T.toLarge.symm

@[simp, grind =] lemma toLarge_id (E : RightHilbertModule A) :
    (id E).toLarge = LargeAdjointableOp.id E.toLargeRightHilbertModule := toLarge_ofLarge _
@[simp, grind =] lemma toLarge_comp (S : AdjointableOp F G) (T : AdjointableOp E F) :
    (S.comp T).toLarge = S.toLarge.comp T.toLarge := toLarge_ofLarge _
@[simp, grind =] lemma toLarge_symm (T : AdjointableOp E F) :
    T.symm.toLarge = T.toLarge.symm := toLarge_ofLarge _
@[simp, grind =] lemma id_app (x : A.Obj) (e : E.carrier x) : (id E).app x e = e := by simp [app]
@[simp, grind =] lemma id_adj (x : A.Obj) (e : E.carrier x) : (id E).adj x e = e := by simp [adj]
@[simp, grind =] lemma comp_app (S : AdjointableOp F G) (T : AdjointableOp E F) (x : A.Obj)
    (e : E.carrier x) : (S.comp T).app x e = S.app x (T.app x e) := by simp [app]
@[simp, grind =] lemma comp_adj (S : AdjointableOp F G) (T : AdjointableOp E F) (x : A.Obj)
    (g : G.carrier x) : (S.comp T).adj x g = T.adj x (S.adj x g) := by simp [adj]
@[simp, grind =] lemma symm_app (T : AdjointableOp E F) (x : A.Obj) (f : F.carrier x) :
    T.symm.app x f = T.adj x f := by simp [app, adj]
@[simp, grind =] lemma symm_adj (T : AdjointableOp E F) (x : A.Obj) (e : E.carrier x) :
    T.symm.adj x e = T.app x e := by simp [app, adj]
@[simp, grind =] lemma symm_symm (T : AdjointableOp E F) :
    T.symm.symm = T := toLarge_injective (by simp)
@[simp, grind =] lemma norm_symm (T : AdjointableOp E F) : ‖T.symm‖ = ‖T‖ := by
  rw [← norm_toLarge, toLarge_symm, LargeAdjointableOp.norm_symm, norm_toLarge]

end AdjointableOp
end SmallHom

/-- The locally small, unital $C^*$-category `hilbCategory A : CStarCategory.{max u (v + 1), v}` of
(small) right Hilbert `A`-modules and bounded adjointable operators
(`\label{prop:csc-hilb-category}`). When `A : CStarCategory.{v + 1, v}`, `hilbCategory A` lives
in `CStarCategory.{v + 1, v}` with zero universe bump. -/
@[instance_reducible]
noncomputable def hilbCategory (A : CStarCategory.{u, v}) : CStarCategory.{max u (v + 1), v} where
  Obj := RightHilbertModule A; Hom E F := AdjointableOp E F; comp S T := S.comp T
  comp_assoc _ _ _ := AdjointableOp.ext fun _ _ ↦ by simp
  add_comp _ _ _ := AdjointableOp.ext fun _ _ ↦ by simp
  comp_add _ _ _ := AdjointableOp.ext fun _ _ ↦ by simp
  smul_comp _ _ _ := AdjointableOp.ext fun _ _ ↦ by simp
  comp_smul _ _ _ := AdjointableOp.ext fun _ _ ↦ by simp
  norm_comp_le S T := by rw [← AdjointableOp.norm_toLarge, AdjointableOp.toLarge_comp]
                         exact LargeAdjointableOp.norm_comp_le _ _
  starHom T := T.symm; starHom_involutive T := AdjointableOp.toLarge_injective (by simp)
  starHom_add _ _ := AdjointableOp.ext fun _ _ ↦ by simp
  starHom_smul _ _ := AdjointableOp.ext fun _ _ ↦ by simp
  starHom_comp S T := AdjointableOp.toLarge_injective <| by simp [LargeAdjointableOp.symm_comp]
  norm_star_comp_self T := by rw [← AdjointableOp.norm_toLarge, AdjointableOp.toLarge_comp,
    AdjointableOp.toLarge_symm]; exact LargeAdjointableOp.norm_star_comp_self _
  exists_star_comp_self T := by
    obtain ⟨B, hB⟩ := (hilbLargeCategory A).exists_star_comp_self T.toLarge
    exact ⟨AdjointableOp.ofLarge B, AdjointableOp.toLarge_injective
      (by simp [show T.toLarge.symm.comp T.toLarge = B.symm.comp B from hB])⟩

noncomputable instance instHasIdentitiesHilbCategory (A : CStarCategory.{u, v}) :
    (hilbCategory A).HasIdentities where
  idObj E := AdjointableOp.id E
  idObj_comp _ := AdjointableOp.ext fun _ _ ↦ by dsimp [hilbCategory]; simp
  comp_idObj _ := AdjointableOp.ext fun _ _ ↦ by dsimp [hilbCategory]; simp

section SmallEndInstances
variable {A : CStarCategory.{u, v}} {E : RightHilbertModule A}
noncomputable instance AdjointableOp.instNonUnitalNormedRing :
    NonUnitalNormedRing (AdjointableOp E E) := (hilbCategory A).instNonUnitalNormedRingEnd E
noncomputable instance AdjointableOp.instStarRing :
    StarRing (AdjointableOp E E) := (hilbCategory A).instStarRingEnd E
noncomputable instance AdjointableOp.instIsScalarTower :
    IsScalarTower ℂ (AdjointableOp E E) (AdjointableOp E E) :=
  (hilbCategory A).instIsScalarTowerEnd E
noncomputable instance AdjointableOp.instSMulCommClass :
    SMulCommClass ℂ (AdjointableOp E E) (AdjointableOp E E) :=
  (hilbCategory A).instSMulCommClassEnd E
noncomputable instance AdjointableOp.instStarModule :
    StarModule ℂ (AdjointableOp E E) := (hilbCategory A).instStarModuleEnd E
noncomputable instance AdjointableOp.instCStarRing :
    CStarRing (AdjointableOp E E) := (hilbCategory A).instCStarRingEnd E
noncomputable instance AdjointableOp.instNonUnitalCStarAlgebra :
    NonUnitalCStarAlgebra (AdjointableOp E E) := (hilbCategory A).instNonUnitalCStarAlgebraEnd E
noncomputable instance AdjointableOp.instPartialOrder :
    PartialOrder (AdjointableOp E E) := (hilbCategory A).instPartialOrderEnd E
noncomputable instance AdjointableOp.instStarOrderedRing :
    StarOrderedRing (AdjointableOp E E) := (hilbCategory A).instStarOrderedRingEnd E
end SmallEndInstances

@[simp, grind =] lemma hilbCategory_comp (A : CStarCategory.{u, v})
    {E F G : RightHilbertModule A} (S : AdjointableOp F G) (T : AdjointableOp E F) :
    (hilbCategory A).comp S T = S.comp T := rfl
@[simp, grind =] lemma hilbCategory_starHom (A : CStarCategory.{u, v})
    {E F : RightHilbertModule A} (T : AdjointableOp E F) :
    (hilbCategory A).starHom T = T.symm := rfl
@[simp, grind =] lemma hilbCategory_idObj (A : CStarCategory.{u, v}) (E : RightHilbertModule A) :
    (hilbCategory A).idObj E = AdjointableOp.id E := rfl

/-! ### Positivity, positive inequalities, and unitary criteria in `hilbCategory A` -/

namespace AdjointableOp
variable {A : CStarCategory.{u, v}}

/-- Vector positivity criterion in `hilbCategory A` (`\label{lem:csc-positivity-criterion}`,
`\label{positivitycat}`): `0 ≤ T` in `(A.hilbCategory).Hom E E` if and only if
`0 ≤ E.inner e (T.app x e)` in `A.Hom x x` for every `x : A.Obj` and `e : E.carrier x`. -/
theorem nonneg_iff_inner_nonneg {E : RightHilbertModule A} (T : (A.hilbCategory).Hom E E) :
    0 ≤ T ↔ ∀ (x : A.Obj) (e : E.carrier x), 0 ≤ E.inner e (T.app x e) := by
  rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
  refine ⟨fun ⟨B, hB⟩ ↦ (hilbLargeCategory_nonneg_iff T.toLarge).mp ?_, fun h ↦ ?_⟩
  · rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
    exact ⟨B.toLarge, (congrArg toLarge (show T = B.symm.comp B from hB)).trans (by simp; rfl)⟩
  · obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      ((hilbLargeCategory_nonneg_iff T.toLarge).mpr h)
    exact ⟨ofLarge B, toLarge_injective (by
      rw [show T.toLarge = B.symm.comp B from hB,
        show star (ofLarge B) * ofLarge B = (ofLarge B).symm.comp (ofLarge B) from rfl]; simp)⟩

/-- If `0 ≤ S` on `H`, then `H.inner h (S.app x h) ≤ ‖S‖ • H.inner h h` in `A.Hom x x`
(`\label{positiveineq}`). -/
theorem inner_app_le_norm_smul {H : RightHilbertModule A} {S : (A.hilbCategory).Hom H H}
    (hS : 0 ≤ S) (x : A.Obj) (h : H.carrier x) : H.inner h (S.app x h) ≤ ‖S‖ • H.inner h h := by
  have hle : 0 ≤ (‖S‖ : ℂ) • (A.hilbCategory).idObj H - S := sub_nonneg.mpr <| by
    have h0 := (IsSelfAdjoint.of_nonneg hS).le_algebraMap_norm_self
    rwa [Algebra.algebraMap_eq_smul_one, CStarCategory.end_one_def, ← Complex.coe_smul] at h0
  have hv := (nonneg_iff_inner_nonneg _).mp hle x h
  rwa [sub_app, sub_apply, smul_app, _root_.smul_apply, hilbCategory_idObj, id_app,
    H.inner_sub_right, H.inner_smul_right, Complex.coe_smul, sub_nonneg] at hv

/-- If `0 ≤ Q ≤ S` on `H`, then `‖H.inner h (Q.app x h)‖ ≤ ‖H.inner h (S.app x h)‖`
(`\label{positiveineq}`). -/
theorem norm_inner_app_le_of_le {H : RightHilbertModule A} {Q S : (A.hilbCategory).Hom H H}
    (hQ : 0 ≤ Q) (hQS : Q ≤ S) (x : A.Obj) (h : H.carrier x) :
    ‖H.inner h (Q.app x h)‖ ≤ ‖H.inner h (S.app x h)‖ := by
  have hv := (nonneg_iff_inner_nonneg (S - Q)).mp (sub_nonneg.mpr hQS) x h
  rw [sub_app, sub_apply, H.inner_sub_right, sub_nonneg] at hv
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hv ((nonneg_iff_inner_nonneg Q).mp hQ x h)

/-- For any bounded adjointable operator `S : AdjointableOp E F`,
`F.inner (S.app x e) (S.app x e) ≤ (‖S‖ ^ 2) • E.inner e e` in `A.Hom x x`
(`\label{positiveineq}`). -/
theorem inner_app_self_le_norm_sq_smul {E F : RightHilbertModule A} (S : AdjointableOp E F)
    (x : A.Obj) (e : E.carrier x) :
    F.inner (S.app x e) (S.app x e) ≤ (‖S‖ ^ 2) • E.inner e e := by
  let T : (A.hilbCategory).Hom E E := (A.hilbCategory).comp ((A.hilbCategory).starHom S) S
  have hle := inner_app_le_norm_smul ((nonneg_iff_inner_nonneg T).mpr fun y v ↦ by
    dsimp only [T]; rw [hilbCategory_comp, hilbCategory_starHom, comp_app, symm_app, ← S.isAdjoint]
    exact F.inner_self_nonneg _) x e
  rw [(A.hilbCategory).norm_star_comp_self S] at hle; simpa [T, ← S.isAdjoint] using hle

/-- Unitary criterion in `hilbCategory A` (`\label{prop:csc-unitary-criterion}`,
`\label{unitarycrit}`): `T : AdjointableOp E F` is unitary if and only if every `T.app x` is
surjective and `T` preserves all `A`-valued inner products. -/
theorem isUnitary_iff {E F : RightHilbertModule A} (T : AdjointableOp E F) :
    (A.hilbCategory).IsUnitary T ↔ (∀ x : A.Obj, Function.Surjective (T.app x)) ∧
      ∀ {x y : A.Obj} (e : E.carrier y) (f : E.carrier x),
        F.inner (T.app y e) (T.app x f) = E.inner e f := by
  rw [(A.hilbCategory).isUnitary_iff]
  refine ⟨fun ⟨hL, hR⟩ ↦ ⟨fun x f ↦ ⟨T.adj x f, by
    simpa [hilbCategory_comp, hilbCategory_starHom, hilbCategory_idObj] using
      congrArg (fun S : AdjointableOp F F ↦ S.app x f) hR⟩, fun {x y} e f ↦ by
    rw [T.isAdjoint, ← T.symm_app, ← comp_app T.symm T]
    simpa using congrArg (E.inner e) (congrArg (fun S : AdjointableOp E E ↦ S.app x f) hL)⟩,
    fun ⟨hsurj, hinner⟩ ↦ ?_⟩
  have hL : (A.hilbCategory).comp ((A.hilbCategory).starHom T) T = (A.hilbCategory).idObj E :=
    ext fun x f ↦ E.ext_inner_left fun {y} e ↦ by rw [hilbCategory_comp, hilbCategory_starHom,
      comp_app, symm_app, ← T.isAdjoint, hinner e f, hilbCategory_idObj, id_app]
  refine ⟨hL, ext fun x g ↦ ?_⟩; obtain ⟨e, rfl⟩ := hsurj x g
  simpa [hilbCategory_comp, hilbCategory_starHom, hilbCategory_idObj] using
    congrArg (T.app x) (congrArg (fun S : AdjointableOp E E ↦ S.app x e) hL)

/-- Construct a `UnitaryIso` in `A.hilbCategory` from any objectwise surjective, inner-product-
preserving family of maps `u : ∀ x : A.Obj, E.carrier x → F.carrier x`
(`\label{prop:csc-unitary-criterion}`, `\label{unitarycrit}`). -/
noncomputable def unitaryIsoOfSurjectiveInnerPreserving {E F : RightHilbertModule A}
    (u : ∀ x : A.Obj, E.carrier x → F.carrier x) (hsurj : ∀ x : A.Obj, Function.Surjective (u x))
    (hinner : ∀ {x y : A.Obj} (e : E.carrier y) (f : E.carrier x),
      F.inner (u y e) (u x f) = E.inner e f) : (A.hilbCategory).UnitaryIso E F := by
  have hnorm : ∀ (x : A.Obj) (e : E.carrier x), ‖u x e‖ = ‖e‖ := fun x e ↦ by
    rw [F.norm_eq_sqrt_norm_inner, E.norm_eq_sqrt_norm_inner, hinner]
  let eqv : ∀ x : A.Obj, E.carrier x ≃ₗᵢ[ℂ] F.carrier x := fun x ↦
    LinearIsometryEquiv.ofSurjective
      { toFun := u x
        map_add' := fun e₁ e₂ ↦ F.ext_inner_left fun {z} g ↦ (by
          obtain ⟨h, rfl⟩ := hsurj z g
          rw [F.inner_add_right, hinner, hinner, hinner, E.inner_add_right])
        map_smul' := fun c e ↦ F.ext_inner_left fun {z} g ↦ (by
          obtain ⟨h, rfl⟩ := hsurj z g
          rw [F.inner_smul_right, hinner, hinner, E.inner_smul_right, RingHom.id_apply])
        norm_map' := hnorm x } (hsurj x)
  let T : AdjointableOp E F := ofAdjoint (fun x ↦ (eqv x).toLinearIsometry.toContinuousLinearMap)
    (fun x ↦ (eqv x).symm.toLinearIsometry.toContinuousLinearMap)
    (fun {x y} e f ↦ by
      change F.inner (u y e) f = E.inner e ((eqv x).symm f)
      rw [← hinner, show u x ((eqv x).symm f) = f from (eqv x).apply_symm_apply f])
    ⟨1, fun x ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e ↦ by simp [eqv, hnorm x e]⟩
  have hT := (isUnitary_iff T).mpr ⟨fun x f ↦ ⟨(eqv x).symm f, by simp [T, eqv]⟩,
    fun e f ↦ by simpa [T, eqv] using hinner e f⟩; exact ⟨T, hT.1, hT.2⟩

@[simp, grind =] lemma unitaryIsoOfSurjectiveInnerPreserving_hom_app
    {E F : RightHilbertModule A} (u : ∀ x : A.Obj, E.carrier x → F.carrier x)
    (hsurj : ∀ x : A.Obj, Function.Surjective (u x))
    (hinner : ∀ {x y : A.Obj} (e : E.carrier y) (f : E.carrier x),
      F.inner (u y e) (u x f) = E.inner e f) (x : A.Obj) (e : E.carrier x) :
    (unitaryIsoOfSurjectiveInnerPreserving u hsurj hinner).hom.app x e = u x e := by
  simp [unitaryIsoOfSurjectiveInnerPreserving]

lemma unitaryIsoOfSurjectiveInnerPreserving_inv_app_self
    {E F : RightHilbertModule A} (u : ∀ x : A.Obj, E.carrier x → F.carrier x)
    (hsurj : ∀ x : A.Obj, Function.Surjective (u x))
    (hinner : ∀ {x y : A.Obj} (e : E.carrier y) (f : E.carrier x),
      F.inner (u y e) (u x f) = E.inner e f) (x : A.Obj) (e : E.carrier x) :
    (unitaryIsoOfSurjectiveInnerPreserving u hsurj hinner).inv.app x (u x e) = e := by
  simpa [hilbCategory_comp, hilbCategory_starHom, hilbCategory_idObj] using congrArg
    (fun S : AdjointableOp E E ↦ S.app x e)
    (unitaryIsoOfSurjectiveInnerPreserving u hsurj hinner).starHom_comp_hom

end AdjointableOp

/-! ### Finite $*$-direct sums, projection splitting, and idempotent completeness -/

/-- A unital $C^*$-category `B` *admits all finite $*$-direct sums* if every finite list `xs` of
objects of `B` admits a $*$-direct sum `(s, ι)` satisfying `B.IsDirectSum xs s ι`. -/
def HasFiniteDirectSums (B : CStarCategory.{u, v}) [B.HasIdentities] : Prop :=
  ∀ xs : List B.Obj, ∃ (s : B.Obj) (ι : ∀ i : Fin xs.length, B.Hom (xs.get i) s),
    B.IsDirectSum xs s ι

lemma hasFiniteDirectSums_def (B : CStarCategory.{u, v}) [B.HasIdentities] :
    B.HasFiniteDirectSums = (∀ xs : List B.Obj,
      ∃ (s : B.Obj) (ι : ∀ i : Fin xs.length, B.Hom (xs.get i) s), B.IsDirectSum xs s ι) := rfl
@[simp, grind =] lemma hasFiniteDirectSums_iff (B : CStarCategory.{u, v}) [B.HasIdentities] :
    B.HasFiniteDirectSums ↔ ∀ xs : List B.Obj,
      ∃ (s : B.Obj) (ι : ∀ i : Fin xs.length, B.Hom (xs.get i) s), B.IsDirectSum xs s ι := Iff.rfl

section DirectSumHilb
variable {A : CStarCategory.{u, v}}

/-- Fiber type of a finite direct sum of right Hilbert `A`-modules at `x : A.Obj`. -/
structure LargeRightHilbertModule.DirectSumSpace {n : ℕ}
    (E : Fin n → LargeRightHilbertModule.{u, v} A) (x : A.Obj) : Type v where
  /-- Coordinate evaluation at `i : Fin n`. -/
  toFun : ∀ i : Fin n, (E i).carrier x

namespace LargeRightHilbertModule.DirectSumSpace
variable {n : ℕ} (E : Fin n → LargeRightHilbertModule.{u, v} A) (x : A.Obj)

@[ext] theorem ext {E : Fin n → LargeRightHilbertModule.{u, v} A} {x : A.Obj}
    {u v : DirectSumSpace E x} (h : ∀ i, u.toFun i = v.toFun i) : u = v := by
  cases u; cases v; congr; exact funext h

lemma toFun_injective : Function.Injective (fun u : DirectSumSpace E x ↦ u.toFun) :=
  fun _ _ h ↦ ext (congrFun h)

instance instZero : Zero (DirectSumSpace E x) := ⟨⟨0⟩⟩
instance instAdd : Add (DirectSumSpace E x) := ⟨fun u v ↦ ⟨u.toFun + v.toFun⟩⟩
instance instNeg : Neg (DirectSumSpace E x) := ⟨fun u ↦ ⟨-u.toFun⟩⟩
instance instSub : Sub (DirectSumSpace E x) := ⟨fun u v ↦ ⟨u.toFun - v.toFun⟩⟩
instance instSMulNat : SMul ℕ (DirectSumSpace E x) := ⟨fun k u ↦ ⟨k • u.toFun⟩⟩
instance instSMulInt : SMul ℤ (DirectSumSpace E x) := ⟨fun k u ↦ ⟨k • u.toFun⟩⟩
instance instSMulComplex : SMul ℂ (DirectSumSpace E x) := ⟨fun c u ↦ ⟨c • u.toFun⟩⟩

@[simp, grind =] lemma toFun_zero : (0 : DirectSumSpace E x).toFun = 0 := rfl
@[simp, grind =] lemma toFun_add (u v : DirectSumSpace E x) :
    (u + v).toFun = u.toFun + v.toFun := rfl
@[simp, grind =] lemma toFun_neg (u : DirectSumSpace E x) : (-u).toFun = -u.toFun := rfl
@[simp, grind =] lemma toFun_sub (u v : DirectSumSpace E x) :
    (u - v).toFun = u.toFun - v.toFun := rfl
@[simp, grind =] lemma toFun_smul (c : ℂ) (u : DirectSumSpace E x) :
    (c • u).toFun = c • u.toFun := rfl

instance instAddCommGroup : AddCommGroup (DirectSumSpace E x) :=
  (toFun_injective E x).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive homomorphism sending `u : DirectSumSpace E x` to `u.toFun`. -/
def toFunAddHom : DirectSumSpace E x →+ (∀ i : Fin n, (E i).carrier x) :=
  ⟨⟨fun u ↦ u.toFun, rfl⟩, fun _ _ ↦ rfl⟩

instance instModuleComplex : Module ℂ (DirectSumSpace E x) :=
  Function.Injective.module ℂ (toFunAddHom E x) (toFun_injective E x) (fun _ _ ↦ rfl)
noncomputable instance instNorm : Norm (DirectSumSpace E x) :=
  ⟨fun u ↦ √‖∑ i : Fin n, (E i).inner (u.toFun i) (u.toFun i)‖⟩

@[simp, grind =] lemma toFun_sum {ι : Type*} (s : Finset ι) (f : ι → DirectSumSpace E x) :
    (∑ i ∈ s, f i).toFun = ∑ i ∈ s, (f i).toFun := map_sum (toFunAddHom E x) f s

/-- Coordinate insertion into `DirectSumSpace E x`. -/
def single (i : Fin n) (v : (E i).carrier x) : DirectSumSpace E x :=
  ⟨fun j ↦ if h : j = i then h ▸ v else 0⟩

@[simp, grind =] lemma single_apply_same (i : Fin n) (v : (E i).carrier x) :
    (single E x i v).toFun i = v := by simp [single]
@[simp, grind =] lemma single_apply_ne {i j : Fin n} (hij : j ≠ i) (v : (E i).carrier x) :
    (single E x i v).toFun j = 0 := by simp [single, hij]

lemma eq_sum_single (u : DirectSumSpace E x) : u = ∑ i : Fin n, single E x i (u.toFun i) := by
  ext j; simp only [toFun_sum, Finset.sum_apply, single]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (by simp)]; simp

lemma norm_single (i : Fin n) (v : (E i).carrier x) : ‖single E x i v‖ = ‖v‖ := by
  change √‖∑ j : Fin n, (E j).inner ((single E x i v).toFun j) ((single E x i v).toFun j)‖ = ‖v‖
  rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj]) (by simp)]; simp [← (E i).norm_sq_eq]

lemma norm_coord_le (u : DirectSumSpace E x) (j : Fin n) : ‖u.toFun j‖ ≤ ‖u‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).mp <| by
    rw [(E j).norm_sq_eq]; exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (Finset.single_le_sum (fun i _ ↦ (E i).inner_self_nonneg _) (Finset.mem_univ j))
      ((E j).inner_self_nonneg _)).trans_eq (Real.sq_sqrt (norm_nonneg _)).symm

end LargeRightHilbertModule.DirectSumSpace

namespace LargeRightHilbertModule

/-- Finite $*$-direct sum of large right Hilbert `A`-modules (`\label{findirsumhilb}`). -/
noncomputable def directSum {n : ℕ} (E : Fin n → LargeRightHilbertModule.{u, v} A) :
    LargeRightHilbertModule.{u, v} A :=
  let D := DirectSumSpace E
  let act : ∀ {x y : A.Obj}, D y → A.Hom x y → D x := fun u a ↦ ⟨fun i ↦ (E i).act (u.toFun i) a⟩
  let inner : ∀ {x y : A.Obj}, D y → D x → A.Hom x y :=
    fun u v ↦ ∑ i : Fin n, (E i).inner (u.toFun i) (v.toFun i)
  have h_add {x y} (e : D y) (f₁ f₂ : D x) : inner e (f₁ + f₂) = inner e f₁ + inner e f₂ := by
    simp [inner, D, (E _).inner_add_right, Finset.sum_add_distrib]
  have h_smul {x y} (c : ℂ) (e : D y) (f : D x) : inner e (c • f) = c • inner e f := by
    simp [inner, D, (E _).inner_smul_right, Finset.smul_sum]
  have h_symm {x y} (e : D y) (f : D x) : inner e f = A.starHom (inner f e) := by
    rw [CStarCategory.starHom_sum]; exact Finset.sum_congr rfl fun i _ ↦ (E i).inner_symm _ _
  have h_act {w x y} (e : D y) (f : D x) (g : A.Hom w x) :
      inner e (act f g) = A.comp (inner e f) g := by
    simp [inner, act, CStarCategory.sum_comp, (E _).inner_act_right]
  have h_nn {x} (f : D x) : 0 ≤ inner f f := Finset.sum_nonneg fun i _ ↦ (E i).inner_self_nonneg _
  have h_zero {x} (f : D x) (hu : inner f f = 0) : f = 0 := DirectSumSpace.ext fun i ↦
    (E i).inner_self_eq_zero _ <| le_antisymm (hu ▸ Finset.single_le_sum
      (fun j _ ↦ (E j).inner_self_nonneg _) (Finset.mem_univ i)) ((E i).inner_self_nonneg _)
  LargeRightHilbertModule.ofInner (fun x ↦ D x) act
    (fun _ _ _ ↦ DirectSumSpace.ext fun i ↦ (E i).act_add_left _ _ _)
    (fun _ _ _ ↦ DirectSumSpace.ext fun i ↦ (E i).act_smul_left _ _ _)
    (fun _ _ _ ↦ DirectSumSpace.ext fun i ↦ (E i).act_add_right _ _ _)
    (fun _ _ _ ↦ DirectSumSpace.ext fun i ↦ (E i).act_smul_right _ _ _)
    (fun _ _ _ ↦ DirectSumSpace.ext fun i ↦ (E i).act_comp _ _ _) inner
    h_add h_smul h_symm h_act h_nn h_zero (fun _ ↦ rfl) fun x ↦ by
      let _ : NormedAddCommGroup (D x) := NormedAddCommGroup.ofCore
        (normedSpaceCoreOfInner act inner h_add h_smul h_symm h_act h_nn h_zero (fun _ ↦ rfl) x)
      refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
      have hci : ∀ i, CauchySeq (fun k ↦ (u k).toFun i) := fun i ↦ Metric.cauchySeq_iff.mpr
        fun ε hε ↦ let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε; ⟨N, fun m hm k hk ↦
          (dist_eq_norm ((u m).toFun i) ((u k).toFun i)).trans_lt
            ((DirectSumSpace.norm_coord_le E x (u m - u k) i).trans_lt
              ((dist_eq_norm (u m) (u k)).symm ▸ hN m hm k hk))⟩
      choose l hl using fun i ↦ cauchySeq_tendsto_of_complete (hci i)
      have hM := Metric.tendsto_atTop.mp (show Tendsto (fun k ↦ ∑ i : Fin n,
          ‖(u k).toFun i - l i‖) atTop (𝓝 0) from by
        simpa using (tendsto_finsetSum Finset.univ fun i _ ↦
          tendsto_iff_norm_sub_tendsto_zero.mp (hl i)))
      refine ⟨⟨l⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨N, hN⟩ := hM ε hε; ⟨N, fun k hk ↦ ?_⟩⟩
      refine (dist_eq_norm (u k) ⟨l⟩).trans_lt (lt_of_le_of_lt ?_ (by
        simpa [Real.dist_0_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
          using hN k hk))
      conv_lhs => rw [DirectSumSpace.eq_sum_single E x (u k - ⟨l⟩)]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        (DirectSumSpace.norm_single E x i _).le)

lemma directSum_carrier {n : ℕ} (E : Fin n → LargeRightHilbertModule.{u, v} A) (x : A.Obj) :
    (directSum E).carrier x = DirectSumSpace E x := rfl
@[simp, grind =] lemma directSum_act {n : ℕ} (E : Fin n → LargeRightHilbertModule.{u, v} A)
    {x y : A.Obj} (u : DirectSumSpace E y) (a : A.Hom x y) (i : Fin n) :
    ((directSum E).act u a).toFun i = (E i).act (u.toFun i) a := rfl
@[simp, grind =] lemma directSum_inner {n : ℕ} (E : Fin n → LargeRightHilbertModule.{u, v} A)
    {x y : A.Obj} (u : DirectSumSpace E y) (v : DirectSumSpace E x) :
    (directSum E).inner u v = ∑ i : Fin n, (E i).inner (u.toFun i) (v.toFun i) := rfl

/-- Coordinate insertion `E i → directSum E` between large right Hilbert `A`-modules. -/
noncomputable def directSumIn {n : ℕ} (E : Fin n → LargeRightHilbertModule.{u, v} A) (i : Fin n) :
    LargeAdjointableOp (E i) (directSum E) :=
  LargeAdjointableOp.ofAdjoint
    (fun x ↦ LinearMap.mkContinuous
      { toFun := fun v ↦ (DirectSumSpace.single E x i v : (directSum E).carrier x)
        map_add' := fun v₁ v₂ ↦ DirectSumSpace.ext fun j ↦ by
          change (DirectSumSpace.single E x i (v₁ + v₂)).toFun j =
            (DirectSumSpace.single E x i v₁).toFun j + (DirectSumSpace.single E x i v₂).toFun j
          if h : j = i then subst h; simp else simp [h]
        map_smul' := fun c v ↦ DirectSumSpace.ext fun j ↦ by
          change (DirectSumSpace.single E x i (c • v)).toFun j =
            c • (DirectSumSpace.single E x i v).toFun j
          if h : j = i then subst h; simp else simp [h] }
      1 fun v ↦ (DirectSumSpace.norm_single E x i v).le.trans_eq (one_mul _).symm)
    (fun x ↦ LinearMap.mkContinuous ⟨⟨fun u : (directSum E).carrier x ↦
      (u : DirectSumSpace E x).toFun i, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      1 fun u ↦ (DirectSumSpace.norm_coord_le E x u i).trans_eq (one_mul _).symm)
    (fun {x y} e f ↦ by
      change ∑ j : Fin n, (E j).inner ((DirectSumSpace.single E y i e).toFun j)
        ((f : DirectSumSpace E x).toFun j) = (E i).inner e ((f : DirectSumSpace E x).toFun i)
      exact (Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj]) (by simp)).trans (by simp))
    ⟨1, fun x ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
      (DirectSumSpace.norm_single E x i v).le.trans_eq (one_mul _).symm⟩

@[simp, grind =] lemma directSumIn_app {n : ℕ} (E : Fin n → LargeRightHilbertModule.{u, v} A)
    (i : Fin n) (x : A.Obj) (v : (E i).carrier x) :
    (directSumIn E i).app x v = DirectSumSpace.single E x i v := rfl
@[simp, grind =] lemma directSumIn_adj {n : ℕ} (E : Fin n → LargeRightHilbertModule.{u, v} A)
    (i : Fin n) (x : A.Obj) (u : (directSum E).carrier x) :
    (directSumIn E i).adj x u = (u : DirectSumSpace E x).toFun i := rfl

end LargeRightHilbertModule

namespace RightHilbertModule

/-- Finite $*$-direct sum of (small) right Hilbert `A`-modules
(`\label{prop:csc-hilb-category}`, `\label{findirsumhilb}`). -/
noncomputable def directSum {n : ℕ} (E : Fin n → RightHilbertModule A) : RightHilbertModule A where
  toLargeRightHilbertModule :=
    LargeRightHilbertModule.directSum (fun i ↦ (E i).toLargeRightHilbertModule)
  isSmallGenerated := by
    choose ι objOf gen hgen using fun i ↦ (E i).isSmallGenerated
    let EL : Fin n → LargeRightHilbertModule.{u, v} A := fun i ↦ (E i).toLargeRightHilbertModule
    let objSum : (Σ i : Fin n, ι i) → A.Obj := fun p ↦ objOf p.1 p.2
    let genSum : ∀ p : Σ i : Fin n, ι i, (LargeRightHilbertModule.directSum EL).carrier
        (objSum p) := fun p ↦ (LargeRightHilbertModule.directSumIn EL p.1).app _ (gen p.1 p.2)
    refine ⟨Σ i : Fin n, ι i, objSum, genSum, eq_top_iff.mpr fun x u _ ↦ ?_⟩
    let M := (LargeRightHilbertModule.directSum EL).generatedSubmodule objSum genSum
    have hi_mem : ∀ (i : Fin n) (y : A.Obj) (v : (E i).carrier y),
        (LargeRightHilbertModule.directSumIn EL i).app y v ∈ M.sub y := fun i y v ↦ by
      let ιM := LargeRightHilbertModule.directSumIn EL i
      have hsub : (E i).toLargeRightHilbertModule.generatedSubmodule (objOf i) (gen i) ≤
          ⟨fun z ↦ (M.sub z).comap (ιM.app z).toLinearMap,
            fun z ↦ (M.isClosed_sub z).preimage (ιM.app z).continuous, fun a hv ↦ by
              simp only [Submodule.mem_comap, ContinuousLinearMap.coe_coe] at hv ⊢
              rw [ιM.map_act]; exact M.act_mem a hv⟩ := sInf_le fun k ↦
        (LargeRightHilbertModule.directSum EL).mem_generatedSubmodule objSum genSum ⟨i, k⟩
      rw [hgen i] at hsub; exact hsub y trivial
    rw [LargeRightHilbertModule.DirectSumSpace.eq_sum_single EL x u]
    exact Submodule.sum_mem _ fun i _ ↦ hi_mem i x _

lemma directSum_toLargeRightHilbertModule {n : ℕ} (E : Fin n → RightHilbertModule A) :
    (directSum E).toLargeRightHilbertModule =
      LargeRightHilbertModule.directSum (fun i ↦ (E i).toLargeRightHilbertModule) := rfl

/-- Coordinate insertion `E i → directSum E` in `hilbCategory A`. -/
noncomputable def directSumIn {n : ℕ} (E : Fin n → RightHilbertModule A) (i : Fin n) :
    (A.hilbCategory).Hom (E i) (directSum E) :=
  AdjointableOp.ofLarge
    (LargeRightHilbertModule.directSumIn (fun j ↦ (E j).toLargeRightHilbertModule) i)

@[simp, grind =] lemma directSumIn_app {n : ℕ} (E : Fin n → RightHilbertModule A) (i : Fin n)
    (x : A.Obj) (v : (E i).carrier x) :
    (directSumIn E i).app x v = LargeRightHilbertModule.DirectSumSpace.single
      (fun j ↦ (E j).toLargeRightHilbertModule) x i v :=
  congrArg (· v) (AdjointableOp.app_ofLarge (E := E i) (F := directSum E) _ x)
@[simp, grind =] lemma directSumIn_adj {n : ℕ} (E : Fin n → RightHilbertModule A) (i : Fin n)
    (x : A.Obj) (u : (directSum E).carrier x) :
    (directSumIn E i).adj x u = (u : LargeRightHilbertModule.DirectSumSpace
      (fun j ↦ (E j).toLargeRightHilbertModule) x).toFun i :=
  congrArg (· u) (AdjointableOp.adj_ofLarge (E := E i) (F := directSum E) _ x)

theorem directSumIn_isIsometry {n : ℕ} (E : Fin n → RightHilbertModule A) (i : Fin n) :
    (A.hilbCategory).IsIsometry (directSumIn E i) :=
  ((A.hilbCategory).isIsometry_iff _).mpr <| AdjointableOp.ext fun x v ↦ by
    rw [hilbCategory_comp, hilbCategory_starHom, AdjointableOp.comp_app, AdjointableOp.symm_app,
      hilbCategory_idObj, AdjointableOp.id_app, directSumIn_adj, directSumIn_app]
    exact LargeRightHilbertModule.DirectSumSpace.single_apply_same
      (fun k ↦ (E k).toLargeRightHilbertModule) x i v

theorem directSumIn_orthogonal {n : ℕ} (E : Fin n → RightHilbertModule A) {i j : Fin n}
    (hij : i ≠ j) :
    (A.hilbCategory).comp ((A.hilbCategory).starHom (directSumIn E j)) (directSumIn E i) = 0 :=
  AdjointableOp.ext fun x v ↦ by
    rw [hilbCategory_comp, hilbCategory_starHom, AdjointableOp.comp_app, AdjointableOp.symm_app,
      AdjointableOp.zero_app, zero_apply, directSumIn_adj, directSumIn_app]
    exact LargeRightHilbertModule.DirectSumSpace.single_apply_ne
      (fun k ↦ (E k).toLargeRightHilbertModule) x hij.symm v

theorem sum_directSumIn_comp_symm {n : ℕ} (E : Fin n → RightHilbertModule A) :
    ∑ i : Fin n, (A.hilbCategory).comp (directSumIn E i)
      ((A.hilbCategory).starHom (directSumIn E i)) = (A.hilbCategory).idObj (directSum E) := by
  refine AdjointableOp.ext fun x u ↦ ?_
  have h_app : ∀ s : Finset (Fin n), (∑ i ∈ s, (A.hilbCategory).comp (directSumIn E i)
        ((A.hilbCategory).starHom (directSumIn E i))).app x u =
      ∑ i ∈ s, (directSumIn E i).app x ((directSumIn E i).adj x u) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, AdjointableOp.zero_app]; rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AdjointableOp.add_app, add_apply, ih,
        hilbCategory_comp, hilbCategory_starHom, AdjointableOp.comp_app, AdjointableOp.symm_app]
  rw [h_app Finset.univ, hilbCategory_idObj, AdjointableOp.id_app]
  simp only [directSumIn_adj, directSumIn_app]
  exact (LargeRightHilbertModule.DirectSumSpace.eq_sum_single _ x u).symm

/-- The inclusions `directSumIn (fun i ↦ xs.get i)` exhibit `directSum (fun i ↦ xs.get i)` as a
finite $*$-direct sum of `xs` in `A.hilbCategory` (`\label{prop:csc-hilb-category}`,
`\label{findirsumhilb}`). -/
theorem isDirectSum_directSum (xs : List (RightHilbertModule A)) :
    (A.hilbCategory).IsDirectSum xs (directSum (fun i ↦ xs.get i))
      (directSumIn (fun i ↦ xs.get i)) := ⟨directSumIn_isIsometry _, sum_directSumIn_comp_symm _⟩

end RightHilbertModule

/-- `A.hilbCategory` admits all finite $*$-direct sums (`\label{prop:csc-hilb-category}`). -/
theorem hasFiniteDirectSums_hilbCategory (A : CStarCategory.{u, v}) :
    (A.hilbCategory).HasFiniteDirectSums := fun xs ↦
  ⟨_, _, RightHilbertModule.isDirectSum_directSum xs⟩

namespace RightHilbertModule

/-- The closed Hilbert submodule `range P` associated to a star-projection `P` on `E`
(`\label{prop:csc-hilb-category}`). -/
noncomputable def rangeSubmodule {E : RightHilbertModule A} (P : (A.hilbCategory).Hom E E)
    (hP : (A.hilbCategory).IsStarProjection P) : HilbertSubmodule E.toLargeRightHilbertModule where
  sub x := LinearMap.range (P.app x).toLinearMap
  isClosed_sub x := by
    have hP2 : ∀ e, P.app x (P.app x e) = P.app x e := fun e ↦ by
      rw [← AdjointableOp.comp_app, ← hilbCategory_comp,
        ((A.hilbCategory).isStarProjection_iff P).mp hP |>.1]
    rw [show (LinearMap.range (P.app x).toLinearMap : Set (E.carrier x)) =
        (ContinuousLinearMap.id ℂ (E.carrier x) - P.app x) ⁻¹' {0} by
      ext v; simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        Set.mem_preimage, sub_apply, ContinuousLinearMap.coe_id', id_eq, Set.mem_singleton_iff,
        sub_eq_zero]; exact ⟨fun ⟨e, he⟩ ↦ he ▸ (hP2 e).symm, fun h ↦ ⟨v, h.symm⟩⟩]
    exact isClosed_singleton.preimage (ContinuousLinearMap.id ℂ (E.carrier x) - P.app x).continuous
  act_mem a hv := by obtain ⟨e, rfl⟩ := hv; exact ⟨E.act e a, P.map_act e a⟩

/-- The small right Hilbert module `im(P)` splitting a star-projection `P` on `E`. -/
noncomputable def rangeModule {E : RightHilbertModule A} (P : (A.hilbCategory).Hom E E)
    (hP : (A.hilbCategory).IsStarProjection P) : RightHilbertModule A where
  toLargeRightHilbertModule := (rangeSubmodule P hP).toLargeRightHilbertModule
  isSmallGenerated := by
    obtain ⟨ι, objOf, gen, hgen⟩ := E.isSmallGenerated
    let genP : ∀ i : ι, (rangeSubmodule P hP).sub (objOf i) := fun i ↦ ⟨P.app _ (gen i), gen i, rfl⟩
    refine ⟨ι, objOf, genP, eq_top_iff.mpr fun x ⟨v, e, he⟩ _ ↦ ?_⟩
    let R := (rangeSubmodule P hP).toLargeRightHilbertModule
    let M := R.generatedSubmodule objOf genP
    let φ : ∀ y, E.carrier y →L[ℂ] R.carrier y := fun y ↦ ⟨⟨⟨fun e ↦ ⟨P.app y e, e, rfl⟩,
      fun _ _ ↦ Subtype.ext (map_add _ _ _)⟩, fun _ _ ↦ Subtype.ext (map_smul _ _ _)⟩,
      (P.app y).continuous.subtype_mk _⟩
    have hsub : E.toLargeRightHilbertModule.generatedSubmodule objOf gen ≤
        ⟨fun y ↦ (M.sub y).comap (φ y).toLinearMap,
          fun y ↦ (M.isClosed_sub y).preimage (φ y).continuous, fun a he ↦ by
            simp only [Submodule.mem_comap, ContinuousLinearMap.coe_coe] at he ⊢
            rw [show φ _ (E.act _ a) = R.act (φ _ _) a from Subtype.ext (P.map_act _ a)]
            exact M.act_mem a he⟩ := sInf_le fun i ↦ R.mem_generatedSubmodule _ _ i
    rw [hgen] at hsub; exact he ▸ hsub x trivial

lemma rangeModule_carrier {E : RightHilbertModule A} (P : (A.hilbCategory).Hom E E)
    (hP : (A.hilbCategory).IsStarProjection P) (x : A.Obj) :
    (rangeModule P hP).carrier x = (rangeSubmodule P hP).sub x := rfl

/-- Canonical isometric inclusion `rangeModule P hP → E` in `hilbCategory A`. -/
noncomputable def rangeIncl {E : RightHilbertModule A} (P : (A.hilbCategory).Hom E E)
    (hP : (A.hilbCategory).IsStarProjection P) : (A.hilbCategory).Hom (rangeModule P hP) E :=
  AdjointableOp.ofAdjoint
    (fun _ ↦ ⟨⟨⟨fun v ↦ v.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, continuous_subtype_val⟩)
    (fun x ↦ ⟨⟨⟨fun e ↦ ⟨P.app x e, e, rfl⟩, fun _ _ ↦ Subtype.ext (map_add _ _ _)⟩,
      fun _ _ ↦ Subtype.ext (map_smul _ _ _)⟩, (P.app x).continuous.subtype_mk _⟩)
    (fun {x y} v e ↦ by
      obtain ⟨hP2, hPstar⟩ := ((A.hilbCategory).isStarProjection_iff P).mp hP
      have hPv : P.app y v.1 = v.1 := by
        obtain ⟨w, hw⟩ := v.2; dsimp [rangeSubmodule] at hw
        rw [← hw, ← AdjointableOp.comp_app, ← hilbCategory_comp]
        exact congrArg (fun S : AdjointableOp E E ↦ S.app y w) hP2
      change E.inner v.1 e = E.inner v.1 (P.app x e); conv_lhs => rw [← hPv]
      rw [P.isAdjoint, ← AdjointableOp.symm_app, ← hilbCategory_starHom, hPstar])
    ⟨1, fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
      (le_rfl : ‖v.1‖ ≤ ‖v‖).trans_eq (one_mul _).symm⟩

@[simp, grind =] lemma rangeIncl_app {E : RightHilbertModule A} (P : (A.hilbCategory).Hom E E)
    (hP : (A.hilbCategory).IsStarProjection P) (x : A.Obj) (v : (rangeModule P hP).carrier x) :
    (rangeIncl P hP).app x v = v.1 :=
  congrArg (· v) (AdjointableOp.ofAdjoint_app (E := rangeModule P hP) (F := E) x)
@[simp, grind =] lemma rangeIncl_adj {E : RightHilbertModule A} (P : (A.hilbCategory).Hom E E)
    (hP : (A.hilbCategory).IsStarProjection P) (x : A.Obj) (e : E.carrier x) :
    ((rangeIncl P hP).adj x e).1 = P.app x e :=
  congrArg (fun f ↦ (f e).1) (AdjointableOp.ofAdjoint_adj (E := rangeModule P hP) (F := E) x)

/-- `rangeIncl P hP` is an isometry in `A.hilbCategory`. -/
theorem rangeIncl_isIsometry {E : RightHilbertModule A} (P : (A.hilbCategory).Hom E E)
    (hP : (A.hilbCategory).IsStarProjection P) : (A.hilbCategory).IsIsometry (rangeIncl P hP) :=
  ((A.hilbCategory).isIsometry_iff _).mpr <| AdjointableOp.ext fun x v ↦ Subtype.ext <| by
    obtain ⟨w, hw⟩ := v.2; dsimp [rangeSubmodule] at hw
    simp only [hilbCategory_comp, hilbCategory_starHom, AdjointableOp.comp_app,
      AdjointableOp.symm_app, rangeIncl_app, rangeIncl_adj, hilbCategory_idObj,
      AdjointableOp.id_app]
    rw [← hw, ← AdjointableOp.comp_app, ← hilbCategory_comp]
    exact congrArg (fun S : AdjointableOp E E ↦ S.app x w)
      (((A.hilbCategory).isStarProjection_iff P).mp hP).1

/-- `rangeIncl P hP` splits `P` as `v ∘ v^* = P`. -/
theorem comp_starHom_rangeIncl {E : RightHilbertModule A}
    (P : (A.hilbCategory).Hom E E) (hP : (A.hilbCategory).IsStarProjection P) :
    (A.hilbCategory).comp (rangeIncl P hP) ((A.hilbCategory).starHom (rangeIncl P hP)) = P :=
  AdjointableOp.ext fun _ _ ↦ by simp [hilbCategory_comp, hilbCategory_starHom]

lemma id_sub_isStarProjection {E : RightHilbertModule A}
    (P : (A.hilbCategory).Hom E E) (hP : (A.hilbCategory).IsStarProjection P) :
    (A.hilbCategory).IsStarProjection ((A.hilbCategory).idObj E - P) := by
  obtain ⟨hP2, hPstar⟩ := ((A.hilbCategory).isStarProjection_iff P).mp hP
  rw [(A.hilbCategory).isStarProjection_iff]; refine ⟨AdjointableOp.ext fun x e ↦ ?_, by
    rw [(A.hilbCategory).starHom_sub, (A.hilbCategory).starHom_idObj, hPstar]⟩
  rw [hilbCategory_comp, AdjointableOp.comp_app, hilbCategory_idObj, AdjointableOp.sub_app]
  simp only [sub_apply, AdjointableOp.id_app, map_sub]
  rw [show P.app x (P.app x e) = P.app x e by
    rw [← AdjointableOp.comp_app, ← hilbCategory_comp]
    exact congrArg (fun S : AdjointableOp E E ↦ S.app x e) hP2]; abel

/-- The small right Hilbert module `ker(P) = im(1 - P)` splitting a star-projection `P` on `E`. -/
noncomputable def kerModule {E : RightHilbertModule A} (P : (A.hilbCategory).Hom E E)
    (hP : (A.hilbCategory).IsStarProjection P) : RightHilbertModule A :=
  rangeModule ((A.hilbCategory).idObj E - P) (id_sub_isStarProjection P hP)

/-- Unitary splitting `im(P) ⊕ ker(P) ≅ E` showing `hilbCategory A` is idempotent complete
(`\label{prop:csc-hilb-category}`). -/
noncomputable def rangeKerIso {E : RightHilbertModule A} (P : (A.hilbCategory).Hom E E)
    (hP : (A.hilbCategory).IsStarProjection P) :
    (A.hilbCategory).UnitaryIso (directSum ![rangeModule P hP, kerModule P hP]) E :=
  let F : Fin 2 → LargeRightHilbertModule.{u, v} A :=
    fun i ↦ (![rangeModule P hP, kerModule P hP] i).toLargeRightHilbertModule
  AdjointableOp.unitaryIsoOfSurjectiveInnerPreserving
    (E := directSum ![rangeModule P hP, kerModule P hP]) (F := E)
    (fun x u ↦ ((u : LargeRightHilbertModule.DirectSumSpace F x).toFun 0).1 +
      ((u : LargeRightHilbertModule.DirectSumSpace F x).toFun 1).1)
    (fun x e ↦ ⟨(⟨fun | 0 => ⟨P.app x e, e, rfl⟩ | 1 => ⟨e - P.app x e, ⟨e, by
        change ((A.hilbCategory.idObj E - P).app x) e = _
        rw [hilbCategory_idObj, AdjointableOp.sub_app, sub_apply, AdjointableOp.id_app]⟩⟩⟩ :
      LargeRightHilbertModule.DirectSumSpace F x), by change P.app x e + (e - P.app x e) = e; abel⟩)
    (fun {x y} u v ↦ by
      obtain ⟨hP2, hPstar⟩ := ((A.hilbCategory).isStarProjection_iff P).mp hP
      have hP_id : ∀ {z} (w : E.carrier z), P.app z (P.app z w) = P.app z w := fun w ↦ by
        rw [← AdjointableOp.comp_app, ← hilbCategory_comp]
        exact congrArg (fun S : AdjointableOp E E ↦ S.app _ w) hP2
      have hcross : ∀ {z₁ z₂} (a₁ : (rangeModule P hP).carrier z₁)
          (a₂ : (kerModule P hP).carrier z₂), E.inner a₁.1 a₂.1 = 0 := fun a₁ a₂ ↦ by
        obtain ⟨e₁, he₁⟩ := a₁.2; obtain ⟨e₂, he₂⟩ := a₂.2
        rw [← show P.app _ e₁ = a₁.1 from he₁, ← hP_id e₁, P.isAdjoint, ← AdjointableOp.symm_app,
          ← hilbCategory_starHom, hPstar, ← show ((A.hilbCategory.idObj E - P).app _) e₂ = a₂.1
            from he₂, hilbCategory_idObj, AdjointableOp.sub_app, sub_apply, AdjointableOp.id_app,
          map_sub, E.inner_sub_right, hP_id e₂, sub_self]
      let u' : LargeRightHilbertModule.DirectSumSpace F y := u
      let v' : LargeRightHilbertModule.DirectSumSpace F x := v
      change E.inner ((u'.toFun 0).1 + (u'.toFun 1).1) ((v'.toFun 0).1 + (v'.toFun 1).1) =
        ∑ i : Fin 2, (F i).inner (u'.toFun i) (v'.toFun i)
      rw [E.inner_add_left, E.inner_add_right, E.inner_add_right, hcross (u'.toFun 0) (v'.toFun 1),
        E.inner_symm (u'.toFun 1).1, hcross (v'.toFun 0) (u'.toFun 1), A.starHom_zero, add_zero,
        zero_add, Fin.sum_univ_two]; rfl)

end RightHilbertModule
end DirectSumHilb

/-- The $C^*$-category `A.hilbCategory` is idempotent complete
(`\label{prop:csc-hilb-category}`). -/
theorem isIdempotentComplete_hilbCategory (A : CStarCategory.{u, v}) :
    (A.hilbCategory).IsIdempotentComplete := fun _ P hP ↦
  ⟨RightHilbertModule.rangeModule P hP, RightHilbertModule.rangeIncl P hP,
    RightHilbertModule.rangeIncl_isIsometry P hP, RightHilbertModule.comp_starHom_rangeIncl P hP⟩

/-! ### Finitely generated free and projective right Hilbert modules -/

namespace RightHilbertModule
variable {A : CStarCategory.{u, v}}

/-- A right Hilbert `A`-module `E` is *finitely generated free* if it is unitarily isomorphic in
`A.hilbCategory` to a finite direct sum of representable modules `A.repModule (xs i)`
(`\label{prop:csc-hilb-category}`). -/
def IsFinGenFree (E : RightHilbertModule A) : Prop := ∃ (n : ℕ) (xs : Fin n → A.Obj),
  Nonempty ((A.hilbCategory).UnitaryIso (directSum (fun i ↦ A.repModule (xs i))) E)

lemma isFinGenFree_def (E : RightHilbertModule A) :
    E.IsFinGenFree = (∃ (n : ℕ) (xs : Fin n → A.Obj),
      Nonempty ((A.hilbCategory).UnitaryIso (directSum (fun i ↦ A.repModule (xs i))) E)) := rfl
@[simp, grind =] lemma isFinGenFree_iff (E : RightHilbertModule A) :
    E.IsFinGenFree ↔ ∃ (n : ℕ) (xs : Fin n → A.Obj),
      Nonempty ((A.hilbCategory).UnitaryIso (directSum (fun i ↦ A.repModule (xs i))) E) := Iff.rfl

/-- A right Hilbert `A`-module `E` is *finitely generated projective* if it is unitarily isomorphic
in `A.hilbCategory` to the range of a star-projection on a finite direct sum of representable
modules. -/
def IsFinGenProjective (E : RightHilbertModule A) : Prop :=
  ∃ (n : ℕ) (xs : Fin n → A.Obj) (P : (A.hilbCategory).Hom (directSum (fun i ↦ A.repModule (xs i)))
    (directSum (fun i ↦ A.repModule (xs i)))) (_ : (A.hilbCategory).IsStarProjection P),
    Nonempty ((A.hilbCategory).UnitaryIso (rangeModule P ‹_›) E)

lemma isFinGenProjective_def (E : RightHilbertModule A) : E.IsFinGenProjective = (∃ (n : ℕ)
    (xs : Fin n → A.Obj) (P : (A.hilbCategory).Hom (directSum (fun i ↦ A.repModule (xs i)))
      (directSum (fun i ↦ A.repModule (xs i)))) (hP : (A.hilbCategory).IsStarProjection P),
    Nonempty ((A.hilbCategory).UnitaryIso (rangeModule P hP) E)) := rfl
@[simp, grind =] lemma isFinGenProjective_iff (E : RightHilbertModule A) :
    E.IsFinGenProjective ↔ ∃ (n : ℕ) (xs : Fin n → A.Obj)
      (P : (A.hilbCategory).Hom (directSum (fun i ↦ A.repModule (xs i)))
        (directSum (fun i ↦ A.repModule (xs i)))) (hP : (A.hilbCategory).IsStarProjection P),
      Nonempty ((A.hilbCategory).UnitaryIso (rangeModule P hP) E) := Iff.rfl

theorem isFinGenFree_of_unitaryIso {E F : RightHilbertModule A}
    (hEF : (A.hilbCategory).UnitaryIso E F) (hE : E.IsFinGenFree) : F.IsFinGenFree :=
  let ⟨n, xs, ⟨u⟩⟩ := hE; ⟨n, xs, ⟨u.trans hEF⟩⟩
theorem isFinGenProjective_of_unitaryIso {E F : RightHilbertModule A}
    (hEF : (A.hilbCategory).UnitaryIso E F) (hE : E.IsFinGenProjective) : F.IsFinGenProjective :=
  let ⟨n, xs, P, hP, ⟨u⟩⟩ := hE; ⟨n, xs, P, hP, ⟨u.trans hEF⟩⟩

/-- Every finitely generated free right Hilbert `A`-module is finitely generated projective. -/
theorem IsFinGenFree.isFinGenProjective {E : RightHilbertModule A} (hE : E.IsFinGenFree) :
    E.IsFinGenProjective :=
  let ⟨n, xs, ⟨u⟩⟩ := hE
  let hId := (A.hilbCategory).isStarProjection_idObj (directSum (fun i ↦ A.repModule (xs i)))
  ⟨n, xs, _, hId, ⟨UnitaryIso.trans (UnitaryIso.mk (rangeIncl _ hId)
    (rangeIncl_isIsometry _ hId) (comp_starHom_rangeIncl _ hId)) u⟩⟩

/-- A right Hilbert `A`-module `E` is finitely generated projective if and only if it embeds via
an isometry in `A.hilbCategory` as a direct summand of a finitely generated free module. -/
theorem isFinGenProjective_iff_isometry_to_free (E : RightHilbertModule A) :
    E.IsFinGenProjective ↔ ∃ (F : RightHilbertModule A), F.IsFinGenFree ∧
      ∃ j : (A.hilbCategory).Hom E F, (A.hilbCategory).IsIsometry j := by
  refine ⟨fun ⟨n, xs, P, hP, ⟨u⟩⟩ ↦ ?_, fun ⟨F, ⟨n, xs, ⟨u⟩⟩, j, hj⟩ ↦ ?_⟩
  · let F := directSum (fun i ↦ A.repModule (xs i))
    refine ⟨F, ⟨n, xs, ⟨UnitaryIso.refl (A.hilbCategory) F⟩⟩,
      (A.hilbCategory).comp (rangeIncl P hP) u.inv, ?_⟩
    rw [(A.hilbCategory).isIsometry_iff, (A.hilbCategory).starHom_comp,
      (A.hilbCategory).comp_assoc, ← (A.hilbCategory).comp_assoc ((A.hilbCategory).starHom
        (rangeIncl P hP)), ((A.hilbCategory).isIsometry_iff _).mp (rangeIncl_isIsometry P hP),
      (A.hilbCategory).idObj_comp]; simpa [UnitaryIso.inv_def] using u.hom_comp_starHom
  · let F₀ := directSum (fun i ↦ A.repModule (xs i))
    let w : (A.hilbCategory).Hom E F₀ := (A.hilbCategory).comp u.inv j
    have hw : (A.hilbCategory).IsIsometry w := by
      rw [(A.hilbCategory).isIsometry_iff, (A.hilbCategory).starHom_comp,
        (A.hilbCategory).comp_assoc, ← (A.hilbCategory).comp_assoc _ u.inv,
        show (A.hilbCategory).comp ((A.hilbCategory).starHom u.inv) u.inv =
          (A.hilbCategory).idObj F from by simpa [UnitaryIso.inv_def] using u.hom_comp_starHom,
        (A.hilbCategory).idObj_comp]; exact hj
    let P : (A.hilbCategory).Hom F₀ F₀ := (A.hilbCategory).comp w ((A.hilbCategory).starHom w)
    have hw_app : ∀ {z} (e : E.carrier z), w.adj z (w.app z e) = e := fun {z} e ↦ by
      simpa [hilbCategory_comp, hilbCategory_starHom, hilbCategory_idObj] using
        congrArg (fun S : AdjointableOp E E ↦ S.app z e) (((A.hilbCategory).isIsometry_iff w).mp hw)
    exact ⟨n, xs, P, hw.isStarProjection_comp_starHom,
      ⟨(AdjointableOp.unitaryIsoOfSurjectiveInnerPreserving (E := E)
        (F := rangeModule P hw.isStarProjection_comp_starHom) (fun x e ↦ ⟨w.app x e, w.app x e, by
          simp [P, hilbCategory_comp, hilbCategory_starHom, hw_app]⟩)
        (fun x ⟨_, f, hf⟩ ↦ ⟨w.adj x f, Subtype.ext <| by
          simpa [P, hilbCategory_comp, hilbCategory_starHom] using hf⟩) (fun {x y} e f ↦ by
          change F₀.inner (w.app y e) (w.app x f) = E.inner e f; rw [w.isAdjoint, hw_app])).symm⟩⟩

end RightHilbertModule

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def directSumSingleIso {A : CStarCategory.{u, v}}
    (E : RightHilbertModule A) :
    (A.hilbCategory).UnitaryIso (RightHilbertModule.directSum fun _ : Fin 1 ↦ E) E :=
  let F : Fin 1 → LargeRightHilbertModule.{u, v} A := fun _ ↦ E.toLargeRightHilbertModule
  AdjointableOp.unitaryIsoOfSurjectiveInnerPreserving
    (fun x u ↦ (u : LargeRightHilbertModule.DirectSumSpace F x).toFun 0)
    (fun _ c ↦ ⟨(⟨fun _ ↦ c⟩ : LargeRightHilbertModule.DirectSumSpace F _), rfl⟩)
    (fun {x y} u v ↦ by
      change E.inner (u.toFun 0) (v.toFun 0) = ∑ i : Fin 1, E.inner (u.toFun i) (v.toFun i); simp)

/-- Positive and negative witnesses on `ofCStarAlgebra ℂ`: `repModule` is nontrivial, finitely
generated free, and finitely generated projective; `id` is positive and unitary while `-id` is not
positive and `0` is not unitary; `hilbCategory` admits finite $*$-direct sums. -/
theorem hilbCategory_complex_witnesses :
    let A := ofCStarAlgebra.{0, 0} ℂ; let E := A.repModule PUnit.unit
    Nontrivial (E.carrier PUnit.unit) ∧ E.IsFinGenFree ∧ E.IsFinGenProjective ∧
      (A.hilbCategory).HasFiniteDirectSums ∧
      (0 ≤ (A.hilbCategory).idObj E ∧ ¬ (0 ≤ -(A.hilbCategory).idObj E)) ∧
      ((A.hilbCategory).IsUnitary ((A.hilbCategory).idObj E) ∧
        ¬ (A.hilbCategory).IsUnitary (0 : (A.hilbCategory).Hom E E)) := by
  intro A E; let x0 : A.Obj := PUnit.unit; let one : E.carrier x0 := (1 : ℂ)
  have hFree : E.IsFinGenFree := ⟨1, fun _ ↦ x0, ⟨directSumSingleIso E⟩⟩
  refine ⟨inferInstanceAs (Nontrivial ℂ), hFree, hFree.isFinGenProjective,
    hasFiniteDirectSums_hilbCategory A, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [AdjointableOp.nonneg_iff_inner_nonneg]; intro _ e; simpa using E.inner_self_nonneg e
  · intro hneg; obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hneg
    have hB1 := congrArg (fun S : AdjointableOp E E ↦ E.inner one (S.app x0 one)) hB
    have hLHS : E.inner one ((-(A.hilbCategory).idObj E).app x0 one) = (-1 : ℂ) := by
      rw [hilbCategory_idObj, AdjointableOp.neg_app, neg_apply, AdjointableOp.id_app]
      change star (1 : ℂ) * (-1 : ℂ) = -1; simp
    let b : ℂ := B.app x0 one; have hRHS : E.inner one ((star B * B).app x0 one) = star b * b := by
      rw [BanachStarCategory.end_mul_def, BanachStarCategory.end_star_def, hilbCategory_comp,
        hilbCategory_starHom, AdjointableOp.comp_app, AdjointableOp.symm_app, ← B.isAdjoint]; rfl
    have hre := congrArg Complex.re (hLHS.symm.trans (hB1.trans hRHS))
    simp only [Complex.neg_re, Complex.one_re, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, neg_mul, sub_neg_eq_add] at hre; nlinarith [sq_nonneg b.re, sq_nonneg b.im]
  · rw [AdjointableOp.isUnitary_iff]; exact ⟨fun _ e ↦ ⟨e, by simp⟩, fun _ _ ↦ by simp⟩
  · intro h; have h1 := congrArg (fun S : AdjointableOp E E ↦ S.app x0 one) ((mul_zero
      (star (0 : AdjointableOp E E))).symm.trans h.1); rw [hilbCategory_idObj,
      AdjointableOp.id_app, AdjointableOp.zero_app, zero_apply] at h1
    exact zero_ne_one (show (0 : ℂ) = 1 from h1)

/-- Negative `[Nontrivial]` non-vacuity witness: `ofCStarAlgebra ℂ` has a nontrivial endomorphism
algebra yet fails `HasFiniteDirectSums`. -/
theorem not_hasFiniteDirectSums_ofCStarAlgebra_complex :
    let A := ofCStarAlgebra.{0, 0} ℂ
    Nontrivial (A.Hom PUnit.unit PUnit.unit) ∧ ¬ A.HasFiniteDirectSums := by
  refine ⟨inferInstanceAs (Nontrivial ℂ), fun h ↦ ?_⟩
  obtain ⟨w, ι, h_iso, h_sum⟩ := h [PUnit.unit, PUnit.unit]; cases w
  let f : Fin 2 → ℂ := fun i ↦ ι i; have hs : ∑ i : Fin 2, f i * star (f i) = 1 := h_sum
  rw [Fin.sum_univ_two, mul_comm (f 0), show star (f 0) * f 0 = 1 from h_iso 0, mul_comm (f 1),
    show star (f 1) * f 1 = 1 from h_iso 1] at hs; norm_num at hs

/-- Sharpness witness distinguishing `IsFinGenProjective` from `IsFinGenFree`: over
`ofCStarAlgebra (Fin 2 → ℂ)`, the range of the rank-one projection `(1, 0)` on the representable
module is nontrivial and finitely generated projective, yet not finitely generated free (by
complex vector-space dimension parity). -/
theorem isFinGenProjective_not_isFinGenFree_prod_complex :
    let A := ofCStarAlgebra.{0, 0} (Fin 2 → ℂ); let E := A.repModule PUnit.unit
    let p : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
    let mulP : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := ⟨⟨⟨fun f ↦ p * f, fun _ _ ↦ mul_add _ _ _⟩,
      fun _ _ ↦ mul_smul_comm _ _ _⟩, continuous_const.mul continuous_id⟩
    let P : (A.hilbCategory).Hom E E := AdjointableOp.ofAdjoint (fun _ ↦ mulP) (fun _ ↦ mulP)
      (fun (e f : Fin 2 → ℂ) ↦ by
        change star (p * e) * f = star e * (p * f)
        ext i; simp only [Pi.mul_apply, Pi.star_apply, star_mul']
        rw [show star (p i) = p i by fin_cases i <;> simp [p]]; ring)
      ⟨‖p‖, fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) (norm_mul_le p)⟩
    have hP : (A.hilbCategory).IsStarProjection P :=
      ⟨AdjointableOp.ext fun x e ↦ (by
        have happ : ∀ v, P.app x v = mulP v := fun v ↦
          congrArg (· v) (AdjointableOp.ofAdjoint_app (E := E) (F := E) x)
        rw [hilbCategory_comp, AdjointableOp.comp_app, happ, happ]
        let f : Fin 2 → ℂ := e; change p * (p * f) = p * f; ext i; fin_cases i <;> simp [p]),
      AdjointableOp.ext fun x e ↦ (by
        rw [hilbCategory_starHom, AdjointableOp.symm_app]
        exact (congrArg (· e) (AdjointableOp.ofAdjoint_adj (E := E) (F := E) x)).trans
          (congrArg (· e) (AdjointableOp.ofAdjoint_app (E := E) (F := E) x)).symm)⟩
    let M := RightHilbertModule.rangeModule P hP
    Nontrivial (M.carrier PUnit.unit) ∧ M.IsFinGenProjective ∧ ¬ M.IsFinGenFree := by
  intro A E p mulP P hP M; let x0 : A.Obj := PUnit.unit
  have happ : ∀ x (e : E.carrier x), P.app x e = mulP e := fun x e ↦
    congrArg (· e) (AdjointableOp.ofAdjoint_app (E := E) (F := E) x)
  have hM_equiv : M.carrier x0 ≃ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ v.1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨c • p, c • p, by
        change P.app x0 (c • p) = c • p
        rw [happ x0 (c • p)]; change p * (c • p) = c • p; ext i; fin_cases i <;> simp [p]⟩
      left_inv := fun ⟨v, f, hf⟩ ↦ Subtype.ext <| funext fun i ↦ by
        let f' : Fin 2 → ℂ := f; have hf' : p * f' = v := (happ x0 f).symm.trans hf
        fin_cases i; · simp [p]
        · have h1 := congrFun hf' 1; simp [p] at h1; simp [← h1, p]
      right_inv := fun c ↦ by simp [p] }; refine ⟨hM_equiv.symm.injective.nontrivial, ?_, ?_⟩
  · rw [RightHilbertModule.isFinGenProjective_iff_isometry_to_free]
    exact ⟨E, ⟨1, fun _ ↦ x0, ⟨directSumSingleIso E⟩⟩, RightHilbertModule.rangeIncl P hP,
      RightHilbertModule.rangeIncl_isIsometry P hP⟩
  rintro ⟨n, xs, ⟨u⟩⟩; let F := RightHilbertModule.directSum (fun i ↦ A.repModule (xs i))
  have hF_equiv : F.carrier x0 ≃ₗ[ℂ] (Fin n → Fin 2 → ℂ) :=
    { toFun := fun w i ↦ w.toFun i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun g ↦ ⟨g⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let uLin : F.carrier x0 ≃ₗ[ℂ] M.carrier x0 :=
    { toFun := fun w ↦ u.hom.app x0 w, map_add' := fun _ _ ↦ map_add _ _ _,
      map_smul' := fun _ _ ↦ map_smul _ _ _, invFun := fun m ↦ u.inv.app x0 m,
      left_inv := fun w ↦ (by
        simpa [F, UnitaryIso.inv_def, hilbCategory_comp, hilbCategory_starHom, hilbCategory_idObj]
          using congrArg (fun S : AdjointableOp F F ↦ S.app x0 w) u.starHom_comp_hom)
      right_inv := fun m ↦ (by
        simpa [UnitaryIso.inv_def, hilbCategory_comp, hilbCategory_starHom, hilbCategory_idObj]
          using congrArg (fun S : AdjointableOp M M ↦ S.app x0 m) u.hom_comp_starHom) }
  have hrank := (hF_equiv.symm.trans (uLin.trans hM_equiv)).finrank_eq
  simp only [Module.finrank_pi_fintype, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Module.finrank_self, mul_one] at hrank; omega

end Witnesses

end CStarCategory
