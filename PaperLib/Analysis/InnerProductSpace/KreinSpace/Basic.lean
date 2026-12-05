/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Complex Kreĭn Spaces and Fundamental Decompositions

Foundational theory of complex Kreĭn spaces `(H, +, •, τ, [·, ·])` modeled on complex
topological vector spaces without baking a fixed norm into the typeclass, avoiding any
`NormedAddCommGroup` instance diamond with Hilbert spaces. Following Mathlib's
`InnerProductSpace ℂ H` convention, `kreinInner x y` is conjugate-linear in `x` and `ℂ`-linear
in `y`.

## Main declarations

* `KreinSpace`, `kreinInner`: typeclass for complex Kreĭn spaces admitting a fundamental symmetry
  and compatible complete Hilbert norm.
* `KreinSpace.AssocHilbert`, `KreinSpace.nonempty_assocHilbert`,
  `KreinSpace.AssocHilbert.Carrier`, `KreinSpace.AssocHilbert.toCarrier`,
  `KreinSpace.AssocHilbert.norm`, `KreinSpace.AssocHilbert.inner`,
  `KreinSpace.AssocHilbert.mapCLM`, `KreinSpace.AssocHilbert.conjCLM`,
  `KreinSpace.AssocHilbert.symmetryCLM`, `KreinSpace.AssocHilbert.opNorm`: associated Hilbert
  structures, diamond-free Hilbert carrier, operator conjugation, and Hilbert operator norms.
* `KreinSpace.kreinInner_add_left`, `KreinSpace.kreinInner_smul_left`,
  `KreinSpace.kreinInner_nondegenerate_left`, `KreinSpace.kreinInner_nondegenerate_right`,
  `KreinSpace.continuous_kreinInner`, `KreinSpace.isTopologicalAddGroup`,
  `KreinSpace.continuousSMul`, `KreinSpace.t2Space`: sesquilinearity, nondegeneracy, continuity,
  and topological vector space instances.
* `KreinSpace.exists_norm_equiv`, `KreinSpace.exists_opNorm_equiv`,
  `KreinSpace.bddAbove_opNorm_iff`, `KreinSpace.summable_norm_sq_iff`,
  `KreinSpace.summable_opNorm_iff`, `KreinSpace.topology_unique`: equivalence of associated
  Hilbert norms and operator norms, and uniqueness of the strong Kreĭn space topology.
* `KreinSpace.AssocHilbert.posProj`, `KreinSpace.AssocHilbert.negProj`,
  `KreinSpace.AssocHilbert.posSubspace`, `KreinSpace.AssocHilbert.negSubspace`: fundamental
  projections and decomposition `H = H₊ ⊕ H₋`.
* `KreinSpace.IsUniformlyPositive`, `KreinSpace.IsUniformlyNegative`,
  `KreinSpace.IsPositiveSubspace`, `KreinSpace.IsStrictlyPositiveSubspace`,
  `KreinSpace.IsNegativeSubspace`, `KreinSpace.IsStrictlyNegativeSubspace`,
  `KreinSpace.IsNeutral`, `ContinuousLinearEquiv.IsKreinIso`: invariant subspace predicates and
  Kreĭn space isomorphisms.
* `KreinSpace.ofSymmetry`, `KreinSpace.ofSymmetryAssocHilbert`, `KreinSpace.ofHilbert`,
  `KreinSpace.antiSpace`, `KreinSpace.ofProd`, `KreinSpace.ofProdAssocHilbert`: constructors and
  concrete finite- and infinite-dimensional indefinite witnesses.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace PaperLib

universe u v w

/-! ### The `KreinSpace` typeclass -/

/-- A complex Kreĭn space: a complex topological vector space `(H, +, •, τ)` equipped with an
indefinite Hermitian inner product `kreinInner` (conjugate-linear in the first argument and
`ℂ`-linear in the second) admitting a fundamental symmetry and compatible complete Hilbert norm. -/
class KreinSpace (H : Type u) [AddCommGroup H] [Module ℂ H] [t : TopologicalSpace H] where
  /-- The indefinite Hermitian inner product, conjugate-linear in `x` and `ℂ`-linear in `y`. -/
  kreinInner : H → H → ℂ
  /-- Additivity of `kreinInner` in the second argument. -/
  kreinInner_add_right (x y z : H) : kreinInner x (y + z) = kreinInner x y + kreinInner x z
  /-- `ℂ`-linearity of `kreinInner` in the second argument. -/
  kreinInner_smul_right (x y : H) (c : ℂ) : kreinInner x (c • y) = c * kreinInner x y
  /-- Conjugate symmetry of `kreinInner`. -/
  kreinInner_conj_symm (x y : H) : starRingEnd ℂ (kreinInner y x) = kreinInner x y
  /-- Existence of a compatible complete Hilbert structure and fundamental symmetry `J`. -/
  exists_fundamentalSymmetry :
    ∃ (n : NormedAddCommGroup H) (i : @InnerProductSpace ℂ H _ n.toSeminormedAddCommGroup),
      @CompleteSpace H n.toUniformSpace ∧ n.toUniformSpace.toTopologicalSpace = t ∧
      ∃ J : H →L[ℂ] H, J.comp J = ContinuousLinearMap.id ℂ H ∧
        (∀ x y, @inner ℂ H i.toInner (J x) y = @inner ℂ H i.toInner x (J y)) ∧
        (∀ x y, kreinInner x y = @inner ℂ H i.toInner (J x) y)

attribute [simp] KreinSpace.kreinInner_conj_symm

namespace KreinSpace

/-! ### Associated Hilbert space structures and carriers -/

/-- An associated Hilbert space structure on a complex Kreĭn space `H`, bundling an admissible
complete Hilbert norm and inner product inducing the topology of `H` and a fundamental symmetry. -/
structure AssocHilbert (H : Type u) [AddCommGroup H] [Module ℂ H] [t : TopologicalSpace H]
    [KreinSpace H] where
  /-- The admissible Hilbert norm and metric structure on `H`. -/
  normedAddCommGroup : NormedAddCommGroup H
  /-- The Hilbert inner product space structure on `H` inducing `normedAddCommGroup`. -/
  innerProductSpace : @InnerProductSpace ℂ H _ normedAddCommGroup.toSeminormedAddCommGroup
  /-- Completeness of `H` with respect to the associated Hilbert metric. -/
  completeSpace : @CompleteSpace H normedAddCommGroup.toUniformSpace
  /-- Compatibility of the Hilbert norm topology with the ambient topology of `H`. -/
  topology_eq : normedAddCommGroup.toUniformSpace.toTopologicalSpace = t
  /-- The fundamental symmetry `J : H →L[ℂ] H`. -/
  symmetry : H →L[ℂ] H
  /-- Involutivity `J ∘ J = id`. -/
  symmetry_sq : symmetry.comp symmetry = ContinuousLinearMap.id ℂ H
  /-- Self-adjointness of `J` in the associated Hilbert inner product. -/
  symmetry_selfAdjoint : ∀ x y, @inner ℂ H innerProductSpace.toInner (symmetry x) y =
    @inner ℂ H innerProductSpace.toInner x (symmetry y)
  /-- Representation of the Kreĭn inner product as `[x, y] = ⟪J x, y⟫`. -/
  kreinInner_eq : ∀ x y, kreinInner x y = @inner ℂ H innerProductSpace.toInner (symmetry x) y

/-- Every complex Kreĭn space admits at least one associated Hilbert space structure. -/
theorem nonempty_assocHilbert (H : Type u) [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    [KreinSpace H] : Nonempty (AssocHilbert H) :=
  let ⟨n, i, hc, ht, J, hJsq, hJsa, hJk⟩ := KreinSpace.exists_fundamentalSymmetry (H := H)
  ⟨⟨n, i, hc, ht, J, hJsq, hJsa, hJk⟩⟩

namespace AssocHilbert

section Core

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [t : TopologicalSpace H] [KreinSpace H]

/-- Applying the fundamental symmetry `A.symmetry` twice returns the original vector. -/
@[simp, grind =] theorem symmetry_symmetry (A : AssocHilbert H) (x : H) :
    A.symmetry (A.symmetry x) = x :=
  DFunLike.congr_fun A.symmetry_sq x

private lemma eq_of_assoc_inner_eq (A : AssocHilbert H) {z₁ z₂ : H}
    (h : ∀ u : H, @inner ℂ H A.innerProductSpace.toInner u z₁ =
      @inner ℂ H A.innerProductSpace.toInner u z₂) : z₁ = z₂ := by
  let n := A.normedAddCommGroup; let i := A.innerProductSpace
  let d := @HSub.hSub H H H (@instHSub H n.toSub) z₁ z₂
  have h1 (u : H) : @inner ℂ H i.toInner z₁ u = @inner ℂ H i.toInner z₂ u := by
    rw [← i.conj_inner_symm z₁ u, h u, i.conj_inner_symm z₂ u]
  have hsub : @inner ℂ H i.toInner d d = 0 := by
    have hsum := i.add_left d z₂ d
    rw [@sub_add_cancel H n.toAddGroup z₁ z₂, h1 d] at hsum; exact add_eq_right.mp hsum.symm
  exact (@sub_eq_zero H n.toAddGroup z₁ z₂).mp ((@inner_self_eq_zero ℂ H _ n i d).mp hsub)

private lemma assoc_add_eq (A : AssocHilbert H) (x y : H) :
    @HAdd.hAdd H H H (@instHAdd H A.normedAddCommGroup.toAdd) x y = x + y := by
  let n := A.normedAddCommGroup; let i := A.innerProductSpace
  refine A.eq_of_assoc_inner_eq fun u ↦ ?_
  have hu := A.symmetry_symmetry u
  have hright : @inner ℂ H i.toInner u (@HAdd.hAdd H H H (@instHAdd H n.toAdd) x y) =
      @inner ℂ H i.toInner u x + @inner ℂ H i.toInner u y := by
    rw [← i.conj_inner_symm, i.add_left, map_add, i.conj_inner_symm, i.conj_inner_symm]
  rw [hright, ← hu, ← A.kreinInner_eq, ← A.kreinInner_eq, ← kreinInner_add_right, A.kreinInner_eq]

private lemma assoc_zero_eq (A : AssocHilbert H) :
    @OfNat.ofNat H 0 (@Zero.toOfNat0 H A.normedAddCommGroup.toZero) = (0 : H) := by
  have h1 := @zero_add H A.normedAddCommGroup.toAddZeroClass 0
  rw [A.assoc_add_eq] at h1; simpa using h1

private lemma assoc_neg_eq (A : AssocHilbert H) (x : H) :
    @Neg.neg H A.normedAddCommGroup.toNeg x = -x := by
  have h1 := @neg_add_cancel H A.normedAddCommGroup.toAddGroup x
  rw [A.assoc_add_eq, A.assoc_zero_eq] at h1; exact eq_neg_of_add_eq_zero_left h1

private lemma assoc_smul_eq (A : AssocHilbert H) (c : ℂ) (x : H) :
    @HSMul.hSMul ℂ H H (@instHSMul ℂ H A.innerProductSpace.toSMul) c x = c • x := by
  let i := A.innerProductSpace
  refine A.eq_of_assoc_inner_eq fun u ↦ ?_
  have hu := A.symmetry_symmetry u
  have hsmul : @inner ℂ H i.toInner u (@HSMul.hSMul ℂ H H (@instHSMul ℂ H i.toSMul) c x) =
      c * @inner ℂ H i.toInner u x := by
    rw [← i.conj_inner_symm, i.smul_left, map_mul, starRingEnd_self_apply, i.conj_inner_symm]
  rw [hsmul, ← hu, ← A.kreinInner_eq, ← kreinInner_smul_right, A.kreinInner_eq]

/-- Nominal wrapper equipping `H` with the Hilbert norm, inner product, and completeness of
an associated Hilbert structure `A : AssocHilbert H`, preventing typeclass diamonds with `H`. -/
@[ext]
structure Carrier (A : AssocHilbert H) where
  /-- The underlying vector in `H`. -/
  val : H

namespace Carrier

variable {A : AssocHilbert H}

/-- Metric space structure on `A.Carrier` pulled back from `A.normedAddCommGroup`. -/
noncomputable instance instMetricSpace : MetricSpace A.Carrier :=
  @MetricSpace.induced A.Carrier H Carrier.val (fun _ _ h ↦ Carrier.ext h)
    A.normedAddCommGroup.toMetricSpace

/-- Complete normed additive commutative group structure on `A.Carrier`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup A.Carrier where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul n u := ⟨n • u.val⟩
  add_assoc _ _ _ := Carrier.ext (add_assoc _ _ _)
  zero_add _ := Carrier.ext (zero_add _)
  add_zero _ := Carrier.ext (add_zero _)
  add_comm _ _ := Carrier.ext (add_comm _ _)
  neg_add_cancel _ := Carrier.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Carrier.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Carrier.ext (zero_nsmul _)
  nsmul_succ _ _ := Carrier.ext (succ_nsmul _ _)
  zsmul_zero' _ := Carrier.ext (zero_zsmul _)
  zsmul_succ' _ _ := Carrier.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Carrier.ext (SubNegMonoid.zsmul_neg' _ _)
  norm u := @norm H A.normedAddCommGroup.toNorm u.val
  toMetricSpace := instMetricSpace
  dist_eq u v := by
    let n := A.normedAddCommGroup
    change @dist H n.toDist u.val v.val = @norm H n.toNorm (-u.val + v.val)
    rw [n.dist_eq u.val v.val, A.assoc_add_eq, A.assoc_neg_eq]

/-- Complex Hilbert inner product space structure on `A.Carrier`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℂ A.Carrier where
  smul c u := ⟨c • u.val⟩
  one_smul _ := Carrier.ext (one_smul _ _)
  mul_smul _ _ _ := Carrier.ext (mul_smul _ _ _)
  smul_zero _ := Carrier.ext (smul_zero _)
  smul_add _ _ _ := Carrier.ext (smul_add _ _ _)
  add_smul _ _ _ := Carrier.ext (add_smul _ _ _)
  zero_smul _ := Carrier.ext (zero_smul _ _)
  inner u v := @inner ℂ H A.innerProductSpace.toInner u.val v.val
  norm_smul_le c u := by
    let n := A.normedAddCommGroup
    change @norm H n.toNorm (c • u.val) ≤ ‖c‖ * @norm H n.toNorm u.val
    rw [← A.assoc_smul_eq]
    exact @NormedSpace.norm_smul_le ℂ H _ n.toSeminormedAddCommGroup
      A.innerProductSpace.toNormedSpace c u.val
  norm_sq_eq_re_inner u := @InnerProductSpace.norm_sq_eq_re_inner ℂ H _
    A.normedAddCommGroup.toSeminormedAddCommGroup A.innerProductSpace u.val
  conj_inner_symm u v := @InnerProductSpace.conj_inner_symm ℂ H _
    A.normedAddCommGroup.toSeminormedAddCommGroup A.innerProductSpace u.val v.val
  add_left u v w := by
    let i := A.innerProductSpace
    change @inner ℂ H i.toInner (u.val + v.val) w.val =
      @inner ℂ H i.toInner u.val w.val + @inner ℂ H i.toInner v.val w.val
    rw [← A.assoc_add_eq]
    exact @InnerProductSpace.add_left ℂ H _ A.normedAddCommGroup.toSeminormedAddCommGroup
      i u.val v.val w.val
  smul_left u v c := by
    let i := A.innerProductSpace
    change @inner ℂ H i.toInner (c • u.val) v.val =
      starRingEnd ℂ c * @inner ℂ H i.toInner u.val v.val
    rw [← A.assoc_smul_eq]
    exact @InnerProductSpace.smul_left ℂ H _ A.normedAddCommGroup.toSeminormedAddCommGroup
      i u.val v.val c

/-- Completeness of `A.Carrier`. -/
instance instCompleteSpace : CompleteSpace A.Carrier := by
  let n := A.normedAddCommGroup
  let ue : @UniformEquiv A.Carrier H _ n.toUniformSpace :=
    { toFun := Carrier.val, invFun := Carrier.mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      uniformContinuous_toFun := (@Metric.uniformContinuous_iff A.Carrier H _
        n.toPseudoMetricSpace _).mpr fun ε hε ↦ ⟨ε, hε, fun _ _ h ↦ h⟩
      uniformContinuous_invFun := (@Metric.uniformContinuous_iff H A.Carrier
        n.toPseudoMetricSpace _ _).mpr fun ε hε ↦ ⟨ε, hε, fun _ _ h ↦ h⟩ }
  exact (@UniformEquiv.completeSpace_iff A.Carrier H _ n.toUniformSpace ue).mpr A.completeSpace

@[simp, grind =] lemma val_zero : (0 : A.Carrier).val = 0 := rfl

@[simp, grind =] lemma val_add (u v : A.Carrier) : (u + v).val = u.val + v.val := rfl

@[simp, grind =] lemma val_neg (u : A.Carrier) : (-u).val = -u.val := rfl

@[simp, grind =] lemma val_sub (u v : A.Carrier) : (u - v).val = u.val - v.val := rfl

@[simp, grind =] lemma val_smul (c : ℂ) (u : A.Carrier) : (c • u).val = c • u.val := rfl

lemma norm_eq (u : A.Carrier) : ‖u‖ = @norm H A.normedAddCommGroup.toNorm u.val := rfl

lemma inner_eq (u v : A.Carrier) :
    ⟪u, v⟫_ℂ = @inner ℂ H A.innerProductSpace.toInner u.val v.val := rfl

lemma isOpen_iff {s : Set A.Carrier} : IsOpen s ↔ @IsOpen H t (Carrier.val '' s) := by
  let n := A.normedAddCommGroup
  have h1 : IsOpen s ↔ @IsOpen H n.toUniformSpace.toTopologicalSpace (Carrier.val '' s) := by
    refine ⟨fun hs ↦ (@Metric.isOpen_iff H n.toPseudoMetricSpace _).mpr fun x ⟨u, hu, hux⟩ ↦ ?_,
      fun hs ↦ Metric.isOpen_iff.mpr fun u hu ↦ ?_⟩
    · subst hux; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs u hu
      exact ⟨ε, hε, fun y hy ↦ ⟨⟨y⟩, hball hy, rfl⟩⟩
    · obtain ⟨ε, hε, hball⟩ := (@Metric.isOpen_iff H n.toPseudoMetricSpace _).mp hs
        u.val ⟨u, hu, rfl⟩
      refine ⟨ε, hε, fun v hv ↦ ?_⟩
      obtain ⟨w, hw, hwv⟩ := hball hv; rwa [Carrier.ext hwv] at hw
  rwa [A.topology_eq] at h1

end Carrier

/-- The canonical continuous `ℂ`-linear equivalence `H ≃L[ℂ] A.Carrier` between the Kreĭn space
`H` (with its strong topology) and the associated Hilbert carrier `A.Carrier`. -/
noncomputable def toCarrier (A : AssocHilbert H) : H ≃L[ℂ] A.Carrier where
  toFun x := ⟨x⟩
  invFun u := u.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_def.mpr fun s hs ↦ by
    have himg : Carrier.val '' s = Carrier.mk ⁻¹' s :=
      Set.ext fun x ↦ ⟨fun ⟨_, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨⟨x⟩, hx, rfl⟩⟩
    rw [← himg]; exact (Carrier.isOpen_iff (A := A)).mp hs
  continuous_invFun := continuous_def.mpr fun s hs ↦ by
    refine (Carrier.isOpen_iff (A := A)).mpr ?_
    have himg : (Carrier.val : A.Carrier → H) '' ((Carrier.val : A.Carrier → H) ⁻¹' s) = s :=
      Set.image_preimage_eq s fun x ↦ ⟨⟨x⟩, rfl⟩
    rwa [himg]

theorem toCarrier_def (A : AssocHilbert H) : (A.toCarrier : H → A.Carrier) = Carrier.mk := by rfl

@[simp, grind =] theorem val_toCarrier (A : AssocHilbert H) (x : H) :
    (A.toCarrier x).val = x := by rfl

@[simp, grind =] theorem toCarrier_symm_apply (A : AssocHilbert H) (u : A.Carrier) :
    A.toCarrier.symm u = u.val := by rfl

/-- The Hilbert norm on `H` induced by an associated Hilbert structure `A : AssocHilbert H`. -/
noncomputable def norm (A : AssocHilbert H) (x : H) : ℝ := ‖A.toCarrier x‖

theorem norm_def (A : AssocHilbert H) (x : H) : A.norm x = ‖A.toCarrier x‖ := by rfl

/-- The Hilbert inner product on `H` induced by an associated Hilbert structure `A`. -/
noncomputable def inner (A : AssocHilbert H) (x y : H) : ℂ := ⟪A.toCarrier x, A.toCarrier y⟫_ℂ

theorem inner_def (A : AssocHilbert H) (x y : H) :
    A.inner x y = ⟪A.toCarrier x, A.toCarrier y⟫_ℂ := by rfl

lemma norm_nonneg (A : AssocHilbert H) (x : H) : 0 ≤ A.norm x := _root_.norm_nonneg _

@[simp, grind =] lemma norm_zero (A : AssocHilbert H) : A.norm 0 = 0 := by simp [norm_def]

@[simp, grind =] lemma norm_eq_zero (A : AssocHilbert H) {x : H} : A.norm x = 0 ↔ x = 0 := by
  simp [norm_def]

lemma norm_add_le (A : AssocHilbert H) (x y : H) : A.norm (x + y) ≤ A.norm x + A.norm y := by
  simpa [norm_def] using _root_.norm_add_le (A.toCarrier x) (A.toCarrier y)

@[simp, grind =] lemma norm_smul (A : AssocHilbert H) (c : ℂ) (x : H) :
    A.norm (c • x) = ‖c‖ * A.norm x := by rw [norm_def, norm_def, map_smul, _root_.norm_smul]

@[simp, grind =] lemma norm_neg (A : AssocHilbert H) (x : H) : A.norm (-x) = A.norm x := by
  simp [norm_def]

lemma norm_sub_rev (A : AssocHilbert H) (x y : H) : A.norm (x - y) = A.norm (y - x) := by
  simpa [norm_def] using _root_.norm_sub_rev (A.toCarrier x) (A.toCarrier y)

@[simp, grind =] lemma inner_conj_symm (A : AssocHilbert H) (x y : H) :
    starRingEnd ℂ (A.inner y x) = A.inner x y := by simp [inner_def]

lemma inner_add_left (A : AssocHilbert H) (x y z : H) :
    A.inner (x + y) z = A.inner x z + A.inner y z := by
  rw [inner_def, map_add, _root_.inner_add_left]; rfl

lemma inner_add_right (A : AssocHilbert H) (x y z : H) :
    A.inner x (y + z) = A.inner x y + A.inner x z := by
  rw [inner_def, map_add, _root_.inner_add_right]; rfl

lemma inner_smul_left (A : AssocHilbert H) (x y : H) (c : ℂ) :
    A.inner (c • x) y = starRingEnd ℂ c * A.inner x y := by
  rw [inner_def, map_smul, _root_.inner_smul_left]; rfl

lemma inner_smul_right (A : AssocHilbert H) (x y : H) (c : ℂ) :
    A.inner x (c • y) = c * A.inner x y := by
  rw [inner_def, map_smul, _root_.inner_smul_right]; rfl

@[simp, grind =] lemma inner_zero_left (A : AssocHilbert H) (x : H) : A.inner 0 x = 0 := by
  simp [inner_def]

@[simp, grind =] lemma inner_zero_right (A : AssocHilbert H) (x : H) : A.inner x 0 = 0 := by
  simp [inner_def]

lemma norm_sq_eq_re_inner (A : AssocHilbert H) (x : H) : A.norm x ^ 2 = (A.inner x x).re :=
  InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (A.toCarrier x)

lemma norm_inner_le (A : AssocHilbert H) (x y : H) : ‖A.inner x y‖ ≤ A.norm x * A.norm y :=
  norm_inner_le_norm (𝕜 := ℂ) (A.toCarrier x) (A.toCarrier y)

lemma continuous_norm (A : AssocHilbert H) : Continuous A.norm :=
  _root_.continuous_norm.comp A.toCarrier.continuous

end Core

end AssocHilbert

/-! ### Topological vector space properties -/

section TopologicalProps

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- Every complex Kreĭn space is a topological additive group. -/
scoped instance (priority := 100) isTopologicalAddGroup : IsTopologicalAddGroup H := by
  obtain ⟨A⟩ := nonempty_assocHilbert H
  have hadd : Continuous (fun p : H × H ↦ p.1 + p.2) := by
    change Continuous (fun p : H × H ↦ A.toCarrier.symm (A.toCarrier p.1 + A.toCarrier p.2))
    fun_prop
  have hneg : Continuous (fun x : H ↦ -x) := by
    change Continuous (fun x : H ↦ A.toCarrier.symm (-A.toCarrier x)); fun_prop
  exact { continuous_add := hadd, continuous_neg := hneg }

/-- Scalar multiplication by `ℂ` is jointly continuous on every complex Kreĭn space. -/
scoped instance (priority := 100) continuousSMul : ContinuousSMul ℂ H := by
  obtain ⟨A⟩ := nonempty_assocHilbert H; refine ⟨?_⟩
  change Continuous (fun p : ℂ × H ↦ A.toCarrier.symm (p.1 • A.toCarrier p.2)); fun_prop

/-- Every complex Kreĭn space is Hausdorff (`T2Space`). -/
scoped instance (priority := 100) t2Space : T2Space H :=
  let ⟨A⟩ := nonempty_assocHilbert H; A.toCarrier.symm.toHomeomorph.t2Space

end TopologicalProps

/-! ### Operator transport, fundamental symmetries, and Hilbert operator norms -/

namespace AssocHilbert

section Transport

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]
variable {H₁ : Type u} [AddCommGroup H₁] [Module ℂ H₁] [TopologicalSpace H₁] [KreinSpace H₁]
variable {H₂ : Type v} [AddCommGroup H₂] [Module ℂ H₂] [TopologicalSpace H₂] [KreinSpace H₂]

/-- Transport of `T : H₁ →L[ℂ] H₂` to `A₁.Carrier →L[ℂ] A₂.Carrier`. -/
noncomputable def mapCLM (A₁ : AssocHilbert H₁) (A₂ : AssocHilbert H₂) (T : H₁ →L[ℂ] H₂) :
    A₁.Carrier →L[ℂ] A₂.Carrier :=
  A₂.toCarrier.toContinuousLinearMap.comp (T.comp A₁.toCarrier.symm.toContinuousLinearMap)

theorem mapCLM_def (A₁ : AssocHilbert H₁) (A₂ : AssocHilbert H₂) (T : H₁ →L[ℂ] H₂) :
    A₁.mapCLM A₂ T = A₂.toCarrier.toContinuousLinearMap.comp
      (T.comp A₁.toCarrier.symm.toContinuousLinearMap) := by rfl

@[simp, grind =] theorem mapCLM_apply (A₁ : AssocHilbert H₁) (A₂ : AssocHilbert H₂)
    (T : H₁ →L[ℂ] H₂) (u : A₁.Carrier) : A₁.mapCLM A₂ T u = A₂.toCarrier (T u.val) := by rfl

/-- Conjugation of `T : H →L[ℂ] H` onto `A.Carrier →L[ℂ] A.Carrier`. -/
noncomputable def conjCLM (A : AssocHilbert H) (T : H →L[ℂ] H) : A.Carrier →L[ℂ] A.Carrier :=
  A.mapCLM A T

theorem conjCLM_def (A : AssocHilbert H) (T : H →L[ℂ] H) : A.conjCLM T = A.mapCLM A T := by rfl

@[simp, grind =] theorem conjCLM_apply (A : AssocHilbert H) (T : H →L[ℂ] H) (u : A.Carrier) :
    A.conjCLM T u = A.toCarrier (T u.val) := by rfl

@[simp, grind =] lemma conjCLM_id (A : AssocHilbert H) :
    A.conjCLM (ContinuousLinearMap.id ℂ H) = ContinuousLinearMap.id ℂ A.Carrier := by ext; rfl

@[simp, grind =] lemma conjCLM_zero (A : AssocHilbert H) : A.conjCLM 0 = 0 := by ext; simp

@[simp, grind =] lemma conjCLM_add (A : AssocHilbert H) (T S : H →L[ℂ] H) :
    A.conjCLM (T + S) = A.conjCLM T + A.conjCLM S := by ext; rfl

@[simp, grind =] lemma conjCLM_neg (A : AssocHilbert H) (T : H →L[ℂ] H) :
    A.conjCLM (-T) = -A.conjCLM T := by ext; rfl

@[simp, grind =] lemma conjCLM_sub (A : AssocHilbert H) (T S : H →L[ℂ] H) :
    A.conjCLM (T - S) = A.conjCLM T - A.conjCLM S := by ext; rfl

@[simp, grind =] lemma conjCLM_smul (A : AssocHilbert H) (c : ℂ) (T : H →L[ℂ] H) :
    A.conjCLM (c • T) = c • A.conjCLM T := by ext; rfl

@[simp, grind =] lemma conjCLM_comp (A : AssocHilbert H) (T S : H →L[ℂ] H) :
    A.conjCLM (T.comp S) = (A.conjCLM T).comp (A.conjCLM S) := by ext; rfl

lemma conjCLM_sum {ι : Type*} (A : AssocHilbert H) (s : Finset ι) (T : ι → H →L[ℂ] H) :
    A.conjCLM (∑ i ∈ s, T i) = ∑ i ∈ s, A.conjCLM (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The fundamental symmetry `A.symmetry` transported to `A.Carrier →L[ℂ] A.Carrier`. -/
noncomputable def symmetryCLM (A : AssocHilbert H) : A.Carrier →L[ℂ] A.Carrier :=
  A.conjCLM A.symmetry

theorem symmetryCLM_def (A : AssocHilbert H) : A.symmetryCLM = A.conjCLM A.symmetry := by rfl

@[simp, grind =] theorem symmetryCLM_apply (A : AssocHilbert H) (u : A.Carrier) :
    A.symmetryCLM u = A.toCarrier (A.symmetry u.val) := by rfl

/-- The transported fundamental symmetry `A.symmetryCLM` is self-adjoint on `A.Carrier`. -/
theorem isSelfAdjoint_symmetryCLM (A : AssocHilbert H) : IsSelfAdjoint A.symmetryCLM :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦ A.symmetry_selfAdjoint u.val v.val

/-- The transported fundamental symmetry satisfies `J² = id`. -/
@[simp, grind =] theorem symmetryCLM_comp_self (A : AssocHilbert H) :
    A.symmetryCLM.comp A.symmetryCLM = ContinuousLinearMap.id ℂ A.Carrier := by
  rw [symmetryCLM_def, ← conjCLM_comp, A.symmetry_sq, conjCLM_id]

/-- The transported fundamental symmetry is an isometry on `A.Carrier`. -/
@[grind =] theorem norm_symmetryCLM_apply (A : AssocHilbert H) (u : A.Carrier) :
    ‖A.symmetryCLM u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (_root_.norm_nonneg _) (_root_.norm_nonneg _)).mp ?_
  simp only [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  have h1 : ⟪A.symmetryCLM u, A.symmetryCLM u⟫_ℂ = ⟪u, u⟫_ℂ := by
    calc ⟪A.symmetryCLM u, A.symmetryCLM u⟫_ℂ
        = ⟪A.symmetryCLM (A.symmetryCLM u), u⟫_ℂ :=
          (A.isSelfAdjoint_symmetryCLM.isSymmetric (A.symmetryCLM u) u).symm
      _ = ⟪(A.symmetryCLM.comp A.symmetryCLM) u, u⟫_ℂ := rfl
      _ = ⟪u, u⟫_ℂ := by rw [A.symmetryCLM_comp_self]; rfl
  rw [h1]

/-- The fundamental symmetry `A.symmetry` preserves `A.norm`. -/
@[simp, grind =] theorem norm_symmetry (A : AssocHilbert H) (x : H) :
    A.norm (A.symmetry x) = A.norm x :=
  A.norm_symmetryCLM_apply (A.toCarrier x)

/-- Representation of `kreinInner` via `A.Carrier` and `A.symmetryCLM`. -/
theorem kreinInner_eq_inner_symmetryCLM (A : AssocHilbert H) (x y : H) :
    kreinInner x y = ⟪A.symmetryCLM (A.toCarrier x), A.toCarrier y⟫_ℂ := A.kreinInner_eq x y

/-- Representation of `kreinInner` via `A.inner` and `A.symmetry`. -/
theorem kreinInner_eq_assoc_inner (A : AssocHilbert H) (x y : H) :
    kreinInner x y = A.inner (A.symmetry x) y := A.kreinInner_eq x y

/-- Symmetry of `A.symmetry` with respect to `A.inner`. -/
theorem assoc_inner_symmetry_left (A : AssocHilbert H) (x y : H) :
    A.inner (A.symmetry x) y = A.inner x (A.symmetry y) := A.symmetry_selfAdjoint x y

/-- The operator norm of `T : H →L[ℂ] H` induced by an associated Hilbert structure `A`. -/
noncomputable def opNorm (A : AssocHilbert H) (T : H →L[ℂ] H) : ℝ := ‖A.conjCLM T‖

theorem opNorm_def (A : AssocHilbert H) (T : H →L[ℂ] H) : A.opNorm T = ‖A.conjCLM T‖ := by rfl

lemma opNorm_nonneg (A : AssocHilbert H) (T : H →L[ℂ] H) : 0 ≤ A.opNorm T := _root_.norm_nonneg _

lemma le_opNorm (A : AssocHilbert H) (T : H →L[ℂ] H) (x : H) :
    A.norm (T x) ≤ A.opNorm T * A.norm x := (A.conjCLM T).le_opNorm (A.toCarrier x)

lemma opNorm_le_bound (A : AssocHilbert H) (T : H →L[ℂ] H) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : H, A.norm (T x) ≤ M * A.norm x) : A.opNorm T ≤ M :=
  (A.conjCLM T).opNorm_le_bound hM fun u ↦ h u.val

lemma opNorm_comp_le (A : AssocHilbert H) (T S : H →L[ℂ] H) :
    A.opNorm (T.comp S) ≤ A.opNorm T * A.opNorm S := by
  rw [opNorm_def, conjCLM_comp]; exact ContinuousLinearMap.opNorm_comp_le _ _

lemma opNorm_add_le (A : AssocHilbert H) (T S : H →L[ℂ] H) :
    A.opNorm (T + S) ≤ A.opNorm T + A.opNorm S := by
  rw [opNorm_def, conjCLM_add]; exact ContinuousLinearMap.opNorm_add_le _ _

@[simp, grind =] lemma opNorm_smul (A : AssocHilbert H) (c : ℂ) (T : H →L[ℂ] H) :
    A.opNorm (c • T) = ‖c‖ * A.opNorm T := by
  rw [opNorm_def, opNorm_def, conjCLM_smul, _root_.norm_smul]

@[simp, grind =] lemma opNorm_zero (A : AssocHilbert H) : A.opNorm 0 = 0 := by simp [opNorm_def]

@[simp, grind =] lemma opNorm_neg (A : AssocHilbert H) (T : H →L[ℂ] H) :
    A.opNorm (-T) = A.opNorm T := by simp [opNorm_def]

lemma opNorm_sub_le (A : AssocHilbert H) (T S : H →L[ℂ] H) :
    A.opNorm (T - S) ≤ A.opNorm T + A.opNorm S := by
  simpa [opNorm_def, conjCLM_sub] using _root_.norm_sub_le (A.conjCLM T) (A.conjCLM S)

lemma opNorm_sub_rev (A : AssocHilbert H) (T S : H →L[ℂ] H) :
    A.opNorm (T - S) = A.opNorm (S - T) := by
  rw [opNorm_def, opNorm_def, conjCLM_sub, conjCLM_sub]
  exact _root_.norm_sub_rev (A.conjCLM T) (A.conjCLM S)

end Transport

end AssocHilbert

/-! ### Sesquilinearity, nondegeneracy, and continuity of `kreinInner` -/

section Sesquilinear

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- Additivity of `kreinInner` in the first argument. -/
lemma kreinInner_add_left (x y z : H) :
    kreinInner (x + y) z = kreinInner x z + kreinInner y z := by
  apply (starRingEnd ℂ).injective
  simp only [map_add, kreinInner_conj_symm]; exact kreinInner_add_right z x y

/-- Conjugate-linearity of `kreinInner` in the first argument. -/
lemma kreinInner_smul_left (x y : H) (c : ℂ) :
    kreinInner (c • x) y = starRingEnd ℂ c * kreinInner x y := by
  rw [← kreinInner_conj_symm, kreinInner_smul_right, map_mul, kreinInner_conj_symm]

@[simp, grind =] lemma kreinInner_zero_left (x : H) : kreinInner 0 x = 0 := by
  simpa using kreinInner_smul_left x x 0

@[simp, grind =] lemma kreinInner_zero_right (x : H) : kreinInner x 0 = 0 := by
  simpa using kreinInner_smul_right x x 0

@[simp, grind =] lemma kreinInner_neg_left (x y : H) : kreinInner (-x) y = -kreinInner x y := by
  simpa using kreinInner_smul_left x y (-1)

@[simp, grind =] lemma kreinInner_neg_right (x y : H) : kreinInner x (-y) = -kreinInner x y := by
  simpa using kreinInner_smul_right x y (-1)

lemma kreinInner_sub_left (x y z : H) :
    kreinInner (x - y) z = kreinInner x z - kreinInner y z := by
  rw [sub_eq_add_neg, kreinInner_add_left, kreinInner_neg_left, sub_eq_add_neg]

lemma kreinInner_sub_right (x y z : H) :
    kreinInner x (y - z) = kreinInner x y - kreinInner x z := by
  rw [sub_eq_add_neg, kreinInner_add_right, kreinInner_neg_right, sub_eq_add_neg]

lemma kreinInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → H) (y : H) :
    kreinInner (∑ i ∈ s, f i) y = ∑ i ∈ s, kreinInner (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, kreinInner_add_left, ih]

lemma kreinInner_sum_right {ι : Type*} (x : H) (s : Finset ι) (f : ι → H) :
    kreinInner x (∑ i ∈ s, f i) = ∑ i ∈ s, kreinInner x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, kreinInner_add_right, ih]

/-- The diagonal Kreĭn form `[x, x]` is real-valued. -/
lemma kreinInner_self_im (x : H) : (kreinInner x x).im = 0 :=
  Complex.conj_eq_iff_im.mp (kreinInner_conj_symm x x)

/-- Conjugation symmetry of the diagonal Kreĭn form `[x, x]`. -/
lemma kreinInner_self_conj (x : H) : starRingEnd ℂ (kreinInner x x) = kreinInner x x :=
  kreinInner_conj_symm x x

/-- Real symmetry of the Kreĭn inner product. -/
lemma kreinInner_re_symm (x y : H) : (kreinInner x y).re = (kreinInner y x).re := by
  rw [← kreinInner_conj_symm x y, Complex.conj_re]

/-- Complex polarization identity for the Kreĭn inner product. -/
theorem kreinInner_polarization (x y : H) :
    4 * kreinInner x y =
      kreinInner (x + y) (x + y) - kreinInner (x - y) (x - y) -
        Complex.I * kreinInner (x + Complex.I • y) (x + Complex.I • y) +
        Complex.I * kreinInner (x - Complex.I • y) (x - Complex.I • y) := by
  simp only [kreinInner_add_left, kreinInner_add_right, kreinInner_sub_left, kreinInner_sub_right,
    kreinInner_smul_left, kreinInner_smul_right, Complex.conj_I]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination 2 * (kreinInner x y - kreinInner y x) * hI

/-- Cauchy–Schwarz bound for `kreinInner` in terms of any associated Hilbert norm. -/
theorem norm_kreinInner_le (A : AssocHilbert H) (x y : H) :
    ‖kreinInner x y‖ ≤ A.norm x * A.norm y := by
  rw [A.kreinInner_eq_inner_symmetryCLM]
  calc ‖⟪A.symmetryCLM (A.toCarrier x), A.toCarrier y⟫_ℂ‖
      ≤ ‖A.symmetryCLM (A.toCarrier x)‖ * ‖A.toCarrier y‖ := norm_inner_le_norm _ _
    _ = A.norm x * A.norm y := by rw [A.norm_symmetryCLM_apply]; rfl

/-- Left nondegeneracy of the Kreĭn inner product. -/
theorem kreinInner_nondegenerate_left {x : H} (h : ∀ y, kreinInner x y = 0) : x = 0 := by
  obtain ⟨A⟩ := nonempty_assocHilbert H
  have h0 : ‖A.symmetryCLM (A.toCarrier x)‖ ^ 2 = 0 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hEq := A.kreinInner_eq_inner_symmetryCLM x (A.symmetry x)
    rw [h (A.symmetry x)] at hEq
    simpa [AssocHilbert.symmetryCLM_apply] using congrArg Complex.re hEq.symm
  have hs0 : A.symmetryCLM (A.toCarrier x) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hx0 : A.toCarrier x = 0 := by
    have hcomp := congrArg A.symmetryCLM hs0; rw [map_zero] at hcomp
    have hid := DFunLike.congr_fun A.symmetryCLM_comp_self (A.toCarrier x)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hcomp] at hid; exact hid.symm
  exact A.toCarrier.map_eq_zero_iff.mp hx0

/-- Right nondegeneracy of the Kreĭn inner product. -/
theorem kreinInner_nondegenerate_right {y : H} (h : ∀ x, kreinInner x y = 0) : y = 0 :=
  kreinInner_nondegenerate_left fun x ↦ by rw [← kreinInner_conj_symm, h x, map_zero]

/-- Extensionality of vectors via left pairing against `kreinInner`. -/
theorem kreinInner_eq_of_forall_eq {x₁ x₂ : H} (h : ∀ y, kreinInner x₁ y = kreinInner x₂ y) :
    x₁ = x₂ :=
  sub_eq_zero.mp (kreinInner_nondegenerate_left fun y ↦ by rw [kreinInner_sub_left, h y, sub_self])

/-- Joint continuity of `kreinInner : H × H → ℂ` in the strong Kreĭn space topology. -/
theorem continuous_kreinInner : Continuous (fun p : H × H ↦ kreinInner p.1 p.2) := by
  obtain ⟨A⟩ := nonempty_assocHilbert H
  have hfn : (fun p : H × H ↦ kreinInner p.1 p.2) =
      fun p : H × H ↦ ⟪A.symmetryCLM (A.toCarrier p.1), A.toCarrier p.2⟫_ℂ :=
    funext fun p ↦ A.kreinInner_eq_inner_symmetryCLM p.1 p.2
  rw [hfn]; fun_prop

end Sesquilinear

/-! ### Equivalence of associated Hilbert norms and uniqueness of strong topology -/

section EquivalenceAndUniqueness

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- Any two associated Hilbert norms on a Kreĭn space `H` are Lipschitz equivalent. -/
theorem exists_norm_equiv (A B : AssocHilbert H) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : H, c₁ * A.norm x ≤ B.norm x ∧ B.norm x ≤ c₂ * A.norm x := by
  let e : A.Carrier ≃L[ℂ] B.Carrier := A.toCarrier.symm.trans B.toCarrier
  let M₁ : ℝ := ‖(e : A.Carrier →L[ℂ] B.Carrier)‖ + 1
  let M₂ : ℝ := ‖(e.symm : B.Carrier →L[ℂ] A.Carrier)‖ + 1
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  refine ⟨M₂⁻¹, inv_pos.mpr hM₂, M₁, hM₁, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ hM₂]
    have hle := (e.symm : B.Carrier →L[ℂ] A.Carrier).le_opNorm (B.toCarrier x)
    have hesymm : e.symm (B.toCarrier x) = A.toCarrier x := by simp [e]
    rw [ContinuousLinearEquiv.coe_coe, hesymm] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (B.norm_nonneg x))
  · have hle := (e : A.Carrier →L[ℂ] B.Carrier).le_opNorm (A.toCarrier x)
    have he : e (A.toCarrier x) = B.toCarrier x := by simp [e]
    rw [ContinuousLinearEquiv.coe_coe, he] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (A.norm_nonneg x))

/-- Any two associated Hilbert operator norms on `H →L[ℂ] H` are Lipschitz equivalent. -/
theorem exists_opNorm_equiv (A B : AssocHilbert H) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ T : H →L[ℂ] H,
      c₁ * A.opNorm T ≤ B.opNorm T ∧ B.opNorm T ≤ c₂ * A.opNorm T := by
  obtain ⟨a₁, ha₁, a₂, ha₂, hnorm⟩ := exists_norm_equiv A B
  have hbound (P Q : AssocHilbert H) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
      (hPQ : ∀ x, P.norm x ≤ c * Q.norm x) (hQP : ∀ x, Q.norm x ≤ d * P.norm x)
      (T : H →L[ℂ] H) : P.opNorm T ≤ (c * d) * Q.opNorm T := by
    refine P.opNorm_le_bound T (mul_nonneg (mul_nonneg hc hd) (Q.opNorm_nonneg T)) fun x ↦ ?_
    calc P.norm (T x) ≤ c * Q.norm (T x) := hPQ (T x)
      _ ≤ c * (Q.opNorm T * Q.norm x) := mul_le_mul_of_nonneg_left (Q.le_opNorm T x) hc
      _ ≤ c * (Q.opNorm T * (d * P.norm x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQP x) (Q.opNorm_nonneg T)) hc
      _ = (c * d * Q.opNorm T) * P.norm x := by ring
  refine ⟨a₁ * a₂⁻¹, mul_pos ha₁ (inv_pos.mpr ha₂), a₂ * a₁⁻¹, mul_pos ha₂ (inv_pos.mpr ha₁),
    fun T ↦ ⟨?_, ?_⟩⟩
  · have hA := hbound A B (inv_nonneg.mpr ha₁.le) ha₂.le
      (fun x ↦ (le_inv_mul_iff₀ ha₁).mpr (hnorm x).1) (fun x ↦ (hnorm x).2) T
    have hcoef : (a₁ * a₂⁻¹) * (a₁⁻¹ * a₂) = 1 := by field_simp
    calc (a₁ * a₂⁻¹) * A.opNorm T
        ≤ (a₁ * a₂⁻¹) * ((a₁⁻¹ * a₂) * B.opNorm T) :=
          mul_le_mul_of_nonneg_left hA (mul_nonneg ha₁.le (inv_nonneg.mpr ha₂.le))
      _ = ((a₁ * a₂⁻¹) * (a₁⁻¹ * a₂)) * B.opNorm T := by ring
      _ = B.opNorm T := by rw [hcoef, one_mul]
  · exact hbound B A ha₂.le (inv_nonneg.mpr ha₁.le) (fun x ↦ (hnorm x).2)
      (fun x ↦ (le_inv_mul_iff₀ ha₁).mpr (hnorm x).1) T

/-- Uniform boundedness of an operator family holds in one associated Hilbert operator norm if
and only if it holds in any other. -/
theorem bddAbove_opNorm_iff {ι : Type*} (A B : AssocHilbert H) (T : ι → H →L[ℂ] H) :
    BddAbove (Set.range fun i ↦ A.opNorm (T i)) ↔
      BddAbove (Set.range fun i ↦ B.opNorm (T i)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hop⟩ := exists_opNorm_equiv A B
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨c₂ * M, ?_⟩, fun ⟨M, hM⟩ ↦ ⟨c₁⁻¹ * M, ?_⟩⟩
  · rintro _ ⟨i, rfl⟩; exact (hop (T i)).2.trans (mul_le_mul_of_nonneg_left (hM ⟨i, rfl⟩) hc₂.le)
  · rintro _ ⟨i, rfl⟩; exact (le_inv_mul_iff₀ hc₁).mpr ((hop (T i)).1.trans (hM ⟨i, rfl⟩))

/-- Square-norm summability of a family in `H` is independent of the choice of associated
Hilbert structure. -/
theorem summable_norm_sq_iff {ι : Type*} (A B : AssocHilbert H) (x : ι → H) :
    Summable (fun i ↦ A.norm (x i) ^ 2) ↔ Summable (fun i ↦ B.norm (x i) ^ 2) := by
  obtain ⟨c₁, hc₁, c₂, _, hnorm⟩ := exists_norm_equiv A B
  refine ⟨fun hA ↦ Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
    (hA.mul_left (c₂ ^ 2)),
    fun hB ↦ Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
    (hB.mul_left (c₁⁻¹ ^ 2))⟩
  · rw [← mul_pow]; exact pow_le_pow_left₀ (B.norm_nonneg _) (hnorm (x i)).2 2
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (A.norm_nonneg _) ((le_inv_mul_iff₀ hc₁).mpr (hnorm (x i)).1) 2

/-- Operator-norm summability of a family in `H →L[ℂ] H` is independent of the choice of
associated Hilbert structure. -/
theorem summable_opNorm_iff {ι : Type*} (A B : AssocHilbert H) (T : ι → H →L[ℂ] H) :
    Summable (fun i ↦ A.opNorm (T i)) ↔ Summable (fun i ↦ B.opNorm (T i)) := by
  obtain ⟨c₁, hc₁, c₂, _, hop⟩ := exists_opNorm_equiv A B
  exact ⟨fun hA ↦ Summable.of_nonneg_of_le (fun _ ↦ B.opNorm_nonneg _) (fun i ↦ (hop (T i)).2)
      (hA.mul_left c₂),
    fun hB ↦ Summable.of_nonneg_of_le (fun _ ↦ A.opNorm_nonneg _)
      (fun i ↦ (le_inv_mul_iff₀ hc₁).mpr (hop (T i)).1) (hB.mul_left c₁⁻¹)⟩

end EquivalenceAndUniqueness

private lemma topology_le_of_kreinSpace_eq {H : Type u} [AddCommGroup H] [Module ℂ H]
    {t₁ t₂ : TopologicalSpace H} (k₁ : @KreinSpace H _ _ t₁) (k₂ : @KreinSpace H _ _ t₂)
    (hk : ∀ x y, @kreinInner H _ _ t₁ k₁ x y = @kreinInner H _ _ t₂ k₂ x y) : t₁ ≤ t₂ := by
  obtain ⟨A₁⟩ := @nonempty_assocHilbert H _ _ t₁ k₁
  obtain ⟨A₂⟩ := @nonempty_assocHilbert H _ _ t₂ k₂
  let val₁ : @AssocHilbert.Carrier H _ _ t₁ k₁ A₁ → H := @AssocHilbert.Carrier.val H _ _ t₁ k₁ A₁
  let val₂ : @AssocHilbert.Carrier H _ _ t₂ k₂ A₂ → H := @AssocHilbert.Carrier.val H _ _ t₂ k₂ A₂
  let mk₁ : H → @AssocHilbert.Carrier H _ _ t₁ k₁ A₁ := @AssocHilbert.Carrier.mk H _ _ t₁ k₁ A₁
  let mk₂ : H → @AssocHilbert.Carrier H _ _ t₂ k₂ A₂ := @AssocHilbert.Carrier.mk H _ _ t₂ k₂ A₂
  let f : @AssocHilbert.Carrier H _ _ t₁ k₁ A₁ →ₗ[ℂ] @AssocHilbert.Carrier H _ _ t₂ k₂ A₂ :=
    { toFun := fun u ↦ mk₂ (val₁ u), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let S₁ := @AssocHilbert.symmetryCLM H _ _ t₁ k₁ A₁
  let S₂ := @AssocHilbert.symmetryCLM H _ _ t₂ k₂ A₂
  have hfcont : Continuous f := by
    refine LinearMap.continuous_of_seq_closed_graph f fun u x y hx hy ↦ ?_
    refine @AssocHilbert.Carrier.ext H _ _ t₂ k₂ A₂ y (f x) ?_
    change val₂ y = val₁ x
    refine @kreinInner_eq_of_forall_eq H _ _ t₁ k₁ (val₂ y) (val₁ x) fun z ↦ ?_
    have hL₁ : Tendsto (fun n ↦ @kreinInner H _ _ t₁ k₁ (val₁ (u n)) z) atTop
        (𝓝 (@kreinInner H _ _ t₁ k₁ (val₁ x) z)) := by
      have hrew : (fun n ↦ @kreinInner H _ _ t₁ k₁ (val₁ (u n)) z) =
          fun n ↦ ⟪S₁ (u n), mk₁ z⟫_ℂ := funext fun n ↦
        @AssocHilbert.kreinInner_eq_inner_symmetryCLM H _ _ t₁ k₁ A₁ (val₁ (u n)) z
      rw [hrew, @AssocHilbert.kreinInner_eq_inner_symmetryCLM H _ _ t₁ k₁ A₁ _ z]
      exact ((S₁.continuous.tendsto _).comp hx).inner tendsto_const_nhds
    have hL₂ : Tendsto (fun n ↦ @kreinInner H _ _ t₂ k₂ (val₁ (u n)) z) atTop
        (𝓝 (@kreinInner H _ _ t₂ k₂ (val₂ y) z)) := by
      have hrew : (fun n ↦ @kreinInner H _ _ t₂ k₂ (val₁ (u n)) z) =
          fun n ↦ ⟪S₂ ((f ∘ u) n), mk₂ z⟫_ℂ := funext fun n ↦
        @AssocHilbert.kreinInner_eq_inner_symmetryCLM H _ _ t₂ k₂ A₂ (val₁ (u n)) z
      rw [hrew, @AssocHilbert.kreinInner_eq_inner_symmetryCLM H _ _ t₂ k₂ A₂ _ z]
      exact ((S₂.continuous.tendsto _).comp hy).inner tendsto_const_nhds
    rw [hk _ z]; exact tendsto_nhds_unique (by simpa only [hk] using hL₂) hL₁
  intro s hs
  have hs₂ : IsOpen (val₂ ⁻¹' s) := by
    have himg : val₂ '' (val₂ ⁻¹' s) = s := Set.image_preimage_eq s fun x ↦ ⟨mk₂ x, rfl⟩
    exact (@AssocHilbert.Carrier.isOpen_iff H _ _ t₂ k₂ A₂ _).mpr (himg.symm ▸ hs)
  have himg₁ : val₁ '' (f ⁻¹' (val₂ ⁻¹' s)) = s :=
    Set.ext fun x ↦ ⟨fun ⟨_, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨mk₁ x, hx, rfl⟩⟩
  rw [← himg₁]; exact (@AssocHilbert.Carrier.isOpen_iff H _ _ t₁ k₁ A₁ _).mp (hs₂.preimage hfcont)

/-- **Uniqueness of the strong Kreĭn space topology.** Any two topologies `t₁, t₂` on `(H, +, •)`
making `(H, kreinInner)` a complex Kreĭn space with the same indefinite inner product coincide. -/
theorem topology_unique {H : Type u} [AddCommGroup H] [Module ℂ H] {t₁ t₂ : TopologicalSpace H}
    (k₁ : @KreinSpace H _ _ t₁) (k₂ : @KreinSpace H _ _ t₂)
    (hk : ∀ x y, @kreinInner H _ _ t₁ k₁ x y = @kreinInner H _ _ t₂ k₂ x y) : t₁ = t₂ :=
  le_antisymm (topology_le_of_kreinSpace_eq k₁ k₂ hk)
    (topology_le_of_kreinSpace_eq k₂ k₁ fun x y ↦ (hk x y).symm)

/-! ### Fundamental decomposition and invariant subspace predicates -/

namespace AssocHilbert

section FundamentalDecomp

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- The fundamental positive projection `P₊ = (1 / 2) • (I + J)` associated to `A`. -/
noncomputable def posProj (A : AssocHilbert H) : H →L[ℂ] H :=
  ((1 / 2 : ℂ)) • (ContinuousLinearMap.id ℂ H + A.symmetry)

/-- The fundamental negative projection `P₋ = (1 / 2) • (I - J)` associated to `A`. -/
noncomputable def negProj (A : AssocHilbert H) : H →L[ℂ] H :=
  ((1 / 2 : ℂ)) • (ContinuousLinearMap.id ℂ H - A.symmetry)

theorem posProj_def (A : AssocHilbert H) :
    A.posProj = ((1 / 2 : ℂ)) • (ContinuousLinearMap.id ℂ H + A.symmetry) := by rfl

theorem negProj_def (A : AssocHilbert H) :
    A.negProj = ((1 / 2 : ℂ)) • (ContinuousLinearMap.id ℂ H - A.symmetry) := by rfl

@[simp, grind =] lemma posProj_apply (A : AssocHilbert H) (x : H) :
    A.posProj x = ((1 / 2 : ℂ)) • (x + A.symmetry x) := by rfl

@[simp, grind =] lemma negProj_apply (A : AssocHilbert H) (x : H) :
    A.negProj x = ((1 / 2 : ℂ)) • (x - A.symmetry x) := by rfl

@[simp, grind =] lemma posProj_add_negProj (A : AssocHilbert H) :
    A.posProj + A.negProj = ContinuousLinearMap.id ℂ H := by
  ext x; simp only [add_apply, posProj_apply, negProj_apply, ContinuousLinearMap.id_apply,
    ← smul_add]
  have h : x + A.symmetry x + (x - A.symmetry x) = (2 : ℂ) • x := by rw [two_smul]; abel
  rw [h, smul_smul]; norm_num

lemma posProj_sub_negProj (A : AssocHilbert H) : A.posProj - A.negProj = A.symmetry := by
  ext x; simp only [sub_apply, posProj_apply, negProj_apply, ← smul_sub]
  have h : x + A.symmetry x - (x - A.symmetry x) = (2 : ℂ) • A.symmetry x := by rw [two_smul]; abel
  rw [h, smul_smul]; norm_num

@[simp, grind =] lemma posProj_comp_self (A : AssocHilbert H) :
    A.posProj.comp A.posProj = A.posProj := by
  ext x; simp only [ContinuousLinearMap.comp_apply, posProj_apply, map_smul, map_add,
    A.symmetry_symmetry x]; module

@[simp, grind =] lemma negProj_comp_self (A : AssocHilbert H) :
    A.negProj.comp A.negProj = A.negProj := by
  ext x; simp only [ContinuousLinearMap.comp_apply, negProj_apply, map_smul, map_sub,
    A.symmetry_symmetry x]; module

@[simp, grind =] lemma posProj_comp_negProj (A : AssocHilbert H) :
    A.posProj.comp A.negProj = 0 := by
  ext x; simp only [ContinuousLinearMap.comp_apply, posProj_apply, negProj_apply, zero_apply,
    map_smul, map_sub, A.symmetry_symmetry x]; module

@[simp, grind =] lemma negProj_comp_posProj (A : AssocHilbert H) :
    A.negProj.comp A.posProj = 0 := by
  ext x; simp only [ContinuousLinearMap.comp_apply, posProj_apply, negProj_apply, zero_apply,
    map_smul, map_add, A.symmetry_symmetry x]; module

@[simp, grind =] lemma symmetry_comp_posProj (A : AssocHilbert H) :
    A.symmetry.comp A.posProj = A.posProj := by
  ext x; simp only [ContinuousLinearMap.comp_apply, posProj_apply, map_smul, map_add,
    A.symmetry_symmetry x, add_comm]

@[simp, grind =] lemma symmetry_comp_negProj (A : AssocHilbert H) :
    A.symmetry.comp A.negProj = -A.negProj := by
  ext x; simp only [ContinuousLinearMap.comp_apply, neg_apply, negProj_apply, map_smul, map_sub,
    A.symmetry_symmetry x]; module

/-- The positive fundamental subspace `H₊ = {x ∈ H | J x = x}` associated to `A`. -/
noncomputable def posSubspace (A : AssocHilbert H) : Submodule ℂ H :=
  LinearMap.ker ((ContinuousLinearMap.id ℂ H - A.symmetry) : H →ₗ[ℂ] H)

/-- The negative fundamental subspace `H₋ = {x ∈ H | J x = -x}` associated to `A`. -/
noncomputable def negSubspace (A : AssocHilbert H) : Submodule ℂ H :=
  LinearMap.ker ((ContinuousLinearMap.id ℂ H + A.symmetry) : H →ₗ[ℂ] H)

theorem posSubspace_def (A : AssocHilbert H) :
    A.posSubspace = LinearMap.ker ((ContinuousLinearMap.id ℂ H - A.symmetry) : H →ₗ[ℂ] H) := by rfl

theorem negSubspace_def (A : AssocHilbert H) :
    A.negSubspace = LinearMap.ker ((ContinuousLinearMap.id ℂ H + A.symmetry) : H →ₗ[ℂ] H) := by rfl

@[simp, grind =] lemma mem_posSubspace_iff (A : AssocHilbert H) {x : H} :
    x ∈ A.posSubspace ↔ A.symmetry x = x := by
  rw [posSubspace_def, LinearMap.mem_ker]
  change x - A.symmetry x = 0 ↔ A.symmetry x = x; rw [sub_eq_zero, eq_comm]

@[simp, grind =] lemma mem_negSubspace_iff (A : AssocHilbert H) {x : H} :
    x ∈ A.negSubspace ↔ A.symmetry x = -x := by
  rw [negSubspace_def, LinearMap.mem_ker]
  change x + A.symmetry x = 0 ↔ A.symmetry x = -x; rw [add_comm, add_eq_zero_iff_eq_neg]

lemma isClosed_posSubspace (A : AssocHilbert H) : IsClosed (A.posSubspace : Set H) :=
  ContinuousLinearMap.isClosed_ker (ContinuousLinearMap.id ℂ H - A.symmetry)

lemma isClosed_negSubspace (A : AssocHilbert H) : IsClosed (A.negSubspace : Set H) :=
  ContinuousLinearMap.isClosed_ker (ContinuousLinearMap.id ℂ H + A.symmetry)

lemma posProj_mem_posSubspace (A : AssocHilbert H) (x : H) : A.posProj x ∈ A.posSubspace :=
  A.mem_posSubspace_iff.mpr (DFunLike.congr_fun A.symmetry_comp_posProj x)

lemma negProj_mem_negSubspace (A : AssocHilbert H) (x : H) : A.negProj x ∈ A.negSubspace :=
  A.mem_negSubspace_iff.mpr (DFunLike.congr_fun A.symmetry_comp_negProj x)

/-- Fundamental decomposition `H₊ ⊔ H₋ = ⊤`. -/
theorem posSubspace_sup_negSubspace (A : AssocHilbert H) :
    A.posSubspace ⊔ A.negSubspace = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ Submodule.mem_sup.mpr
    ⟨A.posProj x, A.posProj_mem_posSubspace x, A.negProj x, A.negProj_mem_negSubspace x,
      DFunLike.congr_fun A.posProj_add_negProj x⟩

/-- Directness of the fundamental decomposition `Disjoint H₊ H₋`. -/
theorem disjoint_posSubspace_negSubspace (A : AssocHilbert H) :
    Disjoint A.posSubspace A.negSubspace := by
  rw [Submodule.disjoint_def]; intro x hxpos hxneg
  rw [mem_posSubspace_iff] at hxpos; rw [mem_negSubspace_iff] at hxneg
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]; calc x + x = A.symmetry x + x := by rw [hxpos]
      _ = -x + x := by rw [hxneg]
      _ = 0 := neg_add_cancel x
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- On `H₊`, `kreinInner` agrees with the associated Hilbert inner product. -/
theorem kreinInner_eq_inner_of_mem_posSubspace (A : AssocHilbert H) {x : H}
    (hx : x ∈ A.posSubspace) (y : H) : kreinInner x y = A.inner x y := by
  rw [A.kreinInner_eq_assoc_inner, A.mem_posSubspace_iff.mp hx]

/-- On `H₋`, `kreinInner` is the negative of the associated Hilbert inner product. -/
theorem kreinInner_eq_neg_inner_of_mem_negSubspace (A : AssocHilbert H) {x : H}
    (hx : x ∈ A.negSubspace) (y : H) : kreinInner x y = -A.inner x y := by
  rw [A.kreinInner_eq_assoc_inner, A.mem_negSubspace_iff.mp hx, ← neg_one_smul ℂ x,
    A.inner_smul_left]; simp

/-- Fundamental orthogonality `[x, y] = 0` between `H₊` and `H₋`. -/
theorem kreinInner_pos_neg (A : AssocHilbert H) {x y : H}
    (hx : x ∈ A.posSubspace) (hy : y ∈ A.negSubspace) : kreinInner x y = 0 := by
  have h1 : kreinInner x y = A.inner x y := A.kreinInner_eq_inner_of_mem_posSubspace hx y
  have h2 : kreinInner x y = -A.inner x y := by
    rw [A.kreinInner_eq_assoc_inner, A.assoc_inner_symmetry_left, A.mem_negSubspace_iff.mp hy,
      ← neg_one_smul ℂ y, A.inner_smul_right]; simp
  have h2k : (2 : ℂ) * kreinInner x y = 0 := by
    rw [two_mul]; exact (congrArg₂ (· + ·) h1 h2).trans (add_neg_cancel _)
  exact (mul_eq_zero.mp h2k).resolve_left (by norm_num)

end FundamentalDecomp

end AssocHilbert

section SubspacePredicates

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- A subspace `M : Submodule ℂ H` is uniformly positive if there exist `A : AssocHilbert H`
and `δ > 0` such that `δ * A.norm x ^ 2 ≤ (kreinInner x x).re` for all `x ∈ M`. -/
def IsUniformlyPositive (M : Submodule ℂ H) : Prop :=
  ∃ A : AssocHilbert H, ∃ δ > 0, ∀ x ∈ M, δ * A.norm x ^ 2 ≤ (kreinInner x x).re

theorem isUniformlyPositive_def (M : Submodule ℂ H) : IsUniformlyPositive M =
    (∃ A : AssocHilbert H, ∃ δ > 0, ∀ x ∈ M, δ * A.norm x ^ 2 ≤ (kreinInner x x).re) := by rfl

@[grind =] theorem isUniformlyPositive_iff {M : Submodule ℂ H} : IsUniformlyPositive M ↔
    ∃ A : AssocHilbert H, ∃ δ > 0, ∀ x ∈ M, δ * A.norm x ^ 2 ≤ (kreinInner x x).re := by rfl

/-- Uniform positivity holds for one associated Hilbert norm if and only if it holds for all. -/
theorem isUniformlyPositive_iff_forall {M : Submodule ℂ H} : IsUniformlyPositive M ↔
    ∀ A : AssocHilbert H, ∃ δ > 0, ∀ x ∈ M, δ * A.norm x ^ 2 ≤ (kreinInner x x).re := by
  refine ⟨fun ⟨B, δB, hδB, hbound⟩ A ↦ ?_, fun h ↦ let ⟨A⟩ := nonempty_assocHilbert H; ⟨A, h A⟩⟩
  obtain ⟨_, _, c₂, hc₂, hnorm⟩ := exists_norm_equiv B A
  refine ⟨δB * c₂⁻¹ ^ 2, mul_pos hδB (sq_pos_of_pos (inv_pos.mpr hc₂)), fun x hx ↦ ?_⟩
  have hsq : c₂⁻¹ ^ 2 * A.norm x ^ 2 ≤ B.norm x ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hc₂.le) (A.norm_nonneg x))
      ((inv_mul_le_iff₀ hc₂).mpr (hnorm x).2) 2
  exact (mul_assoc δB _ _).le.trans ((mul_le_mul_of_nonneg_left hsq hδB.le).trans (hbound x hx))

/-- A subspace `M : Submodule ℂ H` is uniformly negative if there exist `A : AssocHilbert H`
and `δ > 0` such that `δ * A.norm x ^ 2 ≤ -(kreinInner x x).re` for all `x ∈ M`. -/
def IsUniformlyNegative (M : Submodule ℂ H) : Prop :=
  ∃ A : AssocHilbert H, ∃ δ > 0, ∀ x ∈ M, δ * A.norm x ^ 2 ≤ -(kreinInner x x).re

theorem isUniformlyNegative_def (M : Submodule ℂ H) : IsUniformlyNegative M =
    (∃ A : AssocHilbert H, ∃ δ > 0, ∀ x ∈ M, δ * A.norm x ^ 2 ≤ -(kreinInner x x).re) := by rfl

@[grind =] theorem isUniformlyNegative_iff {M : Submodule ℂ H} : IsUniformlyNegative M ↔
    ∃ A : AssocHilbert H, ∃ δ > 0, ∀ x ∈ M, δ * A.norm x ^ 2 ≤ -(kreinInner x x).re := by rfl

/-- Uniform negativity holds for one associated Hilbert norm if and only if it holds for all. -/
theorem isUniformlyNegative_iff_forall {M : Submodule ℂ H} : IsUniformlyNegative M ↔
    ∀ A : AssocHilbert H, ∃ δ > 0, ∀ x ∈ M, δ * A.norm x ^ 2 ≤ -(kreinInner x x).re := by
  refine ⟨fun ⟨B, δB, hδB, hbound⟩ A ↦ ?_, fun h ↦ let ⟨A⟩ := nonempty_assocHilbert H; ⟨A, h A⟩⟩
  obtain ⟨_, _, c₂, hc₂, hnorm⟩ := exists_norm_equiv B A
  refine ⟨δB * c₂⁻¹ ^ 2, mul_pos hδB (sq_pos_of_pos (inv_pos.mpr hc₂)), fun x hx ↦ ?_⟩
  have hsq : c₂⁻¹ ^ 2 * A.norm x ^ 2 ≤ B.norm x ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hc₂.le) (A.norm_nonneg x))
      ((inv_mul_le_iff₀ hc₂).mpr (hnorm x).2) 2
  exact (mul_assoc δB _ _).le.trans ((mul_le_mul_of_nonneg_left hsq hδB.le).trans (hbound x hx))

/-- A subspace `M : Submodule ℂ H` is positive if `0 ≤ (kreinInner x x).re` for all `x ∈ M`. -/
def IsPositiveSubspace (M : Submodule ℂ H) : Prop := ∀ x ∈ M, 0 ≤ (kreinInner x x).re

theorem isPositiveSubspace_def (M : Submodule ℂ H) :
    IsPositiveSubspace M = (∀ x ∈ M, 0 ≤ (kreinInner x x).re) := by rfl

@[grind =] theorem isPositiveSubspace_iff {M : Submodule ℂ H} :
    IsPositiveSubspace M ↔ ∀ x ∈ M, 0 ≤ (kreinInner x x).re := by rfl

/-- A subspace `M : Submodule ℂ H` is strictly positive if `0 < (kreinInner x x).re` for all
nonzero `x ∈ M`. -/
def IsStrictlyPositiveSubspace (M : Submodule ℂ H) : Prop :=
  ∀ x ∈ M, x ≠ 0 → 0 < (kreinInner x x).re

theorem isStrictlyPositiveSubspace_def (M : Submodule ℂ H) :
    IsStrictlyPositiveSubspace M = (∀ x ∈ M, x ≠ 0 → 0 < (kreinInner x x).re) := by rfl

@[grind =] theorem isStrictlyPositiveSubspace_iff {M : Submodule ℂ H} :
    IsStrictlyPositiveSubspace M ↔ ∀ x ∈ M, x ≠ 0 → 0 < (kreinInner x x).re := by rfl

/-- A subspace `M : Submodule ℂ H` is negative if `(kreinInner x x).re ≤ 0` for all `x ∈ M`. -/
def IsNegativeSubspace (M : Submodule ℂ H) : Prop := ∀ x ∈ M, (kreinInner x x).re ≤ 0

theorem isNegativeSubspace_def (M : Submodule ℂ H) :
    IsNegativeSubspace M = (∀ x ∈ M, (kreinInner x x).re ≤ 0) := by rfl

@[grind =] theorem isNegativeSubspace_iff {M : Submodule ℂ H} :
    IsNegativeSubspace M ↔ ∀ x ∈ M, (kreinInner x x).re ≤ 0 := by rfl

/-- A subspace `M : Submodule ℂ H` is strictly negative if `(kreinInner x x).re < 0` for all
nonzero `x ∈ M`. -/
def IsStrictlyNegativeSubspace (M : Submodule ℂ H) : Prop :=
  ∀ x ∈ M, x ≠ 0 → (kreinInner x x).re < 0

theorem isStrictlyNegativeSubspace_def (M : Submodule ℂ H) :
    IsStrictlyNegativeSubspace M = (∀ x ∈ M, x ≠ 0 → (kreinInner x x).re < 0) := by rfl

@[grind =] theorem isStrictlyNegativeSubspace_iff {M : Submodule ℂ H} :
    IsStrictlyNegativeSubspace M ↔ ∀ x ∈ M, x ≠ 0 → (kreinInner x x).re < 0 := by rfl

/-- A subspace `M : Submodule ℂ H` is neutral (isotropic) if `kreinInner x y = 0` on `M`. -/
def IsNeutral (M : Submodule ℂ H) : Prop := ∀ x ∈ M, ∀ y ∈ M, kreinInner x y = 0

theorem isNeutral_def (M : Submodule ℂ H) :
    IsNeutral M = (∀ x ∈ M, ∀ y ∈ M, kreinInner x y = 0) := by rfl

@[grind =] theorem isNeutral_iff {M : Submodule ℂ H} :
    IsNeutral M ↔ ∀ x ∈ M, ∀ y ∈ M, kreinInner x y = 0 := by rfl

/-- Every uniformly positive subspace is strictly positive. -/
theorem IsUniformlyPositive.isStrictlyPositiveSubspace {M : Submodule ℂ H}
    (hM : IsUniformlyPositive M) : IsStrictlyPositiveSubspace M := by
  obtain ⟨A, δ, hδ, hbound⟩ := hM; intro x hx hx0
  have hnx : 0 < A.norm x := lt_of_le_of_ne (A.norm_nonneg x)
    (fun h ↦ hx0 (A.norm_eq_zero.mp h.symm))
  exact lt_of_lt_of_le (mul_pos hδ (sq_pos_of_pos hnx)) (hbound x hx)

/-- Every strictly positive subspace is positive. -/
theorem IsStrictlyPositiveSubspace.isPositiveSubspace {M : Submodule ℂ H}
    (hM : IsStrictlyPositiveSubspace M) : IsPositiveSubspace M := fun x hx ↦ by
  by_cases hx0 : x = 0; · subst hx0; simp
  · exact (hM x hx hx0).le

/-- Every uniformly negative subspace is strictly negative. -/
theorem IsUniformlyNegative.isStrictlyNegativeSubspace {M : Submodule ℂ H}
    (hM : IsUniformlyNegative M) : IsStrictlyNegativeSubspace M := by
  obtain ⟨A, δ, hδ, hbound⟩ := hM; intro x hx hx0
  have hnx : 0 < A.norm x := lt_of_le_of_ne (A.norm_nonneg x)
    (fun h ↦ hx0 (A.norm_eq_zero.mp h.symm))
  linarith [mul_pos hδ (sq_pos_of_pos hnx), hbound x hx]

/-- Every strictly negative subspace is negative. -/
theorem IsStrictlyNegativeSubspace.isNegativeSubspace {M : Submodule ℂ H}
    (hM : IsStrictlyNegativeSubspace M) : IsNegativeSubspace M := fun x hx ↦ by
  by_cases hx0 : x = 0; · subst hx0; simp
  · exact (hM x hx hx0).le

private lemma continuous_re_kreinInner_self : Continuous (fun y : H ↦ (kreinInner y y).re) :=
  Complex.continuous_re.comp (continuous_kreinInner.comp (continuous_id.prodMk continuous_id))

/-- The topological closure of a uniformly positive subspace is uniformly positive. -/
theorem IsUniformlyPositive.topologicalClosure {M : Submodule ℂ H}
    (hM : IsUniformlyPositive M) : IsUniformlyPositive M.topologicalClosure := by
  obtain ⟨A, δ, hδ, hbound⟩ := hM
  exact ⟨A, δ, hδ, fun _ hx ↦ closure_minimal (fun y hy ↦ hbound y hy)
    (isClosed_le (continuous_const.mul (A.continuous_norm.pow 2)) continuous_re_kreinInner_self) hx⟩

/-- The topological closure of a uniformly negative subspace is uniformly negative. -/
theorem IsUniformlyNegative.topologicalClosure {M : Submodule ℂ H}
    (hM : IsUniformlyNegative M) : IsUniformlyNegative M.topologicalClosure := by
  obtain ⟨A, δ, hδ, hbound⟩ := hM
  exact ⟨A, δ, hδ, fun _ hx ↦ closure_minimal (fun y hy ↦ hbound y hy)
    (isClosed_le (continuous_const.mul (A.continuous_norm.pow 2))
      continuous_re_kreinInner_self.neg) hx⟩

/-- The topological closure of a positive subspace is positive. -/
theorem IsPositiveSubspace.topologicalClosure {M : Submodule ℂ H}
    (hM : IsPositiveSubspace M) : IsPositiveSubspace M.topologicalClosure := fun _ hx ↦
  closure_minimal (fun y hy ↦ hM y hy)
    (isClosed_le continuous_const continuous_re_kreinInner_self) hx

/-- The topological closure of a negative subspace is negative. -/
theorem IsNegativeSubspace.topologicalClosure {M : Submodule ℂ H}
    (hM : IsNegativeSubspace M) : IsNegativeSubspace M.topologicalClosure := fun _ hx ↦
  closure_minimal (fun y hy ↦ hM y hy)
    (isClosed_le continuous_re_kreinInner_self continuous_const) hx

/-- A complex subspace is neutral if and only if its quadratic form vanishes identically. -/
theorem isNeutral_iff_self {M : Submodule ℂ H} : IsNeutral M ↔ ∀ x ∈ M, kreinInner x x = 0 := by
  refine ⟨fun hM x hx ↦ hM x hx x hx, fun hself x hx y hy ↦ ?_⟩
  have h4 : (4 : ℂ) * kreinInner x y = 0 := by
    rw [kreinInner_polarization, hself _ (M.add_mem hx hy), hself _ (M.sub_mem hx hy),
      hself _ (M.add_mem hx (M.smul_mem Complex.I hy)),
      hself _ (M.sub_mem hx (M.smul_mem Complex.I hy))]; ring
  exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

/-- The topological closure of a neutral subspace is neutral. -/
theorem IsNeutral.topologicalClosure {M : Submodule ℂ H} (hM : IsNeutral M) :
    IsNeutral M.topologicalClosure := by
  rw [isNeutral_iff_self] at hM ⊢
  exact fun _ hx ↦ closure_minimal (fun y hy ↦ hM y hy)
    (isClosed_eq (continuous_kreinInner.comp (continuous_id.prodMk continuous_id))
      continuous_const) hx

/-- A subspace is neutral if and only if it is both positive and negative. -/
theorem isNeutral_iff_isPositiveSubspace_and_isNegativeSubspace {M : Submodule ℂ H} :
    IsNeutral M ↔ IsPositiveSubspace M ∧ IsNegativeSubspace M := by
  rw [isNeutral_iff_self]
  exact ⟨fun h ↦ ⟨fun x hx ↦ by simp [h x hx], fun x hx ↦ by simp [h x hx]⟩,
    fun ⟨hp, hn⟩ x hx ↦ Complex.ext (le_antisymm (hn x hx) (hp x hx)) (kreinInner_self_im x)⟩

/-- The positive fundamental subspace `A.posSubspace` is uniformly positive. -/
theorem AssocHilbert.isUniformlyPositive_posSubspace (A : AssocHilbert H) :
    IsUniformlyPositive A.posSubspace :=
  ⟨A, 1, one_pos, fun x hx ↦ by
    rw [one_mul, A.norm_sq_eq_re_inner, A.kreinInner_eq_inner_of_mem_posSubspace hx x]⟩

/-- The negative fundamental subspace `A.negSubspace` is uniformly negative. -/
theorem AssocHilbert.isUniformlyNegative_negSubspace (A : AssocHilbert H) :
    IsUniformlyNegative A.negSubspace :=
  ⟨A, 1, one_pos, fun x hx ↦ by
    rw [one_mul, A.norm_sq_eq_re_inner, A.kreinInner_eq_neg_inner_of_mem_negSubspace hx x,
      Complex.neg_re, neg_neg]⟩

/-- A strictly positive subspace and a negative subspace have trivial intersection. -/
theorem disjoint_of_isStrictlyPositiveSubspace_of_isNegativeSubspace {M N : Submodule ℂ H}
    (hM : IsStrictlyPositiveSubspace M) (hN : IsNegativeSubspace N) : Disjoint M N :=
  Submodule.disjoint_def.mpr fun x hxM hxN ↦ by
    by_contra hx0; exact absurd (hM x hxM hx0) (not_lt.mpr (hN x hxN))

end SubspacePredicates

end KreinSpace

/-! ### Kreĭn space isomorphisms -/

namespace ContinuousLinearEquiv

section KreinIso

open KreinSpace

variable {H₁ : Type u} [AddCommGroup H₁] [Module ℂ H₁] [TopologicalSpace H₁] [KreinSpace H₁]
variable {H₂ : Type v} [AddCommGroup H₂] [Module ℂ H₂] [TopologicalSpace H₂] [KreinSpace H₂]
variable {H₃ : Type w} [AddCommGroup H₃] [Module ℂ H₃] [TopologicalSpace H₃] [KreinSpace H₃]

/-- A continuous linear equivalence between complex Kreĭn spaces is a Kreĭn isomorphism if it
preserves the indefinite inner product `kreinInner`. -/
def IsKreinIso (e : H₁ ≃L[ℂ] H₂) : Prop := ∀ x y : H₁, kreinInner (e x) (e y) = kreinInner x y

theorem isKreinIso_def (e : H₁ ≃L[ℂ] H₂) :
    IsKreinIso e = (∀ x y : H₁, kreinInner (e x) (e y) = kreinInner x y) := by rfl

@[grind =] theorem isKreinIso_iff {e : H₁ ≃L[ℂ] H₂} :
    IsKreinIso e ↔ ∀ x y : H₁, kreinInner (e x) (e y) = kreinInner x y := by rfl

namespace IsKreinIso

lemma map_kreinInner {e : H₁ ≃L[ℂ] H₂} (he : IsKreinIso e) (x y : H₁) :
    kreinInner (e x) (e y) = kreinInner x y := he x y

/-- The identity equivalence is a Kreĭn isomorphism. -/
theorem refl (H : Type u) [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H] :
    IsKreinIso (_root_.ContinuousLinearEquiv.refl ℂ H) := fun _ _ ↦ rfl

/-- The inverse of a Kreĭn isomorphism is a Kreĭn isomorphism. -/
theorem symm {e : H₁ ≃L[ℂ] H₂} (he : IsKreinIso e) : IsKreinIso e.symm := fun x y ↦ by
  simpa using (he (e.symm x) (e.symm y)).symm

/-- The composition of two Kreĭn isomorphisms is a Kreĭn isomorphism. -/
theorem trans {e₁ : H₁ ≃L[ℂ] H₂} {e₂ : H₂ ≃L[ℂ] H₃}
    (h₁ : IsKreinIso e₁) (h₂ : IsKreinIso e₂) : IsKreinIso (e₁.trans e₂) :=
  fun x y ↦ (h₂ (e₁ x) (e₁ y)).trans (h₁ x y)

end IsKreinIso

end KreinIso

end ContinuousLinearEquiv

/-! ### Constructors and concrete non-degenerate witnesses -/

namespace KreinSpace

section Constructors

/-- Construct a `KreinSpace` structure on a complex Hilbert space `H` from a bounded
self-adjoint involution `J : H →L[ℂ] H` (`J ∘ J = 1`), setting `[x, y] = ⟪J x, y⟫`. -/
@[expose, instance_reducible]
def ofSymmetry (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : H →L[ℂ] H) (hJsa : IsSelfAdjoint J) (hJsq : J.comp J = 1) : KreinSpace H where
  kreinInner x y := ⟪J x, y⟫_ℂ
  kreinInner_add_right _ _ _ := inner_add_right _ _ _
  kreinInner_smul_right _ _ _ := inner_smul_right _ _ _
  kreinInner_conj_symm x y := by
    have hsym : ⟪J y, x⟫_ℂ = ⟪y, J x⟫_ℂ := hJsa.isSymmetric y x
    rw [hsym, inner_conj_symm]
  exists_fundamentalSymmetry :=
    ⟨inferInstance, inferInstance, inferInstance, rfl, J, hJsq, hJsa.isSymmetric, fun _ _ ↦ rfl⟩

theorem ofSymmetry_kreinInner {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : H →L[ℂ] H) (hJsa : IsSelfAdjoint J) (hJsq : J.comp J = 1)
    (x y : H) : @kreinInner H _ _ _ (ofSymmetry H J hJsa hJsq) x y = ⟪J x, y⟫_ℂ := rfl

/-- The canonical associated Hilbert structure on `ofSymmetry H J hJsa hJsq`. -/
@[expose] def ofSymmetryAssocHilbert (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : H →L[ℂ] H) (hJsa : IsSelfAdjoint J) (hJsq : J.comp J = 1) :
    @AssocHilbert H _ _ _ (ofSymmetry H J hJsa hJsq) :=
  let _ := ofSymmetry H J hJsa hJsq
  { normedAddCommGroup := inferInstance, innerProductSpace := inferInstance
    completeSpace := inferInstance, topology_eq := rfl, symmetry := J, symmetry_sq := hJsq
    symmetry_selfAdjoint := hJsa.isSymmetric, kreinInner_eq := fun _ _ ↦ rfl }

/-- View any complex Hilbert space `H` as a Kreĭn space with `J = id` (`[x, y] = ⟪x, y⟫`). -/
@[expose, instance_reducible]
def ofHilbert (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    KreinSpace H :=
  ofSymmetry H (ContinuousLinearMap.id ℂ H)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl) rfl

theorem ofHilbert_kreinInner {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (x y : H) : @kreinInner H _ _ _ (ofHilbert H) x y = ⟪x, y⟫_ℂ := rfl

/-- View any complex Hilbert space `H` as an anti-space with `J = -id` (`[x, y] = -⟪x, y⟫`). -/
@[expose, instance_reducible]
def antiSpace (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    KreinSpace H :=
  ofSymmetry H (-ContinuousLinearMap.id ℂ H)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ by simp) (by ext; simp)

theorem antiSpace_kreinInner {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (x y : H) : @kreinInner H _ _ _ (antiSpace H) x y = -⟪x, y⟫_ℂ := by
  change ⟪(-ContinuousLinearMap.id ℂ H) x, y⟫_ℂ = -⟪x, y⟫_ℂ; simp

/-- The fundamental symmetry `(x₁, x₂) ↦ (x₁, -x₂)` on `WithLp 2 (H₁ × H₂)`. -/
noncomputable def prodSymmetry (H₁ : Type u) (H₂ : Type v)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] :
    WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℂ H₁ H₂).prod (-(WithLp.sndL 2 ℂ H₁ H₂)))

@[simp, grind =] theorem prodSymmetry_apply {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (x : WithLp 2 (H₁ × H₂)) :
    prodSymmetry H₁ H₂ x = WithLp.toLp 2 (x.fst, -x.snd) := by rfl

lemma isSelfAdjoint_prodSymmetry (H₁ : Type u) (H₂ : Type v)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] :
    IsSelfAdjoint (prodSymmetry H₁ H₂) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    simp only [ContinuousLinearMap.coe_coe, prodSymmetry_apply, WithLp.prod_inner_apply,
      inner_neg_left, inner_neg_right]; rfl

lemma prodSymmetry_comp_self (H₁ : Type u) (H₂ : Type v)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] :
    (prodSymmetry H₁ H₂).comp (prodSymmetry H₁ H₂) = 1 := by
  ext x; change WithLp.toLp 2 (x.fst, - -x.snd) = x; rw [neg_neg]; rfl

/-- The canonical indefinite Kreĭn space on `WithLp 2 (H₁ × H₂)` with fundamental symmetry
`(x₁, x₂) ↦ (x₁, -x₂)` and inner product `⟪x.fst, y.fst⟫_ℂ - ⟪x.snd, y.snd⟫_ℂ`. -/
@[expose, instance_reducible]
noncomputable def ofProd (H₁ : Type u) (H₂ : Type v)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] :
    KreinSpace (WithLp 2 (H₁ × H₂)) :=
  ofSymmetry (WithLp 2 (H₁ × H₂)) (prodSymmetry H₁ H₂)
    (isSelfAdjoint_prodSymmetry H₁ H₂) (prodSymmetry_comp_self H₁ H₂)

/-- The canonical associated Hilbert structure on `KreinSpace.ofProd H₁ H₂`. -/
@[expose] noncomputable def ofProdAssocHilbert (H₁ : Type u) (H₂ : Type v)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] :
    @AssocHilbert (WithLp 2 (H₁ × H₂)) _ _ _ (ofProd H₁ H₂) :=
  ofSymmetryAssocHilbert (WithLp 2 (H₁ × H₂)) (prodSymmetry H₁ H₂)
    (isSelfAdjoint_prodSymmetry H₁ H₂) (prodSymmetry_comp_self H₁ H₂)

theorem ofProd_kreinInner {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (x y : WithLp 2 (H₁ × H₂)) :
    @kreinInner (WithLp 2 (H₁ × H₂)) _ _ _ (ofProd H₁ H₂) x y =
      ⟪x.fst, y.fst⟫_ℂ - ⟪x.snd, y.snd⟫_ℂ := by
  change ⟪prodSymmetry H₁ H₂ x, y⟫_ℂ = ⟪x.fst, y.fst⟫_ℂ - ⟪x.snd, y.snd⟫_ℂ
  rw [prodSymmetry_apply, WithLp.prod_inner_apply]
  change ⟪x.fst, y.fst⟫_ℂ + ⟪-x.snd, y.snd⟫_ℂ = ⟪x.fst, y.fst⟫_ℂ - ⟪x.snd, y.snd⟫_ℂ
  rw [inner_neg_left, sub_eq_add_neg]

end Constructors

section Witnesses

private theorem witness_complex_prod_indefinite :
    let _ := ofProd ℂ ℂ
    let v : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 ((1 : ℂ), (1 : ℂ))
    IsNeutral (Submodule.span ℂ {v}) ∧ v ≠ 0 ∧
      (∃ x : WithLp 2 (ℂ × ℂ), 0 < (kreinInner x x).re) ∧
      (∃ y : WithLp 2 (ℂ × ℂ), (kreinInner y y).re < 0) := by
  let _ := ofProd ℂ ℂ
  refine ⟨isNeutral_iff_self.mpr fun x hx ↦ ?_, fun hv ↦ one_ne_zero (congrArg WithLp.fst hv),
    ⟨WithLp.toLp 2 ((1 : ℂ), (0 : ℂ)), ?_⟩, ⟨WithLp.toLp 2 ((0 : ℂ), (1 : ℂ)), ?_⟩⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [kreinInner_smul_left, kreinInner_smul_right, ofProd_kreinInner]
    change starRingEnd ℂ c * (c * (⟪(1 : ℂ), (1 : ℂ)⟫_ℂ - ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ)) = 0; ring
  · rw [ofProd_kreinInner]; change 0 < (⟪(1 : ℂ), (1 : ℂ)⟫_ℂ - ⟪(0 : ℂ), (0 : ℂ)⟫_ℂ).re; simp
  · rw [ofProd_kreinInner]; change (⟪(0 : ℂ), (0 : ℂ)⟫_ℂ - ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ).re < 0; simp

private lemma not_finiteDimensional_of_assoc_orthonormal
    {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]
    (A : AssocHilbert H) {M : Submodule ℂ H} (f : ℕ → M)
    (hf : ∀ m n, A.inner (f m : H) (f n : H) = if m = n then 1 else 0) :
    ¬ FiniteDimensional ℂ M := fun _ ↦ by
  have hli : LinearIndependent ℂ f := linearIndependent_iff'.mpr fun s g hg i hi ↦ by
    have h0 : A.inner (f i : H) (∑ j ∈ s, g j • (f j : H)) = 0 := by
      have hval : (∑ j ∈ s, g j • (f j : H)) = 0 := by
        simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hg
      rw [hval, A.inner_zero_right]
    have hsum (t : Finset ℕ) : A.inner (f i : H) (∑ j ∈ t, g j • (f j : H)) =
        ∑ j ∈ t, g j * A.inner (f i : H) (f j : H) := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, A.inner_add_right, A.inner_smul_right, ih]
    rw [hsum s] at h0; simpa [hf, hi] using h0
  have hlt := hli.lt_aleph0_of_finiteDimensional
  rw [Cardinal.mk_nat] at hlt; exact lt_irrefl _ hlt

private theorem witness_lp_prod_infinite_indefinite :
    let _ := ofProd (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)
    let A := ofProdAssocHilbert (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)
    ¬ FiniteDimensional ℂ A.posSubspace ∧ ¬ FiniteDimensional ℂ A.negSubspace ∧
    (∃ v : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2),
      v ≠ 0 ∧ kreinInner v v = 0) ∧
    (∃ x : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2), 0 < (kreinInner x x).re) ∧
    (∃ y : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2), (kreinInner y y).re < 0) := by
  let L2 := lp (fun _ : ℕ ↦ ℂ) 2
  let _ := ofProd L2 L2; let A := ofProdAssocHilbert L2 L2
  let e : ℕ → L2 := fun n ↦ lp.single 2 n (1 : ℂ)
  have he_ortho (m n : ℕ) : ⟪e m, e n⟫_ℂ = if m = n then 1 else 0 := by
    rw [lp.inner_single_left]; by_cases h : m = n
    · subst h; simp [e]
    · have h0 : e n m = 0 := lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 n 1 h
      simp [h0, h]
  have he0 : ⟪e 0, e 0⟫_ℂ = 1 := by simpa using he_ortho 0 0
  refine ⟨?_, ?_, ⟨WithLp.toLp 2 (e 0, e 0), ?_, ?_⟩,
    ⟨WithLp.toLp 2 (e 0, 0), ?_⟩, ⟨WithLp.toLp 2 (0, e 0), ?_⟩⟩
  · refine not_finiteDimensional_of_assoc_orthonormal A
      (fun n ↦ ⟨WithLp.toLp 2 (e n, 0), A.mem_posSubspace_iff.mpr <| by
        change prodSymmetry L2 L2 (WithLp.toLp 2 (e n, 0)) = WithLp.toLp 2 (e n, 0)
        rw [prodSymmetry_apply]; simp⟩) fun m n ↦ ?_
    rw [AssocHilbert.inner_def, AssocHilbert.Carrier.inner_eq]
    change ⟪WithLp.toLp 2 (e m, (0 : L2)), WithLp.toLp 2 (e n, (0 : L2))⟫_ℂ =
      if m = n then 1 else 0
    rw [WithLp.prod_inner_apply]; simpa using he_ortho m n
  · refine not_finiteDimensional_of_assoc_orthonormal A
      (fun n ↦ ⟨WithLp.toLp 2 (0, e n), A.mem_negSubspace_iff.mpr <| by
        change prodSymmetry L2 L2 (WithLp.toLp 2 (0, e n)) = -WithLp.toLp 2 (0, e n)
        rw [prodSymmetry_apply]; apply WithLp.ofLp_injective 2; simp⟩) fun m n ↦ ?_
    rw [AssocHilbert.inner_def, AssocHilbert.Carrier.inner_eq]
    change ⟪WithLp.toLp 2 ((0 : L2), e m), WithLp.toLp 2 ((0 : L2), e n)⟫_ℂ =
      if m = n then 1 else 0
    rw [WithLp.prod_inner_apply]; simpa using he_ortho m n
  · intro h0
    have hf : e 0 = 0 := congrArg WithLp.fst h0
    have h1 : (1 : ℂ) = 0 := by
      simpa [e, lp.single_apply_self] using congrArg (fun u : L2 ↦ u 0) hf
    exact one_ne_zero h1
  · rw [ofProd_kreinInner]; change ⟪e 0, e 0⟫_ℂ - ⟪e 0, e 0⟫_ℂ = 0; exact sub_self _
  · rw [ofProd_kreinInner]; change 0 < (⟪e 0, e 0⟫_ℂ - ⟪(0 : L2), (0 : L2)⟫_ℂ).re
    rw [he0, inner_zero_left, sub_zero]; simp
  · rw [ofProd_kreinInner]; change (⟪(0 : L2), (0 : L2)⟫_ℂ - ⟪e 0, e 0⟫_ℂ).re < 0
    rw [he0, inner_zero_left, zero_sub]; simp

end Witnesses

end KreinSpace

end PaperLib
