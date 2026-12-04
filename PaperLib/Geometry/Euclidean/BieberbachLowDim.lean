/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.ProperAction.Basic

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Bieberbach Classification for Euclidean Isometry Groups

This module develops the affine structure of the Riemannian isometry group
`TauCeti.Isom 𝓘(ℝ, E) E` of a real inner product space `E` and proves Bieberbach's structure
theorems in dimensions one and two unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Euclidean.isomLinearPartHom`: the orthogonal linear-part homomorphism
  $\rho \colon \mathrm{Isom}(E) \to \mathrm{O}(E)$ obtained from the Riemannian--affine isometry
  equivalence `TauCeti.RiemannianIsometry.affineIsometryMulEquiv`.
* `PaperLib.Euclidean.isomTranslationHom`: the pure-translation embedding
  $\tau \colon (E, +) \to \mathrm{Isom}(E)$.
* `PaperLib.Euclidean.isomTranslationSubgroup`,
  `PaperLib.Euclidean.isomTranslationAddSubgroup`,
  `PaperLib.Euclidean.isomTranslationSubgroupMulEquiv`: the normal translation subgroup
  $T(\Lambda) = \ker(\rho|_{\Lambda})$, the corresponding additive subgroup $L(\Lambda) \le E$,
  and their canonical group isomorphism.
* `PaperLib.Euclidean.linearIsometryEquivDetHom`,
  `PaperLib.Euclidean.isomOrientationPreservingSubgroup`: the determinant homomorphism
  $\mathrm{O}(E) \to \mathbb{R}^\times$ and the index-$\le 2$ orientation-preserving subgroup
  $\Lambda^+ \trianglelefteq \Lambda$.

## Main results

* `PaperLib.Euclidean.isom_isometry`, `PaperLib.Euclidean.isom_dist_eq`: every Riemannian isometry
  of a real inner product space preserves Euclidean norm distance.
* `PaperLib.Euclidean.range_isomTranslationHom_eq_ker_isomLinearPartHom`,
  `PaperLib.Euclidean.conj_isomTranslationHom`: exactness of
  $1 \to (E, +) \to \mathrm{Isom}(E) \to \mathrm{O}(E) \to 1$ and the conjugation law for
  translations.
* `PaperLib.Euclidean.discreteTopology_isomTranslationAddSubgroup`,
  `PaperLib.Euclidean.span_isomTranslationAddSubgroup_eq_top_of_compact_quotient`,
  `PaperLib.Euclidean.isomTranslationSubgroup_mulEquiv_fin`: discreteness, full-rank spanning
  under cocompactness, and free abelian structure of $T(\Lambda)$ in any finite dimension.
* `PaperLib.Euclidean.bieberbach_oneDim_dichotomy`,
  `PaperLib.Euclidean.bieberbach_oneDim_cocompact`: one-dimensional Bieberbach classification.
* `PaperLib.Euclidean.finite_pointGroup_twoDim`,
  `PaperLib.Euclidean.finiteIndex_isomTranslationSubgroup_twoDim`,
  `PaperLib.Euclidean.bieberbach_twoDim_trichotomy`,
  `PaperLib.Euclidean.bieberbach_twoDim_cocompact`: point-group finiteness and two-dimensional
  Bieberbach trichotomy and cocompact classification.

## References

* L. Bieberbach, *Über die Bewegungsgruppen der Euklidischen Räume. I*, Math. Ann. **70** (1911),
  297--336 (`doi:10.1007/BF01564500`).
* L. S. Charlap, *Bieberbach Groups and Flat Manifolds*, Universitext, Springer, New York, 1986
  (`doi:10.1007/978-1-4613-8687-2`), Ch. I.
* J. A. Wolf, *Spaces of Constant Curvature*, 6th ed., AMS Chelsea Publishing, Providence, RI,
  2011 (`ISBN:978-0-8218-5282-8`), Ch. 3.
* M. Berger, *Geometry I*, Universitext, Springer, Berlin, 1987
  (`doi:10.1007/978-3-540-93815-6`), Ch. 9.

## Tags

Bieberbach theorem, crystallographic group, Euclidean isometry group, properly discontinuous
action, discrete lattice, planar rotation
-/

public section

open scoped Manifold

namespace PaperLib.Euclidean

/-! ### Section 1: Riemannian Isometries of Real Inner Product Spaces -/

section AffineStructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every Riemannian isometry of a real inner product space preserves the Euclidean norm metric. -/
theorem isom_isometry (Φ : TauCeti.Isom 𝓘(ℝ, E) E) : Isometry Φ := by
  have h := (TauCeti.RiemannianIsometry.affineIsometryMulEquiv Φ).isometry
  simpa [TauCeti.RiemannianIsometry.affineIsometryMulEquiv_apply,
    TauCeti.RiemannianIsometry.coe_toAffineIsometryEquiv] using h

/-- Pointwise Euclidean distance preservation for a Riemannian isometry of a real inner product
space. -/
@[simp]
theorem isom_dist_eq (Φ : TauCeti.Isom 𝓘(ℝ, E) E) (x y : E) : dist (Φ x) (Φ y) = dist x y :=
  (isom_isometry Φ).dist_eq x y

/-- The orthogonal linear-part group homomorphism `TauCeti.Isom 𝓘(ℝ, E) E →* (E ≃ₗᵢ[ℝ] E)`
sending each Riemannian isometry to the linear isometry part of its associated affine isometry
equivalence. -/
noncomputable def isomLinearPartHom : TauCeti.Isom 𝓘(ℝ, E) E →* (E ≃ₗᵢ[ℝ] E) where
  toFun Φ := (TauCeti.RiemannianIsometry.affineIsometryMulEquiv Φ).linearIsometryEquiv
  map_one' := by
    rw [map_one]
    rfl
  map_mul' Φ Ψ := by
    rw [map_mul]
    rfl

/-- The pure-translation embedding `Multiplicative E →* TauCeti.Isom 𝓘(ℝ, E) E` sending `v` to
the Riemannian isometry `x ↦ v + x`. -/
noncomputable def isomTranslationHom : Multiplicative E →* TauCeti.Isom 𝓘(ℝ, E) E where
  toFun v :=
    TauCeti.RiemannianIsometry.affineIsometryMulEquiv.symm
      (AffineIsometryEquiv.constVAdd ℝ E (Multiplicative.toAdd v))
  map_one' := by
    apply TauCeti.RiemannianIsometry.affineIsometryMulEquiv.injective
    ext x
    simp
  map_mul' u v := by
    apply TauCeti.RiemannianIsometry.affineIsometryMulEquiv.injective
    ext x
    simp [add_assoc]

/-- The linear part of a Riemannian isometry satisfies `isomLinearPartHom Φ x = Φ x - Φ 0`. -/
theorem isomLinearPartHom_apply (Φ : TauCeti.Isom 𝓘(ℝ, E) E) (x : E) :
    isomLinearPartHom Φ x = Φ x - Φ 0 := by
  have h := (TauCeti.RiemannianIsometry.affineIsometryMulEquiv Φ).map_vsub x 0
  simpa [isomLinearPartHom, TauCeti.RiemannianIsometry.affineIsometryMulEquiv_apply,
    TauCeti.RiemannianIsometry.coe_toAffineIsometryEquiv, vsub_eq_sub] using h

/-- Every Riemannian isometry decomposes as `Φ x = isomLinearPartHom Φ x + Φ 0`. -/
theorem isom_apply_eq (Φ : TauCeti.Isom 𝓘(ℝ, E) E) (x : E) :
    Φ x = isomLinearPartHom Φ x + Φ 0 := by
  rw [isomLinearPartHom_apply, sub_add_cancel]

/-- Evaluation formula for the pure-translation embedding. -/
@[simp]
theorem isomTranslationHom_apply (v : Multiplicative E) (x : E) :
    isomTranslationHom v x = Multiplicative.toAdd v + x := by
  rw [isomTranslationHom]
  simp [TauCeti.RiemannianIsometry.affineIsometryMulEquiv_symm_apply,
    AffineIsometryEquiv.coe_toRiemannianIsometry]

/-- The pure-translation embedding `isomTranslationHom` is injective. -/
theorem isomTranslationHom_injective : Function.Injective (isomTranslationHom (E := E)) := by
  intro u v huv
  have h0 : isomTranslationHom u 0 = isomTranslationHom v 0 := congrArg (fun Φ => Φ 0) huv
  simp only [isomTranslationHom_apply, add_zero] at h0
  exact Multiplicative.toAdd.injective h0

/-- The orthogonal linear-part homomorphism `isomLinearPartHom` is surjective. -/
theorem isomLinearPartHom_surjective : Function.Surjective (isomLinearPartHom (E := E)) := by
  intro A
  refine ⟨TauCeti.RiemannianIsometry.affineIsometryMulEquiv.symm A.toAffineIsometryEquiv, ?_⟩
  ext x
  simp [isomLinearPartHom]

/-- Exactness of the Euclidean short exact sequence: the image of `isomTranslationHom` coincides
with the kernel of `isomLinearPartHom`. -/
theorem range_isomTranslationHom_eq_ker_isomLinearPartHom :
    (isomTranslationHom (E := E)).range = (isomLinearPartHom (E := E)).ker := by
  ext Φ
  constructor
  · rintro ⟨v, rfl⟩
    rw [MonoidHom.mem_ker]
    ext x
    simp [isomLinearPartHom_apply, isomTranslationHom_apply]
  · intro hΦ
    rw [MonoidHom.mem_ker] at hΦ
    refine ⟨Multiplicative.ofAdd (Φ 0), ?_⟩
    ext x
    rw [isomTranslationHom_apply, toAdd_ofAdd, isom_apply_eq Φ x, hΦ]
    simp [add_comm]

/-- Conjugation law for pure translations under any Riemannian isometry:
`Φ * τ_v * Φ⁻¹ = τ_{ρ(Φ)(v)}`. -/
theorem conj_isomTranslationHom (Φ : TauCeti.Isom 𝓘(ℝ, E) E) (v : Multiplicative E) :
    Φ * isomTranslationHom v * Φ⁻¹ =
      isomTranslationHom (Multiplicative.ofAdd (isomLinearPartHom Φ (Multiplicative.toAdd v))) := by
  ext x
  have hmul : (Φ * isomTranslationHom v * Φ⁻¹) x = Φ (Multiplicative.toAdd v + Φ⁻¹ x) := by
    simp [TauCeti.RiemannianIsometry.mul_apply, isomTranslationHom_apply]
  rw [hmul, isomTranslationHom_apply, toAdd_ofAdd, isom_apply_eq Φ (Multiplicative.toAdd v + Φ⁻¹ x),
    map_add, add_assoc, ← isom_apply_eq Φ (Φ⁻¹ x)]
  have hinv : Φ (Φ⁻¹ x) = x := by
    have h1 := congrArg (fun Ψ : TauCeti.Isom 𝓘(ℝ, E) E => Ψ x) (mul_inv_cancel Φ)
    simp only [TauCeti.RiemannianIsometry.mul_apply, TauCeti.RiemannianIsometry.one_apply] at h1
    exact h1
  rw [hinv]

/-- The normal translation subgroup `T(Λ) = ker (isomLinearPartHom.comp Λ.subtype)` of a subgroup
`Λ ≤ TauCeti.Isom 𝓘(ℝ, E) E`. -/
noncomputable def isomTranslationSubgroup (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, E) E)) : Subgroup Λ :=
  (isomLinearPartHom.comp Λ.subtype).ker

/-- The additive translation subgroup `L(Λ) = {v ∈ E | τ_v ∈ Λ}` associated to a subgroup
`Λ ≤ TauCeti.Isom 𝓘(ℝ, E) E`. -/
noncomputable def isomTranslationAddSubgroup
    (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, E) E)) : AddSubgroup E where
  carrier := {v : E | isomTranslationHom (Multiplicative.ofAdd v) ∈ Λ}
  zero_mem' := by
    change isomTranslationHom (1 : Multiplicative E) ∈ Λ
    rw [map_one]
    exact Λ.one_mem
  add_mem' {u v} hu hv := by
    change isomTranslationHom (Multiplicative.ofAdd u * Multiplicative.ofAdd v) ∈ Λ
    rw [map_mul]
    exact Λ.mul_mem hu hv
  neg_mem' {v} hv := by
    change isomTranslationHom (Multiplicative.ofAdd v)⁻¹ ∈ Λ
    rw [map_inv]
    exact Λ.inv_mem hv

/-- Canonical group isomorphism identifying the normal translation subgroup `T(Λ)` with the
multiplicative copy of the additive translation subgroup `L(Λ)`. -/
noncomputable def isomTranslationSubgroupMulEquiv (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, E) E)) :
    isomTranslationSubgroup Λ ≃* Multiplicative (isomTranslationAddSubgroup Λ) where
  toFun g := Multiplicative.ofAdd ⟨g.1.1 0, by
    have hg : g.1.1 ∈ (isomLinearPartHom (E := E)).ker := g.2
    rw [← range_isomTranslationHom_eq_ker_isomLinearPartHom] at hg
    rcases hg with ⟨v, hv⟩
    have hv0 : Multiplicative.toAdd v = g.1.1 0 := by
      have := congrArg (fun Φ => Φ 0) hv
      simpa [isomTranslationHom_apply] using this
    change isomTranslationHom (Multiplicative.ofAdd (g.1.1 0)) ∈ Λ
    rw [← hv0, ofAdd_toAdd, hv]
    exact g.1.2⟩
  invFun v := ⟨⟨isomTranslationHom (Multiplicative.ofAdd (Multiplicative.toAdd v).1),
    (Multiplicative.toAdd v).2⟩, by
    change isomLinearPartHom (isomTranslationHom (Multiplicative.ofAdd (Multiplicative.toAdd v).1))
      = 1
    rw [← MonoidHom.mem_ker, ← range_isomTranslationHom_eq_ker_isomLinearPartHom]
    exact ⟨_, rfl⟩⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    have hg : isomLinearPartHom g.1.1 = 1 := g.2
    simp only [toAdd_ofAdd, isomTranslationHom_apply]
    rw [isom_apply_eq g.1.1 x, hg]
    simp [add_comm]
  right_inv v := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    simp [isomTranslationHom_apply]
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    have hg : isomLinearPartHom g.1.1 = 1 := g.2
    change (g.1.1 * h.1.1) 0 = g.1.1 0 + h.1.1 0
    rw [TauCeti.RiemannianIsometry.mul_apply, isom_apply_eq g.1.1 (h.1.1 0), hg]
    simp [add_comm]

end AffineStructure

/-! ### Section 2: Proper Discontinuity, Discrete Lattices, and Cocompactness -/

section DiscreteLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma finite_of_finite_subgroup_and_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [Finite H] [H.FiniteIndex] : Finite G := by
  have hcard : Nat.card H * H.index = Nat.card G := Subgroup.card_mul_index H
  have hHpos : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hind : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  exact Nat.finite_of_card_ne_zero (hcard ▸ mul_ne_zero hHpos hind)

private lemma finite_translationAddSubgroup_norm_le
    (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, E) E)) [ProperlyDiscontinuousSMul Λ E] (R : ℝ) :
    {v : E | v ∈ isomTranslationAddSubgroup Λ ∧ ‖v‖ ≤ R}.Finite := by
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Λ) (T := E)
    (isCompact_singleton (x := (0 : E))) (isCompact_closedBall (0 : E) R)
  refine (hfin.image (fun γ : Λ => γ.1 0)).subset ?_
  rintro v ⟨hv, hnorm⟩
  refine ⟨⟨isomTranslationHom (Multiplicative.ofAdd v), hv⟩, ?_, ?_⟩
  · refine ⟨v, ⟨0, rfl, ?_⟩, ?_⟩
    · change isomTranslationHom (Multiplicative.ofAdd v) 0 = v
      simp [isomTranslationHom_apply]
    · simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
  · simp [isomTranslationHom_apply]

/-- For a properly discontinuous subgroup `Λ ≤ TauCeti.Isom 𝓘(ℝ, E) E` on a finite-dimensional real
inner product space `E`, the additive translation subgroup `L(Λ)` is discrete. -/
theorem discreteTopology_isomTranslationAddSubgroup
    (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, E) E)) [ProperlyDiscontinuousSMul Λ E] :
    DiscreteTopology (isomTranslationAddSubgroup Λ) := by
  let S : Set E := {v : E | v ∈ isomTranslationAddSubgroup Λ ∧ ‖v‖ ≤ 1}
  have hS : S.Finite := finite_translationAddSubgroup_norm_le Λ 1
  let S' : Set E := {v ∈ S | v ≠ 0}
  have hS' : S'.Finite := hS.subset (fun _ hv => hv.1)
  have hex : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ v ∈ S', r < ‖v‖ := by
    by_cases hne : S'.Nonempty
    · have hneF : hS'.toFinset.Nonempty := by
        obtain ⟨v, hv⟩ := hne
        exact ⟨v, hS'.mem_toFinset.mpr hv⟩
      obtain ⟨v₀, hv₀F, hmin⟩ := hS'.toFinset.exists_min_image norm hneF
      have hv₀ : v₀ ∈ S' := hS'.mem_toFinset.mp hv₀F
      have hv₀pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀.2
      refine ⟨min 1 (‖v₀‖ / 2), lt_min zero_lt_one (half_pos hv₀pos), min_le_left _ _, ?_⟩
      intro v hv
      calc min 1 (‖v₀‖ / 2) ≤ ‖v₀‖ / 2 := min_le_right _ _
        _ < ‖v₀‖ := half_lt_self hv₀pos
        _ ≤ ‖v‖ := hmin v (hS'.mem_toFinset.mpr hv)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, le_rfl, by simp [hne]⟩
  obtain ⟨r, hrpos, hrle, hr⟩ := hex
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have hball : ({0} : Set (isomTranslationAddSubgroup Λ)) = Metric.ball 0 r := by
    ext ⟨v, hv⟩
    simp only [Set.mem_singleton_iff, Metric.mem_ball, dist_zero_right, Subtype.ext_iff,
      AddSubgroup.coe_zero, AddSubgroup.coe_norm]
    constructor
    · rintro rfl
      simpa using hrpos
    · intro hlt
      by_contra hne0
      have hvS' : v ∈ S' := ⟨⟨hv, le_trans (le_of_lt hlt) hrle⟩, hne0⟩
      exact not_lt_of_ge (le_of_lt (hr v hvS')) hlt
  rw [hball]
  exact Metric.isOpen_ball

/-- If the translation subgroup `T(Λ)` has finite index in `Λ` and the orbit space `Λ \ E` is
compact, then the additive translation subgroup `L(Λ)` spans `E` over `ℝ`. -/
theorem span_isomTranslationAddSubgroup_eq_top_of_compact_quotient
    (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, E) E))
    [(isomTranslationSubgroup Λ).FiniteIndex]
    [CompactSpace (MulAction.orbitRel.Quotient Λ E)] :
    Submodule.span ℝ (isomTranslationAddSubgroup Λ : Set E) = ⊤ := by
  let T := isomTranslationSubgroup Λ
  have hTnorm : T.Normal := (isomLinearPartHom.comp Λ.subtype).normal_ker
  let W : Submodule ℝ E := Submodule.span ℝ (isomTranslationAddSubgroup Λ : Set E)
  let P : E →L[ℝ] E := Wᗮ.starProjection
  have hP_add_trans : ∀ (t : T) (x : E), P (t.1.1 x) = P x := by
    intro t x
    have ht : t.1.1 ∈ (isomLinearPartHom (E := E)).ker := t.2
    rw [← range_isomTranslationHom_eq_ker_isomLinearPartHom] at ht
    rcases ht with ⟨v, hv⟩
    have hvL : Multiplicative.toAdd v ∈ isomTranslationAddSubgroup Λ := by
      change isomTranslationHom (Multiplicative.ofAdd (Multiplicative.toAdd v)) ∈ Λ
      rw [ofAdd_toAdd, hv]
      exact t.1.2
    have hvW : Multiplicative.toAdd v ∈ W := Submodule.subset_span hvL
    have hvP : P (Multiplicative.toAdd v) = 0 := by
      change Wᗮ.starProjection (Multiplicative.toAdd v) = 0
      rw [Submodule.starProjection_orthogonal, sub_apply,
        ContinuousLinearMap.id_apply, Submodule.starProjection_eq_self_iff.mpr hvW, sub_self]
    have htx : t.1.1 x = Multiplicative.toAdd v + x := by
      rw [← hv, isomTranslationHom_apply]
    rw [htx, map_add, hvP, zero_add]
  have hwell : ∀ (γ₁ γ₂ : Λ),
      (QuotientGroup.mk γ₁ : Λ ⧸ T) = QuotientGroup.mk γ₂ →
      ∀ x : E, ‖P (γ₁.1 x)‖ = ‖P (γ₂.1 x)‖ := by
    intro γ₁ γ₂ hq x
    rw [QuotientGroup.eq] at hq
    have hq' : γ₂ * γ₁⁻¹ ∈ T := by
      have hconj := hTnorm.conj_mem (γ₁⁻¹ * γ₂) hq γ₁
      have hinv : γ₁ * (γ₁⁻¹ * γ₂) * γ₁⁻¹ = γ₂ * γ₁⁻¹ := by group
      rwa [hinv] at hconj
    have hmul : γ₂.1 x = (⟨γ₂ * γ₁⁻¹, hq'⟩ : T).1.1 (γ₁.1 x) := by
      have h1 : γ₂ = (γ₂ * γ₁⁻¹) * γ₁ := by group
      conv_lhs => rw [h1]
      exact TauCeti.RiemannianIsometry.mul_apply (γ₂ * γ₁⁻¹).1 γ₁.1 x
    rw [hmul, hP_add_trans]
  let ψ : (Λ ⧸ T) → E → ℝ := fun c x =>
    Quotient.liftOn' c (fun γ : Λ => ‖P (γ.1 x)‖) (fun γ₁ γ₂ h => by
      exact hwell γ₁ γ₂ (Quotient.sound h) x)
  have hψ_mk : ∀ (γ : Λ) (x : E), ψ (QuotientGroup.mk γ) x = ‖P (γ.1 x)‖ := fun _ _ => rfl
  have hψ_mul : ∀ (c : Λ ⧸ T) (γ : Λ) (x : E),
      ψ c (γ • x) = ψ (c * QuotientGroup.mk γ) x := by
    intro c γ x
    refine Quotient.inductionOn' c (fun δ => ?_)
    change ‖P (δ.1 (γ.1 x))‖ = ‖P ((δ * γ).1 x)‖
    rw [Subgroup.coe_mul, TauCeti.RiemannianIsometry.mul_apply]
  have hψ_cont : ∀ c : Λ ⧸ T, Continuous (fun x : E => ψ c x) := by
    intro c
    refine Quotient.inductionOn' c (fun δ => ?_)
    exact (P.continuous.comp (isom_isometry δ.1).continuous).norm
  have : Finite (Λ ⧸ T) := Subgroup.finite_quotient_of_finiteIndex
  let : Fintype (Λ ⧸ T) := Fintype.ofFinite (Λ ⧸ T)
  let Φ : E → ℝ := fun x => ∑ c : Λ ⧸ T, ψ c x
  have hΦ_cont : Continuous Φ := by
    classical
    change Continuous (fun x => ∑ c ∈ (Finset.univ : Finset (Λ ⧸ T)), ψ c x)
    refine Finset.induction_on (Finset.univ : Finset (Λ ⧸ T)) ?_ ?_
    · simpa using continuous_const
    · intro a s ha ih
      have hstep : (fun x => ∑ c ∈ insert a s, ψ c x) =
          fun x => ψ a x + ∑ c ∈ s, ψ c x := by
        ext x
        exact Finset.sum_insert ha
      rw [hstep]
      exact (hψ_cont a).add ih
  have hΦ_inv : ∀ (γ : Λ) (x : E), Φ (γ • x) = Φ x := by
    intro γ x
    dsimp [Φ]
    simp_rw [hψ_mul]
    exact Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk γ)) _ _ (fun _ => rfl)
  let Φbar : MulAction.orbitRel.Quotient Λ E → ℝ :=
    Quotient.lift Φ (by
      rintro x y ⟨γ, rfl⟩
      exact hΦ_inv γ y)
  have hΦbar_cont : Continuous Φbar := hΦ_cont.quotient_lift _
  obtain ⟨B, hB⟩ := (isCompact_range hΦbar_cont).bddAbove
  have hbound : ∀ x : E, ‖P x‖ ≤ B := by
    intro x
    have h1 : ‖P x‖ = ψ 1 x := by
      change ‖P x‖ = ψ (QuotientGroup.mk 1) x
      rw [hψ_mk]
      simp [TauCeti.RiemannianIsometry.one_apply]
    have hle : ψ 1 x ≤ Φ x := by
      dsimp [Φ]
      refine Finset.single_le_sum (f := fun c => ψ c x) (fun c _ => ?_)
        (Finset.mem_univ (1 : Λ ⧸ T))
      refine Quotient.inductionOn' c (fun δ => ?_)
      exact norm_nonneg _
    have hΦle : Φ x ≤ B := hB ⟨Quotient.mk'' x, rfl⟩
    linarith
  by_contra hW
  have horth : Wᗮ ≠ ⊥ := by
    intro hbot
    apply hW
    have := Submodule.orthogonal_orthogonal W
    rw [hbot, Submodule.bot_orthogonal_eq_top] at this
    exact this.symm
  obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let t : ℝ := (|B| + 1) / ‖u‖
  have htpos : 0 < t := div_pos (by positivity) hunorm
  let x : E := t • u
  have hxW : x ∈ Wᗮ := Wᗮ.smul_mem t huW
  have hPx : P x = x := Submodule.starProjection_eq_self_iff.mpr hxW
  have hnormx : ‖P x‖ = |B| + 1 := by
    rw [hPx, norm_smul, Real.norm_of_nonneg (le_of_lt htpos)]
    dsimp [t]
    field_simp [ne_of_gt hunorm]
  have hleB := hbound x
  linarith [le_abs_self B]

/-- For a properly discontinuous subgroup `Λ ≤ TauCeti.Isom 𝓘(ℝ, E) E` on a finite-dimensional real
inner product space `E`, the translation subgroup `T(Λ)` is isomorphic to
`Multiplicative (Fin r → ℤ)` where
`r = Module.finrank ℝ (Submodule.span ℝ (isomTranslationAddSubgroup Λ : Set E)) ≤ finrank ℝ E`. -/
theorem isomTranslationSubgroup_mulEquiv_fin
    (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, E) E)) [ProperlyDiscontinuousSMul Λ E] :
    let r := Module.finrank ℝ (Submodule.span ℝ (isomTranslationAddSubgroup Λ : Set E))
    r ≤ Module.finrank ℝ E ∧
      Nonempty (isomTranslationSubgroup Λ ≃* Multiplicative (Fin r → ℤ)) := by
  intro r
  have hdisc : DiscreteTopology (isomTranslationAddSubgroup Λ) :=
    discreteTopology_isomTranslationAddSubgroup Λ
  let L : Submodule ℤ E := (isomTranslationAddSubgroup Λ).toIntSubmodule
  have hdiscL : DiscreteTopology L := hdisc
  have hfree : Module.Free ℤ L := instModuleFree_of_discrete_submodule L
  have hfin : Module.Finite ℤ L := instModuleFinite_of_discrete_submodule L
  have hspanZ : Submodule.span ℤ (L : Set E) = L := Submodule.span_eq L
  have hdiscSpan : DiscreteTopology (Submodule.span ℤ (L : Set E)) := by
    rwa [hspanZ]
  have hrank_eq : r = Module.finrank ℤ L := by
    have h := Real.finrank_eq_int_finrank_of_discrete hdiscSpan
    simp only [Set.finrank] at h
    rw [hspanZ] at h
    exact h
  refine ⟨Submodule.finrank_le _, ?_⟩
  let b := Module.Free.chooseBasis ℤ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = r := by
    rw [hrank_eq, ← Module.finrank_eq_card_chooseBasisIndex]
  let eIdx : Module.Free.ChooseBasisIndex ℤ L ≃ Fin r := Fintype.equivFinOfCardEq hcard
  let ePi : (Module.Free.ChooseBasisIndex ℤ L → ℤ) ≃+ (Fin r → ℤ) :=
    { toFun := fun f i => f (eIdx.symm i)
      invFun := fun g j => g (eIdx j)
      left_inv := fun f => by ext j; simp
      right_inv := fun g => by ext i; simp
      map_add' := fun _ _ => rfl }
  let eAdd : (isomTranslationAddSubgroup Λ) ≃+ (Fin r → ℤ) :=
    (b.equivFun.toAddEquiv).trans ePi
  refine ⟨(isomTranslationSubgroupMulEquiv Λ).trans eAdd.toMultiplicative⟩

private lemma finite_of_finrank_translation_eq_zero
    (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, E) E)) [ProperlyDiscontinuousSMul Λ E]
    [(isomTranslationSubgroup Λ).FiniteIndex]
    (h0 : Module.finrank ℝ (Submodule.span ℝ (isomTranslationAddSubgroup Λ : Set E)) = 0) :
    Finite Λ := by
  obtain ⟨_, ⟨e⟩⟩ := isomTranslationSubgroup_mulEquiv_fin Λ
  have : Finite (Fin 0 → ℤ) := inferInstance
  have : Finite (Multiplicative (Fin 0 → ℤ)) :=
    Finite.of_equiv (Fin 0 → ℤ) Multiplicative.ofAdd
  have : Finite (isomTranslationSubgroup Λ) := by
    rw [h0] at e
    exact Finite.of_equiv _ e.symm.toEquiv
  exact finite_of_finite_subgroup_and_finiteIndex (isomTranslationSubgroup Λ)

private lemma mulEquiv_int_of_finrank_eq_one
    (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, E) E)) [ProperlyDiscontinuousSMul Λ E]
    (h1 : Module.finrank ℝ (Submodule.span ℝ (isomTranslationAddSubgroup Λ : Set E)) = 1) :
    Nonempty (isomTranslationSubgroup Λ ≃* Multiplicative ℤ) := by
  obtain ⟨_, ⟨e⟩⟩ := isomTranslationSubgroup_mulEquiv_fin Λ
  rw [h1] at e
  let e1 : (Fin 1 → ℤ) ≃+ ℤ :=
    { toFun := fun f => f 0
      invFun := fun n _ => n
      left_inv := fun f => by ext i; fin_cases i; rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨e.trans e1.toMultiplicative⟩

private lemma mulEquiv_int_prod_of_finrank_eq_two
    (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, E) E)) [ProperlyDiscontinuousSMul Λ E]
    (h2 : Module.finrank ℝ (Submodule.span ℝ (isomTranslationAddSubgroup Λ : Set E)) = 2) :
    Nonempty (isomTranslationSubgroup Λ ≃* Multiplicative (ℤ × ℤ)) := by
  obtain ⟨_, ⟨e⟩⟩ := isomTranslationSubgroup_mulEquiv_fin Λ
  rw [h2] at e
  let e2 : (Fin 2 → ℤ) ≃+ (ℤ × ℤ) :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨e.trans e2.toMultiplicative⟩

end DiscreteLattice

/-! ### Section 3: One-Dimensional Bieberbach Classification -/

section OneDim

/-- The linear isometry group `ℝ ≃ₗᵢ[ℝ] ℝ` is finite (consisting solely of `± id`). -/
theorem finite_linearIsometryEquiv_real : Finite (ℝ ≃ₗᵢ[ℝ] ℝ) := by
  let f : (ℝ ≃ₗᵢ[ℝ] ℝ) → ({x : ℝ | x = 1 ∨ x = -1} : Set ℝ) := fun A =>
    ⟨A 1, by
      have h : |A 1| = 1 := by
        rw [← Real.norm_eq_abs, A.norm_map, norm_one]
      exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h⟩
  have hf : Function.Injective f := by
    intro A B hAB
    have h1 : A 1 = B 1 := congrArg Subtype.val hAB
    ext x
    have hAx : A x = x * A 1 := by simpa [smul_eq_mul] using A.map_smul x (1 : ℝ)
    have hBx : B x = x * B 1 := by simpa [smul_eq_mul] using B.map_smul x (1 : ℝ)
    rw [hAx, hBx, h1]
  have : Finite ({x : ℝ | x = 1 ∨ x = -1} : Set ℝ) := by
    have hset : ({x : ℝ | x = 1 ∨ x = -1} : Set ℝ) = {1, -1} := by ext x; simp
    rw [hset]
    exact Set.Finite.to_subtype (Set.toFinite _)
  exact Finite.of_injective f hf

/-- For every subgroup `Λ ≤ TauCeti.Isom 𝓘(ℝ, ℝ) ℝ`, the normal translation subgroup `T(Λ)` has
finite index in `Λ`. -/
theorem finiteIndex_isomTranslationSubgroup_real (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, ℝ) ℝ)) :
    (isomTranslationSubgroup Λ).FiniteIndex := by
  have : Finite (ℝ ≃ₗᵢ[ℝ] ℝ) := finite_linearIsometryEquiv_real
  exact Subgroup.finiteIndex_ker (isomLinearPartHom.comp Λ.subtype)

/-- **One-dimensional Bieberbach dichotomy**: every properly discontinuous subgroup
`Λ ≤ TauCeti.Isom 𝓘(ℝ, ℝ) ℝ` is either finite or contains a finite-index normal subgroup
isomorphic to `Multiplicative ℤ`. -/
theorem bieberbach_oneDim_dichotomy
    (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, ℝ) ℝ)) [ProperlyDiscontinuousSMul Λ ℝ] :
    Finite Λ ∨
      ∃ H : Subgroup Λ, H.Normal ∧ H.FiniteIndex ∧ Nonempty (H ≃* Multiplicative ℤ) := by
  have : (isomTranslationSubgroup Λ).FiniteIndex := finiteIndex_isomTranslationSubgroup_real Λ
  have hrle : Module.finrank ℝ (Submodule.span ℝ (isomTranslationAddSubgroup Λ : Set ℝ)) ≤ 1 := by
    simpa [Module.finrank_self] using (isomTranslationSubgroup_mulEquiv_fin Λ).1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrle with h0 | h1
  · exact Or.inl (finite_of_finrank_translation_eq_zero Λ h0)
  · refine Or.inr ⟨isomTranslationSubgroup Λ, (isomLinearPartHom.comp Λ.subtype).normal_ker,
      inferInstance, mulEquiv_int_of_finrank_eq_one Λ h1⟩

/-- **One-dimensional cocompact Bieberbach theorem**: every properly discontinuous cocompact
subgroup `Λ ≤ TauCeti.Isom 𝓘(ℝ, ℝ) ℝ` contains a finite-index normal subgroup isomorphic to
`Multiplicative ℤ`. -/
theorem bieberbach_oneDim_cocompact
    (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, ℝ) ℝ))
    [ProperlyDiscontinuousSMul Λ ℝ]
    [CompactSpace (MulAction.orbitRel.Quotient Λ ℝ)] :
    ∃ H : Subgroup Λ, H.Normal ∧ H.FiniteIndex ∧ Nonempty (H ≃* Multiplicative ℤ) := by
  have : (isomTranslationSubgroup Λ).FiniteIndex := finiteIndex_isomTranslationSubgroup_real Λ
  have htop := span_isomTranslationAddSubgroup_eq_top_of_compact_quotient Λ
  have h1 : Module.finrank ℝ (Submodule.span ℝ (isomTranslationAddSubgroup Λ : Set ℝ)) = 1 := by
    rw [htop, finrank_top, Module.finrank_self]
  exact ⟨isomTranslationSubgroup Λ, (isomLinearPartHom.comp Λ.subtype).normal_ker,
    inferInstance, mulEquiv_int_of_finrank_eq_one Λ h1⟩

end OneDim

/-! ### Section 4: Two-Dimensional Bieberbach Classification -/

section TwoDim

/-- The determinant homomorphism `O(E) →* ℝˣ` on the linear isometry group of a finite-dimensional
real inner product space `E`. -/
noncomputable def linearIsometryEquivDetHom
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (E ≃ₗᵢ[ℝ] E) →* ℝˣ where
  toFun A :=
    let b := (stdOrthonormalBasis ℝ E).toBasis
    { val := (LinearMap.toMatrix b b A.toLinearMap).det
      inv := (LinearMap.toMatrix b b A.symm.toLinearMap).det
      val_inv := by
        rw [← Matrix.det_mul, ← LinearMap.toMatrix_mul]
        have hcomp : A.toLinearMap * A.symm.toLinearMap = LinearMap.id := by
          ext x
          exact A.apply_symm_apply x
        rw [hcomp, LinearMap.toMatrix_id, Matrix.det_one]
      inv_val := by
        rw [← Matrix.det_mul, ← LinearMap.toMatrix_mul]
        have hcomp : A.symm.toLinearMap * A.toLinearMap = LinearMap.id := by
          ext x
          exact A.symm_apply_apply x
        rw [hcomp, LinearMap.toMatrix_id, Matrix.det_one] }
  map_one' := by
    ext
    change (LinearMap.toMatrix (stdOrthonormalBasis ℝ E).toBasis
      (stdOrthonormalBasis ℝ E).toBasis (1 : E ≃ₗᵢ[ℝ] E).toLinearMap).det = 1
    have hid : (1 : E ≃ₗᵢ[ℝ] E).toLinearMap = LinearMap.id := rfl
    rw [hid, LinearMap.toMatrix_id, Matrix.det_one]
  map_mul' A B := by
    ext
    change (LinearMap.toMatrix (stdOrthonormalBasis ℝ E).toBasis
      (stdOrthonormalBasis ℝ E).toBasis (A * B).toLinearMap).det = _
    have hmul : (A * B).toLinearMap = A.toLinearMap * B.toLinearMap := rfl
    rw [hmul, LinearMap.toMatrix_mul, Matrix.det_mul]
    rfl

/-- Every linear isometry of a finite-dimensional real inner product space has determinant `1`
or `-1`. -/
theorem linearIsometryEquiv_det_eq_one_or_neg_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E ≃ₗᵢ[ℝ] E) :
    (linearIsometryEquivDetHom A : ℝ) = 1 ∨ (linearIsometryEquivDetHom A : ℝ) = -1 := by
  let b := stdOrthonormalBasis ℝ E
  let M : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap
  have hM : M.transpose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : inner ℝ (A (b i)) (A (b j)) = inner ℝ (b i) (b j) := A.inner_map_map (b i) (b j)
    rw [b.inner_eq_ite] at hinner
    have hsum : ∑ k, M k i * M k j = inner ℝ (A (b i)) (A (b j)) := by
      have hAi := b.sum_repr' (A (b i))
      have hMki : ∀ k, M k i = inner ℝ (b k) (A (b i)) := fun k => by
        simp [M, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
      have hMkj : ∀ k, M k j = inner ℝ (b k) (A (b j)) := fun k => by
        simp [M, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
      calc ∑ k, M k i * M k j
          = ∑ k, inner ℝ (b k) (A (b i)) * inner ℝ (b k) (A (b j)) := by
              refine Finset.sum_congr rfl (fun k _ => by rw [hMki k, hMkj k])
        _ = inner ℝ (∑ k, inner ℝ (b k) (A (b i)) • b k) (A (b j)) := by
              rw [sum_inner]
              refine Finset.sum_congr rfl (fun k _ => by rw [real_inner_smul_left])
        _ = inner ℝ (A (b i)) (A (b j)) := by rw [hAi]
    simpa [Matrix.transpose_apply] using hsum.trans hinner
  have hdet : M.det = (linearIsometryEquivDetHom A : ℝ) := rfl
  have hsq : (linearIsometryEquivDetHom A : ℝ) ^ 2 = 1 := by
    calc (linearIsometryEquivDetHom A : ℝ) ^ 2
        = M.det * M.det := by rw [← hdet, sq]
      _ = M.transpose.det * M.det := by rw [Matrix.det_transpose]
      _ = (M.transpose * M).det := by rw [Matrix.det_mul]
      _ = 1 := by rw [hM, Matrix.det_one]
  exact sq_eq_one_iff.mp hsq

/-- The orientation-preserving subgroup `Λ⁺ = ker (det ∘ ρ|_Λ)` of a subgroup
`Λ ≤ TauCeti.Isom 𝓘(ℝ, E) E` on a finite-dimensional real inner product space `E`. -/
noncomputable def isomOrientationPreservingSubgroup
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, E) E)) : Subgroup Λ :=
  (linearIsometryEquivDetHom.comp (isomLinearPartHom.comp Λ.subtype)).ker

/-- On any finite-dimensional real inner product space, the orientation-preserving subgroup `Λ⁺`
is a normal subgroup of `Λ` of finite index. -/
theorem finiteIndex_isomOrientationPreservingSubgroup
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, E) E)) :
    (isomOrientationPreservingSubgroup Λ).FiniteIndex := by
  let φ := linearIsometryEquivDetHom.comp (isomLinearPartHom.comp Λ.subtype)
  have hsub : (φ.range : Set ℝˣ) ⊆ {1, -1} := by
    rintro u ⟨γ, rfl⟩
    have h := linearIsometryEquiv_det_eq_one_or_neg_one (isomLinearPartHom γ.1)
    rcases h with h1 | hm1
    · left; exact Units.ext h1
    · right; exact Units.ext hm1
  have : Finite φ.range := ((Set.toFinite ({1, -1} : Set ℝˣ)).subset hsub).to_subtype
  exact Subgroup.finiteIndex_ker φ

private noncomputable def stdMat2
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis A.toLinearMap

private lemma rotation_twoDim_matrix_form
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hdet : linearIsometryEquivDetHom A = 1) :
    stdMat2 A 1 1 = stdMat2 A 0 0 ∧
    stdMat2 A 0 1 = -stdMat2 A 1 0 ∧
    (stdMat2 A 0 0) ^ 2 + (stdMat2 A 1 0) ^ 2 = 1 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hinner : ∀ i j : Fin 2,
      stdMat2 A 0 i * stdMat2 A 0 j + stdMat2 A 1 i * stdMat2 A 1 j = if i = j then 1 else 0 := by
    intro i j
    have h0 := A.inner_map_map (e i) (e j)
    rw [e.inner_eq_ite] at h0
    have hcoord : ∀ k l : Fin 2, stdMat2 A k l = (A (e l)).ofLp k := fun k l => by
      simp [stdMat2, LinearMap.toMatrix_apply, e]
    have hsum : inner ℝ (A (e i)) (A (e j)) =
        stdMat2 A 0 i * stdMat2 A 0 j + stdMat2 A 1 i * stdMat2 A 1 j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial, hcoord]
      ring
    linarith
  have h00 := hinner 0 0
  have h11 := hinner 1 1
  simp only [↓reduceIte] at h00 h11
  have hdetM : stdMat2 A 0 0 * stdMat2 A 1 1 - stdMat2 A 0 1 * stdMat2 A 1 0 = 1 := by
    have hd : (stdMat2 A).det = (linearIsometryEquivDetHom A : ℝ) := by
      simp only [stdMat2, linearIsometryEquivDetHom, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearMap.det_toMatrix]
    rw [hdet, Units.val_one, Matrix.det_fin_two] at hd
    exact hd
  have hsq : (stdMat2 A 0 0 - stdMat2 A 1 1) ^ 2 + (stdMat2 A 1 0 + stdMat2 A 0 1) ^ 2 = 0 := by
    nlinarith
  have h1 : stdMat2 A 0 0 - stdMat2 A 1 1 = 0 := by
    nlinarith [sq_nonneg (stdMat2 A 0 0 - stdMat2 A 1 1), sq_nonneg (stdMat2 A 1 0 + stdMat2 A 0 1)]
  have h2 : stdMat2 A 1 0 + stdMat2 A 0 1 = 0 := by
    nlinarith [sq_nonneg (stdMat2 A 0 0 - stdMat2 A 1 1), sq_nonneg (stdMat2 A 1 0 + stdMat2 A 0 1)]
  exact ⟨by linarith, by linarith, by nlinarith⟩

private lemma stdMat2_mulVec
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (A v).ofLp i = stdMat2 A i 0 * v.ofLp 0 + stdMat2 A i 1 * v.ofLp 1 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hmul := LinearMap.toMatrix_mulVec_repr e.toBasis e.toBasis A.toLinearMap v
  have hi := congrFun hmul i
  simpa [stdMat2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, e] using hi.symm

private lemma eq_one_of_stdMat2_eq_one
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hM : stdMat2 A = 1) : A = 1 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hlin : A.toLinearMap = LinearMap.id := by
    apply (LinearMap.toMatrix e.toBasis e.toBasis).injective
    rw [LinearMap.toMatrix_id]
    exact hM
  exact LinearIsometryEquiv.ext (fun x => congrArg (fun f => f x) hlin)

/-- Any two orientation-preserving linear isometries of `ℝ²` commute. -/
theorem rotation_twoDim_commute
    (A B : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hA : linearIsometryEquivDetHom A = 1) (hB : linearIsometryEquivDetHom B = 1) :
    A * B = B * A := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨hA11, hA01, _⟩ := rotation_twoDim_matrix_form A hA
  obtain ⟨hB11, hB01, _⟩ := rotation_twoDim_matrix_form B hB
  have hmat : stdMat2 (A * B) = stdMat2 (B * A) := by
    have hAB : stdMat2 (A * B) = stdMat2 A * stdMat2 B :=
      LinearMap.toMatrix_comp e.toBasis e.toBasis e.toBasis A.toLinearMap B.toLinearMap
    have hBA : stdMat2 (B * A) = stdMat2 B * stdMat2 A :=
      LinearMap.toMatrix_comp e.toBasis e.toBasis e.toBasis B.toLinearMap A.toLinearMap
    rw [hAB, hBA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA11, hA01, hB11, hB01] <;> ring
  have hlin : (A * B).toLinearMap = (B * A).toLinearMap :=
    (LinearMap.toMatrix e.toBasis e.toBasis).injective hmat
  exact LinearIsometryEquiv.ext (fun x => congrArg (fun f => f x) hlin)

/-- An orientation-preserving linear isometry of `ℝ²` that fixes a nonzero vector is the
identity. -/
theorem rotation_twoDim_eq_one_of_apply_eq
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hA : linearIsometryEquivDetHom A = 1) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (hfix : A v = v) : A = 1 := by
  obtain ⟨h11, h01, hsq⟩ := rotation_twoDim_matrix_form A hA
  have hfix0 : stdMat2 A 0 0 * v.ofLp 0 + stdMat2 A 0 1 * v.ofLp 1 = v.ofLp 0 := by
    rw [← stdMat2_mulVec A v 0, hfix]
  have hfix1 : stdMat2 A 1 0 * v.ofLp 0 + stdMat2 A 1 1 * v.ofLp 1 = v.ofLp 1 := by
    rw [← stdMat2_mulVec A v 1, hfix]
  have hvpos : 0 < (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
    by_contra hle
    push Not at hle
    apply hv
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  have hprod : 2 * (1 - stdMat2 A 0 0) * ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2) = 0 := by
    have e1 : (1 - stdMat2 A 0 0) * v.ofLp 0 + stdMat2 A 1 0 * v.ofLp 1 = 0 := by
      rw [h01] at hfix0
      linarith
    have e2 : -stdMat2 A 1 0 * v.ofLp 0 + (1 - stdMat2 A 0 0) * v.ofLp 1 = 0 := by
      rw [h11] at hfix1
      linarith
    nlinarith [sq_nonneg ((1 - stdMat2 A 0 0) * v.ofLp 0 + stdMat2 A 1 0 * v.ofLp 1),
      sq_nonneg (-stdMat2 A 1 0 * v.ofLp 0 + (1 - stdMat2 A 0 0) * v.ofLp 1)]
  have ha : stdMat2 A 0 0 = 1 := by nlinarith
  have hb : stdMat2 A 1 0 = 0 := by nlinarith [sq_nonneg (stdMat2 A 1 0)]
  apply eq_one_of_stdMat2_eq_one
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h11, h01, ha, hb]

/-- Every orientation-preserving Riemannian isometry of `ℝ²` with nontrivial linear part has a
unique fixed point. -/
theorem exists_unique_fixed_point_of_rotation_ne_one
    (Φ : TauCeti.Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (hdet : linearIsometryEquivDetHom (isomLinearPartHom Φ) = 1)
    (hne : isomLinearPartHom Φ ≠ 1) :
    ∃! p : EuclideanSpace ℝ (Fin 2), Φ p = p := by
  let A := isomLinearPartHom Φ
  obtain ⟨h11, h01, hsq⟩ := rotation_twoDim_matrix_form A hdet
  have ha_ne : stdMat2 A 0 0 ≠ 1 := by
    intro ha
    have hb : stdMat2 A 1 0 = 0 := by nlinarith [sq_nonneg (stdMat2 A 1 0)]
    apply hne
    change A = 1
    apply eq_one_of_stdMat2_eq_one
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11, h01, ha, hb]
  have hden : 2 * (1 - stdMat2 A 0 0) ≠ 0 := by
    intro h0
    exact ha_ne (by linarith)
  let w := Φ 0
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![
    ((1 - stdMat2 A 0 0) * w.ofLp 0 - stdMat2 A 1 0 * w.ofLp 1) / (2 * (1 - stdMat2 A 0 0)),
    (stdMat2 A 1 0 * w.ofLp 0 + (1 - stdMat2 A 0 0) * w.ofLp 1) / (2 * (1 - stdMat2 A 0 0))]
  have hp_fix : Φ p = p := by
    rw [isom_apply_eq Φ p]
    ext i
    fin_cases i
    · change (A p).ofLp 0 + w.ofLp 0 = p.ofLp 0
      rw [stdMat2_mulVec A p 0, h01]
      dsimp [p]
      field_simp [hden]
      calc _ = (1 - (stdMat2 A 0 0 ^ 2 + stdMat2 A 1 0 ^ 2)) * w.ofLp 0 +
            ((1 - stdMat2 A 0 0) * w.ofLp 0 - stdMat2 A 1 0 * w.ofLp 1) := by ring
        _ = (1 - stdMat2 A 0 0) * w.ofLp 0 - stdMat2 A 1 0 * w.ofLp 1 := by rw [hsq]; ring
    · change (A p).ofLp 1 + w.ofLp 1 = p.ofLp 1
      rw [stdMat2_mulVec A p 1, h11]
      dsimp [p]
      field_simp [hden]
      calc _ = (1 - (stdMat2 A 0 0 ^ 2 + stdMat2 A 1 0 ^ 2)) * w.ofLp 1 +
            (stdMat2 A 1 0 * w.ofLp 0 + (1 - stdMat2 A 0 0) * w.ofLp 1) := by ring
        _ = stdMat2 A 1 0 * w.ofLp 0 + (1 - stdMat2 A 0 0) * w.ofLp 1 := by rw [hsq]; ring
  refine ⟨p, hp_fix, ?_⟩
  intro q hq
  by_contra hqp
  have hdiff : q - p ≠ 0 := sub_ne_zero.mpr hqp
  have hAfix : A (q - p) = q - p := by
    have h1 := isom_apply_eq Φ q
    have h2 := isom_apply_eq Φ p
    rw [hq] at h1
    rw [hp_fix] at h2
    rw [map_sub]
    calc A q - A p = (q - Φ 0) - (p - Φ 0) := by
            rw [eq_sub_of_add_eq h1.symm, eq_sub_of_add_eq h2.symm]
      _ = q - p := sub_sub_sub_cancel_right q p (Φ 0)
  exact hne (rotation_twoDim_eq_one_of_apply_eq A hdet hdiff hAfix)

/-- For every properly discontinuous subgroup `Λ ≤ TauCeti.Isom 𝓘(ℝ, ℝ²) ℝ²`, the point group
`(isomLinearPartHom.comp Λ.subtype).range` is finite. -/
theorem finite_pointGroup_twoDim
    (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
    [ProperlyDiscontinuousSMul Λ (EuclideanSpace ℝ (Fin 2))] :
    Finite (isomLinearPartHom.comp Λ.subtype).range := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let Λp : Subgroup Λ := isomOrientationPreservingSubgroup Λ
  have : Λp.FiniteIndex := finiteIndex_isomOrientationPreservingSubgroup Λ
  let ρp : Λp →* (E2 ≃ₗᵢ[ℝ] E2) := (isomLinearPartHom.comp Λ.subtype).comp Λp.subtype
  have hρp_det : ∀ γ : Λp, linearIsometryEquivDetHom (ρp γ) = 1 := fun γ => γ.2
  have hρp_fin : Finite ρp.range := by
    by_cases hL : isomTranslationAddSubgroup Λ = ⊥
    · have hker : ρp.ker = ⊥ := by
        ext γ
        simp only [MonoidHom.mem_ker, Subgroup.mem_bot]
        constructor
        · intro hγ
          have hmem : γ.1.1 ∈ (isomLinearPartHom (E := E2)).ker := hγ
          rw [← range_isomTranslationHom_eq_ker_isomLinearPartHom] at hmem
          rcases hmem with ⟨v, hv⟩
          have hvL : Multiplicative.toAdd v ∈ isomTranslationAddSubgroup Λ := by
            change isomTranslationHom (Multiplicative.ofAdd (Multiplicative.toAdd v)) ∈ Λ
            rw [ofAdd_toAdd, hv]
            exact γ.1.2
          rw [hL, AddSubgroup.mem_bot] at hvL
          have hv1 : v = 1 := Multiplicative.toAdd.injective hvL
          apply Subtype.ext
          apply Subtype.ext
          rw [← hv, hv1, map_one]
          rfl
        · rintro rfl
          exact map_one ρp
      have hinj : Function.Injective ρp := (MonoidHom.ker_eq_bot_iff ρp).mp hker
      by_cases htriv : ∀ γ : Λp, γ = 1
      · have : Subsingleton Λp := ⟨fun a b => by rw [htriv a, htriv b]⟩
        have : Finite Λp := inferInstance
        exact (Set.finite_range ρp).to_subtype
      · push Not at htriv
        obtain ⟨γ₀, hγ₀ne⟩ := htriv
        have hρ₀ne : isomLinearPartHom γ₀.1.1 ≠ 1 := by
          intro h1
          exact hγ₀ne (hinj (by simpa [ρp] using h1))
        obtain ⟨p, hp, huniq⟩ :=
          exists_unique_fixed_point_of_rotation_ne_one γ₀.1.1 (hρp_det γ₀) hρ₀ne
        have hcomm : ∀ γ : Λp, γ₀ * γ = γ * γ₀ := by
          intro γ
          apply hinj
          rw [map_mul, map_mul]
          exact rotation_twoDim_commute (ρp γ₀) (ρp γ) (hρp_det γ₀) (hρp_det γ)
        have hfix : ∀ γ : Λp, γ.1.1 p = p := by
          intro γ
          apply huniq (γ.1.1 p)
          have h1 : (γ₀ * γ).1.1 p = (γ * γ₀).1.1 p :=
            congrArg (fun δ : Λp => δ.1.1 p) (hcomm γ)
          simpa [TauCeti.RiemannianIsometry.mul_apply, hp] using h1
        have hstab := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Λ) (T := E2)
          (isCompact_singleton (x := p)) (isCompact_singleton (x := p))
        let Stab : Set Λ := {δ : Λ | ((fun x => δ • x) '' {p} ∩ {p}).Nonempty}
        have hsub : ∀ γ : Λp, γ.1 ∈ Stab := fun γ => ⟨p, ⟨p, rfl, hfix γ⟩, rfl⟩
        have : Finite Stab := hstab.to_subtype
        let emb : Λp → Stab := fun γ => ⟨γ.1, hsub γ⟩
        have hemb : Function.Injective emb := by
          intro a b hab
          exact Subtype.ext (congrArg (Subtype.val : Stab → Λ) hab)
        have : Finite Λp := Finite.of_injective emb hemb
        exact (Set.finite_range ρp).to_subtype
    · have hex0 : ∃ v₀ ∈ isomTranslationAddSubgroup Λ, v₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hL
        ext v
        exact ⟨fun hv => AddSubgroup.mem_bot.mpr (hall v hv),
          fun hv => by rw [AddSubgroup.mem_bot.mp hv]; exact zero_mem _⟩
      obtain ⟨v₀, hv₀L, hv₀ne⟩ := hex0
      let S : Set E2 := {v : E2 | v ∈ isomTranslationAddSubgroup Λ ∧ ‖v‖ ≤ ‖v₀‖}
      have hSfin : S.Finite := finite_translationAddSubgroup_norm_le Λ ‖v₀‖
      let eval : ρp.range → S := fun R =>
        ⟨R.1 v₀, by
          rcases R.2 with ⟨γ, hγ⟩
          refine ⟨?_, ?_⟩
          · change isomTranslationHom (Multiplicative.ofAdd (R.1 v₀)) ∈ Λ
            rw [← hγ]
            change isomTranslationHom (Multiplicative.ofAdd (isomLinearPartHom γ.1.1 v₀)) ∈ Λ
            have hconj := conj_isomTranslationHom γ.1.1 (Multiplicative.ofAdd v₀)
            simp only [toAdd_ofAdd] at hconj
            rw [← hconj]
            exact Λ.mul_mem (Λ.mul_mem γ.1.2 hv₀L) (Λ.inv_mem γ.1.2)
          · exact le_of_eq (R.1.norm_map v₀)⟩
      have heval_inj : Function.Injective eval := by
        intro R₁ R₂ hR
        have hv : R₁.1 v₀ = R₂.1 v₀ := congrArg Subtype.val hR
        rcases R₁.2 with ⟨γ₁, hγ₁⟩
        rcases R₂.2 with ⟨γ₂, hγ₂⟩
        have hdet : linearIsometryEquivDetHom (R₂.1⁻¹ * R₁.1) = 1 := by
          rw [map_mul, map_inv, ← hγ₁, ← hγ₂, hρp_det γ₁, hρp_det γ₂, inv_one, mul_one]
        have hfix : (R₂.1⁻¹ * R₁.1) v₀ = v₀ := by
          change R₂.1.symm (R₁.1 v₀) = v₀
          rw [hv, LinearIsometryEquiv.symm_apply_apply]
        have h1 : R₂.1⁻¹ * R₁.1 = 1 := rotation_twoDim_eq_one_of_apply_eq _ hdet hv₀ne hfix
        exact Subtype.ext (eq_of_inv_mul_eq_one h1).symm
      have : Finite S := hSfin.to_subtype
      exact Finite.of_injective eval heval_inj
  let φ := isomLinearPartHom.comp Λ.subtype
  let H : Subgroup φ.range := ρp.range.subgroupOf φ.range
  have : H.FiniteIndex := by
    have : Finite (Λ ⧸ Λp) := Subgroup.finite_quotient_of_finiteIndex
    let q : (Λ ⧸ Λp) → φ.range ⧸ H :=
      Quotient.lift (fun γ : Λ => QuotientGroup.mk (⟨φ γ, ⟨γ, rfl⟩⟩ : φ.range)) (by
        intro γ₁ γ₂ h
        have h' : γ₁⁻¹ * γ₂ ∈ Λp := QuotientGroup.leftRel_apply.mp h
        rw [QuotientGroup.eq]
        change ((⟨φ γ₁, ⟨γ₁, rfl⟩⟩ : φ.range)⁻¹ * ⟨φ γ₂, ⟨γ₂, rfl⟩⟩ : φ.range).1 ∈ ρp.range
        have hmul : ((⟨φ γ₁, ⟨γ₁, rfl⟩⟩ : φ.range)⁻¹ * ⟨φ γ₂, ⟨γ₂, rfl⟩⟩ : φ.range).1 =
            φ (γ₁⁻¹ * γ₂) := by
          simp [map_mul, map_inv]
        rw [hmul]
        exact ⟨⟨γ₁⁻¹ * γ₂, h'⟩, rfl⟩)
    have hq_surj : Function.Surjective q := by
      intro c
      refine Quotient.inductionOn' c (fun x => ?_)
      rcases x with ⟨A, γ, hγ⟩
      refine ⟨QuotientGroup.mk γ, ?_⟩
      change QuotientGroup.mk (⟨φ γ, ⟨γ, rfl⟩⟩ : φ.range) =
        QuotientGroup.mk (⟨A, ⟨γ, hγ⟩⟩ : φ.range)
      congr 1
      exact Subtype.ext hγ
    have : Finite (φ.range ⧸ H) := Finite.of_surjective q hq_surj
    exact Subgroup.finiteIndex_of_finite_quotient
  let embH : H → ρp.range := fun x => ⟨x.1.1, x.2⟩
  have hembH : Function.Injective embH := by
    intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : ρp.range → (E2 ≃ₗᵢ[ℝ] E2)) hab))
  have : Finite H := Finite.of_injective embH hembH
  exact finite_of_finite_subgroup_and_finiteIndex H

/-- For every properly discontinuous subgroup `Λ ≤ TauCeti.Isom 𝓘(ℝ, ℝ²) ℝ²`, the normal
translation subgroup `T(Λ)` has finite index in `Λ`. -/
theorem finiteIndex_isomTranslationSubgroup_twoDim
    (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
    [ProperlyDiscontinuousSMul Λ (EuclideanSpace ℝ (Fin 2))] :
    (isomTranslationSubgroup Λ).FiniteIndex := by
  have : Finite (isomLinearPartHom.comp Λ.subtype).range := finite_pointGroup_twoDim Λ
  exact Subgroup.finiteIndex_ker (isomLinearPartHom.comp Λ.subtype)

/-- **Two-dimensional Bieberbach trichotomy**: every properly discontinuous subgroup
`Λ ≤ TauCeti.Isom 𝓘(ℝ, ℝ²) ℝ²` is either finite, or contains a finite-index normal subgroup
isomorphic to `Multiplicative ℤ`, or contains a finite-index normal subgroup isomorphic to
`Multiplicative (ℤ × ℤ)`. -/
theorem bieberbach_twoDim_trichotomy
    (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
    [ProperlyDiscontinuousSMul Λ (EuclideanSpace ℝ (Fin 2))] :
    Finite Λ ∨
      (∃ H : Subgroup Λ, H.Normal ∧ H.FiniteIndex ∧ Nonempty (H ≃* Multiplicative ℤ)) ∨
      (∃ H : Subgroup Λ, H.Normal ∧ H.FiniteIndex ∧ Nonempty (H ≃* Multiplicative (ℤ × ℤ))) := by
  have : (isomTranslationSubgroup Λ).FiniteIndex := finiteIndex_isomTranslationSubgroup_twoDim Λ
  have hrle :
      Module.finrank ℝ (Submodule.span ℝ (isomTranslationAddSubgroup Λ :
        Set (EuclideanSpace ℝ (Fin 2)))) ≤ 2 := by
    simpa [finrank_euclideanSpace_fin] using (isomTranslationSubgroup_mulEquiv_fin Λ).1
  have hcases :
      Module.finrank ℝ (Submodule.span ℝ (isomTranslationAddSubgroup Λ :
        Set (EuclideanSpace ℝ (Fin 2)))) = 0 ∨
      Module.finrank ℝ (Submodule.span ℝ (isomTranslationAddSubgroup Λ :
        Set (EuclideanSpace ℝ (Fin 2)))) = 1 ∨
      Module.finrank ℝ (Submodule.span ℝ (isomTranslationAddSubgroup Λ :
        Set (EuclideanSpace ℝ (Fin 2)))) = 2 := by
    omega
  rcases hcases with h0 | h1 | h2
  · exact Or.inl (finite_of_finrank_translation_eq_zero Λ h0)
  · exact Or.inr (Or.inl ⟨isomTranslationSubgroup Λ, (isomLinearPartHom.comp Λ.subtype).normal_ker,
      inferInstance, mulEquiv_int_of_finrank_eq_one Λ h1⟩)
  · exact Or.inr (Or.inr ⟨isomTranslationSubgroup Λ, (isomLinearPartHom.comp Λ.subtype).normal_ker,
      inferInstance, mulEquiv_int_prod_of_finrank_eq_two Λ h2⟩)

/-- **Two-dimensional cocompact Bieberbach theorem**: every properly discontinuous cocompact
subgroup `Λ ≤ TauCeti.Isom 𝓘(ℝ, ℝ²) ℝ²` contains a finite-index normal subgroup isomorphic to
`Multiplicative (ℤ × ℤ)`. -/
theorem bieberbach_twoDim_cocompact
    (Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
    [ProperlyDiscontinuousSMul Λ (EuclideanSpace ℝ (Fin 2))]
    [CompactSpace (MulAction.orbitRel.Quotient Λ (EuclideanSpace ℝ (Fin 2)))] :
    ∃ H : Subgroup Λ, H.Normal ∧ H.FiniteIndex ∧ Nonempty (H ≃* Multiplicative (ℤ × ℤ)) := by
  have : (isomTranslationSubgroup Λ).FiniteIndex := finiteIndex_isomTranslationSubgroup_twoDim Λ
  have htop := span_isomTranslationAddSubgroup_eq_top_of_compact_quotient Λ
  have h2 :
      Module.finrank ℝ (Submodule.span ℝ (isomTranslationAddSubgroup Λ :
        Set (EuclideanSpace ℝ (Fin 2)))) = 2 := by
    rw [htop, finrank_top]
    simp
  exact ⟨isomTranslationSubgroup Λ, (isomLinearPartHom.comp Λ.subtype).normal_ker,
    inferInstance, mulEquiv_int_prod_of_finrank_eq_two Λ h2⟩

end TwoDim

/-! ### Section 5: Non-Vacuity Witnesses -/

section NonVacuity

private lemma properlyDiscontinuous_bot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ProperlyDiscontinuousSMul (⊥ : Subgroup (TauCeti.Isom 𝓘(ℝ, E) E)) E where
  finite_disjoint_inter_image _ _ := Set.toFinite _

/-- Non-vacuity witness for the finite branch of `bieberbach_oneDim_dichotomy`. -/
example :
    ∃ Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, ℝ) ℝ),
      ProperlyDiscontinuousSMul Λ ℝ ∧ Finite Λ :=
  ⟨⊥, properlyDiscontinuous_bot, inferInstance⟩

private noncomputable def intTranslationSubgroup1D : Subgroup (TauCeti.Isom 𝓘(ℝ, ℝ) ℝ) where
  carrier := {Φ | ∃ n : ℤ, Φ = isomTranslationHom (Multiplicative.ofAdd (n : ℝ))}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    refine ⟨m + n, ?_⟩
    rw [← map_mul]
    congr 1
    apply Multiplicative.toAdd.injective
    simp
  inv_mem' := by
    rintro _ ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    rw [← map_inv]
    congr 1
    apply Multiplicative.toAdd.injective
    simp

private lemma properlyDiscontinuous_intTranslation1D :
    ProperlyDiscontinuousSMul intTranslationSubgroup1D ℝ := by
  constructor
  intro K L hK hL
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨S, hLS⟩ := hL.isBounded.subset_closedBall (0 : ℝ)
  let I : Set ℤ := Set.Icc (⌈-(R + S)⌉) (⌊R + S⌋)
  have hIfin : I.Finite := Set.finite_Icc _ _
  let mkElem : ℤ → intTranslationSubgroup1D := fun n =>
    ⟨isomTranslationHom (Multiplicative.ofAdd (n : ℝ)), n, rfl⟩
  have hsub : {γ : intTranslationSubgroup1D | ((fun x => γ • x) '' K ∩ L).Nonempty} ⊆
      mkElem '' I := by
    rintro ⟨Φ, n, rfl⟩ ⟨y, ⟨x, hxK, hxy⟩, hyL⟩
    have hxy' : (n : ℝ) + x = y := by
      have : isomTranslationHom (Multiplicative.ofAdd (n : ℝ)) x = y := hxy
      simpa [isomTranslationHom_apply] using this
    have hxB : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hKR hxK
    have hyB : |y| ≤ S := by simpa [Metric.mem_closedBall, Real.dist_eq] using hLS hyL
    have hn_abs : |(n : ℝ)| ≤ R + S := by
      have h1 : (n : ℝ) = y - x := by linarith
      rw [h1]
      calc |y - x| ≤ |y| + |x| := abs_sub y x
        _ ≤ S + R := add_le_add hyB hxB
        _ = R + S := add_comm S R
    exact ⟨n, ⟨Int.ceil_le.mpr (by linarith [neg_abs_le (n : ℝ)]),
      Int.le_floor.mpr (by linarith [le_abs_self (n : ℝ)])⟩, rfl⟩
  exact (hIfin.image mkElem).subset hsub

private lemma compact_quotient_intTranslation1D :
    CompactSpace (MulAction.orbitRel.Quotient intTranslationSubgroup1D ℝ) := by
  let q : ℝ → MulAction.orbitRel.Quotient intTranslationSubgroup1D ℝ := Quotient.mk''
  have hsurj : q '' Set.Icc (0 : ℝ) 1 = Set.univ := by
    ext z
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    refine Quotient.inductionOn' z (fun x => ?_)
    refine ⟨Int.fract x, ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩, ?_⟩
    apply Quotient.sound
    refine ⟨⟨isomTranslationHom (Multiplicative.ofAdd ((-(⌊x⌋) : ℤ) : ℝ)), -⌊x⌋, rfl⟩, ?_⟩
    change isomTranslationHom (Multiplicative.ofAdd ((-(⌊x⌋) : ℤ) : ℝ)) x = Int.fract x
    rw [isomTranslationHom_apply, toAdd_ofAdd, Int.fract]
    push_cast
    ring
  rw [← isCompact_univ_iff, ← hsurj]
  exact isCompact_Icc.image continuous_quot_mk

/-- Non-vacuity witness for `bieberbach_oneDim_cocompact`: the integer translation group
`ℤ ≤ TauCeti.Isom 𝓘(ℝ, ℝ) ℝ` is properly discontinuous and cocompact. -/
example :
    ∃ Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, ℝ) ℝ),
      ProperlyDiscontinuousSMul Λ ℝ ∧
      CompactSpace (MulAction.orbitRel.Quotient Λ ℝ) :=
  ⟨intTranslationSubgroup1D, properlyDiscontinuous_intTranslation1D,
    compact_quotient_intTranslation1D⟩

private noncomputable def intVec2D (m n : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]

private noncomputable def intLatticeSubgroup2D :
    Subgroup (TauCeti.Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) where
  carrier := {Φ | ∃ m n : ℤ, Φ = isomTranslationHom (Multiplicative.ofAdd (intVec2D m n))}
  one_mem' := ⟨0, 0, by
    have h0 : intVec2D 0 0 = 0 := by ext i; fin_cases i <;> simp [intVec2D]
    rw [h0]
    exact (map_one isomTranslationHom).symm⟩
  mul_mem' := by
    rintro _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
    refine ⟨m₁ + m₂, n₁ + n₂, ?_⟩
    rw [← map_mul]
    congr 1
    apply Multiplicative.toAdd.injective
    ext i
    fin_cases i <;> simp [intVec2D]
  inv_mem' := by
    rintro _ ⟨m, n, rfl⟩
    refine ⟨-m, -n, ?_⟩
    rw [← map_inv]
    congr 1
    apply Multiplicative.toAdd.injective
    ext i
    fin_cases i <;> simp [intVec2D]

private lemma properlyDiscontinuous_intLattice2D :
    ProperlyDiscontinuousSMul intLatticeSubgroup2D (EuclideanSpace ℝ (Fin 2)) := by
  constructor
  intro K L hK hL
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  obtain ⟨S, hLS⟩ := hL.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let I : Set ℤ := Set.Icc (⌈-(R + S)⌉) (⌊R + S⌋)
  have hPfin : (I ×ˢ I).Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  let mkElem : ℤ × ℤ → intLatticeSubgroup2D := fun p =>
    ⟨isomTranslationHom (Multiplicative.ofAdd (intVec2D p.1 p.2)), p.1, p.2, rfl⟩
  have hsub : {γ : intLatticeSubgroup2D | ((fun x => γ • x) '' K ∩ L).Nonempty} ⊆
      mkElem '' (I ×ˢ I) := by
    rintro ⟨Φ, m, n, rfl⟩ ⟨y, ⟨x, hxK, hxy⟩, hyL⟩
    have hxy' : intVec2D m n + x = y := by
      have : isomTranslationHom (Multiplicative.ofAdd (intVec2D m n)) x = y := hxy
      simpa [isomTranslationHom_apply] using this
    have hxB : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hxK
    have hyB : ‖y‖ ≤ S := by simpa [Metric.mem_closedBall, dist_zero_right] using hLS hyL
    have hnorm : ‖intVec2D m n‖ ≤ R + S := by
      have h1 : intVec2D m n = y - x := eq_sub_of_add_eq hxy'
      rw [h1]
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
        _ ≤ S + R := add_le_add hyB hxB
        _ = R + S := add_comm S R
    have hm_abs : |(m : ℝ)| ≤ R + S := by
      have h0 := PiLp.norm_apply_le (intVec2D m n) (0 : Fin 2)
      simpa [intVec2D, Real.norm_eq_abs] using le_trans h0 hnorm
    have hn_abs : |(n : ℝ)| ≤ R + S := by
      have h1 := PiLp.norm_apply_le (intVec2D m n) (1 : Fin 2)
      simpa [intVec2D, Real.norm_eq_abs] using le_trans h1 hnorm
    refine ⟨(m, n), ⟨⟨Int.ceil_le.mpr (by linarith [neg_abs_le (m : ℝ)]),
      Int.le_floor.mpr (by linarith [le_abs_self (m : ℝ)])⟩,
      ⟨Int.ceil_le.mpr (by linarith [neg_abs_le (n : ℝ)]),
      Int.le_floor.mpr (by linarith [le_abs_self (n : ℝ)])⟩⟩, rfl⟩
  exact (hPfin.image mkElem).subset hsub

private lemma compact_quotient_intLattice2D :
    CompactSpace (MulAction.orbitRel.Quotient intLatticeSubgroup2D (EuclideanSpace ℝ (Fin 2))) := by
  let box : Set (EuclideanSpace ℝ (Fin 2)) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm '' Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)
  have hbox : IsCompact box :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).image
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))
  let q : EuclideanSpace ℝ (Fin 2) →
      MulAction.orbitRel.Quotient intLatticeSubgroup2D (EuclideanSpace ℝ (Fin 2)) := Quotient.mk''
  have hsurj : q '' box = Set.univ := by
    ext z
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    refine Quotient.inductionOn' z (fun x => ?_)
    let y : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![Int.fract (x.ofLp 0), Int.fract (x.ofLp 1)]
    refine ⟨y, ⟨![Int.fract (x.ofLp 0), Int.fract (x.ofLp 1)], ?_, rfl⟩, ?_⟩
    · intro i _
      fin_cases i
      · exact ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩
      · exact ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩
    · apply Quotient.sound
      refine ⟨⟨isomTranslationHom (Multiplicative.ofAdd
        (intVec2D (-⌊x.ofLp 0⌋) (-⌊x.ofLp 1⌋))), -⌊x.ofLp 0⌋, -⌊x.ofLp 1⌋, rfl⟩, ?_⟩
      change isomTranslationHom (Multiplicative.ofAdd
        (intVec2D (-⌊x.ofLp 0⌋) (-⌊x.ofLp 1⌋))) x = y
      rw [isomTranslationHom_apply, toAdd_ofAdd]
      ext i
      fin_cases i
      · change ((-⌊x.ofLp 0⌋ : ℤ) : ℝ) + x.ofLp 0 = Int.fract (x.ofLp 0)
        rw [Int.fract]; push_cast; ring
      · change ((-⌊x.ofLp 1⌋ : ℤ) : ℝ) + x.ofLp 1 = Int.fract (x.ofLp 1)
        rw [Int.fract]; push_cast; ring
  rw [← isCompact_univ_iff, ← hsurj]
  exact hbox.image continuous_quot_mk

/-- Non-vacuity witness for `bieberbach_twoDim_cocompact`: the planar integer lattice
`ℤ² ≤ TauCeti.Isom 𝓘(ℝ, ℝ²) ℝ²` is properly discontinuous and cocompact. -/
example :
    ∃ Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      ProperlyDiscontinuousSMul Λ (EuclideanSpace ℝ (Fin 2)) ∧
      CompactSpace (MulAction.orbitRel.Quotient Λ (EuclideanSpace ℝ (Fin 2))) :=
  ⟨intLatticeSubgroup2D, properlyDiscontinuous_intLattice2D, compact_quotient_intLattice2D⟩

end NonVacuity

end PaperLib.Euclidean
