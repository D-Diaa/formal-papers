/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm

/-!
# Algebraic $\mathrm{SU}(3)$-Structures and Standard Coordinate Exterior Algebra

Pointwise multilinear algebra of $\mathrm{SU}(3)$-structures on real seminormed spaces, a
reusable exterior-algebra and diagonal-scaling engine on `EuclideanSpace ℝ (Fin n)`, and the
standard $\mathrm{SU}(3)$-structure on `EuclideanSpace ℝ (Fin 6)` with compatibility, Gram norms,
type $(1, 1)$ and primitive $2$-form submodules, dimension counts, and non-vacuity witnesses.

## Main declarations

* `SpecialHolonomy.IsSU3Compatible`: algebraic compatibility of a triple `(ω, Ωp, Ωm)`
  (`ω ∧ Ωp = 0`, `ω ∧ Ωm = 0`, `(2 / 3) • ((ω ∧ ω) ∧ ω) = Ωp ∧ Ωm`), with pullback, scaling,
  and $\mathrm{U}(1)$ phase-rotation invariance.
* `SpecialHolonomy.IsTypeOneOne`, `SpecialHolonomy.IsPrimitiveTwoForm`,
  `SpecialHolonomy.typeOneOneSubmodule`, `SpecialHolonomy.primitiveTwoSubmodule`,
  `SpecialHolonomy.primitiveOneOneSubmodule`: type $(1, 1)$ and primitive $2$-forms
  $[\Lambda^{1,1}_0]$.
* `SpecialHolonomy.su3E`, `SpecialHolonomy.su3Vec`, `SpecialHolonomy.su3Form`,
  `SpecialHolonomy.diagCLM`, `SpecialHolonomy.diagCLE`, `SpecialHolonomy.scaledHodgeStar`:
  coordinate basis $k$-forms, Euclidean Hodge star evaluation, and diagonal metric-scaling
  operators on `EuclideanSpace ℝ (Fin n)`.
* `SpecialHolonomy.su3StdOrientation`, `SpecialHolonomy.stdSU3Omega`,
  `SpecialHolonomy.stdSU3PsiPlus`, `SpecialHolonomy.stdSU3PsiMinus`,
  `SpecialHolonomy.stdSU3ComplexJ`: the standard $\mathrm{SU}(3)$-structure on
  `EuclideanSpace ℝ (Fin 6)`, with compatibility, Gram norms (`3`, `4`, `4`), orthogonality,
  and submodule dimensions (`9`, `14`, `8`).
* `SpecialHolonomy.stdPrimitiveOneOneWitness`, `SpecialHolonomy.stdNonTypeOneOneWitness`:
  positive and negative witnesses on `EuclideanSpace ℝ (Fin 6)`.
-/

public section

noncomputable section

open Module exteriorPower TauCeti
open scoped RealInnerProductSpace EuclideanSpace

namespace SpecialHolonomy

/-! ### Wedge-algebra and pullback helpers -/

section WedgeHelpers

variable {V W U : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W] [SeminormedAddCommGroup U] [NormedSpace ℝ U]

/-- Pullback along a continuous linear map is additive in the alternating form. -/
@[simp] theorem su3_comp_add {k : ℕ} (f g : V [⋀^Fin k]→L[ℝ] ℝ) (L : W →L[ℝ] V) :
    (f + g).compContinuousLinearMap L =
      f.compContinuousLinearMap L + g.compContinuousLinearMap L := by ext v; rfl

/-- Pullback along a continuous linear map preserves subtraction of alternating forms. -/
@[simp] theorem su3_comp_sub {k : ℕ} (f g : V [⋀^Fin k]→L[ℝ] ℝ) (L : W →L[ℝ] V) :
    (f - g).compContinuousLinearMap L =
      f.compContinuousLinearMap L - g.compContinuousLinearMap L := by ext v; rfl

/-- Pullback along a continuous linear map commutes with real scalar multiplication. -/
@[simp] theorem su3_comp_smul {k : ℕ} (c : ℝ) (f : V [⋀^Fin k]→L[ℝ] ℝ) (L : W →L[ℝ] V) :
    (c • f).compContinuousLinearMap L = c • f.compContinuousLinearMap L := by ext v; rfl

/-- Pullback of alternating forms is contravariantly functorial under composition. -/
@[simp] theorem su3_comp_comp {k : ℕ} (f : V [⋀^Fin k]→L[ℝ] ℝ) (L : W →L[ℝ] V) (M : U →L[ℝ] W) :
    (f.compContinuousLinearMap L).compContinuousLinearMap M =
      f.compContinuousLinearMap (L.comp M) := by ext v; rfl

/-- Pullback along the identity continuous linear map leaves an alternating form unchanged. -/
@[simp] theorem su3_comp_id {k : ℕ} (f : V [⋀^Fin k]→L[ℝ] ℝ) :
    f.compContinuousLinearMap (ContinuousLinearMap.id ℝ V) = f := by ext v; rfl

/-- The wedge product pulls negation out of its left factor. -/
@[simp] theorem su3_wedge_neg_left {k l : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℝ) (ψ : V [⋀^Fin l]→L[ℝ] ℝ) :
    (-φ).wedge ψ = -φ.wedge ψ := by
  rw [← neg_one_smul ℝ φ, ContinuousAlternatingMap.wedge_smul_left, neg_one_smul ℝ]

/-- The wedge product pulls negation out of its right factor. -/
@[simp] theorem su3_wedge_neg_right {k l : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℝ) (ψ : V [⋀^Fin l]→L[ℝ] ℝ) :
    φ.wedge (-ψ) = -φ.wedge ψ := by
  rw [← neg_one_smul ℝ ψ, ContinuousAlternatingMap.wedge_smul_right, neg_one_smul ℝ]

/-- The wedge product distributes over subtraction in its left factor. -/
@[simp] theorem su3_wedge_sub_left {k l : ℕ} (φ φ' : V [⋀^Fin k]→L[ℝ] ℝ)
    (ψ : V [⋀^Fin l]→L[ℝ] ℝ) : (φ - φ').wedge ψ = φ.wedge ψ - φ'.wedge ψ := by
  rw [sub_eq_add_neg, ContinuousAlternatingMap.wedge_add_left, su3_wedge_neg_left,
    ← sub_eq_add_neg]

/-- The wedge product distributes over subtraction in its right factor. -/
@[simp] theorem su3_wedge_sub_right {k l : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℝ)
    (ψ ψ' : V [⋀^Fin l]→L[ℝ] ℝ) : φ.wedge (ψ - ψ') = φ.wedge ψ - φ.wedge ψ' := by
  rw [sub_eq_add_neg, ContinuousAlternatingMap.wedge_add_right, su3_wedge_neg_right,
    ← sub_eq_add_neg]

/-- Wedging with zero on the left gives zero. -/
@[simp] theorem su3_wedge_zero_left {k l : ℕ} (ψ : V [⋀^Fin l]→L[ℝ] ℝ) :
    (0 : V [⋀^Fin k]→L[ℝ] ℝ).wedge ψ = 0 := by
  rw [← zero_smul ℝ (0 : V [⋀^Fin k]→L[ℝ] ℝ), ContinuousAlternatingMap.wedge_smul_left, zero_smul]

/-- Wedging with zero on the right gives zero. -/
@[simp] theorem su3_wedge_zero_right {k l : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℝ) :
    φ.wedge (0 : V [⋀^Fin l]→L[ℝ] ℝ) = 0 := by
  rw [← zero_smul ℝ (0 : V [⋀^Fin l]→L[ℝ] ℝ), ContinuousAlternatingMap.wedge_smul_right,
    zero_smul]

/-- Graded anti-commutativity of the wedge product of two `3`-forms: `α ∧ β = -(β ∧ α)`. -/
theorem su3_wedge_comm_3_3 (α β : V [⋀^Fin 3]→L[ℝ] ℝ) : α.wedge β = -(β.wedge α) := by
  ext v; have h := ContinuousAlternatingMap.wedge_comm α β v
  rw [show v ∘ Fin.cast (Nat.add_comm 3 3) = v from rfl] at h
  rw [h, ContinuousAlternatingMap.neg_apply, smul_eq_mul]; norm_num

/-- Graded anti-commutativity of the wedge product of two `1`-forms: `α ∧ β = -(β ∧ α)`. -/
theorem su3_wedge_comm_1_1 (α β : V [⋀^Fin 1]→L[ℝ] ℝ) : α.wedge β = -(β.wedge α) := by
  ext v; have h := ContinuousAlternatingMap.wedge_comm α β v
  rw [show v ∘ Fin.cast (Nat.add_comm 1 1) = v from rfl] at h
  rw [h, ContinuousAlternatingMap.neg_apply, smul_eq_mul]; norm_num

/-- Graded commutativity of the wedge product of two `2`-forms: `α ∧ β = β ∧ α`. -/
theorem su3_wedge_comm_2_2 (α β : V [⋀^Fin 2]→L[ℝ] ℝ) : α.wedge β = β.wedge α := by
  ext v; have h := ContinuousAlternatingMap.wedge_comm α β v
  rw [show v ∘ Fin.cast (Nat.add_comm 2 2) = v from rfl] at h
  rw [h, smul_eq_mul]; norm_num

/-- Graded anti-commutativity of a `3`-form wedged with a `1`-form: `α ∧ β = -(β ∧ α)`. -/
theorem su3_wedge_comm_3_1 (α : V [⋀^Fin 3]→L[ℝ] ℝ) (β : V [⋀^Fin 1]→L[ℝ] ℝ) :
    α.wedge β = -(β.wedge α) := by
  ext v; have h := ContinuousAlternatingMap.wedge_comm α β v
  rw [show v ∘ Fin.cast (Nat.add_comm 1 3) = v from by ext i; rfl] at h
  rw [h, ContinuousAlternatingMap.neg_apply, smul_eq_mul]; norm_num

/-- Graded commutativity of a `2`-form wedged with a `1`-form: `α ∧ β = β ∧ α`. -/
theorem su3_wedge_comm_2_1 (α : V [⋀^Fin 2]→L[ℝ] ℝ) (β : V [⋀^Fin 1]→L[ℝ] ℝ) :
    α.wedge β = β.wedge α := by
  ext v; have h := ContinuousAlternatingMap.wedge_comm α β v
  rw [show v ∘ Fin.cast (Nat.add_comm 1 2) = v from by ext i; rfl] at h
  rw [h, smul_eq_mul]; norm_num

/-- The wedge square of any `3`-form vanishes. -/
@[simp] theorem su3_wedge_self_three (α : V [⋀^Fin 3]→L[ℝ] ℝ) : α.wedge α = 0 := by
  ext v; have h := DFunLike.congr_fun (su3_wedge_comm_3_3 α α) v
  rw [ContinuousAlternatingMap.neg_apply] at h; change (α.wedge α) v = 0; linarith

/-- The wedge square of any `1`-form vanishes. -/
@[simp] theorem su3_wedge_self_one (α : V [⋀^Fin 1]→L[ℝ] ℝ) : α.wedge α = 0 := by
  ext v; have h := DFunLike.congr_fun (su3_wedge_comm_1_1 α α) v
  rw [ContinuousAlternatingMap.neg_apply] at h; change (α.wedge α) v = 0; linarith

/-- The wedge square of any decomposable `2`-form `α ∧ β` vanishes. -/
@[simp] theorem su3_wedge_one_wedge_one_self (α β : V [⋀^Fin 1]→L[ℝ] ℝ) :
    (α.wedge β).wedge (α.wedge β) = 0 := by
  have a1 : (α.wedge β).wedge (α.wedge β) = α.wedge (β.wedge (α.wedge β)) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc α β (α.wedge β) v
  have a2 : (β.wedge α).wedge β = β.wedge (α.wedge β) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc β α β v
  have a3 : (α.wedge β).wedge β = α.wedge (β.wedge β) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc α β β v
  rw [a1, ← a2, su3_wedge_comm_1_1 β α, su3_wedge_neg_left, a3, su3_wedge_self_one β,
    su3_wedge_zero_right, neg_zero, su3_wedge_zero_right]

end WedgeHelpers

/-! ### 1. Algebraic $\mathrm{SU}(3)$-structure compatibility -/

section GeneralSU3

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Algebraic compatibility of an $\mathrm{SU}(3)$-structure triple `(ω, Ωp, Ωm)` on a real
seminormed space `V`: `ω ∧ Ωp = 0`, `ω ∧ Ωm = 0`, and `(2 / 3) • ((ω ∧ ω) ∧ ω) = Ωp ∧ Ωm`.
Both `2 + 2 + 2` and `3 + 3` reduce definitionally to `6`. -/
def IsSU3Compatible (ω : V [⋀^Fin 2]→L[ℝ] ℝ) (Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ) : Prop :=
  ω.wedge Ωp = 0 ∧ ω.wedge Ωm = 0 ∧ (2 / 3 : ℝ) • ((ω.wedge ω).wedge ω) = Ωp.wedge Ωm

theorem isSU3Compatible_def (ω : V [⋀^Fin 2]→L[ℝ] ℝ) (Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ) :
    IsSU3Compatible ω Ωp Ωm =
      (ω.wedge Ωp = 0 ∧ ω.wedge Ωm = 0 ∧ (2 / 3 : ℝ) • ((ω.wedge ω).wedge ω) = Ωp.wedge Ωm) := by
  rfl

@[simp, grind =]
theorem isSU3Compatible_iff (ω : V [⋀^Fin 2]→L[ℝ] ℝ) (Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ) :
    IsSU3Compatible ω Ωp Ωm ↔
      ω.wedge Ωp = 0 ∧ ω.wedge Ωm = 0 ∧ (2 / 3 : ℝ) • ((ω.wedge ω).wedge ω) = Ωp.wedge Ωm := by
  rfl

/-- First compatibility equation `ω ∧ Ωp = 0`. -/
theorem IsSU3Compatible.wedge_pos {ω : V [⋀^Fin 2]→L[ℝ] ℝ} {Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ}
    (h : IsSU3Compatible ω Ωp Ωm) : ω.wedge Ωp = 0 := h.1

/-- Second compatibility equation `ω ∧ Ωm = 0`. -/
theorem IsSU3Compatible.wedge_neg {ω : V [⋀^Fin 2]→L[ℝ] ℝ} {Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ}
    (h : IsSU3Compatible ω Ωp Ωm) : ω.wedge Ωm = 0 := h.2.1

/-- Third compatibility (volume-normalization) equation `(2 / 3) • ((ω ∧ ω) ∧ ω) = Ωp ∧ Ωm`. -/
theorem IsSU3Compatible.volume_eq {ω : V [⋀^Fin 2]→L[ℝ] ℝ} {Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ}
    (h : IsSU3Compatible ω Ωp Ωm) : (2 / 3 : ℝ) • ((ω.wedge ω).wedge ω) = Ωp.wedge Ωm := h.2.2

/-- The zero triple satisfies `IsSU3Compatible`. -/
theorem isSU3Compatible_zero : IsSU3Compatible (0 : V [⋀^Fin 2]→L[ℝ] ℝ) 0 0 := by simp

/-- Pullback along any continuous linear map preserves `IsSU3Compatible`. -/
theorem IsSU3Compatible.compContinuousLinearMap {W : Type*} [SeminormedAddCommGroup W]
    [NormedSpace ℝ W] (f : W →L[ℝ] V) {ω : V [⋀^Fin 2]→L[ℝ] ℝ} {Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ}
    (h : IsSU3Compatible ω Ωp Ωm) :
    IsSU3Compatible (ω.compContinuousLinearMap f) (Ωp.compContinuousLinearMap f)
      (Ωm.compContinuousLinearMap f) := by
  rw [isSU3Compatible_iff] at h ⊢
  exact ⟨by rw [ContinuousAlternatingMap.wedge_compContinuousLinearMap, h.1]; rfl,
    by rw [ContinuousAlternatingMap.wedge_compContinuousLinearMap, h.2.1]; rfl,
    by rw [ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      ContinuousAlternatingMap.wedge_compContinuousLinearMap, ← su3_comp_smul, h.2.2]⟩

/-- Homothety invariance of `IsSU3Compatible`: scaling `(ω, Ωp, Ωm)` by `(c², c³, c³)` preserves
compatibility for every real scalar `c`. -/
theorem IsSU3Compatible.smul (c : ℝ) {ω : V [⋀^Fin 2]→L[ℝ] ℝ} {Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ}
    (h : IsSU3Compatible ω Ωp Ωm) :
    IsSU3Compatible ((c ^ 2) • ω) ((c ^ 3) • Ωp) ((c ^ 3) • Ωm) := by
  rw [isSU3Compatible_iff] at h ⊢
  refine ⟨by simp [h.1], by simp [h.2.1], ?_⟩
  simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right,
    smul_smul]
  rw [show (2 / 3 : ℝ) * (c ^ 2 * (c ^ 2 * c ^ 2)) = (c ^ 3 * c ^ 3) * (2 / 3) by ring,
    ← smul_smul, h.2.2]

/-- Scaling by a nonzero `c` is an equivalence for `IsSU3Compatible`. -/
theorem isSU3Compatible_smul_iff {c : ℝ} (hc : c ≠ 0) (ω : V [⋀^Fin 2]→L[ℝ] ℝ)
    (Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ) :
    IsSU3Compatible ((c ^ 2) • ω) ((c ^ 3) • Ωp) ((c ^ 3) • Ωm) ↔ IsSU3Compatible ω Ωp Ωm := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul c⟩
  have h' := h.smul c⁻¹
  have hc2 : (c⁻¹) ^ 2 * c ^ 2 = 1 := by field_simp
  have hc3 : (c⁻¹) ^ 3 * c ^ 3 = 1 := by field_simp
  rwa [smul_smul, smul_smul, smul_smul, hc2, hc3, one_smul, one_smul, one_smul] at h'

/-- `U(1)` phase-rotation invariance of `IsSU3Compatible`: rotating `(Ωp, Ωm)` by angle `θ`
preserves all three compatibility equations. -/
theorem IsSU3Compatible.phaseRotate (θ : ℝ) {ω : V [⋀^Fin 2]→L[ℝ] ℝ}
    {Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ} (h : IsSU3Compatible ω Ωp Ωm) :
    IsSU3Compatible ω
      (Real.cos θ • Ωp - Real.sin θ • Ωm) (Real.sin θ • Ωp + Real.cos θ • Ωm) := by
  rw [isSU3Compatible_iff] at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [su3_wedge_sub_right, ContinuousAlternatingMap.wedge_smul_right,
      ContinuousAlternatingMap.wedge_smul_right, h.1, h.2.1, smul_zero, smul_zero, sub_self]
  · rw [ContinuousAlternatingMap.wedge_add_right, ContinuousAlternatingMap.wedge_smul_right,
      ContinuousAlternatingMap.wedge_smul_right, h.1, h.2.1, smul_zero, smul_zero, add_zero]
  · rw [su3_wedge_sub_left, ContinuousAlternatingMap.wedge_add_right,
      ContinuousAlternatingMap.wedge_add_right]
    simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right,
      smul_smul, su3_wedge_self_three Ωp, su3_wedge_self_three Ωm, su3_wedge_comm_3_3 Ωm Ωp,
      smul_zero, zero_add, add_zero, smul_neg, sub_neg_eq_add]
    rw [← add_smul, show Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 by
      simpa [sq] using Real.cos_sq_add_sin_sq θ, one_smul, h.2.2]

/-- `U(1)` phase rotation is an equivalence for `IsSU3Compatible`. -/
theorem isSU3Compatible_phaseRotate_iff (θ : ℝ) (ω : V [⋀^Fin 2]→L[ℝ] ℝ)
    (Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ) :
    IsSU3Compatible ω (Real.cos θ • Ωp - Real.sin θ • Ωm)
      (Real.sin θ • Ωp + Real.cos θ • Ωm) ↔ IsSU3Compatible ω Ωp Ωm := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.phaseRotate θ⟩
  have hback := h.phaseRotate (-θ)
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h1 : Real.cos (-θ) • (Real.cos θ • Ωp - Real.sin θ • Ωm) -
      Real.sin (-θ) • (Real.sin θ • Ωp + Real.cos θ • Ωm) = Ωp := by
    ext v; simp only [Real.cos_neg, Real.sin_neg, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    linear_combination (Ωp v) * htrig
  have h2 : Real.sin (-θ) • (Real.cos θ • Ωp - Real.sin θ • Ωm) +
      Real.cos (-θ) • (Real.sin θ • Ωp + Real.cos θ • Ωm) = Ωm := by
    ext v; simp only [Real.cos_neg, Real.sin_neg, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    linear_combination (Ωm v) * htrig
  rwa [h1, h2] at hback

/-! ### 2. Type `(1, 1)` and primitive `2`-forms -/

/-- A `2`-form `α` has type `(1, 1)` with respect to an endomorphism `J` if
`α(J u, J v) = α(u, v)` for all `u, v`. -/
def IsTypeOneOne (J : V →ₗ[ℝ] V) (α : V [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ u v : V, α ![J u, J v] = α ![u, v]

theorem isTypeOneOne_def (J : V →ₗ[ℝ] V) (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    IsTypeOneOne J α = (∀ u v : V, α ![J u, J v] = α ![u, v]) := by rfl

@[simp, grind =]
theorem isTypeOneOne_iff (J : V →ₗ[ℝ] V) (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    IsTypeOneOne J α ↔ ∀ u v : V, α ![J u, J v] = α ![u, v] := by rfl

/-- A `2`-form `α` is primitive with respect to a `2`-form `ω` if `(α ∧ ω) ∧ ω = 0`. -/
def IsPrimitiveTwoForm (ω : V [⋀^Fin 2]→L[ℝ] ℝ) (α : V [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  (α.wedge ω).wedge ω = 0

theorem isPrimitiveTwoForm_def (ω : V [⋀^Fin 2]→L[ℝ] ℝ) (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    IsPrimitiveTwoForm ω α = ((α.wedge ω).wedge ω = 0) := by rfl

@[simp, grind =]
theorem isPrimitiveTwoForm_iff (ω : V [⋀^Fin 2]→L[ℝ] ℝ) (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    IsPrimitiveTwoForm ω α ↔ (α.wedge ω).wedge ω = 0 := by rfl

/-- The submodule of real `2`-forms of type `(1, 1)` with respect to `J`. -/
def typeOneOneSubmodule (J : V →ₗ[ℝ] V) : Submodule ℝ (V [⋀^Fin 2]→L[ℝ] ℝ) where
  carrier := {α | IsTypeOneOne J α}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' hα hβ u v := by simp only [ContinuousAlternatingMap.add_apply, hα u v, hβ u v]
  smul_mem' _ _ hα u v := by simp only [ContinuousAlternatingMap.smul_apply, hα u v]

@[simp, grind =]
theorem mem_typeOneOneSubmodule (J : V →ₗ[ℝ] V) (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    α ∈ typeOneOneSubmodule J ↔ IsTypeOneOne J α := by rfl

/-- The submodule of `ω`-primitive `2`-forms `{α | (α ∧ ω) ∧ ω = 0}`. -/
def primitiveTwoSubmodule (ω : V [⋀^Fin 2]→L[ℝ] ℝ) : Submodule ℝ (V [⋀^Fin 2]→L[ℝ] ℝ) where
  carrier := {α | IsPrimitiveTwoForm ω α}
  zero_mem' := by simp
  add_mem' hα hβ := by
    simp only [Set.mem_ofPred_eq, IsPrimitiveTwoForm] at hα hβ ⊢
    rw [ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_add_left,
      hα, hβ, add_zero]
  smul_mem' _ _ hα := by
    simp only [Set.mem_ofPred_eq, IsPrimitiveTwoForm] at hα ⊢
    rw [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_left,
      hα, smul_zero]

@[simp, grind =]
theorem mem_primitiveTwoSubmodule (ω : V [⋀^Fin 2]→L[ℝ] ℝ) (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    α ∈ primitiveTwoSubmodule ω ↔ IsPrimitiveTwoForm ω α := by rfl

/-- The submodule `[\Lambda^{1,1}_0]` of primitive `(1, 1)`-forms with respect to `(J, ω)`. -/
def primitiveOneOneSubmodule (J : V →ₗ[ℝ] V) (ω : V [⋀^Fin 2]→L[ℝ] ℝ) :
    Submodule ℝ (V [⋀^Fin 2]→L[ℝ] ℝ) :=
  typeOneOneSubmodule J ⊓ primitiveTwoSubmodule ω

theorem primitiveOneOneSubmodule_def (J : V →ₗ[ℝ] V) (ω : V [⋀^Fin 2]→L[ℝ] ℝ) :
    primitiveOneOneSubmodule J ω = typeOneOneSubmodule J ⊓ primitiveTwoSubmodule ω := by rfl

@[simp, grind =]
theorem mem_primitiveOneOneSubmodule (J : V →ₗ[ℝ] V) (ω : V [⋀^Fin 2]→L[ℝ] ℝ)
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    α ∈ primitiveOneOneSubmodule J ω ↔ IsTypeOneOne J α ∧ IsPrimitiveTwoForm ω α := by rfl

/-- A `2`-form `ω` with nonvanishing top power `(ω ∧ ω) ∧ ω ≠ 0` is never `ω`-primitive. -/
theorem not_isPrimitiveTwoForm_self {ω : V [⋀^Fin 2]→L[ℝ] ℝ}
    (hω : (ω.wedge ω).wedge ω ≠ 0) : ¬ IsPrimitiveTwoForm ω ω := hω

/-- In a nondegenerate `SU(3)`-compatible triple (`Ωp ∧ Ωm ≠ 0`), `ω` is not primitive. -/
theorem not_isPrimitiveTwoForm_self_of_isSU3Compatible {ω : V [⋀^Fin 2]→L[ℝ] ℝ}
    {Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ} (h : IsSU3Compatible ω Ωp Ωm) (hvol : Ωp.wedge Ωm ≠ 0) :
    ¬ IsPrimitiveTwoForm ω ω := fun hp ↦ hvol (by rw [← h.volume_eq, hp, smul_zero])

end GeneralSU3

/-! ### Exterior-algebra & diagonal scaling engine on `EuclideanSpace ℝ (Fin n)` -/

section EuclideanEngine

/-- The `i`-th standard orthonormal basis vector of `EuclideanSpace ℝ (Fin n)`. -/
def su3E (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.basisFun (Fin n) ℝ i

theorem su3E_def (n : ℕ) (i : Fin n) :
    su3E n i = EuclideanSpace.basisFun (Fin n) ℝ i := by rfl

/-- Orthonormality of the standard basis vectors `su3E n`. -/
theorem inner_su3E {n : ℕ} (i j : Fin n) :
    ⟪su3E n i, su3E n j⟫ = if i = j then (1 : ℝ) else 0 := by
  by_cases h : i = j
  · subst h; simp [su3E]
  · simp only [h, ↓reduceIte]; exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.2 h

/-- Inner product with `su3E n i` extracts the `i`-th coordinate of `v`. -/
theorem inner_su3E_right {n : ℕ} (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪su3E n i, v⟫ = v i := by
  rw [su3E, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  simp [EuclideanSpace.basisFun_apply]

/-- Simple `k`-vector `e_{idx 0} ∧ ⋯ ∧ e_{idx (k-1)}` in `⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))`. -/
def su3Vec {n k : ℕ} (idx : Fin k → Fin n) : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n)) :=
  ιMulti ℝ k (fun j ↦ su3E n (idx j))

theorem su3Vec_def {n k : ℕ} (idx : Fin k → Fin n) :
    su3Vec idx = ιMulti ℝ k (fun j ↦ su3E n (idx j)) := by rfl

/-- Simple coordinate `k`-form `dx_{idx 0} ∧ ⋯ ∧ dx_{idx (k-1)}` on `EuclideanSpace ℝ (Fin n)`. -/
def su3Form {n k : ℕ} (idx : Fin k → Fin n) :
    EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ :=
  alternatingFormEquiv (EuclideanSpace ℝ (Fin n)) k (su3Vec idx)

theorem su3Form_def {n k : ℕ} (idx : Fin k → Fin n) :
    su3Form idx = alternatingFormEquiv (EuclideanSpace ℝ (Fin n)) k (su3Vec idx) := by rfl

/-- Determinant evaluation formula for `su3Form idx` on any `k`-tuple of vectors. -/
theorem su3Form_apply {n k : ℕ} (idx : Fin k → Fin n) (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    su3Form idx v = (Matrix.of fun a b : Fin k ↦ v a (idx b)).det := by
  rw [su3Form, su3Vec, alternatingFormEquiv_ιMulti_apply]
  congr 1; ext a b; exact inner_su3E_right (idx b) (v a)

/-- If two coordinate indices coincide (`idx a = idx b` with `a ≠ b`), `su3Form idx = 0`. -/
theorem su3Form_eq_zero_of_eq {n k : ℕ} {idx : Fin k → Fin n} {a b : Fin k}
    (hab : a ≠ b) (heq : idx a = idx b) : su3Form idx = 0 := by
  rw [su3Form, show su3Vec idx = 0 from
    (ιMulti ℝ k).map_eq_zero_of_eq (fun j ↦ su3E n (idx j)) (by rw [heq]) hab, map_zero]

private lemma su3Vec_perm {n k : ℕ} (f g : Fin k → Fin n) (sw : List (Fin k × Fin k))
    (hs : sw.foldl (fun h p ↦ h ∘ Equiv.swap p.1 p.2) f = g) (hne : ∀ p ∈ sw, p.1 ≠ p.2) :
    su3Vec f = (-1 : ℝ) ^ sw.length • su3Vec g := by
  have step : ∀ (l : List (Fin k × Fin k)) (h : Fin k → Fin n), (∀ p ∈ l, p.1 ≠ p.2) →
      su3Vec (l.foldl (fun h p ↦ h ∘ Equiv.swap p.1 p.2) h) = (-1 : ℝ) ^ l.length • su3Vec h := by
    intro l; induction l with
    | nil => intro h _; simp
    | cons p ps ih =>
      intro h hp
      simp only [List.foldl_cons, List.length_cons]
      have hsw : su3Vec (h ∘ Equiv.swap p.1 p.2) = -su3Vec h := by
        simpa [su3Vec, Function.comp_def] using
          (ιMulti ℝ k).map_swap (fun j ↦ su3E n (h j)) (hp p List.mem_cons_self)
      rw [ih _ (fun q hq ↦ hp q (List.mem_cons_of_mem p hq)), hsw, smul_neg, pow_succ,
        mul_neg_one]
      exact (neg_smul ((-1 : ℝ) ^ ps.length) (su3Vec h)).symm
  have hf := step sw f hne; rw [hs] at hf; rw [hf, smul_smul, ← mul_pow]; norm_num

/-- Permuting the coordinate indices of `su3Form` by a list of distinct swaps `sw` multiplies the
form by `(-1) ^ sw.length`. -/
theorem su3Form_perm {n k : ℕ} (f g : Fin k → Fin n) (sw : List (Fin k × Fin k))
    (hs : sw.foldl (fun h p ↦ h ∘ Equiv.swap p.1 p.2) f = g) (hne : ∀ p ∈ sw, p.1 ≠ p.2) :
    su3Form f = (-1 : ℝ) ^ sw.length • su3Form g := by
  rw [su3Form, su3Vec_perm f g sw hs hne, map_smul, su3Form]

/-- Permuting the coordinate indices of `su3Form` by an even number of swaps preserves it. -/
theorem su3Form_perm_even {n k : ℕ} (f g : Fin k → Fin n) (sw : List (Fin k × Fin k))
    (hs : sw.foldl (fun h p ↦ h ∘ Equiv.swap p.1 p.2) f = g) (hne : ∀ p ∈ sw, p.1 ≠ p.2)
    (he : Even sw.length) : su3Form f = su3Form g := by
  rw [su3Form_perm f g sw hs hne, he.neg_one_pow, one_smul]

/-- Permuting the coordinate indices of `su3Form` by an odd number of swaps negates it. -/
theorem su3Form_perm_odd {n k : ℕ} (f g : Fin k → Fin n) (sw : List (Fin k × Fin k))
    (hs : sw.foldl (fun h p ↦ h ∘ Equiv.swap p.1 p.2) f = g) (hne : ∀ p ∈ sw, p.1 ≠ p.2)
    (ho : Odd sw.length) : su3Form f = -su3Form g := by
  rw [su3Form_perm f g sw hs hne, ho.neg_one_pow, neg_one_smul ℝ]

private lemma su3_append_comp {α β : Type*} {k l : ℕ} (g : α → β)
    (u : Fin k → α) (w : Fin l → α) : Fin.append (g ∘ u) (g ∘ w) = g ∘ Fin.append u w := by
  ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp

/-- Wedge product of two simple coordinate forms concatenates their index tuples. -/
theorem su3Form_wedge {n k l : ℕ} (u : Fin k → Fin n) (w : Fin l → Fin n) :
    (su3Form u).wedge (su3Form w) = su3Form (Fin.append u w) := by
  rw [su3Form, su3Form, su3Form, ← alternatingFormEquiv_wedge]; congr 1; apply Subtype.ext
  rw [exteriorPower.coe_wedge, su3Vec, su3Vec, su3Vec, ιMulti_apply_coe, ιMulti_apply_coe,
    ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti]
  congr 1; exact su3_append_comp (su3E n) u w

private lemma inner_su3Vec_eq_det {n k : ℕ} (u v : Fin k → Fin n) :
    ⟪su3Vec u, su3Vec v⟫ =
      (Matrix.of fun i j : Fin k ↦ if u j = v i then (1 : ℝ) else 0).det := by
  rw [su3Vec, su3Vec, inner_ιMulti_ιMulti]; congr 1; ext i j; exact inner_su3E (u j) (v i)

private lemma inner_su3Vec_self_of_inj {n k : ℕ} {u : Fin k → Fin n} (hu : Function.Injective u) :
    ⟪su3Vec u, su3Vec u⟫ = 1 := by
  rw [inner_su3Vec_eq_det]
  have hM : (Matrix.of fun i j : Fin k ↦ if u j = u i then (1 : ℝ) else 0) = 1 := by
    ext i j; simp [Matrix.one_apply, hu.eq_iff, eq_comm]
  rw [hM, Matrix.det_one]

private lemma inner_su3Vec_eq_zero_of_row {n k : ℕ} (u v : Fin k → Fin n) (i : Fin k)
    (hi : ∀ j : Fin k, u j ≠ v i) : ⟪su3Vec u, su3Vec v⟫ = 0 := by
  rw [inner_su3Vec_eq_det]; exact Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [hi j]

/-- Squared Euclidean norm of a linear combination of pairwise distinct simple `k`-vectors. -/
theorem inner_sum_su3Vec {n k m : ℕ} (S : Fin m → Fin k → Fin n) (c : Fin m → ℝ)
    (hinj : ∀ i, Function.Injective (S i))
    (hdisj : ∀ i j, i ≠ j → ∃ a : Fin k, ∀ b : Fin k, S i b ≠ S j a) :
    ⟪∑ i, c i • su3Vec (S i), ∑ i, c i • su3Vec (S i)⟫ = ∑ i, (c i) ^ 2 := by
  rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, inner_su3Vec_self_of_inj (hinj i)]; ring
  · intro j _ hji; obtain ⟨a, ha⟩ := hdisj i j hji.symm
    rw [real_inner_smul_left, real_inner_smul_right, inner_su3Vec_eq_zero_of_row _ _ a ha]; ring
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Orthogonality of two linear combinations of disjoint families of simple `k`-vectors. -/
theorem inner_sum_su3Vec_zero {n k m₁ m₂ : ℕ} (S : Fin m₁ → Fin k → Fin n)
    (T : Fin m₂ → Fin k → Fin n) (c : Fin m₁ → ℝ) (d : Fin m₂ → ℝ)
    (hdisj : ∀ i j, ∃ a : Fin k, ∀ b : Fin k, S i b ≠ T j a) :
    ⟪∑ i, c i • su3Vec (S i), ∑ j, d j • su3Vec (T j)⟫ = 0 := by
  rw [sum_inner]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨a, ha⟩ := hdisj i j
  rw [real_inner_smul_left, real_inner_smul_right, inner_su3Vec_eq_zero_of_row _ _ a ha]; ring

/-- Evaluation of a coordinate `1`-form `su3Form ![i]`. -/
theorem su3Form_apply_one {n : ℕ} (i : Fin n) (v : Fin 1 → EuclideanSpace ℝ (Fin n)) :
    su3Form ![i] v = v 0 i := by rw [su3Form_apply]; simp

/-- Evaluation of a coordinate `2`-form `su3Form ![i, j]`. -/
theorem su3Form_apply_two {n : ℕ} (i j : Fin n) (u w : EuclideanSpace ℝ (Fin n)) :
    su3Form ![i, j] ![u, w] = u i * w j - u j * w i := by
  rw [su3Form_apply]; simp [Matrix.det_fin_two]

/-- The top coordinate form `su3Form id` equals the standard Euclidean volume form. -/
theorem su3Form_id_eq_volumeFormL (n : ℕ) :
    su3Form (id : Fin n → Fin n) =
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation.volumeFormL := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  refine b.toBasis.orientation.eq_volumeFormL_of_apply_orthonormal _ b rfl ?_
  rw [su3Form, su3Vec, alternatingFormEquiv_apply]
  exact inner_su3Vec_self_of_inj Function.injective_id

private lemma hodgeStar_su3Vec {n k l : ℕ}
    (hkl : k + l = finrank ℝ (EuclideanSpace ℝ (Fin n))) (hkn : k + l = n)
    {u : Fin k → Fin n} {w : Fin l → Fin n} (hu : Function.Injective u) (hw : Function.Injective w)
    (hsign : su3Vec (Fin.append u w ∘ Fin.cast hkn.symm) = su3Vec (id : Fin n → Fin n)) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation.hodgeStar hkl (su3Vec u) =
      su3Vec w := by
  set o := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation
  have hnorm1 : ⟪o.hodgeStar hkl (su3Vec u), o.hodgeStar hkl (su3Vec u)⟫ = 1 := by
    rw [o.inner_hodgeStar_hodgeStar, inner_su3Vec_self_of_inj hu]
  have hnorm2 : ⟪su3Vec w, su3Vec w⟫ = 1 := inner_su3Vec_self_of_inj hw
  have hpair : ⟪o.hodgeStar hkl (su3Vec u), su3Vec w⟫ = 1 := by
    rw [o.inner_hodgeStar_apply]
    have hcast : ∀ {N M : ℕ} (h : N = M) (f : Fin M → EuclideanSpace ℝ (Fin n)),
        ExteriorAlgebra.ιMulti ℝ N (f ∘ Fin.cast h) = ExteriorAlgebra.ιMulti ℝ M f := by
      rintro N M rfl f; rfl
    set f : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n) :=
      (fun j ↦ su3E n (Fin.append u w j)) ∘ Fin.cast hkl.symm
    have hz : (su3Vec u).1 * (su3Vec w).1 = (ιMulti ℝ _ f).1 := by
      simp only [su3Vec, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti, f]
      rw [hcast hkl.symm (fun j ↦ su3E n (Fin.append u w j))]
      congr 1; exact su3_append_comp (su3E n) u w
    rw [wedgePairing_apply_eq_of_coe_mul_eq _ hkl _ _ (ιMulti ℝ _ f) hz, o.volumeEquiv_ιMulti]
    have hvol := DFunLike.congr_fun (congrArg (alternatingFormEquiv _ n) hsign) (su3E n)
    have h1 : alternatingFormEquiv _ n (su3Vec (id : Fin n → Fin n)) (su3E n) = 1 := by
      rw [alternatingFormEquiv_apply]
      exact inner_su3Vec_self_of_inj Function.injective_id
    have h2 : alternatingFormEquiv _ n (su3Vec (Fin.append u w ∘ Fin.cast hkn.symm)) (su3E n) =
        o.volumeForm (su3E n ∘ Fin.append u w ∘ Fin.cast hkn.symm) := by
      rw [alternatingFormEquiv_apply, real_inner_comm]
      have hval := DFunLike.congr_fun (su3Form_id_eq_volumeFormL n)
        (su3E n ∘ Fin.append u w ∘ Fin.cast hkn.symm)
      rw [su3Form, su3Vec, alternatingFormEquiv_apply, Orientation.volumeFormL_apply] at hval
      exact hval
    rw [h1, h2] at hvol
    exact hvol
  have hzero : ⟪o.hodgeStar hkl (su3Vec u) - su3Vec w,
      o.hodgeStar hkl (su3Vec u) - su3Vec w⟫ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hnorm1, hnorm2,
      real_inner_comm (o.hodgeStar hkl (su3Vec u)) (su3Vec w), hpair]; norm_num
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Euclidean Hodge star of a simple coordinate form `su3Form u`, witnessed by an even
permutation `sw` sorting `Fin.append u w` to `id`. -/
theorem formHodgeStar_su3Form {n k l : ℕ} (hkn : k + l = n)
    {u : Fin k → Fin n} {w : Fin l → Fin n} (hu : Function.Injective u) (hw : Function.Injective w)
    (sw : List (Fin n × Fin n))
    (hs : sw.foldl (fun g p ↦ g ∘ Equiv.swap p.1 p.2)
      (Fin.append u w ∘ Fin.cast hkn.symm) = id)
    (hne : ∀ p ∈ sw, p.1 ≠ p.2) (heven : Even sw.length) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation.formHodgeStar
      (by rw [finrank_euclideanSpace_fin]; exact hkn) (su3Form u) = su3Form w := by
  have hsign : su3Vec (Fin.append u w ∘ Fin.cast hkn.symm) = su3Vec (id : Fin n → Fin n) := by
    rw [su3Vec_perm _ id sw hs hne, heven.neg_one_pow, one_smul]
  rw [su3Form, Orientation.formHodgeStar_alternatingFormEquiv,
    hodgeStar_su3Vec _ hkn hu hw hsign, su3Form]

/-- Diagonal continuous linear map scaling coordinate `i` of `EuclideanSpace ℝ (Fin n)` by
`d i`. -/
def diagCLM {n : ℕ} (d : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ d i * x i)
      map_add' := fun _ _ ↦ by ext i; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm] }

/-- Coordinatewise action of `diagCLM`. -/
@[simp] theorem diagCLM_apply {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagCLM d x i = d i * x i := by rfl

/-- Diagonal continuous linear equivalence on `EuclideanSpace ℝ (Fin n)` when all weights `d i`
are nonzero. -/
def diagCLE {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearMap := (diagCLM d).toLinearMap
  invFun := diagCLM (fun i ↦ (d i)⁻¹)
  left_inv x := by
    ext i; change (d i)⁻¹ * (d i * x i) = x i; rw [← mul_assoc, inv_mul_cancel₀ (hd i), one_mul]
  right_inv x := by
    ext i; change d i * ((d i)⁻¹ * x i) = x i; rw [← mul_assoc, mul_inv_cancel₀ (hd i), one_mul]
  continuous_toFun := (diagCLM d).continuous
  continuous_invFun := (diagCLM (fun i ↦ (d i)⁻¹)).continuous

/-- Coordinatewise action of `diagCLE`. -/
@[simp] theorem diagCLE_apply {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : diagCLE d hd x i = d i * x i := by rfl

/-- Coordinatewise action of the inverse `(diagCLE d hd).symm`. -/
@[simp] theorem diagCLE_symm_apply {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : (diagCLE d hd).symm x i = (d i)⁻¹ * x i := by rfl

/-- The underlying continuous linear map of `diagCLE d hd` is `diagCLM d`. -/
theorem diagCLE_toContinuousLinearMap {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (diagCLE d hd).toContinuousLinearMap = diagCLM d := by ext x i; rfl

/-- Pullback of `su3Form idx` along `diagCLM d` scales the form by `∏ j, d (idx j)`. -/
theorem su3Form_comp_diagCLM {n k : ℕ} (d : Fin n → ℝ) (idx : Fin k → Fin n) :
    (su3Form idx).compContinuousLinearMap (diagCLM d) =
      (∏ j : Fin k, d (idx j)) • su3Form idx := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, su3Form_apply]
  have hcol : (Matrix.of fun a b : Fin k ↦ diagCLM d (v a) (idx b)) =
      (Matrix.of fun a b : Fin k ↦ v a (idx b)) * Matrix.diagonal (fun b ↦ d (idx b)) := by
    ext a b; simp [Matrix.mul_diagonal, diagCLM_apply, mul_comm]
  rw [hcol, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

private lemma diagCLM_comp_inv {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (diagCLM d).comp (diagCLE d hd).symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x i; exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
    ((diagCLE d hd).apply_symm_apply x)

private lemma diagCLM_inv_comp {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (diagCLE d hd).symm.toContinuousLinearMap.comp (diagCLM d) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x i; exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
    ((diagCLE d hd).symm_apply_apply x)

/-- Hodge star operator on `EuclideanSpace ℝ (Fin n)` conjugated by the diagonal scaling map
`diagCLE d hd` (implementing the Hodge star of the weighted diagonal metric `∑ (d i)² dxᵢ²`). -/
def scaledHodgeStar {n k l : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) (hkl : k + l = n) :
    (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) [⋀^Fin l]→L[ℝ] ℝ) where
  toFun α :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation.formHodgeStar
      (by rw [finrank_euclideanSpace_fin]; exact hkl)
      (α.compContinuousLinearMap
        (diagCLE d hd).symm.toContinuousLinearMap)).compContinuousLinearMap (diagCLM d)
  map_add' α β := by rw [su3_comp_add, map_add, su3_comp_add]
  map_smul' c α := by rw [su3_comp_smul, map_smul, su3_comp_smul, RingHom.id_apply]
  invFun β :=
    (((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation.formHodgeStar
      (by rw [finrank_euclideanSpace_fin]; exact hkl)).symm
      (β.compContinuousLinearMap
        (diagCLE d hd).symm.toContinuousLinearMap)).compContinuousLinearMap (diagCLM d)
  left_inv α := by
    dsimp only
    rw [su3_comp_comp, diagCLM_comp_inv, su3_comp_id, LinearEquiv.symm_apply_apply,
      su3_comp_comp, diagCLM_inv_comp, su3_comp_id]
  right_inv β := by
    dsimp only
    rw [su3_comp_comp, diagCLM_comp_inv, su3_comp_id, LinearEquiv.apply_symm_apply,
      su3_comp_comp, diagCLM_inv_comp, su3_comp_id]

/-- Explicit formula for `scaledHodgeStar`. -/
theorem scaledHodgeStar_apply {n k l : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) (hkl : k + l = n)
    (α : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    scaledHodgeStar d hd hkl α =
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation.formHodgeStar
        (by rw [finrank_euclideanSpace_fin]; exact hkl)
        (α.compContinuousLinearMap
          (diagCLE d hd).symm.toContinuousLinearMap)).compContinuousLinearMap (diagCLM d) := by
  rfl

/-- Intertwining property: `scaledHodgeStar` applied to a pullback along `diagCLM d` equals the
pullback of the standard Euclidean Hodge star along `diagCLM d`. -/
theorem scaledHodgeStar_comp_diagCLM {n k l : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0)
    (hkl : k + l = n) (α : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    scaledHodgeStar d hd hkl (α.compContinuousLinearMap (diagCLM d)) =
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation.formHodgeStar
        (by rw [finrank_euclideanSpace_fin]; exact hkl) α).compContinuousLinearMap (diagCLM d) := by
  rw [scaledHodgeStar_apply, su3_comp_comp, diagCLM_comp_inv, su3_comp_id]

end EuclideanEngine

/-! ### 3. Standard $\mathrm{SU}(3)$-structure on `EuclideanSpace ℝ (Fin 6)` -/

section StandardSU3

/-- The standard positive orientation on `EuclideanSpace ℝ (Fin 6)`. -/
def su3StdOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 6)) (Fin 6) :=
  (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis.orientation

theorem su3StdOrientation_def :
    su3StdOrientation = (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis.orientation := by rfl

/-- Standard Kähler `2`-form `ω₀ = e^{01} + e^{23} + e^{45}` on `EuclideanSpace ℝ (Fin 6)`. -/
def stdSU3Omega : EuclideanSpace ℝ (Fin 6) [⋀^Fin 2]→L[ℝ] ℝ :=
  su3Form ![0, 1] + su3Form ![2, 3] + su3Form ![4, 5]

theorem stdSU3Omega_def :
    stdSU3Omega = su3Form ![0, 1] + su3Form ![2, 3] + su3Form ![4, 5] := by rfl

/-- Standard real holomorphic volume `3`-form
`Ω⁺₀ = e^{024} - e^{035} - e^{125} - e^{134}` (`Re(dz₁ ∧ dz₂ ∧ dz₃)`). -/
def stdSU3PsiPlus : EuclideanSpace ℝ (Fin 6) [⋀^Fin 3]→L[ℝ] ℝ :=
  su3Form ![0, 2, 4] - su3Form ![0, 3, 5] - su3Form ![1, 2, 5] - su3Form ![1, 3, 4]

theorem stdSU3PsiPlus_def :
    stdSU3PsiPlus =
      su3Form ![0, 2, 4] - su3Form ![0, 3, 5] - su3Form ![1, 2, 5] - su3Form ![1, 3, 4] := by rfl

/-- Standard imaginary holomorphic volume `3`-form
`Ω⁻₀ = e^{025} + e^{034} + e^{124} - e^{135}` (`Im(dz₁ ∧ dz₂ ∧ dz₃)`). -/
def stdSU3PsiMinus : EuclideanSpace ℝ (Fin 6) [⋀^Fin 3]→L[ℝ] ℝ :=
  su3Form ![0, 2, 5] + su3Form ![0, 3, 4] + su3Form ![1, 2, 4] - su3Form ![1, 3, 5]

theorem stdSU3PsiMinus_def :
    stdSU3PsiMinus =
      su3Form ![0, 2, 5] + su3Form ![0, 3, 4] + su3Form ![1, 2, 4] - su3Form ![1, 3, 5] := by rfl

/-- Standard coordinate complex structure `J` on `EuclideanSpace ℝ (Fin 6)` sending
`(x₀, x₁, x₂, x₃, x₄, x₅) ↦ (-x₁, x₀, -x₃, x₂, -x₅, x₄)` (`J e_{2k} = e_{2k+1}`). -/
def stdSU3ComplexJ : EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] EuclideanSpace ℝ (Fin 6) where
  toFun x := WithLp.toLp 2 ![-x 1, x 0, -x 3, x 2, -x 5, x 4]
  map_add' _ _ := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' _ _ := by ext i; fin_cases i <;> simp

@[simp] theorem stdSU3ComplexJ_apply_zero (x : EuclideanSpace ℝ (Fin 6)) :
    stdSU3ComplexJ x 0 = -x 1 := by rfl

@[simp] theorem stdSU3ComplexJ_apply_one (x : EuclideanSpace ℝ (Fin 6)) :
    stdSU3ComplexJ x 1 = x 0 := by rfl

@[simp] theorem stdSU3ComplexJ_apply_two (x : EuclideanSpace ℝ (Fin 6)) :
    stdSU3ComplexJ x 2 = -x 3 := by rfl

@[simp] theorem stdSU3ComplexJ_apply_three (x : EuclideanSpace ℝ (Fin 6)) :
    stdSU3ComplexJ x 3 = x 2 := by rfl

@[simp] theorem stdSU3ComplexJ_apply_four (x : EuclideanSpace ℝ (Fin 6)) :
    stdSU3ComplexJ x 4 = -x 5 := by rfl

@[simp] theorem stdSU3ComplexJ_apply_five (x : EuclideanSpace ℝ (Fin 6)) :
    stdSU3ComplexJ x 5 = x 4 := by rfl

/-- `stdSU3ComplexJ` squares to `-id`. -/
theorem stdSU3ComplexJ_comp_self : stdSU3ComplexJ.comp stdSU3ComplexJ = -LinearMap.id := by
  ext x i; fin_cases i <;> simp

/-- `stdSU3ComplexJ` is orthogonal for the Euclidean inner product. -/
theorem stdSU3ComplexJ_inner (u v : EuclideanSpace ℝ (Fin 6)) :
    ⟪stdSU3ComplexJ u, stdSU3ComplexJ v⟫ = ⟪u, v⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_six,
    stdSU3ComplexJ_apply_zero, stdSU3ComplexJ_apply_one, stdSU3ComplexJ_apply_two,
    stdSU3ComplexJ_apply_three, stdSU3ComplexJ_apply_four, stdSU3ComplexJ_apply_five]
  ring

/-- `stdSU3ComplexJ` is skew-adjoint for the Euclidean inner product. -/
theorem stdSU3ComplexJ_skew (u v : EuclideanSpace ℝ (Fin 6)) :
    ⟪stdSU3ComplexJ u, v⟫ = -⟪u, stdSU3ComplexJ v⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_six,
    stdSU3ComplexJ_apply_zero, stdSU3ComplexJ_apply_one, stdSU3ComplexJ_apply_two,
    stdSU3ComplexJ_apply_three, stdSU3ComplexJ_apply_four, stdSU3ComplexJ_apply_five]
  ring

/-- Explicit coordinate formula for `stdSU3Omega`. -/
theorem stdSU3Omega_apply (u v : EuclideanSpace ℝ (Fin 6)) :
    stdSU3Omega ![u, v] =
      u 0 * v 1 - u 1 * v 0 + (u 2 * v 3 - u 3 * v 2) + (u 4 * v 5 - u 5 * v 4) := by
  simp only [stdSU3Omega, ContinuousAlternatingMap.add_apply, su3Form_apply_two]

/-- `stdSU3Omega` is the Kähler form of `stdSU3ComplexJ`: `ω₀(u, v) = ⟪J u, v⟫`. -/
theorem stdSU3Omega_eq_inner_complexJ (u v : EuclideanSpace ℝ (Fin 6)) :
    stdSU3Omega ![u, v] = ⟪stdSU3ComplexJ u, v⟫ := by
  rw [stdSU3Omega_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_six,
    stdSU3ComplexJ_apply_zero, stdSU3ComplexJ_apply_one, stdSU3ComplexJ_apply_two,
    stdSU3ComplexJ_apply_three, stdSU3ComplexJ_apply_four, stdSU3ComplexJ_apply_five]
  ring

/-- `stdSU3Omega` has type `(1, 1)` with respect to `stdSU3ComplexJ`. -/
theorem stdSU3Omega_isTypeOneOne : IsTypeOneOne stdSU3ComplexJ stdSU3Omega := fun u v ↦ by
  rw [stdSU3Omega_eq_inner_complexJ, stdSU3Omega_eq_inner_complexJ, stdSU3ComplexJ_inner]

/-- Wedge square `ω₀ ∧ ω₀ = 2 • (e^{0123} + e^{0145} + e^{2345})`. -/
theorem stdSU3Omega_wedge_self :
    stdSU3Omega.wedge stdSU3Omega =
      (2 : ℝ) • (su3Form ![0, 1, 2, 3] + su3Form ![0, 1, 4, 5] + su3Form ![2, 3, 4, 5]) := by
  have p (a b c d : Fin 6) : su3Form (n := 6) ![c, d, a, b] = su3Form ![a, b, c, d] :=
    su3Form_perm_even _ _ [(0, 2), (1, 3)]
      (by ext i; fin_cases i <;> rfl) (by decide) (by decide)
  rw [stdSU3Omega]
  simp only [ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_add_right,
    su3Form_wedge]
  have hf (a b c d : Fin 6) : Fin.append ![a, b] ![c, d] = ![a, b, c, d] := by
    ext i; fin_cases i <;> rfl
  simp only [hf, p 0 1 2 3, p 0 1 4 5, p 2 3 4 5,
    su3Form_eq_zero_of_eq (idx := ![0, 1, 0, 1]) (a := 0) (b := 2) (by decide) rfl,
    su3Form_eq_zero_of_eq (idx := ![2, 3, 2, 3]) (a := 0) (b := 2) (by decide) rfl,
    su3Form_eq_zero_of_eq (idx := ![4, 5, 4, 5]) (a := 0) (b := 2) (by decide) rfl,
    zero_add, add_zero]
  module

/-- `ω₀ ∧ Ω⁺₀ = 0`. -/
theorem stdSU3Omega_wedge_stdSU3PsiPlus : stdSU3Omega.wedge stdSU3PsiPlus = 0 := by
  rw [stdSU3Omega, stdSU3PsiPlus]
  simp only [ContinuousAlternatingMap.wedge_add_left, su3_wedge_sub_right, su3Form_wedge]
  have hf (a b c d e : Fin 6) : Fin.append ![a, b] ![c, d, e] = ![a, b, c, d, e] := by
    ext i; fin_cases i <;> rfl
  have z (u : Fin 5 → Fin 6) (a b : Fin 5) (hab : a ≠ b) (heq : u a = u b) :
      su3Form u = 0 := su3Form_eq_zero_of_eq hab heq
  simp only [hf]
  rw [z ![0, 1, 0, 2, 4] 0 2 (by decide) rfl, z ![0, 1, 0, 3, 5] 0 2 (by decide) rfl,
    z ![0, 1, 1, 2, 5] 1 2 (by decide) rfl, z ![0, 1, 1, 3, 4] 1 2 (by decide) rfl,
    z ![2, 3, 0, 2, 4] 0 3 (by decide) rfl, z ![2, 3, 0, 3, 5] 1 3 (by decide) rfl,
    z ![2, 3, 1, 2, 5] 0 3 (by decide) rfl, z ![2, 3, 1, 3, 4] 1 3 (by decide) rfl,
    z ![4, 5, 0, 2, 4] 0 4 (by decide) rfl, z ![4, 5, 0, 3, 5] 1 4 (by decide) rfl,
    z ![4, 5, 1, 2, 5] 1 4 (by decide) rfl, z ![4, 5, 1, 3, 4] 0 4 (by decide) rfl]
  simp

/-- `ω₀ ∧ Ω⁻₀ = 0`. -/
theorem stdSU3Omega_wedge_stdSU3PsiMinus : stdSU3Omega.wedge stdSU3PsiMinus = 0 := by
  rw [stdSU3Omega, stdSU3PsiMinus]
  simp only [ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_add_right,
    su3_wedge_sub_right, su3Form_wedge]
  have hf (a b c d e : Fin 6) : Fin.append ![a, b] ![c, d, e] = ![a, b, c, d, e] := by
    ext i; fin_cases i <;> rfl
  have z (u : Fin 5 → Fin 6) (a b : Fin 5) (hab : a ≠ b) (heq : u a = u b) :
      su3Form u = 0 := su3Form_eq_zero_of_eq hab heq
  simp only [hf]
  rw [z ![0, 1, 0, 2, 5] 0 2 (by decide) rfl, z ![0, 1, 0, 3, 4] 0 2 (by decide) rfl,
    z ![0, 1, 1, 2, 4] 1 2 (by decide) rfl, z ![0, 1, 1, 3, 5] 1 2 (by decide) rfl,
    z ![2, 3, 0, 2, 5] 0 3 (by decide) rfl, z ![2, 3, 0, 3, 4] 1 3 (by decide) rfl,
    z ![2, 3, 1, 2, 4] 0 3 (by decide) rfl, z ![2, 3, 1, 3, 5] 1 3 (by decide) rfl,
    z ![4, 5, 0, 2, 5] 1 4 (by decide) rfl, z ![4, 5, 0, 3, 4] 0 4 (by decide) rfl,
    z ![4, 5, 1, 2, 4] 0 4 (by decide) rfl, z ![4, 5, 1, 3, 5] 1 4 (by decide) rfl]
  simp

/-- `(ω₀ ∧ ω₀) ∧ ω₀ = 6 • vol₆`. -/
theorem stdSU3Omega_wedge_cube :
    (stdSU3Omega.wedge stdSU3Omega).wedge stdSU3Omega =
      (6 : ℝ) • su3StdOrientation.volumeFormL := by
  rw [stdSU3Omega_wedge_self, ContinuousAlternatingMap.wedge_smul_left, stdSU3Omega]
  simp only [ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_add_right,
    su3Form_wedge]
  have hf (a b c d e f : Fin 6) : Fin.append ![a, b, c, d] ![e, f] = ![a, b, c, d, e, f] := by
    ext i; fin_cases i <;> rfl
  have z (u : Fin 6 → Fin 6) (a b : Fin 6) (hab : a ≠ b) (heq : u a = u b) :
      su3Form u = 0 := su3Form_eq_zero_of_eq hab heq
  simp only [hf]
  have h1 : su3Form ![0, 1, 2, 3, 4, 5] = su3Form (id : Fin 6 → Fin 6) := by
    congr 1; ext i; fin_cases i <;> rfl
  have h2 : su3Form ![0, 1, 4, 5, 2, 3] = su3Form (id : Fin 6 → Fin 6) :=
    su3Form_perm_even _ id [(2, 4), (3, 5)] (by ext i; fin_cases i <;> decide)
      (by decide) (by decide)
  have h3 : su3Form ![2, 3, 4, 5, 0, 1] = su3Form (id : Fin 6 → Fin 6) :=
    su3Form_perm_even _ id [(0, 4), (1, 5), (2, 4), (3, 5)] (by ext i; fin_cases i <;> decide)
      (by decide) (by decide)
  rw [z ![0, 1, 2, 3, 0, 1] 0 4 (by decide) rfl, z ![0, 1, 2, 3, 2, 3] 2 4 (by decide) rfl,
    z ![0, 1, 4, 5, 0, 1] 0 4 (by decide) rfl, z ![0, 1, 4, 5, 4, 5] 2 4 (by decide) rfl,
    z ![2, 3, 4, 5, 2, 3] 0 4 (by decide) rfl, z ![2, 3, 4, 5, 4, 5] 2 4 (by decide) rfl,
    h1, h2, h3, su3Form_id_eq_volumeFormL 6]
  simp only [zero_add, add_zero, su3StdOrientation]; module

/-- `Ω⁺₀ ∧ Ω⁻₀ = 4 • vol₆`. -/
theorem stdSU3PsiPlus_wedge_stdSU3PsiMinus :
    stdSU3PsiPlus.wedge stdSU3PsiMinus = (4 : ℝ) • su3StdOrientation.volumeFormL := by
  rw [stdSU3PsiPlus, stdSU3PsiMinus]
  simp only [su3_wedge_sub_left, su3_wedge_sub_right, ContinuousAlternatingMap.wedge_add_right,
    su3Form_wedge]
  have hf (a b c d e f : Fin 6) : Fin.append ![a, b, c] ![d, e, f] = ![a, b, c, d, e, f] := by
    ext i; fin_cases i <;> rfl
  have z (u : Fin 6 → Fin 6) (a b : Fin 6) (hab : a ≠ b) (heq : u a = u b) :
      su3Form u = 0 := su3Form_eq_zero_of_eq hab heq
  simp only [hf]
  have p1 : su3Form ![0, 2, 4, 1, 3, 5] = -su3Form (id : Fin 6 → Fin 6) :=
    su3Form_perm_odd _ id [(1, 3), (2, 3), (3, 4)] (by ext i; fin_cases i <;> decide)
      (by decide) (by decide)
  have p2 : su3Form ![0, 3, 5, 1, 2, 4] = -su3Form (id : Fin 6 → Fin 6) :=
    su3Form_perm_odd _ id [(1, 3), (2, 4), (4, 5)] (by ext i; fin_cases i <;> decide)
      (by decide) (by decide)
  have p3 : su3Form ![1, 2, 5, 0, 3, 4] = -su3Form (id : Fin 6 → Fin 6) :=
    su3Form_perm_odd _ id [(0, 3), (1, 3), (2, 3), (3, 4), (4, 5)]
      (by ext i; fin_cases i <;> decide) (by decide) (by decide)
  have p4 : su3Form ![1, 3, 4, 0, 2, 5] = -su3Form (id : Fin 6 → Fin 6) :=
    su3Form_perm_odd _ id [(0, 3), (1, 3), (2, 4)] (by ext i; fin_cases i <;> decide)
      (by decide) (by decide)
  rw [z ![0, 2, 4, 0, 2, 5] 0 3 (by decide) rfl, z ![0, 2, 4, 0, 3, 4] 0 3 (by decide) rfl,
    z ![0, 2, 4, 1, 2, 4] 1 4 (by decide) rfl, z ![0, 3, 5, 0, 2, 5] 0 3 (by decide) rfl,
    z ![0, 3, 5, 0, 3, 4] 0 3 (by decide) rfl, z ![0, 3, 5, 1, 3, 5] 1 4 (by decide) rfl,
    z ![1, 2, 5, 0, 2, 5] 1 4 (by decide) rfl, z ![1, 2, 5, 1, 2, 4] 0 3 (by decide) rfl,
    z ![1, 2, 5, 1, 3, 5] 0 3 (by decide) rfl, z ![1, 3, 4, 0, 3, 4] 1 4 (by decide) rfl,
    z ![1, 3, 4, 1, 2, 4] 0 3 (by decide) rfl, z ![1, 3, 4, 1, 3, 5] 0 3 (by decide) rfl,
    p1, p2, p3, p4, su3Form_id_eq_volumeFormL 6]
  simp only [su3StdOrientation]; module

/-- The standard triple `(stdSU3Omega, stdSU3PsiPlus, stdSU3PsiMinus)` satisfies
`IsSU3Compatible`. -/
theorem isSU3Compatible_stdSU3 :
    IsSU3Compatible stdSU3Omega stdSU3PsiPlus stdSU3PsiMinus := by
  refine ⟨stdSU3Omega_wedge_stdSU3PsiPlus, stdSU3Omega_wedge_stdSU3PsiMinus, ?_⟩
  rw [stdSU3Omega_wedge_cube, stdSU3PsiPlus_wedge_stdSU3PsiMinus, smul_smul]; norm_num

/-- Squared Gram norm `‖ω₀‖² = 3`. -/
theorem alternatingFormInner_stdSU3Omega_self :
    alternatingFormInner (EuclideanSpace ℝ (Fin 6)) 2 stdSU3Omega stdSU3Omega = 3 := by
  let S : Fin 3 → Fin 2 → Fin 6 := ![![0, 1], ![2, 3], ![4, 5]]
  let c : Fin 3 → ℝ := ![1, 1, 1]
  have hrep : stdSU3Omega = alternatingFormEquiv _ 2 (∑ i : Fin 3, c i • su3Vec (S i)) := by
    rw [map_sum, Fin.sum_univ_three]; simp [stdSU3Omega, su3Form, S, c, add_assoc]
  rw [hrep, alternatingFormInner_alternatingFormEquiv,
    inner_sum_su3Vec S c (fun i ↦ by fin_cases i <;> decide) (by decide)]
  norm_num [c, Fin.sum_univ_three]

/-- Squared Gram norm `‖Ω⁺₀‖² = 4`. -/
theorem alternatingFormInner_stdSU3PsiPlus_self :
    alternatingFormInner (EuclideanSpace ℝ (Fin 6)) 3 stdSU3PsiPlus stdSU3PsiPlus = 4 := by
  let S : Fin 4 → Fin 3 → Fin 6 := ![![0, 2, 4], ![0, 3, 5], ![1, 2, 5], ![1, 3, 4]]
  let c : Fin 4 → ℝ := ![1, -1, -1, -1]
  have hrep : stdSU3PsiPlus = alternatingFormEquiv _ 3 (∑ i : Fin 4, c i • su3Vec (S i)) := by
    rw [map_sum, Fin.sum_univ_four]
    simp [stdSU3PsiPlus, su3Form, S, c, sub_eq_add_neg, add_assoc]
  rw [hrep, alternatingFormInner_alternatingFormEquiv,
    inner_sum_su3Vec S c (fun i ↦ by fin_cases i <;> decide) (by decide)]
  norm_num [c, Fin.sum_univ_four]

/-- Squared Gram norm `‖Ω⁻₀‖² = 4`. -/
theorem alternatingFormInner_stdSU3PsiMinus_self :
    alternatingFormInner (EuclideanSpace ℝ (Fin 6)) 3 stdSU3PsiMinus stdSU3PsiMinus = 4 := by
  let S : Fin 4 → Fin 3 → Fin 6 := ![![0, 2, 5], ![0, 3, 4], ![1, 2, 4], ![1, 3, 5]]
  let c : Fin 4 → ℝ := ![1, 1, 1, -1]
  have hrep : stdSU3PsiMinus = alternatingFormEquiv _ 3 (∑ i : Fin 4, c i • su3Vec (S i)) := by
    rw [map_sum, Fin.sum_univ_four]
    simp [stdSU3PsiMinus, su3Form, S, c, sub_eq_add_neg, add_assoc]
  rw [hrep, alternatingFormInner_alternatingFormEquiv,
    inner_sum_su3Vec S c (fun i ↦ by fin_cases i <;> decide) (by decide)]
  norm_num [c, Fin.sum_univ_four]

/-- `stdSU3PsiPlus` and `stdSU3PsiMinus` are orthogonal. -/
theorem alternatingFormInner_stdSU3PsiPlus_stdSU3PsiMinus :
    alternatingFormInner (EuclideanSpace ℝ (Fin 6)) 3 stdSU3PsiPlus stdSU3PsiMinus = 0 := by
  let S : Fin 4 → Fin 3 → Fin 6 := ![![0, 2, 4], ![0, 3, 5], ![1, 2, 5], ![1, 3, 4]]
  let T : Fin 4 → Fin 3 → Fin 6 := ![![0, 2, 5], ![0, 3, 4], ![1, 2, 4], ![1, 3, 5]]
  have hp : stdSU3PsiPlus = alternatingFormEquiv _ 3
      (∑ i : Fin 4, (![1, -1, -1, -1] : Fin 4 → ℝ) i • su3Vec (S i)) := by
    rw [map_sum, Fin.sum_univ_four]
    simp [stdSU3PsiPlus, su3Form, S, sub_eq_add_neg, add_assoc]
  have hm : stdSU3PsiMinus = alternatingFormEquiv _ 3
      (∑ i : Fin 4, (![1, 1, 1, -1] : Fin 4 → ℝ) i • su3Vec (T i)) := by
    rw [map_sum, Fin.sum_univ_four]
    simp [stdSU3PsiMinus, su3Form, T, sub_eq_add_neg, add_assoc]
  rw [hp, hm, alternatingFormInner_alternatingFormEquiv]
  exact inner_sum_su3Vec_zero S T _ _ (by decide)

/-! #### Dimension counts (`finrank = 9, 14, 8`) -/

private lemma su3_twoForm_ext_basis {α β : EuclideanSpace ℝ (Fin 6) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ i j : Fin 6, i ≠ j → α ![su3E 6 i, su3E 6 j] = β ![su3E 6 i, su3E 6 j]) : α = β := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis.ext_alternating fun v hv ↦ ?_
  have hv' : (fun i : Fin 2 ↦ (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis (v i)) =
      ![su3E 6 (v 0), su3E 6 (v 1)] := by ext k; fin_cases k <;> rfl
  change α (fun i ↦ _) = β (fun i ↦ _); rw [hv']; exact h (v 0) (v 1) (hv.ne (by decide))

private lemma su3_twoForm_ext_lt {α β : EuclideanSpace ℝ (Fin 6) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ i j : Fin 6, i < j → α ![su3E 6 i, su3E 6 j] = β ![su3E 6 i, su3E 6 j]) : α = β := by
  refine su3_twoForm_ext_basis fun i j hij ↦ ?_
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt
  · have hswap (f : EuclideanSpace ℝ (Fin 6) [⋀^Fin 2]→L[ℝ] ℝ) :
        f ![su3E 6 i, su3E 6 j] = -f ![su3E 6 j, su3E 6 i] := by
      have hs := f.map_swap ![su3E 6 j, su3E 6 i] (show (0 : Fin 2) ≠ 1 by decide)
      have hsw : (fun x ↦ (![su3E 6 j, su3E 6 i]) (Equiv.swap (0 : Fin 2) 1 x)) =
          ![su3E 6 i, su3E 6 j] := by ext k; fin_cases k <;> rfl
      simpa [hsw] using hs
    rw [hswap α, hswap β, h j i hgt]

private lemma su3Form_apply_two_lt {n : ℕ} {a b i j : Fin n} (hab : a < b) (hij : i < j) :
    su3Form ![a, b] ![su3E n i, su3E n j] = if i = a ∧ j = b then 1 else 0 := by
  have he (x y : Fin n) : su3E n x y = if y = x then (1 : ℝ) else 0 := by
    simp [su3E, EuclideanSpace.basisFun_apply]
  rw [su3Form_apply_two, he, he, he, he]
  have hcross : (if b = i then (1 : ℝ) else 0) * (if a = j then (1 : ℝ) else 0) = 0 := by
    by_cases hbi : b = i
    · have haj : a ≠ j := by rintro rfl; exact lt_asymm (hbi ▸ hij) hab
      simp [haj]
    · simp [hbi]
  rw [hcross, sub_zero]
  by_cases hia : a = i <;> by_cases hjb : b = j
  · subst hia hjb; simp
  · have hjb' : j ≠ b := Ne.symm hjb; simp [hia, hjb, hjb']
  · have hia' : i ≠ a := Ne.symm hia; simp [hia, hia']
  · have hia' : i ≠ a := Ne.symm hia; simp [hia, hia']

private lemma su3_twoForm_eq_sum (α : EuclideanSpace ℝ (Fin 6) [⋀^Fin 2]→L[ℝ] ℝ) :
    α =
      α ![su3E 6 0, su3E 6 1] • su3Form ![0, 1] + α ![su3E 6 0, su3E 6 2] • su3Form ![0, 2] +
      α ![su3E 6 0, su3E 6 3] • su3Form ![0, 3] + α ![su3E 6 0, su3E 6 4] • su3Form ![0, 4] +
      α ![su3E 6 0, su3E 6 5] • su3Form ![0, 5] + α ![su3E 6 1, su3E 6 2] • su3Form ![1, 2] +
      α ![su3E 6 1, su3E 6 3] • su3Form ![1, 3] + α ![su3E 6 1, su3E 6 4] • su3Form ![1, 4] +
      α ![su3E 6 1, su3E 6 5] • su3Form ![1, 5] + α ![su3E 6 2, su3E 6 3] • su3Form ![2, 3] +
      α ![su3E 6 2, su3E 6 4] • su3Form ![2, 4] + α ![su3E 6 2, su3E 6 5] • su3Form ![2, 5] +
      α ![su3E 6 3, su3E 6 4] • su3Form ![3, 4] + α ![su3E 6 3, su3E 6 5] • su3Form ![3, 5] +
      α ![su3E 6 4, su3E 6 5] • su3Form ![4, 5] := by
  refine su3_twoForm_ext_lt fun i j hij ↦ ?_
  have ev (a b : Fin 6) (hab : a < b) :
      su3Form ![a, b] ![su3E 6 i, su3E 6 j] = if i = a ∧ j = b then 1 else 0 :=
    su3Form_apply_two_lt hab hij
  have hpairs : ∀ p : Fin 6 × Fin 6, p.1 < p.2 →
      p = (0, 1) ∨ p = (0, 2) ∨ p = (0, 3) ∨ p = (0, 4) ∨ p = (0, 5) ∨
      p = (1, 2) ∨ p = (1, 3) ∨ p = (1, 4) ∨ p = (1, 5) ∨
      p = (2, 3) ∨ p = (2, 4) ∨ p = (2, 5) ∨
      p = (3, 4) ∨ p = (3, 5) ∨ p = (4, 5) := by decide
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ev 0 1 (by decide), ev 0 2 (by decide), ev 0 3 (by decide), ev 0 4 (by decide),
    ev 0 5 (by decide), ev 1 2 (by decide), ev 1 3 (by decide), ev 1 4 (by decide),
    ev 1 5 (by decide), ev 2 3 (by decide), ev 2 4 (by decide), ev 2 5 (by decide),
    ev 3 4 (by decide), ev 3 5 (by decide), ev 4 5 (by decide)]
  rcases hpairs (i, j) hij with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (cases h; norm_num)

private def typeOneOneBasisForm (c : Fin 9 → ℝ) :
    EuclideanSpace ℝ (Fin 6) [⋀^Fin 2]→L[ℝ] ℝ :=
  c 0 • su3Form ![0, 1] + c 1 • su3Form ![2, 3] + c 2 • su3Form ![4, 5] +
  c 3 • (su3Form ![0, 2] + su3Form ![1, 3]) + c 4 • (su3Form ![0, 3] - su3Form ![1, 2]) +
  c 5 • (su3Form ![0, 4] + su3Form ![1, 5]) + c 6 • (su3Form ![0, 5] - su3Form ![1, 4]) +
  c 7 • (su3Form ![2, 4] + su3Form ![3, 5]) + c 8 • (su3Form ![2, 5] - su3Form ![3, 4])

private lemma typeOneOneBasisForm_mem (c : Fin 9 → ℝ) :
    typeOneOneBasisForm c ∈ typeOneOneSubmodule stdSU3ComplexJ := fun u v ↦ by
  simp only [typeOneOneBasisForm, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    su3Form_apply_two, stdSU3ComplexJ_apply_zero, stdSU3ComplexJ_apply_one,
    stdSU3ComplexJ_apply_two, stdSU3ComplexJ_apply_three, stdSU3ComplexJ_apply_four,
    stdSU3ComplexJ_apply_five]
  ring

private def typeOneOneEquiv : typeOneOneSubmodule stdSU3ComplexJ ≃ₗ[ℝ] (Fin 9 → ℝ) where
  toFun α :=
    ![α.1 ![su3E 6 0, su3E 6 1], α.1 ![su3E 6 2, su3E 6 3], α.1 ![su3E 6 4, su3E 6 5],
      α.1 ![su3E 6 0, su3E 6 2], α.1 ![su3E 6 0, su3E 6 3], α.1 ![su3E 6 0, su3E 6 4],
      α.1 ![su3E 6 0, su3E 6 5], α.1 ![su3E 6 2, su3E 6 4], α.1 ![su3E 6 2, su3E 6 5]]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun c := ⟨typeOneOneBasisForm c, typeOneOneBasisForm_mem c⟩
  left_inv α := by
    apply Subtype.ext
    have hneg2 (u w : EuclideanSpace ℝ (Fin 6)) : α.1 ![u, -w] = -α.1 ![u, w] := by
      have h := α.1.toAlternatingMap.map_update_neg ![u, w] 1 w
      have hu : Function.update ![u, w] 1 (-w) = ![u, -w] := by ext k; fin_cases k <;> rfl
      have hv : Function.update ![u, w] 1 w = ![u, w] := by ext k; fin_cases k <;> rfl
      rw [hu, hv] at h; exact h
    have h0 : stdSU3ComplexJ (su3E 6 0) = su3E 6 1 := by ext i; fin_cases i <;> simp [su3E]
    have h2 : stdSU3ComplexJ (su3E 6 2) = su3E 6 3 := by ext i; fin_cases i <;> simp [su3E]
    have h3 : stdSU3ComplexJ (su3E 6 3) = -su3E 6 2 := by ext i; fin_cases i <;> simp [su3E]
    have h4 : stdSU3ComplexJ (su3E 6 4) = su3E 6 5 := by ext i; fin_cases i <;> simp [su3E]
    have h5 : stdSU3ComplexJ (su3E 6 5) = -su3E 6 4 := by ext i; fin_cases i <;> simp [su3E]
    have hα := α.2
    have e13 : α.1 ![su3E 6 1, su3E 6 3] = α.1 ![su3E 6 0, su3E 6 2] := by rw [← h0, ← h2, hα]
    have e12 : α.1 ![su3E 6 1, su3E 6 2] = -α.1 ![su3E 6 0, su3E 6 3] := by
      have h := hα (su3E 6 0) (su3E 6 3); rw [h0, h3, hneg2] at h; linarith
    have e15 : α.1 ![su3E 6 1, su3E 6 5] = α.1 ![su3E 6 0, su3E 6 4] := by rw [← h0, ← h4, hα]
    have e14 : α.1 ![su3E 6 1, su3E 6 4] = -α.1 ![su3E 6 0, su3E 6 5] := by
      have h := hα (su3E 6 0) (su3E 6 5); rw [h0, h5, hneg2] at h; linarith
    have e35 : α.1 ![su3E 6 3, su3E 6 5] = α.1 ![su3E 6 2, su3E 6 4] := by rw [← h2, ← h4, hα]
    have e34 : α.1 ![su3E 6 3, su3E 6 4] = -α.1 ![su3E 6 2, su3E 6 5] := by
      have h := hα (su3E 6 2) (su3E 6 5); rw [h2, h5, hneg2] at h; linarith
    conv_rhs => rw [su3_twoForm_eq_sum α.1]
    simp only [typeOneOneBasisForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      e13, e12, e15, e14, e35, e34]
    module
  right_inv c := by
    ext i; fin_cases i <;>
      simp [typeOneOneBasisForm, su3Form_apply_two, su3E, EuclideanSpace.basisFun_apply]

/-- The real dimension of the type `(1, 1)` `2`-forms on `EuclideanSpace ℝ (Fin 6)` is `9`. -/
theorem finrank_typeOneOneSubmodule_stdSU3 :
    Module.finrank ℝ (typeOneOneSubmodule stdSU3ComplexJ) = 9 := by
  rw [typeOneOneEquiv.finrank_eq, Module.finrank_fin_fun]

private lemma su3Form_wedge_omega_sq_zero (i j a₁ b₁ a₂ b₂ a₃ b₃ : Fin 6)
    (hab₁ : a₁ ≠ b₁) (heq₁ : ![i, j, 0, 1, 2, 3] a₁ = ![i, j, 0, 1, 2, 3] b₁)
    (hab₂ : a₂ ≠ b₂) (heq₂ : ![i, j, 0, 1, 4, 5] a₂ = ![i, j, 0, 1, 4, 5] b₂)
    (hab₃ : a₃ ≠ b₃) (heq₃ : ![i, j, 2, 3, 4, 5] a₃ = ![i, j, 2, 3, 4, 5] b₃) :
    ((su3Form ![i, j]).wedge stdSU3Omega).wedge stdSU3Omega = 0 := by
  have hassoc : ((su3Form ![i, j]).wedge stdSU3Omega).wedge stdSU3Omega =
      (su3Form ![i, j]).wedge (stdSU3Omega.wedge stdSU3Omega) := by
    ext v
    simpa using ContinuousAlternatingMap.wedge_assoc (su3Form ![i, j]) stdSU3Omega stdSU3Omega v
  have hf (c d e f : Fin 6) : Fin.append ![i, j] ![c, d, e, f] = ![i, j, c, d, e, f] := by
    ext k; fin_cases k <;> rfl
  rw [hassoc, stdSU3Omega_wedge_self, ContinuousAlternatingMap.wedge_smul_right]
  simp only [ContinuousAlternatingMap.wedge_add_right, su3Form_wedge, hf]
  rw [su3Form_eq_zero_of_eq hab₁ heq₁, su3Form_eq_zero_of_eq hab₂ heq₂,
    su3Form_eq_zero_of_eq hab₃ heq₃, add_zero, add_zero, smul_zero]

private lemma wedge_stdSU3Omega_sq_eq (α : EuclideanSpace ℝ (Fin 6) [⋀^Fin 2]→L[ℝ] ℝ) :
    (α.wedge stdSU3Omega).wedge stdSU3Omega =
      (2 * (α ![su3E 6 0, su3E 6 1] + α ![su3E 6 2, su3E 6 3] + α ![su3E 6 4, su3E 6 5])) •
        su3StdOrientation.volumeFormL := by
  have hassoc (x : EuclideanSpace ℝ (Fin 6) [⋀^Fin 2]→L[ℝ] ℝ) :
      (x.wedge stdSU3Omega).wedge stdSU3Omega = x.wedge (stdSU3Omega.wedge stdSU3Omega) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc x stdSU3Omega stdSU3Omega v
  have hf (a b c d e f : Fin 6) : Fin.append ![a, b] ![c, d, e, f] = ![a, b, c, d, e, f] := by
    ext k; fin_cases k <;> rfl
  have hvol : su3Form (id : Fin 6 → Fin 6) = su3StdOrientation.volumeFormL :=
    su3Form_id_eq_volumeFormL 6
  have w01 : ((su3Form ![0, 1]).wedge stdSU3Omega).wedge stdSU3Omega =
      (2 : ℝ) • su3StdOrientation.volumeFormL := by
    rw [hassoc, stdSU3Omega_wedge_self, ContinuousAlternatingMap.wedge_smul_right]
    simp only [ContinuousAlternatingMap.wedge_add_right, su3Form_wedge, hf]
    rw [su3Form_eq_zero_of_eq (idx := ![0, 1, 0, 1, 2, 3]) (a := 0) (b := 2) (by decide) rfl,
      su3Form_eq_zero_of_eq (idx := ![0, 1, 0, 1, 4, 5]) (a := 0) (b := 2) (by decide) rfl,
      zero_add, zero_add, ← hvol]
    congr 2; ext k; fin_cases k <;> rfl
  have w23 : ((su3Form ![2, 3]).wedge stdSU3Omega).wedge stdSU3Omega =
      (2 : ℝ) • su3StdOrientation.volumeFormL := by
    rw [hassoc, stdSU3Omega_wedge_self, ContinuousAlternatingMap.wedge_smul_right]
    simp only [ContinuousAlternatingMap.wedge_add_right, su3Form_wedge, hf]
    rw [su3Form_eq_zero_of_eq (idx := ![2, 3, 0, 1, 2, 3]) (a := 0) (b := 4) (by decide) rfl,
      su3Form_eq_zero_of_eq (idx := ![2, 3, 2, 3, 4, 5]) (a := 0) (b := 2) (by decide) rfl,
      zero_add, add_zero, ← hvol, su3Form_perm_even _ id [(0, 2), (1, 3)]
        (by ext k; fin_cases k <;> decide) (by decide) (by decide)]
  have w45 : ((su3Form ![4, 5]).wedge stdSU3Omega).wedge stdSU3Omega =
      (2 : ℝ) • su3StdOrientation.volumeFormL := by
    rw [hassoc, stdSU3Omega_wedge_self, ContinuousAlternatingMap.wedge_smul_right]
    simp only [ContinuousAlternatingMap.wedge_add_right, su3Form_wedge, hf]
    rw [su3Form_eq_zero_of_eq (idx := ![4, 5, 0, 1, 4, 5]) (a := 0) (b := 4) (by decide) rfl,
      su3Form_eq_zero_of_eq (idx := ![4, 5, 2, 3, 4, 5]) (a := 0) (b := 4) (by decide) rfl,
      add_zero, add_zero, ← hvol, su3Form_perm_even _ id [(0, 2), (1, 3), (2, 4), (3, 5)]
        (by ext k; fin_cases k <;> decide) (by decide) (by decide)]
  let z := su3Form_wedge_omega_sq_zero
  conv_lhs => rw [su3_twoForm_eq_sum α]
  simp only [ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_smul_left,
    w01, w23, w45,
    z 0 2 0 2 0 2 1 2 (by decide) rfl (by decide) rfl (by decide) rfl,
    z 0 3 0 2 0 2 1 3 (by decide) rfl (by decide) rfl (by decide) rfl,
    z 0 4 0 2 0 2 1 4 (by decide) rfl (by decide) rfl (by decide) rfl,
    z 0 5 0 2 0 2 1 5 (by decide) rfl (by decide) rfl (by decide) rfl,
    z 1 2 0 3 0 3 1 2 (by decide) rfl (by decide) rfl (by decide) rfl,
    z 1 3 0 3 0 3 1 3 (by decide) rfl (by decide) rfl (by decide) rfl,
    z 1 4 0 3 0 3 1 4 (by decide) rfl (by decide) rfl (by decide) rfl,
    z 1 5 0 3 0 3 1 5 (by decide) rfl (by decide) rfl (by decide) rfl,
    z 2 4 0 4 1 4 0 2 (by decide) rfl (by decide) rfl (by decide) rfl,
    z 2 5 0 4 1 5 0 2 (by decide) rfl (by decide) rfl (by decide) rfl,
    z 3 4 0 5 1 4 0 3 (by decide) rfl (by decide) rfl (by decide) rfl,
    z 3 5 0 5 1 5 0 3 (by decide) rfl (by decide) rfl (by decide) rfl,
    smul_zero, add_zero]
  module

/-- The standard Euclidean volume form on `EuclideanSpace ℝ (Fin 6)` is nonzero. -/
theorem su3StdOrientation_volumeFormL_ne_zero : su3StdOrientation.volumeFormL ≠ 0 := by
  intro h
  have h1 := su3StdOrientation.volumeFormL_apply_orthonormal
    (EuclideanSpace.basisFun (Fin 6) ℝ) rfl
  rw [h] at h1; change (0 : ℝ) = 1 at h1; norm_num at h1

private def su3OmegaTrace : (EuclideanSpace ℝ (Fin 6) [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun α := α ![su3E 6 0, su3E 6 1] + α ![su3E 6 2, su3E 6 3] + α ![su3E 6 4, su3E 6 5]
  map_add' _ _ := by simp only [ContinuousAlternatingMap.add_apply]; ring
  map_smul' _ _ := by
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma primitiveTwoSubmodule_stdSU3_eq_ker :
    primitiveTwoSubmodule stdSU3Omega = LinearMap.ker su3OmegaTrace := by
  ext α
  rw [mem_primitiveTwoSubmodule, isPrimitiveTwoForm_iff, wedge_stdSU3Omega_sq_eq,
    LinearMap.mem_ker, smul_eq_zero]
  refine ⟨fun h ↦ h.elim (fun h0 ↦ ?_) (fun hv ↦ absurd hv su3StdOrientation_volumeFormL_ne_zero),
    fun h ↦ Or.inl (by change 2 * su3OmegaTrace α = 0; rw [h, mul_zero])⟩
  change 2 * su3OmegaTrace α = 0 at h0; linarith

private lemma su3OmegaTrace_stdSU3Omega : su3OmegaTrace stdSU3Omega = 3 := by
  simp only [su3OmegaTrace, LinearMap.coe_mk, AddHom.coe_mk, stdSU3Omega_apply, su3E,
    EuclideanSpace.basisFun_apply]
  norm_num

/-- The real dimension of the primitive `2`-forms on `EuclideanSpace ℝ (Fin 6)` is `14`. -/
theorem finrank_primitiveTwoSubmodule_stdSU3 :
    Module.finrank ℝ (primitiveTwoSubmodule stdSU3Omega) = 14 := by
  rw [primitiveTwoSubmodule_stdSU3_eq_ker]
  have hsurj : Function.Surjective su3OmegaTrace := fun r ↦
    ⟨(r / 3) • stdSU3Omega, by rw [map_smul, su3OmegaTrace_stdSU3Omega, smul_eq_mul]; ring⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker su3OmegaTrace
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrn
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 6) [⋀^Fin 2]→L[ℝ] ℝ) = 15 := by
    rw [← (alternatingFormEquiv (EuclideanSpace ℝ (Fin 6)) 2).finrank_eq,
      exteriorPower.finrank_eq, finrank_euclideanSpace_fin]
    decide
  omega

/-- The real dimension of `[\Lambda^{1,1}_0]` on `EuclideanSpace ℝ (Fin 6)` is `8`. -/
theorem finrank_primitiveOneOneSubmodule_stdSU3 :
    Module.finrank ℝ (primitiveOneOneSubmodule stdSU3ComplexJ stdSU3Omega) = 8 := by
  let L : typeOneOneSubmodule stdSU3ComplexJ →ₗ[ℝ] ℝ :=
    su3OmegaTrace.domRestrict (typeOneOneSubmodule stdSU3ComplexJ)
  have hsurj : Function.Surjective L := fun r ↦
    ⟨⟨(r / 3) • stdSU3Omega,
      (typeOneOneSubmodule stdSU3ComplexJ).smul_mem _ stdSU3Omega_isTypeOneOne⟩, by
      change su3OmegaTrace ((r / 3) • stdSU3Omega) = r
      rw [map_smul, su3OmegaTrace_stdSU3Omega, smul_eq_mul]; ring⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    finrank_typeOneOneSubmodule_stdSU3] at hrn
  have hker : finrank ℝ (LinearMap.ker L) =
      finrank ℝ (primitiveOneOneSubmodule stdSU3ComplexJ stdSU3Omega) :=
    LinearEquiv.finrank_eq
      { toFun := fun ⟨⟨α, hα1⟩, hα2⟩ ↦ ⟨α, hα1, by
          have : α ∈ primitiveTwoSubmodule stdSU3Omega := by
            rw [primitiveTwoSubmodule_stdSU3_eq_ker]; exact hα2
          exact this⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun ⟨α, hα1, hα2⟩ ↦ ⟨⟨α, hα1⟩, by
          change su3OmegaTrace α = 0
          rw [← LinearMap.mem_ker, ← primitiveTwoSubmodule_stdSU3_eq_ker]; exact hα2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  omega

end StandardSU3

/-! ### 4. Positive and negative `[Nontrivial]` witnesses -/

section Witnesses

/-- Nonzero primitive `(1, 1)`-form `e^{01} - e^{23}` on `EuclideanSpace ℝ (Fin 6)`. -/
def stdPrimitiveOneOneWitness : EuclideanSpace ℝ (Fin 6) [⋀^Fin 2]→L[ℝ] ℝ :=
  su3Form ![0, 1] - su3Form ![2, 3]

theorem stdPrimitiveOneOneWitness_def :
    stdPrimitiveOneOneWitness = su3Form ![0, 1] - su3Form ![2, 3] := by rfl

/-- Non-`(1, 1)` witness `2`-form `e^{02}` on `EuclideanSpace ℝ (Fin 6)`. -/
def stdNonTypeOneOneWitness : EuclideanSpace ℝ (Fin 6) [⋀^Fin 2]→L[ℝ] ℝ :=
  su3Form ![0, 2]

theorem stdNonTypeOneOneWitness_def :
    stdNonTypeOneOneWitness = su3Form ![0, 2] := by rfl

/-- `stdPrimitiveOneOneWitness` is nonzero. -/
theorem stdPrimitiveOneOneWitness_ne_zero : stdPrimitiveOneOneWitness ≠ 0 := by
  intro h
  have hv := DFunLike.congr_fun h ![su3E 6 0, su3E 6 1]
  simp only [stdPrimitiveOneOneWitness, ContinuousAlternatingMap.sub_apply, su3Form_apply_two,
    su3E, EuclideanSpace.basisFun_apply] at hv
  change _ = (0 : ℝ) at hv; norm_num at hv

/-- `stdPrimitiveOneOneWitness = e^{01} - e^{23}` has type `(1, 1)`. -/
theorem stdPrimitiveOneOneWitness_isTypeOneOne :
    IsTypeOneOne stdSU3ComplexJ stdPrimitiveOneOneWitness := fun u v ↦ by
  simp only [stdPrimitiveOneOneWitness, ContinuousAlternatingMap.sub_apply, su3Form_apply_two,
    stdSU3ComplexJ_apply_zero, stdSU3ComplexJ_apply_one, stdSU3ComplexJ_apply_two,
    stdSU3ComplexJ_apply_three]
  ring

/-- `stdPrimitiveOneOneWitness = e^{01} - e^{23}` is primitive with respect to `stdSU3Omega`. -/
theorem stdPrimitiveOneOneWitness_isPrimitiveTwoForm :
    IsPrimitiveTwoForm stdSU3Omega stdPrimitiveOneOneWitness := by
  rw [isPrimitiveTwoForm_iff, wedge_stdSU3Omega_sq_eq]
  simp only [stdPrimitiveOneOneWitness, ContinuousAlternatingMap.sub_apply, su3Form_apply_two,
    su3E, EuclideanSpace.basisFun_apply]
  norm_num

/-- `stdSU3Omega` is NOT primitive with respect to itself. -/
theorem not_isPrimitiveTwoForm_stdSU3Omega : ¬ IsPrimitiveTwoForm stdSU3Omega stdSU3Omega := by
  apply not_isPrimitiveTwoForm_self
  rw [stdSU3Omega_wedge_cube]
  exact smul_ne_zero (by norm_num) su3StdOrientation_volumeFormL_ne_zero

/-- Negative witness for `IsTypeOneOne`: `e^{02}` does NOT have type `(1, 1)` for `J`. -/
theorem not_isTypeOneOne_witness : ¬ IsTypeOneOne stdSU3ComplexJ stdNonTypeOneOneWitness := by
  intro h
  have hv := h (su3E 6 0) (su3E 6 2)
  simp only [stdNonTypeOneOneWitness, su3Form_apply_two, stdSU3ComplexJ_apply_zero,
    stdSU3ComplexJ_apply_two, su3E, EuclideanSpace.basisFun_apply] at hv
  norm_num at hv

/-- Negative witness for `IsSU3Compatible`: `(ω₀, 0, 0)` is NOT compatible. -/
theorem not_isSU3Compatible_stdSU3Omega_zero_zero : ¬ IsSU3Compatible stdSU3Omega 0 0 := by
  intro h
  have hv := h.volume_eq
  rw [stdSU3Omega_wedge_cube, su3_wedge_zero_left, smul_smul] at hv
  have h4 : (4 : ℝ) • su3StdOrientation.volumeFormL = 0 := by
    rwa [show (2 / 3 : ℝ) * 6 = 4 by norm_num] at hv
  exact smul_ne_zero (by norm_num) su3StdOrientation_volumeFormL_ne_zero h4

/-- Negative witness for `IsSU3Compatible`: `(ω₀, Ω⁺₀, 2 • Ω⁻₀)` is NOT compatible. -/
theorem not_isSU3Compatible_scaled_psiMinus :
    ¬ IsSU3Compatible stdSU3Omega stdSU3PsiPlus ((2 : ℝ) • stdSU3PsiMinus) := by
  intro h
  have hv := h.volume_eq
  rw [ContinuousAlternatingMap.wedge_smul_right, stdSU3Omega_wedge_cube,
    stdSU3PsiPlus_wedge_stdSU3PsiMinus, smul_smul, smul_smul,
    show (2 / 3 : ℝ) * 6 = 4 by norm_num, show (2 : ℝ) * 4 = 8 by norm_num] at hv
  have hsub : ((4 : ℝ) - 8) • su3StdOrientation.volumeFormL = 0 := by
    rw [sub_smul]; exact sub_eq_zero.mpr hv
  exact smul_ne_zero (by norm_num) su3StdOrientation_volumeFormL_ne_zero hsub

end Witnesses

end SpecialHolonomy

end
