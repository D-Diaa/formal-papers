/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.Friedrichs
public import PaperLib.Analysis.UnboundedOperator.Sectorial

import PaperLib.Analysis.UnboundedOperator.ClosedRange
import PaperLib.Analysis.UnboundedOperator.Multiplication
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint

/-!
# The Krein–von Neumann Extension, Krein Order, and Relatively Prime Extensions

This module constructs the canonical Krein–von Neumann self-adjoint extension
`LinearPMap.kreinVonNeumannExtension` of a densely defined nonnegative symmetric partial linear
map `T` on a Hilbert space over any `RCLike` scalar field `𝕜` (covering both `ℝ` and `ℂ`),
characterizes the Krein interval `[T_K, T_F]` of all nonnegative self-adjoint extensions, proves
the domain decompositions for closed strictly positive operators, and establishes relative primality
of the Krein–von Neumann extension with every strictly positive self-adjoint extension.

## Main declarations

* `LinearPMap.kreinOrder`, `kreinOrder_def`, `kreinOrder_iff`, `kreinOrder_refl`,
  `kreinOrder_trans`, `kreinOrder_antisymm`, `isKreinVonNeumannExtension_iff_kreinOrder`:
  resolvent-based Krein–von Neumann order `A ≤_K B` between nonnegative self-adjoint operators.
* `LinearPMap.kreinVonNeumannExtension`, `le_kreinVonNeumannExtension`,
  `kreinVonNeumannExtension_le_adjoint`, `isSelfAdjoint_kreinVonNeumannExtension`,
  `isNonnegative_kreinVonNeumannExtension`, `dense_kreinVonNeumannExtension_domain`,
  `ker_adjoint_le_ker_kreinVonNeumannExtension`,
  `isKreinVonNeumannExtension_kreinVonNeumannExtension`: canonical construction `T_K = R† R`.
* `LinearPMap.kreinOrder_kreinVonNeumannExtension`, `kreinOrder_friedrichsExtension`,
  `mem_kreinInterval_iff_le`: Krein interval characterization `T ≤ B ↔ T_K ≤_K B ∧ B ≤_K T_F`.
* `LinearPMap.friedrichsExtension_eq_of_hasLowerBound`,
  `zero_mem_resolventSet_of_hasLowerBound_pos`,
  `friedrichsExtension_domain_eq_sup_resolvent_ker_adjoint`,
  `kreinVonNeumannExtension_domain_eq_sup_ker_adjoint`,
  `ker_adjoint_eq_ker_kreinVonNeumannExtension`: domain decompositions for strictly positive `T`.
* `LinearPMap.maximalCommonPart`, `RelativelyPrimeExtensions`,
  `relativelyPrimeExtensions_kreinVonNeumannExtension`,
  `relativelyPrimeExtensions_krein_friedrichs`: maximal common part and relative primality.
* `LinearPMap.kreinVonNeumannExtension_zero_euclideanSpace` and
  `exists_strictlyPositive_kreinNeqExtension_lpNat`: finite- and infinite-dimensional witnesses.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace LinearPMap

namespace LinearPMap

/-! ### Auxiliary Cauchy–Schwarz and resolvent helpers -/

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem cauchySchwarz_sesquilinear {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (b : V → V → 𝕜) (hadd_l : ∀ x y z, b (x + y) z = b x z + b y z)
    (hadd_r : ∀ x y z, b x (y + z) = b x y + b x z)
    (hsmul_l : ∀ c x y, b (c • x) y = starRingEnd 𝕜 c * b x y)
    (hsmul_r : ∀ c x y, b x (c • y) = c * b x y)
    (hsym : ∀ x y, starRingEnd 𝕜 (b y x) = b x y)
    (hnonneg : ∀ x, 0 ≤ RCLike.re (b x x)) (x y : V) :
    ‖b x y‖ ^ 2 ≤ RCLike.re (b x x) * RCLike.re (b y y) := by
  by_cases hxy : b x y = 0
  · rw [hxy, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (hnonneg x) (hnonneg y)
  · let s : 𝕜 := b x y
    let u : 𝕜 := starRingEnd 𝕜 s / ((‖s‖ : ℝ) : 𝕜)
    have hnorm : (0 : ℝ) < ‖s‖ := norm_pos_iff.mpr hxy
    have hne : ((‖s‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hnorm.ne'
    have hs_sq_conj : starRingEnd 𝕜 s * s = ((‖s‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.conj_mul, ← RCLike.ofReal_pow]
    have hu_norm : u * starRingEnd 𝕜 u = 1 := by
      simp only [u, map_div₀, RCLike.conj_conj, RCLike.conj_ofReal]
      calc (starRingEnd 𝕜 s / (‖s‖ : 𝕜)) * (s / (‖s‖ : 𝕜))
          = (starRingEnd 𝕜 s * s) / ((‖s‖ : 𝕜) ^ 2) := by ring
        _ = ((‖s‖ : 𝕜) ^ 2) / ((‖s‖ : 𝕜) ^ 2) := by rw [hs_sq_conj, RCLike.ofReal_pow]
        _ = 1 := div_self (pow_ne_zero 2 hne)
    have hu_mul : u * s = ((‖s‖ : ℝ) : 𝕜) := by
      calc u * s = (starRingEnd 𝕜 s * s) / (‖s‖ : 𝕜) := by simp only [u, div_mul_eq_mul_div]
        _ = ((‖s‖ : ℝ) : 𝕜) ^ 2 / (‖s‖ : 𝕜) := by rw [hs_sq_conj, RCLike.ofReal_pow]
        _ = (‖s‖ : 𝕜) := by rw [sq, mul_div_cancel_right₀ _ hne]
    have hquad : ∀ t : ℝ, 0 ≤ RCLike.re (b x x) - 2 * ‖s‖ * t + RCLike.re (b y y) * t ^ 2 := by
      intro t
      let v : V := x + (-(t : 𝕜) * u) • y
      have hv := hnonneg v
      have hexpand : b v v = b x x + (-(t : 𝕜) * u) * b x y +
          starRingEnd 𝕜 (-(t : 𝕜) * u) * b y x +
          (starRingEnd 𝕜 (-(t : 𝕜) * u) * (-(t : 𝕜) * u)) * b y y := by
        simp only [v, hadd_l, hadd_r, hsmul_l, hsmul_r]; ring
      have hconj_s : starRingEnd 𝕜 u * b y x = ((‖s‖ : ℝ) : 𝕜) := by
        have h1 : starRingEnd 𝕜 (u * s) = starRingEnd 𝕜 ((‖s‖ : ℝ) : 𝕜) := congrArg _ hu_mul
        rw [_root_.map_mul, RCLike.conj_ofReal] at h1
        change starRingEnd 𝕜 u * starRingEnd 𝕜 (b x y) = _ at h1
        rwa [hsym y x] at h1
      have hmid : (-(t : 𝕜) * u) * b x y + starRingEnd 𝕜 (-(t : 𝕜) * u) * b y x =
          -((2 * t * ‖s‖ : ℝ) : 𝕜) := by
        have h1 : (-(t : 𝕜) * u) * b x y = -((t : 𝕜) * (u * s)) := by ring
        have h2 : starRingEnd 𝕜 (-(t : 𝕜) * u) * b y x =
            -((t : 𝕜) * (starRingEnd 𝕜 u * b y x)) := by
          rw [_root_.map_mul, _root_.map_neg, RCLike.conj_ofReal]; ring
        rw [h1, h2, hu_mul, hconj_s]; push_cast; ring
      have htail : starRingEnd 𝕜 (-(t : 𝕜) * u) * (-(t : 𝕜) * u) = ((t ^ 2 : ℝ) : 𝕜) := by
        rw [_root_.map_mul, _root_.map_neg, RCLike.conj_ofReal]
        calc (-(t : 𝕜) * starRingEnd 𝕜 u) * (-(t : 𝕜) * u)
            = (t : 𝕜) ^ 2 * (u * starRingEnd 𝕜 u) := by ring
          _ = ((t ^ 2 : ℝ) : 𝕜) := by rw [hu_norm, mul_one]; push_cast; ring
      rw [hexpand, add_assoc (b x x), hmid, htail, _root_.map_add, _root_.map_add,
        _root_.map_neg, RCLike.ofReal_re, RCLike.re_ofReal_mul] at hv
      change 0 ≤ RCLike.re (b x x) + -((2 * t * ‖s‖ : ℝ)) + t ^ 2 * RCLike.re (b y y) at hv
      linarith
    by_cases hy0 : RCLike.re (b y y) = 0
    · have hbad := hquad ((RCLike.re (b x x) + 1) / (2 * ‖s‖))
      rw [hy0, zero_mul, add_zero] at hbad
      have h2s : (2 * ‖s‖) ≠ 0 := by positivity
      have hsimp : 2 * ‖s‖ * ((RCLike.re (b x x) + 1) / (2 * ‖s‖)) = RCLike.re (b x x) + 1 := by
        field_simp [h2s]
      linarith
    · have hypos : 0 < RCLike.re (b y y) := lt_of_le_of_ne (hnonneg y) (Ne.symm hy0)
      have hmul : 0 ≤ RCLike.re (b y y) *
          (RCLike.re (b x x) - 2 * ‖s‖ * (‖s‖ / RCLike.re (b y y)) +
            RCLike.re (b y y) * (‖s‖ / RCLike.re (b y y)) ^ 2) :=
        mul_nonneg hypos.le (hquad (‖s‖ / RCLike.re (b y y)))
      have hne : RCLike.re (b y y) ≠ 0 := hypos.ne'
      have hring : RCLike.re (b y y) *
          (RCLike.re (b x x) - 2 * ‖s‖ * (‖s‖ / RCLike.re (b y y)) +
            RCLike.re (b y y) * (‖s‖ / RCLike.re (b y y)) ^ 2) =
          RCLike.re (b x x) * RCLike.re (b y y) - ‖s‖ ^ 2 := by
        field_simp [hne]; ring
      rw [hring] at hmul
      change ‖s‖ ^ 2 ≤ RCLike.re (b x x) * RCLike.re (b y y)
      linarith

private theorem cauchySchwarz_inner_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {T : H →ₗ.[𝕜] H} (hsym : T.IsFormalAdjoint T)
    (hpos : T.IsNonnegative) (x y : T.domain) :
    ‖⟪(x : H), T y⟫_𝕜‖ ^ 2 ≤ RCLike.re ⟪(x : H), T x⟫_𝕜 * RCLike.re ⟪(y : H), T y⟫_𝕜 :=
  cauchySchwarz_sesquilinear (𝕜 := 𝕜) (V := T.domain) (fun u v ↦ ⟪(u : H), T v⟫_𝕜)
    (fun u v w ↦ by rw [Submodule.coe_add, inner_add_left])
    (fun u v w ↦ by rw [map_add, inner_add_right])
    (fun c u v ↦ by rw [Submodule.coe_smul, inner_smul_left])
    (fun c u v ↦ by rw [map_smul, inner_smul_right])
    (fun u v ↦ by rw [inner_conj_symm, hsym u v])
    hpos.re_inner_nonneg x y

private theorem eq_zero_of_dense_inner_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {D : Submodule 𝕜 H} (hd : Dense (D : Set H)) {w : H}
    (hw : ∀ v : D, ⟪w, (v : H)⟫_𝕜 = 0) : w = 0 := by
  have hcl : _root_.IsClosed {x : H | ⟪w, x⟫_𝕜 = 0} :=
    isClosed_singleton.preimage (continuous_const.inner continuous_id)
  have huniv : Set.univ ⊆ {x : H | ⟪w, x⟫_𝕜 = 0} :=
    hd.closure_eq ▸ closure_minimal (fun v hv ↦ hw ⟨v, hv⟩) hcl
  exact inner_self_eq_zero.mp (huniv (Set.mem_univ w))

private theorem apply_add_smul_neg_resolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {B : H →ₗ.[𝕜] H} {c : ℝ}
    (hmem : -(c : 𝕜) ∈ B.resolventSet) (x : H) :
    let u : B.domain := -⟨B.resolvent (-(c : 𝕜)) x, resolvent_mem_domain hmem x⟩
    B u + (c : 𝕜) • (u : H) = x := by
  intro u
  let r : B.domain := ⟨B.resolvent (-(c : 𝕜)) x, resolvent_mem_domain hmem x⟩
  have h0 : -(c : 𝕜) • (r : H) - B r = x := smul_sub_apply_resolvent hmem x
  have hBu : B u = -B r := map_neg B r
  have hcoe : (u : H) = -(r : H) := rfl
  rw [hBu, hcoe, smul_neg, ← neg_smul, ← h0]
  abel

private theorem eq_of_re_inner_eq_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {R₁ R₂ : H →L[𝕜] H}
    (h₁ : IsSelfAdjoint R₁) (h₂ : IsSelfAdjoint R₂)
    (heq : ∀ x : H, RCLike.re ⟪x, R₁ x⟫_𝕜 = RCLike.re ⟪x, R₂ x⟫_𝕜) : R₁ = R₂ := by
  let D : H →L[𝕜] H := R₁ - R₂
  have hD_adj : D.adjoint = D := ContinuousLinearMap.isSelfAdjoint_iff'.mp (h₁.sub h₂)
  have hD_sym : ∀ u v : H, ⟪D u, v⟫_𝕜 = ⟪u, D v⟫_𝕜 := fun u v ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, hD_adj]
  have hD_quad : ∀ u : H, ⟪u, D u⟫_𝕜 = 0 := fun u ↦ by
    apply RCLike.ext
    · simp only [D, _root_.sub_apply, inner_sub_right, _root_.map_sub, heq u, sub_self,
        _root_.map_zero]
    · rw [_root_.map_zero]
      exact RCLike.conj_eq_iff_im.mp (by rw [inner_conj_symm, hD_sym])
  have hD_zero : D = 0 := by
    ext x
    have hpol : ∀ u v : H, RCLike.re ⟪u, D v⟫_𝕜 = 0 := fun u v ↦ by
      have h1 : ⟪u + v, D (u + v)⟫_𝕜 = 0 := hD_quad (u + v)
      rw [D.map_add, inner_add_left, inner_add_right, inner_add_right, hD_quad u, hD_quad v,
        zero_add, add_zero] at h1
      have hsym_re : RCLike.re ⟪v, D u⟫_𝕜 = RCLike.re ⟪u, D v⟫_𝕜 := by
        rw [← hD_sym v u, ← inner_conj_symm (D v) u, RCLike.conj_re]
      have hre := congrArg RCLike.re h1
      rw [_root_.map_add, _root_.map_zero, hsym_re] at hre
      linarith
    have hnorm : RCLike.re ⟪D x, D x⟫_𝕜 = 0 := hpol (D x) x
    rw [← InnerProductSpace.norm_sq_eq_re_inner] at hnorm
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (D x)])
  exact sub_eq_zero.mp hD_zero

private theorem eq_of_resolvent_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {B₁ B₂ : H →ₗ.[𝕜] H} {z : 𝕜}
    (h₁ : z ∈ B₁.resolventSet) (h₂ : z ∈ B₂.resolventSet)
    (heq : B₁.resolvent z = B₂.resolvent z) : B₁ = B₂ := by
  refine LinearPMap.ext ?_ ?_
  · ext x
    constructor
    · intro hx
      have hval : B₁.resolvent z (z • x - B₁ ⟨x, hx⟩) = x := resolvent_smul_sub_apply h₁ ⟨x, hx⟩
      rw [heq] at hval; rw [← hval]; exact resolvent_mem_domain h₂ _
    · intro hx
      have hval : B₂.resolvent z (z • x - B₂ ⟨x, hx⟩) = x := resolvent_smul_sub_apply h₂ ⟨x, hx⟩
      rw [← heq] at hval; rw [← hval]; exact resolvent_mem_domain h₁ _
  · intro x hx₁ hx₂
    let u₁ : B₁.domain := ⟨x, hx₁⟩; let u₂ : B₂.domain := ⟨x, hx₂⟩
    let w : H := z • x - B₁ u₁
    have h1x : x = B₁.resolvent z w := (resolvent_smul_sub_apply h₁ u₁).symm
    have h2x : x = B₂.resolvent z w := h1x.trans (congrArg (fun R ↦ R w) heq)
    have hB₁ : B₁ u₁ = z • B₁.resolvent z w - w := by
      rw [show u₁ = ⟨B₁.resolvent z w, resolvent_mem_domain h₁ w⟩ from Subtype.ext h1x,
        apply_resolvent h₁ w]
    have hB₂ : B₂ u₂ = z • B₂.resolvent z w - w := by
      rw [show u₂ = ⟨B₂.resolvent z w, resolvent_mem_domain h₂ w⟩ from Subtype.ext h2x,
        apply_resolvent h₂ w]
    change B₁ u₁ = B₂ u₂; rw [hB₁, hB₂, heq]

end Helpers

/-! ### Krein–von Neumann order between nonnegative self-adjoint operators -/

section KreinOrder

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Krein–von Neumann order** between nonnegative operators: `A.kreinOrder B` (`A ≤_K B`) means
`RCLike.re ⟪x, -B.resolvent (-c) x⟫_𝕜 ≤ RCLike.re ⟪x, -A.resolvent (-c) x⟫_𝕜` for all `c > 0` and
all `x : H`, i.e., `(B + c I)⁻¹ ≤ (A + c I)⁻¹` in quadratic-form order. -/
def kreinOrder (A B : H →ₗ.[𝕜] H) : Prop :=
  ∀ (c : ℝ), 0 < c → ∀ x : H,
    RCLike.re ⟪x, -(B.resolvent (-(c : 𝕜)) x)⟫_𝕜 ≤
      RCLike.re ⟪x, -(A.resolvent (-(c : 𝕜)) x)⟫_𝕜

theorem kreinOrder_def (A B : H →ₗ.[𝕜] H) :
    A.kreinOrder B ↔
      ∀ (c : ℝ), 0 < c → ∀ x : H,
        RCLike.re ⟪x, -(B.resolvent (-(c : 𝕜)) x)⟫_𝕜 ≤
          RCLike.re ⟪x, -(A.resolvent (-(c : 𝕜)) x)⟫_𝕜 := Iff.rfl

@[simp, grind =]
theorem kreinOrder_iff (A B : H →ₗ.[𝕜] H) :
    A.kreinOrder B ↔
      ∀ (c : ℝ), 0 < c → ∀ x : H,
        RCLike.re ⟪x, -(B.resolvent (-(c : 𝕜)) x)⟫_𝕜 ≤
          RCLike.re ⟪x, -(A.resolvent (-(c : 𝕜)) x)⟫_𝕜 := Iff.rfl

/-- Reflexivity of the Krein order. -/
theorem kreinOrder_refl (A : H →ₗ.[𝕜] H) : A.kreinOrder A := fun _ _ _ ↦ le_rfl

/-- Transitivity of the Krein order. -/
theorem kreinOrder_trans {A B C : H →ₗ.[𝕜] H} (hAB : A.kreinOrder B) (hBC : B.kreinOrder C) :
    A.kreinOrder C := fun c hc x ↦ (hBC c hc x).trans (hAB c hc x)

/-- Antisymmetry of the Krein order among nonnegative self-adjoint operators. -/
theorem kreinOrder_antisymm [CompleteSpace H] {A B : H →ₗ.[𝕜] H}
    (hAsa : IsSelfAdjoint A) (hApos : A.IsNonnegative)
    (hBsa : IsSelfAdjoint B) (hBpos : B.IsNonnegative)
    (hAB : A.kreinOrder B) (hBA : B.kreinOrder A) : A = B := by
  have hmemA : -(1 : 𝕜) ∈ A.resolventSet := by
    simpa only [map_one] using hAsa.neg_ofReal_mem_resolventSet_of_isNonnegative hApos zero_lt_one
  have hmemB : -(1 : 𝕜) ∈ B.resolventSet := by
    simpa only [map_one] using hBsa.neg_ofReal_mem_resolventSet_of_isNonnegative hBpos zero_lt_one
  have hquad : ∀ x : H,
      RCLike.re ⟪x, A.resolvent (-(1 : 𝕜)) x⟫_𝕜 =
        RCLike.re ⟪x, B.resolvent (-(1 : 𝕜)) x⟫_𝕜 := fun x ↦ by
    have h1 := hAB 1 zero_lt_one x
    have h2 := hBA 1 zero_lt_one x
    simp only [map_one, inner_neg_right, _root_.map_neg, neg_le_neg_iff] at h1 h2
    exact le_antisymm h1 h2
  exact eq_of_resolvent_eq hmemA hmemB
    (eq_of_re_inner_eq_of_isSelfAdjoint (hAsa.isSelfAdjoint_resolvent hmemA (by simp))
      (hBsa.isSelfAdjoint_resolvent hmemB (by simp)) hquad)

/-- Equivalence between `IsKreinVonNeumannExtension` and minimality in `kreinOrder`. -/
theorem isKreinVonNeumannExtension_iff_kreinOrder [CompleteSpace H] (A AK : H →ₗ.[𝕜] H) :
    A.IsKreinVonNeumannExtension AK ↔
      A ≤ AK ∧ IsSelfAdjoint AK ∧ AK.IsNonnegative ∧
        ∀ B : H →ₗ.[𝕜] H, A ≤ B → IsSelfAdjoint B → B.IsNonnegative → AK.kreinOrder B := by
  rw [isKreinVonNeumannExtension_iff]; rfl

end KreinOrder

/-! ### Canonical Krein–von Neumann extension via `R† R` -/

section KreinConstruction

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Private wrapper equipping `T.domain ⧸ ker(T)` with the inner product `⟪x, T y⟫_𝕜` without
polluting quotient types with global instances. -/
private structure KreinDom (T : H →ₗ.[𝕜] H) (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) where
  val : T.domain ⧸ LinearMap.ker T.toFun

private theorem KreinDom.ext {T : H →ₗ.[𝕜] H} {hd : Dense (T.domain : Set H)}
    {hsym : T.IsFormalAdjoint T} {hpos : T.IsNonnegative}
    {x y : KreinDom T hd hsym hpos} (h : x.val = y.val) : x = y := by cases x; cases y; congr

private instance instAddCommGroupKreinDom {T : H →ₗ.[𝕜] H} {hd : Dense (T.domain : Set H)}
    {hsym : T.IsFormalAdjoint T} {hpos : T.IsNonnegative} :
    AddCommGroup (KreinDom T hd hsym hpos) where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := KreinDom.ext (add_assoc _ _ _)
  zero_add _ := KreinDom.ext (zero_add _); add_zero _ := KreinDom.ext (add_zero _)
  add_comm _ _ := KreinDom.ext (add_comm _ _); neg_add_cancel _ := KreinDom.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := KreinDom.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := KreinDom.ext (zero_nsmul _); nsmul_succ _ _ := KreinDom.ext (succ_nsmul _ _)
  zsmul_zero' _ := KreinDom.ext (zero_zsmul _)
  zsmul_succ' _ _ := KreinDom.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := KreinDom.ext (SubNegMonoid.zsmul_neg' _ _)

private instance instModuleKreinDom {T : H →ₗ.[𝕜] H} {hd : Dense (T.domain : Set H)}
    {hsym : T.IsFormalAdjoint T} {hpos : T.IsNonnegative} :
    Module 𝕜 (KreinDom T hd hsym hpos) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := KreinDom.ext (one_smul _ _); mul_smul _ _ _ := KreinDom.ext (mul_smul _ _ _)
  smul_zero _ := KreinDom.ext (smul_zero _); smul_add _ _ _ := KreinDom.ext (smul_add _ _ _)
  add_smul _ _ _ := KreinDom.ext (add_smul _ _ _); zero_smul _ := KreinDom.ext (zero_smul _ _)

private theorem inner_apply_eq_of_mkQ_eq {T : H →ₗ.[𝕜] H} (hsym : T.IsFormalAdjoint T)
    {x₁ x₂ y₁ y₂ : T.domain}
    (hx : (LinearMap.ker T.toFun).mkQ x₁ = (LinearMap.ker T.toFun).mkQ x₂)
    (hy : (LinearMap.ker T.toFun).mkQ y₁ = (LinearMap.ker T.toFun).mkQ y₂) :
    ⟪(x₁ : H), T y₁⟫_𝕜 = ⟪(x₂ : H), T y₂⟫_𝕜 := by
  change Submodule.Quotient.mk x₁ = Submodule.Quotient.mk x₂ at hx
  change Submodule.Quotient.mk y₁ = Submodule.Quotient.mk y₂ at hy
  simp only [Submodule.Quotient.eq, LinearMap.mem_ker, toFun_eq_coe] at hx hy
  have h1 : T x₁ = T x₂ := sub_eq_zero.mp (by simpa only [map_sub] using hx)
  have h2 : T y₁ = T y₂ := sub_eq_zero.mp (by simpa only [map_sub] using hy)
  calc ⟪(x₁ : H), T y₁⟫_𝕜
      = ⟪(x₁ : H), T y₂⟫_𝕜 := by rw [h2]
    _ = ⟪T x₁, (y₂ : H)⟫_𝕜 := (hsym x₁ y₂).symm
    _ = ⟪T x₂, (y₂ : H)⟫_𝕜 := by rw [h1]
    _ = ⟪(x₂ : H), T y₂⟫_𝕜 := hsym x₂ y₂

private def kreinPreInner {T : H →ₗ.[𝕜] H} {hd : Dense (T.domain : Set H)}
    {hsym : T.IsFormalAdjoint T} {hpos : T.IsNonnegative}
    (x y : KreinDom T hd hsym hpos) : 𝕜 :=
  Quotient.liftOn₂ x.val y.val (fun u v ↦ ⟪(u : H), T v⟫_𝕜)
    fun _ _ _ _ hu hv ↦ inner_apply_eq_of_mkQ_eq hsym
      (Quotient.sound hu) (Quotient.sound hv)

private theorem kreinPreInner_mk {T : H →ₗ.[𝕜] H} {hd : Dense (T.domain : Set H)}
    {hsym : T.IsFormalAdjoint T} {hpos : T.IsNonnegative} (u v : T.domain) :
    kreinPreInner (⟨(LinearMap.ker T.toFun).mkQ u⟩ : KreinDom T hd hsym hpos)
      ⟨(LinearMap.ker T.toFun).mkQ v⟩ = ⟪(u : H), T v⟫_𝕜 := rfl

private theorem KreinDom.exists_mkQ {T : H →ₗ.[𝕜] H} {hd : Dense (T.domain : Set H)}
    {hsym : T.IsFormalAdjoint T} {hpos : T.IsNonnegative} (x : KreinDom T hd hsym hpos) :
    ∃ u : T.domain, x = ⟨(LinearMap.ker T.toFun).mkQ u⟩ := by
  rcases Quotient.exists_rep x.val with ⟨u, hu⟩
  exact ⟨u, KreinDom.ext hu.symm⟩

@[instance_reducible]
private def kreinCore (T : H →ₗ.[𝕜] H) (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) :
    InnerProductSpace.Core 𝕜 (KreinDom T hd hsym hpos) where
  inner := kreinPreInner
  conj_inner_symm x y := by
    obtain ⟨u, rfl⟩ := KreinDom.exists_mkQ x
    obtain ⟨v, rfl⟩ := KreinDom.exists_mkQ y
    rw [kreinPreInner_mk, kreinPreInner_mk, inner_conj_symm, hsym u v]
  re_inner_nonneg x := by
    obtain ⟨u, rfl⟩ := KreinDom.exists_mkQ x
    rw [kreinPreInner_mk]
    exact hpos.re_inner_nonneg u
  add_left x y z := by
    obtain ⟨u, rfl⟩ := KreinDom.exists_mkQ x
    obtain ⟨v, rfl⟩ := KreinDom.exists_mkQ y
    obtain ⟨w, rfl⟩ := KreinDom.exists_mkQ z
    have hxy : (⟨(LinearMap.ker T.toFun).mkQ u⟩ : KreinDom T hd hsym hpos) +
        ⟨(LinearMap.ker T.toFun).mkQ v⟩ = ⟨(LinearMap.ker T.toFun).mkQ (u + v)⟩ := KreinDom.ext rfl
    rw [hxy, kreinPreInner_mk, kreinPreInner_mk, kreinPreInner_mk, Submodule.coe_add,
      inner_add_left]
  smul_left x y r := by
    obtain ⟨u, rfl⟩ := KreinDom.exists_mkQ x
    obtain ⟨v, rfl⟩ := KreinDom.exists_mkQ y
    have hrx : r • (⟨(LinearMap.ker T.toFun).mkQ u⟩ : KreinDom T hd hsym hpos) =
        ⟨(LinearMap.ker T.toFun).mkQ (r • u)⟩ := KreinDom.ext rfl
    rw [hrx, kreinPreInner_mk, kreinPreInner_mk, Submodule.coe_smul, inner_smul_left]
  definite x hx := by
    obtain ⟨u, rfl⟩ := KreinDom.exists_mkQ x
    rw [kreinPreInner_mk] at hx
    have hre : RCLike.re ⟪(u : H), T u⟫_𝕜 = 0 := by rw [hx, _root_.map_zero]
    have hTu0 : T u = 0 := eq_zero_of_dense_inner_eq_zero hd fun v ↦ by
      have hcs := cauchySchwarz_inner_apply hsym hpos u v
      rw [hre, zero_mul] at hcs
      rw [hsym u v]
      exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg ⟪(u : H), T v⟫_𝕜])
    exact KreinDom.ext ((Submodule.Quotient.mk_eq_zero _).mpr hTu0)

private instance instNormedAddCommGroupKreinDom {T : H →ₗ.[𝕜] H}
    {hd : Dense (T.domain : Set H)} {hsym : T.IsFormalAdjoint T} {hpos : T.IsNonnegative} :
    NormedAddCommGroup (KreinDom T hd hsym hpos) :=
  (kreinCore T hd hsym hpos).toNormedAddCommGroup

private instance instInnerProductSpaceKreinDom {T : H →ₗ.[𝕜] H}
    {hd : Dense (T.domain : Set H)} {hsym : T.IsFormalAdjoint T} {hpos : T.IsNonnegative} :
    InnerProductSpace 𝕜 (KreinDom T hd hsym hpos) :=
  let _ := kreinCore T hd hsym hpos
  { toInner := (kreinCore T hd hsym hpos).toInner
    norm_smul_le := (InnerProductSpace.Core.toNormedSpace (𝕜 := 𝕜)).norm_smul_le
    norm_sq_eq_re_inner x := Real.sq_sqrt ((kreinCore T hd hsym hpos).re_inner_nonneg x)
    conj_inner_symm := (kreinCore T hd hsym hpos).conj_inner_symm
    add_left := (kreinCore T hd hsym hpos).add_left
    smul_left := (kreinCore T hd hsym hpos).smul_left }

private def kreinIncl (T : H →ₗ.[𝕜] H) (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) :
    T.domain →ₗ[𝕜] UniformSpace.Completion (KreinDom T hd hsym hpos) where
  toFun u := (⟨(LinearMap.ker T.toFun).mkQ u⟩ : KreinDom T hd hsym hpos)
  map_add' u v := by
    have hq : (⟨(LinearMap.ker T.toFun).mkQ (u + v)⟩ : KreinDom T hd hsym hpos) =
        ⟨(LinearMap.ker T.toFun).mkQ u⟩ + ⟨(LinearMap.ker T.toFun).mkQ v⟩ := KreinDom.ext rfl
    change ((⟨(LinearMap.ker T.toFun).mkQ (u + v)⟩ : KreinDom T hd hsym hpos) :
      UniformSpace.Completion (KreinDom T hd hsym hpos)) = _
    rw [hq, UniformSpace.Completion.coe_add]
  map_smul' c u := by
    have hq : (⟨(LinearMap.ker T.toFun).mkQ (c • u)⟩ : KreinDom T hd hsym hpos) =
        c • ⟨(LinearMap.ker T.toFun).mkQ u⟩ := KreinDom.ext rfl
    change ((⟨(LinearMap.ker T.toFun).mkQ (c • u)⟩ : KreinDom T hd hsym hpos) :
      UniformSpace.Completion (KreinDom T hd hsym hpos)) = _
    rw [hq, UniformSpace.Completion.coe_smul]
    rfl

private theorem inner_kreinIncl {T : H →ₗ.[𝕜] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) (u v : T.domain) :
    ⟪kreinIncl T hd hsym hpos u, kreinIncl T hd hsym hpos v⟫_𝕜 = ⟪(u : H), T v⟫_𝕜 := by
  change ⟪((⟨(LinearMap.ker T.toFun).mkQ u⟩ : KreinDom T hd hsym hpos) :
      UniformSpace.Completion (KreinDom T hd hsym hpos)),
    ((⟨(LinearMap.ker T.toFun).mkQ v⟩ : KreinDom T hd hsym hpos) :
      UniformSpace.Completion (KreinDom T hd hsym hpos))⟫_𝕜 = _
  rw [UniformSpace.Completion.inner_coe]
  exact kreinPreInner_mk u v

private theorem norm_sq_kreinIncl {T : H →ₗ.[𝕜] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) (u : T.domain) :
    ‖kreinIncl T hd hsym hpos u‖ ^ 2 = RCLike.re ⟪(u : H), T u⟫_𝕜 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), inner_kreinIncl]

private theorem apply_eq_of_kreinIncl_eq {T : H →ₗ.[𝕜] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) {u₁ u₂ : T.domain}
    (h : kreinIncl T hd hsym hpos u₁ = kreinIncl T hd hsym hpos u₂) : T u₁ = T u₂ := by
  have hsub : kreinIncl T hd hsym hpos (u₁ - u₂) = 0 := by
    rw [(kreinIncl T hd hsym hpos).map_sub, h, sub_self]
  have hnorm : RCLike.re ⟪((u₁ - u₂ : T.domain) : H), T (u₁ - u₂)⟫_𝕜 = 0 := by
    rw [← norm_sq_kreinIncl hd hsym hpos (u₁ - u₂), hsub, norm_zero, zero_pow two_ne_zero]
  have h0 : T (u₁ - u₂) = 0 := eq_zero_of_dense_inner_eq_zero hd fun v ↦ by
    have hcs := cauchySchwarz_inner_apply hsym hpos (u₁ - u₂) v
    rw [hnorm, zero_mul] at hcs
    rw [hsym (u₁ - u₂) v]
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg ⟪((u₁ - u₂ : T.domain) : H), T v⟫_𝕜])
  exact sub_eq_zero.mp (by simpa only [map_sub] using h0)

private def kreinMap (T : H →ₗ.[𝕜] H) (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) :
    UniformSpace.Completion (KreinDom T hd hsym hpos) →ₗ.[𝕜] H where
  domain := LinearMap.range (kreinIncl T hd hsym hpos)
  toFun :=
    { toFun := fun w ↦ T (LinearMap.mem_range.mp w.2).choose
      map_add' := fun w₁ w₂ ↦ by
        let u₁ := (LinearMap.mem_range.mp w₁.2).choose
        let u₂ := (LinearMap.mem_range.mp w₂.2).choose
        let u₁₂ := (LinearMap.mem_range.mp (w₁ + w₂).2).choose
        have h1 : kreinIncl T hd hsym hpos u₁ = w₁ := (LinearMap.mem_range.mp w₁.2).choose_spec
        have h2 : kreinIncl T hd hsym hpos u₂ = w₂ := (LinearMap.mem_range.mp w₂.2).choose_spec
        have h12 : kreinIncl T hd hsym hpos u₁₂ = (w₁ : _) + (w₂ : _) :=
          (LinearMap.mem_range.mp (w₁ + w₂).2).choose_spec
        have heq : kreinIncl T hd hsym hpos u₁₂ = kreinIncl T hd hsym hpos (u₁ + u₂) := by
          rw [(kreinIncl T hd hsym hpos).map_add, h1, h2, h12]
        rw [apply_eq_of_kreinIncl_eq hd hsym hpos heq, map_add]
      map_smul' := fun c w ↦ by
        let u := (LinearMap.mem_range.mp w.2).choose
        let u' := (LinearMap.mem_range.mp (c • w).2).choose
        have h1 : kreinIncl T hd hsym hpos u = w := (LinearMap.mem_range.mp w.2).choose_spec
        have h' : kreinIncl T hd hsym hpos u' = c • (w : _) :=
          (LinearMap.mem_range.mp (c • w).2).choose_spec
        have heq : kreinIncl T hd hsym hpos u' = kreinIncl T hd hsym hpos (c • u) := by
          rw [(kreinIncl T hd hsym hpos).map_smul, h1, h']
        rw [RingHom.id_apply, apply_eq_of_kreinIncl_eq hd hsym hpos heq, map_smul] }

private theorem kreinMap_apply_kreinIncl {T : H →ₗ.[𝕜] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) (u : T.domain) :
    kreinMap T hd hsym hpos
        ⟨kreinIncl T hd hsym hpos u, LinearMap.mem_range_self _ u⟩ = T u :=
  apply_eq_of_kreinIncl_eq hd hsym hpos
    (LinearMap.mem_range.mp (LinearMap.mem_range_self (kreinIncl T hd hsym hpos) u)).choose_spec

private theorem dense_kreinMap_domain {T : H →ₗ.[𝕜] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) :
    Dense ((kreinMap T hd hsym hpos).domain : Set
      (UniformSpace.Completion (KreinDom T hd hsym hpos))) := by
  have hrange : Set.range (fun x : KreinDom T hd hsym hpos ↦
        (x : UniformSpace.Completion (KreinDom T hd hsym hpos))) ⊆
      ((kreinMap T hd hsym hpos).domain :
        Set (UniformSpace.Completion (KreinDom T hd hsym hpos))) := by
    rintro _ ⟨x, rfl⟩
    rcases Quotient.exists_rep x.val with ⟨u, hu⟩
    rw [KreinDom.ext hu.symm]
    exact LinearMap.mem_range_self (kreinIncl T hd hsym hpos) u
  exact Dense.mono hrange UniformSpace.Completion.denseRange_coe

private def kreinFactor (T : H →ₗ.[𝕜] H) (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) :
    H →ₗ.[𝕜] UniformSpace.Completion (KreinDom T hd hsym hpos) :=
  (kreinMap T hd hsym hpos)†

private theorem kreinFactor_isClosed {T : H →ₗ.[𝕜] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) :
    (kreinFactor T hd hsym hpos).IsClosed :=
  adjoint_isClosed (dense_kreinMap_domain hd hsym hpos)

private theorem mem_kreinFactor_domain_of_mem {T : H →ₗ.[𝕜] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) (u : T.domain) :
    (u : H) ∈ (kreinFactor T hd hsym hpos).domain := by
  refine mem_adjoint_domain_of_exists (u : H) ⟨kreinIncl T hd hsym hpos u, fun w ↦ ?_⟩
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp w.2
  have hw : w = ⟨kreinIncl T hd hsym hpos v, LinearMap.mem_range_self _ v⟩ := Subtype.ext hv.symm
  rw [hw, kreinMap_apply_kreinIncl]
  exact inner_kreinIncl hd hsym hpos u v

private theorem kreinFactor_apply_of_mem {T : H →ₗ.[𝕜] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) (u : T.domain) :
    kreinFactor T hd hsym hpos
        ⟨(u : H), mem_kreinFactor_domain_of_mem hd hsym hpos u⟩ =
      kreinIncl T hd hsym hpos u :=
  adjoint_apply_eq (dense_kreinMap_domain hd hsym hpos) _ fun w ↦ by
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp w.2
    have hw : w = ⟨kreinIncl T hd hsym hpos v, LinearMap.mem_range_self _ v⟩ := Subtype.ext hv.symm
    rw [hw, kreinMap_apply_kreinIncl]
    exact inner_kreinIncl hd hsym hpos u v

private theorem dense_kreinFactor_domain {T : H →ₗ.[𝕜] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) :
    Dense ((kreinFactor T hd hsym hpos).domain : Set H) :=
  hd.mono fun _ hx ↦ mem_kreinFactor_domain_of_mem hd hsym hpos ⟨_, hx⟩

section CompleteConstruction

variable [CompleteSpace H]

private theorem kreinMap_le_kreinFactor_adjoint {T : H →ₗ.[𝕜] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) :
    kreinMap T hd hsym hpos ≤ (kreinFactor T hd hsym hpos)† :=
  (adjoint_isFormalAdjoint (dense_kreinMap_domain hd hsym hpos)).le_adjoint
    (dense_kreinFactor_domain hd hsym hpos)

/-- **Canonical Krein–von Neumann self-adjoint extension.** Given a densely defined nonnegative
symmetric operator `T`, `kreinVonNeumannExtension T hd hsym hpos` is constructed as `R† R` where
`R = T_S†` is the adjoint of the natural map `T_S : [u] ↦ T u` from the completion of
`dom(T) / ker(T)` in the energy form `⟪u, T v⟫_𝕜` into `H`. -/
def kreinVonNeumannExtension (T : H →ₗ.[𝕜] H) (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) : H →ₗ.[𝕜] H :=
  (kreinFactor T hd hsym hpos).adjointComp

private theorem kreinVonNeumannExtension_apply {T : H →ₗ.[𝕜] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative)
    (x : (kreinVonNeumannExtension T hd hsym hpos).domain) :
    kreinVonNeumannExtension T hd hsym hpos x =
      (kreinFactor T hd hsym hpos)†
        ⟨kreinFactor T hd hsym hpos ⟨(x : H), adjointComp_domain_le _ x.2⟩,
          (mem_adjointComp_domain.mp x.2).choose_spec⟩ :=
  adjointComp_apply (kreinFactor T hd hsym hpos) x

/-- The Krein–von Neumann extension extends `T`. -/
theorem le_kreinVonNeumannExtension (T : H →ₗ.[𝕜] H) (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) :
    T ≤ kreinVonNeumannExtension T hd hsym hpos := by
  have hle : kreinMap T hd hsym hpos ≤ (kreinFactor T hd hsym hpos)† :=
    kreinMap_le_kreinFactor_adjoint hd hsym hpos
  refine ⟨fun x hx ↦ mem_adjointComp_domain.mpr
      ⟨mem_kreinFactor_domain_of_mem hd hsym hpos ⟨x, hx⟩, ?_⟩, fun x y hxy ↦ ?_⟩
  · rw [kreinFactor_apply_of_mem hd hsym hpos ⟨x, hx⟩]
    exact hle.1 (LinearMap.mem_range_self (kreinIncl T hd hsym hpos) ⟨x, hx⟩)
  · rw [kreinVonNeumannExtension_apply]
    have hRx : (kreinFactor T hd hsym hpos) ⟨(y : H), adjointComp_domain_le _ y.2⟩ =
        kreinIncl T hd hsym hpos x := by
      have hyx : (⟨(y : H), adjointComp_domain_le _ y.2⟩ :
          (kreinFactor T hd hsym hpos).domain) =
          ⟨(x : H), mem_kreinFactor_domain_of_mem hd hsym hpos x⟩ := Subtype.ext hxy.symm
      rw [hyx, kreinFactor_apply_of_mem]
    have happly : (kreinFactor T hd hsym hpos)†
        ⟨(kreinFactor T hd hsym hpos) ⟨(y : H), adjointComp_domain_le _ y.2⟩,
          (mem_adjointComp_domain.mp y.2).choose_spec⟩ =
        (kreinFactor T hd hsym hpos)†
          ⟨kreinIncl T hd hsym hpos x, hle.1 (LinearMap.mem_range_self _ x)⟩ := by
      congr 1; exact Subtype.ext hRx
    rw [happly, ← hle.2 (x := ⟨kreinIncl T hd hsym hpos x, LinearMap.mem_range_self _ x⟩) rfl,
      kreinMap_apply_kreinIncl]

/-- `kreinVonNeumannExtension` is self-adjoint (by von Neumann's theorem for `R† R`). -/
theorem isSelfAdjoint_kreinVonNeumannExtension (T : H →ₗ.[𝕜] H) (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) :
    IsSelfAdjoint (kreinVonNeumannExtension T hd hsym hpos) :=
  isSelfAdjoint_adjointComp (kreinFactor T hd hsym hpos)
    (kreinFactor_isClosed hd hsym hpos) (dense_kreinFactor_domain hd hsym hpos)

/-- `kreinVonNeumannExtension` is nonnegative. -/
theorem isNonnegative_kreinVonNeumannExtension (T : H →ₗ.[𝕜] H) (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) :
    (kreinVonNeumannExtension T hd hsym hpos).IsNonnegative := by
  rw [isNonnegative_iff]; intro x
  rw [inner_re_symm (x : H) _]
  exact re_inner_adjointComp_nonneg (dense_kreinFactor_domain hd hsym hpos) x

/-- `kreinVonNeumannExtension` is a restriction of `T†`. -/
theorem kreinVonNeumannExtension_le_adjoint (T : H →ₗ.[𝕜] H) (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) :
    kreinVonNeumannExtension T hd hsym hpos ≤ T† := by
  rw [← LinearPMap.isSelfAdjoint_def.mp (isSelfAdjoint_kreinVonNeumannExtension T hd hsym hpos)]
  exact adjoint_antitone hd (le_kreinVonNeumannExtension T hd hsym hpos)

/-- `kreinVonNeumannExtension` has dense domain. -/
theorem dense_kreinVonNeumannExtension_domain (T : H →ₗ.[𝕜] H) (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) :
    Dense ((kreinVonNeumannExtension T hd hsym hpos).domain : Set H) :=
  hd.mono (le_kreinVonNeumannExtension T hd hsym hpos).1

/-- Every vector in `ker(T†)` belongs to `ker(T_K)`. -/
theorem ker_adjoint_le_ker_kreinVonNeumannExtension (T : H →ₗ.[𝕜] H)
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) :
    T†.ker ≤ (kreinVonNeumannExtension T hd hsym hpos).ker := by
  intro v hv
  have hvD : v ∈ T†.domain := ker_le_domain hv
  have hv0 : T† ⟨v, hvD⟩ = 0 := coe_mem_ker_iff.mp hv
  have hpair : ∀ w : (kreinMap T hd hsym hpos).domain,
      ⟪(0 : UniformSpace.Completion (KreinDom T hd hsym hpos)), (w : _)⟫_𝕜 =
        ⟪v, kreinMap T hd hsym hpos w⟫_𝕜 := fun w ↦ by
    obtain ⟨u, hu⟩ := LinearMap.mem_range.mp w.2
    have hw : w = ⟨kreinIncl T hd hsym hpos u, LinearMap.mem_range_self _ u⟩ := Subtype.ext hu.symm
    rw [hw, kreinMap_apply_kreinIncl, inner_zero_left, ← adjoint_isFormalAdjoint hd ⟨v, hvD⟩ u,
      hv0, inner_zero_left]
  have hvR : v ∈ (kreinFactor T hd hsym hpos).domain :=
    mem_adjoint_domain_of_exists v ⟨0, hpair⟩
  have hRv0 : kreinFactor T hd hsym hpos ⟨v, hvR⟩ = 0 :=
    adjoint_apply_eq (dense_kreinMap_domain hd hsym hpos) ⟨v, hvR⟩ hpair
  have hvK : v ∈ (kreinVonNeumannExtension T hd hsym hpos).domain :=
    mem_adjointComp_domain.mpr ⟨hvR, by rw [hRv0]; exact Submodule.zero_mem _⟩
  refine mem_ker_iff.mpr ⟨⟨v, hvK⟩, rfl, ?_⟩
  change (kreinFactor T hd hsym hpos).adjointComp ⟨v, hvK⟩ = 0
  rw [adjointComp_apply]
  have harg : (⟨kreinFactor T hd hsym hpos ⟨v, adjointComp_domain_le _ hvK⟩,
      (mem_adjointComp_domain.mp hvK).choose_spec⟩ :
      ((kreinFactor T hd hsym hpos)†).domain) = 0 :=
    Subtype.ext ((congrArg (kreinFactor T hd hsym hpos) rfl).trans hRv0)
  rw [harg, map_zero]

omit [CompleteSpace H] in
private theorem mem_kreinFactor_domain_and_norm_le_of_nonneg_ext {T B : H →ₗ.[𝕜] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative)
    (hTB : T ≤ B) (hBsym : B.IsFormalAdjoint B) (hBpos : B.IsNonnegative) (u : B.domain) :
    ∃ hu : (u : H) ∈ (kreinFactor T hd hsym hpos).domain,
      ‖kreinFactor T hd hsym hpos ⟨(u : H), hu⟩‖ ^ 2 ≤ RCLike.re ⟪(u : H), B u⟫_𝕜 := by
  let K := UniformSpace.Completion (KreinDom T hd hsym hpos)
  let M : ℝ := Real.sqrt (RCLike.re ⟪(u : H), B u⟫_𝕜)
  have hM_nonneg : 0 ≤ M := Real.sqrt_nonneg _
  have hM_sq : M ^ 2 = RCLike.re ⟪(u : H), B u⟫_𝕜 := Real.sq_sqrt (hBpos.re_inner_nonneg u)
  have hbound : ∀ x : T.domain,
      ‖⟪(u : H), T x⟫_𝕜‖ ≤ M * ‖kreinIncl T hd hsym hpos x‖ := fun x ↦ by
    let x' : B.domain := ⟨(x : H), hTB.1 x.2⟩
    have hBx : B x' = T x := (hTB.2 (x := x) (y := x') rfl).symm
    have hre : RCLike.re ⟪(x' : H), B x'⟫_𝕜 = ‖kreinIncl T hd hsym hpos x‖ ^ 2 := by
      change RCLike.re ⟪(x : H), B x'⟫_𝕜 = _
      rw [hBx, norm_sq_kreinIncl hd hsym hpos x]
    have hcs := cauchySchwarz_inner_apply hBsym hBpos u x'
    rw [hre, hBx, ← hM_sq, ← mul_pow] at hcs
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nonneg (norm_nonneg _))).mp hcs
  let φ0Lin : KreinDom T hd hsym hpos →ₗ[𝕜] 𝕜 :=
    { toFun := fun q ↦
        Quotient.liftOn q.val (fun x : T.domain ↦ ⟪(u : H), T x⟫_𝕜) fun x₁ x₂ h ↦ by
          have hx : Submodule.Quotient.mk x₁ = Submodule.Quotient.mk (p := LinearMap.ker T.toFun)
              x₂ := Quotient.sound h
          simp only [Submodule.Quotient.eq, LinearMap.mem_ker, toFun_eq_coe] at hx
          have hT : T x₁ = T x₂ := sub_eq_zero.mp (by simpa only [map_sub] using hx)
          rw [hT]
      map_add' := fun q₁ q₂ ↦ by
        obtain ⟨x₁, rfl⟩ := KreinDom.exists_mkQ q₁
        obtain ⟨x₂, rfl⟩ := KreinDom.exists_mkQ q₂
        have hsum : (⟨(LinearMap.ker T.toFun).mkQ x₁⟩ : KreinDom T hd hsym hpos) +
            ⟨(LinearMap.ker T.toFun).mkQ x₂⟩ = ⟨(LinearMap.ker T.toFun).mkQ (x₁ + x₂)⟩ :=
          KreinDom.ext rfl
        rw [hsum]
        change ⟪(u : H), T (x₁ + x₂)⟫_𝕜 = ⟪(u : H), T x₁⟫_𝕜 + ⟪(u : H), T x₂⟫_𝕜
        rw [map_add, inner_add_right]
      map_smul' := fun c q ↦ by
        obtain ⟨x, rfl⟩ := KreinDom.exists_mkQ q
        have hsm : c • (⟨(LinearMap.ker T.toFun).mkQ x⟩ : KreinDom T hd hsym hpos) =
            ⟨(LinearMap.ker T.toFun).mkQ (c • x)⟩ := KreinDom.ext rfl
        rw [hsm, RingHom.id_apply]
        change ⟪(u : H), T (c • x)⟫_𝕜 = c * ⟪(u : H), T x⟫_𝕜
        rw [map_smul, inner_smul_right] }
  have hφ0_bound : ∀ q : KreinDom T hd hsym hpos, ‖φ0Lin q‖ ≤ M * ‖q‖ := fun q ↦ by
    obtain ⟨x, rfl⟩ := KreinDom.exists_mkQ q
    have hq_val : φ0Lin ⟨(LinearMap.ker T.toFun).mkQ x⟩ = ⟪(u : H), T x⟫_𝕜 := rfl
    have hq_norm : ‖(⟨(LinearMap.ker T.toFun).mkQ x⟩ : KreinDom T hd hsym hpos)‖ =
        ‖kreinIncl T hd hsym hpos x‖ := (UniformSpace.Completion.norm_coe _).symm
    rw [hq_val, hq_norm]
    exact hbound x
  let φ0 : StrongDual 𝕜 (KreinDom T hd hsym hpos) := φ0Lin.mkContinuous M hφ0_bound
  let φ : StrongDual 𝕜 K := φ0.fromCompletion
  have hφ_norm : ‖φ‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound φ hM_nonneg fun e ↦ ?_
    refine UniformSpace.Completion.induction_on e
      (isClosed_le φ.continuous.norm (continuous_const.mul continuous_norm)) fun q ↦ ?_
    rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
    exact hφ0_bound q
  let r : K := (InnerProductSpace.toDual 𝕜 K).symm φ
  have hpair : ∀ w : (kreinMap T hd hsym hpos).domain,
      ⟪r, (w : K)⟫_𝕜 = ⟪(u : H), kreinMap T hd hsym hpos w⟫_𝕜 := fun w ↦ by
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp w.2
    have hw : w = ⟨kreinIncl T hd hsym hpos x, LinearMap.mem_range_self _ x⟩ := Subtype.ext hx.symm
    rw [hw, kreinMap_apply_kreinIncl]
    change ⟪(InnerProductSpace.toDual 𝕜 K).symm φ,
      ((⟨(LinearMap.ker T.toFun).mkQ x⟩ : KreinDom T hd hsym hpos) : K)⟫_𝕜 = _
    rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.fromCompletion_apply_coe]
    rfl
  have huR : (u : H) ∈ (kreinFactor T hd hsym hpos).domain :=
    mem_adjoint_domain_of_exists (u : H) ⟨r, hpair⟩
  refine ⟨huR, ?_⟩
  change ‖(kreinMap T hd hsym hpos)† ⟨(u : H), huR⟩‖ ^ 2 ≤ _
  rw [adjoint_apply_eq (dense_kreinMap_domain hd hsym hpos) ⟨(u : H), huR⟩ hpair]
  have hr_norm : ‖r‖ ≤ M := by
    rw [show r = (InnerProductSpace.toDual 𝕜 K).symm φ from rfl, LinearIsometryEquiv.norm_map]
    exact hφ_norm
  calc ‖r‖ ^ 2 ≤ M ^ 2 := by gcongr
    _ = RCLike.re ⟪(u : H), B u⟫_𝕜 := hM_sq

/-- **Krein resolvent order minimality:** for every nonnegative self-adjoint extension `B` of `T`,
`T_K ≤_K B`. -/
theorem kreinOrder_kreinVonNeumannExtension {T B : H →ₗ.[𝕜] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative)
    (hTB : T ≤ B) (hBsa : IsSelfAdjoint B) (hBpos : B.IsNonnegative) :
    (kreinVonNeumannExtension T hd hsym hpos).kreinOrder B := by
  let R := kreinFactor T hd hsym hpos
  let AK := kreinVonNeumannExtension T hd hsym hpos
  have hAK_sa : IsSelfAdjoint AK := isSelfAdjoint_kreinVonNeumannExtension T hd hsym hpos
  have hAK_pos : AK.IsNonnegative := isNonnegative_kreinVonNeumannExtension T hd hsym hpos
  have hRd : Dense (R.domain : Set H) := dense_kreinFactor_domain hd hsym hpos
  intro c hc x
  have hmemK : -(c : 𝕜) ∈ AK.resolventSet :=
    hAK_sa.neg_ofReal_mem_resolventSet_of_isNonnegative hAK_pos hc
  have hmemB : -(c : 𝕜) ∈ B.resolventSet :=
    hBsa.neg_ofReal_mem_resolventSet_of_isNonnegative hBpos hc
  let uK : AK.domain := -⟨AK.resolvent (-(c : 𝕜)) x, resolvent_mem_domain hmemK x⟩
  let uB : B.domain := -⟨B.resolvent (-(c : 𝕜)) x, resolvent_mem_domain hmemB x⟩
  have hAK_eq : AK uK + (c : 𝕜) • (uK : H) = x := apply_add_smul_neg_resolvent hmemK x
  have hB_eq : B uB + (c : 𝕜) • (uB : H) = x := apply_add_smul_neg_resolvent hmemB x
  have huK_R : (uK : H) ∈ R.domain := adjointComp_domain_le R uK.2
  have huK_R_adj : R ⟨(uK : H), huK_R⟩ ∈ R†.domain :=
    (mem_adjointComp_domain.mp uK.2).choose_spec
  have hAK_val : AK uK = R† ⟨R ⟨(uK : H), huK_R⟩, huK_R_adj⟩ :=
    kreinVonNeumannExtension_apply hd hsym hpos uK
  have hvar : ∀ v : R.domain,
      2 * RCLike.re ⟪(v : H), x⟫_𝕜 - (‖R v‖ ^ 2 + c * ‖(v : H)‖ ^ 2) ≤
        RCLike.re ⟪x, (uK : H)⟫_𝕜 := fun v ↦ by
    let w : R.domain := v - ⟨(uK : H), huK_R⟩
    have hnonneg_w : 0 ≤ ‖R w‖ ^ 2 + c * ‖(w : H)‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hc.le (sq_nonneg _))
    have hRw_sq : ‖R w‖ ^ 2 = ‖R v‖ ^ 2 - 2 * RCLike.re ⟪R v, R ⟨(uK : H), huK_R⟩⟫_𝕜 +
        ‖R ⟨(uK : H), huK_R⟩‖ ^ 2 := by
      have hRw : R w = R v - R ⟨(uK : H), huK_R⟩ := map_sub R v ⟨(uK : H), huK_R⟩
      rw [hRw, @norm_sub_sq 𝕜]
    have hw_sq : ‖(w : H)‖ ^ 2 = ‖(v : H)‖ ^ 2 - 2 * RCLike.re ⟪(v : H), (uK : H)⟫_𝕜 +
        ‖(uK : H)‖ ^ 2 := by
      have hw : (w : H) = (v : H) - (uK : H) := rfl
      rw [hw, @norm_sub_sq 𝕜]
    have hcross : ⟪R v, R ⟨(uK : H), huK_R⟩⟫_𝕜 + (c : 𝕜) * ⟪(v : H), (uK : H)⟫_𝕜 =
        ⟪(v : H), x⟫_𝕜 := by
      have hadj : ⟪R v, R ⟨(uK : H), huK_R⟩⟫_𝕜 =
          ⟪(v : H), R† ⟨R ⟨(uK : H), huK_R⟩, huK_R_adj⟩⟫_𝕜 :=
        (adjoint_isFormalAdjoint hRd).symm v ⟨R ⟨(uK : H), huK_R⟩, huK_R_adj⟩
      rw [hadj, ← hAK_val, ← inner_smul_right, ← inner_add_right, hAK_eq]
    have hre_cross := congrArg RCLike.re hcross
    rw [_root_.map_add, RCLike.re_ofReal_mul] at hre_cross
    have hself : ‖R ⟨(uK : H), huK_R⟩‖ ^ 2 + c * ‖(uK : H)‖ ^ 2 = RCLike.re ⟪x, (uK : H)⟫_𝕜 := by
      have h1 : RCLike.re (⟪R ⟨(uK : H), huK_R⟩, R ⟨(uK : H), huK_R⟩⟫_𝕜 +
          (c : 𝕜) * ⟪(uK : H), (uK : H)⟫_𝕜) = RCLike.re ⟪(uK : H), x⟫_𝕜 :=
        congrArg RCLike.re (by
          have hadj : ⟪R ⟨(uK : H), huK_R⟩, R ⟨(uK : H), huK_R⟩⟫_𝕜 =
              ⟪(uK : H), R† ⟨R ⟨(uK : H), huK_R⟩, huK_R_adj⟩⟫_𝕜 :=
            (adjoint_isFormalAdjoint hRd).symm ⟨(uK : H), huK_R⟩
              ⟨R ⟨(uK : H), huK_R⟩, huK_R_adj⟩
          rw [hadj, ← hAK_val, ← inner_smul_right, ← inner_add_right, hAK_eq])
      rw [_root_.map_add, RCLike.re_ofReal_mul, ← InnerProductSpace.norm_sq_eq_re_inner,
        ← InnerProductSpace.norm_sq_eq_re_inner, inner_re_symm (uK : H) x] at h1
      exact h1
    rw [hRw_sq, hw_sq] at hnonneg_w
    linarith
  obtain ⟨huB_R, hRB⟩ := mem_kreinFactor_domain_and_norm_le_of_nonneg_ext hd hsym hpos hTB
    hBsa.isFormalAdjoint hBpos uB
  have hB_self : RCLike.re ⟪(uB : H), B uB⟫_𝕜 + c * ‖(uB : H)‖ ^ 2 =
      RCLike.re ⟪(uB : H), x⟫_𝕜 := by
    rw [← hB_eq, inner_add_right, inner_smul_right, _root_.map_add, RCLike.re_ofReal_mul,
      ← InnerProductSpace.norm_sq_eq_re_inner]
  have hsym_uBx : RCLike.re ⟪(uB : H), x⟫_𝕜 = RCLike.re ⟪x, (uB : H)⟫_𝕜 :=
    inner_re_symm (uB : H) x
  have hvarB := hvar ⟨(uB : H), huB_R⟩
  change RCLike.re ⟪x, (uB : H)⟫_𝕜 ≤ RCLike.re ⟪x, (uK : H)⟫_𝕜
  linarith

/-- `kreinVonNeumannExtension` satisfies `IsKreinVonNeumannExtension`. -/
theorem isKreinVonNeumannExtension_kreinVonNeumannExtension (T : H →ₗ.[𝕜] H)
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) :
    T.IsKreinVonNeumannExtension (kreinVonNeumannExtension T hd hsym hpos) :=
  (isKreinVonNeumannExtension_iff_kreinOrder _ _).mpr
    ⟨le_kreinVonNeumannExtension T hd hsym hpos,
      isSelfAdjoint_kreinVonNeumannExtension T hd hsym hpos,
      isNonnegative_kreinVonNeumannExtension T hd hsym hpos,
      fun _ hTB hBsa hBpos ↦
        kreinOrder_kreinVonNeumannExtension hd hsym hpos hTB hBsa hBpos⟩

/-- **Friedrichs resolvent order maximality:** for every nonnegative self-adjoint extension `B` of
`T`, `B ≤_K T_F`. -/
theorem kreinOrder_friedrichsExtension {T B : H →ₗ.[𝕜] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative)
    (hTB : T ≤ B) (hBsa : IsSelfAdjoint B) (hBpos : B.IsNonnegative) :
    B.kreinOrder (friedrichsExtension T hsym hpos) := fun c hc x ↦
  re_inner_neg_resolvent_friedrichsExtension_le (c := c) hd hsym hpos hTB hBsa hBpos
    (neg_lt_zero.mpr hc) x

omit [CompleteSpace H] in
private theorem sesquilinear_apply_eq_zero_of_re_zero {P : H →L[𝕜] H}
    (hPsym : ∀ u v : H, ⟪P u, v⟫_𝕜 = ⟪u, P v⟫_𝕜)
    (hPnonneg : ∀ z : H, 0 ≤ RCLike.re ⟪z, P z⟫_𝕜) {u : H}
    (hu : RCLike.re ⟪u, P u⟫_𝕜 = 0) : P u = 0 := by
  have hcs := cauchySchwarz_sesquilinear (𝕜 := 𝕜) (V := H) (fun a b ↦ ⟪a, P b⟫_𝕜)
    (fun a b c ↦ inner_add_left a b _)
    (fun a b c ↦ by rw [P.map_add, inner_add_right])
    (fun c a b ↦ inner_smul_left a (P b) c)
    (fun c a b ↦ by rw [P.map_smul, inner_smul_right])
    (fun a b ↦ by rw [inner_conj_symm, hPsym a b])
    hPnonneg u (P u)
  rw [hu, zero_mul] at hcs
  have hnorm0 : ⟪P u, P u⟫_𝕜 = 0 := by
    have h1 : ⟪u, P (P u)⟫_𝕜 = 0 :=
      norm_le_zero_iff.mp (by nlinarith [norm_nonneg ⟪u, P (P u)⟫_𝕜])
    rwa [← hPsym] at h1
  exact inner_self_eq_zero.mp hnorm0

omit [CompleteSpace H] in
private theorem neg_resolvent_neg_one_ext_apply {T E : H →ₗ.[𝕜] H}
    (hTE : T ≤ E) (hmemE : -(1 : 𝕜) ∈ E.resolventSet) (x : T.domain) :
    -(E.resolvent (-(1 : 𝕜)) (T x + (1 : 𝕜) • (x : H))) = (x : H) := by
  let x' : E.domain := ⟨(x : H), hTE.1 x.2⟩
  have hEx : E x' = T x := (hTE.2 (x := x) (y := x') rfl).symm
  have hx : (-(1 : 𝕜)) • (x' : H) - E x' = -(T x + (1 : 𝕜) • (x : H)) := by
    rw [hEx, neg_smul]; abel
  have hres := resolvent_smul_sub_apply hmemE x'
  rw [hx, ContinuousLinearMap.map_neg] at hres
  exact hres

/-- **Krein's interval characterization (`[T_K, T_F]`):** a nonnegative self-adjoint operator `B`
extends `T` if and only if `T_K ≤_K B` and `B ≤_K T_F`. -/
theorem mem_kreinInterval_iff_le {T B : H →ₗ.[𝕜] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative)
    (hBsa : IsSelfAdjoint B) (hBpos : B.IsNonnegative) :
    T ≤ B ↔
      (kreinVonNeumannExtension T hd hsym hpos).kreinOrder B ∧
        B.kreinOrder (friedrichsExtension T hsym hpos) := by
  let AK := kreinVonNeumannExtension T hd hsym hpos
  let AF := friedrichsExtension T hsym hpos
  constructor
  · intro hTB
    exact ⟨kreinOrder_kreinVonNeumannExtension hd hsym hpos hTB hBsa hBpos,
      kreinOrder_friedrichsExtension hd hsym hpos hTB hBsa hBpos⟩
  · rintro ⟨hKB, hBF⟩
    have hAK_sa : IsSelfAdjoint AK := isSelfAdjoint_kreinVonNeumannExtension T hd hsym hpos
    have hAK_pos : AK.IsNonnegative := isNonnegative_kreinVonNeumannExtension T hd hsym hpos
    have hAF_sa : IsSelfAdjoint AF := isSelfAdjoint_friedrichsExtension T hd hsym hpos
    have hAF_pos : AF.IsNonnegative := hasLowerBound_friedrichsExtension T hd hsym hpos
    have hmemK : -(1 : 𝕜) ∈ AK.resolventSet := by
      simpa only [map_one] using
        hAK_sa.neg_ofReal_mem_resolventSet_of_isNonnegative hAK_pos zero_lt_one
    have hmemB : -(1 : 𝕜) ∈ B.resolventSet := by
      simpa only [map_one] using
        hBsa.neg_ofReal_mem_resolventSet_of_isNonnegative hBpos zero_lt_one
    have hmemF : -(1 : 𝕜) ∈ AF.resolventSet := by
      simpa only [map_one] using
        hAF_sa.neg_ofReal_mem_resolventSet_of_isNonnegative hAF_pos zero_lt_one
    let RK : H →L[𝕜] H := -(AK.resolvent (-(1 : 𝕜)))
    let RB : H →L[𝕜] H := -(B.resolvent (-(1 : 𝕜)))
    let RF : H →L[𝕜] H := -(AF.resolvent (-(1 : 𝕜)))
    let P : H →L[𝕜] H := RK - RB
    have hP_sa : IsSelfAdjoint P :=
      ((hAK_sa.isSelfAdjoint_resolvent hmemK (by simp)).neg).sub
        ((hBsa.isSelfAdjoint_resolvent hmemB (by simp)).neg)
    have hP_adj : P.adjoint = P := ContinuousLinearMap.isSelfAdjoint_iff'.mp hP_sa
    have hP_sym : ∀ u v : H, ⟪P u, v⟫_𝕜 = ⟪u, P v⟫_𝕜 := fun u v ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_right, hP_adj]
    have hP_nonneg : ∀ z : H, 0 ≤ RCLike.re ⟪z, P z⟫_𝕜 := fun z ↦ by
      have h1 : RCLike.re ⟪z, RB z⟫_𝕜 ≤ RCLike.re ⟪z, RK z⟫_𝕜 := by
        simpa only [RK, RB, _root_.neg_apply, RCLike.ofReal_one] using hKB 1 zero_lt_one z
      simp only [P, _root_.sub_apply, inner_sub_right, _root_.map_sub]; linarith
    have hTK : T ≤ AK := le_kreinVonNeumannExtension T hd hsym hpos
    have hTF : T ≤ AF := le_friedrichsExtension T hd hsym hpos
    have hRBu_eq : ∀ x : T.domain, RB (T x + (1 : 𝕜) • (x : H)) = (x : H) := fun x ↦ by
      let u : H := T x + (1 : 𝕜) • (x : H)
      have hRKu : RK u = (x : H) := neg_resolvent_neg_one_ext_apply hTK hmemK x
      have hRFu : RF u = (x : H) := neg_resolvent_neg_one_ext_apply hTF hmemF x
      have hle_FB : RCLike.re ⟪u, RF u⟫_𝕜 ≤ RCLike.re ⟪u, RB u⟫_𝕜 := by
        simpa only [RF, RB, _root_.neg_apply, RCLike.ofReal_one] using hBF 1 zero_lt_one u
      have hPu_re0 : RCLike.re ⟪u, P u⟫_𝕜 = 0 := by
        have h1 : ⟪u, RF u⟫_𝕜 = ⟪u, RK u⟫_𝕜 := by rw [hRFu, hRKu]
        have hge : 0 ≤ RCLike.re ⟪u, P u⟫_𝕜 := hP_nonneg u
        simp only [P, _root_.sub_apply, inner_sub_right, _root_.map_sub] at hge ⊢
        linarith [congrArg RCLike.re h1]
      have hsub : RK u - RB u = 0 := sesquilinear_apply_eq_zero_of_re_zero hP_sym hP_nonneg hPu_re0
      rw [(sub_eq_zero.mp hsub).symm, hRKu]
    refine ⟨fun y hy ↦ ?_, fun x y hxy ↦ ?_⟩
    · have hmem : RB (T ⟨y, hy⟩ + (1 : 𝕜) • y) ∈ B.domain :=
        B.domain.neg_mem (resolvent_mem_domain hmemB _)
      rwa [hRBu_eq ⟨y, hy⟩] at hmem
    · let u : H := T x + (1 : 𝕜) • (x : H)
      let rB : B.domain := -⟨B.resolvent (-(1 : 𝕜)) u, resolvent_mem_domain hmemB u⟩
      have hy_eq : y = rB := Subtype.ext (hxy.symm.trans (hRBu_eq x).symm)
      have h0 : B rB + (1 : 𝕜) • (x : H) = T x + (1 : 𝕜) • (x : H) := by
        have h1 := apply_add_smul_neg_resolvent (c := 1)
          (by simpa only [RCLike.ofReal_one] using hmemB) u
        simp only [RCLike.ofReal_one] at h1
        rwa [show (rB : H) = (x : H) from hRBu_eq x] at h1
      rw [hy_eq]
      exact (add_right_cancel h0).symm

end CompleteConstruction

end KreinConstruction

/-! ### Strictly positive operators: Friedrichs & Krein–von Neumann domain decompositions -/

section StrictlyPositive

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Independence of the Friedrichs extension on the chosen lower-bound witness `γ`: any two
lower bounds `γ₁, γ₂` of a densely defined symmetric operator `T` produce the same Friedrichs
extension. -/
theorem friedrichsExtension_eq_of_hasLowerBound {T : H →ₗ.[𝕜] H} {γ₁ γ₂ : ℝ}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    (h₁ : T.HasLowerBound γ₁) (h₂ : T.HasLowerBound γ₂) :
    friedrichsExtension T hsym h₁ = friedrichsExtension T hsym h₂ := by
  let AF₁ := friedrichsExtension T hsym h₁
  let AF₂ := friedrichsExtension T hsym h₂
  have hasLowerBound_transfer :
      ∀ {γa γb : ℝ} (ha : T.HasLowerBound γa) (hb : T.HasLowerBound γb),
        (friedrichsExtension T hsym ha).HasLowerBound γb := fun {γa γb} ha hb y ↦ by
    obtain ⟨seq, hseq_H, hseq_form, _⟩ :=
      exists_seq_tendsto_energy_friedrichsExtension T hd hsym ha y
    have hlim_rhs : Filter.Tendsto (fun n ↦ γb * ‖(seq n : H)‖ ^ 2) Filter.atTop
        (nhds (γb * ‖(y : H)‖ ^ 2)) :=
      ((hseq_H.norm).pow 2).const_mul γb
    exact le_of_tendsto_of_tendsto hlim_rhs hseq_form
      (Filter.Eventually.of_forall fun n ↦ hb (seq n))
  have h12 : AF₁.HasLowerBound γ₂ := hasLowerBound_transfer h₁ h₂
  have hAF₁_sa : IsSelfAdjoint AF₁ := isSelfAdjoint_friedrichsExtension T hd hsym h₁
  have hAF₂_sa : IsSelfAdjoint AF₂ := isSelfAdjoint_friedrichsExtension T hd hsym h₂
  have hAF₁_lb : AF₁.HasLowerBound γ₁ := hasLowerBound_friedrichsExtension T hd hsym h₁
  have hAF₂_lb : AF₂.HasLowerBound γ₂ := hasLowerBound_friedrichsExtension T hd hsym h₂
  let c : ℝ := -(min γ₁ γ₂ - 1)
  have hμ1 : -c < γ₁ := by simp only [c, neg_neg]; linarith [min_le_left γ₁ γ₂]
  have hμ2 : -c < γ₂ := by simp only [c, neg_neg]; linarith [min_le_right γ₁ γ₂]
  have h1_le_2 := re_inner_neg_resolvent_friedrichsExtension_le hd hsym h₁
    (le_friedrichsExtension T hd hsym h₂) hAF₂_sa (hasLowerBound_transfer h₂ h₁) hμ1
  have h2_le_1 := re_inner_neg_resolvent_friedrichsExtension_le hd hsym h₂
    (le_friedrichsExtension T hd hsym h₁) hAF₁_sa h12 hμ2
  have hquad : ∀ x : H,
      RCLike.re ⟪x, AF₁.resolvent (-(c : 𝕜)) x⟫_𝕜 =
        RCLike.re ⟪x, AF₂.resolvent (-(c : 𝕜)) x⟫_𝕜 := fun x ↦ by
    have a := h1_le_2 x; have b := h2_le_1 x
    simp only [inner_neg_right, _root_.map_neg, neg_le_neg_iff] at a b
    exact le_antisymm b a
  have hmem₁ : -(c : 𝕜) ∈ AF₁.resolventSet :=
    hAF₁_sa.mem_resolventSet_of_norm_le (sub_pos.mpr hμ1) fun u ↦ by
      simpa only [sub_neg_eq_add, RCLike.ofReal_neg, norm_sub_rev] using
        hAF₁_lb.mul_norm_le_norm_sub_smul (-c) u
  have hmem₂ : -(c : 𝕜) ∈ AF₂.resolventSet :=
    hAF₂_sa.mem_resolventSet_of_norm_le (sub_pos.mpr hμ2) fun u ↦ by
      simpa only [sub_neg_eq_add, RCLike.ofReal_neg, norm_sub_rev] using
        hAF₂_lb.mul_norm_le_norm_sub_smul (-c) u
  exact eq_of_resolvent_eq hmem₁ hmem₂
    (eq_of_re_inner_eq_of_isSelfAdjoint (hAF₁_sa.isSelfAdjoint_resolvent hmem₁ (by simp))
      (hAF₂_sa.isSelfAdjoint_resolvent hmem₂ (by simp)) hquad)

/-- Any self-adjoint operator bounded below by a strictly positive constant `ε > 0` is
boundedly invertible (`0 ∈ B.resolventSet`). -/
theorem zero_mem_resolventSet_of_hasLowerBound_pos {B : H →ₗ.[𝕜] H} {ε : ℝ}
    (hBsa : IsSelfAdjoint B) (hε : 0 < ε) (hB : B.HasLowerBound ε) :
    (0 : 𝕜) ∈ B.resolventSet :=
  hBsa.mem_resolventSet_of_norm_le hε fun x ↦ by
    rw [zero_smul, zero_sub, norm_neg]
    simpa only [sub_zero, RCLike.ofReal_zero, zero_smul] using hB.mul_norm_le_norm_sub_smul 0 x

/-- **Friedrichs domain decomposition:** for a densely defined, closed, symmetric operator `T`
with strictly positive lower bound `ε > 0`, `dom(T_F) = dom(T) ⊕ T_F⁻¹(ker(T†))` (represented via
`-(T_F.resolvent 0)`). -/
theorem friedrichsExtension_domain_eq_sup_resolvent_ker_adjoint {T : H →ₗ.[𝕜] H} {ε : ℝ}
    (hd : Dense (T.domain : Set H)) (hcl : T.IsClosed) (hsym : T.IsFormalAdjoint T)
    (hε : 0 < ε) (hbound : T.HasLowerBound ε) :
    let AF := friedrichsExtension T hsym hbound
    AF.domain = T.domain ⊔ Submodule.map (-(AF.resolvent 0 : H →L[𝕜] H)).toLinearMap T†.ker ∧
      Disjoint T.domain (Submodule.map (-(AF.resolvent 0 : H →L[𝕜] H)).toLinearMap T†.ker) := by
  dsimp only
  let AF := friedrichsExtension T hsym hbound
  have hAF_sa : IsSelfAdjoint AF := isSelfAdjoint_friedrichsExtension T hd hsym hbound
  have hAF_lb : AF.HasLowerBound ε := hasLowerBound_friedrichsExtension T hd hsym hbound
  have hmem0 : (0 : 𝕜) ∈ AF.resolventSet :=
    zero_mem_resolventSet_of_hasLowerBound_pos hAF_sa hε hAF_lb
  have hres_mem : ∀ z : H, -(AF.resolvent 0 z) ∈ AF.domain := fun z ↦
    AF.domain.neg_mem (resolvent_mem_domain hmem0 z)
  have hres_apply : ∀ z : H, AF ⟨-(AF.resolvent 0 z), hres_mem z⟩ = z := fun z ↦ by
    have h0 := smul_sub_apply_resolvent hmem0 z
    simp only [zero_smul, zero_sub] at h0
    have hsub : (⟨-(AF.resolvent 0 z), hres_mem z⟩ : AF.domain) =
        -⟨AF.resolvent 0 z, resolvent_mem_domain hmem0 z⟩ := rfl
    rw [hsub, map_neg, h0]
  have hres_inv : ∀ y : AF.domain, -(AF.resolvent 0 (AF y)) = (y : H) := fun y ↦ by
    have h0 : (0 : 𝕜) • (y : H) - AF y = -AF y := by simp
    have h1 := resolvent_smul_sub_apply hmem0 y
    rw [h0, ContinuousLinearMap.map_neg] at h1
    exact h1
  have hTF : T ≤ AF := le_friedrichsExtension T hd hsym hbound
  have hR_closed : _root_.IsClosed (PaperLib.LinearPMap.range T : Set H) := by
    have heq : (PaperLib.LinearPMap.range T : Set H) =
        Set.range (fun x : T.domain ↦ T x - ((0 : ℝ) : 𝕜) • (x : H)) := by
      ext y; simp [PaperLib.LinearPMap.mem_range]
    simpa only [heq] using hbound.isClosed_range_sub_smul hcl hε
  have : CompleteSpace (PaperLib.LinearPMap.range T) := hR_closed.completeSpace_coe
  have hker_eq : T†.ker = (PaperLib.LinearPMap.range T)ᗮ := ker_adjoint_eq_orthogonal_range hd
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · intro y hy
    let z : H := AF ⟨y, hy⟩
    let u : H := (PaperLib.LinearPMap.range T).starProjection z
    let v : H := z - u
    have hu_range : u ∈ PaperLib.LinearPMap.range T :=
      (PaperLib.LinearPMap.range T).starProjection_apply_mem z
    have hv_ker : v ∈ T†.ker := by
      rw [hker_eq]; exact (PaperLib.LinearPMap.range T).sub_starProjection_mem_orthogonal z
    obtain ⟨x, hx⟩ := PaperLib.LinearPMap.mem_range.mp hu_range
    have hxAF : (x : H) ∈ AF.domain := hTF.1 x.2
    have hAFx : AF ⟨(x : H), hxAF⟩ = u := by
      rw [← hx]; exact (hTF.2 (x := x) (y := ⟨(x : H), hxAF⟩) rfl).symm
    have hdiff : y - (x : H) = -(AF.resolvent 0 v) := by
      have h1 : AF (⟨y, hy⟩ - ⟨(x : H), hxAF⟩) = v := by rw [map_sub, hAFx]
      calc y - (x : H) = ((⟨y, hy⟩ - ⟨(x : H), hxAF⟩ : AF.domain) : H) := rfl
        _ = -(AF.resolvent 0 (AF (⟨y, hy⟩ - ⟨(x : H), hxAF⟩))) := (hres_inv _).symm
        _ = -(AF.resolvent 0 v) := by rw [h1]
    rw [show y = (x : H) + -(AF.resolvent 0 v) by rw [← hdiff]; abel]
    exact Submodule.add_mem_sup x.2 (Submodule.mem_map.mpr ⟨v, hv_ker, rfl⟩)
  · refine sup_le hTF.1 ?_; rintro _ ⟨v, _, rfl⟩; exact hres_mem v
  · rw [Submodule.disjoint_def]
    intro y hyT hyMap
    obtain ⟨v, hv_ker, hv_eq⟩ := Submodule.mem_map.mp hyMap
    change -(AF.resolvent 0 v) = y at hv_eq
    have hv_range : v ∈ PaperLib.LinearPMap.range T := by
      have hyAF : y ∈ AF.domain := hTF.1 hyT
      have hAFy : AF ⟨y, hyAF⟩ = T ⟨y, hyT⟩ := (hTF.2 (x := ⟨y, hyT⟩) (y := ⟨y, hyAF⟩) rfl).symm
      have hv_eq_AF : v = AF ⟨y, hyAF⟩ :=
        (hres_apply v).symm.trans (congrArg AF (Subtype.ext hv_eq))
      rw [hv_eq_AF, hAFy]; exact PaperLib.LinearPMap.apply_mem_range T ⟨y, hyT⟩
    have hv0 : v = 0 := Submodule.disjoint_def.mp
      (PaperLib.LinearPMap.range T).orthogonal_disjoint v hv_range (hker_eq ▸ hv_ker)
    rw [← hv_eq, hv0, ContinuousLinearMap.map_zero, neg_zero]

/-- **Krein–von Neumann domain decomposition:** for a densely defined, closed, symmetric operator
`T` with strictly positive lower bound `ε > 0`, `dom(T_K) = dom(T) ⊕ ker(T†)`. -/
theorem kreinVonNeumannExtension_domain_eq_sup_ker_adjoint {T : H →ₗ.[𝕜] H} {ε : ℝ}
    (hd : Dense (T.domain : Set H)) (hcl : T.IsClosed) (hsym : T.IsFormalAdjoint T)
    (hε : 0 < ε) (hbound : T.HasLowerBound ε) :
    let hpos := hbound.isNonnegative hε.le
    let AK := kreinVonNeumannExtension T hd hsym hpos
    AK.domain = T.domain ⊔ T†.ker ∧ Disjoint T.domain T†.ker := by
  dsimp only
  let hpos := hbound.isNonnegative hε.le
  let AK := kreinVonNeumannExtension T hd hsym hpos
  have hTK : T ≤ AK := le_kreinVonNeumannExtension T hd hsym hpos
  have hAK_adj : AK ≤ T† := kreinVonNeumannExtension_le_adjoint T hd hsym hpos
  have hAK_sa : IsSelfAdjoint AK := isSelfAdjoint_kreinVonNeumannExtension T hd hsym hpos
  have hker_le : T†.ker ≤ AK.ker := ker_adjoint_le_ker_kreinVonNeumannExtension T hd hsym hpos
  have hR_closed : _root_.IsClosed (PaperLib.LinearPMap.range T : Set H) := by
    have heq : (PaperLib.LinearPMap.range T : Set H) =
        Set.range (fun x : T.domain ↦ T x - ((0 : ℝ) : 𝕜) • (x : H)) := by
      ext y; simp [PaperLib.LinearPMap.mem_range]
    simpa only [heq] using hbound.isClosed_range_sub_smul hcl hε
  have hrange_eq : T†.kerᗮ = PaperLib.LinearPMap.range T := by
    rw [← topologicalClosure_range_eq_orthogonal_ker_adjoint hd,
      hR_closed.submodule_topologicalClosure_eq]
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · intro y hy
    have hAKy_ortho : AK ⟨y, hy⟩ ∈ T†.kerᗮ := by
      rw [Submodule.mem_orthogonal']; intro v hv
      have hvK : v ∈ AK.domain := ker_le_domain (hker_le hv)
      rw [hAK_sa.isFormalAdjoint ⟨y, hy⟩ ⟨v, hvK⟩, coe_mem_ker_iff.mp (hker_le hv),
        inner_zero_right]
    obtain ⟨x, hx⟩ := PaperLib.LinearPMap.mem_range.mp (hrange_eq ▸ hAKy_ortho)
    have hxK : (x : H) ∈ AK.domain := hTK.1 x.2
    have hAKx : AK ⟨(x : H), hxK⟩ = T x := (hTK.2 (x := x) (y := ⟨(x : H), hxK⟩) rfl).symm
    have hdiff_ker : y - (x : H) ∈ T†.ker := by
      have hdiffK : y - (x : H) ∈ AK.domain := AK.domain.sub_mem hy hxK
      have hdiff0 : AK ⟨y - (x : H), hdiffK⟩ = 0 := by
        have hsub : (⟨y - (x : H), hdiffK⟩ : AK.domain) = ⟨y, hy⟩ - ⟨(x : H), hxK⟩ := rfl
        rw [hsub, map_sub, hAKx, hx, sub_self]
      have hdiffAdj : y - (x : H) ∈ T†.domain := hAK_adj.1 hdiffK
      exact mem_ker_iff.mpr ⟨⟨y - (x : H), hdiffAdj⟩, rfl, by
        rw [← hdiff0]; exact (hAK_adj.2 (x := ⟨y - (x : H), hdiffK⟩) rfl).symm⟩
    rw [show y = (x : H) + (y - (x : H)) by abel]
    exact Submodule.add_mem_sup x.2 hdiff_ker
  · exact sup_le hTK.1 fun v hv ↦ ker_le_domain (hker_le hv)
  · rw [Submodule.disjoint_def]
    intro x hxT hxKer
    have hleAdj : T ≤ T† := hsym.le_adjoint hd
    have hTx0 : T ⟨x, hxT⟩ = 0 := by
      rw [hleAdj.2 (x := ⟨x, hxT⟩) (y := ⟨x, hleAdj.1 hxT⟩) rfl]
      exact coe_mem_ker_iff.mp hxKer
    have hlb := hbound ⟨x, hxT⟩
    rw [hTx0, inner_zero_right, _root_.map_zero] at hlb
    have hle0 : ‖x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hlb hε
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))

/-- For any densely defined nonnegative symmetric operator `T`, `ker(T†) = ker(T_K)`. -/
theorem ker_adjoint_eq_ker_kreinVonNeumannExtension {T : H →ₗ.[𝕜] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hpos : T.IsNonnegative) :
    T†.ker = (kreinVonNeumannExtension T hd hsym hpos).ker := by
  refine le_antisymm (ker_adjoint_le_ker_kreinVonNeumannExtension T hd hsym hpos) fun v hv ↦ ?_
  have hAK_adj := kreinVonNeumannExtension_le_adjoint T hd hsym hpos
  have hvK := ker_le_domain hv
  refine mem_ker_iff.mpr ⟨⟨v, hAK_adj.1 hvK⟩, rfl, ?_⟩
  rw [← hAK_adj.2 (x := ⟨v, hvK⟩) rfl]
  exact coe_mem_ker_iff.mp hv

end StrictlyPositive

/-! ### Maximal common part and relatively prime self-adjoint extensions -/

section RelativelyPrime

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Maximal common part** `C_{T₁, T₂}` of two partial linear maps `T₁, T₂ : H →ₗ.[𝕜] H`,
defined as the restriction of `T₁` to `{u ∈ T₁.domain ⊓ T₂.domain | T₁ u = T₂ u}`. -/
def maximalCommonPart (T₁ T₂ : H →ₗ.[𝕜] H) : H →ₗ.[𝕜] H :=
  T₁.domRestrict
    { carrier := {u : H | ∃ (h₁ : u ∈ T₁.domain) (h₂ : u ∈ T₂.domain),
        T₁ ⟨u, h₁⟩ = T₂ ⟨u, h₂⟩}
      zero_mem' := ⟨T₁.domain.zero_mem, T₂.domain.zero_mem, by
        change T₁ (0 : T₁.domain) = T₂ (0 : T₂.domain); simp⟩
      add_mem' := fun {u v} ⟨hu1, hu2, hueq⟩ ⟨hv1, hv2, hveq⟩ ↦
        ⟨T₁.domain.add_mem hu1 hv1, T₂.domain.add_mem hu2 hv2, by
          have h1 : (⟨u + v, T₁.domain.add_mem hu1 hv1⟩ : T₁.domain) = ⟨u, hu1⟩ + ⟨v, hv1⟩ := rfl
          have h2 : (⟨u + v, T₂.domain.add_mem hu2 hv2⟩ : T₂.domain) = ⟨u, hu2⟩ + ⟨v, hv2⟩ := rfl
          rw [h1, h2, map_add, map_add, hueq, hveq]⟩
      smul_mem' := fun c {u} ⟨hu1, hu2, hueq⟩ ↦
        ⟨T₁.domain.smul_mem c hu1, T₂.domain.smul_mem c hu2, by
          have h1 : (⟨c • u, T₁.domain.smul_mem c hu1⟩ : T₁.domain) = c • ⟨u, hu1⟩ := rfl
          have h2 : (⟨c • u, T₂.domain.smul_mem c hu2⟩ : T₂.domain) = c • ⟨u, hu2⟩ := rfl
          rw [h1, h2, map_smul, map_smul, hueq]⟩ }

@[simp]
theorem mem_maximalCommonPart_domain_iff (T₁ T₂ : H →ₗ.[𝕜] H) (u : H) :
    u ∈ (T₁.maximalCommonPart T₂).domain ↔
      ∃ (h₁ : u ∈ T₁.domain) (h₂ : u ∈ T₂.domain), T₁ ⟨u, h₁⟩ = T₂ ⟨u, h₂⟩ :=
  ⟨fun h ↦ h.1, fun ⟨h₁, h₂, heq⟩ ↦ ⟨⟨h₁, h₂, heq⟩, h₁⟩⟩

theorem maximalCommonPart_le_left (T₁ T₂ : H →ₗ.[𝕜] H) : T₁.maximalCommonPart T₂ ≤ T₁ :=
  domRestrict_le

theorem maximalCommonPart_apply (T₁ T₂ : H →ₗ.[𝕜] H)
    (u : (T₁.maximalCommonPart T₂).domain) :
    T₁.maximalCommonPart T₂ u =
      T₁ ⟨(u : H), (maximalCommonPart_le_left T₁ T₂).1 u.2⟩ :=
  (maximalCommonPart_le_left T₁ T₂).2 rfl

theorem maximalCommonPart_le_right (T₁ T₂ : H →ₗ.[𝕜] H) : T₁.maximalCommonPart T₂ ≤ T₂ := by
  refine ⟨fun u hu ↦ ((mem_maximalCommonPart_domain_iff T₁ T₂ u).mp hu).2.choose, ?_⟩
  intro x y hxy
  obtain ⟨hx1, hx2, hxeq⟩ := (mem_maximalCommonPart_domain_iff T₁ T₂ (x : H)).mp x.2
  rw [maximalCommonPart_apply]
  have hx' : (⟨(x : H), (maximalCommonPart_le_left T₁ T₂).1 x.2⟩ : T₁.domain) = ⟨(x : H), hx1⟩ :=
    rfl
  rw [hx', show y = ⟨(x : H), hx2⟩ from Subtype.ext hxy.symm, hxeq]

theorem maximalCommonPart_domain_eq_inf_of_le [CompleteSpace H] {S T₁ T₂ : H →ₗ.[𝕜] H}
    (hd : Dense (S.domain : Set H)) (hS1 : S ≤ T₁) (hS2 : S ≤ T₂)
    (h1sa : IsSelfAdjoint T₁) (h2sa : IsSelfAdjoint T₂) :
    (T₁.maximalCommonPart T₂).domain = T₁.domain ⊓ T₂.domain := by
  have h1adj : T₁ ≤ S† := by
    rw [← LinearPMap.isSelfAdjoint_def.mp h1sa]; exact adjoint_antitone hd hS1
  have h2adj : T₂ ≤ S† := by
    rw [← LinearPMap.isSelfAdjoint_def.mp h2sa]; exact adjoint_antitone hd hS2
  ext u
  rw [mem_maximalCommonPart_domain_iff, Submodule.mem_inf]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
  have h1s : T₁ ⟨u, h1⟩ = S† ⟨u, h1adj.1 h1⟩ :=
    h1adj.2 (x := ⟨u, h1⟩) (y := ⟨u, h1adj.1 h1⟩) rfl
  have h2s : T₂ ⟨u, h2⟩ = S† ⟨u, h2adj.1 h2⟩ :=
    h2adj.2 (x := ⟨u, h2⟩) (y := ⟨u, h2adj.1 h2⟩) rfl
  rw [h1s, h2s]

/-- Two self-adjoint extensions `T₁, T₂` of `S` are *relatively prime with respect to `S`* if
their maximal common part equals `S`. -/
def RelativelyPrimeExtensions [CompleteSpace H] (S T₁ T₂ : H →ₗ.[𝕜] H) : Prop :=
  S ≤ T₁ ∧ S ≤ T₂ ∧ IsSelfAdjoint T₁ ∧ IsSelfAdjoint T₂ ∧ T₁.maximalCommonPart T₂ = S

theorem relativelyPrimeExtensions_def [CompleteSpace H] (S T₁ T₂ : H →ₗ.[𝕜] H) :
    RelativelyPrimeExtensions S T₁ T₂ ↔
      S ≤ T₁ ∧ S ≤ T₂ ∧ IsSelfAdjoint T₁ ∧ IsSelfAdjoint T₂ ∧ T₁.maximalCommonPart T₂ = S :=
  Iff.rfl

@[simp, grind =]
theorem relativelyPrimeExtensions_iff [CompleteSpace H] (S T₁ T₂ : H →ₗ.[𝕜] H) :
    RelativelyPrimeExtensions S T₁ T₂ ↔
      S ≤ T₁ ∧ S ≤ T₂ ∧ IsSelfAdjoint T₁ ∧ IsSelfAdjoint T₂ ∧ T₁.maximalCommonPart T₂ = S :=
  Iff.rfl

/-- Characterization of relative primality by domain intersection `dom(T₁) ∩ dom(T₂) = dom(S)`. -/
theorem relativelyPrimeExtensions_iff_inf_domain_eq [CompleteSpace H] {S T₁ T₂ : H →ₗ.[𝕜] H}
    (hd : Dense (S.domain : Set H)) :
    RelativelyPrimeExtensions S T₁ T₂ ↔
      S ≤ T₁ ∧ S ≤ T₂ ∧ IsSelfAdjoint T₁ ∧ IsSelfAdjoint T₂ ∧ T₁.domain ⊓ T₂.domain = S.domain := by
  rw [relativelyPrimeExtensions_iff]
  refine and_congr_right fun hS1 ↦ and_congr_right fun hS2 ↦
    and_congr_right fun h1sa ↦ and_congr_right fun h2sa ↦ ⟨fun heq ↦ ?_, fun hdom ↦ ?_⟩
  · rw [← heq]; exact (maximalCommonPart_domain_eq_inf_of_le hd hS1 hS2 h1sa h2sa).symm
  · have hle : S ≤ T₁.maximalCommonPart T₂ := by
      refine ⟨fun u hu ↦ (mem_maximalCommonPart_domain_iff T₁ T₂ u).mpr
          ⟨hS1.1 hu, hS2.1 hu, ?_⟩, fun x y hxy ↦ ?_⟩
      · rw [← hS1.2 (x := ⟨u, hu⟩) rfl, ← hS2.2 (x := ⟨u, hu⟩) rfl]
      · rw [maximalCommonPart_apply]; exact hS1.2 hxy
    exact (eq_of_le_of_domain_eq hle
      ((maximalCommonPart_domain_eq_inf_of_le hd hS1 hS2 h1sa h2sa).trans hdom).symm).symm

/-- **Relative primality of the Krein–von Neumann extension:** for a densely defined, closed,
strictly positive symmetric operator `S`, the Krein–von Neumann extension `S_K` and any strictly
positive self-adjoint extension `S'` are relatively prime with respect to `S`. -/
theorem relativelyPrimeExtensions_kreinVonNeumannExtension [CompleteSpace H]
    {S S' : H →ₗ.[𝕜] H} {ε ε' : ℝ}
    (hd : Dense (S.domain : Set H)) (hcl : S.IsClosed) (hsym : S.IsFormalAdjoint S)
    (hε : 0 < ε) (hbound : S.HasLowerBound ε)
    (hSS' : S ≤ S') (hS'sa : IsSelfAdjoint S') (hε' : 0 < ε') (hbound' : S'.HasLowerBound ε') :
    RelativelyPrimeExtensions S
      (kreinVonNeumannExtension S hd hsym (hbound.isNonnegative hε.le)) S' := by
  let hpos := hbound.isNonnegative hε.le
  rw [relativelyPrimeExtensions_iff_inf_domain_eq hd]
  refine ⟨le_kreinVonNeumannExtension S hd hsym hpos, hSS',
    isSelfAdjoint_kreinVonNeumannExtension S hd hsym hpos, hS'sa, ?_⟩
  refine le_antisymm ?_ (le_inf (le_kreinVonNeumannExtension S hd hsym hpos).1 hSS'.1)
  intro u ⟨huK, huS'⟩
  have hu_sup : u ∈ S.domain ⊔ S†.ker :=
    (kreinVonNeumannExtension_domain_eq_sup_ker_adjoint hd hcl hsym hε hbound).1 ▸ huK
  obtain ⟨ψ, hψ, φ, hφ, hsum⟩ := Submodule.mem_sup.mp hu_sup
  have hφ_S' : φ ∈ S'.domain := by
    rw [show φ = u - ψ by rw [← hsum]; abel]
    exact S'.domain.sub_mem huS' (hSS'.1 hψ)
  have hS'adj : S' ≤ S† := by
    rw [← LinearPMap.isSelfAdjoint_def.mp hS'sa]; exact adjoint_antitone hd hSS'
  have hS'φ : S' ⟨φ, hφ_S'⟩ = 0 := by
    rw [hS'adj.2 (x := ⟨φ, hφ_S'⟩) (y := ⟨φ, hS'adj.1 hφ_S'⟩) rfl]
    exact coe_mem_ker_iff.mp hφ
  have hlb := hbound' ⟨φ, hφ_S'⟩
  rw [hS'φ, inner_zero_right, _root_.map_zero] at hlb
  have hφ0 : φ = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hlb hε')
      (sq_nonneg _)))
  rw [show u = ψ by rw [← hsum, hφ0, add_zero]]
  exact hψ

/-- **Relative primality of Krein–von Neumann and Friedrichs extensions:** for a densely defined,
closed, strictly positive symmetric operator `S`, `S_K` and `S_F` are relatively prime with respect
to `S`. -/
theorem relativelyPrimeExtensions_krein_friedrichs [CompleteSpace H]
    {S : H →ₗ.[𝕜] H} {ε : ℝ}
    (hd : Dense (S.domain : Set H)) (hcl : S.IsClosed) (hsym : S.IsFormalAdjoint S)
    (hε : 0 < ε) (hbound : S.HasLowerBound ε) :
    RelativelyPrimeExtensions S
      (kreinVonNeumannExtension S hd hsym (hbound.isNonnegative hε.le))
      (friedrichsExtension S hsym hbound) :=
  relativelyPrimeExtensions_kreinVonNeumannExtension hd hcl hsym hε hbound
    (le_friedrichsExtension S hd hsym hbound)
    (isSelfAdjoint_friedrichsExtension S hd hsym hbound) hε
    (hasLowerBound_friedrichsExtension S hd hsym hbound)

end RelativelyPrime

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- On `EuclideanSpace 𝕜 (Fin 2)`, the Krein–von Neumann extension of the zero operator is `0`. -/
theorem kreinVonNeumannExtension_zero_euclideanSpace {𝕜 : Type*} [RCLike 𝕜] :
    kreinVonNeumannExtension (0 : EuclideanSpace 𝕜 (Fin 2) →ₗ.[𝕜] EuclideanSpace 𝕜 (Fin 2))
      isSelfAdjoint_zero.dense_domain isSelfAdjoint_zero.isFormalAdjoint isNonnegative_zero = 0 :=
  ((isSelfAdjoint_zero (H := EuclideanSpace 𝕜 (Fin 2))).eq_of_le
    (isSelfAdjoint_kreinVonNeumannExtension _ _ _ _)
    (le_kreinVonNeumannExtension _ _ _ _)).symm

private noncomputable def witnessSeqV : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n : ℕ ↦ Complex.ofReal (((n : ℝ) + 1)⁻¹), by
    have hmem : Memℓp (fun n : ℕ ↦ Complex.ofReal (((n : ℝ) + 1)⁻¹)) 2 := by
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      have hnorm : ∀ n : ℕ, ‖Complex.ofReal (((n : ℝ) + 1)⁻¹)‖ ^ (2 : ℝ≥0∞).toReal =
          (((n : ℝ) + 1)⁻¹) ^ 2 := fun n ↦ by
        rw [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      simp_rw [hnorm]
      have hs := (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
      exact hs.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ by
        push_cast; rw [one_div, inv_pow]
    exact hmem⟩

/-- Concrete infinite-dimensional strictly positive witness on `ℓ²(ℕ; ℂ)`: restricting the
unbounded diagonal operator `M f n = (n + 1) f n` to `{f ∈ dom(M) | ⟪v, M f⟫ = 0}` with
`v n = (n + 1)⁻¹` produces a densely defined, closed, symmetric operator `S` bounded below by `1`
whose Krein–von Neumann extension `S_K` is strictly smaller in Krein order than `M`, maps `v ↦ 0`
(`v ≠ 0`), and is relatively prime to `M` (and `S_F`) with respect to `S`. -/
theorem exists_strictlyPositive_kreinNeqExtension_lpNat :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ∃ (S M : H →ₗ.[ℂ] H) (hd : Dense (S.domain : Set H))
      (hsym : S.IsFormalAdjoint S) (hbound : S.HasLowerBound 1),
      S.IsClosed ∧ S ≤ M ∧ IsSelfAdjoint M ∧ M.HasLowerBound 1 ∧
        let SK := kreinVonNeumannExtension S hd hsym (hbound.isNonnegative zero_le_one)
        SK ≠ M ∧ SK.kreinOrder M ∧ RelativelyPrimeExtensions S SK M := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let Λ : ℕ → ℂ := fun n ↦ Complex.ofReal ((n : ℝ) + 1)
  let M : H →ₗ.[ℂ] H := MeasureTheory.lpDiagonalOp Λ
  let v : H := witnessSeqV
  have hv_mem : ∀ n : ℕ, v n = Complex.ofReal (((n : ℝ) + 1)⁻¹) := fun _ ↦ rfl
  let D : Submodule ℂ H :=
    { carrier := {x : H | ∃ hx : x ∈ M.domain, ⟪v, M ⟨x, hx⟩⟫_ℂ = 0}
      zero_mem' := ⟨M.domain.zero_mem, by
        change ⟪v, M (0 : M.domain)⟫_ℂ = 0; rw [map_zero, inner_zero_right]⟩
      add_mem' := fun {x y} ⟨hx, hxv⟩ ⟨hy, hyv⟩ ↦ ⟨M.domain.add_mem hx hy, by
        have hsum : (⟨x + y, M.domain.add_mem hx hy⟩ : M.domain) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [hsum, map_add, inner_add_right, hxv, hyv, add_zero]⟩
      smul_mem' := fun c {x} ⟨hx, hxv⟩ ↦ ⟨M.domain.smul_mem c hx, by
        have hsm : (⟨c • x, M.domain.smul_mem c hx⟩ : M.domain) = c • ⟨x, hx⟩ := rfl
        rw [hsm, map_smul, inner_smul_right, hxv, mul_zero]⟩ }
  let S : H →ₗ.[ℂ] H := M.domRestrict D
  have hSM : S ≤ M := domRestrict_le
  have hM_sa : IsSelfAdjoint M :=
    (MeasureTheory.isSelfAdjoint_lpDiagonalOp_iff Λ).mpr fun _ ↦ Complex.ofReal_im _
  have hsym : S.IsFormalAdjoint S := hM_sa.isFormalAdjoint.mono hSM hSM
  have hM_lb : M.HasLowerBound 1 := fun x ↦ by
    let xL : lp (fun _ : ℕ ↦ ℂ) 2 := x
    let MxL : lp (fun _ : ℕ ↦ ℂ) 2 := M x
    have h1 : RCLike.re ⟪xL, xL⟫_ℂ = ∑' n : ℕ, (⟪xL n, xL n⟫_ℂ).re := by
      change (⟪xL, xL⟫_ℂ).re = _
      rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner xL xL)]
    have h2 : RCLike.re ⟪xL, MxL⟫_ℂ = ∑' n : ℕ, (⟪xL n, MxL n⟫_ℂ).re := by
      change (⟪xL, MxL⟫_ℂ).re = _
      rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner xL MxL)]
    rw [one_mul, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    change RCLike.re ⟪xL, xL⟫_ℂ ≤ RCLike.re ⟪xL, MxL⟫_ℂ
    rw [h1, h2]
    have hsum_x : Summable fun n : ℕ ↦ (⟪xL n, xL n⟫_ℂ).re :=
      ((lp.summable_inner xL xL).hasSum.map Complex.reCLM Complex.reCLM.continuous).summable
    have hsum_inner : Summable fun n : ℕ ↦ (⟪xL n, MxL n⟫_ℂ).re :=
      ((lp.summable_inner xL MxL).hasSum.map Complex.reCLM Complex.reCLM.continuous).summable
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_x hsum_inner
    have heq1 : (⟪xL n, xL n⟫_ℂ).re = (xL n).re ^ 2 + (xL n).im ^ 2 := by
      rw [RCLike.inner_apply]; simp [Complex.mul_re]; ring
    have heq2 : (⟪xL n, (M x) n⟫_ℂ).re = ((n : ℝ) + 1) * ((xL n).re ^ 2 + (xL n).im ^ 2) := by
      rw [MeasureTheory.lpDiagonalOp_apply, RCLike.inner_apply]; simp [Λ, Complex.mul_re]; ring
    change (⟪xL n, xL n⟫_ℂ).re ≤ (⟪xL n, (M x) n⟫_ℂ).re
    rw [heq1, heq2]
    nlinarith [sq_nonneg (xL n).re, sq_nonneg (xL n).im, Nat.cast_nonneg (α := ℝ) n]
  have hS_lb : S.HasLowerBound 1 := fun x ↦ by
    let x' : M.domain := ⟨(x : H), hSM.1 x.2⟩
    rw [hSM.2 (x := x) (y := x') rfl]; exact hM_lb x'
  have hcl : S.IsClosed := by
    have hgraph_eq : (S.graph : Set (H × H)) =
        (M.graph : Set (H × H)) ∩ {p : H × H | ⟪v, p.2⟫_ℂ = 0} := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_graph_iff, S]
      constructor
      · rintro ⟨z, rfl, rfl⟩
        have hzM : (z : H) ∈ M.domain := hSM.1 z.2
        refine ⟨⟨⟨(z : H), hzM⟩, rfl, (hSM.2 (x := z) (y := ⟨(z : H), hzM⟩) rfl).symm⟩, ?_⟩
        obtain ⟨hx, hxv⟩ := (Submodule.mem_inf.mp z.2).1
        simpa only [← hSM.2 (x := z) (y := ⟨(z : H), hx⟩) rfl] using hxv
      · rintro ⟨⟨z, rfl, rfl⟩, hy0⟩
        have hzS : (z : H) ∈ S.domain := Submodule.mem_inf.mpr ⟨⟨z.2, hy0⟩, z.2⟩
        exact ⟨⟨(z : H), hzS⟩, rfl, hSM.2 (x := ⟨(z : H), hzS⟩) (y := z) rfl⟩
    change _root_.IsClosed (S.graph : Set (H × H))
    rw [hgraph_eq]
    exact (MeasureTheory.lpDiagonalOp_isClosed Λ).inter
      (isClosed_singleton.preimage (continuous_const.inner continuous_snd))
  have hd : Dense (S.domain : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro w hw
    have hmem_single : ∀ n : ℕ, lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 -
        lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 ∈ S.domain := fun n ↦ by
      have hm : lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 -
          lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 ∈ M.domain :=
        M.domain.sub_mem (MeasureTheory.lpDiagonalOp_single_mem Λ 0 1)
          (MeasureTheory.lpDiagonalOp_single_mem Λ n 1)
      refine Submodule.mem_inf.mpr ⟨⟨hm, ?_⟩, hm⟩
      have hMsplit : M ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 -
          lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1, hm⟩ =
          M ⟨lp.single 2 0 1, MeasureTheory.lpDiagonalOp_single_mem Λ 0 1⟩ -
            M ⟨lp.single 2 n 1, MeasureTheory.lpDiagonalOp_single_mem Λ n 1⟩ := by
        rw [← map_sub]; rfl
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [hMsplit, MeasureTheory.lpDiagonalOp_single, MeasureTheory.lpDiagonalOp_single,
        inner_sub_right, inner_smul_right, inner_smul_right, lp.inner_single_right,
        lp.inner_single_right, RCLike.inner_apply, RCLike.inner_apply, one_mul, one_mul]
      simp only [Λ, hv_mem, Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [Nat.cast_zero, zero_add, inv_one, mul_one, mul_inv_cancel₀ hne, sub_self]
    have hwn : ∀ n : ℕ, w n = w 0 := fun n ↦ by
      have h0 := (Submodule.mem_orthogonal' _ w).mp hw _ (hmem_single n)
      rw [inner_sub_right, lp.inner_single_right, lp.inner_single_right,
        RCLike.inner_apply, RCLike.inner_apply, one_mul, one_mul, sub_eq_zero] at h0
      simpa only [Complex.star_def, Complex.conj_conj] using (congrArg (starRingEnd ℂ) h0).symm
    have hw_tend : Filter.Tendsto (fun n : ℕ ↦ ‖w n‖ ^ 2) Filter.atTop (nhds 0) := by
      have hmem : Memℓp (fun n : ℕ ↦ w n) 2 := lp.memℓp w
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hmem
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hmem.tendsto_atTop_zero
    have hw0_sq : ‖w 0‖ ^ 2 = 0 :=
      tendsto_nhds_unique tendsto_const_nhds (hw_tend.congr fun n ↦ by rw [hwn n])
    have hw0 : w 0 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (w 0)])
    ext n; rw [hwn n, hw0]; rfl
  let SK := kreinVonNeumannExtension S hd hsym (hS_lb.isNonnegative zero_le_one)
  refine ⟨S, M, hd, hsym, hS_lb, hcl, hSM, hM_sa, hM_lb, ?_,
    kreinOrder_kreinVonNeumannExtension hd hsym _ hSM hM_sa (hM_lb.isNonnegative zero_le_one),
    relativelyPrimeExtensions_kreinVonNeumannExtension hd hcl hsym zero_lt_one hS_lb hSM hM_sa
      zero_lt_one hM_lb⟩
  intro hSK_eq
  have hv_kerAdj : v ∈ S†.ker := by
    have hpair : ∀ x : S.domain, ⟪(0 : H), (x : H)⟫_ℂ = ⟪v, S x⟫_ℂ := fun x ↦ by
      rw [inner_zero_left]
      have hxM := (Submodule.mem_inf.mp x.2).1
      rw [hSM.2 (x := x) (y := ⟨(x : H), hxM.choose⟩) rfl, hxM.choose_spec]
    have hv_adj : v ∈ S†.domain := mem_adjoint_domain_of_exists v ⟨0, hpair⟩
    exact mem_ker_iff.mpr ⟨⟨v, hv_adj⟩, rfl, adjoint_apply_eq hd ⟨v, hv_adj⟩ hpair⟩
  have hv_kerSK : v ∈ SK.ker :=
    ker_adjoint_le_ker_kreinVonNeumannExtension S hd hsym (hS_lb.isNonnegative zero_le_one)
      hv_kerAdj
  have hvM : v ∈ M.domain := hSK_eq ▸ ker_le_domain hv_kerSK
  have hMv0 : M ⟨v, hvM⟩ = 0 := by
    have hle : SK ≤ M := hSK_eq.le
    rw [← hle.2 (x := ⟨v, ker_le_domain hv_kerSK⟩) (y := ⟨v, hvM⟩) rfl, coe_mem_ker_iff.mp hv_kerSK]
  have h0 : M ⟨v, hvM⟩ 0 = 0 := by rw [hMv0]; rfl
  rw [MeasureTheory.lpDiagonalOp_apply] at h0
  simp [Λ, hv_mem] at h0

end Witnesses

end LinearPMap

end
