module

public import PaperLib.Algebra.Jordan.EuclideanSpectral.Basic
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Simple Decomposition and Primitive Trace Constancy in Euclidean Jordan Algebras

Purely algebraic decomposition of finite-dimensional Euclidean Jordan algebras into simple ideals
and constancy of `tr(L_c)` across primitive idempotents of a simple factor (Faraut–Korányi,
*Analysis on Symmetric Cones*, Chapters III–IV):

1. **Jordan reflections and trace invariance**: for any `u : J` with `u * u = 1`, the quadratic
   operator `quadOp ℝ u` is a Jordan automorphism (`quadOp_mul_of_mul_self_eq_one`) preserving
   `LinearMap.trace ℝ J (LinearMap.mulLeft ℝ ·)`.
2. **Central idempotents and simple decomposition**: an idempotent `z` is central iff
   `peirceHalf ℝ z = ⊥`; every finite-dimensional Euclidean Jordan algebra decomposes into
   pairwise orthogonal minimal central idempotents `1 = z₁ + ... + z_m` with each
   `PeirceOne (hz k).1` simple, and every primitive idempotent lies in a unique simple factor.
3. **Constancy of `tr(L_c)` on primitive idempotents of a simple algebra**:
   - Connectedness of the Peirce `1/2`-graph on any Jordan frame of a simple algebra;
   - Orthogonal primitive idempotents connected by `0 ≠ w ∈ J_{1/2}(c) ∩ J_{1/2}(d)` are exchanged
     by a Jordan reflection `U_u`;
   - Any two primitive idempotents `c, d` in a simple algebra satisfy `tr(L_c) = tr(L_d)` via the
     quadratic reflection built from `c - d`.

## Main declarations

- `CommJordan.quadOp_mul_of_mul_self_eq_one`, `CommJordan.trace_mulLeft_quadOp_of_mul_self_eq_one`
- `CommJordan.IsCentralIdempotent`, `CommJordan.IsSimpleEuclideanJordan`
- `CommJordan.exists_simple_central_decomp`
- `CommJordan.trace_mulLeft_eq_of_isPrimitive_simple`
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace CommJordan

/-! ### 1. Jordan reflections `U_u` for `u * u = 1` -/

section JordanReflections

variable {J : Type*} [EuclideanJordanAlgebra J]

/-- If `u : J` satisfies `u * u = 1`, then `u` is its own Jordan inverse and `quadOp ℝ u` is
an involutive Jordan algebra automorphism (`U_u (x * y) = U_u x * U_u y`). -/
theorem quadOp_mul_of_mul_self_eq_one {u : J} (hu : u * u = 1) (x y : J) :
    quadOp ℝ u (x * y) = quadOp ℝ u x * quadOp ℝ u y := by
  let f : J := (1 / 2 : ℝ) • (1 + u)
  have hf : IsIdempotentElem f := by
    rw [IsIdempotentElem]
    change ((1 / 2 : ℝ) • (1 + u)) * ((1 / 2 : ℝ) • (1 + u)) = (1 / 2 : ℝ) • (1 + u)
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hu]
    have h2 : (1 + u) + (u + 1) = (2 : ℝ) • (1 + u) := by module
    rw [h2, smul_smul]; norm_num
  have hU_on : ∀ z : J,
      quadOp ℝ u z = peirceProjOne ℝ f z - peirceProjHalf ℝ f z + peirceProjZero ℝ f z := by
    intro z
    have hfz : f * z = (1 / 2 : ℝ) • (z + u * z) := by
      change ((1 / 2 : ℝ) • (1 + u)) * z = (1 / 2 : ℝ) • (z + u * z)
      rw [smul_mul_assoc, add_mul, one_mul]
    have hfuz : f * (u * z) = (1 / 2 : ℝ) • (u * z + u * (u * z)) := by
      change ((1 / 2 : ℝ) • (1 + u)) * (u * z) = _
      rw [smul_mul_assoc, add_mul, one_mul]
    have hf1 : f * (f * z) = (1 / 4 : ℝ) • (z + (2 : ℝ) • (u * z) + u * (u * z)) := by
      rw [hfz, mul_smul_comm, mul_add, hfz, hfuz]
      module
    rw [quadOp_apply, hu, one_mul, peirceProjOne_apply, peirceProjHalf_apply, peirceProjZero_apply,
      hf1, hfz]
    module
  have hU_one : ∀ a ∈ peirceOne ℝ f, quadOp ℝ u a = a := fun a ha ↦ by
    rw [hU_on, peirceProjOne_eq_self_of_mem_peirceOne ℝ ha,
      peirceProjHalf_eq_zero_of_mem_peirceOne ℝ ha,
      peirceProjZero_eq_zero_of_mem_peirceOne ℝ ha, sub_zero, add_zero]
  have hU_half : ∀ a ∈ peirceHalf ℝ f, quadOp ℝ u a = -a := fun a ha ↦ by
    rw [hU_on, peirceProjOne_eq_zero_of_mem_peirceHalf ℝ ha,
      peirceProjHalf_eq_self_of_mem_peirceHalf ℝ ha,
      peirceProjZero_eq_zero_of_mem_peirceHalf ℝ ha, zero_sub, add_zero]
  have hU_zero : ∀ a ∈ peirceZero ℝ f, quadOp ℝ u a = a := fun a ha ↦ by
    rw [hU_on, peirceProjOne_eq_zero_of_mem_peirceZero ℝ ha,
      peirceProjHalf_eq_zero_of_mem_peirceZero ℝ ha,
      peirceProjZero_eq_self_of_mem_peirceZero ℝ ha, sub_zero, zero_add]
  have hU_mul_cases : ∀ a b : J,
      (a ∈ peirceOne ℝ f ∨ a ∈ peirceHalf ℝ f ∨ a ∈ peirceZero ℝ f) →
      (b ∈ peirceOne ℝ f ∨ b ∈ peirceHalf ℝ f ∨ b ∈ peirceZero ℝ f) →
      quadOp ℝ u (a * b) = quadOp ℝ u a * quadOp ℝ u b := by
    intro a b ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · rw [hU_one a ha, hU_one b hb, hU_one _ (mul_mem_peirceOne ℝ hf ha hb)]
    · rw [hU_one a ha, hU_half b hb,
        hU_half _ (mul_comm b a ▸ mul_mem_peirceHalf_of_mem_peirceOne ℝ hf hb ha), mul_neg]
    · rw [hU_one a ha, hU_zero b hb, mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hf ha hb,
        map_zero]
    · rw [hU_half a ha, hU_one b hb,
        hU_half _ (mul_mem_peirceHalf_of_mem_peirceOne ℝ hf ha hb), neg_mul]
    · rw [hU_half a ha, hU_half b hb, neg_mul_neg]
      obtain ⟨w₁, hw₁, w₀, hw₀, hsum⟩ :=
        Submodule.mem_sup.mp (mul_mem_peirceOne_sup_peirceZero_of_mem_peirceHalf ℝ hf ha hb)
      rw [← hsum, map_add, hU_one w₁ hw₁, hU_zero w₀ hw₀]
    · rw [hU_half a ha, hU_zero b hb,
        hU_half _ (mul_mem_peirceHalf_of_mem_peirceZero ℝ hf ha hb), neg_mul]
    · rw [hU_zero a ha, hU_one b hb, mul_comm a b,
        mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hf hb ha, map_zero]
    · rw [hU_zero a ha, hU_half b hb,
        hU_half _ (mul_comm b a ▸ mul_mem_peirceHalf_of_mem_peirceZero ℝ hf hb ha), mul_neg]
    · rw [hU_zero a ha, hU_zero b hb, hU_zero _ (mul_mem_peirceZero ℝ hf ha hb)]
  set x₁ := peirceProjOne ℝ f x
  set x₂ := peirceProjHalf ℝ f x
  set x₀ := peirceProjZero ℝ f x
  set y₁ := peirceProjOne ℝ f y
  set y₂ := peirceProjHalf ℝ f y
  set y₀ := peirceProjZero ℝ f y
  have hx := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ f x
  have hy := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ f y
  have hx₁ : x₁ ∈ peirceOne ℝ f := peirceProjOne_mem_peirceOne ℝ hf x
  have hx₂ : x₂ ∈ peirceHalf ℝ f := peirceProjHalf_mem_peirceHalf ℝ hf x
  have hx₀ : x₀ ∈ peirceZero ℝ f := peirceProjZero_mem_peirceZero ℝ hf x
  have hy₁ : y₁ ∈ peirceOne ℝ f := peirceProjOne_mem_peirceOne ℝ hf y
  have hy₂ : y₂ ∈ peirceHalf ℝ f := peirceProjHalf_mem_peirceHalf ℝ hf y
  have hy₀ : y₀ ∈ peirceZero ℝ f := peirceProjZero_mem_peirceZero ℝ hf y
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [add_mul, mul_add, map_add]
  rw [hU_mul_cases x₁ y₁ (Or.inl hx₁) (Or.inl hy₁),
    hU_mul_cases x₁ y₂ (Or.inl hx₁) (Or.inr (Or.inl hy₂)),
    hU_mul_cases x₁ y₀ (Or.inl hx₁) (Or.inr (Or.inr hy₀)),
    hU_mul_cases x₂ y₁ (Or.inr (Or.inl hx₂)) (Or.inl hy₁),
    hU_mul_cases x₂ y₂ (Or.inr (Or.inl hx₂)) (Or.inr (Or.inl hy₂)),
    hU_mul_cases x₂ y₀ (Or.inr (Or.inl hx₂)) (Or.inr (Or.inr hy₀)),
    hU_mul_cases x₀ y₁ (Or.inr (Or.inr hx₀)) (Or.inl hy₁),
    hU_mul_cases x₀ y₂ (Or.inr (Or.inr hx₀)) (Or.inr (Or.inl hy₂)),
    hU_mul_cases x₀ y₀ (Or.inr (Or.inr hx₀)) (Or.inr (Or.inr hy₀))]

/-- `quadOp ℝ u` is involutive when `u * u = 1`. -/
theorem quadOp_quadOp_of_mul_self_eq_one {u : J} (hu : u * u = 1) (x : J) :
    quadOp ℝ u (quadOp ℝ u x) = x := by
  have h : quadOp ℝ u * quadOp ℝ u = 1 := by
    rw [← quadOp_mul_self, hu, quadOp_one]
  simpa only [_root_.mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun h x

/-- `quadOp ℝ u` preserves idempotents when `u * u = 1`. -/
theorem isIdempotentElem_quadOp_of_mul_self_eq_one {u c : J} (hu : u * u = 1)
    (hc : IsIdempotentElem c) : IsIdempotentElem (quadOp ℝ u c) := by
  rw [IsIdempotentElem, ← quadOp_mul_of_mul_self_eq_one hu, hc.eq]

/-- `quadOp ℝ u` preserves primitivity of idempotents when `u * u = 1`. -/
theorem isPrimitiveIdempotent_quadOp_of_mul_self_eq_one {u c : J} (hu : u * u = 1)
    (hc : IsPrimitiveIdempotent c) : IsPrimitiveIdempotent (quadOp ℝ u c) := by
  refine ⟨isIdempotentElem_quadOp_of_mul_self_eq_one hu hc.1, fun h0 ↦ hc.2.1 ?_,
    fun a b ha hb hab hadd ↦ ?_⟩
  · rw [← quadOp_quadOp_of_mul_self_eq_one hu c, h0, map_zero]
  · have ha' := isIdempotentElem_quadOp_of_mul_self_eq_one hu ha
    have hb' := isIdempotentElem_quadOp_of_mul_self_eq_one hu hb
    have hab' : quadOp ℝ u a * quadOp ℝ u b = 0 := by
      rw [← quadOp_mul_of_mul_self_eq_one hu, hab, map_zero]
    have hadd' : quadOp ℝ u a + quadOp ℝ u b = c := by
      rw [← map_add, hadd, quadOp_quadOp_of_mul_self_eq_one hu]
    rcases hc.2.2 _ _ ha' hb' hab' hadd' with h | h
    · left; rw [← quadOp_quadOp_of_mul_self_eq_one hu a, h, map_zero]
    · right; rw [← quadOp_quadOp_of_mul_self_eq_one hu b, h, map_zero]

/-- If `u * u = 1`, then `LinearMap.trace ℝ J (L_{U_u(x)}) = LinearMap.trace ℝ J (L_x)`. -/
theorem trace_mulLeft_quadOp_of_mul_self_eq_one {u : J}
    (hu : u * u = 1) (x : J) :
    LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (quadOp ℝ u x)) =
      LinearMap.trace ℝ J (LinearMap.mulLeft ℝ x) := by
  let e : J ≃ₗ[ℝ] J :=
    LinearEquiv.ofLinearMap (quadOp ℝ u) (quadOp ℝ u)
      (LinearMap.ext (quadOp_quadOp_of_mul_self_eq_one hu))
      (LinearMap.ext (quadOp_quadOp_of_mul_self_eq_one hu))
  have hconj : e.conj (LinearMap.mulLeft ℝ x) = LinearMap.mulLeft ℝ (quadOp ℝ u x) := by
    ext y
    change quadOp ℝ u (x * quadOp ℝ u y) = quadOp ℝ u x * y
    rw [quadOp_mul_of_mul_self_eq_one hu, quadOp_quadOp_of_mul_self_eq_one hu]
  rw [← hconj, LinearMap.trace_conj']

end JordanReflections

/-! ### 2. Central idempotents, simple Euclidean Jordan algebras, and simple factor decomposition -/

section CentralAndSimple

variable {J : Type*} [EuclideanJordanAlgebra J]

/-- An element `z : J` is a *central idempotent* if it is idempotent and its Peirce `1/2`-space
is trivial (`peirceHalf ℝ z = ⊥`). -/
def IsCentralIdempotent (z : J) : Prop :=
  IsIdempotentElem z ∧ peirceHalf ℝ z = ⊥

@[grind =]
theorem isCentralIdempotent_iff (z : J) :
    IsCentralIdempotent z ↔ IsIdempotentElem z ∧ peirceHalf ℝ z = ⊥ := Iff.rfl

/-- For a central idempotent `z`, left multiplication by `z` acts as a Jordan algebra projection:
`z * (x * y) = (z * x) * y`. -/
theorem IsCentralIdempotent.mul_mul_eq {z : J} (hz : IsCentralIdempotent z) (x y : J) :
    z * (x * y) = (z * x) * y := by
  have hx2 : peirceProjHalf ℝ z x = 0 := by
    have hmem : peirceProjHalf ℝ z x ∈ (⊥ : Submodule ℝ J) :=
      hz.2 ▸ peirceProjHalf_mem_peirceHalf ℝ hz.1 x
    exact (Submodule.mem_bot ℝ).mp hmem
  have hy2 : peirceProjHalf ℝ z y = 0 := by
    have hmem : peirceProjHalf ℝ z y ∈ (⊥ : Submodule ℝ J) :=
      hz.2 ▸ peirceProjHalf_mem_peirceHalf ℝ hz.1 y
    exact (Submodule.mem_bot ℝ).mp hmem
  set x₁ := peirceProjOne ℝ z x
  set x₀ := peirceProjZero ℝ z x
  set y₁ := peirceProjOne ℝ z y
  set y₀ := peirceProjZero ℝ z y
  have hx : x = x₁ + x₀ := by
    have h := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ z x
    rw [hx2, add_zero] at h; exact h
  have hy : y = y₁ + y₀ := by
    have h := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ z y
    rw [hy2, add_zero] at h; exact h
  have hx₁ : x₁ ∈ peirceOne ℝ z := peirceProjOne_mem_peirceOne ℝ hz.1 x
  have hx₀ : x₀ ∈ peirceZero ℝ z := peirceProjZero_mem_peirceZero ℝ hz.1 x
  have hy₁ : y₁ ∈ peirceOne ℝ z := peirceProjOne_mem_peirceOne ℝ hz.1 y
  have hy₀ : y₀ ∈ peirceZero ℝ z := peirceProjZero_mem_peirceZero ℝ hz.1 y
  have h10 : x₁ * y₀ = 0 := mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hz.1 hx₁ hy₀
  have h01 : x₀ * y₁ = 0 := mul_comm y₁ x₀ ▸
    mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hz.1 hy₁ hx₀
  have hzx : z * x = x₁ := by
    rw [hx, mul_add, (mem_peirceOne_iff ℝ).mp hx₁, (mem_peirceZero_iff ℝ).mp hx₀, add_zero]
  rw [hzx, hx, hy]
  simp only [add_mul, mul_add, h10, h01, add_zero, zero_add]
  rw [(mem_peirceOne_iff ℝ).mp (mul_mem_peirceOne ℝ hz.1 hx₁ hy₁),
    (mem_peirceZero_iff ℝ).mp (mul_mem_peirceZero ℝ hz.1 hx₀ hy₀), add_zero]

/-- For a central idempotent `z`, `z * (x * y) = (z * x) * (z * y)`. -/
theorem IsCentralIdempotent.mul_mul_self_eq {z : J} (hz : IsCentralIdempotent z) (x y : J) :
    z * (x * y) = (z * x) * (z * y) := by
  calc z * (x * y)
      = (z * z) * (x * y) := by rw [hz.1.eq]
    _ = z * (z * (x * y)) := (hz.mul_mul_eq z (x * y)).symm
    _ = z * ((z * x) * y) := by rw [hz.mul_mul_eq x y]
    _ = (z * y) * (z * x) := by rw [mul_comm (z * x) y, hz.mul_mul_eq y (z * x)]
    _ = (z * x) * (z * y) := mul_comm _ _

/-- An idempotent `z` is central if `z * (x * y) = (z * x) * y` for all `x y`. -/
theorem isCentralIdempotent_of_mul_mul_eq {z : J} (hz : IsIdempotentElem z)
    (h : ∀ x y : J, z * (x * y) = (z * x) * y) : IsCentralIdempotent z := by
  refine ⟨hz, eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℝ).mpr ?_⟩
  have hx' : z * x = (⅟(2 : ℝ)) • x := (mem_peirceHalf_iff ℝ).mp hx
  have h1 : z * (z * x) = z * x := by rw [h z x, hz.eq]
  rw [hx', mul_smul_comm, hx', smul_smul] at h1
  have h2 : ((⅟(2 : ℝ) * ⅟(2 : ℝ) - ⅟(2 : ℝ)) : ℝ) • x = 0 := by
    rw [sub_smul, h1, sub_self]
  have hne : (⅟(2 : ℝ) * ⅟(2 : ℝ) - ⅟(2 : ℝ)) ≠ 0 := by
    have : ⅟(2 : ℝ) = (2 : ℝ)⁻¹ := invOf_eq_inv 2
    rw [this]; norm_num
  exact (smul_eq_zero.mp h2).resolve_left hne

/-- The complement `1 - z` of a central idempotent is a central idempotent. -/
theorem IsCentralIdempotent.one_sub {z : J} (hz : IsCentralIdempotent z) :
    IsCentralIdempotent (1 - z) := by
  refine isCentralIdempotent_of_mul_mul_eq (isIdempotentElem_one_sub hz.1) fun x y ↦ ?_
  rw [sub_mul, sub_mul, sub_mul, one_mul, one_mul, hz.mul_mul_eq]

/-- The product of two central idempotents is a central idempotent. -/
theorem IsCentralIdempotent.mul {z₁ z₂ : J} (h₁ : IsCentralIdempotent z₁)
    (h₂ : IsCentralIdempotent z₂) : IsCentralIdempotent (z₁ * z₂) := by
  have hidem : IsIdempotentElem (z₁ * z₂) := by
    rw [IsIdempotentElem, ← h₁.mul_mul_self_eq z₂ z₂, h₂.1.eq]
  refine isCentralIdempotent_of_mul_mul_eq hidem fun x y ↦ ?_
  rw [← h₁.mul_mul_eq z₂ (x * y), h₂.mul_mul_eq x y, h₁.mul_mul_eq (z₂ * x) y,
    ← h₁.mul_mul_eq z₂ x]

/-- The sum of two orthogonal central idempotents is a central idempotent. -/
theorem IsCentralIdempotent.add_of_mul_eq_zero {z₁ z₂ : J} (h₁ : IsCentralIdempotent z₁)
    (h₂ : IsCentralIdempotent z₂) (horth : z₁ * z₂ = 0) : IsCentralIdempotent (z₁ + z₂) := by
  refine isCentralIdempotent_of_mul_mul_eq
    (isIdempotentElem_add_of_mul_eq_zero h₁.1 h₂.1 horth) fun x y ↦ ?_
  rw [add_mul, add_mul, add_mul, h₁.mul_mul_eq, h₂.mul_mul_eq]

/-- Every primitive idempotent `c` either lies in `peirceOne ℝ z` or in `peirceZero ℝ z` for any
central idempotent `z`. -/
theorem IsPrimitiveIdempotent.mem_peirceOne_or_peirceZero_of_isCentral {c z : J}
    (hc : IsPrimitiveIdempotent c) (hz : IsCentralIdempotent z) :
    c ∈ peirceOne ℝ z ∨ c ∈ peirceZero ℝ z := by
  have ha : IsIdempotentElem (z * c) := by
    rw [IsIdempotentElem, ← hz.mul_mul_self_eq c c, hc.1.eq]
  have hb : IsIdempotentElem ((1 - z) * c) := by
    rw [IsIdempotentElem, ← hz.one_sub.mul_mul_self_eq c c, hc.1.eq]
  have hab : (z * c) * ((1 - z) * c) = 0 := by
    rw [← hz.mul_mul_eq c ((1 - z) * c), mul_comm c ((1 - z) * c),
      ← hz.one_sub.mul_mul_eq c c, hc.1.eq, hz.mul_mul_eq,
      mul_sub, mul_one, hz.1.eq, sub_self, zero_mul]
  have hadd : z * c + (1 - z) * c = c := by rw [← add_mul, add_sub_cancel, one_mul]
  rcases hc.2.2 _ _ ha hb hab hadd with h0 | h0
  · right; exact (mem_peirceZero_iff ℝ).mpr h0
  · left
    rw [sub_mul, one_mul, sub_eq_zero] at h0
    exact (mem_peirceOne_iff ℝ).mpr h0.symm

variable (J) in
/-- A Euclidean Jordan algebra `J` is *simple* if it is nontrivial and has no central idempotents
other than `0` and `1`. -/
def IsSimpleEuclideanJordan : Prop :=
  Nontrivial J ∧ ∀ z : J, IsCentralIdempotent z → z = 0 ∨ z = 1

/-- If `z` is a nonzero minimal central idempotent (cannot be split into two nonzero orthogonal
central idempotents), then `PeirceOne hz.1` is simple. -/
private lemma isSimple_peirceOne_of_minimal_central {z : J} (hz : IsCentralIdempotent z)
    (hz0 : z ≠ 0)
    (hmin : ∀ a b : J, IsCentralIdempotent a → IsCentralIdempotent b → a * b = 0 → a + b = z →
      a = 0 ∨ b = 0) :
    IsSimpleEuclideanJordan (PeirceOne hz.1) := by
  refine ⟨⟨⟨⟨z, (mem_peirceOne_iff ℝ).mpr hz.1.eq⟩, 0, fun h ↦ hz0 (congrArg PeirceOne.val h)⟩⟩,
    fun w hw ↦ ?_⟩
  have hw_idem : IsIdempotentElem w.val := by
    rw [IsIdempotentElem, ← PeirceOne.mul_val, hw.1.eq]
  have hzw : z * w.val = w.val := (mem_peirceOne_iff ℝ).mp w.mem
  have hwa : ∀ a : J, w.val * a = w.val * (z * a) := fun a ↦ by
    calc w.val * a = (z * w.val) * a := by rw [hzw]
      _ = z * (w.val * a) := (hz.mul_mul_eq w.val a).symm
      _ = z * (a * w.val) := by rw [mul_comm w.val a]
      _ = (z * a) * w.val := hz.mul_mul_eq a w.val
      _ = w.val * (z * a) := mul_comm _ _
  have hw_cent : IsCentralIdempotent w.val := by
    refine isCentralIdempotent_of_mul_mul_eq hw_idem fun x y ↦ ?_
    let x₁ : PeirceOne hz.1 := ⟨z * x, (mem_peirceOne_iff ℝ).mpr (by rw [hz.mul_mul_eq, hz.1.eq])⟩
    let y₁ : PeirceOne hz.1 := ⟨z * y, (mem_peirceOne_iff ℝ).mpr (by rw [hz.mul_mul_eq, hz.1.eq])⟩
    have hmul_sub := congrArg PeirceOne.val (hw.mul_mul_eq x₁ y₁)
    simp only [PeirceOne.mul_val, x₁, y₁] at hmul_sub
    calc w.val * (x * y)
        = w.val * (z * (x * y)) := hwa (x * y)
      _ = w.val * ((z * x) * (z * y)) := by rw [hz.mul_mul_self_eq]
      _ = (w.val * (z * x)) * (z * y) := hmul_sub
      _ = (w.val * x) * (z * y) := by rw [← hwa x]
      _ = z * ((w.val * x) * y) := by
          rw [mul_comm (w.val * x) (z * y), ← hz.mul_mul_eq y (w.val * x), mul_comm y]
      _ = (z * (w.val * x)) * y := hz.mul_mul_eq (w.val * x) y
      _ = (w.val * x) * y := by rw [hz.mul_mul_eq w.val x, hzw]
  have hrem_cent : IsCentralIdempotent (z - w.val) := by
    have hmul_eq : z - w.val = z * (1 - w.val) := by rw [mul_sub, mul_one, hzw]
    rw [hmul_eq]; exact hz.mul hw_cent.one_sub
  have horth : w.val * (z - w.val) = 0 := by
    rw [mul_sub, mul_comm w.val z, hzw, hw_idem.eq, sub_self]
  rcases hmin w.val (z - w.val) hw_cent hrem_cent horth (add_sub_cancel _ _) with h0 | h0
  · left; exact PeirceOne.ext h0
  · right; exact PeirceOne.ext (sub_eq_zero.mp h0).symm

/-- Transport `IsSimpleEuclideanJordan` along equality of idempotents. -/
private lemma isSimple_peirceOne_congr {a b : J} {ha : IsIdempotentElem a} {hb : IsIdempotentElem b}
    (hab : a = b) (h : IsSimpleEuclideanJordan (PeirceOne ha)) :
    IsSimpleEuclideanJordan (PeirceOne hb) := by
  subst hab; exact h

/-- Decomposition of a finite-dimensional Euclidean Jordan algebra into pairwise orthogonal
minimal central idempotents summing to `1`, each `PeirceOne (hz k).1` being simple. -/
theorem exists_simple_central_decomp [FiniteDimensional ℝ J] :
    ∃ (m : ℕ) (z : Fin m → J) (hz : ∀ k, IsCentralIdempotent (z k)),
      (∀ k, IsSimpleEuclideanJordan (PeirceOne (hz k).1)) ∧
      (Pairwise fun k₁ k₂ ↦ z k₁ * z k₂ = 0) ∧
      (∑ k, z k = 1) := by
  classical
  suffices ∀ d : ℕ, ∀ z : J, IsCentralIdempotent z → Module.finrank ℝ (peirceOne ℝ z) ≤ d →
      ∃ (m : ℕ) (zs : Fin m → J) (hzs : ∀ k, IsCentralIdempotent (zs k)),
        (∀ k, IsSimpleEuclideanJordan (PeirceOne (hzs k).1)) ∧
        (Pairwise fun k₁ k₂ ↦ zs k₁ * zs k₂ = 0) ∧
        (∑ k, zs k = z) by
    have h1 : IsCentralIdempotent (1 : J) := ⟨IsIdempotentElem.one, peirceHalf_one ℝ⟩
    exact this (Module.finrank ℝ (peirceOne ℝ (1 : J))) 1 h1 le_rfl
  intro d
  induction d with
  | zero =>
    intro z hz hd
    have hbot : peirceOne ℝ z = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    have hz0 : z = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ (mem_peirceOne_iff ℝ).mpr hz.1.eq)
    exact ⟨0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, by simp [hz0]⟩
  | succ d ih =>
    intro z hz hd
    by_cases hz0 : z = 0
    · exact ⟨0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, by simp [hz0]⟩
    · by_cases hmin : ∀ a b : J, IsCentralIdempotent a → IsCentralIdempotent b →
          a * b = 0 → a + b = z → a = 0 ∨ b = 0
      · exact ⟨1, fun _ ↦ z, fun _ ↦ hz, fun _ ↦ isSimple_peirceOne_of_minimal_central hz hz0 hmin,
          fun i j hij ↦ absurd (Subsingleton.elim i j) hij, by simp⟩
      · push Not at hmin
        obtain ⟨a, b, ha, hb, hab, hadd, ha0, hb0⟩ := hmin
        have hle_a : peirceOne ℝ a ≤ peirceOne ℝ z := by
          intro x hx
          have hax : a * x = x := (mem_peirceOne_iff ℝ).mp hx
          have hbx : b * x = 0 :=
            mul_comm x b ▸ mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ ha.1 hx
              ((mem_peirceZero_iff ℝ).mpr hab)
          rw [mem_peirceOne_iff, ← hadd, add_mul, hax, hbx, add_zero]
        have hle_b : peirceOne ℝ b ≤ peirceOne ℝ z := by
          intro x hx
          have hbx : b * x = x := (mem_peirceOne_iff ℝ).mp hx
          have hax : a * x = 0 :=
            mul_comm x a ▸ mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hb.1 hx
              ((mem_peirceZero_iff ℝ).mpr (by rw [mul_comm, hab]))
          rw [mem_peirceOne_iff, ← hadd, add_mul, hax, hbx, zero_add]
        have hlt_a : peirceOne ℝ a < peirceOne ℝ z := by
          refine lt_of_le_of_ne hle_a fun heq ↦ hb0 ?_
          have hb_mem : b ∈ peirceOne ℝ a := heq ▸ hle_b ((mem_peirceOne_iff ℝ).mpr hb.1.eq)
          rw [← (mem_peirceOne_iff ℝ).mp hb_mem, hab]
        have hlt_b : peirceOne ℝ b < peirceOne ℝ z := by
          refine lt_of_le_of_ne hle_b fun heq ↦ ha0 ?_
          have ha_mem : a ∈ peirceOne ℝ b := heq ▸ hle_a ((mem_peirceOne_iff ℝ).mpr ha.1.eq)
          rw [← (mem_peirceOne_iff ℝ).mp ha_mem, mul_comm, hab]
        have hfa : Module.finrank ℝ (peirceOne ℝ a) ≤ d :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt_a) hd)
        have hfb : Module.finrank ℝ (peirceOne ℝ b) ≤ d :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt_b) hd)
        obtain ⟨ma, za, hza, hza_s, hza_o, hza_sum⟩ := ih a ha hfa
        obtain ⟨mb, zb, hzb, hzb_s, hzb_o, hzb_sum⟩ := ih b hb hfb
        have hza_mem : ∀ i, za i ∈ peirceOne ℝ a := fun i ↦ by
          rw [mem_peirceOne_iff, ← hza_sum, Finset.sum_mul, Finset.sum_eq_single i]
          · exact (hza i).1.eq
          · intro j _ hji; exact hza_o hji
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        have hzb_mem : ∀ j, zb j ∈ peirceZero ℝ a := fun j ↦ by
          have hmem_b : zb j ∈ peirceOne ℝ b := by
            rw [mem_peirceOne_iff, ← hzb_sum, Finset.sum_mul, Finset.sum_eq_single j]
            · exact (hzb j).1.eq
            · intro l _ hlj; exact hzb_o hlj
            · intro hj; exact (hj (Finset.mem_univ j)).elim
          rw [mem_peirceZero_iff, mul_comm]
          exact mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hb.1 hmem_b
            ((mem_peirceZero_iff ℝ).mpr (by rw [mul_comm, hab]))
        let zs : Fin (ma + mb) → J := Fin.append za zb
        have hzs : ∀ k, IsCentralIdempotent (zs k) := fun k ↦ by
          refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) k
          · simpa only [zs, Fin.append_left] using hza i₁
          · simpa only [zs, Fin.append_right] using hzb i₂
        refine ⟨ma + mb, zs, hzs, ?_, ?_, ?_⟩
        · intro k
          refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) k
          · exact isSimple_peirceOne_congr (Fin.append_left za zb i₁).symm (hza_s i₁)
          · exact isSimple_peirceOne_congr (Fin.append_right za zb i₂).symm (hzb_s i₂)
        · intro i j hij
          revert hij
          refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
            refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;>
            intro hij
          · simp only [zs, Fin.append_left]
            exact hza_o (fun h ↦ hij (by subst h; rfl))
          · simp only [zs, Fin.append_left, Fin.append_right]
            exact mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ ha.1 (hza_mem i₁) (hzb_mem j₂)
          · simp only [zs, Fin.append_left, Fin.append_right, mul_comm (zb i₂)]
            exact mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ ha.1 (hza_mem j₁) (hzb_mem i₂)
          · simp only [zs, Fin.append_right]
            exact hzb_o (fun h ↦ hij (by subst h; rfl))
        · rw [Fin.sum_univ_add]
          simp only [zs, Fin.append_left, Fin.append_right, hza_sum, hzb_sum, hadd]

end CentralAndSimple

/-! ### 3. Constancy of `tr(L_c)` on primitive idempotents of a simple Euclidean Jordan algebra -/

section SimpleTraceConstancy

variable {J : Type*} [EuclideanJordanAlgebra J]

/-- If `c, d : J` are orthogonal primitive idempotents and `w ∈ J_{1/2}(c) ∩ J_{1/2}(d)` is
nonzero, then `w * w = a • (c + d)` for some `a > 0` and there exists `u : J` with `u * u = 1`
and `quadOp ℝ u c = d`. Hence `tr(L_c) = tr(L_d)`. -/
private lemma trace_mulLeft_eq_of_peirceHalf_inter_ne_bot [FiniteDimensional ℝ J] {c d w : J}
    (hc : IsPrimitiveIdempotent c) (hd : IsPrimitiveIdempotent d) (hcd : c * d = 0)
    (hwc : w ∈ peirceHalf ℝ c) (hwd : w ∈ peirceHalf ℝ d) (hw0 : w ≠ 0) :
    LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c) =
      LinearMap.trace ℝ J (LinearMap.mulLeft ℝ d) := by
  have hcw : c * w = (1 / 2 : ℝ) • w := by
    have h := (mem_peirceHalf_iff ℝ).mp hwc
    rwa [invOf_eq_inv, ← one_div] at h
  have hdw : d * w = (1 / 2 : ℝ) • w := by
    have h := (mem_peirceHalf_iff ℝ).mp hwd
    rwa [invOf_eq_inv, ← one_div] at h
  have hcd_idem : IsIdempotentElem (c + d) := isIdempotentElem_add_of_mul_eq_zero hc.1 hd.1 hcd
  have hw_one : w ∈ peirceOne ℝ (c + d) := by
    rw [mem_peirceOne_iff, add_mul, hcw, hdw]; module
  have hww_one : w * w ∈ peirceOne ℝ (c + d) := mul_mem_peirceOne ℝ hcd_idem hw_one hw_one
  have hww_c := mul_mem_peirceOne_sup_peirceZero_of_mem_peirceHalf ℝ hc.1 hwc hwc
  obtain ⟨u₁, hu₁, u₀, hu₀, hu_sum⟩ := Submodule.mem_sup.mp hww_c
  have hu_uniq := peirce_decomp_unique ℝ (x := w * w) hu₁ (peirceHalf ℝ c).zero_mem hu₀
    (by rw [add_zero]; exact hu_sum.symm)
  have hu₁_eq : u₁ = peirceProjOne ℝ c (w * w) := hu_uniq.1
  have hu₀_eq : u₀ = peirceProjZero ℝ c (w * w) := hu_uniq.2.2
  have hu₁_span : u₁ ∈ Submodule.span ℝ {c} :=
    ((isPrimitiveIdempotent_iff_peirceOne_eq_span hc.1 hc.2.1).mp hc) ▸ hu₁
  have hu₀_mem_d : u₀ ∈ peirceOne ℝ d := by
    rw [mem_peirceOne_iff]
    have h1 : (c + d) * (w * w) = w * w := (mem_peirceOne_iff ℝ).mp hww_one
    have hc_u₁ : c * u₁ = u₁ := (mem_peirceOne_iff ℝ).mp hu₁
    have hc_u₀ : c * u₀ = 0 := (mem_peirceZero_iff ℝ).mp hu₀
    have hd_u₁ : d * u₁ = 0 := by
      have hd0 : d ∈ peirceZero ℝ c := (mem_peirceZero_iff ℝ).mpr hcd
      exact mul_comm u₁ d ▸ mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hc.1 hu₁ hd0
    rw [← hu_sum, add_mul, mul_add, mul_add, hc_u₁, hc_u₀, hd_u₁, add_zero, zero_add] at h1
    linear_combination (norm := abel) h1
  have hu₀_span : u₀ ∈ Submodule.span ℝ {d} :=
    ((isPrimitiveIdempotent_iff_peirceOne_eq_span hd.1 hd.2.1).mp hd) ▸ hu₀_mem_d
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu₁_span
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hu₀_span
  have heq_mul : u₁ * w = u₀ * w := by
    rw [hu₁_eq, hu₀_eq]
    exact peirceProjOne_mul_self_mul_eq_peirceProjZero_of_mem_peirceHalf hc.1 hwc
  rw [← ha, ← hb, smul_mul_assoc, smul_mul_assoc, hcw, hdw, smul_smul, smul_smul] at heq_mul
  have hab : a = b := by
    have hdiff : ((a - b) * (1 / 2 : ℝ)) • w = 0 := by
      rw [sub_mul, sub_smul, heq_mul, sub_self]
    rcases smul_eq_zero.mp hdiff with h | h
    · linarith
    · exact absurd h hw0
  subst hab
  have hww_eq : w * w = a • (c + d) := by
    rw [← hu_sum, ← ha, ← hb, smul_add]
  have ha_pos : 0 < a := by
    have h1 : ⟪w, w⟫_ℝ = a * (⟪c, c⟫_ℝ + ⟪d, d⟫_ℝ) := by
      calc ⟪w, w⟫_ℝ = innerTrace J (w * w) := inner_eq_innerTrace_mul w w
        _ = a * (innerTrace J c + innerTrace J d) := by
            rw [hww_eq, map_smul, smul_eq_mul, map_add]
        _ = a * (⟪c, c⟫_ℝ + ⟪d, d⟫_ℝ) := by
            rw [inner_eq_innerTrace_mul c c, inner_eq_innerTrace_mul d d, hc.1.eq, hd.1.eq]
    have hw_pos : 0 < ⟪w, w⟫_ℝ := real_inner_self_pos.mpr hw0
    have hcd_pos : 0 < ⟪c, c⟫_ℝ + ⟪d, d⟫_ℝ :=
      add_pos (real_inner_self_pos.mpr hc.2.1) (real_inner_self_pos.mpr hd.2.1)
    nlinarith
  let s : ℝ := (Real.sqrt a)⁻¹
  have hs_sq : s * s * a = 1 := by
    simp only [s, ← mul_inv, Real.mul_self_sqrt (le_of_lt ha_pos)]
    exact inv_mul_cancel₀ (ne_of_gt ha_pos)
  let v : J := s • w
  have hv_sq : v * v = c + d := by
    change (s • w) * (s • w) = c + d
    rw [smul_mul_smul_comm, hww_eq, smul_smul, hs_sq, one_smul]
  have hvc : c * v = (1 / 2 : ℝ) • v := by
    change c * (s • w) = (1 / 2 : ℝ) • (s • w)
    rw [mul_smul_comm, hcw, smul_comm]
  have hvd : d * v = (1 / 2 : ℝ) • v := by
    change d * (s • w) = (1 / 2 : ℝ) • (s • w)
    rw [mul_smul_comm, hdw, smul_comm]
  have hv_mem1 : v ∈ peirceOne ℝ (c + d) := by
    rw [mem_peirceOne_iff, add_mul, hvc, hvd]; module
  let e₀ : J := 1 - (c + d)
  have he₀_idem : IsIdempotentElem e₀ := isIdempotentElem_one_sub hcd_idem
  have he₀_v : e₀ * v = 0 := by
    change (1 - (c + d)) * v = 0
    rw [sub_mul, one_mul, (mem_peirceOne_iff ℝ).mp hv_mem1, sub_self]
  have he₀_c : e₀ * c = 0 := by
    change (1 - (c + d)) * c = 0
    rw [sub_mul, one_mul, add_mul, hc.1.eq, mul_comm d c, hcd, add_zero, sub_self]
  let u : J := e₀ + v
  have hu_sq : u * u = 1 := by
    change (e₀ + v) * (e₀ + v) = 1
    rw [add_mul, mul_add, mul_add, he₀_idem.eq, he₀_v, mul_comm v e₀, he₀_v, hv_sq]
    change (1 - (c + d)) + 0 + (0 + (c + d)) = 1
    abel
  have hUc : quadOp ℝ u c = d := by
    have huc : u * c = (1 / 2 : ℝ) • v := by
      change (e₀ + v) * c = (1 / 2 : ℝ) • v
      rw [add_mul, he₀_c, zero_add, mul_comm v c, hvc]
    have huv : u * v = c + d := by
      change (e₀ + v) * v = c + d
      rw [add_mul, he₀_v, zero_add, hv_sq]
    rw [quadOp_apply, hu_sq, one_mul, huc, mul_smul_comm, huv, smul_smul]
    norm_num
  rw [← hUc, trace_mulLeft_quadOp_of_mul_self_eq_one hu_sq c]

/-- Two orthogonal idempotents in a Euclidean Jordan algebra have commuting left-multiplication
operators. -/
theorem commute_mulLeft_of_isIdempotentElem_mul_eq_zero {a b : J}
    (ha : IsIdempotentElem a) (hab : a * b = 0) :
    Commute (LinearMap.mulLeft ℝ a) (LinearMap.mulLeft ℝ b) := by
  ext x
  simp only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply]
  have hb0 : b ∈ peirceZero ℝ a := (mem_peirceZero_iff ℝ).mpr hab
  set x₁ := peirceProjOne ℝ a x
  set x₂ := peirceProjHalf ℝ a x
  set x₀ := peirceProjZero ℝ a x
  have hx : x = x₁ + x₂ + x₀ := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ a x
  have hx₁ : x₁ ∈ peirceOne ℝ a := peirceProjOne_mem_peirceOne ℝ ha x
  have hx₂ : x₂ ∈ peirceHalf ℝ a := peirceProjHalf_mem_peirceHalf ℝ ha x
  have hx₀ : x₀ ∈ peirceZero ℝ a := peirceProjZero_mem_peirceZero ℝ ha x
  have h1 : b * x₁ = 0 :=
    mul_comm x₁ b ▸ mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ ha hx₁ hb0
  have h2 : b * x₂ ∈ peirceHalf ℝ a :=
    mul_comm x₂ b ▸ mul_mem_peirceHalf_of_mem_peirceZero ℝ ha hx₂ hb0
  have h0 : b * x₀ ∈ peirceZero ℝ a := mul_mem_peirceZero ℝ ha hb0 hx₀
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [mul_add, h1, (mem_peirceOne_iff ℝ).mp hx₁, (mem_peirceHalf_iff ℝ).mp hx₂,
    (mem_peirceZero_iff ℝ).mp hx₀, (mem_peirceHalf_iff ℝ).mp h2,
    (mem_peirceZero_iff ℝ).mp h0, mul_zero, mul_smul_comm]

/-- Left multiplication operators of the elements of a Jordan frame commute pairwise. -/
theorem JordanFrame.commute_mulLeft_idem {r : ℕ} (F : JordanFrame J r) (a b : Fin r) :
    Commute (LinearMap.mulLeft ℝ (F.idem a)) (LinearMap.mulLeft ℝ (F.idem b)) := by
  by_cases hab : a = b
  · subst hab; exact Commute.refl _
  · exact commute_mulLeft_of_isIdempotentElem_mul_eq_zero (F.idem_isIdempotent a)
      (F.orthogonal hab)

/-- In a simple Euclidean Jordan algebra, any two primitive idempotents in the same Jordan frame
have the same operator trace `tr(L_{F.idem i}) = tr(L_{F.idem j})`. -/
private lemma trace_mulLeft_eq_of_jordanFrame_simple [FiniteDimensional ℝ J]
    (hS : IsSimpleEuclideanJordan J) {r : ℕ} (F : JordanFrame J r) (i j : Fin r) :
    LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (F.idem i)) =
      LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (F.idem j)) := by
  classical
  let G : SimpleGraph (Fin r) :=
    { Adj := fun a b ↦ a ≠ b ∧ peirceHalf ℝ (F.idem a) ⊓ peirceHalf ℝ (F.idem b) ≠ ⊥
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [inf_comm]⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  have hedge : ∀ a b : Fin r, G.Adj a b →
      LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (F.idem a)) =
        LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (F.idem b)) := by
    intro a b ⟨hne, hbot⟩
    have hne_bot : ∃ w : J, w ∈ peirceHalf ℝ (F.idem a) ⊓ peirceHalf ℝ (F.idem b) ∧ w ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot (eq_bot_iff.mpr fun w hw ↦ (Submodule.mem_bot ℝ).mpr (h w hw))
    obtain ⟨w, ⟨hwa, hwb⟩, hw0⟩ := hne_bot
    exact trace_mulLeft_eq_of_peirceHalf_inter_ne_bot (F.isPrimitive a) (F.isPrimitive b)
      (F.orthogonal hne) hwa hwb hw0
  have hreach : ∀ a b : Fin r, G.Reachable a b →
      LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (F.idem a)) =
        LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (F.idem b)) := by
    intro a b hr
    rw [SimpleGraph.reachable_eq_reflTransGen] at hr
    induction hr with
    | refl => rfl
    | tail _ hab ih => exact ih.trans (hedge _ _ hab)
  apply hreach i j
  let C : Finset (Fin r) := Finset.univ.filter fun k ↦ G.Reachable i k
  let z : J := ∑ k ∈ C, F.idem k
  have hz_idem : IsIdempotentElem z := by
    rw [IsIdempotentElem]
    change (∑ k ∈ C, F.idem k) * (∑ l ∈ C, F.idem l) = ∑ k ∈ C, F.idem k
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · exact (F.idem_isIdempotent k).eq
    · intro l _ hlk; exact F.orthogonal hlk.symm
    · intro hnk; exact (hnk hk).elim
  have hz_cent : IsCentralIdempotent z := by
    refine ⟨hz_idem, eq_bot_iff.mpr fun w hw ↦ (Submodule.mem_bot ℝ).mpr ?_⟩
    have hcomm_idem := F.commute_mulLeft_idem
    have hP_comm : ∀ a b : Fin r,
        Commute (peirceProjHalf ℝ (F.idem a)) (LinearMap.mulLeft ℝ (F.idem b)) := by
      intro a b
      rw [peirceProjHalf_def]
      exact ((hcomm_idem a b).sub_left ((hcomm_idem a b).mul_left (hcomm_idem a b))).smul_left 4
    have hzero_cross : ∀ a ∈ C, ∀ b ∉ C,
        peirceProjHalf ℝ (F.idem a) (peirceProjHalf ℝ (F.idem b) w) = 0 := by
      intro a ha b hb
      have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
      have hnotadj : ¬ G.Adj a b := fun hadj ↦ by
        rw [Finset.mem_filter] at ha
        exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, ha.2.trans hadj.reachable⟩)
      have hbot : peirceHalf ℝ (F.idem a) ⊓ peirceHalf ℝ (F.idem b) = ⊥ := by
        by_contra hne; exact hnotadj ⟨hab, hne⟩
      have hmem_a : peirceProjHalf ℝ (F.idem a) (peirceProjHalf ℝ (F.idem b) w) ∈
          peirceHalf ℝ (F.idem a) :=
        peirceProjHalf_mem_peirceHalf ℝ (F.idem_isIdempotent a) _
      have hmem_b : peirceProjHalf ℝ (F.idem a) (peirceProjHalf ℝ (F.idem b) w) ∈
          peirceHalf ℝ (F.idem b) := by
        rw [mem_peirceHalf_iff]
        have hc := DFunLike.congr_fun (hP_comm a b).eq (peirceProjHalf ℝ (F.idem b) w)
        simp only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] at hc
        rw [← hc, (mem_peirceHalf_iff ℝ).mp (peirceProjHalf_mem_peirceHalf ℝ
          (F.idem_isIdempotent b) w), map_smul]
      have hmem_bot : peirceProjHalf ℝ (F.idem a) (peirceProjHalf ℝ (F.idem b) w) ∈
          (⊥ : Submodule ℝ J) := hbot ▸ ⟨hmem_a, hmem_b⟩
      exact (Submodule.mem_bot ℝ).mp hmem_bot
    have hya_zero : ∀ a ∈ C, peirceProjHalf ℝ (F.idem a) w = 0 := by
      intro a ha
      set y := peirceProjHalf ℝ (F.idem a) w
      have hy_a : y ∈ peirceHalf ℝ (F.idem a) :=
        peirceProjHalf_mem_peirceHalf ℝ (F.idem_isIdempotent a) w
      have hy_z : y ∈ peirceHalf ℝ z := by
        rw [mem_peirceHalf_iff]
        have hcomm_z : Commute (peirceProjHalf ℝ (F.idem a)) (LinearMap.mulLeft ℝ z) := by
          have hLz : LinearMap.mulLeft ℝ z = ∑ k ∈ C, LinearMap.mulLeft ℝ (F.idem k) := by
            ext u; simp only [LinearMap.mulLeft_apply, LinearMap.coe_sum, Finset.sum_apply, z,
              Finset.sum_mul]
          rw [hLz]
          exact Commute.sum_right _ _ _ fun k _ ↦ hP_comm a k
        have hc := DFunLike.congr_fun hcomm_z.eq w
        simp only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] at hc
        rw [← hc, (mem_peirceHalf_iff ℝ).mp hw, map_smul]
      have hy_cb0 : ∀ b ∉ C, F.idem b * y = 0 := by
        intro b hb
        have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
        have h1 : peirceProjOne ℝ (F.idem b) y = 0 := by
          have hmem1 : peirceProjOne ℝ (F.idem b) y ∈ peirceOne ℝ (F.idem b) :=
            peirceProjOne_mem_peirceOne ℝ (F.idem_isIdempotent b) y
          have hca0 : F.idem a ∈ peirceZero ℝ (F.idem b) :=
            (mem_peirceZero_iff ℝ).mpr (F.orthogonal hab.symm)
          have hca_zero : F.idem a * peirceProjOne ℝ (F.idem b) y = 0 :=
            mul_comm _ (F.idem a) ▸
              mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ (F.idem_isIdempotent b) hmem1 hca0
          have hcomm_p1 :
              Commute (peirceProjOne ℝ (F.idem b)) (LinearMap.mulLeft ℝ (F.idem a)) := by
            rw [peirceProjOne_def]
            exact (((hcomm_idem b a).mul_left (hcomm_idem b a)).smul_left 2).sub_left
              (hcomm_idem b a)
          have hc := DFunLike.congr_fun hcomm_p1.eq y
          simp only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] at hc
          rw [(mem_peirceHalf_iff ℝ).mp hy_a, map_smul, hca_zero] at hc
          exact (smul_eq_zero.mp hc).resolve_left (by rw [invOf_eq_inv]; norm_num)
        have h2 : peirceProjHalf ℝ (F.idem b) y = 0 := by
          have hcomm_pp : Commute (peirceProjHalf ℝ (F.idem a)) (peirceProjHalf ℝ (F.idem b)) := by
            rw [peirceProjHalf_def ℝ (F.idem b)]
            exact ((hP_comm a b).sub_right ((hP_comm a b).mul_right (hP_comm a b))).smul_right 4
          have hc := DFunLike.congr_fun hcomm_pp.eq w
          simp only [_root_.mul_apply_eq_comp] at hc
          rw [← hc]
          exact hzero_cross a ha b hb
        have hy_zero : y = peirceProjZero ℝ (F.idem b) y := by
          have hd := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ (F.idem b) y
          rw [h1, h2, zero_add, zero_add] at hd; exact hd
        rw [hy_zero]
        exact (mem_peirceZero_iff ℝ).mp (peirceProjZero_mem_peirceZero ℝ (F.idem_isIdempotent b) y)
      have hy_one_z : y ∈ peirceOne ℝ z := by
        rw [mem_peirceOne_iff]
        have h1y : (1 : J) * y = z * y + ∑ b ∈ Cᶜ, F.idem b * y := by
          rw [← F.sum_eq_one, Finset.sum_mul, ← Finset.sum_add_sum_compl C,
            Finset.sum_mul]
        have hcompl : ∑ b ∈ Cᶜ, F.idem b * y = 0 :=
          Finset.sum_eq_zero fun b hb ↦ hy_cb0 b (Finset.mem_compl.mp hb)
        rw [one_mul, hcompl, add_zero] at h1y
        exact h1y.symm
      exact (Submodule.disjoint_def.mp (disjoint_peirceOne_peirceHalf ℝ z)) y hy_one_z hy_z
    have hzw0 : z * w = 0 := by
      change (∑ a ∈ C, F.idem a) * w = 0
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have h1 : peirceProjOne ℝ (F.idem a) w = 0 := by
        have hmem1 : peirceProjOne ℝ (F.idem a) w ∈ peirceOne ℝ (F.idem a) :=
          peirceProjOne_mem_peirceOne ℝ (F.idem_isIdempotent a) w
        have hmem1_z : peirceProjOne ℝ (F.idem a) w ∈ peirceOne ℝ z := by
          rw [mem_peirceOne_iff]
          change (∑ k ∈ C, F.idem k) * peirceProjOne ℝ (F.idem a) w = _
          rw [Finset.sum_mul, Finset.sum_eq_single a]
          · exact (mem_peirceOne_iff ℝ).mp hmem1
          · intro k _ hka
            have hk0 : F.idem k ∈ peirceZero ℝ (F.idem a) :=
              (mem_peirceZero_iff ℝ).mpr (F.orthogonal hka.symm)
            exact mul_comm _ (F.idem k) ▸
              mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ (F.idem_isIdempotent a) hmem1 hk0
          · intro hna; exact (hna ha).elim
        have hmem_hz : peirceProjOne ℝ (F.idem a) w ∈ peirceHalf ℝ z := by
          rw [mem_peirceHalf_iff]
          have hcomm_p1 : Commute (peirceProjOne ℝ (F.idem a)) (LinearMap.mulLeft ℝ z) := by
            have hLz : LinearMap.mulLeft ℝ z = ∑ k ∈ C, LinearMap.mulLeft ℝ (F.idem k) := by
              ext u; simp only [LinearMap.mulLeft_apply, LinearMap.coe_sum, Finset.sum_apply, z,
                Finset.sum_mul]
            rw [hLz]
            refine Commute.sum_right _ _ _ fun k _ ↦ ?_
            rw [peirceProjOne_def]
            exact (((hcomm_idem a k).mul_left (hcomm_idem a k)).smul_left 2).sub_left
              (hcomm_idem a k)
          have hc := DFunLike.congr_fun hcomm_p1.eq w
          simp only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] at hc
          rw [← hc, (mem_peirceHalf_iff ℝ).mp hw, map_smul]
        exact (Submodule.disjoint_def.mp (disjoint_peirceOne_peirceHalf ℝ z)) _ hmem1_z hmem_hz
      have h2 : peirceProjHalf ℝ (F.idem a) w = 0 := hya_zero a ha
      have hw0 : w = peirceProjZero ℝ (F.idem a) w := by
        have hd := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ (F.idem a) w
        rw [h1, h2, zero_add, zero_add] at hd; exact hd
      rw [hw0]
      exact (mem_peirceZero_iff ℝ).mp (peirceProjZero_mem_peirceZero ℝ (F.idem_isIdempotent a) w)
    have hhw := (mem_peirceHalf_iff ℝ).mp hw
    rw [hzw0] at hhw
    exact (smul_eq_zero.mp hhw.symm).resolve_left (by rw [invOf_eq_inv]; norm_num)
  have hiC : i ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ i, SimpleGraph.Reachable.refl i⟩
  have hz_ne0 : z ≠ 0 := by
    intro hz0
    have : IsFormallyReal J := EuclideanJordanAlgebra.isFormallyReal
    have h := (sum_isIdempotentElem_eq_zero_iff (s := C) (e := F.idem)
      (fun k _ ↦ F.idem_isIdempotent k)).mp hz0
    exact F.idem_ne_zero i (h i hiC)
  have hz1 : z = 1 := (hS.2 z hz_cent).resolve_left hz_ne0
  by_contra hnot
  have hj_notC : j ∉ C := fun hjC ↦ hnot (Finset.mem_filter.mp hjC).2
  have hzj : z * F.idem j = 0 := by
    change (∑ k ∈ C, F.idem k) * F.idem j = 0
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun k hk ↦ F.orthogonal (fun hkj ↦ hj_notC (hkj ▸ hk))
  rw [hz1, one_mul] at hzj
  exact F.idem_ne_zero j hzj

/-- In a simple Euclidean Jordan algebra, any two orthogonal primitive idempotents have the same
operator trace `tr(L_c) = tr(L_d)`. -/
private lemma trace_mulLeft_eq_of_orthogonal_primitive_simple [FiniteDimensional ℝ J]
    (hS : IsSimpleEuclideanJordan J)
    {c d : J} (hc : IsPrimitiveIdempotent c) (hd : IsPrimitiveIdempotent d) (hcd : c * d = 0) :
    LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c) =
      LinearMap.trace ℝ J (LinearMap.mulLeft ℝ d) := by
  have hcd_idem : IsIdempotentElem (c + d) := isIdempotentElem_add_of_mul_eq_zero hc.1 hd.1 hcd
  have hrem_idem : IsIdempotentElem (1 - (c + d)) := isIdempotentElem_one_sub hcd_idem
  obtain ⟨k, e, he_prim, he_orth, he_sum⟩ := exists_primitive_decomp_of_isIdempotentElem hrem_idem
  have he_mem : ∀ i : Fin k, e i ∈ peirceZero ℝ (c + d) := fun i ↦ by
    rw [peirceZero_eq_peirceOne_one_sub, mem_peirceOne_iff, ← he_sum, Finset.sum_mul,
      Finset.sum_eq_single i]
    · exact (he_prim i).1.eq
    · intro j _ hji; exact he_orth hji
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have he_c : ∀ i : Fin k, c * e i = 0 := fun i ↦ by
    have hc1 : c ∈ peirceOne ℝ (c + d) := by
      rw [mem_peirceOne_iff, add_mul, hc.1.eq, mul_comm d c, hcd, add_zero]
    exact mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hcd_idem hc1 (he_mem i)
  have he_d : ∀ i : Fin k, d * e i = 0 := fun i ↦ by
    have hd1 : d ∈ peirceOne ℝ (c + d) := by
      rw [mem_peirceOne_iff, add_mul, hcd, hd.1.eq, zero_add]
    exact mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hcd_idem hd1 (he_mem i)
  let pair : Fin 2 → J := ![c, d]
  let idem : Fin (2 + k) → J := Fin.append pair e
  let F : JordanFrame J (2 + k) :=
    { idem := idem
      isPrimitive := fun idx ↦ by
        refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) idx
        · simp only [idem, Fin.append_left]
          fin_cases i₁ <;> [exact hc; exact hd]
        · simpa only [idem, Fin.append_right] using he_prim i₂
      orthogonal := fun idx₁ idx₂ hne ↦ by
        revert hne
        refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) idx₁ <;>
          refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) idx₂ <;>
          intro hne
        · simp only [idem, Fin.append_left]
          fin_cases i₁ <;> fin_cases j₁
          · exact absurd rfl hne
          · exact hcd
          · exact mul_comm c d ▸ hcd
          · exact absurd rfl hne
        · simp only [idem, Fin.append_left, Fin.append_right]
          fin_cases i₁ <;> [exact he_c j₂; exact he_d j₂]
        · simp only [idem, Fin.append_left, Fin.append_right]
          fin_cases j₁ <;> [exact mul_comm c (e i₂) ▸ he_c i₂; exact mul_comm d (e i₂) ▸ he_d i₂]
        · simp only [idem, Fin.append_right]
          exact he_orth (fun h ↦ hne (by subst h; rfl))
      sum_eq_one := by
        rw [Fin.sum_univ_add]
        simp only [idem, Fin.append_left, Fin.append_right, Fin.sum_univ_two, pair,
          Matrix.cons_val_zero, Matrix.cons_val_one, he_sum, add_sub_cancel] }
  have h := trace_mulLeft_eq_of_jordanFrame_simple hS F (Fin.castAdd k 0) (Fin.castAdd k 1)
  simpa only [F, idem, Fin.append_left, pair, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- **Constancy of `tr(L_c)` on primitive idempotents of a simple Euclidean Jordan algebra**:
for any two primitive idempotents `c, d` in a simple finite-dimensional Euclidean Jordan algebra,
`LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c) = LinearMap.trace ℝ J (LinearMap.mulLeft ℝ d)`. -/
theorem trace_mulLeft_eq_of_isPrimitive_simple [FiniteDimensional ℝ J]
    (hS : IsSimpleEuclideanJordan J)
    {c d : J} (hc : IsPrimitiveIdempotent c) (hd : IsPrimitiveIdempotent d) :
    LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c) =
      LinearMap.trace ℝ J (LinearMap.mulLeft ℝ d) := by
  set d₁ := peirceProjOne ℝ c d
  set d₂ := peirceProjHalf ℝ c d
  set d₀ := peirceProjZero ℝ c d
  have hd_decomp : d = d₁ + d₂ + d₀ := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ c d
  have hd₁_mem : d₁ ∈ peirceOne ℝ c := peirceProjOne_mem_peirceOne ℝ hc.1 d
  have hd₂_mem : d₂ ∈ peirceHalf ℝ c := peirceProjHalf_mem_peirceHalf ℝ hc.1 d
  have hd₀_mem : d₀ ∈ peirceZero ℝ c := peirceProjZero_mem_peirceZero ℝ hc.1 d
  have hd₁_span : d₁ ∈ Submodule.span ℝ {c} :=
    ((isPrimitiveIdempotent_iff_peirceOne_eq_span hc.1 hc.2.1).mp hc) ▸ hd₁_mem
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hd₁_span
  have hα' : d₁ = α • c := hα.symm
  have hcd_eq : c * d = α • c + (1 / 2 : ℝ) • d₂ := by
    conv_lhs => rw [hd_decomp]
    rw [mul_add, mul_add, (mem_peirceOne_iff ℝ).mp hd₁_mem, hα',
      (mem_peirceHalf_iff ℝ).mp hd₂_mem, invOf_eq_inv, one_div,
      (mem_peirceZero_iff ℝ).mp hd₀_mem, add_zero]
  have o12 : ⟪c, d₂⟫_ℝ = 0 :=
    (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_peirceOne_peirceHalf c)) c
      ((mem_peirceOne_iff ℝ).mpr hc.1.eq) d₂ hd₂_mem
  have o21 : ⟪d₂, c⟫_ℝ = 0 := by rw [real_inner_comm, o12]
  have o10 : ⟪c, d₀⟫_ℝ = 0 :=
    (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_peirceOne_peirceZero c)) c
      ((mem_peirceOne_iff ℝ).mpr hc.1.eq) d₀ hd₀_mem
  have o20 : ⟪d₂, d₀⟫_ℝ = 0 :=
    real_inner_comm d₀ d₂ ▸
      (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_peirceZero_peirceHalf c)) d₀ hd₀_mem d₂ hd₂_mem
  have hcd_inner : ⟪c, d⟫_ℝ = α * ⟪c, c⟫_ℝ := by
    conv_lhs => rw [hd_decomp]
    rw [inner_add_right, inner_add_right, hα', real_inner_smul_right, o12, o10, add_zero, add_zero]
  have hα_rel : α * ⟪c, c⟫_ℝ = α ^ 2 * ⟪c, c⟫_ℝ + (1 / 2 : ℝ) * ⟪d₂, d₂⟫_ℝ := by
    have hdd : ⟪c, d * d⟫_ℝ = α * ⟪c, c⟫_ℝ := by rw [hd.1.eq, hcd_inner]
    have h2 : ⟪c, d * d⟫_ℝ = α ^ 2 * ⟪c, c⟫_ℝ + (1 / 2 : ℝ) * ⟪d₂, d₂⟫_ℝ := by
      calc ⟪c, d * d⟫_ℝ = ⟪c * d, d⟫_ℝ := (EuclideanJordanAlgebra.inner_mul_left c d d).symm
        _ = ⟪α • c + (1 / 2 : ℝ) • d₂, α • c + d₂ + d₀⟫_ℝ := by
            rw [hcd_eq, ← hα', ← hd_decomp]
        _ = α ^ 2 * ⟪c, c⟫_ℝ + (1 / 2 : ℝ) * ⟪d₂, d₂⟫_ℝ := by
            simp only [inner_add_left, inner_add_right, real_inner_smul_left,
              real_inner_smul_right, o12, o21, o10, o20]
            ring
    linarith
  have hc_pos : 0 < ⟪c, c⟫_ℝ := real_inner_self_pos.mpr hc.2.1
  have hd2_nonneg : 0 ≤ ⟪d₂, d₂⟫_ℝ := real_inner_self_nonneg
  by_cases hα0 : α = 0
  · have hd2_0 : d₂ = 0 := by
      rw [hα0] at hα_rel
      norm_num at hα_rel
      exact hα_rel
    have hcd0 : c * d = 0 := by rw [hcd_eq, hα0, hd2_0, zero_smul, smul_zero, add_zero]
    exact trace_mulLeft_eq_of_orthogonal_primitive_simple hS hc hd hcd0
  · by_cases hα1 : α = 1
    · have hd2_0 : d₂ = 0 := by
        rw [hα1] at hα_rel
        norm_num at hα_rel
        exact hα_rel
      have hd_eq : c + d₀ = d := by
        rw [hd_decomp, hα', hα1, one_smul, hd2_0, add_zero]
      have hd₀_idem : IsIdempotentElem d₀ := by
        have hsq : (c + d₀) * (c + d₀) = c + d₀ := by rw [hd_eq, hd.1.eq]
        have hcd0 : c * d₀ = 0 := (mem_peirceZero_iff ℝ).mp hd₀_mem
        rw [add_mul, mul_add, mul_add, hc.1.eq, hcd0, mul_comm d₀ c, hcd0, add_zero,
          zero_add] at hsq
        rw [IsIdempotentElem]
        linear_combination (norm := abel) hsq
      rcases hd.2.2 c d₀ hc.1 hd₀_idem ((mem_peirceZero_iff ℝ).mp hd₀_mem) hd_eq with h0 | h0
      · exact absurd h0 hc.2.1
      · rw [← hd_eq, h0, add_zero]
    · have hnonneg : 0 ≤ α * (1 - α) := by nlinarith
      have hα_pos : 0 < α := by
        by_contra h
        push Not at h
        have hlt : α < 0 := lt_of_le_of_ne h hα0
        nlinarith
      have hα_lt1 : α < 1 := by
        by_contra h
        push Not at h
        have hgt : 1 < α := lt_of_le_of_ne h (Ne.symm hα1)
        nlinarith
      set x : J := c - d
      have hx_decomp : x = (1 - α) • c - d₂ - d₀ := by
        change c - d = (1 - α) • c - d₂ - d₀
        conv_lhs => rw [hd_decomp, hα']
        module
      have hx_sq : x * x = (1 - α) • c + d₀ := by
        have h : (c - d) * (c - d) = c + d - (2 : ℝ) • (c * d) := by
          rw [sub_mul, mul_sub, mul_sub, hc.1.eq, hd.1.eq, mul_comm d c]; module
        rw [show x * x = (c - d) * (c - d) from rfl, h, hcd_eq]
        conv_lhs => rw [hd_decomp, hα']
        module
      have hQd_span : quadOp ℝ d c ∈ Submodule.span ℝ {d} := by
        rw [← (isPrimitiveIdempotent_iff_peirceOne_eq_span hd.1 hd.2.1).mp hd,
          ← peirceProjOne_eq_quadOp ℝ hd.1]
        exact peirceProjOne_mem_peirceOne ℝ hd.1 c
      obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp hQd_span
      have hd2_sq_mem := mul_mem_peirceOne_sup_peirceZero_of_mem_peirceHalf ℝ hc.1 hd₂_mem hd₂_mem
      have hd2_sq_h : peirceProjHalf ℝ c (d₂ * d₂) = 0 := by
        obtain ⟨u₁, hu₁, u₀, hu₀, hsum⟩ := Submodule.mem_sup.mp hd2_sq_mem
        rw [← hsum, map_add, peirceProjHalf_eq_zero_of_mem_peirceOne ℝ hu₁,
          peirceProjHalf_eq_zero_of_mem_peirceZero ℝ hu₀, add_zero]
      have hd1_d0 : d₁ * d₀ = 0 :=
        mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hc.1 hd₁_mem hd₀_mem
      have hd1_d2 : d₁ * d₂ = (α / 2 : ℝ) • d₂ := by
        rw [hα', smul_mul_assoc, (mem_peirceHalf_iff ℝ).mp hd₂_mem, invOf_eq_inv, smul_smul]
        ring_nf
      have hd0_d2_mem : d₀ * d₂ ∈ peirceHalf ℝ c :=
        mul_comm d₂ d₀ ▸ mul_mem_peirceHalf_of_mem_peirceZero ℝ hc.1 hd₂_mem hd₀_mem
      have hd1_sq : d₁ * d₁ = (α ^ 2) • c := by
        rw [hα', smul_mul_smul_comm, hc.1.eq, sq]
      have hd_sq_expand : d = d₁ * d₁ + d₂ * d₂ + d₀ * d₀ + (2 : ℝ) • (d₁ * d₂) +
          (2 : ℝ) • (d₀ * d₂) := by
        calc d = d * d := hd.1.eq.symm
          _ = (d₁ + d₂ + d₀) * (d₁ + d₂ + d₀) := by rw [← hd_decomp]
          _ = d₁ * d₁ + d₂ * d₂ + d₀ * d₀ + (2 : ℝ) • (d₁ * d₂) + (2 : ℝ) • (d₀ * d₂) := by
              simp only [add_mul, mul_add, hd1_d0, mul_comm d₀ d₁, mul_comm d₂ d₁, mul_comm d₂ d₀]
              module
      have hP1_d2sq : peirceProjOne ℝ c (d₂ * d₂) = (α - α ^ 2) • c := by
        have h := congrArg (peirceProjOne ℝ c) hd_sq_expand
        have hp1_d : peirceProjOne ℝ c d = α • c := hα'
        have hp1_d1sq : peirceProjOne ℝ c (d₁ * d₁) = (α ^ 2) • c := by
          rw [hd1_sq, map_smul, peirceProjOne_eq_self_of_mem_peirceOne ℝ
            ((mem_peirceOne_iff ℝ).mpr hc.1.eq)]
        have hp1_d0sq : peirceProjOne ℝ c (d₀ * d₀) = 0 :=
          peirceProjOne_eq_zero_of_mem_peirceZero ℝ (mul_mem_peirceZero ℝ hc.1 hd₀_mem hd₀_mem)
        have hp1_d1d2 : peirceProjOne ℝ c (d₁ * d₂) = 0 :=
          peirceProjOne_eq_zero_of_mem_peirceHalf ℝ
            (mul_comm d₂ d₁ ▸ mul_mem_peirceHalf_of_mem_peirceOne ℝ hc.1 hd₂_mem hd₁_mem)
        have hp1_d0d2 : peirceProjOne ℝ c (d₀ * d₂) = 0 :=
          peirceProjOne_eq_zero_of_mem_peirceHalf ℝ hd0_d2_mem
        simp only [map_add, map_smul, hp1_d, hp1_d1sq, hp1_d0sq, hp1_d1d2, hp1_d0d2,
          smul_zero, add_zero] at h
        rw [sub_smul]; linear_combination (norm := abel) -h
      have hP0_d2sq_rel : d₀ = d₀ * d₀ + peirceProjZero ℝ c (d₂ * d₂) := by
        have h := congrArg (peirceProjZero ℝ c) hd_sq_expand
        have hp0_d : peirceProjZero ℝ c d = d₀ := rfl
        have hp0_d1sq : peirceProjZero ℝ c (d₁ * d₁) = 0 :=
          peirceProjZero_eq_zero_of_mem_peirceOne ℝ (mul_mem_peirceOne ℝ hc.1 hd₁_mem hd₁_mem)
        have hp0_d0sq : peirceProjZero ℝ c (d₀ * d₀) = d₀ * d₀ :=
          peirceProjZero_eq_self_of_mem_peirceZero ℝ (mul_mem_peirceZero ℝ hc.1 hd₀_mem hd₀_mem)
        have hp0_d1d2 : peirceProjZero ℝ c (d₁ * d₂) = 0 :=
          peirceProjZero_eq_zero_of_mem_peirceHalf ℝ
            (mul_comm d₂ d₁ ▸ mul_mem_peirceHalf_of_mem_peirceOne ℝ hc.1 hd₂_mem hd₁_mem)
        have hp0_d0d2 : peirceProjZero ℝ c (d₀ * d₂) = 0 :=
          peirceProjZero_eq_zero_of_mem_peirceHalf ℝ hd0_d2_mem
        simp only [map_add, map_smul, hp0_d, hp0_d1sq, hp0_d0sq, hp0_d1d2, hp0_d0d2,
          zero_add, smul_zero, add_zero] at h
        rw [add_comm]; exact h
      have hQd_expand : quadOp ℝ d c = (2 : ℝ) • ((α ^ 2) • c + (α / 4 : ℝ) • d₂ +
          (α / 2 : ℝ) • d₂ + (1 / 2 : ℝ) • (d₂ * d₂) + (1 / 2 : ℝ) • (d₀ * d₂)) -
          (α • c + (1 / 2 : ℝ) • d₂) := by
        rw [quadOp_apply, hd.1.eq, mul_comm d c, hcd_eq]
        congr 1; congr 1
        conv_lhs => arg 1; rw [hd_decomp]
        rw [hα', mul_add, add_mul, add_mul, add_mul, add_mul]
        have h1 : (α • c) * (α • c) = (α ^ 2) • c := by rw [smul_mul_smul_comm, hc.1.eq, sq]
        have h2 : (α • c) * ((1 / 2 : ℝ) • d₂) = (α / 4 : ℝ) • d₂ := by
          rw [smul_mul_smul_comm, (mem_peirceHalf_iff ℝ).mp hd₂_mem, invOf_eq_inv, smul_smul]
          ring_nf
        have h3 : d₂ * (α • c) = (α / 2 : ℝ) • d₂ := by rw [mul_comm, ← hα', hd1_d2]
        have h4 : d₂ * ((1 / 2 : ℝ) • d₂) = (1 / 2 : ℝ) • (d₂ * d₂) := mul_smul_comm _ _ _
        have h5 : d₀ * (α • c) = 0 := by
          rw [mul_smul_comm, mul_comm d₀ c, (mem_peirceZero_iff ℝ).mp hd₀_mem, smul_zero]
        have h6 : d₀ * ((1 / 2 : ℝ) • d₂) = (1 / 2 : ℝ) • (d₀ * d₂) := mul_smul_comm _ _ _
        rw [h1, h2, h3, h4, h5, h6]
        module
      have hβ_eq : β = α := by
        have h1 := congrArg (peirceProjOne ℝ c) (hβ.trans hQd_expand)
        have hlhs : peirceProjOne ℝ c (β • d) = (β * α) • c := by
          rw [map_smul, show peirceProjOne ℝ c d = α • c from hα', smul_smul]
        have hrhs : peirceProjOne ℝ c ((2 : ℝ) • ((α ^ 2) • c + (α / 4 : ℝ) • d₂ +
            (α / 2 : ℝ) • d₂ + (1 / 2 : ℝ) • (d₂ * d₂) + (1 / 2 : ℝ) • (d₀ * d₂)) -
            (α • c + (1 / 2 : ℝ) • d₂)) = (α ^ 2) • c := by
          simp only [map_sub, map_add, map_smul,
            peirceProjOne_eq_self_of_mem_peirceOne ℝ ((mem_peirceOne_iff ℝ).mpr hc.1.eq),
            peirceProjOne_eq_zero_of_mem_peirceHalf ℝ hd₂_mem,
            peirceProjOne_eq_zero_of_mem_peirceHalf ℝ hd0_d2_mem, hP1_d2sq]
          module
        rw [hlhs, hrhs] at h1
        have hdiff : (β * α - α ^ 2) • c = 0 := by rw [sub_smul, h1, sub_self]
        have h0 : β * α - α ^ 2 = 0 := (smul_eq_zero.mp hdiff).resolve_right hc.2.1
        nlinarith
      have hP0_d2sq : peirceProjZero ℝ c (d₂ * d₂) = α • d₀ := by
        have h1 := congrArg (peirceProjZero ℝ c) (hβ.trans hQd_expand)
        rw [hβ_eq] at h1
        have hlhs : peirceProjZero ℝ c (α • d) = α • d₀ := by rw [map_smul]
        have hrhs : peirceProjZero ℝ c ((2 : ℝ) • ((α ^ 2) • c + (α / 4 : ℝ) • d₂ +
            (α / 2 : ℝ) • d₂ + (1 / 2 : ℝ) • (d₂ * d₂) + (1 / 2 : ℝ) • (d₀ * d₂)) -
            (α • c + (1 / 2 : ℝ) • d₂)) = peirceProjZero ℝ c (d₂ * d₂) := by
          simp only [map_sub, map_add, map_smul,
            peirceProjZero_eq_zero_of_mem_peirceOne ℝ ((mem_peirceOne_iff ℝ).mpr hc.1.eq),
            peirceProjZero_eq_zero_of_mem_peirceHalf ℝ hd₂_mem,
            peirceProjZero_eq_zero_of_mem_peirceHalf ℝ hd0_d2_mem]
          module
        rw [hlhs, hrhs] at h1
        exact h1.symm
      have hd₀_sq : d₀ * d₀ = (1 - α) • d₀ := by
        rw [hP0_d2sq] at hP0_d2sq_rel
        rw [sub_smul, one_smul]
        linear_combination (norm := abel) -hP0_d2sq_rel
      have hd2_sq_eq : d₂ * d₂ = (α - α ^ 2) • c + α • d₀ := by
        have hd' := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ c (d₂ * d₂)
        rw [hP1_d2sq, hd2_sq_h, hP0_d2sq, add_zero] at hd'; exact hd'
      have hd0_d2 : d₀ * d₂ = ((1 - α) / 2 : ℝ) • d₂ := by
        have h := congrArg (peirceProjHalf ℝ c) hd_sq_expand
        have hp2_d : peirceProjHalf ℝ c d = d₂ := rfl
        have hp2_d1sq : peirceProjHalf ℝ c (d₁ * d₁) = 0 :=
          peirceProjHalf_eq_zero_of_mem_peirceOne ℝ (mul_mem_peirceOne ℝ hc.1 hd₁_mem hd₁_mem)
        have hp2_d0sq : peirceProjHalf ℝ c (d₀ * d₀) = 0 :=
          peirceProjHalf_eq_zero_of_mem_peirceZero ℝ (mul_mem_peirceZero ℝ hc.1 hd₀_mem hd₀_mem)
        have hp2_d1d2 : peirceProjHalf ℝ c (d₁ * d₂) = (α / 2 : ℝ) • d₂ := by
          rw [hd1_d2, map_smul, peirceProjHalf_eq_self_of_mem_peirceHalf ℝ hd₂_mem]
        have hp2_d0d2 : peirceProjHalf ℝ c (d₀ * d₂) = d₀ * d₂ :=
          peirceProjHalf_eq_self_of_mem_peirceHalf ℝ hd0_d2_mem
        simp only [map_add, map_smul, hp2_d, hp2_d1sq, hd2_sq_h, hp2_d0sq, hp2_d1d2, hp2_d0d2,
          add_zero, zero_add] at h
        have h2 : (2 : ℝ) • (d₀ * d₂) = (1 - α) • d₂ := by
          rw [sub_smul, one_smul]
          have h' : (2 : ℝ) • ((α / 2 : ℝ) • d₂) = α • d₂ := by rw [smul_smul]; ring_nf
          rw [h'] at h; linear_combination (norm := abel) -h
        have h3 := congrArg ((1 / 2 : ℝ) • ·) h2
        simp only [smul_smul] at h3; norm_num at h3; rw [h3]; ring_nf
      have h1a_pos : 0 < 1 - α := by linarith
      have h1a_ne : (1 - α) ≠ 0 := ne_of_gt h1a_pos
      let e : J := (1 - α)⁻¹ • (x * x)
      have he_eq : e = c + (1 - α)⁻¹ • d₀ := by
        change (1 - α)⁻¹ • (x * x) = c + (1 - α)⁻¹ • d₀
        rw [hx_sq, smul_add, smul_smul, inv_mul_cancel₀ h1a_ne, one_smul]
      have he_idem : IsIdempotentElem e := by
        rw [IsIdempotentElem, he_eq, add_mul, mul_add, mul_add, hc.1.eq, mul_smul_comm,
          (mem_peirceZero_iff ℝ).mp hd₀_mem, smul_zero, mul_comm ((1 - α)⁻¹ • d₀) c,
          mul_smul_comm, (mem_peirceZero_iff ℝ).mp hd₀_mem, smul_zero, smul_mul_smul_comm,
          hd₀_sq, smul_smul, add_zero, zero_add]
        congr 1
        rw [mul_assoc, inv_mul_cancel₀ h1a_ne, mul_one]
      have he_x : e * x = x := by
        rw [he_eq, hx_decomp]
        simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hc.1.eq,
          (mem_peirceHalf_iff ℝ).mp hd₂_mem, invOf_eq_inv,
          (mem_peirceZero_iff ℝ).mp hd₀_mem, mul_comm d₀ c, hd0_d2, hd₀_sq, smul_smul]
        have hinv1 : (1 - α)⁻¹ * ((1 - α) / 2) = 1 / 2 := by field_simp
        have hinv2 : (1 - α)⁻¹ * 1 - (1 - α)⁻¹ * α = 1 := by
          rw [← mul_sub, inv_mul_cancel₀ h1a_ne]
        rw [hinv1, hinv2]
        module
      let t : ℝ := (Real.sqrt (1 - α))⁻¹
      have ht_sq : t * t = (1 - α)⁻¹ := by
        simp only [t, ← mul_inv, Real.mul_self_sqrt (le_of_lt h1a_pos)]
      let u : J := (1 - e) + t • x
      have h1e_x : (1 - e) * x = 0 := by rw [sub_mul, one_mul, he_x, sub_self]
      have hu_sq : u * u = 1 := by
        change ((1 - e) + t • x) * ((1 - e) + t • x) = 1
        rw [add_mul, mul_add, mul_add, (isIdempotentElem_one_sub he_idem).eq,
          mul_smul_comm, h1e_x, smul_zero, mul_comm (t • x) (1 - e), mul_smul_comm, h1e_x,
          smul_zero, smul_mul_smul_comm, ht_sq]
        change (1 - e) + 0 + (0 + e) = 1
        abel
      have h1e_c : (1 - e) * c = 0 := by
        rw [sub_mul, one_mul, he_eq, add_mul, hc.1.eq, smul_mul_assoc,
          mul_comm d₀ c, (mem_peirceZero_iff ℝ).mp hd₀_mem, smul_zero, add_zero, sub_self]
      have hxc : x * c = (1 - α) • c - (1 / 2 : ℝ) • d₂ := by
        change (c - d) * c = _
        rw [sub_mul, hc.1.eq, mul_comm d c, hcd_eq]; module
      have hxxc : x * (x * c) =
          ((1 - α) * (1 - α / 2)) • c - ((1 - α) / 2) • d₂ + (α / 2) • d₀ := by
        rw [hxc, hx_decomp]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hc.1.eq,
          (mem_peirceHalf_iff ℝ).mp hd₂_mem, invOf_eq_inv, mul_comm d₂ c,
          (mem_peirceZero_iff ℝ).mp hd₀_mem, mul_comm d₀ c, hd2_sq_eq, hd0_d2, smul_smul]
        module
      have hUc : quadOp ℝ u c = (1 - α) • c - d₂ + (α * (1 - α)⁻¹) • d₀ := by
        have huc : u * c = t • (x * c) := by
          change ((1 - e) + t • x) * c = t • (x * c)
          rw [add_mul, h1e_c, zero_add, smul_mul_assoc]
        have huuc : u * (u * c) = (1 - α)⁻¹ • (x * (x * c)) := by
          rw [huc]
          change ((1 - e) + t • x) * (t • (x * c)) = (1 - α)⁻¹ • (x * (x * c))
          have h1e_xc : (1 - e) * (x * c) = 0 := by
            have hed0 : e * d₀ = d₀ := by
              rw [he_eq, add_mul, (mem_peirceZero_iff ℝ).mp hd₀_mem, zero_add, smul_mul_assoc,
                hd₀_sq, smul_smul, inv_mul_cancel₀ h1a_ne, one_smul]
            have hed2 : e * d₂ = d₂ := by
              have hec : e * c = c := by
                rw [he_eq, add_mul, hc.1.eq, smul_mul_assoc, mul_comm d₀ c,
                  (mem_peirceZero_iff ℝ).mp hd₀_mem, smul_zero, add_zero]
              have h := he_x
              rw [hx_decomp, mul_sub, mul_sub, mul_smul_comm, hec, hed0] at h
              linear_combination (norm := abel) -h
            rw [hxc, mul_sub, mul_smul_comm, mul_smul_comm, h1e_c, smul_zero, zero_sub,
              sub_mul, one_mul, hed2, sub_self, smul_zero, neg_zero]
          rw [add_mul, mul_smul_comm, h1e_xc, smul_zero, zero_add, smul_mul_smul_comm, ht_sq]
        rw [quadOp_apply, hu_sq, one_mul, huuc, hxxc]
        have h1 : (2 : ℝ) * ((1 - α)⁻¹ * ((1 - α) * (1 - α / 2))) - 1 = 1 - α := by
          field_simp; ring
        have h2 : (2 : ℝ) * ((1 - α)⁻¹ * ((1 - α) / 2)) = 1 := by field_simp
        have h3 : (2 : ℝ) * ((1 - α)⁻¹ * (α / 2)) = α * (1 - α)⁻¹ := by ring
        calc (2 : ℝ) • (1 - α)⁻¹ •
              (((1 - α) * (1 - α / 2)) • c - ((1 - α) / 2) • d₂ + (α / 2) • d₀) - c
            = ((2 : ℝ) * ((1 - α)⁻¹ * ((1 - α) * (1 - α / 2))) - 1) • c -
              ((2 : ℝ) * ((1 - α)⁻¹ * ((1 - α) / 2))) • d₂ +
              ((2 : ℝ) * ((1 - α)⁻¹ * (α / 2))) • d₀ := by module
          _ = (1 - α) • c - d₂ + (α * (1 - α)⁻¹) • d₀ := by rw [h1, h2, h3, one_smul]
      have hUc_orth_d : quadOp ℝ u c * d = 0 := by
        rw [hUc]
        conv_lhs => arg 2; rw [hd_decomp, hα']
        simp only [add_mul, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, hc.1.eq,
          (mem_peirceHalf_iff ℝ).mp hd₂_mem, invOf_eq_inv, mul_comm d₂ c,
          (mem_peirceZero_iff ℝ).mp hd₀_mem, mul_comm d₀ c, hd2_sq_eq, hd0_d2, hd₀_sq,
          mul_comm d₂ d₀, smul_add, smul_smul]
        have hinv : α * (1 - α)⁻¹ * ((1 - α) / 2) = α / 2 := by field_simp
        have hinv2 : α * (1 - α)⁻¹ * (1 - α) = α := by field_simp
        rw [hinv, hinv2]
        module
      have hUc_prim : IsPrimitiveIdempotent (quadOp ℝ u c) :=
        isPrimitiveIdempotent_quadOp_of_mul_self_eq_one hu_sq hc
      rw [← trace_mulLeft_quadOp_of_mul_self_eq_one hu_sq c]
      exact trace_mulLeft_eq_of_orthogonal_primitive_simple hS hUc_prim hd hUc_orth_d

end SimpleTraceConstancy

end CommJordan
