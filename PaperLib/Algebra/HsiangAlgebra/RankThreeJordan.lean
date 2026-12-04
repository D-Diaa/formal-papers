module

public import PaperLib.Algebra.HsiangAlgebra.CliffordSystem
public import PaperLib.Algebra.HsiangAlgebra.HiddenJordan
public import PaperLib.Algebra.Jordan.EuclideanSpectral.RankTrace
public import PaperLib.Algebra.Jordan.EuclideanSpectral.SimpleFactor
public import PaperLib.Algebra.NonAssociative.Jordan.Peirce

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Rank-Three Simple Euclidean Jordan Dimension Classification and Hidden Jordan Rank

Complete algebraic proof of the Jordan--von Neumann--Wigner dimension theorem for rank-three simple
Euclidean Jordan algebras via Peirce decomposition and symmetric Clifford systems, together with its
specialization to the hidden Euclidean Jordan algebra of a normalized radial Hsiang algebra
(`HsiangAlgebra` namespace):

1. **Rank-three simple Euclidean Jordan dimension theorem**:
   - `HsiangAlgebra.exists_hurwitzDim_of_simple_rankThree`: every finite-dimensional simple
     Euclidean Jordan algebra `J` of Jordan rank `3` has dimension `3 * d + 3` for some Hurwitz
     dimension `d ∈ {1, 2, 4, 8}`.
2. **Hidden Euclidean Jordan algebra rank-three rigidity**:
   - `HsiangAlgebra.HiddenJordanAlg.inner_self_eq_one_or_two_of_isIdempotentElem`: every nontrivial
     idempotent `p` (`p ≠ 0`, `p ≠ 1`) in `HiddenJordanAlg h hc hcc` satisfies `B p.val p.val = 1`
     or `B p.val p.val = 2`.
   - `HsiangAlgebra.HiddenJordanAlg.jordanRank_eq_three_of_simple`: when `peirceDimNegHalf c > 0`
     and `HiddenJordanAlg h hc hcc` is simple, its Jordan rank is exactly `3`.
   - `HsiangAlgebra.HiddenJordanAlg.inner_self_eq_one_of_isPrimitive_simple`: every primitive
     idempotent `p` in a simple `HiddenJordanAlg h hc hcc` with `peirceDimNegHalf c > 0` satisfies
     `B p.val p.val = 1`.
   - `HsiangAlgebra.peirceDimNegHalf_eq_of_simple_hiddenJordan`: when `peirceDimNegHalf c > 0` and
     `HiddenJordanAlg h hc hcc` is simple, `peirceDimNegHalf c = 3 * d + 2` for some
     `d ∈ {1, 2, 4, 8}`.

## Main declarations

- `HsiangAlgebra.exists_hurwitzDim_of_simple_rankThree`
- `HsiangAlgebra.HiddenJordanAlg.inner_self_eq_one_or_two_of_isIdempotentElem`
- `HsiangAlgebra.HiddenJordanAlg.jordanRank_eq_three_of_simple`
- `HsiangAlgebra.HiddenJordanAlg.inner_self_eq_one_of_isPrimitive_simple`
- `HsiangAlgebra.peirceDimNegHalf_eq_of_simple_hiddenJordan`

## Source correspondence

- Literature:
  - Jordan--von Neumann--Wigner, *On an algebraic generalization of the quantum mechanical
    formalism*, Ann. of Math. 35 (1934), 29--64.
  - Faraut--Korányi, *Analysis on Symmetric Cones* (Oxford, 1994), Ch. IV--V.
  - Nadirashvili--Tkachev--Vlăduţ, *Nonlinear Elliptic Equations and Nonassociative Algebras*
    (AMS, 2014), Ch. 6.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace HsiangAlgebra

/-! ### 1. Peirce representation and orthogonal Jordan reflections -/

section JordanPeirceHelpers

variable {J : Type*} [CommJordan.EuclideanJordanAlgebra J]

/-- Jordan representation identity on $J_{1/2}(e)$: for an idempotent `e`, elements
`x₁, x₂ ∈ J_1(e)`, and `y ∈ J_{1/2}(e)`, left multiplications satisfy
`x₁ * (x₂ * y) + x₂ * (x₁ * y) = (x₁ * x₂) * y`. -/
private lemma mul_mul_add_mul_mul_eq_mul_mul_of_mem_peirceOne_peirceHalf {e x₁ x₂ y : J}
    (he : IsIdempotentElem e)
    (hx₁ : x₁ ∈ CommJordan.peirceOne ℝ e) (hx₂ : x₂ ∈ CommJordan.peirceOne ℝ e)
    (hy : y ∈ CommJordan.peirceHalf ℝ e) :
    x₁ * (x₂ * y) + x₂ * (x₁ * y) = (x₁ * x₂) * y := by
  have hex₁ : e * x₁ = x₁ := (CommJordan.mem_peirceOne_iff ℝ).mp hx₁
  have hex₂ : e * x₂ = x₂ := (CommJordan.mem_peirceOne_iff ℝ).mp hx₂
  have hey : e * y = (1 / 2 : ℝ) • y := by
    have h := (CommJordan.mem_peirceHalf_iff ℝ).mp hy
    rwa [invOf_eq_inv, ← one_div] at h
  have hx₁y_mem : x₁ * y ∈ CommJordan.peirceHalf ℝ e :=
    mul_comm y x₁ ▸ CommJordan.mul_mem_peirceHalf_of_mem_peirceOne ℝ he hy hx₁
  have hx₂x₁y_mem : x₂ * (x₁ * y) ∈ CommJordan.peirceHalf ℝ e :=
    mul_comm (x₁ * y) x₂ ▸ CommJordan.mul_mem_peirceHalf_of_mem_peirceOne ℝ he hx₁y_mem hx₂
  have hex₂x₁y : e * (x₂ * (x₁ * y)) = (1 / 2 : ℝ) • (x₂ * (x₁ * y)) := by
    have h := (CommJordan.mem_peirceHalf_iff ℝ).mp hx₂x₁y_mem
    rwa [invOf_eq_inv, ← one_div] at h
  have h5 := CommJordan.mul_mul_mul_apply ℝ e x₁ x₂ y
  rw [hex₁, hex₂, hey, hex₂x₁y, mul_smul_comm, mul_smul_comm, mul_smul_comm] at h5
  linear_combination (norm := module) (-2 : ℝ) • h5

/-- For any `u : J` with `u * u = 1`, McCrimmon's quadratic operator `quadOp ℝ u` is an isometry
for the Euclidean Jordan inner product. -/
private lemma inner_quadOp_eq_of_mul_self_eq_one {u : J} (hu : u * u = 1) (x y : J) :
    ⟪CommJordan.quadOp ℝ u x, CommJordan.quadOp ℝ u y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [CommJordan.EuclideanJordanAlgebra.isSymmetric_quadOp u x (CommJordan.quadOp ℝ u y),
    CommJordan.quadOp_quadOp_of_mul_self_eq_one hu y]

/-- Given orthogonal primitive idempotents `c, d : J` and a nonzero element
`w ∈ J_{1/2}(c) ∩ J_{1/2}(d)`, we have `w * w = a • (c + d)` for some `a > 0`, and there exists
an involutive unit `u : J` (`u * u = 1`) whose Jordan reflection `quadOp ℝ u` swaps `c ↔ d` and
fixes every element annihilated by `c + d`. -/
private lemma exists_reflection_of_peirceHalf_inter_ne_zero [FiniteDimensional ℝ J] {c d w : J}
    (hc : CommJordan.IsPrimitiveIdempotent c) (hd : CommJordan.IsPrimitiveIdempotent d)
    (hcd : c * d = 0)
    (hwc : w ∈ CommJordan.peirceHalf ℝ c) (hwd : w ∈ CommJordan.peirceHalf ℝ d) (hw0 : w ≠ 0) :
    ∃ (a : ℝ) (u : J), 0 < a ∧ w * w = a • (c + d) ∧ u * u = 1 ∧
      CommJordan.quadOp ℝ u c = d ∧ CommJordan.quadOp ℝ u d = c ∧
      ∀ z : J, (c + d) * z = 0 → CommJordan.quadOp ℝ u z = z := by
  have hcw : c * w = (1 / 2 : ℝ) • w := by
    have h := (CommJordan.mem_peirceHalf_iff ℝ).mp hwc
    rwa [invOf_eq_inv, ← one_div] at h
  have hdw : d * w = (1 / 2 : ℝ) • w := by
    have h := (CommJordan.mem_peirceHalf_iff ℝ).mp hwd
    rwa [invOf_eq_inv, ← one_div] at h
  have hcd_idem : IsIdempotentElem (c + d) :=
    CommJordan.isIdempotentElem_add_of_mul_eq_zero hc.1 hd.1 hcd
  have hw_one : w ∈ CommJordan.peirceOne ℝ (c + d) := by
    rw [CommJordan.mem_peirceOne_iff, add_mul, hcw, hdw]; module
  have hww_one : w * w ∈ CommJordan.peirceOne ℝ (c + d) :=
    CommJordan.mul_mem_peirceOne ℝ hcd_idem hw_one hw_one
  have hww_c := CommJordan.mul_mem_peirceOne_sup_peirceZero_of_mem_peirceHalf ℝ hc.1 hwc hwc
  obtain ⟨u₁, hu₁, u₀, hu₀, hu_sum⟩ := Submodule.mem_sup.mp hww_c
  have hu_uniq := CommJordan.peirce_decomp_unique ℝ (x := w * w) hu₁
    (CommJordan.peirceHalf ℝ c).zero_mem hu₀ (by rw [add_zero]; exact hu_sum.symm)
  have hu₁_eq : u₁ = CommJordan.peirceProjOne ℝ c (w * w) := hu_uniq.1
  have hu₀_eq : u₀ = CommJordan.peirceProjZero ℝ c (w * w) := hu_uniq.2.2
  have hu₁_span : u₁ ∈ Submodule.span ℝ {c} :=
    ((CommJordan.isPrimitiveIdempotent_iff_peirceOne_eq_span hc.1 hc.2.1).mp hc) ▸ hu₁
  have hu₀_mem_d : u₀ ∈ CommJordan.peirceOne ℝ d := by
    rw [CommJordan.mem_peirceOne_iff]
    have h1 : (c + d) * (w * w) = w * w := (CommJordan.mem_peirceOne_iff ℝ).mp hww_one
    have hc_u₁ : c * u₁ = u₁ := (CommJordan.mem_peirceOne_iff ℝ).mp hu₁
    have hc_u₀ : c * u₀ = 0 := (CommJordan.mem_peirceZero_iff ℝ).mp hu₀
    have hd_u₁ : d * u₁ = 0 := by
      have hd0 : d ∈ CommJordan.peirceZero ℝ c := (CommJordan.mem_peirceZero_iff ℝ).mpr hcd
      exact mul_comm u₁ d ▸
        CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hc.1 hu₁ hd0
    rw [← hu_sum, add_mul, mul_add, mul_add, hc_u₁, hc_u₀, hd_u₁, add_zero, zero_add] at h1
    linear_combination (norm := abel) h1
  have hu₀_span : u₀ ∈ Submodule.span ℝ {d} :=
    ((CommJordan.isPrimitiveIdempotent_iff_peirceOne_eq_span hd.1 hd.2.1).mp hd) ▸ hu₀_mem_d
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu₁_span
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hu₀_span
  have heq_mul : u₁ * w = u₀ * w := by
    rw [hu₁_eq, hu₀_eq]
    exact CommJordan.peirceProjOne_mul_self_mul_eq_peirceProjZero_of_mem_peirceHalf hc.1 hwc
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
      calc ⟪w, w⟫_ℝ = CommJordan.innerTrace J (w * w) := CommJordan.inner_eq_innerTrace_mul w w
        _ = a * (CommJordan.innerTrace J c + CommJordan.innerTrace J d) := by
            rw [hww_eq, map_smul, smul_eq_mul, map_add]
        _ = a * (⟪c, c⟫_ℝ + ⟪d, d⟫_ℝ) := by
            rw [CommJordan.inner_eq_innerTrace_mul c c, CommJordan.inner_eq_innerTrace_mul d d,
              hc.1.eq, hd.1.eq]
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
  have hv_mem1 : v ∈ CommJordan.peirceOne ℝ (c + d) := by
    rw [CommJordan.mem_peirceOne_iff, add_mul, hvc, hvd]; module
  let e₀ : J := 1 - (c + d)
  have he₀_idem : IsIdempotentElem e₀ := CommJordan.isIdempotentElem_one_sub hcd_idem
  have he₀_v : e₀ * v = 0 := by
    change (1 - (c + d)) * v = 0
    rw [sub_mul, one_mul, (CommJordan.mem_peirceOne_iff ℝ).mp hv_mem1, sub_self]
  have he₀_c : e₀ * c = 0 := by
    change (1 - (c + d)) * c = 0
    rw [sub_mul, one_mul, add_mul, hc.1.eq, mul_comm d c, hcd, add_zero, sub_self]
  let u : J := e₀ + v
  have hu_sq : u * u = 1 := by
    change (e₀ + v) * (e₀ + v) = 1
    rw [add_mul, mul_add, mul_add, he₀_idem.eq, he₀_v, mul_comm v e₀, he₀_v, hv_sq]
    change (1 - (c + d)) + 0 + (0 + (c + d)) = 1
    abel
  have hUc : CommJordan.quadOp ℝ u c = d := by
    have huc : u * c = (1 / 2 : ℝ) • v := by
      change (e₀ + v) * c = (1 / 2 : ℝ) • v
      rw [add_mul, he₀_c, zero_add, mul_comm v c, hvc]
    have huv : u * v = c + d := by
      change (e₀ + v) * v = c + d
      rw [add_mul, he₀_v, zero_add, hv_sq]
    rw [CommJordan.quadOp_apply, hu_sq, one_mul, huc, mul_smul_comm, huv, smul_smul]
    norm_num
  have hUd : CommJordan.quadOp ℝ u d = c := by
    rw [← hUc, CommJordan.quadOp_quadOp_of_mul_self_eq_one hu_sq]
  refine ⟨a, u, ha_pos, hww_eq, hu_sq, hUc, hUd, fun z hz ↦ ?_⟩
  have hz0 : z ∈ CommJordan.peirceZero ℝ (c + d) := (CommJordan.mem_peirceZero_iff ℝ).mpr hz
  have hvz : v * z = 0 :=
    CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hcd_idem hv_mem1 hz0
  have huz : u * z = z := by
    change (1 - (c + d) + v) * z = z
    rw [add_mul, sub_mul, one_mul, hz, hvz, sub_zero, add_zero]
  rw [CommJordan.quadOp_apply, hu_sq, one_mul, huz, huz]
  module

/-- If orthogonal primitive idempotents `c, d` in a finite-dimensional Euclidean Jordan algebra have
nonzero intersection `J_{1/2}(c) ∩ J_{1/2}(d)`, then `⟪c, c⟫_ℝ = ⟪d, d⟫_ℝ`; moreover, for any
third element `f` with `(c + d) * f = 0`, `finrank (J_{1/2}(c) ∩ J_{1/2}(f)) =
finrank (J_{1/2}(d) ∩ J_{1/2}(f))`. -/
private lemma inner_and_peirceInter_finrank_eq_of_inter_ne_bot [FiniteDimensional ℝ J] {c d : J}
    (hc : CommJordan.IsPrimitiveIdempotent c) (hd : CommJordan.IsPrimitiveIdempotent d)
    (hcd : c * d = 0)
    (hne : CommJordan.peirceHalf ℝ c ⊓ CommJordan.peirceHalf ℝ d ≠ ⊥) :
    ⟪c, c⟫_ℝ = ⟪d, d⟫_ℝ ∧
      ∀ f : J, (c + d) * f = 0 →
        Module.finrank ℝ (CommJordan.peirceHalf ℝ c ⊓ CommJordan.peirceHalf ℝ f : Submodule ℝ J) =
          Module.finrank ℝ
            (CommJordan.peirceHalf ℝ d ⊓ CommJordan.peirceHalf ℝ f : Submodule ℝ J) := by
  obtain ⟨w, ⟨hwc, hwd⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨_, u, _, _, hu_sq, hUc, hUd, hUfix⟩ :=
    exists_reflection_of_peirceHalf_inter_ne_zero hc hd hcd hwc hwd hw0
  have hnorm : ⟪c, c⟫_ℝ = ⟪d, d⟫_ℝ := by
    rw [← hUc, inner_quadOp_eq_of_mul_self_eq_one hu_sq]
  refine ⟨hnorm, fun f hf ↦ ?_⟩
  have hUf : CommJordan.quadOp ℝ u f = f := hUfix f hf
  have hmap_cd : ∀ x ∈ CommJordan.peirceHalf ℝ c ⊓ CommJordan.peirceHalf ℝ f,
      CommJordan.quadOp ℝ u x ∈ CommJordan.peirceHalf ℝ d ⊓ CommJordan.peirceHalf ℝ f := by
    intro x ⟨hxc, hxf⟩
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, CommJordan.mem_peirceHalf_iff, ← hUc,
        ← CommJordan.quadOp_mul_of_mul_self_eq_one hu_sq,
        (CommJordan.mem_peirceHalf_iff ℝ).mp hxc, map_smul]
    · rw [SetLike.mem_coe, CommJordan.mem_peirceHalf_iff, ← hUf,
        ← CommJordan.quadOp_mul_of_mul_self_eq_one hu_sq,
        (CommJordan.mem_peirceHalf_iff ℝ).mp hxf, map_smul]
  have hmap_dc : ∀ x ∈ CommJordan.peirceHalf ℝ d ⊓ CommJordan.peirceHalf ℝ f,
      CommJordan.quadOp ℝ u x ∈ CommJordan.peirceHalf ℝ c ⊓ CommJordan.peirceHalf ℝ f := by
    intro x ⟨hxd, hxf⟩
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, CommJordan.mem_peirceHalf_iff, ← hUd,
        ← CommJordan.quadOp_mul_of_mul_self_eq_one hu_sq,
        (CommJordan.mem_peirceHalf_iff ℝ).mp hxd, map_smul]
    · rw [SetLike.mem_coe, CommJordan.mem_peirceHalf_iff, ← hUf,
        ← CommJordan.quadOp_mul_of_mul_self_eq_one hu_sq,
        (CommJordan.mem_peirceHalf_iff ℝ).mp hxf, map_smul]
  let eqv : (CommJordan.peirceHalf ℝ c ⊓ CommJordan.peirceHalf ℝ f : Submodule ℝ J) ≃ₗ[ℝ]
      (CommJordan.peirceHalf ℝ d ⊓ CommJordan.peirceHalf ℝ f : Submodule ℝ J) :=
    { toFun := fun x ↦ ⟨CommJordan.quadOp ℝ u x.1, hmap_cd x.1 x.2⟩
      invFun := fun y ↦ ⟨CommJordan.quadOp ℝ u y.1, hmap_dc y.1 y.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (CommJordan.quadOp ℝ u) x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul (CommJordan.quadOp ℝ u) r x.1)
      left_inv := fun x ↦ Subtype.ext (CommJordan.quadOp_quadOp_of_mul_self_eq_one hu_sq x.1)
      right_inv := fun y ↦ Subtype.ext (CommJordan.quadOp_quadOp_of_mul_self_eq_one hu_sq y.1) }
  exact eqv.finrank_eq

/-- For orthogonal idempotents `a, b`, the three Peirce projections of `a` commute with `L_b`. -/
private lemma mul_peirceProj_of_mul_eq_zero {a b : J} (ha : IsIdempotentElem a) (hab : a * b = 0)
    (x : J) :
    b * CommJordan.peirceProjOne ℝ a x = CommJordan.peirceProjOne ℝ a (b * x) ∧
    b * CommJordan.peirceProjHalf ℝ a x = CommJordan.peirceProjHalf ℝ a (b * x) ∧
    b * CommJordan.peirceProjZero ℝ a x = CommJordan.peirceProjZero ℝ a (b * x) := by
  have hcomm := CommJordan.commute_mulLeft_of_isIdempotentElem_mul_eq_zero ha hab
  have h1 : Commute (CommJordan.peirceProjOne ℝ a) (LinearMap.mulLeft ℝ b) := by
    rw [CommJordan.peirceProjOne_def]
    exact (((hcomm.mul_left hcomm).smul_left 2).sub_left hcomm)
  have h2 : Commute (CommJordan.peirceProjHalf ℝ a) (LinearMap.mulLeft ℝ b) := by
    rw [CommJordan.peirceProjHalf_def]
    exact ((hcomm.sub_left (hcomm.mul_left hcomm)).smul_left 4)
  have h0 : Commute (CommJordan.peirceProjZero ℝ a) (LinearMap.mulLeft ℝ b) := by
    rw [CommJordan.peirceProjZero_def]
    exact (((Commute.one_left _).sub_left (hcomm.smul_left 3)).add_left
      ((hcomm.mul_left hcomm).smul_left 2))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] using
      (DFunLike.congr_fun h1.eq x).symm
  · simpa only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] using
      (DFunLike.congr_fun h2.eq x).symm
  · simpa only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] using
      (DFunLike.congr_fun h0.eq x).symm

/-- Decomposition of `peirceHalf ℝ e₂` for three pairwise orthogonal idempotents summing to `1`:
`peirceHalf ℝ e₂ = (peirceHalf ℝ e₀ ⊓ peirceHalf ℝ e₂) ⊔ (peirceHalf ℝ e₁ ⊓ peirceHalf ℝ e₂)`,
and the two summands are disjoint. -/
private lemma peirceHalf_eq_sup_inter_of_three_idems {e₀ e₁ e₂ : J}
    (he₀ : IsIdempotentElem e₀)
    (h02 : e₀ * e₂ = 0) (hsum : e₀ + e₁ + e₂ = 1) :
    CommJordan.peirceHalf ℝ e₂ =
      (CommJordan.peirceHalf ℝ e₀ ⊓ CommJordan.peirceHalf ℝ e₂) ⊔
        (CommJordan.peirceHalf ℝ e₁ ⊓ CommJordan.peirceHalf ℝ e₂) ∧
    Disjoint (CommJordan.peirceHalf ℝ e₀ ⊓ CommJordan.peirceHalf ℝ e₂)
      (CommJordan.peirceHalf ℝ e₁ ⊓ CommJordan.peirceHalf ℝ e₂) := by
  have hcomm := mul_peirceProj_of_mul_eq_zero he₀ h02
  constructor
  · refine le_antisymm (fun y hy ↦ ?_) (sup_le inf_le_right inf_le_right)
    have he₂y : e₂ * y = (1 / 2 : ℝ) • y := by
      have h := (CommJordan.mem_peirceHalf_iff ℝ).mp hy
      rwa [invOf_eq_inv, ← one_div] at h
    set y₁ := CommJordan.peirceProjOne ℝ e₀ y
    set y₂ := CommJordan.peirceProjHalf ℝ e₀ y
    set y₀ := CommJordan.peirceProjZero ℝ e₀ y
    have hy_eq : y = y₁ + y₂ + y₀ :=
      CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ e₀ y
    have hy₁_mem1 : y₁ ∈ CommJordan.peirceOne ℝ e₀ :=
      CommJordan.peirceProjOne_mem_peirceOne ℝ he₀ y
    have hy₂_memh : y₂ ∈ CommJordan.peirceHalf ℝ e₀ :=
      CommJordan.peirceProjHalf_mem_peirceHalf ℝ he₀ y
    have hy₀_mem0 : y₀ ∈ CommJordan.peirceZero ℝ e₀ :=
      CommJordan.peirceProjZero_mem_peirceZero ℝ he₀ y
    have hy₁_e₂ : y₁ ∈ CommJordan.peirceHalf ℝ e₂ := by
      rw [CommJordan.mem_peirceHalf_iff]
      have h := (hcomm y).1
      rw [he₂y, map_smul] at h
      simpa only [invOf_eq_inv, ← one_div] using h
    have hy₁_zero_e₂ : y₁ ∈ CommJordan.peirceZero ℝ e₂ := by
      rw [CommJordan.mem_peirceZero_iff, mul_comm]
      exact CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ he₀ hy₁_mem1
        ((CommJordan.mem_peirceZero_iff ℝ).mpr h02)
    have hy₁_eq0 : y₁ = 0 :=
      (Submodule.disjoint_def.mp (CommJordan.disjoint_peirceHalf_peirceZero ℝ e₂)) y₁
        hy₁_e₂ hy₁_zero_e₂
    have hy₂_e₂ : y₂ ∈ CommJordan.peirceHalf ℝ e₂ := by
      rw [CommJordan.mem_peirceHalf_iff]
      have h := (hcomm y).2.1
      rw [he₂y, map_smul] at h
      simpa only [invOf_eq_inv, ← one_div] using h
    have hy₀_e₂ : y₀ ∈ CommJordan.peirceHalf ℝ e₂ := by
      rw [CommJordan.mem_peirceHalf_iff]
      have h := (hcomm y).2.2
      rw [he₂y, map_smul] at h
      simpa only [invOf_eq_inv, ← one_div] using h
    have hy₀_e₁ : y₀ ∈ CommJordan.peirceHalf ℝ e₁ := by
      rw [CommJordan.mem_peirceHalf_iff, invOf_eq_inv, ← one_div]
      have h1 : (e₀ + e₁ + e₂) * y₀ = y₀ := by rw [hsum, one_mul]
      have he₀y₀ : e₀ * y₀ = 0 := (CommJordan.mem_peirceZero_iff ℝ).mp hy₀_mem0
      have he₂y₀ : e₂ * y₀ = (1 / 2 : ℝ) • y₀ := by
        have h := (CommJordan.mem_peirceHalf_iff ℝ).mp hy₀_e₂
        rwa [invOf_eq_inv, ← one_div] at h
      rw [add_mul, add_mul, he₀y₀, he₂y₀, zero_add] at h1
      linear_combination (norm := module) h1
    rw [hy_eq, hy₁_eq0, zero_add]
    exact Submodule.add_mem_sup ⟨hy₂_memh, hy₂_e₂⟩ ⟨hy₀_e₁, hy₀_e₂⟩
  · rw [Submodule.disjoint_def]
    intro z ⟨hz0, hz2⟩ ⟨hz1, _⟩
    have h0 : e₀ * z = (1 / 2 : ℝ) • z := by
      have h := (CommJordan.mem_peirceHalf_iff ℝ).mp hz0; rwa [invOf_eq_inv, ← one_div] at h
    have h1 : e₁ * z = (1 / 2 : ℝ) • z := by
      have h := (CommJordan.mem_peirceHalf_iff ℝ).mp hz1; rwa [invOf_eq_inv, ← one_div] at h
    have h2 : e₂ * z = (1 / 2 : ℝ) • z := by
      have h := (CommJordan.mem_peirceHalf_iff ℝ).mp hz2; rwa [invOf_eq_inv, ← one_div] at h
    have htot : (e₀ + e₁ + e₂) * z = z := by rw [hsum, one_mul]
    rw [add_mul, add_mul, h0, h1, h2] at htot
    have hhalf : (1 / 2 : ℝ) • z = 0 := by linear_combination (norm := module) htot
    exact (smul_eq_zero.mp hhalf).resolve_left (by norm_num)

/-- Decomposition of `peirceOne ℝ (e₀ + e₁)` for three pairwise orthogonal idempotents summing to
`1`: `peirceOne ℝ (e₀ + e₁) = peirceOne ℝ e₀ ⊔ peirceOne ℝ e₁ ⊔ (peirceHalf ℝ e₀ ⊓ peirceHalf ℝ e₁)`
as a pairwise disjoint sum. -/
private lemma peirceOne_add_eq_sup_of_three_idems {e₀ e₁ e₂ : J}
    (he₀ : IsIdempotentElem e₀) (he₁ : IsIdempotentElem e₁)
    (h01 : e₀ * e₁ = 0) (h02 : e₀ * e₂ = 0) (hsum : e₀ + e₁ + e₂ = 1) :
    CommJordan.peirceOne ℝ (e₀ + e₁) =
      CommJordan.peirceOne ℝ e₀ ⊔ CommJordan.peirceOne ℝ e₁ ⊔
        (CommJordan.peirceHalf ℝ e₀ ⊓ CommJordan.peirceHalf ℝ e₁) ∧
    Disjoint (CommJordan.peirceOne ℝ e₀) (CommJordan.peirceOne ℝ e₁) ∧
    Disjoint (CommJordan.peirceOne ℝ e₀ ⊔ CommJordan.peirceOne ℝ e₁)
      (CommJordan.peirceHalf ℝ e₀ ⊓ CommJordan.peirceHalf ℝ e₁) := by
  have hcomm := mul_peirceProj_of_mul_eq_zero he₀ h02
  have h10 : e₁ * e₀ = 0 := by rw [mul_comm, h01]
  have he₁_le_zero : CommJordan.peirceOne ℝ e₁ ≤ CommJordan.peirceZero ℝ e₀ := by
    intro x hx
    rw [CommJordan.mem_peirceZero_iff, mul_comm]
    exact CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ he₁ hx
      ((CommJordan.mem_peirceZero_iff ℝ).mpr h10)
  have he₀_le_zero : CommJordan.peirceOne ℝ e₀ ≤ CommJordan.peirceZero ℝ e₁ := by
    intro x hx
    rw [CommJordan.mem_peirceZero_iff, mul_comm]
    exact CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ he₀ hx
      ((CommJordan.mem_peirceZero_iff ℝ).mpr h01)
  refine ⟨le_antisymm (fun x hx ↦ ?_) (sup_le (sup_le ?_ ?_) ?_), ?_, ?_⟩
  · have he₂x : e₂ * x = 0 := by
      have h1 : (e₀ + e₁ + e₂) * x = x := by rw [hsum, one_mul]
      rw [add_mul, (CommJordan.mem_peirceOne_iff ℝ).mp hx] at h1
      linear_combination (norm := abel) h1
    set x₁ := CommJordan.peirceProjOne ℝ e₀ x
    set x₂ := CommJordan.peirceProjHalf ℝ e₀ x
    set x₀ := CommJordan.peirceProjZero ℝ e₀ x
    have hx_eq : x = x₁ + x₂ + x₀ :=
      CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ e₀ x
    have hx₁_mem : x₁ ∈ CommJordan.peirceOne ℝ e₀ :=
      CommJordan.peirceProjOne_mem_peirceOne ℝ he₀ x
    have hx₂_mem : x₂ ∈ CommJordan.peirceHalf ℝ e₀ :=
      CommJordan.peirceProjHalf_mem_peirceHalf ℝ he₀ x
    have hx₀_mem : x₀ ∈ CommJordan.peirceZero ℝ e₀ :=
      CommJordan.peirceProjZero_mem_peirceZero ℝ he₀ x
    have he₂x₂ : e₂ * x₂ = 0 := by
      have h := (hcomm x).2.1; rw [he₂x, map_zero] at h; exact h
    have he₂x₀ : e₂ * x₀ = 0 := by
      have h := (hcomm x).2.2; rw [he₂x, map_zero] at h; exact h
    have hx₂_e₁ : x₂ ∈ CommJordan.peirceHalf ℝ e₁ := by
      rw [CommJordan.mem_peirceHalf_iff, invOf_eq_inv, ← one_div]
      have h1 : (e₀ + e₁ + e₂) * x₂ = x₂ := by rw [hsum, one_mul]
      have he₀x₂ : e₀ * x₂ = (1 / 2 : ℝ) • x₂ := by
        have h := (CommJordan.mem_peirceHalf_iff ℝ).mp hx₂_mem; rwa [invOf_eq_inv, ← one_div] at h
      rw [add_mul, add_mul, he₀x₂, he₂x₂, add_zero] at h1
      linear_combination (norm := module) h1
    have hx₀_e₁ : x₀ ∈ CommJordan.peirceOne ℝ e₁ := by
      rw [CommJordan.mem_peirceOne_iff]
      have h1 : (e₀ + e₁ + e₂) * x₀ = x₀ := by rw [hsum, one_mul]
      have he₀x₀ : e₀ * x₀ = 0 := (CommJordan.mem_peirceZero_iff ℝ).mp hx₀_mem
      rw [add_mul, add_mul, he₀x₀, he₂x₀, zero_add, add_zero] at h1
      exact h1
    have hrearr : x = (x₁ + x₀) + x₂ := by rw [hx_eq]; abel
    rw [hrearr]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup hx₁_mem hx₀_e₁) ⟨hx₂_mem, hx₂_e₁⟩
  · intro x hx
    rw [CommJordan.mem_peirceOne_iff, add_mul, (CommJordan.mem_peirceOne_iff ℝ).mp hx,
      (CommJordan.mem_peirceZero_iff ℝ).mp (he₀_le_zero hx), add_zero]
  · intro x hx
    rw [CommJordan.mem_peirceOne_iff, add_mul,
      (CommJordan.mem_peirceZero_iff ℝ).mp (he₁_le_zero hx),
      (CommJordan.mem_peirceOne_iff ℝ).mp hx, zero_add]
  · intro x ⟨hx0, hx1⟩
    have h0 : e₀ * x = (1 / 2 : ℝ) • x := by
      have h := (CommJordan.mem_peirceHalf_iff ℝ).mp hx0; rwa [invOf_eq_inv, ← one_div] at h
    have h1 : e₁ * x = (1 / 2 : ℝ) • x := by
      have h := (CommJordan.mem_peirceHalf_iff ℝ).mp hx1; rwa [invOf_eq_inv, ← one_div] at h
    rw [CommJordan.mem_peirceOne_iff, add_mul, h0, h1]
    module
  · exact (CommJordan.disjoint_peirceOne_peirceZero ℝ e₀).mono_right he₁_le_zero
  · rw [Submodule.disjoint_def]
    intro x hx₁₂ ⟨hx0, _⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx₁₂
    have hb0 : b ∈ CommJordan.peirceZero ℝ e₀ := he₁_le_zero hb
    have h1 : CommJordan.peirceProjHalf ℝ e₀ (a + b) = 0 := by
      rw [map_add, CommJordan.peirceProjHalf_eq_zero_of_mem_peirceOne ℝ ha,
        CommJordan.peirceProjHalf_eq_zero_of_mem_peirceZero ℝ hb0, add_zero]
    rw [CommJordan.peirceProjHalf_eq_self_of_mem_peirceHalf ℝ hx0] at h1
    exact h1

/-- Equal norm and equal off-diagonal Peirce dimension in any rank-3 simple Euclidean Jordan
algebra: for any Jordan frame `F : JordanFrame J 3`, the three off-diagonal Peirce subspaces have
the same strictly positive dimension `d > 0`, `finrank ℝ J = 3 * d + 3`, and all three frame
idempotents have equal squared norm `⟪F.idem i, F.idem i⟫_ℝ`. -/
private lemma simple_rankThree_frame_structure [FiniteDimensional ℝ J]
    (hS : CommJordan.IsSimpleEuclideanJordan J) (F : CommJordan.JordanFrame J 3) :
    let e₀ := F.idem 0
    let e₁ := F.idem 1
    let e₂ := F.idem 2
    let J₀₁ := CommJordan.peirceHalf ℝ e₀ ⊓ CommJordan.peirceHalf ℝ e₁
    let J₀₂ := CommJordan.peirceHalf ℝ e₀ ⊓ CommJordan.peirceHalf ℝ e₂
    let J₁₂ := CommJordan.peirceHalf ℝ e₁ ⊓ CommJordan.peirceHalf ℝ e₂
    (0 < Module.finrank ℝ J₀₁) ∧
    (Module.finrank ℝ J₀₂ = Module.finrank ℝ J₀₁) ∧
    (Module.finrank ℝ J₁₂ = Module.finrank ℝ J₀₁) ∧
    (Module.finrank ℝ J = 3 * Module.finrank ℝ J₀₁ + 3) ∧
    (⟪e₀, e₀⟫_ℝ = ⟪e₁, e₁⟫_ℝ) ∧
    (⟪e₁, e₁⟫_ℝ = ⟪e₂, e₂⟫_ℝ) := by
  intro e₀ e₁ e₂ J₀₁ J₀₂ J₁₂
  have hsum : e₀ + e₁ + e₂ = 1 := by
    have hs := F.sum_eq_one
    rw [Fin.sum_univ_three] at hs
    exact hs
  have h01 : e₀ * e₁ = 0 := F.orthogonal (by decide)
  have h02 : e₀ * e₂ = 0 := F.orthogonal (by decide)
  have h12 : e₁ * e₂ = 0 := F.orthogonal (by decide)
  have h10 : e₁ * e₀ = 0 := by rw [mul_comm, h01]
  have h20 : e₂ * e₀ = 0 := by rw [mul_comm, h02]
  have h21 : e₂ * e₁ = 0 := by rw [mul_comm, h12]
  have he₀ : IsIdempotentElem e₀ := F.idem_isIdempotent 0
  have he₁ : IsIdempotentElem e₁ := F.idem_isIdempotent 1
  have he₂ : IsIdempotentElem e₂ := F.idem_isIdempotent 2
  have hnot_cent : ∀ i : Fin 3, CommJordan.peirceHalf ℝ (F.idem i) ≠ ⊥ := by
    intro i hbot
    have hcent : CommJordan.IsCentralIdempotent (F.idem i) := ⟨F.idem_isIdempotent i, hbot⟩
    rcases hS.2 (F.idem i) hcent with h0 | h1
    · exact F.idem_ne_zero i h0
    · obtain ⟨j, hij⟩ : ∃ j : Fin 3, j ≠ i := by
        fin_cases i
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      have hmul : F.idem i * F.idem j = 0 := F.orthogonal hij.symm
      rw [h1, one_mul] at hmul
      exact F.idem_ne_zero j hmul
  have hdeg0 : J₀₁ ≠ ⊥ ∨ J₀₂ ≠ ⊥ := by
    by_contra h
    push Not at h
    have hdecomp := (peirceHalf_eq_sup_inter_of_three_idems (e₁ := e₂) he₁ h10
      (by linear_combination (norm := abel) hsum)).1
    have h10_eq : CommJordan.peirceHalf ℝ e₁ ⊓ CommJordan.peirceHalf ℝ e₀ = J₀₁ := inf_comm _ _
    have h20_eq : CommJordan.peirceHalf ℝ e₂ ⊓ CommJordan.peirceHalf ℝ e₀ = J₀₂ := inf_comm _ _
    rw [h10_eq, h20_eq, h.1, h.2, bot_sup_eq] at hdecomp
    exact hnot_cent 0 hdecomp
  have hdeg1 : J₀₁ ≠ ⊥ ∨ J₁₂ ≠ ⊥ := by
    by_contra h
    push Not at h
    have hdecomp := (peirceHalf_eq_sup_inter_of_three_idems (e₁ := e₂) he₀ h01
      (by linear_combination (norm := abel) hsum)).1
    have h21_eq : CommJordan.peirceHalf ℝ e₂ ⊓ CommJordan.peirceHalf ℝ e₁ = J₁₂ := inf_comm _ _
    change CommJordan.peirceHalf ℝ e₁ =
      J₀₁ ⊔ (CommJordan.peirceHalf ℝ e₂ ⊓ CommJordan.peirceHalf ℝ e₁) at hdecomp
    rw [h21_eq, h.1, h.2, bot_sup_eq] at hdecomp
    exact hnot_cent 1 hdecomp
  have hdeg2 : J₀₂ ≠ ⊥ ∨ J₁₂ ≠ ⊥ := by
    by_contra h
    push Not at h
    have hdecomp := (peirceHalf_eq_sup_inter_of_three_idems he₀ h02 hsum).1
    change CommJordan.peirceHalf ℝ e₂ = J₀₂ ⊔ J₁₂ at hdecomp
    rw [h.1, h.2, bot_sup_eq] at hdecomp
    exact hnot_cent 2 hdecomp
  have h01_imp : J₀₁ ≠ ⊥ → ⟪e₀, e₀⟫_ℝ = ⟪e₁, e₁⟫_ℝ ∧
      Module.finrank ℝ J₀₂ = Module.finrank ℝ J₁₂ := fun hne ↦ by
    have h := inner_and_peirceInter_finrank_eq_of_inter_ne_bot
      (F.isPrimitive 0) (F.isPrimitive 1) h01 hne
    exact ⟨h.1, h.2 e₂ (by rw [add_mul, h02, h12, add_zero])⟩
  have h02_imp : J₀₂ ≠ ⊥ → ⟪e₀, e₀⟫_ℝ = ⟪e₂, e₂⟫_ℝ ∧
      Module.finrank ℝ J₀₁ = Module.finrank ℝ J₁₂ := fun hne ↦ by
    have h := inner_and_peirceInter_finrank_eq_of_inter_ne_bot
      (F.isPrimitive 0) (F.isPrimitive 2) h02 hne
    have hf := h.2 e₁ (by rw [add_mul, h01, h21, add_zero])
    have hswap : CommJordan.peirceHalf ℝ e₂ ⊓ CommJordan.peirceHalf ℝ e₁ = J₁₂ := inf_comm _ _
    rw [hswap] at hf
    exact ⟨h.1, hf⟩
  have h12_imp : J₁₂ ≠ ⊥ → ⟪e₁, e₁⟫_ℝ = ⟪e₂, e₂⟫_ℝ ∧
      Module.finrank ℝ J₀₁ = Module.finrank ℝ J₀₂ := fun hne ↦ by
    have h := inner_and_peirceInter_finrank_eq_of_inter_ne_bot
      (F.isPrimitive 1) (F.isPrimitive 2) h12 hne
    have hf := h.2 e₀ (by rw [add_mul, h10, h20, add_zero])
    have hswap1 : CommJordan.peirceHalf ℝ e₁ ⊓ CommJordan.peirceHalf ℝ e₀ = J₀₁ := inf_comm _ _
    have hswap2 : CommJordan.peirceHalf ℝ e₂ ⊓ CommJordan.peirceHalf ℝ e₀ = J₀₂ := inf_comm _ _
    rw [hswap1, hswap2] at hf
    exact ⟨h.1, hf⟩
  have hpos_iff : ∀ S : Submodule ℝ J, S ≠ ⊥ → 0 < Module.finrank ℝ S := fun S hne ↦
    Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hne)
  have hne_of_pos : ∀ S : Submodule ℝ J, 0 < Module.finrank ℝ S → S ≠ ⊥ := fun S hpos hbot ↦ by
    rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos
  have hall : 0 < Module.finrank ℝ J₀₁ ∧
      Module.finrank ℝ J₀₂ = Module.finrank ℝ J₀₁ ∧
      Module.finrank ℝ J₁₂ = Module.finrank ℝ J₀₁ ∧
      ⟪e₀, e₀⟫_ℝ = ⟪e₁, e₁⟫_ℝ ∧ ⟪e₁, e₁⟫_ℝ = ⟪e₂, e₂⟫_ℝ := by
    by_cases h01_ne : J₀₁ ≠ ⊥
    · obtain ⟨hn01, hd01⟩ := h01_imp h01_ne
      rcases hdeg2 with h02_ne | h12_ne
      · obtain ⟨hn02, hd02⟩ := h02_imp h02_ne
        exact ⟨hpos_iff _ h01_ne, by omega, by omega, hn01, by linarith⟩
      · obtain ⟨hn12, hd12⟩ := h12_imp h12_ne
        exact ⟨hpos_iff _ h01_ne, by omega, by omega, hn01, hn12⟩
    · have h02_ne : J₀₂ ≠ ⊥ := hdeg0.resolve_left h01_ne
      have h12_ne : J₁₂ ≠ ⊥ := hdeg1.resolve_left h01_ne
      obtain ⟨_, hd12⟩ := h12_imp h12_ne
      have h01_pos : 0 < Module.finrank ℝ J₀₁ := hd12.symm ▸ hpos_iff _ h02_ne
      exact absurd (hne_of_pos _ h01_pos) h01_ne
  obtain ⟨hd_pos, hd02, hd12, hn01, hn12⟩ := hall
  -- Total dimension formula `finrank ℝ J = 3 * d + 3`.
  let e : J := e₀ + e₁
  have he_idem : IsIdempotentElem e := CommJordan.isIdempotentElem_add_of_mul_eq_zero he₀ he₁ h01
  have h1e : 1 - e = e₂ := by dsimp only [e]; linear_combination (norm := abel) -hsum
  have hP0_eq : CommJordan.peirceZero ℝ e = CommJordan.peirceOne ℝ e₂ := by
    rw [CommJordan.peirceZero_eq_peirceOne_one_sub, h1e]
  have hPh_eq : CommJordan.peirceHalf ℝ e = CommJordan.peirceHalf ℝ e₂ := by
    ext x
    simp only [CommJordan.mem_peirceHalf_iff, invOf_eq_inv, ← one_div]
    constructor <;> intro hx
    · have h1 : (e + e₂) * x = x := by dsimp only [e]; rw [hsum, one_mul]
      rw [add_mul, hx] at h1
      linear_combination (norm := module) h1
    · have h1 : (e + e₂) * x = x := by dsimp only [e]; rw [hsum, one_mul]
      rw [add_mul, hx] at h1
      linear_combination (norm := module) h1
  have hdim_P0 : Module.finrank ℝ (CommJordan.peirceZero ℝ e) = 1 := by
    rw [hP0_eq, (CommJordan.isPrimitiveIdempotent_iff_peirceOne_eq_span he₂ (F.idem_ne_zero 2)).mp
      (F.isPrimitive 2), finrank_span_singleton (F.idem_ne_zero 2)]
  have hdim_Ph : Module.finrank ℝ (CommJordan.peirceHalf ℝ e) = 2 * Module.finrank ℝ J₀₁ := by
    obtain ⟨hsup, hdisj⟩ := peirceHalf_eq_sup_inter_of_three_idems he₀ h02 hsum
    have hfr := Submodule.finrank_sup_add_finrank_inf_eq J₀₂ J₁₂
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hfr
    rw [hPh_eq, hsup, hfr, hd02, hd12]
    omega
  have hdim_P1 : Module.finrank ℝ (CommJordan.peirceOne ℝ e) = Module.finrank ℝ J₀₁ + 2 := by
    obtain ⟨hsup, hdisj01, hdisj12⟩ := peirceOne_add_eq_sup_of_three_idems he₀ he₁ h01 h02 hsum
    have hfr1 := Submodule.finrank_sup_add_finrank_inf_eq
      (CommJordan.peirceOne ℝ e₀ ⊔ CommJordan.peirceOne ℝ e₁) J₀₁
    rw [hdisj12.eq_bot, finrank_bot, add_zero] at hfr1
    have hfr0 := Submodule.finrank_sup_add_finrank_inf_eq
      (CommJordan.peirceOne ℝ e₀) (CommJordan.peirceOne ℝ e₁)
    rw [hdisj01.eq_bot, finrank_bot, add_zero] at hfr0
    have hfr_e₀ : Module.finrank ℝ (CommJordan.peirceOne ℝ e₀) = 1 := by
      rw [(CommJordan.isPrimitiveIdempotent_iff_peirceOne_eq_span he₀ (F.idem_ne_zero 0)).mp
        (F.isPrimitive 0), finrank_span_singleton (F.idem_ne_zero 0)]
    have hfr_e₁ : Module.finrank ℝ (CommJordan.peirceOne ℝ e₁) = 1 := by
      rw [(CommJordan.isPrimitiveIdempotent_iff_peirceOne_eq_span he₁ (F.idem_ne_zero 1)).mp
        (F.isPrimitive 1), finrank_span_singleton (F.idem_ne_zero 1)]
    change Module.finrank ℝ (CommJordan.peirceOne ℝ (e₀ + e₁)) = _
    rw [hsup, hfr1, hfr0, hfr_e₀, hfr_e₁]
    omega
  have hdim_tot : Module.finrank ℝ J = 3 * Module.finrank ℝ J₀₁ + 3 := by
    have hfr_top := Submodule.finrank_sup_add_finrank_inf_eq
      (CommJordan.peirceOne ℝ e ⊔ CommJordan.peirceHalf ℝ e) (CommJordan.peirceZero ℝ e)
    rw [CommJordan.peirceOne_sup_peirceHalf_sup_peirceZero ℝ he_idem,
      (CommJordan.disjoint_peirceOne_sup_peirceHalf_peirceZero ℝ e).eq_bot,
      finrank_top, finrank_bot, add_zero] at hfr_top
    have hfr_12 := Submodule.finrank_sup_add_finrank_inf_eq
      (CommJordan.peirceOne ℝ e) (CommJordan.peirceHalf ℝ e)
    rw [(CommJordan.disjoint_peirceOne_peirceHalf ℝ e).eq_bot, finrank_bot, add_zero] at hfr_12
    rw [hfr_top, hfr_12, hdim_P1, hdim_Ph, hdim_P0]
    omega
  exact ⟨hd_pos, hd02, hd12, hdim_tot, hn01, hn12⟩

end JordanPeirceHelpers

/-! ### 2. Rank-three simple Euclidean Jordan dimension theorem -/

section RankThreeClassification

/-- **Jordan--von Neumann--Wigner rank-three dimension theorem**: every finite-dimensional simple
Euclidean Jordan algebra `J` of Jordan rank `3` satisfies `finrank ℝ J = 3 * d + 3` for some
Hurwitz dimension `d ∈ {1, 2, 4, 8}`. -/
theorem exists_hurwitzDim_of_simple_rankThree {J : Type*}
    [CommJordan.EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]
    (hS : CommJordan.IsSimpleEuclideanJordan J) (hr : CommJordan.jordanRank J = 3) :
    ∃ d ∈ ({1, 2, 4, 8} : Set ℕ), Module.finrank ℝ J = 3 * d + 3 := by
  obtain ⟨F₀⟩ := CommJordan.exists_jordanFrame_rank (J := J)
  let F : CommJordan.JordanFrame J 3 := hr ▸ F₀
  let e₀ := F.idem 0
  let e₁ := F.idem 1
  let e₂ := F.idem 2
  let J₀₁ : Submodule ℝ J := CommJordan.peirceHalf ℝ e₀ ⊓ CommJordan.peirceHalf ℝ e₁
  obtain ⟨hd_pos, hd02, hd12, hdim_tot, hn01, _⟩ := simple_rankThree_frame_structure hS F
  let d : ℕ := Module.finrank ℝ J₀₁
  let α : ℝ := ⟪e₀, e₀⟫_ℝ
  have hα_pos : 0 < α := real_inner_self_pos.mpr (F.idem_ne_zero 0)
  have h2α_pos : 0 < 2 * α := by positivity
  have h2α_ne : 2 * α ≠ 0 := ne_of_gt h2α_pos
  have he₀ : IsIdempotentElem e₀ := F.idem_isIdempotent 0
  have he₁ : IsIdempotentElem e₁ := F.idem_isIdempotent 1
  have he₂ : IsIdempotentElem e₂ := F.idem_isIdempotent 2
  have h01 : e₀ * e₁ = 0 := F.orthogonal (by decide)
  have h02 : e₀ * e₂ = 0 := F.orthogonal (by decide)
  have hsum : e₀ + e₁ + e₂ = 1 := by
    have hs := F.sum_eq_one; rw [Fin.sum_univ_three] at hs; exact hs
  let e : J := e₀ + e₁
  have he_idem : IsIdempotentElem e := CommJordan.isIdempotentElem_add_of_mul_eq_zero he₀ he₁ h01
  have hJ₀₁_le_P1 : J₀₁ ≤ CommJordan.peirceOne ℝ e := by
    intro x ⟨hx0, hx1⟩
    have h0 : e₀ * x = (1 / 2 : ℝ) • x := by
      have h := (CommJordan.mem_peirceHalf_iff ℝ).mp hx0; rwa [invOf_eq_inv, ← one_div] at h
    have h1 : e₁ * x = (1 / 2 : ℝ) • x := by
      have h := (CommJordan.mem_peirceHalf_iff ℝ).mp hx1; rwa [invOf_eq_inv, ← one_div] at h
    rw [CommJordan.mem_peirceOne_iff, add_mul, h0, h1]
    module
  have hsq_J₀₁ : ∀ w ∈ J₀₁, w * w = (⟪w, w⟫_ℝ / (2 * α)) • e := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0; simp
    · obtain ⟨a, _, _, hww, _, _, _, _⟩ := exists_reflection_of_peirceHalf_inter_ne_zero
        (F.isPrimitive 0) (F.isPrimitive 1) h01 hw.1 hw.2 hw0
      have hinner : ⟪w, w⟫_ℝ = a * (2 * α) := by
        calc ⟪w, w⟫_ℝ = CommJordan.innerTrace J (w * w) := CommJordan.inner_eq_innerTrace_mul w w
          _ = a * (CommJordan.innerTrace J e₀ + CommJordan.innerTrace J e₁) := by
              rw [hww, map_smul, smul_eq_mul, map_add]
          _ = a * (⟪e₀, e₀⟫_ℝ + ⟪e₁, e₁⟫_ℝ) := by
              rw [CommJordan.inner_eq_innerTrace_mul e₀ e₀,
                CommJordan.inner_eq_innerTrace_mul e₁ e₁, he₀.eq, he₁.eq]
          _ = a * (2 * α) := by rw [← hn01]; dsimp only [α]; ring
      have ha_eq : a = ⟪w, w⟫_ℝ / (2 * α) := by field_simp [h2α_ne]; linarith
      rw [hww, ha_eq]
  have hmul_J₀₁ : ∀ x ∈ J₀₁, ∀ y ∈ J₀₁, x * y = (⟪x, y⟫_ℝ / (2 * α)) • e := by
    intro x hx y hy
    have h1 := hsq_J₀₁ (x + y) (J₀₁.add_mem hx hy)
    have h2 := hsq_J₀₁ x hx
    have h3 := hsq_J₀₁ y hy
    rw [add_mul, mul_add, mul_add, mul_comm y x, h2, h3, inner_add_left, inner_add_right,
      inner_add_right, real_inner_comm x y] at h1
    have h2eq : (2 : ℝ) • (x * y) = (2 : ℝ) • ((⟪x, y⟫_ℝ / (2 * α)) • e) := by
      have hsc : ((⟪x, x⟫_ℝ + ⟪x, y⟫_ℝ + (⟪x, y⟫_ℝ + ⟪y, y⟫_ℝ)) / (2 * α)) • e -
          (⟪x, x⟫_ℝ / (2 * α)) • e - (⟪y, y⟫_ℝ / (2 * α)) • e =
          (2 : ℝ) • ((⟪x, y⟫_ℝ / (2 * α)) • e) := by
        rw [← sub_smul, ← sub_smul, smul_smul]
        congr 1; ring
      linear_combination (norm := module) h1 + hsc
    exact smul_right_injective J (two_ne_zero' ℝ) h2eq
  -- Build a symmetric Clifford system of size `d` on `V = peirceHalf ℝ e` (dimension `2 * d`).
  let V := ↥(CommJordan.peirceHalf ℝ e)
  have hdim_V : Module.finrank ℝ V = 2 * d := by
    have hPh_eq : CommJordan.peirceHalf ℝ e = CommJordan.peirceHalf ℝ e₂ := by
      ext x
      simp only [CommJordan.mem_peirceHalf_iff, invOf_eq_inv, ← one_div]
      constructor <;> intro hx
      · have h1 : (e + e₂) * x = x := by dsimp only [e]; rw [hsum, one_mul]
        rw [add_mul, hx] at h1; linear_combination (norm := module) h1
      · have h1 : (e + e₂) * x = x := by dsimp only [e]; rw [hsum, one_mul]
        rw [add_mul, hx] at h1; linear_combination (norm := module) h1
    obtain ⟨hsup, hdisj⟩ := peirceHalf_eq_sup_inter_of_three_idems he₀ h02 hsum
    have hfr := Submodule.finrank_sup_add_finrank_inf_eq
      (CommJordan.peirceHalf ℝ e₀ ⊓ CommJordan.peirceHalf ℝ e₂)
      (CommJordan.peirceHalf ℝ e₁ ⊓ CommJordan.peirceHalf ℝ e₂)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hfr
    change Module.finrank ℝ (CommJordan.peirceHalf ℝ e) = 2 * d
    rw [hPh_eq, hsup, hfr]
    dsimp only [d, J₀₁, e₀, e₁, e₂]
    rw [hd02, hd12]
    omega
  let b : OrthonormalBasis (Fin d) ℝ ↥J₀₁ := stdOrthonormalBasis ℝ ↥J₀₁
  let κ : ℝ := 2 * Real.sqrt (2 * α)
  have hκ_sq : κ * κ = 8 * α := by
    dsimp only [κ]
    have hsq := Real.mul_self_sqrt h2α_pos.le
    calc (2 * Real.sqrt (2 * α)) * (2 * Real.sqrt (2 * α))
        = 4 * (Real.sqrt (2 * α) * Real.sqrt (2 * α)) := by ring
      _ = 4 * (2 * α) := by rw [hsq]
      _ = 8 * α := by ring
  let P : Fin d → Module.End ℝ V := fun i ↦
    { toFun := fun y ↦ ⟨κ • ((b i).1 * y.1), Submodule.smul_mem _ κ
        (mul_comm y.1 (b i).1 ▸
          CommJordan.mul_mem_peirceHalf_of_mem_peirceOne ℝ he_idem y.2 (hJ₀₁_le_P1 (b i).2))⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (by
        change κ • ((b i).1 * (y₁.1 + y₂.1)) = κ • ((b i).1 * y₁.1) + κ • ((b i).1 * y₂.1)
        rw [mul_add, smul_add])
      map_smul' := fun r y ↦ Subtype.ext (by
        change κ • ((b i).1 * (r • y.1)) = r • (κ • ((b i).1 * y.1))
        rw [mul_smul_comm, smul_comm]) }
  have hCliff : IsSymmetricCliffordSystem (innerBilin V) P := by
    refine ⟨fun i y z ↦ ?_, fun i j ↦ ?_⟩
    · change ⟪κ • ((b i).1 * y.1), z.1⟫_ℝ = ⟪y.1, κ • ((b i).1 * z.1)⟫_ℝ
      rw [real_inner_smul_left, real_inner_smul_right, mul_comm (b i).1 y.1,
        CommJordan.EuclideanJordanAlgebra.inner_mul_assoc y.1 (b i).1 z.1]
    · ext y
      have hlhs : ((P i ∘ₗ P j + P j ∘ₗ P i) y).1 = (8 * α) • (((b i).1 * (b j).1) * y.1) := by
        change κ • ((b i).1 * (κ • ((b j).1 * y.1))) +
          κ • ((b j).1 * (κ • ((b i).1 * y.1))) = _
        rw [mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, hκ_sq, ← smul_add,
          mul_mul_add_mul_mul_eq_mul_mul_of_mem_peirceOne_peirceHalf he_idem
            (hJ₀₁_le_P1 (b i).2) (hJ₀₁_le_P1 (b j).2) y.2]
      rw [hlhs, hmul_J₀₁ (b i).1 (b i).2 (b j).1 (b j).2]
      have hey : e * y.1 = (1 / 2 : ℝ) • y.1 := by
        have h := (CommJordan.mem_peirceHalf_iff ℝ).mp y.2; rwa [invOf_eq_inv, ← one_div] at h
      have horth : ⟪(b i).1, (b j).1⟫_ℝ = if i = j then 1 else 0 := by
        change ⟪b i, b j⟫_ℝ = if i = j then 1 else 0
        by_cases hij : i = j
        · subst hij; simp [b.orthonormal.1 i]
        · simp [hij, b.orthonormal.2 hij]
      rw [horth]
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, smul_mul_assoc, hey, smul_smul, LinearMap.smul_apply,
          LinearMap.id_apply]
        congr 1; field_simp [h2α_ne]; ring
      · simp only [hij, ↓reduceIte, zero_div, zero_smul, zero_mul, smul_zero,
          LinearMap.zero_apply, ZeroMemClass.coe_zero]
  have hle : d - 1 ≤ TauCeti.radonHurwitz d :=
    symmetricCliffordSystem_card_sub_one_le_radonHurwitz hd_pos hd_pos hdim_V hCliff
  have hcases := (sub_one_le_radonHurwitz_iff hd_pos).mp hle
  refine ⟨d, ?_, hdim_tot⟩
  dsimp only [d, J₀₁, e₀, e₁]
  rcases hcases with h | h | h | h <;> simp [h]

end RankThreeClassification

/-! ### 3. Rank-three rigidity and Hurwitz dimension of simple `HiddenJordanAlg` -/

section HiddenJordanRankThree

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

/-- Every nontrivial idempotent `p` (`p ≠ 0`, `p ≠ 1`) in `HiddenJordanAlg h hc hcc` has squared
length `B p.val p.val = 1` or `B p.val p.val = 2`. -/
theorem HiddenJordanAlg.inner_self_eq_one_or_two_of_isIdempotentElem
    {B : LinearMap.BilinForm ℝ A} {h : IsNormalizedRadialHsiang B}
    {c : A} {hc : c ≠ 0} {hcc : c * c = c}
    {p : HiddenJordanAlg h hc hcc} (hp : IsIdempotentElem p) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    B p.val p.val = 1 ∨ B p.val p.val = 2 := by
  let t : ℝ := B p.val p.val
  have hTp : hiddenTrace B c p.val = t := by
    have h1 : ⟪p, (1 : HiddenJordanAlg h hc hcc)⟫_ℝ = ⟪p, p⟫_ℝ := by
      calc ⟪p, (1 : HiddenJordanAlg h hc hcc)⟫_ℝ
          = ⟪p * p, 1⟫_ℝ := by rw [hp.eq]
        _ = ⟪p, p * 1⟫_ℝ := CommJordan.EuclideanJordanAlgebra.inner_mul_assoc p p 1
        _ = ⟪p, p⟫_ℝ := by rw [mul_one]
    exact h1
  have hSp : hiddenQuadForm B c p.val = (1 / 2 : ℝ) * (t ^ 2 - t) := by
    rw [hiddenQuadForm_apply, hTp]
  have hBpp_p : B (hiddenMul B c p.val p.val) p.val = t := by
    have hpp : hiddenMul B c p.val p.val = p.val := congrArg HiddenJordanAlg.val hp.eq
    rw [hpp]
  have hNp : hiddenCubicNorm B c p.val = (1 / 6 : ℝ) * t ^ 3 - (1 / 2 : ℝ) * t ^ 2 +
      (1 / 3 : ℝ) * t := by
    rw [hiddenCubicNorm_apply, hTp, hBpp_p]; dsimp only [t]; ring
  have hcub := HiddenJordanAlg.cubic_identity p
  rw [hp.eq, hp.eq, hTp, hSp, hNp] at hcub
  have hfact : ((t - 1) * (t - 2)) •
      ((1 / 2 : ℝ) • p - (t / 6 : ℝ) • (1 : HiddenJordanAlg h hc hcc)) = 0 := by
    linear_combination (norm := module) hcub
  rcases smul_eq_zero.mp hfact with hscal | hvec
  · rcases mul_eq_zero.mp hscal with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  · exfalso
    have hp_eq : p = (t / 3 : ℝ) • (1 : HiddenJordanAlg h hc hcc) := by
      have h2 := congrArg ((2 : ℝ) • ·) hvec
      simp only [smul_zero] at h2
      linear_combination (norm := module) h2
    have hsq : ((t / 3) ^ 2 - t / 3) • (1 : HiddenJordanAlg h hc hcc) = 0 := by
      have h1 : p * p = ((t / 3) ^ 2) • (1 : HiddenJordanAlg h hc hcc) := by
        conv_lhs => rw [hp_eq]
        rw [smul_mul_smul_comm, mul_one, sq]
      rw [hp.eq] at h1
      conv_lhs at h1 => rw [hp_eq]
      rw [sub_smul, ← h1, sub_self]
    have h1ne : (1 : HiddenJordanAlg h hc hcc) ≠ 0 := one_ne_zero
    have hr : (t / 3) ^ 2 - t / 3 = 0 := (smul_eq_zero.mp hsq).resolve_right h1ne
    have hcases : t / 3 = 0 ∨ t / 3 = 1 := by
      have hf : (t / 3) * (t / 3 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hf with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases hcases with h0 | h1
    · exact hp0 (by rw [hp_eq, h0, zero_smul])
    · exact hp1 (by rw [hp_eq, h1, one_smul])

/-- If `peirceDimNegHalf c > 0` and `HiddenJordanAlg h hc hcc` is a simple Euclidean Jordan algebra,
then its Jordan rank is exactly `3`. -/
theorem HiddenJordanAlg.jordanRank_eq_three_of_simple [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {h : IsNormalizedRadialHsiang B}
    {c : A} {hc : c ≠ 0} {hcc : c * c = c}
    (hn2 : 0 < peirceDimNegHalf c)
    (hS : CommJordan.IsSimpleEuclideanJordan (HiddenJordanAlg h hc hcc)) :
    CommJordan.jordanRank (HiddenJordanAlg h hc hcc) = 3 := by
  let J := HiddenJordanAlg h hc hcc
  have hr_pos : 0 < CommJordan.jordanRank J := CommJordan.jordanRank_pos
  have hr_le : CommJordan.jordanRank J ≤ 3 := HiddenJordanAlg.jordanRank_le_three
  have hne1 : CommJordan.jordanRank J ≠ 1 := by
    intro hr1
    obtain ⟨F₀⟩ := CommJordan.exists_jordanFrame_rank (J := J)
    let F : CommJordan.JordanFrame J 1 := hr1 ▸ F₀
    have h1_prim : CommJordan.IsPrimitiveIdempotent (1 : J) := by
      have hs := F.sum_eq_one
      rw [Fin.sum_univ_one] at hs
      exact hs ▸ F.isPrimitive 0
    have hP1_top : CommJordan.peirceOne ℝ (1 : J) = ⊤ := by
      ext x; simp [CommJordan.mem_peirceOne_iff]
    have hspan : (⊤ : Submodule ℝ J) = Submodule.span ℝ {(1 : J)} :=
      hP1_top ▸ (CommJordan.isPrimitiveIdempotent_iff_peirceOne_eq_span IsIdempotentElem.one
        one_ne_zero).mp h1_prim
    have hfr1 : Module.finrank ℝ J = 1 := by
      rw [← finrank_top (R := ℝ) (M := J), hspan, finrank_span_singleton one_ne_zero]
    have hfr_eq : Module.finrank ℝ J = 1 + peirceDimNegHalf c := HiddenJordanAlg.finrank_eq
    omega
  have hne2 : CommJordan.jordanRank J ≠ 2 := by
    intro hr2
    obtain ⟨F₀⟩ := CommJordan.exists_jordanFrame_rank (J := J)
    let F : CommJordan.JordanFrame J 2 := hr2 ▸ F₀
    let p₀ := F.idem 0
    let p₁ := F.idem 1
    have hsum : p₀ + p₁ = 1 := by
      have hs := F.sum_eq_one; rw [Fin.sum_univ_two] at hs; exact hs
    have horth : p₀ * p₁ = 0 := F.orthogonal (by decide)
    have hp₀_ne1 : p₀ ≠ 1 := fun h1 ↦ by
      have h0 := horth; rw [h1, one_mul] at h0; exact F.idem_ne_zero 1 h0
    have hhalf_ne : CommJordan.peirceHalf ℝ p₀ ≠ ⊥ := by
      intro hbot
      rcases hS.2 p₀ ⟨F.idem_isIdempotent 0, hbot⟩ with h0 | h1
      · exact F.idem_ne_zero 0 h0
      · exact hp₀_ne1 h1
    have hhalf_le : CommJordan.peirceHalf ℝ p₀ ≤ CommJordan.peirceHalf ℝ p₁ := by
      intro w hw
      rw [CommJordan.mem_peirceHalf_iff, invOf_eq_inv, ← one_div]
      have hw0 : p₀ * w = (1 / 2 : ℝ) • w := by
        have h' := (CommJordan.mem_peirceHalf_iff ℝ).mp hw; rwa [invOf_eq_inv, ← one_div] at h'
      have h1 : (p₀ + p₁) * w = w := by rw [hsum, one_mul]
      rw [add_mul, hw0] at h1
      linear_combination (norm := module) h1
    have hinter_ne : CommJordan.peirceHalf ℝ p₀ ⊓ CommJordan.peirceHalf ℝ p₁ ≠ ⊥ := by
      rwa [inf_eq_left.mpr hhalf_le]
    have hnorm_eq : ⟪p₀, p₀⟫_ℝ = ⟪p₁, p₁⟫_ℝ :=
      (inner_and_peirceInter_finrank_eq_of_inter_ne_bot (F.isPrimitive 0) (F.isPrimitive 1)
        horth hinter_ne).1
    have hinner_orth : ⟪p₀, p₁⟫_ℝ = 0 := F.inner_idem_eq_zero_of_ne (by decide)
    have hsum_norm : ⟪p₀, p₀⟫_ℝ + ⟪p₁, p₁⟫_ℝ = 3 := by
      have h1 : ⟪(1 : J), 1⟫_ℝ = 3 := HiddenJordanAlg.inner_one_one
      rw [← hsum, inner_add_left, inner_add_right, inner_add_right, hinner_orth,
        real_inner_comm p₀ p₁, hinner_orth] at h1
      linarith
    have hp₀_val : B p₀.val p₀.val = 3 / 2 := by
      change ⟪p₀, p₀⟫_ℝ = 3 / 2
      linarith
    rcases HiddenJordanAlg.inner_self_eq_one_or_two_of_isIdempotentElem
        (F.idem_isIdempotent 0) (F.idem_ne_zero 0) hp₀_ne1 with h1 | h2 <;> linarith
  change CommJordan.jordanRank J = 3
  omega

/-- Every primitive idempotent `p` in a simple `HiddenJordanAlg h hc hcc` with
`peirceDimNegHalf c > 0` has unit squared length `B p.val p.val = 1`. -/
theorem HiddenJordanAlg.inner_self_eq_one_of_isPrimitive_simple [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {h : IsNormalizedRadialHsiang B}
    {c : A} {hc : c ≠ 0} {hcc : c * c = c}
    (hn2 : 0 < peirceDimNegHalf c)
    (hS : CommJordan.IsSimpleEuclideanJordan (HiddenJordanAlg h hc hcc))
    {p : HiddenJordanAlg h hc hcc} (hp : CommJordan.IsPrimitiveIdempotent p) :
    B p.val p.val = 1 := by
  let J := HiddenJordanAlg h hc hcc
  have hr3 : CommJordan.jordanRank J = 3 :=
    HiddenJordanAlg.jordanRank_eq_three_of_simple hn2 hS
  have hrem_idem : IsIdempotentElem (1 - p) := CommJordan.isIdempotentElem_one_sub hp.1
  obtain ⟨k, e, he_prim, he_orth, he_sum⟩ :=
    CommJordan.exists_primitive_decomp_of_isIdempotentElem hrem_idem
  have he_p : ∀ i : Fin k, p * e i = 0 := fun i ↦ by
    have hmem : e i ∈ CommJordan.peirceZero ℝ p := by
      rw [CommJordan.peirceZero_eq_peirceOne_one_sub, CommJordan.mem_peirceOne_iff, ← he_sum,
        Finset.sum_mul, Finset.sum_eq_single i]
      · exact (he_prim i).1.eq
      · intro j _ hji; exact he_orth hji
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    exact (CommJordan.mem_peirceZero_iff ℝ).mp hmem
  let F' : CommJordan.JordanFrame J (1 + k) :=
    { idem := Fin.append (fun _ : Fin 1 ↦ p) e
      isPrimitive := fun idx ↦ by
        refine Fin.addCases (fun _ ↦ ?_) (fun i₂ ↦ ?_) idx
        · simpa only [Fin.append_left] using hp
        · simpa only [Fin.append_right] using he_prim i₂
      orthogonal := fun idx₁ idx₂ hne ↦ by
        revert hne
        refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) idx₁ <;>
          refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) idx₂ <;>
          intro hne
        · exact absurd (by rw [Subsingleton.elim i₁ j₁]) hne
        · simpa only [Fin.append_left, Fin.append_right] using he_p j₂
        · simpa only [Fin.append_left, Fin.append_right, mul_comm (e i₂) p] using he_p i₂
        · simp only [Fin.append_right]
          exact he_orth (fun h ↦ hne (by subst h; rfl))
      sum_eq_one := by
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_one, he_sum, add_sub_cancel] }
  have hk_eq : 1 + k = 3 := (CommJordan.jordanFrame_card_eq_rank F').trans hr3
  let F : CommJordan.JordanFrame J 3 := hk_eq ▸ F'
  obtain ⟨_, _, _, _, hn01, hn12⟩ := simple_rankThree_frame_structure hS F
  have hsum_norm :
      ⟪F.idem 0, F.idem 0⟫_ℝ + ⟪F.idem 1, F.idem 1⟫_ℝ + ⟪F.idem 2, F.idem 2⟫_ℝ = 3 := by
    have h1 : ⟪(1 : J), 1⟫_ℝ = 3 := HiddenJordanAlg.inner_one_one
    have hsum := F.sum_eq_one
    rw [Fin.sum_univ_three] at hsum
    rw [← hsum] at h1
    have o01 : ⟪F.idem 0, F.idem 1⟫_ℝ = 0 := F.inner_idem_eq_zero_of_ne (by decide)
    have o02 : ⟪F.idem 0, F.idem 2⟫_ℝ = 0 := F.inner_idem_eq_zero_of_ne (by decide)
    have o12 : ⟪F.idem 1, F.idem 2⟫_ℝ = 0 := F.inner_idem_eq_zero_of_ne (by decide)
    have o10 : ⟪F.idem 1, F.idem 0⟫_ℝ = 0 := by rw [real_inner_comm, o01]
    have o20 : ⟪F.idem 2, F.idem 0⟫_ℝ = 0 := by rw [real_inner_comm, o02]
    have o21 : ⟪F.idem 2, F.idem 1⟫_ℝ = 0 := by rw [real_inner_comm, o12]
    simp only [inner_add_left, inner_add_right, o01, o02, o12, o10, o20, o21] at h1
    linarith
  have hF0_eq : F.idem 0 = p := by
    have hcast : ∀ (n : ℕ) (hn : n = 3) (G : CommJordan.JordanFrame J n) (h0 : 0 < n),
        (hn ▸ G : CommJordan.JordanFrame J 3).idem 0 = G.idem ⟨0, h0⟩ := by
      intro n hn G h0; subst hn; rfl
    rw [hcast (1 + k) hk_eq F' (by omega)]
    change Fin.append (fun _ : Fin 1 ↦ p) e (Fin.castAdd k (0 : Fin 1)) = p
    simp only [Fin.append_left]
  rw [hF0_eq] at hn01 hsum_norm
  change ⟪p, p⟫_ℝ = 1
  linarith

/-- If `peirceDimNegHalf c > 0` and the hidden Euclidean Jordan algebra `HiddenJordanAlg h hc hcc`
is simple, then `peirceDimNegHalf c = 3 * d + 2` for some Hurwitz dimension `d ∈ {1, 2, 4, 8}`. -/
theorem peirceDimNegHalf_eq_of_simple_hiddenJordan [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {h : IsNormalizedRadialHsiang B}
    {c : A} {hc : c ≠ 0} {hcc : c * c = c}
    (hn2 : 0 < peirceDimNegHalf c)
    (hS : CommJordan.IsSimpleEuclideanJordan (HiddenJordanAlg h hc hcc)) :
    ∃ d ∈ ({1, 2, 4, 8} : Set ℕ), peirceDimNegHalf c = 3 * d + 2 := by
  have hr3 : CommJordan.jordanRank (HiddenJordanAlg h hc hcc) = 3 :=
    HiddenJordanAlg.jordanRank_eq_three_of_simple hn2 hS
  obtain ⟨d, hd_mem, hdim⟩ := exists_hurwitzDim_of_simple_rankThree hS hr3
  have hfr : Module.finrank ℝ (HiddenJordanAlg h hc hcc) = 1 + peirceDimNegHalf c :=
    HiddenJordanAlg.finrank_eq
  exact ⟨d, hd_mem, by omega⟩

end HiddenJordanRankThree

end HsiangAlgebra
