/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Analysis.LocallyConvex.SubspaceIntersection.Metrizable
import Mathlib.Analysis.Real.Cardinality

/-!
# Positive Injective Operators in Norm-Closed `C*`-Subalgebras on Separable Hilbert Spaces

This module applies the countable subspace intersection property `(C₀)` on separable complex
Hilbert spaces to norm-closed `NonUnitalStarSubalgebra`s and Banach subspaces of bounded linear
operators `H →L[ℂ] H`:

1. **Positive-operator kernel criterion**: for any positive operator `T : H →L[𝕜] H`
   (`T.IsPositive`), `RCLike.re ⟪T x, x⟫_𝕜 = 0` implies `T x = 0`, proved elementarily via
   quadratic variation along `x + t • T x`.
2. **Banach-subspace theorem**: if `H` is a nontrivial separable complex Hilbert space and
   `A : Submodule ℂ (H →L[ℂ] H)` is norm-closed with
   `(⨅ T ∈ {T ∈ A | T.IsPositive ∧ T ≠ 0}, LinearMap.ker (T : H →ₗ[ℂ] H)) = ⊥`, then `A`
   contains an injective positive operator `S ∈ A` (`S.IsPositive ∧ Function.Injective S`).
3. **Non-unital `C*`-subalgebra theorem**: if `H` is a separable complex Hilbert space and
   `A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)` is norm-closed with
   `(⨅ T ∈ A, LinearMap.ker (T : H →ₗ[ℂ] H)) = ⊥`, then `A` contains an injective positive
   operator `S ∈ A` (obtained by extracting a countable kernel-determining family via `(C₀)` and
   forming a convergent weighted sum `∑' n, cₙ • (Tₙ† ∘L Tₙ)`).
4. **Sharpness witnesses**: positive witnesses on `EuclideanSpace ℂ (Fin 2)` and a concrete
   norm-closed `NonUnitalStarSubalgebra` on the non-separable Hilbert space `lp (fun _ : ℝ ↦ ℂ) 2`
   whose kernel infimum is `⊥` yet which contains no injective operator, demonstrating necessity of
   separability.

## Main results

- `PaperLib.ContinuousLinearMap.IsPositive.eq_zero_of_re_inner_eq_zero`,
  `PaperLib.ContinuousLinearMap.IsPositive.eq_zero_of_inner_eq_zero`
- `PaperLib.Submodule.exists_injective_isPositive_of_iInf_ker_eq_bot`
- `PaperLib.NonUnitalStarSubalgebra.exists_injective_isPositive_of_iInf_ker_eq_bot`,
  `PaperLib.NonUnitalStarSubalgebra.exists_injective_isPositive_of_iInf_ker_pos_eq_bot`
- `PaperLib.NonUnitalStarSubalgebra.exists_injective_isPositive_euclideanSpace_fin_two`,
  `PaperLib.NonUnitalStarSubalgebra.exists_not_injective_of_iInf_ker_eq_bot_lp_two_real`

## References

- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, DOI:10.1007/978-0-387-70914-7, ISBN:9780387709130.
- E. B. Davies, *Spectral Theory and Differential Operators*, Cambridge University Press, 1995,
  DOI:10.1017/cbo9780511623721, ISBN:9780521472500.
- P. A. Fillmore and J. P. Williams, "On operator ranges", *Advances in Mathematics* 7 (1971),
  no. 3, 254–281, DOI:10.1016/s0001-8708(71)80006-3.
- V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press, 2003,
  DOI:10.1017/cbo9780511546631, ISBN:9780521816694.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Positive-operator kernel criterion and positive-series summation -/

namespace PaperLib.ContinuousLinearMap

section PositiveKernel

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- If `T : H →L[𝕜] H` is a positive operator on an inner product space and
`RCLike.re ⟪T x, x⟫_𝕜 = 0`, then `T x = 0`. -/
theorem IsPositive.eq_zero_of_re_inner_eq_zero {T : H →L[𝕜] H} (hT : T.IsPositive) {x : H}
    (hx : RCLike.re ⟪T x, x⟫_𝕜 = 0) : T x = 0 := by
  by_contra hTx
  let y : H := T x
  have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hTx)
  let c : ℝ := RCLike.re ⟪T y, y⟫_𝕜
  have hc_nonneg : 0 ≤ c := hT.re_inner_nonneg_left y
  have hc1_pos : 0 < c + 1 := by linarith
  let t : ℝ := -(‖y‖ ^ 2) / (c + 1)
  have ht_neg : t < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hy_pos) hc1_pos
  have hnonneg : 0 ≤ RCLike.re ⟪T (x + (t : 𝕜) • y), x + (t : 𝕜) • y⟫_𝕜 :=
    hT.re_inner_nonneg_left _
  have hxy_inner : ⟪T x, y⟫_𝕜 = ((‖y‖ ^ 2 : ℝ) : 𝕜) := by
    change ⟪y, y⟫_𝕜 = _
    simpa only [RCLike.ofReal_pow] using inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) y
  have hyx_inner : ⟪T y, x⟫_𝕜 = ((‖y‖ ^ 2 : ℝ) : 𝕜) := by
    rw [hT.inner_left_eq_inner_right y x]
    change ⟪y, y⟫_𝕜 = _
    simpa only [RCLike.ofReal_pow] using inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) y
  have hconj : starRingEnd 𝕜 (t : 𝕜) = (t : 𝕜) := RCLike.conj_ofReal t
  have hexpand : ⟪T (x + (t : 𝕜) • y), x + (t : 𝕜) • y⟫_𝕜 =
      ⟪T x, x⟫_𝕜 + (t : 𝕜) * ⟪T x, y⟫_𝕜 + (t : 𝕜) * ⟪T y, x⟫_𝕜 +
        ((t : 𝕜) * (t : 𝕜)) * ⟪T y, y⟫_𝕜 := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right, hconj]
    ring
  rw [hexpand, hxy_inner, hyx_inner] at hnonneg
  simp only [map_add, RCLike.re_ofReal_mul, RCLike.ofReal_re] at hnonneg
  have hmul : t * (c + 1) = -(‖y‖ ^ 2) := div_mul_cancel₀ _ hc1_pos.ne'
  have hre_mul : RCLike.re ((t : 𝕜) * (t : 𝕜) * ⟪T y, y⟫_𝕜) = t * (t * c) := by
    rw [mul_assoc, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
  have hre : 0 ≤ 2 * t * ‖y‖ ^ 2 + t ^ 2 * c := by
    rw [hx, hre_mul] at hnonneg
    linarith
  have hbound : 2 * t * ‖y‖ ^ 2 + t ^ 2 * c ≤ t * ‖y‖ ^ 2 := by
    have h1 : t ^ 2 * c ≤ t ^ 2 * (c + 1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h2 : t ^ 2 * (c + 1) = -t * ‖y‖ ^ 2 := by
      calc
        t ^ 2 * (c + 1) = t * (t * (c + 1)) := by ring
        _ = t * (-(‖y‖ ^ 2)) := by rw [hmul]
        _ = -t * ‖y‖ ^ 2 := by ring
    linarith
  have hlt : t * ‖y‖ ^ 2 < 0 := mul_neg_of_neg_of_pos ht_neg hy_pos
  linarith [hre, hbound, hlt]

/-- If `T : H →L[𝕜] H` is a positive operator on an inner product space and `⟪T x, x⟫_𝕜 = 0`,
then `T x = 0`. -/
theorem IsPositive.eq_zero_of_inner_eq_zero {T : H →L[𝕜] H} (hT : T.IsPositive) {x : H}
    (hx : ⟪T x, x⟫_𝕜 = 0) : T x = 0 :=
  IsPositive.eq_zero_of_re_inner_eq_zero hT (by rw [hx, map_zero])

end PositiveKernel

section PositiveSeries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma hasSum_re_inner_of_hasSum {P : ℕ → H →L[ℂ] H} {c : ℕ → ℝ} {S : H →L[ℂ] H}
    (hS : HasSum (fun n ↦ (c n : ℂ) • P n) S) (x : H) :
    HasSum (fun n ↦ c n * RCLike.re ⟪P n x, x⟫_ℂ) (RCLike.re ⟪S x, x⟫_ℂ) := by
  let φ : (H →L[ℂ] H) →+ ℝ :=
    { toFun := fun R ↦ RCLike.re ⟪R x, x⟫_ℂ
      map_zero' := by simp
      map_add' := fun R₁ R₂ ↦ by simp [inner_add_left] }
  have hφ_cont : Continuous φ :=
    RCLike.continuous_re.comp
      ((Continuous.inner (𝕜 := ℂ)
        (_root_.ContinuousLinearMap.apply ℂ H x).continuous continuous_const))
  have hsum := hS.map φ hφ_cont
  have hfun : (⇑φ ∘ fun n ↦ (c n : ℂ) • P n) = fun n ↦ c n * RCLike.re ⟪P n x, x⟫_ℂ := by
    ext n
    simp only [Function.comp_apply, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      smul_apply, inner_smul_left, Complex.conj_ofReal]
    exact RCLike.re_ofReal_mul _ _
  rwa [hfun] at hsum

private lemma isPositive_of_hasSum {P : ℕ → H →L[ℂ] H} (hP : ∀ n, (P n).IsPositive)
    {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {S : H →L[ℂ] H}
    (hS : HasSum (fun n ↦ (c n : ℂ) • P n) S) : S.IsPositive := by
  have hsymm : S.IsSymmetric := by
    intro x y
    let ψ₁ : (H →L[ℂ] H) →+ ℂ :=
      { toFun := fun R ↦ ⟪R x, y⟫_ℂ
        map_zero' := by simp
        map_add' := fun R₁ R₂ ↦ by simp [inner_add_left] }
    have hψ₁_cont : Continuous ψ₁ :=
      Continuous.inner (𝕜 := ℂ)
        (_root_.ContinuousLinearMap.apply ℂ H x).continuous continuous_const
    let ψ₂ : (H →L[ℂ] H) →+ ℂ :=
      { toFun := fun R ↦ ⟪x, R y⟫_ℂ
        map_zero' := by simp
        map_add' := fun R₁ R₂ ↦ by simp [inner_add_right] }
    have hψ₂_cont : Continuous ψ₂ :=
      Continuous.inner (𝕜 := ℂ) continuous_const
        (_root_.ContinuousLinearMap.apply ℂ H y).continuous
    have hsum₁ := hS.map ψ₁ hψ₁_cont
    have hsum₂ := hS.map ψ₂ hψ₂_cont
    have hfun : (⇑ψ₁ ∘ fun n ↦ (c n : ℂ) • P n) = ⇑ψ₂ ∘ fun n ↦ (c n : ℂ) • P n := by
      ext n
      simp only [Function.comp_apply, ψ₁, ψ₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        smul_apply, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      rw [(hP n).inner_left_eq_inner_right x y]
    rw [hfun] at hsum₁
    exact hsum₁.unique hsum₂
  refine _root_.ContinuousLinearMap.isPositive_def.mpr ⟨hsymm, fun x ↦ ?_⟩
  rw [_root_.ContinuousLinearMap.reApplyInnerSelf_apply, ← (hasSum_re_inner_of_hasSum hS x).tsum_eq]
  exact tsum_nonneg fun n ↦ mul_nonneg (hc n) ((hP n).re_inner_nonneg_left x)

end PositiveSeries

end PaperLib.ContinuousLinearMap

/-! ### Banach-subspace and `NonUnitalStarSubalgebra` injective positive operator theorems -/

section SubspaceAndStarAlgebra

namespace PaperLib.Submodule

/-- **Banach-subspace theorem**: if `H` is a separable complex Hilbert space and
`A : Submodule ℂ (H →L[ℂ] H)` is norm-closed with
`(⨅ T ∈ {T ∈ A | T.IsPositive ∧ T ≠ 0}, LinearMap.ker (T : H →ₗ[ℂ] H)) = ⊥`, then `A`
contains a positive injective operator `S ∈ A`. -/
theorem exists_injective_isPositive_of_iInf_ker_eq_bot {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (A : _root_.Submodule ℂ (H →L[ℂ] H))
    (hA_closed : IsClosed (A : Set (H →L[ℂ] H)))
    (hker : (⨅ T ∈ {T : H →L[ℂ] H | T ∈ A ∧ T.IsPositive ∧ T ≠ 0},
      LinearMap.ker (T : H →ₗ[ℂ] H)) = ⊥) :
    ∃ S ∈ A, S.IsPositive ∧ Function.Injective S := by
  classical
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · exact ⟨0, A.zero_mem, ContinuousLinearMap.isPositive_zero, Function.injective_of_subsingleton _⟩
  let posSet : Set (H →L[ℂ] H) := {T : H →L[ℂ] H | T ∈ A ∧ T.IsPositive ∧ T ≠ 0}
  have hC₀ : HasCountableSubspaceIntersection ℂ H :=
    HasCountableSubspaceIntersection.of_separable_banach
  let M : posSet → _root_.Submodule ℂ H := fun T ↦ LinearMap.ker (T.1 : H →ₗ[ℂ] H)
  have hM_cl : ∀ T : posSet, IsClosed (M T : Set H) := fun T ↦ T.1.isClosed_ker
  obtain ⟨I₀, hI₀_cnt, hI₀_eq⟩ := hC₀.iInter M hM_cl
  have hI_all_zero : (⋂ T : posSet, (M T : Set H)) = {0} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx T ↦ by simp [M, hx]⟩
    have hx_inf : x ∈ ⨅ T ∈ posSet, LinearMap.ker (T : H →ₗ[ℂ] H) := by
      simp only [_root_.Submodule.mem_iInf]
      intro T hT
      exact hx ⟨T, hT⟩
    rw [hker] at hx_inf
    exact hx_inf
  have hI₀_ne : I₀.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    obtain ⟨x, hx0⟩ := exists_ne (0 : H)
    have hxI₀ : x ∈ ⋂ T ∈ I₀, (M T : Set H) := by simp [h_empty]
    have hxAll : x ∈ ⋂ T : posSet, (M T : Set H) := hI₀_eq ▸ hxI₀
    rw [hI_all_zero, Set.mem_singleton_iff] at hxAll
    exact hx0 hxAll
  obtain ⟨P, hP_range⟩ := hI₀_cnt.exists_eq_range hI₀_ne
  let c : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1) / (‖(P n).1‖ + 1)
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by positivity
  have hc_nonneg : ∀ n, 0 ≤ c n := fun n ↦ (hc_pos n).le
  have hnorm_le : ∀ n, ‖(c n : ℂ) • (P n).1‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    have hden_pos : 0 < ‖(P n).1‖ + 1 := by positivity
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc_nonneg n)]
    calc
      ((1 / 2 : ℝ) ^ (n + 1) / (‖(P n).1‖ + 1)) * ‖(P n).1‖
          = (1 / 2 : ℝ) ^ (n + 1) * (‖(P n).1‖ / (‖(P n).1‖ + 1)) := by ring
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) * 1 := by
          gcongr
          rw [div_le_one hden_pos]
          linarith
      _ = (1 / 2 : ℝ) ^ (n + 1) := mul_one _
  have hsumm_geom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa only [pow_succ'] using (summable_geometric_two.mul_left (1 / 2 : ℝ))
  have hsumm : Summable fun n ↦ (c n : ℂ) • (P n).1 :=
    Summable.of_norm_bounded hsumm_geom hnorm_le
  let S : H →L[ℂ] H := ∑' n, (c n : ℂ) • (P n).1
  have hS_mem : S ∈ A := by
    refine hA_closed.mem_of_tendsto hsumm.hasSum.tendsto_sum_nat (Eventually.of_forall fun s ↦ ?_)
    exact A.sum_mem fun n _ ↦ A.smul_mem (c n : ℂ) (P n).2.1
  have hS_pos : S.IsPositive :=
    PaperLib.ContinuousLinearMap.isPositive_of_hasSum (fun n ↦ (P n).2.2.1) hc_nonneg hsumm.hasSum
  have hS_inj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hre_sum := PaperLib.ContinuousLinearMap.hasSum_re_inner_of_hasSum hsumm.hasSum x
    have hre_zero : RCLike.re ⟪S x, x⟫_ℂ = 0 := by simp [hx]
    have htsum_zero : (∑' n, c n * RCLike.re ⟪(P n).1 x, x⟫_ℂ) = 0 := by
      rw [hre_sum.tsum_eq, hre_zero]
    have hterm_zero : ∀ n, c n * RCLike.re ⟪(P n).1 x, x⟫_ℂ = 0 := fun n ↦ by
      have hle : c n * RCLike.re ⟪(P n).1 x, x⟫_ℂ ≤
          ∑' k, c k * RCLike.re ⟪(P k).1 x, x⟫_ℂ :=
        hre_sum.summable.le_tsum n fun k _ ↦
          mul_nonneg (hc_nonneg k) ((P k).2.2.1.re_inner_nonneg_left x)
      have hge : 0 ≤ c n * RCLike.re ⟪(P n).1 x, x⟫_ℂ :=
        mul_nonneg (hc_nonneg n) ((P n).2.2.1.re_inner_nonneg_left x)
      linarith
    have hker_P : ∀ n, (P n).1 x = 0 := fun n ↦ by
      have hre_n : RCLike.re ⟪(P n).1 x, x⟫_ℂ = 0 :=
        (mul_eq_zero.mp (hterm_zero n)).resolve_left (hc_pos n).ne'
      exact PaperLib.ContinuousLinearMap.IsPositive.eq_zero_of_re_inner_eq_zero (P n).2.2.1 hre_n
    have hxI₀ : x ∈ ⋂ T ∈ I₀, (M T : Set H) := Set.mem_iInter₂.mpr fun T hT ↦ by
      obtain ⟨n, hn⟩ := Set.mem_range.mp (hP_range ▸ hT)
      rw [← hn]
      exact hker_P n
    have hxAll : x ∈ ⋂ T : posSet, (M T : Set H) := hI₀_eq ▸ hxI₀
    rwa [hI_all_zero, Set.mem_singleton_iff] at hxAll
  exact ⟨S, hS_mem, hS_pos, hS_inj⟩

end PaperLib.Submodule

namespace PaperLib.NonUnitalStarSubalgebra

/-- **Banach-subspace positive-kernel variant for `NonUnitalStarSubalgebra`**: if `H` is a
separable complex Hilbert space and `A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)` is norm-closed with
`(⨅ T ∈ {T ∈ A | T.IsPositive ∧ T ≠ 0}, LinearMap.ker (T : H →ₗ[ℂ] H)) = ⊥`, then `A`
contains an injective positive operator `S ∈ A`. -/
theorem exists_injective_isPositive_of_iInf_ker_pos_eq_bot {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A : _root_.NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (hA_closed : IsClosed (A : Set (H →L[ℂ] H)))
    (hker : (⨅ T ∈ {T : H →L[ℂ] H | T ∈ A ∧ T.IsPositive ∧ T ≠ 0},
      LinearMap.ker (T : H →ₗ[ℂ] H)) = ⊥) :
    ∃ S ∈ A, S.IsPositive ∧ Function.Injective S :=
  PaperLib.Submodule.exists_injective_isPositive_of_iInf_ker_eq_bot A.toSubmodule hA_closed hker

/-- **Non-unital `C*`-subalgebra positive injective operator theorem**: if `H` is a separable
complex Hilbert space and `A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)` is norm-closed with
`(⨅ T ∈ A, LinearMap.ker (T : H →ₗ[ℂ] H)) = ⊥`, then `A` contains a positive injective operator
`S ∈ A`. -/
theorem exists_injective_isPositive_of_iInf_ker_eq_bot {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A : _root_.NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (hA_closed : IsClosed (A : Set (H →L[ℂ] H)))
    (hker : (⨅ T ∈ A, LinearMap.ker (T : H →ₗ[ℂ] H)) = ⊥) :
    ∃ S ∈ A, S.IsPositive ∧ Function.Injective S := by
  refine exists_injective_isPositive_of_iInf_ker_pos_eq_bot A hA_closed ?_
  rw [eq_bot_iff]
  intro x hx
  have hx_all : x ∈ ⨅ T ∈ A, LinearMap.ker (T : H →ₗ[ℂ] H) := by
    simp only [Submodule.mem_iInf] at hx ⊢
    intro T hT
    by_cases hT0 : T = 0
    · simp [hT0]
    · let P : H →L[ℂ] H := (star T) * T
      have hP_mem : P ∈ A := A.mul_mem (A.star_mem' hT) hT
      have hP_eq : P = T.adjoint.comp T := rfl
      have hP_pos : P.IsPositive := hP_eq ▸ ContinuousLinearMap.isPositive_adjoint_comp_self T
      have hP_ne : P ≠ 0 := by
        intro hP0
        apply hT0
        ext y
        have h0 : P y = 0 := by rw [hP0, zero_apply]
        have h00 : ⟪T y, T y⟫_ℂ = 0 := by
          rw [← ContinuousLinearMap.adjoint_inner_right T y (T y)]
          change ⟪y, P y⟫_ℂ = 0
          rw [h0, inner_zero_right]
        exact inner_self_eq_zero.mp h00
      have hPx : P x = 0 := hx P ⟨hP_mem, hP_pos, hP_ne⟩
      have h00 : ⟪T x, T x⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right T x (T x)]
        change ⟪x, P x⟫_ℂ = 0
        rw [hPx, inner_zero_right]
      exact inner_self_eq_zero.mp h00
  rwa [hker] at hx_all

end PaperLib.NonUnitalStarSubalgebra

end SubspaceAndStarAlgebra

/-! ### Non-vacuity and non-separable sharpness witnesses -/

namespace PaperLib.NonUnitalStarSubalgebra

section Witnesses

/-- Positive witness on `EuclideanSpace ℂ (Fin 2)`: the top `C*`-algebra satisfies
`(⨅ T ∈ ⊤, LinearMap.ker (T : _ →ₗ[ℂ] _)) = ⊥` and admits a positive injective element (`1`). -/
theorem exists_injective_isPositive_euclideanSpace_fin_two :
    ∃ A : NonUnitalStarSubalgebra ℂ
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsClosed (A : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
        (⨅ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (_ : T ∈ A),
          LinearMap.ker (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) = ⊥ ∧
        ∃ S ∈ A, S.IsPositive ∧ Function.Injective S := by
  let A : NonUnitalStarSubalgebra ℂ
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { carrier := Set.univ
      zero_mem' := trivial
      add_mem' := fun _ _ ↦ trivial
      smul_mem' := fun _ _ _ ↦ trivial
      mul_mem' := fun _ _ ↦ trivial
      star_mem' := fun _ ↦ trivial }
  refine ⟨A, isClosed_univ, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    simp only [Submodule.mem_iInf] at hx
    exact hx 1 trivial
  · exact exists_injective_isPositive_of_iInf_ker_eq_bot A isClosed_univ (by
      rw [eq_bot_iff]
      intro x hx
      simp only [Submodule.mem_iInf] at hx
      exact hx 1 trivial)

private noncomputable def lpCoordCLM (t : ℝ) : lp (fun _ : ℝ ↦ ℂ) 2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun x ↦ (lp.norm_apply_le_norm (E := fun _ : ℝ ↦ ℂ) (by norm_num) x t).trans_eq
      (one_mul _).symm

private noncomputable def lpSingleProjCLM (t : ℝ) :
    lp (fun _ : ℝ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℝ ↦ ℂ) 2 where
  toFun x := x t • lp.single (E := fun _ : ℝ ↦ ℂ) 2 t (1 : ℂ)
  map_add' x y := by simp [add_smul]
  map_smul' c x := by simp [smul_smul]
  cont := (lpCoordCLM t).continuous.smul continuous_const

private lemma lpSingleProjCLM_apply (t : ℝ) (x : lp (fun _ : ℝ ↦ ℂ) 2) :
    lpSingleProjCLM t x = x t • lp.single (E := fun _ : ℝ ↦ ℂ) 2 t (1 : ℂ) := rfl

/-- Negative sharpness witness on the non-separable Hilbert space `lp (fun _ : ℝ ↦ ℂ) 2`:
separability cannot be dropped from `exists_injective_isPositive_of_iInf_ker_eq_bot`. There exists
a norm-closed `NonUnitalStarSubalgebra` `A` with `(⨅ T ∈ A, LinearMap.ker T) = ⊥` such that
every operator `S ∈ A` fails to be injective. -/
theorem exists_not_injective_of_iInf_ker_eq_bot_lp_two_real :
    ∃ A : NonUnitalStarSubalgebra ℂ (lp (fun _ : ℝ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℝ ↦ ℂ) 2),
      IsClosed (A : Set (lp (fun _ : ℝ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℝ ↦ ℂ) 2)) ∧
        (⨅ (T : lp (fun _ : ℝ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℝ ↦ ℂ) 2) (_ : T ∈ A),
          LinearMap.ker (T : lp (fun _ : ℝ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℝ ↦ ℂ) 2)) = ⊥ ∧
        ∀ S ∈ A, ¬ Function.Injective S := by
  let H := lp (fun _ : ℝ ↦ ℂ) 2
  let e : ℝ → H := fun t ↦ lp.single (E := fun _ : ℝ ↦ ℂ) 2 t (1 : ℂ)
  let carrier : Set (H →L[ℂ] H) :=
    {T : H →L[ℂ] H | ∃ S : Set ℝ, S.Countable ∧ ∀ t ∉ S, (∀ x : H, T x t = 0) ∧ T (e t) = 0}
  let A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) :=
    { carrier := carrier
      zero_mem' := ⟨∅, Set.countable_empty, fun _ _ ↦ ⟨fun _ ↦ rfl, rfl⟩⟩
      add_mem' := by
        rintro T₁ T₂ ⟨S₁, hS₁, h1⟩ ⟨S₂, hS₂, h2⟩
        refine ⟨S₁ ∪ S₂, hS₁.union hS₂, fun t ht ↦ ?_⟩
        have ht₁ : t ∉ S₁ := fun h ↦ ht (Set.mem_union_left S₂ h)
        have ht₂ : t ∉ S₂ := fun h ↦ ht (Set.mem_union_right S₁ h)
        refine ⟨fun x ↦ ?_, ?_⟩
        · rw [add_apply, lp.coeFn_add, Pi.add_apply,
            (h1 t ht₁).1 x, (h2 t ht₂).1 x, add_zero]
        · rw [add_apply, (h1 t ht₁).2, (h2 t ht₂).2, add_zero]
      smul_mem' := by
        rintro c T ⟨S, hS, hT⟩
        refine ⟨S, hS, fun t ht ↦ ?_⟩
        refine ⟨fun x ↦ ?_, ?_⟩
        · rw [smul_apply, lp.coeFn_smul, Pi.smul_apply,
            (hT t ht).1 x, smul_zero]
        · rw [smul_apply, (hT t ht).2, smul_zero]
      mul_mem' := by
        rintro T₁ T₂ ⟨S₁, hS₁, h1⟩ ⟨S₂, hS₂, h2⟩
        refine ⟨S₁ ∪ S₂, hS₁.union hS₂, fun t ht ↦ ?_⟩
        have ht₁ : t ∉ S₁ := fun h ↦ ht (Set.mem_union_left S₂ h)
        have ht₂ : t ∉ S₂ := fun h ↦ ht (Set.mem_union_right S₁ h)
        refine ⟨fun x ↦ (h1 t ht₁).1 (T₂ x), ?_⟩
        change T₁ (T₂ (e t)) = 0
        rw [(h2 t ht₂).2, map_zero]
      star_mem' := by
        rintro T ⟨S, hS, hT⟩
        refine ⟨S, hS, fun t ht ↦ ?_⟩
        have hstar : star T = T.adjoint := rfl
        have hadj_coord : ∀ x : H, (T.adjoint x) t = 0 := fun x ↦ by
          have h1 : ⟪e t, T.adjoint x⟫_ℂ = (T.adjoint x) t := by
            rw [lp.inner_single_left]
            simp
          rw [← h1, ContinuousLinearMap.adjoint_inner_right, (hT t ht).2, inner_zero_left]
        refine ⟨fun x ↦ hstar ▸ hadj_coord x, ?_⟩
        rw [hstar]
        apply ext_inner_left ℂ
        intro y
        rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
        have hy : ⟪T y, e t⟫_ℂ = starRingEnd ℂ ((T y) t) := by
          rw [lp.inner_single_right]
          simp
        rw [hy, (hT t ht).1 y, map_zero] }
  have hA_closed : IsClosed (A : Set (H →L[ℂ] H)) := by
    rw [← closure_eq_iff_isClosed, Set.Subset.antisymm_iff]
    refine ⟨fun T hT ↦ ?_, subset_closure⟩
    rw [Metric.mem_closure_iff] at hT
    have hseq : ∀ n : ℕ, ∃ Tₙ ∈ A, dist T Tₙ < 1 / ((n : ℝ) + 1) :=
      fun n ↦ hT (1 / ((n : ℝ) + 1)) (by positivity)
    choose Tₙ hTₙ_mem hTₙ_dist using hseq
    have hS : ∀ n : ℕ, ∃ Sₙ : Set ℝ, Sₙ.Countable ∧
        ∀ t ∉ Sₙ, (∀ x : H, Tₙ n x t = 0) ∧ Tₙ n (e t) = 0 := fun n ↦ hTₙ_mem n
    choose Sₙ hSₙ_cnt hSₙ_prop using hS
    refine ⟨⋃ n : ℕ, Sₙ n, Set.countable_iUnion hSₙ_cnt, fun t ht ↦ ?_⟩
    have ht_n : ∀ n : ℕ, t ∉ Sₙ n := fun n h ↦ ht (Set.mem_iUnion.mpr ⟨n, h⟩)
    have htend : Tendsto (fun n ↦ Tₙ n) atTop (𝓝 T) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_comm]
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        gcongr
      exact (hTₙ_dist n).trans_le (hle.trans hN.le)
    refine ⟨fun x ↦ ?_, ?_⟩
    · have hcont_eval : Continuous (fun R : H →L[ℂ] H ↦ R x t) :=
        (lpCoordCLM t).continuous.comp (ContinuousLinearMap.apply ℂ H x).continuous
      have htend_val : Tendsto (fun n ↦ Tₙ n x t) atTop (𝓝 (T x t)) :=
        hcont_eval.continuousAt.tendsto.comp htend
      have hconst : (fun n ↦ Tₙ n x t) = fun _ ↦ 0 := funext fun n ↦ (hSₙ_prop n t (ht_n n)).1 x
      rw [hconst] at htend_val
      exact (tendsto_const_nhds_iff.mp htend_val).symm
    · have hcont_et : Continuous (fun R : H →L[ℂ] H ↦ R (e t)) :=
        (ContinuousLinearMap.apply ℂ H (e t)).continuous
      have htend_et : Tendsto (fun n ↦ Tₙ n (e t)) atTop (𝓝 (T (e t))) :=
        hcont_et.continuousAt.tendsto.comp htend
      have hconst : (fun n ↦ Tₙ n (e t)) = fun _ ↦ 0 := funext fun n ↦ (hSₙ_prop n t (ht_n n)).2
      rw [hconst] at htend_et
      exact (tendsto_const_nhds_iff.mp htend_et).symm
  have hker : (⨅ (T : H →L[ℂ] H) (_ : T ∈ A), LinearMap.ker (T : H →ₗ[ℂ] H)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    simp only [Submodule.mem_iInf] at hx
    ext t
    have hPt_mem : lpSingleProjCLM t ∈ A := by
      refine ⟨{t}, Set.countable_singleton t, fun s hs ↦ ?_⟩
      have hne : s ≠ t := fun h ↦ hs (Set.mem_singleton_iff.mpr h)
      refine ⟨fun y ↦ ?_, ?_⟩
      · rw [lpSingleProjCLM_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
          Pi.single_eq_of_ne hne, smul_zero]
      · rw [lpSingleProjCLM_apply]
        change (lp.single (E := fun _ : ℝ ↦ ℂ) 2 s (1 : ℂ)) t • _ = 0
        rw [lp.single_apply, Pi.single_eq_of_ne hne.symm, zero_smul]
    have hPx0 : lpSingleProjCLM t x = 0 := hx (lpSingleProjCLM t) hPt_mem
    have hcoord := congrArg (fun z : H ↦ z t) hPx0
    rw [lpSingleProjCLM_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one] at hcoord
    exact hcoord
  refine ⟨A, hA_closed, hker, fun S hS hinj ↦ ?_⟩
  obtain ⟨S_set, hS_cnt, hS_prop⟩ := hS
  have hex : ∃ t : ℝ, t ∉ S_set := by
    by_contra! hall
    have huniv : S_set = Set.univ := Set.eq_univ_iff_forall.mpr hall
    exact Cardinal.not_countable_real (huniv ▸ hS_cnt)
  obtain ⟨t, ht⟩ := hex
  have hSet0 : S (e t) = 0 := (hS_prop t ht).2
  have het0 : e t = 0 := hinj (hSet0.trans (map_zero S).symm)
  have hcoord : (e t) t = 0 := by rw [het0]; rfl
  rw [show e t = lp.single (E := fun _ : ℝ ↦ ℂ) 2 t (1 : ℂ) from rfl,
    lp.single_apply, Pi.single_eq_same] at hcoord
  exact one_ne_zero hcoord

end Witnesses

end PaperLib.NonUnitalStarSubalgebra

end
