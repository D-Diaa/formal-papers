module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.Consequences
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.RealSubalgebra
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.Ring
public import PaperLib.Meta.Megatheorem
import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickKeyhole
import PaperLib.Analysis.CoronaCauchyBeltrami.StableProof
import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezStableRank

/-!
# Treil's Stable-Rank Theorem, Suárez's Topological Stable Rank, and Wick's Real Stabilization

This module completes the stable-rank theory of $H^\infty_b(B(0, 1))$ and its real-symmetric
Banach $\mathbb{R}$-subalgebra $H^\infty_{\mathbb{R}}(B(0, 1))$ built in
`PaperLib.Analysis.CoronaCauchyBeltrami.StableRank` with three components:

1. **Under standard Lean axioms, structural completions**: monotonicity and invertibility of
   bounded unit-Bézout
   solutions, existential and density reformulations of Treil's and Suárez's properties,
   Schwarz-symmetry preservation under unit inversion, unit equivalence between
   $H^\infty_{\mathbb{R}}(B(0, 1))$ and $H^\infty_b(B(0, 1))$, pairwise product-of-signs
   characterization of `Complex.HasConstantSignOnRealZeros`, and generalized real-unit-Bézout
   constant-sign necessity requiring only Schwarz symmetry of $f_1$ and the unit $g_1$.
2. **Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples**:
   explicit bounded
   unit-Bézout base cases $(1, z)$ and $(z, 1)$ (with non-unit $z$) in both $H^\infty_b(B(0, 1))$
   and $H^\infty_{\mathbb{R}}(B(0, 1))$, sharpness of $\delta > 0$ via $(z, z^2)$ with
   $\mathrm{coronaPairInf}(z, z^2) = 0$, density base cases $(z, 0)$ and $(z, z^2)$ in the
   closure of invertible pairs, and sharpness of `Complex.HasConstantSignOnRealZeros` via the
   normalized real-symmetric unimodular pair $(\frac{1}{5} z, \frac{1}{5}(4z^2 - 1))$.
3. **Canonical megatheorems and unconditional corollaries**: Treil's 1992 stable-rank theorem
   (`Complex.treil_stableRank_ball`), Suárez's 1996 topological-stable-rank theorem
   (`Complex.suarez_topStableRank_ball`), and Wick's 2006 real stabilization theorem
   (`Complex.wick_realStabilization_ball`), together with their unconditional
   `@[megatheorem_corollary]` consequences including $\mathrm{bsr}(H^\infty_b(B(0, 1))) = 1$,
   norm-density and $\varepsilon$-approximation by invertible pairs, unnormalized real and complex
   unit-Bézout stabilization, and the complete reducibility criterion in
   $H^\infty_{\mathbb{R}}(B(0, 1))$.

## Main declarations

- `Ring.HasBoundedUnitBezoutSolution.mono`,
  `Ring.HasBoundedUnitBezoutSolution.isInvertiblePair`,
  `Complex.treilStableRankTheorem_iff_exists`,
  `Complex.suarezTopStableRankTheorem_iff_dense_isInvertiblePair`,
  `Complex.isSchwarzSymmetric_inv`, `Complex.isUnit_hInftyRealSubalg_iff`,
  `Complex.hasConstantSignOnRealZeros_iff_mul_pos`,
  `Complex.hasConstantSignOnRealZeros_of_real_unit_bezout`: proved under standard Lean axioms,
  structural completions.
- `Complex.hasBoundedUnitBezoutSolution_one_hInftyCoord`,
  `Complex.hasBoundedUnitBezoutSolution_hInftyCoord_one`,
  `Complex.not_hasBoundedUnitBezoutSolution_hInftyCoord_sq`,
  `Complex.mem_closure_isInvertiblePair_hInftyCoord_zero`,
  `Complex.mem_closure_isInvertiblePair_hInftyCoord_sq`,
  `Complex.hasBoundedUnitBezoutSolution_one_hInftyRealCoord`,
  `Complex.hasBoundedUnitBezoutSolution_hInftyRealCoord_one`,
  `Complex.hasConstantSignOnApproxRealZeros_one_hInftyRealCoord`,
  `Complex.hasConstantSignOnApproxRealZeros_hInftyRealCoord_one`,
  `Complex.not_hasBoundedUnitBezoutSolution_normalized_hInftyRealCoord_fourSqSubOne`,
  `Complex.not_isReduciblePair_hInftyRealCoord_halfOneSubSq`: proved under standard Lean axioms,
  base-case witnesses and hypothesis-sharpness counterexamples.
- `Complex.treil_stableRank_ball`, `Complex.suarez_topStableRank_ball`,
  `Complex.wick_realStabilization_ball`: canonical megatheorems.
- `Complex.treilStableRankTheorem`, `Complex.exists_isUnit_bezout_ball`,
  `Complex.isReduciblePair_of_coronaPairInf_ge`,
  `Complex.isReduciblePair_symm_of_coronaPairInf_ge`,
  `Complex.hasBassStableRankOne_hInftyBanachAlg_ball`,
  `Complex.suarezTopStableRankTheorem`,
  `Complex.dense_isInvertiblePair_hInftyBanachAlg_ball`,
  `Complex.exists_isInvertiblePair_dist_lt_ball`,
  `Complex.exists_isInvertiblePair_norm_sub_lt_ball`,
  `Complex.wickRealStabilizationTheorem`,
  `Complex.exists_isUnit_bezout_hInftyRealSubalg`,
  `Complex.isReduciblePair_hInftyRealSubalg_iff_exists_hasConstantSignOnApproxRealZeros`,
  `Complex.isReduciblePair_hInftyRealSubalg_iff`: unconditional `@[megatheorem_corollary]`
  consequences.
-/

public section

open Set Metric BoundedContinuousFunction
open scoped ComplexConjugate

/-! ### Section 1: Under standard Lean axioms, structural completions -/

namespace Ring

/-- Monotonicity of `HasBoundedUnitBezoutSolution` in the norm bound $C$. -/
theorem HasBoundedUnitBezoutSolution.mono {A : Type*} [NormedCommRing A] {C C' : ℝ} {f₁ f₂ : A}
    (h : HasBoundedUnitBezoutSolution C f₁ f₂) (hCC' : C ≤ C') :
    HasBoundedUnitBezoutSolution C' f₁ f₂ := by
  rcases h with ⟨g₁, g₂, hg₁, hgi, hg₂, hbez⟩
  exact ⟨g₁, g₂, hg₁.trans hCC', hgi.trans hCC', hg₂.trans hCC', hbez⟩

/-- Every pair admitting a bounded unit-Bézout solution is an invertible pair. -/
theorem HasBoundedUnitBezoutSolution.isInvertiblePair {A : Type*} [NormedCommRing A] {C : ℝ}
    {f₁ f₂ : A} (h : HasBoundedUnitBezoutSolution C f₁ f₂) :
    IsInvertiblePair f₁ f₂ :=
  h.isReduciblePair.isInvertiblePair

end Ring

namespace Complex

open Ring

section StandardAxiomsCompletions

/-- Unfactored existential characterization of `TreilStableRankTheorem`. -/
theorem treilStableRankTheorem_iff_exists :
    TreilStableRankTheorem ↔
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1),
          ‖f₁‖ ≤ 1 → ‖f₂‖ ≤ 1 → coronaPairInf f₁ f₂ = δ →
          ∃ (g₁ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) (g₂ : HInftyBanachAlg (ball (0 : ℂ) 1)),
            ‖(g₁ : HInftyBanachAlg (ball (0 : ℂ) 1))‖ ≤ C ∧
              ‖((g₁⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
                HInftyBanachAlg (ball (0 : ℂ) 1))‖ ≤ C ∧
              ‖g₂‖ ≤ C ∧ f₁ * (g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)) + f₂ * g₂ = 1 := by
  simp only [treilStableRankTheorem_iff, hasBoundedUnitBezoutSolution_iff]

/-- Equivalence between `SuarezTopStableRankTheorem` and norm density of invertible pairs in
$H^\infty_b(B(0, 1)) \times H^\infty_b(B(0, 1))$. -/
theorem suarezTopStableRankTheorem_iff_dense_isInvertiblePair :
    SuarezTopStableRankTheorem ↔
      Dense {p : HInftyBanachAlg (ball (0 : ℂ) 1) × HInftyBanachAlg (ball (0 : ℂ) 1) |
        IsInvertiblePair p.1 p.2} := by
  rw [suarezTopStableRankTheorem_iff, hasTopStableRankTwo_iff,
    and_iff_right not_dense_isUnit_hInftyBanachAlg_ball]

/-- The inverse of a Schwarz-symmetric unit in $H^\infty_b(B(0, 1))$ is Schwarz-symmetric. -/
theorem isSchwarzSymmetric_inv (u : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ)
    (hu : IsSchwarzSymmetric (u : HInftyBanachAlg (ball (0 : ℂ) 1))) :
    IsSchwarzSymmetric ((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
      HInftyBanachAlg (ball (0 : ℂ) 1)) := by
  rw [isSchwarzSymmetric_iff] at hu ⊢
  have hmul_r :
      (u : HInftyBanachAlg (ball (0 : ℂ) 1)) *
        schwarzSymmHInfty ((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
          HInftyBanachAlg (ball (0 : ℂ) 1)) = 1 := by
    have hmap := congrArg schwarzSymmHInfty u.mul_inv
    rwa [map_mul, map_one, hu] at hmap
  exact (left_inv_eq_right_inv u.inv_mul hmul_r).symm

/-- Equivalence of invertibility in $H^\infty_{\mathbb{R}}(B(0, 1))$ and in
$H^\infty_b(B(0, 1))$. -/
@[simp, grind =]
theorem isUnit_hInftyRealSubalg_iff (f : HInftyRealSubalg) :
    IsUnit f ↔ IsUnit f.1 := by
  refine ⟨fun hu ↦ hu.map HInftyRealSubalg.val.toMonoidHom, fun ⟨u, hu⟩ ↦ ?_⟩
  have hu_symm : IsSchwarzSymmetric (u : HInftyBanachAlg (ball (0 : ℂ) 1)) := hu ▸ f.2
  let v : HInftyRealSubalg :=
    ⟨((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) : HInftyBanachAlg (ball (0 : ℂ) 1)),
      isSchwarzSymmetric_inv u hu_symm⟩
  refine ⟨⟨f, v, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · change f.1 * ((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
      HInftyBanachAlg (ball (0 : ℂ) 1)) = 1
    rw [← hu]
    exact u.mul_inv
  · change ((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
      HInftyBanachAlg (ball (0 : ℂ) 1)) * f.1 = 1
    rw [← hu]
    exact u.inv_mul

/-- Pairwise product-of-signs characterization of `HasConstantSignOnRealZeros`. -/
theorem hasConstantSignOnRealZeros_iff_mul_pos {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    HasConstantSignOnRealZeros f₁ f₂ ↔
      ∀ x₁ : ℝ, (hx₁ : x₁ ∈ Ioo (-1 : ℝ) 1) →
      ∀ x₂ : ℝ, (hx₂ : x₂ ∈ Ioo (-1 : ℝ) 1) →
        f₂.1 ⟨(x₁ : ℂ), ofReal_mem_ball_of_mem_Ioo hx₁⟩ = 0 →
        f₂.1 ⟨(x₂ : ℂ), ofReal_mem_ball_of_mem_Ioo hx₂⟩ = 0 →
        0 < (f₁.1 ⟨(x₁ : ℂ), ofReal_mem_ball_of_mem_Ioo hx₁⟩).re *
          (f₁.1 ⟨(x₂ : ℂ), ofReal_mem_ball_of_mem_Ioo hx₂⟩).re := by
  refine ⟨fun h x₁ hx₁ x₂ hx₂ hz₁ hz₂ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hpos | hneg
    · exact mul_pos (hpos x₁ hx₁ hz₁) (hpos x₂ hx₂ hz₂)
    · exact mul_pos_of_neg_of_neg (hneg x₁ hx₁ hz₁) (hneg x₂ hx₂ hz₂)
  · by_cases hex : ∃ (x₀ : ℝ) (hx₀ : x₀ ∈ Ioo (-1 : ℝ) 1),
        f₂.1 ⟨(x₀ : ℂ), ofReal_mem_ball_of_mem_Ioo hx₀⟩ = 0
    · rcases hex with ⟨x₀, hx₀, hz₀⟩
      have hsq : 0 < (f₁.1 ⟨(x₀ : ℂ), ofReal_mem_ball_of_mem_Ioo hx₀⟩).re *
          (f₁.1 ⟨(x₀ : ℂ), ofReal_mem_ball_of_mem_Ioo hx₀⟩).re :=
        h x₀ hx₀ x₀ hx₀ hz₀ hz₀
      have hne : (f₁.1 ⟨(x₀ : ℂ), ofReal_mem_ball_of_mem_Ioo hx₀⟩).re ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hsq
        linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr fun x hx hzx ↦ by nlinarith [h x₀ hx₀ x hx hz₀ hzx]
      · exact Or.inl fun x hx hzx ↦ by nlinarith [h x₀ hx₀ x hx hz₀ hzx]
    · push Not at hex
      exact Or.inl fun x hx hzx ↦ False.elim (hex x hx hzx)

/-- **Generalized unconditional constant-sign necessity for real unit-Bézout solutions**: if
$f_1, f_2 \in H^\infty_b(B(0, 1))$ with $f_1$ Schwarz-symmetric satisfy $f_1 g_1 + f_2 g_2 = 1$
for a Schwarz-symmetric unit $g_1 \in (H^\infty_b(B(0, 1)))^\times$ and any
$g_2 \in H^\infty_b(B(0, 1))$, then $f_1$ has constant sign on the real zeros of $f_2$ in
$(-1, 1)$. -/
theorem hasConstantSignOnRealZeros_of_real_unit_bezout
    {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf₁ : IsSchwarzSymmetric f₁)
    {g₁ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ} {g₂ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hg₁ : IsSchwarzSymmetric (g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)))
    (hbez : f₁ * (g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)) + f₂ * g₂ = 1) :
    HasConstantSignOnRealZeros f₁ f₂ := by
  let φ : ℝ → ℝ := fun x ↦ (bcfZeroExtend (g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)).1 (x : ℂ)).re
  have hφ_cont : ContinuousOn φ (Ioo (-1 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn
      ((g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)).2.continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun _ hx ↦ ofReal_mem_ball_of_mem_Ioo hx)
  have hφ_ne : ∀ x ∈ Ioo (-1 : ℝ) 1, φ x ≠ 0 := by
    intro x hx h0
    have hxu : (x : ℂ) ∈ ball (0 : ℂ) 1 := ofReal_mem_ball_of_mem_Ioo hx
    have hre : ((g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)).1 ⟨(x : ℂ), hxu⟩).re = 0 := by
      simpa only [φ, bcfZeroExtend_of_mem _ hxu] using h0
    have him : ((g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)).1 ⟨(x : ℂ), hxu⟩).im = 0 :=
      isSchwarzSymmetric_iff_forall_Ioo_im_eq_zero.mp hg₁ x hx
    have hc0 : (g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)).1 ⟨(x : ℂ), hxu⟩ = 0 :=
      Complex.ext hre him
    have hmul1 : ((g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)) *
        ((g₁⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
          HInftyBanachAlg (ball (0 : ℂ) 1))).1 ⟨(x : ℂ), hxu⟩ = 1 := by
      rw [Units.mul_inv]; rfl
    have hmul0 : ((g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)) *
        ((g₁⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
          HInftyBanachAlg (ball (0 : ℂ) 1))).1 ⟨(x : ℂ), hxu⟩ = 0 := by
      change (g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)).1 ⟨(x : ℂ), hxu⟩ *
        ((g₁⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
          HInftyBanachAlg (ball (0 : ℂ) 1)).1 ⟨(x : ℂ), hxu⟩ = 0
      rw [hc0, zero_mul]
    exact one_ne_zero (hmul1.symm.trans hmul0)
  have hpre : IsPreconnected (φ '' Ioo (-1 : ℝ) 1) := isPreconnected_Ioo.image φ hφ_cont
  have hφ_same_sign : ∀ x₁ ∈ Ioo (-1 : ℝ) 1, ∀ x₂ ∈ Ioo (-1 : ℝ) 1, 0 < φ x₁ * φ x₂ := by
    intro x₁ hx₁ x₂ hx₂
    rcases lt_or_gt_of_ne (hφ_ne x₁ hx₁) with h1_neg | h1_pos
    · rcases lt_or_gt_of_ne (hφ_ne x₂ hx₂) with h2_neg | h2_pos
      · exact mul_pos_of_neg_of_neg h1_neg h2_neg
      · exfalso
        rcases hpre.Icc_subset ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ ⟨h1_neg.le, h2_pos.le⟩ with
          ⟨y, hy, hy0⟩
        exact hφ_ne y hy hy0
    · rcases lt_or_gt_of_ne (hφ_ne x₂ hx₂) with h2_neg | h2_pos
      · exfalso
        rcases hpre.Icc_subset ⟨x₂, hx₂, rfl⟩ ⟨x₁, hx₁, rfl⟩ ⟨h2_neg.le, h1_pos.le⟩ with
          ⟨y, hy, hy0⟩
        exact hφ_ne y hy hy0
      · exact mul_pos h1_pos h2_pos
  rw [hasConstantSignOnRealZeros_iff_mul_pos]
  intro x₁ hx₁ x₂ hx₂ hz₁ hz₂
  have hrel : ∀ (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1),
      f₂.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ = 0 →
      (f₁.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re * φ x = 1 := by
    intro x hx hzx
    have hxu : (x : ℂ) ∈ ball (0 : ℂ) 1 := ofReal_mem_ball_of_mem_Ioo hx
    have h1 : (f₁ * (g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)) + f₂ * g₂).1 ⟨(x : ℂ), hxu⟩ = 1 := by
      rw [hbez]; rfl
    have hadd : (f₁ * (g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)) + f₂ * g₂).1 ⟨(x : ℂ), hxu⟩ =
        f₁.1 ⟨(x : ℂ), hxu⟩ * (g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)).1 ⟨(x : ℂ), hxu⟩ +
          f₂.1 ⟨(x : ℂ), hxu⟩ * g₂.1 ⟨(x : ℂ), hxu⟩ := rfl
    rw [hadd, hzx, zero_mul, add_zero] at h1
    have h1_re := congrArg Complex.re h1
    rw [Complex.mul_re, Complex.one_re,
      isSchwarzSymmetric_iff_forall_Ioo_im_eq_zero.mp hf₁ x hx,
      isSchwarzSymmetric_iff_forall_Ioo_im_eq_zero.mp hg₁ x hx, mul_zero, sub_zero] at h1_re
    simpa only [φ, bcfZeroExtend_of_mem _ hxu] using h1_re
  nlinarith [hrel x₁ hx₁ hz₁, hrel x₂ hx₂ hz₂, hφ_same_sign x₁ hx₁ x₂ hx₂]

end StandardAxiomsCompletions

/-! ### Section 2: Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness
counterexamples -/

section BaseCasesAndSharpness

/-- Symmetry of `Complex.coronaPairInf` in its two arguments. -/
theorem coronaPairInf_comm (f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    coronaPairInf f₁ f₂ = coronaPairInf f₂ f₁ := by
  simp only [coronaPairInf_def, add_comm]

/-- Exact corona infimum of the pair $(1, z)$ on $B(0, 1)$. -/
theorem coronaPairInf_one_hInftyCoord :
    coronaPairInf (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) hInftyCoord = 1 := by
  apply le_antisymm
  · refine (coronaPairInf_le_apply 1 hInftyCoord ⟨0, mem_ball_self zero_lt_one⟩).trans_eq ?_
    simp [coe_hInftyCoord_apply]
  · refine le_coronaPairInf_iff.mpr fun z ↦ ?_
    have h1 : ‖(1 : HInftyBanachAlg (ball (0 : ℂ) 1)).1 z‖ = 1 := by simp
    linarith [norm_nonneg (hInftyCoord.1 z)]

/-- Exact corona infimum of the pair $(z, 1)$ on $B(0, 1)$. -/
theorem coronaPairInf_hInftyCoord_one :
    coronaPairInf hInftyCoord (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) = 1 := by
  rw [coronaPairInf_comm, coronaPairInf_one_hInftyCoord]

/-- The coordinate element $z \in H^\infty_b(B(0, 1))$ is not a unit (it vanishes at $0$). -/
theorem not_isUnit_hInftyCoord : ¬ IsUnit hInftyCoord := by
  rintro ⟨u, hu⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have h1 : (hInftyCoord * ((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
      HInftyBanachAlg (ball (0 : ℂ) 1))).1 ⟨0, h0⟩ = 1 := by
    rw [← hu, Units.mul_inv]; rfl
  have h2 : (hInftyCoord * ((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
      HInftyBanachAlg (ball (0 : ℂ) 1))).1 ⟨0, h0⟩ = 0 := by
    change hInftyCoord.1 ⟨0, h0⟩ *
      ((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
        HInftyBanachAlg (ball (0 : ℂ) 1)).1 ⟨0, h0⟩ = 0
    rw [coe_hInftyCoord_apply, zero_mul]
  exact one_ne_zero (h1.symm.trans h2)

/-- **Treil base case 1 (under standard Lean axioms)**: the unit-ball pair $(1, z)$ satisfies
$\mathrm{coronaPairInf}(1, z) = 1$ and admits a bounded unit-Bézout solution with bound $1$ via
$(g_1, g_2) = (1, 0)$. -/
theorem hasBoundedUnitBezoutSolution_one_hInftyCoord :
    HasBoundedUnitBezoutSolution 1 (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) hInftyCoord := by
  refine ⟨1, 0, ?_, ?_, ?_, ?_⟩
  · simpa only [Units.val_one] using norm_one_hInftyBanachAlg_ball.le
  · simpa only [inv_one, Units.val_one] using norm_one_hInftyBanachAlg_ball.le
  · simp
  · simp

/-- **Treil base case 2 (under standard Lean axioms)**: the unit-ball pair $(z, 1)$ has non-unit
first coordinate
`hInftyCoord` and $\mathrm{coronaPairInf}(z, 1) = 1$, and admits a bounded unit-Bézout solution
with bound $2$ via $(g_1, g_2) = (1, 1 - z)$. -/
theorem hasBoundedUnitBezoutSolution_hInftyCoord_one :
    HasBoundedUnitBezoutSolution 2 hInftyCoord (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) := by
  refine ⟨1, 1 - hInftyCoord, ?_, ?_, ?_, ?_⟩
  · rw [Units.val_one, norm_one_hInftyBanachAlg_ball]; norm_num
  · rw [inv_one, Units.val_one, norm_one_hInftyBanachAlg_ball]; norm_num
  · calc ‖(1 : HInftyBanachAlg (ball (0 : ℂ) 1)) - hInftyCoord‖
        ≤ ‖(1 : HInftyBanachAlg (ball (0 : ℂ) 1))‖ + ‖hInftyCoord‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one_hInftyBanachAlg_ball, norm_hInftyCoord]; norm_num
  · rw [Units.val_one]; ring

/-- Norm bound $\|z^2\| \le 1$ in $H^\infty_b(B(0, 1))$. -/
theorem norm_hInftyCoord_sq_le : ‖hInftyCoord ^ 2‖ ≤ 1 := by
  rw [sq]
  exact (norm_mul_le hInftyCoord hInftyCoord).trans (by rw [norm_hInftyCoord]; norm_num)

/-- The pair $(z, z^2)$ in the closed unit ball of $H^\infty_b(B(0, 1))$ has zero corona infimum. -/
theorem coronaPairInf_hInftyCoord_sq :
    coronaPairInf hInftyCoord (hInftyCoord ^ 2) = 0 := by
  apply le_antisymm
  · refine (coronaPairInf_le_apply hInftyCoord (hInftyCoord ^ 2)
      ⟨0, mem_ball_self zero_lt_one⟩).trans_eq ?_
    simp [coe_hInftyCoord_apply]
  · exact coronaPairInf_nonneg _ _

/-- **Treil sharpness counterexample (standard Lean axioms, dropping $\delta > 0$)**: the
unit-ball pair
$(z, z^2)$ satisfies $\|z\| \le 1$, $\|z^2\| \le 1$, and $\mathrm{coronaPairInf}(z, z^2) = 0$,
yet admits no bounded unit-Bézout solution for any bound $C \in \mathbb{R}$. -/
theorem not_hasBoundedUnitBezoutSolution_hInftyCoord_sq (C : ℝ) :
    ¬ HasBoundedUnitBezoutSolution C hInftyCoord (hInftyCoord ^ 2) := fun hsol ↦ by
  have hpos := coronaPairInf_pos_of_isInvertiblePair hsol.isInvertiblePair
  linarith [coronaPairInf_hInftyCoord_sq]

/-- **Suárez base case 1 (under standard Lean axioms)**: the non-invertible pair $(z, 0)$ lies in
the norm closure
of invertible pairs in $H^\infty_b(B(0, 1))^2$, approximated by $(z, (\varepsilon/2) \cdot 1)$. -/
theorem mem_closure_isInvertiblePair_hInftyCoord_zero :
    (hInftyCoord, (0 : HInftyBanachAlg (ball (0 : ℂ) 1))) ∈
      closure {p : HInftyBanachAlg (ball (0 : ℂ) 1) × HInftyBanachAlg (ball (0 : ℂ) 1) |
        IsInvertiblePair p.1 p.2} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let c : ℝ := ε / 2
  have hc_pos : 0 < c := half_pos hε
  refine ⟨(hInftyCoord, c • (1 : HInftyBanachAlg (ball (0 : ℂ) 1))), ?_, ?_⟩
  · refine ⟨0, c⁻¹ • (1 : HInftyBanachAlg (ball (0 : ℂ) 1)), ?_⟩
    rw [mul_zero, zero_add, smul_mul_smul_comm, mul_inv_cancel₀ hc_pos.ne', one_mul, one_smul]
  · rw [Prod.dist_eq, dist_self, dist_zero_left, norm_smul, Real.norm_of_nonneg hc_pos.le,
      norm_one_hInftyBanachAlg_ball, mul_one]
    exact max_lt hε (half_lt_self hε)

/-- **Suárez base case 2 (under standard Lean axioms)**: the non-invertible pair $(z, z^2)$ lies
in the norm closure
of invertible pairs in $H^\infty_b(B(0, 1))^2$, approximated by
$(z, z^2 + (\varepsilon/2) \cdot 1)$. -/
theorem mem_closure_isInvertiblePair_hInftyCoord_sq :
    (hInftyCoord, hInftyCoord ^ 2) ∈
      closure {p : HInftyBanachAlg (ball (0 : ℂ) 1) × HInftyBanachAlg (ball (0 : ℂ) 1) |
        IsInvertiblePair p.1 p.2} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let c : ℝ := ε / 2
  have hc_pos : 0 < c := half_pos hε
  refine ⟨(hInftyCoord, hInftyCoord ^ 2 + c • (1 : HInftyBanachAlg (ball (0 : ℂ) 1))), ?_, ?_⟩
  · refine ⟨-(c⁻¹ • hInftyCoord), c⁻¹ • (1 : HInftyBanachAlg (ball (0 : ℂ) 1)), ?_⟩
    have hmul : hInftyCoord * -(c⁻¹ • hInftyCoord) +
        (hInftyCoord ^ 2 + c • (1 : HInftyBanachAlg (ball (0 : ℂ) 1))) *
          (c⁻¹ • (1 : HInftyBanachAlg (ball (0 : ℂ) 1))) =
        (c * c⁻¹) • (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) := by
      rw [mul_neg, mul_smul_comm, add_mul, mul_smul_comm, mul_one, ← sq, smul_mul_smul_comm,
        one_mul, neg_add_cancel_left]
    rw [hmul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  · rw [Prod.dist_eq, dist_self, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hc_pos.le, norm_one_hInftyBanachAlg_ball, mul_one]
    exact max_lt hε (half_lt_self hε)

/-- The unit element $1 \in H^\infty_{\mathbb{R}}(B(0, 1))$ has norm $1$. -/
theorem norm_one_hInftyRealSubalg : ‖(1 : HInftyRealSubalg)‖ = 1 :=
  norm_one_hInftyBanachAlg_ball

/-- The real coordinate element $z \in H^\infty_{\mathbb{R}}(B(0, 1))$ has norm $1$. -/
theorem norm_hInftyRealCoord : ‖hInftyRealCoord‖ = 1 :=
  norm_hInftyCoord

/-- The real coordinate element $z \in H^\infty_{\mathbb{R}}(B(0, 1))$ is not a unit. -/
theorem not_isUnit_hInftyRealCoord : ¬ IsUnit hInftyRealCoord := by
  rw [isUnit_hInftyRealSubalg_iff]
  exact not_isUnit_hInftyCoord

/-- The pair $(z, 1)$ vacuously satisfies `HasConstantSignOnRealZeros` because $1$ has no zeros. -/
theorem hasConstantSignOnRealZeros_hInftyRealCoord_one :
    HasConstantSignOnRealZeros hInftyRealCoord.1 (1 : HInftyRealSubalg).1 :=
  Or.inl fun _ _ h0 ↦ absurd h0 one_ne_zero

/-- **Wick base case 1 (under standard Lean axioms)**: the real-symmetric unit-ball pair $(1, z)$
in
$H^\infty_{\mathbb{R}}(B(0, 1))$ satisfies $\mathrm{coronaPairInf}(1, z) = 1$ and constant sign on
real zeros, and admits a bounded unit-Bézout solution with bound $1$ via $(g_1, g_2) = (1, 0)$. -/
theorem hasBoundedUnitBezoutSolution_one_hInftyRealCoord :
    HasBoundedUnitBezoutSolution 1 (1 : HInftyRealSubalg) hInftyRealCoord := by
  refine ⟨1, 0, ?_, ?_, ?_, ?_⟩
  · simpa only [Units.val_one] using norm_one_hInftyRealSubalg.le
  · simpa only [inv_one, Units.val_one] using norm_one_hInftyRealSubalg.le
  · simp
  · simp

/-- **Wick base case 2 (under standard Lean axioms)**: the real-symmetric unit-ball pair $(z, 1)$
in
$H^\infty_{\mathbb{R}}(B(0, 1))$ has non-unit first coordinate, $\mathrm{coronaPairInf}(z, 1) = 1$,
and constant sign on real zeros, and admits a bounded unit-Bézout solution with bound $2$ via
$(g_1, g_2) = (1, 1 - z)$. -/
theorem hasBoundedUnitBezoutSolution_hInftyRealCoord_one :
    HasBoundedUnitBezoutSolution 2 hInftyRealCoord (1 : HInftyRealSubalg) := by
  refine ⟨1, 1 - hInftyRealCoord, ?_, ?_, ?_, ?_⟩
  · rw [Units.val_one, norm_one_hInftyRealSubalg]; norm_num
  · rw [inv_one, Units.val_one, norm_one_hInftyRealSubalg]; norm_num
  · calc ‖(1 : HInftyRealSubalg) - hInftyRealCoord‖
        ≤ ‖(1 : HInftyRealSubalg)‖ + ‖hInftyRealCoord‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one_hInftyRealSubalg, norm_hInftyRealCoord]; norm_num
  · rw [Units.val_one]; ring

/-- Norm upper bound $\|4 z^2 - 1\| \le 5$ in $H^\infty_{\mathbb{R}}(B(0, 1))$. -/
theorem norm_hInftyRealFourSqSubOne_le : ‖hInftyRealFourSqSubOne‖ ≤ 5 := by
  refine (BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 5)).mpr fun z ↦ ?_
  change ‖hInftyRealFourSqSubOne.1.1 z‖ ≤ 5
  rw [coe_hInftyRealFourSqSubOne_apply]
  have hz : ‖z.1‖ ≤ 1 := (mem_ball_zero_iff.mp z.2).le
  calc ‖(4 : ℂ) * z.1 ^ 2 - 1‖
      ≤ ‖(4 : ℂ) * z.1 ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 4 * ‖z.1‖ ^ 2 + 1 := by rw [norm_mul, norm_pow, norm_one]; norm_num
    _ ≤ 4 * 1 ^ 2 + 1 := by nlinarith [norm_nonneg z.1]
    _ = 5 := by norm_num

/-- Positive real scaling preserves `HasConstantSignOnRealZeros` bidirectionally. -/
theorem hasConstantSignOnRealZeros_smul_pos_iff {c : ℝ} (hc : 0 < c)
    {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    HasConstantSignOnRealZeros (c • f₁) (c • f₂) ↔ HasConstantSignOnRealZeros f₁ f₂ := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hpt : ∀ (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ball (0 : ℂ) 1),
      (c • f).1 z = (c : ℂ) * f.1 z := fun f z ↦ by
    change (c • f.1) z = (c : ℂ) * f.1 z
    rw [smul_apply, Complex.real_smul]
  have hzero : ∀ (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1),
      (c • f₂).1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ = 0 ↔
        f₂.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ = 0 := fun x hx ↦ by
    rw [hpt, mul_eq_zero, or_iff_right hc_ne]
  have hre : ∀ (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1),
      ((c • f₁).1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re =
        c * (f₁.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re := fun x hx ↦ by
    rw [hpt, Complex.re_ofReal_mul]
  rw [hasConstantSignOnRealZeros_iff_mul_pos, hasConstantSignOnRealZeros_iff_mul_pos]
  refine ⟨fun h x₁ hx₁ x₂ hx₂ hz₁ hz₂ ↦ ?_, fun h x₁ hx₁ x₂ hx₂ hz₁ hz₂ ↦ ?_⟩
  · have h1 := h x₁ hx₁ x₂ hx₂ ((hzero x₁ hx₁).mpr hz₁) ((hzero x₂ hx₂).mpr hz₂)
    rw [hre x₁ hx₁, hre x₂ hx₂] at h1
    nlinarith [mul_pos hc hc]
  · rw [hre x₁ hx₁, hre x₂ hx₂]
    have h1 := h x₁ hx₁ x₂ hx₂ ((hzero x₁ hx₁).mp hz₁) ((hzero x₂ hx₂).mp hz₂)
    nlinarith [mul_pos hc hc]

/-- Unit-ball norm bound for $\frac{1}{5} z \in H^\infty_{\mathbb{R}}(B(0, 1))$. -/
theorem norm_fifth_hInftyRealCoord_le :
    ‖(1 / 5 : ℝ) • hInftyRealCoord‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_hInftyRealCoord]
  norm_num

/-- Unit-ball norm bound for $\frac{1}{5} (4 z^2 - 1) \in H^\infty_{\mathbb{R}}(B(0, 1))$. -/
theorem norm_fifth_hInftyRealFourSqSubOne_le :
    ‖(1 / 5 : ℝ) • hInftyRealFourSqSubOne‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_hInftyRealFourSqSubOne_le]

/-- Strict positivity of $\mathrm{coronaPairInf}(\frac{1}{5} z, \frac{1}{5}(4 z^2 - 1))$. -/
theorem coronaPairInf_pos_fifth_hInftyRealCoord_fourSqSubOne :
    0 < coronaPairInf ((1 / 5 : ℝ) • hInftyRealCoord).1
      ((1 / 5 : ℝ) • hInftyRealFourSqSubOne).1 := by
  change 0 < coronaPairInf ((1 / 5 : ℝ) • hInftyRealCoord.1)
    ((1 / 5 : ℝ) • hInftyRealFourSqSubOne.1)
  rw [coronaPairInf_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)]
  have hinv := isInvertiblePair_hInftyRealSubalg_iff.mp
    isInvertiblePair_hInftyRealCoord_fourSqSubOne
  exact mul_pos (by norm_num) (coronaPairInf_pos_of_isInvertiblePair hinv)

/-- The normalized real-symmetric unimodular pair $(\frac{1}{5} z, \frac{1}{5}(4 z^2 - 1))$ fails
`HasConstantSignOnRealZeros`. -/
theorem not_hasConstantSignOnRealZeros_fifth_hInftyRealCoord_fourSqSubOne :
    ¬ HasConstantSignOnRealZeros ((1 / 5 : ℝ) • hInftyRealCoord).1
      ((1 / 5 : ℝ) • hInftyRealFourSqSubOne).1 := fun hsign ↦
  not_hasConstantSignOnRealZeros_hInftyRealCoord_fourSqSubOne <|
    (hasConstantSignOnRealZeros_smul_pos_iff (by norm_num : (0 : ℝ) < 1 / 5)).mp hsign

/-- **Wick sharpness counterexample 1 (standard Lean axioms, interior real-zero sign change)**:
the
real-symmetric pair $(\frac{1}{5} z, \frac{1}{5}(4 z^2 - 1)) \in H^\infty_{\mathbb{R}}(B(0, 1))^2$
lies in the closed unit ball (`norm_fifth_hInftyRealCoord_le`,
`norm_fifth_hInftyRealFourSqSubOne_le`) and satisfies strictly positive corona infimum
(`coronaPairInf_pos_fifth_hInftyRealCoord_fourSqSubOne`), yet fails `HasConstantSignOnRealZeros`
(and hence fails `HasConstantSignOnApproxRealZeros ε` for every $\varepsilon > 0$) and admits no
bounded unit-Bézout solution in $H^\infty_{\mathbb{R}}(B(0, 1))$ for any $C \in \mathbb{R}$. -/
theorem not_hasBoundedUnitBezoutSolution_normalized_hInftyRealCoord_fourSqSubOne (C : ℝ) :
    ¬ HasBoundedUnitBezoutSolution C
      ((1 / 5 : ℝ) • hInftyRealCoord) ((1 / 5 : ℝ) • hInftyRealFourSqSubOne) := fun hsol ↦
  not_hasConstantSignOnRealZeros_fifth_hInftyRealCoord_fourSqSubOne
    hsol.isReduciblePair.hasConstantSignOnRealZeros

/-- The unit-ball real-symmetric pair $(1, z)$ satisfies `HasConstantSignOnApproxRealZeros ε`
for every $\varepsilon \in \mathbb{R}$. -/
theorem hasConstantSignOnApproxRealZeros_one_hInftyRealCoord (ε : ℝ) :
    HasConstantSignOnApproxRealZeros ε (1 : HInftyRealSubalg).1 hInftyRealCoord.1 :=
  Or.inl fun _ _ _ ↦ by simp

/-- The unit-ball real-symmetric pair $(z, 1)$ satisfies `HasConstantSignOnApproxRealZeros 1`. -/
theorem hasConstantSignOnApproxRealZeros_hInftyRealCoord_one :
    HasConstantSignOnApproxRealZeros 1 hInftyRealCoord.1 (1 : HInftyRealSubalg).1 :=
  Or.inl fun _ _ hlt ↦ by simp at hlt

/-- **Wick sharpness counterexample 2 (standard Lean axioms, boundary real zeros at $\pm 1$)**:
the
real-symmetric pair $(z, \frac{1 - z^2}{2}) \in H^\infty_{\mathbb{R}}(B(0, 1))^2$ satisfies
interior `HasConstantSignOnRealZeros` vacuously (as $(1 - x^2)/2 > 0$ on $(-1, 1)$), yet fails
`HasConstantSignOnApproxRealZeros ε` for every $\varepsilon > 0$ (near $x = \pm 1$) and is
therefore not reducible and admits no real bounded unit-Bézout solution for any $C \in \mathbb{R}$.
-/
theorem not_isReduciblePair_hInftyRealCoord_halfOneSubSq :
    let f₂ : HInftyRealSubalg := (1 / 2 : ℝ) • (1 - hInftyRealCoord ^ 2)
    HasConstantSignOnRealZeros hInftyRealCoord.1 f₂.1 ∧
      (∀ ε : ℝ, 0 < ε → ¬ HasConstantSignOnApproxRealZeros ε hInftyRealCoord.1 f₂.1) ∧
      ¬ IsReduciblePair hInftyRealCoord f₂ := by
  dsimp only
  set f₂ : HInftyRealSubalg := (1 / 2 : ℝ) • (1 - hInftyRealCoord ^ 2)
  have hf₂_eval : ∀ z : ball (0 : ℂ) 1, f₂.1.1 z = ((1 / 2 : ℝ) : ℂ) * (1 - z.1 ^ 2) := fun z ↦ by
    change (1 / 2 : ℝ) • (1 - z.1 ^ 2) = ((1 / 2 : ℝ) : ℂ) * (1 - z.1 ^ 2)
    simp [Complex.real_smul]
  have hf₂_real : ∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
      f₂.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ = (((1 - x ^ 2) / 2 : ℝ) : ℂ) := by
    intro x hx; rw [hf₂_eval]; push_cast; ring
  have hvac : HasConstantSignOnRealZeros hInftyRealCoord.1 f₂.1 := Or.inl fun x hx hz0 ↦ by
    rw [hf₂_real x hx, Complex.ofReal_eq_zero] at hz0
    have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    linarith
  have hno_approx : ∀ ε : ℝ, 0 < ε →
      ¬ HasConstantSignOnApproxRealZeros ε hInftyRealCoord.1 f₂.1 := by
    intro ε hε hsign
    let t : ℝ := max (1 / 2) (1 - ε / 2)
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ht_lt : t < 1 := max_lt (by norm_num) (by linarith)
    have htp : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, ht_lt⟩
    have htm : -t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h1mt : 1 - t ≤ ε / 2 := by linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]
    have hsq_pos : 0 < (1 - t ^ 2) / 2 := by nlinarith
    have hsq_lt : (1 - t ^ 2) / 2 < ε := by nlinarith
    have hnorm_p : ‖f₂.1.1 ⟨(t : ℂ), ofReal_mem_ball_of_mem_Ioo htp⟩‖ < ε := by
      rw [hf₂_real t htp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos]; exact hsq_lt
    have hnorm_m : ‖f₂.1.1 ⟨((-t : ℝ) : ℂ), ofReal_mem_ball_of_mem_Ioo htm⟩‖ < ε := by
      rw [hf₂_real (-t) htm, neg_sq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos]
      exact hsq_lt
    rcases hsign with hpos | hneg
    · have h := hpos (-t) htm hnorm_m
      simp only [coe_hInftyRealCoord_apply, Complex.ofReal_re] at h; linarith
    · have h := hneg t htp hnorm_p
      simp only [coe_hInftyRealCoord_apply, Complex.ofReal_re] at h; linarith
  exact ⟨hvac, hno_approx, fun hred ↦
    let ⟨ε, hε, hsign⟩ := hred.exists_hasConstantSignOnApproxRealZeros
    hno_approx ε hε hsign⟩

end BaseCasesAndSharpness

/-! ### Section 3: Canonical megatheorems and unconditional corollaries -/

section MegatheoremsAndCorollaries

private lemma isReduciblePair_of_unit_bezout {A : Type*} [CommRing A] {f₁ f₂ : A} {g₁ : Aˣ}
    {g₂ : A} (hbez : f₁ * (g₁ : A) + f₂ * g₂ = 1) :
    IsReduciblePair f₁ f₂ := by
  refine isReduciblePair_iff.mpr ⟨g₂ * ((g₁⁻¹ : Aˣ) : A), ?_⟩
  have heq : f₁ + g₂ * ((g₁⁻¹ : Aˣ) : A) * f₂ = ((g₁⁻¹ : Aˣ) : A) := by
    calc f₁ + g₂ * ((g₁⁻¹ : Aˣ) : A) * f₂
        = f₁ * ((g₁ : A) * ((g₁⁻¹ : Aˣ) : A)) + g₂ * ((g₁⁻¹ : Aˣ) : A) * f₂ := by
          rw [Units.mul_inv, mul_one]
      _ = (f₁ * (g₁ : A) + f₂ * g₂) * ((g₁⁻¹ : Aˣ) : A) := by ring
      _ = ((g₁⁻¹ : Aˣ) : A) := by rw [hbez, one_mul]
  rw [heq]
  exact g₁⁻¹.isUnit

/-- **Treil's Stable-Rank Theorem.** For every $\delta > 0$, there exists
$C \ge 0$ depending only on $\delta$ such that every pair $f_1, f_2 \in H^\infty_b(B(0, 1))$ with
$\|f_1\| \le 1$, $\|f_2\| \le 1$, and
$\inf_{z \in B(0, 1)} (\|f_1(z)\| + \|f_2(z)\|) = \delta$ admits a unit
$g_1 \in (H^\infty_b(B(0, 1)))^\times$ and $g_2 \in H^\infty_b(B(0, 1))$ with $\|g_1\| \le C$,
$\|g_1^{-1}\| \le C$, $\|g_2\| \le C$, and $f_1 g_1 + f_2 g_2 = 1$.

Reference: S. Treil, *The stable rank of the algebra $H^\infty$ equals 1*, J. Funct. Anal. 109
(1992), 130–154. -/
theorem treil_stableRank_ball {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1),
        ‖f₁‖ ≤ 1 → ‖f₂‖ ≤ 1 → coronaPairInf f₁ f₂ = δ →
        HasBoundedUnitBezoutSolution C f₁ f₂ :=
  treil_stableRank_ball_proved hδ

/-- Unconditional validity of the canonical `TreilStableRankTheorem` predicate. -/
theorem treilStableRankTheorem : TreilStableRankTheorem :=
  fun _ hδ ↦ treil_stableRank_ball hδ

/-- **Unnormalized unit-Bézout stabilization in $H^\infty_b(B(0, 1))$**: any pair
$f_1, f_2 \in H^\infty_b(B(0, 1))$ satisfying $\delta \le \|f_1(z)\| + \|f_2(z)\|$ on $B(0, 1)$
with $\delta > 0$ (without assuming $\|f_j\| \le 1$) admits a unit
$g_1 \in (H^\infty_b(B(0, 1)))^\times$ and $g_2 \in H^\infty_b(B(0, 1))$ with
$f_1 g_1 + f_2 g_2 = 1$. -/
theorem exists_isUnit_bezout_ball {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)} {δ : ℝ}
    (hδ : 0 < δ) (hlow : ∀ z : ball (0 : ℂ) 1, δ ≤ ‖f₁.1 z‖ + ‖f₂.1 z‖) :
    ∃ (g₁ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) (g₂ : HInftyBanachAlg (ball (0 : ℂ) 1)),
      f₁ * (g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)) + f₂ * g₂ = 1 := by
  obtain ⟨h, u, hu⟩ :=
    isReduciblePair_of_coronaPairInf_ge_of_treilStableRankTheorem treilStableRankTheorem hδ hlow
  refine ⟨u⁻¹, h * ((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
      HInftyBanachAlg (ball (0 : ℂ) 1)), ?_⟩
  calc f₁ * ((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) : HInftyBanachAlg (ball (0 : ℂ) 1)) +
        f₂ * (h * ((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
          HInftyBanachAlg (ball (0 : ℂ) 1)))
      = (f₁ + h * f₂) *
          ((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) : HInftyBanachAlg (ball (0 : ℂ) 1)) := by
        ring
    _ = (u : HInftyBanachAlg (ball (0 : ℂ) 1)) *
          ((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) : HInftyBanachAlg (ball (0 : ℂ) 1)) := by
        rw [← hu]
    _ = 1 := Units.mul_inv u

/-- Every pair $f_1, f_2 \in H^\infty_b(B(0, 1))$ uniformly bounded below on $B(0, 1)$ by
$\delta \le \|f_1(z)\| + \|f_2(z)\|$ ($\delta > 0$) is reducible in $H^\infty_b(B(0, 1))$. -/
theorem isReduciblePair_of_coronaPairInf_ge {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)} {δ : ℝ}
    (hδ : 0 < δ) (hlow : ∀ z : ball (0 : ℂ) 1, δ ≤ ‖f₁.1 z‖ + ‖f₂.1 z‖) :
    IsReduciblePair f₁ f₂ :=
  isReduciblePair_of_coronaPairInf_ge_of_treilStableRankTheorem treilStableRankTheorem hδ hlow

/-- Symmetric coordinate reducibility: if $\delta \le \|f_1(z)\| + \|f_2(z)\|$ ($\delta > 0$) on
$B(0, 1)$, then $(f_2, f_1)$ is reducible in $H^\infty_b(B(0, 1))$. -/
theorem isReduciblePair_symm_of_coronaPairInf_ge {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ z : ball (0 : ℂ) 1, δ ≤ ‖f₁.1 z‖ + ‖f₂.1 z‖) :
    IsReduciblePair f₂ f₁ :=
  isReduciblePair_of_coronaPairInf_ge hδ fun z ↦ by rw [add_comm]; exact hlow z

/-- **Bass Stable Rank One of $H^\infty_b(B(0, 1))$**: $\mathrm{bsr}(H^\infty_b(B(0, 1))) = 1$. -/
theorem hasBassStableRankOne_hInftyBanachAlg_ball :
    HasBassStableRankOne (HInftyBanachAlg (ball (0 : ℂ) 1)) :=
  hasBassStableRankOne_hInftyBanachAlg_of_treilStableRankTheorem treilStableRankTheorem

/-- **Suárez's Topological-Stable-Rank Theorem (canonical megatheorem).** The Banach algebra
$H^\infty_b(B(0, 1))$ has topological stable rank two: its group of units is not norm-dense, while
the set of invertible pairs is norm-dense in $H^\infty_b(B(0, 1)) \times H^\infty_b(B(0, 1))$.

Reference: D. Suárez, *Trivial Gleason parts and the topological stable rank of $H^\infty$*,
Amer. J. Math. 118 (1996), 879–904. -/
theorem suarez_topStableRank_ball :
    HasTopStableRankTwo (HInftyBanachAlg (ball (0 : ℂ) 1)) :=
  suarez_topStableRank_ball_proof

/-- Unconditional validity of the canonical `SuarezTopStableRankTheorem` predicate. -/
theorem suarezTopStableRankTheorem : SuarezTopStableRankTheorem :=
  suarez_topStableRank_ball

/-- Norm-density of invertible pairs in $H^\infty_b(B(0, 1)) \times H^\infty_b(B(0, 1))$. -/
theorem dense_isInvertiblePair_hInftyBanachAlg_ball :
    Dense {p : HInftyBanachAlg (ball (0 : ℂ) 1) × HInftyBanachAlg (ball (0 : ℂ) 1) |
      IsInvertiblePair p.1 p.2} :=
  suarez_topStableRank_ball.2

/-- Quantitative metric $\varepsilon$-approximation by invertible pairs in $H^\infty_b(B(0, 1))$:
for every $f, g \in H^\infty_b(B(0, 1))$ and $\varepsilon > 0$, there exists an invertible pair
$(f_1, g_1)$ with $\mathrm{dist}(f_1, f) < \varepsilon$ and
$\mathrm{dist}(g_1, g) < \varepsilon$. -/
theorem exists_isInvertiblePair_dist_lt_ball (f g : HInftyBanachAlg (ball (0 : ℂ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f₁ g₁ : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsInvertiblePair f₁ g₁ ∧ dist f₁ f < ε ∧ dist g₁ g < ε := by
  obtain ⟨f₁, g₁, hinv, hf, hg⟩ :=
    exists_isInvertiblePair_dist_lt_of_suarezTopStableRankTheorem suarezTopStableRankTheorem f g hε
  exact ⟨f₁, g₁, hinv, by rwa [dist_eq_norm], by rwa [dist_eq_norm]⟩

/-- Norm-difference $\varepsilon$-approximation by invertible pairs in $H^\infty_b(B(0, 1))$:
for every $f, g \in H^\infty_b(B(0, 1))$ and $\varepsilon > 0$, there exists an invertible pair
$(f_1, g_1)$ with $\|f - f_1\| < \varepsilon$ and $\|g - g_1\| < \varepsilon$. -/
theorem exists_isInvertiblePair_norm_sub_lt_ball (f g : HInftyBanachAlg (ball (0 : ℂ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f₁ g₁ : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsInvertiblePair f₁ g₁ ∧ ‖f - f₁‖ < ε ∧ ‖g - g₁‖ < ε := by
  obtain ⟨f₁, g₁, hinv, hf, hg⟩ := exists_isInvertiblePair_dist_lt_ball f g hε
  rw [dist_comm, dist_eq_norm] at hf hg
  exact ⟨f₁, g₁, hinv, hf, hg⟩

/-- **Wick's Real Stabilization Theorem (canonical megatheorem).** For every corona lower bound
$\delta > 0$ and approximate-real-zero threshold $\varepsilon > 0$, there exists
$C(\delta, \varepsilon) \ge 0$ such that every pair $f_1, f_2 \in H^\infty_{\mathbb{R}}(B(0, 1))$
with $\|f_1\| \le 1$, $\|f_2\| \le 1$, $\inf_{z \in B(0, 1)} (\|f_1(z)\| + \|f_2(z)\|) = \delta$,
and constant strict sign of $\mathrm{Re}\, f_1$ on $\{x \in (-1, 1) : \|f_2(x)\| < \varepsilon\}$
admits a bounded unit-Bézout solution in $H^\infty_{\mathbb{R}}(B(0, 1))$ with norm bound $C$.

Reference: B. D. Wick, *Stabilization in $H^\infty_{\mathbb{R}}(\mathbb{D})$*, arXiv:math/0611022
(2006); R. Mortini and B. D. Wick, *Simultaneous stabilization in
$H^\infty_{\mathbb{R}}(\mathbb{D})$*, Studia Math. 191 (2009), 223–235. -/
theorem wick_realStabilization_ball {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f₁ f₂ : HInftyRealSubalg,
        ‖f₁‖ ≤ 1 → ‖f₂‖ ≤ 1 → coronaPairInf f₁.1 f₂.1 = δ →
        HasConstantSignOnApproxRealZeros ε f₁.1 f₂.1 →
        HasBoundedUnitBezoutSolution C f₁ f₂ := by
  obtain ⟨C, hC, hsmooth⟩ :=
    WickSymmetrize.wick_smooth_of_complex_treil WickKeyhole.smoothComplexTreil hδ hε
  exact ⟨max C (max 1 δ⁻¹), le_trans hC (le_max_left _ _),
    WickMontel.wick_of_smoothWickData hδ hC hsmooth⟩

/-- Unconditional validity of the canonical `WickRealStabilizationTheorem` predicate. -/
theorem wickRealStabilizationTheorem : WickRealStabilizationTheorem :=
  fun _ hδ _ hε ↦ wick_realStabilization_ball hδ hε

/-- **Unnormalized real unit-Bézout stabilization in $H^\infty_{\mathbb{R}}(B(0, 1))$**: any pair
$f_1, f_2 \in H^\infty_{\mathbb{R}}(B(0, 1))$ satisfying $\delta \le \|f_1(z)\| + \|f_2(z)\|$ on
$B(0, 1)$ ($\delta > 0$) and constant strict sign of $\mathrm{Re}\, f_1$ on
$\{x \in (-1, 1) : \|f_2(x)\| < \varepsilon\}$ ($\varepsilon > 0$, without assuming $\|f_j\| \le 1$)
admits a unit $g_1 \in (H^\infty_{\mathbb{R}}(B(0, 1)))^\times$ and
$g_2 \in H^\infty_{\mathbb{R}}(B(0, 1))$ with $f_1 g_1 + f_2 g_2 = 1$. -/
theorem exists_isUnit_bezout_hInftyRealSubalg {f₁ f₂ : HInftyRealSubalg} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε)
    (hlow : ∀ z : ball (0 : ℂ) 1, δ ≤ ‖f₁.1.1 z‖ + ‖f₂.1.1 z‖)
    (hsign : HasConstantSignOnApproxRealZeros ε f₁.1 f₂.1) :
    ∃ (g₁ : HInftyRealSubalgˣ) (g₂ : HInftyRealSubalg),
      f₁ * (g₁ : HInftyRealSubalg) + f₂ * g₂ = 1 := by
  let B : ℝ := max 1 (max ‖f₁‖ ‖f₂‖)
  have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hBinv_pos : 0 < B⁻¹ := inv_pos.mpr hB_pos
  have hf₁_le : ‖B⁻¹ • f₁‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hBinv_pos.le, inv_mul_le_iff₀ hB_pos, mul_one]
    exact (le_max_left ‖f₁‖ ‖f₂‖).trans (le_max_right 1 _)
  have hf₂_le : ‖B⁻¹ • f₂‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hBinv_pos.le, inv_mul_le_iff₀ hB_pos, mul_one]
    exact (le_max_right ‖f₁‖ ‖f₂‖).trans (le_max_right 1 _)
  have hlow_scaled : ∀ z : ball (0 : ℂ) 1,
      δ / B ≤ ‖(B⁻¹ • f₁).1.1 z‖ + ‖(B⁻¹ • f₂).1.1 z‖ := fun z ↦ by
    change δ / B ≤ ‖B⁻¹ • f₁.1.1 z‖ + ‖B⁻¹ • f₂.1.1 z‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hBinv_pos.le, ← mul_add, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hlow z) hBinv_pos.le
  have hsign_scaled :
      HasConstantSignOnApproxRealZeros (B⁻¹ * ε) (B⁻¹ • f₁).1 (B⁻¹ • f₂).1 :=
    hasConstantSignOnApproxRealZeros_smul_pos hBinv_pos hsign
  obtain ⟨_, _, hC⟩ :=
    wickRealStabilizationTheorem_iff_forall_le.mp wickRealStabilizationTheorem (δ / B)
      (div_pos hδ hB_pos) (B⁻¹ * ε) (mul_pos hBinv_pos hε)
  obtain ⟨g₁', g₂', _, _, _, hbez'⟩ := hC (B⁻¹ • f₁) (B⁻¹ • f₂) hf₁_le hf₂_le hlow_scaled
    hsign_scaled
  let bUnit : HInftyRealSubalgˣ :=
    { val := algebraMap ℝ HInftyRealSubalg B⁻¹
      inv := algebraMap ℝ HInftyRealSubalg B
      val_inv := by rw [← map_mul, inv_mul_cancel₀ hB_pos.ne', map_one]
      inv_val := by rw [← map_mul, mul_inv_cancel₀ hB_pos.ne', map_one] }
  refine ⟨bUnit * g₁', B⁻¹ • g₂', ?_⟩
  have hval : ((bUnit * g₁' : HInftyRealSubalgˣ) : HInftyRealSubalg) =
      B⁻¹ • (g₁' : HInftyRealSubalg) := by
    change algebraMap ℝ HInftyRealSubalg B⁻¹ * (g₁' : HInftyRealSubalg) =
      B⁻¹ • (g₁' : HInftyRealSubalg)
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [hval]
  simpa only [smul_mul_assoc, mul_smul_comm] using hbez'

/-- Corona-pair reducibility criterion in $H^\infty_{\mathbb{R}}(B(0, 1))$: any pair
$(f_1, f_2) \in H^\infty_{\mathbb{R}}(B(0, 1))^2$ uniformly bounded below on $B(0, 1)$ by
$\delta \le \|f_1(z)\| + \|f_2(z)\|$ ($\delta > 0$) is reducible in
$H^\infty_{\mathbb{R}}(B(0, 1))$ if and only if there exists $\varepsilon > 0$ such that
$\mathrm{Re}\, f_1$ has constant strict sign on $\{x \in (-1, 1) : \|f_2(x)\| < \varepsilon\}$. -/
theorem isReduciblePair_hInftyRealSubalg_iff_exists_hasConstantSignOnApproxRealZeros
    {f₁ f₂ : HInftyRealSubalg} {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ z : ball (0 : ℂ) 1, δ ≤ ‖f₁.1.1 z‖ + ‖f₂.1.1 z‖) :
    IsReduciblePair f₁ f₂ ↔
      ∃ ε : ℝ, 0 < ε ∧ HasConstantSignOnApproxRealZeros ε f₁.1 f₂.1 := by
  refine ⟨Ring.IsReduciblePair.exists_hasConstantSignOnApproxRealZeros, fun ⟨ε, hε, hsign⟩ ↦ ?_⟩
  obtain ⟨g₁, g₂, hbez⟩ := exists_isUnit_bezout_hInftyRealSubalg hδ hε hlow hsign
  exact isReduciblePair_of_unit_bezout hbez

/-- **Complete reducibility criterion in $H^\infty_{\mathbb{R}}(B(0, 1))$**: a pair
$(f_1, f_2) \in H^\infty_{\mathbb{R}}(B(0, 1))^2$ is reducible in $H^\infty_{\mathbb{R}}(B(0, 1))$
if and only if it is an invertible pair and admits $\varepsilon > 0$ such that $\mathrm{Re}\, f_1$
has constant strict sign on $\{x \in (-1, 1) : \|f_2(x)\| < \varepsilon\}$. -/
theorem isReduciblePair_hInftyRealSubalg_iff (f₁ f₂ : HInftyRealSubalg) :
    IsReduciblePair f₁ f₂ ↔
      IsInvertiblePair f₁ f₂ ∧
        ∃ ε : ℝ, 0 < ε ∧ HasConstantSignOnApproxRealZeros ε f₁.1 f₂.1 :=
  isReduciblePair_hInftyRealSubalg_iff_of_wickRealStabilizationTheorem
    wickRealStabilizationTheorem f₁ f₂

end MegatheoremsAndCorollaries

end Complex
