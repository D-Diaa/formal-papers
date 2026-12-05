/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
public import PaperLib.Analysis.Complex.HardySpace.ModelSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Factorization, Finite-Dimensional Model Spaces, and Kronecker's Theorem

This module develops the inner factorization correspondence for model spaces $K_\theta$ and proves
Kronecker's theorem identifying finite-dimensional model spaces with finite Blaschke products:
1. Factor containment $K_{\theta_1} \le K_{\theta_1 \theta_2}$, orthogonal decomposition
   $K_{\theta_1 \theta_2} = K_{\theta_1} \oplus T_{\theta_1}(K_{\theta_2})$, and unitary
   equivalence $K_{\theta_1} \oplus_2 K_{\theta_2} \simeq_{\ell^2} K_{\theta_1 \theta_2}$.
2. Exact divisibility characterization $K_{\theta_1} \le K_{\theta_2} \iff \theta_1 \mid \theta_2$
   among inner multipliers, and Beurling-type description of closed $S_\theta^*$-invariant
   subspaces of $K_\theta$.
3. Elementary Blaschke factors $b_a(z) = (z - a)/(1 - \bar{a} z)$ ($|a| < 1$) on $\mathbb{T}$,
   satisfying $\dim K_{b_a} = 1$ with basis $\{k_a\}$, and finite Blaschke multipliers
   $B_{u, A} = u \prod_{a \in A} b_a$ bridged to `TauCeti.IsBlaschkeMultiplier`.
4. **Kronecker's theorem**: an inner multiplier $\theta$ satisfies $\dim K_\theta < \infty$ if
   and only if $\theta$ is a finite Blaschke product, with $\dim K_\theta$ equal to the number
   of zeros counted with multiplicity.

## Main declarations

- `HardyModelSpace.hardyModelSpace_le_hardyModelSpace_mul`:
  $K_{\theta_1} \le K_{\theta_1 \theta_2}$.
- `HardyModelSpace.hardyModelSpace_mul_eq_sup`:
  $K_{\theta_1 \theta_2} = K_{\theta_1} \sqcup T_{\theta_1}(K_{\theta_2})$.
- `HardyModelSpace.hardyModelSpaceMulEquiv`: unitary equivalence
  $K_{\theta_1} \oplus_2 K_{\theta_2} \simeq_{\ell^2} K_{\theta_1 \theta_2}$ mapping
  $(f_1, f_2) \mapsto f_1 + T_{\theta_1} f_2$.
- `HardyModelSpace.finiteDimensional_hardyModelSpace_mul_iff`,
  `HardyModelSpace.finrank_hardyModelSpace_mul_of_isInnerMultiplier`: dimension additivity.
- `HardyModelSpace.hardyModelSpace_le_iff_exists_isInnerMultiplier_mul`:
  $K_{\theta_1} \le K_{\theta_2} \iff \exists \varphi$ inner, $\theta_2 = \theta_1 \varphi$.
- `HardyModelSpace.exists_isInnerMultiplier_dvd_of_adjoint_compressedShift_invariant`:
  closed $S_\theta^*$-invariant subspaces correspond to left inner divisors of $\theta$.
- `HardyModelSpace.blaschkeFactorLp`, `HardyModelSpace.isInnerMultiplier_blaschkeFactorLp`,
  `HardyModelSpace.isBlaschkeMultiplier_blaschkeFactorLp`,
  `HardyModelSpace.finrank_hardyModelSpace_blaschkeFactorLp`.
- `HardyModelSpace.blaschkeProductMultiplier`,
  `HardyModelSpace.isBlaschkeMultiplier_blaschkeProductMultiplier`,
  `HardyModelSpace.IsFiniteBlaschkeProduct`,
  `HardyModelSpace.IsFiniteBlaschkeProduct.isBlaschkeMultiplier`.
- `HardyModelSpace.exists_blaschkeProductMultiplier_of_eq_blaschkeSeqMap`,
  `HardyModelSpace.isFiniteBlaschkeProduct_of_eq_blaschkeSeqMap`,
  `HardyModelSpace.finiteDimensional_hardyModelSpace_of_eq_blaschkeSeqMap`,
  `HardyModelSpace.finrank_hardyModelSpace_of_eq_blaschkeSeqMap`.
- `HardyModelSpace.finiteDimensional_hardyModelSpace_iff_isFiniteBlaschkeProduct`,
  `HardyModelSpace.isBlaschkeMultiplier_of_finiteDimensional_hardyModelSpace`,
  `HardyModelSpace.finrank_hardyModelSpace_of_eq_blaschkeProductMultiplier`.
-/

public section
noncomputable section

open MeasureTheory Filter Metric Set
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace HardyModelSpace

open TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma cont_toC : Continuous toC :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle (T := 1))

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  dsimp only [radialSeq]
  have h : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := by
  dsimp only [radialSeq]
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma toeplitz_mul_analytic {a b : LinfT} (hb : b ∈ hardyMultiplierAlgebra)
    (f : HardySpace) : toeplitz (a * b) f = toeplitz a (toeplitz b f) := by
  rw [← ContinuousLinearMap.comp_apply,
    toeplitz_comp_of_analytic a b ((mem_hardyMultiplierAlgebra_iff b).mp hb)]

private lemma ae_star_mul_self_of_isInner {θ : LinfT} (hθ : IsInnerMultiplier θ) :
    ∀ᵐ t : UnitAddCircle ∂μT, starRingEnd ℂ (θ t) * θ t = 1 := by
  filter_upwards [hθ.ae_norm_eq_one] with t ht
  rw [Complex.conj_mul', ← Complex.ofReal_pow, ht, one_pow, Complex.ofReal_one]

/-! ### Factorization, Divisibility, and Invariant Subspaces -/

section Factorization

/-- For $\theta_2 \in H^\infty(\mathbb{T})$, left multiplication yields
$K_{\theta_1} \le K_{\theta_1 \theta_2}$. -/
theorem hardyModelSpace_le_hardyModelSpace_mul
    (θ₁ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ₂ : θ₂ ∈ hardyMultiplierAlgebra) :
    hardyModelSpace θ₁ ≤ hardyModelSpace (θ₁ * θ₂) := by
  intro f hf
  rw [mem_hardyModelSpace_iff] at hf ⊢
  intro g
  rw [toeplitz_mul_analytic hθ₂ g]
  exact hf (toeplitz θ₂ g)

/-- For $\theta_1$ inner and $\theta_2 \in H^\infty(\mathbb{T})$, every element of
$K_{\theta_1}$ is orthogonal to $T_{\theta_1}(K_{\theta_2})$. -/
theorem inner_eq_zero_of_mem_hardyModelSpace_of_mem_map
    {θ₁ θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {f : HardySpace} (hf : f ∈ hardyModelSpace θ₁)
    {g : HardySpace} (hg : g ∈ Submodule.map (toeplitz θ₁).toLinearMap (hardyModelSpace θ₂)) :
    ⟪f, g⟫_ℂ = 0 := by
  rcases hg with ⟨h, _, rfl⟩
  exact inner_eq_zero_symm.mpr ((mem_hardyModelSpace_iff.mp hf) h)

/-- Orthogonal decomposition
$K_{\theta_1 \theta_2} = K_{\theta_1} \sqcup T_{\theta_1}(K_{\theta_2})$
for inner $\theta_1$ and $\theta_2 \in H^\infty(\mathbb{T})$. -/
theorem hardyModelSpace_mul_eq_sup
    {θ₁ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ₁ : IsInnerMultiplier θ₁)
    {θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ₂ : θ₂ ∈ hardyMultiplierAlgebra) :
    hardyModelSpace (θ₁ * θ₂) =
      hardyModelSpace θ₁ ⊔ Submodule.map (toeplitz θ₁).toLinearMap (hardyModelSpace θ₂) := by
  refine le_antisymm ?_ (sup_le (hardyModelSpace_le_hardyModelSpace_mul θ₁ hθ₂) ?_)
  · intro f hf
    have hsplit : f = (hardyModelSpace θ₁).starProjection f +
        toeplitz θ₁ (toeplitz (star θ₁) f) := by
      have hp := congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T f)
        (starProjection_hardyModelSpace_of_isInnerMultiplier hθ₁)
      rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at hp
      rw [hp]; abel
    have h1 : (hardyModelSpace θ₁).starProjection f ∈ hardyModelSpace θ₁ := by
      rw [← Submodule.coe_orthogonalProjectionOnto_apply]
      exact ((hardyModelSpace θ₁).orthogonalProjectionOnto f).property
    have h2 : toeplitz (star θ₁) f ∈ hardyModelSpace θ₂ := by
      rw [mem_hardyModelSpace_iff] at hf ⊢
      intro g
      rw [← adjoint_toeplitz, ContinuousLinearMap.adjoint_inner_right,
        ← toeplitz_mul_analytic hθ₂ g]
      exact hf g
    rw [hsplit]
    exact Submodule.add_mem_sup h1 (Submodule.mem_map_of_mem h2)
  · rintro _ ⟨g, hg, rfl⟩
    change g ∈ hardyModelSpace θ₂ at hg
    rw [mem_hardyModelSpace_iff] at hg ⊢
    intro u
    rw [toeplitz_mul_analytic hθ₂ u]
    have hinner := (LinearIsometry.mk (toeplitz θ₁).toLinearMap
      (norm_toeplitz_apply_eq_of_isInnerMultiplier hθ₁)).inner_map_map (toeplitz θ₂ u) g
    change ⟪toeplitz θ₁ (toeplitz θ₂ u), (toeplitz θ₁).toLinearMap g⟫_ℂ = ⟪toeplitz θ₂ u, g⟫_ℂ
      at hinner
    rw [hinner]
    exact hg u

/-- Disjointness of $K_{\theta_1}$ and $T_{\theta_1}(K_{\theta_2})$. -/
theorem disjoint_hardyModelSpace_map_toeplitz
    (θ₁ θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Disjoint (hardyModelSpace θ₁)
      (Submodule.map (toeplitz θ₁).toLinearMap (hardyModelSpace θ₂)) := by
  rw [Submodule.disjoint_def]
  intro x hx1 hx2
  have h0 : ⟪x, x⟫_ℂ = 0 := inner_eq_zero_of_mem_hardyModelSpace_of_mem_map hx1 hx2
  exact inner_self_eq_zero.mp h0

private lemma toeplitz_star_mem_hardyModelSpace_right
    {θ₁ θ₂ : LinfT} (hθ₂ : θ₂ ∈ hardyMultiplierAlgebra)
    {f : HardySpace} (hf : f ∈ hardyModelSpace (θ₁ * θ₂)) :
    toeplitz (star θ₁) f ∈ hardyModelSpace θ₂ := by
  rw [mem_hardyModelSpace_iff] at hf ⊢
  intro g
  rw [← adjoint_toeplitz, ContinuousLinearMap.adjoint_inner_right, ← toeplitz_mul_analytic hθ₂ g]
  exact hf g

private lemma add_toeplitz_mem_hardyModelSpace_mul
    {θ₁ θ₂ : LinfT} (hθ₁ : IsInnerMultiplier θ₁) (hθ₂ : θ₂ ∈ hardyMultiplierAlgebra)
    (f₁ : hardyModelSpace θ₁) (f₂ : hardyModelSpace θ₂) :
    (f₁ : HardySpace) + toeplitz θ₁ (f₂ : HardySpace) ∈ hardyModelSpace (θ₁ * θ₂) := by
  rw [hardyModelSpace_mul_eq_sup hθ₁ hθ₂]
  exact Submodule.add_mem_sup f₁.property (Submodule.mem_map_of_mem f₂.property)

private def mulEquivToFun {θ₁ θ₂ : LinfT} (hθ₁ : IsInnerMultiplier θ₁)
    (hθ₂ : θ₂ ∈ hardyMultiplierAlgebra)
    (p : WithLp 2 (hardyModelSpace θ₁ × hardyModelSpace θ₂)) : hardyModelSpace (θ₁ * θ₂) :=
  ⟨(p.fst : HardySpace) + toeplitz θ₁ (p.snd : HardySpace),
    add_toeplitz_mem_hardyModelSpace_mul hθ₁ hθ₂ p.fst p.snd⟩

private def mulEquivInvFun {θ₁ θ₂ : LinfT} (hθ₂ : θ₂ ∈ hardyMultiplierAlgebra)
    (f : hardyModelSpace (θ₁ * θ₂)) : WithLp 2 (hardyModelSpace θ₁ × hardyModelSpace θ₂) :=
  WithLp.toLp 2
    ((hardyModelSpace θ₁).orthogonalProjectionOnto (f : HardySpace),
      ⟨toeplitz (star θ₁) (f : HardySpace),
        toeplitz_star_mem_hardyModelSpace_right hθ₂ f.property⟩)

private lemma mulEquiv_left_inv {θ₁ θ₂ : LinfT} (hθ₁ : IsInnerMultiplier θ₁)
    (hθ₂ : θ₂ ∈ hardyMultiplierAlgebra)
    (p : WithLp 2 (hardyModelSpace θ₁ × hardyModelSpace θ₂)) :
    mulEquivInvFun hθ₂ (mulEquivToFun hθ₁ hθ₂ p) = p := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · change (hardyModelSpace θ₁).orthogonalProjectionOnto
        ((p.fst : HardySpace) + toeplitz θ₁ (p.snd : HardySpace)) = p.fst
    rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    have hzero : (hardyModelSpace θ₁).orthogonalProjectionOnto
        (toeplitz θ₁ (p.snd : HardySpace)) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff,
        orthogonal_hardyModelSpace_of_isInnerMultiplier hθ₁]
      exact ⟨(p.snd : HardySpace), rfl⟩
    rw [hzero, add_zero]
  · apply Subtype.ext
    change toeplitz (star θ₁) ((p.fst : HardySpace) + toeplitz θ₁ (p.snd : HardySpace)) =
      (p.snd : HardySpace)
    rw [map_add]
    have h1 : toeplitz (star θ₁) (p.fst : HardySpace) = 0 :=
      (mem_hardyModelSpace_iff_toeplitz_star_eq_zero θ₁ (p.fst : HardySpace)).mp p.fst.property
    have h2 : toeplitz (star θ₁) (toeplitz θ₁ (p.snd : HardySpace)) = (p.snd : HardySpace) := by
      have hc := congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T (p.snd : HardySpace))
        (toeplitz_star_comp_toeplitz_of_isInnerMultiplier hθ₁)
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hc
    rw [h1, h2, zero_add]

private lemma mulEquiv_right_inv {θ₁ θ₂ : LinfT} (hθ₁ : IsInnerMultiplier θ₁)
    (hθ₂ : θ₂ ∈ hardyMultiplierAlgebra) (f : hardyModelSpace (θ₁ * θ₂)) :
    mulEquivToFun hθ₁ hθ₂ (mulEquivInvFun hθ₂ f) = f := by
  apply Subtype.ext
  change (hardyModelSpace θ₁).starProjection (f : HardySpace) +
      toeplitz θ₁ (toeplitz (star θ₁) (f : HardySpace)) = (f : HardySpace)
  have hp := congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T (f : HardySpace))
    (starProjection_hardyModelSpace_of_isInnerMultiplier hθ₁)
  rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at hp
  rw [hp]
  abel

private lemma mulEquiv_norm_map {θ₁ θ₂ : LinfT} (hθ₁ : IsInnerMultiplier θ₁)
    (hθ₂ : θ₂ ∈ hardyMultiplierAlgebra)
    (p : WithLp 2 (hardyModelSpace θ₁ × hardyModelSpace θ₂)) :
    ‖mulEquivToFun hθ₁ hθ₂ p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2 p]
  change ‖(p.fst : HardySpace) + toeplitz θ₁ (p.snd : HardySpace)‖ ^ 2 =
    ‖(p.fst : HardySpace)‖ ^ 2 + ‖(p.snd : HardySpace)‖ ^ 2
  have horth : ⟪(p.fst : HardySpace), toeplitz θ₁ (p.snd : HardySpace)⟫_ℂ = 0 :=
    inner_eq_zero_of_mem_hardyModelSpace_of_mem_map p.fst.property
      (Submodule.mem_map_of_mem p.snd.property)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  simp_rw [← sq] at hpyth
  rw [hpyth, norm_toeplitz_apply_eq_of_isInnerMultiplier hθ₁]

/-- Unitary equivalence $K_{\theta_1} \oplus_2 K_{\theta_2} \simeq_{\ell^2} K_{\theta_1 \theta_2}$
mapping $(f_1, f_2) \mapsto f_1 + T_{\theta_1} f_2$ for inner $\theta_1$ and
$\theta_2 \in H^\infty(\mathbb{T})$. -/
noncomputable def hardyModelSpaceMulEquiv
    {θ₁ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ₁ : IsInnerMultiplier θ₁)
    {θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ₂ : θ₂ ∈ hardyMultiplierAlgebra) :
    WithLp 2 (hardyModelSpace θ₁ × hardyModelSpace θ₂) ≃ₗᵢ[ℂ] hardyModelSpace (θ₁ * θ₂) where
  toFun := mulEquivToFun hθ₁ hθ₂
  invFun := mulEquivInvFun hθ₂
  map_add' p q := by
    apply Subtype.ext
    change ((p + q).fst : HardySpace) + toeplitz θ₁ ((p + q).snd : HardySpace) =
      ((p.fst : HardySpace) + toeplitz θ₁ (p.snd : HardySpace)) +
        ((q.fst : HardySpace) + toeplitz θ₁ (q.snd : HardySpace))
    simp only [WithLp.add_fst, WithLp.add_snd, Submodule.coe_add, map_add]
    abel
  map_smul' c p := by
    apply Subtype.ext
    change ((c • p).fst : HardySpace) + toeplitz θ₁ ((c • p).snd : HardySpace) =
      c • ((p.fst : HardySpace) + toeplitz θ₁ (p.snd : HardySpace))
    simp only [WithLp.smul_fst, WithLp.smul_snd, Submodule.coe_smul, map_smul, smul_add]
  left_inv := mulEquiv_left_inv hθ₁ hθ₂
  right_inv := mulEquiv_right_inv hθ₁ hθ₂
  norm_map' := mulEquiv_norm_map hθ₁ hθ₂

/-- Ambient `HardySpace` formula $(f_1, f_2) \mapsto f_1 + T_{\theta_1} f_2$ for
`HardyModelSpace.hardyModelSpaceMulEquiv`. -/
@[simp, grind =]
theorem hardyModelSpaceMulEquiv_apply
    {θ₁ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ₁ : IsInnerMultiplier θ₁)
    {θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ₂ : θ₂ ∈ hardyMultiplierAlgebra)
    (p : WithLp 2 (hardyModelSpace θ₁ × hardyModelSpace θ₂)) :
    (hardyModelSpaceMulEquiv hθ₁ hθ₂ p : HardySpace) =
      (p.fst : HardySpace) + toeplitz θ₁ (p.snd : HardySpace) := by
  rfl

/-- First coordinate of `(hardyModelSpaceMulEquiv hθ₁ hθ₂).symm`. -/
@[simp]
theorem fst_hardyModelSpaceMulEquiv_symm_apply
    {θ₁ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ₁ : IsInnerMultiplier θ₁)
    {θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ₂ : θ₂ ∈ hardyMultiplierAlgebra)
    (f : hardyModelSpace (θ₁ * θ₂)) :
    ((hardyModelSpaceMulEquiv hθ₁ hθ₂).symm f).fst =
      (hardyModelSpace θ₁).orthogonalProjectionOnto (f : HardySpace) := by
  rfl

/-- Ambient second coordinate of `(hardyModelSpaceMulEquiv hθ₁ hθ₂).symm`. -/
@[simp]
theorem coe_snd_hardyModelSpaceMulEquiv_symm_apply
    {θ₁ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ₁ : IsInnerMultiplier θ₁)
    {θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ₂ : θ₂ ∈ hardyMultiplierAlgebra)
    (f : hardyModelSpace (θ₁ * θ₂)) :
    (((hardyModelSpaceMulEquiv hθ₁ hθ₂).symm f).snd : HardySpace) =
      toeplitz (star θ₁) (f : HardySpace) := by
  rfl

/-- Finite-dimensionality equivalence for inner products:
$\dim K_{\theta_1 \theta_2} < \infty$ iff both factors are finite-dimensional. -/
theorem finiteDimensional_hardyModelSpace_mul_iff
    {θ₁ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ₁ : IsInnerMultiplier θ₁)
    {θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ₂ : θ₂ ∈ hardyMultiplierAlgebra) :
    FiniteDimensional ℂ (hardyModelSpace (θ₁ * θ₂)) ↔
      FiniteDimensional ℂ (hardyModelSpace θ₁) ∧ FiniteDimensional ℂ (hardyModelSpace θ₂) := by
  let e : (hardyModelSpace θ₁ × hardyModelSpace θ₂) ≃ₗ[ℂ] hardyModelSpace (θ₁ * θ₂) :=
    (WithLp.linearEquiv 2 ℂ (hardyModelSpace θ₁ × hardyModelSpace θ₂)).symm.trans
      (hardyModelSpaceMulEquiv hθ₁ hθ₂).toLinearEquiv
  constructor
  · intro hfd
    have : FiniteDimensional ℂ (hardyModelSpace (θ₁ * θ₂)) := hfd
    have : FiniteDimensional ℂ (hardyModelSpace θ₁ × hardyModelSpace θ₂) :=
      e.symm.finiteDimensional
    refine ⟨Submodule.finiteDimensional_of_le (hardyModelSpace_le_hardyModelSpace_mul θ₁ hθ₂), ?_⟩
    exact Module.Finite.of_injective (LinearMap.inr ℂ (hardyModelSpace θ₁) (hardyModelSpace θ₂))
      fun _ _ h ↦ (Prod.mk.inj h).2
  · rintro ⟨hfd1, hfd2⟩
    have : FiniteDimensional ℂ (hardyModelSpace θ₁) := hfd1
    have : FiniteDimensional ℂ (hardyModelSpace θ₂) := hfd2
    exact e.finiteDimensional

/-- Dimension additivity $\dim K_{\theta_1 \theta_2} = \dim K_{\theta_1} + \dim K_{\theta_2}$
when the factors have finite-dimensional model spaces. -/
theorem finrank_hardyModelSpace_mul_of_isInnerMultiplier
    {θ₁ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ₁ : IsInnerMultiplier θ₁)
    {θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ₂ : θ₂ ∈ hardyMultiplierAlgebra)
    [FiniteDimensional ℂ (hardyModelSpace θ₁)]
    [FiniteDimensional ℂ (hardyModelSpace θ₂)] :
    Module.finrank ℂ (hardyModelSpace (θ₁ * θ₂)) =
      Module.finrank ℂ (hardyModelSpace θ₁) + Module.finrank ℂ (hardyModelSpace θ₂) := by
  let e : (hardyModelSpace θ₁ × hardyModelSpace θ₂) ≃ₗ[ℂ] hardyModelSpace (θ₁ * θ₂) :=
    (WithLp.linearEquiv 2 ℂ (hardyModelSpace θ₁ × hardyModelSpace θ₂)).symm.trans
      (hardyModelSpaceMulEquiv hθ₁ hθ₂).toLinearEquiv
  rw [← e.finrank_eq, Module.finrank_prod]

/-- Divisibility characterization for inner multipliers:
$K_{\theta_1} \le K_{\theta_2}$ if and only if $\theta_2 = \theta_1 \varphi$ for some inner
multiplier $\varphi$. -/
theorem hardyModelSpace_le_iff_exists_isInnerMultiplier_mul
    {θ₁ θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ₁ : IsInnerMultiplier θ₁) (hθ₂ : IsInnerMultiplier θ₂) :
    hardyModelSpace θ₁ ≤ hardyModelSpace θ₂ ↔
      ∃ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)), IsInnerMultiplier φ ∧ θ₂ = θ₁ * φ := by
  constructor
  · intro hle
    have hrange : (toeplitz θ₂).range ≤ (toeplitz θ₁).range := by
      rw [← orthogonal_hardyModelSpace_of_isInnerMultiplier hθ₁,
        ← orthogonal_hardyModelSpace_of_isInnerMultiplier hθ₂]
      exact Submodule.orthogonal_le hle
    have hmem : toeplitz θ₂ (hardyBasis 0) ∈ (toeplitz θ₁).range := hrange ⟨hardyBasis 0, rfl⟩
    rcases hmem with ⟨g, hg⟩
    let φ : LinfT := star θ₁ * θ₂
    have hφ_norm : ∀ᵐ t : UnitAddCircle ∂μT, ‖φ t‖ = 1 := by
      filter_upwards [Lp.coeFn_mul (star θ₁) θ₂, Lp.coeFn_star θ₁,
        hθ₁.ae_norm_eq_one, hθ₂.ae_norm_eq_one] with t hmul hst ht1 ht2
      rw [hmul, Pi.mul_apply, hst, Pi.star_apply, norm_mul, norm_star, ht1, ht2, one_mul]
    have hφ_ae_g : (φ : UnitAddCircle → ℂ) =ᵐ[μT] ((g : HardySpace) : L2T) := by
      have heq_l2 : ((toeplitz θ₂ (hardyBasis 0) : HardySpace) : L2T) =
          ((toeplitz θ₁ g : HardySpace) : L2T) := congrArg Subtype.val hg.symm
      rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ₂.mem_hardyMultiplierAlgebra,
        coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ₁.mem_hardyMultiplierAlgebra] at heq_l2
      filter_upwards [Lp.coeFn_mul (star θ₁) θ₂, Lp.coeFn_star θ₁,
        Lp.multiplicationOperator_ae θ₂ ((hardyBasis 0 : HardySpace) : L2T),
        Lp.multiplicationOperator_ae θ₁ ((g : HardySpace) : L2T),
        coeFn_fourierLp (T := 1) 2 0, ae_star_mul_self_of_isInner hθ₁,
        Lp.ext_iff.mp heq_l2] with t hmul hst hm2 hm1 h0 h1 heqt
      rw [hm2, hm1, smul_eq_mul, smul_eq_mul, coe_hardyBasis, coe_fourierBasis] at heqt
      simp only [Nat.cast_zero] at heqt
      rw [h0, fourier_zero, mul_one] at heqt
      rw [hmul, Pi.mul_apply, hst, Pi.star_apply, RCLike.star_def, heqt, ← mul_assoc, h1,
        one_mul]
    have hφ_alg : φ ∈ hardyMultiplierAlgebra := by
      rw [mem_hardyMultiplierAlgebra_iff]
      intro n hn
      have hf : fourierCoeff φ n = fourierCoeff ((g : HardySpace) : L2T) n :=
        congrFun (fourierCoeff_congr_ae hφ_ae_g) n
      rw [hf]
      exact (mem_hardySubmodule_iff ((g : HardySpace) : L2T)).mp g.property n hn
    refine ⟨φ, isInnerMultiplier_iff.mpr ⟨hφ_alg, hφ_norm⟩, ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul θ₁ φ, Lp.coeFn_mul (star θ₁) θ₂, Lp.coeFn_star θ₁,
      ae_star_mul_self_of_isInner hθ₁] with t h1 h2 hst hself
    rw [h1, Pi.mul_apply, h2, Pi.mul_apply, hst, Pi.star_apply, RCLike.star_def, ← mul_assoc,
      mul_comm (θ₁ t) (starRingEnd ℂ (θ₁ t)), hself, one_mul]
  · rintro ⟨φ, hφ, rfl⟩
    exact hardyModelSpace_le_hardyModelSpace_mul θ₁ hφ.mem_hardyMultiplierAlgebra

/-- Dual Beurling / Sarason invariant subspace characterization for $S_\theta^*$: every closed
$S_\theta^*$-invariant subspace of $K_\theta$ equals $K_{\theta_1}$ for a left inner divisor
$\theta_1$ of $\theta$. -/
theorem exists_isInnerMultiplier_dvd_of_adjoint_compressedShift_invariant
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (M : Submodule ℂ (hardyModelSpace θ)) (hM_closed : IsClosed (M : Set (hardyModelSpace θ)))
    (hM_inv : ∀ f ∈ M, ContinuousLinearMap.adjoint (compressedShift θ) f ∈ M) :
    ∃ θ₁ θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      IsInnerMultiplier θ₁ ∧ IsInnerMultiplier θ₂ ∧ θ = θ₁ * θ₂ ∧
        Submodule.map (hardyModelSpace θ).subtypeL.toLinearMap M = hardyModelSpace θ₁ := by
  let K : Submodule ℂ HardySpace := Submodule.map (hardyModelSpace θ).subtypeL.toLinearMap M
  have hK_le : K ≤ hardyModelSpace θ := by
    rintro _ ⟨f, _, rfl⟩
    exact f.property
  have hK_ne : K ≠ ⊤ := by
    intro htop
    have hmem : toeplitz θ (hardyBasis 0) ∈ hardyModelSpace θ :=
      hK_le (htop ▸ Submodule.mem_top)
    have h0 : ⟪toeplitz θ (hardyBasis 0), toeplitz θ (hardyBasis 0)⟫_ℂ = 0 :=
      (mem_hardyModelSpace_iff.mp hmem) (hardyBasis 0)
    have hn : ‖toeplitz θ (hardyBasis 0)‖ = 0 := norm_eq_zero.mpr (inner_self_eq_zero.mp h0)
    rw [norm_toeplitz_apply_eq_of_isInnerMultiplier hθ,
      hardyBasis.orthonormal.norm_eq_one] at hn
    exact one_ne_zero hn
  have hK_closed : IsClosed (K : Set HardySpace) := by
    have hset : (K : Set HardySpace) = Subtype.val '' (M : Set (hardyModelSpace θ)) := rfl
    rw [hset]
    exact (isClosed_hardyModelSpace θ).isClosedEmbedding_subtypeVal.isClosedMap _ hM_closed
  have hK_inv : ∀ x ∈ K, ContinuousLinearMap.adjoint hardyShift x ∈ K := by
    rintro _ ⟨f, hf, rfl⟩
    have hcoe := coe_adjoint_compressedShift_apply hθ.mem_hardyMultiplierAlgebra f
    change ContinuousLinearMap.adjoint hardyShift (f : HardySpace) ∈ K
    rw [← hcoe]
    exact Submodule.mem_map_of_mem (hM_inv f hf)
  obtain ⟨θ₁, hθ₁, hθ₁_eq⟩ :=
    exists_isInnerMultiplier_hardyModelSpace_eq_of_adjoint_hardyShift_invariant
      K hK_ne hK_closed hK_inv
  have hle12 : hardyModelSpace θ₁ ≤ hardyModelSpace θ := hθ₁_eq.symm ▸ hK_le
  obtain ⟨θ₂, hθ₂, hmul⟩ := (hardyModelSpace_le_iff_exists_isInnerMultiplier_mul hθ₁ hθ).mp hle12
  exact ⟨θ₁, θ₂, hθ₁, hθ₂, hmul, hθ₁_eq.symm⟩

end Factorization

/-! ### Elementary Blaschke Factors -/

section ElementaryBlaschke

private def blaschkeFactorFn (a : ℂ) (t : UnitAddCircle) : ℂ :=
  (toC t - a) / (1 - starRingEnd ℂ a * toC t)

private lemma norm_one_sub_conj_mul_ge_of_norm_le_one {a z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - ‖a‖ ≤ ‖1 - starRingEnd ℂ a * z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ a * z)
  rw [norm_one, norm_mul, Complex.norm_conj] at h
  have hmul : ‖a‖ * ‖z‖ ≤ ‖a‖ := mul_le_of_le_one_right (norm_nonneg a) hz
  linarith

private lemma norm_blaschkeFactorFn_eq_one {a : ℂ} (ha : ‖a‖ < 1) (t : UnitAddCircle) :
    ‖blaschkeFactorFn a t‖ = 1 := by
  have hden_pos : 0 < ‖1 - starRingEnd ℂ a * toC t‖ := by
    have h := norm_one_sub_conj_mul_ge_of_norm_le_one (a := a) (z := toC t)
      (by rw [Circle.norm_coe])
    linarith
  have hden_ne : 1 - starRingEnd ℂ a * toC t ≠ 0 := norm_pos_iff.mp hden_pos
  have hconj_t : toC t * starRingEnd ℂ (toC t) = 1 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Circle.norm_coe, one_pow, Complex.ofReal_one]
  have hrel : 1 - starRingEnd ℂ a * toC t = toC t * starRingEnd ℂ (toC t - a) := by
    rw [map_sub, mul_sub, hconj_t, mul_comm (toC t) (starRingEnd ℂ a)]
  have hnorm_eq : ‖1 - starRingEnd ℂ a * toC t‖ = ‖toC t - a‖ := by
    rw [hrel, norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj]
  rw [blaschkeFactorFn, norm_div, ← hnorm_eq, div_self hden_pos.ne']

private lemma memLp_blaschkeFactorFn {a : ℂ} (ha : ‖a‖ < 1) :
    MemLp (blaschkeFactorFn a) ∞ μT := by
  refine memLp_top_of_bound ?_ 1
    (Eventually.of_forall fun t ↦ (norm_blaschkeFactorFn_eq_one ha t).le)
  exact ((cont_toC.sub continuous_const).div
    (continuous_const.sub (continuous_const.mul cont_toC)) fun t ↦ by
      have h := norm_one_sub_conj_mul_ge_of_norm_le_one (a := a) (z := toC t)
        (by rw [Circle.norm_coe])
      intro ht
      have h0 : 1 - starRingEnd ℂ a * toC t = 0 := by simpa using ht
      rw [h0, norm_zero] at h
      linarith).aestronglyMeasurable

/-- Elementary Blaschke factor $b_a(z) = (z - a)/(1 - \bar{a} z)$ on $\mathbb{T}$ for $|a| < 1$
(totalized to `1` outside the open unit disk). -/
def blaschkeFactorLp (a : ℂ) : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  if ha : ‖a‖ < 1 then (memLp_blaschkeFactorFn ha).toLp (blaschkeFactorFn a) else 1

/-- Outside the open unit disk, `HardyModelSpace.blaschkeFactorLp` defaults to `1`. -/
@[simp]
theorem blaschkeFactorLp_of_one_le_norm {a : ℂ} (ha : 1 ≤ ‖a‖) :
    blaschkeFactorLp a = 1 :=
  dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ha)

/-- Boundary values of `HardyModelSpace.blaschkeFactorLp` for $|a| < 1$. -/
theorem coeFn_blaschkeFactorLp {a : ℂ} (ha : ‖a‖ < 1) :
    ∀ᵐ t : UnitAddCircle ∂(AddCircle.haarAddCircle (T := 1)),
      blaschkeFactorLp a t =
        ((AddCircle.toCircle t : ℂ) - a) / (1 - starRingEnd ℂ a * (AddCircle.toCircle t : ℂ)) := by
  have heq : blaschkeFactorLp a = (memLp_blaschkeFactorFn ha).toLp (blaschkeFactorFn a) := by
    rw [blaschkeFactorLp]
    split_ifs
    rfl
  rw [heq]
  exact (memLp_blaschkeFactorFn ha).coeFn_toLp

/-- At $a = 0$, the Blaschke factor reduces to the coordinate multiplier $e_1$. -/
@[simp]
theorem blaschkeFactorLp_zero : blaschkeFactorLp 0 = fourierLp (T := 1) ∞ 1 := by
  apply Lp.ext
  filter_upwards [coeFn_blaschkeFactorLp (a := 0) (by norm_num), coeFn_fourierLp (T := 1) ∞ 1]
    with t ht h1
  rw [ht, h1, fourier_one]
  simp

private lemma blaschkeFactorLp_spec {a : ℂ} (ha : ‖a‖ < 1) :
    blaschkeFactorLp a ∈ hardyMultiplierAlgebra ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        (toeplitz (blaschkeFactorLp a) (hardyBasis 0)).diskFunction w =
          (w - a) / (1 - starRingEnd ℂ a * w) := by
  have hden_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - starRingEnd ℂ a * w ≠ 0 := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h := norm_one_sub_conj_mul_ge_of_norm_le_one (a := a) hw1.le
    exact norm_pos_iff.mp (by linarith)
  refine mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (M := 2 / (1 - ‖a‖))
    ((differentiableOn_id.sub (differentiableOn_const a)).div
      ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
      hden_ne)
    (fun w hw ↦ by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have hnum : ‖w - a‖ ≤ 2 := by
        calc ‖w - a‖ ≤ ‖w‖ + ‖a‖ := norm_sub_le w a
          _ ≤ 1 + 1 := add_le_add hw1.le ha.le
          _ = 2 := by norm_num
      have hden : 1 - ‖a‖ ≤ ‖1 - starRingEnd ℂ a * w‖ :=
        norm_one_sub_conj_mul_ge_of_norm_le_one (a := a) hw1.le
      change ‖(w - a) / (1 - starRingEnd ℂ a * w)‖ ≤ 2 / (1 - ‖a‖)
      rw [norm_div]
      exact div_le_div₀ (by positivity) hnum (by linarith) hden)
    radialSeq_pos radialSeq_lt_one tendsto_radialSeq ?_
  filter_upwards [coeFn_blaschkeFactorLp ha] with t ht
  rw [ht]
  have hden_t : 1 - starRingEnd ℂ a * toC t ≠ 0 := by
    have h := norm_one_sub_conj_mul_ge_of_norm_le_one (a := a) (z := toC t)
      (by rw [Circle.norm_coe])
    exact norm_pos_iff.mp (by linarith)
  have hcont : ContinuousAt (fun z : ℂ ↦ (z - a) / (1 - starRingEnd ℂ a * z)) (toC t) :=
    (continuousAt_id.sub continuousAt_const).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hden_t
  have hrad : Tendsto (fun n : ℕ ↦ (radialSeq n : ℂ) * toC t) atTop (𝓝 (toC t)) := by
    have h1 := ((Complex.continuous_ofReal.tendsto 1).comp tendsto_radialSeq).mul_const (toC t)
    rwa [Complex.ofReal_one, one_mul] at h1
  exact hcont.tendsto.comp hrad

/-- Every `HardyModelSpace.blaschkeFactorLp` belongs to the Hardy multiplier algebra. -/
theorem blaschkeFactorLp_mem_hardyMultiplierAlgebra (a : ℂ) :
    blaschkeFactorLp a ∈ hardyMultiplierAlgebra := by
  by_cases ha : ‖a‖ < 1
  · exact (blaschkeFactorLp_spec ha).1
  · rw [blaschkeFactorLp_of_one_le_norm (not_lt.mp ha)]
    exact one_mem hardyMultiplierAlgebra

/-- Every `HardyModelSpace.blaschkeFactorLp` is an inner multiplier. -/
theorem isInnerMultiplier_blaschkeFactorLp (a : ℂ) :
    IsInnerMultiplier (blaschkeFactorLp a) := by
  by_cases ha : ‖a‖ < 1
  · refine isInnerMultiplier_iff.mpr ⟨blaschkeFactorLp_mem_hardyMultiplierAlgebra a, ?_⟩
    filter_upwards [coeFn_blaschkeFactorLp ha] with t ht
    rw [ht]
    exact norm_blaschkeFactorFn_eq_one ha t
  · rw [blaschkeFactorLp_of_one_le_norm (not_lt.mp ha)]
    exact isInnerMultiplier_one

/-- Disk function formula for $T_{b_a} e_0$ inside $\mathbb{D}$. -/
theorem diskFunction_toeplitz_blaschkeFactorLp {a : ℂ} (ha : ‖a‖ < 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (toeplitz (blaschkeFactorLp a) (hardyBasis 0)).diskFunction z =
      (z - a) / (1 - starRingEnd ℂ a * z) :=
  (blaschkeFactorLp_spec ha).2 z (mem_ball_zero_iff.mpr hz)

/-- The model space of an elementary Blaschke factor $b_a$ ($|a| < 1$) is spanned by $k_a$. -/
theorem hardyModelSpace_blaschkeFactorLp_eq_span {a : ℂ} (ha : ‖a‖ < 1) :
    hardyModelSpace (blaschkeFactorLp a) =
      Submodule.span ℂ {HardySpace.reproducingKernel ⟨a, mem_ball_zero_iff.mpr ha⟩} := by
  let aBall : Metric.ball (0 : ℂ) 1 := ⟨a, mem_ball_zero_iff.mpr ha⟩
  let S : Submodule ℂ HardySpace := Submodule.span ℂ {HardySpace.reproducingKernel aBall}
  have hk_mem : HardySpace.reproducingKernel aBall ∈ hardyModelSpace (blaschkeFactorLp a) := by
    rw [reproducingKernel_mem_hardyModelSpace_iff (blaschkeFactorLp_mem_hardyMultiplierAlgebra a)
      aBall, diskFunction_toeplitz_blaschkeFactorLp ha ha, sub_self, zero_div]
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hk_mem))
  intro f hf
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  let f0 : HardySpace := f - S.starProjection f
  have hf0_mem : f0 ∈ hardyModelSpace (blaschkeFactorLp a) := by
    refine (hardyModelSpace (blaschkeFactorLp a)).sub_mem hf ?_
    refine (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hk_mem)) ?_
    rw [← Submodule.coe_orthogonalProjectionOnto_apply]
    exact (S.orthogonalProjectionOnto f).property
  have hf0_orth : ⟪HardySpace.reproducingKernel aBall, f0⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp
      (Submodule.starProjection_inner_eq_zero f _ (Submodule.subset_span (Set.mem_singleton _)))
  have hf0_zero : f0.diskFunction a = 0 := by
    rw [← HardySpace.inner_reproducingKernel aBall f0]
    exact hf0_orth
  obtain ⟨g, hg_eq, -⟩ :=
    exists_unique_hardyShift_sub_smul_eq_of_diskFunction_eq_zero f0 aBall.2 hf0_zero
  let h : HardySpace := g - starRingEnd ℂ a • hardyShift g
  have htoe : toeplitz (blaschkeFactorLp a) h = f0 := by
    apply Subtype.ext
    apply Lp.ext
    have hh_ae : ((h : HardySpace) : L2T) =ᵐ[μT]
        fun t ↦ (1 - starRingEnd ℂ a * toC t) * ((g : HardySpace) : L2T) t := by
      filter_upwards [Lp.coeFn_sub (g : L2T) (starRingEnd ℂ a • (hardyShift g : L2T)),
        Lp.coeFn_smul (starRingEnd ℂ a) (hardyShift g : L2T),
        coeFn_fourierLp_smul (T := 1) 1 ((g : HardySpace) : L2T)] with t hsub hsm hsh
      change ((g : L2T) - starRingEnd ℂ a • (hardyShift g : L2T)) t = _
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, coe_hardyShift_apply, hsh,
        fourier_one]
      ring
    have hf0_ae : ((f0 : HardySpace) : L2T) =ᵐ[μT]
        fun t ↦ (toC t - a) * ((g : HardySpace) : L2T) t := by
      filter_upwards [Lp.coeFn_sub (hardyShift g : L2T) (a • (g : L2T)),
        Lp.coeFn_smul a (g : L2T),
        coeFn_fourierLp_smul (T := 1) 1 ((g : HardySpace) : L2T)] with t hsub hsm hsh
      rw [← hg_eq]
      change ((hardyShift g : L2T) - a • (g : L2T)) t = _
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, coe_hardyShift_apply, hsh,
        fourier_one]
      ring
    filter_upwards [Lp.multiplicationOperator_ae (blaschkeFactorLp a) ((h : HardySpace) : L2T),
      coeFn_blaschkeFactorLp ha, hh_ae, hf0_ae] with t hm hba hh' hf0'
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
      (blaschkeFactorLp_mem_hardyMultiplierAlgebra a), hm, smul_eq_mul, hba, hh', hf0']
    have hden_ne : 1 - starRingEnd ℂ a * toC t ≠ 0 := by
      have h1 := norm_one_sub_conj_mul_ge_of_norm_le_one (a := a) (z := toC t)
        (by rw [Circle.norm_coe])
      exact norm_pos_iff.mp (by linarith)
    calc ((toC t - a) / (1 - starRingEnd ℂ a * toC t)) *
          ((1 - starRingEnd ℂ a * toC t) * ((g : HardySpace) : L2T) t)
        = (((toC t - a) / (1 - starRingEnd ℂ a * toC t)) *
            (1 - starRingEnd ℂ a * toC t)) * ((g : HardySpace) : L2T) t := by ring
      _ = (toC t - a) * ((g : HardySpace) : L2T) t := by rw [div_mul_cancel₀ _ hden_ne]
  have hf0_inner : ⟪f0, f0⟫_ℂ = 0 := by
    have hr := (mem_hardyModelSpace_iff.mp hf0_mem) h
    rwa [htoe] at hr
  have hf0_zero' : f0 = 0 := inner_self_eq_zero.mp hf0_inner
  have hf_eq : f = S.starProjection f := sub_eq_zero.mp hf0_zero'
  rw [hf_eq, ← Submodule.coe_orthogonalProjectionOnto_apply]
  exact (S.orthogonalProjectionOnto f).property

/-- Every elementary Blaschke factor $b_a$ ($|a| < 1$) has a one-dimensional model space. -/
theorem finrank_hardyModelSpace_blaschkeFactorLp {a : ℂ} (ha : ‖a‖ < 1) :
    Module.finrank ℂ (hardyModelSpace (blaschkeFactorLp a)) = 1 := by
  rw [hardyModelSpace_blaschkeFactorLp_eq_span ha]
  exact finrank_span_singleton (HardySpace.reproducingKernel_ne_zero ⟨a, mem_ball_zero_iff.mpr ha⟩)

end ElementaryBlaschke

/-! ### Finite Blaschke Products and Kronecker's Theorem -/

section FiniteBlaschkeAndKronecker

/-- Finite Blaschke product $u \prod_{j=1}^n b_{a_j}$ on $\mathbb{T}$ with $|u| = 1$ and
$|a_j| < 1$. -/
@[expose]
def blaschkeProductMultiplier (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  (u : ℂ) • (as.map fun a : Metric.ball (0 : ℂ) 1 ↦ blaschkeFactorLp a.1).prod

/-- Definitional formula for `HardyModelSpace.blaschkeProductMultiplier`. -/
theorem blaschkeProductMultiplier_def (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) :
    blaschkeProductMultiplier u as =
      (u : ℂ) • (as.map fun a : Metric.ball (0 : ℂ) 1 ↦ blaschkeFactorLp a.1).prod := (rfl)

/-- Empty finite Blaschke product equals the constant unimodular multiplier $u \cdot 1$. -/
@[simp]
theorem blaschkeProductMultiplier_nil (u : Circle) :
    blaschkeProductMultiplier u [] = (u : ℂ) • (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
  (rfl)

/-- Cons formula for `HardyModelSpace.blaschkeProductMultiplier`. -/
theorem blaschkeProductMultiplier_cons (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    (as : List (Metric.ball (0 : ℂ) 1)) :
    blaschkeProductMultiplier u (a :: as) =
      blaschkeFactorLp a.1 * blaschkeProductMultiplier u as := by
  rw [blaschkeProductMultiplier_def, blaschkeProductMultiplier_def, List.map_cons, List.prod_cons,
    mul_smul_comm]

private lemma list_prod_blaschke_spec (as : List (Metric.ball (0 : ℂ) 1)) :
    IsInnerMultiplier (as.map fun a : Metric.ball (0 : ℂ) 1 ↦ blaschkeFactorLp a.1).prod ∧
      FiniteDimensional ℂ
        (hardyModelSpace (as.map fun a : Metric.ball (0 : ℂ) 1 ↦ blaschkeFactorLp a.1).prod) ∧
        Module.finrank ℂ
            (hardyModelSpace
              (as.map fun a : Metric.ball (0 : ℂ) 1 ↦ blaschkeFactorLp a.1).prod) =
          as.length := by
  induction as with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.length_nil]
    refine ⟨isInnerMultiplier_one, ?_, ?_⟩
    · rw [hardyModelSpace_one]; infer_instance
    · rw [hardyModelSpace_one, finrank_bot]
  | cons a as ih =>
    rcases ih with ⟨hprod_in, hprod_fd, hprod_rank⟩
    rw [List.map_cons, List.prod_cons, List.length_cons]
    have ha : ‖a.1‖ < 1 := mem_ball_zero_iff.mp a.2
    have ha_in := isInnerMultiplier_blaschkeFactorLp a.1
    have ha_fd : FiniteDimensional ℂ (hardyModelSpace (blaschkeFactorLp a.1)) := by
      rw [hardyModelSpace_blaschkeFactorLp_eq_span ha]
      exact FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
    refine ⟨ha_in.mul hprod_in, ?_, ?_⟩
    · exact (finiteDimensional_hardyModelSpace_mul_iff ha_in
        hprod_in.mem_hardyMultiplierAlgebra).mpr ⟨ha_fd, hprod_fd⟩
    · rw [finrank_hardyModelSpace_mul_of_isInnerMultiplier ha_in
        hprod_in.mem_hardyMultiplierAlgebra, finrank_hardyModelSpace_blaschkeFactorLp ha,
        hprod_rank, Nat.add_comm]

/-- Every `HardyModelSpace.blaschkeProductMultiplier` is an inner multiplier. -/
theorem isInnerMultiplier_blaschkeProductMultiplier (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) :
    IsInnerMultiplier (blaschkeProductMultiplier u as) := by
  rw [blaschkeProductMultiplier_def]
  exact (list_prod_blaschke_spec as).1.smul_circle u

/-- Disk function of $T_B e_0$ for a finite Blaschke product $B = u \prod b_{a_j}$. -/
theorem diskFunction_toeplitz_blaschkeProductMultiplier (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    (toeplitz (blaschkeProductMultiplier u as) (hardyBasis 0)).diskFunction z =
      (u : ℂ) * (as.map fun a : Metric.ball (0 : ℂ) 1 ↦
        (z - a.1) / (1 - starRingEnd ℂ a.1 * z)).prod := by
  rw [blaschkeProductMultiplier_def, map_smul, smul_apply, HardySpace.diskFunction_smul]
  congr 1
  induction as with
  | nil =>
    have h1 : (1 : LinfT) = algebraMap ℂ LinfT 1 := (map_one _).symm
    rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, h1, toeplitz_algebraMap,
      one_smul, ContinuousLinearMap.id_apply, HardySpace.diskFunction_hardyBasis, pow_zero]
  | cons a as ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    have ha : ‖a.1‖ < 1 := mem_ball_zero_iff.mp a.2
    have hprod_alg := (list_prod_blaschke_spec as).1.mem_hardyMultiplierAlgebra
    rw [toeplitz_mul_analytic hprod_alg (hardyBasis 0),
      diskFunction_toeplitz_apply (blaschkeFactorLp_mem_hardyMultiplierAlgebra a.1) _ hz,
      diskFunction_toeplitz_blaschkeFactorLp ha hz, ih]

/-- Model space of any finite Blaschke product is finite-dimensional. -/
theorem finiteDimensional_hardyModelSpace_blaschkeProductMultiplier (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) :
    FiniteDimensional ℂ (hardyModelSpace (blaschkeProductMultiplier u as)) := by
  rw [blaschkeProductMultiplier_def, hardyModelSpace_smul_circle]
  exact (list_prod_blaschke_spec as).2.1

/-- Dimension of the model space of a finite Blaschke product equals its number of zeros
counted with multiplicity. -/
theorem finrank_hardyModelSpace_blaschkeProductMultiplier (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) :
    Module.finrank ℂ (hardyModelSpace (blaschkeProductMultiplier u as)) = as.length := by
  rw [blaschkeProductMultiplier_def, hardyModelSpace_smul_circle]
  exact (list_prod_blaschke_spec as).2.2

/-- Predicate asserting that $\theta \in L^\infty(\mathbb{T})$ is a finite Blaschke product. -/
@[expose]
def IsFiniteBlaschkeProduct (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : Prop :=
  ∃ (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)), θ = blaschkeProductMultiplier u as

/-- Definitional formula for `HardyModelSpace.IsFiniteBlaschkeProduct`. -/
theorem isFiniteBlaschkeProduct_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsFiniteBlaschkeProduct θ =
      (∃ (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)), θ = blaschkeProductMultiplier u as) :=
  (rfl)

/-- Characterization of `HardyModelSpace.IsFiniteBlaschkeProduct`. -/
@[grind =]
theorem isFiniteBlaschkeProduct_iff {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    IsFiniteBlaschkeProduct θ ↔
      ∃ (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)), θ = blaschkeProductMultiplier u as :=
  Iff.rfl

/-- Every finite Blaschke product is an inner multiplier. -/
theorem IsFiniteBlaschkeProduct.isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsFiniteBlaschkeProduct θ) :
    IsInnerMultiplier θ := by
  rcases hθ with ⟨u, as, rfl⟩
  exact isInnerMultiplier_blaschkeProductMultiplier u as

private def factorPhaseCircle (a : ℂ) : Circle :=
  if ha0 : a = 0 then 1
  else ⟨-(starRingEnd ℂ a / (‖a‖ : ℂ)), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_neg, norm_div, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg a),
      div_self (norm_pos_iff.mpr ha0).ne']⟩

private lemma normalizedBlaschkeFactor_eq_phase_mul_div (a w : ℂ) :
    Complex.normalizedBlaschkeFactor a w =
      (factorPhaseCircle a : ℂ) * ((w - a) / (1 - starRingEnd ℂ a * w)) := by
  by_cases ha0 : a = 0
  · simp [Complex.normalizedBlaschkeFactor_def, factorPhaseCircle, ha0]
  · simp only [Complex.normalizedBlaschkeFactor_def, factorPhaseCircle, ha0, ↓reduceIte,
      ↓reduceDIte]
    ring

private lemma list_map_prod_eq_fin_prod' {α : Type*} (f : α → ℂ) (l : List α) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact (Fin.prod_univ_succ (f := fun i : Fin (t.length + 1) ↦ f ((a :: t).get i))).symm

/-- Every `HardyModelSpace.blaschkeProductMultiplier` is a `TauCeti.IsBlaschkeMultiplier`. -/
theorem isBlaschkeMultiplier_blaschkeProductMultiplier (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) :
    IsBlaschkeMultiplier (blaschkeProductMultiplier u as) := by
  refine isBlaschkeMultiplier_iff.mpr ⟨isInnerMultiplier_blaschkeProductMultiplier u as, ?_⟩
  let z : Fin as.length → ℂ := fun i ↦ (as.get i).1
  let P : Circle := ∏ i : Fin as.length, factorPhaseCircle (z i)
  refine ⟨Fin as.length, inferInstance, u * P⁻¹, z,
    Complex.isBlaschkeSeq_of_finite fun i ↦ (as.get i).2, fun w hw ↦ ?_⟩
  rw [diskFunction_toeplitz_blaschkeProductMultiplier u as (mem_ball_zero_iff.mp hw),
    Complex.blaschkeSeqMap_def, tprod_fintype, list_map_prod_eq_fin_prod']
  have hprod : ∏ i : Fin as.length, Complex.normalizedBlaschkeFactor (z i) w =
      (P : ℂ) * ∏ i : Fin as.length, ((w - z i) / (1 - starRingEnd ℂ (z i) * w)) := by
    rw [show (P : ℂ) = ∏ i : Fin as.length, (factorPhaseCircle (z i) : ℂ) from
        map_prod (Submonoid.subtype (Submonoid.unitSphere ℂ)) _ Finset.univ,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ normalizedBlaschkeFactor_eq_phase_mul_div (z i) w
  rw [hprod, Circle.coe_mul, Circle.coe_inv, mul_assoc, ← mul_assoc _ (P : ℂ),
    inv_mul_cancel₀ (Circle.coe_ne_zero P), one_mul]

/-- Every elementary Blaschke factor $b_a$ ($|a| < 1$) is a `TauCeti.IsBlaschkeMultiplier`. -/
theorem isBlaschkeMultiplier_blaschkeFactorLp {a : ℂ} (ha : ‖a‖ < 1) :
    IsBlaschkeMultiplier (blaschkeFactorLp a) := by
  have heq : blaschkeFactorLp a = blaschkeProductMultiplier 1 [⟨a, mem_ball_zero_iff.mpr ha⟩] := by
    simp [blaschkeProductMultiplier_def]
  rw [heq]
  exact isBlaschkeMultiplier_blaschkeProductMultiplier 1 _

/-- Every finite Blaschke product is a Blaschke multiplier. -/
theorem IsFiniteBlaschkeProduct.isBlaschkeMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsFiniteBlaschkeProduct θ) :
    IsBlaschkeMultiplier θ := by
  rcases hθ with ⟨u, as, rfl⟩
  exact isBlaschkeMultiplier_blaschkeProductMultiplier u as

/-- Any analytic multiplier whose disk function agrees on $\mathbb{D}$ with a `[Fintype ι]`
Blaschke product `Complex.blaschkeSeqMap u z` equals a
`HardyModelSpace.blaschkeProductMultiplier` with `Fintype.card ι` factors. -/
theorem exists_blaschkeProductMultiplier_of_eq_blaschkeSeqMap_fintype
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : b ∈ hardyMultiplierAlgebra)
    {ι : Type*} [Fintype ι] {u : Circle} {z : ι → ℂ} (hz : ∀ i, z i ∈ Metric.ball (0 : ℂ) 1)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (toeplitz b (hardyBasis 0)).diskFunction w = Complex.blaschkeSeqMap u z w) :
    ∃ (u' : Circle) (as : List (Metric.ball (0 : ℂ) 1)),
      as.length = Fintype.card ι ∧ b = blaschkeProductMultiplier u' as := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let as : List (Metric.ball (0 : ℂ) 1) :=
    List.ofFn fun j : Fin (Fintype.card ι) ↦ ⟨z (e j), hz (e j)⟩
  let P : Circle := ∏ i : ι, factorPhaseCircle (z i)
  refine ⟨u * P, as, by simp [as], ?_⟩
  refine eq_of_eqOn_diskFunction_toeplitz hb
    (isInnerMultiplier_blaschkeProductMultiplier (u * P) as).mem_hardyMultiplierAlgebra
    fun w hw ↦ ?_
  rw [heq w hw, Complex.blaschkeSeqMap_def, tprod_fintype,
    diskFunction_toeplitz_blaschkeProductMultiplier (u * P) as (mem_ball_zero_iff.mp hw)]
  have hlist : (as.map fun a : Metric.ball (0 : ℂ) 1 ↦
      (w - a.1) / (1 - starRingEnd ℂ a.1 * w)).prod =
      ∏ i : ι, ((w - z i) / (1 - starRingEnd ℂ (z i) * w)) := by
    simp only [as, List.map_ofFn, List.prod_ofFn]
    exact e.prod_comp fun i ↦ (w - z i) / (1 - starRingEnd ℂ (z i) * w)
  have hprod : ∏ i : ι, Complex.normalizedBlaschkeFactor (z i) w =
      (P : ℂ) * ∏ i : ι, ((w - z i) / (1 - starRingEnd ℂ (z i) * w)) := by
    rw [show (P : ℂ) = ∏ i : ι, (factorPhaseCircle (z i) : ℂ) from
        map_prod (Submonoid.subtype (Submonoid.unitSphere ℂ)) _ Finset.univ,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ normalizedBlaschkeFactor_eq_phase_mul_div (z i) w
  rw [hlist, hprod, Circle.coe_mul, mul_assoc]

/-- Any analytic multiplier whose disk function agrees on $\mathbb{D}$ with a `[Finite ι]`
Blaschke product `Complex.blaschkeSeqMap u z` equals a
`HardyModelSpace.blaschkeProductMultiplier` with `Nat.card ι` factors. -/
theorem exists_blaschkeProductMultiplier_of_eq_blaschkeSeqMap
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : b ∈ hardyMultiplierAlgebra)
    {ι : Type*} [Finite ι] {u : Circle} {z : ι → ℂ} (hz : ∀ i, z i ∈ Metric.ball (0 : ℂ) 1)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (toeplitz b (hardyBasis 0)).diskFunction w = Complex.blaschkeSeqMap u z w) :
    ∃ (u' : Circle) (as : List (Metric.ball (0 : ℂ) 1)),
      as.length = Nat.card ι ∧ b = blaschkeProductMultiplier u' as := by
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card]
  exact exists_blaschkeProductMultiplier_of_eq_blaschkeSeqMap_fintype hb hz heq

/-- Any analytic multiplier whose disk function agrees on $\mathbb{D}$ with a finite-index
`Complex.blaschkeSeqMap u z` is a finite Blaschke product. -/
theorem isFiniteBlaschkeProduct_of_eq_blaschkeSeqMap
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : b ∈ hardyMultiplierAlgebra)
    {ι : Type*} [Finite ι] {u : Circle} {z : ι → ℂ} (hz : ∀ i, z i ∈ Metric.ball (0 : ℂ) 1)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (toeplitz b (hardyBasis 0)).diskFunction w = Complex.blaschkeSeqMap u z w) :
    IsFiniteBlaschkeProduct b := by
  obtain ⟨u', as, -, hb_eq⟩ := exists_blaschkeProductMultiplier_of_eq_blaschkeSeqMap hb hz heq
  exact ⟨u', as, hb_eq⟩

/-- Any analytic multiplier whose disk function agrees on $\mathbb{D}$ with a finite-index
`Complex.blaschkeSeqMap u z` has a finite-dimensional model space. -/
theorem finiteDimensional_hardyModelSpace_of_eq_blaschkeSeqMap
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : b ∈ hardyMultiplierAlgebra)
    {ι : Type*} [Finite ι] {u : Circle} {z : ι → ℂ} (hz : ∀ i, z i ∈ Metric.ball (0 : ℂ) 1)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (toeplitz b (hardyBasis 0)).diskFunction w = Complex.blaschkeSeqMap u z w) :
    FiniteDimensional ℂ (hardyModelSpace b) := by
  obtain ⟨u', as, -, rfl⟩ := exists_blaschkeProductMultiplier_of_eq_blaschkeSeqMap hb hz heq
  exact finiteDimensional_hardyModelSpace_blaschkeProductMultiplier u' as

/-- Any analytic multiplier whose disk function agrees on $\mathbb{D}$ with a `[Finite ι]`
Blaschke product `Complex.blaschkeSeqMap u z` has $\dim_{\mathbb{C}} K_b = |\iota|$. -/
theorem finrank_hardyModelSpace_of_eq_blaschkeSeqMap
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : b ∈ hardyMultiplierAlgebra)
    {ι : Type*} [Finite ι] {u : Circle} {z : ι → ℂ} (hz : ∀ i, z i ∈ Metric.ball (0 : ℂ) 1)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (toeplitz b (hardyBasis 0)).diskFunction w = Complex.blaschkeSeqMap u z w) :
    Module.finrank ℂ (hardyModelSpace b) = Nat.card ι := by
  obtain ⟨u', as, hlen, rfl⟩ := exists_blaschkeProductMultiplier_of_eq_blaschkeSeqMap hb hz heq
  rw [finrank_hardyModelSpace_blaschkeProductMultiplier, hlen]

/-- `[Fintype ι]` variant of `HardyModelSpace.finrank_hardyModelSpace_of_eq_blaschkeSeqMap`. -/
theorem finrank_hardyModelSpace_of_eq_blaschkeSeqMap_fintype
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : b ∈ hardyMultiplierAlgebra)
    {ι : Type*} [Fintype ι] {u : Circle} {z : ι → ℂ} (hz : ∀ i, z i ∈ Metric.ball (0 : ℂ) 1)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (toeplitz b (hardyBasis 0)).diskFunction w = Complex.blaschkeSeqMap u z w) :
    Module.finrank ℂ (hardyModelSpace b) = Fintype.card ι := by
  rw [← Nat.card_eq_fintype_card]
  exact finrank_hardyModelSpace_of_eq_blaschkeSeqMap hb hz heq

/-- The constant multiplier $1$ is a finite Blaschke product (positive witness). -/
theorem isFiniteBlaschkeProduct_one :
    IsFiniteBlaschkeProduct (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
  ⟨1, [], by simp⟩

/-- Every `HardyModelSpace.blaschkeFactorLp` is a finite Blaschke product when $|a| < 1$
(positive witness). -/
theorem isFiniteBlaschkeProduct_blaschkeFactorLp {a : ℂ} (ha : ‖a‖ < 1) :
    IsFiniteBlaschkeProduct (blaschkeFactorLp a) :=
  ⟨1, [⟨a, mem_ball_zero_iff.mpr ha⟩], by simp [blaschkeProductMultiplier_def]⟩

/-- Every `HardyModelSpace.blaschkeProductMultiplier` satisfies
`HardyModelSpace.IsFiniteBlaschkeProduct`. -/
theorem isFiniteBlaschkeProduct_blaschkeProductMultiplier (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) :
    IsFiniteBlaschkeProduct (blaschkeProductMultiplier u as) :=
  ⟨u, as, rfl⟩

private lemma exists_blaschkeProduct_of_finrank_eq :
    ∀ (n : ℕ) (θ : LinfT), IsInnerMultiplier θ → FiniteDimensional ℂ (hardyModelSpace θ) →
      Module.finrank ℂ (hardyModelSpace θ) = n →
        ∃ (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)),
          as.length = n ∧ θ = blaschkeProductMultiplier u as
  | 0, θ, hθ, _, hn => by
    have hbot : hardyModelSpace θ = ⊥ := Submodule.finrank_eq_zero.mp hn
    obtain ⟨u, hu⟩ := (hardyModelSpace_eq_bot_iff_exists_circle_smul_one hθ).mp hbot
    exact ⟨u, [], rfl, hu⟩
  | n + 1, θ, hθ, hfd, hn => by
    have : FiniteDimensional ℂ (hardyModelSpace θ) := hfd
    have : Nontrivial (hardyModelSpace θ) :=
      Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hn]; exact Nat.succ_pos n)
    obtain ⟨μ, hμ⟩ :=
      Module.End.exists_eigenvalue (ContinuousLinearMap.adjoint (compressedShift θ)).toLinearMap
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv.2
    have hv_mu : ContinuousLinearMap.adjoint (compressedShift θ) v = μ • v := hv.apply_eq_smul
    have hpow_eq (k : ℕ) :
        ((ContinuousLinearMap.adjoint (compressedShift θ)) ^ k) v = μ ^ k • v := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
          map_smul, hv_mu, smul_smul, pow_succ]
    have hμ_lt : ‖μ‖ < 1 := by
      by_contra hge
      rw [not_lt] at hge
      have hpow (k : ℕ) :
          ‖((ContinuousLinearMap.adjoint (compressedShift θ)) ^ k) v‖ = ‖μ‖ ^ k * ‖v‖ := by
        rw [hpow_eq k, norm_smul, norm_pow]
      have hlim := tendsto_norm_adjoint_compressedShift_pow_apply hθ.mem_hardyMultiplierAlgebra v
      simp_rw [hpow] at hlim
      have hle (k : ℕ) : ‖v‖ ≤ ‖μ‖ ^ k * ‖v‖ := by
        have hp : 1 ≤ ‖μ‖ ^ k := one_le_pow₀ hge
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (norm_nonneg v)
      have hv0 : ‖v‖ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle
      exact (norm_pos_iff.mpr hv_ne).not_ge hv0
    let a : ℂ := starRingEnd ℂ μ
    have ha : ‖a‖ < 1 := by simpa only [a, Complex.norm_conj] using hμ_lt
    have hv_eq : ContinuousLinearMap.adjoint (compressedShift θ) v = starRingEnd ℂ a • v := by
      simpa only [a, Complex.conj_conj] using hv_mu
    have hzero : (toeplitz θ (hardyBasis 0)).diskFunction a = 0 :=
      (mem_pointSpectrum_adjoint_compressedShift_iff_of_norm_lt_one
        hθ.mem_hardyMultiplierAlgebra ha).mp ⟨v, hv_ne, hv_eq⟩
    have hk_mem : HardySpace.reproducingKernel ⟨a, mem_ball_zero_iff.mpr ha⟩ ∈
        hardyModelSpace θ :=
      (reproducingKernel_mem_hardyModelSpace_iff hθ.mem_hardyMultiplierAlgebra _).mpr hzero
    have hle : hardyModelSpace (blaschkeFactorLp a) ≤ hardyModelSpace θ := by
      rw [hardyModelSpace_blaschkeFactorLp_eq_span ha]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hk_mem)
    obtain ⟨φ, hφ, hθ_eq⟩ :=
      (hardyModelSpace_le_iff_exists_isInnerMultiplier_mul
        (isInnerMultiplier_blaschkeFactorLp a) hθ).mp hle
    have hφ_fd : FiniteDimensional ℂ (hardyModelSpace φ) := by
      have hmul_fd : FiniteDimensional ℂ (hardyModelSpace (blaschkeFactorLp a * φ)) := by
        rw [← hθ_eq]; exact hfd
      exact ((finiteDimensional_hardyModelSpace_mul_iff (isInnerMultiplier_blaschkeFactorLp a)
        hφ.mem_hardyMultiplierAlgebra).mp hmul_fd).2
    have ha_fd : FiniteDimensional ℂ (hardyModelSpace (blaschkeFactorLp a)) := by
      rw [hardyModelSpace_blaschkeFactorLp_eq_span ha]
      exact FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
    have hφ_rank : Module.finrank ℂ (hardyModelSpace φ) = n := by
      have hadd := finrank_hardyModelSpace_mul_of_isInnerMultiplier
        (isInnerMultiplier_blaschkeFactorLp a) hφ.mem_hardyMultiplierAlgebra
      rw [← hθ_eq, hn, finrank_hardyModelSpace_blaschkeFactorLp ha] at hadd
      omega
    obtain ⟨u, as, has_len, hφ_eq⟩ := exists_blaschkeProduct_of_finrank_eq n φ hφ hφ_fd hφ_rank
    let aBall : Metric.ball (0 : ℂ) 1 := ⟨a, mem_ball_zero_iff.mpr ha⟩
    refine ⟨u, aBall :: as, by simp [has_len], ?_⟩
    rw [blaschkeProductMultiplier_cons, ← hφ_eq, hθ_eq]

/-- **Kronecker's theorem for model spaces.** An inner multiplier $\theta$ has a
finite-dimensional model space $K_\theta$ if and only if $\theta$ is a finite Blaschke product. -/
theorem finiteDimensional_hardyModelSpace_iff_isFiniteBlaschkeProduct
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    FiniteDimensional ℂ (hardyModelSpace θ) ↔ IsFiniteBlaschkeProduct θ := by
  constructor
  · intro hfd
    obtain ⟨u, as, _, hθ_eq⟩ :=
      exists_blaschkeProduct_of_finrank_eq (Module.finrank ℂ (hardyModelSpace θ)) θ hθ hfd rfl
    exact ⟨u, as, hθ_eq⟩
  · rintro ⟨u, as, rfl⟩
    exact finiteDimensional_hardyModelSpace_blaschkeProductMultiplier u as

/-- Every inner multiplier $\theta$ with finite-dimensional model space $K_\theta$ is a
Blaschke multiplier. -/
theorem isBlaschkeMultiplier_of_finiteDimensional_hardyModelSpace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (hfd : FiniteDimensional ℂ (hardyModelSpace θ)) :
    IsBlaschkeMultiplier θ :=
  ((finiteDimensional_hardyModelSpace_iff_isFiniteBlaschkeProduct hθ).mp hfd).isBlaschkeMultiplier

/-- If $\theta = u \prod_{j=1}^n b_{a_j}$, then $\dim K_\theta = n$. -/
theorem finrank_hardyModelSpace_of_eq_blaschkeProductMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {u : Circle} {as : List (Metric.ball (0 : ℂ) 1)}
    (hθ : θ = blaschkeProductMultiplier u as) :
    Module.finrank ℂ (hardyModelSpace θ) = as.length := by
  rw [hθ]
  exact finrank_hardyModelSpace_blaschkeProductMultiplier u as

/-- Atomic singular inner functions $S_c$ ($c > 0$) are not finite Blaschke products
(negative witness). -/
theorem not_isFiniteBlaschkeProduct_atomicSingularInner {c : ℝ} (hc : 0 < c) :
    ¬ IsFiniteBlaschkeProduct (atomicSingularInner c) := by
  rintro ⟨u, as, hθ_eq⟩
  have has_nil : as = [] := by
    by_contra hne
    obtain ⟨a, has⟩ := List.exists_mem_of_ne_nil as hne
    have ha : ‖a.1‖ < 1 := mem_ball_zero_iff.mp a.2
    have hzero : (toeplitz (atomicSingularInner c) (hardyBasis 0)).diskFunction a.1 = 0 := by
      rw [hθ_eq, diskFunction_toeplitz_blaschkeProductMultiplier u as ha]
      have hmem : (0 : ℂ) ∈ as.map fun b : Metric.ball (0 : ℂ) 1 ↦
          (a.1 - b.1) / (1 - starRingEnd ℂ b.1 * a.1) :=
        List.mem_map.mpr ⟨a, has, by rw [sub_self, zero_div]⟩
      rw [List.prod_eq_zero hmem, mul_zero]
    rw [diskFunction_toeplitz_atomicSingularInner c hc.le (hardyBasis 0) ha,
      HardySpace.diskFunction_hardyBasis] at hzero
    simp only [pow_zero, mul_one] at hzero
    exact Complex.exp_ne_zero _ hzero
  subst has_nil
  have h0 := congrArg (fun φ : LinfT ↦ (toeplitz φ (hardyBasis 0)).diskFunction 0) hθ_eq
  have hhalf := congrArg (fun φ : LinfT ↦ (toeplitz φ (hardyBasis 0)).diskFunction (1 / 2)) hθ_eq
  rw [diskFunction_toeplitz_atomicSingularInner c hc.le (hardyBasis 0) (by norm_num),
    diskFunction_toeplitz_blaschkeProductMultiplier u [] (by norm_num)] at h0
  rw [diskFunction_toeplitz_atomicSingularInner c hc.le (hardyBasis 0) (by norm_num),
    diskFunction_toeplitz_blaschkeProductMultiplier u [] (by norm_num)] at hhalf
  simp only [HardySpace.diskFunction_hardyBasis, pow_zero, List.map_nil, List.prod_nil, mul_one]
    at h0 hhalf
  have hexp_eq : Complex.exp (-(c : ℂ)) = Complex.exp (-3 * (c : ℂ)) := by
    have h0' : Complex.exp (-(c : ℂ)) = (u : ℂ) := by
      convert h0 using 2
      ring
    have hhalf' : Complex.exp (-3 * (c : ℂ)) = (u : ℂ) := by
      convert hhalf using 2
      ring
    exact h0'.trans hhalf'.symm
  have hnorm_eq := congrArg norm hexp_eq
  simp only [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re] at hnorm_eq
  have hre : (-3 * (c : ℂ)).re = -3 * c := by simp
  rw [hre] at hnorm_eq
  have heq : -c = -3 * c := Real.exp_injective hnorm_eq
  linarith

/-- Model space of an atomic singular inner function $S_c$ ($c > 0$) is infinite-dimensional
(negative witness). -/
theorem not_finiteDimensional_hardyModelSpace_atomicSingularInner {c : ℝ} (hc : 0 < c) :
    ¬ FiniteDimensional ℂ (hardyModelSpace (atomicSingularInner c)) := by
  intro hfd
  have hfb := (finiteDimensional_hardyModelSpace_iff_isFiniteBlaschkeProduct
    (isInnerMultiplier_atomicSingularInner c hc.le)).mp hfd
  exact not_isFiniteBlaschkeProduct_atomicSingularInner hc hfb

end FiniteBlaschkeAndKronecker

end HardyModelSpace
