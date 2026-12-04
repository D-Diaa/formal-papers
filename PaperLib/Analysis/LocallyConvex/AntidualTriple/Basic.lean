/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.PointwiseConvergence
public import TauCeti.Analysis.LocallyConvex.PointwiseConvergence

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Topological Antiduals, Rigged Hilbert Triples, and Dual Operator Extensions

This module develops the topological antidual $\Phi^\times = (\Phi \to_{\mathrm{SL},\star}
\mathbb{K})$ for a locally convex (or general topological) vector space $\Phi$ over $\mathbb{K} \in
\{\mathbb{R}, \mathbb{C}\}$, the associated rigged Hilbert / antidual Gelfand triple $\Phi
\hookrightarrow H \hookrightarrow \Phi^\times$, and adjoint extensions of continuous operators on
$\Phi$ to $\Phi^\times$, proved under standard Lean axioms.

1. **Antidual Gelfand embeddings (strong and weak-$*$ topologies)**:
   Given $\iota : \Phi \toL[\mathbb{K}] H$ into an inner product space $H$, the map
   `LocallyConvex.antidualGelfand` sends $h \in H$ to the continuous conjugate-linear functional
   $\varphi \mapsto \langle \iota \varphi, h \rangle_{\mathbb{K}}$ in the strong antidual
   $\Phi \to_{\mathrm{SL}}[\overline{\cdot}] \mathbb{K}$, and `LocallyConvex.antidualGelfandWeak`
   is its composition into the pointwise-convergence (weak-$*$) antidual
   $\Phi \to_{\mathrm{SL,pt}}[\overline{\cdot}] \mathbb{K}$. Over $\mathbb{K}$, both embeddings
   are $\mathbb{K}$-linear, satisfy `‖antidualGelfand ι‖ = ‖ι‖` for seminormed $\Phi$, are
   injective iff `DenseRange ι` when $H$ is a Hilbert space, and have weak-$*$ dense range
   whenever $\iota$ is injective (`LocallyConvex.denseRange_antidualGelfandWeak`).
2. **Antidual operator extensions and adjoint intertwining**:
   `LocallyConvex.antidualExtensionStrong` and `LocallyConvex.antidualExtensionWeak` send
   $T : \Phi \toL[\mathbb{K}] \Phi$ to $F \mapsto F \circ T$, enjoying contravariant
   functoriality (`id`, `comp`, `pow`), additivity, conjugate-linear scalar homogeneity
   ($c \cdot T \mapsto \overline{c} \cdot T^\times$), adjoint intertwining
   `LocallyConvex.antidualExtension_dual_eq`, and generalized eigenvector preservation.
3. **Strong-vs-weak-$*$ topology contrast and coordinate swap witness**:
   On $\Phi = H = \ell^2(\mathbb{N})$, `LocallyConvex.antidualGelfand` of the identity is an
   isometry (`LocallyConvex.isometry_antidualGelfand_id`) whereas
   `LocallyConvex.antidualGelfandWeak` fails to be `Topology.IsInducing`
   (`LocallyConvex.not_isInducing_antidualGelfandWeak_lpNat`). On $\mathbb{K}^2$, the swap
   operator extends non-trivially to $(\mathbb{K}^2)^\times$. Infinite-dimensional Fréchet
   witnesses on $s(\mathbb{Z}) \hookrightarrow \ell^2(\mathbb{Z}) \hookrightarrow
   s(\mathbb{Z})^\times$ are established in
   `PaperLib.Analysis.LocallyConvex.AntidualTriple.RapidlyDecreasing`.

## Main declarations

- `LocallyConvex.antidualGelfand`, `LocallyConvex.antidualGelfand_def`,
  `LocallyConvex.antidualGelfand_apply`, `LocallyConvex.antidualGelfand_comp_apply`,
  `LocallyConvex.antidualGelfandWeak`, `LocallyConvex.antidualGelfandWeak_def`,
  `LocallyConvex.antidualGelfandWeak_apply`,
  `LocallyConvex.toPointwiseConvergenceCLM_antidualGelfand`,
  `LocallyConvex.norm_antidualGelfand_le`, `LocallyConvex.norm_antidualGelfand`,
  `LocallyConvex.isometry_antidualGelfand_id`
- `LocallyConvex.antidualGelfand_injective`,
  `LocallyConvex.antidualGelfand_injective_iff_denseRange`,
  `LocallyConvex.antidualGelfandWeak_injective`,
  `LocallyConvex.antidualGelfandWeak_injective_iff_denseRange`,
  `LocallyConvex.antidualGelfand_comp_injective_iff`,
  `LocallyConvex.antidualWeak_strongDual_eq_eval`,
  `LocallyConvex.denseRange_antidualGelfandWeak`,
  `LocallyConvex.denseRange_antidualGelfandWeak_comp`
- `LocallyConvex.antidualExtensionStrong`, `LocallyConvex.antidualExtensionStrong_def`,
  `LocallyConvex.antidualExtensionStrong_apply`, `LocallyConvex.antidualExtensionStrong_id`,
  `LocallyConvex.antidualExtensionStrong_comp`, `LocallyConvex.antidualExtensionStrong_pow`,
  `LocallyConvex.antidualExtensionStrong_add`, `LocallyConvex.antidualExtensionStrong_neg`,
  `LocallyConvex.antidualExtensionStrong_sub`, `LocallyConvex.antidualExtensionStrong_smul`,
  `LocallyConvex.antidualExtensionWeak`, `LocallyConvex.antidualExtensionWeak_def`,
  `LocallyConvex.antidualExtensionWeak_apply`, `LocallyConvex.antidualExtensionWeak_id`,
  `LocallyConvex.antidualExtensionWeak_comp`, `LocallyConvex.antidualExtensionWeak_pow`,
  `LocallyConvex.antidualExtensionWeak_add`, `LocallyConvex.antidualExtensionWeak_neg`,
  `LocallyConvex.antidualExtensionWeak_sub`, `LocallyConvex.antidualExtensionWeak_smul`,
  `LocallyConvex.toPointwiseConvergenceCLM_antidualExtension`
- `LocallyConvex.antidualExtension_dual_eq`,
  `LocallyConvex.antidualExtensionStrong_comp_antidualGelfand`,
  `LocallyConvex.antidualExtensionStrong_comp_adjoint_of_intertwine`,
  `LocallyConvex.antidualExtensionWeak_dual_eq`,
  `LocallyConvex.antidualExtensionWeak_comp_antidualGelfandWeak`,
  `LocallyConvex.antidualExtensionStrong_eigenvector_of_dual`
- `LocallyConvex.not_isInducing_antidualGelfandWeak_lpNat`,
  `LocallyConvex.euclideanFin2Swap`,
  `LocallyConvex.exists_antidualExtensionStrong_sub_id_ne_zero_euclideanFin2`
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal lp

namespace LocallyConvex

/-! ### Antidual Gelfand embeddings (strong and weak-* topologies) -/

section AntidualGelfand

variable {𝕜 Φ : Type*} [RCLike 𝕜] [AddCommGroup Φ] [Module 𝕜 Φ] [TopologicalSpace Φ]

section SeminormedTarget

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The antidual Gelfand embedding $H \to \Phi^\times$ associated with a continuous linear map
$\iota : \Phi \toL[\mathbb{K}] H$, sending $h \in H$ to the continuous conjugate-linear
functional $\varphi \mapsto \langle \iota \varphi, h \rangle_{\mathbb{K}}$ in the strong antidual
$\Phi \to_{\mathrm{SL}}[\overline{\cdot}] \mathbb{K}$. -/
noncomputable def antidualGelfand (ι : Φ →L[𝕜] H) : H →L[𝕜] (Φ →SL[starRingEnd 𝕜] 𝕜) :=
  (ContinuousLinearMap.precomp 𝕜 ι).comp (innerSLFlip 𝕜)

/-- Definitional characterization of `LocallyConvex.antidualGelfand`. -/
theorem antidualGelfand_def (ι : Φ →L[𝕜] H) :
    antidualGelfand ι = (ContinuousLinearMap.precomp 𝕜 ι).comp (innerSLFlip 𝕜) := rfl

/-- Evaluation formula for `LocallyConvex.antidualGelfand`: `antidualGelfand ι h φ = ⟪ι φ, h⟫_𝕜`. -/
@[simp, grind =]
theorem antidualGelfand_apply (ι : Φ →L[𝕜] H) (h : H) (φ : Φ) :
    antidualGelfand ι h φ = ⟪ι φ, h⟫_𝕜 := rfl

/-- Compatibility of `antidualGelfand ι` with the inner product on $H$. -/
theorem antidualGelfand_comp_apply (ι : Φ →L[𝕜] H) (ψ φ : Φ) :
    antidualGelfand ι (ι ψ) φ = ⟪ι φ, ι ψ⟫_𝕜 := rfl

/-- Hermitian symmetry of the pairing $\varphi \mapsto \langle \iota \varphi, \iota \psi \rangle$
realized by `antidualGelfand ι`. -/
theorem antidualGelfand_comp_conj (ι : Φ →L[𝕜] H) (ψ φ : Φ) :
    antidualGelfand ι (ι ψ) φ = starRingEnd 𝕜 (antidualGelfand ι (ι φ) ψ) := by
  simp only [antidualGelfand_apply, inner_conj_symm]

/-- Quadratic norm identity for `antidualGelfand ι` on $\iota(\Phi)$. -/
theorem antidualGelfand_comp_self (ι : Φ →L[𝕜] H) (φ : Φ) :
    antidualGelfand ι (ι φ) φ = (‖ι φ‖ : 𝕜) ^ 2 := by
  simp only [antidualGelfand_apply, inner_self_eq_norm_sq_to_K]

/-- Weak-$*$ (pointwise convergence) antidual Gelfand embedding
$H \to \Phi^\times_{\mathrm{pt}}$, sending $h \in H$ to
$\varphi \mapsto \langle \iota \varphi, h \rangle_{\mathbb{K}}$ in
$\Phi \to_{\mathrm{SL,pt}}[\overline{\cdot}] \mathbb{K}$. -/
noncomputable def antidualGelfandWeak [ContinuousSMul 𝕜 Φ] (ι : Φ →L[𝕜] H) :
    H →L[𝕜] (Φ →SLₚₜ[starRingEnd 𝕜] 𝕜) :=
  (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (starRingEnd 𝕜) Φ 𝕜).comp (antidualGelfand ι)

/-- Definitional characterization of `LocallyConvex.antidualGelfandWeak`. -/
theorem antidualGelfandWeak_def [ContinuousSMul 𝕜 Φ] (ι : Φ →L[𝕜] H) :
    antidualGelfandWeak ι =
      (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (starRingEnd 𝕜) Φ 𝕜).comp
        (antidualGelfand ι) := rfl

/-- Evaluation formula for `LocallyConvex.antidualGelfandWeak`. -/
@[simp, grind =]
theorem antidualGelfandWeak_apply [ContinuousSMul 𝕜 Φ] (ι : Φ →L[𝕜] H) (h : H) (φ : Φ) :
    antidualGelfandWeak ι h φ = ⟪ι φ, h⟫_𝕜 := rfl

/-- Coercing `antidualGelfand ι h` from the strong to the pointwise-convergence antidual yields
`antidualGelfandWeak ι h`. -/
@[simp]
theorem toPointwiseConvergenceCLM_antidualGelfand [ContinuousSMul 𝕜 Φ] (ι : Φ →L[𝕜] H) (h : H) :
    ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (starRingEnd 𝕜) Φ 𝕜 (antidualGelfand ι h) =
      antidualGelfandWeak ι h := rfl

end SeminormedTarget

section NormedSource

variable {Ψ H : Type*} [SeminormedAddCommGroup Ψ] [NormedSpace 𝕜 Ψ]
  [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Upper bound `‖antidualGelfand ι‖ ≤ ‖ι‖` when `Ψ` is seminormed. -/
theorem norm_antidualGelfand_le (ι : Ψ →L[𝕜] H) : ‖antidualGelfand ι‖ ≤ ‖ι‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
  rw [antidualGelfand_apply, mul_right_comm]
  exact (norm_inner_le_norm (ι ψ) h).trans
    (mul_le_mul_of_nonneg_right (ι.le_opNorm ψ) (norm_nonneg h))

/-- When `Ψ` is seminormed, the operator norm of `antidualGelfand ι : H →L[𝕜] Ψ^×` equals `‖ι‖`. -/
@[simp]
theorem norm_antidualGelfand (ι : Ψ →L[𝕜] H) : ‖antidualGelfand ι‖ = ‖ι‖ := by
  refine le_antisymm (norm_antidualGelfand_le ι)
    (ContinuousLinearMap.opNorm_le_bound ι (norm_nonneg (antidualGelfand ι)) fun ψ ↦ ?_)
  have h := (antidualGelfand ι).le_opNorm₂ (ι ψ) ψ
  rw [antidualGelfand_apply, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_norm, sq, mul_right_comm] at h
  rcases (norm_nonneg (ι ψ)).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right h hpos

end NormedSource

section NormedTarget

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- For $\Phi = H$ ($\iota = \mathrm{id}$), `antidualGelfand (.id 𝕜 H)` is an isometry into the
strong antidual $H^\times$. -/
theorem isometry_antidualGelfand_id :
    Isometry (antidualGelfand (ContinuousLinearMap.id 𝕜 H)) := by
  refine AddMonoidHomClass.isometry_of_norm
    (antidualGelfand (ContinuousLinearMap.id 𝕜 H)) fun h ↦ ?_
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_) ?_
  · simpa only [antidualGelfand_apply, ContinuousLinearMap.id_apply, mul_comm] using
      norm_inner_le_norm (𝕜 := 𝕜) x h
  · rcases eq_or_ne h 0 with rfl | hh
    · simp
    · have hle := (antidualGelfand (ContinuousLinearMap.id 𝕜 H) h).le_opNorm h
      rw [antidualGelfand_apply, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K,
        norm_pow, RCLike.norm_ofReal, abs_norm, sq] at hle
      exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hh)

/-- If $\iota : \Phi \toL[\mathbb{K}] H$ has dense range in the normed inner product space $H$,
then `antidualGelfand ι : H →L[𝕜] Φ^×` is injective. -/
theorem antidualGelfand_injective (ι : Φ →L[𝕜] H) (hι : DenseRange ι) :
    Function.Injective (antidualGelfand ι) := by
  refine (injective_iff_map_eq_zero _).2 fun h hh ↦ hι.eq_zero_of_inner_right 𝕜 fun φ ↦ ?_
  simpa only [antidualGelfand_apply, zero_apply] using congr($hh φ)

/-- If $\iota : \Phi \toL[\mathbb{K}] H$ has dense range in the normed inner product space $H$,
then `antidualGelfandWeak ι : H →L[𝕜] Φ^×_pt` is injective. -/
theorem antidualGelfandWeak_injective [ContinuousSMul 𝕜 Φ] (ι : Φ →L[𝕜] H) (hι : DenseRange ι) :
    Function.Injective (antidualGelfandWeak ι) := by
  refine (injective_iff_map_eq_zero _).2 fun h hh ↦ hι.eq_zero_of_inner_right 𝕜 fun φ ↦ ?_
  simpa only [antidualGelfandWeak_apply, zero_apply] using congr($hh φ)

/-- When $H$ is complete (a Hilbert space), `antidualGelfand ι` is injective if and only if
$\iota$ has dense range. -/
theorem antidualGelfand_injective_iff_denseRange [CompleteSpace H] (ι : Φ →L[𝕜] H) :
    Function.Injective (antidualGelfand ι) ↔ DenseRange ι := by
  refine ⟨fun hinj ↦ ?_, antidualGelfand_injective ι⟩
  let S : Submodule 𝕜 H := LinearMap.range ι.toLinearMap
  have hS_orth : Sᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro h hh
    rw [Submodule.mem_bot]
    refine hinj ?_
    ext φ
    rw [antidualGelfand_apply, map_zero, zero_apply]
    exact ((S.mem_orthogonal h).mp hh) (ι φ) ⟨φ, rfl⟩
  have hS_closure : S.topologicalClosure = ⊤ := by
    rw [← S.orthogonal_orthogonal_eq_closure, hS_orth]
    simp
  rw [DenseRange, show Set.range ι = (S : Set H) by ext y; simp [S], dense_iff_closure_eq]
  simpa [Submodule.topologicalClosure_coe, SetLike.ext'_iff] using hS_closure

/-- When $H$ is complete (a Hilbert space), `antidualGelfandWeak ι` is injective if and only if
$\iota$ has dense range. -/
theorem antidualGelfandWeak_injective_iff_denseRange [ContinuousSMul 𝕜 Φ] [CompleteSpace H]
    (ι : Φ →L[𝕜] H) : Function.Injective (antidualGelfandWeak ι) ↔ DenseRange ι := by
  refine ⟨fun hinj ↦ (antidualGelfand_injective_iff_denseRange ι).mp fun h₁ h₂ heq ↦ hinj ?_,
    antidualGelfandWeak_injective ι⟩
  ext φ
  exact congr($heq φ)

/-- The composite `(antidualGelfand ι).comp ι : Φ →L[𝕜] Φ^×` is injective if and only if $\iota$
is injective. -/
theorem antidualGelfand_comp_injective_iff (ι : Φ →L[𝕜] H) :
    Function.Injective ((antidualGelfand ι).comp ι) ↔ Function.Injective ι := by
  refine ⟨fun h ↦ (ContinuousLinearMap.coe_comp (antidualGelfand ι) ι ▸ h).of_comp, fun hι ↦ ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun φ hφ ↦ (injective_iff_map_eq_zero ι).1 hι φ ?_
  have hzero : ⟪ι φ, ι φ⟫_𝕜 = 0 := by
    simpa only [ContinuousLinearMap.comp_apply, antidualGelfand_apply, zero_apply] using
      congr($hφ φ)
  exact inner_self_eq_zero.mp hzero

/-- Every continuous $\mathbb{K}$-linear functional on the weak-$*$ antidual
$\Phi \to_{\mathrm{SL,pt}}[\overline{\cdot}] \mathbb{K}$ is evaluation at some vector
$\varphi_0 \in \Phi$. -/
theorem antidualWeak_strongDual_eq_eval (L : StrongDual 𝕜 (Φ →SLₚₜ[starRingEnd 𝕜] 𝕜)) :
    ∃ φ₀ : Φ, ∀ F : Φ →SLₚₜ[starRingEnd 𝕜] 𝕜, L F = F φ₀ := by
  classical
  obtain ⟨s, g, hg⟩ := PointwiseConvergenceCLM.exists_finset_sum_eq L
  refine ⟨∑ x ∈ s, (starRingEnd 𝕜 (g x 1)) • x, fun F ↦ ?_⟩
  rw [hg F, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hgx : g x (F x) = g x 1 * F x := by
    have hsmul := (g x).map_smul (F x) (1 : 𝕜)
    simp only [smul_eq_mul, mul_one] at hsmul
    rw [hsmul, mul_comm]
  calc
    g x (F x) = g x 1 * F x := hgx
    _ = starRingEnd 𝕜 (starRingEnd 𝕜 (g x 1)) * F x := by simp
    _ = F (starRingEnd 𝕜 (g x 1) • x) := by
      simpa only [smul_eq_mul] using (map_smulₛₗ F (starRingEnd 𝕜 (g x 1)) x).symm

/-- If $\iota : \Phi \toL[\mathbb{K}] H$ is injective into a normed inner product space $H$, then
the composite `(antidualGelfandWeak ι).comp ι : Φ →L[𝕜] Φ^×_pt` has weak-$*$ dense range. -/
theorem denseRange_antidualGelfandWeak_comp [ContinuousSMul 𝕜 Φ] (ι : Φ →L[𝕜] H)
    (hι : Function.Injective ι) :
    DenseRange ((antidualGelfandWeak ι).comp ι) := by
  let T : Φ →L[𝕜] (Φ →SLₚₜ[starRingEnd 𝕜] 𝕜) := (antidualGelfandWeak ι).comp ι
  let M : Submodule 𝕜 (Φ →SLₚₜ[starRingEnd 𝕜] 𝕜) := LinearMap.range T.toLinearMap
  have _ : ContinuousSMul 𝕜 (Φ →SLₚₜ[starRingEnd 𝕜] 𝕜) :=
    PointwiseConvergenceCLM.withSeminorms.continuousSMul
  have hcl_top : closure (M : Set (Φ →SLₚₜ[starRingEnd 𝕜] 𝕜)) = Set.univ := by
    rw [eq_univ_iff_forall]
    intro F
    by_contra hF
    obtain ⟨L, u, hLu, hLM⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := 𝕜)
      (M.restrictScalars ℝ).convex.closure isClosed_closure hF
    have hu_neg : u < 0 := by
      simpa only [map_zero, RCLike.zero_re] using hLM 0 (subset_closure M.zero_mem)
    have hL_vanish : ∀ y ∈ M, L y = 0 := by
      intro y hy
      by_contra hLy
      let c : 𝕜 := ((u - 1 : ℝ) : 𝕜) / L y
      have hcy : c • y ∈ closure (M : Set (Φ →SLₚₜ[starRingEnd 𝕜] 𝕜)) :=
        subset_closure (M.smul_mem c hy)
      have hre : RCLike.re (L (c • y)) = u - 1 := by
        rw [L.map_smul, smul_eq_mul, div_mul_cancel₀ _ hLy, RCLike.ofReal_re]
      have hgt := hLM (c • y) hcy
      linarith
    obtain ⟨φ₀, hφ₀⟩ := antidualWeak_strongDual_eq_eval L
    have hinner : ⟪ι φ₀, ι φ₀⟫_𝕜 = 0 := by
      have hmem : T φ₀ ∈ M := ⟨φ₀, rfl⟩
      have h0 := hL_vanish (T φ₀) hmem
      simpa only [hφ₀, T, ContinuousLinearMap.comp_apply, antidualGelfandWeak_apply] using h0
    have hφ₀_zero : φ₀ = 0 := hι (by simpa only [map_zero] using inner_self_eq_zero.mp hinner)
    have hLF_zero : L F = 0 := by
      rw [hφ₀ F, hφ₀_zero, map_zero]
    rw [hLF_zero, map_zero] at hLu
    linarith
  have hrange : Set.range T = (M : Set (Φ →SLₚₜ[starRingEnd 𝕜] 𝕜)) := by
    ext y; simp [M]
  change Dense (Set.range T)
  rw [hrange, dense_iff_closure_eq, hcl_top]

/-- If $\iota : \Phi \toL[\mathbb{K}] H$ is injective into a normed inner product space $H$, then
`antidualGelfandWeak ι : H →L[𝕜] Φ^×_pt` has weak-$*$ dense range. -/
theorem denseRange_antidualGelfandWeak [ContinuousSMul 𝕜 Φ] (ι : Φ →L[𝕜] H)
    (hι : Function.Injective ι) : DenseRange (antidualGelfandWeak ι) :=
  (denseRange_antidualGelfandWeak_comp ι hι).mono
    (Set.range_comp_subset_range ι (antidualGelfandWeak ι))

end NormedTarget

end AntidualGelfand

/-! ### Antidual operator extensions and adjoint intertwining -/

section AntidualExtension

variable {𝕜 Φ : Type*} [RCLike 𝕜] [AddCommGroup Φ] [Module 𝕜 Φ] [TopologicalSpace Φ]

/-- Strong antidual extension $T^\times : \Phi^\times \toL[\mathbb{K}] \Phi^\times$ of a
continuous $\mathbb{K}$-linear operator $T : \Phi \toL[\mathbb{K}] \Phi$, given by precomposition
$F \mapsto F \circ T$. -/
noncomputable def antidualExtensionStrong (T : Φ →L[𝕜] Φ) :
    (Φ →SL[starRingEnd 𝕜] 𝕜) →L[𝕜] (Φ →SL[starRingEnd 𝕜] 𝕜) :=
  ContinuousLinearMap.precomp 𝕜 T

/-- Definitional characterization of `LocallyConvex.antidualExtensionStrong`. -/
theorem antidualExtensionStrong_def (T : Φ →L[𝕜] Φ) :
    antidualExtensionStrong T = ContinuousLinearMap.precomp 𝕜 T := rfl

/-- Evaluation formula for `LocallyConvex.antidualExtensionStrong`. -/
@[simp, grind =]
theorem antidualExtensionStrong_apply (T : Φ →L[𝕜] Φ) (F : Φ →SL[starRingEnd 𝕜] 𝕜) (φ : Φ) :
    antidualExtensionStrong T F φ = F (T φ) := rfl

/-- Functoriality on the identity operator for `LocallyConvex.antidualExtensionStrong`. -/
@[simp]
theorem antidualExtensionStrong_id :
    antidualExtensionStrong (ContinuousLinearMap.id 𝕜 Φ) =
      ContinuousLinearMap.id 𝕜 (Φ →SL[starRingEnd 𝕜] 𝕜) := by
  ext F φ; rfl

/-- Contravariant functoriality on composition for `LocallyConvex.antidualExtensionStrong`. -/
theorem antidualExtensionStrong_comp (T₁ T₂ : Φ →L[𝕜] Φ) :
    antidualExtensionStrong (T₁.comp T₂) =
      (antidualExtensionStrong T₂).comp (antidualExtensionStrong T₁) := by
  ext F φ; rfl

/-- Compatibility of `LocallyConvex.antidualExtensionStrong` with operator powers. -/
@[simp]
theorem antidualExtensionStrong_pow (T : Φ →L[𝕜] Φ) (n : ℕ) :
    antidualExtensionStrong (T ^ n) = (antidualExtensionStrong T) ^ n := by
  induction n with
  | zero =>
    change antidualExtensionStrong (ContinuousLinearMap.id 𝕜 Φ) =
      ContinuousLinearMap.id 𝕜 (Φ →SL[starRingEnd 𝕜] 𝕜)
    exact antidualExtensionStrong_id
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, antidualExtensionStrong_comp,
      ← ContinuousLinearMap.mul_def, ih, pow_succ]

/-- Additivity of `LocallyConvex.antidualExtensionStrong` in the operator argument. -/
theorem antidualExtensionStrong_add [ContinuousAdd Φ] (T₁ T₂ : Φ →L[𝕜] Φ) :
    antidualExtensionStrong (T₁ + T₂) =
      antidualExtensionStrong T₁ + antidualExtensionStrong T₂ := by
  ext F φ
  simp only [antidualExtensionStrong_apply, add_apply, map_add]

/-- Negation compatibility of `LocallyConvex.antidualExtensionStrong`. -/
theorem antidualExtensionStrong_neg [IsTopologicalAddGroup Φ] (T : Φ →L[𝕜] Φ) :
    antidualExtensionStrong (-T) = -antidualExtensionStrong T := by
  ext F φ
  simp only [antidualExtensionStrong_apply, neg_apply, map_neg]

/-- Subtraction compatibility of `LocallyConvex.antidualExtensionStrong`. -/
theorem antidualExtensionStrong_sub [IsTopologicalAddGroup Φ] (T₁ T₂ : Φ →L[𝕜] Φ) :
    antidualExtensionStrong (T₁ - T₂) =
      antidualExtensionStrong T₁ - antidualExtensionStrong T₂ := by
  ext F φ
  simp only [antidualExtensionStrong_apply, sub_apply, map_sub]

/-- Conjugate-linear scalar homogeneity of `LocallyConvex.antidualExtensionStrong`:
`(c • T)^\times = starRingEnd 𝕜 c • T^\times`. -/
theorem antidualExtensionStrong_smul [ContinuousConstSMul 𝕜 Φ] (c : 𝕜) (T : Φ →L[𝕜] Φ) :
    antidualExtensionStrong (c • T) = (starRingEnd 𝕜 c) • antidualExtensionStrong T := by
  ext F φ
  simp only [antidualExtensionStrong_apply, smul_apply, map_smulₛₗ, smul_eq_mul]

/-- Weak-$*$ antidual extension $T^\times_{\mathrm{pt}} : \Phi^\times_{\mathrm{pt}} \toL[\mathbb{K}]
\Phi^\times_{\mathrm{pt}}$ of a continuous $\mathbb{K}$-linear operator
$T : \Phi \toL[\mathbb{K}] \Phi$, given by precomposition $F \mapsto F \circ T$. -/
noncomputable def antidualExtensionWeak (T : Φ →L[𝕜] Φ) :
    (Φ →SLₚₜ[starRingEnd 𝕜] 𝕜) →L[𝕜] (Φ →SLₚₜ[starRingEnd 𝕜] 𝕜) :=
  PointwiseConvergenceCLM.precomp 𝕜 T

/-- Definitional characterization of `LocallyConvex.antidualExtensionWeak`. -/
theorem antidualExtensionWeak_def (T : Φ →L[𝕜] Φ) :
    antidualExtensionWeak T = PointwiseConvergenceCLM.precomp 𝕜 T := rfl

/-- Evaluation formula for `LocallyConvex.antidualExtensionWeak`. -/
@[simp, grind =]
theorem antidualExtensionWeak_apply (T : Φ →L[𝕜] Φ) (F : Φ →SLₚₜ[starRingEnd 𝕜] 𝕜) (φ : Φ) :
    antidualExtensionWeak T F φ = F (T φ) := rfl

/-- Functoriality on the identity operator for `LocallyConvex.antidualExtensionWeak`. -/
@[simp]
theorem antidualExtensionWeak_id :
    antidualExtensionWeak (ContinuousLinearMap.id 𝕜 Φ) =
      ContinuousLinearMap.id 𝕜 (Φ →SLₚₜ[starRingEnd 𝕜] 𝕜) := by
  ext F φ; rfl

/-- Contravariant functoriality on composition for `LocallyConvex.antidualExtensionWeak`. -/
theorem antidualExtensionWeak_comp (T₁ T₂ : Φ →L[𝕜] Φ) :
    antidualExtensionWeak (T₁.comp T₂) =
      (antidualExtensionWeak T₂).comp (antidualExtensionWeak T₁) := by
  ext F φ; rfl

/-- Compatibility of `LocallyConvex.antidualExtensionWeak` with operator powers. -/
@[simp]
theorem antidualExtensionWeak_pow (T : Φ →L[𝕜] Φ) (n : ℕ) :
    antidualExtensionWeak (T ^ n) = (antidualExtensionWeak T) ^ n := by
  induction n with
  | zero =>
    change antidualExtensionWeak (ContinuousLinearMap.id 𝕜 Φ) =
      ContinuousLinearMap.id 𝕜 (Φ →SLₚₜ[starRingEnd 𝕜] 𝕜)
    exact antidualExtensionWeak_id
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, antidualExtensionWeak_comp,
      ← ContinuousLinearMap.mul_def, ih, pow_succ]

/-- Additivity of `LocallyConvex.antidualExtensionWeak` in the operator argument. -/
theorem antidualExtensionWeak_add [ContinuousAdd Φ] (T₁ T₂ : Φ →L[𝕜] Φ) :
    antidualExtensionWeak (T₁ + T₂) =
      antidualExtensionWeak T₁ + antidualExtensionWeak T₂ := by
  ext F φ
  simp only [antidualExtensionWeak_apply, add_apply, map_add]

/-- Negation compatibility of `LocallyConvex.antidualExtensionWeak`. -/
theorem antidualExtensionWeak_neg [IsTopologicalAddGroup Φ] (T : Φ →L[𝕜] Φ) :
    antidualExtensionWeak (-T) = -antidualExtensionWeak T := by
  ext F φ
  simp only [antidualExtensionWeak_apply, neg_apply, map_neg]

/-- Subtraction compatibility of `LocallyConvex.antidualExtensionWeak`. -/
theorem antidualExtensionWeak_sub [IsTopologicalAddGroup Φ] (T₁ T₂ : Φ →L[𝕜] Φ) :
    antidualExtensionWeak (T₁ - T₂) =
      antidualExtensionWeak T₁ - antidualExtensionWeak T₂ := by
  ext F φ
  simp only [antidualExtensionWeak_apply, sub_apply, map_sub]

/-- Conjugate-linear scalar homogeneity of `LocallyConvex.antidualExtensionWeak`. -/
theorem antidualExtensionWeak_smul [ContinuousConstSMul 𝕜 Φ] (c : 𝕜) (T : Φ →L[𝕜] Φ) :
    antidualExtensionWeak (c • T) = (starRingEnd 𝕜 c) • antidualExtensionWeak T := by
  ext F φ
  simp only [antidualExtensionWeak_apply, smul_apply, map_smulₛₗ, smul_eq_mul]

/-- Compatibility between strong and weak-$*$ antidual extensions under the canonical topology
weakening map `toPointwiseConvergenceCLM`. -/
theorem toPointwiseConvergenceCLM_antidualExtension [ContinuousSMul 𝕜 Φ] (T : Φ →L[𝕜] Φ) :
    (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (starRingEnd 𝕜) Φ 𝕜).comp
        (antidualExtensionStrong T) =
      (antidualExtensionWeak T).comp
        (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (starRingEnd 𝕜) Φ 𝕜) := by
  ext F φ; rfl

section DualAdjoint

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Pointwise adjoint compatibility: if `⟪ι (T φ), h⟫_𝕜 = ⟪ι φ, T_adj h⟫_𝕜` for all `φ : Φ`,
then `antidualExtensionStrong T` carries `antidualGelfand ι h` to `antidualGelfand ι (T_adj h)`. -/
theorem antidualExtension_dual_eq (ι : Φ →L[𝕜] H) (T : Φ →L[𝕜] Φ) {T_adj : H → H} {h : H}
    (hT : ∀ φ : Φ, ⟪ι (T φ), h⟫_𝕜 = ⟪ι φ, T_adj h⟫_𝕜) :
    antidualExtensionStrong T (antidualGelfand ι h) = antidualGelfand ι (T_adj h) := by
  ext φ
  simp only [antidualExtensionStrong_apply, antidualGelfand_apply, hT]

/-- Operator-level intertwining between `antidualExtensionStrong T` and a continuous adjoint
`T_adj : H →L[𝕜] H` satisfying `⟪ι (T φ), h⟫_𝕜 = ⟪ι φ, T_adj h⟫_𝕜`. -/
theorem antidualExtensionStrong_comp_antidualGelfand (ι : Φ →L[𝕜] H) (T : Φ →L[𝕜] Φ)
    (T_adj : H →L[𝕜] H) (hT : ∀ (φ : Φ) (h : H), ⟪ι (T φ), h⟫_𝕜 = ⟪ι φ, T_adj h⟫_𝕜) :
    (antidualExtensionStrong T).comp (antidualGelfand ι) =
      (antidualGelfand ι).comp T_adj := by
  ext h φ
  simp only [ContinuousLinearMap.comp_apply, antidualExtensionStrong_apply, antidualGelfand_apply,
    hT]

/-- Weak-$*$ pointwise adjoint compatibility. -/
theorem antidualExtensionWeak_dual_eq [ContinuousSMul 𝕜 Φ] (ι : Φ →L[𝕜] H) (T : Φ →L[𝕜] Φ)
    {T_adj : H → H} {h : H} (hT : ∀ φ : Φ, ⟪ι (T φ), h⟫_𝕜 = ⟪ι φ, T_adj h⟫_𝕜) :
    antidualExtensionWeak T (antidualGelfandWeak ι h) = antidualGelfandWeak ι (T_adj h) := by
  ext φ
  simp only [antidualExtensionWeak_apply, antidualGelfandWeak_apply, hT]

/-- Weak-$*$ operator-level intertwining between `antidualExtensionWeak T` and
`T_adj : H →L[𝕜] H`. -/
theorem antidualExtensionWeak_comp_antidualGelfandWeak [ContinuousSMul 𝕜 Φ] (ι : Φ →L[𝕜] H)
    (T : Φ →L[𝕜] Φ) (T_adj : H →L[𝕜] H)
    (hT : ∀ (φ : Φ) (h : H), ⟪ι (T φ), h⟫_𝕜 = ⟪ι φ, T_adj h⟫_𝕜) :
    (antidualExtensionWeak T).comp (antidualGelfandWeak ι) =
      (antidualGelfandWeak ι).comp T_adj := by
  ext h φ
  simp only [ContinuousLinearMap.comp_apply, antidualExtensionWeak_apply, antidualGelfandWeak_apply,
    hT]

/-- Generalized eigenvector preservation: if `∀ φ, ⟪ι (T φ), h⟫_𝕜 = μ * ⟪ι φ, h⟫_𝕜`, then
`antidualGelfand ι h` is an eigenvector of `antidualExtensionStrong T` with eigenvalue `μ`. -/
theorem antidualExtensionStrong_eigenvector_of_dual (ι : Φ →L[𝕜] H) (T : Φ →L[𝕜] Φ) {h : H}
    {μ : 𝕜} (hT : ∀ φ : Φ, ⟪ι (T φ), h⟫_𝕜 = μ * ⟪ι φ, h⟫_𝕜) :
    antidualExtensionStrong T (antidualGelfand ι h) = μ • antidualGelfand ι h := by
  ext φ
  simp only [antidualExtensionStrong_apply, antidualGelfand_apply, smul_apply, smul_eq_mul, hT]

end DualAdjoint

section HilbertAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- If `T_H : H →L[𝕜] H` intertwines with `T : Φ →L[𝕜] Φ` (`T_H.comp ι = ι.comp T`), then
`antidualExtensionStrong T` intertwines with the Hilbert-space adjoint `T_H†` on `H`. -/
theorem antidualExtensionStrong_comp_adjoint_of_intertwine (ι : Φ →L[𝕜] H) (T : Φ →L[𝕜] Φ)
    (T_H : H →L[𝕜] H) (hinter : T_H.comp ι = ι.comp T) :
    (antidualExtensionStrong T).comp (antidualGelfand ι) =
      (antidualGelfand ι).comp (ContinuousLinearMap.adjoint T_H) := by
  refine antidualExtensionStrong_comp_antidualGelfand ι T (ContinuousLinearMap.adjoint T_H)
    fun φ h ↦ ?_
  have hφ : ι (T φ) = T_H (ι φ) := (congr($hinter φ)).symm
  rw [hφ, ContinuousLinearMap.adjoint_inner_right]

end HilbertAdjoint

end AntidualExtension

/-! ### Strong vs. weak-* inducing contrast and finite-dimensional matrix witness -/

section BasicWitnesses

/-- On `Φ = H = ℓ²(ℕ, 𝕜)`, the weak-$*$ embedding `antidualGelfandWeak (.id 𝕜 ℓ²(ℕ, 𝕜))` is NOT
`Topology.IsInducing`, because `lp.single 2 n (1 : 𝕜)` has norm `1` yet converges weakly to `0`.
By contrast, `isometry_antidualGelfand_id` shows the strong embedding IS an isometry. -/
theorem not_isInducing_antidualGelfandWeak_lpNat {𝕜 : Type*} [RCLike 𝕜] :
    ¬ Topology.IsInducing (antidualGelfandWeak (ContinuousLinearMap.id 𝕜 (ℓ²(ℕ, 𝕜)))) := by
  intro hind
  let e : ℕ → ℓ²(ℕ, 𝕜) := fun n ↦ lp.single 2 n (1 : 𝕜)
  have he_weak :
      Tendsto (fun n ↦ antidualGelfandWeak (ContinuousLinearMap.id 𝕜 (ℓ²(ℕ, 𝕜))) (e n))
        atTop (𝓝 0) := by
    rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
    intro φ
    have hsum : Summable fun n : ℕ ↦ ‖φ n‖ ^ (2 : ℝ≥0∞).toReal :=
      (lp.memℓp φ).summable (by norm_num)
    have hnorm : Tendsto (fun n : ℕ ↦ ‖φ n‖ ^ (2 : ℝ)) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using hsum.tendsto_cofinite_zero
    have hzero : Tendsto (fun n : ℕ ↦ ⟪φ, e n⟫_𝕜) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have heq : (fun n : ℕ ↦ ‖⟪φ, e n⟫_𝕜‖) = fun n : ℕ ↦ ‖φ n‖ := by
        ext n
        simp [e, lp.inner_single_right]
      rw [heq]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ le_rfl) ?_
      have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (‖φ n‖ ^ (2 : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hnorm
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
    simpa only [antidualGelfandWeak_apply, ContinuousLinearMap.id_apply, zero_apply] using hzero
  have he_norm : Tendsto e atTop (𝓝 0) := by
    rw [hind.tendsto_nhds_iff]
    simpa only [Function.comp_def, map_zero] using he_weak
  have hnorm_tend : Tendsto (fun n ↦ ‖e n‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, norm_zero] using
      continuous_norm.continuousAt.tendsto.comp he_norm
  have hconst : (fun n ↦ ‖e n‖) = fun _ ↦ (1 : ℝ) := by
    ext n; simp [e, lp.norm_single]
  rw [hconst] at hnorm_tend
  exact one_ne_zero (tendsto_const_nhds_iff.mp hnorm_tend)

/-- Coordinate swap operator `(x₀, x₁) ↦ (x₁, x₀)` on `EuclideanSpace 𝕜 (Fin 2)`. -/
noncomputable def euclideanFin2Swap (𝕜 : Type*) [RCLike 𝕜] :
    EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (Equiv.swap (0 : Fin 2) 1) :
    EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))

@[simp]
theorem euclideanFin2Swap_apply {𝕜 : Type*} [RCLike 𝕜] (x : EuclideanSpace 𝕜 (Fin 2)) (i : Fin 2) :
    euclideanFin2Swap 𝕜 x i = x (Equiv.swap (0 : Fin 2) 1 i) := rfl

/-- Non-vacuity witness on `EuclideanSpace 𝕜 (Fin 2)`: `antidualExtensionStrong
(euclideanFin2Swap 𝕜)` acts non-trivially with `(antidualExtensionStrong T - id) F ≠ 0` on a
nonzero antidual functional `F = antidualGelfand (.id) (EuclideanSpace.single 0 1)`. -/
theorem exists_antidualExtensionStrong_sub_id_ne_zero_euclideanFin2 {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))
      (F : EuclideanSpace 𝕜 (Fin 2) →SL[starRingEnd 𝕜] 𝕜),
      F ≠ 0 ∧
        (antidualExtensionStrong T -
          ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2) →SL[starRingEnd 𝕜] 𝕜)) F ≠ 0 := by
  let ι := ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2))
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)
  refine ⟨euclideanFin2Swap 𝕜, antidualGelfand ι e₀, ?_, ?_⟩
  · intro h0
    have h1 := congr($h0 e₀)
    simp only [antidualGelfand_apply, ι, ContinuousLinearMap.id_apply, zero_apply, e₀,
      EuclideanSpace.inner_single_right, PiLp.single_apply, ite_true, map_one, mul_one] at h1
    exact one_ne_zero h1
  · intro h0
    have h1 := congr($h0 e₀)
    simp only [sub_apply, antidualExtensionStrong_apply, ι, ContinuousLinearMap.id_apply,
      antidualGelfand_apply, zero_apply, e₀, EuclideanSpace.inner_single_right,
      euclideanFin2Swap_apply, Equiv.swap_apply_left, PiLp.single_apply, ite_true, map_one,
      mul_one, sub_eq_zero] at h1
    simp at h1

end BasicWitnesses

end LocallyConvex
