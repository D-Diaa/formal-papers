/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P1.AdelicTheta
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P1.DirectionalDeriv
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P1.OneParamSubgroup
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P1.SchwartzBruhat
public import TauCeti.NumberTheory.LFunctions.Theta.Gaussian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

/-!
# Compatibility of Global Adelic Theta Functions with Directional Derivatives

This module establishes the compatibility of global adelic theta functions with directional
derivatives along continuous one-parameter subgroups $\gamma : \mathbb{R}_{>0} \to \mathbb{I}_K$
of the idele group of a number field $K$, assembling the classification of one-parameter subgroups
(`OneParamSubgroup`), the global Schwartz–Bruhat space and its Hausdorff locally convex topology
(`SchwartzBruhat`), the continuous directional derivation $\partial_\gamma :
\mathcal{S}(\mathbb{A}_K) \to \mathcal{S}(\mathbb{A}_K)$ (`DirectionalDeriv`), and the global
adelic theta series on $\mathbb{I}_K$ and $C_K = \mathbb{I}_K / K^\times$ (`AdelicTheta`).

For every global Schwartz–Bruhat function $f \in \mathcal{S}(\mathbb{A}_K)$ and
continuous one-parameter subgroup $\gamma : \mathbb{R}_{>0} \to \mathbb{I}_K$ (in particular, any
continuous homomorphic section $\tau : \mathbb{R}_{>0} \to \mathbb{I}_K$ to the idelic norm):

1. **Uniform lattice-tail estimates and finite-plus-tail splitting**: On any compact subset
   $E \subseteq \mathbb{I}_K$ and compact interval $[a, b] \subset (0, \infty)$ containing $1$,
   the difference-quotient error of the summands is confined to a single invertible fractional
   ideal $J$ and dominated termwise by $C \lvert t - 1 \rvert \|\xi_\infty\|^{-N}$ for every
   $N > [K : \mathbb{Q}]$. Splitting across any compact $B \subseteq \mathbb{R}^{r_1} \times
   \mathbb{C}^{r_2}$ separates the finite set $(J \setminus \{0\}) \cap B$ from the summable
   lattice tail.
2. **Uniform convergence on compacts on $\mathbb{I}_K$ and $C_K$**: The difference quotients
   $$
   \frac{\theta_f(\gamma(t) g) - \theta_f(g)}{t - 1} \longrightarrow \theta_{\partial_\gamma f}(g)
   \qquad (t \to 1)
   $$
   converge uniformly on every compact subset of $\mathbb{I}_K$ (with an explicit
   $O(\lvert t - 1 \rvert)$ rate) and uniformly on every compact subset of $C_K$.
3. **Pointwise directional differentiability, higher derivatives, and $C^\infty$ smoothness**:
   For every $g \in \mathbb{I}_K$ (and every $c \in C_K$), the curve
   $t \mapsto \theta_f(\gamma(t) g)$ is $C^\infty$ on $(0, \infty)$, satisfies
   $t \frac{d}{dt} \theta_f(\gamma(t) g) = \theta_{\partial_\gamma f}(\gamma(t) g)$, and
   iteratively
   $(t \frac{d}{dt})^n \theta_f(\gamma(t) g) = \theta_{\partial_\gamma^n f}(\gamma(t) g)$
   for all $n \in \mathbb{N}$. The same derivative compatibility holds for the full theta sum
   $\widetilde{\theta}_f(g) = f(0) + \theta_f(g)$.
4. **Non-vacuity on arbitrary number fields**: For the canonical global Gaussian Schwartz–Bruhat
   function `gaussianAdelicSchwartz K = archGaussianSchwartz 1 ⊗ 1_{𝒪̂_K}` and any infinite
   place $w$ of $K$, we prove `0 < (adelicTheta (gaussianAdelicSchwartz K) 1).re` and
   `(adelicTheta (directionalDerivCLM (ideleNormSection K w) (gaussianAdelicSchwartz K)) 1).re
   < 0`.

## Main declarations

* `NumberField.AdelicTheta.exists_uniform_diffQuot_tail_bound`,
  `NumberField.AdelicTheta.adelicTheta_diffQuot_split_le`,
  `NumberField.AdelicTheta.exists_uniform_adelicTheta_diffQuot_le`
* `NumberField.AdelicTheta.tendstoUniformlyOn_adelicTheta_diffQuot`,
  `NumberField.AdelicTheta.tendstoUniformlyOn_adelicThetaClass_diffQuot`
* `NumberField.AdelicTheta.tendsto_adelicTheta_diffQuot`,
  `NumberField.AdelicTheta.tendsto_adelicThetaClass_diffQuot`,
  `NumberField.AdelicTheta.tendsto_adelicThetaFull_diffQuot`
* `NumberField.AdelicTheta.hasDerivAt_adelicTheta_oneParam`,
  `NumberField.AdelicTheta.hasDerivAt_adelicTheta_oneParam_one`,
  `NumberField.AdelicTheta.hasDerivAt_adelicThetaClass_oneParam`,
  `NumberField.AdelicTheta.hasDerivAt_adelicThetaClass_oneParam_one`,
  `NumberField.AdelicTheta.hasDerivAt_adelicThetaFull_oneParam`
* `NumberField.AdelicTheta.eulerDerivOp`,
  `NumberField.AdelicTheta.iterated_eulerDerivOp_adelicTheta_oneParam`,
  `NumberField.AdelicTheta.contDiffOn_adelicTheta_oneParam`,
  `NumberField.AdelicTheta.contDiffOn_adelicThetaClass_oneParam`
* `NumberField.AdelicTheta.gaussianAdelicSchwartz`,
  `NumberField.AdelicTheta.gaussianAdelicSchwartz_ne_zero`,
  `NumberField.AdelicTheta.adelicTheta_gaussianAdelicSchwartz_one_re_pos`,
  `NumberField.AdelicTheta.adelicTheta_directionalDeriv_gaussian_re_neg`
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set TauCeti.GlobalNumberFields TauCeti.LFunctions Topology
open scoped ContDiff NNReal nonZeroDivisors SchwartzMap

namespace NumberField.AdelicTheta

attribute [local instance] Classical.propDecidable

/-- Private helper: compare the tail of a nonnegative summable series over `α \ S` with a
bounding series indexed by `ι`. -/
private lemma tsum_compl_le_tail_set {α ι : Type*}
    (S : Finset α) (toUnit : ι → α) (htoUnit_inj : Function.Injective toUnit)
    (hnotS : ∀ ξ : ι, toUnit ξ ∉ S)
    (a : α → ℝ) (b : ι → ℝ) (ha : Summable a) (hb : Summable b)
    (hzero : ∀ u : α, u ∉ S → u ∉ Set.range toUnit → a u = 0)
    (hle : ∀ ξ : ι, a (toUnit ξ) ≤ b ξ) :
    (∑' z : {u : α // u ∉ S}, a z.1) ≤ ∑' ξ : ι, b ξ := by
  let toCompl : ι → {u : α // u ∉ S} := fun ξ ↦ ⟨toUnit ξ, hnotS ξ⟩
  have htoCompl_inj : Function.Injective toCompl := fun _ _ hxy ↦
    htoUnit_inj (congrArg Subtype.val hxy)
  have hsupp : Function.support (fun z : {u : α // u ∉ S} ↦ a z.1) ⊆ Set.range toCompl := by
    intro z hz
    by_contra hnot
    have hnotRng : z.1 ∉ Set.range toUnit := by
      rintro ⟨ξ, hξ⟩
      exact hnot ⟨ξ, Subtype.ext hξ⟩
    exact hz (hzero z.1 z.2 hnotRng)
  have htsum_eq : ∑' z : {u : α // u ∉ S}, a z.1 = ∑' ξ : ι, a (toUnit ξ) :=
    (htoCompl_inj.tsum_eq hsupp).symm
  rw [htsum_eq]
  exact (ha.comp_injective htoUnit_inj).tsum_le_tsum hle hb

/-- Private helper: split `∑' ξ : α, term ξ` across an arbitrary `S : Finset α` and apply an
injective tail bound. -/
private lemma norm_tsum_split_tail_set {α ι : Type*}
    (S : Finset α) (toUnit : ι → α) (htoUnit_inj : Function.Injective toUnit)
    (hnotS : ∀ ξ : ι, toUnit ξ ∉ S)
    (term : α → ℂ) (hterm_norm : Summable (fun ξ : α ↦ ‖term ξ‖))
    (c : ℝ) (tail : ι → ℝ) (htail_sum : Summable tail)
    (hzero : ∀ u : α, u ∉ S → u ∉ Set.range toUnit → ‖term u‖ = 0)
    (hle : ∀ ξ : ι, ‖term (toUnit ξ)‖ ≤ c * tail ξ) :
    ‖∑' ξ : α, term ξ‖ ≤ (∑ ξ ∈ S, ‖term ξ‖) + c * ∑' ξ : ι, tail ξ := by
  have hnorm : ‖∑' ξ : α, term ξ‖ ≤ ∑' ξ : α, ‖term ξ‖ :=
    norm_tsum_le_tsum_norm hterm_norm
  have hsplit : ∑' ξ : α, ‖term ξ‖ =
      (∑ ξ ∈ S, ‖term ξ‖) + ∑' z : {ξ : α // ξ ∉ S}, ‖term z.1‖ :=
    (hterm_norm.sum_add_tsum_subtype_compl S).symm
  have htail := tsum_compl_le_tail_set S toUnit htoUnit_inj hnotS
    (fun ξ : α ↦ ‖term ξ‖) (fun ξ : ι ↦ c * tail ξ)
    hterm_norm (htail_sum.mul_left c) hzero hle
  have htail' : (∑' z : {ξ : α // ξ ∉ S}, ‖term z.1‖) ≤ c * ∑' ξ : ι, tail ξ := by
    calc (∑' z : {ξ : α // ξ ∉ S}, ‖term z.1‖)
        ≤ ∑' ξ : ι, c * tail ξ := htail
      _ = c * ∑' ξ : ι, tail ξ := tsum_mul_left
  rw [hsplit] at hnorm
  exact hnorm.trans (add_le_add le_rfl htail')

variable {K : Type*} [Field K] [NumberField K]

/-! ### Uniform lattice-tail bounds and finite-plus-tail splitting -/

section UniformEstimates

/-- Archimedean evaluation of a global element times an idele in `mixedSpace K`. -/
private lemma ringEquiv_mixedSpace_algebraMap_mul (ξ : K) (g : IdeleGroup (𝓞 K) K) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K
        ((algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K)).1) =
      mixedEmbedding K ξ *
        InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1 := by
  rw [AdeleRing.fst_mul, map_mul, AdeleRing.algebraMap_fst_def,
    ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]

/-- Multiplying an idele by `γ t` leaves its finite component unchanged. -/
private lemma snd_oneParam_mul (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ)
    (g : IdeleGroup (𝓞 K) K) :
    ((γ t * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).2 = (g : AdeleRing (𝓞 K) K).2 := by
  rw [Units.val_mul]
  change ((γ t : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) *
    (g : AdeleRing (𝓞 K) K).2 = (g : AdeleRing (𝓞 K) K).2
  rw [coe_snd_oneParamSubgroup_eq_one, one_mul]

/-- Archimedean image of `γ t * g` in `mixedSpace K`. -/
private lemma ringEquiv_mixedSpace_oneParam_mul (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ)
    (g : IdeleGroup (𝓞 K) K) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K
        ((γ t * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1 =
      mixedOneParam γ t *
        InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1 := by
  rw [Units.val_mul, AdeleRing.fst_mul, map_mul, mixedOneParam_def]

/-- Difference quotient error of a pure tensor `fInf ⊗ φ` at `ξ * g` factors through
`archDiffQuotError γ fInf t`. -/
private lemma pureTensor_diffQuot_sub_directionalDeriv
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (fInf : 𝓢(mixedSpace K, ℂ))
    (φ : FiniteSchwartzBruhat K) {t : ℝ≥0ˣ} (ht : t ≠ 1)
    (g : IdeleGroup (𝓞 K) K) (ξ : K) :
    ((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ *
        (SchwartzBruhat.pureTensor fInf φ
            (algebraMap K (AdeleRing (𝓞 K) K) ξ *
              ((γ t * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) -
          SchwartzBruhat.pureTensor fInf φ
            (algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K))) -
      directionalDerivCLM γ (SchwartzBruhat.pureTensor fInf φ)
        (algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K)) =
    archDiffQuotError γ fInf t
        (mixedEmbedding K ξ *
          InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1) *
      φ ((algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K)).2) := by
  rw [directionalDerivCLM_pureTensor, SchwartzBruhat.pureTensor_apply,
    SchwartzBruhat.pureTensor_apply, SchwartzBruhat.pureTensor_apply,
    ringEquiv_mixedSpace_algebraMap_mul, ringEquiv_mixedSpace_algebraMap_mul,
    ringEquiv_mixedSpace_oneParam_mul,
    archDiffQuotError_apply_of_ne_one γ fInf ht]
  have hfin :
      (algebraMap K (AdeleRing (𝓞 K) K) ξ *
          ((γ t * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)).2 =
        (algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K)).2 := by
    change (algebraMap K (AdeleRing (𝓞 K) K) ξ).2 *
        ((γ t * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).2 =
      (algebraMap K (AdeleRing (𝓞 K) K) ξ).2 * (g : AdeleRing (𝓞 K) K).2
    rw [snd_oneParam_mul]
  rw [hfin]
  have hmul_assoc :
      mixedEmbedding K ξ *
        (mixedOneParam γ t *
          InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1) =
      mixedOneParam γ t *
        (mixedEmbedding K ξ *
          InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1) := by
    ring
  rw [hmul_assoc]
  ring

/-- Uniform termwise lattice-tail bound for the difference quotient of any global Schwartz–Bruhat
function `f` along `γ` over a compact set `E ⊆ IdeleGroup (𝓞 K) K` and compact interval
`[a, b] ⊂ (0, ∞)` containing `1`. -/
theorem exists_uniform_diffQuot_tail_bound
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K)
    {E : Set (IdeleGroup (𝓞 K) K)} (hE : IsCompact E)
    {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b) (N : ℕ) :
    ∃ (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (C : ℝ), 0 ≤ C ∧
      (∀ g ∈ E, ∀ t : ℝ≥0ˣ, ∀ ξ : K,
        ξ ∉ (J : FractionalIdeal (𝓞 K)⁰ K) →
          f (algebraMap K (AdeleRing (𝓞 K) K) ξ *
              ((γ t * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) = 0 ∧
          f (algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K)) = 0 ∧
          directionalDerivCLM γ f
            (algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K)) = 0) ∧
      (∀ g ∈ E, ∀ t : ℝ≥0ˣ, a ≤ ((t : ℝ≥0) : ℝ) → ((t : ℝ≥0) : ℝ) ≤ b → t ≠ 1 →
        ∀ ξ : Kˣ, (ξ : K) ∈ (J : FractionalIdeal (𝓞 K)⁰ K) →
          ‖((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ *
              (f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) *
                  ((γ t * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) -
                f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))) -
            directionalDerivCLM γ f
              (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))‖ ≤
          C * |((t : ℝ≥0) : ℝ) - 1| * (‖mixedEmbedding K (ξ : K)‖ ^ N)⁻¹) := by
  obtain ⟨m, fInf, φ, rfl⟩ := SchwartzBruhat.exists_finset_sum_pureTensor f
  let Mfin : Set (FiniteAdeleRing (𝓞 K) K) := ⋃ i : Fin m, tsupport (φ i)
  have hMfin : IsCompact Mfin := isCompact_iUnion fun i ↦ (φ i).hasCompactSupport
  let invSnd : IdeleGroup (𝓞 K) K → FiniteAdeleRing (𝓞 K) K :=
    fun g ↦ ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).2
  have hinvSnd_cont : Continuous invSnd :=
    continuous_snd.comp (Units.continuous_val.comp continuous_inv)
  let MN : Set (FiniteAdeleRing (𝓞 K) K) :=
    (fun p : FiniteAdeleRing (𝓞 K) K × FiniteAdeleRing (𝓞 K) K ↦ p.1 * p.2) ''
      (Mfin ×ˢ (invSnd '' E))
  have hMN : IsCompact MN := (hMfin.prod (hE.image hinvSnd_cont)).image continuous_mul
  obtain ⟨J, hJ⟩ := exists_fractionalIdeal_of_isCompact_finiteAdele (K := K) hMN
  have hφ_zero : ∀ i : Fin m, ∀ g ∈ E, ∀ ξ : K,
      ξ ∉ (J : FractionalIdeal (𝓞 K)⁰ K) →
        φ i ((algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K)).2) = 0 := by
    intro i g hg ξ hξJ
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hξJ (hJ ξ ?_)
    have hmemM : (algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K)).2 ∈ Mfin :=
      Set.mem_iUnion.mpr ⟨i, hmem⟩
    refine ⟨((algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K)).2, invSnd g),
      ⟨hmemM, g, hg, rfl⟩, ?_⟩
    have hcancel : (g : AdeleRing (𝓞 K) K).2 * invSnd g = 1 := by
      change (g : AdeleRing (𝓞 K) K).2 *
        ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).2 = 1
      rw [← IdeleGroup.coe_toFiniteIdele, ← IdeleGroup.coe_toFiniteIdele, ← Units.val_mul,
        ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    change (algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K).2) * invSnd g =
      algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ
    rw [mul_assoc, hcancel, mul_one]
  -- Archimedean inverse bound, finite bounds on `φ i`, and Lipschitz decay on `fInf i`.
  obtain ⟨M, hM0, hM⟩ := exists_arch_inv_norm_le_of_isCompact hE
  choose B hB0 hB using fun i : Fin m ↦ (φ i).exists_norm_le
  choose C_i hC_i0 hC_i using fun i : Fin m ↦
    exists_uniform_norm_pow_mul_archDiffQuotError_le γ (fInf i) ha ha1 hb1 N
  let C : ℝ := M ^ N * ∑ i : Fin m, C_i i * B i
  have hC0 : 0 ≤ C := mul_nonneg (pow_nonneg hM0 N)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC_i0 i) (hB0 i))
  refine ⟨J, C, hC0, ?_, ?_⟩
  · intro g hg t ξ hξJ
    refine ⟨?_, ?_, ?_⟩
    · rw [SchwartzBruhat.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [SchwartzBruhat.pureTensor_apply]
      have hfin : (algebraMap K (AdeleRing (𝓞 K) K) ξ *
            ((γ t * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)).2 =
          (algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K)).2 := by
        change (algebraMap K (AdeleRing (𝓞 K) K) ξ).2 *
            ((γ t * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).2 =
          (algebraMap K (AdeleRing (𝓞 K) K) ξ).2 * (g : AdeleRing (𝓞 K) K).2
        rw [snd_oneParam_mul]
      rw [hfin, hφ_zero i g hg ξ hξJ, mul_zero]
    · rw [SchwartzBruhat.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [SchwartzBruhat.pureTensor_apply, hφ_zero i g hg ξ hξJ, mul_zero]
    · rw [map_sum, SchwartzBruhat.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [directionalDerivCLM_pureTensor, SchwartzBruhat.pureTensor_apply,
        hφ_zero i g hg ξ hξJ, mul_zero]
  · intro g hg t hta htb ht1 ξ _
    have hξ_ne : mixedEmbedding K (ξ : K) ≠ 0 := by
      intro h0
      exact ξ.ne_zero (mixedEmbedding_injective K (h0.trans (map_zero _).symm))
    have hξ_pos : 0 < ‖mixedEmbedding K (ξ : K)‖ ^ N := pow_pos (norm_pos_iff.mpr hξ_ne) N
    rw [← div_eq_mul_inv, le_div_iff₀ hξ_pos]
    set gInf : mixedSpace K := InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1
    have hsplit :
        ((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ *
            ((∑ i : Fin m, SchwartzBruhat.pureTensor (fInf i) (φ i))
                (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) *
                  ((γ t * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) -
              (∑ i : Fin m, SchwartzBruhat.pureTensor (fInf i) (φ i))
                (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))) -
          directionalDerivCLM γ (∑ i : Fin m, SchwartzBruhat.pureTensor (fInf i) (φ i))
            (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K)) =
        ∑ i : Fin m,
          archDiffQuotError γ (fInf i) t (mixedEmbedding K (ξ : K) * gInf) *
            φ i ((algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K)).2) := by
      rw [map_sum, SchwartzBruhat.sum_apply, SchwartzBruhat.sum_apply, SchwartzBruhat.sum_apply,
        ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact pureTensor_diffQuot_sub_directionalDeriv γ (fInf i) (φ i) ht1 g (ξ : K)
    rw [hsplit]
    have hnorm_le :
        ‖∑ i : Fin m,
            archDiffQuotError γ (fInf i) t (mixedEmbedding K (ξ : K) * gInf) *
              φ i ((algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K)).2)‖ ≤
          ∑ i : Fin m,
            ‖archDiffQuotError γ (fInf i) t (mixedEmbedding K (ξ : K) * gInf)‖ * B i := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB i _) (norm_nonneg _)
    have hpow_le : ‖mixedEmbedding K (ξ : K)‖ ^ N ≤
        M ^ N * ‖mixedEmbedding K (ξ : K) * gInf‖ ^ N := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM g hg (mixedEmbedding K (ξ : K))) N
    calc ‖∑ i : Fin m,
            archDiffQuotError γ (fInf i) t (mixedEmbedding K (ξ : K) * gInf) *
              φ i ((algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K)).2)‖ *
          ‖mixedEmbedding K (ξ : K)‖ ^ N
        ≤ (∑ i : Fin m,
              ‖archDiffQuotError γ (fInf i) t (mixedEmbedding K (ξ : K) * gInf)‖ * B i) *
            (M ^ N * ‖mixedEmbedding K (ξ : K) * gInf‖ ^ N) :=
          mul_le_mul hnorm_le hpow_le (pow_nonneg (norm_nonneg _) N)
            (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (hB0 i))
      _ = M ^ N * ∑ i : Fin m,
            (‖mixedEmbedding K (ξ : K) * gInf‖ ^ N *
              ‖archDiffQuotError γ (fInf i) t (mixedEmbedding K (ξ : K) * gInf)‖) * B i := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ M ^ N * ∑ i : Fin m, (C_i i * |((t : ℝ≥0) : ℝ) - 1|) * B i := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (pow_nonneg hM0 N)
          exact mul_le_mul_of_nonneg_right (hC_i i t hta htb _) (hB0 i)
      _ = C * |((t : ℝ≥0) : ℝ) - 1| := by
          simp only [C]
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Finite-plus-tail splitting of the global adelic theta difference quotient across any compact
subset `B ⊆ mixedSpace K`: the error is bounded by a finite sum over `(J \ {0}) ∩ B` plus a
convergent lattice tail `C * |t - 1| * ∑_{ξ ∈ (J \ {0}) \ B} ‖ξ‖^{-N}`. -/
theorem adelicTheta_diffQuot_split_le
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K)
    {E : Set (IdeleGroup (𝓞 K) K)} (hE : IsCompact E)
    {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b)
    {N : ℕ} (hN : Module.finrank ℚ K < N)
    {B : Set (mixedSpace K)} (hB : IsCompact B) :
    ∃ (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (S : Finset Kˣ) (C : ℝ),
      0 ≤ C ∧
      (∀ ξ : Kˣ, ξ ∈ S ↔
        (ξ : K) ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ∧ mixedEmbedding K (ξ : K) ∈ B) ∧
      ∀ g ∈ E, ∀ t : ℝ≥0ˣ, a ≤ ((t : ℝ≥0) : ℝ) → ((t : ℝ≥0) : ℝ) ≤ b → t ≠ 1 →
        ‖((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ * (adelicTheta f (γ t * g) - adelicTheta f g) -
            adelicTheta (directionalDerivCLM γ f) g‖ ≤
          (∑ ξ ∈ S,
              ‖((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ *
                  (f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) *
                      ((γ t * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) -
                    f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))) -
                directionalDerivCLM γ f
                  (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))‖) +
            C * |((t : ℝ≥0) : ℝ) - 1| *
              ∑' ξ : {ξ : K // ξ ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ∧ ξ ≠ 0 ∧
                  mixedEmbedding K ξ ∉ B},
                (‖mixedEmbedding K ξ.1‖ ^ N)⁻¹ := by
  obtain ⟨J, C, hC0, hzero, hbound⟩ :=
    exists_uniform_diffQuot_tail_bound γ f hE ha ha1 hb1 N
  have hfinK : {ξ : K | ξ ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ∧ ξ ≠ 0 ∧
      mixedEmbedding K ξ ∈ B}.Finite :=
    finite_inter_compact_idealLattice J hB
  have hfinUnits : {ξ : Kˣ | (ξ : K) ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ∧
      mixedEmbedding K (ξ : K) ∈ B}.Finite :=
    (hfinK.preimage Units.val_injective.injOn).subset fun ξ hξ ↦ ⟨hξ.1, ξ.ne_zero, hξ.2⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset Kˣ, ∀ ξ : Kˣ, ξ ∈ S ↔
      (ξ : K) ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ∧ mixedEmbedding K (ξ : K) ∈ B :=
    ⟨hfinUnits.toFinset, fun ξ ↦ by simp⟩
  refine ⟨J, S, C, hC0, hS, fun g hg t hta htb ht1 ↦ ?_⟩
  let term : Kˣ → ℂ := fun ξ ↦
    ((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ *
        (f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) *
            ((γ t * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) -
          f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))) -
      directionalDerivCLM γ f
        (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))
  have hs1 := summable_adelicTheta f (γ t * g)
  have hs2 := summable_adelicTheta f g
  have hs3 := summable_adelicTheta (directionalDerivCLM γ f) g
  have hterm_norm_sum : Summable (fun ξ : Kˣ ↦ ‖term ξ‖) := by
    have h1 := summable_norm_adelicTheta f (γ t * g)
    have h2 := summable_norm_adelicTheta f g
    have h3 := summable_norm_adelicTheta (directionalDerivCLM γ f) g
    refine (((h1.add h2).mul_left ‖((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹‖).add h3).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun ξ ↦ ?_
    refine (norm_sub_le _ _).trans ?_
    gcongr
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
  have hlhs_eq :
      ((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ * (adelicTheta f (γ t * g) - adelicTheta f g) -
          adelicTheta (directionalDerivCLM γ f) g =
        ∑' ξ : Kˣ, term ξ := by
    rw [adelicTheta_def, adelicTheta_def, adelicTheta_def, ← hs1.tsum_sub hs2,
      ← tsum_mul_left, ← ((hs1.sub hs2).mul_left _).tsum_sub hs3]
  rw [hlhs_eq]
  let ι := {ξ : K // ξ ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ∧ ξ ≠ 0 ∧ mixedEmbedding K ξ ∉ B}
  let ιJ := {ξ : K // ξ ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ∧ ξ ≠ 0}
  let toιJ : ι → ιJ := fun ξ ↦ ⟨ξ.1, ξ.2.1, ξ.2.2.1⟩
  have htoιJ_inj : Function.Injective toιJ :=
    fun _ _ hxy ↦ Subtype.ext (congrArg (fun z : ιJ ↦ z.1) hxy)
  have hsum_tail0 : Summable ((fun ξ : ιJ ↦ (‖mixedEmbedding K ξ.1‖ ^ N)⁻¹) ∘ toιJ) :=
    (summable_norm_pow_inv_idealLattice J hN).comp_injective htoιJ_inj
  have hsum_tail : Summable (fun ξ : ι ↦ (‖mixedEmbedding K ξ.1‖ ^ N)⁻¹) := hsum_tail0
  let toUnit : ι → Kˣ := fun ξ ↦ Units.mk0 ξ.1 ξ.2.2.1
  have htoUnit_inj : Function.Injective toUnit := fun _ _ hxy ↦
    Subtype.ext (congrArg (fun u : Kˣ ↦ (u : K)) hxy)
  have hres := norm_tsum_split_tail_set S toUnit htoUnit_inj
    (fun ξ hmem ↦ ξ.2.2.2 ((hS (toUnit ξ)).mp hmem).2)
    term hterm_norm_sum (C * |((t : ℝ≥0) : ℝ) - 1|)
    (fun ξ : ι ↦ (‖mixedEmbedding K ξ.1‖ ^ N)⁻¹) hsum_tail
    (fun u huS hnotRng ↦ by
      have hnotJ : (u : K) ∉ (J : FractionalIdeal (𝓞 K)⁰ K) := by
        intro hJmem
        have hnotB : mixedEmbedding K (u : K) ∉ B := fun hBmem ↦
          huS ((hS u).mpr ⟨hJmem, hBmem⟩)
        exact hnotRng ⟨⟨(u : K), hJmem, u.ne_zero, hnotB⟩, Units.ext rfl⟩
      obtain ⟨h1, h2, h3⟩ := hzero g hg t (u : K) hnotJ
      simp only [term, h1, h2, h3, sub_zero, mul_zero, norm_zero])
    (fun ξ ↦ hbound g hg t hta htb ht1 (toUnit ξ) ξ.2.1)
  exact hres

/-- **Uniform `O(|t - 1|)` Lipschitz rate for the global adelic theta difference quotient on any
compact subset `E ⊆ IdeleGroup (𝓞 K) K`**: combining the uniform lattice confinement and rapid
decay gives a single constant `C ≥ 0` controlling the difference quotient uniformly over `g ∈ E`
and `t ∈ [a, b]`. -/
theorem exists_uniform_adelicTheta_diffQuot_le
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K)
    {E : Set (IdeleGroup (𝓞 K) K)} (hE : IsCompact E)
    {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g ∈ E, ∀ t : ℝ≥0ˣ, a ≤ ((t : ℝ≥0) : ℝ) → ((t : ℝ≥0) : ℝ) ≤ b → t ≠ 1 →
        ‖((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ * (adelicTheta f (γ t * g) - adelicTheta f g) -
            adelicTheta (directionalDerivCLM γ f) g‖ ≤
          C * |((t : ℝ≥0) : ℝ) - 1| := by
  set N : ℕ := Module.finrank ℚ K + 1
  have hN : Module.finrank ℚ K < N := Nat.lt_succ_self _
  obtain ⟨J, S, C₁, hC₁0, hS, hsplit⟩ :=
    adelicTheta_diffQuot_split_le γ f hE ha ha1 hb1 hN isCompact_empty
  have hS_empty : S = ∅ := by
    ext ξ
    simp [hS]
  let Lsum : ℝ := ∑' ξ : {ξ : K // ξ ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ∧ ξ ≠ 0 ∧
      mixedEmbedding K ξ ∉ (∅ : Set (mixedSpace K))}, (‖mixedEmbedding K ξ.1‖ ^ N)⁻¹
  have hLsum0 : 0 ≤ Lsum := tsum_nonneg fun _ ↦ inv_nonneg.mpr (pow_nonneg (norm_nonneg _) N)
  refine ⟨C₁ * Lsum, mul_nonneg hC₁0 hLsum0, fun g hg t hta htb ht1 ↦ ?_⟩
  have h := hsplit g hg t hta htb ht1
  rw [hS_empty, Finset.sum_empty, zero_add] at h
  calc ‖((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ * (adelicTheta f (γ t * g) - adelicTheta f g) -
          adelicTheta (directionalDerivCLM γ f) g‖
      ≤ C₁ * |((t : ℝ≥0) : ℝ) - 1| * Lsum := h
    _ = (C₁ * Lsum) * |((t : ℝ≥0) : ℝ) - 1| := by ring

end UniformEstimates

/-! ### Uniform convergence on compacts and directional differentiability of `adelicTheta` -/

section Compatibility

/-- **Uniform convergence on compact subsets of the idele group**: for every `f ∈ SchwartzBruhat K`,
continuous one-parameter subgroup `γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K`, and compact subset
`E ⊆ IdeleGroup (𝓞 K) K`, the difference quotients
`(adelicTheta f (γ t * g) - adelicTheta f g) / (t - 1)` converge uniformly on `E` to
`adelicTheta (directionalDerivCLM γ f) g` as `t → 1` (`t ≠ 1`). -/
theorem tendstoUniformlyOn_adelicTheta_diffQuot
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K)
    {E : Set (IdeleGroup (𝓞 K) K)} (hE : IsCompact E) :
    TendstoUniformlyOn
      (fun (t : ℝ≥0ˣ) (g : IdeleGroup (𝓞 K) K) ↦
        ((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ * (adelicTheta f (γ t * g) - adelicTheta f g))
      (adelicTheta (directionalDerivCLM γ f))
      (𝓝[≠] (1 : ℝ≥0ˣ)) E := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨C, hC0, hC⟩ :=
    exists_uniform_adelicTheta_diffQuot_le γ f hE (a := 1 / 2) (b := 2)
      (by norm_num) (by norm_num) (by norm_num)
  let δ : ℝ := min (1 / 2) (ε / (C + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hcoe_cont : Continuous (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp Units.continuous_val
  have hnhds : {t : ℝ≥0ˣ | |((t : ℝ≥0) : ℝ) - 1| < δ} ∈ 𝓝 (1 : ℝ≥0ˣ) := by
    have hopen : IsOpen {t : ℝ≥0ˣ | |((t : ℝ≥0) : ℝ) - 1| < δ} :=
      isOpen_lt (continuous_abs.comp (hcoe_cont.sub continuous_const)) continuous_const
    exact hopen.mem_nhds (by simpa [Set.mem_ofPred_eq] using hδ_pos)
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t ht_δ ht_ne g hg
  have hlt_half : |((t : ℝ≥0) : ℝ) - 1| < 1 / 2 := lt_of_lt_of_le ht_δ (min_le_left _ _)
  have hlt_eps : |((t : ℝ≥0) : ℝ) - 1| < ε / (C + 1) := lt_of_lt_of_le ht_δ (min_le_right _ _)
  have habs := abs_lt.mp hlt_half
  have hta : (1 / 2 : ℝ) ≤ ((t : ℝ≥0) : ℝ) := by linarith
  have htb : ((t : ℝ≥0) : ℝ) ≤ 2 := by linarith
  rw [dist_comm, dist_eq_norm]
  calc ‖((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ * (adelicTheta f (γ t * g) - adelicTheta f g) -
          adelicTheta (directionalDerivCLM γ f) g‖
      ≤ C * |((t : ℝ≥0) : ℝ) - 1| := hC g hg t hta htb ht_ne
    _ ≤ (C + 1) * |((t : ℝ≥0) : ℝ) - 1| := by
        nlinarith [abs_nonneg (((t : ℝ≥0) : ℝ) - 1)]
    _ < (C + 1) * (ε / (C + 1)) :=
        mul_lt_mul_of_pos_left hlt_eps (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- **Uniform convergence on compact subsets of the idele class group**: for every
`f ∈ SchwartzBruhat K`, continuous one-parameter subgroup `γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K`, and
compact subset `C ⊆ IdeleClassGroup (𝓞 K) K`, the difference quotients of `adelicThetaClass f`
along `γ` converge uniformly on `C` to `adelicThetaClass (directionalDerivCLM γ f)`. -/
theorem tendstoUniformlyOn_adelicThetaClass_diffQuot
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K)
    {C : Set (IdeleClassGroup (𝓞 K) K)} (hC : IsCompact C) :
    TendstoUniformlyOn
      (fun (t : ℝ≥0ˣ) (c : IdeleClassGroup (𝓞 K) K) ↦
        ((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ *
          (adelicThetaClass f ((γ t : IdeleClassGroup (𝓞 K) K) * c) - adelicThetaClass f c))
      (adelicThetaClass (directionalDerivCLM γ f))
      (𝓝[≠] (1 : ℝ≥0ˣ)) C := by
  obtain ⟨E, hE_compact, hCE⟩ := exists_isCompact_lift_of_isCompact_ideleClassGroup hC
  have hunif := tendstoUniformlyOn_adelicTheta_diffQuot γ f hE_compact
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with t ht c hc
  obtain ⟨g, hgE, rfl⟩ := hCE hc
  have hmul : (γ t : IdeleClassGroup (𝓞 K) K) * (g : IdeleClassGroup (𝓞 K) K) =
      ((γ t * g : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) := rfl
  rw [hmul, adelicThetaClass_mk, adelicThetaClass_mk, adelicThetaClass_mk]
  exact ht g hgE

/-- Pointwise directional derivative limit for `adelicTheta` at any idele `g`:
`lim_{t → 1} (θ_f (γ t * g) - θ_f g) / (t - 1) = θ_{∂_γ f} g`. -/
theorem tendsto_adelicTheta_diffQuot
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) :
    Tendsto
      (fun t : ℝ≥0ˣ ↦
        ((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ * (adelicTheta f (γ t * g) - adelicTheta f g))
      (𝓝[≠] (1 : ℝ≥0ˣ))
      (𝓝 (adelicTheta (directionalDerivCLM γ f) g)) :=
  (tendstoUniformlyOn_adelicTheta_diffQuot γ f isCompact_singleton).tendsto_at
    (Set.mem_singleton g)

/-- Pointwise directional derivative limit for `adelicThetaClass` at any idele class `c`. -/
theorem tendsto_adelicThetaClass_diffQuot
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K) (c : IdeleClassGroup (𝓞 K) K) :
    Tendsto
      (fun t : ℝ≥0ˣ ↦
        ((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ *
          (adelicThetaClass f ((γ t : IdeleClassGroup (𝓞 K) K) * c) - adelicThetaClass f c))
      (𝓝[≠] (1 : ℝ≥0ˣ))
      (𝓝 (adelicThetaClass (directionalDerivCLM γ f) c)) :=
  (tendstoUniformlyOn_adelicThetaClass_diffQuot γ f isCompact_singleton).tendsto_at
    (Set.mem_singleton c)

/-- Pointwise directional derivative limit for the full theta sum `adelicThetaFull`: since `f 0`
is constant along `γ` and `directionalDerivCLM γ f 0 = 0`, the derivative equals
`adelicThetaFull (directionalDerivCLM γ f) g = adelicTheta (directionalDerivCLM γ f) g`. -/
theorem tendsto_adelicThetaFull_diffQuot
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) :
    Tendsto
      (fun t : ℝ≥0ˣ ↦
        ((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ * (adelicThetaFull f (γ t * g) - adelicThetaFull f g))
      (𝓝[≠] (1 : ℝ≥0ˣ))
      (𝓝 (adelicThetaFull (directionalDerivCLM γ f) g)) := by
  have hfn :
      (fun t : ℝ≥0ˣ ↦
        ((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ * (adelicThetaFull f (γ t * g) - adelicThetaFull f g)) =
      fun t : ℝ≥0ˣ ↦
        ((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ * (adelicTheta f (γ t * g) - adelicTheta f g) := by
    ext t
    rw [adelicThetaFull_eq_zero_add_adelicTheta, adelicThetaFull_eq_zero_add_adelicTheta,
      add_sub_add_left_eq_sub]
  have hlim : adelicThetaFull (directionalDerivCLM γ f) g =
      adelicTheta (directionalDerivCLM γ f) g := by
    rw [adelicThetaFull_eq_zero_add_adelicTheta, directionalDerivCLM_apply_zero, zero_add]
  rw [hfn, hlim]
  exact tendsto_adelicTheta_diffQuot γ f g

/-- Real-parameter curve `s ↦ θ_f (γ s * g)` extended by `0` on `s ≤ 0`. -/
private def adelicThetaCurve (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K)
    (g : IdeleGroup (𝓞 K) K) (s : ℝ) : ℂ :=
  if hs : 0 < s then adelicTheta f (γ (posNNRealUnits s hs) * g) else 0

/-- Derivative of `s ↦ θ_f (γ s * g)` at `s = 1` equals `θ_{∂_γ f} g`. -/
theorem hasDerivAt_adelicTheta_oneParam_one
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) :
    HasDerivAt
      (fun s : ℝ ↦ if hs : 0 < s then adelicTheta f (γ (posNNRealUnits s hs) * g) else 0)
      (adelicTheta (directionalDerivCLM γ f) g) 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim := tendsto_adelicTheta_diffQuot γ f g
  have hpos_cont : ContinuousAt (fun s : ℝ ↦ expNNRealUnits (Real.log s)) 1 :=
    continuous_expNNRealUnits.continuousAt.comp (Real.continuousAt_log one_ne_zero)
  have hpos_val : expNNRealUnits (Real.log (1 : ℝ)) = 1 := by simp
  have hmap : Tendsto (fun s : ℝ ↦ expNNRealUnits (Real.log s)) (𝓝[≠] (1 : ℝ))
      (𝓝[≠] (1 : ℝ≥0ˣ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hpos_val ▸ hpos_cont.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
      s hs_pos hs_ne1 h_eq
    have hval := congrArg (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) h_eq
    simp only [coe_expNNRealUnits, Real.exp_log hs_pos, Units.val_one, NNReal.coe_one] at hval
    exact hs_ne1 hval
  refine (hlim.comp hmap).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
    s hs_pos _
  rw [Set.mem_Ioi] at hs_pos
  have hexp_eq : expNNRealUnits (Real.log s) = posNNRealUnits s hs_pos := by
    apply Units.ext
    apply NNReal.eq
    rw [coe_expNNRealUnits, coe_posNNRealUnits, Real.exp_log hs_pos]
  dsimp only [Function.comp_apply]
  rw [hexp_eq, coe_posNNRealUnits, slope_def_module]
  simp only [hs_pos, zero_lt_one, ↓reduceDIte, posNNRealUnits_one, map_one, one_mul,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]

/-- Derivative of `s ↦ θ_f (γ s * g)` at any `t > 0`:
`d/dt (θ_f (γ t * g)) = t⁻¹ * θ_{∂_γ f} (γ t * g)`. -/
theorem hasDerivAt_adelicTheta_oneParam
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ if hs : 0 < s then adelicTheta f (γ (posNNRealUnits s hs) * g) else 0)
      ((t⁻¹ : ℂ) * adelicTheta (directionalDerivCLM γ f) (γ (posNNRealUnits t ht) * g)) t := by
  let F : ℝ → ℂ := fun s ↦
    if hs : 0 < s then adelicTheta f (γ (posNNRealUnits s hs) * (γ (posNNRealUnits t ht) * g))
    else 0
  have h1 : HasDerivAt F
      (adelicTheta (directionalDerivCLM γ f) (γ (posNNRealUnits t ht) * g)) 1 :=
    hasDerivAt_adelicTheta_oneParam_one γ f (γ (posNNRealUnits t ht) * g)
  have h1' : HasDerivAt F
      (adelicTheta (directionalDerivCLM γ f) (γ (posNNRealUnits t ht) * g)) (t * t⁻¹) := by
    rwa [mul_inv_cancel₀ ht.ne']
  have hlin : HasDerivAt (fun s : ℝ ↦ s * t⁻¹) t⁻¹ t := by
    simpa using (hasDerivAt_id t).mul_const t⁻¹
  have hcomp : HasDerivAt (F ∘ fun s : ℝ ↦ s * t⁻¹)
      (t⁻¹ • adelicTheta (directionalDerivCLM γ f) (γ (posNNRealUnits t ht) * g)) t :=
    h1'.scomp t hlin
  refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [Set.mem_Ioi] at hs
    have hst : 0 < s * t⁻¹ := mul_pos hs (inv_pos.mpr ht)
    dsimp only [Function.comp_apply, F]
    simp only [hs, hst, ↓reduceDIte]
    rw [← mul_assoc, ← map_mul, ← posNNRealUnits_mul]
    have harg : posNNRealUnits s hs = posNNRealUnits (s * t⁻¹ * t) (mul_pos hst ht) := by
      apply Units.ext
      apply NNReal.eq
      simp only [coe_posNNRealUnits, inv_mul_cancel_right₀ ht.ne']
    rw [harg]
  · simp [Complex.real_smul]

/-- Derivative of `s ↦ θ_f (γ s * c)` on the idele class group at any `t > 0`. -/
theorem hasDerivAt_adelicThetaClass_oneParam
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K) (c : IdeleClassGroup (𝓞 K) K)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ if hs : 0 < s then
        adelicThetaClass f ((γ (posNNRealUnits s hs) : IdeleClassGroup (𝓞 K) K) * c) else 0)
      ((t⁻¹ : ℂ) * adelicThetaClass (directionalDerivCLM γ f)
        ((γ (posNNRealUnits t ht) : IdeleClassGroup (𝓞 K) K) * c)) t := by
  induction c using QuotientGroup.induction_on with
  | H g =>
    simpa only [← QuotientGroup.mk_mul, adelicThetaClass_mk] using
      hasDerivAt_adelicTheta_oneParam γ f g ht

/-- Derivative of `s ↦ θ_f (γ s * c)` on the idele class group at `t = 1`. -/
theorem hasDerivAt_adelicThetaClass_oneParam_one
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K) (c : IdeleClassGroup (𝓞 K) K) :
    HasDerivAt
      (fun s : ℝ ↦ if hs : 0 < s then
        adelicThetaClass f ((γ (posNNRealUnits s hs) : IdeleClassGroup (𝓞 K) K) * c) else 0)
      (adelicThetaClass (directionalDerivCLM γ f) c) 1 := by
  induction c using QuotientGroup.induction_on with
  | H g =>
    simpa only [← QuotientGroup.mk_mul, adelicThetaClass_mk] using
      hasDerivAt_adelicTheta_oneParam_one γ f g

/-- Derivative of the full theta sum `s ↦ adelicThetaFull f (γ s * g)` at any `t > 0`. -/
theorem hasDerivAt_adelicThetaFull_oneParam
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ if hs : 0 < s then adelicThetaFull f (γ (posNNRealUnits s hs) * g) else 0)
      ((t⁻¹ : ℂ) * adelicThetaFull (directionalDerivCLM γ f) (γ (posNNRealUnits t ht) * g)) t := by
  have h1 := hasDerivAt_adelicTheta_oneParam γ f g ht
  have h2 := (hasDerivAt_const t (f 0)).add h1
  rw [zero_add] at h2
  have hlim : adelicThetaFull (directionalDerivCLM γ f) (γ (posNNRealUnits t ht) * g) =
      adelicTheta (directionalDerivCLM γ f) (γ (posNNRealUnits t ht) * g) := by
    rw [adelicThetaFull_eq_zero_add_adelicTheta, directionalDerivCLM_apply_zero, zero_add]
  rw [hlim]
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [Set.mem_Ioi] at hs
  simp only [Pi.add_apply, hs, ↓reduceDIte, adelicThetaFull_eq_zero_add_adelicTheta]

end Compatibility

/-! ### Higher-order directional derivatives and `C^∞` smoothness along `γ` -/

section HigherSmoothness

/-- The Euler (multiplicative) differential operator `(t d/dt)` on functions `ℝ → ℂ`. -/
def eulerDerivOp (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) * deriv F t

/-- Formula for `eulerDerivOp`. -/
theorem eulerDerivOp_apply (F : ℝ → ℂ) (t : ℝ) :
    eulerDerivOp F t = (t : ℂ) * deriv F t := by rfl

/-- Applying `eulerDerivOp` once to `s ↦ θ_f (γ s * g)` agrees on `(0, ∞)` with
`s ↦ θ_{∂_γ f} (γ s * g)`. -/
private lemma eulerDerivOp_adelicTheta_oneParam_eqOn
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) :
    Set.EqOn
      (eulerDerivOp (fun s : ℝ ↦ if hs : 0 < s then
        adelicTheta f (γ (posNNRealUnits s hs) * g) else 0))
      (fun s : ℝ ↦ if hs : 0 < s then
        adelicTheta (directionalDerivCLM γ f) (γ (posNNRealUnits s hs) * g) else 0)
      (Set.Ioi (0 : ℝ)) := by
  intro t ht
  rw [Set.mem_Ioi] at ht
  dsimp only
  rw [eulerDerivOp_apply, (hasDerivAt_adelicTheta_oneParam γ f g ht).deriv,
    ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), one_mul]
  simp only [ht, ↓reduceDIte]

/-- Two functions agreeing on an open set have agreeing `eulerDerivOp^[n]` on that open set. -/
private lemma iterated_eulerDerivOp_eqOn_of_eqOn {U : Set ℝ} (hU : IsOpen U) {F G : ℝ → ℂ}
    (hFG : Set.EqOn F G U) (n : ℕ) :
    Set.EqOn (eulerDerivOp^[n] F) (eulerDerivOp^[n] G) U := by
  induction n generalizing F G with
  | zero => exact hFG
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    refine ih fun t ht ↦ ?_
    have hev : F =ᶠ[𝓝 t] G := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds ht, hFG⟩
    rw [eulerDerivOp_apply, eulerDerivOp_apply, hev.deriv_eq]

/-- **Higher-order compatibility**: iterating the Euler operator `t d/dt` `n` times on
`s ↦ θ_f (γ s * g)` equals `θ_{∂_γ^n f} (γ t * g)` for every `t > 0`. -/
theorem iterated_eulerDerivOp_adelicTheta_oneParam
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    eulerDerivOp^[n]
      (fun s : ℝ ↦ if hs : 0 < s then adelicTheta f (γ (posNNRealUnits s hs) * g) else 0) t =
      adelicTheta ((directionalDerivCLM γ)^[n] f) (γ (posNNRealUnits t ht) * g) := by
  induction n generalizing f with
  | zero =>
    simp [ht]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep := iterated_eulerDerivOp_eqOn_of_eqOn isOpen_Ioi
      (eulerDerivOp_adelicTheta_oneParam_eqOn γ f g) n ht
    rw [hstep]
    exact ih (directionalDerivCLM γ f)

/-- `C^m` smoothness of `s ↦ θ_f (γ s * g)` on `(0, ∞)` for every finite order `m : ℕ`, proved by
induction on `m` simultaneously over all `f : SchwartzBruhat K`. -/
private lemma contDiffOn_nat_adelicTheta_oneParam
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (g : IdeleGroup (𝓞 K) K) (m : ℕ) :
    ∀ f : SchwartzBruhat K,
      ContDiffOn ℝ (m : WithTop ℕ∞)
        (fun s : ℝ ↦ if hs : 0 < s then adelicTheta f (γ (posNNRealUnits s hs) * g) else 0)
        (Set.Ioi (0 : ℝ)) := by
  induction m with
  | zero =>
    intro f
    rw [Nat.cast_zero, contDiffOn_zero]
    have hpos_cont : ContinuousOn (fun s : ℝ ↦ expNNRealUnits (Real.log s)) (Set.Ioi (0 : ℝ)) :=
      continuous_expNNRealUnits.continuousOn.comp
        (Real.continuousOn_log.mono fun s hs ↦ ne_of_gt hs) (Set.mapsTo_univ _ _)
    have hcont : ContinuousOn
        (fun s : ℝ ↦ adelicTheta f (γ (expNNRealUnits (Real.log s)) * g)) (Set.Ioi (0 : ℝ)) :=
      (continuous_adelicTheta f).continuousOn.comp
        ((γ.continuous.continuousOn.comp hpos_cont (Set.mapsTo_univ _ _)).mul continuousOn_const)
        (Set.mapsTo_univ _ _)
    refine hcont.congr fun s hs ↦ ?_
    rw [Set.mem_Ioi] at hs
    have hexp : expNNRealUnits (Real.log s) = posNNRealUnits s hs := by
      apply Units.ext
      apply NNReal.eq
      rw [coe_expNNRealUnits, coe_posNNRealUnits, Real.exp_log hs]
    simp only [hs, ↓reduceDIte, hexp]
  | succ m ih =>
    intro f
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht ↦
        (hasDerivAt_adelicTheta_oneParam γ f g ht).differentiableAt.differentiableWithinAt,
      fun hm_eq ↦ by exact absurd hm_eq (WithTop.coe_ne_top), ?_⟩
    have hinv : ContDiffOn ℝ (m : WithTop ℕ∞) (fun s : ℝ ↦ (s⁻¹ : ℂ)) (Set.Ioi (0 : ℝ)) := by
      have hreal : ContDiffOn ℝ (m : WithTop ℕ∞) (fun s : ℝ ↦ s⁻¹) (Set.Ioi (0 : ℝ)) :=
        contDiffOn_id.inv fun s hs ↦ ne_of_gt hs
      have hc := (Complex.ofRealCLM.contDiff (n := (m : WithTop ℕ∞))).comp_contDiffOn hreal
      exact hc.congr fun s _ ↦ (Complex.ofReal_inv s).symm
    have hprod : ContDiffOn ℝ (m : WithTop ℕ∞)
        (fun s : ℝ ↦ (s⁻¹ : ℂ) *
          (if hs : 0 < s then
            adelicTheta (directionalDerivCLM γ f) (γ (posNNRealUnits s hs) * g) else 0))
        (Set.Ioi (0 : ℝ)) :=
      hinv.mul (ih (directionalDerivCLM γ f))
    refine hprod.congr fun s hs ↦ ?_
    rw [Set.mem_Ioi] at hs
    rw [(hasDerivAt_adelicTheta_oneParam γ f g hs).deriv]
    simp only [hs, ↓reduceDIte]

/-- **`C^∞` smoothness along any continuous one-parameter subgroup**: for every
`f ∈ SchwartzBruhat K` and `g ∈ IdeleGroup (𝓞 K) K`, the curve `s ↦ θ_f (γ s * g)` is smooth
(`C^∞`) on `(0, ∞)`. -/
theorem contDiffOn_adelicTheta_oneParam
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) :
    ContDiffOn ℝ ∞
      (fun s : ℝ ↦ if hs : 0 < s then adelicTheta f (γ (posNNRealUnits s hs) * g) else 0)
      (Set.Ioi (0 : ℝ)) :=
  contDiffOn_infty.mpr fun m ↦ contDiffOn_nat_adelicTheta_oneParam γ g m f

/-- **`C^∞` smoothness on the idele class group** along any continuous one-parameter subgroup. -/
theorem contDiffOn_adelicThetaClass_oneParam
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K) (c : IdeleClassGroup (𝓞 K) K) :
    ContDiffOn ℝ ∞
      (fun s : ℝ ↦ if hs : 0 < s then
        adelicThetaClass f ((γ (posNNRealUnits s hs) : IdeleClassGroup (𝓞 K) K) * c) else 0)
      (Set.Ioi (0 : ℝ)) := by
  induction c using QuotientGroup.induction_on with
  | H g =>
    simpa only [← QuotientGroup.mk_mul, adelicThetaClass_mk] using
      contDiffOn_adelicTheta_oneParam γ f g

end HigherSmoothness

/-! ### Non-vacuity witnesses on arbitrary number fields -/

section NonVacuityWitness

variable (K) in
/-- The canonical global Gaussian Schwartz–Bruhat function
`archGaussianSchwartz 1 ⊗ 1_{𝒪̂_K} ∈ SchwartzBruhat K`. -/
def gaussianAdelicSchwartz : SchwartzBruhat K :=
  SchwartzBruhat.pureTensor (archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one))
    (FiniteSchwartzBruhat.integralAdelesIndicator K)

/-- `gaussianAdelicSchwartz K` evaluates to `1` at `0 : AdeleRing (𝓞 K) K`. -/
theorem gaussianAdelicSchwartz_zero :
    gaussianAdelicSchwartz K 0 = 1 := by
  rw [gaussianAdelicSchwartz, SchwartzBruhat.pureTensor_apply]
  have h1 : (0 : AdeleRing (𝓞 K) K).1 = 0 := rfl
  have h2 : (0 : AdeleRing (𝓞 K) K).2 = 0 := rfl
  rw [h1, h2, map_zero, archGaussianSchwartz_apply, archGaussian_zero,
    FiniteSchwartzBruhat.integralAdelesIndicator_zero, mul_one]

/-- `gaussianAdelicSchwartz K` is nonzero on every number field `K`. -/
theorem gaussianAdelicSchwartz_ne_zero : gaussianAdelicSchwartz K ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : SchwartzBruhat K ↦ f 0) h
  rw [gaussianAdelicSchwartz_zero, SchwartzBruhat.zero_apply] at h0
  exact one_ne_zero h0

/-- The global adelic theta series of `gaussianAdelicSchwartz K` at `g = 1` has strictly positive
real part (in particular, is nonzero) on every number field `K`. -/
theorem adelicTheta_gaussianAdelicSchwartz_one_re_pos :
    0 < (adelicTheta (gaussianAdelicSchwartz K) 1).re := by
  rw [adelicTheta_def]
  have hsum := summable_adelicTheta (gaussianAdelicSchwartz K) 1
  have hre : (∑' ξ : Kˣ, gaussianAdelicSchwartz K
      (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (1 : IdeleGroup (𝓞 K) K))).re =
      ∑' ξ : Kˣ, (gaussianAdelicSchwartz K
        (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (1 : IdeleGroup (𝓞 K) K))).re := by
    simpa using Complex.reCLM.map_tsum hsum
  rw [hre]
  have hsum_re : Summable (fun ξ : Kˣ ↦ (gaussianAdelicSchwartz K
      (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (1 : IdeleGroup (𝓞 K) K))).re) :=
    Complex.reCLM.summable hsum
  have hterm_nonneg : ∀ ξ : Kˣ,
      0 ≤ (gaussianAdelicSchwartz K
        (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (1 : IdeleGroup (𝓞 K) K))).re := by
    intro ξ
    rw [gaussianAdelicSchwartz, SchwartzBruhat.pureTensor_apply, archGaussianSchwartz_apply,
      FiniteSchwartzBruhat.integralAdelesIndicator_apply]
    by_cases hmem : (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) *
        (1 : IdeleGroup (𝓞 K) K)).2 ∈
        (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K))
    · rw [Set.indicator_of_mem hmem, mul_one]
      exact (archGaussian_re_pos _ _).le
    · rw [Set.indicator_of_notMem hmem, mul_zero, Complex.zero_re]
  have hone_pos : 0 < (gaussianAdelicSchwartz K
      (algebraMap K (AdeleRing (𝓞 K) K) ((1 : Kˣ) : K) * (1 : IdeleGroup (𝓞 K) K))).re := by
    rw [gaussianAdelicSchwartz, SchwartzBruhat.pureTensor_apply, archGaussianSchwartz_apply,
      FiniteSchwartzBruhat.integralAdelesIndicator_apply, Units.val_one, map_one, Units.val_one,
      mul_one]
    have h2 : (1 : AdeleRing (𝓞 K) K).2 = 1 := rfl
    rw [h2, Set.indicator_of_mem (FiniteAdeleRing.integralAdeles (𝓞 K) K).one_mem, mul_one]
    exact archGaussian_re_pos _ _
  exact lt_of_lt_of_le hone_pos (hsum_re.le_tsum (1 : Kˣ) fun ξ _ ↦ hterm_nonneg ξ)

/-- Exact formula for `normAtPlace v (mixedOneParamReal (ideleNormSection K w) s * x)` at
`s > 0`. -/
private lemma normAtPlace_ideleNormSection_mul (w v : InfinitePlace K) {s : ℝ} (hs : 0 < s)
    (x : mixedSpace K) :
    normAtPlace v (mixedOneParamReal (ideleNormSection K w) s * x) =
      (if v = w then s ^ ((w.mult : ℝ)⁻¹) else 1) * normAtPlace v x := by
  rw [map_mul, mixedOneParamReal_eq_mixedOneParam _ hs]
  congr 1
  let t : ℝ≥0ˣ := posNNRealUnits s hs
  have ht_val : ((t : ℝ≥0) : ℝ) = s := coe_posNNRealUnits s hs
  have hnorm_at : normAtPlace v (mixedOneParam (ideleNormSection K w) t) =
      ‖(v.ideleInfiniteCoord (ideleNormSection K w t) : v.Completion)‖ := by
    rw [mixedOneParam_def, InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    by_cases hv : v.IsReal
    · rw [normAtPlace_apply_of_isReal hv]
      dsimp only
      rw [← InfinitePlace.coe_ideleInfiniteCoord v (ideleNormSection K w t)]
      exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero
        (map_zero _) _
    · have hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
      rw [normAtPlace_apply_of_isComplex hvc]
      dsimp only
      rw [← InfinitePlace.coe_ideleInfiniteCoord v (ideleNormSection K w t)]
      exact (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
        (map_zero _) _
  rw [hnorm_at, ideleNormSection_apply]
  split_ifs with hvw
  · subst hvw
    rw [InfinitePlace.ideleInfiniteCoord_ofCompletion_self]
    have hpow : ‖(completionNormSection v t : v.Completion)‖ ^ v.mult = s := by
      have h := completionNormalizedAbsValue_completionNormSection v t
      rw [completionNormalizedAbsValue_apply, ht_val] at h
      exact h
    have hmult_pos : (0 : ℝ) < v.mult := by
      rcases v.isReal_or_isComplex with hr | hc
      · rw [mult_isReal ⟨v, hr⟩]; norm_num
      · rw [mult_isComplex ⟨v, hc⟩]; norm_num
    have hnonneg : 0 ≤ ‖(completionNormSection v t : v.Completion)‖ := norm_nonneg _
    calc ‖(completionNormSection v t : v.Completion)‖
        = (‖(completionNormSection v t : v.Completion)‖ ^ (v.mult : ℝ)) ^ ((v.mult : ℝ)⁻¹) := by
          rw [← Real.rpow_mul hnonneg, mul_inv_cancel₀ hmult_pos.ne', Real.rpow_one]
      _ = s ^ ((v.mult : ℝ)⁻¹) := by rw [Real.rpow_natCast, hpow]
  · rw [InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne v hvw, Units.val_one, norm_one]

/-- Exact formula for the archimedean directional derivative of `archGaussianSchwartz 1` along
TauCeti's canonical idele-norm section `ideleNormSection K w`. -/
private lemma archDirectionalDerivCLM_ideleNormSection_gaussian (w : InfinitePlace K)
    (x : mixedSpace K) :
    archDirectionalDerivCLM (ideleNormSection K w)
        (archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one)) x =
      ((-(Real.pi * (2 * (w.mult : ℝ)⁻¹ * normAtPlace w x ^ 2)) *
        Real.exp (-Real.pi * ∑ v : InfinitePlace K, normAtPlace v x ^ 2) : ℝ) : ℂ) := by
  have h1 := hasDerivAt_archPullback_one (ideleNormSection K w)
    (archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one)) x
  let c : ℝ := ∑ v ∈ Finset.univ.erase w, normAtPlace v x ^ 2
  have hsum_split (s : ℝ) (hs : 0 < s) :
      ∑ v : InfinitePlace K,
          normAtPlace v (mixedOneParamReal (ideleNormSection K w) s * x) ^ 2 =
        s ^ (2 * (w.mult : ℝ)⁻¹) * normAtPlace w x ^ 2 + c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    congr 1
    · rw [normAtPlace_ideleNormSection_mul w w hs x]
      simp only [↓reduceIte, mul_pow, ← Real.rpow_natCast (s ^ ((w.mult : ℝ)⁻¹)) 2,
        ← Real.rpow_mul hs.le, Nat.cast_ofNat, mul_comm ((w.mult : ℝ)⁻¹) 2]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [normAtPlace_ideleNormSection_mul w v hs x]
      simp only [Finset.ne_of_mem_erase hv, ↓reduceIte, one_mul]
  have hderiv_real : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-Real.pi * (s ^ (2 * (w.mult : ℝ)⁻¹) * normAtPlace w x ^ 2 + c)))
      (-(Real.pi * (2 * (w.mult : ℝ)⁻¹ * normAtPlace w x ^ 2)) *
        Real.exp (-Real.pi * ∑ v : InfinitePlace K, normAtPlace v x ^ 2)) 1 := by
    have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (2 * (w.mult : ℝ)⁻¹))
        (2 * (w.mult : ℝ)⁻¹) 1 := by
      simpa using Real.hasDerivAt_rpow_const (p := 2 * (w.mult : ℝ)⁻¹) (Or.inl one_ne_zero)
    have hinner : HasDerivAt
        (fun s : ℝ ↦ -Real.pi * (s ^ (2 * (w.mult : ℝ)⁻¹) * normAtPlace w x ^ 2 + c))
        (-Real.pi * (2 * (w.mult : ℝ)⁻¹ * normAtPlace w x ^ 2)) 1 := by
      simpa using ((hrpow.mul_const (normAtPlace w x ^ 2)).add_const c).const_mul (-Real.pi)
    have hexp := hinner.exp
    have hsum1 : (1 : ℝ) ^ (2 * (w.mult : ℝ)⁻¹) * normAtPlace w x ^ 2 + c =
        ∑ v : InfinitePlace K, normAtPlace v x ^ 2 := by
      rw [Real.one_rpow, one_mul]
      exact Finset.add_sum_erase Finset.univ (fun v : InfinitePlace K ↦ normAtPlace v x ^ 2)
        (Finset.mem_univ w)
    rw [hsum1] at hexp
    convert hexp using 1
    ring
  have hderiv_complex : HasDerivAt
      (fun s : ℝ ↦ (Real.exp (-Real.pi * (s ^ (2 * (w.mult : ℝ)⁻¹) *
        normAtPlace w x ^ 2 + c)) : ℂ))
      ((-(Real.pi * (2 * (w.mult : ℝ)⁻¹ * normAtPlace w x ^ 2)) *
        Real.exp (-Real.pi * ∑ v : InfinitePlace K, normAtPlace v x ^ 2) : ℝ) : ℂ) 1 :=
    hderiv_real.ofReal_comp
  have hev : (fun s : ℝ ↦ archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one)
        (mixedOneParamReal (ideleNormSection K w) s * x)) =ᶠ[𝓝 (1 : ℝ)]
      fun s : ℝ ↦ (Real.exp (-Real.pi * (s ^ (2 * (w.mult : ℝ)⁻¹) *
        normAtPlace w x ^ 2 + c)) : ℂ) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
    rw [archGaussianSchwartz_apply, archGaussian_apply]
    simp only [Pi.one_apply, one_mul, hsum_split s hs]
  exact h1.unique (hderiv_complex.congr_of_eventuallyEq hev)

/-- **Non-vacuity of directional derivative compatibility**: for any number field `K` and infinite
place `w`, the directional derivative of the global adelic theta function of
`gaussianAdelicSchwartz K` along the canonical norm section `ideleNormSection K w` at `g = 1`
has strictly negative real part (in particular, is nonzero). -/
theorem adelicTheta_directionalDeriv_gaussian_re_neg (w : InfinitePlace K) :
    (adelicTheta (directionalDerivCLM (ideleNormSection K w) (gaussianAdelicSchwartz K)) 1).re <
      0 := by
  rw [adelicTheta_def]
  have hsum := summable_adelicTheta
    (directionalDerivCLM (ideleNormSection K w) (gaussianAdelicSchwartz K)) 1
  have hre : (∑' ξ : Kˣ, directionalDerivCLM (ideleNormSection K w) (gaussianAdelicSchwartz K)
      (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (1 : IdeleGroup (𝓞 K) K))).re =
      ∑' ξ : Kˣ, (directionalDerivCLM (ideleNormSection K w) (gaussianAdelicSchwartz K)
        (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (1 : IdeleGroup (𝓞 K) K))).re := by
    simpa using Complex.reCLM.map_tsum hsum
  rw [hre]
  have hsum_re : Summable (fun ξ : Kˣ ↦ (directionalDerivCLM (ideleNormSection K w)
      (gaussianAdelicSchwartz K)
      (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (1 : IdeleGroup (𝓞 K) K))).re) :=
    Complex.reCLM.summable hsum
  have hmult_pos : (0 : ℝ) < w.mult := by
    rcases w.isReal_or_isComplex with hr | hc
    · rw [mult_isReal ⟨w, hr⟩]; norm_num
    · rw [mult_isComplex ⟨w, hc⟩]; norm_num
  have hterm_nonpos : ∀ ξ : Kˣ,
      (directionalDerivCLM (ideleNormSection K w) (gaussianAdelicSchwartz K)
        (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (1 : IdeleGroup (𝓞 K) K))).re ≤ 0 := by
    intro ξ
    rw [gaussianAdelicSchwartz, directionalDerivCLM_pureTensor, SchwartzBruhat.pureTensor_apply,
      archDirectionalDerivCLM_ideleNormSection_gaussian,
      FiniteSchwartzBruhat.integralAdelesIndicator_apply]
    by_cases hmem : (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) *
        (1 : IdeleGroup (𝓞 K) K)).2 ∈
        (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K))
    · rw [Set.indicator_of_mem hmem, mul_one, Complex.ofReal_re]
      have hpos : 0 ≤ Real.pi * (2 * (w.mult : ℝ)⁻¹ *
          normAtPlace w (InfiniteAdeleRing.ringEquiv_mixedSpace K
            (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (1 : IdeleGroup (𝓞 K) K)).1) ^ 2) *
          Real.exp (-Real.pi * ∑ v : InfinitePlace K,
            normAtPlace v (InfiniteAdeleRing.ringEquiv_mixedSpace K
              (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (1 : IdeleGroup (𝓞 K) K)).1) ^ 2) := by
        positivity
      linarith
    · rw [Set.indicator_of_notMem hmem, mul_zero, Complex.zero_re]
  have hone_neg :
      (directionalDerivCLM (ideleNormSection K w) (gaussianAdelicSchwartz K)
        (algebraMap K (AdeleRing (𝓞 K) K) ((1 : Kˣ) : K) * (1 : IdeleGroup (𝓞 K) K))).re < 0 := by
    rw [gaussianAdelicSchwartz, directionalDerivCLM_pureTensor, SchwartzBruhat.pureTensor_apply,
      archDirectionalDerivCLM_ideleNormSection_gaussian,
      FiniteSchwartzBruhat.integralAdelesIndicator_apply, Units.val_one, map_one, Units.val_one,
      mul_one]
    have h1 : (1 : AdeleRing (𝓞 K) K).1 = 1 := rfl
    have h2 : (1 : AdeleRing (𝓞 K) K).2 = 1 := rfl
    rw [h1, h2, map_one, Set.indicator_of_mem (FiniteAdeleRing.integralAdeles (𝓞 K) K).one_mem,
      mul_one, Complex.ofReal_re, map_one]
    have hpos : 0 < Real.pi * (2 * (w.mult : ℝ)⁻¹ * (1 : ℝ) ^ 2) *
        Real.exp (-Real.pi * ∑ v : InfinitePlace K, normAtPlace v (1 : mixedSpace K) ^ 2) := by
      positivity
    linarith
  have hle : (∑' ξ : Kˣ, (directionalDerivCLM (ideleNormSection K w) (gaussianAdelicSchwartz K)
        (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (1 : IdeleGroup (𝓞 K) K))).re) ≤
      (directionalDerivCLM (ideleNormSection K w) (gaussianAdelicSchwartz K)
        (algebraMap K (AdeleRing (𝓞 K) K) ((1 : Kˣ) : K) * (1 : IdeleGroup (𝓞 K) K))).re := by
    have hneg_sum := hsum_re.neg
    have hge := hneg_sum.le_tsum (1 : Kˣ) fun ξ _ ↦ neg_nonneg.mpr (hterm_nonpos ξ)
    rw [tsum_neg] at hge
    linarith
  exact lt_of_le_of_lt hle hone_neg

end NonVacuityWitness

end NumberField.AdelicTheta
