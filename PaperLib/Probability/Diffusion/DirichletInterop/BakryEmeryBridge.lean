module

public import PaperLib.Analysis.DirichletForm.Basic
public import PaperLib.Analysis.DirichletForm.PathGraph
public import PaperLib.Dynamics.Ergodic.KoopmanInterop.KoopmanProjectionBridge
public import PaperLib.Probability.Diffusion.BakryEmery
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.LogSobolev.BakryEmery
public import PaperLib.Probability.MarkovChain.CheegerMixing

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Poincare

/-!
# Reversible Markov Dirichlet Forms, Variational Spectral Gaps, and Bakry–Émery Bridges
Cross-stack bridges in `namespace Probability.Diffusion.DirichletInterop` connecting Koopman
projections, Beurling–Deny and Kigami Dirichlet forms, reversible Markov spectral gaps,
Ornstein–Uhlenbeck $\Gamma_2$ calculus, and Bakry–Émery logarithmic Sobolev inequalities.

## Main declarations
* `Probability.Diffusion.DirichletInterop.reversibleMarkov_to_dirichletForm`
* `Probability.Diffusion.DirichletInterop.spectralGap_iff_poincareVarianceBound`
* `Probability.Diffusion.DirichletInterop.spectralGap_implies_l2ExponentialDecay`
* `Probability.Diffusion.DirichletInterop.bakryEmery_lsi_implies_poincare_two_mul`
* `Probability.Diffusion.DirichletInterop.dirichletForm_tensorization_spectralGap`
-/
public section
noncomputable section
open Dynamics.Ergodic.KoopmanInterop Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal ProbabilityTheory Topology
namespace Probability.Diffusion.DirichletInterop
/-! ### 1. Reversible Markov kernels, Beurling–Deny Dirichlet forms, and OU integration by parts -/
section ReversibleMarkovDirichletForm
variable {X : Type*} [MeasurableSpace X]
/-- First-coordinate projection preserves `(μ ⊗ₘ κ) → μ` for any Markov kernel `κ`. -/
theorem measurePreserving_fst_compProd (κ : Kernel X X) [IsMarkovKernel κ]
    (μ : Measure X) [SFinite μ] : MeasurePreserving Prod.fst (μ ⊗ₘ κ) μ :=
  ⟨measurable_fst, Measure.fst_compProd μ κ⟩
/-- Second-coordinate projection preserves `(μ ⊗ₘ κ) → μ` whenever `κ.Invariant μ`. -/
theorem measurePreserving_snd_compProd {κ : Kernel X X} [IsMarkovKernel κ] {μ : Measure X}
    [SFinite μ] (hinv : κ.Invariant μ) : MeasurePreserving Prod.snd (μ ⊗ₘ κ) μ := by
  refine ⟨measurable_snd, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply measurable_snd hB,
    show Prod.snd ⁻¹' B = (Set.univ : Set X) ×ˢ B by ext p; simp,
    Measure.compProd_apply_prod .univ hB, Measure.restrict_univ,
    ← Measure.bind_apply hB (Kernel.aemeasurable κ), hinv.def]
private lemma measurePreserving_swap_compProd {κ : Kernel X X} [IsMarkovKernel κ] {μ : Measure X}
    [IsFiniteMeasure μ] (hrev : κ.IsReversible μ) :
    MeasurePreserving Prod.swap (μ ⊗ₘ κ) (μ ⊗ₘ κ) := by
  have : IsFiniteMeasure ((μ ⊗ₘ κ).map Prod.swap) := Measure.isFiniteMeasure_map _ _
  refine ⟨measurable_swap, Measure.ext_prod fun {A B} hA hB ↦ ?_⟩
  rw [Measure.map_apply measurable_swap (hA.prod hB),
    show Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A by ext p; exact and_comm,
    Measure.compProd_apply_prod hB hA, Measure.compProd_apply_prod hA hB, hrev hB hA]
private def compProdFstCLM (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [SFinite μ] :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ ⊗ₘ κ) :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst_compProd κ μ)).toContinuousLinearMap
private def compProdSndCLM (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [SFinite μ]
    (hinv : κ.Invariant μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ ⊗ₘ κ) :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd
    (measurePreserving_snd_compProd hinv)).toContinuousLinearMap
private def compProdDiffCLM (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [SFinite μ]
    (hinv : κ.Invariant μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ ⊗ₘ κ) :=
  compProdFstCLM κ μ - compProdSndCLM κ μ hinv
private lemma coeFn_compProdDiffCLM (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X)
    [SFinite μ] (hinv : κ.Invariant μ) (w : Lp ℝ 2 μ) :
    ⇑(compProdDiffCLM κ μ hinv w) =ᵐ[μ ⊗ₘ κ] fun p : X × X ↦ (w : X → ℝ) p.1 - (w : X → ℝ) p.2 := by
  dsimp [compProdDiffCLM, compProdFstCLM, compProdSndCLM]
  have h1 : ⇑(Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst_compProd κ μ) w)
      =ᵐ[μ ⊗ₘ κ] fun p : X × X ↦ (w : X → ℝ) p.1 := by
    rw [Lp.compMeasurePreservingₗᵢ_apply]
    exact Lp.coeFn_compMeasurePreserving w (measurePreserving_fst_compProd κ μ)
  have h2 : ⇑(Lp.compMeasurePreservingₗᵢ ℝ Prod.snd (measurePreserving_snd_compProd hinv) w)
      =ᵐ[μ ⊗ₘ κ] fun p : X × X ↦ (w : X → ℝ) p.2 := by
    rw [Lp.compMeasurePreservingₗᵢ_apply]
    exact Lp.coeFn_compMeasurePreserving w (measurePreserving_snd_compProd hinv)
  exact (Lp.coeFn_sub _ _).trans (h1.sub h2)
private lemma integrable_sub_sq_compProd (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X)
    [SFinite μ] (hinv : κ.Invariant μ) (w : Lp ℝ 2 μ) :
    Integrable (fun p : X × X ↦
      ((w : X → ℝ) p.1 - (w : X → ℝ) p.2) * ((w : X → ℝ) p.1 - (w : X → ℝ) p.2)) (μ ⊗ₘ κ) := by
  refine (Lp.memLp (compProdDiffCLM κ μ hinv w)).integrable_sq.congr ?_
  filter_upwards [coeFn_compProdDiffCLM κ μ hinv w] with p hp; rw [hp, sq]
/-- Bounded `L²(μ)` Markov transition operator associated with an invariant Markov kernel `κ`. -/
def markovKernelL2Op (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [SFinite μ]
    (hinv : κ.Invariant μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (compProdFstCLM κ μ).adjoint.comp (compProdSndCLM κ μ hinv)
/-- Inner-product evaluation formula for `markovKernelL2Op`. -/
lemma markovKernelL2Op_def (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [SFinite μ]
    (hinv : κ.Invariant μ) (u v : Lp ℝ 2 μ) :
    ⟪markovKernelL2Op κ μ hinv u, v⟫_ℝ =
      ⟪(Lp.compMeasurePreservingₗᵢ ℝ Prod.snd (measurePreserving_snd_compProd hinv)) u,
        (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst_compProd κ μ)) v⟫_ℝ := by
  dsimp [markovKernelL2Op, compProdFstCLM, compProdSndCLM]
  rw [ContinuousLinearMap.adjoint_inner_left]; rfl
/-- `markovKernelL2Op` is an `L²(μ)` contraction: `‖markovKernelL2Op κ μ hinv u‖ ≤ ‖u‖`. -/
theorem norm_markovKernelL2Op_le (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [SFinite μ]
    (hinv : κ.Invariant μ) (u : Lp ℝ 2 μ) : ‖markovKernelL2Op κ μ hinv u‖ ≤ ‖u‖ := by
  dsimp [markovKernelL2Op]
  have h1 := ContinuousLinearMap.le_opNorm (compProdFstCLM κ μ).adjoint (compProdSndCLM κ μ hinv u)
  have hadj : ‖(compProdFstCLM κ μ).adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact LinearIsometry.norm_toContinuousLinearMap_le _
  rw [show ‖compProdSndCLM κ μ hinv u‖ = ‖u‖ from LinearIsometry.norm_map _ u] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_right hadj (norm_nonneg u)).trans_eq (one_mul _))
/-- `markovKernelL2Op` fixes `koopmanConstOne ℝ μ`. -/
@[simp]
theorem markovKernelL2Op_koopmanConstOne (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X)
    [IsFiniteMeasure μ] (hinv : κ.Invariant μ) :
    markovKernelL2Op κ μ hinv (koopmanConstOne ℝ μ) = koopmanConstOne ℝ μ := by
  apply ext_inner_right ℝ; intro v; rw [markovKernelL2Op_def]
  have hconst {f : X × X → X} (hf : MeasurePreserving f (μ ⊗ₘ κ) μ) :
      Lp.compMeasurePreservingₗᵢ ℝ f hf (koopmanConstOne ℝ μ) = koopmanConstOne ℝ (μ ⊗ₘ κ) := by
    rw [Lp.compMeasurePreservingₗᵢ_apply]; apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ hf).trans
      ((hf.quasiMeasurePreserving.ae_eq_comp (coeFn_koopmanConstOne ℝ μ)).trans
        (coeFn_koopmanConstOne ℝ (μ ⊗ₘ κ)).symm)
  rw [hconst (measurePreserving_snd_compProd hinv),
    ← hconst (measurePreserving_fst_compProd κ μ), LinearIsometry.inner_map_map]
/-- Under `κ.IsReversible μ`, `markovKernelL2Op` is self-adjoint on `Lp ℝ 2 μ`. -/
theorem inner_markovKernelL2Op_symm {κ : Kernel X X} [IsMarkovKernel κ] {μ : Measure X}
    [IsFiniteMeasure μ] (hrev : κ.IsReversible μ) (u v : Lp ℝ 2 μ) :
    ⟪markovKernelL2Op κ μ hrev.invariant u, v⟫_ℝ =
      ⟪u, markovKernelL2Op κ μ hrev.invariant v⟫_ℝ := by
  conv_rhs => rw [real_inner_comm]
  rw [markovKernelL2Op_def, markovKernelL2Op_def]
  let S : Lp ℝ 2 (μ ⊗ₘ κ) →ₗᵢ[ℝ] Lp ℝ 2 (μ ⊗ₘ κ) :=
    Lp.compMeasurePreservingₗᵢ ℝ Prod.swap (measurePreserving_swap_compProd hrev)
  have hS_snd (w : Lp ℝ 2 μ) :
      S (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd (measurePreserving_snd_compProd hrev.invariant) w) =
        Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst_compProd κ μ) w := by
    dsimp [S]; rw [← Lp.compMeasurePreserving_comp_apply]; rfl
  have hS_fst (w : Lp ℝ 2 μ) :
      S (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst_compProd κ μ) w) =
        Lp.compMeasurePreservingₗᵢ ℝ Prod.snd
          (measurePreserving_snd_compProd hrev.invariant) w := by
    dsimp [S]; rw [← Lp.compMeasurePreserving_comp_apply]; rfl
  rw [← S.inner_map_map, hS_snd u, hS_fst v, real_inner_comm]
/-- Symmetric pairwise-difference Dirichlet form on `(⊤ : Submodule ℝ (Lp ℝ 2 μ))` associated with
an invariant Markov kernel `κ` on `(X, μ)`. -/
def reversibleMarkovDirichletForm (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [SFinite μ]
    (hinv : κ.Invariant μ) :
    (⊤ : Submodule ℝ (Lp ℝ 2 μ)) →ₗ[ℝ] (⊤ : Submodule ℝ (Lp ℝ 2 μ)) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ (1 / 2 : ℝ) * ⟪compProdDiffCLM κ μ hinv u.1, compProdDiffCLM κ μ hinv v.1⟫_ℝ
      map_add' := fun _ _ ↦ by simp only [Submodule.coe_add, map_add, inner_add_right]; ring
      map_smul' := fun _ _ ↦ by simp only [SetLike.val_smul, map_smul, real_inner_smul_right,
        RingHom.id_apply, smul_eq_mul]; ring }
  map_add' _ _ := by ext _; simp only [Submodule.coe_add, map_add, inner_add_left,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]; ring
  map_smul' _ _ := by ext _; simp only [SetLike.val_smul, map_smul, real_inner_smul_left,
    RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]; ring
private lemma reversibleMarkovDirichletForm_apply_diff (κ : Kernel X X) [IsMarkovKernel κ]
    (μ : Measure X) [SFinite μ] (hinv : κ.Invariant μ) (u v : (⊤ : Submodule ℝ (Lp ℝ 2 μ))) :
    reversibleMarkovDirichletForm κ μ hinv u v =
      (1 / 2 : ℝ) * ⟪compProdDiffCLM κ μ hinv u.1, compProdDiffCLM κ μ hinv v.1⟫_ℝ := rfl
private lemma reversibleMarkovDirichletForm_symm (κ : Kernel X X) [IsMarkovKernel κ]
    (μ : Measure X) [SFinite μ] (hinv : κ.Invariant μ) (u v : (⊤ : Submodule ℝ (Lp ℝ 2 μ))) :
    reversibleMarkovDirichletForm κ μ hinv u v = reversibleMarkovDirichletForm κ μ hinv v u := by
  rw [reversibleMarkovDirichletForm_apply_diff, reversibleMarkovDirichletForm_apply_diff,
    real_inner_comm]
private lemma reversibleMarkovDirichletForm_nonneg (κ : Kernel X X) [IsMarkovKernel κ]
    (μ : Measure X) [SFinite μ] (hinv : κ.Invariant μ) (u : (⊤ : Submodule ℝ (Lp ℝ 2 μ))) :
    0 ≤ reversibleMarkovDirichletForm κ μ hinv u u := by
  rw [reversibleMarkovDirichletForm_apply_diff, real_inner_self_eq_norm_sq]; positivity
private lemma reversibleMarkovDirichletForm_self_le (κ : Kernel X X) [IsMarkovKernel κ]
    (μ : Measure X) [SFinite μ] (hinv : κ.Invariant μ) (u : (⊤ : Submodule ℝ (Lp ℝ 2 μ))) :
    reversibleMarkovDirichletForm κ μ hinv u u ≤ 2 * ‖u.1‖ ^ 2 := by
  rw [reversibleMarkovDirichletForm_apply_diff, real_inner_self_eq_norm_sq]
  have h1 : ‖compProdFstCLM κ μ u.1‖ = ‖u.1‖ := LinearIsometry.norm_map _ u.1
  have h2 : ‖compProdSndCLM κ μ hinv u.1‖ = ‖u.1‖ := LinearIsometry.norm_map _ u.1
  have hnorm : ‖compProdDiffCLM κ μ hinv u.1‖ ≤ 2 * ‖u.1‖ := by
    rw [compProdDiffCLM, sub_apply]
    linarith [norm_sub_le (compProdFstCLM κ μ u.1) (compProdSndCLM κ μ hinv u.1), h1, h2]
  linarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2]
/-- Integral pairwise-increment representation of `reversibleMarkovDirichletForm` over `μ ⊗ₘ κ`. -/
theorem reversibleMarkovDirichletForm_eq_half_integral_sub (κ : Kernel X X) [IsMarkovKernel κ]
    (μ : Measure X) [SFinite μ] (hinv : κ.Invariant μ) (u v : (⊤ : Submodule ℝ (Lp ℝ 2 μ))) :
    reversibleMarkovDirichletForm κ μ hinv u v =
      (1 / 2 : ℝ) * ∫ p, ((u.1 : X → ℝ) p.1 - (u.1 : X → ℝ) p.2) *
        ((v.1 : X → ℝ) p.1 - (v.1 : X → ℝ) p.2) ∂(μ ⊗ₘ κ) := by
  rw [reversibleMarkovDirichletForm_apply_diff, L2.inner_def]; congr 1; refine integral_congr_ae ?_
  filter_upwards [coeFn_compProdDiffCLM κ μ hinv u.1, coeFn_compProdDiffCLM κ μ hinv v.1]
    with p hu hv
  simp only [RCLike.inner_apply, RCLike.conj_to_real]; rw [hu, hv, mul_comm]
/-- `reversibleMarkovDirichletForm` vanishes on `koopmanConstOne ℝ μ`. -/
@[simp]
theorem reversibleMarkovDirichletForm_koopmanConstOne (κ : Kernel X X) [IsMarkovKernel κ]
    (μ : Measure X) [IsFiniteMeasure μ] (hinv : κ.Invariant μ) :
    reversibleMarkovDirichletForm κ μ hinv
      ⟨koopmanConstOne ℝ μ, Submodule.mem_top⟩ ⟨koopmanConstOne ℝ μ, Submodule.mem_top⟩ = 0 := by
  rw [reversibleMarkovDirichletForm_eq_half_integral_sub]
  have hae : (fun p : X × X ↦
      ((koopmanConstOne ℝ μ : X → ℝ) p.1 - (koopmanConstOne ℝ μ : X → ℝ) p.2) *
        ((koopmanConstOne ℝ μ : X → ℝ) p.1 - (koopmanConstOne ℝ μ : X → ℝ) p.2)) =ᵐ[μ ⊗ₘ κ]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [(measurePreserving_fst_compProd κ μ).quasiMeasurePreserving.ae_eq_comp
        (coeFn_koopmanConstOne ℝ μ),
      (measurePreserving_snd_compProd hinv).quasiMeasurePreserving.ae_eq_comp
        (coeFn_koopmanConstOne ℝ μ)] with p hp1 hp2
    dsimp [Function.comp, Function.const] at hp1 hp2; rw [hp1, hp2, sub_self, mul_zero]
  rw [integral_congr_ae hae, integral_zero, mul_zero]
/-- **Reversible Markov kernel to Beurling–Deny Dirichlet form and weak Laplacian**. -/
theorem reversibleMarkov_to_dirichletForm {κ : Kernel X X} [IsMarkovKernel κ] {μ : Measure X}
    [IsFiniteMeasure μ] (hrev : κ.IsReversible μ) :
    Analysis.IsBeurlingDenyDirichletForm μ ⊤ (reversibleMarkovDirichletForm κ μ hrev.invariant) ∧
      (∀ u v : (⊤ : Submodule ℝ (Lp ℝ 2 μ)), reversibleMarkovDirichletForm κ μ hrev.invariant u v =
          ⟪u.1, v.1 - markovKernelL2Op κ μ hrev.invariant v.1⟫_ℝ) ∧
      (∀ u : (⊤ : Submodule ℝ (Lp ℝ 2 μ)),
        Analysis.IsWeakDirichletLaplacian μ (reversibleMarkovDirichletForm κ μ hrev.invariant) ⊤ u
          (markovKernelL2Op κ μ hrev.invariant u.1 - u.1)) := by
  have hgen (u v : (⊤ : Submodule ℝ (Lp ℝ 2 μ))) :
      reversibleMarkovDirichletForm κ μ hrev.invariant u v =
        ⟪u.1, v.1 - markovKernelL2Op κ μ hrev.invariant v.1⟫_ℝ := by
    rw [reversibleMarkovDirichletForm_apply_diff]; dsimp [compProdDiffCLM]
    simp only [sub_apply, inner_sub_left, inner_sub_right]
    have h11 : ⟪compProdFstCLM κ μ u.1, compProdFstCLM κ μ v.1⟫_ℝ = ⟪u.1, v.1⟫_ℝ :=
      LinearIsometry.inner_map_map _ u.1 v.1
    have h22 : ⟪compProdSndCLM κ μ hrev.invariant u.1,
        compProdSndCLM κ μ hrev.invariant v.1⟫_ℝ = ⟪u.1, v.1⟫_ℝ :=
      LinearIsometry.inner_map_map _ u.1 v.1
    have h21 : ⟪compProdSndCLM κ μ hrev.invariant u.1, compProdFstCLM κ μ v.1⟫_ℝ =
        ⟪u.1, markovKernelL2Op κ μ hrev.invariant v.1⟫_ℝ := by
      rw [← inner_markovKernelL2Op_symm hrev u.1 v.1, markovKernelL2Op_def]; rfl
    have h12 : ⟪compProdFstCLM κ μ u.1, compProdSndCLM κ μ hrev.invariant v.1⟫_ℝ =
        ⟪u.1, markovKernelL2Op κ μ hrev.invariant v.1⟫_ℝ := by
      rw [real_inner_comm, show ⟪compProdSndCLM κ μ hrev.invariant v.1, compProdFstCLM κ μ u.1⟫_ℝ =
        ⟪markovKernelL2Op κ μ hrev.invariant v.1, u.1⟫_ℝ from
          (markovKernelL2Op_def κ μ hrev.invariant v.1 u.1).symm, real_inner_comm]
    rw [h11, h22, h21, h12]; ring
  refine ⟨?_, hgen, fun u v ↦ ?_⟩
  · rw [Analysis.isBeurlingDenyDirichletForm_iff]
    refine ⟨by simp [dense_univ], reversibleMarkovDirichletForm_symm κ μ hrev.invariant,
      reversibleMarkovDirichletForm_nonneg κ μ hrev.invariant, fun s hs ↦ ?_, fun u ↦ ?_⟩
    · have hcauchy : CauchySeq (fun n ↦ (s n : Lp ℝ 2 μ)) := by
        rw [Metric.cauchySeq_iff]; intro ε hε
        obtain ⟨N, hN⟩ := hs (ε ^ 2) (sq_pos_of_pos hε)
        refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
        have hnn := reversibleMarkovDirichletForm_nonneg κ μ hrev.invariant (s m - s n)
        have hlt : ‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 < ε ^ 2 := by linarith [hN m hm n hn]
        nlinarith [norm_nonneg ((s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ))]
      obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
      let u_lim : (⊤ : Submodule ℝ (Lp ℝ 2 μ)) := ⟨w, Submodule.mem_top⟩
      have h3 : Tendsto (fun n ↦ 3 * ‖(s n : Lp ℝ 2 μ) - (u_lim : Lp ℝ 2 μ)‖ ^ 2) atTop (𝓝 0) := by
        simpa [u_lim] using ((tendsto_iff_norm_sub_tendsto_zero.mp hw).pow 2).const_mul 3
      refine ⟨u_lim, squeeze_zero (fun n ↦ add_nonneg (sq_nonneg _)
        (reversibleMarkovDirichletForm_nonneg κ μ hrev.invariant (s n - u_lim))) (fun n ↦ ?_) h3⟩
      have hle := reversibleMarkovDirichletForm_self_le κ μ hrev.invariant (s n - u_lim)
      rw [Submodule.coe_sub] at hle; linarith
    · have hcut_lp : MemLp (fun x ↦ Analysis.unitCutoff ((u.1 : X → ℝ) x)) 2 μ :=
        (Lp.memLp u.1).mono
          (Analysis.continuous_unitCutoff.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u.1))
          (Eventually.of_forall fun x ↦ by
            simpa [Real.norm_eq_abs, Analysis.unitCutoff_zero] using
              Analysis.abs_unitCutoff_sub_le ((u.1 : X → ℝ) x) 0)
      let u_star : (⊤ : Submodule ℝ (Lp ℝ 2 μ)) :=
        ⟨hcut_lp.toLp (fun x ↦ Analysis.unitCutoff ((u.1 : X → ℝ) x)), Submodule.mem_top⟩
      refine ⟨u_star, hcut_lp.coeFn_toLp, ?_⟩
      rw [reversibleMarkovDirichletForm_eq_half_integral_sub,
        reversibleMarkovDirichletForm_eq_half_integral_sub]
      refine mul_le_mul_of_nonneg_left
        (integral_mono_ae (integrable_sub_sq_compProd κ μ hrev.invariant u_star.1)
          (integrable_sub_sq_compProd κ μ hrev.invariant u.1) ?_) (by positivity)
      filter_upwards [(measurePreserving_fst_compProd κ μ).quasiMeasurePreserving.ae_eq_comp
          hcut_lp.coeFn_toLp,
        (measurePreserving_snd_compProd hrev.invariant).quasiMeasurePreserving.ae_eq_comp
          hcut_lp.coeFn_toLp] with p hp1 hp2
      dsimp [u_star, Function.comp] at hp1 hp2 ⊢; rw [hp1, hp2, ← sq, ← sq]
      exact Analysis.sq_unitCutoff_sub_le ((u.1 : X → ℝ) p.1) ((u.1 : X → ℝ) p.2)
  · rw [hgen u (v : (⊤ : Submodule ℝ (Lp ℝ 2 μ))), inner_sub_right,
      ← inner_markovKernelL2Op_symm hrev u.1 ((v : (⊤ : Submodule ℝ (Lp ℝ 2 μ))).1), inner_sub_left]
    ring
private lemma measurable_of_finite_singleton {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {α : Type*} [MeasurableSpace α] (f : S → α) : Measurable f :=
  fun A _ ↦ (Set.toFinite (f ⁻¹' A)).measurableSet
/-- Every real observable on a finite measurable singleton space belongs to `MemLp · 2 ν`. -/
theorem memLp_of_finite_singleton {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ν : Measure S) [IsFiniteMeasure ν] (f : S → ℝ) : MemLp f 2 ν := by
  cases nonempty_fintype S
  refine MemLp.of_bound (measurable_of_finite_singleton f).aestronglyMeasurable (∑ x : S, |f x|)
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun y : S ↦ |f y|) (fun y _ ↦ abs_nonneg _) (Finset.mem_univ x)
/-- **Finite-state `Kernel.dirichletForm` bridge** on a finite measurable singleton space `S`. -/
theorem reversibleMarkovDirichletForm_eq_kernelDirichletForm {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    {ν : Measure S} [IsFiniteMeasure ν] (hrev : κ.IsReversible ν) (f g : S → ℝ) :
    reversibleMarkovDirichletForm κ ν hrev.invariant
        ⟨(memLp_of_finite_singleton ν f).toLp f, Submodule.mem_top⟩
        ⟨(memLp_of_finite_singleton ν g).toLp g, Submodule.mem_top⟩ = κ.dirichletForm ν f g := by
  rw [reversibleMarkovDirichletForm_eq_half_integral_sub, hrev.dirichletForm_eq_half_sum_mul_sub]
  congr 1
  let hf_lp := memLp_of_finite_singleton ν f; let hg_lp := memLp_of_finite_singleton ν g
  let H : S × S → ℝ := fun p ↦ (f p.1 - f p.2) * (g p.1 - g p.2)
  have hint_prod : Integrable H (ν ⊗ₘ κ) :=
    Integrable.of_bound (measurable_of_finite_singleton H).aestronglyMeasurable
      (∑ p : S × S, |H p|) (Eventually.of_forall fun p ↦ by
        simp only [Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun q : S × S ↦ |H q|) (fun q _ ↦ abs_nonneg (H q))
          (Finset.mem_univ p))
  have hcongr : ∫ p, (((hf_lp.toLp f : S → ℝ) p.1 - (hf_lp.toLp f : S → ℝ) p.2) *
      ((hg_lp.toLp g : S → ℝ) p.1 - (hg_lp.toLp g : S → ℝ) p.2)) ∂(ν ⊗ₘ κ) =
      ∫ p, H p ∂(ν ⊗ₘ κ) := by
    refine integral_congr_ae ?_
    filter_upwards [(measurePreserving_fst_compProd κ ν).quasiMeasurePreserving.ae_eq_comp
        hf_lp.coeFn_toLp,
      (measurePreserving_snd_compProd hrev.invariant).quasiMeasurePreserving.ae_eq_comp
        hf_lp.coeFn_toLp,
      (measurePreserving_fst_compProd κ ν).quasiMeasurePreserving.ae_eq_comp hg_lp.coeFn_toLp,
      (measurePreserving_snd_compProd hrev.invariant).quasiMeasurePreserving.ae_eq_comp
        hg_lp.coeFn_toLp] with p hf1 hf2 hg1 hg2
    dsimp [Function.comp, H] at hf1 hf2 hg1 hg2 ⊢; rw [hf1, hf2, hg1, hg2]
  rw [hcongr, integral_fintype hint_prod, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hmeas : (ν ⊗ₘ κ).real {(x, y)} = ν.real {x} * (κ x).real {y} := by
    rw [show ({(x, y)} : Set (S × S)) = {x} ×ˢ {y} by ext p; simp [Prod.ext_iff],
      Measure.real_def, Measure.compProd_apply_prod (measurableSet_singleton x)
        (measurableSet_singleton y), lintegral_singleton, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def, mul_comm]
  simp only [smul_eq_mul, hmeas, H]; ring
private lemma integrable_abs_sub_gaussianReal (μ₀ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ |x - μ₀|) (gaussianReal μ₀ v) :=
  ((TauCeti.Probability.integrable_abs_gaussianReal μ₀ v).add (integrable_const |μ₀|)).mono'
    (continuous_id.sub continuous_const).abs.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simp only [Real.norm_eq_abs, abs_abs]; exact abs_sub x μ₀)
/-- **Ornstein–Uhlenbeck differential-generator integration by parts** (`γ > 0`, `f, g ∈ C²_b`). -/
theorem ornsteinUhlenbeckGenerator_dirichlet_ibp {γ : ℝ} (hγ : 0 < γ) (μ₀ σ : ℝ)
    {f g : ℝ → ℝ} (hf : IsContDiffTwoBounded f) (hg : IsContDiffTwoBounded g) :
    ∫ x, f x * (-ornsteinUhlenbeckGenerator γ μ₀ σ g x)
        ∂(ornsteinUhlenbeckStationaryMeasure γ μ₀ σ) =
      ∫ x, bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ₀ σ) f g x
        ∂(ornsteinUhlenbeckStationaryMeasure γ μ₀ σ) := by
  let v_inf : ℝ≥0 := Real.toNNReal (σ ^ 2 / (2 * γ))
  have hv_coe : (v_inf : ℝ) = σ ^ 2 / (2 * γ) :=
    Real.coe_toNNReal _ (div_nonneg (sq_nonneg σ) (by positivity))
  let ν : Measure ℝ := gaussianReal μ₀ v_inf
  change ∫ x, f x * (-ornsteinUhlenbeckGenerator γ μ₀ σ g x) ∂ν =
    ∫ x, bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ₀ σ) f g x ∂ν
  have hf_cont : Continuous f := hf.contDiff.continuous
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv
  have hd2g_cont : Continuous (deriv (deriv g)) := hg.continuous_deriv_deriv
  rcases hf with ⟨hf_cd, ⟨Kf₀, hKf₀⟩, ⟨Kf₁, hKf₁⟩, _⟩
  rcases hg with ⟨hg_cd, _, ⟨Kg₁, hKg₁⟩, ⟨Kg₂, hKg₂⟩⟩
  have hKf₀_nn : 0 ≤ Kf₀ := (abs_nonneg _).trans (hKf₀ 0)
  let ψ : ℝ → ℝ := fun x ↦ f x * deriv g x
  have hdg_diff : Differentiable ℝ (deriv g) :=
    (contDiff_succ_iff_deriv.mp hg_cd).2.2.differentiable one_ne_zero
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable two_ne_zero
  have hψ_deriv : ∀ x, deriv ψ x = deriv f x * deriv g x + f x * deriv (deriv g) x := fun x ↦
    ((hf_diff x).hasDerivAt.mul (hdg_diff x).hasDerivAt).deriv
  have hxf_int : Integrable (fun x ↦ (x - μ₀) * ψ x) ν :=
    ((integrable_abs_sub_gaussianReal μ₀ v_inf).const_mul (Kf₀ * Kg₁)).mono'
      ((continuous_id.sub continuous_const).mul (hf_cont.mul hdg_cont)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, ψ, abs_mul, mul_comm (Kf₀ * Kg₁)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hKf₀ x) (hKg₁ x) (abs_nonneg _) hKf₀_nn) (abs_nonneg _))
  have hint_dfdg : Integrable (fun x ↦ deriv f x * deriv g x) ν :=
    Integrable.of_bound (hdf_cont.mul hdg_cont).aestronglyMeasurable (Kf₁ * Kg₁)
      (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hKf₁ x) (hKg₁ x) (abs_nonneg _) ((abs_nonneg _).trans (hKf₁ 0)))
  have hint_fd2g : Integrable (fun x ↦ f x * deriv (deriv g) x) ν :=
    Integrable.of_bound (hf_cont.mul hd2g_cont).aestronglyMeasurable (Kf₀ * Kg₂)
      (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hKf₀ x) (hKg₂ x) (abs_nonneg _) hKf₀_nn)
  have hdψ_int : Integrable (deriv ψ) ν := by rw [funext hψ_deriv]; exact hint_dfdg.add hint_fd2g
  have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
    μ₀ v_inf ψ (hf_diff.mul hdg_diff) hxf_int hdψ_int
  rw [funext hψ_deriv, integral_add hint_dfdg hint_fd2g, hv_coe] at hibp
  have hlhs_eq : (fun x ↦ f x * (-ornsteinUhlenbeckGenerator γ μ₀ σ g x)) =
      fun x ↦ γ * ((x - μ₀) * ψ x) - ((1 / 2 : ℝ) * σ ^ 2) * (f x * deriv (deriv g) x) := by
    ext x; rw [ornsteinUhlenbeckGenerator_apply]; dsimp [ψ]; ring
  have hΓ_eq : bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ₀ σ) f g =
      fun x ↦ ((1 / 2 : ℝ) * σ ^ 2) * (deriv f x * deriv g x) := by
    rw [ornsteinUhlenbeckGenerator_eq_diffusionGenerator]
    ext x; rw [bilinearCarreDuChamp_diffusionGenerator _ _ hf_cd hg_cd x]; ring
  rw [hlhs_eq, integral_sub (hxf_int.const_mul γ) (hint_fd2g.const_mul _),
    integral_const_mul, integral_const_mul, hibp, hΓ_eq, integral_const_mul]
  field_simp [hγ.ne']; ring
end ReversibleMarkovDirichletForm
/-! ### 2. Guarded Rayleigh quotients, variational spectral gap, and Poincaré equivalence -/
section SpectralGapAndPoincare
variable {X : Type*} [MeasurableSpace X]
/-- Guarded Rayleigh-quotient set `{E u u / Var_μ(u) | u ∈ D, 0 < Var_μ(u)}` of `(D, E)`. -/
def rayleighQuotientSet (μ : Measure X) {D : Submodule ℝ (Lp ℝ 2 μ)} (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) :
    Set ℝ :=
  (fun u : D ↦ E u u / variance (u.1 : X → ℝ) μ) '' {u : D | 0 < variance (u.1 : X → ℝ) μ}
/-- Definitional unfolding of `rayleighQuotientSet`. -/
lemma rayleighQuotientSet_def (μ : Measure X) {D : Submodule ℝ (Lp ℝ 2 μ)}
    (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) :
    rayleighQuotientSet μ E = (fun u : D ↦ E u u / variance (u.1 : X → ℝ) μ) ''
      {u : D | 0 < variance (u.1 : X → ℝ) μ} := by rfl
/-- Every nonnegative bilinear energy form has `rayleighQuotientSet μ E` bounded below by `0`. -/
theorem bddBelow_rayleighQuotientSet (μ : Measure X) {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hnn : ∀ u : D, 0 ≤ E u u) : BddBelow (rayleighQuotientSet μ E) :=
  ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact div_nonneg (hnn u) hu.le⟩
/-- Variational Rayleigh spectral gap `γ(μ, E)` of `(D, E)` on `Lp ℝ 2 μ`, guarded explicitly by
`∃ u : D, 0 < variance (u.1 : X → ℝ) μ`. -/
def dirichletSpectralGap (μ : Measure X) {D : Submodule ℝ (Lp ℝ 2 μ)}
    (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) : ℝ := by
  classical
  exact if ∃ u : D, 0 < variance (u.1 : X → ℝ) μ then sInf (rayleighQuotientSet μ E) else 0
/-- Definitional unfolding of `dirichletSpectralGap`. -/
lemma dirichletSpectralGap_def (μ : Measure X) {D : Submodule ℝ (Lp ℝ 2 μ)} (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ)
    [Decidable (∃ u : D, 0 < variance (u.1 : X → ℝ) μ)] :
    dirichletSpectralGap μ E =
      if ∃ u : D, 0 < variance (u.1 : X → ℝ) μ then sInf (rayleighQuotientSet μ E) else 0 := by
  change @ite _ (∃ u : D, 0 < variance (u.1 : X → ℝ) μ) (Classical.propDecidable _)
    (sInf (rayleighQuotientSet μ E)) 0 = _; congr
/-- Nonnegativity of `dirichletSpectralGap` for any nonnegative bilinear form `E`. -/
theorem dirichletSpectralGap_nonneg (μ : Measure X) {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hnn : ∀ u : D, 0 ≤ E u u) : 0 ≤ dirichletSpectralGap μ E := by
  classical
  rw [dirichletSpectralGap_def]; split_ifs with hex
  · refine le_csInf (Set.Nonempty.image _ hex) ?_
    rintro _ ⟨u, hu, rfl⟩; exact div_nonneg (hnn u) hu.le
  · exact le_rfl
/-- **Variational spectral gap ↔ Poincaré variance inequality**. -/
theorem spectralGap_iff_poincareVarianceBound {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hnn : ∀ u : D, 0 ≤ E u u)
    (hex : ∃ u : D, 0 < variance (u.1 : X → ℝ) μ) (γ : ℝ) :
    (γ ≤ dirichletSpectralGap μ E ↔ ∀ u : D, γ * variance (u.1 : X → ℝ) μ ≤ E u u) ∧
      (0 < γ → (γ ≤ dirichletSpectralGap μ E ↔
        ∀ u : D, variance (u.1 : X → ℝ) μ ≤ γ⁻¹ * E u u)) := by
  classical
  have hmain : γ ≤ dirichletSpectralGap μ E ↔ ∀ u : D, γ * variance (u.1 : X → ℝ) μ ≤ E u u := by
    rw [dirichletSpectralGap_def, ite_eq_left hex]; constructor
    · intro hle u
      rcases eq_or_lt_of_le (variance_nonneg (u.1 : X → ℝ) μ) with h0 | hpos
      · rw [← h0, mul_zero]; exact hnn u
      · exact (le_div_iff₀ hpos).mp
          (hle.trans (csInf_le (bddBelow_rayleighQuotientSet μ hnn) ⟨u, hpos, rfl⟩))
    · intro hpoinc; refine le_csInf (Set.Nonempty.image _ hex) ?_
      rintro _ ⟨u, hu, rfl⟩; exact (le_div_iff₀ hu).mpr (hpoinc u)
  refine ⟨hmain, fun hγ ↦ hmain.trans (forall_congr' fun u ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)⟩
  · calc variance (u.1 : X → ℝ) μ = γ⁻¹ * (γ * variance (u.1 : X → ℝ) μ) := by field_simp [hγ.ne']
      _ ≤ γ⁻¹ * E u u := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hγ.le)
  · calc γ * variance (u.1 : X → ℝ) μ ≤ γ * (γ⁻¹ * E u u) := mul_le_mul_of_nonneg_left h hγ.le
      _ = E u u := by field_simp [hγ.ne']
/-- **Hilbert-space `koopmanMeanProj` Poincaré bridge**. -/
theorem poincareVarianceBound_iff_norm_sub_koopmanMeanProj_sq_le {μ : Measure X}
    [IsProbabilityMeasure μ] {D : Submodule ℝ (Lp ℝ 2 μ)} (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) (γ : ℝ) :
    (∀ u : D, γ * variance (u.1 : X → ℝ) μ ≤ E u u) ↔
      ∀ u : D, γ * ‖u.1 - koopmanMeanProj ℝ μ u.1‖ ^ 2 ≤ E u u :=
  forall_congr' fun u ↦ by rw [norm_sub_koopmanMeanProj_sq_eq_variance]
/-- **Finite-state `Kernel.spectralGap` coincidence**. -/
theorem dirichletSpectralGap_reversibleMarkov_eq_kernelSpectralGap {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    {ν : Measure S} [IsProbabilityMeasure ν] (hrev : κ.IsReversible ν)
    (hex : ∃ f : S → ℝ, 0 < Kernel.stationaryVar ν f) :
    dirichletSpectralGap ν (reversibleMarkovDirichletForm κ ν hrev.invariant) =
      κ.spectralGap ν := by
  have hvar_eq (f : S → ℝ) : Kernel.stationaryVar ν f = variance f ν := by
    have hf_int : Integrable f ν := (memLp_of_finite_singleton ν f).integrable one_le_two
    have hmean : Kernel.stationaryMean ν f = ∫ x, f x ∂ν := by
      rw [Kernel.stationaryMean_def, integral_fintype hf_int]; rfl
    have hdiff_int : Integrable (fun x ↦ (f x - ∫ y, f y ∂ν) ^ 2) ν :=
      ((memLp_of_finite_singleton ν f).sub (memLp_const _)).integrable_sq
    rw [variance_eq_integral (measurable_of_finite_singleton f).aemeasurable,
      Kernel.stationaryVar_def, hmean, integral_fintype hdiff_int]; rfl
  have hex_lp : ∃ u : (⊤ : Submodule ℝ (Lp ℝ 2 ν)), 0 < variance (u.1 : S → ℝ) ν := by
    obtain ⟨f, hf⟩ := hex; refine ⟨⟨(memLp_of_finite_singleton ν f).toLp f, Submodule.mem_top⟩, ?_⟩
    rwa [variance_congr (memLp_of_finite_singleton ν f).coeFn_toLp, ← hvar_eq]
  have hbd := (reversibleMarkov_to_dirichletForm hrev).1
  apply le_antisymm
  · rw [hrev.invariant.le_spectralGap_iff_isPoincareConstant hex, Kernel.isPoincareConstant_iff]
    intro f
    have hpoinc := ((spectralGap_iff_poincareVarianceBound hbd.nonneg hex_lp
      (dirichletSpectralGap ν (reversibleMarkovDirichletForm κ ν hrev.invariant))).1.mp le_rfl)
      ⟨(memLp_of_finite_singleton ν f).toLp f, Submodule.mem_top⟩
    rwa [reversibleMarkovDirichletForm_eq_kernelDirichletForm hrev f f,
      variance_congr (memLp_of_finite_singleton ν f).coeFn_toLp, ← hvar_eq] at hpoinc
  · rw [(spectralGap_iff_poincareVarianceBound hbd.nonneg hex_lp (κ.spectralGap ν)).1]; intro u
    have hpoinc := hrev.invariant.isPoincareConstant_spectralGap (u.1 : S → ℝ)
    have htoLp_eq : (memLp_of_finite_singleton ν (u.1 : S → ℝ)).toLp (u.1 : S → ℝ) = u.1 :=
      Lp.ext_iff.mpr (memLp_of_finite_singleton ν (u.1 : S → ℝ)).coeFn_toLp
    have hE_eq : reversibleMarkovDirichletForm κ ν hrev.invariant u u =
        κ.dirichletEnergy ν (u.1 : S → ℝ) := by
      rw [Kernel.dirichletEnergy_def]; simpa only [htoLp_eq, Subtype.coe_eta] using
        reversibleMarkovDirichletForm_eq_kernelDirichletForm hrev (u.1 : S → ℝ) (u.1 : S → ℝ)
    rwa [hE_eq, ← hvar_eq]
/-- **Sharp Ornstein–Uhlenbeck stationary Poincaré bound** (`γ > 0`, `f ∈ C²_b(ℝ)`). -/
theorem ornsteinUhlenbeck_poincare_variance_le {γ : ℝ} (hγ : 0 < γ) (μ₀ σ : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hf_bdd : ∃ K₀, ∀ x, |f x| ≤ K₀) (hdf_bdd : ∃ K₁, ∀ x, |deriv f x| ≤ K₁) :
    γ * variance f (ornsteinUhlenbeckStationaryMeasure γ μ₀ σ) ≤
      ∫ x, bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ₀ σ) f f x
        ∂(ornsteinUhlenbeckStationaryMeasure γ μ₀ σ) := by
  obtain ⟨K₀, hK₀⟩ := hf_bdd; obtain ⟨K₁, hK₁⟩ := hdf_bdd
  set v_inf : ℝ≥0 := Real.toNNReal (σ ^ 2 / (2 * γ)) with hv_def
  set s_inf : ℝ := Real.sqrt (v_inf : ℝ) with hs_def
  have hs_sq : s_inf ^ 2 = σ ^ 2 / (2 * γ) := by
    rw [hs_def, Real.sq_sqrt (NNReal.coe_nonneg _), hv_def,
      Real.coe_toNNReal _ (div_nonneg (sq_nonneg σ) (by positivity))]
  let φ : ℝ → ℝ := fun z ↦ μ₀ + s_inf * z
  have hmap : ornsteinUhlenbeckStationaryMeasure γ μ₀ σ = (gaussianReal 0 1).map φ := by
    rw [ornsteinUhlenbeckStationaryMeasure_def, ← hv_def]; dsimp [φ]
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]
    congr 1; apply NNReal.coe_injective; simp [hs_def, Real.sq_sqrt (NNReal.coe_nonneg _)]
  let g : ℝ → ℝ := f ∘ φ
  have hg_cd1 : ContDiff ℝ 1 g :=
    (hf.of_le one_le_two).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hg_deriv : ∀ z, deriv g z = deriv f (φ z) * s_inf := fun z ↦ by
    have haff : HasDerivAt φ s_inf z := by
      simpa [φ] using ((hasDerivAt_id z).const_mul s_inf).const_add μ₀
    exact (((hf.of_le one_le_two).differentiable one_ne_zero _).hasDerivAt.comp z haff).deriv
  have hpoinc := TauCeti.Probability.variance_le_integral_deriv_sq_gaussianReal hg_cd1
    ⟨K₀, fun z ↦ hK₀ (φ z)⟩ ⟨K₁ * |s_inf|, fun z ↦ by
      rw [hg_deriv z, abs_mul]; exact mul_le_mul_of_nonneg_right (hK₁ _) (abs_nonneg _)⟩
  have hvar_eq : variance f (ornsteinUhlenbeckStationaryMeasure γ μ₀ σ) =
      variance g (gaussianReal 0 1) := by
    rw [hmap, variance_map hf.continuous.measurable.aemeasurable
      (by dsimp [φ]; fun_prop : Measurable φ).aemeasurable]
  have hΓ_eq : bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ₀ σ) f f =
      fun x ↦ (1 / 2 : ℝ) * σ ^ 2 * (deriv f x) ^ 2 := by
    rw [ornsteinUhlenbeckGenerator_eq_diffusionGenerator]
    exact funext (bilinearCarreDuChamp_diffusionGenerator_self _ _ hf)
  have hint_eq : ∫ x, bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ₀ σ) f f x
      ∂(ornsteinUhlenbeckStationaryMeasure γ μ₀ σ) =
      γ * ∫ z, deriv g z ^ 2 ∂(gaussianReal 0 1) := by
    rw [hmap, hΓ_eq, integral_map (by dsimp [φ]; fun_prop : Measurable φ).aemeasurable
      (by have hdf := hf.continuous_deriv one_le_two; fun_prop), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [hg_deriv z, show (deriv f (φ z) * s_inf) ^ 2 = s_inf ^ 2 * (deriv f (φ z)) ^ 2
      by ring, hs_sq]; field_simp [hγ.ne']
  rw [hvar_eq, hint_eq]; exact mul_le_mul_of_nonneg_left hpoinc hγ.le
end SpectralGapAndPoincare
/-! ### 3. Spectral gap to exponential $L^2(\mu)$ semigroup variance decay -/
section SemigroupExponentialDecay
variable {X : Type*} [MeasurableSpace X]
private lemma exp_decay_of_kolmogorov {V ℰ : ℝ → ℝ} {γ t : ℝ} (ht : 0 ≤ t)
    (hpoinc : ∀ r > 0, γ * V r ≤ ℰ r) (hcont : ContinuousOn V (Ici 0))
    (hderiv : ∀ r > 0, HasDerivAt V (-2 * ℰ r) r) : V t ≤ Real.exp (-2 * γ * t) * V 0 := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (2 * γ * s) * V s
  let φ' : ℝ → ℝ := fun s ↦ Real.exp (2 * γ * s) * (2 * γ * V s - 2 * ℰ s)
  have hφ_cont : ContinuousOn φ (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hcont.mono Icc_subset_Ici_self)
  have hφ_deriv : ∀ r ∈ interior (Icc 0 t), HasDerivWithinAt φ (φ' r) (interior (Icc 0 t)) r := by
    rw [interior_Icc]; intro r hr
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * γ * s) (2 * γ) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * γ)
    have hexp : HasDerivAt (fun s ↦ Real.exp (2 * γ * s)) (2 * γ * Real.exp (2 * γ * r)) r :=
      ((Real.hasDerivAt_exp (2 * γ * r)).comp r hlin).congr_deriv (mul_comm _ _)
    exact ((hexp.mul (hderiv r hr.1)).congr_deriv (by dsimp [φ']; ring)).hasDerivWithinAt
  have hφ'_np : ∀ r ∈ interior (Icc 0 t), φ' r ≤ 0 := by
    rw [interior_Icc]; intro r hr
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hpoinc r hr.1])
  have hle : φ t ≤ φ 0 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hφ_cont hφ_deriv
    hφ'_np ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [φ] at hle; rw [mul_zero, Real.exp_zero, one_mul] at hle
  calc V t = Real.exp (-2 * γ * t) * (Real.exp (2 * γ * t) * V t) := by
        rw [← mul_assoc, ← Real.exp_add, show -2 * γ * t + 2 * γ * t = 0 by ring,
          Real.exp_zero, one_mul]
    _ ≤ Real.exp (-2 * γ * t) * V 0 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
/-- **Spectral gap implies exponential $L^2(\mu)$ variance decay** along Kolmogorov trajectories. -/
theorem spectralGap_implies_l2ExponentialDecay {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} {γ : ℝ} (hpoinc : ∀ w : D, γ * variance (w.1 : X → ℝ) μ ≤ E w w)
    {u : ℝ → D} (hcont : ContinuousOn (fun s ↦ variance ((u s).1 : X → ℝ) μ) (Ici 0))
    (hkolm : ∀ r > 0, HasDerivAt (fun s ↦ variance ((u s).1 : X → ℝ) μ) (-2 * E (u r) (u r)) r)
    {t : ℝ} (ht : 0 ≤ t) :
    variance ((u t).1 : X → ℝ) μ ≤ Real.exp (-2 * γ * t) * variance ((u 0).1 : X → ℝ) μ :=
  exp_decay_of_kolmogorov ht (fun r _ ↦ hpoinc (u r)) hcont hkolm
/-- **Hilbert-space `koopmanMeanProj` exponential $L^2(\mu)$ decay**. -/
theorem spectralGap_implies_norm_sub_koopmanMeanProj_decay {μ : Measure X} [IsProbabilityMeasure μ]
    {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} {γ : ℝ}
    (hpoinc : ∀ w : D, γ * variance (w.1 : X → ℝ) μ ≤ E w w)
    {u : ℝ → D} (hcont : ContinuousOn (fun s ↦ variance ((u s).1 : X → ℝ) μ) (Ici 0))
    (hkolm : ∀ r > 0, HasDerivAt (fun s ↦ variance ((u s).1 : X → ℝ) μ) (-2 * E (u r) (u r)) r)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(u t).1 - koopmanMeanProj ℝ μ (u t).1‖ ^ 2 ≤
      Real.exp (-2 * γ * t) * ‖(u 0).1 - koopmanMeanProj ℝ μ (u 0).1‖ ^ 2 := by
  rw [norm_sub_koopmanMeanProj_sq_eq_variance, norm_sub_koopmanMeanProj_sq_eq_variance]
  exact spectralGap_implies_l2ExponentialDecay hpoinc hcont hkolm ht
/-- **Concrete Ornstein–Uhlenbeck semigroup exponential variance decay** (`γ > 0`, `t ≥ 0`). -/
theorem ornsteinUhlenbeckSemigroup_variance_decay {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    (μ₀ σ : ℝ) {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f) :
    variance (ornsteinUhlenbeckSemigroup γ μ₀ σ t f) (ornsteinUhlenbeckStationaryMeasure γ μ₀ σ) ≤
      Real.exp (-2 * γ * t) * variance f (ornsteinUhlenbeckStationaryMeasure γ μ₀ σ) := by
  set ν := ornsteinUhlenbeckStationaryMeasure γ μ₀ σ with hν_def
  let v_inf : ℝ≥0 := Real.toNNReal (σ ^ 2 / (2 * γ))
  rcases hf with ⟨hf_cd, ⟨K₀, hK₀⟩, ⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩⟩
  have hhf : IsContDiffTwoBounded f := ⟨hf_cd, ⟨K₀, hK₀⟩, ⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩⟩
  have hK₀_nn : 0 ≤ K₀ := (abs_nonneg _).trans (hK₀ 0)
  have hPs_c2 (s : ℝ) : IsContDiffTwoBounded (ornsteinUhlenbeckSemigroup γ μ₀ σ s f) :=
    isContDiffTwoBounded_ornsteinUhlenbeckSemigroup γ μ₀ σ s hhf
  have hPf_lp (s : ℝ) : MemLp (ornsteinUhlenbeckSemigroup γ μ₀ σ s f) 2 ν :=
    MemLp.of_bound (hPs_c2 s).contDiff.continuous.aestronglyMeasurable K₀
      (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using abs_ornsteinUhlenbeckSemigroup_le γ μ₀ σ s hK₀ x)
  have hmean_inv : ∀ s ≥ 0, ∫ x, ornsteinUhlenbeckSemigroup γ μ₀ σ s f x ∂ν = ∫ x, f x ∂ν := by
    intro s hs; rw [hν_def]
    have hc := integral_mul_ornsteinUhlenbeckSemigroup_comm (f := f) (g := fun _ ↦ (1 : ℝ))
      hγ hs μ₀ σ ⟨hf_cd.continuous.measurable, K₀, hK₀⟩ ⟨measurable_const, 1, fun _ ↦ by norm_num⟩
    simp_rw [one_mul, ornsteinUhlenbeckSemigroup_const, mul_one] at hc; exact hc
  let V : ℝ → ℝ := fun s ↦ variance (ornsteinUhlenbeckSemigroup γ μ₀ σ s f) ν
  let ℰ : ℝ → ℝ := fun s ↦ ∫ x, bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ₀ σ)
    (ornsteinUhlenbeckSemigroup γ μ₀ σ s f) (ornsteinUhlenbeckSemigroup γ μ₀ σ s f) x ∂ν
  have hpt_cont (x : ℝ) : Continuous (fun s ↦ ornsteinUhlenbeckSemigroup γ μ₀ σ s f x) := by
    rw [funext fun s ↦ ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal γ μ₀ σ s f x]
    have hm_c : Continuous (fun s : ℝ ↦ ornsteinUhlenbeckMean γ μ₀ s x) := by
      simp_rw [ornsteinUhlenbeckMean_apply]; fun_prop
    have hv_c : Continuous (fun s : ℝ ↦ Real.sqrt (ornsteinUhlenbeckVar γ σ s)) := by
      simp_rw [ornsteinUhlenbeckVar_apply]; exact Real.continuous_sqrt.comp
        (NNReal.continuous_coe.comp (continuous_real_toNNReal.comp (by fun_prop)))
    exact continuous_of_dominated (fun _ ↦ (hf_cd.continuous.comp (continuous_const.add
        (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hK₀ _)
      (integrable_const K₀)
      (Eventually.of_forall fun _ ↦ hf_cd.continuous.comp (hm_c.add (hv_c.mul continuous_const)))
  have hsq_cont : Continuous (fun s ↦ ∫ x, (ornsteinUhlenbeckSemigroup γ μ₀ σ s f x) ^ 2 ∂ν) :=
    continuous_of_dominated (fun s ↦ ((hPs_c2 s).contDiff.continuous.pow 2).aestronglyMeasurable)
      (fun s ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_ornsteinUhlenbeckSemigroup_le γ μ₀ σ s hK₀ x) 2)
      (integrable_const (K₀ ^ 2)) (Eventually.of_forall fun x ↦ (hpt_cont x).pow 2)
  have hV_eq_on : ∀ s ∈ Ici (0 : ℝ),
      V s = (∫ x, (ornsteinUhlenbeckSemigroup γ μ₀ σ s f x) ^ 2 ∂ν) - (∫ x, f x ∂ν) ^ 2 := by
    intro s hs; dsimp [V]; rw [variance_eq_sub (hPf_lp s), hmean_inv s hs]; rfl
  have hV_deriv : ∀ r > 0, HasDerivAt V (-2 * ℰ r) r := by
    intro r hr
    let F : ℝ → ℝ → ℝ := fun s x ↦ (ornsteinUhlenbeckSemigroup γ μ₀ σ s f x) ^ 2
    let F' : ℝ → ℝ → ℝ := fun s x ↦ 2 * ornsteinUhlenbeckSemigroup γ μ₀ σ s f x *
      ornsteinUhlenbeckGenerator γ μ₀ σ (ornsteinUhlenbeckSemigroup γ μ₀ σ s f) x
    let B : ℝ → ℝ := fun x ↦ 2 * K₀ * (γ * |x - μ₀| * K₁ + (1 / 2 : ℝ) * σ ^ 2 * K₂)
    have hB_int : Integrable B ν := by
      rw [hν_def, ornsteinUhlenbeckStationaryMeasure_def]
      exact ((((integrable_abs_sub_gaussianReal μ₀ v_inf).const_mul γ).mul_const K₁).add
        (integrable_const _)).const_mul (2 * K₀)
    have hF'_meas : AEStronglyMeasurable (F' r) ν := by
      dsimp [F']; have hPr := hPs_c2 r
      have hL_cont : Continuous (ornsteinUhlenbeckGenerator γ μ₀ σ
          (ornsteinUhlenbeckSemigroup γ μ₀ σ r f)) := by
        rw [funext (ornsteinUhlenbeckGenerator_apply γ μ₀ σ _)]
        have h1 := hPr.continuous_deriv; have h2 := hPr.continuous_deriv_deriv; fun_prop
      exact ((continuous_const.mul hPr.contDiff.continuous).mul hL_cont).aestronglyMeasurable
    have hsq_d : HasDerivAt (fun s ↦ ∫ x, F s x ∂ν) (∫ x, F' r x ∂ν) r := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := ν) (F := F) (F' := F') (x₀ := r) (bound := B) (s := Ioi 0) (Ioi_mem_nhds hr)
        (Eventually.of_forall fun s ↦ ((hPs_c2 s).contDiff.continuous.pow 2).aestronglyMeasurable)
        ((hPf_lp r).integrable_sq) hF'_meas (Eventually.of_forall fun x s hs ↦ ?_) hB_int
        (Eventually.of_forall fun x s hs ↦ ?_)).2
      · dsimp only [F', B]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
          mul_assoc (2 : ℝ), mul_assoc (2 : ℝ)]
        have hd1 := deriv_ornsteinUhlenbeckSemigroup γ μ₀ σ s (hf_cd.of_le one_le_two) ⟨K₁, hK₁⟩ x
        have hd2 := deriv_deriv_ornsteinUhlenbeckSemigroup γ μ₀ σ s hf_cd ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ x
        have hexp1 : Real.exp (-γ * s) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.le)
        have hexp2 : Real.exp (-2 * γ * s) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.le)
        have hL_le : |ornsteinUhlenbeckGenerator γ μ₀ σ
            (ornsteinUhlenbeckSemigroup γ μ₀ σ s f) x| ≤
            γ * |x - μ₀| * K₁ + (1 / 2 : ℝ) * σ ^ 2 * K₂ := by
          rw [ornsteinUhlenbeckGenerator_apply, hd1, hd2]
          set d₁ := ornsteinUhlenbeckSemigroup γ μ₀ σ s (deriv f) x
          set d₂ := ornsteinUhlenbeckSemigroup γ μ₀ σ s (deriv (deriv f)) x
          have htri := abs_add_le (-γ * (x - μ₀) * (Real.exp (-γ * s) * d₁))
            ((1 / 2 : ℝ) * σ ^ 2 * (Real.exp (-2 * γ * s) * d₂))
          have ht1 : |-γ * (x - μ₀) * (Real.exp (-γ * s) * d₁)| ≤ γ * |x - μ₀| * K₁ := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hγ, abs_of_pos (Real.exp_pos _)]
            exact (mul_le_mul_of_nonneg_left (mul_le_mul hexp1
              (abs_ornsteinUhlenbeckSemigroup_le γ μ₀ σ s hK₁ x) (abs_nonneg _) zero_le_one)
              (by positivity)).trans_eq (by ring)
          have ht2 : |(1 / 2 : ℝ) * σ ^ 2 * (Real.exp (-2 * γ * s) * d₂)| ≤
              (1 / 2 : ℝ) * σ ^ 2 * K₂ := by
            rw [abs_mul ((1 / 2 : ℝ) * σ ^ 2), abs_of_nonneg (by positivity : 0 ≤ 1 / 2 * σ ^ 2),
              abs_mul (Real.exp _), abs_of_pos (Real.exp_pos _)]
            exact (mul_le_mul_of_nonneg_left (mul_le_mul hexp2
              (abs_ornsteinUhlenbeckSemigroup_le γ μ₀ σ s hK₂ x) (abs_nonneg _) zero_le_one)
              (by positivity)).trans_eq (by ring)
          linarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (abs_ornsteinUhlenbeckSemigroup_le γ μ₀ σ s hK₀ x) hL_le (abs_nonneg _) hK₀_nn)
          zero_le_two
      · dsimp [F, F']
        exact ((hasDerivAt_ornsteinUhlenbeckSemigroup hγ hs μ₀ σ hf_cd ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
          x).pow 2).congr_deriv (by simp)
    have hibp_r := ornsteinUhlenbeckGenerator_dirichlet_ibp hγ μ₀ σ (hPs_c2 r) (hPs_c2 r)
    rw [← hν_def] at hibp_r
    have hF'_int_eq : ∫ x, F' r x ∂ν = -2 * ℰ r := by
      change ∫ x, F' r x ∂ν = -2 * ∫ x, bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ₀ σ)
        (ornsteinUhlenbeckSemigroup γ μ₀ σ r f) (ornsteinUhlenbeckSemigroup γ μ₀ σ r f) x ∂ν
      rw [← hibp_r, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [F']; ring)
    have hV_ev : V =ᶠ[𝓝 r] fun s ↦ (∫ x, F s x ∂ν) - (∫ x, f x ∂ν) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; exact hV_eq_on s hs.le
    exact ((hsq_d.sub_const _).congr_deriv hF'_int_eq).congr_of_eventuallyEq hV_ev
  have hdec := exp_decay_of_kolmogorov ht
    (fun r _ ↦ ornsteinUhlenbeck_poincare_variance_le hγ μ₀ σ (hPs_c2 r).contDiff
      (hPs_c2 r).2.1 (hPs_c2 r).2.2.1)
    ((hsq_cont.sub continuous_const).continuousOn.congr hV_eq_on) hV_deriv
  simpa [V, hν_def, funext (ornsteinUhlenbeckSemigroup_zero γ μ₀ σ f)] using hdec
end SemigroupExponentialDecay
/-! ### 4. Rothaus–Simon linearization (`LSI(α) ⟹ Poincaré(2α)`) and Bakry–Émery Gibbs bridges -/
section RothausSimonAndBakryEmery
private lemma rothaus_sq_mul_log_ge {r : ℝ} (hr : r ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    2 * r + 3 * r ^ 2 - 4 * |r| ^ 3 ≤ (1 + r) ^ 2 * Real.log ((1 + r) ^ 2) := by
  rw [show (1 + r) ^ 2 * Real.log ((1 + r) ^ 2) = 2 * (1 + r) ^ 2 * Real.log (1 + r) by
    rw [Real.log_pow]; push_cast; ring]
  let Φ : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2)
  have hΦ_deriv (u : ℝ) (hu : 0 < 1 + u) : HasDerivAt Φ (u ^ 2 / (1 + u)) u := by
    have h1 : HasDerivAt (fun x ↦ Real.log (1 + x)) ((1 + u)⁻¹) u := by
      simpa using ((hasDerivAt_id u).const_add 1).log hu.ne'
    have h2 : HasDerivAt (fun x ↦ x - x ^ 2 / 2) (1 - u) u :=
      ((hasDerivAt_id u).sub (((hasDerivAt_id u).pow 2).div_const 2)).congr_deriv (by simp)
    exact (h1.sub h2).congr_deriv (by field_simp [hu.ne']; ring)
  have hlog_lb : r - r ^ 2 / 2 - (2 / 3 : ℝ) * |r| ^ 3 ≤ Real.log (1 + r) := by
    rcases le_total 0 r with hr0 | hr0
    · have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun v hv ↦ (hΦ_deriv v (by linarith [hv.1])).continuousAt.continuousWithinAt)
        (fun v hv ↦ by
          rw [interior_Icc] at hv
          exact (hΦ_deriv v (by linarith [hv.1])).differentiableAt.differentiableWithinAt)
        fun v hv ↦ by
          rw [interior_Icc] at hv; rw [(hΦ_deriv v (by linarith [hv.1])).deriv]
          exact div_nonneg (sq_nonneg v) (by linarith [hv.1])
      have h0 : 0 ≤ Φ r := by simpa [Φ] using hm (left_mem_Icc.mpr (by norm_num)) ⟨hr0, hr.2⟩ hr0
      dsimp [Φ] at h0; linarith [show 0 ≤ (2 / 3 : ℝ) * |r| ^ 3 by positivity]
    · let Ψ : ℝ → ℝ := fun u ↦ (2 / 3 : ℝ) * u ^ 3 - Φ u
      have hΨ_deriv (u : ℝ) (hu : 0 < 1 + u) : HasDerivAt Ψ (2 * u ^ 2 - u ^ 2 / (1 + u)) u :=
        ((((hasDerivAt_id u).pow 3).const_mul (2 / 3)).congr_deriv (by simp; ring)).sub
          (hΦ_deriv u hu)
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 2) 0)
        (fun v hv ↦ (hΨ_deriv v (by linarith [hv.1])).continuousAt.continuousWithinAt)
        (fun v hv ↦ by
          rw [interior_Icc] at hv
          exact (hΨ_deriv v (by linarith [hv.1])).differentiableAt.differentiableWithinAt)
        fun v hv ↦ by
          rw [interior_Icc] at hv; rw [(hΨ_deriv v (by linarith [hv.1])).deriv]
          linarith [(div_le_iff₀ (by linarith [hv.1] : 0 < 1 + v)).mpr
            (by nlinarith [hv.1, sq_nonneg v] : v ^ 2 ≤ 2 * v ^ 2 * (1 + v))]
      have h0 : Ψ r ≤ 0 := by
        simpa [Ψ, Φ] using hm ⟨hr.1, hr0⟩ (right_mem_Icc.mpr (by norm_num)) hr0
      rw [abs_of_nonpos hr0]; dsimp [Ψ, Φ] at h0; linarith
  have hmul := mul_le_mul_of_nonneg_left hlog_lb (by positivity : 0 ≤ 2 * (1 + r) ^ 2)
  have habs_le : |r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
  have h1r_le : (1 + r) ^ 2 ≤ 9 / 4 := by nlinarith [hr.1, hr.2]
  have hr4_le : r ^ 4 ≤ (1 / 2 : ℝ) * |r| ^ 3 := by
    rw [show r ^ 4 = |r| * |r| ^ 3 by
      calc r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ = (|r| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |r| * |r| ^ 3 := by ring]
    exact mul_le_mul_of_nonneg_right habs_le (by positivity)
  have hpoly : 2 * (1 + r) ^ 2 * (r - r ^ 2 / 2 - (2 / 3 : ℝ) * |r| ^ 3) =
      2 * r + 3 * r ^ 2 - r ^ 4 - (4 / 3 : ℝ) * (1 + r) ^ 2 * |r| ^ 3 := by ring
  nlinarith [abs_nonneg r, pow_nonneg (abs_nonneg r) 3]
private lemma energy_shift_const_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hsym : ∀ u v : D, E u v = E v u)
    (hnn : ∀ u : D, 0 ≤ E u u) {e₁ : D} (he₁ : E e₁ e₁ = 0) (u : D) (c : ℝ) :
    E (u + c • e₁) (u + c • e₁) = E u u := by
  have hue1 : E u e₁ = 0 := by
    by_contra hne
    have h0 := hnn (u + (-(E u u + 1) / (2 * E u e₁)) • e₁)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hsym e₁ u, he₁, mul_zero, add_zero] at h0
    have hcalc : (-(E u u + 1) / (2 * E u e₁)) * E u e₁ = -(E u u + 1) / 2 := by
      field_simp [mul_ne_zero two_ne_zero hne]
    linarith
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hsym e₁ u, hue1, he₁]; ring
private lemma rothaus_bdd_dirichlet {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hsym : ∀ u v : D, E u v = E v u) (hnn : ∀ u : D, 0 ≤ E u u)
    {h1 : koopmanConstOne ℝ μ ∈ D} (hE1 : E ⟨koopmanConstOne ℝ μ, h1⟩ ⟨koopmanConstOne ℝ μ, h1⟩ = 0)
    {α : ℝ} (hα : 0 < α) (hlsi : ∀ w : D, α * μ.entropy (fun x ↦ ((w.1 : X → ℝ) x) ^ 2) ≤ E w w)
    (u : D) {M : ℝ} (hM : ∀ᵐ x ∂μ, |(u.1 : X → ℝ) x| ≤ M) :
    (2 * α) * variance (u.1 : X → ℝ) μ ≤ E u u := by
  have hM_nn : 0 ≤ M := by
    have _ : (μ : Measure X) ≠ 0 := IsProbabilityMeasure.ne_zero μ
    obtain ⟨_, hx⟩ := hM.exists; exact (abs_nonneg _).trans hx
  let e₁ : D := ⟨koopmanConstOne ℝ μ, h1⟩; let m : ℝ := ∫ x, (u.1 : X → ℝ) x ∂μ
  let w : D := u - m • e₁
  have hw_ae : (w.1 : X → ℝ) =ᵐ[μ] fun x ↦ (u.1 : X → ℝ) x - m := by
    dsimp [w, e₁]; refine (Lp.coeFn_sub u.1 (m • koopmanConstOne ℝ μ)).trans ?_
    filter_upwards [Lp.coeFn_smul m (koopmanConstOne ℝ μ), coeFn_koopmanConstOne ℝ μ] with x hsm h1x
    simp [hsm, h1x, Function.const]
  have hm_le : |m| ≤ M := abs_integral_le_integral_abs.trans
    ((integral_mono_ae ((Lp.memLp u.1).integrable one_le_two).abs
      (integrable_const M) hM).trans_eq (by simp))
  have hw_bdd : ∀ᵐ x ∂μ, |(w.1 : X → ℝ) x| ≤ 2 * M := by
    filter_upwards [hw_ae, hM] with x hwx hux; rw [hwx]; linarith [abs_sub ((u.1 : X → ℝ) x) m]
  have hw_int0 : ∫ x, (w.1 : X → ℝ) x ∂μ = 0 := by
    rw [integral_congr_ae hw_ae,
      integral_sub ((Lp.memLp u.1).integrable one_le_two) (integrable_const m)]; simp [m]
  set V : ℝ := variance (u.1 : X → ℝ) μ
  have hV_eq : ∫ x, ((w.1 : X → ℝ) x) ^ 2 ∂μ = V := by
    dsimp [V, m]; rw [variance_eq_integral (Lp.aestronglyMeasurable u.1).aemeasurable]
    exact integral_congr_ae (hw_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hw_energy : E w w = E u u := by
    rw [show w = u + (-m) • e₁ by dsimp [w]; rw [sub_eq_add_neg, neg_smul]]
    exact energy_shift_const_eq hsym hnn hE1 u (-m)
  let ε₀ : ℝ := 1 / (4 * M + 1); have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hstep {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ ε₀) :
      (2 * α) * (V - 16 * M ^ 3 * ε - ε ^ 2 * V ^ 2 / 2) ≤ E u u := by
    let g : D := e₁ + ε • w
    have hg_energy : E g g = ε ^ 2 * E u u := by
      rw [show g = ε • w + (1 : ℝ) • e₁ by dsimp [g]; rw [one_smul, add_comm],
        energy_shift_const_eq hsym hnn hE1 (ε • w) 1]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hw_energy]; ring
    have hg_ae : (g.1 : X → ℝ) =ᵐ[μ] fun x ↦ 1 + ε * (w.1 : X → ℝ) x := by
      dsimp [g, e₁]; refine (Lp.coeFn_add (koopmanConstOne ℝ μ) (ε • w.1)).trans ?_
      filter_upwards [coeFn_koopmanConstOne ℝ μ, Lp.coeFn_smul ε w.1] with x h1x hsm
      simp [h1x, hsm, Function.const]
    have hg_eps : ∀ᵐ x ∂μ, |ε * (w.1 : X → ℝ) x| ≤ 1 / 2 := by
      filter_upwards [hw_bdd] with x hwx; rw [abs_mul, abs_of_pos hε0]
      calc ε * |(w.1 : X → ℝ) x| ≤ (1 / (4 * M + 1)) * (2 * M) :=
            mul_le_mul hε1 hwx (abs_nonneg _) hε₀.le
        _ ≤ 1 / 2 := by rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
    have hw_int : Integrable (w.1 : X → ℝ) μ := (Lp.memLp w.1).integrable one_le_two
    have hw2_int : Integrable (fun x ↦ ((w.1 : X → ℝ) x) ^ 2) μ := (Lp.memLp w.1).integrable_sq
    have hg2_mean : ∫ x, ((g.1 : X → ℝ) x) ^ 2 ∂μ = 1 + ε ^ 2 * V := by
      have hsq_ae : (fun x ↦ ((g.1 : X → ℝ) x) ^ 2) =ᵐ[μ]
          fun x ↦ (1 + (2 * ε) * (w.1 : X → ℝ) x) + ε ^ 2 * ((w.1 : X → ℝ) x) ^ 2 :=
        hg_ae.mono fun x hx ↦ by dsimp only; rw [hx]; ring
      rw [integral_congr_ae hsq_ae,
        integral_add (f := fun x ↦ 1 + (2 * ε) * (w.1 : X → ℝ) x)
          (g := fun x ↦ ε ^ 2 * ((w.1 : X → ℝ) x) ^ 2)
          ((integrable_const 1).add (hw_int.const_mul (2 * ε))) (hw2_int.const_mul (ε ^ 2)),
        integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ (2 * ε) * (w.1 : X → ℝ) x)
          (integrable_const 1) (hw_int.const_mul (2 * ε)),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
        integral_const_mul, hw_int0, hV_eq]; ring
    have hg2log_int : Integrable (fun x ↦ ((g.1 : X → ℝ) x) ^ 2 *
        Real.log (((g.1 : X → ℝ) x) ^ 2)) μ := by
      have hg_meas := (Lp.aestronglyMeasurable g.1).pow 2
      have hlog_meas : AEStronglyMeasurable (fun x ↦ Real.log (((g.1 : X → ℝ) x) ^ 2)) μ :=
        (Real.measurable_log.comp_aemeasurable hg_meas.aemeasurable).aestronglyMeasurable
      refine Integrable.of_bound (hg_meas.mul hlog_meas)
        ((3 / 2 : ℝ) ^ 2 * max |Real.log ((1 / 2 : ℝ) ^ 2)| |Real.log ((3 / 2 : ℝ) ^ 2)|) ?_
      filter_upwards [hg_ae, hg_eps] with x hgx heps
      have habs := abs_le.mp heps
      have hg_mem : (g.1 : X → ℝ) x ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
        rw [hgx]; exact ⟨by linarith, by linarith⟩
      have hg2_mem : ((g.1 : X → ℝ) x) ^ 2 ∈ Icc ((1 / 2 : ℝ) ^ 2) ((3 / 2 : ℝ) ^ 2) :=
        ⟨pow_le_pow_left₀ (by norm_num) hg_mem.1 2,
          pow_le_pow_left₀ (by linarith [hg_mem.1]) hg_mem.2 2⟩
      have hlog_le : |Real.log (((g.1 : X → ℝ) x) ^ 2)| ≤
          max |Real.log ((1 / 2 : ℝ) ^ 2)| |Real.log ((3 / 2 : ℝ) ^ 2)| :=
        abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
          ((neg_abs_le _).trans (Real.log_le_log (by norm_num) hg2_mem.1)),
          (Real.log_le_log (by linarith [hg2_mem.1]) hg2_mem.2).trans
            ((le_abs_self _).trans (le_max_right _ _))⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul hg2_mem.2 hlog_le (abs_nonneg _) (by positivity)
    have hent_lb : 2 * ε ^ 2 * V - 32 * M ^ 3 * ε ^ 3 - ε ^ 4 * V ^ 2 ≤
        μ.entropy (fun x ↦ ((g.1 : X → ℝ) x) ^ 2) := by
      have hlin_int : Integrable (fun x ↦
          ((2 * ε) * (w.1 : X → ℝ) x + (3 * ε ^ 2) * ((w.1 : X → ℝ) x) ^ 2) -
            32 * M ^ 3 * ε ^ 3) μ :=
        ((hw_int.const_mul (2 * ε)).add (hw2_int.const_mul (3 * ε ^ 2))).sub (integrable_const _)
      have hmono := integral_mono_ae hlin_int hg2log_int ?_
      · have hlhs : ∫ x, (((2 * ε) * (w.1 : X → ℝ) x + (3 * ε ^ 2) * ((w.1 : X → ℝ) x) ^ 2) -
            32 * M ^ 3 * ε ^ 3) ∂μ = 3 * ε ^ 2 * V - 32 * M ^ 3 * ε ^ 3 := by
          rw [integral_sub
              (f := fun x ↦ (2 * ε) * (w.1 : X → ℝ) x + (3 * ε ^ 2) * ((w.1 : X → ℝ) x) ^ 2)
              (g := fun _ ↦ 32 * M ^ 3 * ε ^ 3)
              ((hw_int.const_mul (2 * ε)).add (hw2_int.const_mul (3 * ε ^ 2)))
              (integrable_const _),
            integral_add (f := fun x ↦ (2 * ε) * (w.1 : X → ℝ) x)
              (g := fun x ↦ (3 * ε ^ 2) * ((w.1 : X → ℝ) x) ^ 2)
              (hw_int.const_mul (2 * ε)) (hw2_int.const_mul (3 * ε ^ 2)),
            integral_const_mul, integral_const_mul, hw_int0, hV_eq, integral_const, probReal_univ,
            smul_eq_mul, one_mul]; ring
        have hV_nn : 0 ≤ V := variance_nonneg _ _; have hpos : 0 < 1 + ε ^ 2 * V := by positivity
        have hlog : Real.log (1 + ε ^ 2 * V) ≤ ε ^ 2 * V :=
          by linarith [Real.log_le_sub_one_of_pos hpos]
        have hmean_ub : (1 + ε ^ 2 * V) * Real.log (1 + ε ^ 2 * V) ≤ ε ^ 2 * V + ε ^ 4 * V ^ 2 :=
          by nlinarith [mul_le_mul_of_nonneg_left hlog hpos.le]
        rw [Measure.entropy_def, hg2_mean]; linarith
      · filter_upwards [hg_ae, hg_eps, hw_bdd] with x hgx heps hwx
        have hmem_r : ε * (w.1 : X → ℝ) x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
          obtain ⟨h1', h2'⟩ := abs_le.mp heps; exact ⟨by linarith, by linarith⟩
        have htay := rothaus_sq_mul_log_ge hmem_r
        have hcube : |ε * (w.1 : X → ℝ) x| ^ 3 ≤ (2 * M * ε) ^ 3 := by
          rw [abs_mul, abs_of_pos hε0]; exact pow_le_pow_left₀ (by positivity)
            ((mul_le_mul_of_nonneg_left hwx hε0.le).trans_eq (by ring)) 3
        change (2 * ε) * (w.1 : X → ℝ) x + (3 * ε ^ 2) * ((w.1 : X → ℝ) x) ^ 2 -
            32 * M ^ 3 * ε ^ 3 ≤ ((g.1 : X → ℝ) x) ^ 2 * Real.log (((g.1 : X → ℝ) x) ^ 2)
        rw [hgx]; linarith [show 32 * M ^ 3 * ε ^ 3 = 4 * (2 * M * ε) ^ 3 by ring]
    have hmul : ε ^ 2 * ((2 * α) * (V - 16 * M ^ 3 * ε - ε ^ 2 * V ^ 2 / 2)) ≤ ε ^ 2 * E u u := by
      calc ε ^ 2 * ((2 * α) * (V - 16 * M ^ 3 * ε - ε ^ 2 * V ^ 2 / 2))
          = α * (2 * ε ^ 2 * V - 32 * M ^ 3 * ε ^ 3 - ε ^ 4 * V ^ 2) := by ring
        _ ≤ α * μ.entropy (fun x ↦ ((g.1 : X → ℝ) x) ^ 2) := mul_le_mul_of_nonneg_left hent_lb hα.le
        _ ≤ E g g := hlsi g
        _ = ε ^ 2 * E u u := hg_energy
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hε0)
  have hc : Continuous
      (fun ε : ℝ ↦ (2 * α) * (V - 16 * M ^ 3 * ε - ε ^ 2 * V ^ 2 / 2)) := by fun_prop
  have htend : Tendsto (fun ε : ℝ ↦ (2 * α) * (V - 16 * M ^ 3 * ε - ε ^ 2 * V ^ 2 / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 * α) * V)) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε; exact hstep hε.1 hε.2
private def symmClamp (R x : ℝ) : ℝ := 2 * R * Analysis.unitCutoff ((x + R) / (2 * R)) - R
private lemma symmClamp_props {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |symmClamp R x| ≤ R ∧ |symmClamp R x| ≤ |x| ∧ (|x| ≤ R → symmClamp R x = x) := by
  dsimp [symmClamp]; have h01 := Analysis.unitCutoff_mem_Icc ((x + R) / (2 * R))
  have h1 : |2 * R * Analysis.unitCutoff ((x + R) / (2 * R)) - R| ≤ R :=
    abs_le.mpr ⟨by nlinarith [h01.1], by nlinarith [h01.2]⟩
  have hmid : (x : ℝ) ≤ R ∧ -R ≤ x → 2 * R * Analysis.unitCutoff ((x + R) / (2 * R)) - R = x := by
    rintro ⟨hx1, hx2⟩
    rw [Analysis.unitCutoff_of_mem_Icc
      ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩]
    field_simp [(by positivity : (2 * R : ℝ) ≠ 0)]; ring
  refine ⟨h1, ?_, fun hx ↦ hmid ⟨(abs_le.mp hx).2, (abs_le.mp hx).1⟩⟩
  rcases le_or_gt |x| R with hx | hx
  · rw [hmid ⟨(abs_le.mp hx).2, (abs_le.mp hx).1⟩]
  · exact h1.trans hx.le
/-- **Rothaus–Simon linearization (`LSI(α) ⟹ Poincaré(2α)`) on Beurling–Deny Dirichlet forms**. -/
theorem bakryEmery_lsi_implies_poincare_two_mul {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hE : Analysis.IsBeurlingDenyDirichletForm μ D E)
    {h1 : koopmanConstOne ℝ μ ∈ D} (hE1 : E ⟨koopmanConstOne ℝ μ, h1⟩ ⟨koopmanConstOne ℝ μ, h1⟩ = 0)
    {α : ℝ} (hlsi : ∀ u : D, α * μ.entropy (fun x ↦ ((u.1 : X → ℝ) x) ^ 2) ≤ E u u) (u : D) :
    (2 * α) * variance (u.1 : X → ℝ) μ ≤ E u u := by
  by_cases hα : 0 < α
  · let e₁ : D := ⟨koopmanConstOne ℝ μ, h1⟩; let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    have hR_pos (n : ℕ) : 0 < R n := by dsimp [R]; positivity
    have htrunc : ∀ n : ℕ, ∃ un : D,
        ((un.1 : X → ℝ) =ᵐ[μ] fun x ↦ symmClamp (R n) ((u.1 : X → ℝ) x)) ∧ E un un ≤ E u u := by
      intro n; set c_n : ℝ := 2 * R n; have hc_pos : 0 < c_n := by dsimp [c_n]; positivity
      let vn : D := c_n⁻¹ • (u + R n • e₁)
      have hvn_en : E vn vn = (c_n⁻¹) ^ 2 * E u u := by
        change E (c_n⁻¹ • (u + R n • e₁)) (c_n⁻¹ • (u + R n • e₁)) = _
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [energy_shift_const_eq hE.symm hE.nonneg hE1 u (R n)]; ring
      obtain ⟨vn_star, hvn_ae, hvn_le⟩ := hE.markov vn
      let un : D := c_n • vn_star - R n • e₁
      refine ⟨un, ?_, ?_⟩
      · have hvn_coe : (vn.1 : X → ℝ) =ᵐ[μ] fun x ↦ ((u.1 : X → ℝ) x + R n) / (2 * R n) := by
          dsimp [vn, e₁, c_n]
          refine (Lp.coeFn_smul (2 * R n)⁻¹ (u.1 + R n • koopmanConstOne ℝ μ)).trans ?_
          filter_upwards [Lp.coeFn_add u.1 (R n • koopmanConstOne ℝ μ),
            Lp.coeFn_smul (R n) (koopmanConstOne ℝ μ), coeFn_koopmanConstOne ℝ μ]
            with x hadd hsm h1x
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hadd, hsm, h1x, Function.const,
            mul_one]; ring
        have hun_coe : (un.1 : X → ℝ) =ᵐ[μ] fun x ↦ 2 * R n * (vn_star.1 : X → ℝ) x - R n := by
          dsimp [un, e₁, c_n]
          refine (Lp.coeFn_sub ((2 * R n) • vn_star.1) (R n • koopmanConstOne ℝ μ)).trans ?_
          filter_upwards [Lp.coeFn_smul (2 * R n) vn_star.1,
            Lp.coeFn_smul (R n) (koopmanConstOne ℝ μ), coeFn_koopmanConstOne ℝ μ]
            with x hsm1 hsm2 h1x
          simp [hsm1, hsm2, h1x, Function.const]
        filter_upwards [hun_coe, hvn_ae, hvn_coe] with x hunx hstarx hvnx
        rw [hunx, hstarx, hvnx]; rfl
      · rw [show un = c_n • vn_star + (-R n) • e₁ by dsimp [un]; rw [sub_eq_add_neg, neg_smul],
          energy_shift_const_eq hE.symm hE.nonneg hE1 (c_n • vn_star) (-R n)]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        calc c_n * (c_n * E vn_star vn_star) ≤ c_n * (c_n * ((c_n⁻¹) ^ 2 * E u u)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hvn_le.trans_eq hvn_en) hc_pos.le) hc_pos.le
          _ = E u u := by field_simp [hc_pos.ne']
    have hstep_n : ∀ n : ℕ,
        (2 * α) * variance (fun x ↦ symmClamp (R n) ((u.1 : X → ℝ) x)) μ ≤ E u u := by
      intro n; obtain ⟨un, hun_ae, hun_le⟩ := htrunc n
      have hbdd : ∀ᵐ x ∂μ, |(un.1 : X → ℝ) x| ≤ R n :=
        hun_ae.mono fun x hx ↦ by rw [hx]; exact (symmClamp_props (hR_pos n) _).1
      calc (2 * α) * variance (fun x ↦ symmClamp (R n) ((u.1 : X → ℝ) x)) μ
          = (2 * α) * variance (un.1 : X → ℝ) μ := by rw [variance_congr hun_ae]
        _ ≤ E un un := rothaus_bdd_dirichlet hE.symm hE.nonneg hE1 hα hlsi un hbdd
        _ ≤ E u u := hun_le
    let fn : ℕ → X → ℝ := fun n x ↦ symmClamp (R n) ((u.1 : X → ℝ) x)
    have hfn_meas (n : ℕ) : AEStronglyMeasurable (fn n) μ := by
      obtain ⟨un, hun_ae, _⟩ := htrunc n; exact (Lp.aestronglyMeasurable un.1).congr hun_ae
    have hfn_lp (n : ℕ) : MemLp (fn n) 2 μ :=
      (Lp.memLp u.1).mono (hfn_meas n) (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, fn]; exact (symmClamp_props (hR_pos n) _).2.1)
    have hfn_tend (x : X) : Tendsto (fun n ↦ fn n x) atTop (𝓝 ((u.1 : X → ℝ) x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈|(u.1 : X → ℝ) x|⌉₊] with n hn
      exact ((symmClamp_props (hR_pos n) _).2.2
        (by dsimp [R]; linarith [(Nat.le_ceil |(u.1 : X → ℝ) x|).trans (Nat.cast_le.mpr hn)])).symm
    have hmean : Tendsto (fun n ↦ ∫ x, fn n x ∂μ) atTop (𝓝 (∫ x, (u.1 : X → ℝ) x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ |(u.1 : X → ℝ) x|) hfn_meas
        ((Lp.memLp u.1).integrable one_le_two).abs
        (fun n ↦ Eventually.of_forall fun x ↦ by
          simp only [Real.norm_eq_abs]; exact (symmClamp_props (hR_pos n) _).2.1)
        (Eventually.of_forall hfn_tend)
    have hsq : Tendsto (fun n ↦ ∫ x, (fn n x) ^ 2 ∂μ) atTop (𝓝 (∫ x, ((u.1 : X → ℝ) x) ^ 2 ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ ((u.1 : X → ℝ) x) ^ 2)
        (fun n ↦ (hfn_meas n).pow 2) (Lp.memLp u.1).integrable_sq
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_pow, ← sq_abs ((u.1 : X → ℝ) x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (symmClamp_props (hR_pos n) _).2.1 2)
        (Eventually.of_forall fun x ↦ (hfn_tend x).pow 2)
    have hvar_tend : Tendsto (fun n ↦ variance (fn n) μ) atTop (𝓝 (variance (u.1 : X → ℝ) μ)) := by
      simp_rw [variance_eq_sub (hfn_lp _), variance_eq_sub (Lp.memLp u.1)]
      exact hsq.sub (hmean.pow 2)
    exact le_of_tendsto (hvar_tend.const_mul (2 * α)) (Eventually.of_forall hstep_n)
  · have hα_le : α ≤ 0 := not_lt.mp hα
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (variance_nonneg _ _)).trans (hE.nonneg u)
/-- **Spectral-gap lower bound `2 * α ≤ dirichletSpectralGap μ E` from Dirichlet-form LSI**. -/
theorem bakryEmery_lsi_two_mul_le_dirichletSpectralGap {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hE : Analysis.IsBeurlingDenyDirichletForm μ D E)
    {h1 : koopmanConstOne ℝ μ ∈ D} (hE1 : E ⟨koopmanConstOne ℝ μ, h1⟩ ⟨koopmanConstOne ℝ μ, h1⟩ = 0)
    (hex : ∃ u : D, 0 < variance (u.1 : X → ℝ) μ) {α : ℝ}
    (hlsi : ∀ u : D, α * μ.entropy (fun x ↦ ((u.1 : X → ℝ) x) ^ 2) ≤ E u u) :
    2 * α ≤ dirichletSpectralGap μ E :=
  (spectralGap_iff_poincareVarianceBound hE.nonneg hex (2 * α)).1.mpr
    (bakryEmery_lsi_implies_poincare_two_mul hE hE1 hlsi)
/-- **Bakry–Émery strongly convex Gibbs bridge** on finite-dimensional real inner product spaces. -/
theorem bakryEmery_gibbs_lsi_and_poincare_bridge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {lam : ℝ} (hU : StrongConvexOn univ lam U) (hlam : 0 < lam) :
    IsProbabilityMeasure ((volume : Measure E).tilted (fun x ↦ -U x)) ∧
      ((volume : Measure E).tilted (fun x ↦ -U x)).LogSobolevInequality (1 / lam) ∧
      ((volume : Measure E).tilted (fun x ↦ -U x)).PoincareInequality (1 / lam) ∧
      (∀ f : E → ℝ, ContDiff ℝ ∞ f → MemLp f 2 ((volume : Measure E).tilted (fun x ↦ -U x)) →
        MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 ((volume : Measure E).tilted (fun x ↦ -U x)) →
        (2 * (lam / 2)) * variance f ((volume : Measure E).tilted (fun x ↦ -U x)) ≤
          ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂((volume : Measure E).tilted (fun x ↦ -U x))) := by
  refine ⟨Measure.isProbabilityMeasure_tilted_neg_of_strongConvexOn hU hlam,
    Measure.logSobolevInequality_tilted_of_strongConvexOn hU hlam,
    Measure.poincareInequality_tilted_of_strongConvexOn hU hlam, fun f hf hf2 hdf2 ↦ ?_⟩
  have hp := (Measure.PoincareInequality_def _ _).mp
    (Measure.poincareInequality_tilted_of_strongConvexOn hU hlam) f hf hf2 hdf2
  calc (2 * (lam / 2)) * variance f ((volume : Measure E).tilted (fun x ↦ -U x))
      = lam * variance f ((volume : Measure E).tilted (fun x ↦ -U x)) := by ring
    _ ≤ lam * ((1 / lam) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂((volume : Measure E).tilted (fun x ↦ -U x))) :=
        mul_le_mul_of_nonneg_left hp hlam.le
    _ = ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂((volume : Measure E).tilted (fun x ↦ -U x)) := by
        field_simp [hlam.ne']
end RothausSimonAndBakryEmery
/-! ### 5. Product-measure tensorization and `PathGraph` spectral validation -/
section TensorizationAndPathGraph
/-- Guarded variational spectral gap of a finite-state Dirichlet form `E` on `(V → ℝ)`. -/
def finiteDirichletSpectralGap {V : Type*} [Fintype V] [MeasurableSpace V] (μ : Measure V)
    (E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ) : ℝ := by
  classical
  exact if ∃ u : V → ℝ, 0 < Kernel.stationaryVar μ u then
    sInf ((fun u : V → ℝ ↦ E u u / Kernel.stationaryVar μ u) ''
      {u : V → ℝ | 0 < Kernel.stationaryVar μ u}) else 0
/-- Definitional unfolding of `finiteDirichletSpectralGap`. -/
lemma finiteDirichletSpectralGap_def {V : Type*} [Fintype V] [MeasurableSpace V] (μ : Measure V)
    (E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ) [Decidable (∃ u : V → ℝ, 0 < Kernel.stationaryVar μ u)] :
    finiteDirichletSpectralGap μ E = if ∃ u : V → ℝ, 0 < Kernel.stationaryVar μ u then
      sInf ((fun u : V → ℝ ↦ E u u / Kernel.stationaryVar μ u) ''
        {u : V → ℝ | 0 < Kernel.stationaryVar μ u}) else 0 := by
  change @ite _ (∃ u : V → ℝ, 0 < Kernel.stationaryVar μ u) (Classical.propDecidable _) _ 0 = _
  congr
private lemma bddBelow_finiteRayleigh {V : Type*} [Fintype V] [MeasurableSpace V] (μ : Measure V)
    {E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ} (hnn : ∀ u : V → ℝ, 0 ≤ E u u) :
    BddBelow ((fun u : V → ℝ ↦ E u u / Kernel.stationaryVar μ u) ''
      {u : V → ℝ | 0 < Kernel.stationaryVar μ u}) :=
  ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact div_nonneg (hnn u) hu.le⟩
/-- Variational Poincaré characterization of `finiteDirichletSpectralGap`. -/
theorem le_finiteDirichletSpectralGap_iff {V : Type*} [Fintype V] [MeasurableSpace V]
    {μ : Measure V} {E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ} (hnn : ∀ u : V → ℝ, 0 ≤ E u u)
    (hex : ∃ u : V → ℝ, 0 < Kernel.stationaryVar μ u) (γ : ℝ) :
    γ ≤ finiteDirichletSpectralGap μ E ↔ ∀ u : V → ℝ, γ * Kernel.stationaryVar μ u ≤ E u u := by
  classical
  rw [finiteDirichletSpectralGap_def, ite_eq_left hex]; constructor
  · intro hle u
    rcases eq_or_lt_of_le (Kernel.stationaryVar_nonneg μ u) with h0 | hpos
    · rw [← h0, mul_zero]; exact hnn u
    · exact (le_div_iff₀ hpos).mp
        (hle.trans (csInf_le (bddBelow_finiteRayleigh μ hnn) ⟨u, hpos, rfl⟩))
  · intro hpoinc; refine le_csInf (Set.Nonempty.image _ hex) ?_
    rintro _ ⟨u, hu, rfl⟩; exact (le_div_iff₀ hu).mpr (hpoinc u)
private lemma finiteDirichletSpectralGap_nonneg {V : Type*} [Fintype V] [MeasurableSpace V]
    (μ : Measure V) {E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ} (hnn : ∀ u : V → ℝ, 0 ≤ E u u) :
    0 ≤ finiteDirichletSpectralGap μ E := by
  classical
  rw [finiteDirichletSpectralGap_def]; split_ifs with hex
  · refine le_csInf (Set.Nonempty.image _ hex) ?_
    rintro _ ⟨u, hu, rfl⟩; exact div_nonneg (hnn u) hu.le
  · exact le_rfl
/-- Product Dirichlet form on `V₁ × V₂ → ℝ`. -/
def tensorFiniteDirichletForm {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [MeasurableSpace V₁] [MeasurableSpace V₂] (μ₁ : Measure V₁) (μ₂ : Measure V₂)
    (E₁ : (V₁ → ℝ) →ₗ[ℝ] (V₁ → ℝ) →ₗ[ℝ] ℝ) (E₂ : (V₂ → ℝ) →ₗ[ℝ] (V₂ → ℝ) →ₗ[ℝ] ℝ) :
    (V₁ × V₂ → ℝ) →ₗ[ℝ] (V₁ × V₂ → ℝ) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ (∑ y : V₂, μ₂.real {y} * E₁ (fun x ↦ u (x, y)) (fun x ↦ v (x, y))) +
          ∑ x : V₁, μ₁.real {x} * E₂ (fun y ↦ u (x, y)) (fun y ↦ v (x, y))
      map_add' := fun v₁ v₂ ↦ by
        simp_rw [show ∀ y, (fun x ↦ (v₁ + v₂) (x, y)) = (fun x ↦ v₁ (x, y)) + fun x ↦ v₂ (x, y)
            from fun _ ↦ rfl,
          show ∀ x, (fun y ↦ (v₁ + v₂) (x, y)) = (fun y ↦ v₁ (x, y)) + fun y ↦ v₂ (x, y)
            from fun _ ↦ rfl, map_add, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c v ↦ by
        simp_rw [show ∀ y, (fun x ↦ (c • v) (x, y)) = c • fun x ↦ v (x, y) from fun _ ↦ rfl,
          show ∀ x, (fun y ↦ (c • v) (x, y)) = c • fun y ↦ v (x, y) from fun _ ↦ rfl,
          map_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c, ← Finset.mul_sum]; ring }
  map_add' u₁ u₂ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    simp_rw [show ∀ y, (fun x ↦ (u₁ + u₂) (x, y)) = (fun x ↦ u₁ (x, y)) + fun x ↦ u₂ (x, y)
        from fun _ ↦ rfl,
      show ∀ x, (fun y ↦ (u₁ + u₂) (x, y)) = (fun y ↦ u₁ (x, y)) + fun y ↦ u₂ (x, y)
        from fun _ ↦ rfl, map_add, LinearMap.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c u := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul]
    simp_rw [show ∀ y, (fun x ↦ (c • u) (x, y)) = c • fun x ↦ u (x, y) from fun _ ↦ rfl,
      show ∀ x, (fun y ↦ (c • u) (x, y)) = c • fun y ↦ u (x, y) from fun _ ↦ rfl,
      map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]; ring
/-- Definitional unfolding of `tensorFiniteDirichletForm`. -/
@[simp, grind =]
lemma tensorFiniteDirichletForm_apply {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [MeasurableSpace V₁] [MeasurableSpace V₂] (μ₁ : Measure V₁) (μ₂ : Measure V₂)
    (E₁ : (V₁ → ℝ) →ₗ[ℝ] (V₁ → ℝ) →ₗ[ℝ] ℝ) (E₂ : (V₂ → ℝ) →ₗ[ℝ] (V₂ → ℝ) →ₗ[ℝ] ℝ)
    (u v : V₁ × V₂ → ℝ) :
    tensorFiniteDirichletForm μ₁ μ₂ E₁ E₂ u v =
      (∑ y : V₂, μ₂.real {y} * E₁ (fun x ↦ u (x, y)) (fun x ↦ v (x, y))) +
        ∑ x : V₁, μ₁.real {x} * E₂ (fun y ↦ u (x, y)) (fun y ↦ v (x, y)) := by rfl
/-- `tensorFiniteDirichletForm` preserves `Analysis.IsKigamiFiniteDirichletForm` under full-support
weights on nonempty finite state spaces. -/
theorem isKigamiFiniteDirichletForm_tensorFiniteDirichletForm {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂] [MeasurableSpace V₁] [MeasurableSpace V₂]
    {μ₁ : Measure V₁} {μ₂ : Measure V₂} (hμ₁ : ∀ x : V₁, 0 < μ₁.real {x})
    (hμ₂ : ∀ y : V₂, 0 < μ₂.real {y}) {E₁ : (V₁ → ℝ) →ₗ[ℝ] (V₁ → ℝ) →ₗ[ℝ] ℝ}
    {E₂ : (V₂ → ℝ) →ₗ[ℝ] (V₂ → ℝ) →ₗ[ℝ] ℝ} (hE₁ : Analysis.IsKigamiFiniteDirichletForm E₁)
    (hE₂ : Analysis.IsKigamiFiniteDirichletForm E₂) :
    Analysis.IsKigamiFiniteDirichletForm (tensorFiniteDirichletForm μ₁ μ₂ E₁ E₂) := by
  rw [Analysis.isKigamiFiniteDirichletForm_iff]
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · simp only [tensorFiniteDirichletForm_apply]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by rw [hE₁.1])
      (Finset.sum_congr rfl fun _ _ ↦ by rw [hE₂.1])
  · simp only [tensorFiniteDirichletForm_apply]
    exact add_nonneg (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hμ₂ y).le (hE₁.2.1 _))
      (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ₁ x).le (hE₂.2.1 _))
  · simp only [tensorFiniteDirichletForm_apply]; constructor
    · intro h0
      have hs1_nn : 0 ≤ ∑ y : V₂, μ₂.real {y} * E₁ (fun x ↦ u (x, y)) (fun x ↦ u (x, y)) :=
        Finset.sum_nonneg fun y _ ↦ mul_nonneg (hμ₂ y).le (hE₁.2.1 _)
      have hs2_nn : 0 ≤ ∑ x : V₁, μ₁.real {x} * E₂ (fun y ↦ u (x, y)) (fun y ↦ u (x, y)) :=
        Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ₁ x).le (hE₂.2.1 _)
      have hs1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun y _ ↦ mul_nonneg (hμ₂ y).le (hE₁.2.1 _))).mp (by linarith)
      have hs2 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun x _ ↦ mul_nonneg (hμ₁ x).le (hE₂.2.1 _))).mp (by linarith)
      let x₀ : V₁ := Classical.arbitrary V₁; let y₀ : V₂ := Classical.arbitrary V₂
      refine ⟨u (x₀, y₀), funext fun ⟨x, y⟩ ↦ ?_⟩
      obtain ⟨c₁, hc₁⟩ := (hE₁.2.2.1 (fun z ↦ u (z, y))).mp
        ((mul_eq_zero.mp (hs1 y (Finset.mem_univ y))).resolve_left (hμ₂ y).ne')
      obtain ⟨c₂, hc₂⟩ := (hE₂.2.2.1 (fun w ↦ u (x₀, w))).mp
        ((mul_eq_zero.mp (hs2 x₀ (Finset.mem_univ x₀))).resolve_left (hμ₁ x₀).ne')
      exact ((congrFun hc₁ x).trans (congrFun hc₁ x₀).symm).trans
        ((congrFun hc₂ y).trans (congrFun hc₂ y₀).symm)
    · rintro ⟨c, rfl⟩
      have h1 : E₁ (fun _ : V₁ ↦ c) (fun _ : V₁ ↦ c) = 0 := (hE₁.2.2.1 _).mpr ⟨c, rfl⟩
      have h2 : E₂ (fun _ : V₂ ↦ c) (fun _ : V₂ ↦ c) = 0 := (hE₂.2.2.1 _).mpr ⟨c, rfl⟩
      simp [Function.const_apply, h1, h2]
  · simp only [tensorFiniteDirichletForm_apply]; exact add_le_add
      (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hE₁.2.2.2 _) (hμ₂ y).le)
      (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hE₂.2.2.2 _) (hμ₁ x).le)
private lemma prod_real_singleton {V₁ V₂ : Type*} [MeasurableSpace V₁] [MeasurableSpace V₂]
    (μ₁ : Measure V₁) (μ₂ : Measure V₂) [SFinite μ₂] (x : V₁) (y : V₂) :
    (μ₁.prod μ₂).real {(x, y)} = μ₁.real {x} * μ₂.real {y} := by
  rw [show ({(x, y)} : Set (V₁ × V₂)) = {x} ×ˢ {y} by ext p; simp [Prod.ext_iff],
    Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
private lemma stationaryVar_prod_le_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [MeasurableSpace V₁] [MeasurableSpace V₂] [MeasurableSingletonClass V₁]
    [MeasurableSingletonClass V₂] (μ₁ : Measure V₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure V₂)
    [IsProbabilityMeasure μ₂] (u : V₁ × V₂ → ℝ) :
    Kernel.stationaryVar (μ₁.prod μ₂) u ≤
      (∑ y : V₂, μ₂.real {y} * Kernel.stationaryVar μ₁ (fun x ↦ u (x, y))) +
        ∑ x : V₁, μ₁.real {x} * Kernel.stationaryVar μ₂ (fun y ↦ u (x, y)) := by
  have hsum2 : ∑ y : V₂, μ₂.real {y} = 1 := by
    rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  let ubar : V₁ → ℝ := fun x ↦ ∑ y : V₂, μ₂.real {y} * u (x, y)
  have hmean_eq : Kernel.stationaryMean (μ₁.prod μ₂) u = Kernel.stationaryMean μ₁ ubar := by
    rw [Kernel.stationaryMean_def, Kernel.stationaryMean_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; dsimp [ubar]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [prod_real_singleton]; ring
  have hanova : Kernel.stationaryVar (μ₁.prod μ₂) u = Kernel.stationaryVar μ₁ ubar +
      ∑ x : V₁, μ₁.real {x} * Kernel.stationaryVar μ₂ (fun y ↦ u (x, y)) := by
    rw [Kernel.stationaryVar_def, hmean_eq, Fintype.sum_prod_type, Kernel.stationaryVar_def]
    simp_rw [prod_real_singleton]
    have hslice (x : V₁) :
        ∑ y : V₂, (μ₁.real {x} * μ₂.real {y}) * (u (x, y) - Kernel.stationaryMean μ₁ ubar) ^ 2 =
          μ₁.real {x} * (ubar x - Kernel.stationaryMean μ₁ ubar) ^ 2 +
            μ₁.real {x} * Kernel.stationaryVar μ₂ (fun y ↦ u (x, y)) := by
      rw [Kernel.stationaryVar_def,
        show Kernel.stationaryMean μ₂ (fun y ↦ u (x, y)) = ubar x from rfl]
      let a := ubar x - Kernel.stationaryMean μ₁ ubar
      have hsplit : ∀ y : V₂,
          (μ₁.real {x} * μ₂.real {y}) * (u (x, y) - Kernel.stationaryMean μ₁ ubar) ^ 2 =
            μ₁.real {x} * (μ₂.real {y} * a ^ 2) +
              (2 * μ₁.real {x} * a) * (μ₂.real {y} * u (x, y)) -
              (2 * μ₁.real {x} * a * ubar x) * μ₂.real {y} +
              μ₁.real {x} * (μ₂.real {y} * (u (x, y) - ubar x) ^ 2) := fun _ ↦ by dsimp [a]; ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, hsum2,
        show ∑ y : V₂, μ₂.real {y} * u (x, y) = ubar x from rfl]
      dsimp [a]; ring
    simp_rw [hslice, Finset.sum_add_distrib]
  have hrhs : ∑ y : V₂, μ₂.real {y} * Kernel.stationaryVar μ₁ (fun x ↦ u (x, y)) =
      (1 / 2 : ℝ) * ∑ x₁ : V₁, ∑ x₂ : V₁, μ₁.real {x₁} * μ₁.real {x₂} *
        ∑ y : V₂, μ₂.real {y} * (u (x₁, y) - u (x₂, y)) ^ 2 := by
    simp_rw [Kernel.stationaryVar_eq_half_sum_sq_sub]
    trans (1 / 2 : ℝ) * ∑ y : V₂, ∑ x₁ : V₁, ∑ x₂ : V₁,
      μ₂.real {y} * (μ₁.real {x₁} * μ₁.real {x₂} * (u (x₁, y) - u (x₂, y)) ^ 2)
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← mul_assoc, mul_comm (μ₂.real {y}), mul_assoc, Finset.mul_sum]
      exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun x₁ _ ↦ Finset.mul_sum _ _ _)
    · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hjensen : Kernel.stationaryVar μ₁ ubar ≤
      ∑ y : V₂, μ₂.real {y} * Kernel.stationaryVar μ₁ (fun x ↦ u (x, y)) := by
    rw [Kernel.stationaryVar_eq_half_sum_sq_sub, hrhs]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg measureReal_nonneg measureReal_nonneg))
      (by positivity)
    rw [show ubar x₁ - ubar x₂ = ∑ y : V₂, μ₂.real {y} * (u (x₁, y) - u (x₂, y)) by
      dsimp [ubar]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset V₂)
      (r := fun y ↦ μ₂.real {y} * (u (x₁, y) - u (x₂, y))) (f := fun y ↦ μ₂.real {y})
      (g := fun y ↦ μ₂.real {y} * (u (x₁, y) - u (x₂, y)) ^ 2)
      (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
      (fun _ _ ↦ le_of_eq (by ring))
    rwa [hsum2, one_mul] at hcs
  linarith
/-- **Exact product-measure tensorization of spectral gaps**. -/
theorem dirichletForm_tensorization_spectralGap {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [MeasurableSpace V₁] [MeasurableSpace V₂] [MeasurableSingletonClass V₁]
    [MeasurableSingletonClass V₂] {μ₁ : Measure V₁} [IsProbabilityMeasure μ₁] {μ₂ : Measure V₂}
    [IsProbabilityMeasure μ₂] {E₁ : (V₁ → ℝ) →ₗ[ℝ] (V₁ → ℝ) →ₗ[ℝ] ℝ}
    {E₂ : (V₂ → ℝ) →ₗ[ℝ] (V₂ → ℝ) →ₗ[ℝ] ℝ} (hnn₁ : ∀ f : V₁ → ℝ, 0 ≤ E₁ f f)
    (hnn₂ : ∀ g : V₂ → ℝ, 0 ≤ E₂ g g)
    (hconst₁ : ∀ c : ℝ, E₁ (Function.const V₁ c) (Function.const V₁ c) = 0)
    (hconst₂ : ∀ c : ℝ, E₂ (Function.const V₂ c) (Function.const V₂ c) = 0)
    (hex₁ : ∃ f : V₁ → ℝ, 0 < Kernel.stationaryVar μ₁ f)
    (hex₂ : ∃ g : V₂ → ℝ, 0 < Kernel.stationaryVar μ₂ g) :
    finiteDirichletSpectralGap (μ₁.prod μ₂) (tensorFiniteDirichletForm μ₁ μ₂ E₁ E₂) =
      min (finiteDirichletSpectralGap μ₁ E₁) (finiteDirichletSpectralGap μ₂ E₂) := by
  have hsum1 : ∑ x : V₁, μ₁.real {x} = 1 := by
    rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hsum2 : ∑ y : V₂, μ₂.real {y} = 1 := by
    rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hnn12 : ∀ u : V₁ × V₂ → ℝ, 0 ≤ tensorFiniteDirichletForm μ₁ μ₂ E₁ E₂ u u := fun u ↦ by
    rw [tensorFiniteDirichletForm_apply]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (hnn₁ _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (hnn₂ _))
  have hvar_fst (f : V₁ → ℝ) :
      Kernel.stationaryVar (μ₁.prod μ₂) (fun p ↦ f p.1) = Kernel.stationaryVar μ₁ f := by
    have hm : Kernel.stationaryMean (μ₁.prod μ₂) (fun p ↦ f p.1) = Kernel.stationaryMean μ₁ f := by
      rw [Kernel.stationaryMean_def, Kernel.stationaryMean_def, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun x _ ↦ by
        simp_rw [prod_real_singleton, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsum2, one_mul]
    rw [Kernel.stationaryVar_def, Kernel.stationaryVar_def, hm, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ ↦ by
      simp_rw [prod_real_singleton, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsum2, one_mul]
  have hvar_snd (g : V₂ → ℝ) :
      Kernel.stationaryVar (μ₁.prod μ₂) (fun p ↦ g p.2) = Kernel.stationaryVar μ₂ g := by
    have hm : Kernel.stationaryMean (μ₁.prod μ₂) (fun p ↦ g p.2) = Kernel.stationaryMean μ₂ g := by
      rw [Kernel.stationaryMean_def, Kernel.stationaryMean_def, Fintype.sum_prod_type,
        Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ by
        simp_rw [prod_real_singleton, ← Finset.sum_mul, hsum1, one_mul]
    rw [Kernel.stationaryVar_def, Kernel.stationaryVar_def, hm, Fintype.sum_prod_type,
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ by
      simp_rw [prod_real_singleton, ← Finset.sum_mul, hsum1, one_mul]
  have hex12 : ∃ u : V₁ × V₂ → ℝ, 0 < Kernel.stationaryVar (μ₁.prod μ₂) u := by
    obtain ⟨f, hf⟩ := hex₁; exact ⟨fun p ↦ f p.1, by rwa [hvar_fst]⟩
  apply le_antisymm
  · refine le_min ?_ ?_
    · rw [le_finiteDirichletSpectralGap_iff hnn₁ hex₁]; intro f
      have hp := (le_finiteDirichletSpectralGap_iff hnn12 hex12
        (finiteDirichletSpectralGap (μ₁.prod μ₂)
          (tensorFiniteDirichletForm μ₁ μ₂ E₁ E₂))).mp le_rfl (fun p ↦ f p.1)
      have hc : ∀ x : V₁, E₂ (fun _ : V₂ ↦ f x) (fun _ : V₂ ↦ f x) = 0 := fun x ↦ hconst₂ (f x)
      have hE_fst : tensorFiniteDirichletForm μ₁ μ₂ E₁ E₂ (fun p ↦ f p.1) (fun p ↦ f p.1) =
          E₁ f f := by simp [tensorFiniteDirichletForm_apply, hc, ← Finset.sum_mul, hsum2]
      rwa [hvar_fst, hE_fst] at hp
    · rw [le_finiteDirichletSpectralGap_iff hnn₂ hex₂]; intro g
      have hp := (le_finiteDirichletSpectralGap_iff hnn12 hex12
        (finiteDirichletSpectralGap (μ₁.prod μ₂)
          (tensorFiniteDirichletForm μ₁ μ₂ E₁ E₂))).mp le_rfl (fun p ↦ g p.2)
      have hc : ∀ y : V₂, E₁ (fun _ : V₁ ↦ g y) (fun _ : V₁ ↦ g y) = 0 := fun y ↦ hconst₁ (g y)
      have hE_snd : tensorFiniteDirichletForm μ₁ μ₂ E₁ E₂ (fun p ↦ g p.2) (fun p ↦ g p.2) =
          E₂ g g := by simp [tensorFiniteDirichletForm_apply, hc, ← Finset.sum_mul, hsum1]
      rwa [hvar_snd, hE_snd] at hp
  · rw [le_finiteDirichletSpectralGap_iff hnn12 hex12]; intro u
    set γ₁ := finiteDirichletSpectralGap μ₁ E₁; set γ₂ := finiteDirichletSpectralGap μ₂ E₂
    have hp₁ := (le_finiteDirichletSpectralGap_iff hnn₁ hex₁ γ₁).mp le_rfl
    have hp₂ := (le_finiteDirichletSpectralGap_iff hnn₂ hex₂ γ₂).mp le_rfl
    calc min γ₁ γ₂ * Kernel.stationaryVar (μ₁.prod μ₂) u
        ≤ min γ₁ γ₂ * ((∑ y : V₂, μ₂.real {y} * Kernel.stationaryVar μ₁ (fun x ↦ u (x, y))) +
            ∑ x : V₁, μ₁.real {x} * Kernel.stationaryVar μ₂ (fun y ↦ u (x, y))) :=
          mul_le_mul_of_nonneg_left (stationaryVar_prod_le_sum μ₁ μ₂ u)
            (le_min (finiteDirichletSpectralGap_nonneg μ₁ hnn₁)
              (finiteDirichletSpectralGap_nonneg μ₂ hnn₂))
      _ ≤ γ₁ * (∑ y : V₂, μ₂.real {y} * Kernel.stationaryVar μ₁ (fun x ↦ u (x, y))) +
            γ₂ * (∑ x : V₁, μ₁.real {x} * Kernel.stationaryVar μ₂ (fun y ↦ u (x, y))) := by
          rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _)
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg
                (Kernel.stationaryVar_nonneg _ _)))
            (mul_le_mul_of_nonneg_right (min_le_right _ _)
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg
                (Kernel.stationaryVar_nonneg _ _)))
      _ ≤ tensorFiniteDirichletForm μ₁ μ₂ E₁ E₂ u u := by
          rw [tensorFiniteDirichletForm_apply, Finset.mul_sum, Finset.mul_sum]
          refine add_le_add (Finset.sum_le_sum fun y _ ↦ ?_) (Finset.sum_le_sum fun x _ ↦ ?_)
          · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hp₁ _) measureReal_nonneg
          · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hp₂ _) measureReal_nonneg
/-- **General `Measure.pi` Efron–Stein Poincaré tensorization**. -/
theorem efronStein_pi_poincare_tensorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi μ)) {γ : ℝ} (hγ : 0 < γ) {ℰ : ι → (∀ i, α i) → ℝ}
    (hℰ_nn : ∀ i x, 0 ≤ ℰ i x) (hℰ_int : ∀ i, Integrable (ℰ i) (Measure.pi μ))
    (hslice : ∀ i x, MemLp (fun y ↦ f (Function.update x i y)) 2 (μ i) →
      variance (fun y ↦ f (Function.update x i y)) (μ i) ≤ γ⁻¹ * ℰ i x) :
    variance f (Measure.pi μ) ≤ γ⁻¹ * ∑ i : ι, ∫ x, ℰ i x ∂Measure.pi μ := by
  have hev_slice : ∀ i : ι,
      ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ ≤
        ENNReal.ofReal (γ⁻¹ * ∫ x, ℰ i x ∂Measure.pi μ) := fun i ↦ by
    have hmono : (fun x ↦ evariance (fun y ↦ f (Function.update x i y)) (μ i)) ≤ᵐ[Measure.pi μ]
        fun x ↦ ENNReal.ofReal (γ⁻¹ * ℰ i x) := by
      filter_upwards [TauCeti.ae_memLp_pi_update μ i hL] with x hx
      rw [← ofReal_variance hx]; exact ENNReal.ofReal_le_ofReal (hslice i x hx)
    calc ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ
        ≤ ∫⁻ x, ENNReal.ofReal (γ⁻¹ * ℰ i x) ∂Measure.pi μ := lintegral_mono_ae hmono
      _ = ENNReal.ofReal (∫ x, γ⁻¹ * ℰ i x ∂Measure.pi μ) :=
          (ofReal_integral_eq_lintegral_ofReal ((hℰ_int i).const_mul γ⁻¹)
            (Eventually.of_forall fun x ↦ mul_nonneg (inv_nonneg.mpr hγ.le) (hℰ_nn i x))).symm
      _ = ENNReal.ofReal (γ⁻¹ * ∫ x, ℰ i x ∂Measure.pi μ) := by rw [integral_const_mul]
  have hev : evariance f (Measure.pi μ) ≤
      ENNReal.ofReal (γ⁻¹ * ∑ i : ι, ∫ x, ℰ i x ∂Measure.pi μ) := by
    calc evariance f (Measure.pi μ)
        ≤ ∑ i : ι, ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ :=
          TauCeti.Probability.efronStein μ hf hL
      _ ≤ ∑ i : ι, ENNReal.ofReal (γ⁻¹ * ∫ x, ℰ i x ∂Measure.pi μ) :=
          Finset.sum_le_sum fun i _ ↦ hev_slice i
      _ = ENNReal.ofReal (∑ i : ι, γ⁻¹ * ∫ x, ℰ i x ∂Measure.pi μ) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            mul_nonneg (inv_nonneg.mpr hγ.le) (integral_nonneg (hℰ_nn i))).symm
      _ = ENNReal.ofReal (γ⁻¹ * ∑ i : ι, ∫ x, ℰ i x ∂Measure.pi μ) := by rw [Finset.mul_sum]
  rw [← ofReal_variance hL] at hev
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.mpr hγ.le)
    (Finset.sum_nonneg fun i _ ↦ integral_nonneg (hℰ_nn i)))).mp hev
private lemma uniformOn_fin_real_singleton (n : ℕ) (k : Fin (n + 1)) :
    (uniformOn (Set.univ : Set (Fin (n + 1)))).real {k} = ((n : ℝ) + 1)⁻¹ := by
  let ν := uniformOn (Set.univ : Set (Fin (n + 1)))
  have hsum : ∑ j : Fin (n + 1), ν.real {j} = 1 := by
    rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have heq : ∀ j : Fin (n + 1), ν.real {j} = ν.real {k} := fun j ↦ by
    dsimp [ν]; simp [Measure.real_def, uniformOn_univ]
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hsum
  exact eq_inv_of_mul_eq_one_right hsum
/-- **Exact Neumann spectral gap `4` of the `1`-edge path graph `Fin 2`** under `uniformOn univ`. -/
theorem finiteDirichletSpectralGap_pathGraph_one :
    finiteDirichletSpectralGap (uniformOn (Set.univ : Set (Fin 2)))
      (Analysis.pathGraphEnergyBilin 1) = 4 := by
  have hvar (u : Fin 2 → ℝ) :
      Kernel.stationaryVar (uniformOn (Set.univ : Set (Fin 2))) u = (u 1 - u 0) ^ 2 / 4 := by
    rw [Kernel.stationaryVar_eq_half_sum_sq_sub, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two, Kernel.uniformOn_fin_two_real_singleton]; ring
  have hE (u : Fin 2 → ℝ) : Analysis.pathGraphEnergyBilin 1 u u = (u 1 - u 0) ^ 2 := by
    rw [Analysis.pathGraphEnergyBilin_apply, Analysis.pathGraphEnergy_def, Fin.sum_univ_one]
    simp [sq]
  have hex : ∃ u : Fin 2 → ℝ, 0 < Kernel.stationaryVar (uniformOn (Set.univ : Set (Fin 2))) u :=
    ⟨fun i ↦ if i = 0 then 0 else 1, by rw [hvar]; norm_num⟩
  apply le_antisymm
  · have hp := (le_finiteDirichletSpectralGap_iff (Analysis.pathGraphEnergy_self_nonneg 1) hex
      (finiteDirichletSpectralGap (uniformOn (Set.univ : Set (Fin 2)))
        (Analysis.pathGraphEnergyBilin 1))).mp le_rfl (fun i ↦ if i = 0 then (0 : ℝ) else 1)
    rw [hvar, hE] at hp; norm_num at hp; linarith
  · rw [le_finiteDirichletSpectralGap_iff (Analysis.pathGraphEnergy_self_nonneg 1) hex]
    intro u; rw [hvar, hE]; linarith
/-- **Exact spectral gap `4` of the $2 \times 2$ discrete grid `Fin 2 × Fin 2`**. -/
theorem finiteDirichletSpectralGap_tensor_pathGraph_one : finiteDirichletSpectralGap
      ((uniformOn (Set.univ : Set (Fin 2))).prod (uniformOn (Set.univ : Set (Fin 2))))
      (tensorFiniteDirichletForm
        (uniformOn (Set.univ : Set (Fin 2))) (uniformOn (Set.univ : Set (Fin 2)))
        (Analysis.pathGraphEnergyBilin 1) (Analysis.pathGraphEnergyBilin 1)) = 4 := by
  have hex : ∃ u : Fin 2 → ℝ, 0 < Kernel.stationaryVar (uniformOn (Set.univ : Set (Fin 2))) u := by
    refine ⟨fun i ↦ if i = 0 then 0 else 1, ?_⟩
    rw [Kernel.stationaryVar_eq_half_sum_sq_sub, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two, Kernel.uniformOn_fin_two_real_singleton]; norm_num
  rw [dirichletForm_tensorization_spectralGap
      (Analysis.pathGraphEnergy_self_nonneg 1) (Analysis.pathGraphEnergy_self_nonneg 1)
      (fun c ↦ (Analysis.pathGraphEnergy_self_eq_zero_iff 1 _).mpr ⟨c, rfl⟩)
      (fun c ↦ (Analysis.pathGraphEnergy_self_eq_zero_iff 1 _).mpr ⟨c, rfl⟩) hex hex,
    finiteDirichletSpectralGap_pathGraph_one, min_self]
/-- **General discrete Poincaré inequality on the `n`-edge path graph `Fin (n + 1)`** (`1 ≤ n`). -/
theorem pathGraphEnergy_poincare_variance_le {n : ℕ} (hn : 1 ≤ n) (u : Fin (n + 1) → ℝ) :
    (2 / ((n : ℝ) * ((n : ℝ) + 1))) *
        Kernel.stationaryVar (uniformOn (Set.univ : Set (Fin (n + 1)))) u ≤
      Analysis.pathGraphEnergyBilin n u u := by
  have hprefix : ∀ m : ℕ, (hm : m < n + 1) →
      u ⟨m, hm⟩ - u 0 = ∑ i : Fin n, if i.val < m then u i.succ - u i.castSucc else 0 := by
    intro m; induction m with
    | zero => intro hm; simp
    | succ k ih =>
      intro hm; let ik : Fin n := ⟨k, by omega⟩
      have hstep : (∑ i : Fin n, if i.val < k + 1 then u i.succ - u i.castSucc else 0) -
          (∑ i : Fin n, if i.val < k then u i.succ - u i.castSucc else 0) =
          u ⟨k + 1, hm⟩ - u ⟨k, by omega⟩ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ik]
        · have hs : ik.succ = ⟨k + 1, hm⟩ := Fin.ext rfl
          have hc : ik.castSucc = ⟨k, by omega⟩ := Fin.ext rfl
          simp [ik, hs, hc]
        · intro i _ hne; have hne_val : i.val ≠ k := fun hv ↦ hne (Fin.ext hv)
          by_cases hik : i.val < k
          · simp [hik, show i.val < k + 1 by omega]
          · simp [hik, show ¬ i.val < k + 1 by omega]
        · intro h; exact absurd (Finset.mem_univ ik) h
      linarith [ih (by omega)]
  have hpair : ∀ x y : Fin (n + 1), (u x - u y) ^ 2 ≤ (n : ℝ) * Analysis.pathGraphEnergy n u u := by
    intro x y
    let c : Fin n → ℝ := fun i ↦
      (if i.val < x.val then (1 : ℝ) else 0) - (if i.val < y.val then 1 else 0)
    have hdiff : u x - u y = ∑ i : Fin n, c i * (u i.succ - u i.castSucc) := by
      rw [show u x - u y = (u ⟨x.val, x.isLt⟩ - u 0) - (u ⟨y.val, y.isLt⟩ - u 0) by simp,
        hprefix x.val x.isLt, hprefix y.val y.isLt, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [c]; by_cases h1 : i.val < x.val <;> by_cases h2 : i.val < y.val <;> simp [h1, h2]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) c
      (fun i : Fin n ↦ u i.succ - u i.castSucc)
    have hcoeff : (∑ i : Fin n, (c i) ^ 2) ≤ (n : ℝ) :=
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ by
        dsimp [c]
        by_cases h1 : i.val < x.val <;> by_cases h2 : i.val < y.val <;> norm_num [h1, h2]).trans_eq
        (by simp [Fintype.card_fin])
    rw [hdiff, Analysis.pathGraphEnergy_self]
    exact hcs.trans (mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [Analysis.pathGraphEnergyBilin_apply, Kernel.stationaryVar_eq_half_sum_sq_sub]
  simp_rw [uniformOn_fin_real_singleton n]
  have hsum_le : (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
      ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹ * (u x - u y) ^ 2) ≤
      (n : ℝ) * Analysis.pathGraphEnergy n u u :=
    (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hpair x y) (by positivity)).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0)])
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc (2 / ((n : ℝ) * ((n : ℝ) + 1))) * ((1 / 2 : ℝ) * ∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
          ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹ * (u x - u y) ^ 2)
      ≤ (2 / ((n : ℝ) * ((n : ℝ) + 1))) *
          ((1 / 2 : ℝ) * ((n : ℝ) * Analysis.pathGraphEnergy n u u)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
    _ = ((n : ℝ) + 1)⁻¹ * Analysis.pathGraphEnergy n u u := by field_simp [hn_pos.ne', hn1_pos.ne']
    _ ≤ 1 * Analysis.pathGraphEnergy n u u :=
        mul_le_mul_of_nonneg_right ((inv_le_one₀ hn1_pos).mpr (by linarith))
          (Analysis.pathGraphEnergy_self_nonneg n u)
    _ = Analysis.pathGraphEnergy n u u := one_mul _
/-- **Dirichlet eigenpair Rayleigh energy identity on `PathGraph`**. -/
theorem pathGraphEnergy_eq_eigenval_mul_sum_sq {n : ℕ} {lam : ℝ} {u : Fin (n + 1) → ℝ}
    (hu : Analysis.IsPathDirichletEigenpair n lam u) :
    Analysis.pathGraphEnergyBilin n u u = lam * ∑ k : Fin (n + 1), (u k) ^ 2 := by
  rw [Analysis.pathGraphEnergyBilin_apply,
    Analysis.pathGraphEnergy_eq_neg_sum_pathGraphLaplacian u u hu.2.1 hu.2.2.1,
    ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext (by simpa using hk0); subst hk; simp [hu.2.1]
  · by_cases hkn : k.val = n
    · have hk : k = Fin.last n := Fin.ext (by rw [hkn, Fin.val_last]); subst hk; simp [hu.2.2.1]
    · have heig := hu.2.2.2 k (by omega) (by omega)
      calc -(Analysis.pathGraphLaplacian u k * u k)
          = (-Analysis.pathGraphLaplacian u k) * u k := by ring
        _ = (lam * u k) * u k := by rw [heig]
        _ = lam * (u k) ^ 2 := by ring
/-- **Rayleigh quotient identity for `Analysis.pathDirichletEigenvec`** (`1 ≤ j < n`). -/
theorem pathGraphEnergy_pathDirichletEigenvec {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    Analysis.pathGraphEnergyBilin n (Analysis.pathDirichletEigenvec n j)
        (Analysis.pathDirichletEigenvec n j) =
      Analysis.pathDirichletEigenval n j *
        ∑ k : Fin (n + 1), (Analysis.pathDirichletEigenvec n j k) ^ 2 :=
  pathGraphEnergy_eq_eigenval_mul_sum_sq (Analysis.isPathDirichletEigenpair_sine hj1 hjn)
end TensorizationAndPathGraph
end Probability.Diffusion.DirichletInterop
