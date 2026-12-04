module

public import PaperLib.Geometry.SymplecticFloer.NonSqueezing
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Type-2 Generating Functions and Planar Subgraph Embeddings into Symplectic Cylinders

This module develops three reusable components in Euclidean symplectic geometry under standard Lean
axioms:

1. **Global $C^\infty$ inverse theorem on Banach spaces (`ContDiffOn.isOpen_image_and_inv`)**:
   if a $C^\infty$ map $f \colon E \to F$ on an open set $U$ between real Banach spaces admits a
   global left-inverse $g$ on $U$ and has an invertible Fréchet derivative at each point of $U$,
   then $f(U)$ is open, $g$ is $C^\infty$ on $f(U)$, and $Dg_{f(x)} = (Df_x)^{-1}$.
2. **Type-2 generating functions on Hilbert phase spaces**: for any real Hilbert space $E$ and any
   $C^\infty$ generating function $W \colon M \to \mathbb{R}$ on an open set
   $M \subseteq E \times E$, Clairaut's symmetry of the second Fréchet derivative implies that the
   angle map $A(J, \alpha) = (J, \nabla_1 W(J, \alpha))$ and the action map
   $B(J, \alpha) = (\nabla_2 W(J, \alpha), \alpha)$ satisfy $A^* \omega_0 = B^* \omega_0$; hence any
   smooth right-inverse $R \colon U \to M$ of $A$ with $B \circ R$ injective produces a symplectic
   embedding $B \circ R \colon U \to V$.
3. **Planar Knothe--Rosenblatt subgraph embeddings into symplectic cylinders**: for every dimension
   $2n \ge 2$ and every smooth positive even profile $w \colon (-b, b) \to (0, \infty)$, the
   first-plane subgraph $\{|q_0| < a,\; |p_0| < w(q_0)\}$ embeds symplectically into every open
   symplectic cylinder $Z^{2n}(R)$ of cross-sectional area $\pi R^2 > 2 \int_{-a}^a w(t)\,dt$,
   yielding the Gromov-width upper bound $c_G \le 2 \int_{-a}^a w(t)\,dt$ via Gromov's
   non-squeezing theorem.

## Main declarations

* `ContDiffOn.isOpen_image_and_inv`: global Banach-space smooth inverse theorem from pointwise
  Fréchet invertibility and a left-inverse on an open set.
* `Symplectic.genGradFst`, `Symplectic.genGradSnd`, `Symplectic.genAngleMap`,
  `Symplectic.genActionMap`, `Symplectic.stdSymplecticForm_fderiv_genAngleMap_eq`,
  `Symplectic.isSymplecticEmbeddingOn_of_generatingFunction`: Hilbert-space Type-2 generating
  function calculus.
* `Symplectic.planarSubgraph`, `Symplectic.exists_isSymplecticEmbeddingOn_planarSubgraph_cylinder`,
  `Symplectic.gromovWidth_planarSubgraph_le`: Knothe--Rosenblatt planar subgraph-to-cylinder
  symplectic embeddings and Gromov-width upper bound.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Interval

/-! ### 1. Global Smooth Inverse Theorem on Banach Spaces -/

section GlobalSmoothInverse

/-- **Global smooth inverse theorem on Banach spaces:** if $X$ is a real Banach space, $Y$ is a
real normed space, and $f \colon X \to Y$ is $C^\infty$ on an open set $U \subseteq X$, admits an
invertible Fréchet derivative at every $x \in U$, and satisfies $g(f(x)) = x$ for all $x \in U$,
then $f(U)$ is open in $Y$, $g$ is $C^\infty$ on $f(U)$, and $Dg_{f(x)} = (Df_x)^{-1}$ for all
$x \in U$. -/
theorem ContDiffOn.isOpen_image_and_inv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} {f : X → Y} {g : Y → X}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U)
    (hf' : ∀ x ∈ U, ∃ e : X ≃L[ℝ] Y, HasFDerivAt f (e : X →L[ℝ] Y) x)
    (hleft : ∀ x ∈ U, g (f x) = x) :
    IsOpen (f '' U) ∧ ContDiffOn ℝ ∞ g (f '' U) ∧
      ∀ x ∈ U, ∀ (e : X ≃L[ℝ] Y), HasFDerivAt f (e : X →L[ℝ] Y) x →
        HasFDerivAt g (e.symm : Y →L[ℝ] X) (f x) := by
  have hlocal : ∀ (x : X) (hx : x ∈ U) (e : X ≃L[ℝ] Y) (he : HasFDerivAt f (e : X →L[ℝ] Y) x),
      ∃ V : Set Y, IsOpen V ∧ f x ∈ V ∧ V ⊆ f '' U ∧
        EqOn g ((hf.contDiffAt (hU.mem_nhds hx)).localInverse he (by simp)) V := by
    intro x hx e he
    have hcx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
    let φ := hcx.toOpenPartialHomeomorph f he (by simp)
    have hx_src : x ∈ φ.source := hcx.mem_toOpenPartialHomeomorph_source he (by simp)
    have hopen_sub : IsOpen (φ.source ∩ U) := φ.open_source.inter hU
    have hsub_src : φ.source ∩ U ⊆ φ.source := inter_subset_left
    let V : Set Y := φ '' (φ.source ∩ U)
    have hV_open : IsOpen V := φ.isOpen_image_of_subset_source hopen_sub hsub_src
    have hfx_V : f x ∈ V := ⟨x, ⟨hx_src, hx⟩, rfl⟩
    have hV_sub : V ⊆ f '' U := fun y ⟨z, hz, hzy⟩ ↦ ⟨z, hz.2, hzy⟩
    refine ⟨V, hV_open, hfx_V, hV_sub, fun y hy ↦ ?_⟩
    rcases hy with ⟨z, ⟨hz_src, hz_U⟩, rfl⟩
    have hloc : hcx.localInverse he (by simp) (φ z) = z := by
      change (hcx.hasStrictFDerivAt he (by simp)).localInverse f e x (φ z) = z
      rw [HasStrictFDerivAt.localInverse_def]
      exact φ.left_inv hz_src
    change g (f z) = hcx.localInverse he (by simp) (φ z)
    rw [hleft z hz_U, hloc]
  have hopen_img : IsOpen (f '' U) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, he⟩ := hf' x hx
    obtain ⟨V, hVo, hfxV, hVsub, _⟩ := hlocal x hx e he
    exact ⟨V, hVsub, hVo, hfxV⟩
  refine ⟨hopen_img, ?_, ?_⟩
  · intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    obtain ⟨e, he⟩ := hf' x hx
    obtain ⟨V, hVo, hfxV, _, heq⟩ := hlocal x hx e he
    have hcx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
    have hcinv : ContDiffAt ℝ ∞ (hcx.localInverse he (by simp)) (f x) :=
      hcx.to_localInverse he (by simp)
    exact (hcinv.congr_of_eventuallyEq
      (heq.eventuallyEq_of_mem (hVo.mem_nhds hfxV))).contDiffWithinAt
  · intro x hx e he
    obtain ⟨V, hVo, hfxV, _, heq⟩ := hlocal x hx e he
    have hcx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
    have hstrict := hcx.hasStrictFDerivAt he (by simp)
    have hfinv : HasFDerivAt (hcx.localInverse he (by simp)) (e.symm : Y →L[ℝ] X) (f x) :=
      hstrict.to_localInverse.hasFDerivAt
    exact hfinv.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (hVo.mem_nhds hfxV))

end GlobalSmoothInverse

namespace Symplectic

/-! ### 2. Type-2 Generating Functions on Hilbert Phase Spaces -/

section GeneratingFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Partial gradient $\nabla_1 W(z) \in E$ of $W \colon E \times E \to \mathbb{R}$ with respect to
the first factor. -/
noncomputable def genGradFst (W : E × E → ℝ) (z : E × E) : E :=
  (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ W z).comp (ContinuousLinearMap.inl ℝ E E))

/-- Definitional characterization of `genGradFst`. -/
theorem genGradFst_def (W : E × E → ℝ) (z : E × E) :
    genGradFst W z =
      (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ W z).comp (ContinuousLinearMap.inl ℝ E E)) :=
  by rfl

/-- Inner-product characterization of `genGradFst`. -/
@[simp]
theorem inner_genGradFst (W : E × E → ℝ) (z : E × E) (v : E) :
    ⟪genGradFst W z, v⟫_ℝ = fderiv ℝ W z (v, 0) := by
  simp [genGradFst]

/-- Partial gradient $\nabla_2 W(z) \in E$ of $W \colon E \times E \to \mathbb{R}$ with respect to
the second factor. -/
noncomputable def genGradSnd (W : E × E → ℝ) (z : E × E) : E :=
  (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ W z).comp (ContinuousLinearMap.inr ℝ E E))

/-- Definitional characterization of `genGradSnd`. -/
theorem genGradSnd_def (W : E × E → ℝ) (z : E × E) :
    genGradSnd W z =
      (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ W z).comp (ContinuousLinearMap.inr ℝ E E)) :=
  by rfl

/-- Inner-product characterization of `genGradSnd`. -/
@[simp]
theorem inner_genGradSnd (W : E × E → ℝ) (z : E × E) (v : E) :
    ⟪genGradSnd W z, v⟫_ℝ = fderiv ℝ W z (0, v) := by
  simp [genGradSnd]

/-- The mixed-to-target map $A(J, \alpha) = (J, \nabla_1 W(J, \alpha))$ of a Type-2 generating
function $W$. -/
noncomputable def genAngleMap (W : E × E → ℝ) (z : E × E) : E × E :=
  (z.1, genGradFst W z)

/-- Definitional characterization of `genAngleMap`. -/
theorem genAngleMap_def (W : E × E → ℝ) (z : E × E) :
    genAngleMap W z = (z.1, genGradFst W z) := by rfl

/-- The mixed-to-source map $B(J, \alpha) = (\nabla_2 W(J, \alpha), \alpha)$ of a Type-2 generating
function $W$. -/
noncomputable def genActionMap (W : E × E → ℝ) (z : E × E) : E × E :=
  (genGradSnd W z, z.2)

/-- Definitional characterization of `genActionMap`. -/
theorem genActionMap_def (W : E × E → ℝ) (z : E × E) :
    genActionMap W z = (genGradSnd W z, z.2) := by rfl

private noncomputable def dualPrecompInl : ((E × E) →L[ℝ] ℝ) →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inl ℝ E E))

private noncomputable def dualPrecompInr : ((E × E) →L[ℝ] ℝ) →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inr ℝ E E))

private lemma genGradFst_eq_comp (W : E × E → ℝ) :
    genGradFst W = (dualPrecompInl (E := E)) ∘ fderiv ℝ W := rfl

private lemma genGradSnd_eq_comp (W : E × E → ℝ) :
    genGradSnd W = (dualPrecompInr (E := E)) ∘ fderiv ℝ W := rfl

private lemma contDiffOn_genGradFst {W : E × E → ℝ} {M : Set (E × E)} (hM : IsOpen M)
    (hW : ContDiffOn ℝ ∞ W M) : ContDiffOn ℝ ∞ (genGradFst W) M := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ W) M := fun z hz ↦
    ((hW.contDiffAt (hM.mem_nhds hz)).fderiv_right (by simp)).contDiffWithinAt
  rw [genGradFst_eq_comp]
  exact (dualPrecompInl (E := E)).contDiff.comp_contDiffOn h1

private lemma contDiffOn_genGradSnd {W : E × E → ℝ} {M : Set (E × E)} (hM : IsOpen M)
    (hW : ContDiffOn ℝ ∞ W M) : ContDiffOn ℝ ∞ (genGradSnd W) M := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ W) M := fun z hz ↦
    ((hW.contDiffAt (hM.mem_nhds hz)).fderiv_right (by simp)).contDiffWithinAt
  rw [genGradSnd_eq_comp]
  exact (dualPrecompInr (E := E)).contDiff.comp_contDiffOn h1

/-- Clairaut pullback identity $A^* \omega_0 = B^* \omega_0$ for any $C^2$ Type-2 generating
function $W \colon E \times E \to \mathbb{R}$. -/
theorem stdSymplecticForm_fderiv_genAngleMap_eq {W : E × E → ℝ} {z : E × E}
    (hW : ContDiffAt ℝ 2 W z) (u v : E × E) :
    TauCeti.stdSymplecticForm (fderiv ℝ (genAngleMap W) z u) (fderiv ℝ (genAngleMap W) z v) =
      TauCeti.stdSymplecticForm (fderiv ℝ (genActionMap W) z u)
        (fderiv ℝ (genActionMap W) z v) := by
  have hsymm : IsSymmSndFDerivAt ℝ W z := hW.isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ W : E × E → (E × E) →L[ℝ] ℝ) z :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let L₁ : ((E × E) →L[ℝ] ℝ) →L[ℝ] E := dualPrecompInl
  let L₂ : ((E × E) →L[ℝ] ℝ) →L[ℝ] E := dualPrecompInr
  have hclm : ∀ (T : ((E × E) →L[ℝ] ℝ) →L[ℝ] E),
      HasFDerivAt (T ∘ fderiv ℝ W) (T.comp (fderiv ℝ (fderiv ℝ W) z)) z := fun T ↦ by
    have hdT : DifferentiableAt ℝ T (fderiv ℝ W z) := T.differentiableAt
    have hd_comp : DifferentiableAt ℝ (T ∘ fderiv ℝ W) z := hdT.comp z hdf
    have hfd_eq : fderiv ℝ (T ∘ fderiv ℝ W) z = T.comp (fderiv ℝ (fderiv ℝ W) z) := by
      rw [fderiv_comp z hdT hdf, T.fderiv]
    exact hfd_eq ▸ hd_comp.hasFDerivAt
  have hg₁ : HasFDerivAt (genGradFst W) (L₁.comp (fderiv ℝ (fderiv ℝ W) z)) z := by
    rw [genGradFst_eq_comp]; exact hclm L₁
  have hg₂ : HasFDerivAt (genGradSnd W) (L₂.comp (fderiv ℝ (fderiv ℝ W) z)) z := by
    rw [genGradSnd_eq_comp]; exact hclm L₂
  have hA : HasFDerivAt (genAngleMap W)
      ((ContinuousLinearMap.fst ℝ E E).prod (L₁.comp (fderiv ℝ (fderiv ℝ W) z))) z :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.prodMk hg₁
  have hB : HasFDerivAt (genActionMap W)
      ((L₂.comp (fderiv ℝ (fderiv ℝ W) z)).prod (ContinuousLinearMap.snd ℝ E E)) z :=
    hg₂.prodMk (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
  rw [hA.fderiv, hB.fderiv]
  simp only [TauCeti.stdSymplecticForm_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply]
  have hL₁ : ∀ (w : E) (φ : (E × E) →L[ℝ] ℝ), ⟪w, L₁ φ⟫_ℝ = φ (w, 0) := fun w φ ↦ by
    rw [real_inner_comm]
    simp [L₁, dualPrecompInl]
  have hL₂ : ∀ (w : E) (φ : (E × E) →L[ℝ] ℝ), ⟪L₂ φ, w⟫_ℝ = φ (0, w) := fun w φ ↦ by
    simp [L₂, dualPrecompInr]
  rw [hL₁ u.1, real_inner_comm v.1 (L₁ _), hL₁ v.1, hL₂ v.2, real_inner_comm (L₂ _) u.2, hL₂ u.2]
  set H := fderiv ℝ (fderiv ℝ W) z
  have hu_split : u = (u.1, 0) + (0, u.2) := by ext <;> simp
  have hv_split : v = (v.1, 0) + (0, v.2) := by ext <;> simp
  conv_lhs => rw [hv_split, hu_split]
  conv_rhs => rw [hu_split, hv_split]
  simp only [map_add, add_apply, Prod.fst_add, Prod.snd_add, add_zero, zero_add]
  have hs1 : H (v.1, 0) (u.1, 0) = H (u.1, 0) (v.1, 0) := hsymm (v.1, 0) (u.1, 0)
  have hs2 : H (0, v.2) (u.1, 0) = H (u.1, 0) (0, v.2) := hsymm (0, v.2) (u.1, 0)
  have hs3 : H (0, u.2) (0, v.2) = H (0, v.2) (0, u.2) := hsymm (0, u.2) (0, v.2)
  have hs4 : H (v.1, 0) (0, u.2) = H (0, u.2) (v.1, 0) := hsymm (v.1, 0) (0, u.2)
  linarith

/-- **Type-2 generating function symplectic embedding theorem:** if $W$ is $C^\infty$ on an open set
$M \subseteq E \times E$ and $R \colon U \to M$ is a $C^\infty$ right-inverse to `genAngleMap W` on
an open set $U$ such that `genActionMap W ∘ R` maps $U$ injectively into $V$, then
`genActionMap W ∘ R` is a symplectic embedding of $U$ into $V$. -/
theorem isSymplecticEmbeddingOn_of_generatingFunction
    {U V M : Set (E × E)} {W : E × E → ℝ} {R : E × E → E × E}
    (hU : IsOpen U) (hM : IsOpen M)
    (hW : ContDiffOn ℝ ∞ W M) (hR : ContDiffOn ℝ ∞ R U)
    (hRM : MapsTo R U M) (hright : ∀ x ∈ U, genAngleMap W (R x) = x)
    (hmaps : MapsTo (genActionMap W ∘ R) U V) (hinj : InjOn (genActionMap W ∘ R) U) :
    (TauCeti.stdSymplecticForm (V := E)).IsSymplecticEmbeddingOn U V (genActionMap W ∘ R) := by
  have hB_smooth : ContDiffOn ℝ ∞ (genActionMap W) M :=
    (contDiffOn_genGradSnd hM hW).prodMk contDiffOn_snd
  have hA_smooth : ContDiffOn ℝ ∞ (genAngleMap W) M :=
    contDiffOn_fst.prodMk (contDiffOn_genGradFst hM hW)
  refine TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff.mpr
    ⟨hB_smooth.comp hR hRM, hmaps, hinj, fun x hx u v ↦ ?_⟩
  have hRx_M : R x ∈ M := hRM hx
  have hdR : DifferentiableAt ℝ R x :=
    (hR.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdA : DifferentiableAt ℝ (genAngleMap W) (R x) :=
    (hA_smooth.contDiffAt (hM.mem_nhds hRx_M)).differentiableAt (by simp)
  have hdB : DifferentiableAt ℝ (genActionMap W) (R x) :=
    (hB_smooth.contDiffAt (hM.mem_nhds hRx_M)).differentiableAt (by simp)
  have hW2 : ContDiffAt ℝ 2 W (R x) :=
    (hW.contDiffAt (hM.mem_nhds hRx_M)).of_le (by simp)
  have hid_eq : (genAngleMap W ∘ R) =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ hright y hy
  have hfderiv_id : fderiv ℝ (genAngleMap W ∘ R) x = ContinuousLinearMap.id ℝ (E × E) := by
    rw [hid_eq.fderiv_eq, (hasFDerivAt_id x).fderiv]
  have hcompA : ∀ w, fderiv ℝ (genAngleMap W) (R x) (fderiv ℝ R x w) = w := fun w ↦ by
    have h := DFunLike.congr_fun hfderiv_id w
    rwa [fderiv_comp x hdA hdR, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
  rw [fderiv_comp x hdB hdR, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← stdSymplecticForm_fderiv_genAngleMap_eq hW2, hcompA u, hcompA v]

end GeneratingFunction

/-! ### 3. Planar Knothe--Rosenblatt Subgraph Embeddings into Symplectic Cylinders -/

section PlanarSubgraph

private noncomputable def spanSingletonCLE (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.toSpanSingleton ℝ c)
    (ContinuousLinearMap.toSpanSingleton ℝ c⁻¹)
    (fun t ↦ by simp [hc])
    (fun t ↦ by simp [hc])

private lemma coe_spanSingletonCLE (c : ℝ) (hc : c ≠ 0) :
    (spanSingletonCLE c hc : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ c := rfl

private lemma coe_symm_spanSingletonCLE (c : ℝ) (hc : c ≠ 0) :
    ((spanSingletonCLE c hc).symm : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ c⁻¹ := rfl

/-- The open first-plane subgraph $\{(q, p) \in \mathbb{R}^n \times \mathbb{R}^n \mid
|q_0| < a \text{ and } |p_0| < w(q_0)\}$ associated with a profile $w \colon \mathbb{R} \to
\mathbb{R}$. -/
def planarSubgraph (n : ℕ) [NeZero n] (a : ℝ) (w : ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {x | |x.1 0| < a ∧ |x.2 0| < w (x.1 0)}

/-- Definitional characterization of `planarSubgraph`. -/
theorem planarSubgraph_def (n : ℕ) [NeZero n] (a : ℝ) (w : ℝ → ℝ) :
    planarSubgraph n a w = {x | |x.1 0| < a ∧ |x.2 0| < w (x.1 0)} := by rfl

/-- Membership criterion for `planarSubgraph`. -/
@[simp]
theorem mem_planarSubgraph_iff {n : ℕ} [NeZero n] {a : ℝ} {w : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    x ∈ planarSubgraph n a w ↔ |x.1 0| < a ∧ |x.2 0| < w (x.1 0) := Iff.rfl

/-- `planarSubgraph n a w` is open whenever $w$ is continuous on $(-a, a)$. -/
theorem isOpen_planarSubgraph {n : ℕ} [NeZero n] {a : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Ioo (-a) a)) : IsOpen (planarSubgraph n a w) := by
  let p₁ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin n)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
  let p₂ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin n)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
  have hU₁ : IsOpen {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | |p₁ x| < a} :=
    isOpen_lt (continuous_abs.comp p₁.continuous) continuous_const
  rw [isOpen_iff_mem_nhds]
  intro x ⟨hx1, hx2⟩
  have hx_oo : p₁ x ∈ Ioo (-a) a := abs_lt.mp hx1
  have hw_at : ContinuousAt w (p₁ x) := hw.continuousAt (isOpen_Ioo.mem_nhds hx_oo)
  have hlt : ∀ᶠ y in 𝓝 x, |p₂ y| < w (p₁ y) :=
    ((continuous_abs.comp p₂.continuous).continuousAt).eventually_lt
      (hw_at.comp p₁.continuous.continuousAt) hx2
  exact Filter.inter_mem (hU₁.mem_nhds hx1) hlt

private noncomputable def semicircleArea (R u : ℝ) : ℝ :=
  (u * √(R ^ 2 - u ^ 2) + R ^ 2 * Real.arcsin (u / R)) / 2

private lemma hasDerivAt_semicircleArea {R u : ℝ} (hR : 0 < R) (hu : u ∈ Ioo (-R) R) :
    HasDerivAt (semicircleArea R) √(R ^ 2 - u ^ 2) u := by
  have hu_abs : |u| < R := abs_lt.mpr ⟨hu.1, hu.2⟩
  have hsub_pos : 0 < R ^ 2 - u ^ 2 := by
    have hsq : u ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hR])
    linarith
  have hdiv_ne1 : u / R ≠ -1 := by
    intro h; rw [div_eq_iff hR.ne'] at h; linarith [hu.1]
  have hdiv_ne2 : u / R ≠ 1 := by
    intro h; rw [div_eq_iff hR.ne'] at h; linarith [hu.2]
  have hd_sub : HasDerivAt (fun t : ℝ ↦ R ^ 2 - t ^ 2) (-(2 * u)) u := by
    convert (hasDerivAt_const u (R ^ 2)).sub (hasDerivAt_pow 2 u) using 1
    ring
  have hd_sqrt : HasDerivAt (fun t : ℝ ↦ √(R ^ 2 - t ^ 2))
      (-(2 * u) / (2 * √(R ^ 2 - u ^ 2))) u :=
    hd_sub.sqrt hsub_pos.ne'
  have hd_prod : HasDerivAt (fun t : ℝ ↦ t * √(R ^ 2 - t ^ 2))
      (1 * √(R ^ 2 - u ^ 2) + u * (-(2 * u) / (2 * √(R ^ 2 - u ^ 2)))) u :=
    (hasDerivAt_id u).mul hd_sqrt
  have hd_asin : HasDerivAt (fun t : ℝ ↦ R ^ 2 * Real.arcsin (t / R))
      (R ^ 2 * ((1 / √(1 - (u / R) ^ 2)) * (1 / R))) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / R) (1 / R) u := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id u).mul_const R⁻¹
    exact ((Real.hasDerivAt_arcsin hdiv_ne1 hdiv_ne2).comp u h1).const_mul (R ^ 2)
  have hcomb : HasDerivAt (semicircleArea R)
      ((1 * √(R ^ 2 - u ^ 2) + u * (-(2 * u) / (2 * √(R ^ 2 - u ^ 2))) +
        R ^ 2 * ((1 / √(1 - (u / R) ^ 2)) * (1 / R))) / 2) u :=
    (hd_prod.add hd_asin).div_const 2
  refine hcomb.congr_deriv ?_
  have hrt_div : √(1 - (u / R) ^ 2) = √(R ^ 2 - u ^ 2) / R := by
    have h1 : 1 - (u / R) ^ 2 = (R ^ 2 - u ^ 2) / R ^ 2 := by
      field_simp [hR.ne']
    rw [h1, Real.sqrt_div hsub_pos.le, Real.sqrt_sq hR.le]
  have hrt_ne : √(R ^ 2 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  have hrt_sq : √(R ^ 2 - u ^ 2) * √(R ^ 2 - u ^ 2) = R ^ 2 - u ^ 2 :=
    Real.mul_self_sqrt hsub_pos.le
  rw [hrt_div]
  field_simp [hR.ne', hrt_ne]
  nlinarith [hrt_sq]

private lemma contDiffOn_semicircleArea {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ ∞ (semicircleArea R) (Ioo (-R) R) := by
  intro u hu
  have hu_abs : |u| < R := abs_lt.mpr ⟨hu.1, hu.2⟩
  have hsub_pos : 0 < R ^ 2 - u ^ 2 := by
    have hsq : u ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hR])
    linarith
  have hdiv_ne1 : u / R ≠ -1 := by
    intro h; rw [div_eq_iff hR.ne'] at h; linarith [hu.1]
  have hdiv_ne2 : u / R ≠ 1 := by
    intro h; rw [div_eq_iff hR.ne'] at h; linarith [hu.2]
  have hc1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ R ^ 2 - t ^ 2) u :=
    contDiffAt_const.sub (contDiffAt_id.pow 2)
  have hc_sqrt : ContDiffAt ℝ ∞ (fun t : ℝ ↦ √(R ^ 2 - t ^ 2)) u :=
    hc1.sqrt hsub_pos.ne'
  have hc_div : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t / R) u := contDiffAt_id.div_const R
  have hc_asin : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.arcsin (t / R)) u :=
    ContDiffAt.comp (g := Real.arcsin) u (Real.contDiffAt_arcsin hdiv_ne1 hdiv_ne2 (n := ∞)) hc_div
  exact (((contDiffAt_id.mul hc_sqrt).add (contDiffAt_const.mul hc_asin)).div_const
    2).contDiffWithinAt

private lemma strictMonoOn_semicircleArea {R : ℝ} (hR : 0 < R) :
    StrictMonoOn (semicircleArea R) (Ioo (-R) R) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-R) R)
    (contDiffOn_semicircleArea hR).continuousOn fun u hu ↦ ?_
  rw [interior_Ioo] at hu
  rw [(hasDerivAt_semicircleArea hR hu).deriv]
  have hu_abs : |u| < R := abs_lt.mpr ⟨hu.1, hu.2⟩
  have hsq : u ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hR])
  exact Real.sqrt_pos.mpr (by linarith)

private lemma image_semicircleArea {R : ℝ} (hR : 0 < R) :
    semicircleArea R '' Ioo (-R) R =
      Ioo (-(Real.pi * R ^ 2 / 4)) (Real.pi * R ^ 2 / 4) := by
  have hcont : Continuous (semicircleArea R) := by
    unfold semicircleArea
    fun_prop
  have h_at_R : semicircleArea R R = Real.pi * R ^ 2 / 4 := by
    simp [semicircleArea, div_self hR.ne', Real.arcsin_one]
    ring
  have h_at_negR : semicircleArea R (-R) = -(Real.pi * R ^ 2 / 4) := by
    simp [semicircleArea, neg_div, div_self hR.ne']
    ring
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hmono : MonotoneOn (semicircleArea R) (Icc (-R) R) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (-R) R) hcont.continuousOn ?_ ?_
      · rw [interior_Icc]
        exact fun x hx ↦ (hasDerivAt_semicircleArea hR hx).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        rw [(hasDerivAt_semicircleArea hR hx).deriv]
        exact Real.sqrt_nonneg _
    have hu2 : (u + R) / 2 ∈ Ioo (-R) R := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hu1 : (u - R) / 2 ∈ Ioo (-R) R := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hlt_top : semicircleArea R u < Real.pi * R ^ 2 / 4 := by
      calc semicircleArea R u
        _ < semicircleArea R ((u + R) / 2) :=
            strictMonoOn_semicircleArea hR hu hu2 (by linarith [hu.2])
        _ ≤ semicircleArea R R :=
            hmono ⟨hu2.1.le, hu2.2.le⟩ ⟨by linarith, le_rfl⟩ (by linarith [hu2.2])
        _ = Real.pi * R ^ 2 / 4 := h_at_R
    have hgt_bot : -(Real.pi * R ^ 2 / 4) < semicircleArea R u := by
      calc -(Real.pi * R ^ 2 / 4)
        _ = semicircleArea R (-R) := h_at_negR.symm
        _ ≤ semicircleArea R ((u - R) / 2) :=
            hmono ⟨le_rfl, by linarith⟩ ⟨hu1.1.le, hu1.2.le⟩ (by linarith [hu1.1])
        _ < semicircleArea R u :=
            strictMonoOn_semicircleArea hR hu1 hu (by linarith [hu.1])
    exact ⟨hgt_bot, hlt_top⟩
  · intro hy
    have hconn : IsConnected (semicircleArea R '' Icc (-R) R) :=
      (isConnected_Icc (by linarith : -R ≤ R)).image _ hcont.continuousOn
    have hmem : y ∈ semicircleArea R '' Icc (-R) R := by
      refine hconn.Icc_subset ⟨-R, ⟨le_rfl, by linarith⟩, h_at_negR⟩
        ⟨R, ⟨by linarith, le_rfl⟩, h_at_R⟩ ⟨hy.1.le, hy.2.le⟩
    rcases hmem with ⟨u, hu, rfl⟩
    refine ⟨u, ⟨?_, ?_⟩, rfl⟩
    · refine lt_of_le_of_ne hu.1 fun h ↦ ?_
      rw [← h, h_at_negR] at hy
      exact lt_irrefl _ hy.1
    · refine lt_of_le_of_ne hu.2 fun h ↦ ?_
      rw [h, h_at_R] at hy
      exact lt_irrefl _ hy.2

private lemma contDiffOn_varUpperIntegral {b : ℝ} (_hb : 0 < b) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w (Ioo (-b) b)) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ t in (0 : ℝ)..x, w t) (Ioo (-b) b) := by
  have heq : EqOn (fun x ↦ ∫ t in (0 : ℝ)..x, w t)
      (fun x ↦ x * ∫ s in (0 : ℝ)..1, w (s * x)) (Ioo (-b) b) := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hcomp := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1) w hx0
      simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
      dsimp only
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
  refine ContDiffOn.congr ?_ heq
  refine contDiffOn_id.mul ?_
  rw [contDiffOn_infty]
  intro m
  have hprod_sub : Ioo (-b) b ×ˢ ([[(0 : ℝ), 1]] : Set ℝ) ⊆
      (fun p : ℝ × ℝ ↦ p.2 * p.1) ⁻¹' Ioo (-b) b := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    rw [uIcc_of_le zero_le_one] at hs
    rcases hx with ⟨hx1, hx2⟩
    rcases hs with ⟨hs0, hs1⟩
    exact ⟨by nlinarith, by nlinarith⟩
  have hunc : ContDiffOn ℝ (m : ℕ∞) (fun p : ℝ × ℝ ↦ w (p.2 * p.1))
      (Ioo (-b) b ×ˢ [[(0 : ℝ), 1]]) :=
    (hw.of_le (by simp)).comp (contDiff_snd.mul contDiff_fst).contDiffOn hprod_sub
  exact hunc.parametric_intervalIntegral isOpen_Ioo

/-- **Knothe--Rosenblatt subgraph-to-cylinder symplectic embedding:** for every $n \ge 1$,
$0 < a < b$, every $C^\infty$ positive even profile $w \colon (-b, b) \to (0, \infty)$, and every
cylinder radius $R > 0$ with $2 \int_{-a}^a w(t)\,dt < \pi R^2$, `planarSubgraph n a w` embeds
symplectically into `TauCeti.symplecticCylinder n R`. -/
theorem exists_isSymplecticEmbeddingOn_planarSubgraph_cylinder (n : ℕ) [NeZero n]
    {a b R : ℝ} (ha : 0 < a) (hab : a < b) (hR : 0 < R)
    {w : ℝ → ℝ} (hw_smooth : ContDiffOn ℝ ∞ w (Ioo (-b) b))
    (hw_pos : ∀ t ∈ Ioo (-b) b, 0 < w t) (hw_even : ∀ t, w (-t) = w t)
    (harea : 2 * ∫ t in (-a)..a, w t < Real.pi * R ^ 2) :
    ∃ f, (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
      (planarSubgraph n a w) (TauCeti.symplecticCylinder n R) f := by
  have hb : 0 < b := ha.trans hab
  let W : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, w t
  have hW_smooth : ContDiffOn ℝ ∞ W (Ioo (-b) b) := contDiffOn_varUpperIntegral hb hw_smooth
  have hW_deriv : ∀ x ∈ Ioo (-b) b, HasDerivAt W (w x) x := by
    intro x hx
    have hsub : [[(0 : ℝ), x]] ⊆ Ioo (-b) b :=
      ordConnected_Ioo.uIcc_subset ⟨by linarith, hb⟩ hx
    have hint : IntervalIntegrable w volume 0 x :=
      (hw_smooth.continuousOn.mono hsub).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hw_smooth.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hw_smooth.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hW_mono : StrictMonoOn W (Ioo (-b) b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-b) b) hW_smooth.continuousOn fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    rw [(hW_deriv x hx).deriv]
    exact hw_pos x hx
  have hW_odd : ∀ x ∈ Ioo (-b) b, W (-x) = -W x := by
    intro x _
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) w
    simp only [neg_zero, hw_even] at hcomp
    change ∫ t in (0 : ℝ)..(-x), w t = -(∫ t in (0 : ℝ)..x, w t)
    linarith [hcomp, intervalIntegral.integral_symm 0 (-x) (f := w) (μ := volume)]
  have hint_even : ∫ t in (-a)..a, w t = 2 * W a := by
    have ha_sub1 : [[(-a : ℝ), 0]] ⊆ Ioo (-b) b :=
      ordConnected_Ioo.uIcc_subset ⟨by linarith, by linarith⟩ ⟨by linarith, hb⟩
    have ha_sub2 : [[(0 : ℝ), a]] ⊆ Ioo (-b) b :=
      ordConnected_Ioo.uIcc_subset ⟨by linarith, hb⟩ ⟨by linarith, hab⟩
    have hi1 : IntervalIntegrable w volume (-a) 0 :=
      (hw_smooth.continuousOn.mono ha_sub1).intervalIntegrable
    have hi2 : IntervalIntegrable w volume 0 a :=
      (hw_smooth.continuousOn.mono ha_sub2).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have h1 : ∫ t in (-a)..0, w t = W a := by
      rw [intervalIntegral.integral_symm 0 (-a)]
      change -(W (-a)) = W a
      rw [hW_odd a ⟨by linarith, hab⟩, neg_neg]
    rw [h1]
    change W a + W a = 2 * W a
    ring
  have hWa_lt : W a < Real.pi * R ^ 2 / 4 := by linarith
  have hW_cont_a : ContinuousAt W a :=
    hW_smooth.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hab⟩)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp hW_cont_a
    (Real.pi * R ^ 2 / 4 - W a) (by linarith)
  let a' : ℝ := min ((a + b) / 2) (a + δ / 2)
  have ha'_gt : a < a' := lt_min (by linarith) (by linarith)
  have ha'_lt : a' < b := (min_le_left _ _).trans_lt (by linarith)
  have hWa'_lt : W a' < Real.pi * R ^ 2 / 4 := by
    have hdist : dist a' a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ha'_gt)]
      have hle : a' ≤ a + δ / 2 := min_le_right _ _
      linarith
    have hdW := hδ_lt hdist
    rw [Real.dist_eq] at hdW
    linarith [(abs_lt.mp hdW).2]
  let Sinv : ℝ → ℝ := Function.invFunOn (semicircleArea R) (Ioo (-R) R)
  have hS_inj : InjOn (semicircleArea R) (Ioo (-R) R) := (strictMonoOn_semicircleArea hR).injOn
  have hS_left : ∀ u ∈ Ioo (-R) R, Sinv (semicircleArea R u) = u := fun u hu ↦
    hS_inj (Function.invFunOn_mem ⟨u, hu, rfl⟩) hu (Function.invFunOn_eq ⟨u, hu, rfl⟩)
  have hS_fderiv : ∀ u ∈ Ioo (-R) R, ∃ e : ℝ ≃L[ℝ] ℝ,
      HasFDerivAt (semicircleArea R) (e : ℝ →L[ℝ] ℝ) u := by
    intro u hu
    have hu_abs : |u| < R := abs_lt.mpr ⟨hu.1, hu.2⟩
    have hsq : u ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hR])
    have hrt_pos : 0 < √(R ^ 2 - u ^ 2) := Real.sqrt_pos.mpr (by linarith)
    refine ⟨spanSingletonCLE √(R ^ 2 - u ^ 2) hrt_pos.ne', ?_⟩
    rw [coe_spanSingletonCLE]
    exact (hasDerivAt_semicircleArea hR hu).hasFDerivAt
  obtain ⟨_, hSinv_smooth, hSinv_fderiv⟩ :=
    (contDiffOn_semicircleArea hR).isOpen_image_and_inv isOpen_Ioo hS_fderiv hS_left
  rw [image_semicircleArea hR] at hSinv_smooth
  have hW_maps : MapsTo W (Ioo (-a') a')
      (Ioo (-(Real.pi * R ^ 2 / 4)) (Real.pi * R ^ 2 / 4)) := by
    intro x hx
    have hx_b : x ∈ Ioo (-b) b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have ha'_b : a' ∈ Ioo (-b) b := ⟨by linarith, ha'_lt⟩
    have hna'_b : -a' ∈ Ioo (-b) b := ⟨by linarith, by linarith⟩
    refine ⟨?_, (hW_mono hx_b ha'_b hx.2).trans hWa'_lt⟩
    calc -(Real.pi * R ^ 2 / 4)
      _ < -W a' := by linarith
      _ = W (-a') := (hW_odd a' ha'_b).symm
      _ < W x := hW_mono hna'_b hx_b hx.1
  let g : ℝ → ℝ := Sinv ∘ W
  have hg_smooth : ContDiffOn ℝ ∞ g (Ioo (-a') a') :=
    hSinv_smooth.comp (hW_smooth.mono (Ioo_subset_Ioo (by linarith) ha'_lt.le)) hW_maps
  have hg_mem_R : ∀ x ∈ Ioo (-a') a', g x ∈ Ioo (-R) R ∧ semicircleArea R (g x) = W x := by
    intro x hx
    have hmem_img : W x ∈ semicircleArea R '' Ioo (-R) R := by
      rw [image_semicircleArea hR]; exact hW_maps hx
    exact ⟨Function.invFunOn_mem hmem_img, Function.invFunOn_eq hmem_img⟩
  have hg_deriv : ∀ x ∈ Ioo (-a') a',
      HasDerivAt g (w x / √(R ^ 2 - g x ^ 2)) x := by
    intro x hx
    obtain ⟨hgx_R, hSgx⟩ := hg_mem_R x hx
    have hx_b : x ∈ Ioo (-b) b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hgx_abs : |g x| < R := abs_lt.mpr ⟨hgx_R.1, hgx_R.2⟩
    have hsq : g x ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hR])
    have hrt_pos : 0 < √(R ^ 2 - g x ^ 2) := Real.sqrt_pos.mpr (by linarith)
    let e : ℝ ≃L[ℝ] ℝ := spanSingletonCLE √(R ^ 2 - g x ^ 2) hrt_pos.ne'
    have he : HasFDerivAt (semicircleArea R) (e : ℝ →L[ℝ] ℝ) (g x) := by
      rw [coe_spanSingletonCLE]
      exact (hasDerivAt_semicircleArea hR hgx_R).hasFDerivAt
    have hinv_fd := hSinv_fderiv (g x) hgx_R e he
    rw [hSgx, coe_symm_spanSingletonCLE] at hinv_fd
    have hinv_d : HasDerivAt Sinv (√(R ^ 2 - g x ^ 2))⁻¹ (W x) := by
      simpa using hinv_fd.hasDerivAt
    exact (hinv_d.comp x (hW_deriv x hx_b)).congr_deriv (by ring)
  let g' : ℝ → ℝ := fun x ↦ w x / √(R ^ 2 - g x ^ 2)
  have hg'_pos : ∀ x ∈ Ioo (-a') a', 0 < g' x := by
    intro x hx
    obtain ⟨hgx_R, _⟩ := hg_mem_R x hx
    have hgx_abs : |g x| < R := abs_lt.mpr ⟨hgx_R.1, hgx_R.2⟩
    have hsq : g x ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hR])
    exact div_pos (hw_pos x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (Real.sqrt_pos.mpr (by linarith))
  have hg'_smooth : ContDiffOn ℝ ∞ g' (Ioo (-a') a') := by
    refine (hw_smooth.mono (Ioo_subset_Ioo (by linarith) ha'_lt.le)).div ?_ fun x hx ↦ ?_
    · refine ContDiffOn.sqrt (contDiffOn_const.sub (hg_smooth.pow 2)) fun x hx ↦ ?_
      obtain ⟨hgx_R, _⟩ := hg_mem_R x hx
      have hgx_abs : |g x| < R := abs_lt.mpr ⟨hgx_R.1, hgx_R.2⟩
      have hsq : g x ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hR])
      linarith
    · obtain ⟨hgx_R, _⟩ := hg_mem_R x hx
      have hgx_abs : |g x| < R := abs_lt.mpr ⟨hgx_R.1, hgx_R.2⟩
      have hsq : g x ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hR])
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have hg_mono : StrictMonoOn g (Ioo (-a') a') := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-a') a') hg_smooth.continuousOn fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    rw [(hg_deriv x hx).deriv]
    exact hg'_pos x hx
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  let f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    fun z ↦ (z.1 + (g (z.1 0) - z.1 0) • e₀, z.2 + (z.2 0 / g' (z.1 0) - z.2 0) • e₀)
  let U₀ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {z | z.1 0 ∈ Ioo (-a') a'}
  have hsub_U₀ : planarSubgraph n a w ⊆ U₀ := fun z hz ↦ by
    rcases abs_lt.mp hz.1 with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  let p₁ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin n)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
  let p₂ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin n)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
  have hf_smooth : ContDiffOn ℝ ∞ f U₀ := by
    have hmap : MapsTo p₁ U₀ (Ioo (-a') a') := fun _ hz ↦ hz
    have hc_g : ContDiffOn ℝ ∞ (fun z ↦ g (p₁ z)) U₀ := hg_smooth.comp p₁.contDiff.contDiffOn hmap
    have hc_g' : ContDiffOn ℝ ∞ (fun z ↦ g' (p₁ z)) U₀ :=
      hg'_smooth.comp p₁.contDiff.contDiffOn hmap
    have hc_div : ContDiffOn ℝ ∞ (fun z ↦ p₂ z / g' (p₁ z)) U₀ :=
      p₂.contDiff.contDiffOn.div hc_g' fun z hz ↦ (hg'_pos (p₁ z) hz).ne'
    exact (contDiffOn_fst.add ((hc_g.sub p₁.contDiff.contDiffOn).smul contDiffOn_const)).prodMk
      (contDiffOn_snd.add ((hc_div.sub p₂.contDiff.contDiffOn).smul contDiffOn_const))
  have hf_coord : ∀ z, (f z).1 0 = g (z.1 0) ∧ (f z).2 0 = z.2 0 / g' (z.1 0) ∧
      ∀ i : Fin n, i ≠ 0 → (f z).1 i = z.1 i ∧ (f z).2 i = z.2 i := by
    intro z
    refine ⟨?_, ?_, fun i hi ↦ ⟨?_, ?_⟩⟩
    · simp [f, e₀]
    · simp [f, e₀]
    · simp [f, e₀, hi]
    · simp [f, e₀, hi]
  refine ⟨f, TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff.mpr
    ⟨hf_smooth.mono hsub_U₀, ?_, ?_, ?_⟩⟩
  · intro z hz
    have hz0 : z.1 0 ∈ Ioo (-a') a' := hsub_U₀ hz
    obtain ⟨hgz, _⟩ := hg_mem_R (z.1 0) hz0
    have hgz_abs : |g (z.1 0)| < R := abs_lt.mpr ⟨hgz.1, hgz.2⟩
    have hsq_g : g (z.1 0) ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hR])
    have hw_pos_z : 0 < w (z.1 0) := hw_pos (z.1 0) ⟨by linarith [hz0.1], by linarith [hz0.2]⟩
    have hg'_pos_z : 0 < g' (z.1 0) := hg'_pos (z.1 0) hz0
    rw [TauCeti.mem_symplecticCylinder_iff_sq hR, (hf_coord z).1, (hf_coord z).2.1]
    have hdiv_sq : (z.2 0 / g' (z.1 0)) ^ 2 < R ^ 2 - g (z.1 0) ^ 2 := by
      have hy_abs : |z.2 0| < |w (z.1 0)| := by rw [abs_of_pos hw_pos_z]; exact hz.2
      have hy_sq : (z.2 0) ^ 2 < w (z.1 0) ^ 2 := sq_lt_sq.mpr hy_abs
      have hg'_sq : g' (z.1 0) ^ 2 = w (z.1 0) ^ 2 / (R ^ 2 - g (z.1 0) ^ 2) := by
        simp only [g', div_pow, Real.sq_sqrt (by linarith : 0 ≤ R ^ 2 - g (z.1 0) ^ 2)]
      rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hg'_pos_z), hg'_sq,
        mul_div_cancel₀ _ (by linarith : R ^ 2 - g (z.1 0) ^ 2 ≠ 0)]
      exact hy_sq
    linarith
  · intro z₁ hz₁ z₂ hz₂ hfeq
    have hz₁0 : z₁.1 0 ∈ Ioo (-a') a' := hsub_U₀ hz₁
    have hz₂0 : z₂.1 0 ∈ Ioo (-a') a' := hsub_U₀ hz₂
    have heq10 : g (z₁.1 0) = g (z₂.1 0) := by
      rw [← (hf_coord z₁).1, ← (hf_coord z₂).1, hfeq]
    have hx0 : z₁.1 0 = z₂.1 0 := hg_mono.injOn hz₁0 hz₂0 heq10
    have heq20 : z₁.2 0 / g' (z₁.1 0) = z₂.2 0 / g' (z₂.1 0) := by
      rw [← (hf_coord z₁).2.1, ← (hf_coord z₂).2.1, hfeq]
    rw [← hx0] at heq20
    have hy0 : z₁.2 0 = z₂.2 0 :=
      (div_left_inj₀ (hg'_pos (z₁.1 0) hz₁0).ne').mp heq20
    ext i
    · by_cases hi : i = 0
      · subst hi; exact hx0
      · rw [← ((hf_coord z₁).2.2 i hi).1, ← ((hf_coord z₂).2.2 i hi).1, hfeq]
    · by_cases hi : i = 0
      · subst hi; exact hy0
      · rw [← ((hf_coord z₁).2.2 i hi).2, ← ((hf_coord z₂).2.2 i hi).2, hfeq]
  · intro z hz u v
    have hz0 : z.1 0 ∈ Ioo (-a') a' := hsub_U₀ hz
    have hd_g : HasFDerivAt (fun w ↦ g (p₁ w)) ((g' (z.1 0)) • p₁) z :=
      HasDerivAt.comp_hasFDerivAt (h₂ := g) z (hg_deriv (z.1 0) hz0) p₁.hasFDerivAt
    have hd_g'_at : DifferentiableAt ℝ g' (z.1 0) :=
      (hg'_smooth.contDiffAt (isOpen_Ioo.mem_nhds hz0)).differentiableAt (by simp)
    set dgp := deriv g' (z.1 0)
    have hd_g' : HasFDerivAt (fun w ↦ g' (p₁ w)) (dgp • p₁) z :=
      HasDerivAt.comp_hasFDerivAt (h₂ := g') z hd_g'_at.hasDerivAt p₁.hasFDerivAt
    have hg'_ne : g' (z.1 0) ≠ 0 := (hg'_pos (z.1 0) hz0).ne'
    have hp₁z : p₁ z = z.1 0 := rfl
    have hd_inv : HasFDerivAt (fun w ↦ (g' (p₁ w))⁻¹) ((-(dgp / g' (z.1 0) ^ 2)) • p₁) z :=
      (HasDerivAt.comp_hasFDerivAt (h₂ := Inv.inv) z
        (hasDerivAt_inv (hp₁z.symm ▸ hg'_ne)) hd_g').congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by
          simp only [smul_apply, smul_eq_mul, hp₁z]
          ring)
    have hd_div : HasFDerivAt (fun w ↦ p₂ w / g' (p₁ w))
        ((g' (z.1 0))⁻¹ • p₂ - ((z.2 0 * dgp) / g' (z.1 0) ^ 2) • p₁) z := by
      have h : HasFDerivAt (fun w ↦ p₂ w * (g' (p₁ w))⁻¹) _ z := p₂.hasFDerivAt.mul hd_inv
      simp only [div_eq_mul_inv]
      refine h.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      have hp₂z : p₂ z = z.2 0 := rfl
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hp₁z, hp₂z]
      ring
    let c₁ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
      (g' (z.1 0) - 1) • p₁
    let c₂ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
      ((g' (z.1 0))⁻¹ - 1) • p₂ - ((z.2 0 * dgp) / g' (z.1 0) ^ 2) • p₁
    have hd_f₁ : HasFDerivAt (fun w ↦ (f w).1)
        (ContinuousLinearMap.fst ℝ _ _ + c₁.smulRight e₀) z := by
      have hsub1 : HasFDerivAt (fun w ↦ g (p₁ w) - p₁ w) c₁ z := by
        refine (hd_g.sub p₁.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        simp [c₁, sub_mul]
      exact (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.add (hsub1.smul_const e₀)
    have hd_f₂ : HasFDerivAt (fun w ↦ (f w).2)
        (ContinuousLinearMap.snd ℝ _ _ + c₂.smulRight e₀) z := by
      have hsub2 : HasFDerivAt (fun w ↦ p₂ w / g' (p₁ w) - p₂ w) c₂ z := by
        refine (hd_div.sub p₂.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        simp only [c₂, sub_apply, smul_apply, smul_eq_mul]
        ring
      exact (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.add (hsub2.smul_const e₀)
    have hdf : HasFDerivAt f
        ((ContinuousLinearMap.fst ℝ _ _ + c₁.smulRight e₀).prod
          (ContinuousLinearMap.snd ℝ _ _ + c₂.smulRight e₀)) z :=
      hd_f₁.prodMk hd_f₂
    rw [hdf.fderiv]
    simp only [TauCeti.stdSymplecticForm_apply, ContinuousLinearMap.prod_apply,
      add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smulRight_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = 0
    · subst hi
      have hp : ∀ w : EuclideanSpace ℝ (Fin n), EuclideanSpace.proj (0 : Fin n) w = w.ofLp 0 :=
        fun _ ↦ rfl
      simp only [e₀, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        ite_true, c₁, c₂, p₁, p₂, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, hp,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
      field_simp [hg'_ne]
      ring
    · simp [e₀, EuclideanSpace.single, hi]

/-- **Gromov-width upper bound for planar subgraphs:** for every $n \ge 1$, $0 < a < b$, and every
$C^\infty$ positive even profile $w \colon (-b, b) \to (0, \infty)$,
$c_G(\mathrm{planarSubgraph}\; n\; a\; w) \le 2 \int_{-a}^a w(t)\,dt$. -/
theorem gromovWidth_planarSubgraph_le (n : ℕ) [NeZero n]
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {w : ℝ → ℝ} (hw_smooth : ContDiffOn ℝ ∞ w (Ioo (-b) b))
    (hw_pos : ∀ t ∈ Ioo (-b) b, 0 < w t) (hw_even : ∀ t, w (-t) = w t) :
    TauCeti.gromovWidth n (planarSubgraph n a w) ≤
      ENNReal.ofReal (2 * ∫ t in (-a)..a, w t) := by
  set A := 2 * ∫ t in (-a)..a, w t
  rw [TauCeti.gromovWidth_def]
  refine iSup₂_le fun r hr ↦ iSup_le fun ⟨f₀, hf₀⟩ ↦ ?_
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  have hA_nonneg : 0 ≤ A := by
    refine mul_nonneg zero_le_two (intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ ?_)
    exact (hw_pos t ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hab⟩).le
  set R : ℝ := √((A + ε / 2) / Real.pi)
  have hAE_pos : 0 < A + ε / 2 := by linarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hAE_pos Real.pi_pos)
  have hpiR2 : Real.pi * R ^ 2 = A + ε / 2 := by
    simp only [R, Real.sq_sqrt (div_nonneg hAE_pos.le Real.pi_pos.le)]
    field_simp [Real.pi_pos.ne']
  obtain ⟨g, hg⟩ := exists_isSymplecticEmbeddingOn_planarSubgraph_cylinder n ha hab hR_pos
    hw_smooth hw_pos hw_even (by change A < Real.pi * R ^ 2; linarith)
  have hopen_sub : IsOpen (planarSubgraph n a w) :=
    isOpen_planarSubgraph (hw_smooth.continuousOn.mono (Ioo_subset_Ioo (by linarith) hab.le))
  have hcomp := hg.comp (TauCeti.isOpen_symplecticBall n r) hopen_sub hf₀
  have hrR : r ≤ R := TauCeti.gromov_nonSqueezing hr hR_pos hcomp
  have hcap_le : Real.pi * r ^ 2 ≤ A + ε / 2 := by
    rw [← hpiR2]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hrR) Real.pi_pos.le
  linarith

end PlanarSubgraph

end Symplectic
