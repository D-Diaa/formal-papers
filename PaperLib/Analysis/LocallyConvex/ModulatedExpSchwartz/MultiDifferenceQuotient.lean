/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.ModulatedExpSchwartz.ExpSchwartz
public import PaperLib.Analysis.LocallyConvex.ModulatedExpSchwartz.ModulatedSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_2.ModulatedGroup

import PaperLib.Analysis.LocallyConvex.ModulatedExpSchwartz.FrechetQuotient

/-!
# Support Conditions in the Presence of Multiplicity

This module develops multi-element difference operators $P_S = P_{\gamma_1} \circ \cdots \circ
P_{\gamma_N}$ (allowing multiplicity and arbitrary nonzero complex twists) on the exponential
Schwartz space $S_E(G)$ and its kernel-isotypic Fréchet subspaces $S_E(G)(\chi_1)$ of an
$\mathbb{R}_{>0}$-modulated locally compact abelian group $G$.

Using the one-dimensional twisted periodization on `ExpSchwartzMap ℝ ℂ`, the exact-sequence
factorization for compositions of closed linear embeddings on Fréchet spaces, and contraction by
the continuous section $\tau \colon \mathbb{R}_{>0} \to G$, we prove that for every finite nonempty
tuple $S = (\gamma_1, \dots, \gamma_N)$ in $G$ with $|\gamma_k|_G > 1$ (and nonzero twists) and
every character $\chi$, there exists a compact kernel-invariant subset $K_S \subset G$ with
$|K_S|_G \subset (0, 1)$ such that the canonical continuous linear map
$S_{K_S}(G)(\chi_1) \to S_E(G)(\chi_1) / P_S S_E(G)(\chi_1)$ is surjective and hence induces a
linear topological isomorphism
$S_{K_S}(G)(\chi_1) / (S_{K_S}(G)(\chi_1) \cap P_S S_E(G)(\chi_1)) \simeq_L
S_E(G)(\chi_1) / P_S S_E(G)(\chi_1)$. All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.LocallyConvex.ModulatedExpSchwartz.diffOpCLM`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.isotypicDiffOpCLM`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.isotypicEquiv_comp_isotypicDiffOpCLM`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.isClosedEmbedding_isotypicDiffOpCLM`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.quotientEquivIsotypicDiffOpBand`:
  single-element difference operators on $S_E(G)$ and $S_E(G)(\chi_1)$, conjugation to 1D
  difference operators, closed-embedding property, and base-case compact-support isomorphism.
- `PaperLib.LocallyConvex.ModulatedExpSchwartz.multiDiffOpCLM`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.isotypicMultiDiffOpCLM`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.isotypicTupleDiffOpCLM`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.isClosedEmbedding_isotypicMultiDiffOpCLM`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.nontrivial_quotient_isotypicMultiDiffOpCLM`:
  iterated difference operators with multiplicity, closed-embedding property, and nontriviality of
  the quotient for every nonempty tuple.
- `PaperLib.LocallyConvex.ModulatedExpSchwartz.quotientTranslateEquiv`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.inductiveStepCompact`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.inductiveStepSliceEquiv`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.inductiveStep_surjective`:
  left-translation equivariance on quotients, the inductive support-slice topological isomorphism,
  and two-step surjectivity lifting.
- `PaperLib.LocallyConvex.ModulatedExpSchwartz.rawSupportCompact`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.compactSupportQuotientEquiv`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.exists_compact_support_quotient_surjective_list`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.exists_compact_support_quotient_iso_twisted`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.exists_compact_support_quotient_iso`:
  sourcing compactly supported representatives inside $|K_S|_G \subset (0, 1)$ with full
  topological isomorphism of quotients.

## References

- R. Meise and D. Vogt, *Introduction to Functional Analysis*, Oxford Graduate Texts in
  Mathematics **2**, Clarendon Press, Oxford (1997), doi:10.1093/oso/9780198514855.001.0001.
- G. Köthe, *Topological Vector Spaces II*, Grundlehren der mathematischen Wissenschaften **237**,
  Springer-Verlag, New York (1979), doi:10.1007/978-1-4684-9409-9.
- R. Meyer, *On a representation of the idele class group related to primes and zeros of
  L-functions*, Duke Math. J. (2005), doi:10.1215/s0012-7094-04-12734-4.
- L. Schwartz, *Théorie générale des fonctions moyenne-périodiques*, Ann. of Math. (1947),
  doi:10.2307/1969386.
- C. A. Berenstein and B. A. Taylor, *Interpolation problems in $\mathbb{C}^n$ with applications
  to harmonic analysis*, J. Anal. Math. (1980), doi:10.1007/bf03033881.
-/

public section

open Filter Function Set Topology
open scoped Distributions NNReal Pointwise

namespace PaperLib.LocallyConvex

namespace ModulatedExpSchwartz

/-! ### Single-element difference operators $P_\gamma$ -/

section SingleDiffOp

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable (M : ModulatedGroup G)

/-- The twisted difference operator `f ↦ (g ↦ f g - c * f (γ * g))` on `ModulatedExpSchwartz M`.
-/
noncomputable def diffOpCLM (γ : G) (c : ℂ) :
    ModulatedExpSchwartz M →L[ℂ] ModulatedExpSchwartz M :=
  ContinuousLinearMap.id ℂ (ModulatedExpSchwartz M) -
    c • (leftTranslateCLM M γ).symm.toContinuousLinearMap

/-- Pointwise evaluation formula for `diffOpCLM`. -/
@[simp]
theorem diffOpCLM_apply (γ : G) (c : ℂ) (f : ModulatedExpSchwartz M) (g : G) :
    diffOpCLM M γ c f g = f g - c * f (γ * g) := by
  simp [diffOpCLM]

/-- Every difference operator `diffOpCLM M γ c` commutes with left translation. -/
theorem diffOpCLM_comm_leftTranslate (γ a : G) (c : ℂ) (f : ModulatedExpSchwartz M) :
    diffOpCLM M γ c (leftTranslateCLM M a f) = leftTranslateCLM M a (diffOpCLM M γ c f) := by
  ext g
  simp only [diffOpCLM_apply, leftTranslateCLM_apply]
  rw [show a⁻¹ * (γ * g) = γ * (a⁻¹ * g) by rw [mul_left_comm]]

/-- Any two difference operators `diffOpCLM M γ₁ c₁` and `diffOpCLM M γ₂ c₂` commute. -/
theorem diffOpCLM_comm (γ₁ γ₂ : G) (c₁ c₂ : ℂ) (f : ModulatedExpSchwartz M) :
    diffOpCLM M γ₁ c₁ (diffOpCLM M γ₂ c₂ f) = diffOpCLM M γ₂ c₂ (diffOpCLM M γ₁ c₁ f) := by
  ext g
  simp only [diffOpCLM_apply]
  rw [show γ₂ * (γ₁ * g) = γ₁ * (γ₂ * g) by rw [mul_left_comm]]
  ring

/-- `diffOpCLM M γ c` maps `S_K(G)` into `S_{K ∪ γ⁻¹ · K}(G)`. -/
theorem diffOpCLM_mem_supportedInSubmodule (γ : G) (c : ℂ) {K : TopologicalSpace.Compacts G}
    {f : ModulatedExpSchwartz M} (hf : f ∈ supportedInSubmodule M K) :
    diffOpCLM M γ c f ∈ supportedInSubmodule M (K ⊔ M.leftTranslateCompact γ⁻¹ K) := by
  intro g hg
  rw [TopologicalSpace.Compacts.coe_sup, Set.mem_union, not_or] at hg
  have hg1 : f g = 0 := hf g hg.1
  have hg2 : f (γ * g) = 0 := by
    refine hf (γ * g) fun hmem ↦ hg.2 ?_
    rw [SetLike.mem_coe, M.mem_leftTranslateCompact_iff, inv_inv]
    exact hmem
  rw [diffOpCLM_apply, hg1, hg2, mul_zero, sub_zero]

/-- The twisted difference operator `f ↦ (g ↦ f g - c * f (γ * g))` restricted to the
`χ₁`-isotypic Fréchet subspace `isotypicSubmodule M χ₁`. -/
noncomputable def isotypicDiffOpCLM (χ₁ : PontryaginDual M.kerSubgroup) (γ : G) (c : ℂ) :
    isotypicSubmodule M χ₁ →L[ℂ] isotypicSubmodule M χ₁ :=
  ContinuousLinearMap.id ℂ (isotypicSubmodule M χ₁) -
    c • (isotypicTranslateEquiv M χ₁ γ).symm.toContinuousLinearMap

/-- Pointwise evaluation formula for `isotypicDiffOpCLM`. -/
@[simp]
theorem isotypicDiffOpCLM_apply (χ₁ : PontryaginDual M.kerSubgroup) (γ : G) (c : ℂ)
    (f : isotypicSubmodule M χ₁) (g : G) :
    (isotypicDiffOpCLM M χ₁ γ c f : ModulatedExpSchwartz M) g =
      (f : ModulatedExpSchwartz M) g - c * (f : ModulatedExpSchwartz M) (γ * g) := by
  simp [isotypicDiffOpCLM]

/-- Ambient inclusion intertwines `isotypicDiffOpCLM` with `diffOpCLM`. -/
theorem subtypeL_comp_isotypicDiffOpCLM (χ₁ : PontryaginDual M.kerSubgroup) (γ : G) (c : ℂ) :
    (isotypicSubmodule M χ₁).subtypeL.comp (isotypicDiffOpCLM M χ₁ γ c) =
      (diffOpCLM M γ c).comp (isotypicSubmodule M χ₁).subtypeL := by
  ext f g
  simp

/-- `isotypicDiffOpCLM` commutes with `isotypicTranslateEquiv`. -/
theorem isotypicDiffOpCLM_comm_translate (χ₁ : PontryaginDual M.kerSubgroup) (γ a : G) (c : ℂ)
    (f : isotypicSubmodule M χ₁) :
    isotypicDiffOpCLM M χ₁ γ c (isotypicTranslateEquiv M χ₁ a f) =
      isotypicTranslateEquiv M χ₁ a (isotypicDiffOpCLM M χ₁ γ c f) := by
  apply Subtype.ext
  ext g
  simp only [isotypicDiffOpCLM_apply, isotypicTranslateEquiv_apply]
  rw [show a⁻¹ * (γ * g) = γ * (a⁻¹ * g) by rw [mul_left_comm]]

/-- Any two isotypic difference operators commute. -/
theorem isotypicDiffOpCLM_comm (χ₁ : PontryaginDual M.kerSubgroup) (γ₁ γ₂ : G) (c₁ c₂ : ℂ)
    (f : isotypicSubmodule M χ₁) :
    isotypicDiffOpCLM M χ₁ γ₁ c₁ (isotypicDiffOpCLM M χ₁ γ₂ c₂ f) =
      isotypicDiffOpCLM M χ₁ γ₂ c₂ (isotypicDiffOpCLM M χ₁ γ₁ c₁ f) := by
  apply Subtype.ext
  ext g
  simp only [isotypicDiffOpCLM_apply]
  rw [show γ₂ * (γ₁ * g) = γ₁ * (γ₂ * g) by rw [mul_left_comm]]
  ring

/-- `isotypicDiffOpCLM M χ₁ γ c` maps `S_K(G)(χ₁)` into `S_{K ∪ γ⁻¹ · K}(G)(χ₁)`. -/
theorem isotypicDiffOpCLM_mem_supportedInIsotypicSubmodule (χ₁ : PontryaginDual M.kerSubgroup)
    (γ : G) (c : ℂ) {K : TopologicalSpace.Compacts G} {f : isotypicSubmodule M χ₁}
    (hf : f ∈ supportedInIsotypicSubmodule M K χ₁) :
    isotypicDiffOpCLM M χ₁ γ c f ∈
      supportedInIsotypicSubmodule M (K ⊔ M.leftTranslateCompact γ⁻¹ K) χ₁ := by
  intro g hg
  rw [TopologicalSpace.Compacts.coe_sup, Set.mem_union, not_or] at hg
  have hg1 : (f : ModulatedExpSchwartz M) g = 0 := hf g hg.1
  have hg2 : (f : ModulatedExpSchwartz M) (γ * g) = 0 := by
    refine hf (γ * g) fun hmem ↦ hg.2 ?_
    rw [SetLike.mem_coe, M.mem_leftTranslateCompact_iff, inv_inv]
    exact hmem
  rw [isotypicDiffOpCLM_apply, hg1, hg2, mul_zero, sub_zero]

/-- Under `isotypicEquiv M χ₁`, `isotypicDiffOpCLM M χ₁ γ c` conjugates to the 1D difference
operator `ExpSchwartzMap.diffOpCLM (M.logNorm γ) (c * (χ₁ (M.kerPart γ) : ℂ))`. -/
theorem isotypicEquiv_comp_isotypicDiffOpCLM (χ₁ : PontryaginDual M.kerSubgroup) (γ : G) (c : ℂ) :
    (isotypicEquiv M χ₁).toContinuousLinearMap.comp (isotypicDiffOpCLM M χ₁ γ c) =
      (ExpSchwartzMap.diffOpCLM (M.logNorm γ) (c * (χ₁ (M.kerPart γ) : ℂ))).comp
        (isotypicEquiv M χ₁).toContinuousLinearMap := by
  ext f x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    isotypicEquiv_apply, isotypicDiffOpCLM_apply, ExpSchwartzMap.diffOpCLM_apply]
  have hγ : γ * M.expSec x = (M.kerPart γ : G) * M.expSec (x + M.logNorm γ) := by
    calc
      γ * M.expSec x = ((M.kerPart γ : G) * M.expSec (M.logNorm γ)) * M.expSec x := by
        rw [M.kerPart_mul_expSec γ]
      _ = (M.kerPart γ : G) * (M.expSec (M.logNorm γ) * M.expSec x) := by rw [mul_assoc]
      _ = (M.kerPart γ : G) * M.expSec (M.logNorm γ + x) := by rw [← M.expSec_add]
      _ = (M.kerPart γ : G) * M.expSec (x + M.logNorm γ) := by rw [add_comm]
  rw [hγ, f.2 (M.kerPart γ) (M.expSec (x + M.logNorm γ))]
  ring

omit [IsTopologicalGroup G] [T2Space G] in
private theorem twist_mul_char_ne_zero (χ₁ : PontryaginDual M.kerSubgroup) (γ : G) {c : ℂ}
    (hc : c ≠ 0) : c * (χ₁ (M.kerPart γ) : ℂ) ≠ 0 :=
  mul_ne_zero hc (Circle.coe_ne_zero _)

/-- When `1 < M.normReal γ` and `c ≠ 0`, `isotypicDiffOpCLM M χ₁ γ c` is injective. -/
theorem isotypicDiffOpCLM_injective (χ₁ : PontryaginDual M.kerSubgroup) {γ : G}
    (hγ : 1 < M.normReal γ) {c : ℂ} (hc : c ≠ 0) :
    Injective (isotypicDiffOpCLM M χ₁ γ c) := by
  intro f₁ f₂ hEq
  apply (isotypicEquiv M χ₁).injective
  apply ExpSchwartzMap.diffOpCLM_injective ((M.logNorm_pos_iff γ).mpr hγ)
    (twist_mul_char_ne_zero M χ₁ γ hc)
  have h1 := DFunLike.congr_fun (isotypicEquiv_comp_isotypicDiffOpCLM M χ₁ γ c) f₁
  have h2 := DFunLike.congr_fun (isotypicEquiv_comp_isotypicDiffOpCLM M χ₁ γ c) f₂
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1 h2
  rw [← h1, ← h2, hEq]

/-- The image of `isotypicDiffOpCLM M χ₁ γ c` equals the preimage under `isotypicEquiv M χ₁` of
the range of the conjugated 1D difference operator. -/
theorem mem_range_isotypicDiffOpCLM_iff (χ₁ : PontryaginDual M.kerSubgroup) (γ : G) (c : ℂ)
    (f : isotypicSubmodule M χ₁) :
    f ∈ LinearMap.range (isotypicDiffOpCLM M χ₁ γ c).toLinearMap ↔
      isotypicEquiv M χ₁ f ∈
        LinearMap.range
          (ExpSchwartzMap.diffOpCLM (M.logNorm γ) (c * (χ₁ (M.kerPart γ) : ℂ))).toLinearMap := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨isotypicEquiv M χ₁ u, ?_⟩
    have h := DFunLike.congr_fun (isotypicEquiv_comp_isotypicDiffOpCLM M χ₁ γ c) u
    change isotypicEquiv M χ₁ (isotypicDiffOpCLM M χ₁ γ c u) =
        (ExpSchwartzMap.diffOpCLM (M.logNorm γ) (c * (χ₁ (M.kerPart γ) : ℂ)))
          (isotypicEquiv M χ₁ u) at h
    exact h.symm
  · rintro ⟨φ, hφ⟩
    refine ⟨(isotypicEquiv M χ₁).symm φ, ?_⟩
    apply (isotypicEquiv M χ₁).injective
    have h := DFunLike.congr_fun (isotypicEquiv_comp_isotypicDiffOpCLM M χ₁ γ c)
      ((isotypicEquiv M χ₁).symm φ)
    change isotypicEquiv M χ₁ (isotypicDiffOpCLM M χ₁ γ c ((isotypicEquiv M χ₁).symm φ)) =
        (ExpSchwartzMap.diffOpCLM (M.logNorm γ) (c * (χ₁ (M.kerPart γ) : ℂ)))
          ((isotypicEquiv M χ₁) ((isotypicEquiv M χ₁).symm φ)) at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    have hφ' : (ExpSchwartzMap.diffOpCLM (M.logNorm γ) (c * (χ₁ (M.kerPart γ) : ℂ))) φ =
        isotypicEquiv M χ₁ f := hφ
    change isotypicEquiv M χ₁ (isotypicDiffOpCLM M χ₁ γ c ((isotypicEquiv M χ₁).symm φ)) =
      isotypicEquiv M χ₁ f
    exact h.trans hφ'

/-- When `1 < M.normReal γ` and `c ≠ 0`, the range of `isotypicDiffOpCLM M χ₁ γ c` is closed in
`isotypicSubmodule M χ₁`. -/
theorem isClosed_range_isotypicDiffOpCLM (χ₁ : PontryaginDual M.kerSubgroup) {γ : G}
    (hγ : 1 < M.normReal γ) {c : ℂ} (hc : c ≠ 0) :
    IsClosed (LinearMap.range (isotypicDiffOpCLM M χ₁ γ c).toLinearMap :
      Set (isotypicSubmodule M χ₁)) := by
  have heq : (LinearMap.range (isotypicDiffOpCLM M χ₁ γ c).toLinearMap :
        Set (isotypicSubmodule M χ₁)) =
      (isotypicEquiv M χ₁) ⁻¹'
        (LinearMap.range
          (ExpSchwartzMap.diffOpCLM (M.logNorm γ) (c * (χ₁ (M.kerPart γ) : ℂ))).toLinearMap :
          Set (ExpSchwartzMap ℝ ℂ)) := by
    ext f
    exact mem_range_isotypicDiffOpCLM_iff M χ₁ γ c f
  rw [heq]
  exact (ExpSchwartzMap.isClosed_range_diffOpCLM ((M.logNorm_pos_iff γ).mpr hγ)
    (twist_mul_char_ne_zero M χ₁ γ hc)).preimage (isotypicEquiv M χ₁).continuous

/-- When `1 < M.normReal γ` and `c ≠ 0`, `isotypicDiffOpCLM M χ₁ γ c` is a closed topological
embedding of Fréchet spaces. -/
theorem isClosedEmbedding_isotypicDiffOpCLM (χ₁ : PontryaginDual M.kerSubgroup) {γ : G}
    (hγ : 1 < M.normReal γ) {c : ℂ} (hc : c ≠ 0) :
    IsClosedEmbedding (isotypicDiffOpCLM M χ₁ γ c) :=
  isClosedEmbedding_of_injective_isClosed_range
    (isotypicDiffOpCLM M χ₁ γ c)
    (isotypicDiffOpCLM_injective M χ₁ hγ hc)
    (isClosed_range_isotypicDiffOpCLM M χ₁ hγ hc)

/-- For `1 < M.normReal γ`, `c ≠ 0`, and `M.logNorm γ / 2 < b'`, every function in
`isotypicSubmodule M χ₁` differs from a function supported in the compact logarithmic band
`M.bandCompact (-b') b'` by an element of the range of `isotypicDiffOpCLM M χ₁ γ c`. -/
theorem exists_supportedInIsotypic_sub_mem_range_isotypicDiffOpCLM
    (χ₁ : PontryaginDual M.kerSubgroup) {γ : G} (hγ : 1 < M.normReal γ) {c : ℂ} (hc : c ≠ 0)
    {b' : ℝ} (hb' : M.logNorm γ / 2 < b') (f : isotypicSubmodule M χ₁) :
    ∃ g : supportedInIsotypicSubmodule M (M.bandCompact (-b') b') χ₁,
      f - supportedInIsotypicInclCLM M (M.bandCompact (-b') b') χ₁ g ∈
        LinearMap.range (isotypicDiffOpCLM M χ₁ γ c).toLinearMap := by
  have hb : 0 < M.logNorm γ := (M.logNorm_pos_iff γ).mpr hγ
  have hω : c * (χ₁ (M.kerPart γ) : ℂ) ≠ 0 := twist_mul_char_ne_zero M χ₁ γ hc
  obtain ⟨ψ, hψ⟩ := ExpSchwartzMap.exists_supportedIn_sub_mem_range_diffOpCLM hb hb' hω
    (isotypicEquiv M χ₁ f)
  let K : TopologicalSpace.Compacts G := M.bandCompact (-b') b'
  have hK : M.IsKerInvariant (K : Set G) := M.isKerInvariant_bandCompact (-b') b'
  have hband : M.logNormBand K = ⟨Set.Icc (-b') b', isCompact_Icc⟩ :=
    M.logNormBand_bandCompact (-b') b'
  let ψK : 𝓓^{⊤}_{M.logNormBand K}(ℝ, ℂ) :=
    { toFun := ψ
      contDiff' := ψ.contDiff'
      zero_on_compl' := fun x hx ↦ ψ.zero_on_compl (by rwa [← hband]) }
  let g : supportedInIsotypicSubmodule M K χ₁ := (supportedInIsotypicEquiv M hK χ₁).symm ψK
  refine ⟨g, (mem_range_isotypicDiffOpCLM_iff M χ₁ γ c _).mpr ?_⟩
  have hEq : isotypicEquiv M χ₁ (supportedInIsotypicInclCLM M K χ₁ g) =
      ExpSchwartzMap.ofSupportedInCLM ℂ ⟨Set.Icc (-b') b', isCompact_Icc⟩ ψ := by
    have hcomp := DFunLike.congr_fun (ofSupportedInCLM_comp_supportedInIsotypicEquiv M hK χ₁) g
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, g,
      ContinuousLinearEquiv.apply_symm_apply] at hcomp
    ext x
    rw [← hcomp, ExpSchwartzMap.ofSupportedInCLM_apply, ExpSchwartzMap.ofSupportedInCLM_apply]
    rfl
  rw [map_sub, hEq]
  exact hψ

/-- Base-case surjectivity: for `1 < M.normReal γ`, `c ≠ 0`, and `M.logNorm γ / 2 < b'`, the
canonical map `S_{M.bandCompact (-b') b'}(G)(χ₁) → S_E(G)(χ₁) / P_γ S_E(G)(χ₁)` is surjective. -/
theorem surjective_mkQ_isotypicDiffOpCLM_bandCompact (χ₁ : PontryaginDual M.kerSubgroup) {γ : G}
    (hγ : 1 < M.normReal γ) {c : ℂ} (hc : c ≠ 0) {b' : ℝ} (hb' : M.logNorm γ / 2 < b') :
    Surjective ((LinearMap.range (isotypicDiffOpCLM M χ₁ γ c).toLinearMap).mkQ.comp
      (supportedInIsotypicInclCLM M (M.bandCompact (-b') b') χ₁).toLinearMap) := by
  intro q
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨g, hg⟩ := exists_supportedInIsotypic_sub_mem_range_isotypicDiffOpCLM M χ₁ hγ hc hb' f
  refine ⟨g, ?_⟩
  change Submodule.Quotient.mk (supportedInIsotypicInclCLM M (M.bandCompact (-b') b') χ₁ g) =
    Submodule.Quotient.mk f
  rw [Submodule.Quotient.eq]
  simpa using (LinearMap.range (isotypicDiffOpCLM M χ₁ γ c).toLinearMap).neg_mem hg

/-- Base-case linear topological isomorphism identifying the quotient of
`S_{M.bandCompact (-b') b'}(G)(χ₁)` modulo `S_{M.bandCompact (-b') b'}(G)(χ₁) ∩ P_γ S_E(G)(χ₁)`
with `S_E(G)(χ₁) / P_γ S_E(G)(χ₁)`. -/
noncomputable def quotientEquivIsotypicDiffOpBand (χ₁ : PontryaginDual M.kerSubgroup) {γ : G}
    (hγ : 1 < M.normReal γ) {c : ℂ} (hc : c ≠ 0) {b' : ℝ} (hb' : M.logNorm γ / 2 < b') :
    (supportedInIsotypicSubmodule M (M.bandCompact (-b') b') χ₁ ⧸
      (LinearMap.range (isotypicDiffOpCLM M χ₁ γ c).toLinearMap).comap
        (supportedInIsotypicInclCLM M (M.bandCompact (-b') b') χ₁).toLinearMap) ≃L[ℂ]
      (isotypicSubmodule M χ₁ ⧸ LinearMap.range (isotypicDiffOpCLM M χ₁ γ c).toLinearMap) :=
  quotientEquivOfSurjective
    (supportedInIsotypicInclCLM M (M.bandCompact (-b') b') χ₁)
    (isClosed_range_isotypicDiffOpCLM M χ₁ hγ hc)
    (surjective_mkQ_isotypicDiffOpCLM_bandCompact M χ₁ hγ hc hb')

/-- Evaluation of `quotientEquivIsotypicDiffOpBand` on quotient representatives. -/
@[simp]
theorem quotientEquivIsotypicDiffOpBand_apply_mk (χ₁ : PontryaginDual M.kerSubgroup) {γ : G}
    (hγ : 1 < M.normReal γ) {c : ℂ} (hc : c ≠ 0) {b' : ℝ} (hb' : M.logNorm γ / 2 < b')
    (g : supportedInIsotypicSubmodule M (M.bandCompact (-b') b') χ₁) :
    quotientEquivIsotypicDiffOpBand M χ₁ hγ hc hb' (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk (supportedInIsotypicInclCLM M (M.bandCompact (-b') b') χ₁ g) := by
  simp only [quotientEquivIsotypicDiffOpBand, quotientEquivOfSurjective_apply_mk]

end SingleDiffOp

/-! ### Multi-element difference operators $P_S$ with multiplicity -/

section MultiDiffOp

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable (M : ModulatedGroup G)

/-- The iterated difference operator $P_S = P_{\gamma_1, c_1} \circ \cdots \circ P_{\gamma_N, c_N}$
on `ModulatedExpSchwartz M` associated with a list of pairs `(γ, c) : G × ℂ`. -/
noncomputable def multiDiffOpCLM :
    List (G × ℂ) → (ModulatedExpSchwartz M →L[ℂ] ModulatedExpSchwartz M)
  | [] => ContinuousLinearMap.id ℂ (ModulatedExpSchwartz M)
  | (γ, c) :: S => (diffOpCLM M γ c).comp (multiDiffOpCLM S)

@[simp]
theorem multiDiffOpCLM_nil :
    multiDiffOpCLM M [] = ContinuousLinearMap.id ℂ (ModulatedExpSchwartz M) := by rfl

@[simp]
theorem multiDiffOpCLM_cons (γ : G) (c : ℂ) (S : List (G × ℂ)) :
    multiDiffOpCLM M ((γ, c) :: S) = (diffOpCLM M γ c).comp (multiDiffOpCLM M S) := by rfl

/-- The iterated difference operator $P_S = P_{\gamma_1, c_1} \circ \cdots \circ P_{\gamma_N, c_N}$
restricted to the `χ₁`-isotypic subspace `isotypicSubmodule M χ₁`. -/
noncomputable def isotypicMultiDiffOpCLM (χ₁ : PontryaginDual M.kerSubgroup) :
    List (G × ℂ) → (isotypicSubmodule M χ₁ →L[ℂ] isotypicSubmodule M χ₁)
  | [] => ContinuousLinearMap.id ℂ (isotypicSubmodule M χ₁)
  | (γ, c) :: S => (isotypicDiffOpCLM M χ₁ γ c).comp (isotypicMultiDiffOpCLM χ₁ S)

@[simp]
theorem isotypicMultiDiffOpCLM_nil (χ₁ : PontryaginDual M.kerSubgroup) :
    isotypicMultiDiffOpCLM M χ₁ [] = ContinuousLinearMap.id ℂ (isotypicSubmodule M χ₁) := by rfl

@[simp]
theorem isotypicMultiDiffOpCLM_cons (χ₁ : PontryaginDual M.kerSubgroup) (γ : G) (c : ℂ)
    (S : List (G × ℂ)) :
    isotypicMultiDiffOpCLM M χ₁ ((γ, c) :: S) =
      (isotypicDiffOpCLM M χ₁ γ c).comp (isotypicMultiDiffOpCLM M χ₁ S) := by rfl

/-- The untwisted iterated difference operator $P_S = \prod_{k=1}^N P_{\gamma_k}$ on
`isotypicSubmodule M χ₁` for an `N`-tuple `γ : Fin N → G`. -/
@[expose]
noncomputable def isotypicTupleDiffOpCLM (χ₁ : PontryaginDual M.kerSubgroup) {N : ℕ}
    (γ : Fin N → G) : isotypicSubmodule M χ₁ →L[ℂ] isotypicSubmodule M χ₁ :=
  isotypicMultiDiffOpCLM M χ₁ (List.ofFn fun k ↦ (γ k, (1 : ℂ)))

/-- Defining equation for `isotypicTupleDiffOpCLM` in terms of `isotypicMultiDiffOpCLM`. -/
theorem isotypicTupleDiffOpCLM_eq (χ₁ : PontryaginDual M.kerSubgroup) {N : ℕ}
    (γ : Fin N → G) :
    isotypicTupleDiffOpCLM M χ₁ γ =
      isotypicMultiDiffOpCLM M χ₁ (List.ofFn fun k ↦ (γ k, (1 : ℂ))) := by rfl

/-- `isotypicMultiDiffOpCLM` commutes with left translation `isotypicTranslateEquiv M χ₁ a`. -/
theorem isotypicMultiDiffOpCLM_comm_translate (χ₁ : PontryaginDual M.kerSubgroup)
    (S : List (G × ℂ)) (a : G) (f : isotypicSubmodule M χ₁) :
    isotypicMultiDiffOpCLM M χ₁ S (isotypicTranslateEquiv M χ₁ a f) =
      isotypicTranslateEquiv M χ₁ a (isotypicMultiDiffOpCLM M χ₁ S f) := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    rcases p with ⟨γ, c⟩
    simp only [isotypicMultiDiffOpCLM_cons, ContinuousLinearMap.comp_apply]
    rw [ih, isotypicDiffOpCLM_comm_translate]

/-- If every factor `(γ, c) ∈ S` satisfies `1 < M.normReal γ` and `c ≠ 0`, then
`isotypicMultiDiffOpCLM M χ₁ S` is a closed topological embedding. -/
theorem isClosedEmbedding_isotypicMultiDiffOpCLM (χ₁ : PontryaginDual M.kerSubgroup)
    {S : List (G × ℂ)} (hS : ∀ p ∈ S, 1 < M.normReal p.1 ∧ p.2 ≠ 0) :
    IsClosedEmbedding (isotypicMultiDiffOpCLM M χ₁ S) := by
  induction S with
  | nil => exact IsClosedEmbedding.id
  | cons p S ih =>
    rcases p with ⟨γ, c⟩
    have hp : 1 < M.normReal γ ∧ c ≠ 0 := hS (γ, c) (by simp)
    have htail : ∀ q ∈ S, 1 < M.normReal q.1 ∧ q.2 ≠ 0 := fun q hq ↦ hS q (by simp [hq])
    rw [isotypicMultiDiffOpCLM_cons]
    exact (isClosedEmbedding_isotypicDiffOpCLM M χ₁ hp.1 hp.2).comp (ih htail)

/-- If every factor `(γ, c) ∈ S` satisfies `1 < M.normReal γ` and `c ≠ 0`, then the range of
`isotypicMultiDiffOpCLM M χ₁ S` is closed in `isotypicSubmodule M χ₁`. -/
theorem isClosed_range_isotypicMultiDiffOpCLM (χ₁ : PontryaginDual M.kerSubgroup)
    {S : List (G × ℂ)} (hS : ∀ p ∈ S, 1 < M.normReal p.1 ∧ p.2 ≠ 0) :
    IsClosed (LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap :
      Set (isotypicSubmodule M χ₁)) :=
  isClosed_range_of_isClosedEmbedding (isClosedEmbedding_isotypicMultiDiffOpCLM M χ₁ hS)

/-- For every nonempty list `S` whose elements satisfy `1 < M.normReal p.1` and `p.2 ≠ 0`, the
quotient `S_E(G)(χ₁) / P_S S_E(G)(χ₁)` is nontrivial. -/
theorem nontrivial_quotient_isotypicMultiDiffOpCLM (χ₁ : PontryaginDual M.kerSubgroup)
    {S : List (G × ℂ)} (hne : S ≠ []) (hS : ∀ p ∈ S, 1 < M.normReal p.1 ∧ p.2 ≠ 0) :
    Nontrivial (isotypicSubmodule M χ₁ ⧸
      LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap) := by
  cases S with
  | nil => exact (hne rfl).elim
  | cons p S' =>
    rcases p with ⟨γ, c⟩
    have hp : 1 < M.normReal γ ∧ c ≠ 0 := hS (γ, c) (by simp)
    have hb : 0 < M.logNorm γ := (M.logNorm_pos_iff γ).mpr hp.1
    have hω : c * (χ₁ (M.kerPart γ) : ℂ) ≠ 0 := twist_mul_char_ne_zero M χ₁ γ hp.2
    obtain ⟨φ, hφ⟩ := ExpSchwartzMap.exists_periodize_ne_zero hb hω
    let f : isotypicSubmodule M χ₁ := (isotypicEquiv M χ₁).symm φ
    refine ⟨⟨Submodule.Quotient.mk f, 0, fun hzero ↦ ?_⟩⟩
    rw [Submodule.Quotient.mk_eq_zero] at hzero
    have hf1 : f ∈ LinearMap.range (isotypicDiffOpCLM M χ₁ γ c).toLinearMap :=
      range_comp_le_range (isotypicDiffOpCLM M χ₁ γ c)
        (isotypicMultiDiffOpCLM M χ₁ S') hzero
    have hφmem := (mem_range_isotypicDiffOpCLM_iff M χ₁ γ c f).mp hf1
    simp only [f, ContinuousLinearEquiv.apply_symm_apply] at hφmem
    exact hφ ((ExpSchwartzMap.mem_range_diffOpCLM_iff hb hω φ).mp hφmem 0)

end MultiDiffOp

/-! ### Support monotonicity, translation equivariance, and inductive step -/

section InductiveStep

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable (M : ModulatedGroup G)

/-- Enlarging the compact support `K₁ ≤ K₂` preserves surjectivity onto any quotient of
`isotypicSubmodule M χ₁`. -/
theorem surjective_mkQ_supportedInIsotypic_mono (χ₁ : PontryaginDual M.kerSubgroup)
    {N : Submodule ℂ (isotypicSubmodule M χ₁)} {K₁ K₂ : TopologicalSpace.Compacts G}
    (hK : K₁ ≤ K₂)
    (hsurj : Surjective (N.mkQ.comp (supportedInIsotypicInclCLM M K₁ χ₁).toLinearMap)) :
    Surjective (N.mkQ.comp (supportedInIsotypicInclCLM M K₂ χ₁).toLinearMap) := by
  intro q
  obtain ⟨g, rfl⟩ := hsurj q
  exact ⟨supportedInIsotypicMonoCLM M hK χ₁ g, by simp⟩

/-- Left translation by `a : G` preserves `LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S)`. -/
theorem mem_range_isotypicMultiDiffOpCLM_translate_iff (χ₁ : PontryaginDual M.kerSubgroup)
    (S : List (G × ℂ)) (a : G) (f : isotypicSubmodule M χ₁) :
    isotypicTranslateEquiv M χ₁ a f ∈
        LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap ↔
      f ∈ LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(isotypicTranslateEquiv M χ₁ a).symm u, ?_⟩
    apply (isotypicTranslateEquiv M χ₁ a).injective
    rw [ContinuousLinearMap.coe_coe, ← isotypicMultiDiffOpCLM_comm_translate,
      ContinuousLinearEquiv.apply_symm_apply]
    exact hu
  · rintro ⟨u, rfl⟩
    exact ⟨isotypicTranslateEquiv M χ₁ a u, isotypicMultiDiffOpCLM_comm_translate M χ₁ S a u⟩

private noncomputable def quotientTranslateMap (χ₁ : PontryaginDual M.kerSubgroup)
    (S : List (G × ℂ)) (a : G) :
    (isotypicSubmodule M χ₁ ⧸ LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap) →L[ℂ]
      (isotypicSubmodule M χ₁ ⧸ LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap) :=
  let R : Submodule ℂ (isotypicSubmodule M χ₁) :=
    LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap
  R.liftQL (R.mkQL.comp (isotypicTranslateEquiv M χ₁ a).toContinuousLinearMap) fun f hf ↦ by
    change R.mkQ (isotypicTranslateEquiv M χ₁ a f) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (mem_range_isotypicMultiDiffOpCLM_translate_iff M χ₁ S a f).mpr hf

private theorem quotientTranslateMap_injective (χ₁ : PontryaginDual M.kerSubgroup)
    (S : List (G × ℂ)) (a : G) :
    Injective (quotientTranslateMap M χ₁ S a) := by
  let R : Submodule ℂ (isotypicSubmodule M χ₁) :=
    LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap
  intro q₁ q₂ hq
  obtain ⟨f₁, rfl⟩ := Submodule.Quotient.mk_surjective R q₁
  obtain ⟨f₂, rfl⟩ := Submodule.Quotient.mk_surjective R q₂
  change Submodule.Quotient.mk (isotypicTranslateEquiv M χ₁ a f₁) =
    Submodule.Quotient.mk (isotypicTranslateEquiv M χ₁ a f₂) at hq
  rw [Submodule.Quotient.eq] at hq ⊢
  rw [← map_sub] at hq
  exact (mem_range_isotypicMultiDiffOpCLM_translate_iff M χ₁ S a (f₁ - f₂)).mp hq

private theorem quotientTranslateMap_surjective (χ₁ : PontryaginDual M.kerSubgroup)
    (S : List (G × ℂ)) (a : G) :
    Surjective (quotientTranslateMap M χ₁ S a) := by
  let R : Submodule ℂ (isotypicSubmodule M χ₁) :=
    LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap
  intro q
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective R q
  refine ⟨Submodule.Quotient.mk ((isotypicTranslateEquiv M χ₁ a).symm f), ?_⟩
  change Submodule.Quotient.mk
    (isotypicTranslateEquiv M χ₁ a ((isotypicTranslateEquiv M χ₁ a).symm f)) = _
  simp

/-- Left translation by `a : G` descends to a continuous linear automorphism of the quotient
`S_E(G)(χ₁) / P_S S_E(G)(χ₁)`. -/
noncomputable def quotientTranslateEquiv (χ₁ : PontryaginDual M.kerSubgroup)
    {S : List (G × ℂ)} (hS : ∀ p ∈ S, 1 < M.normReal p.1 ∧ p.2 ≠ 0) (a : G) :
    (isotypicSubmodule M χ₁ ⧸ LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap) ≃L[ℂ]
      (isotypicSubmodule M χ₁ ⧸ LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap) :=
  quotientEquivOfBijective
    (isClosed_range_isotypicMultiDiffOpCLM M χ₁ hS)
    (quotientTranslateMap M χ₁ S a)
    ⟨quotientTranslateMap_injective M χ₁ S a, quotientTranslateMap_surjective M χ₁ S a⟩

@[simp]
theorem quotientTranslateEquiv_apply_mk (χ₁ : PontryaginDual M.kerSubgroup)
    {S : List (G × ℂ)} (hS : ∀ p ∈ S, 1 < M.normReal p.1 ∧ p.2 ≠ 0) (a : G)
    (f : isotypicSubmodule M χ₁) :
    quotientTranslateEquiv M χ₁ hS a (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (isotypicTranslateEquiv M χ₁ a f) := by
  simp [quotientTranslateEquiv, quotientTranslateMap]

/-- Left translation of the compact support `K ↦ a · K` preserves surjectivity of
`S_K(G)(χ₁) → S_E(G)(χ₁) / P_S S_E(G)(χ₁)`. -/
theorem surjective_mkQ_supportedInIsotypic_leftTranslate (χ₁ : PontryaginDual M.kerSubgroup)
    (S : List (G × ℂ)) (a : G) {K : TopologicalSpace.Compacts G}
    (hsurj : Surjective
      ((LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap).mkQ.comp
        (supportedInIsotypicInclCLM M K χ₁).toLinearMap)) :
    Surjective
      ((LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap).mkQ.comp
        (supportedInIsotypicInclCLM M (M.leftTranslateCompact a K) χ₁).toLinearMap) := by
  intro q
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨g, hg⟩ := hsurj (Submodule.Quotient.mk ((isotypicTranslateEquiv M χ₁ a).symm f))
  refine ⟨supportedInIsotypicTranslateEquiv M K χ₁ a g, ?_⟩
  simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
    Submodule.mkQ_apply, supportedInIsotypicInclCLM_apply,
    supportedInIsotypicTranslateEquiv_apply] at hg ⊢
  rw [Submodule.Quotient.eq] at hg ⊢
  have htr := (mem_range_isotypicMultiDiffOpCLM_translate_iff M χ₁ S a _).mpr hg
  simpa only [map_sub, ContinuousLinearEquiv.apply_symm_apply] using htr

/-- The compact support set
`(K₁ ∪ γ₁⁻¹ · K₁) ∪ M.bandCompact (-(M.logNorm γ₁ + 1)) (M.logNorm γ₁ + 1)`
used in the inductive step from `S₁` to `(γ₁, c₁) :: S₁`. -/
@[expose]
noncomputable def inductiveStepCompact (γ₁ : G) (K₁ : TopologicalSpace.Compacts G) :
    TopologicalSpace.Compacts G :=
  (K₁ ⊔ M.leftTranslateCompact γ₁⁻¹ K₁) ⊔
    M.bandCompact (-(M.logNorm γ₁ + 1)) (M.logNorm γ₁ + 1)

omit [T2Space G] in
/-- Defining formula for `inductiveStepCompact`. -/
theorem inductiveStepCompact_eq (γ₁ : G) (K₁ : TopologicalSpace.Compacts G) :
    inductiveStepCompact M γ₁ K₁ =
      (K₁ ⊔ M.leftTranslateCompact γ₁⁻¹ K₁) ⊔
        M.bandCompact (-(M.logNorm γ₁ + 1)) (M.logNorm γ₁ + 1) := by rfl

omit [T2Space G] in
/-- `inductiveStepCompact M γ₁ K₁` is kernel-invariant whenever `K₁` is kernel-invariant. -/
theorem isKerInvariant_inductiveStepCompact (γ₁ : G) {K₁ : TopologicalSpace.Compacts G}
    (hK₁ : M.IsKerInvariant (K₁ : Set G)) :
    M.IsKerInvariant (inductiveStepCompact M γ₁ K₁ : Set G) :=
  M.isKerInvariant_sup
    (M.isKerInvariant_sup hK₁ (M.isKerInvariant_leftTranslateCompact γ₁⁻¹ hK₁))
    (M.isKerInvariant_bandCompact _ _)

/-- In the inductive step from `S₁` to `(γ₁, c₁) :: S₁`, every element `P_{γ₁} f` admits a compactly
supported representative in `inductiveStepCompact M γ₁ K₁` modulo `P_S S_E(G)(χ₁)`. -/
theorem inductiveStep_lift (χ₁ : PontryaginDual M.kerSubgroup) (γ₁ : G) (c₁ : ℂ)
    (S₁ : List (G × ℂ)) {K₁ : TopologicalSpace.Compacts G}
    (hsurj₁ : Surjective
      ((LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S₁).toLinearMap).mkQ.comp
        (supportedInIsotypicInclCLM M K₁ χ₁).toLinearMap))
    (f : isotypicSubmodule M χ₁) :
    ∃ g : supportedInIsotypicSubmodule M (inductiveStepCompact M γ₁ K₁) χ₁,
      isotypicDiffOpCLM M χ₁ γ₁ c₁ f -
          supportedInIsotypicInclCLM M (inductiveStepCompact M γ₁ K₁) χ₁ g ∈
        LinearMap.range
          ((isotypicDiffOpCLM M χ₁ γ₁ c₁).toLinearMap.comp
            (isotypicMultiDiffOpCLM M χ₁ S₁).toLinearMap) := by
  obtain ⟨u, hu⟩ := hsurj₁ (Submodule.Quotient.mk f)
  simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
    Submodule.mkQ_apply, supportedInIsotypicInclCLM_apply] at hu
  rw [Submodule.Quotient.eq] at hu
  have hdiff : f - (u : isotypicSubmodule M χ₁) ∈
      LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S₁).toLinearMap := by
    simpa using (LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S₁).toLinearMap).neg_mem hu
  obtain ⟨v, hv⟩ := hdiff
  have hmem₁ : isotypicDiffOpCLM M χ₁ γ₁ c₁ (u : isotypicSubmodule M χ₁) ∈
      supportedInIsotypicSubmodule M (K₁ ⊔ M.leftTranslateCompact γ₁⁻¹ K₁) χ₁ :=
    isotypicDiffOpCLM_mem_supportedInIsotypicSubmodule M χ₁ γ₁ c₁ u.2
  have hmem : isotypicDiffOpCLM M χ₁ γ₁ c₁ (u : isotypicSubmodule M χ₁) ∈
      supportedInIsotypicSubmodule M (inductiveStepCompact M γ₁ K₁) χ₁ := by
    intro g hg
    exact hmem₁ g fun hsub ↦ hg (le_sup_left (a := K₁ ⊔ M.leftTranslateCompact γ₁⁻¹ K₁) hsub)
  refine ⟨⟨isotypicDiffOpCLM M χ₁ γ₁ c₁ (u : isotypicSubmodule M χ₁), hmem⟩, v, ?_⟩
  simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
    supportedInIsotypicInclCLM_apply]
  have hv' : isotypicMultiDiffOpCLM M χ₁ S₁ v = f - (u : isotypicSubmodule M χ₁) := hv
  rw [hv', map_sub]

/-- The inductive support-slice linear topological isomorphism
`(S_{K'}(G)(χ₁) ∩ P_{γ₁} S_E(G)(χ₁)) / (S_{K'}(G)(χ₁) ∩ P_S S_E(G)(χ₁)) ≃L[ℂ]
S_E(G)(χ₁) / P_{S₁} S_E(G)(χ₁)` for `K' = inductiveStepCompact M γ₁ K₁`. -/
noncomputable def inductiveStepSliceEquiv (χ₁ : PontryaginDual M.kerSubgroup) {γ₁ : G}
    (hγ₁ : 1 < M.normReal γ₁) {c₁ : ℂ} (hc₁ : c₁ ≠ 0) {S₁ : List (G × ℂ)}
    (hS₁ : ∀ p ∈ S₁, 1 < M.normReal p.1 ∧ p.2 ≠ 0) {K₁ : TopologicalSpace.Compacts G}
    (hsurj₁ : Surjective
      ((LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S₁).toLinearMap).mkQ.comp
        (supportedInIsotypicInclCLM M K₁ χ₁).toLinearMap)) :
    (↥((supportedInIsotypicSubmodule M (inductiveStepCompact M γ₁ K₁) χ₁ :
          Submodule ℂ (isotypicSubmodule M χ₁)) ⊓
        LinearMap.range (isotypicDiffOpCLM M χ₁ γ₁ c₁).toLinearMap) ⧸
      (LinearMap.range (isotypicMultiDiffOpCLM M χ₁ ((γ₁, c₁) :: S₁)).toLinearMap).comap
        ((supportedInIsotypicSubmodule M (inductiveStepCompact M γ₁ K₁) χ₁ :
            Submodule ℂ (isotypicSubmodule M χ₁)) ⊓
          LinearMap.range (isotypicDiffOpCLM M χ₁ γ₁ c₁).toLinearMap).subtype) ≃L[ℂ]
      (isotypicSubmodule M χ₁ ⧸ LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S₁).toLinearMap) :=
  let K' := inductiveStepCompact M γ₁ K₁
  let P₁ := isotypicDiffOpCLM M χ₁ γ₁ c₁
  let P₂ := isotypicMultiDiffOpCLM M χ₁ S₁
  let hP₁ : IsClosedEmbedding P₁ := isClosedEmbedding_isotypicDiffOpCLM M χ₁ hγ₁ hc₁
  let hP₂ : IsClosedEmbedding P₂ := isClosedEmbedding_isotypicMultiDiffOpCLM M χ₁ hS₁
  let R₁ : Submodule ℂ (isotypicSubmodule M χ₁) := LinearMap.range P₁.toLinearMap
  let R₁₂ : Submodule ℂ (isotypicSubmodule M χ₁) :=
    LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)
  let S : Submodule ℂ (isotypicSubmodule M χ₁) := supportedInIsotypicSubmodule M K' χ₁ ⊓ R₁
  let N : Submodule ℂ R₁ := R₁₂.comap R₁.subtype
  let M₁ : Submodule ℂ S := R₁₂.comap S.subtype
  have hR₁ : IsClosed (R₁ : Set (isotypicSubmodule M χ₁)) := isClosed_range_of_isClosedEmbedding hP₁
  have hR₁₂ : IsClosed (R₁₂ : Set (isotypicSubmodule M χ₁)) := isClosed_range_comp hP₁ hP₂
  have hS : IsClosed (S : Set (isotypicSubmodule M χ₁)) :=
    (isClosed_supportedInIsotypicSubmodule M K' χ₁).inter hR₁
  have _ : IsFrechetSpace ℂ S := IsFrechetSpace.submodule_of_isClosed hS
  have _ : IsFrechetSpace ℂ R₁ := IsFrechetSpace.submodule_of_isClosed hR₁
  have hN : IsClosed (N : Set R₁) := hR₁₂.preimage continuous_subtype_val
  let j₁ : S →L[ℂ] R₁ := S.subtypeL.codRestrict R₁ fun y ↦ y.2.2
  let hle : M₁ ≤ LinearMap.ker (N.mkQL.comp j₁).toLinearMap := fun y hy ↦ by
    change N.mkQ (j₁ y) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hy
  let T : (S ⧸ M₁) →L[ℂ] (R₁ ⧸ N) := M₁.liftQL (N.mkQL.comp j₁) hle
  have hT_inj : Injective T := by
    change Injective (M₁.liftQ (N.mkQ.comp j₁.toLinearMap) hle)
    rw [← LinearMap.ker_eq_bot]
    refine Submodule.ker_liftQ_eq_bot M₁ (N.mkQ.comp j₁.toLinearMap) hle fun y hy ↦ ?_
    change N.mkQ (j₁ y) = 0 at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    exact hy
  have hT_surj : Surjective T := fun q ↦ by
    obtain ⟨⟨_, x, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective N q
    obtain ⟨g, hg⟩ := inductiveStep_lift M χ₁ γ₁ c₁ S₁ hsurj₁ x
    rw [supportedInIsotypicInclCLM_apply] at hg
    have hgR₁ : (g : isotypicSubmodule M χ₁) ∈ R₁ := by
      have hsub : P₁ x - (P₁ x - (g : isotypicSubmodule M χ₁)) ∈ R₁ :=
        R₁.sub_mem ⟨x, rfl⟩ (range_comp_le_range P₁ P₂ hg)
      simpa using hsub
    refine ⟨Submodule.Quotient.mk ⟨(g : isotypicSubmodule M χ₁), g.2, hgR₁⟩, ?_⟩
    change Submodule.Quotient.mk (⟨(g : isotypicSubmodule M χ₁), hgR₁⟩ : R₁) =
      Submodule.Quotient.mk (⟨P₁ x, x, rfl⟩ : R₁)
    rw [Submodule.Quotient.eq]
    change (g : isotypicSubmodule M χ₁) - P₁ x ∈ R₁₂
    simpa using R₁₂.neg_mem hg
  (quotientEquivOfBijective hN T ⟨hT_inj, hT_surj⟩).trans (quotientFactorEquiv hP₁ hP₂).symm

/-- Evaluation of `inductiveStepSliceEquiv` on quotient representatives `f = P_{γ₁} u`. -/
theorem inductiveStepSliceEquiv_apply_mk (χ₁ : PontryaginDual M.kerSubgroup) {γ₁ : G}
    (hγ₁ : 1 < M.normReal γ₁) {c₁ : ℂ} (hc₁ : c₁ ≠ 0) {S₁ : List (G × ℂ)}
    (hS₁ : ∀ p ∈ S₁, 1 < M.normReal p.1 ∧ p.2 ≠ 0) {K₁ : TopologicalSpace.Compacts G}
    (hsurj₁ : Surjective
      ((LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S₁).toLinearMap).mkQ.comp
        (supportedInIsotypicInclCLM M K₁ χ₁).toLinearMap))
    (f : isotypicSubmodule M χ₁)
    (hfK : f ∈ supportedInIsotypicSubmodule M (inductiveStepCompact M γ₁ K₁) χ₁)
    (u : isotypicSubmodule M χ₁)
    (hfu : isotypicDiffOpCLM M χ₁ γ₁ c₁ u = f) :
    inductiveStepSliceEquiv M χ₁ hγ₁ hc₁ hS₁ hsurj₁
        (Submodule.Quotient.mk (⟨f, hfK, ⟨u, hfu⟩⟩ :
          ↥((supportedInIsotypicSubmodule M (inductiveStepCompact M γ₁ K₁) χ₁ :
              Submodule ℂ (isotypicSubmodule M χ₁)) ⊓
            LinearMap.range (isotypicDiffOpCLM M χ₁ γ₁ c₁).toLinearMap))) =
      Submodule.Quotient.mk u := by
  have hR₁ : IsClosed (LinearMap.range (isotypicDiffOpCLM M χ₁ γ₁ c₁).toLinearMap :
      Set (isotypicSubmodule M χ₁)) := isClosed_range_isotypicDiffOpCLM M χ₁ hγ₁ hc₁
  have hS : IsClosed (((supportedInIsotypicSubmodule M (inductiveStepCompact M γ₁ K₁) χ₁ :
      Submodule ℂ (isotypicSubmodule M χ₁)) ⊓
      LinearMap.range (isotypicDiffOpCLM M χ₁ γ₁ c₁).toLinearMap :
      Submodule ℂ (isotypicSubmodule M χ₁)) : Set (isotypicSubmodule M χ₁)) :=
    (isClosed_supportedInIsotypicSubmodule M (inductiveStepCompact M γ₁ K₁) χ₁).inter hR₁
  have _ : IsFrechetSpace ℂ (LinearMap.range (isotypicDiffOpCLM M χ₁ γ₁ c₁).toLinearMap) :=
    IsFrechetSpace.submodule_of_isClosed hR₁
  have _ : IsFrechetSpace ℂ ↥((supportedInIsotypicSubmodule M (inductiveStepCompact M γ₁ K₁) χ₁ :
      Submodule ℂ (isotypicSubmodule M χ₁)) ⊓
      LinearMap.range (isotypicDiffOpCLM M χ₁ γ₁ c₁).toLinearMap) :=
    IsFrechetSpace.submodule_of_isClosed hS
  have heq : (⟨f, ⟨u, hfu⟩⟩ : LinearMap.range (isotypicDiffOpCLM M χ₁ γ₁ c₁).toLinearMap) =
      ⟨isotypicDiffOpCLM M χ₁ γ₁ c₁ u, u, rfl⟩ := Subtype.ext hfu.symm
  refine (congrArg
    (quotientFactorEquiv (isClosedEmbedding_isotypicDiffOpCLM M χ₁ hγ₁ hc₁)
      (isClosedEmbedding_isotypicMultiDiffOpCLM M χ₁ hS₁)).symm
    (quotientEquivOfBijective_apply _ _ _ _)).trans ?_
  change (quotientFactorEquiv (isClosedEmbedding_isotypicDiffOpCLM M χ₁ hγ₁ hc₁)
      (isClosedEmbedding_isotypicMultiDiffOpCLM M χ₁ hS₁)).symm
      (Submodule.Quotient.mk (⟨f, ⟨u, hfu⟩⟩ :
        LinearMap.range (isotypicDiffOpCLM M χ₁ γ₁ c₁).toLinearMap)) = _
  rw [heq, ← quotientFactorEquiv_apply_mk (isClosedEmbedding_isotypicDiffOpCLM M χ₁ hγ₁ hc₁)
    (isClosedEmbedding_isotypicMultiDiffOpCLM M χ₁ hS₁) u,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Inductive surjectivity step: if `S_{K₁}(G)(χ₁)` surjects onto `S_E(G)(χ₁) / P_{S₁} S_E(G)(χ₁)`,
then `S_{inductiveStepCompact M γ₁ K₁}(G)(χ₁)` surjects onto
`S_E(G)(χ₁) / P_{(γ₁, c₁) :: S₁} S_E(G)(χ₁)`. -/
theorem inductiveStep_surjective (χ₁ : PontryaginDual M.kerSubgroup) {γ₁ : G}
    (hγ₁ : 1 < M.normReal γ₁) {c₁ : ℂ} (hc₁ : c₁ ≠ 0) (S₁ : List (G × ℂ))
    {K₁ : TopologicalSpace.Compacts G}
    (hsurj₁ : Surjective
      ((LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S₁).toLinearMap).mkQ.comp
        (supportedInIsotypicInclCLM M K₁ χ₁).toLinearMap)) :
    Surjective
      ((LinearMap.range (isotypicMultiDiffOpCLM M χ₁ ((γ₁, c₁) :: S₁)).toLinearMap).mkQ.comp
        (supportedInIsotypicInclCLM M (inductiveStepCompact M γ₁ K₁) χ₁).toLinearMap) := by
  have hb₁ : 0 < M.logNorm γ₁ := (M.logNorm_pos_iff γ₁).mpr hγ₁
  have hb' : M.logNorm γ₁ / 2 < M.logNorm γ₁ + 1 := by linarith
  have h1 : ∀ f : isotypicSubmodule M χ₁,
      ∃ g : supportedInIsotypicSubmodule M (inductiveStepCompact M γ₁ K₁) χ₁,
        f - supportedInIsotypicInclCLM M (inductiveStepCompact M γ₁ K₁) χ₁ g ∈
          LinearMap.range (isotypicDiffOpCLM M χ₁ γ₁ c₁).toLinearMap := fun f ↦ by
    obtain ⟨g₀, hg₀⟩ := exists_supportedInIsotypic_sub_mem_range_isotypicDiffOpCLM
      M χ₁ hγ₁ hc₁ hb' f
    have hle : M.bandCompact (-(M.logNorm γ₁ + 1)) (M.logNorm γ₁ + 1) ≤
        inductiveStepCompact M γ₁ K₁ := le_sup_right
    refine ⟨supportedInIsotypicMonoCLM M hle χ₁ g₀, ?_⟩
    simpa [supportedInIsotypicInclCLM_apply, supportedInIsotypicMonoCLM_apply] using hg₀
  exact surjective_mkQ_comp_of_factor_surjective
    (supportedInIsotypicInclCLM M (inductiveStepCompact M γ₁ K₁) χ₁)
    h1 (inductiveStep_lift M χ₁ γ₁ c₁ S₁ hsurj₁)

end InductiveStep

/-! ### Canonical support construction and main theorems -/

section MainTheorems

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable (M : ModulatedGroup G)

/-- Explicit compact kernel-invariant support set built recursively from a list of elements of `G`
prior to contracting into `(0, 1)`. -/
@[expose]
noncomputable def rawSupportCompact : List G → TopologicalSpace.Compacts G
  | [] => M.bandCompact (-1) 1
  | [γ] => M.bandCompact (-(M.logNorm γ + 1)) (M.logNorm γ + 1)
  | γ₁ :: γ₂ :: rest => inductiveStepCompact M γ₁ (rawSupportCompact (γ₂ :: rest))

omit [T2Space G] in
@[simp]
theorem rawSupportCompact_nil : rawSupportCompact M [] = M.bandCompact (-1) 1 := by rfl

omit [T2Space G] in
@[simp]
theorem rawSupportCompact_singleton (γ : G) :
    rawSupportCompact M [γ] = M.bandCompact (-(M.logNorm γ + 1)) (M.logNorm γ + 1) := by rfl

omit [T2Space G] in
@[simp]
theorem rawSupportCompact_cons_cons (γ₁ γ₂ : G) (rest : List G) :
    rawSupportCompact M (γ₁ :: γ₂ :: rest) =
      inductiveStepCompact M γ₁ (rawSupportCompact M (γ₂ :: rest)) := by rfl

omit [T2Space G] in
/-- `rawSupportCompact M L` is always kernel-invariant. -/
theorem isKerInvariant_rawSupportCompact (L : List G) :
    M.IsKerInvariant (rawSupportCompact M L : Set G) := by
  match L with
  | [] => exact M.isKerInvariant_bandCompact (-1) 1
  | [γ] => exact M.isKerInvariant_bandCompact _ _
  | γ₁ :: γ₂ :: rest =>
    exact isKerInvariant_inductiveStepCompact M γ₁
      (isKerInvariant_rawSupportCompact (γ₂ :: rest))

/-- Surjectivity onto `S_E(G)(χ₁) / P_S S_E(G)(χ₁)` using `rawSupportCompact M (S.map Prod.fst)`
(uniformly in the kernel character `χ₁` and nonzero twists). -/
theorem surjective_mkQ_rawSupportCompact (χ₁ : PontryaginDual M.kerSubgroup)
    {S : List (G × ℂ)} (hS : ∀ p ∈ S, 1 < M.normReal p.1 ∧ p.2 ≠ 0) :
    Surjective
      ((LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap).mkQ.comp
        (supportedInIsotypicInclCLM M (rawSupportCompact M (S.map Prod.fst)) χ₁).toLinearMap) := by
  match S with
  | [] =>
    intro q
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨0, ?_⟩
    simp only [map_zero]
    rw [← Submodule.Quotient.mk_zero, Submodule.Quotient.eq]
    exact ⟨-f, by simp⟩
  | [(γ, c)] =>
    have hp : 1 < M.normReal γ ∧ c ≠ 0 := hS (γ, c) (by simp)
    have hb : 0 < M.logNorm γ := (M.logNorm_pos_iff γ).mpr hp.1
    have hb' : M.logNorm γ / 2 < M.logNorm γ + 1 := by linarith
    have hEq : isotypicMultiDiffOpCLM M χ₁ [(γ, c)] = isotypicDiffOpCLM M χ₁ γ c := by
      ext f g
      simp
    rw [hEq]
    exact surjective_mkQ_isotypicDiffOpCLM_bandCompact M χ₁ hp.1 hp.2 hb'
  | (γ₁, c₁) :: (γ₂, c₂) :: rest =>
    have hp₁ : 1 < M.normReal γ₁ ∧ c₁ ≠ 0 := hS (γ₁, c₁) (by simp)
    have htail : ∀ q ∈ (γ₂, c₂) :: rest, 1 < M.normReal q.1 ∧ q.2 ≠ 0 :=
      fun q hq ↦ hS q (by simp [hq])
    have ih := surjective_mkQ_rawSupportCompact χ₁ htail
    exact inductiveStep_surjective M χ₁ hp₁.1 hp₁.2 ((γ₂, c₂) :: rest) ih

/-- Given any compact subset `K` for which `S_K(G)(χ₁) → S_E(G)(χ₁) / P_S S_E(G)(χ₁)` is
surjective, the induced continuous linear map
`S_K(G)(χ₁) / (S_K(G)(χ₁) ∩ P_S S_E(G)(χ₁)) → S_E(G)(χ₁) / P_S S_E(G)(χ₁)` is a linear topological
isomorphism. -/
noncomputable def compactSupportQuotientEquiv (χ₁ : PontryaginDual M.kerSubgroup)
    {S : List (G × ℂ)} (hS : ∀ p ∈ S, 1 < M.normReal p.1 ∧ p.2 ≠ 0)
    (K : TopologicalSpace.Compacts G)
    (hsurj : Surjective
      ((LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap).mkQ.comp
        (supportedInIsotypicInclCLM M K χ₁).toLinearMap)) :
    (supportedInIsotypicSubmodule M K χ₁ ⧸
      (LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap).comap
        (supportedInIsotypicInclCLM M K χ₁).toLinearMap) ≃L[ℂ]
      (isotypicSubmodule M χ₁ ⧸ LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap) :=
  quotientEquivOfSurjective
    (supportedInIsotypicInclCLM M K χ₁)
    (isClosed_range_isotypicMultiDiffOpCLM M χ₁ hS)
    hsurj

@[simp]
theorem compactSupportQuotientEquiv_apply_mk (χ₁ : PontryaginDual M.kerSubgroup)
    {S : List (G × ℂ)} (hS : ∀ p ∈ S, 1 < M.normReal p.1 ∧ p.2 ≠ 0)
    (K : TopologicalSpace.Compacts G)
    (hsurj : Surjective
      ((LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap).mkQ.comp
        (supportedInIsotypicInclCLM M K χ₁).toLinearMap))
    (g : supportedInIsotypicSubmodule M K χ₁) :
    compactSupportQuotientEquiv M χ₁ hS K hsurj (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk (supportedInIsotypicInclCLM M K χ₁ g) := by
  simp [compactSupportQuotientEquiv]

private noncomputable def halfNNRealUnit : ℝ≥0ˣ :=
  Units.mk0 ⟨(1 : ℝ) / 2, by norm_num⟩ (by
    intro h
    have h0 : (1 : ℝ) / 2 = 0 := congrArg NNReal.toReal h
    norm_num at h0)

private theorem halfNNRealUnit_lt_one : ((halfNNRealUnit : ℝ≥0) : ℝ) < 1 := by
  change (1 : ℝ) / 2 < 1
  norm_num

/-- Uniform sourcing of compactly supported representatives in the presence of multiplicity: for
any list `S : List (G × ℂ)` with `1 < M.normReal p.1` and `p.2 ≠ 0` for all `p ∈ S`, there exists
a compact subset `K : TopologicalSpace.Compacts G` such that:
1. `K` is `M.kerSubgroup`-invariant;
2. `M.normReal '' (K : Set G) ⊆ Set.Ioo 0 1`;
3. for every kernel character `χ₁ : PontryaginDual M.kerSubgroup`, the canonical map
   `S_K(G)(χ₁) → S_E(G)(χ₁) / P_S S_E(G)(χ₁)` is surjective (and hence induces a linear
   topological isomorphism via `compactSupportQuotientEquiv`). -/
theorem exists_compact_support_quotient_surjective_list {S : List (G × ℂ)}
    (hS : ∀ p ∈ S, 1 < M.normReal p.1 ∧ p.2 ≠ 0) :
    ∃ K : TopologicalSpace.Compacts G,
      M.IsKerInvariant (K : Set G) ∧
      M.normReal '' (K : Set G) ⊆ Set.Ioo (0 : ℝ) 1 ∧
      ∀ χ₁ : PontryaginDual M.kerSubgroup,
        Surjective
          ((LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap).mkQ.comp
            (supportedInIsotypicInclCLM M K χ₁).toLinearMap) := by
  let K' : TopologicalSpace.Compacts G := rawSupportCompact M (S.map Prod.fst)
  obtain ⟨m, _, hm⟩ := M.exists_translate_normReal_subset_Ioo K' halfNNRealUnit_lt_one
  refine ⟨M.leftTranslateCompact ((M.sec halfNNRealUnit) ^ m) K',
    M.isKerInvariant_leftTranslateCompact _ (isKerInvariant_rawSupportCompact M _), hm,
    fun χ₁ ↦ surjective_mkQ_supportedInIsotypic_leftTranslate M χ₁ S _
      (surjective_mkQ_rawSupportCompact M χ₁ hS)⟩

/-- Sourcing compactly supported representatives for an `N`-tuple `γ : Fin N → G` (`1 ≤ N`) with
`|γ k|_G > 1`, nonzero complex twists `c : Fin N → ℂ`, and a character `χ : PontryaginDual G`:
the quotient `S_E(G)(χ|_{G₁}) / P_S S_E(G)(χ|_{G₁})` is nontrivial and there exists a compact
subset `K_S ⊂ G` with `G₁ · K_S = K_S` and `|K_S|_G ⊂ (0, 1)` such that
`S_{K_S}(G)(χ|_{G₁}) → S_E(G)(χ|_{G₁}) / P_S S_E(G)(χ|_{G₁})` is surjective and induces a linear
topological isomorphism on the quotient. -/
theorem exists_compact_support_quotient_iso_twisted {N : ℕ} (hN : 1 ≤ N)
    (γ : Fin N → G) (c : Fin N → ℂ)
    (hγ : ∀ k : Fin N, 1 < M.normReal (γ k)) (hc : ∀ k : Fin N, c k ≠ 0)
    (χ : PontryaginDual G) :
    let S : List (G × ℂ) := List.ofFn fun k ↦ (γ k, c k)
    let χ₁ : PontryaginDual M.kerSubgroup := M.restrictToKer χ
    Nontrivial
      (isotypicSubmodule M χ₁ ⧸ LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap) ∧
    ∃ K : TopologicalSpace.Compacts G,
      (M.kerSubgroup : Set G) * (K : Set G) = (K : Set G) ∧
      M.normReal '' (K : Set G) ⊆ Set.Ioo (0 : ℝ) 1 ∧
      Surjective
        ((LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap).mkQ.comp
          (supportedInIsotypicInclCLM M K χ₁).toLinearMap) ∧
      Nonempty
        ((supportedInIsotypicSubmodule M K χ₁ ⧸
          (LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap).comap
            (supportedInIsotypicInclCLM M K χ₁).toLinearMap) ≃L[ℂ]
          (isotypicSubmodule M χ₁ ⧸
            LinearMap.range (isotypicMultiDiffOpCLM M χ₁ S).toLinearMap)) := by
  intro S χ₁
  have hS : ∀ p ∈ S, 1 < M.normReal p.1 ∧ p.2 ≠ 0 := by
    intro p hp
    rw [List.mem_ofFn] at hp
    obtain ⟨k, rfl⟩ := hp
    exact ⟨hγ k, hc k⟩
  have hne : S ≠ [] := by
    intro hemp
    have hlen : S.length = 0 := by simp [hemp]
    simp only [S, List.length_ofFn] at hlen
    omega
  obtain ⟨K, hKinv, hKnorm, hsurj⟩ := exists_compact_support_quotient_surjective_list M hS
  exact ⟨nontrivial_quotient_isotypicMultiDiffOpCLM M χ₁ hne hS, K, hKinv, hKnorm, hsurj χ₁,
    ⟨compactSupportQuotientEquiv M χ₁ hS K (hsurj χ₁)⟩⟩

/-- Sourcing compactly supported representatives for an untwisted `N`-tuple `γ : Fin N → G`
(`1 ≤ N`) with `|γ k|_G > 1` and a character `χ : PontryaginDual G`: the quotient
`S_E(G)(χ|_{G₁}) / P_S S_E(G)(χ|_{G₁})` is nontrivial and there exists a compact subset `K_S ⊂ G`
satisfying `G₁ · K_S = K_S` and `|K_S|_G ⊂ (0, 1)` such that
`S_{K_S}(G)(χ|_{G₁}) → S_E(G)(χ|_{G₁}) / P_S S_E(G)(χ|_{G₁})` is surjective and induces a linear
topological isomorphism
`S_{K_S}(G)(χ|_{G₁}) / (S_{K_S}(G)(χ|_{G₁}) ∩ P_S S_E(G)(χ|_{G₁})) ≃L[ℂ]
S_E(G)(χ|_{G₁}) / P_S S_E(G)(χ|_{G₁})`. -/
theorem exists_compact_support_quotient_iso {N : ℕ} (hN : 1 ≤ N)
    (γ : Fin N → G) (hγ : ∀ k : Fin N, 1 < M.normReal (γ k)) (χ : PontryaginDual G) :
    let χ₁ : PontryaginDual M.kerSubgroup := M.restrictToKer χ
    Nontrivial
      (isotypicSubmodule M χ₁ ⧸ LinearMap.range (isotypicTupleDiffOpCLM M χ₁ γ).toLinearMap) ∧
    ∃ K : TopologicalSpace.Compacts G,
      (M.kerSubgroup : Set G) * (K : Set G) = (K : Set G) ∧
      M.normReal '' (K : Set G) ⊆ Set.Ioo (0 : ℝ) 1 ∧
      Surjective
        ((LinearMap.range (isotypicTupleDiffOpCLM M χ₁ γ).toLinearMap).mkQ.comp
          (supportedInIsotypicInclCLM M K χ₁).toLinearMap) ∧
      Nonempty
        ((supportedInIsotypicSubmodule M K χ₁ ⧸
          (LinearMap.range (isotypicTupleDiffOpCLM M χ₁ γ).toLinearMap).comap
            (supportedInIsotypicInclCLM M K χ₁).toLinearMap) ≃L[ℂ]
          (isotypicSubmodule M χ₁ ⧸
            LinearMap.range (isotypicTupleDiffOpCLM M χ₁ γ).toLinearMap)) :=
  exists_compact_support_quotient_iso_twisted M hN γ (fun _ ↦ (1 : ℂ)) hγ
    (fun _ ↦ one_ne_zero) χ

end MainTheorems

/-! ### Non-vacuity check with multiplicity -/

example :
    let M := ModulatedGroup.circleProd
    let γ : Fin 2 → Circle × ℝ≥0ˣ := fun _ ↦ M.expSec 1
    let χ₁ : PontryaginDual M.kerSubgroup := M.restrictToKer 1
    Nontrivial
      (isotypicSubmodule M χ₁ ⧸ LinearMap.range (isotypicTupleDiffOpCLM M χ₁ γ).toLinearMap) ∧
    ∃ K : TopologicalSpace.Compacts (Circle × ℝ≥0ˣ),
      (K : Set (Circle × ℝ≥0ˣ)).Nonempty ∧
      (M.kerSubgroup : Set (Circle × ℝ≥0ˣ)) * (K : Set (Circle × ℝ≥0ˣ)) =
        (K : Set (Circle × ℝ≥0ˣ)) ∧
      M.normReal '' (K : Set (Circle × ℝ≥0ˣ)) ⊆ Set.Ioo (0 : ℝ) 1 ∧
      Nontrivial (supportedInIsotypicSubmodule M K χ₁) ∧
      Surjective
        ((LinearMap.range (isotypicTupleDiffOpCLM M χ₁ γ).toLinearMap).mkQ.comp
          (supportedInIsotypicInclCLM M K χ₁).toLinearMap) := by
  intro M γ χ₁
  have hγ : ∀ k : Fin 2, 1 < M.normReal (γ k) := fun _ ↦ by
    simpa only [γ, ModulatedGroup.normReal_expSec] using Real.one_lt_exp_iff.mpr zero_lt_one
  obtain ⟨hnt, K, hKinv, hKnorm, hsurj, _⟩ :=
    exists_compact_support_quotient_iso M (by decide : 1 ≤ 2) γ hγ 1
  have hntK : Nontrivial (supportedInIsotypicSubmodule M K χ₁) := by
    obtain ⟨q₁, q₂, hq⟩ := hnt
    obtain ⟨g₁, hg₁⟩ := hsurj q₁
    obtain ⟨g₂, hg₂⟩ := hsurj q₂
    exact ⟨⟨g₁, g₂, fun h ↦ hq (by rw [← hg₁, ← hg₂, h])⟩⟩
  have hKne : (K : Set (Circle × ℝ≥0ˣ)).Nonempty := by
    obtain ⟨g₁, g₂, hg⟩ := hntK
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hg
    apply Subtype.ext
    apply Subtype.ext
    ext a
    have ha : a ∉ (K : Set (Circle × ℝ≥0ˣ)) := by simp [hempty]
    rw [g₁.2 a ha, g₂.2 a ha]
  exact ⟨hnt, K, hKne, hKinv, hKnorm, hntK, hsurj⟩

end ModulatedExpSchwartz

end PaperLib.LocallyConvex
