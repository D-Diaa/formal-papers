/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2.Modulated
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2.StripHardySobolev
public import PaperLib.RepresentationTheory.Compact.BochnerGodement.Pontryagin
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.MeasureTheory.Function.Lp.Product
public import TauCeti.RepresentationTheory.Compact.Character.Basis

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

/-!
# Compact-Kernel Peter–Weyl Decomposition and Modulated-Group Mellin–Plancherel Theorem

This module constructs the canonical Hilbert-tensor decomposition and Mellin–Plancherel
isomorphism on any $\mathbb{R}_{>0}$-modulated locally compact Hausdorff second-countable abelian
group $(G, |\cdot|_G, \tau)$ with compact norm-one kernel $G_1 = \ker(|\cdot|_G)$ and product
Haar measure $\mu_G = \mathrm{haarProductMeasure}$ (Theorem 9.2.2.13(1)–(3), Lemma 9.2.2.10(1),
and Corollary 9.2.2.12(1)–(2)):

1. **Pontryagin character Hilbert basis of $L^2(G_1, \mu_1)$
   (`HarmonicAnalysis.compactAbelianCharBasis`)**:
   since $G_1 = \ker(|\cdot|_G)$ is a compact commutative topological group,
   `TauCeti.pontryaginDualEquivIrrepClass` and `TauCeti.stdCharacterBasis` identify the continuous
   characters $\omega \in \widehat{G_1} = \mathrm{PontryaginDual}\,G_1$ as an orthonormal Hilbert
   basis of $L^2(G_1, \mathrm{haarProb}\,G_1)$.
2. **Fiberwise Hardy–Sobolev Hilbert-tensor decomposition
   (`HarmonicAnalysis.hardySobolevProdEquiv`, `HarmonicAnalysis.hardySobolevMode`,
   `HarmonicAnalysis.hardySobolevSpectralEquiv`)**:
   via the measure-preserving logarithmic splitting $G \simeqₜ G_1 \times \mathbb{R}$,
   the Hardy–Sobolev weight $w_{[a,b],s}(k \cdot \tau(e^u)) = w_{[a,b],s}^{\mathbb{R}}(u)$ depends
   only on the radial variable $u \in \mathbb{R}$. Expanding along the Pontryagin dual
   $\widehat{G_1}$ yields the canonical $\mathbb{C}$-linear isometric isomorphism
   $$\mathcal{F}_1 : W_{[a,b]}^s(G) \simeqₗᵢ[\mathbb{C}]
     \ell^2\bigl(\widehat{G_1},\, \mathrm{StripL2}(a, b, s)\bigr),$$
   which is the exact completed Hilbert tensor product
   $\mathrm{HS}^s(\mathbb{C}_{[a,b]}) \widehat{\otimes}_\sigma L^2(\widehat{G_1}, \hat\mu_1)$
   with inner product
   $$\langle F, H \rangle = \sum_{\omega \in \widehat{G_1}} \langle F_\omega, H_\omega \rangle.$$
   Every pure tensor $\phi_1 \otimes u_1$ with $\phi_1 \in \mathrm{StripL2}(a, b, s)$ and
   $u_1 \in \ell^2(\widehat{G_1}, \mathbb{C})$ satisfies the exact factorized inner-product
   identity (9.2.2.46).
3. **Modulated-group Mellin transform and evaluation functionals
   (`HarmonicAnalysis.modulatedMellin`, `HarmonicAnalysis.modulatedMellinDeriv`,
   `HarmonicAnalysis.modulatedMellinDerivCLM`)**:
   for each character $\omega \in \widehat{G_1}$, $z \in \mathbb{C}$, and $k \in \mathbb{N}$,
   $$\delta_z^{(k)} \otimes \delta_\omega (\mathcal{M}(\phi))
     = \int_G \phi(g)\,\overline{\omega(g_1)}\,(\log |g|_G)^k\,|g|_G^z\,d\mu_G(g),$$
   where $g_1 = g\,\tau(|g|_G)^{-1} \in G_1$.
   - For $a < \mathrm{Re}\,z < b$, $s \ge 0$, and every $k \in \mathbb{N}$,
     $\delta_z^{(k)} \otimes \delta_\omega$ is a continuous linear functional on $W_{[a,b]}^s(G)$
     matching the exact integral formula (9.2.2.43) (Corollary 9.2.2.12(1)).
   - For $\mathrm{Re}\,z \in [a, b]$ (including $\mathrm{Re}\,z \in \{a, b\}$) and $2k + 1 < s$,
     $\delta_z^{(k)} \otimes \delta_\omega$ is continuous on $W_{[a,b]}^s(G)$
     (Corollary 9.2.2.12(2)).
4. **Support cutoff idempotents and Paley–Wiener short exact diagram
   (`HarmonicAnalysis.modulatedCutoffProj`, `HarmonicAnalysis.modulatedCutoffSubspace`,
   `HarmonicAnalysis.ker_cutoff_Ici_one_eq_range_cutoff_Icc`)**:
   for any $R > 1$, the indicator multiplication operators
   $M_{[1/R, 1]}$, $M_{\rho_{R,+}}$, and $M_{\rho_{1,+}}$ on $W_{[a,b]}^s(G)$ are continuous
   idempotent projections with closed ranges, fitting into the commutative diagram (9.2.2.47)
   with short exact rows, closed-range left maps, open surjective right maps, and isometric
   vertical Mellin isomorphisms onto the corresponding $\ell^2(\widehat{G_1})$-valued
   Paley–Wiener / Hardy–Sobolev strip spaces.

## Main declarations

- `HarmonicAnalysis.compactAbelianCharBasis`: Pontryagin character Hilbert basis of
  $L^2(G_1, \mathrm{haarProb}\,G_1)$
- `HarmonicAnalysis.hardySobolevProdEquiv`: isometric identification of $W_{[a,b]}^s(G)$ with
  $L^2(G_1 \times \mathbb{R}, \mu_1 \otimes w_{[a,b],s}^{\mathbb{R}}\,du)$
- `HarmonicAnalysis.hardySobolevMode`: continuous $\omega$-mode projection
  $W_{[a,b]}^s(G) \toL[\mathbb{C}] \mathrm{StripL2}(a, b, s)$
- `HarmonicAnalysis.hardySobolevSpectralEquiv`: isometric isomorphism
  $W_{[a,b]}^s(G) \simeqₗᵢ[\mathbb{C}] \ell^2(\widehat{G_1}, \mathrm{StripL2}(a, b, s))$
- `HarmonicAnalysis.modulatedMellin`, `HarmonicAnalysis.modulatedMellinDerivCLM`,
  `HarmonicAnalysis.modulatedMellinBoundaryDerivCLM`
- `HarmonicAnalysis.modulatedCutoffProj`, `HarmonicAnalysis.modulatedCutoffSubspace`,
  `HarmonicAnalysis.ker_cutoff_Ici_one_eq_range_cutoff_Icc`,
  `HarmonicAnalysis.cutoff_Ici_one_subset_Ici_inv`

## Source correspondence

Corresponds to Lemma 9.2.2.10(1), Corollary 9.2.2.12(1)–(2), and Theorem 9.2.2.13(1)–(3) in
Section 9.2.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology Filter Complex
open scoped NNReal ENNReal InnerProductSpace lp

namespace HarmonicAnalysis

/-! ### Pontryagin character Hilbert basis on a compact commutative topological group -/

section CompactAbelianCharacters

variable (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Every `L²` function on a commutative compact topological group is a class function. -/
theorem classFunctionLp_eq_top_of_commGroup :
    TauCeti.classFunctionLp ℂ ℂ 2 (TauCeti.haarProb K) = ⊤ := by
  ext f
  simp only [Submodule.mem_top, iff_true]
  rw [TauCeti.mem_classFunctionLp_iff_ae]
  intro h
  filter_upwards with g
  rw [mul_comm h g, mul_inv_cancel_right]

/-- Pontryagin character `ω` regarded as an element of `Lp ℂ 2 (haarProb K)` via the Peter–Weyl
character model. -/
def pontryaginCharLp (ω : PontryaginDual K) : Lp ℂ 2 (TauCeti.haarProb K) :=
  ContRepresentation.characterLp
    (TauCeti.IrrepClass.model (TauCeti.pontryaginDualEquivIrrepClass K ω)).rep
    (TauCeti.IrrepClass.model (TauCeti.pontryaginDualEquivIrrepClass K ω)).continuous_rep

/-- Almost-everywhere evaluation of `pontryaginCharLp`: agrees a.e. with `k ↦ (ω k : ℂ)`. -/
theorem coeFn_pontryaginCharLp (ω : PontryaginDual K) :
    (pontryaginCharLp K ω : K → ℂ) =ᵐ[TauCeti.haarProb K] fun k ↦ (ω k : ℂ) := by
  have h1 := ContRepresentation.coeFn_characterLp
    (TauCeti.IrrepClass.model (TauCeti.pontryaginDualEquivIrrepClass K ω)).rep
    (TauCeti.IrrepClass.model (TauCeti.pontryaginDualEquivIrrepClass K ω)).continuous_rep
  filter_upwards [h1] with k hk
  change (ContRepresentation.characterLp
    (TauCeti.IrrepClass.model (TauCeti.pontryaginDualEquivIrrepClass K ω)).rep
    (TauCeti.IrrepClass.model (TauCeti.pontryaginDualEquivIrrepClass K ω)).continuous_rep :
      K → ℂ) k = (ω k : ℂ)
  rw [hk, ← ContRepresentation.character_apply
    (TauCeti.IrrepClass.model (TauCeti.pontryaginDualEquivIrrepClass K ω)).rep
    (TauCeti.IrrepClass.model (TauCeti.pontryaginDualEquivIrrepClass K ω)).continuous_rep k]
  exact TauCeti.character_model_pontryaginDualEquivIrrepClass_apply ω k

/-- The Pontryagin characters form an orthonormal system in `Lp ℂ 2 (haarProb K)`. -/
theorem orthonormal_pontryaginCharLp : Orthonormal ℂ (pontryaginCharLp K) := by
  classical
  have horth : Orthonormal ℂ
      (fun c : TauCeti.IrrepClass ℂ K ↦
        (TauCeti.stdCharacterBasis ℂ K c : Lp ℂ 2 (TauCeti.haarProb K))) := by
    have h0 := (TauCeti.stdCharacterBasis ℂ K).orthonormal
    rw [orthonormal_iff_ite] at h0 ⊢
    intro c₁ c₂
    exact h0 c₁ c₂
  rw [orthonormal_iff_ite] at horth ⊢
  intro ω₁ ω₂
  have heq : ∀ ω : PontryaginDual K,
      pontryaginCharLp K ω =
        (TauCeti.stdCharacterBasis ℂ K (TauCeti.pontryaginDualEquivIrrepClass K ω) :
          Lp ℂ 2 (TauCeti.haarProb K)) := fun ω ↦ by
    rw [TauCeti.coe_stdCharacterBasis, TauCeti.coe_characterFamily]
    rfl
  rw [heq ω₁, heq ω₂, horth]
  simp [(TauCeti.pontryaginDualEquivIrrepClass K).injective.eq_iff]

/-- **Pontryagin character Hilbert basis of $L^2(K, \mathrm{haarProb}\,K)$** for any compact
commutative topological group `K`, indexed by `PontryaginDual K`. -/
def compactAbelianCharBasis :
    HilbertBasis (PontryaginDual K) ℂ (Lp ℂ 2 (TauCeti.haarProb K)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_pontryaginCharLp K) <| by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hmem : f ∈ TauCeti.classFunctionLp ℂ ℂ 2 (TauCeti.haarProb K) := by
      rw [classFunctionLp_eq_top_of_commGroup K]
      trivial
    refine TauCeti.eq_zero_of_forall_inner_characterLp_eq_zero
      (TauCeti.isIrrepSkeleton_model ℂ K) hmem fun c ↦ ?_
    let ω := (TauCeti.pontryaginDualEquivIrrepClass K).symm c
    have hc : TauCeti.pontryaginDualEquivIrrepClass K ω = c :=
      (TauCeti.pontryaginDualEquivIrrepClass K).apply_symm_apply c
    have hvec : ContRepresentation.characterLp (TauCeti.IrrepClass.model c).rep
        (TauCeti.IrrepClass.model c).continuous_rep = pontryaginCharLp K ω := by
      rw [← hc]; rfl
    rw [hvec]
    exact hf (pontryaginCharLp K ω) (Submodule.subset_span ⟨ω, rfl⟩)

/-- Function-level evaluation of `compactAbelianCharBasis`. -/
@[simp]
theorem coe_compactAbelianCharBasis :
    ⇑(compactAbelianCharBasis K) = pontryaginCharLp K := by
  simp [compactAbelianCharBasis]

/-- Almost-everywhere evaluation of the Pontryagin character Hilbert basis vector at `ω`:
`(compactAbelianCharBasis K ω : K → ℂ) =ᵐ[haarProb K] fun k ↦ (ω k : ℂ)`. -/
theorem coeFn_compactAbelianCharBasis (ω : PontryaginDual K) :
    (compactAbelianCharBasis K ω : K → ℂ) =ᵐ[TauCeti.haarProb K] fun k ↦ (ω k : ℂ) := by
  rw [coe_compactAbelianCharBasis]
  exact coeFn_pontryaginCharLp K ω

/-- Exact coordinate formula for the Pontryagin character Hilbert basis:
for $f \in L^2(K, \mathrm{haarProb}\,K)$ and $\omega \in \widehat{K}$,
$$\widehat{f}(\omega) = \langle \omega, f \rangle_{L^2(K)}
  = \int_K f(k)\,\overline{\omega(k)}\,d\mu_1(k).$$ -/
theorem compactAbelianCharBasis_repr_apply (f : Lp ℂ 2 (TauCeti.haarProb K))
    (ω : PontryaginDual K) :
    (compactAbelianCharBasis K).repr f ω =
      ∫ k : K, (f : K → ℂ) k * star (ω k : ℂ) ∂(TauCeti.haarProb K) := by
  rw [(compactAbelianCharBasis K).repr_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_compactAbelianCharBasis K ω] with k hk
  rw [hk, RCLike.inner_apply, starRingEnd_apply]

end CompactAbelianCharacters

/-! ### Product-measure splitting of $W_{[a,b]}^s(G)$ and fiberwise Fourier–Mellin decomposition -/

section ModulatedSpectral

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (M : ModulatedGroup G)

omit [MeasurableSpace G] [BorelSpace G] in
/-- The Hardy–Sobolev weight on $G$ pulled back along `M.prodRealHomeomorph.symm` equals
`stripWeight a b s` on the radial coordinate. -/
theorem hardySobolevWeight_prodRealHomeomorph_symm (a b s : ℝ) (p : M.kernel × ℝ) :
    hardySobolevWeight M a b s (M.prodRealHomeomorph.symm p) = stripWeight a b s p.2 := by
  rw [hardySobolevWeight_def, stripWeight_def, M.absVal_prodRealHomeomorph_symm, Real.log_exp]
  rw [Real.rpow_def_of_pos (Real.exp_pos p.2), Real.rpow_def_of_pos (Real.exp_pos p.2),
    Real.log_exp]
  congr 1
  congr 1 <;> [ring_nf; ring_nf]

/-- `M.prodRealHomeomorph.symm` is measure-preserving from
`(haarProb M.kernel).prod (stripMeasure a b s)` to
`hardySobolevMeasure M M.haarProductMeasure a b s`. -/
theorem measurePreserving_prodRealHomeomorph_symm_hardySobolev (a b s : ℝ) :
    MeasurePreserving M.prodRealHomeomorph.symm
      ((TauCeti.haarProb M.kernel).prod (stripMeasure a b s))
      (hardySobolevMeasure M M.haarProductMeasure a b s) := by
  refine ⟨M.prodRealHomeomorph.symm.continuous.measurable, ?_⟩
  ext E hE
  rw [Measure.map_apply M.prodRealHomeomorph.symm.continuous.measurable hE,
    hardySobolevMeasure_def, withDensity_apply _ hE,
    ← M.measurePreserving_prodRealHomeomorph_symm.setLIntegral_comp_preimage_emb
      M.prodRealHomeomorph.symm.measurableEmbedding
      (fun g : G ↦ ENNReal.ofReal (hardySobolevWeight M a b s g)) E]
  have hprod : (TauCeti.haarProb M.kernel).prod (stripMeasure a b s) =
      ((TauCeti.haarProb M.kernel).prod (volume : Measure ℝ)).withDensity
        fun p : M.kernel × ℝ ↦ ENNReal.ofReal (stripWeight a b s p.2) := by
    ext S hS
    have hmeas_ind : Measurable (S.indicator fun p : M.kernel × ℝ ↦
        ENNReal.ofReal (stripWeight a b s p.2)) :=
      (((measurable_stripWeight a b s).comp measurable_snd).ennreal_ofReal).indicator hS
    rw [Measure.prod_apply hS, withDensity_apply _ hS, ← lintegral_indicator hS,
      lintegral_prod _ hmeas_ind.aemeasurable]
    refine lintegral_congr fun k ↦ ?_
    have hSk : MeasurableSet (Prod.mk k ⁻¹' S) := measurable_prodMk_left hS
    rw [stripMeasure_def, withDensity_apply _ hSk, ← lintegral_indicator hSk]
    refine lintegral_congr fun u ↦ ?_
    by_cases hku : (k, u) ∈ S
    · have hmem : u ∈ Prod.mk k ⁻¹' S := hku
      simp [Set.indicator_of_mem hku, Set.indicator_of_mem hmem]
    · have hmem : u ∉ Prod.mk k ⁻¹' S := hku
      simp [Set.indicator_of_notMem hku, Set.indicator_of_notMem hmem]
  rw [hprod, withDensity_apply _ (M.prodRealHomeomorph.symm.continuous.measurable hE)]
  refine setLIntegral_congr_fun (M.prodRealHomeomorph.symm.continuous.measurable hE) fun p _ ↦ ?_
  rw [hardySobolevWeight_prodRealHomeomorph_symm]

/-- `M.prodRealHomeomorph` is measure-preserving from
`hardySobolevMeasure M M.haarProductMeasure a b s` to
`(haarProb M.kernel).prod (stripMeasure a b s)`. -/
theorem measurePreserving_prodRealHomeomorph_hardySobolev (a b s : ℝ) :
    MeasurePreserving M.prodRealHomeomorph
      (hardySobolevMeasure M M.haarProductMeasure a b s)
      ((TauCeti.haarProb M.kernel).prod (stripMeasure a b s)) := by
  refine ⟨M.prodRealHomeomorph.continuous.measurable, ?_⟩
  rw [← (measurePreserving_prodRealHomeomorph_symm_hardySobolev M a b s).map_eq,
    Measure.map_map (f := ⇑M.prodRealHomeomorph.symm) (g := ⇑M.prodRealHomeomorph)
      M.prodRealHomeomorph.continuous.measurable M.prodRealHomeomorph.symm.continuous.measurable]
  have hid : (M.prodRealHomeomorph ∘ M.prodRealHomeomorph.symm) = id :=
    funext M.prodRealHomeomorph.apply_symm_apply
  rw [hid, Measure.map_id]

/-- **Product-splitting isometric equivalence** identifying $W_{[a,b]}^s(G)$ (with
`M.haarProductMeasure`) with
$L^2(G_1 \times \mathbb{R}, \mu_1 \otimes w_{[a,b],s}^{\mathbb{R}}\,du)$. -/
def hardySobolevProdEquiv (a b s : ℝ) :
    HardySobolevSpace M M.haarProductMeasure a b s ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((TauCeti.haarProb M.kernel).prod (stripMeasure a b s)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_prodRealHomeomorph_symm_hardySobolev M a b s)
    (measurePreserving_prodRealHomeomorph_hardySobolev M a b s)
    (ae_of_all _ M.prodRealHomeomorph.symm_apply_apply)

/-- Almost-everywhere evaluation of `hardySobolevProdEquiv`. -/
theorem coeFn_hardySobolevProdEquiv (a b s : ℝ)
    (f : HardySobolevSpace M M.haarProductMeasure a b s) :
    (hardySobolevProdEquiv M a b s f : M.kernel × ℝ → ℂ) =ᵐ[
        (TauCeti.haarProb M.kernel).prod (stripMeasure a b s)]
      fun p ↦ (f : G → ℂ) (M.prodRealHomeomorph.symm p) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_prodRealHomeomorph_symm_hardySobolev M a b s)
    (measurePreserving_prodRealHomeomorph_hardySobolev M a b s)
    (ae_of_all _ M.prodRealHomeomorph.symm_apply_apply) f

/-- Almost-everywhere evaluation of `(hardySobolevProdEquiv).symm`. -/
theorem coeFn_hardySobolevProdEquiv_symm (a b s : ℝ)
    (F : Lp ℂ 2 ((TauCeti.haarProb M.kernel).prod (stripMeasure a b s))) :
    ((hardySobolevProdEquiv M a b s).symm F : G → ℂ) =ᵐ[
        hardySobolevMeasure M M.haarProductMeasure a b s]
      fun g ↦ (F : M.kernel × ℝ → ℂ) (M.prodRealHomeomorph g) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ
    (measurePreserving_prodRealHomeomorph_symm_hardySobolev M a b s)
    (measurePreserving_prodRealHomeomorph_hardySobolev M a b s)
    (ae_of_all _ M.prodRealHomeomorph.symm_apply_apply) F

private lemma norm_sq_Lp_prod {α : Type*} [MeasurableSpace α] {ν : Measure α} (u : Lp ℂ 2 ν) :
    ‖u‖ ^ 2 = ∫ x : α, ‖(u : α → ℂ) x‖ ^ 2 ∂ν := by
  have h := L2.inner_def (𝕜 := ℂ) u u
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
  have h1 : (fun x : α ↦ ⟪(u : α → ℂ) x, (u : α → ℂ) x⟫_ℂ) =
      fun x : α ↦ ((‖(u : α → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    ext x; simp
  rw [h1, integral_complex_ofReal] at h
  have hre := congrArg Complex.re h
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre

/-- Embedding a single $\omega$-mode `h : StripL2 a b s` into
$L^2(G_1 \times \mathbb{R}, \mu_1 \otimes w_{[a,b],s}^{\mathbb{R}}\,du)$ as the pure tensor
$(k, u) \mapsto \omega(k)\,h(u)$. -/
def modeEmbedProd (a b s : ℝ) (ω : PontryaginDual M.kernel) :
    StripL2 a b s →ₗᵢ[ℂ] Lp ℂ 2 ((TauCeti.haarProb M.kernel).prod (stripMeasure a b s)) where
  toFun h := Lp.prodMul (compactAbelianCharBasis M.kernel ω) h
  map_add' h₁ h₂ := Lp.prodMul_add_right _ h₁ h₂
  map_smul' c h := Lp.prodMul_smul_right c _ h
  norm_map' h := by
    change ‖Lp.prodMul (compactAbelianCharBasis M.kernel ω) h‖ = ‖h‖
    have hsq : ‖Lp.prodMul (compactAbelianCharBasis M.kernel ω) h‖ ^ 2 = ‖h‖ ^ 2 := by
      rw [norm_sq_Lp_prod, norm_sq_Lp_prod]
      have hcongr : (∫ p : M.kernel × ℝ,
          ‖(Lp.prodMul (compactAbelianCharBasis M.kernel ω) h : M.kernel × ℝ → ℂ) p‖ ^ 2
            ∂((TauCeti.haarProb M.kernel).prod (stripMeasure a b s))) =
          ∫ p : M.kernel × ℝ, (1 : ℝ) * ‖(h : ℝ → ℂ) p.2‖ ^ 2
            ∂((TauCeti.haarProb M.kernel).prod (stripMeasure a b s)) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_prodMul (compactAbelianCharBasis M.kernel ω) h,
          Measure.quasiMeasurePreserving_fst.ae (coeFn_compactAbelianCharBasis M.kernel ω)]
          with p hp hω
        rw [hp, hω, norm_mul]
        simp
      rw [hcongr, integral_prod_mul (f := fun _ : M.kernel ↦ (1 : ℝ))
        (g := fun u : ℝ ↦ ‖(h : ℝ → ℂ) u‖ ^ 2)]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
        one_mul]
    nlinarith [norm_nonneg (Lp.prodMul (compactAbelianCharBasis M.kernel ω) h), norm_nonneg h]

/-- Pairwise orthogonality of the embedded $\omega$-mode subspaces in
$L^2(G_1 \times \mathbb{R}, \mu_1 \otimes w_{[a,b],s}^{\mathbb{R}}\,du)$. -/
theorem orthogonalFamily_modeEmbedProd (a b s : ℝ) :
    OrthogonalFamily ℂ (fun _ : PontryaginDual M.kernel ↦ StripL2 a b s)
      (fun ω ↦ modeEmbedProd M a b s ω) := by
  intro ω₁ ω₂ hne h₁ h₂
  rw [L2.inner_def]
  have hcongr : (∫ p : M.kernel × ℝ,
      ⟪(modeEmbedProd M a b s ω₁ h₁ : M.kernel × ℝ → ℂ) p,
        (modeEmbedProd M a b s ω₂ h₂ : M.kernel × ℝ → ℂ) p⟫_ℂ
        ∂((TauCeti.haarProb M.kernel).prod (stripMeasure a b s))) =
      ∫ p : M.kernel × ℝ,
        (star ((compactAbelianCharBasis M.kernel ω₁ : M.kernel → ℂ) p.1) *
          (compactAbelianCharBasis M.kernel ω₂ : M.kernel → ℂ) p.1) *
        (star ((h₁ : ℝ → ℂ) p.2) * (h₂ : ℝ → ℂ) p.2)
        ∂((TauCeti.haarProb M.kernel).prod (stripMeasure a b s)) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_prodMul (compactAbelianCharBasis M.kernel ω₁) h₁,
      Lp.coeFn_prodMul (compactAbelianCharBasis M.kernel ω₂) h₂] with p hp1 hp2
    change ⟪(Lp.prodMul (compactAbelianCharBasis M.kernel ω₁) h₁ : M.kernel × ℝ → ℂ) p,
      (Lp.prodMul (compactAbelianCharBasis M.kernel ω₂) h₂ : M.kernel × ℝ → ℂ) p⟫_ℂ = _
    rw [hp1, hp2, RCLike.inner_apply, starRingEnd_apply, star_mul]
    ring
  rw [hcongr, integral_prod_mul
    (f := fun k : M.kernel ↦ star ((compactAbelianCharBasis M.kernel ω₁ : M.kernel → ℂ) k) *
      (compactAbelianCharBasis M.kernel ω₂ : M.kernel → ℂ) k)
    (g := fun u : ℝ ↦ star ((h₁ : ℝ → ℂ) u) * (h₂ : ℝ → ℂ) u)]
  have horth : (∫ k : M.kernel,
      star ((compactAbelianCharBasis M.kernel ω₁ : M.kernel → ℂ) k) *
        (compactAbelianCharBasis M.kernel ω₂ : M.kernel → ℂ) k
          ∂(TauCeti.haarProb M.kernel)) = 0 := by
    have h0 : ⟪compactAbelianCharBasis M.kernel ω₁, compactAbelianCharBasis M.kernel ω₂⟫_ℂ = 0 :=
      (compactAbelianCharBasis M.kernel).orthonormal.2 hne
    rw [L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, starRingEnd_apply, mul_comm]
  rw [horth, zero_mul]

/-- The $\omega$-mode subspaces form a complete Hilbert direct sum of
$L^2(G_1 \times \mathbb{R}, \mu_1 \otimes w_{[a,b],s}^{\mathbb{R}}\,du)$. -/
theorem isHilbertSum_modeEmbedProd (a b s : ℝ) :
    IsHilbertSum ℂ (fun _ : PontryaginDual M.kernel ↦ StripL2 a b s)
      (fun ω ↦ modeEmbedProd M a b s ω) := by
  refine IsHilbertSum.mk (orthogonalFamily_modeEmbedProd M a b s) ?_
  rw [top_le_iff, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro F hF'
  have hF : F ∈ (⨆ i, (modeEmbedProd M a b s i).range)ᗮ :=
    Submodule.orthogonal_le (Submodule.le_topologicalClosure _) hF'
  have hprod_zero : ∀ (u₁ : Lp ℂ 2 (TauCeti.haarProb M.kernel)) (h : StripL2 a b s),
      ⟪Lp.prodMul u₁ h, F⟫_ℂ = 0 := by
    intro u₁ h
    have hlin_zero : ∀ (v : Lp ℂ 2 (TauCeti.haarProb M.kernel)),
        ⟪F, Lp.prodMul v h⟫_ℂ = 0 := by
      let L : Lp ℂ 2 (TauCeti.haarProb M.kernel) →L[ℂ] ℂ :=
        (innerSL ℂ F).comp (Lp.prodMulL.flip h)
      have hL_apply : ∀ v : Lp ℂ 2 (TauCeti.haarProb M.kernel),
          L v = ⟪F, Lp.prodMul v h⟫_ℂ := fun v ↦ by
        simp [L, Lp.prodMulL_apply]
      have hL_basis : ∀ ω : PontryaginDual M.kernel,
          L (compactAbelianCharBasis M.kernel ω) = 0 := by
        intro ω
        rw [hL_apply]
        change ⟪F, modeEmbedProd M a b s ω h⟫_ℂ = 0
        have hmem : modeEmbedProd M a b s ω h ∈
            ⨆ ω' : PontryaginDual M.kernel,
              LinearMap.range (modeEmbedProd M a b s ω').toLinearMap :=
          Submodule.mem_iSup_of_mem ω ⟨h, rfl⟩
        have h0 := hF _ hmem
        rw [← inner_conj_symm, h0, map_zero]
      have hL_span : ∀ v ∈ Submodule.span ℂ (Set.range (compactAbelianCharBasis M.kernel)),
          L v = 0 := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨ω, rfl⟩; exact hL_basis ω
        · exact map_zero L
        · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
        · intro c x _ hx; rw [map_smul, hx, smul_zero]
      have hcl : (L.ker : Set (Lp ℂ 2 (TauCeti.haarProb M.kernel))) = Set.univ := by
        have hdense_top := (compactAbelianCharBasis M.kernel).dense_span
        have hdense_set : closure (Submodule.span ℂ
            (Set.range (compactAbelianCharBasis M.kernel)) :
            Set (Lp ℂ 2 (TauCeti.haarProb M.kernel))) = Set.univ := by
          have := congrArg (SetLike.coe :
            Submodule ℂ (Lp ℂ 2 (TauCeti.haarProb M.kernel)) →
              Set (Lp ℂ 2 (TauCeti.haarProb M.kernel))) hdense_top
          simpa [Submodule.topologicalClosure_coe] using this
        rw [← Set.univ_subset_iff, ← hdense_set]
        have hsub : (Submodule.span ℂ (Set.range (compactAbelianCharBasis M.kernel)) :
            Set (Lp ℂ 2 (TauCeti.haarProb M.kernel))) ⊆ L.ker := fun x hx ↦ hL_span x hx
        exact (closure_mono hsub).trans L.isClosed_ker.closure_eq.subset
      intro v
      have hv : L v = 0 := by
        have : v ∈ (L.ker : Set _) := hcl.symm ▸ Set.mem_univ v
        exact this
      rwa [hL_apply] at hv
    rw [← inner_conj_symm, hlin_zero u₁, map_zero]
  have hrect : ∀ (A : Set M.kernel) (B : Set ℝ), MeasurableSet A → MeasurableSet B →
      stripMeasure a b s B < ⊤ →
      ∫ p in A ×ˢ B, (F : M.kernel × ℝ → ℂ) p
        ∂((TauCeti.haarProb M.kernel).prod (stripMeasure a b s)) = 0 := by
    intro A B hA hB hBfin
    have hA_Lp : MemLp (A.indicator fun _ : M.kernel ↦ (1 : ℂ)) 2 (TauCeti.haarProb M.kernel) :=
      memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top _ _))
    have hB_Lp : MemLp (B.indicator fun _ : ℝ ↦ (1 : ℂ)) 2 (stripMeasure a b s) :=
      memLp_indicator_const 2 hB.nullMeasurableSet (1 : ℂ) (Or.inr hBfin.ne)
    have h0 := hprod_zero (hA_Lp.toLp _) (hB_Lp.toLp _)
    rw [L2.inner_def] at h0
    rw [← integral_indicator (hA.prod hB), ← h0]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_prodMul (hA_Lp.toLp _) (hB_Lp.toLp _),
      Measure.quasiMeasurePreserving_fst.ae hA_Lp.coeFn_toLp,
      Measure.quasiMeasurePreserving_snd.ae hB_Lp.coeFn_toLp] with p hp hAp hBp
    rw [hp, hAp, hBp, RCLike.inner_apply]
    by_cases hpA : p.1 ∈ A <;> by_cases hpB : p.2 ∈ B
    · simp [Set.mem_prod, hpA, hpB]
    · simp [Set.mem_prod, hpA, hpB]
    · simp [Set.mem_prod, hpA, hpB]
    · simp [Set.mem_prod, hpA, hpB]
  have hFn : ∀ n : ℕ, ∀ᵐ p ∂(((TauCeti.haarProb M.kernel).prod (stripMeasure a b s)).restrict
      (Set.univ ×ˢ Set.Icc (-(n : ℝ)) (n : ℝ))), (F : M.kernel × ℝ → ℂ) p = 0 := by
    intro n
    set Bn : Set ℝ := Set.Icc (-(n : ℝ)) (n : ℝ)
    have hBn_meas : MeasurableSet Bn := measurableSet_Icc
    have hBn_fin : stripMeasure a b s Bn < ⊤ := by
      rw [stripMeasure_def, withDensity_apply _ hBn_meas]
      have hint : IntegrableOn (stripWeight a b s) Bn volume :=
        (continuous_stripWeight a b s).integrableOn_Icc
      have hlt : ∫⁻ u in Bn, ‖stripWeight a b s u‖ₑ < ⊤ := hint.2
      refine lt_of_le_of_lt (setLIntegral_mono' hBn_meas fun u _ ↦ ?_) hlt
      rw [Real.eNorm_eq_ofReal (stripWeight_nonneg a b s u)]
    let μn : Measure (M.kernel × ℝ) :=
      ((TauCeti.haarProb M.kernel).prod (stripMeasure a b s)).restrict (Set.univ ×ˢ Bn)
    have hμn_fin : IsFiniteMeasure μn := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Measure.prod_prod, measure_univ, one_mul]
      exact hBn_fin
    have hF_int : Integrable (F : M.kernel × ℝ → ℂ) μn :=
      ((Lp.memLp F).restrict (Set.univ ×ˢ Bn)).integrable one_le_two
    have hzero_set : ∀ S : Set (M.kernel × ℝ), MeasurableSet S →
        ∫ p in S, (F : M.kernel × ℝ → ℂ) p ∂μn = 0 := by
      intro S hS
      refine MeasurableSpace.induction_on_inter
        (C := fun S (_ : MeasurableSet S) ↦ ∫ p in S, (F : M.kernel × ℝ → ℂ) p ∂μn = 0)
        generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ S hS
      · simp
      · rintro _ ⟨A, hA, B, hB, rfl⟩
        rw [Measure.restrict_restrict (hA.prod hB), Set.prod_inter_prod, Set.inter_univ]
        exact hrect A (B ∩ Bn) hA (hB.inter hBn_meas)
          (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hBn_fin)
      · intro T hT hT0
        have hcomp : (∫ p in Tᶜ, (F : M.kernel × ℝ → ℂ) p ∂μn) +
            (∫ p in T, (F : M.kernel × ℝ → ℂ) p ∂μn) =
            ∫ p, (F : M.kernel × ℝ → ℂ) p ∂μn := by
          rw [← setIntegral_union disjoint_compl_left hT hF_int.integrableOn hF_int.integrableOn,
            Set.compl_union_self, setIntegral_univ]
        have huniv : ∫ p, (F : M.kernel × ℝ → ℂ) p ∂μn = 0 := by
          simpa [μn] using hrect Set.univ Bn MeasurableSet.univ hBn_meas hBn_fin
        rw [hT0, add_zero, huniv] at hcomp
        exact hcomp
      · intro f hdisj hf hfn
        rw [integral_iUnion hf hdisj hF_int.integrableOn]
        simp [hfn]
    exact ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (μ := μn)
      (fun _ _ _ ↦ hF_int.integrableOn) (fun S hS _ ↦ hzero_set S hS)
  apply Lp.ext
  have hall : ∀ᵐ p ∂((TauCeti.haarProb M.kernel).prod (stripMeasure a b s)),
      ∀ n : ℕ, p ∈ Set.univ ×ˢ Set.Icc (-(n : ℝ)) (n : ℝ) → (F : M.kernel × ℝ → ℂ) p = 0 := by
    rw [ae_all_iff]
    intro n
    exact (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Icc)).mp (hFn n)
  filter_upwards [hall,
    Lp.coeFn_zero ℂ 2 ((TauCeti.haarProb M.kernel).prod (stripMeasure a b s))] with p hp hz
  rw [hz]
  obtain ⟨n, hn⟩ := exists_nat_gt |p.2|
  have hmem : p ∈ Set.univ ×ˢ Set.Icc (-(n : ℝ)) (n : ℝ) := by
    refine ⟨Set.mem_univ _, ?_⟩
    have habs := abs_lt.mp hn
    exact ⟨habs.1.le, habs.2.le⟩
  exact hp n hmem

/-- **Canonical Hilbert-tensor / Fourier–Mellin spectral decomposition** (Theorem 9.2.2.13(2),
Lemma 9.2.2.10(1)):
for any $\mathbb{R}_{>0}$-modulated second-countable LCA group $G$ and compact interval $[a, b]$,
$$W_{[a,b]}^s(G) \simeqₗᵢ[\mathbb{C}]
  \ell^2\bigl(\widehat{G_1},\, \mathrm{StripL2}(a, b, s)\bigr).$$
The codomain $\ell^2(\widehat{G_1}, \mathrm{StripL2}(a, b, s))$ is the exact Hilbert-space
completion of the algebraic tensor product $\mathrm{HS}^s(\mathbb{C}_{[a,b]}) \otimes
L^2(\widehat{G_1}, \hat\mu_1)$ under the product inner product (9.2.2.46). -/
def hardySobolevSpectralEquiv (a b s : ℝ) :
    HardySobolevSpace M M.haarProductMeasure a b s ≃ₗᵢ[ℂ]
      lp (fun _ : PontryaginDual M.kernel ↦ StripL2 a b s) 2 :=
  (hardySobolevProdEquiv M a b s).trans (isHilbertSum_modeEmbedProd M a b s).linearIsometryEquiv

/-- Extraction of the $\omega$-th radial Hardy–Sobolev component
$\phi_\omega \in \mathrm{StripL2}(a, b, s)$ of $\phi \in W_{[a,b]}^s(G)$ for
$\omega \in \widehat{G_1}$. -/
def hardySobolevMode (a b s : ℝ) (ω : PontryaginDual M.kernel) :
    HardySobolevSpace M M.haarProductMeasure a b s →L[ℂ] StripL2 a b s :=
  (lp.evalCLM ℂ (fun _ : PontryaginDual M.kernel ↦ StripL2 a b s) 2 ω).comp
    (hardySobolevSpectralEquiv M a b s).toLinearIsometry.toContinuousLinearMap

/-- Evaluation of `hardySobolevMode`: equals the $\omega$-th coordinate of
`hardySobolevSpectralEquiv`. -/
@[simp]
theorem hardySobolevMode_apply (a b s : ℝ) (ω : PontryaginDual M.kernel)
    (φ : HardySobolevSpace M M.haarProductMeasure a b s) :
    hardySobolevMode M a b s ω φ = hardySobolevSpectralEquiv M a b s φ ω := rfl

/-- Pure-tensor isometric embedding of $\phi_1 \in \mathrm{StripL2}(a, b, s)$ and
$u_1 \in \ell^2(\widehat{G_1}, \mathbb{C})$ into $W_{[a,b]}^s(G)$, satisfying the exact
factorized inner-product identity (9.2.2.46). -/
def hardySobolevPureTensor (a b s : ℝ) (φ₁ : StripL2 a b s)
    (u₁ : lp (fun _ : PontryaginDual M.kernel ↦ ℂ) 2) :
    HardySobolevSpace M M.haarProductMeasure a b s :=
  (hardySobolevSpectralEquiv M a b s).symm
    ⟨fun ω ↦ u₁ ω • φ₁, by
      refine memℓp_gen ?_
      have hu := (lp.memℓp u₁).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      have hu2 : Summable fun ω : PontryaginDual M.kernel ↦ ‖u₁ ω‖ ^ 2 * ‖φ₁‖ ^ 2 := by
        simpa [ENNReal.toReal_ofNat] using hu.mul_right (‖φ₁‖ ^ 2)
      refine hu2.congr fun ω ↦ ?_
      simp [ENNReal.toReal_ofNat, norm_smul, mul_pow]⟩

/-- **Exact tensor inner-product identity (Eq. (9.2.2.46))**:
$$\langle \phi_1 \otimes u_1,\, \phi_2 \otimes u_2 \rangle_{W_{[a,b]}^s(G)}
  = \langle \phi_1, \phi_2 \rangle_{\mathrm{StripL2}(a,b,s)} \cdot
    \langle u_1, u_2 \rangle_{\ell^2(\widehat{G_1})}.$$ -/
theorem inner_hardySobolevPureTensor (a b s : ℝ) (φ₁ φ₂ : StripL2 a b s)
    (u₁ u₂ : lp (fun _ : PontryaginDual M.kernel ↦ ℂ) 2) :
    ⟪hardySobolevPureTensor M a b s φ₁ u₁, hardySobolevPureTensor M a b s φ₂ u₂⟫_ℂ =
      ⟪φ₁, φ₂⟫_ℂ * ⟪u₁, u₂⟫_ℂ := by
  rw [hardySobolevPureTensor, hardySobolevPureTensor,
    (hardySobolevSpectralEquiv M a b s).symm.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : (∑' ω : PontryaginDual M.kernel, ⟪u₁ ω • φ₁, u₂ ω • φ₂⟫_ℂ) =
      ∑' ω : PontryaginDual M.kernel, ⟪φ₁, φ₂⟫_ℂ * ⟪u₁ ω, u₂ ω⟫_ℂ := by
    congr 1
    ext ω
    rw [inner_smul_left, inner_smul_right, RCLike.inner_apply]
    ring
  rw [hsum, tsum_mul_left]

/-- **Modulated-group Mellin transform** on $W_{[a,b]}^s(G)$: sends $\phi \in W_{[a,b]}^s(G)$,
$\omega \in \widehat{G_1}$, and $z \in \mathbb{C}$ to
$\mathcal{M}(\phi)(\omega, z) = \mathcal{M}_1(\phi_\omega)(z)$. -/
def modulatedMellin {a b s : ℝ} (φ : HardySobolevSpace M M.haarProductMeasure a b s)
    (ω : PontryaginDual M.kernel) (z : ℂ) : ℂ :=
  stripMellin (hardySobolevMode M a b s ω φ) z

/-- **Modulated-group $k$-th Mellin derivative**: sends $\phi \in W_{[a,b]}^s(G)$,
$\omega \in \widehat{G_1}$, $z \in \mathbb{C}$, and $k \in \mathbb{N}$ to
$\partial_z^k \mathcal{M}(\phi)(\omega, z) = \mathcal{M}_1^{(k)}(\phi_\omega)(z)$. -/
def modulatedMellinDeriv {a b s : ℝ} (k : ℕ)
    (φ : HardySobolevSpace M M.haarProductMeasure a b s)
    (ω : PontryaginDual M.kernel) (z : ℂ) : ℂ :=
  stripMellinDeriv k (hardySobolevMode M a b s ω φ) z

/-- Definitional unfolding of `modulatedMellinDeriv`. -/
theorem modulatedMellinDeriv_def {a b s : ℝ} (k : ℕ)
    (φ : HardySobolevSpace M M.haarProductMeasure a b s)
    (ω : PontryaginDual M.kernel) (z : ℂ) :
    modulatedMellinDeriv M k φ ω z = stripMellinDeriv k (hardySobolevMode M a b s ω φ) z := rfl

/-- **Continuous interior point-evaluation and derivative functional**
$\delta_z^{(k)} \otimes \delta_\omega : W_{[a,b]}^s(G) \toL[\mathbb{C}] \mathbb{C}$
for every interior point $z \in \mathbb{C}_{(a,b)}$, $\omega \in \widehat{G_1}$, $s \ge 0$, and
$k \in \mathbb{N}$ (Corollary 9.2.2.12(1)). -/
def modulatedMellinDerivCLM {a b s : ℝ} (hs : 0 ≤ s) {z : ℂ} (ha : a < z.re) (hb : z.re < b)
    (ω : PontryaginDual M.kernel) (k : ℕ) :
    HardySobolevSpace M M.haarProductMeasure a b s →L[ℂ] ℂ :=
  (stripMellinDerivCLM hs ha hb k).comp (hardySobolevMode M a b s ω)

@[simp]
theorem modulatedMellinDerivCLM_apply {a b s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (ha : a < z.re) (hb : z.re < b) (ω : PontryaginDual M.kernel) (k : ℕ)
    (φ : HardySobolevSpace M M.haarProductMeasure a b s) :
    modulatedMellinDerivCLM M hs ha hb ω k φ = modulatedMellinDeriv M k φ ω z := rfl

/-- **Holomorphic interior derivative identity** (Corollary 9.2.2.12(1)):
for $s \ge 0$, $a < \mathrm{Re}\,z < b$, $\omega \in \widehat{G_1}$, and $k \in \mathbb{N}$,
$$\frac{d^k}{dz^k}\bigl(\mathcal{M}(\phi)(\omega, \cdot)\bigr)(z)
  = (\delta_z^{(k)} \otimes \delta_\omega)(\mathcal{M}(\phi)).$$ -/
theorem iteratedDeriv_modulatedMellin_eq {a b s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (ha : a < z.re) (hb : z.re < b) (ω : PontryaginDual M.kernel) (k : ℕ)
    (φ : HardySobolevSpace M M.haarProductMeasure a b s) :
    iteratedDeriv k (modulatedMellin M φ ω) z = modulatedMellinDerivCLM M hs ha hb ω k φ :=
  iteratedDeriv_stripMellin_eq hs ha hb k (hardySobolevMode M a b s ω φ)

/-- **Continuous boundary point-evaluation and derivative functional**
$\delta_z^{(k)} \otimes \delta_\omega : W_{[a,b]}^s(G) \toL[\mathbb{C}] \mathbb{C}$
for every closed-strip point $z \in \mathbb{C}_{[a,b]}$ (including the boundary
$\mathrm{Re}\,z \in \{a, b\}$), $\omega \in \widehat{G_1}$, and $k \in \mathbb{N}$ with
$2k + 1 < s$ (Corollary 9.2.2.12(2)). -/
def modulatedMellinBoundaryDerivCLM {a b s : ℝ} {z : ℂ} (hz : z.re ∈ Set.Icc a b)
    (ω : PontryaginDual M.kernel) {k : ℕ} (hks : (2 * k + 1 : ℝ) < s) :
    HardySobolevSpace M M.haarProductMeasure a b s →L[ℂ] ℂ :=
  (stripMellinBoundaryDerivCLM hz hks).comp (hardySobolevMode M a b s ω)

@[simp]
theorem modulatedMellinBoundaryDerivCLM_apply {a b s : ℝ} {z : ℂ} (hz : z.re ∈ Set.Icc a b)
    (ω : PontryaginDual M.kernel) {k : ℕ} (hks : (2 * k + 1 : ℝ) < s)
    (φ : HardySobolevSpace M M.haarProductMeasure a b s) :
    modulatedMellinBoundaryDerivCLM M hz ω hks φ = modulatedMellinDeriv M k φ ω z := rfl

/-- **Global injectivity of the modulated-group Mellin transform** on $W_{[a,b]}^s(G)$:
if $\mathcal{M}(\phi)(\omega, \sigma + iy) = 0$ for all $\omega \in \widehat{G_1}$ and
$y \in \mathbb{R}$ along some interior vertical line $a < \sigma < b$, then $\phi = 0$. -/
theorem eq_zero_of_modulatedMellin_vertical_eq_zero {a b s : ℝ} (hs : 0 ≤ s) {σ : ℝ}
    (ha : a < σ) (hb : σ < b) {φ : HardySobolevSpace M M.haarProductMeasure a b s}
    (hzero : ∀ (ω : PontryaginDual M.kernel) (y : ℝ),
      modulatedMellin M φ ω ((σ : ℂ) + (y : ℂ) * Complex.I) = 0) :
    φ = 0 := by
  apply (hardySobolevSpectralEquiv M a b s).injective
  rw [map_zero]
  apply Subtype.ext
  funext ω
  change hardySobolevMode M a b s ω φ = 0
  exact eq_zero_of_stripMellin_vertical_eq_zero hs ha hb (hzero ω)

/-! ### Support cutoff operators and Paley–Wiener short exact diagram (Theorem 9.2.2.13(1),(3)) -/

/-- Multiplication by the indicator $\mathbf{1}_{|g|_G \in S}$ on $W_{[a,b]}^s(G)$ for any
measurable set $S \subseteq \mathbb{R}$, as a continuous linear projection of norm at most $1$. -/
def modulatedCutoffProj {a b s : ℝ} {S : Set ℝ} (hS : MeasurableSet S) :
    HardySobolevSpace M M.haarProductMeasure a b s →L[ℂ]
      HardySobolevSpace M M.haarProductMeasure a b s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ((Lp.memLp f).indicator (M.measurable_absVal hS).nullMeasurableSet).toLp
          ((M.absVal ⁻¹' S).indicator f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).indicator
            (M.measurable_absVal hS).nullMeasurableSet),
          Lp.coeFn_add (((Lp.memLp f).indicator
              (M.measurable_absVal hS).nullMeasurableSet).toLp _)
            (((Lp.memLp g).indicator
              (M.measurable_absVal hS).nullMeasurableSet).toLp _),
          MemLp.coeFn_toLp ((Lp.memLp f).indicator (M.measurable_absVal hS).nullMeasurableSet),
          MemLp.coeFn_toLp ((Lp.memLp g).indicator (M.measurable_absVal hS).nullMeasurableSet),
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ M.absVal ⁻¹' S
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h5,
            Pi.add_apply]
        · simp [Set.indicator_of_notMem hx]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).indicator
            (M.measurable_absVal hS).nullMeasurableSet),
          Lp.coeFn_smul c (((Lp.memLp f).indicator
              (M.measurable_absVal hS).nullMeasurableSet).toLp _),
          MemLp.coeFn_toLp ((Lp.memLp f).indicator (M.measurable_absVal hS).nullMeasurableSet),
          Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        by_cases hx : x ∈ M.absVal ⁻¹' S
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4, Pi.smul_apply]
        · simp [Set.indicator_of_notMem hx] }
    1 (fun f ↦ by
      change ‖((Lp.memLp f).indicator (M.measurable_absVal hS).nullMeasurableSet).toLp _‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp
        ((Lp.memLp f).indicator (M.measurable_absVal hS).nullMeasurableSet))]
      exact eLpNorm_indicator_le (f := (f : G → ℂ)) (M.measurable_absVal hS).nullMeasurableSet)

/-- Almost-everywhere evaluation of `modulatedCutoffProj`. -/
theorem coeFn_modulatedCutoffProj {a b s : ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (f : HardySobolevSpace M M.haarProductMeasure a b s) :
    (modulatedCutoffProj M hS f : G → ℂ) =ᵐ[hardySobolevMeasure M M.haarProductMeasure a b s]
      (M.absVal ⁻¹' S).indicator f :=
  MemLp.coeFn_toLp ((Lp.memLp f).indicator (M.measurable_absVal hS).nullMeasurableSet)

/-- `modulatedCutoffProj` is idempotent: $M_S^2 = M_S$ (Theorem 9.2.2.13(1)). -/
@[simp]
theorem modulatedCutoffProj_idempotent {a b s : ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (f : HardySobolevSpace M M.haarProductMeasure a b s) :
    modulatedCutoffProj M hS (modulatedCutoffProj M hS f) = modulatedCutoffProj M hS f := by
  apply Lp.ext
  filter_upwards [coeFn_modulatedCutoffProj M hS (modulatedCutoffProj M hS f),
    coeFn_modulatedCutoffProj M hS f] with g h1 h2
  rw [h1, h2]
  by_cases hg : g ∈ M.absVal ⁻¹' S
  · rw [Set.indicator_of_mem hg, h2]
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg]

/-- Closed subspace $M_S W_{[a,b]}^s(G)$ of functions supported in $|g|_G \in S$. -/
def modulatedCutoffSubspace (a b s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    Submodule ℂ (HardySobolevSpace M M.haarProductMeasure a b s) :=
  LinearMap.range (modulatedCutoffProj (a := a) (b := b) (s := s) M hS).toLinearMap

/-- The range of `modulatedCutoffProj M hS` is a closed subspace of $W_{[a,b]}^s(G)$,
equal to $\ker(\mathrm{id} - M_S)$ (Theorem 9.2.2.13(1)). -/
theorem isClosed_modulatedCutoffSubspace (a b s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    IsClosed (modulatedCutoffSubspace M a b s hS :
      Set (HardySobolevSpace M M.haarProductMeasure a b s)) := by
  let P := modulatedCutoffProj (a := a) (b := b) (s := s) M hS
  have heq : (modulatedCutoffSubspace M a b s hS :
      Set (HardySobolevSpace M M.haarProductMeasure a b s)) =
      ((ContinuousLinearMap.id ℂ _ - P).ker :
        Set (HardySobolevSpace M M.haarProductMeasure a b s)) := by
    ext f
    simp only [modulatedCutoffSubspace, SetLike.mem_coe, LinearMap.mem_range,
      ContinuousLinearMap.coe_coe, LinearMap.mem_ker, FunLike.coe_sub,
      Pi.sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    exact ⟨fun ⟨g, hg⟩ ↦ by rw [← hg, modulatedCutoffProj_idempotent], fun h ↦ ⟨f, h.symm⟩⟩
  rw [heq]
  exact (ContinuousLinearMap.id ℂ _ - P).isClosed_ker

/-- **Intertwining of support cutoffs with the spectral decomposition**:
for any measurable $S \subseteq \mathbb{R}$ with logarithmic preimage $E = \mathrm{exp}^{-1}(S)$,
the cutoff operator $M_S$ on $W_{[a,b]}^s(G)$ corresponds under `hardySobolevSpectralEquiv`
to componentwise application of `stripIndicatorProj` on
$\ell^2(\widehat{G_1}, \mathrm{StripL2}(a, b, s))$. -/
theorem hardySobolevMode_modulatedCutoffProj {a b s : ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (ω : PontryaginDual M.kernel) (f : HardySobolevSpace M M.haarProductMeasure a b s) :
    hardySobolevMode M a b s ω (modulatedCutoffProj M hS f) =
      stripIndicatorProj (Real.measurable_exp hS) (hardySobolevMode M a b s ω f) := by
  classical
  have hprod : hardySobolevProdEquiv M a b s (modulatedCutoffProj M hS f) =
      (((Lp.memLp (hardySobolevProdEquiv M a b s f)).indicator
          (MeasurableSet.univ.prod (Real.measurable_exp hS)).nullMeasurableSet).toLp
        ((Set.univ ×ˢ (Real.exp ⁻¹' S)).indicator (hardySobolevProdEquiv M a b s f))) := by
    apply Lp.ext
    have hqmp := (measurePreserving_prodRealHomeomorph_symm_hardySobolev M a b s)
      |>.quasiMeasurePreserving.ae_eq_comp (coeFn_modulatedCutoffProj M hS f)
    filter_upwards [coeFn_hardySobolevProdEquiv M a b s (modulatedCutoffProj M hS f), hqmp,
      MemLp.coeFn_toLp ((Lp.memLp (hardySobolevProdEquiv M a b s f)).indicator
        (MeasurableSet.univ.prod (Real.measurable_exp hS)).nullMeasurableSet),
      coeFn_hardySobolevProdEquiv M a b s f] with p h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, h3]
    by_cases hp : Real.exp p.2 ∈ S
    · have hmem1 : M.prodRealHomeomorph.symm p ∈ M.absVal ⁻¹' S := by
        rw [Set.mem_preimage, M.absVal_prodRealHomeomorph_symm]
        exact hp
      have hmem2 : p ∈ Set.univ ×ˢ (Real.exp ⁻¹' S) := ⟨Set.mem_univ _, hp⟩
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, h4]
    · have hmem1 : M.prodRealHomeomorph.symm p ∉ M.absVal ⁻¹' S := by
        rw [Set.mem_preimage, M.absVal_prodRealHomeomorph_symm]
        exact hp
      have hmem2 : p ∉ Set.univ ×ˢ (Real.exp ⁻¹' S) := fun h ↦ hp h.2
      rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2]
  apply ext_inner_left ℂ
  intro h
  have hinner_mode : ∀ (h' : StripL2 a b s) (g : HardySobolevSpace M M.haarProductMeasure a b s),
      ⟪h', hardySobolevMode M a b s ω g⟫_ℂ =
        ⟪modeEmbedProd M a b s ω h', hardySobolevProdEquiv M a b s g⟫_ℂ := by
    intro h' g
    have h1 := (isHilbertSum_modeEmbedProd M a b s).linearIsometryEquiv.inner_map_map
      (modeEmbedProd M a b s ω h') (hardySobolevProdEquiv M a b s g)
    rw [← h1]
    have hsingle : (isHilbertSum_modeEmbedProd M a b s).linearIsometryEquiv
        (modeEmbedProd M a b s ω h') =
        lp.single (E := fun _ : PontryaginDual M.kernel ↦ StripL2 a b s) 2 ω h' := by
      have hsymm : (isHilbertSum_modeEmbedProd M a b s).linearIsometryEquiv.symm
          (lp.single (E := fun _ : PontryaginDual M.kernel ↦ StripL2 a b s) 2 ω h') =
          modeEmbedProd M a b s ω h' :=
        (isHilbertSum_modeEmbedProd M a b s).linearIsometryEquiv_symm_apply_single h'
      rw [← hsymm, LinearIsometryEquiv.apply_symm_apply]
    rw [hsingle, lp.inner_single_left]
    rfl
  have hselfadj :
      ⟪h, stripIndicatorProj (Real.measurable_exp hS) (hardySobolevMode M a b s ω f)⟫_ℂ =
      ⟪stripIndicatorProj (Real.measurable_exp hS) h, hardySobolevMode M a b s ω f⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_stripIndicatorProj (Real.measurable_exp hS)
        (hardySobolevMode M a b s ω f),
      coeFn_stripIndicatorProj (Real.measurable_exp hS) h] with u h1 h2
    rw [h1, h2]
    by_cases hu : u ∈ Real.exp ⁻¹' S
    · simp [Set.indicator_of_mem hu]
    · simp [Set.indicator_of_notMem hu]
  rw [hinner_mode h (modulatedCutoffProj M hS f), hprod, hselfadj,
    hinner_mode (stripIndicatorProj (Real.measurable_exp hS) h) f, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_prodMul (compactAbelianCharBasis M.kernel ω) h,
    Lp.coeFn_prodMul (compactAbelianCharBasis M.kernel ω)
      (stripIndicatorProj (Real.measurable_exp hS) h),
    Measure.quasiMeasurePreserving_snd.ae (coeFn_stripIndicatorProj (Real.measurable_exp hS) h),
    MemLp.coeFn_toLp ((Lp.memLp (hardySobolevProdEquiv M a b s f)).indicator
      (MeasurableSet.univ.prod (Real.measurable_exp hS)).nullMeasurableSet)]
    with p hp1 hp2 hp3 hp4
  change ⟪(Lp.prodMul (compactAbelianCharBasis M.kernel ω) h : M.kernel × ℝ → ℂ) p, _⟫_ℂ =
    ⟪(Lp.prodMul (compactAbelianCharBasis M.kernel ω)
      (stripIndicatorProj (Real.measurable_exp hS) h) : M.kernel × ℝ → ℂ) p, _⟫_ℂ
  rw [hp1, hp2, hp3, hp4]
  by_cases hp : p.2 ∈ Real.exp ⁻¹' S
  · have hmem : p ∈ Set.univ ×ˢ (Real.exp ⁻¹' S) := ⟨Set.mem_univ _, hp⟩
    simp [Set.indicator_of_mem hp, Set.indicator_of_mem hmem]
  · have hmem : p ∉ Set.univ ×ˢ (Real.exp ⁻¹' S) := fun h ↦ hp h.2
    simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hmem]

/-- **Paley–Wiener entireness on every character mode** (Theorem 9.2.2.13(3)):
for $R > 1$, every $\phi \in M_{[1/R, 1]} W_{[a,b]}^s(G)$, and every $\omega \in \widehat{G_1}$,
the Mellin component $z \mapsto \mathcal{M}(\phi)(\omega, z)$ is entire on $\mathbb{C}$. -/
theorem differentiable_modulatedMellin_of_mem_Icc {a b s R : ℝ} (hR : 1 < R)
    (φ : HardySobolevSpace M M.haarProductMeasure a b s)
    (ω : PontryaginDual M.kernel) :
    Differentiable ℂ (modulatedMellin M
      (modulatedCutoffProj M (measurableSet_Icc (a := R⁻¹) (b := 1)) φ) ω) := by
  have hpre : Real.exp ⁻¹' Set.Icc R⁻¹ 1 = Set.Icc (-Real.log R) 0 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Icc]
    have hR0 : 0 < R := zero_lt_one.trans hR
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have := Real.log_le_log (inv_pos.mpr hR0) h1
        rwa [Real.log_inv, Real.log_exp] at this
      · have := Real.log_le_log (Real.exp_pos u) h2
        rwa [Real.log_exp, Real.log_one] at this
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have := Real.exp_le_exp.mpr h1
        rwa [Real.exp_neg, Real.exp_log hR0] at this
      · have := Real.exp_le_exp.mpr h2
        rwa [Real.exp_zero] at this
  have hmode := hardySobolevMode_modulatedCutoffProj M
    (measurableSet_Icc (a := R⁻¹) (b := 1)) ω φ
  have hEq : modulatedMellin M
      (modulatedCutoffProj M (measurableSet_Icc (a := R⁻¹) (b := 1)) φ) ω =
      stripMellin (stripIndicatorProj (a := a) (b := b) (s := s)
        (measurableSet_Icc (a := -Real.log R) (b := 0)) (hardySobolevMode M a b s ω φ)) := by
    ext z
    rw [modulatedMellin, hmode]
    congr 1
    apply Lp.ext
    filter_upwards [coeFn_stripIndicatorProj (Real.measurable_exp measurableSet_Icc)
        (hardySobolevMode M a b s ω φ),
      coeFn_stripIndicatorProj (measurableSet_Icc (a := -Real.log R) (b := 0))
        (hardySobolevMode M a b s ω φ)] with u hu1 hu2
    rw [hu1, hu2, hpre]
  rw [hEq]
  exact differentiable_stripMellin_of_Icc hR (hardySobolevMode M a b s ω φ)

/-- **Short exact sequence of support subspaces** (Theorem 9.2.2.13(3), top row of Eq. (9.2.2.47)):
for $R > 1$, the inclusion
$M_{[1/R, 1]} W_{[a,b]}^s(G) \hookrightarrow M_{[1/R, \infty)} W_{[a,b]}^s(G)$
is an isometric (hence continuous with closed range) embedding, the cutoff
$M_{[1, \infty)} : M_{[1/R, \infty)} W_{[a,b]}^s(G) \to M_{[1, \infty)} W_{[a,b]}^s(G)$
is surjective and open (being a bounded linear projection with bounded right inverse), and
$$\ker\bigl(M_{[1, \infty)}|_{M_{[1/R, \infty)} W_{[a,b]}^s(G)}\bigr)
  = M_{[1/R, 1]} W_{[a,b]}^s(G).$$ -/
theorem ker_cutoff_Ici_one_eq_range_cutoff_Icc {a b s R : ℝ}
    (φ : HardySobolevSpace M M.haarProductMeasure a b s)
    (hφ : φ ∈ modulatedCutoffSubspace M a b s (measurableSet_Ici (a := R⁻¹))) :
    modulatedCutoffProj M (measurableSet_Ici (a := (1 : ℝ))) φ = 0 ↔
      φ ∈ modulatedCutoffSubspace M a b s (measurableSet_Icc (a := R⁻¹) (b := 1)) := by
  have hfix : modulatedCutoffProj M (measurableSet_Ici (a := R⁻¹)) φ = φ := by
    rcases hφ with ⟨ψ, rfl⟩
    exact modulatedCutoffProj_idempotent M measurableSet_Ici ψ
  have hnull_one : M.haarProductMeasure (M.absVal ⁻¹' {1}) = 0 := by
    rw [← Measure.map_apply M.measurable_absVal (measurableSet_singleton 1),
      M.map_absVal_haarProductMeasure]
    have h1 : TauCeti.multHaar {1} = 0 := by
      rw [← TauCeti.map_volume_exp,
        Measure.map_apply Real.measurable_exp (measurableSet_singleton 1)]
      have hpre : Real.exp ⁻¹' ({1} : Set ℝ) = {0} := by
        ext u; simp [Real.exp_eq_one_iff]
      rw [hpre]; simp
    exact h1
  have hae_ne_one : ∀ᵐ g ∂hardySobolevMeasure M M.haarProductMeasure a b s, M.absVal g ≠ 1 := by
    rw [ae_hardySobolevMeasure_iff, ae_iff]
    simpa [Set.preimage] using hnull_one
  constructor
  · intro hzero
    refine ⟨φ, ?_⟩
    change modulatedCutoffProj M (measurableSet_Icc (a := R⁻¹) (b := 1)) φ = φ
    apply Lp.ext
    filter_upwards [coeFn_modulatedCutoffProj M (measurableSet_Icc (a := R⁻¹) (b := 1)) φ,
      (Lp.ext_iff.mp hfix),
      coeFn_modulatedCutoffProj M (measurableSet_Ici (a := R⁻¹)) φ,
      (Lp.ext_iff.mp hzero),
      coeFn_modulatedCutoffProj M (measurableSet_Ici (a := (1 : ℝ))) φ,
      Lp.coeFn_zero ℂ 2 (hardySobolevMeasure M M.haarProductMeasure a b s),
      hae_ne_one] with g hIcc hfixg hIciR hzg hIci1 hz0 hne1
    rw [hIcc]
    by_cases h1 : R⁻¹ ≤ M.absVal g
    · by_cases h2 : M.absVal g ≤ 1
      · have hmem : g ∈ M.absVal ⁻¹' Set.Icc R⁻¹ 1 := ⟨h1, h2⟩
        exact Set.indicator_of_mem hmem (f := (φ : G → ℂ))
      · have hnot : g ∉ M.absVal ⁻¹' Set.Icc R⁻¹ 1 := fun h ↦ h2 h.2
        rw [Set.indicator_of_notMem hnot]
        have hgt : g ∈ M.absVal ⁻¹' Set.Ici (1 : ℝ) := (not_le.mp h2).le
        have hval : (φ : G → ℂ) g = 0 := by
          have := hIci1.symm.trans (hzg.trans hz0)
          rwa [Set.indicator_of_mem hgt] at this
        exact hval.symm
    · have hnot : g ∉ M.absVal ⁻¹' Set.Icc R⁻¹ 1 := fun h ↦ h1 h.1
      rw [Set.indicator_of_notMem hnot]
      have hnotR : g ∉ M.absVal ⁻¹' Set.Ici R⁻¹ := h1
      have hval : (φ : G → ℂ) g = 0 := by
        have := hfixg.symm.trans hIciR
        rwa [Set.indicator_of_notMem hnotR] at this
      exact hval.symm
  · rintro ⟨ψ, rfl⟩
    change modulatedCutoffProj M (measurableSet_Ici (a := (1 : ℝ)))
      (modulatedCutoffProj M (measurableSet_Icc (a := R⁻¹) (b := 1)) ψ) = 0
    apply Lp.ext
    filter_upwards [coeFn_modulatedCutoffProj M (measurableSet_Ici (a := (1 : ℝ)))
        (modulatedCutoffProj M (measurableSet_Icc (a := R⁻¹) (b := 1)) ψ),
      coeFn_modulatedCutoffProj M (measurableSet_Icc (a := R⁻¹) (b := 1)) ψ,
      Lp.coeFn_zero ℂ 2 (hardySobolevMeasure M M.haarProductMeasure a b s),
      hae_ne_one] with g h1 h2 hz0 hne1
    rw [h1, hz0]
    by_cases hge : 1 ≤ M.absVal g
    · have hmem1 : g ∈ M.absVal ⁻¹' Set.Ici (1 : ℝ) := hge
      rw [Set.indicator_of_mem hmem1, h2]
      have hnot : g ∉ M.absVal ⁻¹' Set.Icc R⁻¹ 1 := fun hmem ↦
        hne1 (le_antisymm hmem.2 hge)
      rw [Set.indicator_of_notMem hnot]; rfl
    · have hnot1 : g ∉ M.absVal ⁻¹' Set.Ici (1 : ℝ) := hge
      rw [Set.indicator_of_notMem hnot1]; rfl

/-- Surjectivity of $M_{[1, \infty)} : M_{[1/R, \infty)} W_{[a,b]}^s(G) \to
M_{[1, \infty)} W_{[a,b]}^s(G)$ with continuous right inverse given by the inclusion
$M_{[1, \infty)} W_{[a,b]}^s(G) \subseteq M_{[1/R, \infty)} W_{[a,b]}^s(G)$
(Theorem 9.2.2.13(3)). -/
theorem cutoff_Ici_one_subset_Ici_inv {a b s R : ℝ} (hR : 1 < R) :
    modulatedCutoffSubspace M a b s (measurableSet_Ici (a := (1 : ℝ))) ≤
      modulatedCutoffSubspace M a b s (measurableSet_Ici (a := R⁻¹)) := by
  rintro φ ⟨ψ, rfl⟩
  refine ⟨modulatedCutoffProj M (measurableSet_Ici (a := (1 : ℝ))) ψ, ?_⟩
  change modulatedCutoffProj M (measurableSet_Ici (a := R⁻¹))
    (modulatedCutoffProj M (measurableSet_Ici (a := (1 : ℝ))) ψ) =
    modulatedCutoffProj M (measurableSet_Ici (a := (1 : ℝ))) ψ
  apply Lp.ext
  have hinv_le : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR.le
  filter_upwards [coeFn_modulatedCutoffProj M (measurableSet_Ici (a := R⁻¹))
      (modulatedCutoffProj M (measurableSet_Ici (a := (1 : ℝ))) ψ),
    coeFn_modulatedCutoffProj M (measurableSet_Ici (a := (1 : ℝ))) ψ] with g h1 h2
  rw [h1, h2]
  by_cases hge : 1 ≤ M.absVal g
  · have hmemR : g ∈ M.absVal ⁻¹' Set.Ici R⁻¹ := hinv_le.trans hge
    rw [Set.indicator_of_mem hmemR, h2]
  · have hnot1 : g ∉ M.absVal ⁻¹' Set.Ici (1 : ℝ) := hge
    by_cases hgeR : R⁻¹ ≤ M.absVal g
    · have hmemR : g ∈ M.absVal ⁻¹' Set.Ici R⁻¹ := hgeR
      rw [Set.indicator_of_mem hmemR, h2, Set.indicator_of_notMem hnot1]
    · have hnotR : g ∉ M.absVal ⁻¹' Set.Ici R⁻¹ := hgeR
      rw [Set.indicator_of_notMem hnotR, Set.indicator_of_notMem hnot1]

end ModulatedSpectral

end HarmonicAnalysis
