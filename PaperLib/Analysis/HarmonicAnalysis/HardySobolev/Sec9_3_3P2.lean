module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_3_3P2.ConvolutionKernel
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_3_3P2.Modulated
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Group.Circle

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.MeasureTheory.Group.Convolution.Support
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Trace of the Regular Representation on Hardy–Sobolev Spaces $W_I^{s,2}(G)$ (Section 9.3.3, Part 2)

Let $G$ be an $\mathbb{R}_{>0}$-modulated locally compact Hausdorff second-countable abelian group
(`MeasureTheory.ModulatedLCA G`) with norm-one compact kernel $G_1 = \ker |\cdot|_G$, continuous
section $\tau : \mathbb{R}_{>0} \to G$, and matched Haar measure $\mu_G = \mu_1 \otimes (dt/t)$
(`MeasureTheory.ModulatedLCA.productHaarMeasure μ₁`).

This module assembles the Section 9.3.3 Part 2 theory:

1. **Hilbert–Schmidt commutator and localized-convolution kernels (Equations
   (9.3.3.11)–(9.3.3.15))**:
   - $[M_\rho, C_\varphi] = M_\rho \circ C_\varphi - C_\varphi \circ M_\rho$ is a Hilbert–Schmidt
     integral operator on $L^2(G, \mu_G; \mathbb{C})$ with unique $L^2(\mu_G \otimes \mu_G)$
     integral kernel $K_{\varphi, \rho}(x, y) = (\rho(x) - \rho(y))\,\varphi(x y^{-1})$
     (`commutator_eq_hilbertSchmidtIntegralCLM`, `isHilbertSchmidt_commutator`), which is
     $(\mu_G \otimes \mu_G)$-integrable and vanishes identically on the diagonal $x = y$
     (`commutatorKernel_diag`, `integrable_commutatorKernel`).
   - $C_\varphi \circ M_\rho$ is a Hilbert–Schmidt integral operator with unique kernel
     $K'_{\varphi, \rho}(x, y) = \varphi(x y^{-1})\,\rho(y)$
     (`convMul_eq_hilbertSchmidtIntegralCLM`) whose diagonal evaluates to $\varphi(1)\,\rho(x)$
     (`convMulKernel_diag`).
   - Away from any finite union of modulus level shells
     $\bigcup_{k=1}^N \{g \in G : |g|_G = t_k\}$, the kernels $K_{\varphi, \rho}$ and
     $K'_{\varphi, \rho}$ are continuous and their diagonal points are points of continuity of
     full $\mu_G$-measure, while the exceptional shell product set has $(\mu_G \otimes \mu_G)$-null
     measure (`ModulatedLCA.measure_modulus_eq_zero`,
     `ModulatedLCA.measure_prod_modulus_shells_eq_zero`,
     `ModulatedLCA.ae_continuousAt_diag_kernels`).
2. **Nuclearity (trace-class) and trace asymptotics (Equations (9.3.3.9), (9.3.3.16)–(9.3.3.23))**:
   - Whenever $\varphi$ is continuous compactly supported with a finite continuous compactly
     supported convolution factorization $\varphi = \sum_{i \in s} \psi_i \star \eta_i$ and
     $\rho_\Lambda$ is a family of cut-off functions supported in
     $\{g : \Lambda^{-1} \le |g|_G \le \Lambda\}$, bounded by $1$, and equal to $1$ on
     $\{g : \Lambda^{-1} + \varepsilon(\Lambda) \le |g|_G \le \Lambda - \varepsilon(\Lambda)\}$
     with $0 \le \varepsilon(\Lambda)$ and $\varepsilon(\Lambda)\,\Lambda \to 0$:
     - $C_\varphi \circ M_{\rho_\Lambda}$, $M_{\rho_\Lambda} \circ C_\varphi$, and
       $[M_{\rho_\Lambda}, C_\varphi]$ are trace-class on $L^2(G, \mu_G; \mathbb{C})$;
     - $\mathrm{tr}([M_{\rho_\Lambda}, C_\varphi]) = 0$;
     - $\mathrm{tr}(C_\varphi \circ M_{\rho_\Lambda}) =
       \mathrm{tr}(M_{\rho_\Lambda} \circ C_\varphi) =
       \int_G \varphi(1)\,\rho_\Lambda(g)\,d\mu_G(g)$;
     - $\mathrm{tr}(C_\varphi \circ M_{\rho_\Lambda}) - 2\mu_1(G_1)\varphi(1)\log\Lambda \to 0$
       as $\Lambda \to +\infty$ (`ModulatedLCA.tendsto_operatorTrace_convMul_sub_two_log`).
3. **Reduction from general intervals $I$ to $0 \in I$ via quasi-character twist**:
   - For any $b \in \mathbb{R}$, the quasi-character shift $\phi \mapsto |\cdot|_G^b\,\phi$
     (`ModulatedLCA.quasiCharTwistEquiv`) is a linear isometric equivalence
     $W_{b + I}^{s,2}(G) \simeq_{\ell i} W_I^{s,2}(G)$ intertwining the left regular action up to
     the twist $\varphi \mapsto |\cdot|_G^{-b}\,\varphi$
     (`ModulatedLCA.quasiCharTwist_mul_left_pointwise`, `ModulatedLCA.twistedTestFun_one`), and
     preserves trace-class operators and their canonical operator traces
     (`ModulatedLCA.operatorTrace_conj_quasiCharTwistEquiv`), reducing the trace calculation for
     arbitrary $I$ to the case $0 \in I$ since $(|\cdot|_G^{-b}\varphi)(1) = \varphi(1)$.
4. **Domain-authentic non-vacuity witness**:
   - Concrete $\mathbb{R}_{>0}$-modulated LCA group $G = \mathrm{Circle} \times \mathbb{R}_{>0}$
     with compact norm-one kernel $G_1 \simeq \mathrm{Circle}$ (`circleProdModulatedLCA`),
     explicit continuous compactly supported cut-off family $\rho_\Lambda$ with
     $\varepsilon(\Lambda) = \Lambda^{-2}$ satisfying all hypotheses jointly, explicit nonzero
     convolution-factorizable test function $\varphi = \psi \star \psi$ with $\varphi(1) > 0$,
     and full verification of the $2\mu_1(G_1)\varphi(1)\log\Lambda + o(1)$ trace asymptotic on
     $L^2(\mathrm{Circle} \times \mathbb{R}_{>0})$.

## Main declarations

- `MeasureTheory.ModulatedLCA.measure_modulus_eq_zero`,
  `MeasureTheory.ModulatedLCA.measure_modulus_finset_eq_zero`,
  `MeasureTheory.ModulatedLCA.measure_prod_modulus_shells_eq_zero`: nullity of modulus level
  shells $\{g \in G : |g|_G = t_k\}$ and their finite-union product subsets under $\mu_G$ and
  $\mu_G \otimes \mu_G$.
- `MeasureTheory.continuousAt_commutatorKernel_of_continuousAt`,
  `MeasureTheory.continuousAt_convMulKernel_of_continuousAt`,
  `MeasureTheory.ModulatedLCA.ae_continuousAt_diag_kernels`: continuity of $K_{\varphi,\rho}$
  and $K'_{\varphi,\rho}$ away from the exceptional modulus shells and full $\mu_G$-measure
  continuity along the diagonal.
- `MeasureTheory.ModulatedLCA.twistedTestFun`, `MeasureTheory.ModulatedLCA.twistedTestFun_one`,
  `MeasureTheory.ModulatedLCA.operatorTrace_conj_quasiCharTwistEquiv`: quasi-character
  interval-shift reduction from arbitrary $I$ to $0 \in I$.
- `MeasureTheory.ModulatedLCA.tendsto_operatorTrace_convMul_sub_two_log`: the main Section 9.3.3
  Part 2 trace asymptotic
  $\mathrm{tr}(C_\varphi \circ M_{\rho_\Lambda}) = 2\mu_1(G_1)\varphi(1)\log\Lambda + o(1)$ and
  $\mathrm{tr}([M_{\rho_\Lambda}, C_\varphi]) = 0$.
- `MeasureTheory.circleProdModulatedLCA`, `MeasureTheory.radialTentCutoff`,
  `MeasureTheory.circleProdModulatedLCA_trace_asymptotic_witness`: non-degenerate concrete witness
  on $\mathrm{Circle} \times \mathbb{R}_{>0}$ instantiating every structure and main theorem
  jointly.

## Source correspondence

Corresponds to Section 9.3.3 (Part 2): Equations (9.3.3.9), (9.3.3.11)–(9.3.3.23), and the
quasi-character interval-shift reduction to $0 \in I$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### Continuity of commutator and localized-convolution kernels -/

section KernelContinuity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Continuity of `commutatorKernel φ ρ` at `(x, y)` whenever `φ` is continuous at `x * y⁻¹`
and `ρ` is continuous at `x` and `y`. -/
theorem continuousAt_commutatorKernel_of_continuousAt {φ ρ : G → ℂ} {x y : G}
    (hφ : ContinuousAt φ (x * y⁻¹)) (hρx : ContinuousAt ρ x) (hρy : ContinuousAt ρ y) :
    ContinuousAt (commutatorKernel φ ρ) (x, y) := by
  have hsub : ContinuousAt (fun p : G × G ↦ ρ p.1 - ρ p.2) (x, y) :=
    (ContinuousAt.comp (f := Prod.fst) (g := ρ) hρx continuous_fst.continuousAt).sub
      (ContinuousAt.comp (f := Prod.snd) (g := ρ) hρy continuous_snd.continuousAt)
  have hmul : ContinuousAt (fun p : G × G ↦ φ (p.1 * p.2⁻¹)) (x, y) :=
    ContinuousAt.comp (f := fun p : G × G ↦ p.1 * p.2⁻¹) (g := φ) hφ
      (continuous_fst.mul continuous_snd.inv).continuousAt
  exact hsub.mul hmul

/-- Continuity of `convMulKernel φ ρ` at `(x, y)` whenever `φ` is continuous at `x * y⁻¹`
and `ρ` is continuous at `y`. -/
theorem continuousAt_convMulKernel_of_continuousAt {φ ρ : G → ℂ} {x y : G}
    (hφ : ContinuousAt φ (x * y⁻¹)) (hρy : ContinuousAt ρ y) :
    ContinuousAt (convMulKernel φ ρ) (x, y) :=
  (ContinuousAt.comp (f := fun p : G × G ↦ p.1 * p.2⁻¹) (g := φ) hφ
    (continuous_fst.mul continuous_snd.inv).continuousAt).mul
      (ContinuousAt.comp (f := Prod.snd) (g := ρ) hρy continuous_snd.continuousAt)

end KernelContinuity

/-! ### Nullity of modulus level shells and quasi-character interval-shift reduction -/

namespace ModulatedLCA

section TwistedTestFun

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (M : ModulatedLCA G)

/-- The quasi-character twisted test function `(g ↦ |g|_G ^ (-b) * φ g)` associated with shifting
the Hardy–Sobolev interval $I$ by $b \in \mathbb{R}$. -/
def twistedTestFun (b : ℝ) (φ : G → ℂ) (g : G) : ℂ :=
  ((M.modulus g ^ (-b) : ℝ) : ℂ) * φ g

/-- Evaluative formula for `twistedTestFun`. -/
@[simp, grind =]
theorem twistedTestFun_apply (b : ℝ) (φ : G → ℂ) (g : G) :
    M.twistedTestFun b φ g = ((M.modulus g ^ (-b) : ℝ) : ℂ) * φ g := rfl

/-- Crucial Section 9.3.3 identity: twisting $\varphi$ by the quasi-character $|\cdot|_G^{-b}$
leaves its value at the group identity $g = 1$ unchanged: $(|\cdot|_G^{-b}\varphi)(1) = \varphi(1)$.
-/
theorem twistedTestFun_one (b : ℝ) (φ : G → ℂ) :
    M.twistedTestFun b φ 1 = φ 1 := by
  simp [twistedTestFun, modulus_one]

/-- Continuity of `twistedTestFun b φ` when `φ` is continuous. -/
theorem continuous_twistedTestFun (b : ℝ) {φ : G → ℂ} (hφ : Continuous φ) :
    Continuous (M.twistedTestFun b φ) :=
  (Complex.continuous_ofReal.comp
    (M.continuous_modulus.rpow_const fun g ↦ Or.inl (M.modulus_ne_zero g))).mul hφ

/-- Compact support is preserved by `twistedTestFun b`. -/
theorem hasCompactSupport_twistedTestFun (b : ℝ) {φ : G → ℂ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (M.twistedTestFun b φ) :=
  hφ.mul_left

/-- Pointwise quasi-character equivariance of left translation:
if `(U_b φ)(x) = |x|_G^b * φ(x)` and `(L_g φ)(x) = φ(g⁻¹ * x)`, then
`|g|_G^(-b) * (U_b (L_g φ) x) = L_g (U_b φ) x`. -/
theorem quasiCharTwist_mul_left_pointwise (b : ℝ) (φ : G → ℂ) (g x : G) :
    ((M.modulus g ^ (-b) : ℝ) : ℂ) * (((M.modulus x ^ b : ℝ) : ℂ) * φ (g⁻¹ * x)) =
      ((M.modulus (g⁻¹ * x) ^ b : ℝ) : ℂ) * φ (g⁻¹ * x) := by
  rw [modulus_mul, modulus_inv, ← mul_assoc]
  congr 1
  norm_cast
  rw [Real.mul_rpow (inv_nonneg.2 (M.modulus_pos g).le) (M.modulus_pos x).le,
    Real.inv_rpow (M.modulus_pos g).le, Real.rpow_neg (M.modulus_pos g).le]

end TwistedTestFun

section MeasurableModulated

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (M : ModulatedLCA G)

/-- For every `t ∈ ℝ`, the modulus level shell `{g : G | |g|_G = t}` has `productHaarMeasure μ₁`
measure zero (because `{t}` has Lebesgue measure zero on `(0, ∞)`). -/
theorem measure_modulus_eq_zero (μ₁ : Measure M.normOneSubgroup) (t : ℝ) :
    M.productHaarMeasure μ₁ {g : G | M.modulus g = t} = 0 := by
  have hmeas_set : MeasurableSet {g : G | M.modulus g = t} :=
    (isClosed_eq M.continuous_modulus continuous_const).measurableSet
  have hm : Measurable (⇑M.kerProdEquiv.symm) := M.kerProdEquiv.symm.continuous.measurable
  rw [productHaarMeasure_def, Measure.map_apply hm hmeas_set]
  have hpre : (⇑M.kerProdEquiv.symm) ⁻¹' {g : G | M.modulus g = t} =
      Set.univ ×ˢ {u : ℝ≥0ˣ | ((u : ℝ≥0) : ℝ) = t} := by
    ext ⟨g₀, u⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and,
      kerProdEquiv_symm_apply, modulus_mul, modulus_sectionHom,
      show M.modulus (g₀ : G) = 1 by simp [modulus_def, M.mem_normOneSubgroup_iff.1 g₀.2], one_mul]
  rw [hpre, Measure.prod_prod]
  have hnull : nnrealUnitsHaar {u : ℝ≥0ˣ | ((u : ℝ≥0) : ℝ) = t} = 0 := by
    have hset : {u : ℝ≥0ˣ | ((u : ℝ≥0) : ℝ) = t} =
        (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) ⁻¹' {t} := rfl
    rw [hset, ← Measure.map_apply measurableEmbedding_nnrealUnits_coe.measurable
        (measurableSet_singleton t),
      map_coe_nnrealUnitsHaar, TauCeti.multHaar_def,
      withDensity_apply _ (measurableSet_singleton t)]
    have hvol : (volume.restrict (Ioi (0 : ℝ))) {t} = 0 :=
      le_antisymm ((Measure.restrict_le_self {t}).trans (by simp)) zero_le
    rw [Measure.restrict_eq_zero.2 hvol, lintegral_zero_measure]
  rw [hnull, mul_zero]

/-- A finite union of modulus level shells `⋃ t ∈ T, {g : G | |g|_G = t}` is
`productHaarMeasure μ₁`-negligible. -/
theorem measure_modulus_finset_eq_zero (μ₁ : Measure M.normOneSubgroup)
    (T : Finset ℝ) :
    M.productHaarMeasure μ₁ (⋃ t ∈ T, {g : G | M.modulus g = t}) = 0 := by
  have heq : (⋃ t ∈ T, {g : G | M.modulus g = t}) = ⋃ t ∈ (T : Set ℝ), {g : G | M.modulus g = t} :=
    rfl
  rw [heq, measure_biUnion_null_iff T.countable_toSet]
  intro t _
  exact M.measure_modulus_eq_zero μ₁ t

/-- In `G × G`, the exceptional shell set `(S × G) ∪ (G × S)` (where
`S = ⋃ t ∈ T, {g : G | |g|_G = t}` for a finite set `T ⊂ ℝ`) has `(μ_G ⊗ μ_G)`-measure zero. -/
theorem measure_prod_modulus_shells_eq_zero (μ₁ : Measure M.normOneSubgroup) [μ₁.IsHaarMeasure]
    (T : Finset ℝ) :
    let μ := M.productHaarMeasure μ₁
    let S : Set G := ⋃ t ∈ T, {g : G | M.modulus g = t}
    (μ.prod μ) ((S ×ˢ Set.univ) ∪ (Set.univ ×ˢ S)) = 0 := by
  intro μ S
  have hS : μ S = 0 := M.measure_modulus_finset_eq_zero μ₁ T
  have h1 : (μ.prod μ) (S ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, hS, zero_mul]
  have h2 : (μ.prod μ) (Set.univ ×ˢ S) = 0 := by
    rw [Measure.prod_prod, hS, mul_zero]
  exact measure_union_null h1 h2

/-- If `φ` is continuous and `ρ` is continuous away from finitely many modulus level shells
`T : Finset ℝ`, then for `μ_G`-almost every `x ∈ G` the diagonal point `(x, x)` is a point of
continuity of both `commutatorKernel φ ρ` (where it vanishes) and `convMulKernel φ ρ` (where it
equals `φ 1 * ρ x`). -/
theorem ae_continuousAt_diag_kernels (μ₁ : Measure M.normOneSubgroup)
    (T : Finset ℝ) {φ ρ : G → ℂ} (hφ : Continuous φ)
    (hρ : ∀ x : G, M.modulus x ∉ T → ContinuousAt ρ x) :
    ∀ᵐ x ∂(M.productHaarMeasure μ₁),
      ContinuousAt (commutatorKernel φ ρ) (x, x) ∧
      ContinuousAt (convMulKernel φ ρ) (x, x) ∧
      commutatorKernel φ ρ (x, x) = 0 ∧
      convMulKernel φ ρ (x, x) = φ 1 * ρ x := by
  have hnull : M.productHaarMeasure μ₁ (⋃ t ∈ T, {g : G | M.modulus g = t}) = 0 :=
    M.measure_modulus_finset_eq_zero μ₁ T
  filter_upwards [compl_mem_ae_iff.2 hnull] with x hx
  have hx_not : M.modulus x ∉ T := by
    intro hmem
    exact hx (Set.mem_biUnion hmem rfl)
  have hρx : ContinuousAt ρ x := hρ x hx_not
  exact ⟨continuousAt_commutatorKernel_of_continuousAt hφ.continuousAt hρx hρx,
    continuousAt_convMulKernel_of_continuousAt hφ.continuousAt hρx,
    commutatorKernel_diag φ ρ x, convMulKernel_diag φ ρ x⟩

/-- Conjugation invariance of the trace under the quasi-character shift isometry
`M.quasiCharTwistEquiv μ a b c s : W_{[c+a, c+b]}^{s,2}(G) ≃ₗᵢ[ℂ] W_{[a, b]}^{s,2}(G)`:
for every trace-class operator `T` on `W_{[c+a, c+b]}^{s,2}(G)`, its conjugate on
`W_{[a, b]}^{s,2}(G)` has the exact same canonical operator trace. -/
theorem operatorTrace_conj_quasiCharTwistEquiv (μ : Measure G) (a b c s : ℝ)
    (T : M.HardySobolevL2 μ (c + a) (c + b) s →L[ℂ] M.HardySobolevL2 μ (c + a) (c + b) s)
    (hT : T.nuclearENorm < ∞) :
    let U := (M.quasiCharTwistEquiv μ a b c s).toContinuousLinearEquiv
    (U.toContinuousLinearMap ∘L T ∘L U.symm.toContinuousLinearMap).operatorTrace =
      T.operatorTrace :=
  operatorTrace_conj_continuousLinearEquiv
    (M.quasiCharTwistEquiv μ a b c s).toContinuousLinearEquiv T hT

/-- Conjugation invariance of the trace under the weight-to-$L^2$ isometry
`M.hardySobolevToL2Equiv μ a b s : W_{[a, b]}^{s,2}(G) ≃ₗᵢ[ℂ] L²(G, μ; ℂ)`. -/
theorem operatorTrace_conj_hardySobolevToL2Equiv (μ : Measure G) (a b s : ℝ)
    (T : M.HardySobolevL2 μ a b s →L[ℂ] M.HardySobolevL2 μ a b s)
    (hT : T.nuclearENorm < ∞) :
    let U := (M.hardySobolevToL2Equiv μ a b s).toContinuousLinearEquiv
    (U.toContinuousLinearMap ∘L T ∘L U.symm.toContinuousLinearMap).operatorTrace =
      T.operatorTrace :=
  operatorTrace_conj_continuousLinearEquiv
    (M.hardySobolevToL2Equiv μ a b s).toContinuousLinearEquiv T hT

/-! ### Main Section 9.3.3 (Part 2) Trace Asymptotic Theorem -/

/-- **Main Section 9.3.3 (Part 2) Trace Formula and Asymptotic Expansion**
(Equations (9.3.3.9), (9.3.3.11)–(9.3.3.23)):
Let `G` be an `ℝ>0`-modulated LCA group with Haar measure `μ = M.productHaarMeasure μ₁`
where `μ₁` is a Haar measure on the compact norm-one kernel `G₁`.
Let `φ : G → ℂ` be a continuous compactly supported function admitting a finite continuous
compactly supported convolution factorization `φ = ∑ i ∈ s, ψ i ⋆_μ η i`, and let
`ρ Λ : G → ℂ` be a family of cut-off functions (for `Λ → +∞`) with `0 ≤ ε Λ`, `ε Λ * Λ → 0`,
such that eventually:
- `ρ Λ` is bounded by `1` (`‖ρ Λ g‖ ≤ 1`),
- `ρ Λ` is measurable and supported in `{g : Λ⁻¹ ≤ |g|_G ≤ Λ}` (compact by properness of
  `M.modHom`), and
- `ρ Λ g = 1` on `{g : Λ⁻¹ + ε Λ ≤ |g|_G ≤ Λ - ε Λ}`.

Then eventually as `Λ → +∞`, `C_φ ∘ M_{ρ Λ}`, `M_{ρ Λ} ∘ C_φ`, and `[M_{ρ Λ}, C_φ]` are all
trace-class on `L²(G, μ; ℂ)` with `tr([M_{ρ Λ}, C_φ]) = 0`,
`tr(C_φ ∘ M_{ρ Λ}) = tr(M_{ρ Λ} ∘ C_φ) = ∫ g, φ 1 * ρ Λ g ∂μ`, and
$$\mathrm{tr}(C_\varphi \circ M_{\rho_\Lambda}) - 2\,\mu_1(G_1)\,\varphi(1)\,\log\Lambda \to 0
  \qquad (\Lambda \to +\infty).$$ -/
theorem tendsto_operatorTrace_convMul_sub_two_log {ι : Type*} (s : Finset ι)
    (μ₁ : Measure M.normOneSubgroup) [μ₁.IsHaarMeasure]
    {φ : G → ℂ} {ψ η : ι → G → ℂ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hψ_cont : ∀ i ∈ s, Continuous (ψ i)) (hψ_supp : ∀ i ∈ s, HasCompactSupport (ψ i))
    (hη_cont : ∀ i ∈ s, Continuous (η i)) (hη_supp : ∀ i ∈ s, HasCompactSupport (η i))
    (hfac_pt : ∀ x : G, φ x = ∑ i ∈ s, ∫ y, ψ i y * η i (y⁻¹ * x) ∂(M.productHaarMeasure μ₁))
    {ε : ℝ → ℝ} (hε_nn : ∀ᶠ Λ in atTop, 0 ≤ ε Λ)
    (hε_mul : Tendsto (fun Λ : ℝ ↦ ε Λ * Λ) atTop (𝓝 0))
    (ρ : ℝ → G → ℂ)
    (hρ_meas : ∀ᶠ Λ in atTop, AEStronglyMeasurable (ρ Λ) (M.productHaarMeasure μ₁))
    (hρ_bound : ∀ᶠ Λ in atTop, ∀ g, ‖ρ Λ g‖ ≤ 1)
    (hρ_supp : ∀ᶠ Λ in atTop, ∀ g, M.modulus g < Λ⁻¹ ∨ Λ < M.modulus g → ρ Λ g = 0)
    (hρ_one : ∀ᶠ Λ in atTop, ∀ g,
      Λ⁻¹ + ε Λ ≤ M.modulus g → M.modulus g ≤ Λ - ε Λ → ρ Λ g = 1) :
    let μ := M.productHaarMeasure μ₁
    let hφ1 := hφ_cont.integrable_of_hasCompactSupport (μ := μ) hφ_supp
    let Cφ := Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hφ1.toL1 φ)
    (∀ᶠ Λ in atTop, ∃ hρInf : MemLp (ρ Λ) ∞ μ,
      let Mρ := Lp.multiplicationOperator (E := ℂ) (hρInf.toLp (ρ Λ))
      (Cφ ∘L Mρ).nuclearENorm < ∞ ∧
      (Mρ ∘L Cφ).nuclearENorm < ∞ ∧
      (Mρ ∘L Cφ - Cφ ∘L Mρ).nuclearENorm < ∞ ∧
      (Cφ ∘L Mρ).operatorTrace = ∫ g, φ 1 * ρ Λ g ∂μ ∧
      (Mρ ∘L Cφ).operatorTrace = ∫ g, φ 1 * ρ Λ g ∂μ ∧
      (Mρ ∘L Cφ - Cφ ∘L Mρ).operatorTrace = 0) ∧
    Tendsto
      (fun Λ : ℝ ↦
        (∫ g, φ 1 * ρ Λ g ∂μ) - φ 1 * ((2 * Real.log Λ * μ₁.real Set.univ : ℝ) : ℂ))
      atTop (𝓝 0) := by
  intro μ hφ1 Cφ
  have hcomp_annulus (Λ : ℝ) (hΛ : 1 < Λ) :
      IsCompact {g : G | Λ⁻¹ ≤ M.modulus g ∧ M.modulus g ≤ Λ} := by
    have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
    have hinv_pos : 0 < Λ⁻¹ := inv_pos.2 hΛ0
    let K_units : Set ℝ≥0ˣ :=
      (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) ⁻¹' Icc Λ⁻¹ Λ
    have hK_units_compact : IsCompact K_units := by
      have hsub : Icc Λ⁻¹ Λ ⊆ Set.range (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) := by
        intro r hr
        exact ⟨nnrealUnitsOfPos (hinv_pos.trans_le hr.1), rfl⟩
      exact isOpenEmbedding_nnrealUnits_coe.isCompact_preimage_iff hsub |>.2 isCompact_Icc
    have heq : {g : G | Λ⁻¹ ≤ M.modulus g ∧ M.modulus g ≤ Λ} = M.modHom ⁻¹' K_units := by
      ext g; simp [K_units, modulus_def]
    rw [heq]
    exact M.isProperMap_modHom.isCompact_preimage hK_units_compact
  have hρ_int : ∀ᶠ Λ in atTop, Integrable (ρ Λ) μ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hρ_meas, hρ_bound, hρ_supp] with
      Λ hΛ hm hbd hsupp
    have hK := hcomp_annulus Λ hΛ
    refine Integrable.mono' (integrable_indicator_iff hK.measurableSet |>.2
      (integrableOn_const (C := (1 : ℝ)) hK.measure_lt_top.ne)) hm (.of_forall fun g ↦ ?_)
    by_cases hg : g ∈ {g : G | Λ⁻¹ ≤ M.modulus g ∧ M.modulus g ≤ Λ}
    · rw [Set.indicator_of_mem hg]; exact hbd g
    · rw [Set.indicator_of_notMem hg]
      have h0 : ρ Λ g = 0 := hsupp g (by
        simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hg; exact hg)
      simp [h0]
  refine ⟨?_, M.tendsto_cutoff_integral_sub_two_log_mul μ₁ hε_nn hε_mul (φ 1) ρ
    hρ_int hρ_bound hρ_supp hρ_one⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), hρ_meas, hρ_bound, hρ_supp] with
    Λ hΛ hm hbd hsupp
  have hK := hcomp_annulus Λ hΛ
  have hρInf : MemLp (ρ Λ) ∞ μ := memLp_top_of_bound hm 1 (.of_forall hbd)
  have hρ2 : MemLp (ρ Λ) 2 μ := by
    have hdom : MemLp ({g : G | Λ⁻¹ ≤ M.modulus g ∧ M.modulus g ≤ Λ}.indicator
        (fun _ ↦ (1 : ℝ))) 2 μ :=
      memLp_indicator_const 2 hK.measurableSet.nullMeasurableSet (1 : ℝ)
        (Or.inr hK.measure_lt_top.ne)
    refine hdom.mono' hm (.of_forall fun g ↦ ?_)
    by_cases hg : g ∈ {g : G | Λ⁻¹ ≤ M.modulus g ∧ M.modulus g ≤ Λ}
    · rw [Set.indicator_of_mem hg]; exact hbd g
    · rw [Set.indicator_of_notMem hg]
      have h0 : ρ Λ g = 0 := hsupp g (by
        simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hg; exact hg)
      simp [h0]
  have hρ_cs : HasCompactSupport (ρ Λ) := by
    refine HasCompactSupport.of_support_subset_isCompact hK fun g hg ↦ ?_
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hnot
    exact hg (hsupp g hnot)
  exact ⟨hρInf, traceClass_and_operatorTrace_of_continuous_factorization (μ := μ) s
    hφ_cont hφ_supp hψ_cont hψ_supp hη_cont hη_supp hfac_pt hρ2 hρInf hρ_cs⟩

end MeasurableModulated

end ModulatedLCA

/-! ### Domain-authentic non-vacuity witness on `Circle × ℝ≥0ˣ` -/

section CircleProdWitness

/-- Concrete $\mathbb{R}_{>0}$-modulated LCA group $G = \mathrm{Circle} \times \mathbb{R}_{>0}$
with module projection `Prod.snd` and section `t ↦ (1, t)`. -/
def circleProdModulatedLCA : ModulatedLCA (Circle × ℝ≥0ˣ) where
  modHom :=
    { toMonoidHom := MonoidHom.snd Circle ℝ≥0ˣ
      continuous_toFun := continuous_snd }
  isProperMap_modHom := by
    have : LocallyCompactSpace ℝ≥0ˣ := isOpenEmbedding_nnrealUnits_coe.locallyCompactSpace
    refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_snd, fun K hK ↦ ?_⟩
    have hpre : ((MonoidHom.snd Circle ℝ≥0ˣ : Circle × ℝ≥0ˣ → ℝ≥0ˣ) ⁻¹' K) = Set.univ ×ˢ K := by
      ext p; simp
    change IsCompact ((MonoidHom.snd Circle ℝ≥0ˣ : Circle × ℝ≥0ˣ → ℝ≥0ˣ) ⁻¹' K)
    rw [hpre]
    exact isCompact_univ.prod hK
  sectionHom :=
    { toMonoidHom := MonoidHom.inr Circle ℝ≥0ˣ
      continuous_toFun := continuous_const.prodMk continuous_id }
  modHom_sectionHom := fun _ ↦ rfl

/-- Explicit continuous radial trapezoidal cut-off function `radialTentCutoff Λ ε` on `ℝ`, equal
to `0` outside `[Λ⁻¹, Λ]`, equal to `1` on `[Λ⁻¹ + ε, Λ - ε]`, bounded in `[0, 1]`, and linearly
interpolating on the two boundary shells of width `ε > 0`. -/
def radialTentCutoff (Λ ε r : ℝ) : ℝ :=
  if ε ≤ 0 then 0
  else max 0 (min 1 (min ((r - Λ⁻¹) / ε) ((Λ - r) / ε)))

/-- Continuity of `radialTentCutoff Λ ε` on `ℝ`. -/
theorem continuous_radialTentCutoff (Λ ε : ℝ) : Continuous (radialTentCutoff Λ ε) := by
  unfold radialTentCutoff
  split_ifs
  · exact continuous_const
  · exact continuous_const.max <| continuous_const.min <|
      ((continuous_id.sub continuous_const).div_const ε).min
        ((continuous_const.sub continuous_id).div_const ε)

/-- `radialTentCutoff Λ ε r` lies in `[0, 1]` for all `r`. -/
theorem radialTentCutoff_mem_Icc (Λ ε r : ℝ) :
    0 ≤ radialTentCutoff Λ ε r ∧ radialTentCutoff Λ ε r ≤ 1 := by
  unfold radialTentCutoff
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `radialTentCutoff Λ ε r = 0` outside `[Λ⁻¹, Λ]`. -/
theorem radialTentCutoff_eq_zero_of_outside {Λ ε r : ℝ} (hε : 0 < ε)
    (hr : r < Λ⁻¹ ∨ Λ < r) : radialTentCutoff Λ ε r = 0 := by
  unfold radialTentCutoff
  rw [ite_eq_right hε.not_ge]
  refine max_eq_left ?_
  rcases hr with hlt | hgt
  · exact (min_le_right _ _).trans <| (min_le_left _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  · exact (min_le_right _ _).trans <| (min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

/-- `radialTentCutoff Λ ε r = 1` on `[Λ⁻¹ + ε, Λ - ε]`. -/
theorem radialTentCutoff_eq_one_of_inside {Λ ε r : ℝ} (hε : 0 < ε)
    (hr1 : Λ⁻¹ + ε ≤ r) (hr2 : r ≤ Λ - ε) : radialTentCutoff Λ ε r = 1 := by
  unfold radialTentCutoff
  rw [ite_eq_right hε.not_ge]
  have h1 : 1 ≤ (r - Λ⁻¹) / ε := (one_le_div hε).2 (by linarith)
  have h2 : 1 ≤ (Λ - r) / ε := (one_le_div hε).2 (by linarith)
  rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

/-- **Joint intended-domain non-vacuity witness** on $G = \mathrm{Circle} \times \mathbb{R}_{>0}$:
taking Haar measure on $G_1 = \ker |\cdot|_G \simeq \mathrm{Circle}$, a nonzero continuous
compactly supported test function $\varphi = \psi \star \psi$ with $\varphi(1) > 0$, and the
continuous radial cut-offs $\rho_\Lambda(g) = \mathrm{radialTentCutoff}(\Lambda, \Lambda^{-2},
|g|_G)$, every hypothesis of `ModulatedLCA.tendsto_operatorTrace_convMul_sub_two_log` is jointly
satisfied:
1. $C_\varphi \circ M_{\rho_\Lambda}$, $M_{\rho_\Lambda} \circ C_\varphi$, and
   $[M_{\rho_\Lambda}, C_\varphi]$ are trace-class on $L^2(\mathrm{Circle} \times \mathbb{R}_{>0})$;
2. $\mathrm{tr}([M_{\rho_\Lambda}, C_\varphi]) = 0$;
3. $\varphi(1) \ne 0$, and $\mathrm{tr}(C_\varphi \circ M_{\rho_\Lambda}) -
   2 \mu_1(G_1) \varphi(1) \log \Lambda \to 0$ as $\Lambda \to +\infty$. -/
theorem circleProdModulatedLCA_trace_asymptotic_witness :
    ∃ (μ₁ : Measure circleProdModulatedLCA.normOneSubgroup) (_ : μ₁.IsHaarMeasure)
      (φ : Circle × ℝ≥0ˣ → ℂ) (ρ : ℝ → Circle × ℝ≥0ˣ → ℂ)
      (hφ1 : Integrable φ (circleProdModulatedLCA.productHaarMeasure μ₁)),
      φ 1 ≠ 0 ∧
      (∀ᶠ Λ in atTop, ∃ hρInf : MemLp (ρ Λ) ∞ (circleProdModulatedLCA.productHaarMeasure μ₁),
        let μ := circleProdModulatedLCA.productHaarMeasure μ₁
        let Cφ := Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hφ1.toL1 φ)
        let Mρ := Lp.multiplicationOperator (E := ℂ) (hρInf.toLp (ρ Λ))
        (Cφ ∘L Mρ).nuclearENorm < ∞ ∧
        (Mρ ∘L Cφ).nuclearENorm < ∞ ∧
        (Mρ ∘L Cφ - Cφ ∘L Mρ).nuclearENorm < ∞ ∧
        (Cφ ∘L Mρ).operatorTrace = ∫ g, φ 1 * ρ Λ g ∂μ ∧
        (Mρ ∘L Cφ).operatorTrace = ∫ g, φ 1 * ρ Λ g ∂μ ∧
        (Mρ ∘L Cφ - Cφ ∘L Mρ).operatorTrace = 0) ∧
      Tendsto
        (fun Λ : ℝ ↦
          (∫ g, φ 1 * ρ Λ g ∂(circleProdModulatedLCA.productHaarMeasure μ₁)) -
            φ 1 * ((2 * Real.log Λ * μ₁.real Set.univ : ℝ) : ℂ))
        atTop (𝓝 0) := by
  let M := circleProdModulatedLCA
  let μ₁ : Measure M.normOneSubgroup := Measure.haar
  have : μ₁.IsHaarMeasure := inferInstance
  let μ := M.productHaarMeasure μ₁
  let ψ_real : Circle × ℝ≥0ˣ → ℝ := fun g ↦ radialTentCutoff 2 (1 / 4) (M.modulus g)
  let ψ : Circle × ℝ≥0ˣ → ℂ := fun g ↦ (ψ_real g : ℂ)
  have hψ_real_cont : Continuous ψ_real :=
    (continuous_radialTentCutoff 2 (1 / 4)).comp M.continuous_modulus
  have hψ_cont : Continuous ψ := Complex.continuous_ofReal.comp hψ_real_cont
  have hψ_real_nn : ∀ g, 0 ≤ ψ_real g := fun g ↦ (radialTentCutoff_mem_Icc 2 (1 / 4) _).1
  have hψ_real_one : ψ_real 1 = 1 := by
    dsimp only [ψ_real]
    rw [M.modulus_one]
    exact radialTentCutoff_eq_one_of_inside (by norm_num) (by norm_num) (by norm_num)
  have hK : IsCompact {g : Circle × ℝ≥0ˣ | (2 : ℝ)⁻¹ ≤ M.modulus g ∧ M.modulus g ≤ 2} := by
    let K_units : Set ℝ≥0ˣ := (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) ⁻¹' Icc (2 : ℝ)⁻¹ 2
    have hK_u : IsCompact K_units :=
      isOpenEmbedding_nnrealUnits_coe.isCompact_preimage_iff (fun r hr ↦
        ⟨nnrealUnitsOfPos (by linarith [hr.1]), rfl⟩) |>.2 isCompact_Icc
    have heq : {g : Circle × ℝ≥0ˣ | (2 : ℝ)⁻¹ ≤ M.modulus g ∧ M.modulus g ≤ 2} =
        M.modHom ⁻¹' K_units := by ext g; simp [K_units, ModulatedLCA.modulus_def]
    rw [heq]
    exact M.isProperMap_modHom.isCompact_preimage hK_u
  have hψ_real_supp : HasCompactSupport ψ_real := by
    refine HasCompactSupport.of_support_subset_isCompact hK fun g hg ↦ ?_
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hnot
    exact hg (radialTentCutoff_eq_zero_of_outside (by norm_num) hnot)
  have hψ_supp : HasCompactSupport ψ := hψ_real_supp.comp_left Complex.ofReal_zero
  let φ : Circle × ℝ≥0ˣ → ℂ := fun x ↦ ∫ y, ψ y * ψ (y⁻¹ * x) ∂μ
  have hF_cont : Continuous (Function.uncurry fun x y : Circle × ℝ≥0ˣ ↦ ψ y * ψ (y⁻¹ * x)) :=
    (hψ_cont.comp continuous_snd).mul (hψ_cont.comp (continuous_snd.inv.mul continuous_fst))
  have hF_supp : ∀ x y : Circle × ℝ≥0ˣ, ψ y * ψ (y⁻¹ * x) ≠ 0 →
      y ∈ tsupport ψ ∧ y⁻¹ * x ∈ tsupport ψ := fun x y hxy ↦
    ⟨subset_tsupport _ (left_ne_zero_of_mul hxy), subset_tsupport _ (right_ne_zero_of_mul hxy)⟩
  have hφ_cont : Continuous φ :=
    TauCeti.continuous_integral_of_compact_support μ hψ_supp hF_cont
      fun x y hxy ↦ (hF_supp x y hxy).1
  have hφ_supp : HasCompactSupport φ :=
    TauCeti.hasCompactSupport_integral_of_inv_mul_mem μ hψ_supp hψ_supp hF_supp
  have hφ_one_ne : φ 1 ≠ 0 := by
    have hreal_eq : φ 1 = ((∫ y, ψ_real y * ψ_real y⁻¹ ∂μ : ℝ) : ℂ) := by
      dsimp only [φ, ψ]
      simp_rw [mul_one, ← Complex.ofReal_mul]
      exact integral_ofReal
    rw [hreal_eq, Complex.ofReal_ne_zero]
    have hcont_prod : Continuous (fun y : Circle × ℝ≥0ˣ ↦ ψ_real y * ψ_real y⁻¹) :=
      hψ_real_cont.mul (hψ_real_cont.comp continuous_inv)
    have hsupp_prod : HasCompactSupport (fun y : Circle × ℝ≥0ˣ ↦ ψ_real y * ψ_real y⁻¹) :=
      hψ_real_supp.mul_right
    have hnn_prod : (0 : Circle × ℝ≥0ˣ → ℝ) ≤ fun y ↦ ψ_real y * ψ_real y⁻¹ := fun y ↦
      mul_nonneg (hψ_real_nn y) (hψ_real_nn y⁻¹)
    have hone_ne : (fun y : Circle × ℝ≥0ˣ ↦ ψ_real y * ψ_real y⁻¹) 1 ≠ 0 := by
      simp [hψ_real_one]
    exact (hcont_prod.integral_pos_of_hasCompactSupport_nonneg_ne_zero hsupp_prod hnn_prod
      hone_ne).ne'
  let ε : ℝ → ℝ := fun Λ ↦ Λ ^ (-2 : ℤ)
  let ρ : ℝ → Circle × ℝ≥0ˣ → ℂ := fun Λ g ↦ ((radialTentCutoff Λ (ε Λ) (M.modulus g) : ℝ) : ℂ)
  have hε_nn : ∀ᶠ Λ in atTop, 0 ≤ ε Λ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    exact zpow_nonneg hΛ.le (-2)
  have hε_mul : Tendsto (fun Λ : ℝ ↦ ε Λ * Λ) atTop (𝓝 0) := by
    have hinv : Tendsto (fun Λ : ℝ ↦ Λ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    dsimp only [ε]
    rw [zpow_neg, zpow_two]
    field_simp [hΛ.ne']
  have hρ_meas : ∀ᶠ Λ in atTop, AEStronglyMeasurable (ρ Λ) μ :=
    .of_forall fun Λ ↦ (Complex.continuous_ofReal.comp
      ((continuous_radialTentCutoff Λ (ε Λ)).comp M.continuous_modulus)).aestronglyMeasurable
  have hρ_bound : ∀ᶠ Λ in atTop, ∀ g, ‖ρ Λ g‖ ≤ 1 :=
    .of_forall fun Λ g ↦ by
      dsimp only [ρ]
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (radialTentCutoff_mem_Icc Λ (ε Λ) _).1]
      exact (radialTentCutoff_mem_Icc Λ (ε Λ) _).2
  have hρ_supp : ∀ᶠ Λ in atTop, ∀ g, M.modulus g < Λ⁻¹ ∨ Λ < M.modulus g → ρ Λ g = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ g hg
    have hε_pos : 0 < ε Λ := zpow_pos hΛ (-2)
    dsimp only [ρ]
    rw [radialTentCutoff_eq_zero_of_outside hε_pos hg, Complex.ofReal_zero]
  have hρ_one : ∀ᶠ Λ in atTop, ∀ g,
      Λ⁻¹ + ε Λ ≤ M.modulus g → M.modulus g ≤ Λ - ε Λ → ρ Λ g = 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ g h1 h2
    have hε_pos : 0 < ε Λ := zpow_pos hΛ (-2)
    dsimp only [ρ]
    rw [radialTentCutoff_eq_one_of_inside hε_pos h1 h2, Complex.ofReal_one]
  have hmain := M.tendsto_operatorTrace_convMul_sub_two_log (s := ({()} : Finset Unit)) μ₁
    (ψ := fun _ ↦ ψ) (η := fun _ ↦ ψ)
    hφ_cont hφ_supp (fun _ _ ↦ hψ_cont) (fun _ _ ↦ hψ_supp)
    (fun _ _ ↦ hψ_cont) (fun _ _ ↦ hψ_supp)
    (fun x ↦ by simp [φ, μ]) hε_nn hε_mul ρ hρ_meas hρ_bound hρ_supp hρ_one
  exact ⟨μ₁, inferInstance, φ, ρ, hφ_cont.integrable_of_hasCompactSupport hφ_supp,
    hφ_one_ne, hmain.1, hmain.2⟩

end CircleProdWitness

end MeasureTheory
