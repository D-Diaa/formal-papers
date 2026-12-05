/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1_1.Duality
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1_1.FourierLCA
public import Mathlib.Analysis.InnerProductSpace.Completion
public import TauCeti.Analysis.Fourier.AddCircle

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Sobolev Spaces of Hausdorff Locally Compact Abelian Groups

This module assembles the frequency-side theory of Sobolev spaces $H_w^s(G, \mu_G)$ on a Hausdorff
locally compact abelian group $G$ equipped with a Haar measure $\mu_G$, a Plancherel dual measure
$\mu_{\widehat{G}}$ on the Pontryagin dual $\widehat{G}$, and a continuous nonnegative Sobolev
weight $w : \widehat{G} \to [0, \infty)$ satisfying
$w(\chi_1 \chi_2) \le C_w(w(\chi_1) + w(\chi_2))$ for some constant $C_w > 0$. The space
$H_w^s(G, \mu_G)$ is realized on the frequency side as the weighted Hilbert space
$$H_w^s(G, \mu_G) = L^2\bigl(\widehat{G}, (1 +
w(\chi)^2)^{s/2}\,\mathrm{d}\mu_{\widehat{G}}(\chi)\bigr).$$
All definitions and theorems are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `PaperLib.MeasureTheory`.

1. **Completion of $C_c(\widehat{G}, \mathbb{C})$ under the Sobolev norm**:
   `PaperLib.MeasureTheory.CcSobolevPre` equips $C_c(\widehat{G}, \mathbb{C})$ with the Sobolev
   inner product
   $\langle \varphi, \psi \rangle_{w,s} = \int_{\widehat{G}} \overline{\varphi(\chi)}\,\psi(\chi)\,
   (1 + w(\chi)^2)^{s/2}\,\mathrm{d}\mu_{\widehat{G}}(\chi)$, and
   `PaperLib.MeasureTheory.ccSobolevCompletionEquiv` identifies its Hilbert-space completion
   `UniformSpace.Completion (CcSobolevPre μDual w s)` canonically and isometrically with
   `LCASobolevSpace μDual w s`.
2. **Continuous $L^2$ inclusion, Sobolev embedding into $C_0(G, \mathbb{C})$, and duality**:
   * `PaperLib.MeasureTheory.lcaSobolevToL2CLM`,
     `PaperLib.MeasureTheory.norm_lcaSobolevToL2CLM_le`,
     `PaperLib.MeasureTheory.opNorm_lcaSobolevToL2CLM_le`,
     `PaperLib.MeasureTheory.lcaSobolevToL2CLM_injective`, and
     `PaperLib.MeasureTheory.lcaSobolevToL2CLM_comp_sobolevInclusionCLM`: contractive injective
     continuous linear inclusion $H_w^s(G, \mu_G) \hookrightarrow L^2(G, \mu_G)$ for $s \ge 0$,
     compatible with the scale inclusions $H_w^{s'}(G, \mu_G) \hookrightarrow H_w^s(G, \mu_G)$
     ($s \le s'$).
   * `PaperLib.MeasureTheory.lcaSobolev_cc_norm_sq`: recovery of the defining Fourier-side Sobolev
     norm formula $\|f\|_{H_w^s}^2 = \int_{\widehat{G}} |\hat{f}(\chi)|^2 (1 + w(\chi)^2)^{s/2}\,
     \mathrm{d}\mu_{\widehat{G}}(\chi)$ on compactly supported continuous functions $f \in C_c(G)$.
   * `PaperLib.MeasureTheory.lcaSobolevToC0CLM`,
     `PaperLib.MeasureTheory.norm_lcaSobolevToC0CLM_le`,
     `PaperLib.MeasureTheory.exists_pos_bound_lcaSobolevToC0CLM`,
     `PaperLib.MeasureTheory.lcaSobolevToC0CLM_ae_eq`,
     `PaperLib.MeasureTheory.existsUnique_c0_rep_of_lcaSobolev`, and
     `PaperLib.MeasureTheory.lcaSobolevToC0CLM_injective`: continuous injective Sobolev embedding
     $H_w^s(G, \mu_G) \hookrightarrow C_0(G, \mathbb{C})$ whenever $(1 + w^2)^{-s/2} \in
     L^1(\widehat{G}, \mu_{\widehat{G}})$, with explicit positive constant
     $C(w, s) = (\int_{\widehat{G}} (1 + w(\chi)^2)^{-s/2}\,\mathrm{d}\mu_{\widehat{G}})^{1/2}$
     and unique continuous vanishing-at-infinity representatives for $s \ge 0$.
3. **Concrete instantiation on the circle group**:
   `PaperLib.MeasureTheory.CircleLCA` ($G = \mathrm{Multiplicative}(\mathbb{R}/\mathbb{Z})$) with
   normalized Haar probability measure `PaperLib.MeasureTheory.circleHaarMeasure`, counting
   Plancherel measure `Measure.count` on $\widehat{G} \cong \mathbb{Z}$, and linear frequency
   weight `PaperLib.MeasureTheory.circleSobolevWeight` ($w(\chi_n) = |n|$), establishing
   unconditional Plancherel unitarity (`PaperLib.MeasureTheory.isPlancherelMeasure_circle`) and
   integrability of $(1 + w^2)^{-s/2}$ for $s > 1$
   (`PaperLib.MeasureTheory.integrable_circleSobolevFactor_neg`).

## Main definitions

* `PaperLib.MeasureTheory.CcSobolevPre`, `PaperLib.MeasureTheory.CcSobolevPre.ofCc`,
  `PaperLib.MeasureTheory.CcSobolevPre.toLpFun`,
  `PaperLib.MeasureTheory.CcSobolevPre.toLpLinearMap`,
  `PaperLib.MeasureTheory.ccSobolevCore`, `PaperLib.MeasureTheory.ccSobolevToLp`,
  `PaperLib.MeasureTheory.ccSobolevCompletionEquiv`: pre-Hilbert structure on
  $C_c(\widehat{G}, \mathbb{C})$ and isometric identification of its completion with
  `LCASobolevSpace μDual w s`.
* `PaperLib.MeasureTheory.lcaSobolevToL2CLM`, `PaperLib.MeasureTheory.lcaSobolevToC0CLM`:
  continuous linear embeddings $H_w^s(G, \mu_G) \to L^2(G, \mu_G)$ and
  $H_w^s(G, \mu_G) \to C_0(G, \mathbb{C})$.
* `PaperLib.MeasureTheory.CircleLCA`, `PaperLib.MeasureTheory.circleHaarMeasure`,
  `PaperLib.MeasureTheory.circleSobolevWeight`: circle group, normalized Haar probability measure,
  and linear frequency weight.

## Main results

* `PaperLib.MeasureTheory.ccSobolevPre_norm_sq`,
  `PaperLib.MeasureTheory.ccSobolevToLp_coeFn`,
  `PaperLib.MeasureTheory.denseRange_ccSobolevToLp`,
  `PaperLib.MeasureTheory.ccSobolevCompletionEquiv_coe`: Sobolev norm-squared formula, density
  of $C_c(\widehat{G}, \mathbb{C})$ in $H_w^s(G, \mu_G)$, and extension characterization of the
  completion isomorphism.
* `PaperLib.MeasureTheory.norm_lcaSobolevToL2CLM_le`,
  `PaperLib.MeasureTheory.opNorm_lcaSobolevToL2CLM_le`,
  `PaperLib.MeasureTheory.lcaSobolevToL2CLM_injective`,
  `PaperLib.MeasureTheory.lcaSobolevToL2CLM_comp_sobolevInclusionCLM`,
  `PaperLib.MeasureTheory.lcaSobolev_cc_norm_sq`: contractive $L^2$ embedding and Fourier-side
  norm formula on $C_c(G, \mathbb{C})$.
* `PaperLib.MeasureTheory.norm_lcaSobolevToC0CLM_le`,
  `PaperLib.MeasureTheory.exists_pos_bound_lcaSobolevToC0CLM`,
  `PaperLib.MeasureTheory.lcaSobolevToC0CLM_ae_eq`,
  `PaperLib.MeasureTheory.existsUnique_c0_rep_of_lcaSobolev`,
  `PaperLib.MeasureTheory.lcaSobolevToC0CLM_injective`: Sobolev embedding into $C_0(G, \mathbb{C})$
  with explicit sup-norm bound and unique continuous representatives.
* `PaperLib.MeasureTheory.integral_circleHaarMeasure`,
  `PaperLib.MeasureTheory.isPlancherelMeasure_circle`,
  `PaperLib.MeasureTheory.integrable_circleSobolevFactor_neg`: circle-Haar pullback formula,
  unconditional Plancherel theorem, and negative-factor integrability on `CircleLCA` for $s > 1$.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Ch. 4, 9,
  ISBN 0-07-100276-6.
* [J. B. Conway, *A course in functional analysis*][conway1990] (1990), Springer-Verlag, New York,
  Ch. I, ISBN 0-387-97245-5, Zbl 0706.46003.
* [W. Rudin, *Functional analysis*][rudin1991] (1991), McGraw-Hill, New York, Ch. 7, ISBN
  0-07-054236-8, Zbl 0867.46001.
* [D. L. Cohn, *Measure Theory*][cohn2013measure] (2013), Birkhäuser / Springer New York, Ch. 9,
  doi:10.1007/978-1-4614-6956-8, ISBN 9781461469551.

## Tags

locally compact abelian group, Pontryagin duality, Sobolev space, Plancherel theorem,
Sobolev embedding
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace CompactlySupported ZeroAtInfty

namespace PaperLib.MeasureTheory

/-! ### Completion of `C_c(PontryaginDual G, ℂ)` under the Sobolev norm -/

section Completion

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [MeasurableSpace (PontryaginDual G)] (μDual : Measure (PontryaginDual G))
  (w : PontryaginDual G → ℝ) (s : ℝ)

/-- Wrapper around `C_c(PontryaginDual G, ℂ)` equipped with the Sobolev inner product and seminorm
induced by `LCASobolevSpace μDual w s = Lp ℂ 2 (sobolevMeasure μDual w s)`. -/
structure CcSobolevPre (μDual : Measure (PontryaginDual G))
    (w : PontryaginDual G → ℝ) (s : ℝ) where
  /-- The underlying compactly supported continuous function on `PontryaginDual G`. -/
  toCompactlySupported : C_c(PontryaginDual G, ℂ)

namespace CcSobolevPre

variable {μDual w s}

/-- View a compactly supported continuous function on `PontryaginDual G` inside `CcSobolevPre`. -/
@[expose]
def ofCc (f : C_c(PontryaginDual G, ℂ)) : CcSobolevPre μDual w s := ⟨f⟩

/-- The underlying compactly supported continuous function of `ofCc f` is `f`. -/
@[simp]
theorem toCompactlySupported_ofCc (f : C_c(PontryaginDual G, ℂ)) :
    (ofCc (μDual := μDual) (w := w) (s := s) f).toCompactlySupported = f := rfl

/-- Extensionality for `CcSobolevPre`: two elements are equal when their underlying compactly
supported continuous functions agree. -/
@[ext]
theorem ext {f g : CcSobolevPre μDual w s}
    (h : f.toCompactlySupported = g.toCompactlySupported) : f = g := by
  cases f; cases g; congr

instance : Zero (CcSobolevPre μDual w s) := ⟨⟨0⟩⟩

instance : Add (CcSobolevPre μDual w s) :=
  ⟨fun f g ↦ ⟨f.toCompactlySupported + g.toCompactlySupported⟩⟩

instance : Neg (CcSobolevPre μDual w s) := ⟨fun f ↦ ⟨-f.toCompactlySupported⟩⟩

instance : Sub (CcSobolevPre μDual w s) :=
  ⟨fun f g ↦ ⟨f.toCompactlySupported - g.toCompactlySupported⟩⟩

instance : SMul ℂ (CcSobolevPre μDual w s) := ⟨fun c f ↦ ⟨c • f.toCompactlySupported⟩⟩

/-- The underlying compactly supported continuous function of `0 : CcSobolevPre μDual w s`
is `0`. -/
@[simp] theorem toCompactlySupported_zero :
    (0 : CcSobolevPre μDual w s).toCompactlySupported = 0 := rfl

/-- Addition in `CcSobolevPre` commutes with forgetting to `C_c(PontryaginDual G, ℂ)`. -/
@[simp] theorem toCompactlySupported_add (f g : CcSobolevPre μDual w s) :
    (f + g).toCompactlySupported = f.toCompactlySupported + g.toCompactlySupported := rfl

/-- Negation in `CcSobolevPre` commutes with forgetting to `C_c(PontryaginDual G, ℂ)`. -/
@[simp] theorem toCompactlySupported_neg (f : CcSobolevPre μDual w s) :
    (-f).toCompactlySupported = -f.toCompactlySupported := rfl

/-- Subtraction in `CcSobolevPre` commutes with forgetting to `C_c(PontryaginDual G, ℂ)`. -/
@[simp] theorem toCompactlySupported_sub (f g : CcSobolevPre μDual w s) :
    (f - g).toCompactlySupported = f.toCompactlySupported - g.toCompactlySupported := rfl

/-- Complex scalar multiplication in `CcSobolevPre` commutes with forgetting to
`C_c(PontryaginDual G, ℂ)`. -/
@[simp] theorem toCompactlySupported_smul (c : ℂ) (f : CcSobolevPre μDual w s) :
    (c • f).toCompactlySupported = c • f.toCompactlySupported := rfl

instance : AddCommGroup (CcSobolevPre μDual w s) where
  add_assoc f g h := CcSobolevPre.ext (by simp [add_assoc])
  zero_add f := CcSobolevPre.ext (by simp)
  add_zero f := CcSobolevPre.ext (by simp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := CcSobolevPre.ext (by simp)
  add_comm f g := CcSobolevPre.ext (by simp [add_comm])
  sub_eq_add_neg f g := CcSobolevPre.ext (by simp [sub_eq_add_neg])

instance : Module ℂ (CcSobolevPre μDual w s) where
  one_smul f := CcSobolevPre.ext (by ext χ; change (1 : ℂ) * f.toCompactlySupported χ = _; simp)
  mul_smul c₁ c₂ f := CcSobolevPre.ext (by
    ext χ
    change (c₁ * c₂) * f.toCompactlySupported χ = c₁ * (c₂ * f.toCompactlySupported χ)
    ring)
  smul_zero c := CcSobolevPre.ext (by ext χ; change c * (0 : ℂ) = 0; simp)
  smul_add c f g := CcSobolevPre.ext (by
    ext χ
    change c * (f.toCompactlySupported χ + g.toCompactlySupported χ) =
      c * f.toCompactlySupported χ + c * g.toCompactlySupported χ
    ring)
  add_smul c₁ c₂ f := CcSobolevPre.ext (by
    ext χ
    change (c₁ + c₂) * f.toCompactlySupported χ =
      c₁ * f.toCompactlySupported χ + c₂ * f.toCompactlySupported χ
    ring)
  zero_smul f := CcSobolevPre.ext (by ext χ; change (0 : ℂ) * f.toCompactlySupported χ = 0; simp)

/-- Membership of `f.toCompactlySupported` in `L^2(sobolevMeasure μDual w s)`. -/
theorem memLp_toCompactlySupported [BorelSpace (PontryaginDual G)]
    [IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s)]
    (f : CcSobolevPre μDual w s) :
    MemLp (f.toCompactlySupported : PontryaginDual G → ℂ) 2 (sobolevMeasure μDual w s) :=
  f.toCompactlySupported.continuous.memLp_of_hasCompactSupport
    f.toCompactlySupported.hasCompactSupport

/-- The underlying `L^2` class of `f : CcSobolevPre μDual w s`. -/
@[expose]
def toLpFun [BorelSpace (PontryaginDual G)]
    [IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s)]
    (f : CcSobolevPre μDual w s) : LCASobolevSpace μDual w s :=
  (memLp_toCompactlySupported f).toLp (f.toCompactlySupported : PontryaginDual G → ℂ)

/-- Almost-everywhere equality between the `L^2` class `toLpFun f` and the underlying continuous
function `f.toCompactlySupported` with respect to `sobolevMeasure μDual w s`. -/
theorem toLpFun_coeFn [BorelSpace (PontryaginDual G)]
    [IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s)]
    (f : CcSobolevPre μDual w s) :
    (toLpFun f : PontryaginDual G → ℂ) =ᵐ[sobolevMeasure μDual w s]
      (f.toCompactlySupported : PontryaginDual G → ℂ) :=
  (memLp_toCompactlySupported f).coeFn_toLp

/-- The canonical `ℂ`-linear map from `CcSobolevPre μDual w s` into `LCASobolevSpace μDual w s`
when `sobolevMeasure μDual w s` is finite on compacts. -/
@[expose]
def toLpLinearMap [BorelSpace (PontryaginDual G)]
    [IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s)] :
    CcSobolevPre μDual w s →ₗ[ℂ] LCASobolevSpace μDual w s where
  toFun := toLpFun
  map_add' f g := by
    apply Lp.ext
    filter_upwards [toLpFun_coeFn (f + g), toLpFun_coeFn f, toLpFun_coeFn g,
      Lp.coeFn_add (toLpFun f) (toLpFun g)] with χ h12 h1 h2 hadd
    exact h12.trans (by
      rw [hadd, Pi.add_apply, h1, h2]
      rfl)
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [toLpFun_coeFn (c • f), toLpFun_coeFn f,
      Lp.coeFn_smul c (toLpFun f)] with χ hc1 h1 hsmul
    exact hc1.trans (by
      dsimp only [RingHom.id_apply]
      rw [hsmul, Pi.smul_apply, h1]
      rfl)

/-- Almost-everywhere equality between `toLpLinearMap f` and `f.toCompactlySupported` with
respect to `sobolevMeasure μDual w s`. -/
theorem toLpLinearMap_coeFn [BorelSpace (PontryaginDual G)]
    [IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s)]
    (f : CcSobolevPre μDual w s) :
    (toLpLinearMap f : PontryaginDual G → ℂ) =ᵐ[sobolevMeasure μDual w s]
      (f.toCompactlySupported : PontryaginDual G → ℂ) :=
  toLpFun_coeFn f

end CcSobolevPre

/-- The pre-inner-product core on `CcSobolevPre μDual w s`, pulled back from
`LCASobolevSpace μDual w s = Lp ℂ 2 (sobolevMeasure μDual w s)`. -/
@[expose, instance_reducible]
def ccSobolevCore [BorelSpace (PontryaginDual G)]
    [IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s)] :
    PreInnerProductSpace.Core ℂ (CcSobolevPre μDual w s) where
  inner f g := ⟪CcSobolevPre.toLpLinearMap f, CcSobolevPre.toLpLinearMap g⟫_ℂ
  conj_inner_symm f g := inner_conj_symm _ _
  re_inner_nonneg f := inner_self_nonneg
  add_left f g h := by simp only [map_add, inner_add_left]
  smul_left f g c := by simp only [map_smul, inner_smul_left]

/-- The Sobolev seminormed group structure on `CcSobolevPre μDual w s`, built from
`ccSobolevCore`. -/
@[expose, instance_reducible]
def instSeminormedAddCommGroupCcSobolevPre [BorelSpace (PontryaginDual G)]
    [IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s)] :
    SeminormedAddCommGroup (CcSobolevPre μDual w s) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (CcSobolevPre μDual w s) _ _ _
    (ccSobolevCore μDual w s)

attribute [instance] instSeminormedAddCommGroupCcSobolevPre

/-- The Sobolev normed space structure on `CcSobolevPre μDual w s`, built from `ccSobolevCore`. -/
@[expose, instance_reducible]
def instNormedSpaceCcSobolevPre [BorelSpace (PontryaginDual G)]
    [IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s)] :
    NormedSpace ℂ (CcSobolevPre μDual w s) :=
  @InnerProductSpace.Core.toNormedSpace ℂ (CcSobolevPre μDual w s) _ _ _
    (ccSobolevCore μDual w s)

attribute [instance] instNormedSpaceCcSobolevPre

/-- Uniform continuity of left scalar multiplication by fixed scalars on
`CcSobolevPre μDual w s`. -/
theorem uniformContinuousConstSMul_ccSobolevPre [BorelSpace (PontryaginDual G)]
    [IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s)] :
    UniformContinuousConstSMul ℂ (CcSobolevPre μDual w s) :=
  ⟨fun c ↦ (lipschitzWith_smul c).uniformContinuous⟩

attribute [instance] uniformContinuousConstSMul_ccSobolevPre

/-- The Sobolev inner product space structure on `CcSobolevPre μDual w s`. -/
@[expose, instance_reducible]
def instInnerProductSpaceCcSobolevPre [BorelSpace (PontryaginDual G)]
    [IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s)] :
    InnerProductSpace ℂ (CcSobolevPre μDual w s) :=
  InnerProductSpace.ofCore (ccSobolevCore μDual w s)

attribute [instance] instInnerProductSpaceCcSobolevPre

/-- Norm-squared formula on `CcSobolevPre μDual w s`:
`‖f‖ ^ 2 = ∫ χ, ‖f χ‖ ^ 2 * (1 + (w χ) ^ 2) ^ (s / 2) ∂μDual`. -/
theorem ccSobolevPre_norm_sq [BorelSpace (PontryaginDual G)]
    [IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s)]
    (hw : Continuous w) (f : CcSobolevPre μDual w s) :
    ‖f‖ ^ 2 = ∫ χ, ‖f.toCompactlySupported χ‖ ^ 2 * sobolevFactor w s χ ∂μDual := by
  have hnorm : ‖f‖ ^ 2 = ‖CcSobolevPre.toLpLinearMap f‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    rfl
  rw [hnorm, lcaSobolevSpace_norm_sq μDual hw s (CcSobolevPre.toLpLinearMap f)]
  refine integral_congr_ae ?_
  have hae := (ae_sobolevMeasure_iff μDual hw s).mp (CcSobolevPre.toLpLinearMap_coeFn f)
  filter_upwards [hae] with χ hχ
  rw [hχ]

/-- The canonical isometric linear map `CcSobolevPre μDual w s →ₗᵢ[ℂ] LCASobolevSpace μDual w s`. -/
@[expose]
def ccSobolevToLp [BorelSpace (PontryaginDual G)]
    [IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s)] :
    CcSobolevPre μDual w s →ₗᵢ[ℂ] LCASobolevSpace μDual w s where
  toLinearMap := CcSobolevPre.toLpLinearMap
  norm_map' f := by
    have hsq : ‖CcSobolevPre.toLpLinearMap f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Pointwise evaluation of `ccSobolevToLp`: it acts via `CcSobolevPre.toLpLinearMap`. -/
theorem ccSobolevToLp_apply [BorelSpace (PontryaginDual G)]
    [IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s)]
    (f : CcSobolevPre μDual w s) :
    ccSobolevToLp μDual w s f = CcSobolevPre.toLpLinearMap f := rfl

/-- Almost-everywhere equality between `ccSobolevToLp μDual w s f` and `f.toCompactlySupported`
with respect to `sobolevMeasure μDual w s`. -/
theorem ccSobolevToLp_coeFn [BorelSpace (PontryaginDual G)]
    [IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s)]
    (f : CcSobolevPre μDual w s) :
    (ccSobolevToLp μDual w s f : PontryaginDual G → ℂ) =ᵐ[sobolevMeasure μDual w s]
      (f.toCompactlySupported : PontryaginDual G → ℂ) :=
  CcSobolevPre.toLpLinearMap_coeFn f

/-- The image of `C_c(PontryaginDual G, ℂ)` is dense in `LCASobolevSpace μDual w s` for regular
`μDual` and continuous `w`. -/
theorem denseRange_ccSobolevToLp [IsTopologicalGroup G] [LocallyCompactSpace G]
    [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hw : Continuous w) (s : ℝ) :
    let _ : IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s) :=
      isFiniteMeasureOnCompacts_sobolevMeasure μDual hw s
    DenseRange (ccSobolevToLp μDual w s) := by
  let _ : IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s) :=
    isFiniteMeasureOnCompacts_sobolevMeasure μDual hw s
  have hdense := dense_compactlySupported_lcaSobolevSpace μDual hw s
  refine hdense.mono ?_
  rintro u ⟨f, hf_cont, hf_supp, huf⟩
  let g : CcSobolevPre μDual w s := CcSobolevPre.ofCc ⟨⟨f, hf_cont⟩, hf_supp⟩
  refine ⟨g, ?_⟩
  apply Lp.ext
  exact (ccSobolevToLp_coeFn μDual w s g).trans huf.symm

/-- **Completion identification**: the Hilbert-space completion of `C_c(PontryaginDual G, ℂ)`
under the Sobolev norm `(∫ |φ(χ)|^2 (1 + w(χ)^2)^{s/2} dμDual)^{1/2}` is canonically
isometrically isomorphic to `LCASobolevSpace μDual w s = Lp ℂ 2 (sobolevMeasure μDual w s)`. -/
def ccSobolevCompletionEquiv [IsTopologicalGroup G] [LocallyCompactSpace G]
    [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hw : Continuous w) (s : ℝ) :
    let _ : IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s) :=
      isFiniteMeasureOnCompacts_sobolevMeasure μDual hw s
    UniformSpace.Completion (CcSobolevPre μDual w s) ≃ₗᵢ[ℂ] LCASobolevSpace μDual w s :=
  let _ : IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s) :=
    isFiniteMeasureOnCompacts_sobolevMeasure μDual hw s
  let eCompl : CcSobolevPre μDual w s →ₗᵢ[ℂ] UniformSpace.Completion (CcSobolevPre μDual w s) :=
    UniformSpace.Completion.toComplₗᵢ
  have hdense_compl : DenseRange eCompl.toLinearMap := by
    simpa [eCompl] using
      (UniformSpace.Completion.denseRange_coe (α := CcSobolevPre μDual w s))
  let extLI : UniformSpace.Completion (CcSobolevPre μDual w s) →ₗᵢ[ℂ] LCASobolevSpace μDual w s :=
    (ccSobolevToLp μDual w s).toLinearMap.extendOfIsometry
      (e := eCompl.toLinearMap) hdense_compl
      (fun f ↦ by
        change ‖ccSobolevToLp μDual w s f‖ = ‖eCompl f‖
        rw [(ccSobolevToLp μDual w s).norm_map, eCompl.norm_map])
  have hsurj : Function.Surjective extLI := by
    have hclosed : IsClosed (Set.range extLI) :=
      extLI.isometry.isUniformInducing.isComplete_range.isClosed
    have hdense_sub : Set.range (ccSobolevToLp μDual w s) ⊆ Set.range extLI := by
      rintro _ ⟨f, rfl⟩
      refine ⟨eCompl f, ?_⟩
      exact LinearMap.extendOfIsometry_eq _ hdense_compl _ f
    have hdense : Dense (Set.range extLI) :=
      (denseRange_ccSobolevToLp μDual w hw s).mono hdense_sub
    intro u
    have hmem : u ∈ closure (Set.range extLI) := hdense u
    rw [hclosed.closure_eq] at hmem
    exact hmem
  LinearIsometryEquiv.ofSurjective extLI hsurj

/-- The canonical completion isomorphism `ccSobolevCompletionEquiv` extends `ccSobolevToLp` on
embedded elements of `CcSobolevPre μDual w s`. -/
@[simp]
theorem ccSobolevCompletionEquiv_coe [IsTopologicalGroup G] [LocallyCompactSpace G]
    [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hw : Continuous w) (s : ℝ) (f : CcSobolevPre μDual w s) :
    let _ : IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s) :=
      isFiniteMeasureOnCompacts_sobolevMeasure μDual hw s
    ccSobolevCompletionEquiv μDual w hw s
      (f : UniformSpace.Completion (CcSobolevPre μDual w s)) =
      ccSobolevToLp μDual w s f := by
  let _ : IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s) :=
    isFiniteMeasureOnCompacts_sobolevMeasure μDual hw s
  let eCompl : CcSobolevPre μDual w s →ₗᵢ[ℂ] UniformSpace.Completion (CcSobolevPre μDual w s) :=
    UniformSpace.Completion.toComplₗᵢ
  have hdense_compl : DenseRange eCompl.toLinearMap := by
    simpa [eCompl] using
      (UniformSpace.Completion.denseRange_coe (α := CcSobolevPre μDual w s))
  change ((ccSobolevToLp μDual w s).toLinearMap.extendOfIsometry
    (e := eCompl.toLinearMap) hdense_compl
    (fun g ↦ by
      change ‖ccSobolevToLp μDual w s g‖ = ‖eCompl g‖
      rw [(ccSobolevToLp μDual w s).norm_map, eCompl.norm_map]))
    (eCompl f) = ccSobolevToLp μDual w s f
  exact LinearMap.extendOfIsometry_eq _ hdense_compl _ f

end Completion

/-! ### Main theorems: `L^2` inclusion and `C₀(G)` Sobolev embedding -/

section MainTheorems

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)]

/-- For `0 ≤ s`, the canonical continuous linear inclusion `H_w^s(G, μ_G) →L[ℂ] L^2(G, μ_G)` given
by composing the frequency-side inclusion `H_w^s → L^2(Ĝ, μDual)` with the inverse Plancherel
isomorphism `ℱ⁻¹ : L^2(Ĝ, μDual) ≃ₗᵢ L^2(G, μG)`. -/
@[expose]
def lcaSobolevToL2CLM {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μDual : Measure (PontryaginDual G)}
    (hPl : IsPlancherelMeasure μG μDual)
    {w : PontryaginDual G → ℝ} {s : ℝ} (hs : 0 ≤ s) :
    LCASobolevSpace μDual w s →L[ℂ] Lp ℂ 2 μG :=
  hPl.fourierEquiv.symm.toLinearIsometry.toContinuousLinearMap.comp (sobolevToL2DualCLM μDual hs)

/-- Pointwise evaluation of `lcaSobolevToL2CLM`: it applies `hPl.fourierEquiv.symm` to the
frequency-side `L^2` inclusion `sobolevToL2DualCLM μDual hs`. -/
theorem lcaSobolevToL2CLM_apply {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μDual : Measure (PontryaginDual G)}
    (hPl : IsPlancherelMeasure μG μDual)
    {w : PontryaginDual G → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (f : LCASobolevSpace μDual w s) :
    lcaSobolevToL2CLM hPl hs f = hPl.fourierEquiv.symm (sobolevToL2DualCLM μDual hs f) := rfl

/-- Contractive `L^2` norm bound: for every `f ∈ H_w^s(G, μ_G)` (`s ≥ 0`),
`‖f‖_{L^2(G, μ_G)} ≤ ‖f‖_{H_w^s(G, μ_G)}`. -/
theorem norm_lcaSobolevToL2CLM_le {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μDual : Measure (PontryaginDual G)}
    (hPl : IsPlancherelMeasure μG μDual)
    {w : PontryaginDual G → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (f : LCASobolevSpace μDual w s) :
    ‖lcaSobolevToL2CLM hPl hs f‖ ≤ ‖f‖ := by
  simp only [lcaSobolevToL2CLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.norm_map]
  exact norm_sobolevToL2DualCLM_le μDual hs f

/-- Operator norm bound `‖lcaSobolevToL2CLM hPl hs‖ ≤ 1`. -/
theorem opNorm_lcaSobolevToL2CLM_le {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μDual : Measure (PontryaginDual G)}
    (hPl : IsPlancherelMeasure μG μDual)
    {w : PontryaginDual G → ℝ} {s : ℝ} (hs : 0 ≤ s) :
    ‖lcaSobolevToL2CLM hPl (w := w) hs‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using norm_lcaSobolevToL2CLM_le hPl hs f

/-- Injectivity of `lcaSobolevToL2CLM : H_w^s(G, μ_G) →L[ℂ] L^2(G, μ_G)` (`s ≥ 0`). -/
theorem lcaSobolevToL2CLM_injective [OpensMeasurableSpace (PontryaginDual G)]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μDual : Measure (PontryaginDual G)}
    (hPl : IsPlancherelMeasure μG μDual)
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (lcaSobolevToL2CLM hPl (w := w) hs) :=
  hPl.fourierEquiv.symm.injective.comp (sobolevToL2DualCLM_injective μDual hw hs)

/-- Compatibility of `lcaSobolevToL2CLM` with the scale inclusions `H_w^{s'} ↪ H_w^s` for
`0 ≤ s ≤ s'`. -/
theorem lcaSobolevToL2CLM_comp_sobolevInclusionCLM [OpensMeasurableSpace (PontryaginDual G)]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μDual : Measure (PontryaginDual G)}
    (hPl : IsPlancherelMeasure μG μDual)
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s s' : ℝ} (hs : 0 ≤ s) (hle : s ≤ s')
    (f : LCASobolevSpace μDual w s') :
    lcaSobolevToL2CLM hPl hs (sobolevInclusionCLM μDual hle f) =
      lcaSobolevToL2CLM hPl (hs.trans hle) f := by
  simp only [lcaSobolevToL2CLM, ContinuousLinearMap.comp_apply]
  congr 1
  apply Lp.ext
  exact (sobolevToL2DualCLM_coeFn μDual hs _).trans
    ((sobolevInclusionCLM_coeFn μDual hw hle f).trans
      (sobolevToL2DualCLM_coeFn μDual (hs.trans hle) f).symm)

/-- **Defining Sobolev norm formula on `C_c(G, ℂ)`**: if `f ∈ C_c(G, ℂ)` has `L^1`-Fourier
transform `f̂` belonging to `LCASobolevSpace μDual w s` (via `u ∈ H_w^s`), then
`‖u‖ ^ 2 = ∫ χ, ‖f̂(χ)‖ ^ 2 * (1 + (w χ) ^ 2) ^ (s / 2) ∂μDual`. -/
theorem lcaSobolev_cc_norm_sq [OpensMeasurableSpace (PontryaginDual G)]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μDual : Measure (PontryaginDual G)}
    (hPl : IsPlancherelMeasure μG μDual)
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s : ℝ} (hs : 0 ≤ s)
    (f : C_c(G, ℂ)) (u : LCASobolevSpace μDual w s)
    (hu : lcaSobolevToL2CLM hPl hs u =
      (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f) :
    ‖u‖ ^ 2 = ∫ χ, ‖PontryaginDual.l1FourierTransform μG f χ‖ ^ 2 * sobolevFactor w s χ ∂μDual := by
  rw [lcaSobolevSpace_norm_sq μDual hw s u]
  have hL2 : sobolevToL2DualCLM μDual hs u =
      hPl.fourierEquiv ((f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f) := by
    have h := congrArg hPl.fourierEquiv hu
    simpa [lcaSobolevToL2CLM] using h
  have hae : (u : PontryaginDual G → ℂ) =ᵐ[μDual] PontryaginDual.l1FourierTransform μG f := by
    refine (sobolevToL2DualCLM_coeFn μDual hs u).symm.trans ?_
    rw [hL2]
    exact hPl.fourierEquiv_cc_ae f
  refine integral_congr_ae ?_
  filter_upwards [hae] with χ hχ
  rw [hχ]

/-- **Sobolev embedding into `C₀(G, ℂ)`**: when `(1 + w ^ 2) ^ (-s / 2) ∈ L^1(Ĝ, μDual)`, every
element of `H_w^s(G, μ_G)` maps canonically and continuously into `C₀(G, ℂ)` via the composition of
`sobolevToL1DualCLM` with the Riemann–Lebesgue inverse Fourier transform `hPl.invFourierC0CLM`. -/
@[expose]
def lcaSobolevToC0CLM [IsTopologicalGroup G] [LocallyCompactSpace G]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.Regular]
    {μDual : Measure (PontryaginDual G)} [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hPl : IsPlancherelMeasure μG μDual)
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s : ℝ}
    (hint : Integrable (sobolevFactor w (-s)) μDual) :
    LCASobolevSpace μDual w s →L[ℂ] C₀(G, ℂ) :=
  hPl.invFourierC0CLM.comp (sobolevToL1DualCLM μDual hw hint)

/-- Pointwise evaluation of `lcaSobolevToC0CLM`: it applies the Riemann–Lebesgue inverse Fourier
transform `hPl.invFourierC0CLM` to the `L¹` dual inclusion `sobolevToL1DualCLM`. -/
theorem lcaSobolevToC0CLM_apply [IsTopologicalGroup G] [LocallyCompactSpace G]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.Regular]
    {μDual : Measure (PontryaginDual G)} [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hPl : IsPlancherelMeasure μG μDual)
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s : ℝ}
    (hint : Integrable (sobolevFactor w (-s)) μDual)
    (f : LCASobolevSpace μDual w s) :
    lcaSobolevToC0CLM hPl hw hint f =
      hPl.invFourierC0CLM (sobolevToL1DualCLM μDual hw hint f) := rfl

/-- Explicit sup-norm estimate for the Sobolev embedding:
`‖lcaSobolevToC0CLM f‖ ≤ √(∫ χ, (1 + (w χ) ^ 2) ^ (-s / 2) ∂μDual) * ‖f‖`. -/
theorem norm_lcaSobolevToC0CLM_le [IsTopologicalGroup G] [LocallyCompactSpace G]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.Regular]
    {μDual : Measure (PontryaginDual G)} [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hPl : IsPlancherelMeasure μG μDual)
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s : ℝ}
    (hint : Integrable (sobolevFactor w (-s)) μDual)
    (f : LCASobolevSpace μDual w s) :
    ‖lcaSobolevToC0CLM hPl hw hint f‖ ≤
      Real.sqrt (∫ χ, sobolevFactor w (-s) χ ∂μDual) * ‖f‖ := by
  simp only [lcaSobolevToC0CLM, ContinuousLinearMap.comp_apply]
  exact (hPl.norm_invFourierC0CLM_le _).trans (norm_sobolevToL1DualCLM_le μDual hw hint f)

/-- Existence of a strictly positive Sobolev embedding constant `C > 0` such that
`‖lcaSobolevToC0CLM f‖ ≤ C * ‖f‖` for every `f ∈ H_w^s(G, μ_G)` whenever `μDual ≠ 0`. -/
theorem exists_pos_bound_lcaSobolevToC0CLM [IsTopologicalGroup G] [LocallyCompactSpace G]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.Regular]
    {μDual : Measure (PontryaginDual G)} [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hPl : IsPlancherelMeasure μG μDual) (hμDual : μDual ≠ 0)
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s : ℝ}
    (hint : Integrable (sobolevFactor w (-s)) μDual) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : LCASobolevSpace μDual w s,
      ‖lcaSobolevToC0CLM hPl hw hint f‖ ≤ C * ‖f‖ :=
  ⟨Real.sqrt (∫ χ, sobolevFactor w (-s) χ ∂μDual),
    sqrt_integral_sobolevFactor_pos μDual hint hμDual,
    norm_lcaSobolevToC0CLM_le hPl hw hint⟩

/-- For `s ≥ 0`, the continuous vanishing-at-infinity function `lcaSobolevToC0CLM hPl hw hint f`
represents the `L^2(G, μ_G)` element `lcaSobolevToL2CLM hPl hs f` almost everywhere on `G`. -/
theorem lcaSobolevToC0CLM_ae_eq [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.Regular]
    {μDual : Measure (PontryaginDual G)} [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hPl : IsPlancherelMeasure μG μDual)
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s : ℝ} (hs : 0 ≤ s)
    (hint : Integrable (sobolevFactor w (-s)) μDual)
    (f : LCASobolevSpace μDual w s) :
    (lcaSobolevToC0CLM hPl hw hint f : G → ℂ) =ᵐ[μG] lcaSobolevToL2CLM hPl hs f := by
  let u : Lp ℂ 2 μG := lcaSobolevToL2CLM hPl hs f
  have hℱu_eq : hPl.fourierEquiv u = sobolevToL2DualCLM μDual hs f := by
    simp [u, lcaSobolevToL2CLM_apply]
  have hℱu_ae : (hPl.fourierEquiv u : PontryaginDual G → ℂ) =ᵐ[μDual] f := by
    rw [hℱu_eq]
    exact sobolevToL2DualCLM_coeFn μDual hs f
  have hInt : Integrable (hPl.fourierEquiv u) μDual :=
    (integrable_of_lcaSobolevSpace μDual hw hint f).1.congr hℱu_ae.symm
  have hinv := hPl.invFourierC0_ae_eq_of_mem_l2 u hInt
  have hC0_eq : lcaSobolevToC0CLM hPl hw hint f =
      hPl.invFourierC0 ((memLp_one_iff_integrable.mpr hInt).toLp (hPl.fourierEquiv u)) := by
    ext x
    change lcaInvFourierTransform μDual (sobolevToL1DualCLM μDual hw hint f) x =
      lcaInvFourierTransform μDual ((memLp_one_iff_integrable.mpr hInt).toLp (hPl.fourierEquiv u)) x
    refine lcaInvFourierTransform_congr_ae μDual ?_ x
    exact (sobolevToL1DualCLM_coeFn μDual hw hint f).trans
      (hℱu_ae.symm.trans (memLp_one_iff_integrable.mpr hInt).coeFn_toLp.symm)
  rw [hC0_eq]
  exact hinv

/-- **Unique `C₀(G, ℂ)` representative**: for `s ≥ 0` with
`(1 + w ^ 2) ^ (-s / 2) ∈ L^1(Ĝ, μDual)`, every `f ∈ H_w^s(G, μ_G)` is represented `μG`-a.e. by
a unique continuous function in `C₀(G, ℂ)`, namely `lcaSobolevToC0CLM hPl hw hint f`. -/
theorem existsUnique_c0_rep_of_lcaSobolev [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.Regular]
    {μDual : Measure (PontryaginDual G)} [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hPl : IsPlancherelMeasure μG μDual)
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s : ℝ} (hs : 0 ≤ s)
    (hint : Integrable (sobolevFactor w (-s)) μDual)
    (f : LCASobolevSpace μDual w s) :
    ∃! F : C₀(G, ℂ), (F : G → ℂ) =ᵐ[μG] lcaSobolevToL2CLM hPl hs f := by
  refine ⟨lcaSobolevToC0CLM hPl hw hint f, lcaSobolevToC0CLM_ae_eq hPl hw hs hint f, ?_⟩
  intro F hF
  ext x
  have hae : (F : G → ℂ) =ᵐ[μG] lcaSobolevToC0CLM hPl hw hint f :=
    hF.trans (lcaSobolevToC0CLM_ae_eq hPl hw hs hint f).symm
  exact congr_fun ((F.continuous.ae_eq_iff_eq μG
    (lcaSobolevToC0CLM hPl hw hint f).continuous).mp hae) x

/-- **Injectivity of the Sobolev embedding** `lcaSobolevToC0CLM : H_w^s(G, μ_G) →L[ℂ] C₀(G, ℂ)`
for `s ≥ 0`. -/
theorem lcaSobolevToC0CLM_injective [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {μG : Measure G} [μG.IsHaarMeasure] [μG.Regular]
    {μDual : Measure (PontryaginDual G)} [BorelSpace (PontryaginDual G)] [μDual.Regular]
    (hPl : IsPlancherelMeasure μG μDual)
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s : ℝ} (hs : 0 ≤ s)
    (hint : Integrable (sobolevFactor w (-s)) μDual) :
    Function.Injective (lcaSobolevToC0CLM hPl hw hint) := by
  intro f g hfg
  apply lcaSobolevToL2CLM_injective hPl hw hs
  apply Lp.ext
  refine (lcaSobolevToC0CLM_ae_eq hPl hw hs hint f).symm.trans ?_
  rw [hfg]
  exact lcaSobolevToC0CLM_ae_eq hPl hw hs hint g

end MainTheorems

/-! ### Concrete non-vacuous intended-domain instantiation on the circle group -/

section CircleInstantiation

/-- The circle group `Multiplicative (AddCircle (1 : ℝ))`, a compact second-countable Hausdorff
locally compact abelian group. -/
abbrev CircleLCA : Type := Multiplicative (AddCircle (1 : ℝ))

/-- Normalized Haar probability measure on `CircleLCA = Multiplicative (AddCircle 1)`. -/
@[expose]
def circleHaarMeasure : Measure CircleLCA :=
  Measure.map Multiplicative.ofAdd (AddCircle.haarAddCircle (T := (1 : ℝ)))

/-- Integration against `circleHaarMeasure` pulls back along `Multiplicative.ofAdd` to
integration against `AddCircle.haarAddCircle`. -/
theorem integral_circleHaarMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : CircleLCA → E} (hf : AEStronglyMeasurable f circleHaarMeasure) :
    ∫ x : CircleLCA, f x ∂circleHaarMeasure =
      ∫ t : AddCircle (1 : ℝ), f (Multiplicative.ofAdd t)
        ∂AddCircle.haarAddCircle (T := (1 : ℝ)) := by
  rw [circleHaarMeasure, integral_map continuous_ofAdd.measurable.aemeasurable hf]

/-- `circleHaarMeasure` is a probability measure on `CircleLCA`. -/
theorem isProbabilityMeasure_circleHaarMeasure : IsProbabilityMeasure circleHaarMeasure := by
  unfold circleHaarMeasure
  infer_instance

attribute [instance] isProbabilityMeasure_circleHaarMeasure

/-- `circleHaarMeasure` is a left-invariant Haar measure on `CircleLCA`. -/
theorem isHaarMeasure_circleHaarMeasure : circleHaarMeasure.IsHaarMeasure := by
  have _ : (AddCircle.haarAddCircle (T := (1 : ℝ))).IsAddHaarMeasure := inferInstance
  refine
    { map_mul_left_eq_self := fun g ↦ ?_
      lt_top_of_isCompact := fun K _ ↦ measure_lt_top _ K
      open_pos := fun U hU hne ↦ ?_ }
  · have hmeas_of : Measurable (Multiplicative.ofAdd : AddCircle (1 : ℝ) → CircleLCA) :=
      continuous_ofAdd.measurable
    have hmeas_mul : Measurable (fun x : CircleLCA ↦ g * x) :=
      (continuous_const.mul continuous_id).measurable
    have hmeas_add : Measurable (fun x : AddCircle (1 : ℝ) ↦ Multiplicative.toAdd g + x) :=
      (continuous_const.add continuous_id).measurable
    rw [circleHaarMeasure, Measure.map_map hmeas_mul hmeas_of]
    have hcomp : ((fun x : CircleLCA ↦ g * x) ∘ Multiplicative.ofAdd) =
        Multiplicative.ofAdd ∘ (fun x : AddCircle (1 : ℝ) ↦ Multiplicative.toAdd g + x) := by
      funext x
      exact (ofAdd_add (Multiplicative.toAdd g) x).symm
    rw [hcomp, ← Measure.map_map hmeas_of hmeas_add,
      map_add_left_eq_self (AddCircle.haarAddCircle (T := (1 : ℝ)))
        (Multiplicative.toAdd g)]
  · rw [circleHaarMeasure, Measure.map_apply continuous_ofAdd.measurable hU.measurableSet]
    exact (IsOpen.measure_pos _ (hU.preimage continuous_ofAdd)
      (let ⟨x, hx⟩ := hne; ⟨Multiplicative.toAdd x, hx⟩)).ne'

attribute [instance] isHaarMeasure_circleHaarMeasure

/-- `circleHaarMeasure` is a regular Borel measure on the compact space `CircleLCA`. -/
theorem regular_circleHaarMeasure : circleHaarMeasure.Regular := by
  infer_instance

attribute [instance] regular_circleHaarMeasure

/-- Measurable space on `PontryaginDual CircleLCA` (discrete topology, so every set is Borel). -/
@[expose, instance_reducible]
def instMeasurableSpacePontryaginCircleLCA : MeasurableSpace (PontryaginDual CircleLCA) :=
  borel (PontryaginDual CircleLCA)

attribute [scoped instance] instMeasurableSpacePontryaginCircleLCA

/-- `PontryaginDual CircleLCA` is a Borel measurable space. -/
theorem borelSpace_pontryaginCircleLCA : BorelSpace (PontryaginDual CircleLCA) :=
  ⟨rfl⟩

attribute [scoped instance] borelSpace_pontryaginCircleLCA

/-- Every subset of the discrete dual group `PontryaginDual CircleLCA` is measurable. -/
theorem discreteMeasurableSpace_pontryaginCircleLCA :
    DiscreteMeasurableSpace (PontryaginDual CircleLCA) := by
  refine ⟨fun s ↦ (isOpen_discrete s).measurableSet⟩

attribute [scoped instance] discreteMeasurableSpace_pontryaginCircleLCA

/-- On the discrete space `PontryaginDual CircleLCA`, counting measure is regular. -/
theorem regular_count_pontryaginCircleLCA :
    (Measure.count : Measure (PontryaginDual CircleLCA)).Regular := by
  let e : ℤ ≃ PontryaginDual CircleLCA :=
    Multiplicative.ofAdd.trans (TauCeti.fourierPontryaginDualEquiv (T := (1 : ℝ))).toEquiv
  have _ : Countable (PontryaginDual CircleLCA) := Countable.of_equiv ℤ e
  have _ : IsLocallyFiniteMeasure (Measure.count : Measure (PontryaginDual CircleLCA)) := by
    refine ⟨fun χ ↦ ⟨{χ}, (isOpen_discrete {χ}).mem_nhds rfl, ?_⟩⟩
    simp
  have _ : SigmaCompactSpace (PontryaginDual CircleLCA) := by
    refine ⟨⟨fun n ↦ e '' (Finset.Icc (-(n : ℤ)) (n : ℤ) : Set ℤ),
      fun n ↦ ((Finset.finite_toSet _).image e).isCompact, ?_⟩⟩
    ext χ
    simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Finset.mem_Icc, Set.mem_univ,
      iff_true]
    refine ⟨(e.symm χ).natAbs, e.symm χ, ⟨?_, ?_⟩, e.apply_symm_apply χ⟩
    · have h := neg_abs_le (e.symm χ)
      rwa [← Int.natCast_natAbs] at h
    · have h := le_abs_self (e.symm χ)
      rwa [← Int.natCast_natAbs] at h
  infer_instance

attribute [scoped instance] regular_count_pontryaginCircleLCA

/-- The canonical Sobolev weight `w(χ_n) = |n|` on the Pontryagin dual of the circle group. -/
@[expose]
def circleSobolevWeight : SobolevWeight CircleLCA :=
  SobolevWeight.ofContinuousToAddReal
    (fun χ ↦ ((Multiplicative.toAdd
      ((TauCeti.fourierPontryaginDualEquiv (T := (1 : ℝ))).symm χ) : ℤ) : ℝ))
    continuous_of_discreteTopology
    (fun χ χ' ↦ by
      simp only [map_mul, toAdd_mul, Int.cast_add])

/-- Evaluation of `circleSobolevWeight` at the `n`-th Fourier character `χ_n` equals
`|(n : ℝ)|`. -/
theorem circleSobolevWeight_apply (n : ℤ) :
    circleSobolevWeight (TauCeti.fourierPontryaginDual (T := (1 : ℝ)) n) = |(n : ℝ)| := by
  have hsymm : (TauCeti.fourierPontryaginDualEquiv (T := (1 : ℝ))).symm
      (TauCeti.fourierPontryaginDual (T := (1 : ℝ)) n) = Multiplicative.ofAdd n := by
    apply (TauCeti.fourierPontryaginDualEquiv (T := (1 : ℝ))).injective
    simp
  simp [circleSobolevWeight, hsymm]

/-- Helper relating the counting-measure `ℓ²` sum on `PontryaginDual CircleLCA` to the real
series over `ℤ` for `a : lp (fun _ : ℤ ↦ ℂ) 2`. -/
private lemma lpIntToLpCountPontryagin_tsum_eq (e : ℤ ≃ PontryaginDual CircleLCA)
    (a : lp (fun _ : ℤ ↦ ℂ) 2) :
    ∑' χ : PontryaginDual CircleLCA, ‖a (e.symm χ)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∑' n : ℤ, ‖a n‖ ^ (2 : ℝ)) := by
  have hsum := lp.memℓp a
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hsum
  simp only [ENNReal.toReal_ofNat] at hsum
  rw [Equiv.tsum_eq e.symm (fun n ↦ ‖a n‖ₑ ^ (2 : ℝ))]
  have heq : (fun n : ℤ ↦ ‖a n‖ₑ ^ (2 : ℝ)) =
      fun n ↦ ENNReal.ofReal (‖a n‖ ^ (2 : ℝ)) := by
    funext n
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum]

/-- Helper isometric equivalence between `lp (fun _ : ℤ ↦ ℂ) 2` and
`Lp ℂ 2 (Measure.count : Measure (PontryaginDual CircleLCA))`. -/
private def lpIntToLpCountPontryagin :
    lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.count : Measure (PontryaginDual CircleLCA)) := by
  let e : ℤ ≃ PontryaginDual CircleLCA :=
    Multiplicative.ofAdd.trans (TauCeti.fourierPontryaginDualEquiv (T := (1 : ℝ))).toEquiv
  have hmem : ∀ a : lp (fun _ : ℤ ↦ ℂ) 2,
      MemLp (fun χ : PontryaginDual CircleLCA ↦ a (e.symm χ)) 2 Measure.count := by
    intro a
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Measurable.of_discrete.aestronglyMeasurable)]
    simp only [ENNReal.toReal_ofNat, lintegral_count]
    refine (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mpr ?_
    rw [lpIntToLpCountPontryagin_tsum_eq e a]
    exact ENNReal.ofReal_lt_top
  have hnorm_fwd : ∀ a : lp (fun _ : ℤ ↦ ℂ) 2,
      ‖(hmem a).toLp (fun χ ↦ a (e.symm χ))‖ = ‖a‖ := by
    intro a
    rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Measurable.of_discrete.aestronglyMeasurable), lp.norm_eq_tsum_rpow (by norm_num)]
    simp only [ENNReal.toReal_ofNat, lintegral_count]
    rw [lpIntToLpCountPontryagin_tsum_eq e a, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  have hmem_inv : ∀ u : Lp ℂ 2 (Measure.count : Measure (PontryaginDual CircleLCA)),
      Memℓp (fun n : ℤ ↦ u (e n)) 2 := by
    intro u
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat]
    have hlt := Lp.eLpNorm_lt_top u
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u)] at hlt
    simp only [ENNReal.toReal_ofNat, lintegral_count] at hlt
    have hfin : ∑' χ : PontryaginDual CircleLCA, ‖u χ‖ₑ ^ (2 : ℝ) < ∞ :=
      (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hlt
    have htsum : ∑' n : ℤ, ‖u (e n)‖ₑ ^ (2 : ℝ) < ∞ := by
      rwa [Equiv.tsum_eq e (fun χ ↦ ‖u χ‖ₑ ^ (2 : ℝ))]
    refine (ENNReal.summable_toReal (ne_of_lt htsum)).congr fun n ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
  refine LinearIsometryEquiv.ofBounds
    { toFun := fun a ↦ (hmem a).toLp (fun χ ↦ a (e.symm χ))
      invFun := fun u ↦ ⟨fun n ↦ u (e n), hmem_inv u⟩
      map_add' := fun a b ↦ by
        apply Lp.ext
        filter_upwards [(hmem (a + b)).coeFn_toLp, (hmem a).coeFn_toLp, (hmem b).coeFn_toLp,
          Lp.coeFn_add ((hmem a).toLp _) ((hmem b).toLp _)] with χ h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3]
        rfl
      map_smul' := fun c a ↦ by
        apply Lp.ext
        filter_upwards [(hmem (c • a)).coeFn_toLp, (hmem a).coeFn_toLp,
          Lp.coeFn_smul c ((hmem a).toLp _)] with χ h1 h2 h3
        simp only [RingHom.id_apply] at *
        rw [h1, h3, Pi.smul_apply, h2]
        rfl
      left_inv := fun a ↦ by
        ext n
        have hae := Measure.ae_count_iff.mp (hmem a).coeFn_toLp
        simpa using hae (e n)
      right_inv := fun u ↦ by
        apply Lp.ext
        filter_upwards [(hmem ⟨fun n ↦ u (e n), hmem_inv u⟩).coeFn_toLp] with χ hχ
        rw [hχ]
        simp }
    (fun a ↦ (hnorm_fwd a).le)
    (fun u ↦ by
      have h1 : ‖(hmem ⟨fun n ↦ u (e n), hmem_inv u⟩).toLp (fun χ ↦ u (e (e.symm χ)))‖ =
          ‖(⟨fun n ↦ u (e n), hmem_inv u⟩ : lp (fun _ : ℤ ↦ ℂ) 2)‖ :=
        hnorm_fwd ⟨fun n ↦ u (e n), hmem_inv u⟩
      have h2 : (hmem ⟨fun n ↦ u (e n), hmem_inv u⟩).toLp (fun χ ↦ u (e (e.symm χ))) = u := by
        apply Lp.ext
        filter_upwards [(hmem ⟨fun n ↦ u (e n), hmem_inv u⟩).coeFn_toLp] with χ hχ
        rw [hχ]
        simp
      rw [h2] at h1
      exact h1.symm.le)

/-- Evaluation of `lpIntToLpCountPontryagin a` at every character `χ`. -/
private theorem lpIntToLpCountPontryagin_apply (a : lp (fun _ : ℤ ↦ ℂ) 2)
    (χ : PontryaginDual CircleLCA) :
    (lpIntToLpCountPontryagin a : PontryaginDual CircleLCA → ℂ) χ =
      a (Multiplicative.toAdd
        ((TauCeti.fourierPontryaginDualEquiv (T := (1 : ℝ))).symm χ)) := by
  have h0 : lpIntToLpCountPontryagin.symm (lpIntToLpCountPontryagin a) = a :=
    lpIntToLpCountPontryagin.symm_apply_apply a
  have hval := congrArg (fun b : lp (fun _ : ℤ ↦ ℂ) 2 ↦
    b (Multiplicative.toAdd
      ((TauCeti.fourierPontryaginDualEquiv (T := (1 : ℝ))).symm χ))) h0
  have hlhs : (lpIntToLpCountPontryagin.symm (lpIntToLpCountPontryagin a))
      (Multiplicative.toAdd ((TauCeti.fourierPontryaginDualEquiv (T := (1 : ℝ))).symm χ)) =
      (lpIntToLpCountPontryagin a : PontryaginDual CircleLCA → ℂ) χ := by
    change (lpIntToLpCountPontryagin a : PontryaginDual CircleLCA → ℂ)
      (TauCeti.fourierPontryaginDualEquiv (T := (1 : ℝ))
        (Multiplicative.ofAdd (Multiplicative.toAdd
          ((TauCeti.fourierPontryaginDualEquiv (T := (1 : ℝ))).symm χ)))) = _
    simp
  exact hlhs.symm.trans hval

/-- **Unconditional Plancherel theorem on the circle group** `CircleLCA`:
`(circleHaarMeasure, Measure.count)` satisfies `IsPlancherelMeasure`. -/
theorem isPlancherelMeasure_circle :
    IsPlancherelMeasure circleHaarMeasure
      (Measure.count : Measure (PontryaginDual CircleLCA)) := by
  -- Step 1: Identify `L²(CircleLCA)` unitarily with `L²(AddCircle 1)` via `TauCeti`.
  have hmp : MeasurePreserving (Multiplicative.toAdd : CircleLCA → AddCircle (1 : ℝ))
      circleHaarMeasure (AddCircle.haarAddCircle (T := (1 : ℝ))) := by
    refine ⟨continuous_toAdd.measurable, ?_⟩
    rw [circleHaarMeasure, Measure.map_map continuous_toAdd.measurable continuous_ofAdd.measurable]
    exact Measure.map_id
  have hmp_inv : MeasurePreserving (Multiplicative.ofAdd : AddCircle (1 : ℝ) → CircleLCA)
      (AddCircle.haarAddCircle (T := (1 : ℝ))) circleHaarMeasure :=
    ⟨continuous_ofAdd.measurable, rfl⟩
  let eL2 : Lp ℂ 2 circleHaarMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    Lp.compMeasurePreservingₗᵢEquiv ℂ hmp_inv hmp (.of_forall fun _ ↦ rfl)
  -- Step 2: Compose with `fourierBasis.repr` and `lpIntToLpCountPontryagin`, then match on `C_c`.
  let ℱ : Lp ℂ 2 circleHaarMeasure ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.count : Measure (PontryaginDual CircleLCA)) :=
    (eL2.trans (fourierBasis (T := (1 : ℝ))).repr).trans lpIntToLpCountPontryagin
  refine ⟨ℱ, fun f ↦ ?_⟩
  refine Measure.ae_count_iff.mpr fun χ ↦ ?_
  set n : ℤ := Multiplicative.toAdd ((TauCeti.fourierPontryaginDualEquiv (T := (1 : ℝ))).symm χ)
  have hχ_eq : TauCeti.fourierPontryaginDual (T := (1 : ℝ)) n = χ :=
    TauCeti.fourierPontryaginDualEquiv_apply_symm_apply χ
  have hf_mem : MemLp (f : CircleLCA → ℂ) 2 circleHaarMeasure :=
    f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  have hF_eval : (ℱ (hf_mem.toLp f) : PontryaginDual CircleLCA → ℂ) χ =
      fourierCoeff (eL2 (hf_mem.toLp f)) n := by
    change (lpIntToLpCountPontryagin
      ((fourierBasis (T := (1 : ℝ))).repr (eL2 (hf_mem.toLp f))) :
      PontryaginDual CircleLCA → ℂ) χ = _
    rw [lpIntToLpCountPontryagin_apply, fourierBasis_repr]
  rw [hF_eval]
  have hcomp_ae : (eL2 (hf_mem.toLp f) : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle
      (T := (1 : ℝ))] fun t ↦ f (Multiplicative.ofAdd t) := by
    have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp_inv hmp (.of_forall fun _ ↦ rfl)
      (hf_mem.toLp f)
    have h2 := hmp_inv.quasiMeasurePreserving.ae_eq_comp hf_mem.coeFn_toLp
    exact h1.trans h2
  rw [fourierCoeff_congr_ae hcomp_ae, fourierCoeff, PontryaginDual.l1FourierTransform_def]
  have hint_map : ∫ x : CircleLCA, f x * star (χ x : ℂ) ∂circleHaarMeasure =
      ∫ t : AddCircle (1 : ℝ), f (Multiplicative.ofAdd t) *
        star (χ (Multiplicative.ofAdd t) : ℂ) ∂AddCircle.haarAddCircle (T := (1 : ℝ)) := by
    rw [circleHaarMeasure, integral_map continuous_ofAdd.measurable.aemeasurable]
    exact (f.continuous.mul (continuous_star.comp
      (continuous_subtype_val.comp χ.continuous))).aestronglyMeasurable
  rw [hint_map]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have hchar : star ((χ (Multiplicative.ofAdd t) : Circle) : ℂ) = fourier (-n) t := by
    rw [← hχ_eq, TauCeti.coe_fourierPontryaginDual, toAdd_ofAdd, fourier_neg, RCLike.star_def]
  rw [hchar, smul_eq_mul, mul_comm]

/-- For every `s > 1`, `(1 + w ^ 2) ^ (-s / 2)` is integrable with respect to `Measure.count` on
`PontryaginDual CircleLCA`, instantiating all hypotheses of the Sobolev embedding theorem
`lcaSobolevToC0CLM` on the circle group. -/
theorem integrable_circleSobolevFactor_neg {s : ℝ} (hs : 1 < s) :
    Integrable (sobolevFactor circleSobolevWeight (-s))
      (Measure.count : Measure (PontryaginDual CircleLCA)) := by
  let e : ℤ ≃ PontryaginDual CircleLCA :=
    Multiplicative.ofAdd.trans (TauCeti.fourierPontryaginDualEquiv (T := (1 : ℝ))).toEquiv
  -- Step 1: Bound the radial `ℕ`-series by the convergent `p`-series `n ^ (-s)`.
  have hsum_nat : Summable fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-s / 2) := by
    have hp : Summable fun n : ℕ ↦ ((n : ℝ) ^ s)⁻¹ := by
      simpa using Real.summable_nat_rpow_inv.mpr hs
    have h0 : Summable fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp [Finset.mem_singleton.not.mp hn]
    refine Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (by positivity) _) ?_ (hp.add h0)
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [Real.zero_rpow (by linarith : s ≠ 0)]
    · have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have h1 : (n : ℝ) ^ 2 ≤ 1 + (n : ℝ) ^ 2 := by linarith
      have hle : (1 + (n : ℝ) ^ 2) ^ (-s / 2) ≤ ((n : ℝ) ^ 2) ^ (-s / 2) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hnpos) h1 (by linarith)
      have heq : ((n : ℝ) ^ 2) ^ (-s / 2) = ((n : ℝ) ^ s)⁻¹ := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hnpos.le,
          show (2 : ℕ) * (-s / 2) = -s by push_cast; ring, Real.rpow_neg hnpos.le]
      rw [heq] at hle
      exact hle.trans (le_add_of_nonneg_right (by simp [hn]))
  -- Step 2: Transfer summability across `ℤ ≃ PontryaginDual CircleLCA` to counting integrability.
  have hsum_int : Summable fun k : ℤ ↦ sobolevFactor circleSobolevWeight (-s) (e k) := by
    have hval : ∀ k : ℤ, sobolevFactor circleSobolevWeight (-s) (e k) =
        (1 + (k.natAbs : ℝ) ^ 2) ^ (-s / 2) := by
      intro k
      have hek : e k = TauCeti.fourierPontryaginDual (T := (1 : ℝ)) k := by
        simp [e, TauCeti.fourierPontryaginDualEquiv_apply]
      have hsq : ((k : ℝ) ^ 2) = (k.natAbs : ℝ) ^ 2 := by
        rw [← sq_abs (k : ℝ)]
        have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [habs]
      rw [sobolevFactor_def, hek, circleSobolevWeight_apply, sq_abs, hsq]
    simp_rw [hval]
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · simpa using hsum_nat
    · simpa using hsum_nat
  have hsum_dual : Summable fun χ : PontryaginDual CircleLCA ↦
      sobolevFactor circleSobolevWeight (-s) χ :=
    e.summable_iff.mp hsum_int
  refine ⟨(Measurable.of_discrete).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_count]
  have heq : (fun χ : PontryaginDual CircleLCA ↦
        ‖sobolevFactor circleSobolevWeight (-s) χ‖ₑ) =
      fun χ ↦ ENNReal.ofReal (sobolevFactor circleSobolevWeight (-s) χ) := by
    funext χ
    rw [Real.eNorm_eq_ofReal (sobolevFactor_nonneg _ _ _)]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (sobolevFactor_nonneg _ _) hsum_dual]
  exact ENNReal.ofReal_lt_top

/-- Internal joint sanity check on the circle group (`s > 1`). -/
private theorem circle_sobolev_joint_witness {s : ℝ} (hs : 1 < s) :
    TopologicalSpace.SeparableSpace
      (LCASobolevSpace (Measure.count : Measure (PontryaginDual CircleLCA))
        circleSobolevWeight s) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ f : LCASobolevSpace (Measure.count : Measure (PontryaginDual CircleLCA))
        circleSobolevWeight s,
      ‖lcaSobolevToC0CLM isPlancherelMeasure_circle circleSobolevWeight.continuous
        (integrable_circleSobolevFactor_neg hs) f‖ ≤ C * ‖f‖) ∧
    Function.Injective
      (lcaSobolevToC0CLM isPlancherelMeasure_circle circleSobolevWeight.continuous
        (integrable_circleSobolevFactor_neg hs)) ∧
    Nonempty (StrongDual ℂ
        (LCASobolevSpace (Measure.count : Measure (PontryaginDual CircleLCA))
          circleSobolevWeight s) ≃ₗᵢ[ℂ]
      LCASobolevSpace (Measure.count : Measure (PontryaginDual CircleLCA))
        circleSobolevWeight (-s)) := by
  have hcount_ne : (Measure.count : Measure (PontryaginDual CircleLCA)) ≠ 0 := by
    intro h0
    have h1 : (Measure.count : Measure (PontryaginDual CircleLCA))
        {(1 : PontryaginDual CircleLCA)} = 0 := by
      rw [h0]; rfl
    simp at h1
  refine ⟨separableSpace_lcaSobolevSpace Measure.count circleSobolevWeight.continuous s,
    exists_pos_bound_lcaSobolevToC0CLM isPlancherelMeasure_circle hcount_ne
      circleSobolevWeight.continuous (integrable_circleSobolevFactor_neg hs),
    lcaSobolevToC0CLM_injective isPlancherelMeasure_circle circleSobolevWeight.continuous
      (by linarith) (integrable_circleSobolevFactor_neg hs),
    ⟨sobolevStrongDualEquiv Measure.count circleSobolevWeight.continuous s⟩⟩

end CircleInstantiation

end PaperLib.MeasureTheory
