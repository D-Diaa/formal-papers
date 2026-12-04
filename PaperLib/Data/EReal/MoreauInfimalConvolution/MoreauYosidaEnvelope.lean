module

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

import PaperLib.Data.EReal.Lattice
import PaperLib.Data.EReal.Scaling
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic
import TauCeti.Data.EReal.Operations

/-!
# Extended-Real Infimal Convolution and Moreau–Yosida Envelope Calculus

Extended-real calculus of infimal convolution, Moreau–Yosida regularization, and Hilbert-space
proximal duality in `EReal`, bridging `VariationalAnalysis.infConv`, `TauCeti.moreauYosida`,
`TauCeti.moreauEnvelope`, `TauCeti.proximalMap`, `TauCeti.strictEpigraph`, and
`TauCeti.fenchelConjugate`.

## Main declarations

* `NumberTheory.NormalMoreauKakutani.erealInfimalConvolution`: universe-polymorphic extended-real
  infimal convolution `(f □ g)(x) = ⨅ z, (f z + g (x - z))` over additive commutative groups,
  with commutative monoid laws, indicator translation, strict-epigraph Minkowski-sum
  characterization (`mem_strictEpigraph_erealInfimalConvolution_iff`), convexity preservation
  (`convex_epigraph_erealInfimalConvolution`), Rockafellar–Moreau conjugation
  (`fenchelConjugate_erealInfimalConvolution`), and exact subdifferential intersection.
* `NumberTheory.NormalMoreauKakutani.moreauYosidaEReal` and
  `NumberTheory.NormalMoreauKakutani.moreauYosidaEnvelope`: extended-real and real-valued
  Moreau–Yosida envelopes, quadratic infimal convolution identification
  (`eq_erealInfimalConvolution`), monotonicity in the regularization parameter `τ`, pointwise
  monotone convergence `moreauEnvelope_tendsto_at_zero` as `τ → 0⁺`, and global minimizer and
  infimum preservation (`moreauEnvelope_argmin_eq`, `iInf_moreauEnvelope_eq`).
* `NumberTheory.NormalMoreauKakutani.moreauEnvelope_lipschitzGrad_proximalDiff`: global Fréchet
  differentiability, exact Hilbert gradient formula, `τ⁻¹`-Lipschitz continuity of the gradient,
  convexity of `moreauYosidaEnvelope φ τ`, and firm nonexpansiveness of `TauCeti.proximalMap φ τ`.
* `NumberTheory.NormalMoreauKakutani.moreauIdentity_proximal_fenchelDual` and
  `NumberTheory.NormalMoreauKakutani.moreauIdentity_proximal_fenchelDual_one`: Moreau's
  primal–dual proximal and envelope decomposition identities for arbitrary `τ > 0` and `τ = 1`.
* Concrete calculus witnesses: Huber loss (`erealInfimalConvolution_abs_sq_div_eq_huberLoss`,
  `moreauYosidaEnvelope_abs_eq_huberLoss`), self-conjugate quadratic energy
  (`fenchelConjugate_innerₗ_half_norm_sq`, `moreauIdentity_half_norm_sq`), block
  soft-thresholding of the Hilbert norm (`proximalMap_norm`, `moreauYosidaEnvelope_norm`),
  non-exact exponential convolution (`erealInfimalConvolution_exp_zero`,
  `not_isInfConvExactAt_exp_zero`), and failure of associativity without lower-boundedness
  (`exists_erealInfimalConvolution_not_assoc`).

## Axioms

Every theorem in this module depends only on the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Gradient

namespace NumberTheory.NormalMoreauKakutani

/-! ### Extended-real infimal convolution and monoid algebra -/

section InfimalConvolution

variable {E : Type*} [AddCommGroup E]

/-- The extended-real *infimal convolution* `(f □ g)(x) = ⨅ z : E, (f z + g (x - z))` of two
functionals `f, g : E → EReal` on an additive commutative group, defined as the canonical wrapper
around `VariationalAnalysis.infConv`. -/
def erealInfimalConvolution (f g : E → EReal) (x : E) : EReal :=
  VariationalAnalysis.infConv f g x

/-- Definitional equality between `erealInfimalConvolution` and `VariationalAnalysis.infConv`. -/
theorem erealInfimalConvolution_def (f g : E → EReal) :
    erealInfimalConvolution f g = VariationalAnalysis.infConv f g := (rfl)

/-- Pointwise bridge rewriting `erealInfimalConvolution f g x` to `VariationalAnalysis.infConv`. -/
@[simp, grind =]
theorem erealInfimalConvolution_apply (f g : E → EReal) (x : E) :
    erealInfimalConvolution f g x = VariationalAnalysis.infConv f g x := (rfl)

/-- Explicit infimum formula for `erealInfimalConvolution f g x`. -/
theorem erealInfimalConvolution_eq_iInf (f g : E → EReal) (x : E) :
    erealInfimalConvolution f g x = ⨅ z : E, (f z + g (x - z)) :=
  VariationalAnalysis.infConv_apply f g x

/-- Upper bound on `erealInfimalConvolution f g x` from any decomposition `x = z + (x - z)`. -/
theorem erealInfimalConvolution_le_add (f g : E → EReal) (x z : E) :
    erealInfimalConvolution f g x ≤ f z + g (x - z) :=
  VariationalAnalysis.infConv_le_add f g x z

/-- Lower-bound characterization for `erealInfimalConvolution f g x`. -/
theorem le_erealInfimalConvolution_iff {f g : E → EReal} {x : E} {a : EReal} :
    a ≤ erealInfimalConvolution f g x ↔ ∀ z, a ≤ f z + g (x - z) :=
  VariationalAnalysis.le_infConv_iff

/-- Pointwise commutativity of `erealInfimalConvolution`. -/
theorem erealInfimalConvolution_comm_apply (f g : E → EReal) (x : E) :
    erealInfimalConvolution f g x = erealInfimalConvolution g f x := by
  rw [erealInfimalConvolution_apply, VariationalAnalysis.infConv_comm,
    erealInfimalConvolution_apply]

/-- Commutativity of extended-real infimal convolution: `f □ g = g □ f`. -/
theorem erealInfimalConvolution_comm (f g : E → EReal) :
    erealInfimalConvolution f g = erealInfimalConvolution g f :=
  VariationalAnalysis.infConv_comm f g

/-- Pointwise monotonicity of extended-real infimal convolution in both arguments. -/
@[gcongr]
theorem erealInfimalConvolution_mono {f f₁ g g₁ : E → EReal} (hf : f ≤ f₁) (hg : g ≤ g₁) :
    erealInfimalConvolution f g ≤ erealInfimalConvolution f₁ g₁ :=
  VariationalAnalysis.infConv_mono hf hg

/-- Real lower bounds on `f` and `g` ensure `erealInfimalConvolution f g x ≠ ⊥`. -/
theorem erealInfimalConvolution_ne_bot_of_bddBelow {f g : E → EReal}
    (hf : ∃ c : ℝ, ∀ z, (c : EReal) ≤ f z) (hg : ∃ c : ℝ, ∀ z, (c : EReal) ≤ g z) (x : E) :
    erealInfimalConvolution f g x ≠ ⊥ := by
  obtain ⟨c₁, hc₁⟩ := hf
  obtain ⟨c₂, hc₂⟩ := hg
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (c₁ + c₂))
    (le_erealInfimalConvolution_iff.2 fun z ↦ ?_)
  rw [EReal.coe_add]
  exact add_le_add (hc₁ z) (hc₂ (x - z))

/-- Associativity of extended-real infimal convolution when `f, g, h` and the intermediate
convolutions `f □ g` and `g □ h` never take `⊥`. -/
theorem erealInfimalConvolution_assoc {f g h : E → EReal}
    (hf : ∀ z, f z ≠ ⊥) (hg : ∀ z, g z ≠ ⊥) (hh : ∀ z, h z ≠ ⊥)
    (hfg : ∀ u, erealInfimalConvolution f g u ≠ ⊥)
    (hgh : ∀ v, erealInfimalConvolution g h v ≠ ⊥) :
    erealInfimalConvolution (erealInfimalConvolution f g) h =
      erealInfimalConvolution f (erealInfimalConvolution g h) :=
  VariationalAnalysis.infConv_assoc hf hg hh hfg hgh

/-- Associativity of extended-real infimal convolution for functions bounded below by reals. -/
theorem erealInfimalConvolution_assoc_of_bddBelow {f g h : E → EReal}
    (hf : ∃ c : ℝ, ∀ z, (c : EReal) ≤ f z) (hg : ∃ c : ℝ, ∀ z, (c : EReal) ≤ g z)
    (hh : ∃ c : ℝ, ∀ z, (c : EReal) ≤ h z) :
    erealInfimalConvolution (erealInfimalConvolution f g) h =
      erealInfimalConvolution f (erealInfimalConvolution g h) :=
  VariationalAnalysis.infConv_assoc_of_bddBelow hf hg hh

/-- Associativity of extended-real infimal convolution for nonnegative extended-real functions. -/
theorem erealInfimalConvolution_assoc_of_nonneg {f g h : E → EReal}
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) (hh : ∀ z, 0 ≤ h z) :
    erealInfimalConvolution (erealInfimalConvolution f g) h =
      erealInfimalConvolution f (erealInfimalConvolution g h) :=
  VariationalAnalysis.infConv_assoc_of_nonneg hf hg hh

/-- Associativity of extended-real infimal convolution when `f, g, h > ⊥` and `f, h < ⊤`. -/
theorem erealInfimalConvolution_assoc_of_ne_top {f g h : E → EReal}
    (hf : ∀ z, f z ≠ ⊥) (hg : ∀ z, g z ≠ ⊥) (hh : ∀ z, h z ≠ ⊥)
    (hf_top : ∀ z, f z ≠ ⊤) (hh_top : ∀ z, h z ≠ ⊤) :
    erealInfimalConvolution (erealInfimalConvolution f g) h =
      erealInfimalConvolution f (erealInfimalConvolution g h) :=
  VariationalAnalysis.infConv_assoc_of_ne_top hf hg hh hf_top hh_top

/-- Right identity law for extended-real infimal convolution with `δ_{0}` when `f > ⊥`. -/
@[simp, grind =]
theorem erealInfimalConvolution_charIndicator_zero {f : E → EReal} (hf : ∀ z, f z ≠ ⊥) :
    erealInfimalConvolution f (VariationalAnalysis.charIndicator ({0} : Set E)) = f :=
  VariationalAnalysis.infConv_charIndicator_zero hf

/-- Left identity law for extended-real infimal convolution with `δ_{0}` when `f > ⊥`. -/
@[simp, grind =]
theorem charIndicator_zero_erealInfimalConvolution {f : E → EReal} (hf : ∀ z, f z ≠ ⊥) :
    erealInfimalConvolution (VariationalAnalysis.charIndicator ({0} : Set E)) f = f :=
  VariationalAnalysis.charIndicator_zero_infConv hf

/-- Convolving a non-`⊥` functional `f` with `δ_{a}` translates `f` by `a`. -/
theorem erealInfimalConvolution_charIndicator_singleton {f : E → EReal} (hf : ∀ z, f z ≠ ⊥)
    (a x : E) :
    erealInfimalConvolution f (VariationalAnalysis.charIndicator ({a} : Set E)) x = f (x - a) := by
  refine le_antisymm ?_ (le_erealInfimalConvolution_iff.2 fun z ↦ ?_)
  · simpa [sub_sub_cancel] using
      erealInfimalConvolution_le_add f (VariationalAnalysis.charIndicator ({a} : Set E)) x (x - a)
  · by_cases hz : x - z = a
    · simp [show z = x - a by rw [← hz, sub_sub_cancel]]
    · rw [VariationalAnalysis.charIndicator_of_notMem (by simpa using hz),
        EReal.add_top_of_ne_bot (hf z)]
      exact le_top

/-- Infimal convolution of characteristic indicators recovers the indicator of the Minkowski sum. -/
@[simp, grind =]
theorem erealInfimalConvolution_charIndicator_eq (S T : Set E) :
    erealInfimalConvolution (VariationalAnalysis.charIndicator S)
      (VariationalAnalysis.charIndicator T) = VariationalAnalysis.charIndicator (S + T) :=
  VariationalAnalysis.infConv_charIndicator_eq S T

private lemma infConv_eq_tauCeti_infimalConv (f g : E → EReal) :
    erealInfimalConvolution f g = TauCeti.infimalConv f g := by
  ext x
  rw [erealInfimalConvolution_eq_iInf, TauCeti.infimalConv_apply]

/-- Global infimum additivity of `erealInfimalConvolution` for proper functionals. -/
theorem iInf_erealInfimalConvolution_of_isProper {f g : E → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g) :
    (⨅ x : E, erealInfimalConvolution f g x) = (⨅ y : E, f y) + (⨅ z : E, g z) := by
  simp_rw [infConv_eq_tauCeti_infimalConv f g]
  exact TauCeti.iInf_infimalConv_of_isProper hf hg

/-- Global infimum additivity of `erealInfimalConvolution` for functionals bounded below by
real constants. -/
theorem iInf_erealInfimalConvolution_of_bddBelow {f g : E → EReal}
    (hf : ∃ c : ℝ, ∀ y, (c : EReal) ≤ f y) (hg : ∃ c : ℝ, ∀ z, (c : EReal) ≤ g z) :
    (⨅ x : E, erealInfimalConvolution f g x) = (⨅ y : E, f y) + (⨅ z : E, g z) := by
  simp_rw [infConv_eq_tauCeti_infimalConv f g]
  exact TauCeti.iInf_infimalConv_of_bddBelow hf hg

/-- Real vertical-shift equivariance in the left argument of `erealInfimalConvolution`. -/
theorem erealInfimalConvolution_add_const_left (f g : E → EReal) (c : ℝ) (x : E) :
    erealInfimalConvolution (fun z ↦ f z + (c : EReal)) g x =
      erealInfimalConvolution f g x + (c : EReal) := by
  rw [erealInfimalConvolution_eq_iInf, erealInfimalConvolution_eq_iInf, EReal.iInf_add_coe]
  exact iInf_congr fun z ↦ add_right_comm (f z) (c : EReal) (g (x - z))

/-- Real vertical-shift equivariance in the right argument of `erealInfimalConvolution`. -/
theorem erealInfimalConvolution_add_const_right (f g : E → EReal) (c : ℝ) (x : E) :
    erealInfimalConvolution f (fun z ↦ g z + (c : EReal)) x =
      erealInfimalConvolution f g x + (c : EReal) := by
  rw [erealInfimalConvolution_eq_iInf, erealInfimalConvolution_eq_iInf, EReal.iInf_add_coe]
  exact iInf_congr fun z ↦ (add_assoc (f z) (g (x - z)) (c : EReal)).symm

/-- Positive real scaling equivariance of `erealInfimalConvolution`:
`(c * f) □ (c * g) = c * (f □ g)` for `0 < c`. -/
theorem erealInfimalConvolution_coe_mul_of_pos {c : ℝ} (hc : 0 < c) (f g : E → EReal) (x : E) :
    erealInfimalConvolution (fun z ↦ (c : EReal) * f z) (fun z ↦ (c : EReal) * g z) x =
      (c : EReal) * erealInfimalConvolution f g x := by
  rw [erealInfimalConvolution_eq_iInf, erealInfimalConvolution_eq_iInf,
    EReal.coe_mul_iInf_of_pos hc]
  refine iInf_congr fun z ↦ ?_
  have hdist (a b : EReal) : (c : EReal) * (a + b) = (c : EReal) * a + (c : EReal) * b := by
    induction a with
    | bot => simp [EReal.coe_mul_bot_of_pos hc]
    | coe r =>
      induction b with
      | bot => simp [EReal.coe_mul_bot_of_pos hc]
      | coe s => norm_cast; ring
      | top =>
        rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul, EReal.coe_add_top]
    | top =>
      induction b with
      | bot => simp [EReal.coe_mul_bot_of_pos hc]
      | coe s =>
        rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul, EReal.top_add_coe]
      | top => simp [EReal.coe_mul_top_of_pos hc]
  exact (hdist (f z) (g (x - z))).symm

end InfimalConvolution

/-! ### Epigraph characterization, convexity, and Fenchel–Legendre duality -/

section EpigraphAndDuality

/-- Minkowski-sum equality for strict real epigraphs under extended-real infimal convolution. -/
theorem strictEpigraph_erealInfimalConvolution {E : Type*} [AddCommGroup E] {f g : E → EReal}
    (hf : ∀ z, f z ≠ ⊥) (hg : ∀ z, g z ≠ ⊥) :
    TauCeti.strictEpigraph (erealInfimalConvolution f g) =
      TauCeti.strictEpigraph f + TauCeti.strictEpigraph g := by
  rw [infConv_eq_tauCeti_infimalConv f g]
  exact TauCeti.strictEpigraph_infimalConv hf hg

/-- Pointwise membership characterization of the strict real epigraph of `erealInfimalConvolution`
as the Minkowski sum of strict real epigraphs. -/
theorem mem_strictEpigraph_erealInfimalConvolution_iff {E : Type*} [AddCommGroup E]
    {f g : E → EReal} (hf : ∀ z, f z ≠ ⊥) (hg : ∀ z, g z ≠ ⊥) (p : E × ℝ) :
    p ∈ TauCeti.strictEpigraph (erealInfimalConvolution f g) ↔
      p ∈ TauCeti.strictEpigraph f + TauCeti.strictEpigraph g := by
  rw [strictEpigraph_erealInfimalConvolution hf hg]

/-- Coordinatewise characterization of `erealInfimalConvolution f g x < r` in terms of real
strict upper bounds on summands. -/
theorem erealInfimalConvolution_lt_coe_iff {E : Type*} [AddCommGroup E] {f g : E → EReal}
    (hf : ∀ z, f z ≠ ⊥) (hg : ∀ z, g z ≠ ⊥) {x : E} {r : ℝ} :
    erealInfimalConvolution f g x < (r : EReal) ↔
      ∃ z : E, ∃ r₁ r₂ : ℝ, f z < (r₁ : EReal) ∧ g (x - z) < (r₂ : EReal) ∧ r₁ + r₂ = r := by
  have hmem := mem_strictEpigraph_erealInfimalConvolution_iff hf hg (x, r)
  rw [TauCeti.mem_strictEpigraph_iff, Set.mem_add] at hmem
  constructor
  · intro hlt
    obtain ⟨⟨z, r₁⟩, hz, ⟨w, r₂⟩, hw, hsum⟩ := hmem.1 hlt
    rw [TauCeti.mem_strictEpigraph_iff] at hz hw
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hsum
    obtain ⟨rfl, rfl⟩ := hsum
    refine ⟨z, r₁, r₂, hz, ?_, rfl⟩
    simpa only [add_sub_cancel_left] using hw
  · rintro ⟨z, r₁, r₂, hz, hw, rfl⟩
    refine hmem.2 ⟨(z, r₁), TauCeti.mem_strictEpigraph_iff.2 hz,
      (x - z, r₂), TauCeti.mem_strictEpigraph_iff.2 hw, ?_⟩
    ext <;> simp

/-- Preservation of epigraphical convexity under extended-real infimal convolution. -/
theorem convex_epigraph_erealInfimalConvolution {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f g : E → EReal} (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ z, g z ≠ ⊥)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | erealInfimalConvolution f g p.1 ≤ (p.2 : EReal)} :=
  VariationalAnalysis.convex_epigraph_infConv hf_bot hg_bot hf_conv hg_conv

/-- Pointwise Rockafellar–Moreau conjugation formula for `erealInfimalConvolution`:
`(f □ g)* y = f* y + g* y` whenever `f, g` avoid `⊥`. -/
theorem fenchelConjugate_erealInfimalConvolution_apply {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f g : E → EReal}
    (hf : ∀ z, f z ≠ ⊥) (hg : ∀ z, g z ≠ ⊥) (y : F) :
    TauCeti.fenchelConjugate B (erealInfimalConvolution f g) y =
      TauCeti.fenchelConjugate B f y + TauCeti.fenchelConjugate B g y :=
  VariationalAnalysis.fenchelConjugate_infConv_apply B hf hg y

/-- **Rockafellar–Moreau conjugation of extended-real infimal convolution**:
`(f □ g)* = f* + g*` whenever `f, g` never take `⊥`. -/
theorem fenchelConjugate_erealInfimalConvolution {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f g : E → EReal}
    (hf : ∀ z, f z ≠ ⊥) (hg : ∀ z, g z ≠ ⊥) :
    TauCeti.fenchelConjugate B (erealInfimalConvolution f g) =
      TauCeti.fenchelConjugate B f + TauCeti.fenchelConjugate B g :=
  VariationalAnalysis.fenchelConjugate_infConv B hf hg

/-- Subdifferential intersection rule at an exact infimal convolution decomposition:
`∂_B (f □ g)(x) = ∂_B f(z) ∩ ∂_B g(x - z)`. -/
theorem subdifferential_erealInfimalConvolution_eq_inter {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f g : E → EReal}
    {x z : E} (hf : ∀ w, f w ≠ ⊥) (hg : ∀ w, g w ≠ ⊥)
    (hex : VariationalAnalysis.IsInfConvExactAt f g x z) :
    TauCeti.subdifferential B (erealInfimalConvolution f g) x =
      TauCeti.subdifferential B f z ∩ TauCeti.subdifferential B g (x - z) :=
  VariationalAnalysis.subdifferential_infConv_eq_inter B hf hg hex

/-- Pointwise membership characterization for `y ∈ ∂_B (f □ g)(x)` when exact at `(x, z)`. -/
theorem mem_subdifferential_erealInfimalConvolution_iff {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f g : E → EReal}
    {x z : E} {y : F} (hf : ∀ w, f w ≠ ⊥) (hg : ∀ w, g w ≠ ⊥)
    (hex : VariationalAnalysis.IsInfConvExactAt f g x z) :
    y ∈ TauCeti.subdifferential B (erealInfimalConvolution f g) x ↔
      y ∈ TauCeti.subdifferential B f z ∧ y ∈ TauCeti.subdifferential B g (x - z) := by
  rw [subdifferential_erealInfimalConvolution_eq_inter B hf hg hex, Set.mem_inter_iff]

end EpigraphAndDuality

/-! ### Moreau–Yosida envelope, monotone convergence, and minimizer preservation -/

section MoreauEnvelopeDefs

/-- The extended-real *Moreau–Yosida regularization* `e_τ φ(x)` on a pseudo-emetric space,
bridging `TauCeti.moreauYosida`. -/
def moreauYosidaEReal {X : Type*} [PseudoEMetricSpace X] (φ : X → EReal) (τ : ℝ≥0) (x : X) :
    EReal :=
  TauCeti.moreauYosida φ τ x

/-- Function-level definitional identity between `moreauYosidaEReal` and `TauCeti.moreauYosida`. -/
theorem moreauYosidaEReal_def {X : Type*} [PseudoEMetricSpace X] (φ : X → EReal) (τ : ℝ≥0) :
    moreauYosidaEReal φ τ = TauCeti.moreauYosida φ τ := (rfl)

/-- Pointwise evaluation bridge from `moreauYosidaEReal` to `TauCeti.moreauYosida`. -/
@[simp, grind =]
theorem moreauYosidaEReal_apply {X : Type*} [PseudoEMetricSpace X] (φ : X → EReal) (τ : ℝ≥0)
    (x : X) :
    moreauYosidaEReal φ τ x = TauCeti.moreauYosida φ τ x := (rfl)

/-- The real-valued *Moreau–Yosida envelope* `(e_τ φ(x)).toReal` on a normed additive commutative
group, bridging `TauCeti.moreauEnvelope`. -/
def moreauYosidaEnvelope {H : Type*} [NormedAddCommGroup H] (φ : H → EReal) (τ : ℝ≥0)
    (x : H) : ℝ :=
  TauCeti.moreauEnvelope φ τ x

/-- Function-level definitional identity between `moreauYosidaEnvelope` and
`TauCeti.moreauEnvelope`. -/
theorem moreauYosidaEnvelope_def {H : Type*} [NormedAddCommGroup H] (φ : H → EReal) (τ : ℝ≥0) :
    moreauYosidaEnvelope φ τ = TauCeti.moreauEnvelope φ τ := (rfl)

/-- Pointwise evaluation bridge from `moreauYosidaEnvelope` to `TauCeti.moreauEnvelope`. -/
@[simp, grind =]
theorem moreauYosidaEnvelope_apply {H : Type*} [NormedAddCommGroup H] (φ : H → EReal) (τ : ℝ≥0)
    (x : H) :
    moreauYosidaEnvelope φ τ x = TauCeti.moreauEnvelope φ τ x := (rfl)

/-- Expressing `moreauYosidaEnvelope` as the real part of `moreauYosidaEReal`. -/
theorem moreauYosidaEnvelope_eq_toReal_moreauYosidaEReal {H : Type*} [NormedAddCommGroup H]
    (φ : H → EReal) (τ : ℝ≥0) (x : H) :
    moreauYosidaEnvelope φ τ x = (moreauYosidaEReal φ τ x).toReal :=
  TauCeti.moreauEnvelope_def φ τ x

/-- At `τ = 0`, `moreauYosidaEReal φ 0 x` recovers `φ x` on any normed additive group provided `φ`
never takes `⊥`. -/
theorem moreauYosidaEReal_zero_of_ne_bot {H : Type*} [NormedAddCommGroup H] {φ : H → EReal}
    (hbot : ∀ z, φ z ≠ ⊥) (x : H) :
    moreauYosidaEReal φ 0 x = φ x := by
  rw [moreauYosidaEReal_apply]
  refine le_antisymm (TauCeti.moreauYosida_le_self φ 0 x)
    (TauCeti.le_moreauYosida_iff.2 fun y _ ↦ ?_)
  by_cases hy : y = x
  · subst hy; simp
  · have hed : edist x y ≠ 0 := by simpa [edist_eq_zero, eq_comm] using hy
    rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero (pow_ne_zero 2 hed),
      EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hbot y)]
    exact le_top

/-- Global antitonicity of `moreauYosidaEReal φ · x` in `τ : ℝ≥0`. -/
theorem antitone_moreauYosidaEReal {X : Type*} [PseudoEMetricSpace X] (φ : X → EReal) (x : X) :
    Antitone (fun τ : ℝ≥0 ↦ moreauYosidaEReal φ τ x) :=
  TauCeti.antitone_moreauYosida φ x

private lemma moreauYosida_eq_infConv {E : Type*} [SeminormedAddCommGroup E]
    (φ : E → EReal) {τ : ℝ≥0} (hτ : 0 < τ) :
    TauCeti.moreauYosida φ τ =
      VariationalAnalysis.infConv φ (fun z ↦ ((‖z‖ ^ 2 / (2 * τ) : ℝ) : EReal)) := by
  ext x
  rw [TauCeti.moreauYosida_eq_iInf, VariationalAnalysis.infConv_apply]
  exact iInf_congr fun y ↦ by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x y, dist_eq_norm]

/-- On any seminormed additive commutative group, for `0 < τ`, the extended-real Moreau–Yosida
regularization coincides with infimal convolution against the quadratic kernel `‖·‖² / (2τ)`. -/
theorem eq_erealInfimalConvolution {E : Type*} [SeminormedAddCommGroup E] (φ : E → EReal)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    moreauYosidaEReal φ τ =
      erealInfimalConvolution φ (fun z ↦ ((‖z‖ ^ 2 / (2 * τ) : ℝ) : EReal)) := by
  rw [moreauYosidaEReal_def, erealInfimalConvolution_def]
  exact moreauYosida_eq_infConv φ hτ

end MoreauEnvelopeDefs

section MoreauMonotonicityAndConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal}

/-- Under properness, epigraph convexity, and lower semicontinuity, `moreauYosidaEnvelope φ τ x`
coerces back to `moreauYosidaEReal φ τ x` for every `0 < τ`. -/
theorem coe_moreauYosidaEnvelope_eq_moreauYosidaEReal (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    ((moreauYosidaEnvelope φ τ x : ℝ) : EReal) = moreauYosidaEReal φ τ x :=
  TauCeti.coe_moreauEnvelope_eq_moreauYosida hφ hconv hlsc hτ x

/-- For `0 < τ`, the Moreau–Yosida envelope lies pointwise below `φ`. -/
theorem moreauYosidaEnvelope_le_apply (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    ((moreauYosidaEnvelope φ τ x : ℝ) : EReal) ≤ φ x := by
  rw [coe_moreauYosidaEnvelope_eq_moreauYosidaEReal hφ hconv hlsc hτ x, moreauYosidaEReal_apply]
  exact TauCeti.moreauYosida_le_self φ τ x

/-- Attainment identity for `moreauYosidaEnvelope` at `TauCeti.proximalMap φ τ x`. -/
theorem moreauYosidaEnvelope_eq_toReal_add_div (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    moreauYosidaEnvelope φ τ x =
      (φ (TauCeti.proximalMap φ τ x)).toReal + ‖x - TauCeti.proximalMap φ τ x‖ ^ 2 / (2 * τ) :=
  TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ x

/-- Parameter comparison for `moreauYosidaEnvelope`: `0 < τ₁ ≤ τ₂` implies
`moreauYosidaEnvelope φ τ₂ x ≤ moreauYosidaEnvelope φ τ₁ x`. -/
theorem moreauYosidaEnvelope_le_of_le (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {τ₁ τ₂ : ℝ≥0} (hτ₁ : 0 < τ₁) (hle : τ₁ ≤ τ₂) (x : H) :
    moreauYosidaEnvelope φ τ₂ x ≤ moreauYosidaEnvelope φ τ₁ x := by
  have hτ₂ : 0 < τ₂ := hτ₁.trans_le hle
  rw [← EReal.coe_le_coe_iff, coe_moreauYosidaEnvelope_eq_moreauYosidaEReal hφ hconv hlsc hτ₂ x,
    coe_moreauYosidaEnvelope_eq_moreauYosidaEReal hφ hconv hlsc hτ₁ x]
  exact antitone_moreauYosidaEReal φ x hle

/-- On `(0, ∞)`, `τ ↦ moreauYosidaEnvelope φ τ x` is antitone. -/
theorem antitoneOn_moreauYosidaEnvelope (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (x : H) :
    AntitoneOn (fun τ : ℝ≥0 ↦ moreauYosidaEnvelope φ τ x) (Set.Ioi 0) :=
  fun _ hτ₁ _ _ hle ↦ moreauYosidaEnvelope_le_of_le hφ hconv hlsc hτ₁ hle x

/-- On positive steps `{τ : ℝ≥0 // 0 < τ}`, `τ ↦ ((moreauYosidaEnvelope φ τ.1 x : ℝ) : EReal)`
is antitone. -/
theorem antitone_coe_moreauYosidaEnvelope_pos (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (x : H) :
    Antitone (fun τ : {τ : ℝ≥0 // 0 < τ} ↦ ((moreauYosidaEnvelope φ τ.1 x : ℝ) : EReal)) :=
  fun _ _ hle ↦ EReal.coe_le_coe_iff.2
    (moreauYosidaEnvelope_le_of_le hφ hconv hlsc (Subtype.prop _) hle x)

/-- On positive steps `{t : ℝ≥0 // 0 < t}`, the inverse-parameterized envelope
`t ↦ ((moreauYosidaEnvelope φ t.1⁻¹ x : ℝ) : EReal)` is monotone increasing. -/
theorem monotone_coe_moreauYosidaEnvelope_inv_pos (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (x : H) :
    Monotone (fun t : {t : ℝ≥0 // 0 < t} ↦ ((moreauYosidaEnvelope φ t.1⁻¹ x : ℝ) : EReal)) :=
  fun _ _ hle ↦ EReal.coe_le_coe_iff.2 (moreauYosidaEnvelope_le_of_le hφ hconv hlsc
    (inv_pos.2 (Subtype.prop _)) ((inv_le_inv₀ (Subtype.prop _) (Subtype.prop _)).2 hle) x)

/-- At any point `x` in the effective domain (`φ x ≠ ⊤`), `((moreauYosidaEnvelope φ · x) : EReal)`
is globally antitone on `ℝ≥0` (including at `τ = 0`). -/
theorem antitone_coe_moreauYosidaEnvelope_of_ne_top (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {x : H} (hx : φ x ≠ ⊤) :
    Antitone (fun τ : ℝ≥0 ↦ ((moreauYosidaEnvelope φ τ x : ℝ) : EReal)) := by
  have heq (τ : ℝ≥0) : ((moreauYosidaEnvelope φ τ x : ℝ) : EReal) = moreauYosidaEReal φ τ x := by
    rcases eq_or_ne τ 0 with rfl | hτ
    · rw [moreauYosidaEnvelope_eq_toReal_moreauYosidaEReal,
        moreauYosidaEReal_zero_of_ne_bot hφ.ne_bot x, EReal.coe_toReal hx (hφ.ne_bot x)]
    · exact coe_moreauYosidaEnvelope_eq_moreauYosidaEReal hφ hconv hlsc (pos_iff_ne_zero.2 hτ) x
  intro τ₁ τ₂ hle
  dsimp only
  rw [heq τ₁, heq τ₂]
  exact antitone_moreauYosidaEReal φ x hle

omit [CompleteSpace H] in
private lemma exists_continuous_affine_minorant (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) :
    ∃ (ℓ : H →L[ℝ] ℝ) (c : ℝ), ∀ y : H, ((ℓ y + c : ℝ) : EReal) ≤ φ y := by
  obtain ⟨x₀, hx₀⟩ := hφ.exists_ne_top
  have ht : (((φ x₀).toReal - 1 : ℝ) : EReal) < φ x₀ :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀ (hφ.ne_bot x₀))
  obtain ⟨ℓ, c, hle, -⟩ := TauCeti.exists_affine_le_of_lt hconv hlsc hφ.ne_bot ht
  exact ⟨ℓ, c, hle⟩

/-- **Proximal convergence as `τ → 0⁺`**: at every point `x` in the effective domain (`φ x ≠ ⊤`),
`TauCeti.proximalMap φ τ x → x` along `𝓝[>] (0 : ℝ≥0)`. -/
theorem tendsto_proximalMap_at_zero (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {x : H} (hx : φ x ≠ ⊤) :
    Filter.Tendsto (fun τ : ℝ≥0 ↦ TauCeti.proximalMap φ τ x) (𝓝[>] (0 : ℝ≥0)) (𝓝 x) := by
  obtain ⟨ℓ, c, hminor⟩ := exists_continuous_affine_minorant hφ hconv hlsc
  set B : ℝ := max ((φ x).toReal - (ℓ x + c)) 0
  have hB : 0 ≤ B := le_max_right _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  set τ₀' : ℝ := min (ε / (4 * (‖ℓ‖ + 1))) (ε ^ 2 / (4 * (B + 1)))
  have hτ₀'_pos : 0 < τ₀' := lt_min (by positivity) (by positivity)
  set τ₀ : ℝ≥0 := ⟨τ₀', hτ₀'_pos.le⟩
  have hτ₀_pos : (0 : ℝ≥0) < τ₀ := hτ₀'_pos
  have hmem : Set.Ioo (0 : ℝ≥0) τ₀ ∈ 𝓝[>] (0 : ℝ≥0) :=
    inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hτ₀_pos)
  filter_upwards [hmem] with τ hτ
  have hτ_pos : 0 < τ := hτ.1
  have hτ_real : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ_pos
  have hτ_le : (τ : ℝ) ≤ τ₀' := hτ.2.le
  set p := TauCeti.proximalMap φ τ x
  have hp_top := TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hτ_pos x
  have hmin := hminor p
  rw [← EReal.coe_toReal hp_top (hφ.ne_bot p), EReal.coe_le_coe_iff] at hmin
  have hℓp : ℓ x + c - ‖ℓ‖ * ‖x - p‖ ≤ ℓ p + c := by
    have hsplit : ℓ p = ℓ x + ℓ (p - x) := by rw [← map_add, add_sub_cancel]
    have hbd : |ℓ (p - x)| ≤ ‖ℓ‖ * ‖x - p‖ := by
      simpa only [Real.norm_eq_abs, norm_sub_rev] using ℓ.le_opNorm (p - x)
    linarith [neg_abs_le (ℓ (p - x))]
  have hle_x := TauCeti.moreauEnvelope_le_toReal_add_div hφ hconv hlsc hτ_pos x hx
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero] at hle_x
  have h_eq := TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ_pos x
  have hquad : ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) ≤ ‖ℓ‖ * ‖x - p‖ + B := by
    have hB_ge : (φ x).toReal - (ℓ x + c) ≤ B := le_max_left _ _
    linarith
  have hquad_mul : ‖x - p‖ ^ 2 ≤ 2 * (τ : ℝ) * ‖ℓ‖ * ‖x - p‖ + 2 * (τ : ℝ) * B := by
    have hmul := mul_le_mul_of_nonneg_left hquad (show (0 : ℝ) ≤ 2 * τ by positivity)
    have hlhs : 2 * (τ : ℝ) * (‖x - p‖ ^ 2 / (2 * τ)) = ‖x - p‖ ^ 2 := by
      field_simp [hτ_real.ne']
    linarith
  rw [dist_eq_norm, norm_sub_rev p x]
  by_contra! hge
  have h1 : 2 * (τ : ℝ) * ‖ℓ‖ ≤ ε / 2 := by
    have hle1 : (τ : ℝ) ≤ ε / (4 * (‖ℓ‖ + 1)) := hτ_le.trans (min_le_left _ _)
    have hmul := mul_le_mul_of_nonneg_left hle1 (show (0 : ℝ) ≤ 2 * ‖ℓ‖ by positivity)
    have hrhs : 2 * ‖ℓ‖ * (ε / (4 * (‖ℓ‖ + 1))) ≤ ε / 2 := by
      have hℓ1 : 0 < ‖ℓ‖ + 1 := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have h2 : 2 * (τ : ℝ) * B < ε ^ 2 / 2 := by
    have hle2 : (τ : ℝ) ≤ ε ^ 2 / (4 * (B + 1)) := hτ_le.trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle2 (show (0 : ℝ) ≤ 2 * B by positivity)
    have hrhs : 2 * B * (ε ^ 2 / (4 * (B + 1))) < ε ^ 2 / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hε]
    have hcomm : 2 * (τ : ℝ) * B = 2 * B * (τ : ℝ) := by ring
    exact hcomm ▸ hmul.trans_lt hrhs
  have h3 : 2 * (τ : ℝ) * ‖ℓ‖ * ‖x - p‖ ≤ (ε / 2) * ‖x - p‖ :=
    mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have h4 : (ε / 2) * ε ≤ (ε / 2) * ‖x - p‖ := mul_le_mul_of_nonneg_left hge (by positivity)
  have h5 : ε * ‖x - p‖ ≤ ‖x - p‖ ^ 2 := by
    nlinarith [norm_nonneg (x - p)]
  linarith

omit [CompleteSpace H] in
private lemma eventual_coe_lt_moreauYosidaEReal (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {x : H} {r' : ℝ} (hr' : (r' : EReal) < φ x) :
    ∃ τ₀ : ℝ≥0, 0 < τ₀ ∧
      ∀ τ : ℝ≥0, 0 < τ → τ ≤ τ₀ → (r' : EReal) ≤ moreauYosidaEReal φ τ x := by
  obtain ⟨ℓ, c, hminor⟩ := exists_continuous_affine_minorant hφ hconv hlsc
  have hopen : IsOpen {y : H | (r' : EReal) < φ y} := hlsc.isOpen_preimage (r' : EReal)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1 hopen x hr'
  set A : ℝ := max (r' - (ℓ x + c)) 0
  have hA : 0 ≤ A := le_max_right _ _
  set τ₀' : ℝ := δ ^ 2 / (2 * (‖ℓ‖ * δ + A + 1))
  have hdenom_pos : 0 < ‖ℓ‖ * δ + A + 1 := by positivity
  have hτ₀'_pos : 0 < τ₀' := by positivity
  refine ⟨⟨τ₀', hτ₀'_pos.le⟩, hτ₀'_pos, fun τ hτ hτ_le ↦ ?_⟩
  rw [moreauYosidaEReal_apply, TauCeti.le_moreauYosida_iff]
  intro y _
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x y, dist_eq_norm]
  by_cases hxy : ‖x - y‖ < δ
  · have hy_ball : y ∈ Metric.ball x δ := by
      simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev y x] using hxy
    exact (hball hy_ball).le.trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))
  · have hge : δ ≤ ‖x - y‖ := not_lt.1 hxy
    have hτ_real : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
    have hτ_le_real : (τ : ℝ) ≤ τ₀' := hτ_le
    refine le_trans ?_ (add_le_add_left (hminor y) _)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hℓy : ℓ x + c - ‖ℓ‖ * ‖x - y‖ ≤ ℓ y + c := by
      have hsplit : ℓ y = ℓ x + ℓ (y - x) := by rw [← map_add, add_sub_cancel]
      have hbd : |ℓ (y - x)| ≤ ‖ℓ‖ * ‖x - y‖ := by
        simpa only [Real.norm_eq_abs, norm_sub_rev] using ℓ.le_opNorm (y - x)
      linarith [neg_abs_le (ℓ (y - x))]
    have hτ_inv : ‖x - y‖ ^ 2 / (2 * τ₀') ≤ ‖x - y‖ ^ 2 / (2 * (τ : ℝ)) := by
      gcongr
    have hbase : δ ^ 2 / (2 * τ₀') - ‖ℓ‖ * δ = A + 1 := by
      dsimp only [τ₀']; field_simp [hdenom_pos.ne']; ring
    have hdiff : ‖x - y‖ ^ 2 / (2 * τ₀') - ‖ℓ‖ * ‖x - y‖ - (δ ^ 2 / (2 * τ₀') - ‖ℓ‖ * δ) =
        (‖x - y‖ - δ) * ((‖x - y‖ + δ) / (2 * τ₀') - ‖ℓ‖) := by
      field_simp [hτ₀'_pos.ne']; ring
    have hslope : ‖ℓ‖ ≤ (‖x - y‖ + δ) / (2 * τ₀') := by
      have h2 : δ / τ₀' = 2 * (‖ℓ‖ * δ + A + 1) / δ := by
        dsimp only [τ₀']; field_simp [hδ_pos.ne', hdenom_pos.ne']
      have h3 : ‖ℓ‖ ≤ δ / τ₀' := by
        rw [h2, le_div_iff₀ hδ_pos]; nlinarith
      have h4 : δ / τ₀' ≤ (‖x - y‖ + δ) / (2 * τ₀') := by
        rw [div_le_div_iff₀ hτ₀'_pos (by positivity)]; nlinarith
      exact h3.trans h4
    have hmon : 0 ≤ (‖x - y‖ - δ) * ((‖x - y‖ + δ) / (2 * τ₀') - ‖ℓ‖) :=
      mul_nonneg (sub_nonneg.2 hge) (sub_nonneg.2 hslope)
    have hA_ge : r' - (ℓ x + c) ≤ A := le_max_left _ _
    linarith

/-- **Pointwise convergence of the Moreau–Yosida envelope at `0⁺`**: for any proper,
epigraph-convex, lower semicontinuous functional `φ : H → EReal` on a Hilbert space `H` and any
`x : H` (including when `φ x = ⊤`), `((moreauYosidaEnvelope φ τ x : ℝ) : EReal) → φ x` along
`𝓝[>] (0 : ℝ≥0)`. -/
theorem moreauEnvelope_tendsto_at_zero (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (x : H) :
    Filter.Tendsto (fun τ : ℝ≥0 ↦ ((moreauYosidaEnvelope φ τ x : ℝ) : EReal))
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (φ x)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases eq_or_ne a ⊥ with rfl | ha_bot
    · filter_upwards [self_mem_nhdsWithin] with τ _
      exact EReal.bot_lt_coe _
    · have ha_top : a ≠ ⊤ := ne_top_of_lt ha
      have ha_coe : a = ((a.toReal : ℝ) : EReal) := (EReal.coe_toReal ha_top ha_bot).symm
      rw [ha_coe] at ha
      obtain ⟨r', hr'₁, hr'₂⟩ := EReal.exists_between_coe_real ha
      obtain ⟨τ₀, hτ₀_pos, hbd⟩ := eventual_coe_lt_moreauYosidaEReal hφ hconv hlsc hr'₂
      have hmem : Set.Ioo (0 : ℝ≥0) τ₀ ∈ 𝓝[>] (0 : ℝ≥0) :=
        inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hτ₀_pos)
      filter_upwards [hmem] with τ hτ
      have hlt : a < (r' : EReal) := ha_coe ▸ hr'₁
      refine hlt.trans_le ((hbd τ hτ.1 hτ.2.le).trans_eq ?_)
      exact (coe_moreauYosidaEnvelope_eq_moreauYosidaEReal hφ hconv hlsc hτ.1 x).symm
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (moreauYosidaEnvelope_le_apply hφ hconv hlsc hτ x).trans_lt hb

/-- Combined pointwise monotone convergence of the Moreau–Yosida envelope as `τ → 0⁺`:
`moreauYosidaEnvelope φ τ x` is antitone on `(0, ∞)`, monotone in `τ⁻¹`, and converges in `EReal`
to `φ x` along `𝓝[>] (0 : ℝ≥0)`. -/
theorem moreauEnvelope_monotone_tendsto_at_zero (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (x : H) :
    Antitone (fun τ : {τ : ℝ≥0 // 0 < τ} ↦ ((moreauYosidaEnvelope φ τ.1 x : ℝ) : EReal)) ∧
      Monotone (fun t : {t : ℝ≥0 // 0 < t} ↦ ((moreauYosidaEnvelope φ t.1⁻¹ x : ℝ) : EReal)) ∧
      Filter.Tendsto (fun τ : ℝ≥0 ↦ ((moreauYosidaEnvelope φ τ x : ℝ) : EReal))
        (𝓝[>] (0 : ℝ≥0)) (𝓝 (φ x)) :=
  ⟨antitone_coe_moreauYosidaEnvelope_pos hφ hconv hlsc x,
    monotone_coe_moreauYosidaEnvelope_inv_pos hφ hconv hlsc x,
    moreauEnvelope_tendsto_at_zero hφ hconv hlsc x⟩

/-- Real-valued pointwise convergence of `moreauYosidaEnvelope φ τ x` to `(φ x).toReal` when `x`
lies in the effective domain (`φ x ≠ ⊤`). -/
theorem moreauEnvelope_tendsto_at_zero_of_ne_top (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {x : H} (hx : φ x ≠ ⊤) :
    Filter.Tendsto (fun τ : ℝ≥0 ↦ moreauYosidaEnvelope φ τ x)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (φ x).toReal) := by
  set r : ℝ := (φ x).toReal
  have hcoe : φ x = (r : EReal) := (EReal.coe_toReal hx (hφ.ne_bot x)).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt : ((r - ε : ℝ) : EReal) < φ x := by
    rw [hcoe, EReal.coe_lt_coe_iff]; linarith
  have hev := (tendsto_order.1 (moreauEnvelope_tendsto_at_zero hφ hconv hlsc x)).1 _ hlt
  filter_upwards [self_mem_nhdsWithin, hev] with τ hτ hlow
  have hle := moreauYosidaEnvelope_le_apply hφ hconv hlsc hτ x
  rw [hcoe, EReal.coe_le_coe_iff] at hle
  rw [EReal.coe_lt_coe_iff] at hlow
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Pointwise global-minimizer equivalence between `moreauYosidaEnvelope φ τ` and `φ`. -/
theorem isMinOn_moreauYosidaEnvelope_iff (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    IsMinOn (moreauYosidaEnvelope φ τ) Set.univ x ↔ IsMinOn φ Set.univ x := by
  refine ⟨fun hmin ↦ ?_, fun hmin ↦ isMinOn_univ_iff.2 fun y ↦ ?_⟩
  · rw [← TauCeti.proximalMap_eq_self_iff_isMinOn hφ hconv hlsc hτ x]
    set p := TauCeti.proximalMap φ τ x
    have hMx : moreauYosidaEnvelope φ τ x = (φ p).toReal + ‖x - p‖ ^ 2 / (2 * τ) :=
      moreauYosidaEnvelope_eq_toReal_add_div hφ hconv hlsc hτ x
    have hMp_le : moreauYosidaEnvelope φ τ p ≤ (φ p).toReal := by
      have hle := moreauYosidaEnvelope_le_apply hφ hconv hlsc hτ p
      have hp_top : φ p ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hτ x
      rwa [← EReal.coe_toReal hp_top (hφ.ne_bot p), EReal.coe_le_coe_iff] at hle
    have hmin_p : moreauYosidaEnvelope φ τ x ≤ moreauYosidaEnvelope φ τ p :=
      isMinOn_univ_iff.mp hmin p
    have hdiv_nonpos : ‖x - p‖ ^ 2 / (2 * τ) ≤ 0 := by linarith
    have hτ_pos : (0 : ℝ) < 2 * τ := by
      have := NNReal.coe_pos.2 hτ
      positivity
    have hmul := mul_le_mul_of_nonneg_left hdiv_nonpos hτ_pos.le
    have hsimp : (2 * (τ : ℝ)) * (‖x - p‖ ^ 2 / (2 * τ)) = ‖x - p‖ ^ 2 := by
      field_simp [hτ_pos.ne']
    rw [hsimp, mul_zero] at hmul
    have hsq0 : ‖x - p‖ ^ 2 = 0 := le_antisymm hmul (sq_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm
  · have hpx : TauCeti.proximalMap φ τ x = x :=
      (TauCeti.proximalMap_eq_self_iff_isMinOn hφ hconv hlsc hτ x).mpr hmin
    have hMx : moreauYosidaEnvelope φ τ x = (φ x).toReal := by
      have h := moreauYosidaEnvelope_eq_toReal_add_div hφ hconv hlsc hτ x
      rwa [hpx, sub_self, norm_zero, zero_pow (by norm_num), zero_div, add_zero] at h
    have hMy := moreauYosidaEnvelope_eq_toReal_add_div hφ hconv hlsc hτ y
    have hφ_le := EReal.toReal_le_toReal
      (isMinOn_univ_iff.mp hmin (TauCeti.proximalMap φ τ y))
      (hφ.ne_bot x) (TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hτ y)
    linarith [show (0 : ℝ) ≤ ‖y - TauCeti.proximalMap φ τ y‖ ^ 2 / (2 * τ) by positivity]

/-- **Global minimizer preservation**: for any proper, convex, lower semicontinuous `φ : H → EReal`
and `0 < τ`, `argmin_H (moreauYosidaEnvelope φ τ) = argmin_H φ`. -/
theorem moreauEnvelope_argmin_eq (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {τ : ℝ≥0} (hτ : 0 < τ) :
    {x : H | IsMinOn (moreauYosidaEnvelope φ τ) Set.univ x} =
      {x : H | IsMinOn φ Set.univ x} := by
  ext x
  exact isMinOn_moreauYosidaEnvelope_iff hφ hconv hlsc hτ x

/-- **Global infimum preservation** for `moreauYosidaEReal` on any pseudo-emetric space. -/
theorem iInf_moreauYosidaEReal_eq {X : Type*} [PseudoEMetricSpace X] (φ : X → EReal) (τ : ℝ≥0) :
    (⨅ x : X, moreauYosidaEReal φ τ x) = ⨅ x : X, φ x := by
  simp_rw [moreauYosidaEReal_apply]
  exact le_antisymm (iInf_mono fun x ↦ TauCeti.moreauYosida_le_self φ τ x)
    (le_iInf fun _ ↦ TauCeti.le_moreauYosida_iff.2 fun y _ ↦
      (iInf_le φ y).trans (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)))

/-- **Global infimum preservation** for `moreauYosidaEnvelope`:
`⨅ x, ((moreauYosidaEnvelope φ τ x : ℝ) : EReal) = ⨅ x, φ x`. -/
theorem iInf_moreauEnvelope_eq (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {τ : ℝ≥0} (hτ : 0 < τ) :
    (⨅ x : H, ((moreauYosidaEnvelope φ τ x : ℝ) : EReal)) = ⨅ x : H, φ x := by
  simp_rw [coe_moreauYosidaEnvelope_eq_moreauYosidaEReal hφ hconv hlsc hτ]
  exact iInf_moreauYosidaEReal_eq φ τ

end MoreauMonotonicityAndConvergence

/-! ### Envelope convexity, proximal firm nonexpansiveness, and $C^{1,1}$ differentiability -/

section SmoothnessAndFirmNonexpansiveness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal} {τ : ℝ≥0}

/-- Global convexity of the real-valued Moreau–Yosida envelope `moreauYosidaEnvelope φ τ`. -/
theorem convexOn_moreauYosidaEnvelope (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) :
    ConvexOn ℝ Set.univ (moreauYosidaEnvelope φ τ) := by
  simpa only [moreauYosidaEnvelope_def] using TauCeti.convexOn_moreauEnvelope hφ hconv hlsc hτ

/-- **Firm nonexpansiveness of `TauCeti.proximalMap φ τ` (quadratic form)**:
`‖prox φ τ x - prox φ τ y‖² + ‖(x - prox φ τ x) - (y - prox φ τ y)‖² ≤ ‖x - y‖²`. -/
theorem norm_proximalMap_sub_sq_add_norm_sub_sq_le (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) (x y : H) :
    ‖TauCeti.proximalMap φ τ x - TauCeti.proximalMap φ τ y‖ ^ 2 +
        ‖(x - TauCeti.proximalMap φ τ x) - (y - TauCeti.proximalMap φ τ y)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 :=
  TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le hφ hconv hlsc hτ x y

/-- **Firm nonexpansiveness of `TauCeti.proximalMap φ τ` (inner-product form)**:
`‖prox φ τ x - prox φ τ y‖² ≤ ⟪prox φ τ x - prox φ τ y, x - y⟫`. -/
theorem norm_proximalMap_sub_sq_le_inner (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) (x y : H) :
    ‖TauCeti.proximalMap φ τ x - TauCeti.proximalMap φ τ y‖ ^ 2 ≤
      ⟪TauCeti.proximalMap φ τ x - TauCeti.proximalMap φ τ y, x - y⟫ :=
  TauCeti.norm_proximalMap_sub_sq_le_inner hφ hconv hlsc hτ x y

/-- `1`-Lipschitz continuity (nonexpansiveness) of `TauCeti.proximalMap φ τ`. -/
theorem lipschitzWith_one_proximalMap (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) :
    LipschitzWith 1 (TauCeti.proximalMap φ τ) :=
  TauCeti.lipschitzWith_proximalMap hφ hconv hlsc hτ

/-- Fixed-point optimality characterization: `TauCeti.proximalMap φ τ x = x` iff `x` globally
minimizes `φ`. -/
theorem proximalMap_eq_self_iff_isMinOn (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) (x : H) :
    TauCeti.proximalMap φ τ x = x ↔ IsMinOn φ Set.univ x :=
  TauCeti.proximalMap_eq_self_iff_isMinOn hφ hconv hlsc hτ x

/-- Global Fréchet differentiability of `moreauYosidaEnvelope φ τ`. -/
theorem differentiable_moreauYosidaEnvelope (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) :
    Differentiable ℝ (moreauYosidaEnvelope φ τ) :=
  TauCeti.differentiable_moreauEnvelope hφ hconv hlsc hτ

/-- Pointwise Fréchet gradient of `moreauYosidaEnvelope φ τ` at `x`:
`HasGradientAt (moreauYosidaEnvelope φ τ) ((τ : ℝ)⁻¹ • (x - TauCeti.proximalMap φ τ x)) x`. -/
theorem hasGradientAt_moreauYosidaEnvelope (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) (x : H) :
    HasGradientAt (moreauYosidaEnvelope φ τ) ((τ : ℝ)⁻¹ • (x - TauCeti.proximalMap φ τ x)) x :=
  TauCeti.hasGradientAt_moreauEnvelope hφ hconv hlsc hτ x

/-- Explicit formula for `∇ (moreauYosidaEnvelope φ τ) x`. -/
theorem gradient_moreauYosidaEnvelope (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) (x : H) :
    ∇ (moreauYosidaEnvelope φ τ) x = (τ : ℝ)⁻¹ • (x - TauCeti.proximalMap φ τ x) :=
  TauCeti.gradient_moreauEnvelope hφ hconv hlsc hτ x

/-- Global `τ⁻¹`-Lipschitz continuity of the gradient `∇ (moreauYosidaEnvelope φ τ)`. -/
theorem lipschitzWith_gradient_moreauYosidaEnvelope (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) :
    LipschitzWith τ⁻¹ (∇ (moreauYosidaEnvelope φ τ)) :=
  TauCeti.lipschitzWith_gradient_moreauEnvelope hφ hconv hlsc hτ

/-- **$C^{1,1}$ proximal differentiability of the Moreau–Yosida envelope**: for any proper,
epigraph-convex, lower semicontinuous `φ : H → EReal` on a Hilbert space `H` and `0 < τ`,
`moreauYosidaEnvelope φ τ` is everywhere Fréchet differentiable with gradient
`∇ (moreauYosidaEnvelope φ τ) x = (τ : ℝ)⁻¹ • (x - TauCeti.proximalMap φ τ x)` which is
`τ⁻¹`-Lipschitz continuous. -/
theorem moreauEnvelope_lipschitzGrad_proximalDiff (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) :
    Differentiable ℝ (moreauYosidaEnvelope φ τ) ∧
      (∀ x : H, HasGradientAt (moreauYosidaEnvelope φ τ)
        ((τ : ℝ)⁻¹ • (x - TauCeti.proximalMap φ τ x)) x) ∧
      (∀ x : H, ∇ (moreauYosidaEnvelope φ τ) x =
        (τ : ℝ)⁻¹ • (x - TauCeti.proximalMap φ τ x)) ∧
      LipschitzWith τ⁻¹ (∇ (moreauYosidaEnvelope φ τ)) :=
  ⟨differentiable_moreauYosidaEnvelope hφ hconv hlsc hτ,
    hasGradientAt_moreauYosidaEnvelope hφ hconv hlsc hτ,
    gradient_moreauYosidaEnvelope hφ hconv hlsc hτ,
    lipschitzWith_gradient_moreauYosidaEnvelope hφ hconv hlsc hτ⟩

end SmoothnessAndFirmNonexpansiveness

/-! ### Moreau's primal–dual decomposition and Fenchel–Moreau biconjugation -/

section MoreauIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal} {τ : ℝ≥0}

/-- Fenchel–Moreau biconjugation for the Hilbert inner-product pairing. -/
theorem fenchelConjugate_innerₗ_biconjugate_eq (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) :
    TauCeti.fenchelConjugate (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) φ) = φ :=
  TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hφ.ne_bot

/-- Moreau's primal–dual proximal decomposition at step size `τ > 0`. -/
theorem eq_proximalMap_add_smul_proximalMap_fenchelConjugate (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) (x : H) :
    x = TauCeti.proximalMap φ τ x +
      (τ : ℝ) • TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H) φ) τ⁻¹
        ((τ : ℝ)⁻¹ • x) :=
  TauCeti.eq_proximalMap_add_smul_proximalMap_fenchelConjugate hφ hconv hlsc hτ x

/-- Moreau's primal–dual envelope decomposition at step size `τ > 0`. -/
theorem moreauYosidaEnvelope_add_fenchelConjugate (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) (x : H) :
    moreauYosidaEnvelope φ τ x +
        moreauYosidaEnvelope (TauCeti.fenchelConjugate (innerₗ H) φ) τ⁻¹ ((τ : ℝ)⁻¹ • x) =
      ‖x‖ ^ 2 / (2 * τ) :=
  TauCeti.moreauEnvelope_add_moreauEnvelope_fenchelConjugate hφ hconv hlsc hτ x

/-- **Moreau's primal–dual proximal and envelope decomposition** at arbitrary `τ > 0`:
`x = prox_{τ φ}(x) + τ • prox_{τ⁻¹ φ*}(τ⁻¹ x)` and
`e_τ φ(x) + e_{τ⁻¹} φ*(τ⁻¹ x) = ‖x‖² / (2τ)`. -/
theorem moreauIdentity_proximal_fenchelDual (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) (x : H) :
    x = TauCeti.proximalMap φ τ x +
        (τ : ℝ) • TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H) φ) τ⁻¹
          ((τ : ℝ)⁻¹ • x) ∧
      moreauYosidaEnvelope φ τ x +
          moreauYosidaEnvelope (TauCeti.fenchelConjugate (innerₗ H) φ) τ⁻¹ ((τ : ℝ)⁻¹ • x) =
        ‖x‖ ^ 2 / (2 * τ) :=
  ⟨eq_proximalMap_add_smul_proximalMap_fenchelConjugate hφ hconv hlsc hτ x,
    moreauYosidaEnvelope_add_fenchelConjugate hφ hconv hlsc hτ x⟩

/-- **Unit-step (`τ = 1`) specialization of Moreau's identity**:
`x = prox_φ(x) + prox_{φ*}(x)` and `e_1 φ(x) + e_1 φ*(x) = ‖x‖² / 2`. -/
theorem moreauIdentity_proximal_fenchelDual_one (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (x : H) :
    x = TauCeti.proximalMap φ 1 x +
        TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H) φ) 1 x ∧
      moreauYosidaEnvelope φ 1 x +
          moreauYosidaEnvelope (TauCeti.fenchelConjugate (innerₗ H) φ) 1 x =
        ‖x‖ ^ 2 / 2 :=
  ⟨(TauCeti.proximalMap_add_proximalMap_fenchelConjugate_one hφ hconv hlsc x).symm,
    TauCeti.moreauEnvelope_add_moreauEnvelope_fenchelConjugate_one hφ hconv hlsc x⟩

end MoreauIdentity

/-! ### Explicit concrete witnesses and non-pathology separations -/

section ConcreteWitnesses

/-- **Huber loss as an extended-real infimal convolution**: for `0 < γ`,
`(|·| □ (·² / (2γ)))(x) = VariationalAnalysis.huberLoss γ x`. -/
theorem erealInfimalConvolution_abs_sq_div_eq_huberLoss {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    erealInfimalConvolution (fun t : ℝ ↦ ((|t| : ℝ) : EReal))
      (fun t : ℝ ↦ ((t ^ 2 / (2 * γ) : ℝ) : EReal)) x =
      (VariationalAnalysis.huberLoss γ x : EReal) :=
  VariationalAnalysis.infConv_abs_sq_div_eq_huberLoss hγ x

/-- Exactness characterization for the Huber infimal convolution (`0 < γ`). -/
theorem isInfConvExactAt_abs_sq_div_iff {γ : ℝ} (hγ : 0 < γ) (x z : ℝ) :
    VariationalAnalysis.IsInfConvExactAt (fun t : ℝ ↦ ((|t| : ℝ) : EReal))
      (fun t : ℝ ↦ ((t ^ 2 / (2 * γ) : ℝ) : EReal)) x z ↔
        z = VariationalAnalysis.huberMinimizer γ x :=
  VariationalAnalysis.isInfConvExactAt_abs_sq_div_iff hγ x z

/-- Existence and uniqueness of the minimizer attaining the Huber infimal convolution (`0 < γ`). -/
theorem existsUnique_isInfConvExactAt_abs_sq_div {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    ∃! z : ℝ, VariationalAnalysis.IsInfConvExactAt (fun t : ℝ ↦ ((|t| : ℝ) : EReal))
      (fun t : ℝ ↦ ((t ^ 2 / (2 * γ) : ℝ) : EReal)) x z :=
  VariationalAnalysis.existsUnique_isInfConvExactAt_abs_sq_div hγ x

/-- **Moreau–Yosida envelope of `|·|` equals the Huber loss**: for `γ : ℝ≥0` with `0 < γ`,
`moreauYosidaEnvelope (fun t ↦ (|t| : EReal)) γ x = VariationalAnalysis.huberLoss γ x`. -/
theorem moreauYosidaEnvelope_abs_eq_huberLoss {γ : ℝ≥0} (hγ : 0 < γ) (x : ℝ) :
    moreauYosidaEnvelope (fun t : ℝ ↦ ((|t| : ℝ) : EReal)) γ x =
      VariationalAnalysis.huberLoss (γ : ℝ) x := by
  rw [moreauYosidaEnvelope_apply, TauCeti.moreauEnvelope_def,
    moreauYosida_eq_infConv _ hγ]
  have hnorm : (fun t : ℝ ↦ ((‖t‖ ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal)) =
      fun t : ℝ ↦ ((t ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal) := by
    ext t; simp only [Real.norm_eq_abs, sq_abs]
  rw [hnorm, VariationalAnalysis.infConv_abs_sq_div_eq_huberLoss (NNReal.coe_pos.2 hγ) x,
    EReal.toReal_coe]

/-- **Self-conjugacy of the half-squared norm** on any real inner product space:
`(‖·‖² / 2)* = ‖·‖² / 2` under `innerₗ H`. -/
theorem fenchelConjugate_innerₗ_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    TauCeti.fenchelConjugate (innerₗ H) (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) =
      fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal) := by
  ext y
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ H) fun z ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : ⟪z, y⟫ - ‖z‖ ^ 2 / 2 = ‖y‖ ^ 2 / 2 - ‖y - z‖ ^ 2 / 2 := by
      rw [norm_sub_sq_real y z, real_inner_comm y z]; ring
    linarith [sq_nonneg ‖y - z‖]
  · have h := TauCeti.sub_le_fenchelConjugate (innerₗ H)
      (fun z : H ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) y y
    rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq, ← EReal.coe_sub] at h
    simpa only [show ‖y‖ ^ 2 - ‖y‖ ^ 2 / 2 = ‖y‖ ^ 2 / 2 by ring] using h

/-- Explicit Moreau–Yosida envelope of `y ↦ ‖y‖² / 2`. -/
theorem moreauYosidaEnvelope_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (τ : ℝ≥0) (x : H) :
    moreauYosidaEnvelope (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) τ x =
      ‖x‖ ^ 2 / (2 * (1 + (τ : ℝ))) :=
  TauCeti.moreauEnvelope_half_norm_sq τ x

/-- Explicit proximal map of `y ↦ ‖y‖² / 2`. -/
theorem proximalMap_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (τ : ℝ≥0) (x : H) :
    TauCeti.proximalMap (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) τ x =
      (1 + (τ : ℝ))⁻¹ • x :=
  TauCeti.proximalMap_half_norm_sq τ x

/-- Explicit primal–dual Moreau witness for `y ↦ ‖y‖² / 2` and its self-conjugate dual. -/
theorem moreauIdentity_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    let φ : H → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
    let φs := TauCeti.fenchelConjugate (innerₗ H) φ
    x = TauCeti.proximalMap φ τ x +
        (τ : ℝ) • TauCeti.proximalMap φs τ⁻¹ ((τ : ℝ)⁻¹ • x) ∧
      moreauYosidaEnvelope φ τ x +
          moreauYosidaEnvelope φs τ⁻¹ ((τ : ℝ)⁻¹ • x) = ‖x‖ ^ 2 / (2 * τ) ∧
      moreauYosidaEnvelope φs τ⁻¹ ((τ : ℝ)⁻¹ • x) =
        ‖x‖ ^ 2 / (2 * (τ : ℝ) * (1 + (τ : ℝ))) := by
  intro φ φs
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hφs : φs = φ := fenchelConjugate_innerₗ_half_norm_sq
  have hdual_env : moreauYosidaEnvelope φs τ⁻¹ ((τ : ℝ)⁻¹ • x) =
      ‖x‖ ^ 2 / (2 * (τ : ℝ) * (1 + (τ : ℝ))) := by
    rw [hφs, moreauYosidaEnvelope_half_norm_sq, NNReal.coe_inv, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hτ'.le), mul_pow]
    field_simp [hτ'.ne']
    ring
  refine ⟨?_, ?_, hdual_env⟩
  · rw [hφs, proximalMap_half_norm_sq, proximalMap_half_norm_sq, NNReal.coe_inv, smul_smul,
      smul_smul, ← add_smul]
    have hsum : (1 + (τ : ℝ))⁻¹ + (τ : ℝ) * (1 + (τ : ℝ)⁻¹)⁻¹ * (τ : ℝ)⁻¹ = 1 := by
      have h1 : (0 : ℝ) < 1 + τ := by positivity
      have h2 : (0 : ℝ) < 1 + (τ : ℝ)⁻¹ := by positivity
      field_simp [hτ'.ne', h1.ne', h2.ne']
      ring
    rw [hsum, one_smul]
  · rw [hdual_env, moreauYosidaEnvelope_half_norm_sq]
    have h1 : (0 : ℝ) < 1 + τ := by positivity
    field_simp [hτ'.ne', h1.ne']
    ring

private lemma moreauYosidaResolvent_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    TauCeti.moreauYosidaResolvent (fun z : H ↦ (‖z‖ : EReal)) τ x =
      {if ‖x‖ ≤ τ then 0 else (1 - (τ : ℝ) / ‖x‖) • x} := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set p : H := if ‖x‖ ≤ τ then 0 else (1 - (τ : ℝ) / ‖x‖) • x
  have hsub : (τ : ℝ)⁻¹ • (x - p) ∈
      TauCeti.subdifferential (innerₗ H) (fun z : H ↦ (‖z‖ : EReal)) p := by
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ H) norm]
    intro z
    rw [innerₗ_apply_apply]
    by_cases hx : ‖x‖ ≤ τ
    · have hp : p = 0 := by simp [p, hx]
      rw [hp, norm_zero, zero_add, sub_zero, sub_zero, real_inner_smul_right]
      have hle := (real_inner_le_norm z x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg z))
      calc
        (τ : ℝ)⁻¹ * ⟪z, x⟫ ≤ (τ : ℝ)⁻¹ * (‖z‖ * τ) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hτ_pos.le)
        _ = ‖z‖ := by field_simp [hτ_pos.ne']
    · have hp : p = (1 - (τ : ℝ) / ‖x‖) • x := by simp [p, hx]
      have hlt : (τ : ℝ) < ‖x‖ := not_le.1 hx
      have hx_pos : 0 < ‖x‖ := hτ_pos.trans hlt
      have hp_norm : ‖p‖ = ‖x‖ - τ := by
        rw [hp, norm_smul, Real.norm_of_nonneg (sub_pos.2 ((div_lt_one hx_pos).2 hlt)).le]
        field_simp [hx_pos.ne']
      have hg : (τ : ℝ)⁻¹ • (x - p) = ‖x‖⁻¹ • x := by
        rw [show x - p = ((τ : ℝ) / ‖x‖) • x by rw [hp]; module, smul_smul]
        congr 1
        field_simp [hτ_pos.ne', hx_pos.ne']
      have hpg : ⟪p, ‖x‖⁻¹ • x⟫ = ‖p‖ := by
        rw [hp_norm, hp, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hx_pos.ne']
      rw [hg, inner_sub_left, hpg, add_sub_cancel, real_inner_smul_right]
      calc
        ‖x‖⁻¹ * ⟪z, x⟫ ≤ ‖x‖⁻¹ * (‖z‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm z x) (inv_nonneg.2 hx_pos.le)
        _ = ‖z‖ := by field_simp [hx_pos.ne']
  have hprop : TauCeti.IsProper (fun z : H ↦ (‖z‖ : EReal)) := TauCeti.isProper_coe _
  have hconv : Convex ℝ {q : H × ℝ | (‖q.1‖ : EReal) ≤ q.2} := by
    convert convexOn_univ_norm.convex_epigraph using 1
    ext ⟨z, r⟩
    simp [EReal.coe_le_coe_iff]
  have hp_mem : p ∈ TauCeti.moreauYosidaResolvent (fun z : H ↦ (‖z‖ : EReal)) τ x :=
    (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv hτ).2 hsub
  have hsubsing := TauCeti.subsingleton_moreauYosidaResolvent hprop hconv hτ x
  ext y
  rw [Set.mem_singleton_iff]
  exact ⟨fun hy ↦ hsubsing hy hp_mem, fun h ↦ h ▸ hp_mem⟩

/-- **Block soft-thresholding of the Hilbert norm**: for `0 < τ`,
`TauCeti.proximalMap (fun z ↦ (‖z‖ : EReal)) τ x = if ‖x‖ ≤ τ then 0 else (1 - τ / ‖x‖) • x`. -/
theorem proximalMap_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    TauCeti.proximalMap (fun z : H ↦ (‖z‖ : EReal)) τ x =
      if ‖x‖ ≤ τ then 0 else (1 - (τ : ℝ) / ‖x‖) • x := by
  have hres := moreauYosidaResolvent_norm hτ x
  have hne : (TauCeti.moreauYosidaResolvent (fun z : H ↦ (‖z‖ : EReal)) τ x).Nonempty := by
    rw [hres]; exact Set.singleton_nonempty _
  have hmem := TauCeti.proximalMap_mem_of_nonempty hne
  rwa [hres, Set.mem_singleton_iff] at hmem

/-- Dead-zone vanishing of block soft-thresholding when `‖x‖ ≤ τ`. -/
theorem proximalMap_norm_of_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ : ℝ≥0} (hτ : 0 < τ) {x : H} (hx : ‖x‖ ≤ τ) :
    TauCeti.proximalMap (fun z : H ↦ (‖z‖ : EReal)) τ x = 0 := by
  simp [proximalMap_norm hτ x, hx]

/-- Radial shrinkage formula for block soft-thresholding when `τ < ‖x‖`. -/
theorem proximalMap_norm_of_lt_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ : ℝ≥0} (hτ : 0 < τ) {x : H} (hx : (τ : ℝ) < ‖x‖) :
    TauCeti.proximalMap (fun z : H ↦ (‖z‖ : EReal)) τ x = (1 - (τ : ℝ) / ‖x‖) • x := by
  simp [proximalMap_norm hτ x, not_le.2 hx]

/-- **Moreau–Yosida envelope of the Hilbert norm** (vector Huber loss): for `0 < τ`,
`moreauYosidaEnvelope (fun z ↦ (‖z‖ : EReal)) τ x` equals `‖x‖² / (2τ)` for `‖x‖ ≤ τ` and
`‖x‖ - τ / 2` for `τ < ‖x‖`. -/
theorem moreauYosidaEnvelope_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    moreauYosidaEnvelope (fun z : H ↦ (‖z‖ : EReal)) τ x =
      if ‖x‖ ≤ τ then ‖x‖ ^ 2 / (2 * (τ : ℝ)) else ‖x‖ - (τ : ℝ) / 2 := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set p := TauCeti.proximalMap (fun z : H ↦ (‖z‖ : EReal)) τ x
  have hres := moreauYosidaResolvent_norm hτ x
  have hne : (TauCeti.moreauYosidaResolvent (fun z : H ↦ (‖z‖ : EReal)) τ x).Nonempty := by
    rw [hres]; exact Set.singleton_nonempty _
  have hmem := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1
    (TauCeti.proximalMap_mem_of_nonempty hne)).2
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, ← EReal.coe_add] at hmem
  have henv : moreauYosidaEnvelope (fun z : H ↦ (‖z‖ : EReal)) τ x =
      ‖p‖ + ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) := by
    rw [moreauYosidaEnvelope_apply, TauCeti.moreauEnvelope_def, ← hmem, EReal.toReal_coe]
  rw [henv]
  by_cases hx : ‖x‖ ≤ τ
  · have hp0 : p = 0 := proximalMap_norm_of_norm_le hτ hx
    simp [hp0, hx]
  · have hlt : (τ : ℝ) < ‖x‖ := not_le.1 hx
    have hx_pos : 0 < ‖x‖ := hτ_pos.trans hlt
    have hp1 : p = (1 - (τ : ℝ) / ‖x‖) • x := proximalMap_norm_of_lt_norm hτ hlt
    have hnonneg : 0 ≤ 1 - (τ : ℝ) / ‖x‖ := sub_nonneg.2 ((div_le_one hx_pos).2 hlt.le)
    have hp_norm : ‖p‖ = ‖x‖ - τ := by
      rw [hp1, norm_smul, Real.norm_of_nonneg hnonneg]
      field_simp [hx_pos.ne']
    have hdiff : x - p = ((τ : ℝ) / ‖x‖) • x := by
      rw [hp1]; module
    have hdiff_norm : ‖x - p‖ = τ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [hx_pos.ne']
    rw [ite_eq_right_iff.2 fun h ↦ absurd h hx, hp_norm, hdiff_norm]
    field_simp [hτ_pos.ne']
    ring

/-- **Legendre–Fenchel conjugate of the Hilbert norm**: `(‖·‖)*` equals the characteristic
indicator of the closed unit ball `Metric.closedBall 0 1`. -/
theorem fenchelConjugate_innerₗ_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    TauCeti.fenchelConjugate (innerₗ H) (fun z : H ↦ (‖z‖ : EReal)) =
      VariationalAnalysis.charIndicator (Metric.closedBall (0 : H) 1) := by
  ext y
  by_cases hy : y ∈ Metric.closedBall (0 : H) 1
  · rw [VariationalAnalysis.charIndicator_of_mem hy]
    have hy_norm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ H) fun z ↦ ?_) ?_
    · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_nonpos]
      have h1 := (real_inner_le_norm z y).trans (mul_le_mul_of_nonneg_left hy_norm (norm_nonneg z))
      linarith
    · have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ H) (fun z : H ↦ (‖z‖ : EReal)) 0 y
      simpa using h0
  · rw [VariationalAnalysis.charIndicator_of_notMem hy]
    have hy_gt : 1 < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy_gt
    have hd_pos : 0 < ‖y‖ * (‖y‖ - 1) := mul_pos hy_pos (sub_pos.2 hy_gt)
    by_contra htop
    have hbot := TauCeti.fenchelConjugate_ne_bot (innerₗ H)
      (f := fun z : H ↦ (‖z‖ : EReal)) (x := 0) (EReal.coe_ne_top ‖(0 : H)‖) y
    set v : ℝ := (TauCeti.fenchelConjugate (innerₗ H) (fun z : H ↦ (‖z‖ : EReal)) y).toReal
    have hv : (TauCeti.fenchelConjugate (innerₗ H) (fun z : H ↦ (‖z‖ : EReal)) y) = (v : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    set t : ℝ := (max (v + 1) 0 + 1) / (‖y‖ * (‖y‖ - 1))
    have ht_pos : 0 < t := by positivity
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ H)
      (fun z : H ↦ (‖z‖ : EReal)) (t • y) y
    rw [hv, innerₗ_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg ht_pos.le, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    have heq : t * ‖y‖ ^ 2 - t * ‖y‖ = t * (‖y‖ * (‖y‖ - 1)) := by ring
    have hmul : t * (‖y‖ * (‖y‖ - 1)) = max (v + 1) 0 + 1 := div_mul_cancel₀ _ hd_pos.ne'
    linarith [le_max_left (v + 1) 0]

/-- **Moreau duality between block soft-thresholding and closed-unit-ball projection**: on any
real Hilbert space `H`, `prox_{δ_{B(0,1)}}(x)` equals `x` for `‖x‖ ≤ 1` and `‖x‖⁻¹ • x` for
`1 < ‖x‖`. -/
theorem proximalMap_charIndicator_closedBall_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : H) :
    TauCeti.proximalMap (VariationalAnalysis.charIndicator (Metric.closedBall (0 : H) 1)) 1 x =
      if ‖x‖ ≤ 1 then x else ‖x‖⁻¹ • x := by
  have hprop : TauCeti.IsProper (fun z : H ↦ (‖z‖ : EReal)) :=
    TauCeti.isProper_iff.2 ⟨fun z ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hconv : Convex ℝ {p : H × ℝ | (‖p.1‖ : EReal) ≤ (p.2 : EReal)} := by
    have hc : ConvexOn ℝ Set.univ (fun z : H ↦ ‖z‖) := convexOn_univ_norm
    convert hc.convex_epigraph using 1
    ext ⟨z, r⟩
    simp [EReal.coe_le_coe_iff]
  have hlsc : LowerSemicontinuous (fun z : H ↦ (‖z‖ : EReal)) :=
    (EReal.continuous_coe_iff.2 continuous_id |>.comp continuous_norm).lowerSemicontinuous
  have hid := (moreauIdentity_proximal_fenchelDual_one hprop hconv hlsc x).1
  rw [fenchelConjugate_innerₗ_norm, proximalMap_norm zero_lt_one x] at hid
  by_cases hx : ‖x‖ ≤ 1
  · rw [ite_eq_left_iff.2 fun h ↦ absurd (by simpa using hx) h, zero_add] at hid
    simp [hx, hid.symm]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd (by simpa using h) hx, NNReal.coe_one, one_div] at hid
    have heq : TauCeti.proximalMap
        (VariationalAnalysis.charIndicator (Metric.closedBall (0 : H) 1)) 1 x =
        x - (1 - ‖x‖⁻¹) • x := by
      have hsub := congrArg (· - (1 - ‖x‖⁻¹) • x) hid
      simpa using hsub.symm
    rw [heq, ite_eq_right_iff.2 fun h ↦ absurd h hx]
    module

/-- **Finite non-exact infimal convolution witness**: `(exp □ 0)(x) = 0`. -/
theorem erealInfimalConvolution_exp_zero (x : ℝ) :
    erealInfimalConvolution (fun t : ℝ ↦ (Real.exp t : EReal)) (fun _ : ℝ ↦ (0 : EReal)) x =
      0 :=
  VariationalAnalysis.infConv_exp_zero x

/-- No `z : ℝ` attains `(exp □ 0)(x) = 0`. -/
theorem not_isInfConvExactAt_exp_zero (x z : ℝ) :
    ¬ VariationalAnalysis.IsInfConvExactAt (fun t : ℝ ↦ (Real.exp t : EReal))
      (fun _ : ℝ ↦ (0 : EReal)) x z :=
  VariationalAnalysis.not_isInfConvExactAt_exp_zero x z

/-- **Exactness vs. non-exactness separation witness** on `ℝ`: Huber convolution attains
exactness at a unique point, whereas `exp □ 0` is everywhere finite yet nowhere exact. -/
theorem exists_exact_and_nonexact_erealInfimalConvolution :
    (∃ (f g : ℝ → EReal) (x z : ℝ),
        VariationalAnalysis.IsInfConvExactAt f g x z ∧
          erealInfimalConvolution f g x = f z + g (x - z)) ∧
      (∃ (f g : ℝ → EReal) (x : ℝ),
        erealInfimalConvolution f g x = 0 ∧
          ∀ z : ℝ, ¬ VariationalAnalysis.IsInfConvExactAt f g x z) :=
  ⟨⟨fun t ↦ ((|t| : ℝ) : EReal), fun t ↦ ((t ^ 2 / (2 * 1) : ℝ) : EReal), 0,
      VariationalAnalysis.huberMinimizer 1 0,
      VariationalAnalysis.isInfConvExactAt_abs_sq_div_huberMinimizer zero_lt_one 0,
      (VariationalAnalysis.isInfConvExactAt_iff.1
        (VariationalAnalysis.isInfConvExactAt_abs_sq_div_huberMinimizer zero_lt_one 0)).2.2.2.2⟩,
    ⟨fun t ↦ (Real.exp t : EReal), fun _ ↦ (0 : EReal), 0,
      erealInfimalConvolution_exp_zero 0, not_isInfConvExactAt_exp_zero 0⟩⟩

/-- **Non-associativity witness without lower-boundedness**: avoiding `⊥` pointwise does not
suffice for associativity of `erealInfimalConvolution` under `EReal` arithmetic (`⊥ + ⊤ = ⊥`). -/
theorem exists_erealInfimalConvolution_not_assoc :
    ∃ f g h : ℝ → EReal,
      (∀ z, f z ≠ ⊥) ∧ (∀ z, g z ≠ ⊥) ∧ (∀ z, h z ≠ ⊥) ∧
        erealInfimalConvolution (erealInfimalConvolution f g) h ≠
          erealInfimalConvolution f (erealInfimalConvolution g h) :=
  VariationalAnalysis.exists_infConv_not_assoc

end ConcreteWitnesses

end NumberTheory.NormalMoreauKakutani

end
