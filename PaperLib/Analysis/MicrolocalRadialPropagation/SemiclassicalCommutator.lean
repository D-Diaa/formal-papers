module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalSymbols

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Lie Brackets of $\mathrm{b}$-Vector Fields and Local Polynomial Poisson Brackets

This module constructs the Lie bracket `lieBracket` of $\mathrm{b}$-vector fields, computes its
local $\mathrm{b}$-frame coefficients `AdaptedAtlas.bCoeff_lieBracket`, defines the chart-local
$\mathrm{b}$-Poisson bracket `AdaptedAtlas.localPolyBracket`, and proves the chart-local
commutator Poisson-bracket identities `localHomPoly_comm` and `localFullSymbol_comm`.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.lieBracket`,
  `Microlocal.SemiclassicalAnalysis.isBVectorField_lieBracket`,
  `Microlocal.SemiclassicalAnalysis.bVectorFieldOnVanishing_lieBracket`.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bCoeff_lieBracket`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.dEta`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bDeriv`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.localPolyBracket`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.localHomPoly_comm`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.localFullSymbol_comm`.
-/

@[expose] public section

open Set Topology Filter Matrix
open scoped Manifold ContDiff RealInnerProductSpace

namespace Microlocal

namespace SemiclassicalAnalysis

universe u

local notation "𝓡c" => modelWithCornersEuclideanQuadrant

/-! ### Section 1: Lie Bracket of $\mathrm{b}$-Vector Fields and Local Polynomial Bracket -/

section LieBracket

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]

/-- Lie bracket $[V, W] = V \circ W - W \circ V$ of two complex derivations on
$C^\infty(X; \mathbb{C})$. -/
noncomputable def lieBracket
    (V W : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun f := V (W f) - W (V f)
  map_add' f g := by
    simp only [map_add]
    abel
  map_smul' c f := by
    simp [smul_sub]
  map_one_eq_zero' := by simp
  leibniz' f g := by
    change V (W (f * g)) - W (V (f * g)) =
      f • (V (W g) - W (V g)) + g • (V (W f) - W (V f))
    simp only [Derivation.leibniz, map_add, smul_eq_mul]
    ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
@[simp] lemma lieBracket_apply
    (V W : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    lieBracket V W f = V (W f) - W (V f) := rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
@[simp] lemma lieBracket_self
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    lieBracket V V = 0 := by
  ext f
  simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
@[simp] lemma lieBracket_zero_left
    (W : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    lieBracket 0 W = 0 := by
  ext f
  simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
@[simp] lemma lieBracket_zero_right
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    lieBracket V 0 = 0 := by
  ext f
  simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- The Lie bracket of two $\mathrm{b}$-vector fields is again a $\mathrm{b}$-vector field. -/
lemma isBVectorField_lieBracket {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    {V W : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hV : IsBVectorField ρ V) (hW : IsBVectorField ρ W) :
    IsBVectorField ρ (lieBracket V W) := by
  rw [isBVectorField_iff] at hV hW ⊢
  rcases hV with ⟨gV, hgV⟩
  rcases hW with ⟨gW, hgW⟩
  refine ⟨V gW - W gV, ?_⟩
  rw [lieBracket_apply, hgW, hgV, Derivation.leibniz, Derivation.leibniz, hgV, hgW]
  simp only [smul_eq_mul]
  ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- On $\dot{C}^\infty(X; \mathbb{C})$, the Lie bracket $[V, W]$ acts as the operator commutator
$V \circ W - W \circ V$. -/
lemma bVectorFieldOnVanishing_lieBracket {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    {V W : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hV : IsBVectorField ρ V) (hW : IsBVectorField ρ W) :
    bVectorFieldOnVanishing ρ (lieBracket V W) (isBVectorField_lieBracket hV hW) =
      (bVectorFieldOnVanishing ρ V hV).comp (bVectorFieldOnVanishing ρ W hW) -
        (bVectorFieldOnVanishing ρ W hW).comp (bVectorFieldOnVanishing ρ V hV) := by
  ext u x
  simp [bVectorFieldOnVanishing_apply, lieBracket_apply]

end LieBracket

namespace AdaptedAtlas

section LocalPolyBracket

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- Local $\mathrm{b}$-frame coefficients of the Lie bracket $[V, W]$: on `A.chartOpen i`,
$c_{i, a}([V, W]) = V(c_{i, a}(W)) - W(c_{i, a}(V))$. -/
theorem bCoeff_lieBracket [T2Space X]
    {V W : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hV : IsBVectorField ρ V) (hW : IsBVectorField ρ W)
    {i : Fin A.card} (a : Fin (n + 1)) {x : X} (hx : x ∈ A.chartOpen i) :
    A.bCoeff (lieBracket V W) (isBVectorField_lieBracket hV hW) i a x =
      V (A.bCoeff W hW i a) x - W (A.bCoeff V hV i a) x := by
  have hint_eq : ∀ y ∈ A.chartOpen i ∩ {z : X | (𝓡∂ (n + 1)).IsInteriorPoint z},
      A.bCoeff (lieBracket V W) (isBVectorField_lieBracket hV hW) i a y =
        V (A.bCoeff W hW i a) y - W (A.bCoeff V hV i a) y := by
    rintro y ⟨hy, hyint⟩
    have hscale_ne : (A.bScale i (A.extChart i y) a : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (A.bScale_pos_of_isInteriorPoint hy hyint a).ne'
    have hmul := A.bCoeff_mul_bScale_eq (isBVectorField_lieBracket hV hW) hy a
    rw [lieBracket_apply, ContMDiffMap.coe_sub, Pi.sub_apply] at hmul
    have hstep :
        V (W (ContMDiffMap.ofReal (A.coordFun i a))) y -
          W (V (ContMDiffMap.ofReal (A.coordFun i a))) y =
        (V (A.bCoeff W hW i a) y - W (A.bCoeff V hV i a) y) *
          (A.bScale i (A.extChart i y) a : ℂ) := by
      by_cases hbdy : A.isBdy i = true ∧ a = 0
      · rcases hbdy with ⟨hi, rfl⟩
        have hWev : (W (ContMDiffMap.ofReal (A.coordFun i 0)) : X → ℂ) =ᶠ[𝓝 y]
            (A.bCoeff W hW i 0 * ContMDiffMap.ofReal (A.coordFun i 0) :
              C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) := by
          filter_upwards [(A.isOpen_chartOpen i).mem_nhds hy] with z hz
          rw [← A.bCoeff_mul_bScale_eq hW hz 0, A.bScale_zero_of_isBdy hi,
            ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.ofReal_apply,
            A.coordFun_apply_of_mem hz]
        have hVev : (V (ContMDiffMap.ofReal (A.coordFun i 0)) : X → ℂ) =ᶠ[𝓝 y]
            (A.bCoeff V hV i 0 * ContMDiffMap.ofReal (A.coordFun i 0) :
              C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) := by
          filter_upwards [(A.isOpen_chartOpen i).mem_nhds hy] with z hz
          rw [← A.bCoeff_mul_bScale_eq hV hz 0, A.bScale_zero_of_isBdy hi,
            ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.ofReal_apply,
            A.coordFun_apply_of_mem hz]
        rw [complexDerivation_apply_congr_of_eventuallyEq V hWev,
          complexDerivation_apply_congr_of_eventuallyEq W hVev,
          Derivation.leibniz, Derivation.leibniz]
        simp only [ContMDiffMap.coe_add, Pi.add_apply, smul_eq_mul, ContMDiffMap.coe_mul,
          Pi.mul_apply]
        rw [← A.bCoeff_mul_bScale_eq hV hy 0, ← A.bCoeff_mul_bScale_eq hW hy 0,
          A.bScale_zero_of_isBdy hi, ContMDiffMap.ofReal_apply, A.coordFun_apply_of_mem hy]
        ring
      · have hscale_one : ∀ z ∈ A.chartOpen i, A.bScale i (A.extChart i z) a = 1 := by
          intro z _
          by_cases ha : a = 0
          · subst ha
            have hi : A.isBdy i = false := by
              cases h : A.isBdy i
              · rfl
              · exact absurd ⟨h, rfl⟩ hbdy
            exact A.bScale_of_not_isBdy hi _ _
          · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr ha
            exact A.bScale_succ _ _ j
        have hWev : (W (ContMDiffMap.ofReal (A.coordFun i a)) : X → ℂ) =ᶠ[𝓝 y]
            (A.bCoeff W hW i a : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) := by
          filter_upwards [(A.isOpen_chartOpen i).mem_nhds hy] with z hz
          rw [← A.bCoeff_mul_bScale_eq hW hz a, hscale_one z hz, Complex.ofReal_one, mul_one]
        have hVev : (V (ContMDiffMap.ofReal (A.coordFun i a)) : X → ℂ) =ᶠ[𝓝 y]
            (A.bCoeff V hV i a : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) := by
          filter_upwards [(A.isOpen_chartOpen i).mem_nhds hy] with z hz
          rw [← A.bCoeff_mul_bScale_eq hV hz a, hscale_one z hz, Complex.ofReal_one, mul_one]
        rw [complexDerivation_apply_congr_of_eventuallyEq V hWev,
          complexDerivation_apply_congr_of_eventuallyEq W hVev,
          hscale_one y hy, Complex.ofReal_one, mul_one]
    rw [hstep] at hmul
    exact mul_right_cancel₀ hscale_ne hmul
  have hcl : x ∈ closure (A.chartOpen i ∩ {z : X | (𝓡∂ (n + 1)).IsInteriorPoint z}) :=
    A.dense_inter_isInteriorPoint (A.isOpen_chartOpen i) hx
  have hclosed : IsClosed
      {z : X | A.bCoeff (lieBracket V W) (isBVectorField_lieBracket hV hW) i a z =
        V (A.bCoeff W hW i a) z - W (A.bCoeff V hV i a) z} :=
    isClosed_eq
      (A.bCoeff (lieBracket V W) (isBVectorField_lieBracket hV hW) i a).contMDiff.continuous
      ((V (A.bCoeff W hW i a)).contMDiff.continuous.sub
        (W (A.bCoeff V hV i a)).contMDiff.continuous)
  exact closure_minimal (fun y hy ↦ hint_eq y hy) hclosed hcl

end LocalPolyBracket

section LocalPolyBracketAlg

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- Partial derivative with respect to the $a$-th $\mathrm{b}$-cotangent coordinate $\eta_a$. -/
noncomputable def dEta (a : Fin (n + 1))
    (f : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) : ℂ :=
  fderiv ℝ (fun w ↦ f (p.1, w)) p.2 (EuclideanSpace.single a (1 : ℝ))

/-- Chart-local $\mathrm{b}$-derivative $E_{i, a} = \mathrm{bScale}_i(z, a) \partial_{z_a}$ in
the base variable `z`. -/
noncomputable def bDeriv (i : Fin A.card) (a : Fin (n + 1))
    (f : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) : ℂ :=
  (A.bScale i p.1 a : ℂ) *
    fderivWithin ℝ (fun u ↦ f (u, p.2)) (A.box i) p.1
      (EuclideanSpace.single a (1 : ℝ))

/-- Chart-local $\mathrm{b}$-Poisson bracket on $(z, \eta) \in \mathrm{box}_i \times
\mathbb{R}^{n+1}$: $\sum_a (\partial_{\eta_a} f \cdot E_{i, a} g -
E_{i, a} f \cdot \partial_{\eta_a} g)$. -/
noncomputable def localPolyBracket (i : Fin A.card)
    (f g : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    (z η : EuclideanSpace ℝ (Fin (n + 1))) : ℂ :=
  ∑ a : Fin (n + 1),
    (dEta a f (z, η) * A.bDeriv i a g (z, η) - A.bDeriv i a f (z, η) * dEta a g (z, η))

/-- Unfolding equation for the fiber directional derivative `dEta`. -/
lemma dEta_def (a : Fin (n + 1))
    (f : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    dEta a f p = fderiv ℝ (fun w ↦ f (p.1, w)) p.2 (EuclideanSpace.single a (1 : ℝ)) := rfl

/-- Unfolding equation for the chart-local $\mathrm{b}$-derivative `bDeriv`. -/
lemma bDeriv_def (i : Fin A.card) (a : Fin (n + 1))
    (f : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    A.bDeriv i a f p = (A.bScale i p.1 a : ℂ) *
      fderivWithin ℝ (fun u ↦ f (u, p.2)) (A.box i) p.1
        (EuclideanSpace.single a (1 : ℝ)) := rfl

/-- Unfolding equation for the chart-local $\mathrm{b}$-Poisson bracket `localPolyBracket`. -/
lemma localPolyBracket_def (i : Fin A.card)
    (f g : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    (z η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localPolyBracket i f g z η = ∑ a : Fin (n + 1),
      (dEta a f (z, η) * A.bDeriv i a g (z, η) - A.bDeriv i a f (z, η) * dEta a g (z, η)) := rfl

private lemma diffAt_snd_of_contDiffOn {i : Fin A.card}
    {f : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hf : ContDiffOn ℝ ∞ f (A.box i ×ˢ Set.univ))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    DifferentiableAt ℝ (fun w ↦ f (z, w)) η := by
  have h1 : ContDiffOn ℝ ∞ (fun w ↦ f (z, w)) Set.univ :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ ↦ ⟨hz, trivial⟩
  exact (h1.differentiableOn (by simp) η trivial).differentiableAt Filter.univ_mem

private lemma diffWithinAt_fst_of_contDiffOn {i : Fin A.card}
    {f : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hf : ContDiffOn ℝ ∞ f (A.box i ×ˢ Set.univ))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    DifferentiableWithinAt ℝ (fun u ↦ f (u, η)) (A.box i) z := by
  have h1 : ContDiffOn ℝ ∞ (fun u ↦ f (u, η)) (A.box i) :=
    hf.comp (contDiffOn_id.prodMk contDiffOn_const) fun u hu ↦ ⟨hu, trivial⟩
  exact h1.differentiableOn (by simp) z hz

private lemma dEta_zero (a : Fin (n + 1))
    (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    dEta a (fun _ ↦ (0 : ℂ)) p = 0 := by
  simp [dEta]

private lemma bDeriv_zero (i : Fin A.card) (a : Fin (n + 1))
    (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    A.bDeriv i a (fun _ ↦ (0 : ℂ)) p = 0 := by
  simp [bDeriv]

private lemma dEta_congr {a : Fin (n + 1)}
    {f g : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    {z η : EuclideanSpace ℝ (Fin (n + 1))}
    (h : ∀ w, f (z, w) = g (z, w)) :
    dEta a f (z, η) = dEta a g (z, η) := by
  unfold dEta
  have heq : (fun w ↦ f (z, w)) = (fun w ↦ g (z, w)) := funext h
  rw [heq]

private lemma bDeriv_congr {i : Fin A.card} {a : Fin (n + 1)}
    {f g : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    {z η : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (h : ∀ u ∈ A.box i, f (u, η) = g (u, η)) :
    A.bDeriv i a f (z, η) = A.bDeriv i a g (z, η) := by
  unfold bDeriv
  rw [fderivWithin_congr h (h z hz)]

private lemma dEta_add {i : Fin A.card} {a : Fin (n + 1)}
    {f g : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hf : ContDiffOn ℝ ∞ f (A.box i ×ˢ Set.univ))
    (hg : ContDiffOn ℝ ∞ g (A.box i ×ˢ Set.univ))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    dEta a (fun p ↦ f p + g p) (z, η) = dEta a f (z, η) + dEta a g (z, η) := by
  unfold dEta
  have h1 : (fun w ↦ f (z, w) + g (z, w)) = (fun w ↦ f (z, w)) + (fun w ↦ g (z, w)) := rfl
  rw [h1, fderiv_add (A.diffAt_snd_of_contDiffOn hf hz η) (A.diffAt_snd_of_contDiffOn hg hz η)]
  rfl

private lemma bDeriv_add {i : Fin A.card} {a : Fin (n + 1)}
    {f g : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hf : ContDiffOn ℝ ∞ f (A.box i ×ˢ Set.univ))
    (hg : ContDiffOn ℝ ∞ g (A.box i ×ˢ Set.univ))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.bDeriv i a (fun p ↦ f p + g p) (z, η) =
      A.bDeriv i a f (z, η) + A.bDeriv i a g (z, η) := by
  unfold bDeriv
  have h1 : (fun u ↦ f (u, η) + g (u, η)) = (fun u ↦ f (u, η)) + (fun u ↦ g (u, η)) := rfl
  rw [h1, fderivWithin_add (A.uniqueDiffOn_box i z hz)
    (A.diffWithinAt_fst_of_contDiffOn hf hz η) (A.diffWithinAt_fst_of_contDiffOn hg hz η)]
  simp only [add_apply, mul_add]

private lemma dEta_smul {i : Fin A.card} {a : Fin (n + 1)} (c : ℂ)
    {f : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hf : ContDiffOn ℝ ∞ f (A.box i ×ˢ Set.univ))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    dEta a (fun p ↦ c * f p) (z, η) = c * dEta a f (z, η) := by
  unfold dEta
  have h1 : (fun w ↦ c * f (z, w)) = (fun w ↦ c) * (fun w ↦ f (z, w)) := rfl
  rw [h1, fderiv_mul (differentiableAt_const _) (A.diffAt_snd_of_contDiffOn hf hz η)]
  simp [smul_eq_mul]

private lemma bDeriv_smul {i : Fin A.card} {a : Fin (n + 1)} (c : ℂ)
    {f : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hf : ContDiffOn ℝ ∞ f (A.box i ×ˢ Set.univ))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.bDeriv i a (fun p ↦ c * f p) (z, η) = c * A.bDeriv i a f (z, η) := by
  unfold bDeriv
  have h1 : (fun u ↦ c * f (u, η)) = (fun _ ↦ c) * (fun u ↦ f (u, η)) := rfl
  have hfc : fderivWithin ℝ (fun _ ↦ c) (A.box i) z = 0 :=
    (hasFDerivWithinAt_const c z (A.box i)).fderivWithin (A.uniqueDiffOn_box i z hz)
  rw [h1, fderivWithin_mul (A.uniqueDiffOn_box i z hz) (differentiableWithinAt_const _)
    (A.diffWithinAt_fst_of_contDiffOn hf hz η), hfc, smul_zero, add_zero, smul_apply, smul_eq_mul]
  ring

private lemma dEta_mul {i : Fin A.card} {a : Fin (n + 1)}
    {f g : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hf : ContDiffOn ℝ ∞ f (A.box i ×ˢ Set.univ))
    (hg : ContDiffOn ℝ ∞ g (A.box i ×ˢ Set.univ))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    dEta a (fun p ↦ f p * g p) (z, η) =
      f (z, η) * dEta a g (z, η) + dEta a f (z, η) * g (z, η) := by
  unfold dEta
  have h1 : (fun w ↦ f (z, w) * g (z, w)) = (fun w ↦ f (z, w)) * (fun w ↦ g (z, w)) := rfl
  rw [h1, fderiv_mul (A.diffAt_snd_of_contDiffOn hf hz η) (A.diffAt_snd_of_contDiffOn hg hz η)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma bDeriv_mul {i : Fin A.card} {a : Fin (n + 1)}
    {f g : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hf : ContDiffOn ℝ ∞ f (A.box i ×ˢ Set.univ))
    (hg : ContDiffOn ℝ ∞ g (A.box i ×ˢ Set.univ))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.bDeriv i a (fun p ↦ f p * g p) (z, η) =
      f (z, η) * A.bDeriv i a g (z, η) + A.bDeriv i a f (z, η) * g (z, η) := by
  unfold bDeriv
  have h1 : (fun u ↦ f (u, η) * g (u, η)) = (fun u ↦ f (u, η)) * (fun u ↦ g (u, η)) := rfl
  rw [h1, fderivWithin_mul (A.uniqueDiffOn_box i z hz)
    (A.diffWithinAt_fst_of_contDiffOn hf hz η) (A.diffWithinAt_fst_of_contDiffOn hg hz η)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma localPolyBracket_zero_left (i : Fin A.card)
    (g : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    (z η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localPolyBracket i (fun _ ↦ 0) g z η = 0 := by
  simp [localPolyBracket, dEta_zero, A.bDeriv_zero]

private lemma localPolyBracket_zero_right (i : Fin A.card)
    (f : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    (z η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localPolyBracket i f (fun _ ↦ 0) z η = 0 := by
  simp [localPolyBracket, dEta_zero, A.bDeriv_zero]

private lemma localPolyBracket_congr {i : Fin A.card}
    {f₁ f₂ g₁ g₂ :
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    {z η : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (hf : ∀ p ∈ A.box i ×ˢ Set.univ, f₁ p = f₂ p)
    (hg : ∀ p ∈ A.box i ×ˢ Set.univ, g₁ p = g₂ p) :
    A.localPolyBracket i f₁ g₁ z η = A.localPolyBracket i f₂ g₂ z η := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [dEta_congr fun w ↦ hf (z, w) ⟨hz, trivial⟩,
    A.bDeriv_congr hz fun u hu ↦ hg (u, η) ⟨hu, trivial⟩,
    A.bDeriv_congr hz fun u hu ↦ hf (u, η) ⟨hu, trivial⟩,
    dEta_congr fun w ↦ hg (z, w) ⟨hz, trivial⟩]

private lemma localPolyBracket_add_left {i : Fin A.card}
    {f₁ f₂ g : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hf₁ : ContDiffOn ℝ ∞ f₁ (A.box i ×ˢ Set.univ))
    (hf₂ : ContDiffOn ℝ ∞ f₂ (A.box i ×ˢ Set.univ))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localPolyBracket i (fun p ↦ f₁ p + f₂ p) g z η =
      A.localPolyBracket i f₁ g z η + A.localPolyBracket i f₂ g z η := by
  unfold localPolyBracket
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [A.dEta_add hf₁ hf₂ hz η, A.bDeriv_add hf₁ hf₂ hz η]
  ring

private lemma localPolyBracket_add_right {i : Fin A.card}
    {f g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hg₁ : ContDiffOn ℝ ∞ g₁ (A.box i ×ˢ Set.univ))
    (hg₂ : ContDiffOn ℝ ∞ g₂ (A.box i ×ˢ Set.univ))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localPolyBracket i f (fun p ↦ g₁ p + g₂ p) z η =
      A.localPolyBracket i f g₁ z η + A.localPolyBracket i f g₂ z η := by
  unfold localPolyBracket
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [A.dEta_add hg₁ hg₂ hz η, A.bDeriv_add hg₁ hg₂ hz η]
  ring

private lemma localPolyBracket_smul_left {i : Fin A.card} (c : ℂ)
    {f g : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hf : ContDiffOn ℝ ∞ f (A.box i ×ˢ Set.univ))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localPolyBracket i (fun p ↦ c * f p) g z η = c * A.localPolyBracket i f g z η := by
  unfold localPolyBracket
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [A.dEta_smul c hf hz η, A.bDeriv_smul c hf hz η]
  ring

private lemma localPolyBracket_smul_right {i : Fin A.card} (c : ℂ)
    {f g : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hg : ContDiffOn ℝ ∞ g (A.box i ×ˢ Set.univ))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localPolyBracket i f (fun p ↦ c * g p) z η = c * A.localPolyBracket i f g z η := by
  unfold localPolyBracket
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [A.dEta_smul c hg hz η, A.bDeriv_smul c hg hz η]
  ring

private lemma localPolyBracket_mul_left {i : Fin A.card}
    {f₁ f₂ g : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hf₁ : ContDiffOn ℝ ∞ f₁ (A.box i ×ˢ Set.univ))
    (hf₂ : ContDiffOn ℝ ∞ f₂ (A.box i ×ˢ Set.univ))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localPolyBracket i (fun p ↦ f₁ p * f₂ p) g z η =
      f₁ (z, η) * A.localPolyBracket i f₂ g z η +
        A.localPolyBracket i f₁ g z η * f₂ (z, η) := by
  unfold localPolyBracket
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [A.dEta_mul hf₁ hf₂ hz η, A.bDeriv_mul hf₁ hf₂ hz η]
  ring

private lemma localPolyBracket_mul_right {i : Fin A.card}
    {f g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hg₁ : ContDiffOn ℝ ∞ g₁ (A.box i ×ˢ Set.univ))
    (hg₂ : ContDiffOn ℝ ∞ g₂ (A.box i ×ˢ Set.univ))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localPolyBracket i f (fun p ↦ g₁ p * g₂ p) z η =
      g₁ (z, η) * A.localPolyBracket i f g₂ z η +
        A.localPolyBracket i f g₁ z η * g₂ (z, η) := by
  unfold localPolyBracket
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [A.dEta_mul hg₁ hg₂ hz η, A.bDeriv_mul hg₁ hg₂ hz η]
  ring

end LocalPolyBracketAlg

section LocalPolyBracketComm

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

private lemma dEta_bVectorField_sym
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) {i : Fin A.card} (a : Fin (n + 1))
    (z η : EuclideanSpace ℝ (Fin (n + 1))) :
    dEta a (fun p ↦ Complex.I * ∑ b : Fin (n + 1),
        A.bCoeff V hV i b ((A.extChart i).symm p.1) * (p.2 b : ℂ)) (z, η) =
      Complex.I * A.bCoeff V hV i a ((A.extChart i).symm z) := by
  let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℂ :=
    ∑ b : Fin (n + 1),
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (Complex.I * A.bCoeff V hV i b ((A.extChart i).symm z))).comp (EuclideanSpace.proj b)
  have hfun : (fun w ↦ Complex.I * ∑ b : Fin (n + 1),
      A.bCoeff V hV i b ((A.extChart i).symm z) * (w b : ℂ)) = fun w ↦ L w := by
    funext w
    simp only [L, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change Complex.I * (A.bCoeff V hV i b ((A.extChart i).symm z) * (w.ofLp b : ℂ)) =
      w.ofLp b • (Complex.I * A.bCoeff V hV i b ((A.extChart i).symm z))
    rw [Complex.real_smul]; ring
  unfold dEta
  rw [hfun, L.hasFDerivAt.fderiv]
  simp only [L, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  rw [Finset.sum_eq_single a]
  · change (EuclideanSpace.single a (1 : ℝ)).ofLp a • _ = _
    simp
  · intro b _ hba
    change (EuclideanSpace.single a (1 : ℝ)).ofLp b • _ = 0
    simp [hba]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma localPolyBracket_bVectorField_base [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) (hV : IsBVectorField ρ V)
    (g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    {i : Fin A.card} {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localPolyBracket i
        (fun p ↦ A.localHomPoly 1 (bVectorFieldOnVanishing ρ V hV) i p.1 p.2)
        (fun p ↦ A.localHomPoly 0 (mulOnVanishing ρ g) i p.1 p.2) z η =
      Complex.I * V g ((A.extChart i).symm z) := by
  have h1 : A.localPolyBracket i
      (fun p ↦ A.localHomPoly 1 (bVectorFieldOnVanishing ρ V hV) i p.1 p.2)
      (fun p ↦ A.localHomPoly 0 (mulOnVanishing ρ g) i p.1 p.2) z η =
    A.localPolyBracket i
      (fun p ↦ Complex.I * ∑ b : Fin (n + 1),
        A.bCoeff V hV i b ((A.extChart i).symm p.1) * (p.2 b : ℂ))
      (fun p ↦ g ((A.extChart i).symm p.1)) z η :=
    A.localPolyBracket_congr hz
      (fun p hp ↦ A.localHomPoly_bVectorFieldOnVanishing hρ V hV hp.1)
      (fun p hp ↦ A.localHomPoly_mulOnVanishing hρ g hp.1)
  rw [h1]
  unfold localPolyBracket
  have hdg : ∀ a : Fin (n + 1),
      dEta a (fun p ↦ g ((A.extChart i).symm p.1)) (z, η) = 0 := fun a ↦ by
    simp [dEta]
  have hx : (A.extChart i).symm z ∈ A.chartOpen i := A.mem_chartOpen_symm hz
  have hrz : A.extChart i ((A.extChart i).symm z) = z :=
    (A.extChart i).right_inv (A.box_subset_target i hz)
  rw [A.bCoeff_apply_eq hV g hx, hrz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hdg a, mul_zero, sub_zero, A.dEta_bVectorField_sym V hV a z η]
  unfold bDeriv
  ring

private lemma localHomPoly_comm_bVectorField [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) (hV : IsBVectorField ρ V)
    {l : ℕ} {Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hQ : Q ∈ bDiffOpSubmodule ρ l) {i : Fin A.card}
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    Complex.I *
      A.localHomPoly l ((bVectorFieldOnVanishing ρ V hV).comp Q -
        Q.comp (bVectorFieldOnVanishing ρ V hV)) i z η =
    A.localPolyBracket i
      (fun p ↦ A.localHomPoly 1 (bVectorFieldOnVanishing ρ V hV) i p.1 p.2)
      (fun p ↦ A.localHomPoly l Q i p.1 p.2) z η := by
  have hVmem := bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV
  have hVcd := A.localHomPoly_contDiffOn hρ hVmem i
  have hall : ∀ {k : ℕ}
      {R : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      R ∈ bDiffOpSubmodule ρ k →
      R ∈ bDiffOpSubmodule ρ k ∧
      ∀ η' : EuclideanSpace ℝ (Fin (n + 1)),
        Complex.I *
          A.localHomPoly k ((bVectorFieldOnVanishing ρ V hV).comp R -
            R.comp (bVectorFieldOnVanishing ρ V hV)) i z η' =
        A.localPolyBracket i
          (fun p ↦ A.localHomPoly 1 (bVectorFieldOnVanishing ρ V hV) i p.1 p.2)
          (fun p ↦ A.localHomPoly k R i p.1 p.2) z η' := by
    refine bDiffOpSubmodule_rec
      (fun k R ↦ R ∈ bDiffOpSubmodule ρ k ∧
        ∀ η' : EuclideanSpace ℝ (Fin (n + 1)),
          Complex.I *
            A.localHomPoly k ((bVectorFieldOnVanishing ρ V hV).comp R -
              R.comp (bVectorFieldOnVanishing ρ V hV)) i z η' =
          A.localPolyBracket i
            (fun p ↦ A.localHomPoly 1 (bVectorFieldOnVanishing ρ V hV) i p.1 p.2)
            (fun p ↦ A.localHomPoly k R i p.1 p.2) z η')
      (fun k ↦ ⟨Submodule.zero_mem _, fun η' ↦ by
        simp only [LinearMap.comp_zero, LinearMap.zero_comp, sub_self, A.localHomPoly_zero hρ,
          mul_zero]
        exact (A.localPolyBracket_zero_right i _ z η').symm⟩)
      (fun k R₁ R₂ h₁ h₂ ↦ ⟨Submodule.add_mem _ h₁.1 h₂.1, fun η' ↦ by
        have hcomm_add :
            (bVectorFieldOnVanishing ρ V hV).comp (R₁ + R₂) -
              (R₁ + R₂).comp (bVectorFieldOnVanishing ρ V hV) =
            ((bVectorFieldOnVanishing ρ V hV).comp R₁ -
              R₁.comp (bVectorFieldOnVanishing ρ V hV)) +
            ((bVectorFieldOnVanishing ρ V hV).comp R₂ -
              R₂.comp (bVectorFieldOnVanishing ρ V hV)) := by
          simp only [LinearMap.comp_add, LinearMap.add_comp]; abel
        have hc1 : (bVectorFieldOnVanishing ρ V hV).comp R₁ -
            R₁.comp (bVectorFieldOnVanishing ρ V hV) ∈ bDiffOpSubmodule ρ k := by
          simpa [Nat.add_comm] using comm_mem_bDiffOpSubmodule hVmem h₁.1
        have hc2 : (bVectorFieldOnVanishing ρ V hV).comp R₂ -
            R₂.comp (bVectorFieldOnVanishing ρ V hV) ∈ bDiffOpSubmodule ρ k := by
          simpa [Nat.add_comm] using comm_mem_bDiffOpSubmodule hVmem h₂.1
        rw [hcomm_add, A.localHomPoly_add hρ hc1 hc2, mul_add, h₁.2 η', h₂.2 η',
          ← A.localPolyBracket_add_right
            (A.localHomPoly_contDiffOn hρ h₁.1 i)
            (A.localHomPoly_contDiffOn hρ h₂.1 i) hz η']
        exact A.localPolyBracket_congr hz (fun _ _ ↦ rfl) fun p _ ↦
          (A.localHomPoly_add hρ h₁.1 h₂.1 i p.1 p.2).symm⟩)
      (fun k c R h₁ ↦ ⟨Submodule.smul_mem _ c h₁.1, fun η' ↦ by
        have hcomm_smul :
            (bVectorFieldOnVanishing ρ V hV).comp (c • R) -
              (c • R).comp (bVectorFieldOnVanishing ρ V hV) =
            c • ((bVectorFieldOnVanishing ρ V hV).comp R -
              R.comp (bVectorFieldOnVanishing ρ V hV)) := by
          simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_sub]
        have hc1 : (bVectorFieldOnVanishing ρ V hV).comp R -
            R.comp (bVectorFieldOnVanishing ρ V hV) ∈ bDiffOpSubmodule ρ k := by
          simpa [Nat.add_comm] using comm_mem_bDiffOpSubmodule hVmem h₁.1
        rw [hcomm_smul, A.localHomPoly_smul_op hρ c hc1, ← mul_assoc, mul_comm Complex.I c,
          mul_assoc, h₁.2 η',
          ← A.localPolyBracket_smul_right c (A.localHomPoly_contDiffOn hρ h₁.1 i) hz η']
        exact A.localPolyBracket_congr hz (fun _ _ ↦ rfl) fun p _ ↦
          (A.localHomPoly_smul_op hρ c h₁.1 i p.1 p.2).symm⟩)
      (fun g ↦ ⟨mulOnVanishing_mem_bDiffOpSubmodule ρ g, fun η' ↦ by
        have hcomm_g :
            (bVectorFieldOnVanishing ρ V hV).comp (mulOnVanishing ρ g) -
              (mulOnVanishing ρ g).comp (bVectorFieldOnVanishing ρ V hV) =
            mulOnVanishing ρ (V g) := by
          ext u x
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, bVectorFieldOnVanishing_apply,
            mulOnVanishing_apply, Submodule.coe_sub, ContMDiffMap.coe_sub, Pi.sub_apply,
            Derivation.leibniz, ContMDiffMap.coe_add, Pi.add_apply, smul_eq_mul,
            ContMDiffMap.coe_mul, Pi.mul_apply]
          ring
        rw [hcomm_g, A.localHomPoly_mulOnVanishing hρ (V g) hz,
          A.localPolyBracket_bVectorField_base hρ V hV g hz η']⟩)
      (fun k R hR _ ↦ ⟨bDiffOpSubmodule_mono ρ (Nat.le_succ k) hR, fun η' ↦ by
        have hc : (bVectorFieldOnVanishing ρ V hV).comp R -
            R.comp (bVectorFieldOnVanishing ρ V hV) ∈ bDiffOpSubmodule ρ k := by
          simpa [Nat.add_comm] using comm_mem_bDiffOpSubmodule hVmem hR
        rw [A.localHomPoly_of_lt hρ (Nat.lt_succ_self k) hc, mul_zero]
        have hcongr := A.localPolyBracket_congr (i := i) hz (η := η')
          (f₁ := fun p ↦ A.localHomPoly 1 (bVectorFieldOnVanishing ρ V hV) i p.1 p.2)
          (f₂ := fun p ↦ A.localHomPoly 1 (bVectorFieldOnVanishing ρ V hV) i p.1 p.2)
          (g₁ := fun p ↦ A.localHomPoly (k + 1) R i p.1 p.2)
          (g₂ := fun _ ↦ 0)
          (fun _ _ ↦ rfl) (fun p _ ↦ A.localHomPoly_of_lt hρ (Nat.lt_succ_self k) hR i p.1 p.2)
        rw [hcongr, A.localPolyBracket_zero_right]⟩)
      (fun k W hW R hR hRih ↦ ?_)
    have hWmem := bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ W hW
    have hWR_mem : (bVectorFieldOnVanishing ρ W hW).comp R ∈ bDiffOpSubmodule ρ (k + 1) := by
      simpa [Nat.add_comm] using comp_mem_bDiffOpSubmodule ρ hWmem hR
    refine ⟨hWR_mem, fun η' ↦ ?_⟩
    have hW_case : ∀ η'' : EuclideanSpace ℝ (Fin (n + 1)),
        Complex.I *
          A.localHomPoly 1 ((bVectorFieldOnVanishing ρ V hV).comp
              (bVectorFieldOnVanishing ρ W hW) -
            (bVectorFieldOnVanishing ρ W hW).comp (bVectorFieldOnVanishing ρ V hV)) i z η'' =
        A.localPolyBracket i
          (fun p ↦ A.localHomPoly 1 (bVectorFieldOnVanishing ρ V hV) i p.1 p.2)
          (fun p ↦ A.localHomPoly 1 (bVectorFieldOnVanishing ρ W hW) i p.1 p.2) z η'' := by
      intro η''
      rw [← bVectorFieldOnVanishing_lieBracket hV hW,
        A.localHomPoly_bVectorFieldOnVanishing hρ _ (isBVectorField_lieBracket hV hW) hz]
      have hcongr :
          A.localPolyBracket i
            (fun p ↦ A.localHomPoly 1 (bVectorFieldOnVanishing ρ V hV) i p.1 p.2)
            (fun p ↦ A.localHomPoly 1 (bVectorFieldOnVanishing ρ W hW) i p.1 p.2) z η'' =
          A.localPolyBracket i
            (fun p ↦ Complex.I * ∑ b : Fin (n + 1),
              A.bCoeff V hV i b ((A.extChart i).symm p.1) * (p.2 b : ℂ))
            (fun p ↦ Complex.I * ∑ b : Fin (n + 1),
              A.bCoeff W hW i b ((A.extChart i).symm p.1) * (p.2 b : ℂ)) z η'' :=
        A.localPolyBracket_congr hz
          (fun p hp ↦ A.localHomPoly_bVectorFieldOnVanishing hρ V hV hp.1)
          (fun p hp ↦ A.localHomPoly_bVectorFieldOnVanishing hρ W hW hp.1)
      rw [hcongr]
      have hx : (A.extChart i).symm z ∈ A.chartOpen i := A.mem_chartOpen_symm hz
      have hrz : A.extChart i ((A.extChart i).symm z) = z :=
        (A.extChart i).right_inv (A.box_subset_target i hz)
      have hbDeriv_lin :
          ∀ (U : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _)
            (hU : IsBVectorField ρ U) (a : Fin (n + 1)),
          A.bDeriv i a (fun p ↦ Complex.I * ∑ b : Fin (n + 1),
            A.bCoeff U hU i b ((A.extChart i).symm p.1) * (p.2 b : ℂ)) (z, η'') =
          Complex.I * ∑ b : Fin (n + 1),
            A.bDeriv i a (fun p ↦ A.bCoeff U hU i b ((A.extChart i).symm p.1)) (z, η'') *
              (η'' b : ℂ) := fun U hU a ↦ by
        have hsum_cd : ∀ b : Fin (n + 1),
            DifferentiableWithinAt ℝ
              (fun u ↦ A.bCoeff U hU i b ((A.extChart i).symm u) * (η'' b : ℂ))
              (A.box i) z := by
          intro b
          have hcb : ContDiffOn ℝ ∞
              (fun u ↦ A.bCoeff U hU i b ((A.extChart i).symm u)) (A.box i) :=
            ((A.bCoeff U hU i b).contMDiff.comp_contMDiffOn
              ((contMDiffOn_extChartAt_symm (A.center i)).mono
                (A.box_subset_target i))).contDiffOn
          exact (hcb.differentiableOn (by simp) z hz).mul (differentiableWithinAt_const _)
        unfold bDeriv
        have h1 : (fun u ↦ Complex.I * ∑ b : Fin (n + 1),
            A.bCoeff U hU i b ((A.extChart i).symm u) * (η'' b : ℂ)) =
          (fun _ ↦ Complex.I) * (fun u ↦ ∑ b : Fin (n + 1),
            A.bCoeff U hU i b ((A.extChart i).symm u) * (η'' b : ℂ)) := rfl
        have hfcI : fderivWithin ℝ (fun _ ↦ Complex.I) (A.box i) z = 0 :=
          (hasFDerivWithinAt_const Complex.I z (A.box i)).fderivWithin (A.uniqueDiffOn_box i z hz)
        rw [h1, fderivWithin_mul (A.uniqueDiffOn_box i z hz) (differentiableWithinAt_const _)
          (DifferentiableWithinAt.fun_sum fun b _ ↦ hsum_cd b),
          hfcI, smul_zero, add_zero, smul_apply, smul_eq_mul,
          fderivWithin_fun_sum (A.uniqueDiffOn_box i z hz) fun b _ ↦ hsum_cd b,
          sum_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hcb : ContDiffOn ℝ ∞
            (fun u ↦ A.bCoeff U hU i b ((A.extChart i).symm u)) (A.box i) :=
          ((A.bCoeff U hU i b).contMDiff.comp_contMDiffOn
            ((contMDiffOn_extChartAt_symm (A.center i)).mono
              (A.box_subset_target i))).contDiffOn
        have h2 : (fun u ↦ A.bCoeff U hU i b ((A.extChart i).symm u) * (η'' b : ℂ)) =
          (fun u ↦ A.bCoeff U hU i b ((A.extChart i).symm u)) * (fun _ ↦ (η'' b : ℂ)) := rfl
        have hfcη : fderivWithin ℝ (fun _ ↦ (η'' b : ℂ)) (A.box i) z = 0 :=
          (hasFDerivWithinAt_const (η'' b : ℂ) z (A.box i)).fderivWithin
            (A.uniqueDiffOn_box i z hz)
        rw [h2, fderivWithin_mul (A.uniqueDiffOn_box i z hz)
          (hcb.differentiableOn (by simp) z hz) (differentiableWithinAt_const _),
          hfcη, smul_zero, zero_add, smul_apply, smul_eq_mul]
        ring
      unfold localPolyBracket
      have hterm : ∀ a : Fin (n + 1),
          dEta a (fun p ↦ Complex.I * ∑ b : Fin (n + 1),
            A.bCoeff V hV i b ((A.extChart i).symm p.1) * (p.2 b : ℂ)) (z, η'') *
          A.bDeriv i a (fun p ↦ Complex.I * ∑ b : Fin (n + 1),
            A.bCoeff W hW i b ((A.extChart i).symm p.1) * (p.2 b : ℂ)) (z, η'') -
          A.bDeriv i a (fun p ↦ Complex.I * ∑ b : Fin (n + 1),
            A.bCoeff V hV i b ((A.extChart i).symm p.1) * (p.2 b : ℂ)) (z, η'') *
          dEta a (fun p ↦ Complex.I * ∑ b : Fin (n + 1),
            A.bCoeff W hW i b ((A.extChart i).symm p.1) * (p.2 b : ℂ)) (z, η'') =
          ∑ b : Fin (n + 1),
            (Complex.I * Complex.I) *
              (A.bCoeff V hV i a ((A.extChart i).symm z) *
                A.bDeriv i a (fun p ↦ A.bCoeff W hW i b ((A.extChart i).symm p.1)) (z, η'') -
              A.bCoeff W hW i a ((A.extChart i).symm z) *
                A.bDeriv i a (fun p ↦ A.bCoeff V hV i b ((A.extChart i).symm p.1)) (z, η'')) *
              (η'' b : ℂ) := fun a ↦ by
        rw [A.dEta_bVectorField_sym V hV a z η'', A.dEta_bVectorField_sym W hW a z η'',
          hbDeriv_lin W hW a, hbDeriv_lin V hV a, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      calc Complex.I * (Complex.I * ∑ b : Fin (n + 1),
              A.bCoeff (lieBracket V W) (isBVectorField_lieBracket hV hW) i b
                ((A.extChart i).symm z) * (η'' b : ℂ))
          = ∑ b : Fin (n + 1),
              (Complex.I * Complex.I) *
                (V (A.bCoeff W hW i b) ((A.extChart i).symm z) -
                  W (A.bCoeff V hV i b) ((A.extChart i).symm z)) * (η'' b : ℂ) := by
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [A.bCoeff_lieBracket hV hW b hx]; ring
        _ = ∑ b : Fin (n + 1), ∑ a : Fin (n + 1),
              (Complex.I * Complex.I) *
                (A.bCoeff V hV i a ((A.extChart i).symm z) *
                  A.bDeriv i a (fun p ↦ A.bCoeff W hW i b ((A.extChart i).symm p.1)) (z, η'') -
                A.bCoeff W hW i a ((A.extChart i).symm z) *
                  A.bDeriv i a (fun p ↦ A.bCoeff V hV i b ((A.extChart i).symm p.1)) (z, η'')) *
                (η'' b : ℂ) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [A.bCoeff_apply_eq hV (A.bCoeff W hW i b) hx,
              A.bCoeff_apply_eq hW (A.bCoeff V hV i b) hx, hrz,
              ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            unfold bDeriv; ring
        _ = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
              (Complex.I * Complex.I) *
                (A.bCoeff V hV i a ((A.extChart i).symm z) *
                  A.bDeriv i a (fun p ↦ A.bCoeff W hW i b ((A.extChart i).symm p.1)) (z, η'') -
                A.bCoeff W hW i a ((A.extChart i).symm z) *
                  A.bDeriv i a (fun p ↦ A.bCoeff V hV i b ((A.extChart i).symm p.1)) (z, η'')) *
                (η'' b : ℂ) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun a _ ↦ (hterm a).symm
    have hsplit :
        (bVectorFieldOnVanishing ρ V hV).comp ((bVectorFieldOnVanishing ρ W hW).comp R) -
          ((bVectorFieldOnVanishing ρ W hW).comp R).comp (bVectorFieldOnVanishing ρ V hV) =
        ((bVectorFieldOnVanishing ρ W hW).comp
            ((bVectorFieldOnVanishing ρ V hV).comp R -
              R.comp (bVectorFieldOnVanishing ρ V hV))) +
        (((bVectorFieldOnVanishing ρ V hV).comp (bVectorFieldOnVanishing ρ W hW) -
            (bVectorFieldOnVanishing ρ W hW).comp (bVectorFieldOnVanishing ρ V hV)).comp R) := by
      ext u
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
      abel_nf
    have hVR_mem : (bVectorFieldOnVanishing ρ V hV).comp R -
        R.comp (bVectorFieldOnVanishing ρ V hV) ∈ bDiffOpSubmodule ρ k := by
      simpa [Nat.add_comm] using comm_mem_bDiffOpSubmodule hVmem hR
    have hVW_mem : (bVectorFieldOnVanishing ρ V hV).comp (bVectorFieldOnVanishing ρ W hW) -
        (bVectorFieldOnVanishing ρ W hW).comp (bVectorFieldOnVanishing ρ V hV) ∈
          bDiffOpSubmodule ρ 1 := by
      rw [← bVectorFieldOnVanishing_lieBracket hV hW]
      exact bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ _ (isBVectorField_lieBracket hV hW)
    have ht1_mem : (bVectorFieldOnVanishing ρ W hW).comp
        ((bVectorFieldOnVanishing ρ V hV).comp R - R.comp (bVectorFieldOnVanishing ρ V hV)) ∈
          bDiffOpSubmodule ρ (k + 1) := by
      simpa [Nat.add_comm] using comp_mem_bDiffOpSubmodule ρ hWmem hVR_mem
    have ht2_mem : ((bVectorFieldOnVanishing ρ V hV).comp (bVectorFieldOnVanishing ρ W hW) -
        (bVectorFieldOnVanishing ρ W hW).comp (bVectorFieldOnVanishing ρ V hV)).comp R ∈
          bDiffOpSubmodule ρ (k + 1) := by
      simpa [Nat.add_comm] using comp_mem_bDiffOpSubmodule ρ hVW_mem hR
    rw [hsplit, A.localHomPoly_add hρ ht1_mem ht2_mem]
    have hcomp1 : A.localHomPoly (k + 1)
        ((bVectorFieldOnVanishing ρ W hW).comp
          ((bVectorFieldOnVanishing ρ V hV).comp R - R.comp (bVectorFieldOnVanishing ρ V hV)))
        i z η' =
      A.localHomPoly 1 (bVectorFieldOnVanishing ρ W hW) i z η' *
        A.localHomPoly k ((bVectorFieldOnVanishing ρ V hV).comp R -
          R.comp (bVectorFieldOnVanishing ρ V hV)) i z η' := by
      simpa [Nat.add_comm] using A.localHomPoly_comp hρ hWmem hVR_mem i z η'
    have hcomp2 : A.localHomPoly (k + 1)
        (((bVectorFieldOnVanishing ρ V hV).comp (bVectorFieldOnVanishing ρ W hW) -
          (bVectorFieldOnVanishing ρ W hW).comp
            (bVectorFieldOnVanishing ρ V hV)).comp R) i z η' =
      A.localHomPoly 1 ((bVectorFieldOnVanishing ρ V hV).comp (bVectorFieldOnVanishing ρ W hW) -
          (bVectorFieldOnVanishing ρ W hW).comp (bVectorFieldOnVanishing ρ V hV)) i z η' *
        A.localHomPoly k R i z η' := by
      simpa [Nat.add_comm] using A.localHomPoly_comp hρ hVW_mem hR i z η'
    rw [hcomp1, hcomp2, mul_add]
    have hmul1 : Complex.I * (A.localHomPoly 1 (bVectorFieldOnVanishing ρ W hW) i z η' *
        A.localHomPoly k ((bVectorFieldOnVanishing ρ V hV).comp R -
          R.comp (bVectorFieldOnVanishing ρ V hV)) i z η') =
      A.localHomPoly 1 (bVectorFieldOnVanishing ρ W hW) i z η' *
        (Complex.I * A.localHomPoly k ((bVectorFieldOnVanishing ρ V hV).comp R -
          R.comp (bVectorFieldOnVanishing ρ V hV)) i z η') := by ring
    have hmul2 : Complex.I * (A.localHomPoly 1
        ((bVectorFieldOnVanishing ρ V hV).comp (bVectorFieldOnVanishing ρ W hW) -
          (bVectorFieldOnVanishing ρ W hW).comp (bVectorFieldOnVanishing ρ V hV)) i z η' *
        A.localHomPoly k R i z η') =
      (Complex.I * A.localHomPoly 1
        ((bVectorFieldOnVanishing ρ V hV).comp (bVectorFieldOnVanishing ρ W hW) -
          (bVectorFieldOnVanishing ρ W hW).comp (bVectorFieldOnVanishing ρ V hV)) i z η') *
        A.localHomPoly k R i z η' := by ring
    rw [hmul1, hmul2, hRih.2 η', hW_case η',
      ← A.localPolyBracket_mul_right (A.localHomPoly_contDiffOn hρ hWmem i)
        (A.localHomPoly_contDiffOn hρ hR i) hz η']
    exact A.localPolyBracket_congr hz (fun _ _ ↦ rfl) fun p _ ↦ by
      simpa [Nat.add_comm] using (A.localHomPoly_comp hρ hWmem hR i p.1 p.2).symm
  exact (hall hQ).2 η

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma localPolyBracket_swap (i : Fin A.card)
    (f g : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    (z η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localPolyBracket i f g z η = -A.localPolyBracket i g f z η := by
  unfold localPolyBracket
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

private lemma localHomPoly_comm_mulOnVanishing [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    {l : ℕ} (hl : 1 ≤ l)
    {Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hQ : Q ∈ bDiffOpSubmodule ρ l) {i : Fin A.card}
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    Complex.I *
      A.localHomPoly (l - 1) ((mulOnVanishing ρ f).comp Q -
        Q.comp (mulOnVanishing ρ f)) i z η =
    A.localPolyBracket i
      (fun p ↦ A.localHomPoly 0 (mulOnVanishing ρ f) i p.1 p.2)
      (fun p ↦ A.localHomPoly l Q i p.1 p.2) z η := by
  have hfmem := mulOnVanishing_mem_bDiffOpSubmodule ρ f
  have hall : ∀ {k : ℕ}
      {R : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      R ∈ bDiffOpSubmodule ρ k →
      R ∈ bDiffOpSubmodule ρ k ∧
      ∀ hk : 1 ≤ k, ∀ η' : EuclideanSpace ℝ (Fin (n + 1)),
        Complex.I *
          A.localHomPoly (k - 1) ((mulOnVanishing ρ f).comp R -
            R.comp (mulOnVanishing ρ f)) i z η' =
        A.localPolyBracket i
          (fun p ↦ A.localHomPoly 0 (mulOnVanishing ρ f) i p.1 p.2)
          (fun p ↦ A.localHomPoly k R i p.1 p.2) z η' := by
    refine bDiffOpSubmodule_rec
      (fun k R ↦ R ∈ bDiffOpSubmodule ρ k ∧
        ∀ hk : 1 ≤ k, ∀ η' : EuclideanSpace ℝ (Fin (n + 1)),
          Complex.I *
            A.localHomPoly (k - 1) ((mulOnVanishing ρ f).comp R -
              R.comp (mulOnVanishing ρ f)) i z η' =
          A.localPolyBracket i
            (fun p ↦ A.localHomPoly 0 (mulOnVanishing ρ f) i p.1 p.2)
            (fun p ↦ A.localHomPoly k R i p.1 p.2) z η')
      (fun k ↦ ⟨Submodule.zero_mem _, fun _ η' ↦ by
        simp only [LinearMap.comp_zero, LinearMap.zero_comp, sub_self, A.localHomPoly_zero hρ,
          mul_zero]
        exact (A.localPolyBracket_zero_right i _ z η').symm⟩)
      (fun k R₁ R₂ h₁ h₂ ↦ ⟨Submodule.add_mem _ h₁.1 h₂.1, fun hk η' ↦ by
        have hcomm_add :
            (mulOnVanishing ρ f).comp (R₁ + R₂) - (R₁ + R₂).comp (mulOnVanishing ρ f) =
            ((mulOnVanishing ρ f).comp R₁ - R₁.comp (mulOnVanishing ρ f)) +
            ((mulOnVanishing ρ f).comp R₂ - R₂.comp (mulOnVanishing ρ f)) := by
          simp only [LinearMap.comp_add, LinearMap.add_comp]; abel
        have hc1 : (mulOnVanishing ρ f).comp R₁ - R₁.comp (mulOnVanishing ρ f) ∈
            bDiffOpSubmodule ρ (k - 1) := by
          simpa using comm_mem_bDiffOpSubmodule hfmem h₁.1
        have hc2 : (mulOnVanishing ρ f).comp R₂ - R₂.comp (mulOnVanishing ρ f) ∈
            bDiffOpSubmodule ρ (k - 1) := by
          simpa using comm_mem_bDiffOpSubmodule hfmem h₂.1
        rw [hcomm_add, A.localHomPoly_add hρ hc1 hc2, mul_add, h₁.2 hk η', h₂.2 hk η',
          ← A.localPolyBracket_add_right
            (A.localHomPoly_contDiffOn hρ h₁.1 i)
            (A.localHomPoly_contDiffOn hρ h₂.1 i) hz η']
        exact A.localPolyBracket_congr hz (fun _ _ ↦ rfl) fun p _ ↦
          (A.localHomPoly_add hρ h₁.1 h₂.1 i p.1 p.2).symm⟩)
      (fun k c R h₁ ↦ ⟨Submodule.smul_mem _ c h₁.1, fun hk η' ↦ by
        have hcomm_smul :
            (mulOnVanishing ρ f).comp (c • R) - (c • R).comp (mulOnVanishing ρ f) =
            c • ((mulOnVanishing ρ f).comp R - R.comp (mulOnVanishing ρ f)) := by
          simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_sub]
        have hc1 : (mulOnVanishing ρ f).comp R - R.comp (mulOnVanishing ρ f) ∈
            bDiffOpSubmodule ρ (k - 1) := by
          simpa using comm_mem_bDiffOpSubmodule hfmem h₁.1
        rw [hcomm_smul, A.localHomPoly_smul_op hρ c hc1, ← mul_assoc, mul_comm Complex.I c,
          mul_assoc, h₁.2 hk η',
          ← A.localPolyBracket_smul_right c (A.localHomPoly_contDiffOn hρ h₁.1 i) hz η']
        exact A.localPolyBracket_congr hz (fun _ _ ↦ rfl) fun p _ ↦
          (A.localHomPoly_smul_op hρ c h₁.1 i p.1 p.2).symm⟩)
      (fun g ↦ ⟨mulOnVanishing_mem_bDiffOpSubmodule ρ g, fun hk _ ↦ absurd hk (by omega)⟩)
      (fun k R hR _ ↦ ⟨bDiffOpSubmodule_mono ρ (Nat.le_succ k) hR, fun _ η' ↦ by
        have hcongr := A.localPolyBracket_congr (i := i) hz (η := η')
          (f₁ := fun p ↦ A.localHomPoly 0 (mulOnVanishing ρ f) i p.1 p.2)
          (f₂ := fun p ↦ A.localHomPoly 0 (mulOnVanishing ρ f) i p.1 p.2)
          (g₁ := fun p ↦ A.localHomPoly (k + 1) R i p.1 p.2)
          (g₂ := fun _ ↦ 0)
          (fun _ _ ↦ rfl) (fun p _ ↦ A.localHomPoly_of_lt hρ (Nat.lt_succ_self k) hR i p.1 p.2)
        rw [hcongr, A.localPolyBracket_zero_right]
        cases k with
        | zero =>
          obtain ⟨g, rfl⟩ := exists_mulOnVanishing_of_mem_zero ρ hR
          have h0 : (mulOnVanishing ρ f).comp (mulOnVanishing ρ g) -
              (mulOnVanishing ρ g).comp (mulOnVanishing ρ f) = 0 := by
            ext u x; simp [mulOnVanishing_apply]; ring
          simp [h0, A.localHomPoly_zero hρ]
        | succ k' =>
          have hc : (mulOnVanishing ρ f).comp R - R.comp (mulOnVanishing ρ f) ∈
              bDiffOpSubmodule ρ k' := by
            simpa using comm_mem_bDiffOpSubmodule hfmem hR
          rw [Nat.add_sub_cancel, A.localHomPoly_of_lt hρ (Nat.lt_succ_self k') hc, mul_zero]⟩)
      (fun k W hW R hR hRih ↦ ?_)
    have hWmem := bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ W hW
    have hWR_mem : (bVectorFieldOnVanishing ρ W hW).comp R ∈ bDiffOpSubmodule ρ (k + 1) := by
      simpa [Nat.add_comm] using comp_mem_bDiffOpSubmodule ρ hWmem hR
    refine ⟨hWR_mem, fun _ η' ↦ ?_⟩
    rw [Nat.add_sub_cancel]
    have hsplit :
        (mulOnVanishing ρ f).comp ((bVectorFieldOnVanishing ρ W hW).comp R) -
          ((bVectorFieldOnVanishing ρ W hW).comp R).comp (mulOnVanishing ρ f) =
        ((bVectorFieldOnVanishing ρ W hW).comp
            ((mulOnVanishing ρ f).comp R - R.comp (mulOnVanishing ρ f))) +
        (((mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ W hW) -
            (bVectorFieldOnVanishing ρ W hW).comp (mulOnVanishing ρ f)).comp R) := by
      ext u
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
      abel_nf
    have hfW_eq : (mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ W hW) -
        (bVectorFieldOnVanishing ρ W hW).comp (mulOnVanishing ρ f) =
        -(mulOnVanishing ρ (W f)) := by
      ext u x
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
        bVectorFieldOnVanishing_apply, mulOnVanishing_apply, Submodule.coe_sub, Submodule.coe_neg,
        ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, Pi.sub_apply, Pi.neg_apply,
        Derivation.leibniz, ContMDiffMap.coe_add, Pi.add_apply, smul_eq_mul,
        ContMDiffMap.coe_mul, Pi.mul_apply]
      ring
    have hfW_sym : Complex.I * A.localHomPoly 0
        ((mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ W hW) -
          (bVectorFieldOnVanishing ρ W hW).comp (mulOnVanishing ρ f)) i z η' =
      A.localPolyBracket i
        (fun p ↦ A.localHomPoly 0 (mulOnVanishing ρ f) i p.1 p.2)
        (fun p ↦ A.localHomPoly 1 (bVectorFieldOnVanishing ρ W hW) i p.1 p.2) z η' := by
      have hneg := A.localPolyBracket_bVectorField_base hρ W hW f hz η'
      rw [A.localPolyBracket_swap, hneg, hfW_eq, ← neg_one_smul ℂ (mulOnVanishing ρ (W f)),
        A.localHomPoly_smul_op hρ (-1) (mulOnVanishing_mem_bDiffOpSubmodule ρ (W f)),
        A.localHomPoly_mulOnVanishing hρ (W f) hz]
      ring
    cases k with
    | zero =>
      obtain ⟨g, rfl⟩ := exists_mulOnVanishing_of_mem_zero ρ hR
      have hfg0 : (mulOnVanishing ρ f).comp (mulOnVanishing ρ g) -
          (mulOnVanishing ρ g).comp (mulOnVanishing ρ f) = 0 := by
        ext u x; simp [mulOnVanishing_apply]; ring
      rw [hsplit, hfg0, LinearMap.comp_zero, zero_add]
      have hfW_mem : (mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ W hW) -
          (bVectorFieldOnVanishing ρ W hW).comp (mulOnVanishing ρ f) ∈
            bDiffOpSubmodule ρ 0 := by
        rw [hfW_eq]; exact Submodule.neg_mem _ (mulOnVanishing_mem_bDiffOpSubmodule ρ (W f))
      rw [A.localHomPoly_comp hρ hfW_mem (mulOnVanishing_mem_bDiffOpSubmodule ρ g), ← mul_assoc,
        hfW_sym]
      have hbr0 : A.localPolyBracket i
          (fun p ↦ A.localHomPoly 0 (mulOnVanishing ρ f) i p.1 p.2)
          (fun p ↦ A.localHomPoly 0 (mulOnVanishing ρ g) i p.1 p.2) z η' = 0 := by
        rw [A.localPolyBracket_congr hz
          (fun p hp ↦ A.localHomPoly_mulOnVanishing hρ f hp.1)
          (fun p hp ↦ A.localHomPoly_mulOnVanishing hρ g hp.1)]
        refine Finset.sum_eq_zero fun a _ ↦ by simp [dEta]
      have hmr := A.localPolyBracket_mul_right
        (f := fun p ↦ A.localHomPoly 0 (mulOnVanishing ρ f) i p.1 p.2)
        (A.localHomPoly_contDiffOn hρ hWmem i)
        (A.localHomPoly_contDiffOn hρ (mulOnVanishing_mem_bDiffOpSubmodule ρ g) i) hz η'
      rw [hbr0, mul_zero, zero_add] at hmr
      rw [← hmr]
      exact A.localPolyBracket_congr hz (fun _ _ ↦ rfl) fun p _ ↦ by
        simpa using (A.localHomPoly_comp hρ hWmem
          (mulOnVanishing_mem_bDiffOpSubmodule ρ g) i p.1 p.2).symm
    | succ k' =>
      have hfR_mem : (mulOnVanishing ρ f).comp R - R.comp (mulOnVanishing ρ f) ∈
          bDiffOpSubmodule ρ k' := by
        simpa using comm_mem_bDiffOpSubmodule hfmem hR
      have hfW_mem : (mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ W hW) -
          (bVectorFieldOnVanishing ρ W hW).comp (mulOnVanishing ρ f) ∈
            bDiffOpSubmodule ρ 0 := by
        rw [hfW_eq]; exact Submodule.neg_mem _ (mulOnVanishing_mem_bDiffOpSubmodule ρ (W f))
      have ht1_mem : (bVectorFieldOnVanishing ρ W hW).comp
          ((mulOnVanishing ρ f).comp R - R.comp (mulOnVanishing ρ f)) ∈
            bDiffOpSubmodule ρ (k' + 1) := by
        simpa [Nat.add_comm] using comp_mem_bDiffOpSubmodule ρ hWmem hfR_mem
      have ht2_mem : ((mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ W hW) -
          (bVectorFieldOnVanishing ρ W hW).comp (mulOnVanishing ρ f)).comp R ∈
            bDiffOpSubmodule ρ (k' + 1) := by
        simpa using comp_mem_bDiffOpSubmodule ρ hfW_mem hR
      rw [hsplit, A.localHomPoly_add hρ ht1_mem ht2_mem]
      have hcomp1 : A.localHomPoly (k' + 1)
          ((bVectorFieldOnVanishing ρ W hW).comp
            ((mulOnVanishing ρ f).comp R - R.comp (mulOnVanishing ρ f))) i z η' =
        A.localHomPoly 1 (bVectorFieldOnVanishing ρ W hW) i z η' *
          A.localHomPoly k'
            ((mulOnVanishing ρ f).comp R - R.comp (mulOnVanishing ρ f)) i z η' := by
        simpa [Nat.add_comm] using A.localHomPoly_comp hρ hWmem hfR_mem i z η'
      have hcomp2 : A.localHomPoly (k' + 1)
          (((mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ W hW) -
            (bVectorFieldOnVanishing ρ W hW).comp (mulOnVanishing ρ f)).comp R) i z η' =
        A.localHomPoly 0 ((mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ W hW) -
            (bVectorFieldOnVanishing ρ W hW).comp (mulOnVanishing ρ f)) i z η' *
          A.localHomPoly (k' + 1) R i z η' := by
        simpa using A.localHomPoly_comp hρ hfW_mem hR i z η'
      rw [hcomp1, hcomp2, mul_add]
      have hih := hRih.2 (Nat.succ_pos k') η'
      rw [Nat.add_sub_cancel] at hih
      have hmul1 : Complex.I * (A.localHomPoly 1 (bVectorFieldOnVanishing ρ W hW) i z η' *
          A.localHomPoly k' ((mulOnVanishing ρ f).comp R - R.comp (mulOnVanishing ρ f)) i z η') =
        A.localHomPoly 1 (bVectorFieldOnVanishing ρ W hW) i z η' *
          (Complex.I * A.localHomPoly k'
            ((mulOnVanishing ρ f).comp R - R.comp (mulOnVanishing ρ f)) i z η') := by ring
      have hmul2 : Complex.I * (A.localHomPoly 0
          ((mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ W hW) -
            (bVectorFieldOnVanishing ρ W hW).comp (mulOnVanishing ρ f)) i z η' *
          A.localHomPoly (k' + 1) R i z η') =
        (Complex.I * A.localHomPoly 0
          ((mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ W hW) -
            (bVectorFieldOnVanishing ρ W hW).comp (mulOnVanishing ρ f)) i z η') *
          A.localHomPoly (k' + 1) R i z η' := by ring
      rw [hmul1, hmul2, hih, hfW_sym,
        ← A.localPolyBracket_mul_right (A.localHomPoly_contDiffOn hρ hWmem i)
          (A.localHomPoly_contDiffOn hρ hR i) hz η']
      exact A.localPolyBracket_congr hz (fun _ _ ↦ rfl) fun p _ ↦ by
        simpa [Nat.add_comm] using (A.localHomPoly_comp hρ hWmem hR i p.1 p.2).symm
  exact (hall hQ).2 hl η

/-- Chart-local commutator Poisson-bracket identity for homogeneous symbols of
$\mathrm{b}$-differential operators:
$i \, \sigma_{k + l - 1}([P, Q])(z, \eta) = \{\sigma_k(P), \sigma_l(Q)\}_{\mathrm{b}, i}(z, \eta)$
for all $k + l \ge 1$ and $z \in \mathrm{box}_i$. -/
theorem localHomPoly_comm [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    (hρ : IsSmoothBoundaryDefFun ρ) {k l : ℕ} (hkl : 1 ≤ k + l)
    {P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) (hQ : Q ∈ bDiffOpSubmodule ρ l)
    {i : Fin A.card} {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    Complex.I * A.localHomPoly (k + l - 1) (P.comp Q - Q.comp P) i z η =
      A.localPolyBracket i
        (fun p ↦ A.localHomPoly k P i p.1 p.2)
        (fun p ↦ A.localHomPoly l Q i p.1 p.2) z η := by
  have hall : ∀ {k' : ℕ}
      {R : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      R ∈ bDiffOpSubmodule ρ k' →
      R ∈ bDiffOpSubmodule ρ k' ∧
      ∀ hk' : 1 ≤ k' + l, ∀ η' : EuclideanSpace ℝ (Fin (n + 1)),
        Complex.I * A.localHomPoly (k' + l - 1) (R.comp Q - Q.comp R) i z η' =
          A.localPolyBracket i
            (fun p ↦ A.localHomPoly k' R i p.1 p.2)
            (fun p ↦ A.localHomPoly l Q i p.1 p.2) z η' := by
    refine bDiffOpSubmodule_rec
      (fun k' R ↦ R ∈ bDiffOpSubmodule ρ k' ∧
        ∀ hk' : 1 ≤ k' + l, ∀ η' : EuclideanSpace ℝ (Fin (n + 1)),
          Complex.I * A.localHomPoly (k' + l - 1) (R.comp Q - Q.comp R) i z η' =
            A.localPolyBracket i
              (fun p ↦ A.localHomPoly k' R i p.1 p.2)
              (fun p ↦ A.localHomPoly l Q i p.1 p.2) z η')
      (fun k' ↦ ⟨Submodule.zero_mem _, fun _ η' ↦ by
        simp only [LinearMap.zero_comp, LinearMap.comp_zero, sub_self, A.localHomPoly_zero hρ,
          mul_zero]
        exact (A.localPolyBracket_zero_left i _ z η').symm⟩)
      (fun k' R₁ R₂ h₁ h₂ ↦ ⟨Submodule.add_mem _ h₁.1 h₂.1, fun hk' η' ↦ by
        have hcomm_add : (R₁ + R₂).comp Q - Q.comp (R₁ + R₂) =
            (R₁.comp Q - Q.comp R₁) + (R₂.comp Q - Q.comp R₂) := by
          simp only [LinearMap.add_comp, LinearMap.comp_add]; abel
        rw [hcomm_add, A.localHomPoly_add hρ (comm_mem_bDiffOpSubmodule h₁.1 hQ)
          (comm_mem_bDiffOpSubmodule h₂.1 hQ), mul_add, h₁.2 hk' η', h₂.2 hk' η',
          ← A.localPolyBracket_add_left
            (A.localHomPoly_contDiffOn hρ h₁.1 i)
            (A.localHomPoly_contDiffOn hρ h₂.1 i) hz η']
        exact A.localPolyBracket_congr hz
          (fun p _ ↦ (A.localHomPoly_add hρ h₁.1 h₂.1 i p.1 p.2).symm) (fun _ _ ↦ rfl)⟩)
      (fun k' c R h₁ ↦ ⟨Submodule.smul_mem _ c h₁.1, fun hk' η' ↦ by
        have hcomm_smul : (c • R).comp Q - Q.comp (c • R) = c • (R.comp Q - Q.comp R) := by
          simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_sub]
        rw [hcomm_smul, A.localHomPoly_smul_op hρ c (comm_mem_bDiffOpSubmodule h₁.1 hQ),
          ← mul_assoc, mul_comm Complex.I c, mul_assoc, h₁.2 hk' η',
          ← A.localPolyBracket_smul_left c (A.localHomPoly_contDiffOn hρ h₁.1 i) hz η']
        exact A.localPolyBracket_congr hz
          (fun p _ ↦ (A.localHomPoly_smul_op hρ c h₁.1 i p.1 p.2).symm) (fun _ _ ↦ rfl)⟩)
      (fun f ↦ ⟨mulOnVanishing_mem_bDiffOpSubmodule ρ f, fun hk' η' ↦ by
        simpa using A.localHomPoly_comm_mulOnVanishing hρ f (by omega) hQ hz η'⟩)
      (fun k' R hR _ ↦ ⟨bDiffOpSubmodule_mono ρ (Nat.le_succ k') hR, fun _ η' ↦ by
        have hcongr := A.localPolyBracket_congr (i := i) hz (η := η')
          (f₁ := fun p ↦ A.localHomPoly (k' + 1) R i p.1 p.2)
          (f₂ := fun _ ↦ 0)
          (g₁ := fun p ↦ A.localHomPoly l Q i p.1 p.2)
          (g₂ := fun p ↦ A.localHomPoly l Q i p.1 p.2)
          (fun p _ ↦ A.localHomPoly_of_lt hρ (Nat.lt_succ_self k') hR i p.1 p.2)
          (fun _ _ ↦ rfl)
        rw [hcongr, A.localPolyBracket_zero_left]
        by_cases h0 : k' + l = 0
        · have hk'0 : k' = 0 := by omega
          have hl0 : l = 0 := by omega
          subst hk'0; subst hl0
          obtain ⟨f, rfl⟩ := exists_mulOnVanishing_of_mem_zero ρ hR
          obtain ⟨g, rfl⟩ := exists_mulOnVanishing_of_mem_zero ρ hQ
          have hc0 : (mulOnVanishing ρ f).comp (mulOnVanishing ρ g) -
              (mulOnVanishing ρ g).comp (mulOnVanishing ρ f) = 0 := by
            ext u x; simp [mulOnVanishing_apply]; ring
          simp [hc0, A.localHomPoly_zero hρ]
        · have hlt : k' + l - 1 < k' + 1 + l - 1 := by omega
          rw [A.localHomPoly_of_lt hρ hlt (comm_mem_bDiffOpSubmodule hR hQ), mul_zero]⟩)
      (fun k' V hV R hR hRih ↦ ?_)
    have hVmem := bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV
    have hVR_mem : (bVectorFieldOnVanishing ρ V hV).comp R ∈ bDiffOpSubmodule ρ (k' + 1) := by
      simpa [Nat.add_comm] using comp_mem_bDiffOpSubmodule ρ hVmem hR
    refine ⟨hVR_mem, fun _ η' ↦ ?_⟩
    have hdeg : k' + 1 + l - 1 = k' + l := by omega
    rw [hdeg]
    have hsplit :
        ((bVectorFieldOnVanishing ρ V hV).comp R).comp Q -
          Q.comp ((bVectorFieldOnVanishing ρ V hV).comp R) =
        ((bVectorFieldOnVanishing ρ V hV).comp (R.comp Q - Q.comp R)) +
        (((bVectorFieldOnVanishing ρ V hV).comp Q -
            Q.comp (bVectorFieldOnVanishing ρ V hV)).comp R) := by
      ext u
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
      abel_nf
    have hVQ_mem : (bVectorFieldOnVanishing ρ V hV).comp Q -
        Q.comp (bVectorFieldOnVanishing ρ V hV) ∈ bDiffOpSubmodule ρ l := by
      simpa [Nat.add_comm] using comm_mem_bDiffOpSubmodule hVmem hQ
    have ht2_mem : ((bVectorFieldOnVanishing ρ V hV).comp Q -
        Q.comp (bVectorFieldOnVanishing ρ V hV)).comp R ∈ bDiffOpSubmodule ρ (k' + l) := by
      simpa [Nat.add_comm] using comp_mem_bDiffOpSubmodule ρ hVQ_mem hR
    by_cases h0 : k' + l = 0
    · have hk'0 : k' = 0 := by omega
      have hl0 : l = 0 := by omega
      subst hk'0; subst hl0
      obtain ⟨f, rfl⟩ := exists_mulOnVanishing_of_mem_zero ρ hR
      obtain ⟨g, rfl⟩ := exists_mulOnVanishing_of_mem_zero ρ hQ
      have hfg0 : (mulOnVanishing ρ f).comp (mulOnVanishing ρ g) -
          (mulOnVanishing ρ g).comp (mulOnVanishing ρ f) = 0 := by
        ext u x; simp [mulOnVanishing_apply]; ring
      have hsplit0 : ((bVectorFieldOnVanishing ρ V hV).comp (mulOnVanishing ρ f)).comp
          (mulOnVanishing ρ g) - (mulOnVanishing ρ g).comp
          ((bVectorFieldOnVanishing ρ V hV).comp (mulOnVanishing ρ f)) =
        ((bVectorFieldOnVanishing ρ V hV).comp (mulOnVanishing ρ g) -
          (mulOnVanishing ρ g).comp (bVectorFieldOnVanishing ρ V hV)).comp
          (mulOnVanishing ρ f) := by
        rw [hsplit, hfg0, LinearMap.comp_zero, zero_add]
      rw [hsplit0,
        A.localHomPoly_comp hρ hVQ_mem (mulOnVanishing_mem_bDiffOpSubmodule ρ f), ← mul_assoc,
        A.localHomPoly_comm_bVectorField hρ V hV (mulOnVanishing_mem_bDiffOpSubmodule ρ g) hz η']
      have hbr0 : A.localPolyBracket i
          (fun p ↦ A.localHomPoly 0 (mulOnVanishing ρ f) i p.1 p.2)
          (fun p ↦ A.localHomPoly 0 (mulOnVanishing ρ g) i p.1 p.2) z η' = 0 := by
        rw [A.localPolyBracket_congr hz
          (fun p hp ↦ A.localHomPoly_mulOnVanishing hρ f hp.1)
          (fun p hp ↦ A.localHomPoly_mulOnVanishing hρ g hp.1)]
        refine Finset.sum_eq_zero fun a _ ↦ by simp [dEta]
      have hml := A.localPolyBracket_mul_left (A.localHomPoly_contDiffOn hρ hVmem i)
        (A.localHomPoly_contDiffOn hρ (mulOnVanishing_mem_bDiffOpSubmodule ρ f) i)
        (g := fun p ↦ A.localHomPoly 0 (mulOnVanishing ρ g) i p.1 p.2) hz η'
      rw [hbr0, mul_zero, zero_add] at hml
      rw [← hml]
      exact A.localPolyBracket_congr hz (fun p _ ↦ by
        simpa using (A.localHomPoly_comp hρ hVmem
          (mulOnVanishing_mem_bDiffOpSubmodule ρ f) i p.1 p.2).symm) (fun _ _ ↦ rfl)
    · have h1 : 1 ≤ k' + l := by omega
      have hRQ_mem := comm_mem_bDiffOpSubmodule hR hQ
      have ht1_mem : (bVectorFieldOnVanishing ρ V hV).comp (R.comp Q - Q.comp R) ∈
          bDiffOpSubmodule ρ (k' + l) := by
        have hm := comp_mem_bDiffOpSubmodule ρ hVmem hRQ_mem
        have hsum : 1 + (k' + l - 1) = k' + l := by omega
        rwa [hsum] at hm
      rw [hsplit, A.localHomPoly_add hρ ht1_mem ht2_mem]
      have hcomp1 : A.localHomPoly (k' + l)
          ((bVectorFieldOnVanishing ρ V hV).comp (R.comp Q - Q.comp R)) i z η' =
        A.localHomPoly 1 (bVectorFieldOnVanishing ρ V hV) i z η' *
          A.localHomPoly (k' + l - 1) (R.comp Q - Q.comp R) i z η' := by
        have hsum : 1 + (k' + l - 1) = k' + l := by omega
        have hc := A.localHomPoly_comp hρ hVmem hRQ_mem i z η'
        rwa [hsum] at hc
      have hcomp2 : A.localHomPoly (k' + l)
          (((bVectorFieldOnVanishing ρ V hV).comp Q -
            Q.comp (bVectorFieldOnVanishing ρ V hV)).comp R) i z η' =
        A.localHomPoly l ((bVectorFieldOnVanishing ρ V hV).comp Q -
            Q.comp (bVectorFieldOnVanishing ρ V hV)) i z η' *
          A.localHomPoly k' R i z η' := by
        simpa [Nat.add_comm] using A.localHomPoly_comp hρ hVQ_mem hR i z η'
      rw [hcomp1, hcomp2, mul_add]
      have hmul1 : Complex.I * (A.localHomPoly 1 (bVectorFieldOnVanishing ρ V hV) i z η' *
          A.localHomPoly (k' + l - 1) (R.comp Q - Q.comp R) i z η') =
        A.localHomPoly 1 (bVectorFieldOnVanishing ρ V hV) i z η' *
          (Complex.I * A.localHomPoly (k' + l - 1) (R.comp Q - Q.comp R) i z η') := by ring
      have hmul2 : Complex.I * (A.localHomPoly l
          ((bVectorFieldOnVanishing ρ V hV).comp Q -
            Q.comp (bVectorFieldOnVanishing ρ V hV)) i z η' *
          A.localHomPoly k' R i z η') =
        (Complex.I * A.localHomPoly l
          ((bVectorFieldOnVanishing ρ V hV).comp Q -
            Q.comp (bVectorFieldOnVanishing ρ V hV)) i z η') *
          A.localHomPoly k' R i z η' := by ring
      rw [hmul1, hmul2, hRih.2 h1 η', A.localHomPoly_comm_bVectorField hρ V hV hQ hz η',
        ← A.localPolyBracket_mul_left (A.localHomPoly_contDiffOn hρ hVmem i)
          (A.localHomPoly_contDiffOn hρ hR i) hz η']
      exact A.localPolyBracket_congr hz
        (fun p _ ↦ by
          simpa [Nat.add_comm] using (A.localHomPoly_comp hρ hVmem hR i p.1 p.2).symm)
        (fun _ _ ↦ rfl)
  exact (hall hP).2 hkl η

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma localPolyBracket_sum_left {ι : Type*} {i : Fin A.card} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hf : ∀ a ∈ s, ContDiffOn ℝ ∞ (f a) (A.box i ×ˢ Set.univ))
    (g : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localPolyBracket i (fun p ↦ ∑ a ∈ s, f a p) g z η =
      ∑ a ∈ s, A.localPolyBracket i (f a) g z η := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using A.localPolyBracket_zero_left i g z η
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffOn ℝ ∞ (fun p ↦ ∑ b ∈ s, f b p) (A.box i ×ˢ Set.univ) :=
      ContDiffOn.sum fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hcongr : A.localPolyBracket i (fun p ↦ ∑ b ∈ insert a s, f b p) g z η =
        A.localPolyBracket i (fun p ↦ f a p + ∑ b ∈ s, f b p) g z η :=
      A.localPolyBracket_congr hz (fun p _ ↦ Finset.sum_insert ha) (fun _ _ ↦ rfl)
    rw [hcongr, A.localPolyBracket_add_left hfa hfs hz η,
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)), Finset.sum_insert ha]

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma localPolyBracket_sum_right {ι : Type*} {i : Fin A.card} (s : Finset ι)
    (f : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    {g : ι → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hg : ∀ a ∈ s, ContDiffOn ℝ ∞ (g a) (A.box i ×ˢ Set.univ))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localPolyBracket i f (fun p ↦ ∑ a ∈ s, g a p) z η =
      ∑ a ∈ s, A.localPolyBracket i f (g a) z η := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using A.localPolyBracket_zero_right i f z η
  | insert a s ha ih =>
    have hga := hg a (Finset.mem_insert_self a s)
    have hgs : ContDiffOn ℝ ∞ (fun p ↦ ∑ b ∈ s, g b p) (A.box i ×ˢ Set.univ) :=
      ContDiffOn.sum fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    have hcongr : A.localPolyBracket i f (fun p ↦ ∑ b ∈ insert a s, g b p) z η =
        A.localPolyBracket i f (fun p ↦ g a p + ∑ b ∈ s, g b p) z η :=
      A.localPolyBracket_congr hz (fun _ _ ↦ rfl) (fun p _ ↦ Finset.sum_insert ha)
    rw [hcongr, A.localPolyBracket_add_right hga hgs hz η,
      ih (fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)), Finset.sum_insert ha]

/-- Chart-local full-symbol commutator Poisson-bracket identity for semiclassical operators
$F \in \Psi_{\mathrm{b}, h}^{m_1}(X)$ and $G \in \Psi_{\mathrm{b}, h}^{m_2}(X)$. -/
theorem localFullSymbol_comm [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    (hρ : IsSmoothBoundaryDefFun ρ) {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hsum : 0 ≤ m₁ + m₂ - 1)
    {F G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m₁) (hG : G ∈ psiBhOp ρ m₂)
    {i : Fin A.card} {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    Complex.I * A.localFullSymbol i (m₁ + m₂ - 1)
        (fun h : ℝ ↦ (h⁻¹ : ℂ) • ((F h).comp (G h) - (G h).comp (F h))) z η =
      A.localPolyBracket i
        (fun p ↦ A.localFullSymbol i m₁ F p.1 p.2)
        (fun p ↦ A.localFullSymbol i m₂ G p.1 p.2) z η := by
  let S₁ : Finset ℕ := Finset.range (⌊m₁⌋₊ + 1)
  let S₂ : Finset ℕ := Finset.range (⌊m₂⌋₊ + 1)
  let B : ℕ × ℕ → ℂ := fun p ↦
    A.localPolyBracket i
      (fun w ↦ A.localHomPoly p.1 (psiBhCoeff ρ m₁ F p.1) i w.1 w.2)
      (fun w ↦ A.localHomPoly p.2 (psiBhCoeff ρ m₂ G p.2) i w.1 w.2) z η
  have hRHS :
      A.localPolyBracket i
        (fun p ↦ A.localFullSymbol i m₁ F p.1 p.2)
        (fun p ↦ A.localFullSymbol i m₂ G p.1 p.2) z η =
      ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p ↦ 1 ≤ p.1 + p.2), B p := by
    have hcongr := A.localPolyBracket_congr (i := i) hz (η := η)
      (f₁ := fun p ↦ A.localFullSymbol i m₁ F p.1 p.2)
      (f₂ := fun p ↦ ∑ k₁ ∈ S₁,
        A.localHomPoly k₁ (psiBhCoeff ρ m₁ F k₁) i p.1 p.2)
      (g₁ := fun p ↦ A.localFullSymbol i m₂ G p.1 p.2)
      (g₂ := fun p ↦ ∑ k₂ ∈ S₂,
        A.localHomPoly k₂ (psiBhCoeff ρ m₂ G k₂) i p.1 p.2)
      (fun p _ ↦ A.localFullSymbol_of_nonneg i hm₁ F p.1 p.2)
      (fun p _ ↦ A.localFullSymbol_of_nonneg i hm₂ G p.1 p.2)
    rw [hcongr,
      A.localPolyBracket_sum_left S₁
        (fun k₁ _ ↦ A.localHomPoly_contDiffOn hρ (psiBhCoeff_mem ρ F k₁) i) _ hz η]
    have h2 : ∑ k₁ ∈ S₁,
        A.localPolyBracket i
          (fun w ↦ A.localHomPoly k₁ (psiBhCoeff ρ m₁ F k₁) i w.1 w.2)
          (fun w ↦ ∑ k₂ ∈ S₂,
            A.localHomPoly k₂ (psiBhCoeff ρ m₂ G k₂) i w.1 w.2) z η =
        ∑ p ∈ S₁ ×ˢ S₂, B p := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun k₁ _ ↦
        A.localPolyBracket_sum_right S₂ _
          (fun k₂ _ ↦ A.localHomPoly_contDiffOn hρ (psiBhCoeff_mem ρ G k₂) i) hz η
    rw [h2]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    have h0 : p.1 + p.2 = 0 := by
      have : ¬(1 ≤ p.1 + p.2) := fun h1 ↦ hnot (Finset.mem_filter.mpr ⟨hp, h1⟩)
      omega
    have hp1 : p.1 = 0 := by omega
    have hp2 : p.2 = 0 := by omega
    rcases p with ⟨a, b⟩
    dsimp only at hp1 hp2
    subst hp1; subst hp2
    obtain ⟨f, hf⟩ := exists_mulOnVanishing_of_mem_zero ρ (psiBhCoeff_mem ρ F 0)
    obtain ⟨g, hg⟩ := exists_mulOnVanishing_of_mem_zero ρ (psiBhCoeff_mem ρ G 0)
    dsimp only [B]
    rw [hf, hg, A.localPolyBracket_congr hz
      (fun w hw ↦ A.localHomPoly_mulOnVanishing hρ f hw.1)
      (fun w hw ↦ A.localHomPoly_mulOnVanishing hρ g hw.1)]
    refine Finset.sum_eq_zero fun a _ ↦ by simp [dEta]
  rw [hRHS, A.localFullSymbol_of_nonneg i hsum, Finset.mul_sum]
  let Spos : Finset (ℕ × ℕ) := (S₁ ×ˢ S₂).filter (fun p ↦ 1 ≤ p.1 + p.2)
  have hmaps : ∀ p ∈ Spos, p.1 + p.2 - 1 ∈ Finset.range (⌊m₁ + m₂ - 1⌋₊ + 1) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, h1⟩
    rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
    have hle1 : (p.1 : ℝ) ≤ m₁ :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1))).trans (Nat.floor_le hm₁)
    have hle2 : (p.2 : ℝ) ≤ m₂ :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2))).trans (Nat.floor_le hm₂)
    refine Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor ?_))
    rw [Nat.cast_sub h1]
    push_cast
    linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps B]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ ⌊m₁ + m₂ - 1⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [psiBhCoeff_comm ρ hm₁ hm₂ hsum hF hG hjle,
    A.localHomPoly_sum hρ (Finset.antidiagonal (j + 1))
      (fun p ↦ (psiBhCoeff ρ m₁ F p.1).comp (psiBhCoeff ρ m₂ G p.2) -
        (psiBhCoeff ρ m₂ G p.2).comp (psiBhCoeff ρ m₁ F p.1))
      (fun p hp ↦ by
        have hadd : p.1 + p.2 = j + 1 := Finset.mem_antidiagonal.mp hp
        have hm := comm_mem_bDiffOpSubmodule
          (psiBhCoeff_mem ρ (m := m₁) F p.1) (psiBhCoeff_mem ρ (m := m₂) G p.2)
        rwa [hadd, Nat.add_sub_cancel] at hm),
    Finset.mul_sum]
  have hsub : Spos.filter (fun p ↦ p.1 + p.2 - 1 = j) ⊆ Finset.antidiagonal (j + 1) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hsub1⟩
    have h1 : 1 ≤ p.1 + p.2 := (Finset.mem_filter.mp hpS).2
    exact Finset.mem_antidiagonal.mpr (by omega)
  refine (Finset.sum_subset hsub ?_).symm.trans ?_
  · intro p hp hnot
    have hadd : p.1 + p.2 = j + 1 := Finset.mem_antidiagonal.mp hp
    have h1 : 1 ≤ p.1 + p.2 := by omega
    have hnotprod : p ∉ S₁ ×ˢ S₂ := fun hmem ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem, h1⟩, by omega⟩)
    have hzero : (psiBhCoeff ρ m₁ F p.1).comp (psiBhCoeff ρ m₂ G p.2) -
        (psiBhCoeff ρ m₂ G p.2).comp (psiBhCoeff ρ m₁ F p.1) = 0 := by
      by_cases h1mem : p.1 ∈ S₁
      · have h2 : p.2 ∉ S₂ := fun h2 ↦ hnotprod (Finset.mem_product.mpr ⟨h1mem, h2⟩)
        have hgt : ⌊m₂⌋₊ < p.2 := by
          have := Finset.mem_range.not.mp h2
          omega
        simp [psiBhCoeff_eq_zero_of_gt ρ G hgt]
      · have hgt : ⌊m₁⌋₊ < p.1 := by
          have := Finset.mem_range.not.mp h1mem
          omega
        simp [psiBhCoeff_eq_zero_of_gt ρ F hgt]
    rw [hzero, A.localHomPoly_zero hρ, mul_zero]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hpS, hsub1⟩
    have h1 : 1 ≤ p.1 + p.2 := (Finset.mem_filter.mp hpS).2
    have hcomm := A.localHomPoly_comm hρ h1
      (psiBhCoeff_mem ρ (m := m₁) F p.1) (psiBhCoeff_mem ρ (m := m₂) G p.2) hz η
    rw [hsub1] at hcomm
    exact hcomm

end LocalPolyBracketComm

end AdaptedAtlas

end SemiclassicalAnalysis

end Microlocal
