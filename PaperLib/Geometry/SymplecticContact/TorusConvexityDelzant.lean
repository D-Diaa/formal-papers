module

public import PaperLib.Geometry.HamiltonianCircle.MomentMap
public import PaperLib.Geometry.Symplectic.HamiltonianCircle.WeightedSpheres
public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Geometry.Toric.Delzant.Quotient.Basic
public import TauCeti.Geometry.Toric.Delzant.Simplex

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Torus Moment Maps, Convexity Base Cases, and Delzant Polytopes

Smooth Hamiltonian torus actions $(S^1)^k$, automatic global torus invariance on boundaryless
manifolds, standard-Lean-axiom convexity base cases ($k = 0$ and $k = 1$ on $S^2$), the Delzant
symplectic quotient moment-polytope bridge and standard simplex specialization, and the noncompact
harmonic-oscillator sharpness counterexample on $(\mathbb{R}^2, dq \wedge dp)$.

1. **Smooth Hamiltonian torus actions and global invariance**: coordinate circle inclusions
   `Symplectic.coordCircleIncl`, pulled-back actions `Symplectic.coordCircleAction`, smooth torus
   moment maps `Symplectic.IsTorusMomentMap`, and automatic global $(S^1)^k$-invariance
   (`Symplectic.IsTorusMomentMap.of_coord_isCircleMomentMap`).
2. **Unconditional base cases**: standard-Lean-axiom proofs for $k = 0$
   (`Symplectic.atiyah_guillemin_sternberg_convexity_zero`) and $k = 1$ on $S^2$
   (`Symplectic.atiyah_guillemin_sternberg_convexity_symplecticSphere2`).
3. **Delzant moment-polytope bridge and simplex**: finiteness of extreme points, Krein–Milman
   vertex-hull representation, compact Hausdorff Delzant quotient moment-polytope convexity
   (`Symplectic.delzantQuotient_momentPolytope_bridge`,
   `Symplectic.isDelzant_momentPolytope_bridge`), and standard size-$a$ simplex
   (`Symplectic.delzantQuotient_simplex_momentPolytope`).
4. **Noncompact sharpness counterexample**: on `Symplectic.HarmonicOscillatorPlane`
   $(\mathbb{R}^2, dq \wedge dp)$, $\mu(q, p) = -\pi(q^2 + p^2)$ has isolated fixed point $(0, 0)$
   with $\mathrm{conv}(\mu((\mathbb{R}^2)^{S^1})) = \{0\} \neq (-\infty, 0] = \mathrm{range}(\mu)$
   (`Symplectic.harmonicOscillator_noncompact_sharpness`).

## Main declarations

- `Symplectic.coordCircleIncl`, `Symplectic.coordCircleAction`,
  `Symplectic.mem_fixedPoints_torus_iff_forall_coordCircle`, `Symplectic.IsTorusMomentMap`,
  `Symplectic.IsTorusMomentMap.of_coord_isCircleMomentMap`.
- `Symplectic.atiyah_guillemin_sternberg_convexity_zero`, `Symplectic.SymplecticSphere2`,
  `Symplectic.symplecticSphere2Form`, `Symplectic.symplecticSphere2MomentMap`,
  `Symplectic.atiyah_guillemin_sternberg_convexity_symplecticSphere2`.
- `Symplectic.finite_extremePoints_facetPolyhedron`,
  `Symplectic.facetPolyhedron_eq_convexHull_extremePoints`,
  `Symplectic.delzantQuotient_momentPolytope_bridge`,
  `Symplectic.isDelzant_momentPolytope_bridge`,
  `Symplectic.isIntegralLattice_intCast_compLeft`,
  `Symplectic.delzantQuotient_simplex_momentPolytope`.
- `Symplectic.HarmonicOscillatorPlane`, `Symplectic.harmonicOscillatorForm`,
  `Symplectic.harmonicOscillatorCircleMomentMap`, `Symplectic.harmonicOscillatorTorusMomentMap`,
  `Symplectic.harmonicOscillator_noncompact_sharpness`.
-/

public section

noncomputable section

open Bundle Function Manifold Module Set TauCeti TopologicalSpace Topology WithLp
open PaperLib.Geometry.Symplectic.HamiltonianCircle
open scoped ContDiff Manifold

namespace Symplectic

/-! ### 1. Smooth Hamiltonian Torus Actions and Global Torus Invariance -/

/-- Inclusion of the $j$-th coordinate circle $S^1 \hookrightarrow (S^1)^k$ sending $g \in S^1$
to `Function.update (1 : Fin k → Circle) j g`. -/
def coordCircleIncl (k : ℕ) (j : Fin k) : Circle →* (Fin k → Circle) :=
  MonoidHom.mulSingle (fun _ : Fin k ↦ Circle) j

/-- Definitional formula for `Symplectic.coordCircleIncl`. -/
theorem coordCircleIncl_def (k : ℕ) (j : Fin k) :
    coordCircleIncl k j = MonoidHom.mulSingle (fun _ : Fin k ↦ Circle) j := by rfl

/-- Pointwise evaluation of `Symplectic.coordCircleIncl` as
`Function.update (1 : Fin k → Circle) j g`. -/
theorem coordCircleIncl_apply (k : ℕ) (j : Fin k) (g : Circle) :
    coordCircleIncl k j g = Function.update (1 : Fin k → Circle) j g := by rfl

/-- Evaluating `coordCircleIncl k j g` at coordinate $j$ returns $g$. -/
@[simp, grind =]
theorem coordCircleIncl_apply_same (k : ℕ) (j : Fin k) (g : Circle) :
    coordCircleIncl k j g j = g := by simp [coordCircleIncl]

/-- Evaluating `coordCircleIncl k j g` away from $j$ returns $1$. -/
theorem coordCircleIncl_apply_of_ne {k : ℕ} {j i : Fin k} (h : i ≠ j) (g : Circle) :
    coordCircleIncl k j g i = 1 := by simp [coordCircleIncl, h]

/-- Every element $g \in (S^1)^k$ factors as the product of its coordinate circle inclusions. -/
theorem prod_coordCircleIncl_eq (k : ℕ) (g : Fin k → Circle) :
    ∏ j : Fin k, coordCircleIncl k j (g j) = g := by
  ext i; rw [Finset.prod_apply]; simp [coordCircleIncl, Pi.mulSingle_apply]

/-- The pulled-back `Circle`-action on `M` induced by the $j$-th coordinate circle inclusion
`coordCircleIncl k j`. -/
@[expose, instance_reducible]
def coordCircleAction (k : ℕ) (j : Fin k) (M : Type*) [MulAction (Fin k → Circle) M] :
    MulAction Circle M :=
  MulAction.compHom M (coordCircleIncl k j)

/-- A point $x \in M$ is fixed by the full torus $(S^1)^k$ if and only if it is fixed by every
coordinate circle factor. -/
theorem mem_fixedPoints_torus_iff_forall_coordCircle {k : ℕ} {M : Type*}
    [MulAction (Fin k → Circle) M] {x : M} :
    x ∈ MulAction.fixedPoints (Fin k → Circle) M ↔
      ∀ (j : Fin k) (g : Circle), coordCircleIncl k j g • x = x := by
  refine ⟨fun hx j g ↦ hx (coordCircleIncl k j g), fun h g ↦ ?_⟩
  rw [← prod_coordCircleIncl_eq k g]
  exact Finset.prod_induction (fun j : Fin k ↦ coordCircleIncl k j (g j))
    (fun u : Fin k → Circle ↦ u • x = x)
    (fun u v hu hv ↦ by rw [mul_smul, hv, hu]) (one_smul _ x) fun j _ ↦ h j (g j)

/-- A map $\mu \colon M \to \mathbb{R}^k$ is a **smooth torus moment map** for an action of
$(S^1)^k = (\mathrm{Fin}\;k \to \mathrm{Circle})$ on $(M, \sigma)$ if each coordinate circle acts
smoothly on $M$, each component $x \mapsto \mu(x)_j$ is a Hamiltonian circle moment map for the
$j$-th coordinate circle action, and $\mu$ is globally $(S^1)^k$-invariant. -/
structure IsTorusMomentMap {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {k : ℕ} [MulAction (Fin k → Circle) M]
    (σ : SmoothTwoForm I M) (μ : M → Fin k → ℝ) : Prop where
  /-- Each coordinate `Circle` factor acts smoothly ($C^\infty$) on `M`. -/
  contMDiffSMul : ∀ j : Fin k,
    let _ : MulAction Circle M := coordCircleAction k j M
    ContMDiffSMul (𝓡 1) I ∞ Circle M
  /-- Each coordinate component `x ↦ μ x j` is a Hamiltonian `Circle` moment map. -/
  isCircleMomentMap : ∀ j : Fin k,
    let _ : MulAction Circle M := coordCircleAction k j M
    have _ : ContMDiffSMul (𝓡 1) I ∞ Circle M := contMDiffSMul j
    IsCircleMomentMap I σ (fun x ↦ μ x j)
  /-- Global `(Fin k → Circle)`-invariance of the moment map. -/
  smul_eq : ∀ (g : Fin k → Circle) (x : M), μ (g • x) = μ x

/-- Definitional unfolding of `Symplectic.IsTorusMomentMap`. -/
theorem isTorusMomentMap_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {k : ℕ} [MulAction (Fin k → Circle) M]
    (σ : SmoothTwoForm I M) (μ : M → Fin k → ℝ) :
    IsTorusMomentMap I σ μ ↔
      (∃ hsmul : ∀ j : Fin k,
          let _ : MulAction Circle M := coordCircleAction k j M
          ContMDiffSMul (𝓡 1) I ∞ Circle M,
        ∀ j : Fin k,
          let _ : MulAction Circle M := coordCircleAction k j M
          have _ : ContMDiffSMul (𝓡 1) I ∞ Circle M := hsmul j
          IsCircleMomentMap I σ (fun x ↦ μ x j)) ∧
        ∀ (g : Fin k → Circle) (x : M), μ (g • x) = μ x :=
  ⟨fun h ↦ ⟨⟨h.1, h.2⟩, h.3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Componentwise equivalence for `Symplectic.IsTorusMomentMap`. -/
@[simp, grind =]
theorem isTorusMomentMap_iff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {k : ℕ} [MulAction (Fin k → Circle) M]
    {σ : SmoothTwoForm I M} {μ : M → Fin k → ℝ} :
    IsTorusMomentMap I σ μ ↔
      (∃ hsmul : ∀ j : Fin k,
          let _ : MulAction Circle M := coordCircleAction k j M
          ContMDiffSMul (𝓡 1) I ∞ Circle M,
        ∀ j : Fin k,
          let _ : MulAction Circle M := coordCircleAction k j M
          have _ : ContMDiffSMul (𝓡 1) I ∞ Circle M := hsmul j
          IsCircleMomentMap I σ (fun x ↦ μ x j)) ∧
        ∀ (g : Fin k → Circle) (x : M), μ (g • x) = μ x :=
  isTorusMomentMap_def I σ μ

section SingleCircleHelpers

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private theorem hasDerivAt_comp_circleOrbit [IsManifold I ∞ M]
    [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
    {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ) f) (y : M) (u : ℝ) :
    let expZ : ℝ → Circle :=
      fun t ↦ mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circleIntegralGenerator)
    HasDerivAt (fun t ↦ f (expZ t • y))
      (mvfderiv I f (expZ u • y) (circleIntegralVectorField I M (expZ u • y))) u := by
  intro expZ
  have _ : ContMDiffSMul (𝓡 1) I 1 Circle M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  have hcurve : IsMIntegralCurve (fun t ↦ expZ t • y) (circleIntegralVectorField I M) :=
    isMIntegralCurve_mulInvariantExp_smul_smul (I := 𝓡 1) (I' := I) circleIntegralGenerator y
  exact TauCeti.Manifold.hasDerivAt_comp_curve (hf (expZ u • y)) (hcurve u)

private theorem mvfderiv_eq_eval₂_circleIntegralVectorField [IsManifold I ∞ M]
    [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
    {σ : SmoothTwoForm I M} {f : M → ℝ} (hf : IsCircleMomentMap I σ f)
    (z : M) (v : TangentSpace I z) :
    mvfderiv I f z v = SmoothBundleForm.eval₂ σ z v (circleIntegralVectorField I M z) := by
  have h1 := hf.eval₂_apply z v; rw [SmoothBundleForm.eval₂_swap] at h1; linarith

private theorem mfderiv_circleIntegralVectorField_of_comm [IsManifold I ∞ M]
    [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
    {φ : M → M} (hφ : ContMDiff I I ∞ φ) (y : M)
    (hcomm : ∀ b : Circle, φ (b • y) = b • φ y) :
    mfderiv I I φ y (circleIntegralVectorField I M y) = circleIntegralVectorField I M (φ y) := by
  have _ : ContMDiffSMul (𝓡 1) I 1 Circle M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  exact mfderiv_fundamentalVectorField_of_map_smul (I := 𝓡 1)
    ((hφ y).mdifferentiableAt (by simp))
    (ContMDiffSMul.mdifferentiableAt_smul_const (I := 𝓡 1) (I' := I) y 1)
    hcomm circleIntegralGenerator

private theorem exists_contMDiff_mpullback_smul_eq_self [IsManifold I ∞ M]
    [BoundarylessManifold I M] [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
    {σ : SmoothTwoForm I M} {f : M → ℝ} (hf : IsCircleMomentMap I σ f) (hσ : σ.IsClosed)
    (g : Circle) :
    ∃ hg : ContMDiff I I ∞ (fun z : M ↦ g • z),
      SmoothForm.mpullback (fun z : M ↦ g • z) hg σ = σ :=
  ⟨ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g, hf.mpullback_smul_eq_self hσ g⟩

private theorem contMDiffSMul_congr_action (act₁ act₂ : MulAction Circle M) (hact : act₁ = act₂)
    (hsmul₁ : let _ := act₁; ContMDiffSMul (𝓡 1) I ∞ Circle M) :
    let _ := act₂; ContMDiffSMul (𝓡 1) I ∞ Circle M := by
  subst hact; exact hsmul₁

private theorem isCircleMomentMap_congr_action [IsManifold I ∞ M]
    (act₁ act₂ : MulAction Circle M) (hact : act₁ = act₂)
    (hsmul₁ : let _ := act₁; ContMDiffSMul (𝓡 1) I ∞ Circle M)
    (hsmul₂ : let _ := act₂; ContMDiffSMul (𝓡 1) I ∞ Circle M)
    {σ : SmoothTwoForm I M} {f : M → ℝ}
    (hμ : let _ := act₁; have _ := hsmul₁; IsCircleMomentMap I σ f) :
    let _ := act₂; have _ := hsmul₂; IsCircleMomentMap I σ f := by
  subst hact; exact hμ

end SingleCircleHelpers

namespace IsTorusMomentMap

section BasicAPI

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ} [MulAction (Fin k → Circle) M]
  {σ : SmoothTwoForm I M} {μ : M → Fin k → ℝ}

/-- A smooth torus moment map $\mu \colon M \to \mathbb{R}^k$ is smooth ($C^\infty$). -/
theorem contMDiff (hμ : IsTorusMomentMap I σ μ) :
    ContMDiff I 𝓘(ℝ, Fin k → ℝ) ∞ μ := by
  rw [contMDiff_pi_module_iff]; intro j
  let _ : MulAction Circle M := coordCircleAction k j M
  have _ : ContMDiffSMul (𝓡 1) I ∞ Circle M := hμ.contMDiffSMul j
  exact (hμ.isCircleMomentMap j).contMDiff

/-- A smooth torus moment map $\mu \colon M \to \mathbb{R}^k$ is continuous. -/
theorem continuous (hμ : IsTorusMomentMap I σ μ) : Continuous μ := hμ.contMDiff.continuous

/-- **Automatic global torus invariance from coordinate circle moment maps.** On a boundaryless
smooth manifold $M$ equipped with a closed two-form $\sigma$, if every coordinate circle acts
smoothly with moment map $\mu_j$, then $\mu$ is automatically $(S^1)^k$-invariant because
commuting period-$1$ circle flows preserve $\sigma$ and force all pairwise cocycle constants
$\sigma(X_j, X_i)$ to vanish. -/
theorem of_coord_isCircleMomentMap [BoundarylessManifold I M] (hσ : σ.IsClosed)
    (hsmul : ∀ j : Fin k,
      let _ : MulAction Circle M := coordCircleAction k j M
      ContMDiffSMul (𝓡 1) I ∞ Circle M)
    (hcoord : ∀ j : Fin k,
      let _ : MulAction Circle M := coordCircleAction k j M
      have _ : ContMDiffSMul (𝓡 1) I ∞ Circle M := hsmul j
      IsCircleMomentMap I σ (fun x ↦ μ x j)) :
    IsTorusMomentMap I σ μ where
  contMDiffSMul := hsmul
  isCircleMomentMap := hcoord
  smul_eq g x := by
    let X : Fin k → (z : M) → TangentSpace I z := fun m z ↦
      let _ : MulAction Circle M := coordCircleAction k m M
      have _ : ContMDiffSMul (𝓡 1) I ∞ Circle M := hsmul m
      circleIntegralVectorField I M z
    let expZ : ℝ → Circle :=
      fun u ↦ mulInvariantExp (I := 𝓡 1) (G := Circle) (u • circleIntegralGenerator)
    have hstep : ∀ (j i : Fin k) (c : Circle) (y : M),
        μ (coordCircleIncl k j c • y) i = μ y i := fun j i c y ↦ by
      let ψ : ℝ → M → M := fun u z ↦ coordCircleIncl k j (expZ u) • z
      let C : ℝ := SmoothBundleForm.eval₂ σ y (X j y) (X i y)
      have hmdiff_i : MDifferentiable I 𝓘(ℝ) (fun z ↦ μ z i) := by
        let _ : MulAction Circle M := coordCircleAction k i M
        have _ : ContMDiffSMul (𝓡 1) I ∞ Circle M := hsmul i
        exact (hcoord i).mdifferentiable
      have hderiv : ∀ u : ℝ, HasDerivAt (fun t ↦ μ (ψ t y) i - C * t) 0 u := fun u ↦ by
        have hcomp_deriv : HasDerivAt (fun t ↦ μ (ψ t y) i)
            (mvfderiv I (fun z ↦ μ z i) (ψ u y) (X j (ψ u y))) u := by
          let _ : MulAction Circle M := coordCircleAction k j M
          have _ : ContMDiffSMul (𝓡 1) I ∞ Circle M := hsmul j
          exact hasDerivAt_comp_circleOrbit hmdiff_i y u
        obtain ⟨hψu, hpull_u⟩ : ∃ hψu : ContMDiff I I ∞ (ψ u),
            SmoothForm.mpullback (ψ u) hψu σ = σ := by
          let _ : MulAction Circle M := coordCircleAction k j M
          have _ : ContMDiffSMul (𝓡 1) I ∞ Circle M := hsmul j
          exact exists_contMDiff_mpullback_smul_eq_self (hcoord j) hσ (expZ u)
        have hdX : ∀ m : Fin k, mfderiv I I (ψ u) y (X m y) = X m (ψ u y) := fun m ↦ by
          let _ : MulAction Circle M := coordCircleAction k m M
          have _ : ContMDiffSMul (𝓡 1) I ∞ Circle M := hsmul m
          exact mfderiv_circleIntegralVectorField_of_comm hψu y fun b ↦ by
            change coordCircleIncl k j (expZ u) • (coordCircleIncl k m b • y) =
              coordCircleIncl k m b • (coordCircleIncl k j (expZ u) • y)
            rw [← mul_smul, ← mul_smul, mul_comm]
        have hev_i : mvfderiv I (fun z ↦ μ z i) (ψ u y) (X j (ψ u y)) =
            SmoothBundleForm.eval₂ σ (ψ u y) (X j (ψ u y)) (X i (ψ u y)) := by
          let _ : MulAction Circle M := coordCircleAction k i M
          have _ : ContMDiffSMul (𝓡 1) I ∞ Circle M := hsmul i
          exact mvfderiv_eq_eval₂_circleIntegralVectorField (hcoord i) (ψ u y) (X j (ψ u y))
        have hev_eq : mvfderiv I (fun z ↦ μ z i) (ψ u y) (X j (ψ u y)) = C := by
          rw [hev_i, ← hdX j, ← hdX i, ← SmoothForm.eval₂_mpullback (ψ u) hψu, hpull_u]
        rw [hev_eq] at hcomp_deriv
        have hlin : HasDerivAt (fun t : ℝ ↦ C * t) C u := by
          simpa using (hasDerivAt_id u).const_mul C
        have hsub := hcomp_deriv.sub hlin; rwa [sub_self] at hsub
      have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
        fun u ↦ (hderiv u).deriv
      have hψ0 : ψ 0 y = y := by
        dsimp only [ψ, expZ]; rw [zero_smul, mulInvariantExp_zero, map_one, one_smul]
      have hψ1 : ψ 1 y = y := by
        dsimp only [ψ, expZ]
        rw [one_smul, mulInvariantExp_one_circleIntegralGenerator, map_one, one_smul]
      have hC0 : C = 0 := by have h10 := hconst 1 0; rw [hψ1, hψ0] at h10; linarith
      let u_c : ℝ := Complex.arg (c : ℂ) / (2 * Real.pi)
      have hψc : ψ u_c y = coordCircleIncl k j c • y := by
        have hexp : expZ u_c = c := by
          simp only [expZ, u_c, mulInvariantExp_circleIntegralGenerator,
            mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), Circle.exp_arg]
        dsimp only [ψ]; rw [hexp]
      have huc := hconst u_c 0; rw [hψc, hψ0, hC0] at huc; linarith
    ext i; rw [← prod_coordCircleIncl_eq k g]
    exact Finset.prod_induction (fun j : Fin k ↦ coordCircleIncl k j (g j))
      (fun u : Fin k → Circle ↦ ∀ y : M, μ (u • y) i = μ y i)
      (fun u v hu hv y ↦ by rw [mul_smul, hu, hv])
      (fun y ↦ by rw [one_smul])
      (fun j _ y ↦ hstep j i (g j) y) x

end BasicAPI

end IsTorusMomentMap

/-! ### 2. Standard-Lean-Axiom Base Cases ($k = 0$ and $k = 1$ on $S^2$) -/

/-- **Unconditional $k = 0$ base case of Atiyah–Guillemin–Sternberg convexity** (proved under
standard Lean axioms): for the $0$-torus $(S^1)^0$, every point of a connected topological space
$M$ is fixed, the fixed-point image is finite,
$\mathrm{range}(\mu) = \mathrm{conv}(\mu(M^{(S^1)^0}))$, and every fiber $\mu^{-1}(\{c\})$ is
preconnected. -/
theorem atiyah_guillemin_sternberg_convexity_zero
    {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    [MulAction (Fin 0 → Circle) M] (μ : M → Fin 0 → ℝ) :
    ((MulAction.fixedPoints (Fin 0 → Circle) M).image μ).Finite ∧
      Set.range μ = convexHull ℝ ((MulAction.fixedPoints (Fin 0 → Circle) M).image μ) ∧
      ∀ c : Fin 0 → ℝ, IsPreconnected (μ ⁻¹' {c}) := by
  have hfix : MulAction.fixedPoints (Fin 0 → Circle) M = Set.univ := by
    ext x; simp only [MulAction.mem_fixedPoints, mem_univ, iff_true]
    intro g; rw [Subsingleton.elim g 1, one_smul]
  refine ⟨Set.toFinite _, ?_, fun c ↦ ?_⟩
  · rw [hfix, image_univ]
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    have hrange : Set.range μ = {0} := by
      ext v; simp only [mem_range, mem_singleton_iff]
      exact ⟨fun _ ↦ Subsingleton.elim v 0, fun _ ↦ ⟨x₀, Subsingleton.elim (μ x₀) v⟩⟩
    rw [hrange, convexHull_singleton]
  · have hpre : μ ⁻¹' {c} = Set.univ := by ext x; simp [Subsingleton.elim (μ x) c]
    rw [hpre]; exact isPreconnected_univ

/-- The unit two-sphere $S^2 \subset \mathbb{R}^3$ equipped with the $1$-torus
$(\mathrm{Fin}\;1 \to \mathrm{Circle})$ rotation action about the vertical axis. -/
@[expose]
def SymplecticSphere2 : Type := WeightedSphere 1

/-- Topological space structure on `Symplectic.SymplecticSphere2`. -/
instance instTopologicalSpaceSymplecticSphere2 : TopologicalSpace SymplecticSphere2 :=
  inferInstanceAs (TopologicalSpace (WeightedSphere 1))

/-- Compactness of `Symplectic.SymplecticSphere2`. -/
instance instCompactSpaceSymplecticSphere2 : CompactSpace SymplecticSphere2 :=
  inferInstanceAs (CompactSpace (WeightedSphere 1))

/-- Hausdorff separation on `Symplectic.SymplecticSphere2`. -/
instance instT2SpaceSymplecticSphere2 : T2Space SymplecticSphere2 :=
  inferInstanceAs (T2Space (WeightedSphere 1))

/-- Connectedness of `Symplectic.SymplecticSphere2`. -/
instance instConnectedSpaceSymplecticSphere2 : ConnectedSpace SymplecticSphere2 :=
  inferInstanceAs (ConnectedSpace (WeightedSphere 1))

/-- Nonemptiness of `Symplectic.SymplecticSphere2`. -/
instance instNonemptySymplecticSphere2 : Nonempty SymplecticSphere2 :=
  inferInstanceAs (Nonempty (WeightedSphere 1))

/-- Smooth $2$-sphere chart structure on `Symplectic.SymplecticSphere2`. -/
instance instChartedSpaceSymplecticSphere2 :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) SymplecticSphere2 :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (WeightedSphere 1))

/-- Smooth ($C^\infty$) manifold structure on `Symplectic.SymplecticSphere2`. -/
instance instIsManifoldSymplecticSphere2 : IsManifold (𝓡 2) ∞ SymplecticSphere2 :=
  inferInstanceAs (IsManifold (𝓡 2) ∞ (WeightedSphere 1))

/-- Weight-$1$ `Circle`-action on `Symplectic.SymplecticSphere2`. -/
instance instMulActionCircleSymplecticSphere2 : MulAction Circle SymplecticSphere2 :=
  inferInstanceAs (MulAction Circle (WeightedSphere 1))

/-- Smoothness of the `Circle`-action on `Symplectic.SymplecticSphere2`. -/
instance instContMDiffSMulCircleSymplecticSphere2 :
    ContMDiffSMul (𝓡 1) (𝓡 2) ∞ Circle SymplecticSphere2 :=
  inferInstanceAs (ContMDiffSMul (𝓡 1) (𝓡 2) ∞ Circle (WeightedSphere 1))

/-- The $1$-torus `(Fin 1 → Circle)` rotation action on `Symplectic.SymplecticSphere2`. -/
instance instMulActionTorusSymplecticSphere2 : MulAction (Fin 1 → Circle) SymplecticSphere2 where
  smul g x := (g 0 : Circle) • x
  one_smul x := one_smul Circle x
  mul_smul g h x := mul_smul (g 0) (h 0) x

/-- Standard symplectic area two-form on `Symplectic.SymplecticSphere2`. -/
def symplecticSphere2Form : SmoothTwoForm (𝓡 2) SymplecticSphere2 := weightedSphereForm 1

/-- `Symplectic.symplecticSphere2Form` is symplectic. -/
theorem isSymplectic_symplecticSphere2Form : symplecticSphere2Form.IsSymplectic :=
  isSymplectic_weightedSphereForm 1

/-- The $1$-torus height moment map $x \mapsto (-2\pi x_2)$ on `Symplectic.SymplecticSphere2`. -/
def symplecticSphere2MomentMap (x : SymplecticSphere2) : Fin 1 → ℝ :=
  fun _ ↦ weightedSphereMomentMap 1 x

/-- Definitional formula for `Symplectic.symplecticSphere2MomentMap`. -/
theorem symplecticSphere2MomentMap_def :
    symplecticSphere2MomentMap = fun (x : SymplecticSphere2) (_ : Fin 1) ↦
      weightedSphereMomentMap 1 x := by rfl

/-- Pointwise evaluation of `Symplectic.symplecticSphere2MomentMap`. -/
@[simp, grind =]
theorem symplecticSphere2MomentMap_apply (x : SymplecticSphere2) (j : Fin 1) :
    symplecticSphere2MomentMap x j =
      -(2 * Real.pi) * ((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3)) 2 :=
  (weightedSphereMomentMap_apply 1 (x : WeightedSphere 1)).trans (by ring)

private theorem mulActionCircle_eq_coordCircleAction_sphere2 :
    instMulActionCircleSymplecticSphere2 = coordCircleAction 1 0 SymplecticSphere2 := by
  ext g x; change g • x = (coordCircleIncl 1 0 g 0 : Circle) • x; simp

/-- `Symplectic.symplecticSphere2MomentMap` is a smooth $1$-torus moment map on
`Symplectic.SymplecticSphere2`. -/
theorem isTorusMomentMap_symplecticSphere2MomentMap :
    IsTorusMomentMap (𝓡 2) symplecticSphere2Form symplecticSphere2MomentMap where
  contMDiffSMul j := by
    fin_cases j
    exact contMDiffSMul_congr_action instMulActionCircleSymplecticSphere2
      (coordCircleAction 1 0 SymplecticSphere2) mulActionCircle_eq_coordCircleAction_sphere2
      instContMDiffSMulCircleSymplecticSphere2
  isCircleMomentMap j := by
    fin_cases j
    exact isCircleMomentMap_congr_action instMulActionCircleSymplecticSphere2
      (coordCircleAction 1 0 SymplecticSphere2) mulActionCircle_eq_coordCircleAction_sphere2
      instContMDiffSMulCircleSymplecticSphere2 _ (isCircleMomentMap_weightedSphereMomentMap 1)
  smul_eq g x := by ext j; exact (isCircleMomentMap_weightedSphereMomentMap 1).smul_eq (g 0) x

/-- **Positive-dimensional compact base case ($S^2$, $k = 1$) of Atiyah–Guillemin–Sternberg
convexity** (proved unconditionally under standard Lean axioms): on `Symplectic.SymplecticSphere2`
the fixed-point moment image is the two-element set $\{-2\pi, 2\pi\}$, the moment image equals its
convex hull $[-2\pi, 2\pi]$, and every moment fiber (empty, pole singleton, or latitude circle) is
preconnected. -/
theorem atiyah_guillemin_sternberg_convexity_symplecticSphere2 :
    ((MulAction.fixedPoints (Fin 1 → Circle) SymplecticSphere2).image
        symplecticSphere2MomentMap).Finite ∧
      Set.range symplecticSphere2MomentMap =
        convexHull ℝ ((MulAction.fixedPoints (Fin 1 → Circle) SymplecticSphere2).image
          symplecticSphere2MomentMap) ∧
      ∀ c : Fin 1 → ℝ, IsPreconnected (symplecticSphere2MomentMap ⁻¹' {c}) := by
  let Np : SymplecticSphere2 := weightedSphereNorth 1
  let Sp : SymplecticSphere2 := weightedSphereSouth 1
  have hfix : MulAction.fixedPoints (Fin 1 → Circle) SymplecticSphere2 = {Np, Sp} := by
    have hS1 := fixedPoints_weightedSphere_eq (a := 1) one_ne_zero
    ext x
    rw [mem_fixedPoints_torus_iff_forall_coordCircle]
    have hiff : (∀ (j : Fin 1) (g : Circle), coordCircleIncl 1 j g • x = x) ↔
        x ∈ MulAction.fixedPoints Circle (WeightedSphere 1) := by
      refine ⟨fun h g ↦ ?_, fun hx j g ↦ ?_⟩
      · have h0 : (coordCircleIncl 1 0 g 0 : Circle) • x = x := h 0 g
        rwa [coordCircleIncl_apply_same] at h0
      · fin_cases j
        change (coordCircleIncl 1 0 g 0 : Circle) • x = x
        rw [coordCircleIncl_apply_same]; exact hx g
    rw [hiff, hS1]; rfl
  let vN : Fin 1 → ℝ := fun _ ↦ -(2 * Real.pi)
  let vS : Fin 1 → ℝ := fun _ ↦ 2 * Real.pi
  have hμN : symplecticSphere2MomentMap Np = vN := by
    ext j; rw [symplecticSphere2MomentMap_def]; simp [Np, vN]
  have hμS : symplecticSphere2MomentMap Sp = vS := by
    ext j; rw [symplecticSphere2MomentMap_def]; simp [Sp, vS]
  have himg : (MulAction.fixedPoints (Fin 1 → Circle) SymplecticSphere2).image
      symplecticSphere2MomentMap = {vN, vS} := by rw [hfix, image_pair, hμN, hμS]
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hsphere_norm : ∀ x : SymplecticSphere2,
      (((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
        (((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 +
        (((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = 1 := fun x ↦ by
    have hx : ‖((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp (x : WeightedSphere 1).2, one_pow]
    simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      add_assoc] using hx
  have hmk_sphere : ∀ a b z : ℝ, a ^ 2 + b ^ 2 + z ^ 2 = 1 →
      ∃ x : SymplecticSphere2,
        ((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3)) 0 = a ∧
          ((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3)) 1 = b ∧
          ((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3)) 2 = z := fun a b z hsq ↦ by
    refine ⟨⟨toLp 2 ![a, b, z], ?_⟩, rfl, rfl, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    have hnorm : ‖toLp 2 (![a, b, z] : Fin 3 → ℝ)‖ ^ 2 = 1 ^ 2 := by
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, add_assoc] using hsq
    nlinarith [norm_nonneg (toLp 2 (![a, b, z] : Fin 3 → ℝ))]
  refine ⟨by rw [himg]; exact (finite_singleton vS).insert vN, ?_, fun c ↦ ?_⟩
  · rw [himg]
    have hIcc_conv : Convex ℝ {w : Fin 1 → ℝ | -(2 * Real.pi) ≤ w 0 ∧ w 0 ≤ 2 * Real.pi} := by
      intro u hu w hw a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hw ⊢
      exact ⟨by nlinarith, by nlinarith⟩
    apply Subset.antisymm
    · rintro w ⟨x, rfl⟩
      have hx_norm := hsphere_norm x
      set z := ((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3)) 2
      have hz_sq : z ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3)) 0),
          sq_nonneg (((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3)) 1)]
      have hz_le : -1 ≤ z ∧ z ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      let t : ℝ := (1 - z) / 2
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
      have hcomb : symplecticSphere2MomentMap x = (1 - t) • vN + t • vS := by
        ext j; fin_cases j
        simp only [symplecticSphere2MomentMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          vN, vS, t]
        change -(2 * Real.pi) * z =
          (1 - (1 - z) / 2) * -(2 * Real.pi) + (1 - z) / 2 * (2 * Real.pi)
        ring
      rw [hcomb]
      exact convex_convexHull ℝ {vN, vS}
        (subset_convexHull ℝ {vN, vS} (mem_insert vN {vS}))
        (subset_convexHull ℝ {vN, vS} (mem_insert_of_mem vN (mem_singleton vS)))
        ht1 ht0 (sub_add_cancel 1 t)
    · have hsub : {vN, vS} ⊆ {w : Fin 1 → ℝ | -(2 * Real.pi) ≤ w 0 ∧ w 0 ≤ 2 * Real.pi} := by
        rintro w (rfl | rfl) <;> simp [vN, vS, le_of_lt hpi_pos]
      refine Subset.trans (convexHull_min hsub hIcc_conv) fun w hw ↦ ?_
      let z : ℝ := -w 0 / (2 * Real.pi)
      have hz_abs : z ^ 2 ≤ 1 := by
        have hz1 : -1 ≤ z := by rw [le_div_iff₀ hpi_pos]; linarith [hw.2]
        have hz2 : z ≤ 1 := by rw [div_le_iff₀ hpi_pos]; linarith [hw.1]
        nlinarith
      let r : ℝ := Real.sqrt (1 - z ^ 2)
      have hr_sq : r ^ 2 + 0 ^ 2 + z ^ 2 = 1 := by
        dsimp [r]; rw [Real.sq_sqrt (by linarith)]; ring
      obtain ⟨x, _, _, hxz⟩ := hmk_sphere r 0 z hr_sq
      refine ⟨x, ?_⟩
      ext j; fin_cases j
      rw [symplecticSphere2MomentMap_apply, hxz]; dsimp [z]; field_simp [hpi_pos.ne']
  · let z : ℝ := -c 0 / (2 * Real.pi)
    by_cases hz : 1 < z ^ 2
    · convert isPreconnected_empty
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hxc
      have hc0 : symplecticSphere2MomentMap x 0 = c 0 := congrFun hxc 0
      rw [symplecticSphere2MomentMap_apply] at hc0
      have hx2 : ((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3)) 2 = z := by
        dsimp [z]; field_simp [hpi_pos.ne']; linarith
      have hnorm := hsphere_norm x; rw [hx2] at hnorm
      nlinarith [sq_nonneg (((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3)) 0),
        sq_nonneg (((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3)) 1)]
    · push Not at hz
      let r : ℝ := Real.sqrt (1 - z ^ 2)
      have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
      have hr_sq : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by linarith)
      let γ_amb : ℝ → EuclideanSpace ℝ (Fin 3) :=
        fun θ ↦ toLp 2 ![r * Real.cos θ, r * Real.sin θ, z]
      have hγ_mem : ∀ θ : ℝ, γ_amb θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
        fun θ ↦ by
          rw [mem_sphere_zero_iff_norm]
          have hsq : ‖γ_amb θ‖ ^ 2 = 1 ^ 2 := by
            simp only [γ_amb, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs,
              sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
            have h2 : (![r * Real.cos θ, r * Real.sin θ, z] : Fin 3 → ℝ) 2 = z := rfl
            rw [h2]; linear_combination hr_sq + r ^ 2 * Real.cos_sq_add_sin_sq θ
          nlinarith [norm_nonneg (γ_amb θ)]
      let γ : ℝ → SymplecticSphere2 := fun θ ↦ ⟨γ_amb θ, hγ_mem θ⟩
      have hγ_cont : Continuous γ := by
        refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
          hγ_mem
        fin_cases i
        · exact continuous_const.mul Real.continuous_cos
        · exact continuous_const.mul Real.continuous_sin
        · exact continuous_const
      have hpre_eq : symplecticSphere2MomentMap ⁻¹' {c} = γ '' univ := by
        ext x; simp only [mem_preimage, mem_singleton_iff, image_univ, mem_range]
        refine ⟨fun hxc ↦ ?_, ?_⟩
        · have hc0 : symplecticSphere2MomentMap x 0 = c 0 := congrFun hxc 0
          rw [symplecticSphere2MomentMap_apply] at hc0
          have hx2 : ((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3)) 2 = z := by
            dsimp [z]; field_simp [hpi_pos.ne']; linarith
          set x0 := ((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3)) 0
          set x1 := ((x : WeightedSphere 1).1 : EuclideanSpace ℝ (Fin 3)) 1
          have hxy : x0 ^ 2 + x1 ^ 2 = r ^ 2 := by
            have hnorm := hsphere_norm x; rw [hx2] at hnorm; linarith
          rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
          · have hx0 : x0 = 0 := by nlinarith
            have hx1 : x1 = 0 := by nlinarith
            refine ⟨0, Subtype.ext ?_⟩
            ext i; fin_cases i
            · simp only [γ, γ_amb, ← hr0, zero_mul]; exact hx0.symm
            · simp only [γ, γ_amb, ← hr0, zero_mul]; exact hx1.symm
            · exact hx2.symm
          · let w : ℂ := ⟨x0 / r, x1 / r⟩
            have hw_ne : w ≠ 0 := fun hw0 ↦ by
              have hre : x0 / r = 0 := by simpa [w] using congrArg Complex.re hw0
              have him : x1 / r = 0 := by simpa [w] using congrArg Complex.im hw0
              have hx0 : x0 = 0 := (div_eq_zero_iff.mp hre).resolve_right hr_pos.ne'
              have hx1 : x1 = 0 := (div_eq_zero_iff.mp him).resolve_right hr_pos.ne'
              nlinarith
            have hw_norm : ‖w‖ = 1 := by
              have hnsq : ‖w‖ ^ 2 = 1 ^ 2 := by
                rw [Complex.sq_norm, Complex.normSq_mk]; field_simp [hr_pos.ne']; linarith
              nlinarith [norm_nonneg w]
            refine ⟨Complex.arg w, Subtype.ext ?_⟩
            ext i; fin_cases i
            · change r * Real.cos (Complex.arg w) = x0
              rw [Complex.cos_arg hw_ne, hw_norm, div_one]; exact mul_div_cancel₀ x0 hr_pos.ne'
            · change r * Real.sin (Complex.arg w) = x1
              rw [Complex.sin_arg, hw_norm, div_one]; exact mul_div_cancel₀ x1 hr_pos.ne'
            · exact hx2.symm
        · rintro ⟨θ, rfl⟩
          ext j; fin_cases j
          rw [symplecticSphere2MomentMap_apply]; change -(2 * Real.pi) * z = c 0
          dsimp [z]; field_simp [hpi_pos.ne']
      rw [hpre_eq]; exact isPreconnected_univ.image γ hγ_cont.continuousOn

/-! ### 3. Delzant Moment Polytopes and Standard Simplex Specialization -/

section DelzantPolyhedronVertices

variable {ι N V : Type*} [Finite ι] [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Every facet polyhedron cut out by finitely many facet inequalities in `StrongDual ℝ V` has
finitely many extreme points (vertices), injected into `Set ι` by their active facet sets. -/
theorem finite_extremePoints_facetPolyhedron
    (i : N →+ V) (u : ι → N) (c : ι → ℝ) :
    ((Toric.facetPolyhedron i u c).extremePoints ℝ).Finite := by
  have hinj : Set.InjOn (activeSet (Toric.facetPairing i u) c)
      ((Toric.facetPolyhedron i u c).extremePoints ℝ) := fun x hx y _ hxy ↦ by
    have hx' := (Toric.mem_extremePoints_facetPolyhedron_iff.mp hx).2 (x - y) fun j hj ↦ by
      have hjy : j ∈ activeSet (Toric.facetPairing i u) c y := hxy ▸ hj
      rw [mem_activeSet, Toric.facetPairing_apply] at hj hjy; simp [hj, hjy]
    exact sub_eq_zero.mp hx'
  exact Set.Finite.of_injOn (mapsTo_univ _ _) hinj finite_univ

/-- A bounded facet polyhedron in finite-dimensional `StrongDual ℝ V` equals the convex hull of
its finitely many extreme points. -/
theorem facetPolyhedron_eq_convexHull_extremePoints
    {i : N →+ V} {u : ι → N} {c : ι → ℝ}
    (hb : Bornology.IsBounded (Toric.facetPolyhedron i u c)) :
    Toric.facetPolyhedron i u c =
      convexHull ℝ ((Toric.facetPolyhedron i u c).extremePoints ℝ) := by
  have hcomp := Metric.isCompact_of_isClosed_isBounded Toric.isClosed_facetPolyhedron hb
  have hcomp_hull := (finite_extremePoints_facetPolyhedron i u c).isCompact_convexHull ℝ
  exact (closure_convexHull_extremePoints hcomp Toric.convex_facetPolyhedron).symm.trans
    hcomp_hull.isClosed.closure_eq

end DelzantPolyhedronVertices

section DelzantPolytopeBridge

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Delzant quotient moment-polytope bridge** (proved under standard Lean axioms). For an
integral lattice $i \colon N \to V$, bounded facet polyhedron $\Delta$, and spanning real normals,
the Delzant symplectic quotient `Toric.DelzantQuotient i u c` is compact and Hausdorff, and the
image of its reduced moment map equals $\Delta$, is compact and convex, and coincides with the
convex hull of the finitely many vertices of $\Delta$. -/
theorem delzantQuotient_momentPolytope_bridge
    {i : N →+ V} (hi : Toric.IsIntegralLattice i) {u : ι → N} {c : ι → ℝ}
    (hb : Bornology.IsBounded (Toric.facetPolyhedron i u c))
    (hβ : Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j))) :
    CompactSpace (Toric.DelzantQuotient i u c) ∧
      T2Space (Toric.DelzantQuotient i u c) ∧
      Set.range (Toric.DelzantQuotient.reducedMomentMap hβ (c := c)) =
        Toric.facetPolyhedron i u c ∧
      IsCompact (Set.range (Toric.DelzantQuotient.reducedMomentMap hβ (c := c))) ∧
      Convex ℝ (Set.range (Toric.DelzantQuotient.reducedMomentMap hβ (c := c))) ∧
      Set.range (Toric.DelzantQuotient.reducedMomentMap hβ (c := c)) =
        convexHull ℝ ((Toric.facetPolyhedron i u c).extremePoints ℝ) := by
  have hcompQ : CompactSpace (Toric.DelzantQuotient i u c) :=
    Toric.compactSpace_delzantQuotient hb
  have ht2Q : T2Space (Toric.DelzantQuotient i u c) := hi.t2Space_delzantQuotient
  have hrange := Toric.DelzantQuotient.range_reducedMomentMap hβ (c := c)
  refine ⟨hcompQ, ht2Q, hrange, ?_, hrange ▸ Toric.convex_facetPolyhedron,
    hrange.trans (facetPolyhedron_eq_convexHull_extremePoints hb)⟩
  exact isCompact_range (Toric.DelzantQuotient.continuous_reducedMomentMap hβ)

/-- **Moment-polytope convexity and vertex hull for smooth Delzant data** (proved under standard
Lean axioms). Every Delzant polytope `Toric.IsDelzant i u c` over an integral lattice has spanning
real normals and compact Hausdorff `Toric.DelzantQuotient i u c` whose reduced moment map has
compact convex range equal to the convex hull of the vertices of $\Delta$. -/
theorem isDelzant_momentPolytope_bridge
    {i : N →+ V} (hi : Toric.IsIntegralLattice i) {u : ι → N} {c : ι → ℝ}
    (hΔ : Toric.IsDelzant i u c) :
    let hβ := Toric.surjective_linearCombination_real hi.span_range_eq_top
      hΔ.surjective_linearCombination
    CompactSpace (Toric.DelzantQuotient i u c) ∧
      T2Space (Toric.DelzantQuotient i u c) ∧
      Set.range (Toric.DelzantQuotient.reducedMomentMap hβ (c := c)) =
        Toric.facetPolyhedron i u c ∧
      IsCompact (Set.range (Toric.DelzantQuotient.reducedMomentMap hβ (c := c))) ∧
      Convex ℝ (Set.range (Toric.DelzantQuotient.reducedMomentMap hβ (c := c))) ∧
      Set.range (Toric.DelzantQuotient.reducedMomentMap hβ (c := c)) =
        convexHull ℝ ((Toric.facetPolyhedron i u c).extremePoints ℝ) :=
  delzantQuotient_momentPolytope_bridge hi hΔ.isBounded _

end DelzantPolytopeBridge

/-- The standard coordinate inclusion $\mathbb{Z}^\kappa \hookrightarrow \mathbb{R}^\kappa$ is an
integral lattice. -/
theorem isIntegralLattice_intCast_compLeft (κ : Type*) [Finite κ] :
    Toric.IsIntegralLattice ((Int.castAddHom ℝ).compLeft κ) := by
  classical
  let _ := Fintype.ofFinite κ
  refine Toric.isIntegralLattice_of_basis (Pi.basisFun ℤ κ) (Pi.basisFun ℝ κ) fun k ↦ ?_
  ext m; simp [Pi.basisFun_apply, Pi.single_apply]

/-- **Standard Delzant simplex specialization** (moment polytope of $\mathbb{CP}^{\#\kappa}$,
proved under standard Lean axioms). For nonempty finite $\kappa$ and $a > 0$, the Delzant quotient
of the standard simplex of size $a$ is compact Hausdorff, and its reduced moment map has compact
convex image equal both to $\{x \in (\mathbb{R}^\kappa)^* \mid (\forall k,\, 0 \le x(e_k)) \land
\sum_k x(e_k) \le a\}$ and to
$\mathrm{conv}(\{0\} \cup \{a\,\mathrm{proj}_k \mid k \in \kappa\})$. -/
theorem delzantQuotient_simplex_momentPolytope
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] {a : ℝ} (ha : 0 < a) :
    let i_κ := (Int.castAddHom ℝ).compLeft κ
    let hΔ := Toric.isDelzant_simplex (κ := κ) ha
    let hβ := Toric.surjective_linearCombination_real
      (isIntegralLattice_intCast_compLeft κ).span_range_eq_top hΔ.surjective_linearCombination
    CompactSpace (Toric.DelzantQuotient i_κ (Toric.simplexNormal κ) (Toric.simplexSupport a)) ∧
      T2Space (Toric.DelzantQuotient i_κ (Toric.simplexNormal κ) (Toric.simplexSupport a)) ∧
      IsCompact (Set.range (Toric.DelzantQuotient.reducedMomentMap hβ
        (c := Toric.simplexSupport a))) ∧
      Convex ℝ (Set.range (Toric.DelzantQuotient.reducedMomentMap hβ
        (c := Toric.simplexSupport a))) ∧
      Set.range (Toric.DelzantQuotient.reducedMomentMap hβ (c := Toric.simplexSupport a)) =
        {x : StrongDual ℝ (κ → ℝ) |
          (∀ k, 0 ≤ x (Pi.single k 1)) ∧ ∑ k, x (Pi.single k 1) ≤ a} ∧
      Set.range (Toric.DelzantQuotient.reducedMomentMap hβ (c := Toric.simplexSupport a)) =
        convexHull ℝ (insert 0 (Set.range fun k : κ ↦ a • ContinuousLinearMap.proj k)) := by
  intro i_κ hΔ hβ
  obtain ⟨hcompQ, ht2Q, hrange, hcompR, hconvR, hhull⟩ :=
    isDelzant_momentPolytope_bridge (isIntegralLattice_intCast_compLeft κ) hΔ
  have hsimp_set : Toric.facetPolyhedron i_κ (Toric.simplexNormal κ) (Toric.simplexSupport a) =
      {x : StrongDual ℝ (κ → ℝ) |
        (∀ k, 0 ≤ x (Pi.single k 1)) ∧ ∑ k, x (Pi.single k 1) ≤ a} := by
    ext x; exact Toric.mem_facetPolyhedron_simplex_iff
  have hext_set : (Toric.facetPolyhedron i_κ (Toric.simplexNormal κ)
      (Toric.simplexSupport a)).extremePoints ℝ =
      insert 0 (Set.range fun k : κ ↦ a • ContinuousLinearMap.proj k) := by
    ext x; rw [Toric.mem_extremePoints_facetPolyhedron_simplex_iff ha]; simp [eq_comm]
  exact ⟨hcompQ, ht2Q, hcompR, hconvR, hrange.trans hsimp_set,
    hhull.trans (congrArg (convexHull ℝ) hext_set)⟩

/-! ### 4. Noncompact Harmonic-Oscillator Sharpness Counterexample -/

section HarmonicOscillatorSharpness

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The noncompact symplectic plane $\mathbb{R} \times \mathbb{R}$ equipped with the clockwise
harmonic-oscillator rotation action $(u, (q, p)) \mapsto (\mathrm{Re}(u) q + \mathrm{Im}(u) p,\;
-\mathrm{Im}(u) q + \mathrm{Re}(u) p)$. -/
@[expose]
def HarmonicOscillatorPlane : Type := ℝ × ℝ

/-- Normed additive commutative group structure on `Symplectic.HarmonicOscillatorPlane`. -/
instance instNormedAddCommGroupHarmonicOscillatorPlane :
    NormedAddCommGroup HarmonicOscillatorPlane := inferInstanceAs (NormedAddCommGroup (ℝ × ℝ))

/-- Real normed vector space structure on `Symplectic.HarmonicOscillatorPlane`. -/
instance instNormedSpaceHarmonicOscillatorPlane :
    NormedSpace ℝ HarmonicOscillatorPlane := inferInstanceAs (NormedSpace ℝ (ℝ × ℝ))

/-- Finite-dimensionality of `Symplectic.HarmonicOscillatorPlane` over $\mathbb{R}$. -/
instance instFiniteDimensionalHarmonicOscillatorPlane :
    FiniteDimensional ℝ HarmonicOscillatorPlane := inferInstanceAs (Module.Finite ℝ (ℝ × ℝ))

/-- The origin $(0, 0)$ of `Symplectic.HarmonicOscillatorPlane`. -/
@[expose]
def harmonicOscillatorOrigin : HarmonicOscillatorPlane := (0 : HarmonicOscillatorPlane)

private def hoFstCLM : HarmonicOscillatorPlane →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : HarmonicOscillatorPlane ↦ (x : ℝ × ℝ).1
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
private theorem hoFstCLM_apply (x : HarmonicOscillatorPlane) : hoFstCLM x = (x : ℝ × ℝ).1 := rfl

private def hoSndCLM : HarmonicOscillatorPlane →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : HarmonicOscillatorPlane ↦ (x : ℝ × ℝ).2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
private theorem hoSndCLM_apply (x : HarmonicOscillatorPlane) : hoSndCLM x = (x : ℝ × ℝ).2 := rfl

private def hoFromProdCLM : (ℝ × ℝ) →L[ℝ] HarmonicOscillatorPlane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : ℝ × ℝ ↦ (x : HarmonicOscillatorPlane)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
private theorem hoFromProdCLM_apply (x : ℝ × ℝ) :
    hoFromProdCLM x = (x : HarmonicOscillatorPlane) := rfl

/-- Clockwise harmonic-oscillator `Circle`-action on `Symplectic.HarmonicOscillatorPlane`. -/
instance instMulActionCircleHarmonicOscillatorPlane :
    MulAction Circle HarmonicOscillatorPlane where
  smul u x :=
    (((u : ℂ).re * (x : ℝ × ℝ).1 + (u : ℂ).im * (x : ℝ × ℝ).2,
      -(u : ℂ).im * (x : ℝ × ℝ).1 + (u : ℂ).re * (x : ℝ × ℝ).2) : ℝ × ℝ)
  one_smul x := by
    change (((1 : ℂ).re * (x : ℝ × ℝ).1 + (1 : ℂ).im * (x : ℝ × ℝ).2,
      -(1 : ℂ).im * (x : ℝ × ℝ).1 + (1 : ℂ).re * (x : ℝ × ℝ).2) : ℝ × ℝ) = (x : ℝ × ℝ)
    ext <;> simp
  mul_smul u v x := by
    change ((((u * v : Circle) : ℂ).re * (x : ℝ × ℝ).1 +
        ((u * v : Circle) : ℂ).im * (x : ℝ × ℝ).2,
      -((u * v : Circle) : ℂ).im * (x : ℝ × ℝ).1 +
        ((u * v : Circle) : ℂ).re * (x : ℝ × ℝ).2) : ℝ × ℝ) =
      (((u : ℂ).re * ((v : ℂ).re * (x : ℝ × ℝ).1 + (v : ℂ).im * (x : ℝ × ℝ).2) +
          (u : ℂ).im * (-(v : ℂ).im * (x : ℝ × ℝ).1 + (v : ℂ).re * (x : ℝ × ℝ).2),
        -(u : ℂ).im * ((v : ℂ).re * (x : ℝ × ℝ).1 + (v : ℂ).im * (x : ℝ × ℝ).2) +
          (u : ℂ).re * (-(v : ℂ).im * (x : ℝ × ℝ).1 + (v : ℂ).re * (x : ℝ × ℝ).2)) : ℝ × ℝ)
    simp only [Circle.coe_mul, Complex.mul_re, Complex.mul_im]; ext <;> dsimp <;> ring

/-- Joint smoothness ($C^\infty$) of the `Circle`-action on
`Symplectic.HarmonicOscillatorPlane`. -/
instance instContMDiffSMulCircleHarmonicOscillatorPlane :
    ContMDiffSMul (𝓡 1) 𝓘(ℝ, HarmonicOscillatorPlane) ∞ Circle HarmonicOscillatorPlane where
  contMDiff_smul := by
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    have hcoe : ContMDiff ((𝓡 1).prod 𝓘(ℝ, HarmonicOscillatorPlane)) 𝓘(ℝ, ℂ) ∞
        (fun p : Circle × HarmonicOscillatorPlane ↦ (p.1 : ℂ)) :=
      (contMDiff_coe_sphere (n := 1) (E := ℂ)).comp contMDiff_fst
    have hre := Complex.reCLM.contDiff.contMDiff.comp hcoe
    have him := Complex.imCLM.contDiff.contMDiff.comp hcoe
    have hsnd : ContMDiff ((𝓡 1).prod 𝓘(ℝ, HarmonicOscillatorPlane))
        𝓘(ℝ, HarmonicOscillatorPlane) ∞
        (fun p : Circle × HarmonicOscillatorPlane ↦ p.2) := contMDiff_snd
    have hq := hoFstCLM.contDiff.contMDiff.comp hsnd
    have hp := hoSndCLM.contDiff.contMDiff.comp hsnd
    refine ContMDiff.congr (hoFromProdCLM.contDiff.contMDiff.comp
      (((hre.mul hq).add (him.mul hp)).prodMk_space ((him.neg.mul hq).add (hre.mul hp))))
      fun p ↦ by simp only [Function.comp_apply, hoFromProdCLM_apply]; rfl

/-- The $1$-torus `(Fin 1 → Circle)` rotation action on `Symplectic.HarmonicOscillatorPlane`. -/
instance instMulActionTorusHarmonicOscillatorPlane :
    MulAction (Fin 1 → Circle) HarmonicOscillatorPlane where
  smul g x := (g 0 : Circle) • x
  one_smul x := one_smul Circle x
  mul_smul g h x := mul_smul (g 0) (h 0) x

private def harmonicOscillatorLinearForm : SymplecticForm HarmonicOscillatorPlane :=
  let B : LinearMap.BilinForm ℝ HarmonicOscillatorPlane := LinearMap.mk₂ ℝ
    (fun u w ↦ hoFstCLM u * hoSndCLM w - hoSndCLM u * hoFstCLM w)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
  have hAlt : B.IsAlt := fun u ↦ by
    simp only [B, LinearMap.mk₂_apply, hoFstCLM_apply, hoSndCLM_apply]; ring
  { toBilinForm := B
    isAlt := hAlt
    nondegenerate := hAlt.isRefl.nondegenerate_iff_separatingLeft.mpr fun u hu ↦ by
      have h1 : (u : ℝ × ℝ).1 = 0 := by
        have h := hu (hoFromProdCLM (0, 1))
        dsimp only [B] at h; rw [LinearMap.mk₂_apply] at h
        change (u : ℝ × ℝ).1 * 1 - (u : ℝ × ℝ).2 * 0 = 0 at h
        linarith
      have h2 : (u : ℝ × ℝ).2 = 0 := by
        have h := hu (hoFromProdCLM (1, 0))
        dsimp only [B] at h; rw [LinearMap.mk₂_apply] at h
        change (u : ℝ × ℝ).1 * 0 - (u : ℝ × ℝ).2 * 1 = 0 at h
        linarith
      change (u : ℝ × ℝ) = (0, 0); exact Prod.ext h1 h2 }

/-- Standard symplectic two-form $dq \wedge dp$ on `Symplectic.HarmonicOscillatorPlane`. -/
def harmonicOscillatorForm :
    SmoothTwoForm 𝓘(ℝ, HarmonicOscillatorPlane) HarmonicOscillatorPlane :=
  harmonicOscillatorLinearForm.constSmooth

/-- `Symplectic.harmonicOscillatorForm` is symplectic. -/
theorem isSymplectic_harmonicOscillatorForm : harmonicOscillatorForm.IsSymplectic :=
  harmonicOscillatorLinearForm.isSymplectic_constSmooth

/-- The harmonic-oscillator circle moment map $\mu(q, p) = -\pi (q^2 + p^2)$ on
`Symplectic.HarmonicOscillatorPlane`. -/
def harmonicOscillatorCircleMomentMap (x : HarmonicOscillatorPlane) : ℝ :=
  -Real.pi * ((x : ℝ × ℝ).1 ^ 2 + (x : ℝ × ℝ).2 ^ 2)

/-- Definitional formula for `Symplectic.harmonicOscillatorCircleMomentMap`. -/
theorem harmonicOscillatorCircleMomentMap_def :
    harmonicOscillatorCircleMomentMap =
      fun x : HarmonicOscillatorPlane ↦ -Real.pi * ((x : ℝ × ℝ).1 ^ 2 + (x : ℝ × ℝ).2 ^ 2) := by
  rfl

/-- Pointwise evaluation of `Symplectic.harmonicOscillatorCircleMomentMap`. -/
@[simp, grind =]
theorem harmonicOscillatorCircleMomentMap_apply (x : HarmonicOscillatorPlane) :
    harmonicOscillatorCircleMomentMap x =
      -Real.pi * ((x : ℝ × ℝ).1 ^ 2 + (x : ℝ × ℝ).2 ^ 2) := by rfl

/-- `Symplectic.harmonicOscillatorCircleMomentMap` ($\mu(q, p) = -\pi(q^2 + p^2)$) is a genuine
Hamiltonian `Circle` moment map for $dq \wedge dp$ on `Symplectic.HarmonicOscillatorPlane`. -/
theorem isCircleMomentMap_harmonicOscillatorCircleMomentMap :
    IsCircleMomentMap 𝓘(ℝ, HarmonicOscillatorPlane) harmonicOscillatorForm
      harmonicOscillatorCircleMomentMap where
  contMDiff := by
    have hfn : harmonicOscillatorCircleMomentMap =
        fun x : HarmonicOscillatorPlane ↦ -Real.pi * (hoFstCLM x ^ 2 + hoSndCLM x ^ 2) := by
      funext x; simp [harmonicOscillatorCircleMomentMap]
    rw [hfn]
    exact (contDiff_const.mul ((hoFstCLM.contDiff.pow 2).add (hoSndCLM.contDiff.pow 2))).contMDiff
  isHamiltonianVectorField_neg := by
    have : ContMDiffSMul (𝓡 1) 𝓘(ℝ, HarmonicOscillatorPlane) 1 Circle HarmonicOscillatorPlane :=
      ContMDiffSMul.of_le (M := HarmonicOscillatorPlane) ENat.LEInfty.out
    rw [SmoothTwoForm.isHamiltonianVectorField_iff]; intro x v
    let q : ℝ := hoFstCLM x
    let p : ℝ := hoSndCLM x
    let X := circleIntegralVectorField 𝓘(ℝ, HarmonicOscillatorPlane) HarmonicOscillatorPlane
    let γ : ℝ → HarmonicOscillatorPlane :=
      fun t ↦ mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circleIntegralGenerator) • x
    have hγ0 : γ 0 = x := by dsimp only [γ]; rw [zero_smul, mulInvariantExp_zero, one_smul]
    have hcurve0 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, HarmonicOscillatorPlane) γ 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ 0))) :=
      isMIntegralCurve_mulInvariantExp_smul_smul (I := 𝓡 1)
        (I' := 𝓘(ℝ, HarmonicOscillatorPlane)) circleIntegralGenerator x 0
    have hX_proj : ∀ L : HarmonicOscillatorPlane →L[ℝ] ℝ,
        HasDerivAt (L ∘ γ) (L (NormedSpace.fromTangentSpace x (X x))) 0 := fun L ↦ by
      have hm := TauCeti.Manifold.hasDerivAt_comp_curve
        ((L.contDiff (n := ∞)).contMDiff.mdifferentiableAt (x := γ 0) (by simp)) hcurve0
      rw [hγ0] at hm
      refine hm.congr_deriv ?_
      rw [TauCeti.mvfderiv_eq_fderiv_apply, L.fderiv,
        NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x (X x)]
    let freq : ℝ := 2 * Real.pi
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (freq * t)) 0 0 := by
      have h : HasDerivAt (fun t : ℝ ↦ Real.cos (freq * t))
          (-Real.sin (freq * 0) * (freq * 1)) 0 :=
        (Real.hasDerivAt_cos (freq * 0)).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul freq)
      simpa using h
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (freq * t)) freq 0 := by
      have h : HasDerivAt (fun t : ℝ ↦ Real.sin (freq * t))
          (Real.cos (freq * 0) * (freq * 1)) 0 :=
        (Real.hasDerivAt_sin (freq * 0)).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul freq)
      simpa using h
    have hX_fst : hoFstCLM (NormedSpace.fromTangentSpace x (X x)) = 2 * Real.pi * p := by
      have hfn1 : hoFstCLM ∘ γ =
          fun t : ℝ ↦ Real.cos (freq * t) * q + Real.sin (freq * t) * p := by
        funext t; dsimp only [Function.comp_apply, γ, freq]
        rw [mulInvariantExp_circleIntegralGenerator]
        change (Circle.exp (2 * Real.pi * t) : ℂ).re * q +
          (Circle.exp (2 * Real.pi * t) : ℂ).im * p = _
        simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have hd2 := (hcos.mul_const q).fun_add (hsin.mul_const p)
      rw [← hfn1] at hd2
      have heq := (hX_proj hoFstCLM).unique hd2
      dsimp only [freq] at heq; linarith
    have hX_snd : hoSndCLM (NormedSpace.fromTangentSpace x (X x)) = -(2 * Real.pi * q) := by
      have hfn2 : hoSndCLM ∘ γ =
          fun t : ℝ ↦ -Real.sin (freq * t) * q + Real.cos (freq * t) * p := by
        funext t; dsimp only [Function.comp_apply, γ, freq]
        rw [mulInvariantExp_circleIntegralGenerator]
        change -(Circle.exp (2 * Real.pi * t) : ℂ).im * q +
          (Circle.exp (2 * Real.pi * t) : ℂ).re * p = _
        simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have hd2 := (hsin.fun_neg.mul_const q).fun_add (hcos.mul_const p)
      rw [← hfn2] at hd2
      have heq := (hX_proj hoSndCLM).unique hd2
      dsimp only [freq] at heq; linarith
    have hdneg : HasFDerivAt (-harmonicOscillatorCircleMomentMap)
        ((2 * Real.pi * q) • hoFstCLM + (2 * Real.pi * p) • hoSndCLM) x := by
      have hfn : (-harmonicOscillatorCircleMomentMap) =
          fun y : HarmonicOscillatorPlane ↦ Real.pi * (hoFstCLM y ^ 2 + hoSndCLM y ^ 2) := by
        funext y
        simp only [Pi.neg_apply, harmonicOscillatorCircleMomentMap_apply,
          hoFstCLM_apply, hoSndCLM_apply]; ring
      rw [hfn]
      refine ((((hoFstCLM.hasFDerivAt (x := x)).pow 2).add
        ((hoSndCLM.hasFDerivAt (x := x)).pow 2)).const_mul Real.pi).congr_fderiv ?_
      ext w
      simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one, q, p]; ring
    change SmoothBundleForm.eval₂ harmonicOscillatorLinearForm.constSmooth x (X x) v =
      mvfderiv 𝓘(ℝ, HarmonicOscillatorPlane) (-harmonicOscillatorCircleMomentMap) x v
    rw [harmonicOscillatorLinearForm.fromTangentSpace_constSmooth_apply,
      mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hdneg.fderiv]
    change harmonicOscillatorLinearForm.toBilinForm (NormedSpace.fromTangentSpace x (X x))
        (NormedSpace.fromTangentSpace x v) = _
    simp only [harmonicOscillatorLinearForm, LinearMap.mk₂_apply, add_apply, smul_apply,
      smul_eq_mul, hX_fst, hX_snd, q, p]; ring

/-- The $1$-torus moment map $x \mapsto (-\pi(q^2 + p^2))$ on
`Symplectic.HarmonicOscillatorPlane`. -/
def harmonicOscillatorTorusMomentMap (x : HarmonicOscillatorPlane) : Fin 1 → ℝ :=
  fun _ ↦ harmonicOscillatorCircleMomentMap x

/-- Definitional formula for `Symplectic.harmonicOscillatorTorusMomentMap`. -/
theorem harmonicOscillatorTorusMomentMap_def :
    harmonicOscillatorTorusMomentMap =
      fun (x : HarmonicOscillatorPlane) (_ : Fin 1) ↦
        harmonicOscillatorCircleMomentMap x := by rfl

/-- Pointwise evaluation of `Symplectic.harmonicOscillatorTorusMomentMap`. -/
@[simp, grind =]
theorem harmonicOscillatorTorusMomentMap_apply (x : HarmonicOscillatorPlane) (j : Fin 1) :
    harmonicOscillatorTorusMomentMap x j =
      -Real.pi * ((x : ℝ × ℝ).1 ^ 2 + (x : ℝ × ℝ).2 ^ 2) := by rfl

private theorem mulActionCircle_eq_coordCircleAction_ho :
    instMulActionCircleHarmonicOscillatorPlane =
      coordCircleAction 1 0 HarmonicOscillatorPlane := by
  ext g x; change g • x = (coordCircleIncl 1 0 g 0 : Circle) • x; simp

/-- `Symplectic.harmonicOscillatorTorusMomentMap` is a smooth $1$-torus moment map on
`Symplectic.HarmonicOscillatorPlane`. -/
theorem isTorusMomentMap_harmonicOscillatorTorusMomentMap :
    IsTorusMomentMap 𝓘(ℝ, HarmonicOscillatorPlane) harmonicOscillatorForm
      harmonicOscillatorTorusMomentMap where
  contMDiffSMul j := by
    fin_cases j
    exact contMDiffSMul_congr_action instMulActionCircleHarmonicOscillatorPlane
      (coordCircleAction 1 0 HarmonicOscillatorPlane) mulActionCircle_eq_coordCircleAction_ho
      instContMDiffSMulCircleHarmonicOscillatorPlane
  isCircleMomentMap j := by
    fin_cases j
    exact isCircleMomentMap_congr_action instMulActionCircleHarmonicOscillatorPlane
      (coordCircleAction 1 0 HarmonicOscillatorPlane) mulActionCircle_eq_coordCircleAction_ho
      instContMDiffSMulCircleHarmonicOscillatorPlane _
      isCircleMomentMap_harmonicOscillatorCircleMomentMap
  smul_eq g x := by
    ext j; exact isCircleMomentMap_harmonicOscillatorCircleMomentMap.smul_eq (g 0) x

/-- **Noncompact sharpness counterexample for Atiyah–Guillemin–Sternberg convexity** (proved under
standard Lean axioms). On the noncompact connected Hausdorff boundaryless symplectic plane
$(\mathbb{R}^2, dq \wedge dp)$ (`Symplectic.HarmonicOscillatorPlane`), the harmonic-oscillator
moment map $\mu(q, p) = -\pi(q^2 + p^2)$ has isolated fixed point $(0, 0)$ with
$\mathrm{conv}(\mu((\mathbb{R}^2)^{S^1})) = \{0\}$, whereas $\mathrm{range}(\mu) = (-\infty, 0]
\neq \{0\}$, so dropping `[CompactSpace M]` invalidates the Atiyah–Guillemin–Sternberg
convex-hull conclusion. -/
theorem harmonicOscillator_noncompact_sharpness :
    ¬ CompactSpace HarmonicOscillatorPlane ∧
      MulAction.fixedPoints Circle HarmonicOscillatorPlane = {harmonicOscillatorOrigin} ∧
      convexHull ℝ ((MulAction.fixedPoints Circle HarmonicOscillatorPlane).image
        harmonicOscillatorCircleMomentMap) = {0} ∧
      Set.range harmonicOscillatorCircleMomentMap = Set.Iic 0 ∧
      Set.range harmonicOscillatorCircleMomentMap ≠
        convexHull ℝ ((MulAction.fixedPoints Circle HarmonicOscillatorPlane).image
          harmonicOscillatorCircleMomentMap) ∧
      Set.range harmonicOscillatorTorusMomentMap ≠
        convexHull ℝ ((MulAction.fixedPoints (Fin 1 → Circle) HarmonicOscillatorPlane).image
          harmonicOscillatorTorusMomentMap) := by
  have hnot_comp : ¬ CompactSpace HarmonicOscillatorPlane := fun hcomp ↦ by
    have hsurj : Surjective hoFstCLM := fun r ↦ ⟨hoFromProdCLM (r, 0), rfl⟩
    have hcomp_R : IsCompact (Set.univ : Set ℝ) :=
      hsurj.range_eq ▸ isCompact_range hoFstCLM.continuous
    obtain ⟨r, hr⟩ := hcomp_R.isBounded.subset_closedBall 0
    have hmem := hr (mem_univ (|r| + 1))
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at hmem
    linarith [le_abs_self r]
  have hfix :
      MulAction.fixedPoints Circle HarmonicOscillatorPlane = {harmonicOscillatorOrigin} := by
    ext x; simp only [MulAction.mem_fixedPoints, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · let negOne : Circle := Circle.exp Real.pi
      have hneg1 : (((negOne : ℂ).re * (x : ℝ × ℝ).1 + (negOne : ℂ).im * (x : ℝ × ℝ).2,
          -(negOne : ℂ).im * (x : ℝ × ℝ).1 + (negOne : ℂ).re * (x : ℝ × ℝ).2) : ℝ × ℝ) =
          (x : ℝ × ℝ) := hx negOne
      have hre1 : (negOne : ℂ).re = -1 := by
        simp [negOne, Circle.coe_exp]
      have him1 : (negOne : ℂ).im = 0 := by
        simp [negOne, Circle.coe_exp]
      rw [hre1, him1] at hneg1
      have h1 : -1 * (x : ℝ × ℝ).1 + 0 * (x : ℝ × ℝ).2 = (x : ℝ × ℝ).1 :=
        congrArg Prod.fst hneg1
      have h2 : -0 * (x : ℝ × ℝ).1 + -1 * (x : ℝ × ℝ).2 = (x : ℝ × ℝ).2 :=
        congrArg Prod.snd hneg1
      change (x : ℝ × ℝ) = (0, 0); exact Prod.ext (by linarith) (by linarith)
    · rintro rfl g
      change ((g : ℂ).re * 0 + (g : ℂ).im * 0, -(g : ℂ).im * 0 + (g : ℂ).re * 0) = ((0 : ℝ), 0)
      ext <;> simp
  have hhull : convexHull ℝ ((MulAction.fixedPoints Circle HarmonicOscillatorPlane).image
      harmonicOscillatorCircleMomentMap) = {0} := by
    rw [hfix, image_singleton]
    have h0 : harmonicOscillatorCircleMomentMap harmonicOscillatorOrigin = 0 := by
      rw [harmonicOscillatorCircleMomentMap_apply]
      change -Real.pi * ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 0; ring
    rw [h0, convexHull_singleton]
  have hrange : Set.range harmonicOscillatorCircleMomentMap = Set.Iic 0 := by
    ext r; simp only [mem_range, mem_Iic]
    refine ⟨?_, fun hr ↦ ?_⟩
    · rintro ⟨x, rfl⟩
      rw [harmonicOscillatorCircleMomentMap_apply]
      have hsq : 0 ≤ (x : ℝ × ℝ).1 ^ 2 + (x : ℝ × ℝ).2 ^ 2 := by positivity
      nlinarith [Real.pi_pos]
    · have hnonneg : 0 ≤ -r / Real.pi := div_nonneg (neg_nonneg.mpr hr) Real.pi_pos.le
      refine ⟨hoFromProdCLM (Real.sqrt (-r / Real.pi), 0), ?_⟩
      rw [harmonicOscillatorCircleMomentMap_apply]
      change -Real.pi * (Real.sqrt (-r / Real.pi) ^ 2 + 0 ^ 2) = r
      rw [Real.sq_sqrt hnonneg]; field_simp [Real.pi_pos.ne']; ring
  have hne_circle : Set.range harmonicOscillatorCircleMomentMap ≠
      convexHull ℝ ((MulAction.fixedPoints Circle HarmonicOscillatorPlane).image
        harmonicOscillatorCircleMomentMap) := by
    rw [hrange, hhull]; intro heq
    have hmem : (-1 : ℝ) ∈ Set.Iic (0 : ℝ) := by norm_num
    rw [heq, mem_singleton_iff] at hmem; norm_num at hmem
  have hne_torus : Set.range harmonicOscillatorTorusMomentMap ≠
      convexHull ℝ ((MulAction.fixedPoints (Fin 1 → Circle) HarmonicOscillatorPlane).image
        harmonicOscillatorTorusMomentMap) := by
    have hfix_torus : MulAction.fixedPoints (Fin 1 → Circle) HarmonicOscillatorPlane =
        {harmonicOscillatorOrigin} := by
      ext x; rw [mem_fixedPoints_torus_iff_forall_coordCircle]
      have hiff : (∀ (j : Fin 1) (g : Circle), coordCircleIncl 1 j g • x = x) ↔
          x ∈ MulAction.fixedPoints Circle HarmonicOscillatorPlane := by
        refine ⟨fun h g ↦ ?_, fun hx j g ↦ ?_⟩
        · have h0 : (coordCircleIncl 1 0 g 0 : Circle) • x = x := h 0 g
          rwa [coordCircleIncl_apply_same] at h0
        · fin_cases j
          change (coordCircleIncl 1 0 g 0 : Circle) • x = x
          rw [coordCircleIncl_apply_same]; exact hx g
      rw [hiff, hfix]
    rw [hfix_torus, image_singleton]
    have h0 : harmonicOscillatorTorusMomentMap harmonicOscillatorOrigin = 0 := by
      ext j; rw [harmonicOscillatorTorusMomentMap_apply]
      change -Real.pi * ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 0; ring
    rw [h0, convexHull_singleton]; intro heq
    let pt : HarmonicOscillatorPlane := ((1 : ℝ), (0 : ℝ))
    have hmem : harmonicOscillatorTorusMomentMap pt ∈
        Set.range harmonicOscillatorTorusMomentMap := ⟨pt, rfl⟩
    rw [heq, mem_singleton_iff] at hmem
    have hval := congrFun hmem 0
    rw [harmonicOscillatorTorusMomentMap_apply] at hval
    have hval' : -Real.pi * (1 ^ 2 + 0 ^ 2) = 0 := hval
    linarith [Real.pi_pos]
  exact ⟨hnot_comp, hfix, hhull, hrange, hne_circle, hne_torus⟩

end HarmonicOscillatorSharpness

end Symplectic
