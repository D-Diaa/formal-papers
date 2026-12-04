module

public import PaperLib.Dynamics.Flow.InvariantSubmanifold
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall

/-!
# Slow-Fast ODE Systems, Critical Manifolds, Normal Hyperbolicity, and Local Invariance

General definitions and foundational bridges for singularly perturbed slow-fast ordinary
differential equations on real normed vector spaces:

1. **Graph and critical manifolds (`Dynamics.graphManifold`, `Dynamics.IsCriticalManifold`)**:
   the graph `{(h y, y) | y : U} ⊆ V × U` of a map `h : U → V`, and critical manifolds
   `M₀ ⊆ V × U` on which the fast vector field `f : V × U → V` vanishes identically.
2. **Normal hyperbolicity (`Dynamics.IsNormallyHyperbolicGraph`,
   `Dynamics.isNormallyHyperbolicGraph_of_scalar_ne_zero`)**: normal hyperbolicity of a critical
   graph `h₀ : U → V` on `S ⊆ U` requiring `f (h₀ y, y) = 0` and absence of purely imaginary
   points (`μ.re ≠ 0` on `Dynamics.complexifiedSpectrum`, the algebraic spectrum of the complexified
   linear map, matching the classical operator spectrum in finite dimensions) for the transverse
   Fréchet linearization `D_x f(h₀ y, y)`, together with a scalar-fast equivalence and
   nonzero-derivative bridge for `V = ℝ`.
3. **Local invariance (`Dynamics.IsLocallyInvariantLocal`, `Dynamics.IsLocallyInvariantFor`,
   `Dynamics.IsLocallyInvariantLocal.isLocallyInvariantFor`,
   `Dynamics.isLocallyInvariantLocal_of_segments`, `Dynamics.isLocallyInvariantFor_of_global`)**:
   forward and backward local invariance of a set `M ⊆ E` relative to an open neighborhood `V ⊇ M`,
   formulated both along local integral-curve segments (`HasDerivWithinAt` on `[0, t]` / `[t, 0]`,
   which handles finite-time blowup) and along global integral curves (`ℝ → E`).
4. **Fast-time, slow-time, layer, and reduced problems (`Dynamics.fastTimeField`,
   `Dynamics.IsFastTimeSol`, `Dynamics.IsSlowTimeSol`, `Dynamics.IsLayerSol`,
   `Dynamics.IsReducedSol`, `Dynamics.isSlowTimeSol_iff_isFastTimeSol`)**: coupled slow-fast ODE
   solutions in fast (`η`) and slow (`ζ = ε * η`) time variables, singular-limit layer and
   reduced solutions (`ε = 0`), and the exact time-rescaling equivalence for `ε ≠ 0`.
5. **Illustrative examples**: curved hyperbolic critical parabola vs degenerate non-hyperbolic
   quadratic critical parabola on `ℝ × ℝ`, locally invariant vs non-locally-invariant manifolds,
   and an explicit rescaled slow-fast exponential-drift solution pair.

## Main declarations

* `Dynamics.graphManifold`, `Dynamics.IsCriticalManifold`, `Dynamics.IsNormallyHyperbolicGraph`,
  `Dynamics.isNormallyHyperbolicGraph_of_scalar_ne_zero`,
  `Dynamics.isNormallyHyperbolicGraph_scalar_iff`.
* `Dynamics.IsLocallyInvariantLocal`, `Dynamics.IsLocallyInvariantFor`,
  `Dynamics.IsLocallyInvariantLocal.isLocallyInvariantFor`,
  `Dynamics.isLocallyInvariantLocal_of_segments`, `Dynamics.isLocallyInvariantFor_of_global`.
* `Dynamics.fastTimeField`, `Dynamics.IsFastTimeSol`, `Dynamics.IsSlowTimeSol`,
  `Dynamics.IsLayerSol`, `Dynamics.IsReducedSol`, `Dynamics.isSlowTimeSol_iff_isFastTimeSol`,
  `Dynamics.isFastTimeSol_iff_isSlowTimeSol`.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53–98.
* C. K. R. T. Jones, *Geometric singular perturbation theory*, in *Dynamical Systems*
  (Montecatini Terme, 1994), Lecture Notes in Math. **1609**, Springer, 1995, pp. 44–118.
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology

/-! ### Graph manifolds and critical manifolds -/

section CriticalManifold

/-- The graph manifold `{(x, y) ∈ V × U | x = h y}` of a map `h : U → V` expressing the fast
variable `x : V` as a function of the slow variable `y : U`. -/
def graphManifold {U V : Type*} (h : U → V) : Set (V × U) :=
  {p : V × U | p.1 = h p.2}

/-- Definitional equality for `Dynamics.graphManifold`. -/
lemma graphManifold_def {U V : Type*} (h : U → V) :
    graphManifold h = {p : V × U | p.1 = h p.2} :=
  rfl

/-- Membership characterization for `Dynamics.graphManifold`. -/
@[simp, grind =]
lemma mem_graphManifold_iff {U V : Type*} {h : U → V} {p : V × U} :
    p ∈ graphManifold h ↔ p.1 = h p.2 :=
  Iff.rfl

/-- Range representation of `Dynamics.graphManifold`:
`graphManifold h = Set.range fun y ↦ (h y, y)`. -/
theorem graphManifold_eq_range {U V : Type*} (h : U → V) :
    graphManifold h = range fun y ↦ (h y, y) := by
  ext ⟨x, y⟩
  simp [eq_comm]

/-- A subset `M₀ ⊆ V × U` is a critical manifold for the fast vector field `f : V × U → V` if `f`
vanishes identically on `M₀`. -/
def IsCriticalManifold {U V : Type*} [Zero V] (f : V × U → V) (M₀ : Set (V × U)) : Prop :=
  ∀ p ∈ M₀, f p = 0

/-- Definitional equality for `Dynamics.IsCriticalManifold`. -/
lemma isCriticalManifold_def {U V : Type*} [Zero V] (f : V × U → V) (M₀ : Set (V × U)) :
    IsCriticalManifold f M₀ = ∀ p ∈ M₀, f p = 0 :=
  rfl

/-- Characterization of `Dynamics.IsCriticalManifold`. -/
@[simp, grind =]
lemma isCriticalManifold_iff {U V : Type*} [Zero V] {f : V × U → V} {M₀ : Set (V × U)} :
    IsCriticalManifold f M₀ ↔ ∀ p ∈ M₀, f p = 0 :=
  Iff.rfl

/-- A graph `graphManifold h` is a critical manifold for `f` if and only if `f (h y, y) = 0` for
all `y : U`. -/
theorem isCriticalManifold_graphManifold_iff {U V : Type*} [Zero V] {f : V × U → V} {h : U → V} :
    IsCriticalManifold f (graphManifold h) ↔ ∀ y : U, f (h y, y) = 0 := by
  simp only [isCriticalManifold_iff, mem_graphManifold_iff]
  exact ⟨fun H y ↦ H (h y, y) rfl, fun H ⟨x, y⟩ hxy ↦ by dsimp at hxy; rw [hxy, H y]⟩

end CriticalManifold

/-! ### Normal hyperbolicity of critical graphs -/

section NormalHyperbolicity

/-- A graph `h₀ : U → V` is normally hyperbolic on `S : Set U` for the fast field
`f : V × U → V` if for every `y ∈ S`, `(h₀ y, y)` is a critical point (`f (h₀ y, y) = 0`) and
`x ↦ f (x, y)` has a Fréchet derivative `L : V →L[ℝ] V` at `h₀ y` whose complexified spectrum has
no purely imaginary points (`∀ μ ∈ complexifiedSpectrum L.toLinearMap, μ.re ≠ 0`). -/
def IsNormallyHyperbolicGraph {U V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V × U → V) (h₀ : U → V) (S : Set U) : Prop :=
  ∀ y ∈ S, f (h₀ y, y) = 0 ∧
    ∃ L : V →L[ℝ] V, HasFDerivAt (fun x ↦ f (x, y)) L (h₀ y) ∧
      ∀ μ ∈ complexifiedSpectrum L.toLinearMap, μ.re ≠ 0

/-- Definitional equality for `Dynamics.IsNormallyHyperbolicGraph`. -/
lemma isNormallyHyperbolicGraph_def {U V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V × U → V) (h₀ : U → V) (S : Set U) :
    IsNormallyHyperbolicGraph f h₀ S =
      (∀ y ∈ S, f (h₀ y, y) = 0 ∧
        ∃ L : V →L[ℝ] V, HasFDerivAt (fun x ↦ f (x, y)) L (h₀ y) ∧
          ∀ μ ∈ complexifiedSpectrum L.toLinearMap, μ.re ≠ 0) :=
  rfl

/-- Characterization of `Dynamics.IsNormallyHyperbolicGraph`. -/
@[simp, grind =]
lemma isNormallyHyperbolicGraph_iff {U V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V × U → V} {h₀ : U → V} {S : Set U} :
    IsNormallyHyperbolicGraph f h₀ S ↔
      ∀ y ∈ S, f (h₀ y, y) = 0 ∧
        ∃ L : V →L[ℝ] V, HasFDerivAt (fun x ↦ f (x, y)) L (h₀ y) ∧
          ∀ μ ∈ complexifiedSpectrum L.toLinearMap, μ.re ≠ 0 :=
  Iff.rfl

/-- Normal hyperbolicity on a larger base set restricts to any subset. -/
theorem IsNormallyHyperbolicGraph.mono {U V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V × U → V} {h₀ : U → V} {S₁ S₂ : Set U} (h : IsNormallyHyperbolicGraph f h₀ S₂)
    (hsub : S₁ ⊆ S₂) :
    IsNormallyHyperbolicGraph f h₀ S₁ :=
  fun y hy ↦ h y (hsub hy)

/-- A graph that is normally hyperbolic on `Set.univ` is a critical manifold for `f`. -/
theorem IsNormallyHyperbolicGraph.isCriticalManifold {U V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V × U → V} {h₀ : U → V} (h : IsNormallyHyperbolicGraph f h₀ univ) :
    IsCriticalManifold f (graphManifold h₀) :=
  isCriticalManifold_graphManifold_iff.mpr fun y ↦ (h y (mem_univ y)).1

private lemma baseChange_smul_id {V : Type*} [AddCommGroup V] [Module ℝ V] (c : ℝ) :
    (c • (LinearMap.id : V →ₗ[ℝ] V)).baseChange ℂ =
      algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) (c : ℂ) := by
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul z v =>
    simp only [LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.id_apply,
      Module.algebraMap_end_apply]
    rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ c (z ⊗ₜ[ℝ] v)]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma mem_complexifiedSpectrum_smul_id {V : Type*} [AddCommGroup V] [Module ℝ V]
    {c : ℝ} {μ : ℂ} (hμ : μ ∈ complexifiedSpectrum (c • (LinearMap.id : V →ₗ[ℝ] V))) :
    μ = (c : ℂ) := by
  rw [mem_complexifiedSpectrum_iff, spectrum.mem_iff, baseChange_smul_id, ← map_sub] at hμ
  by_contra hne
  exact hμ ((Ne.isUnit (sub_ne_zero.mpr hne)).map _)

/-- Scalar-fast bridge for `Dynamics.IsNormallyHyperbolicGraph`: for `V = ℝ`, if `f (h₀ y, y) = 0`
and `x ↦ f (x, y)` has nonzero derivative `a y ≠ 0` at `h₀ y` for all `y ∈ S`, then `h₀` is
normally hyperbolic on `S`. -/
theorem isNormallyHyperbolicGraph_of_scalar_ne_zero {U : Type*}
    {f : ℝ × U → ℝ} {h₀ : U → ℝ} {S : Set U} {a : U → ℝ}
    (hzero : ∀ y ∈ S, f (h₀ y, y) = 0)
    (hderiv : ∀ y ∈ S, HasDerivAt (fun x ↦ f (x, y)) (a y) (h₀ y))
    (hne : ∀ y ∈ S, a y ≠ 0) :
    IsNormallyHyperbolicGraph f h₀ S := by
  intro y hy
  refine ⟨hzero y hy, a y • ContinuousLinearMap.id ℝ ℝ, ?_, ?_⟩
  · refine (hderiv y hy).hasFDerivAt.congr_fderiv ?_
    ext
    simp
  · intro μ hμ
    have hL : (a y • ContinuousLinearMap.id ℝ ℝ).toLinearMap =
        a y • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
      ext
      simp
    rw [hL] at hμ
    rw [mem_complexifiedSpectrum_smul_id hμ, Complex.ofReal_re]
    exact hne y hy

/-- Characterization of `Dynamics.IsNormallyHyperbolicGraph` for a scalar fast variable `V = ℝ`:
for every `y ∈ S`, `f (h₀ y, y) = 0`, `x ↦ f (x, y)` is differentiable at `h₀ y`, and its
derivative there is nonzero. -/
theorem isNormallyHyperbolicGraph_scalar_iff {U : Type*}
    {f : ℝ × U → ℝ} {h₀ : U → ℝ} {S : Set U} :
    IsNormallyHyperbolicGraph f h₀ S ↔
      ∀ y ∈ S, f (h₀ y, y) = 0 ∧
        DifferentiableAt ℝ (fun x ↦ f (x, y)) (h₀ y) ∧
        deriv (fun x ↦ f (x, y)) (h₀ y) ≠ 0 := by
  constructor
  · intro h y hy
    rcases h y hy with ⟨h0, L, hL, hspec⟩
    have hd : HasDerivAt (fun x ↦ f (x, y)) (L 1) (h₀ y) := hL.hasDerivAt
    refine ⟨h0, hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    have hLeq : L.toLinearMap = L 1 • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
      apply LinearMap.ext
      intro x
      change L x = (L 1) • x
      have h1 : x = x • (1 : ℝ) := by simp
      calc L x = L (x • (1 : ℝ)) := by conv_lhs => rw [h1]
        _ = x • L 1 := L.map_smul x 1
        _ = (L 1) • x := by simp [smul_eq_mul, mul_comm]
    have hmem : ((L 1 : ℝ) : ℂ) ∈ complexifiedSpectrum L.toLinearMap := by
      rw [mem_complexifiedSpectrum_iff, spectrum.mem_iff, hLeq, baseChange_smul_id, sub_self]
      rintro ⟨u, hu⟩
      let w : TensorProduct ℝ ℂ ℝ := (1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ)
      have hw0 : w ≠ 0 := by
        intro hw
        have h1 : (TensorProduct.rid ℝ ℂ) w = 0 := by rw [hw, map_zero]
        simp [w] at h1
      have h0 : (1 : Module.End ℂ (TensorProduct ℝ ℂ ℝ)) = 0 := by
        calc (1 : Module.End ℂ (TensorProduct ℝ ℂ ℝ))
          _ = u.inv * u := u.inv_mul.symm
          _ = u.inv * 0 := by rw [hu]
          _ = 0 := mul_zero _
      have hw' : w = 0 := by
        simpa using congrArg (fun f : Module.End ℂ _ ↦ f w) h0
      exact hw0 hw'
    have hre := hspec ((L 1 : ℝ) : ℂ) hmem
    simpa only [Complex.ofReal_re] using hre
  · intro h
    exact isNormallyHyperbolicGraph_of_scalar_ne_zero
      (fun y hy ↦ (h y hy).1)
      (fun y hy ↦ (h y hy).2.1.hasDerivAt)
      (fun y hy ↦ (h y hy).2.2)

end NormalHyperbolicity

/-! ### Local invariance for autonomous ODEs -/

section LocalInvariance

/-- A subset `M ⊆ E` is locally invariant under the autonomous vector field `F : E → E` if there
exists an open neighborhood `V ⊇ M` such that every global integral curve `γ : ℝ → E` of `F` with
`γ 0 ∈ M` remains in `M` on `[0, t]` (respectively `[t, 0]`) whenever it remains in `V` on
`[0, t]` (respectively `[t, 0]`). -/
def IsLocallyInvariantFor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (M : Set E) : Prop :=
  ∃ V : Set E, IsOpen V ∧ M ⊆ V ∧
    ∀ γ : ℝ → E, (∀ t, HasDerivAt γ (F (γ t)) t) → γ 0 ∈ M →
      (∀ t ≥ 0, (∀ s ∈ Icc 0 t, γ s ∈ V) → ∀ s ∈ Icc 0 t, γ s ∈ M) ∧
      (∀ t ≤ 0, (∀ s ∈ Icc t 0, γ s ∈ V) → ∀ s ∈ Icc t 0, γ s ∈ M)

/-- Definitional equality for `Dynamics.IsLocallyInvariantFor`. -/
lemma isLocallyInvariantFor_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (M : Set E) :
    IsLocallyInvariantFor F M =
      (∃ V : Set E, IsOpen V ∧ M ⊆ V ∧
        ∀ γ : ℝ → E, (∀ t, HasDerivAt γ (F (γ t)) t) → γ 0 ∈ M →
          (∀ t ≥ 0, (∀ s ∈ Icc 0 t, γ s ∈ V) → ∀ s ∈ Icc 0 t, γ s ∈ M) ∧
          (∀ t ≤ 0, (∀ s ∈ Icc t 0, γ s ∈ V) → ∀ s ∈ Icc t 0, γ s ∈ M)) :=
  rfl

/-- Characterization of `Dynamics.IsLocallyInvariantFor`. -/
@[simp, grind =]
lemma isLocallyInvariantFor_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {M : Set E} :
    IsLocallyInvariantFor F M ↔
      ∃ V : Set E, IsOpen V ∧ M ⊆ V ∧
        ∀ γ : ℝ → E, (∀ t, HasDerivAt γ (F (γ t)) t) → γ 0 ∈ M →
          (∀ t ≥ 0, (∀ s ∈ Icc 0 t, γ s ∈ V) → ∀ s ∈ Icc 0 t, γ s ∈ M) ∧
          (∀ t ≤ 0, (∀ s ∈ Icc t 0, γ s ∈ V) → ∀ s ∈ Icc t 0, γ s ∈ M) :=
  Iff.rfl

/-- Global invariance of `M` along every entire integral curve of `F` implies
`Dynamics.IsLocallyInvariantFor F M` (with `V = Set.univ`). -/
theorem isLocallyInvariantFor_of_global {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {M : Set E}
    (hglobal : ∀ γ : ℝ → E, (∀ t, HasDerivAt γ (F (γ t)) t) → γ 0 ∈ M → ∀ t, γ t ∈ M) :
    IsLocallyInvariantFor F M :=
  ⟨univ, isOpen_univ, subset_univ _, fun γ hγ h0 ↦
    ⟨fun _ _ _ s _ ↦ hglobal γ hγ h0 s, fun _ _ _ s _ ↦ hglobal γ hγ h0 s⟩⟩

end LocalInvariance

/-! ### Fast-time, slow-time, layer, and reduced solutions -/

section FastTimeField

/-- The fast-time coupled vector field `p ↦ (f (p.1, p.2, ε), ε • g (p.1, p.2, ε))` on `V × U`
associated with a slow-fast system `(f, g)` at scale `ε`. -/
def fastTimeField {U V : Type*} [SMul ℝ U] (f : V × U × ℝ → V) (g : V × U × ℝ → U)
    (ε : ℝ) (p : V × U) : V × U :=
  (f (p.1, p.2, ε), ε • g (p.1, p.2, ε))

/-- Definitional equality for `Dynamics.fastTimeField`. -/
lemma fastTimeField_def {U V : Type*} [SMul ℝ U] (f : V × U × ℝ → V) (g : V × U × ℝ → U)
    (ε : ℝ) :
    fastTimeField f g ε = fun p : V × U ↦ (f (p.1, p.2, ε), ε • g (p.1, p.2, ε)) :=
  rfl

/-- Pointwise evaluation of `Dynamics.fastTimeField`. -/
@[simp, grind =]
lemma fastTimeField_apply {U V : Type*} [SMul ℝ U] (f : V × U × ℝ → V) (g : V × U × ℝ → U)
    (ε : ℝ) (x : V) (y : U) :
    fastTimeField f g ε (x, y) = (f (x, y, ε), ε • g (x, y, ε)) :=
  rfl

end FastTimeField

section SlowFastSystems

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A pair `(x, y)` is a fast-time solution of `(f, g)` at scale `ε` if `x' = f(x, y, ε)` and
`y' = ε • g(x, y, ε)` everywhere on `ℝ`. -/
def IsFastTimeSol (f : V × U × ℝ → V) (g : V × U × ℝ → U) (ε : ℝ)
    (x : ℝ → V) (y : ℝ → U) : Prop :=
  ∀ η : ℝ, HasDerivAt x (f (x η, y η, ε)) η ∧ HasDerivAt y (ε • g (x η, y η, ε)) η

/-- Definitional equality for `Dynamics.IsFastTimeSol`. -/
lemma isFastTimeSol_def (f : V × U × ℝ → V) (g : V × U × ℝ → U) (ε : ℝ)
    (x : ℝ → V) (y : ℝ → U) :
    IsFastTimeSol f g ε x y =
      ∀ η : ℝ, HasDerivAt x (f (x η, y η, ε)) η ∧ HasDerivAt y (ε • g (x η, y η, ε)) η :=
  rfl

/-- Characterization of `Dynamics.IsFastTimeSol`. -/
@[simp, grind =]
lemma isFastTimeSol_iff {f : V × U × ℝ → V} {g : V × U × ℝ → U} {ε : ℝ}
    {x : ℝ → V} {y : ℝ → U} :
    IsFastTimeSol f g ε x y ↔
      ∀ η : ℝ, HasDerivAt x (f (x η, y η, ε)) η ∧ HasDerivAt y (ε • g (x η, y η, ε)) η :=
  Iff.rfl

/-- A pair `(x, y)` is a fast-time solution if and only if `η ↦ (x η, y η)` is an integral curve
of `Dynamics.fastTimeField f g ε`. -/
theorem isFastTimeSol_iff_hasDerivAt_fastTimeField {f : V × U × ℝ → V} {g : V × U × ℝ → U}
    {ε : ℝ} {x : ℝ → V} {y : ℝ → U} :
    IsFastTimeSol f g ε x y ↔
      ∀ η : ℝ, HasDerivAt (fun τ ↦ (x τ, y τ)) (fastTimeField f g ε (x η, y η)) η := by
  refine ⟨fun h η ↦ (h η).1.prodMk (h η).2, fun h η ↦ ?_⟩
  have hd := h η
  exact ⟨by simpa [Function.comp_def] using (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt η hd,
    by simpa [Function.comp_def] using (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt η hd⟩

/-- A pair `(x, y)` is a slow-time solution of `(f, g)` at scale `ε` if at every `ζ : ℝ`, `x` is
differentiable with `ε • x'(ζ) = f (x ζ, y ζ, ε)` and `y'(ζ) = g (x ζ, y ζ, ε)`. -/
def IsSlowTimeSol (f : V × U × ℝ → V) (g : V × U × ℝ → U) (ε : ℝ)
    (x : ℝ → V) (y : ℝ → U) : Prop :=
  ∀ ζ : ℝ, (∃ x', HasDerivAt x x' ζ ∧ ε • x' = f (x ζ, y ζ, ε)) ∧
    HasDerivAt y (g (x ζ, y ζ, ε)) ζ

/-- Definitional equality for `Dynamics.IsSlowTimeSol`. -/
lemma isSlowTimeSol_def (f : V × U × ℝ → V) (g : V × U × ℝ → U) (ε : ℝ)
    (x : ℝ → V) (y : ℝ → U) :
    IsSlowTimeSol f g ε x y =
      ∀ ζ : ℝ, (∃ x', HasDerivAt x x' ζ ∧ ε • x' = f (x ζ, y ζ, ε)) ∧
        HasDerivAt y (g (x ζ, y ζ, ε)) ζ :=
  rfl

/-- Characterization of `Dynamics.IsSlowTimeSol`. -/
@[simp, grind =]
lemma isSlowTimeSol_iff {f : V × U × ℝ → V} {g : V × U × ℝ → U} {ε : ℝ}
    {x : ℝ → V} {y : ℝ → U} :
    IsSlowTimeSol f g ε x y ↔
      ∀ ζ : ℝ, (∃ x', HasDerivAt x x' ζ ∧ ε • x' = f (x ζ, y ζ, ε)) ∧
        HasDerivAt y (g (x ζ, y ζ, ε)) ζ :=
  Iff.rfl

/-- **Slow-fast time-rescaling equivalence**: for `ε ≠ 0`, `(x, y)` is a slow-time solution
(`ζ = ε * η`) if and only if `(η ↦ x (ε * η), η ↦ y (ε * η))` is a fast-time solution. -/
theorem isSlowTimeSol_iff_isFastTimeSol {f : V × U × ℝ → V} {g : V × U × ℝ → U} {ε : ℝ}
    (hε : ε ≠ 0) (x : ℝ → V) (y : ℝ → U) :
    IsSlowTimeSol f g ε x y ↔
      IsFastTimeSol f g ε (fun η ↦ x (ε * η)) (fun η ↦ y (ε * η)) := by
  constructor
  · intro hs η
    rcases hs (ε * η) with ⟨⟨x', hx', hfx'⟩, hy'⟩
    have hmul : HasDerivAt (fun τ : ℝ ↦ ε * τ) ε η := by
      simpa using (hasDerivAt_id η).const_mul ε
    refine ⟨?_, ?_⟩
    · simpa only [Function.comp_def, hfx'] using hx'.scomp η hmul
    · simpa only [Function.comp_def] using hy'.scomp η hmul
  · intro hf ζ
    have hmul : HasDerivAt (fun τ : ℝ ↦ ε⁻¹ * τ) ε⁻¹ ζ := by
      simpa using (hasDerivAt_id ζ).const_mul ε⁻¹
    rcases hf (ε⁻¹ * ζ) with ⟨hx', hy'⟩
    have hdx : HasDerivAt x (ε⁻¹ • f (x ζ, y ζ, ε)) ζ := by
      have h1 := hx'.scomp ζ hmul
      simp only [Function.comp_def, mul_inv_cancel_left₀ hε] at h1
      exact h1
    have hdy : HasDerivAt y (g (x ζ, y ζ, ε)) ζ := by
      have h1 := hy'.scomp ζ hmul
      simp only [Function.comp_def, mul_inv_cancel_left₀ hε, inv_smul_smul₀ hε] at h1
      exact h1
    exact ⟨⟨ε⁻¹ • f (x ζ, y ζ, ε), hdx, smul_inv_smul₀ hε _⟩, hdy⟩

/-- Dual time-rescaling equivalence: for `ε ≠ 0`, `(x, y)` is a fast-time solution if and only if
`(ζ ↦ x (ε⁻¹ * ζ), ζ ↦ y (ε⁻¹ * ζ))` is a slow-time solution. -/
theorem isFastTimeSol_iff_isSlowTimeSol {f : V × U × ℝ → V} {g : V × U × ℝ → U} {ε : ℝ}
    (hε : ε ≠ 0) (x : ℝ → V) (y : ℝ → U) :
    IsFastTimeSol f g ε x y ↔
      IsSlowTimeSol f g ε (fun ζ ↦ x (ε⁻¹ * ζ)) (fun ζ ↦ y (ε⁻¹ * ζ)) := by
  have heq := (isSlowTimeSol_iff_isFastTimeSol (f := f) (g := g) hε
    (fun ζ ↦ x (ε⁻¹ * ζ)) (fun ζ ↦ y (ε⁻¹ * ζ))).symm
  have hx : (fun η ↦ x (ε⁻¹ * (ε * η))) = x := by
    ext η
    rw [← mul_assoc, inv_mul_cancel₀ hε, one_mul]
  have hy : (fun η ↦ y (ε⁻¹ * (ε * η))) = y := by
    ext η
    rw [← mul_assoc, inv_mul_cancel₀ hε, one_mul]
  rwa [hx, hy] at heq

end SlowFastSystems

section LayerAndReduced

/-- A curve `x : ℝ → V` is a layer solution at frozen slow parameter `y₀ : U` if
`x'(η) = f (x η, y₀, 0)` everywhere on `ℝ`. -/
def IsLayerSol {U V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V × U × ℝ → V) (x : ℝ → V) (y₀ : U) : Prop :=
  ∀ η : ℝ, HasDerivAt x (f (x η, y₀, 0)) η

/-- Definitional equality for `Dynamics.IsLayerSol`. -/
lemma isLayerSol_def {U V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V × U × ℝ → V) (x : ℝ → V) (y₀ : U) :
    IsLayerSol f x y₀ = ∀ η : ℝ, HasDerivAt x (f (x η, y₀, 0)) η :=
  rfl

/-- Characterization of `Dynamics.IsLayerSol`. -/
@[simp, grind =]
lemma isLayerSol_iff {U V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V × U × ℝ → V} {x : ℝ → V} {y₀ : U} :
    IsLayerSol f x y₀ ↔ ∀ η : ℝ, HasDerivAt x (f (x η, y₀, 0)) η :=
  Iff.rfl

/-- Layer solutions at frozen `y₀` coincide with `ε = 0` fast-time solutions with constant slow
component `η ↦ y₀`. -/
theorem isLayerSol_iff_isFastTimeSol_zero {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V × U × ℝ → V} (g : V × U × ℝ → U) {x : ℝ → V} {y₀ : U} :
    IsLayerSol f x y₀ ↔ IsFastTimeSol f g 0 x (fun _ ↦ y₀) := by
  simp only [isLayerSol_iff, isFastTimeSol_iff, zero_smul]
  exact ⟨fun h η ↦ ⟨h η, hasDerivAt_const η y₀⟩, fun h η ↦ (h η).1⟩

/-- A curve `y : ℝ → U` is a reduced solution along the critical graph `h₀ : U → V` if
`y'(ζ) = g (h₀ (y ζ), y ζ, 0)` everywhere on `ℝ`. -/
def IsReducedSol {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (g : V × U × ℝ → U) (h₀ : U → V) (y : ℝ → U) : Prop :=
  ∀ ζ : ℝ, HasDerivAt y (g (h₀ (y ζ), y ζ, 0)) ζ

/-- Definitional equality for `Dynamics.IsReducedSol`. -/
lemma isReducedSol_def {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (g : V × U × ℝ → U) (h₀ : U → V) (y : ℝ → U) :
    IsReducedSol g h₀ y = ∀ ζ : ℝ, HasDerivAt y (g (h₀ (y ζ), y ζ, 0)) ζ :=
  rfl

/-- Characterization of `Dynamics.IsReducedSol`. -/
@[simp, grind =]
lemma isReducedSol_iff {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {g : V × U × ℝ → U} {h₀ : U → V} {y : ℝ → U} :
    IsReducedSol g h₀ y ↔ ∀ ζ : ℝ, HasDerivAt y (g (h₀ (y ζ), y ζ, 0)) ζ :=
  Iff.rfl

/-- Every differentiable lift `ζ ↦ (h₀ (y ζ), y ζ)` of a reduced solution along a critical graph
`h₀` is a slow-time solution at `ε = 0`. -/
theorem IsReducedSol.isSlowTimeSol_zero {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V × U × ℝ → V} {g : V × U × ℝ → U} {h₀ : U → V} {y : ℝ → U}
    (hred : IsReducedSol g h₀ y) (hcrit : ∀ y₀ : U, f (h₀ y₀, y₀, 0) = 0)
    (hdiff : ∀ ζ : ℝ, DifferentiableAt ℝ (fun t ↦ h₀ (y t)) ζ) :
    IsSlowTimeSol f g 0 (fun t ↦ h₀ (y t)) y := by
  intro ζ
  refine ⟨⟨_, (hdiff ζ).hasDerivAt, ?_⟩, hred ζ⟩
  rw [zero_smul, hcrit (y ζ)]

end LayerAndReduced

/-! ### `[Nontrivial]` witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `Dynamics.IsCriticalManifold` and
`Dynamics.IsNormallyHyperbolicGraph`: on `ℝ × ℝ`, the curved critical parabola `x = y ^ 2` is
normally hyperbolic for `f (x, y) = -(x - y ^ 2)` (with transverse eigenvalue `-1`). -/
theorem isNormallyHyperbolicGraph_parabola_witness :
    IsCriticalManifold (fun p : ℝ × ℝ ↦ -(p.1 - p.2 ^ 2)) (graphManifold (fun y : ℝ ↦ y ^ 2)) ∧
      IsNormallyHyperbolicGraph (fun p : ℝ × ℝ ↦ -(p.1 - p.2 ^ 2))
        (fun y : ℝ ↦ y ^ 2) univ := by
  refine ⟨isCriticalManifold_graphManifold_iff.mpr fun y ↦ by ring_nf, ?_⟩
  refine isNormallyHyperbolicGraph_of_scalar_ne_zero (a := fun _ ↦ (-1 : ℝ))
    (fun y _ ↦ by ring_nf) (fun y _ ↦ ?_) (fun _ _ ↦ by norm_num)
  have heq : (fun x : ℝ ↦ -(x - y ^ 2)) = fun x ↦ (-1 : ℝ) * x + y ^ 2 := by
    ext x
    ring
  rw [heq]
  simpa using ((hasDerivAt_id (y ^ 2)).const_mul (-1 : ℝ)).add_const (y ^ 2)

/-- Negative `[Nontrivial]` witness for `Dynamics.IsNormallyHyperbolicGraph`: on `ℝ × ℝ`, the
critical parabola `x = y ^ 2` for `f (x, y) = (x - y ^ 2) ^ 2` is a critical manifold whose
transverse derivative vanishes identically, violating normal hyperbolicity. -/
theorem not_isNormallyHyperbolicGraph_degParabola_witness :
    IsCriticalManifold (fun p : ℝ × ℝ ↦ (p.1 - p.2 ^ 2) ^ 2)
        (graphManifold (fun y : ℝ ↦ y ^ 2)) ∧
      ¬ IsNormallyHyperbolicGraph (fun p : ℝ × ℝ ↦ (p.1 - p.2 ^ 2) ^ 2)
        (fun y : ℝ ↦ y ^ 2) univ := by
  refine ⟨isCriticalManifold_graphManifold_iff.mpr fun y ↦ by ring_nf, fun h ↦ ?_⟩
  have hd0 := (isNormallyHyperbolicGraph_scalar_iff.mp h (0 : ℝ) (mem_univ 0)).2.2
  have heq : (fun x : ℝ ↦ (x - (0 : ℝ) ^ 2) ^ 2) = fun x ↦ x ^ 2 := by
    ext x
    ring
  have hderiv : HasDerivAt (fun x : ℝ ↦ x ^ 2) 0 ((0 : ℝ) ^ 2) := by
    rw [zero_pow two_ne_zero]
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  rw [heq] at hd0
  exact hd0 hderiv.deriv

/-- Positive `[Nontrivial]` witness for `Dynamics.IsLocallyInvariantFor`: on `ℝ × ℝ`, the slow
axis `graphManifold (fun _ : ℝ ↦ 0)` is locally invariant for `F(x, y) = (-x, y)`. -/
theorem isLocallyInvariantFor_axis_witness :
    IsLocallyInvariantFor (fun p : ℝ × ℝ ↦ (-p.1, p.2)) (graphManifold (fun _ : ℝ ↦ (0 : ℝ))) := by
  refine isLocallyInvariantFor_of_global fun γ hγ h0 t ↦ ?_
  rw [mem_graphManifold_iff] at h0 ⊢
  have hfst : ∀ s : ℝ, HasDerivAt (fun τ ↦ (γ τ).1) (-(γ s).1) s := fun s ↦ by
    simpa [Function.comp_def] using (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt s (hγ s)
  rcases le_total 0 t with ht | ht
  · exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 1)
      (fun s _ ↦ (hfst s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hfst s).hasDerivWithinAt) h0
      (fun s _ ↦ by simp [norm_neg]) t ⟨ht, le_rfl⟩
  · let γrev : ℝ → ℝ := fun τ ↦ (γ (-τ)).1
    have hrev : ∀ s : ℝ, HasDerivAt γrev (γrev s) s := fun s ↦ by
      have hmul : HasDerivAt (fun τ : ℝ ↦ -τ) (-1) s := (hasDerivAt_id s).neg
      simpa [γrev, Function.comp_def] using (hfst (-s)).scomp s hmul
    have h0rev : γrev 0 = 0 := by simpa [γrev] using h0
    have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 1)
      (fun s _ ↦ (hrev s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hrev s).hasDerivWithinAt) h0rev
      (fun s _ ↦ by simp) (-t) ⟨neg_nonneg.mpr ht, le_rfl⟩
    simpa [γrev] using hz

/-- Negative `[Nontrivial]` witness for `Dynamics.IsLocallyInvariantFor`: on `ℝ × ℝ`, the slow
axis `graphManifold (fun _ : ℝ ↦ 0)` is not locally invariant for the constant drift
`F(x, y) = (1, 0)`. -/
theorem not_isLocallyInvariantFor_drift_witness :
    ¬ IsLocallyInvariantFor (fun _ : ℝ × ℝ ↦ ((1 : ℝ), (0 : ℝ)))
      (graphManifold (fun _ : ℝ ↦ (0 : ℝ))) := by
  rintro ⟨V, hVopen, hMV, hinv⟩
  have h0V : ((0 : ℝ), (0 : ℝ)) ∈ V := hMV (by simp)
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hVopen (0, 0) h0V
  let γ : ℝ → ℝ × ℝ := fun t ↦ (t, 0)
  have hγ : ∀ t, HasDerivAt γ (1, 0) t := fun t ↦
    (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
  have hfor := (hinv γ hγ (mem_graphManifold_iff.mpr rfl)).1 (δ / 2) (by positivity)
    (fun s hs ↦ hball (by
      rw [Metric.mem_ball, dist_prod_same_right, Real.dist_eq, sub_zero,
        abs_of_nonneg hs.1]
      linarith [hs.2]))
    (δ / 2) ⟨by positivity, le_rfl⟩
  rw [mem_graphManifold_iff] at hfor
  dsimp [γ] at hfor
  linarith

/-- Concrete time-rescaling witness at `ε = 1 / 2`: `(ζ ↦ exp (-2 * ζ), ζ ↦ ζ)` is a slow-time
solution of `((x, y, ε) ↦ -x, (x, y, ε) ↦ 1)` and `(η ↦ exp (-η), η ↦ (1 / 2) * η)` is the
corresponding fast-time solution. -/
theorem slowFast_timeRescale_witness :
    IsSlowTimeSol (fun p : ℝ × ℝ × ℝ ↦ -p.1) (fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ)) (1 / 2)
        (fun ζ ↦ Real.exp (-2 * ζ)) (fun ζ ↦ ζ) ∧
      IsFastTimeSol (fun p : ℝ × ℝ × ℝ ↦ -p.1) (fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ)) (1 / 2)
        (fun η ↦ Real.exp (-η)) (fun η ↦ (1 / 2 : ℝ) * η) := by
  have hs : IsSlowTimeSol (fun p : ℝ × ℝ × ℝ ↦ -p.1) (fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ)) (1 / 2)
      (fun ζ ↦ Real.exp (-2 * ζ)) (fun ζ ↦ ζ) := by
    intro ζ
    refine ⟨⟨-2 * Real.exp (-2 * ζ), ?_, ?_⟩, hasDerivAt_id ζ⟩
    · simpa [mul_comm] using ((hasDerivAt_id ζ).const_mul (-2 : ℝ)).exp
    · simp only [smul_eq_mul]
      ring
  have hf := (isSlowTimeSol_iff_isFastTimeSol (f := fun p : ℝ × ℝ × ℝ ↦ -p.1)
    (g := fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ)) (by norm_num : (1 / 2 : ℝ) ≠ 0)
    (fun ζ ↦ Real.exp (-2 * ζ)) (fun ζ ↦ ζ)).mp hs
  refine ⟨hs, ?_⟩
  have hfn1 : (fun η : ℝ ↦ Real.exp (-2 * ((1 / 2 : ℝ) * η))) = fun η ↦ Real.exp (-η) := by
    ext η
    ring_nf
  simpa only [hfn1] using hf

end Witnesses

end Dynamics
