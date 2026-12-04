module

public import PaperLib.Geometry.Symplectic.ExactSymplectomorphism
public import PaperLib.Geometry.SymplecticContact.LiouvilleWeinstein
public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Cover
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ContactType
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Domain
public import TauCeti.Geometry.Symplectic.Liouville.Scaling
public import TauCeti.Geometry.Symplectic.Manifold.Flat

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.FiberBundle.Separation

/-!
# Weinstein Manifolds, Nonlinear Descending Cores, Cotangent Skeletons, and Plurisubharmonic Bounds

This module develops open Weinstein manifolds, subcriticality, nonlinear isotropic descending
manifolds, compact Weinstein skeletons, cotangent-bundle Weinstein structures, and the
plurisubharmonic Morse index bound under standard Lean axioms, extending the upstream cobordism and
linearized handle theory of `PaperLib.Geometry.SymplecticContact.LiouvilleWeinstein`:

1. **Exhausting functions, open Weinstein manifolds, subcriticality, skeletons, and homotopy**:
   `WeinsteinManifold.IsExhausting`, `WeinsteinManifold.IsWeinsteinManifold`,
   `WeinsteinManifold.IsSubcriticalDomain`, `WeinsteinManifold.IsSubcriticalManifold`,
   `WeinsteinManifold.descendingManifold`, `WeinsteinManifold.weinsteinSkeleton`, and
   `WeinsteinManifold.WeinsteinHomotopic` (with reflexivity and symmetry).
2. **Global Liouville flow scaling, nonlinear descending-manifold isotropy, and Morse bounds**:
   contact boundary pullbacks (`contactBoundary_isContact`), exponential flow expansion
   $(\Phi_Z^t)^* \sigma = e^t \sigma$ and $(\Phi_Z^t)^* \alpha = e^t \alpha$, vanishing of
   $\alpha$ and $\sigma$ on nonlinear descending manifolds (`descendingManifold_liouville_eq_zero`,
   `descendingManifold_liouville_self_eq_zero`, `descendingManifold_symplectic_eq_zero`),
   middle-dimensional Morse index bound `morseIndex_le_halfDim` on open Weinstein manifolds, and
   the compactness obstruction `not_isWeinsteinManifold_of_compactSpace`.
3. **Nonlinear handle core, subcritical unit ball skeleton, and cotangent witnesses**:
   exact nonlinear set equality `descendingManifold_weinsteinHandleField_eq_core` identifying the
   global descending manifold of the $2n$-dimensional index-$k$ Weinstein handle with
   `Symplectic.weinsteinHandleCore n k`, subcriticality and singleton skeleton `{0}` of the unit
   ball (`standardBall_subcriticalWeinstein`), canonical Euclidean Weinstein manifold witness
   (`euclideanSpace_isWeinsteinManifold`), and the zero-section skeleton of the unit codisc
   bundle `D^* M` over any compact Riemannian manifold (`cotangentBundle_weinstein`).
4. **Stein plurisubharmonic index bound**:
   unconditional real Morse index bound $\mathrm{ind}_p(\varphi) \le n$ for strictly
   plurisubharmonic functions on complex $n$-manifolds (`stein_psh_morseIndex_le_complexDim`).

## Main declarations

- `WeinsteinManifold.IsExhausting`, `WeinsteinManifold.IsWeinsteinManifold`,
- `WeinsteinManifold.IsSubcriticalDomain`, `WeinsteinManifold.IsSubcriticalManifold`,
- `WeinsteinManifold.descendingManifold`, `WeinsteinManifold.weinsteinSkeleton`,
- `WeinsteinManifold.WeinsteinHomotopic`.
- `WeinsteinManifold.contactBoundary_isContact`,
- `WeinsteinManifold.mpullback_globalFlow_liouville_eq_exp_smul`,
- `WeinsteinManifold.mpullback_globalFlow_symplectic_eq_exp_smul`,
- `WeinsteinManifold.descendingManifold_liouville_eq_zero`,
- `WeinsteinManifold.descendingManifold_liouville_self_eq_zero`,
- `WeinsteinManifold.descendingManifold_symplectic_eq_zero`,
- `WeinsteinManifold.morseIndex_le_halfDim`,
- `WeinsteinManifold.not_isWeinsteinManifold_of_compactSpace`.
- `WeinsteinManifold.descendingManifold_weinsteinHandleField_eq_core`,
- `WeinsteinManifold.standardHandleModel`,
- `WeinsteinManifold.standardBall_subcriticalWeinstein`,
- `WeinsteinManifold.cotangentBundle_weinstein`,
- `WeinsteinManifold.euclideanSpace_isWeinsteinManifold`.
- `WeinsteinManifold.stein_psh_morseIndex_le_complexDim`.

## References

* A. Weinstein, *Contact surgery and symplectic handlebodies*, Hokkaido Math. J. **20** (1991),
  no. 2, 241–251.
* K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back: Symplectic Geometry of
  Affine Complex Manifolds*, Colloquium Publications, vol. 59, Amer. Math. Soc., 2012.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Metric Module NormedSpace Set Symplectic
open TauCeti TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold

namespace WeinsteinManifold

/-! ### 1. Exhausting Functions, Open Weinstein Manifolds, Skeletons, and Homotopy -/

section Exhausting

variable {M : Type*} [TopologicalSpace M]

/-- A real-valued function $\varphi \colon M \to \mathbb{R}$ is **exhausting** if every sublevel
set $\{x \in M \mid \varphi(x) \le c\}$ ($c \in \mathbb{R}$) is compact. -/
@[expose]
def IsExhausting (φ : M → ℝ) : Prop :=
  ∀ c : ℝ, IsCompact {x : M | φ x ≤ c}

/-- Definitional unfolding of `WeinsteinManifold.IsExhausting`. -/
theorem isExhausting_def (φ : M → ℝ) :
    IsExhausting φ = ∀ c : ℝ, IsCompact {x : M | φ x ≤ c} := rfl

/-- Equivalence characterization of `WeinsteinManifold.IsExhausting`. -/
@[simp, grind =]
theorem isExhausting_iff {φ : M → ℝ} :
    IsExhausting φ ↔ ∀ c : ℝ, IsCompact {x : M | φ x ≤ c} := Iff.rfl

/-- Every continuous function on a compact space is exhausting. -/
theorem IsExhausting.of_compactSpace [CompactSpace M] {φ : M → ℝ} (hφ : Continuous φ) :
    IsExhausting φ := fun _ ↦
  (isClosed_le hφ continuous_const).isCompact

/-- Adding a constant preserves `IsExhausting`. -/
theorem IsExhausting.add_const {φ : M → ℝ} (hφ : IsExhausting φ) (a : ℝ) :
    IsExhausting (fun x ↦ φ x + a) := fun c ↦ by
  have heq : {x : M | φ x + a ≤ c} = {x : M | φ x ≤ c - a} := by
    ext x; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [heq]
  exact hφ (c - a)

/-- Multiplying by a strictly positive constant preserves `IsExhausting`. -/
theorem IsExhausting.const_mul {φ : M → ℝ} (hφ : IsExhausting φ) {a : ℝ} (ha : 0 < a) :
    IsExhausting (fun x ↦ a * φ x) := fun c ↦ by
  have heq : {x : M | a * φ x ≤ c} = {x : M | φ x ≤ c / a} := by
    ext x; simp only [mem_ofPred_eq, le_div_iff₀' ha]
  rw [heq]
  exact hφ (c / a)

/-- If $\psi$ is continuous and bounded below by an exhausting function $\varphi$, then $\psi$ is
exhausting. -/
theorem IsExhausting.of_le {φ ψ : M → ℝ} (hφ : IsExhausting φ) (hψ : Continuous ψ)
    (hle : ∀ x, φ x ≤ ψ x) : IsExhausting ψ := fun c ↦
  (hφ c).of_isClosed_subset (isClosed_le hψ continuous_const) fun x hx ↦ (hle x).trans hx

end Exhausting

section FlowCarriers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The **descending ($Z$-stable) manifold** $W^{\mathrm{s}}(p, Z)$ of a point $p \in M$ under a
vector field $Z$, consisting of all points $x \in M$ whose forward maximal trajectory exists on
$[0, \infty)$ and converges to $p$ as $t \to +\infty$. -/
@[expose]
def descendingManifold (Z : (x : M) → TangentSpace I x) (p : M) : Set M :=
  {x : M | (∀ t : ℝ, 0 ≤ t → (t, x) ∈ flowDomain Z) ∧
    Tendsto (fun t : ℝ ↦ flowOf Z t x) atTop (𝓝 p)}

/-- Definitional unfolding of `WeinsteinManifold.descendingManifold`. -/
theorem descendingManifold_def (Z : (x : M) → TangentSpace I x) (p : M) :
    descendingManifold Z p =
      {x : M | (∀ t : ℝ, 0 ≤ t → (t, x) ∈ flowDomain Z) ∧
        Tendsto (fun t : ℝ ↦ flowOf Z t x) atTop (𝓝 p)} := rfl

/-- Membership characterization of `WeinsteinManifold.descendingManifold`. -/
@[simp, grind =]
theorem mem_descendingManifold_iff {Z : (x : M) → TangentSpace I x} {p x : M} :
    x ∈ descendingManifold Z p ↔
      (∀ t : ℝ, 0 ≤ t → (t, x) ∈ flowDomain Z) ∧
        Tendsto (fun t : ℝ ↦ flowOf Z t x) atTop (𝓝 p) := Iff.rfl

/-- For a complete vector field `Z`, membership in `descendingManifold Z p` reduces to forward
convergence `flowOf Z t x → p` as `t → +∞`. -/
theorem mem_descendingManifold_of_isComplete_iff {Z : (x : M) → TangentSpace I x}
    (hc : IsCompleteVectorField Z) {p x : M} :
    x ∈ descendingManifold Z p ↔ Tendsto (fun t : ℝ ↦ flowOf Z t x) atTop (𝓝 p) := by
  simp [hc.mem_flowDomain]

/-- The **Weinstein (or Liouville) skeleton** $\mathrm{Skel}(W, Z) = \bigcap_{t > 0} \Phi_Z^{-t}(W)$
of a subset $W \subseteq M$ under a vector field $Z$, consisting of all points $x \in W$ whose
forward trajectories remain in $W$ for all $t > 0$. -/
@[expose]
def weinsteinSkeleton (Z : (x : M) → TangentSpace I x) (W : Set M) : Set M :=
  {x ∈ W | ∀ t : ℝ, 0 < t → (t, x) ∈ flowDomain Z ∧ flowOf Z t x ∈ W}

/-- Definitional unfolding of `WeinsteinManifold.weinsteinSkeleton`. -/
theorem weinsteinSkeleton_def (Z : (x : M) → TangentSpace I x) (W : Set M) :
    weinsteinSkeleton Z W =
      {x ∈ W | ∀ t : ℝ, 0 < t → (t, x) ∈ flowDomain Z ∧ flowOf Z t x ∈ W} := rfl

/-- Membership characterization of `WeinsteinManifold.weinsteinSkeleton`. -/
@[simp, grind =]
theorem mem_weinsteinSkeleton_iff {Z : (x : M) → TangentSpace I x} {W : Set M} {x : M} :
    x ∈ weinsteinSkeleton Z W ↔
      x ∈ W ∧ ∀ t : ℝ, 0 < t → (t, x) ∈ flowDomain Z ∧ flowOf Z t x ∈ W := Iff.rfl

/-- The skeleton of `W` is contained in `W`. -/
theorem weinsteinSkeleton_subset (Z : (x : M) → TangentSpace I x) (W : Set M) :
    weinsteinSkeleton Z W ⊆ W := fun _ hx ↦ hx.1

end FlowCarriers

section WeinsteinStructures

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- An exact symplectic manifold $(M, \sigma, \alpha)$ equipped with $\varphi \colon M \to
\mathbb{R}$ is a **Weinstein manifold** if $\sigma = d\alpha$ is symplectic, $\varphi$ is
exhausting, and the unique smooth Liouville vector field $Z$ ($\iota_Z \sigma = \alpha$) is
complete and globally gradient-like for $\varphi$. -/
structure IsWeinsteinManifold
    (σ : SmoothTwoForm I M) (α : SmoothForm I M ℝ 1) (φ : M → ℝ) : Prop where
  /-- Fiberwise nondegeneracy of `σ`. -/
  isNondegenerate : σ.IsNondegenerate
  /-- Exactness `dα = σ`. -/
  mextDeriv_eq : mextDeriv α.1 = σ.1
  /-- Compactness of all `φ`-sublevel sets. -/
  isExhausting : IsExhausting φ
  /-- Existence of a complete smooth Liouville field globally gradient-like for `φ`. -/
  exists_complete_gradientLike :
    ∃ Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% Z) ∧ RoughForm.interior Z σ.1 = α.1 ∧
        IsCompleteVectorField Z ∧ IsGradientLikeLiouville I Z φ univ

/-- Equivalence characterization of `WeinsteinManifold.IsWeinsteinManifold`. -/
@[simp, grind =]
theorem isWeinsteinManifold_iff {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {φ : M → ℝ} :
    IsWeinsteinManifold I σ α φ ↔
      σ.IsNondegenerate ∧ mextDeriv α.1 = σ.1 ∧ IsExhausting φ ∧
        ∃ Z : (x : M) → TangentSpace I x,
          ContMDiff I I.tangent ∞ (T% Z) ∧ RoughForm.interior Z σ.1 = α.1 ∧
            IsCompleteVectorField Z ∧ IsGradientLikeLiouville I Z φ univ :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

namespace IsWeinsteinManifold

/-- The two-form of a Weinstein manifold is symplectic (`dσ = 0` and nondegenerate). -/
theorem isSymplectic {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {φ : M → ℝ}
    (h : IsWeinsteinManifold I σ α φ) : σ.IsSymplectic where
  isClosed := by rw [SmoothForm.isClosed_def, ← h.mextDeriv_eq, SmoothForm.mextDeriv_mextDeriv]
  isNondegenerate := h.isNondegenerate

/-- Any vector field `Z` satisfying `ι_Z σ = α` on a Weinstein manifold is smooth. -/
theorem contMDiff_of_interior_eq {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {φ : M → ℝ}
    {Z : (x : M) → TangentSpace I x} (h : IsWeinsteinManifold I σ α φ)
    (hZ : RoughForm.interior Z σ.1 = α.1) : ContMDiff I I.tangent ∞ (T% Z) := by
  obtain ⟨Z', hZ's, hZ'α, -⟩ := h.exists_complete_gradientLike
  rwa [h.isNondegenerate.interior_injective (hZ.trans hZ'α.symm)]

/-- Any vector field `Z` satisfying `ι_Z σ = α` on a Weinstein manifold is complete. -/
theorem isCompleteVectorField_of_interior_eq {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
    {φ : M → ℝ} {Z : (x : M) → TangentSpace I x} (h : IsWeinsteinManifold I σ α φ)
    (hZ : RoughForm.interior Z σ.1 = α.1) : IsCompleteVectorField Z := by
  obtain ⟨Z', -, hZ'α, hZ'c, -⟩ := h.exists_complete_gradientLike
  rwa [h.isNondegenerate.interior_injective (hZ.trans hZ'α.symm)]

/-- Any vector field `Z` satisfying `ι_Z σ = α` on a Weinstein manifold satisfies `L_Z σ = σ`. -/
theorem isLiouvilleVectorField {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {φ : M → ℝ}
    {Z : (x : M) → TangentSpace I x} (h : IsWeinsteinManifold I σ α φ)
    (hZ : RoughForm.interior Z σ.1 = α.1) : IsLiouvilleVectorField σ.1 Z := by
  have h1 := isLiouvilleVectorField_mextDeriv_of_interior_eq (α.isSmoothForm.of_le (by simp))
    ((h.contMDiff_of_interior_eq hZ).mdifferentiable (by simp)) (by rw [h.mextDeriv_eq, hZ])
  rwa [h.mextDeriv_eq] at h1

/-- The Lyapunov function `φ` of a Weinstein manifold is smooth. -/
theorem contMDiff_lyapunov {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {φ : M → ℝ}
    (h : IsWeinsteinManifold I σ α φ) : ContMDiff I 𝓘(ℝ) ∞ φ := by
  obtain ⟨_, -, -, -, hgrad⟩ := h.exists_complete_gradientLike
  exact hgrad.contMDiff

end IsWeinsteinManifold

variable (I) in
/-- A $2n$-dimensional Weinstein domain $(W, \sigma, \alpha, \varphi)$ is **subcritical** if every
critical point $p \in W$ of $\varphi$ has Morse index strictly less than $n$. -/
@[expose]
def IsSubcriticalDomain
    (σ : SmoothTwoForm I M) (α : SmoothForm I M ℝ 1) (φ : M → ℝ) (W : Set M) (n : ℕ) : Prop :=
  Module.finrank ℝ E = 2 * n ∧ IsWeinsteinDomain σ α φ W ∧
    ∀ p ∈ W, mfderiv I 𝓘(ℝ) φ p = 0 → manifoldMorseIndex I φ p < n

/-- Equivalence characterization of `WeinsteinManifold.IsSubcriticalDomain`. -/
@[simp, grind =]
theorem isSubcriticalDomain_iff {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {φ : M → ℝ}
    {W : Set M} {n : ℕ} :
    IsSubcriticalDomain I σ α φ W n ↔
      Module.finrank ℝ E = 2 * n ∧ IsWeinsteinDomain σ α φ W ∧
        ∀ p ∈ W, mfderiv I 𝓘(ℝ) φ p = 0 → manifoldMorseIndex I φ p < n := Iff.rfl

variable (I) in
/-- A $2n$-dimensional open Weinstein manifold $(M, \sigma, \alpha, \varphi)$ is **subcritical**
if every critical point $p \in M$ of $\varphi$ has Morse index strictly less than $n$. -/
@[expose]
def IsSubcriticalManifold
    (σ : SmoothTwoForm I M) (α : SmoothForm I M ℝ 1) (φ : M → ℝ) (n : ℕ) : Prop :=
  Module.finrank ℝ E = 2 * n ∧ IsWeinsteinManifold I σ α φ ∧
    ∀ p : M, mfderiv I 𝓘(ℝ) φ p = 0 → manifoldMorseIndex I φ p < n

/-- Equivalence characterization of `WeinsteinManifold.IsSubcriticalManifold`. -/
@[simp, grind =]
theorem isSubcriticalManifold_iff {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {φ : M → ℝ}
    {n : ℕ} :
    IsSubcriticalManifold I σ α φ n ↔
      Module.finrank ℝ E = 2 * n ∧ IsWeinsteinManifold I σ α φ ∧
        ∀ p : M, mfderiv I 𝓘(ℝ) φ p = 0 → manifoldMorseIndex I φ p < n := Iff.rfl

/-- Every stationary point $p$ ($Z(p) = 0$) on a boundaryless Hausdorff manifold belongs to its
own descending manifold `descendingManifold Z p`. -/
theorem self_mem_descendingManifold_of_eq_zero [BoundarylessManifold I M] [T2Space M]
    {Z : (x : M) → TangentSpace I x} (hZ : ContMDiff I I.tangent 1 (T% Z)) {p : M}
    (hp : Z p = 0) : p ∈ descendingManifold Z p := by
  have hconst : IsMIntegralCurve (fun _ : ℝ ↦ p) Z := isMIntegralCurve_const hp
  have hmem : ∀ t : ℝ, t ∈ maximalIntegralCurveInterval Z p := by
    rw [hconst.maximalIntegralCurveInterval_eq_univ rfl]
    exact fun _ ↦ mem_univ _
  refine ⟨fun t _ ↦ TauCeti.mem_flowDomain.mpr (hmem t), ?_⟩
  have heq : (fun t : ℝ ↦ flowOf Z t p) = fun _ : ℝ ↦ p :=
    funext fun t ↦ flowOf_eq_of_isMIntegralCurve hZ hconst t
  exact heq ▸ tendsto_const_nhds

/-- On a boundaryless Hausdorff manifold modeled on a complete normed space with a smooth complete
vector field `Z`, the skeleton of any compact subset `W` is compact. -/
theorem isCompact_weinsteinSkeleton [CompleteSpace E] [BoundarylessManifold I M] [T2Space M]
    {Z : (x : M) → TangentSpace I x} (hZ : ContMDiff I I.tangent ∞ (T% Z))
    (hc : IsCompleteVectorField Z) {W : Set M} (hW : IsCompact W) :
    IsCompact (weinsteinSkeleton Z W) := by
  have hZ₁ : ContMDiff I I.tangent 1 (T% Z) := hZ.of_le (by simp)
  have heq : weinsteinSkeleton Z W =
      W ∩ ⋂ t : {t : ℝ // 0 < t}, (globalFlow Z hZ₁ hc t.1) ⁻¹' W := by
    ext x
    simp only [mem_weinsteinSkeleton_iff, hc.mem_flowDomain, true_and, mem_inter_iff,
      mem_iInter, Subtype.forall, mem_preimage, ← flowOf_eq_globalFlow hZ₁ hc]
  rw [heq]
  refine hW.of_isClosed_subset (hW.isClosed.inter (isClosed_iInter fun t ↦ ?_)) inter_subset_left
  exact hW.isClosed.preimage (contMDiff_globalFlow_apply hc le_rfl hZ₁ t.1).continuous

variable (I) in
/-- Smooth **Weinstein homotopy** between two exact symplectic-Lyapunov triples
$(\sigma_0, \alpha_0, \varphi_0)$ and $(\sigma_1, \alpha_1, \varphi_1)$ on $M$: a smooth family of
one-forms $A \in \Omega^1(\mathbb{R} \times M)$ and smooth function $\Phi \colon \mathbb{R} \times
M \to \mathbb{R}$ interpolating between the endpoints over $s \in [0, 1]$ such that every slice
$d\alpha_s$ is symplectic with complete Liouville field $Z_s$, every slice $\varphi_s$ is
exhausting, and away from a compact birth-death subset $K_s \subseteq M$ the gradient-like
positivity $d\varphi_s(Z_s) > 0$ holds whenever $Z_s \neq 0$. -/
@[expose]
def WeinsteinHomotopic
    (σ₀ : SmoothTwoForm I M) (α₀ : SmoothForm I M ℝ 1) (φ₀ : M → ℝ)
    (σ₁ : SmoothTwoForm I M) (α₁ : SmoothForm I M ℝ 1) (φ₁ : M → ℝ) : Prop :=
  mextDeriv α₀.1 = σ₀.1 ∧ mextDeriv α₁.1 = σ₁.1 ∧
    ∃ (A : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (Φ : ℝ × M → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ Φ ∧
      SmoothForm.mpullback (Prod.mk (0 : ℝ)) (contMDiff_const.prodMk contMDiff_id) A = α₀ ∧
      SmoothForm.mpullback (Prod.mk (1 : ℝ)) (contMDiff_const.prodMk contMDiff_id) A = α₁ ∧
      (∀ x, Φ (0, x) = φ₀ x) ∧ (∀ x, Φ (1, x) = φ₁ x) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        let α_s := SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) A
        let σ_s : SmoothTwoForm I M := mextDerivₗ I 1 α_s
        σ_s.IsNondegenerate ∧ IsExhausting (fun x ↦ Φ (s, x)) ∧
          ∃ (Z_s : (x : M) → TangentSpace I x) (K_s : Set M),
            ContMDiff I I.tangent ∞ (T% Z_s) ∧ RoughForm.interior Z_s σ_s.1 = α_s.1 ∧
              IsCompleteVectorField Z_s ∧ IsCompact K_s ∧
              ∀ x ∉ K_s, Z_s x ≠ 0 → 0 < mvfderiv I (fun y ↦ Φ (s, y)) x (Z_s x)

/-- Every Weinstein manifold structure is `WeinsteinHomotopic` to itself via the constant family
with empty birth-death locus. -/
theorem IsWeinsteinManifold.weinsteinHomotopic_refl
    {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {φ : M → ℝ}
    (h : IsWeinsteinManifold I σ α φ) : WeinsteinHomotopic I σ α φ σ α φ := by
  obtain ⟨Z, hZs, hZα, hZc, hgrad⟩ := h.exists_complete_gradientLike
  let A : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1 :=
    SmoothForm.mpullback Prod.snd contMDiff_snd α
  have hslice (s : ℝ) :
      SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) A = α := by
    apply Subtype.ext
    have hms : MDifferentiable I (𝓘(ℝ, ℝ).prod I) (Prod.mk s : M → ℝ × M) :=
      (contMDiff_const.prodMk contMDiff_id :
        ContMDiff I (𝓘(ℝ, ℝ).prod I) 1 (Prod.mk s)).mdifferentiable one_ne_zero
    have hsnd : MDifferentiable (𝓘(ℝ, ℝ).prod I) I (Prod.snd : ℝ × M → M) :=
      (contMDiff_snd : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1 _).mdifferentiable one_ne_zero
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, ← mpullback_comp hms hsnd]
    exact mpullback_id α.1
  have hσ_eq : mextDerivₗ I 1 α = σ :=
    Subtype.ext ((mextDerivₗ_apply I 1 α).trans h.mextDeriv_eq)
  refine ⟨h.mextDeriv_eq, h.mextDeriv_eq, A, fun p ↦ φ p.2,
    hgrad.contMDiff.comp contMDiff_snd, hslice 0, hslice 1, fun _ ↦ rfl, fun _ ↦ rfl,
    fun s _ ↦ ?_⟩
  dsimp only
  rw [hslice s, hσ_eq]
  exact ⟨h.isNondegenerate, h.isExhausting, Z, ∅, hZs, hZα, hZc, isCompact_empty,
    fun x _ hx0 ↦ hgrad.mvfderiv_pos x (mem_univ x) hx0⟩

/-- Symmetry of `WeinsteinHomotopic` via time reversal $s \mapsto 1 - s$. -/
theorem WeinsteinHomotopic.symm
    {σ₀ : SmoothTwoForm I M} {α₀ : SmoothForm I M ℝ 1} {φ₀ : M → ℝ}
    {σ₁ : SmoothTwoForm I M} {α₁ : SmoothForm I M ℝ 1} {φ₁ : M → ℝ}
    (h : WeinsteinHomotopic I σ₀ α₀ φ₀ σ₁ α₁ φ₁) :
    WeinsteinHomotopic I σ₁ α₁ φ₁ σ₀ α₀ φ₀ := by
  obtain ⟨hd₀, hd₁, A, Φ, hΦs, hA₀, hA₁, hΦ₀, hΦ₁, hsl⟩ := h
  let rev : ℝ × M → ℝ × M := fun p ↦ (1 - p.1, p.2)
  have hrev : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ rev :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  let A' : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1 := SmoothForm.mpullback rev hrev A
  have hslice (s : ℝ) :
      SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) A' =
        SmoothForm.mpullback (Prod.mk (1 - s)) (contMDiff_const.prodMk contMDiff_id) A := by
    apply Subtype.ext
    have hms : MDifferentiable I (𝓘(ℝ, ℝ).prod I) (Prod.mk s : M → ℝ × M) :=
      (contMDiff_const.prodMk contMDiff_id :
        ContMDiff I (𝓘(ℝ, ℝ).prod I) 1 (Prod.mk s)).mdifferentiable one_ne_zero
    have hrev₁ : MDifferentiable (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) rev :=
      (hrev.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).mdifferentiable one_ne_zero
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
      ← mpullback_comp hms hrev₁]
    rfl
  refine ⟨hd₁, hd₀, A', Φ ∘ rev, hΦs.comp hrev, ?_, ?_, ?_, ?_, fun s hs ↦ ?_⟩
  · rw [hslice 0, sub_zero, hA₁]
  · rw [hslice 1, sub_self, hA₀]
  · intro x; simpa [rev] using hΦ₁ x
  · intro x; simpa [rev] using hΦ₀ x
  · have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    dsimp only
    rw [hslice s]
    simpa [rev] using hsl (1 - s) hs'

end WeinsteinStructures

/-! ### 2. Contact Boundaries, Flow Expansion, Descending Isotropy, and Morse Bound -/

section FlowAndIsotropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Contact boundary of a Liouville cobordism**: every smooth codimension-one immersion
$\iota \colon Y \to M$ transverse to the Liouville vector field $Z$ ($\iota_Z \sigma = \alpha$) of
a Liouville cobordism pulls $\alpha$ back to a contact one-form on $Y$. -/
theorem contactBoundary_isContact {E_Y H_Y Y : Type*} [NormedAddCommGroup E_Y]
    [NormedSpace ℝ E_Y] [TopologicalSpace H_Y] {J : ModelWithCorners ℝ E_Y H_Y}
    [TopologicalSpace Y] [ChartedSpace H_Y Y] [IsManifold J ∞ Y]
    (hdim : Module.finrank ℝ E_Y + 1 = Module.finrank ℝ E)
    {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W bdryMinus bdryPlus : Set M}
    (hcob : IsLiouvilleCobordism σ α W bdryMinus bdryPlus)
    {Z : (x : M) → TangentSpace I x} (hZα : RoughForm.interior Z σ.1 = α.1)
    {ι : Y → M} (hι : ContMDiff J I ∞ ι) (hι_inj : ∀ y, Injective (mfderiv J I ι y))
    (htrans : IsTransverseAlong J Z ι) :
    (SmoothForm.mpullback ι hι α).IsContactForm := by
  have hrc : IsRestrictedContactType J σ.1 α.1 ι :=
    isRestrictedContactType_iff.mpr ⟨hcob.mextDeriv_eq, Z,
      hcob.contMDiff_of_interior_eq hZα, hZα, htrans⟩
  exact hrc.isContactType.isContactForm_mpullback hcob.isNondegenerate hι hι_inj hdim

/-- **Exponential expansion of the Liouville one-form** under the global Liouville flow:
$(\Phi_Z^t)^* \alpha = e^t \alpha$. -/
theorem mpullback_globalFlow_liouville_eq_exp_smul [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space M] {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x}
    (hdα : mextDeriv α.1 = σ.1) (hZα : RoughForm.interior Z σ.1 = α.1)
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) (hc : IsCompleteVectorField Z) (t : ℝ) :
    mpullback I I (globalFlow Z (hZ.of_le (by simp)) hc t) α.1 = Real.exp t • α.1 :=
  mpullback_globalFlow_eq_exp_smul_of_interior_eq hc (hZ.of_le (by simp))
    (α.isSmoothForm.contMDiff.mdifferentiable (by simp)) hdα hZα t

/-- **Exponential expansion of the symplectic two-form** under the global Liouville flow:
$(\Phi_Z^t)^* \sigma = e^t \sigma$. -/
theorem mpullback_globalFlow_symplectic_eq_exp_smul [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space M] {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x}
    (hdα : mextDeriv α.1 = σ.1) (hZα : RoughForm.interior Z σ.1 = α.1)
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) (hc : IsCompleteVectorField Z) (t : ℝ) :
    mpullback I I (globalFlow Z (hZ.of_le (by simp)) hc t) σ.1 = Real.exp t • σ.1 := by
  have hliouv : IsLiouvilleVectorField σ.1 Z := by
    have h1 := isLiouvilleVectorField_mextDeriv_of_interior_eq (α.isSmoothForm.of_le (by simp))
      (hZ.mdifferentiable (by simp)) (by rw [hdα, hZα])
    rwa [hdα] at h1
  exact hliouv.mpullback_globalFlow_eq_exp_smul hc (hZ.of_le (by simp))
    (σ.isSmoothForm.contMDiff.mdifferentiable (by simp)) t

/-- **Nonlinear Liouville vanishing along descending manifolds**: for any point
$x \in W^{\mathrm{s}}(p, Z)$ and tangent vector $v \in T_x M$ whose tangent-bundle pushforward
$(\Phi_Z^t(x), d\Phi_Z^t(v))$ converges to $(p, 0)$ as $t \to +\infty$, $\alpha_x(v) = 0$. -/
theorem descendingManifold_liouville_eq_zero [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x}
    (hdα : mextDeriv α.1 = σ.1) (hZα : RoughForm.interior Z σ.1 = α.1)
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) (hc : IsCompleteVectorField Z)
    {p x : M} (hx : x ∈ descendingManifold Z p) {v : TangentSpace I x}
    (hv : Tendsto (fun t : ℝ ↦
      (⟨globalFlow Z (hZ.of_le (by simp)) hc t x,
        mfderiv I I (globalFlow Z (hZ.of_le (by simp)) hc t) x v⟩ : TangentBundle I M))
      atTop (𝓝 ⟨p, 0⟩)) :
    α.1 x ![v] = 0 := by
  set hZ₁ := hZ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  set Φ := globalFlow Z hZ₁ hc
  have hlim_y : Tendsto (fun t : ℝ ↦ Φ t x) atTop (𝓝 p) := by
    simpa [Φ, flowOf_eq_globalFlow hZ₁ hc] using hx.2
  have hval_lim : Tendsto (fun t : ℝ ↦ α.1 (Φ t x) ![mfderiv I I (Φ t) x v]) atTop (𝓝 0) := by
    have h := (α.isSmoothForm.of_le (by simp)).tendsto_apply hlim_y
      (v := fun t _ ↦ mfderiv I I (Φ t) x v) (v₀ := fun _ ↦ 0) (fun _ ↦ hv)
    have h0 : α.1 p (fun _ : Fin 1 ↦ (0 : TangentSpace I p)) = 0 :=
      (α.1 p).toContinuousMultilinearMap.map_coord_zero 0 rfl
    refine (h0 ▸ h).congr fun t ↦ ?_
    congr 1; ext i; fin_cases i; rfl
  have hscale (t : ℝ) :
      α.1 x ![v] = Real.exp (-t) * α.1 (Φ t x) ![mfderiv I I (Φ t) x v] := by
    have hp := congrArg (fun η : RoughForm I M ℝ 1 ↦ η x ![v])
      (mpullback_globalFlow_liouville_eq_exp_smul hdα hZα hZ hc t)
    have hm : (mpullback I I (Φ t) α.1) x ![v] = α.1 (Φ t x) ![mfderiv I I (Φ t) x v] := by
      simp only [mpullback_apply]; congr 1; ext i; fin_cases i; rfl
    rw [hm] at hp
    change α.1 (Φ t x) ![mfderiv I I (Φ t) x v] = Real.exp t * α.1 x ![v] at hp
    rw [hp, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have htend : Tendsto (fun _ : ℝ ↦ α.1 x ![v]) atTop (𝓝 0) := by
    simpa [← hscale] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul hval_lim
  exact tendsto_const_nhds_iff.mp htend

/-- Along every trajectory in `descendingManifold Z p` of a zero $Z(p) = 0$, the Liouville form
annihilates the Liouville vector field itself: $\alpha_x(Z_x) = 0$. -/
theorem descendingManifold_liouville_self_eq_zero [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space M] {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x}
    (hdα : mextDeriv α.1 = σ.1) (hZα : RoughForm.interior Z σ.1 = α.1)
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) (hc : IsCompleteVectorField Z)
    {p x : M} (hp : Z p = 0) (hx : x ∈ descendingManifold Z p) :
    α.1 x ![Z x] = 0 := by
  refine descendingManifold_liouville_eq_zero hdα hZα hZ hc hx ?_
  set hZ₁ := hZ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hlim_y : Tendsto (fun t : ℝ ↦ globalFlow Z hZ₁ hc t x) atTop (𝓝 p) := by
    simpa [flowOf_eq_globalFlow hZ₁ hc] using hx.2
  have hcont : Continuous (fun y : M ↦ (⟨y, Z y⟩ : TangentBundle I M)) := hZ.continuous
  have hpush (t : ℝ) :
      (⟨globalFlow Z hZ₁ hc t x, mfderiv I I (globalFlow Z hZ₁ hc t) x (Z x)⟩ :
        TangentBundle I M) = ⟨globalFlow Z hZ₁ hc t x, Z (globalFlow Z hZ₁ hc t x)⟩ := by
    rw [mfderiv_globalFlow_apply_self hZ₁ hc t x]
  have h1 : Tendsto (fun t : ℝ ↦
      (⟨globalFlow Z hZ₁ hc t x, Z (globalFlow Z hZ₁ hc t x)⟩ : TangentBundle I M))
      atTop (𝓝 ⟨p, 0⟩) := by
    rw [← hp]
    exact (hcont.tendsto p).comp hlim_y
  exact h1.congr fun t ↦ (hpush t).symm

/-- **Nonlinear symplectic isotropy of descending manifolds**: for any point
$x \in W^{\mathrm{s}}(p, Z)$ and tangent vectors $v, w \in T_x M$ whose tangent-bundle pushforwards
under $\Phi_Z^t$ converge to $(p, 0)$ as $t \to +\infty$, $\sigma_x(v, w) = 0$. -/
theorem descendingManifold_symplectic_eq_zero [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x}
    (hdα : mextDeriv α.1 = σ.1) (hZα : RoughForm.interior Z σ.1 = α.1)
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) (hc : IsCompleteVectorField Z)
    {p x : M} (hx : x ∈ descendingManifold Z p) {v w : TangentSpace I x}
    (hv : Tendsto (fun t : ℝ ↦
      (⟨globalFlow Z (hZ.of_le (by simp)) hc t x,
        mfderiv I I (globalFlow Z (hZ.of_le (by simp)) hc t) x v⟩ : TangentBundle I M))
      atTop (𝓝 ⟨p, 0⟩))
    (hw : Tendsto (fun t : ℝ ↦
      (⟨globalFlow Z (hZ.of_le (by simp)) hc t x,
        mfderiv I I (globalFlow Z (hZ.of_le (by simp)) hc t) x w⟩ : TangentBundle I M))
      atTop (𝓝 ⟨p, 0⟩)) :
    σ.1 x ![v, w] = 0 := by
  set hZ₁ := hZ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  set Φ := globalFlow Z hZ₁ hc
  have hlim_y : Tendsto (fun t : ℝ ↦ Φ t x) atTop (𝓝 p) := by
    simpa [Φ, flowOf_eq_globalFlow hZ₁ hc] using hx.2
  have hval_lim : Tendsto (fun t : ℝ ↦
      σ.1 (Φ t x) ![mfderiv I I (Φ t) x v, mfderiv I I (Φ t) x w]) atTop (𝓝 0) := by
    have hvec (j : Fin 2) : Tendsto (fun t : ℝ ↦
        (⟨Φ t x, ![mfderiv I I (Φ t) x v, mfderiv I I (Φ t) x w] j⟩ : TangentBundle I M))
        atTop (𝓝 ⟨p, 0⟩) := by
      fin_cases j
      · exact hv
      · exact hw
    have h := (σ.isSmoothForm.of_le (by simp)).tendsto_apply hlim_y
      (v := fun t i ↦ ![mfderiv I I (Φ t) x v, mfderiv I I (Φ t) x w] i)
      (v₀ := fun _ ↦ 0) hvec
    have h0 : σ.1 p (fun _ : Fin 2 ↦ (0 : TangentSpace I p)) = 0 :=
      (σ.1 p).toContinuousMultilinearMap.map_coord_zero 0 rfl
    exact h0 ▸ h
  have hscale (t : ℝ) :
      σ.1 x ![v, w] =
        Real.exp (-t) * σ.1 (Φ t x) ![mfderiv I I (Φ t) x v, mfderiv I I (Φ t) x w] := by
    have hp := congrArg (fun η : RoughForm I M ℝ 2 ↦ η x ![v, w])
      (mpullback_globalFlow_symplectic_eq_exp_smul hdα hZα hZ hc t)
    have hm : (mpullback I I (Φ t) σ.1) x ![v, w] =
        σ.1 (Φ t x) ![mfderiv I I (Φ t) x v, mfderiv I I (Φ t) x w] := by
      simp only [mpullback_apply]; congr 1; ext i; fin_cases i <;> rfl
    rw [hm] at hp
    change σ.1 (Φ t x) ![mfderiv I I (Φ t) x v, mfderiv I I (Φ t) x w] =
      Real.exp t * σ.1 x ![v, w] at hp
    rw [hp, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have htend : Tendsto (fun _ : ℝ ↦ σ.1 x ![v, w]) atTop (𝓝 0) := by
    simpa [← hscale] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul hval_lim
  exact tendsto_const_nhds_iff.mp htend

/-- **Weinstein's middle-dimensional Morse index bound on open Weinstein manifolds**: on a
$2n$-dimensional boundaryless smooth manifold, every critical point $p \in M$ of $\varphi$ on a
Weinstein manifold $(M, \sigma, \alpha, \varphi)$ satisfies $\mathrm{ind}_p(\varphi) \le n$. -/
theorem morseIndex_le_halfDim [I.Boundaryless] [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {φ : M → ℝ}
    (h : IsWeinsteinManifold I σ α φ) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n)
    {p : M} (hcrit : mfderiv I 𝓘(ℝ) φ p = 0) :
    manifoldMorseIndex I φ p ≤ n := by
  obtain ⟨Z, -, hZα, -, hgrad⟩ := h.exists_complete_gradientLike
  have hpZ : Z p = 0 := ((Set.ext_iff.mp hgrad.zero_locus_eq p).mpr ⟨mem_univ p, hcrit⟩).2
  rw [hgrad.manifoldMorseIndex_eq_finrank_stableSubspace (mem_univ p) hpZ]
  have hliouv : IsLiouvilleVectorField σ.1 Z := h.isLiouvilleVectorField hZα
  let ω_p : SymplecticForm E :=
    (h.isNondegenerate.symplecticFormAt p).transport (LinearEquiv.refl ℝ E)
  have hω_apply (u v : E) : ω_p u v = σ.1 p ![u, v] := by
    let u' : TangentSpace I p := u
    let v' : TangentSpace I p := v
    exact (SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply
      h.isNondegenerate p u' v').trans (SmoothBundleForm.eval₂_apply σ p u' v')
  exact finrank_stableSubspace_le_of_eq_two_mul ω_p (fun u v ↦ by
    simp only [hω_apply]; exact liouville_derivation_at_zero hliouv hpZ u v) hdim

/-- **Compactness obstruction for Weinstein manifolds**: no nonempty compact boundaryless smooth
$2n$-manifold ($n \ge 1$) admits a Weinstein manifold structure. -/
theorem not_isWeinsteinManifold_of_compactSpace [I.Boundaryless] [FiniteDimensional ℝ E]
    [CompactSpace M] [Nonempty M] {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank ℝ E = 2 * n)
    (σ : SmoothTwoForm I M) (α : SmoothForm I M ℝ 1) (φ : M → ℝ) :
    ¬ IsWeinsteinManifold I σ α φ := fun h ↦ by
  obtain ⟨Z, -, -, -, hgrad⟩ := h.exists_complete_gradientLike
  obtain ⟨p, -, hp_min⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty hgrad.contMDiff.neg.continuous.continuousOn
  have hmin : IsLocalMin (-φ) p := hp_min.isLocalMin univ_mem
  have hcrit_neg : p ∈ criticalPoints I (-φ) := hmin.mem_criticalPoints
  have hcrit : mfderiv I 𝓘(ℝ) φ p = 0 :=
    mem_criticalPoints_iff_mfderiv_eq_zero.mp (by rwa [criticalPoints_neg] at hcrit_neg)
  have hpZ : Z p = 0 := ((Set.ext_iff.mp hgrad.zero_locus_eq p).mpr ⟨mem_univ p, hcrit⟩).2
  have hnd : IsManifoldNondegenerateCriticalPoint I φ p :=
    hgrad.nonDegenerate_zero p (mem_univ p) hpZ
  have hidx_neg : manifoldMorseIndex I (-φ) p = 0 :=
    manifoldMorseIndex_eq_zero_of_isLocalMin
      (hgrad.contMDiff.neg.contMDiffAt.of_le (by simp)) hmin
  have hsum := hnd.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  rw [hidx_neg, zero_add, hdim] at hsum
  have hle := morseIndex_le_halfDim h hdim hcrit
  omega

end FlowAndIsotropy

/-! ### 3. Nonlinear Weinstein Handle Core, Subcritical Unit Ball, and Cotangent Skeleton -/

section HandleAndCotangent

private abbrev HandleSpace (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

private abbrev handleVecField (n k : ℕ) :
    (x : HandleSpace n) → TangentSpace 𝓘(ℝ, HandleSpace n) x :=
  fun x ↦ weinsteinHandleField n k x

private def handleFlowCurve (n k : ℕ) (x : HandleSpace n) (t : ℝ) : HandleSpace n :=
  (WithLp.toLp 2 fun i : Fin n ↦ Real.exp ((if (i : ℕ) < k then -1 else (2⁻¹ : ℝ)) * t) * x.1 i,
    WithLp.toLp 2 fun i : Fin n ↦ Real.exp ((if (i : ℕ) < k then 2 else (2⁻¹ : ℝ)) * t) * x.2 i)

private theorem isMIntegralCurve_handleFlowCurve (n k : ℕ) (x : HandleSpace n) :
    IsMIntegralCurve (I := 𝓘(ℝ, HandleSpace n))
      (handleFlowCurve n k x) (handleVecField n k) := by
  intro t
  let L := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  have h1 : HasDerivAt (fun s : ℝ ↦ (handleFlowCurve n k x s).1)
      (weinsteinHandleField n k (handleFlowCurve n k x t)).1 t := by
    have hpi : HasDerivAt
        (fun s : ℝ ↦ fun i : Fin n ↦
          Real.exp ((if (i : ℕ) < k then -1 else (2⁻¹ : ℝ)) * s) * x.1 i)
        (fun i : Fin n ↦ (weinsteinHandleField n k (handleFlowCurve n k x t)).1 i) t := by
      rw [hasDerivAt_pi]
      intro i
      rw [weinsteinHandleField_fst_apply]
      dsimp only [handleFlowCurve]
      by_cases hik : (i : ℕ) < k
      · simp only [hik, ↓reduceIte, neg_one_mul]
        simpa [hik, mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_id t).neg.exp.mul_const (x.1 i))
      · simp only [hik, ↓reduceIte]
        simpa [hik, mul_assoc, mul_comm, mul_left_comm] using
          (((hasDerivAt_id t).const_mul (2⁻¹ : ℝ)).exp.mul_const (x.1 i))
    exact L.hasFDerivAt.comp_hasDerivAt t hpi
  have h2 : HasDerivAt (fun s : ℝ ↦ (handleFlowCurve n k x s).2)
      (weinsteinHandleField n k (handleFlowCurve n k x t)).2 t := by
    have hpi : HasDerivAt
        (fun s : ℝ ↦ fun i : Fin n ↦
          Real.exp ((if (i : ℕ) < k then 2 else (2⁻¹ : ℝ)) * s) * x.2 i)
        (fun i : Fin n ↦ (weinsteinHandleField n k (handleFlowCurve n k x t)).2 i) t := by
      rw [hasDerivAt_pi]
      intro i
      rw [weinsteinHandleField_snd_apply]
      dsimp only [handleFlowCurve]
      by_cases hik : (i : ℕ) < k
      · simp only [hik, ↓reduceIte]
        simpa [hik, mul_assoc, mul_comm, mul_left_comm] using
          (((hasDerivAt_id t).const_mul (2 : ℝ)).exp.mul_const (x.2 i))
      · simp only [hik, ↓reduceIte]
        simpa [hik, mul_assoc, mul_comm, mul_left_comm] using
          (((hasDerivAt_id t).const_mul (2⁻¹ : ℝ)).exp.mul_const (x.2 i))
    exact L.hasFDerivAt.comp_hasDerivAt t hpi
  exact (h1.prodMk h2).hasFDerivAt.hasMFDerivAt

private theorem isCompleteVectorField_weinsteinHandleField (n k : ℕ) :
    IsCompleteVectorField (I := 𝓘(ℝ, HandleSpace n)) (handleVecField n k) :=
  (isCompleteVectorField_iff_exists_isMIntegralCurve (I := 𝓘(ℝ, HandleSpace n))
    (contMDiff_vectorSpace_iff_contDiff.2
      ((weinsteinHandleField n k).contDiff.of_le le_top))).mpr fun x ↦
    ⟨handleFlowCurve n k x, by ext i <;> simp [handleFlowCurve],
      isMIntegralCurve_handleFlowCurve n k x⟩

private theorem flowOf_weinsteinHandleField_eq (n k : ℕ) (t : ℝ) (x : HandleSpace n) :
    flowOf (I := 𝓘(ℝ, HandleSpace n)) (handleVecField n k) t x = handleFlowCurve n k x t := by
  have hsm : ContMDiff 𝓘(ℝ, HandleSpace n) (𝓘(ℝ, HandleSpace n)).tangent 1
      (T% (handleVecField n k)) :=
    contMDiff_vectorSpace_iff_contDiff.2 ((weinsteinHandleField n k).contDiff.of_le le_top)
  have h0 : handleFlowCurve n k x 0 = x := by ext i <;> simp [handleFlowCurve]
  simpa only [h0] using
    flowOf_eq_of_isMIntegralCurve hsm (isMIntegralCurve_handleFlowCurve n k x) t

/-- **Nonlinear descending manifold of the Weinstein $k$-handle**: the global descending manifold
`descendingManifold (fun x ↦ weinsteinHandleField n k x) 0` coincides as a set in
$\mathbb{R}^n \times \mathbb{R}^n$ with the linear isotropic core
`Symplectic.weinsteinHandleCore n k`. -/
theorem descendingManifold_weinsteinHandleField_eq_core (n k : ℕ) :
    descendingManifold (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
      (fun x ↦ weinsteinHandleField n k x) 0 = (weinsteinHandleCore n k : Set _) := by
  ext x
  change x ∈ descendingManifold (I := 𝓘(ℝ, HandleSpace n)) (handleVecField n k) 0 ↔
    x ∈ (weinsteinHandleCore n k : Set _)
  rw [mem_descendingManifold_of_isComplete_iff (isCompleteVectorField_weinsteinHandleField n k),
    SetLike.mem_coe, mem_weinsteinHandleCore_iff]
  simp only [flowOf_weinsteinHandleField_eq]
  constructor
  · intro htend
    have h1 := (continuous_fst.tendsto (0 : HandleSpace n)).comp htend
    have h2 := (continuous_snd.tendsto (0 : HandleSpace n)).comp htend
    refine ⟨?_, fun i hi ↦ ?_⟩
    · ext i
      have hi2 : Tendsto (fun t : ℝ ↦ (handleFlowCurve n k x t).2 i) atTop (𝓝 0) :=
        (PiLp.continuous_apply 2 _ i).tendsto 0 |>.comp h2
      by_contra hne
      set c : ℝ := if (i : ℕ) < k then 2 else 2⁻¹
      have hc_pos : 0 < c := by dsimp [c]; split_ifs <;> norm_num
      have hbig : Tendsto (fun t : ℝ ↦ |(handleFlowCurve n k x t).2 i|) atTop atTop := by
        have h' : Tendsto (fun t : ℝ ↦ Real.exp (c * t) * |x.2 i|) atTop atTop :=
          Tendsto.atTop_mul_const (abs_pos.mpr hne)
            (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc_pos))
        refine h'.congr fun t ↦ ?_
        dsimp only [handleFlowCurve, c]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hzero : Tendsto (fun t : ℝ ↦ |(handleFlowCurve n k x t).2 i|) atTop (𝓝 0) := by
        simpa only [Function.comp_def, abs_zero] using
          continuous_abs.continuousAt.tendsto.comp hi2
      exact not_tendsto_atTop_of_tendsto_nhds hzero hbig
    · have hi1 : Tendsto (fun t : ℝ ↦ (handleFlowCurve n k x t).1 i) atTop (𝓝 0) :=
        (PiLp.continuous_apply 2 _ i).tendsto 0 |>.comp h1
      have hnot : ¬ (i : ℕ) < k := not_lt.mpr hi
      by_contra hne
      have hbig : Tendsto (fun t : ℝ ↦ |(handleFlowCurve n k x t).1 i|) atTop atTop := by
        have h' : Tendsto (fun t : ℝ ↦ Real.exp (2⁻¹ * t) * |x.1 i|) atTop atTop :=
          Tendsto.atTop_mul_const (abs_pos.mpr hne)
            (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num)))
        refine h'.congr fun t ↦ ?_
        dsimp only [handleFlowCurve]
        simp only [hnot, ↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hzero : Tendsto (fun t : ℝ ↦ |(handleFlowCurve n k x t).1 i|) atTop (𝓝 0) := by
        simpa only [Function.comp_def, abs_zero] using
          continuous_abs.continuousAt.tendsto.comp hi1
      exact not_tendsto_atTop_of_tendsto_nhds hzero hbig
  · rintro ⟨hx2, hx1⟩
    rw [Prod.tendsto_iff]
    refine ⟨?_, ?_⟩
    · have hpi : Tendsto (fun t : ℝ ↦ fun i : Fin n ↦
          Real.exp ((if (i : ℕ) < k then -1 else (2⁻¹ : ℝ)) * t) * x.1 i) atTop (𝓝 0) := by
        rw [tendsto_pi_nhds]
        intro i
        by_cases hik : (i : ℕ) < k
        · simp only [hik, ↓reduceIte, neg_one_mul, Pi.zero_apply]
          simpa using
            (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (x.1 i)
        · simp [hik, hx1 i (not_lt.mp hik)]
      have heq0 : (EuclideanSpace.equiv (Fin n) ℝ).symm 0 = 0 := map_zero _
      refine (heq0 ▸ ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.tendsto 0).comp hpi).congr
        fun t ↦ rfl
    · have h0 : (fun t : ℝ ↦ (handleFlowCurve n k x t).2) = fun _ ↦ 0 := by
        ext t i; simp [handleFlowCurve, hx2]
      simp [h0]

/-- **Standard $2n$-dimensional index-$k$ Weinstein handle model** ($k \le n$): packages the
Liouville derivation identity, gradient-like Lyapunov property, exact Morse index $k$ at the
origin, nonlinear descending core equality `descendingManifold = weinsteinHandleCore n k` of
dimension $k$, isotropic core, and coisotropic complementary cocore. -/
theorem standardHandleModel {n k : ℕ} (hk : k ≤ n) :
    mextDeriv (weinsteinHandlePrimitive n k).1 =
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth.1 ∧
      IsGradientLikeLiouville 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        (fun x ↦ weinsteinHandleField n k x) (weinsteinHandleLyapunov n k) univ ∧
      morseIndex (weinsteinHandleLyapunov n k) 0 = k ∧
      descendingManifold (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
        (fun x ↦ weinsteinHandleField n k x) 0 = (weinsteinHandleCore n k : Set _) ∧
      Module.finrank ℝ (weinsteinHandleCore n k) = k ∧
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsIsotropic (weinsteinHandleCore n k) ∧
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsCoisotropic
        (weinsteinHandleCocore n k) :=
  ⟨mextDeriv_weinsteinHandlePrimitive n k,
    isGradientLikeLiouville_weinsteinHandle n k,
    morseIndex_weinsteinHandleLyapunov_zero hk,
    descendingManifold_weinsteinHandleField_eq_core n k,
    finrank_weinsteinHandleCore hk,
    isIsotropic_weinsteinHandleCore n k,
    isCoisotropic_weinsteinHandleCocore n k⟩

/-- **Global Euclidean Weinstein manifold structure**: $(\mathbb{R}^n \times \mathbb{R}^n,
\omega_{\mathrm{std}}, \lambda_0, \varphi_0)$ is an open Weinstein manifold for every $n \in
\mathbb{N}$. -/
theorem euclideanSpace_isWeinsteinManifold (n : ℕ) :
    IsWeinsteinManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth
      (weinsteinHandlePrimitive n 0) (weinsteinHandleLyapunov n 0) where
  isNondegenerate :=
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).isSymplectic_constSmooth.isNondegenerate
  mextDeriv_eq := mextDeriv_weinsteinHandlePrimitive n 0
  isExhausting c := by
    have h0 (x : HandleSpace n) :
        weinsteinHandleLyapunov n 0 x = (4⁻¹ : ℝ) * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) := by
      rw [weinsteinHandleLyapunov_eq_sum]
      simp only [not_lt_zero, ↓reduceIte, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
        ← Finset.mul_sum, ← Finset.sum_add_distrib]
    let R := Real.sqrt (max (4 * c) 0)
    refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).of_isClosed_subset
      (isClosed_le (contDiff_weinsteinHandleLyapunov n 0).continuous continuous_const) ?_
    intro x hx
    simp only [mem_ofPred_eq, h0] at hx
    have hle : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ max (4 * c) 0 :=
      le_max_of_le_left (by linarith)
    have hR2 : R ^ 2 = max (4 * c) 0 := Real.sq_sqrt (le_max_right _ _)
    simp only [mem_prod, mem_closedBall_zero_iff]
    refine ⟨?_, ?_⟩
    · have h1 : ‖x.1‖ ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg ‖x.2‖]
      nlinarith [norm_nonneg x.1, Real.sqrt_nonneg (max (4 * c) 0)]
    · have h2 : ‖x.2‖ ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg ‖x.1‖]
      nlinarith [norm_nonneg x.2, Real.sqrt_nonneg (max (4 * c) 0)]
  exists_complete_gradientLike :=
    ⟨handleVecField n 0,
      contMDiff_vectorSpace_iff_contDiff.2 (weinsteinHandleField n 0).contDiff,
      interior_weinsteinHandleField n 0,
      isCompleteVectorField_weinsteinHandleField n 0,
      isGradientLikeLiouville_weinsteinHandle n 0⟩

/-- **Subcritical unit-ball Weinstein domain and singleton skeleton** ($n \ge 1$): the unit ball
`weinsteinUnitBall n` in $\mathbb{R}^{2n}$ is a subcritical Weinstein domain whose Weinstein
skeleton under `weinsteinHandleField n 0` is `{(0, 0)}`. -/
theorem standardBall_subcriticalWeinstein {n : ℕ} (hn : 1 ≤ n) :
    IsSubcriticalDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth
        (weinsteinHandlePrimitive n 0) (weinsteinHandleLyapunov n 0) (weinsteinUnitBall n) n ∧
      weinsteinSkeleton (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
        (fun x ↦ weinsteinHandleField n 0 x) (weinsteinUnitBall n) = {0} := by
  have hdim : Module.finrank ℝ (HandleSpace n) = 2 * n := by
    rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin, two_mul]
  refine ⟨⟨hdim, isWeinsteinDomain_weinsteinUnitBall n, fun p _ hcrit ↦ ?_⟩, ?_⟩
  · have hgrad := isGradientLikeLiouville_weinsteinHandle n 0
    have hpZ : weinsteinHandleField n 0 p = 0 :=
      ((Set.ext_iff.mp hgrad.zero_locus_eq p).mpr ⟨mem_univ p, hcrit⟩).2
    have hp0 : p = 0 := by
      ext i
      · have h1 := congrArg (fun q : HandleSpace n ↦ q.1 i) hpZ
        simp only [weinsteinHandleField_fst_apply, not_lt_zero, ↓reduceIte, Prod.fst_zero,
          PiLp.zero_apply] at h1 ⊢
        linarith
      · have h2 := congrArg (fun q : HandleSpace n ↦ q.2 i) hpZ
        simp only [weinsteinHandleField_snd_apply, not_lt_zero, ↓reduceIte, Prod.snd_zero,
          PiLp.zero_apply] at h2 ⊢
        linarith
    subst hp0
    rw [manifoldMorseIndex_modelSpace, morseIndex_weinsteinHandleLyapunov_zero (Nat.zero_le n)]
    exact hn
  · ext x
    change x ∈ weinsteinSkeleton (I := 𝓘(ℝ, HandleSpace n)) (handleVecField n 0)
      (weinsteinUnitBall n) ↔ x ∈ ({0} : Set (HandleSpace n))
    rw [mem_weinsteinSkeleton_iff, mem_singleton_iff]
    simp only [(isCompleteVectorField_weinsteinHandleField n 0).mem_flowDomain, true_and,
      flowOf_weinsteinHandleField_eq, mem_weinsteinUnitBall_iff]
    constructor
    · rintro ⟨_, hflow⟩
      by_contra hne
      have hpos : 0 < ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
        rcases not_and_or.mp (Prod.ext_iff.not.mp hne) with h1 | h2
        · exact add_pos_of_pos_of_nonneg
            (sq_pos_of_pos (norm_pos_iff.mpr (by simpa using h1))) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos
            (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr (by simpa using h2)))
      let t₀ : ℝ := max 1 (Real.log (2 / (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2)))
      have ht₀ : 0 < t₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hle := hflow t₀ ht₀
      have hnorm_scale :
          ‖(handleFlowCurve n 0 x t₀).1‖ ^ 2 + ‖(handleFlowCurve n 0 x t₀).2‖ ^ 2 =
            Real.exp t₀ * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) := by
        have hfst : (handleFlowCurve n 0 x t₀).1 = Real.exp (2⁻¹ * t₀) • x.1 := by
          ext i; simp [handleFlowCurve]
        have hsnd : (handleFlowCurve n 0 x t₀).2 = Real.exp (2⁻¹ * t₀) • x.2 := by
          ext i; simp [handleFlowCurve]
        rw [hfst, hsnd, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_pow, mul_pow, ← mul_add, ← Real.exp_nat_mul]
        congr 2; ring
      rw [hnorm_scale] at hle
      have hexp_ge : 2 / (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) ≤ Real.exp t₀ := by
        rw [← Real.exp_log (div_pos two_pos hpos)]
        exact Real.exp_le_exp.mpr (le_max_right _ _)
      have h2le : 2 ≤ Real.exp t₀ * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) := by
        have hm := mul_le_mul_of_nonneg_right hexp_ge hpos.le
        rwa [div_mul_cancel₀ _ hpos.ne'] at hm
      linarith
    · rintro rfl
      refine ⟨by simp, fun t _ ↦ ?_⟩
      have h0 : handleFlowCurve n 0 0 t = 0 := by ext i <;> simp [handleFlowCurve]
      simp [h0]

/-- **Cotangent codisc Liouville domain, cosphere contact boundary, and zero-section skeleton**:
for any compact Hausdorff boundaryless smooth Riemannian manifold $M$, the unit codisc bundle
$D^* M \subseteq T^* M$ is a Liouville domain with contact cosphere boundary $S^* M$, and its
skeleton under the radial Euler field $Z = p\,\partial_p$ equals the zero section $0_M$. -/
theorem cotangentBundle_weinstein {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsLiouvilleDomain (CotangentBundle.symplecticForm I M) (-CotangentBundle.liouvilleForm I M)
        (CotangentBundle.codiscBundle I M) ∧
      (SmoothForm.mpullback
        (Subtype.val : CotangentBundle.cosphereBundle I M → CotangentBundle I M)
        (CotangentBundle.isSmoothEmbedding_coe_cosphereBundle (I := I) (M := M)).contMDiff
        (-CotangentBundle.liouvilleForm I M)).IsContactForm ∧
      weinsteinSkeleton (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (vectorBundleEulerField I)
        (CotangentBundle.codiscBundle I M) =
        Set.range (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) := by
  refine ⟨CotangentBundle.isLiouvilleDomain_codiscBundle,
    CotangentBundle.isContactForm_mpullback_neg_liouvilleForm_cosphereBundle, ?_⟩
  have hc := isCompleteVectorField_vectorBundleEulerField (I := I)
    (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (F := E →L[ℝ] ℝ)
  have hflow_eq (t : ℝ) (z : CotangentBundle I M) :
      flowOf (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (vectorBundleEulerField I) t z =
        ⟨z.proj, Real.exp t • z.2⟩ := by
    have hsm := contMDiff_vectorBundleEulerField (I := I) (F := E →L[ℝ] ℝ)
      (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (m := 1)
    have hcurve := globalFlow_eq_of_isMIntegralCurve hsm hc
      (isMIntegralCurve_vectorBundleEulerField z) t
    simp only [Real.exp_zero, one_smul] at hcurve
    rw [flowOf_apply, ← globalFlow_apply hsm hc, hcurve]
  ext z
  rw [mem_weinsteinSkeleton_iff]
  simp only [hc.mem_flowDomain, true_and, hflow_eq, CotangentBundle.mem_codiscBundle,
    (NormedSpace.toNormSMulClass (𝕜 := ℝ) (E := TangentSpace I z.proj →L[ℝ] ℝ)).norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  constructor
  · rintro ⟨_, hfor⟩
    have hz0 : z.2 = 0 := by
      by_contra hne
      have hpos : 0 < ‖z.2‖ := by
        let _ : NormedAddCommGroup (TangentSpace I z.proj →L[ℝ] ℝ) := inferInstance
        exact norm_pos_iff.mpr hne
      let t₀ : ℝ := max 1 (Real.log (2 / ‖z.2‖))
      have ht₀ : 0 < t₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hle := hfor t₀ ht₀
      have hexp_ge : 2 / ‖z.2‖ ≤ Real.exp t₀ := by
        rw [← Real.exp_log (div_pos two_pos hpos)]
        exact Real.exp_le_exp.mpr (le_max_right _ _)
      have h2le : 2 ≤ Real.exp t₀ * ‖z.2‖ := by
        have hm := mul_le_mul_of_nonneg_right hexp_ge hpos.le
        rwa [div_mul_cancel₀ _ hpos.ne'] at hm
      linarith
    cases z with | mk q p =>
      change p = 0 at hz0
      subst hz0
      exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩
    have hz : ‖(zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q).snd‖ = 0 :=
      (ContinuousLinearMap.opNorm_zero_iff _).2 rfl
    rw [hz]
    exact ⟨zero_le_one, fun _ _ ↦ by simp⟩

end HandleAndCotangent

/-! ### 4. Stein Plurisubharmonic Index Bound -/

section SteinWeinstein

/-- **Real Morse index bound for strictly plurisubharmonic functions**: on any $C^\infty$ complex
manifold $V$ modeled on a finite-dimensional complex normed space $E$, every critical point of a
smooth strictly plurisubharmonic function $\varphi \colon V \to \mathbb{R}$ has real Morse index at
most $\dim_{\mathbb{C}} E$. -/
theorem stein_psh_morseIndex_le_complexDim {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    {φ : V → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) {x : V}
    (hpsh : IsManifoldStrictlyPlurisubharmonicAt E φ x) (hcrit : mvfderiv 𝓘(ℝ, E) φ x = 0) :
    manifoldMorseIndex 𝓘(ℝ, E) φ x ≤ Module.finrank ℂ E :=
  hpsh.manifoldMorseIndex_le (hφ.contMDiffAt.of_le (by simp)) hcrit

end SteinWeinstein

end WeinsteinManifold
