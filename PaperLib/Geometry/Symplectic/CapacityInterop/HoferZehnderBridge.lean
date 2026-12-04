module

public import PaperLib.Geometry.Symplectic.Cohomology
public import PaperLib.Geometry.Symplectic.ExactSymplectomorphism
public import PaperLib.Geometry.SymplecticContact.HoferRigidity
public import PaperLib.Geometry.SymplecticFloer.SymplecticCapacity
public import TauCeti.Geometry.Symplectic.Capacity.HoferZehnder
public import TauCeti.Geometry.Symplectic.Capacity.Monotonicity
public import TauCeti.Geometry.Symplectic.Capacity.Relative
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
public import TauCeti.Geometry.Symplectic.Manifold.Rescale

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Symplectic Capacity Axioms, Hofer–Zehnder Bridges, and Displacement Energy

Cross-stack interoperability bridge connecting manifold-level $\pi_1$-sensitive Hofer–Zehnder
capacities (`TauCeti.SmoothTwoForm.contractibleHZCapacity`, `relContractibleHZCapacity`, and the
almost-existence monotonicity criterion), exact symplectomorphisms and de Rham cohomology
(`PaperLib.Symplectic.exactSymplectomorphismSubgroup`,
`TauCeti.SmoothTwoForm.IsSymplectic.ne_neg_mextDerivₗ`), Euclidean symplectic capacities
(`TauCeti.SymplecticCapacity`, Gromov width, cylindrical capacity, and Euclidean Hofer–Zehnder
capacity), and Hofer displacement energy built from `TauCeti.SmoothTwoForm.hoferNorm`.

## Main declarations

* `Symplectic.CapacityInterop.IsPiOneInjectiveInclusion`: $\pi_1$-injectivity predicate for subset
  inclusions $W_1 \subseteq W_2$, automatically satisfied whenever $W_1$ is contractible.
* `Symplectic.CapacityInterop.AbstractSymplecticCapacity`: universe-polymorphic axiomatic
  symplectic capacity interface on a smooth manifold $(M, I)$, recording $\pi_1$-injective
  monotonicity, symplectomorphism invariance, and signed conformality
  $c(M, \alpha\sigma) = |\alpha|\,c(M, \sigma)$ for $\alpha \neq 0$.
* `Symplectic.CapacityInterop.contractibleHZCapacity_smul_abs`,
  `Symplectic.CapacityInterop.relContractibleHZCapacity_smul_abs`,
  `Symplectic.CapacityInterop.contractibleHZCapacity_mono_of_isPiOneInjective`: full signed
  conformality and $\pi_1$-injective / contractible-subset monotonicity of `TauCeti`'s
  Hofer–Zehnder capacities.
* `Symplectic.CapacityInterop.contractibleHZAbstractCapacity`,
  `Symplectic.CapacityInterop.hoferZehnder_satisfies_monotonicity_conformality`: packaging of
  `contractibleHZCapacity` as an `AbstractSymplecticCapacity`.
* `Symplectic.CapacityInterop.exactSymplectomorphism_preserves_hzCapacity`,
  `Symplectic.CapacityInterop.exactSymplectomorphism_preserves_relHZCapacity`: invariance of
  absolute and relative Hofer–Zehnder capacities under exact symplectomorphisms, paired with the
  cohomological non-exactness contrast on closed symplectic manifolds.
* `Symplectic.CapacityInterop.relCapacity_le_ambient_hzCapacity`,
  `Symplectic.CapacityInterop.ae_closedCharacteristic_of_contractibleHZCapacity_ne_top`: bridge
  from ambient finite Hofer–Zehnder capacity to relative capacity bounds and almost-existence of
  contractible closed characteristics.
* `Symplectic.CapacityInterop.symplecticNonSqueezing_from_normalizedCapacity`: Gromov
  non-squeezing $r \le R$ deduced directly from any normalized symplectic capacity, instantiated
  on `TauCeti.hoferZehnderSymplecticCapacity`.
* `Symplectic.CapacityInterop.displacementEnergy`,
  `Symplectic.CapacityInterop.hoferNorm_smul_abs`,
  `Symplectic.CapacityInterop.displacementEnergy_smul_abs`,
  `Symplectic.CapacityInterop.displacementEnergy_capacity_inequality`: canonical Hofer
  displacement energy from `TauCeti.SmoothTwoForm.hoferNorm`, its signed conformality and
  symplectomorphism invariance, Hofer-oscillation characterization of Hofer–Zehnder capacity,
  and Liouville half-volume non-displaceability rigidity.
-/

public section

noncomputable section

open Filter Function Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Pointwise

namespace Symplectic.CapacityInterop

/-! ### 1. $\pi_1$-Injective Inclusions and Axiomatic Symplectic Capacities -/

section AbstractInterface

universe u v w

/-- A subset inclusion $W_1 \subseteq W_2$ of a topological space $M$ is **$\pi_1$-injective**
if every continuous loop $g \colon \mathbb{R}/T\mathbb{Z} \to W_1$ ($T > 0$) that becomes
nullhomotopic after postcomposition with the inclusion $W_1 \hookrightarrow W_2$ is already
nullhomotopic in $W_1$. -/
def IsPiOneInjectiveInclusion {M : Type u} [TopologicalSpace M] (W₁ W₂ : Set M) : Prop :=
  ∃ hsub : W₁ ⊆ W₂,
    ∀ (T : ℝ), 0 < T → ∀ (g : C(AddCircle T, W₁)),
      ((ContinuousMap.inclusion hsub).comp g).Nullhomotopic → g.Nullhomotopic

/-- Definitional unfolding of `IsPiOneInjectiveInclusion`. -/
theorem isPiOneInjectiveInclusion_def {M : Type u} [TopologicalSpace M] (W₁ W₂ : Set M) :
    IsPiOneInjectiveInclusion W₁ W₂ =
      (∃ hsub : W₁ ⊆ W₂,
        ∀ (T : ℝ), 0 < T → ∀ (g : C(AddCircle T, W₁)),
          ((ContinuousMap.inclusion hsub).comp g).Nullhomotopic → g.Nullhomotopic) := by
  rfl

/-- Characterization of `IsPiOneInjectiveInclusion`. -/
@[grind =]
theorem isPiOneInjectiveInclusion_iff {M : Type u} [TopologicalSpace M] {W₁ W₂ : Set M} :
    IsPiOneInjectiveInclusion W₁ W₂ ↔
      ∃ hsub : W₁ ⊆ W₂,
        ∀ (T : ℝ), 0 < T → ∀ (g : C(AddCircle T, W₁)),
          ((ContinuousMap.inclusion hsub).comp g).Nullhomotopic → g.Nullhomotopic := by
  rfl

/-- Every $\pi_1$-injective inclusion $W_1 \subseteq W_2$ satisfies $W_1 \subseteq W_2$. -/
theorem IsPiOneInjectiveInclusion.subset {M : Type u} [TopologicalSpace M] {W₁ W₂ : Set M}
    (h : IsPiOneInjectiveInclusion W₁ W₂) : W₁ ⊆ W₂ :=
  h.1

/-- Reflexivity of $\pi_1$-injective inclusions. -/
@[simp]
theorem isPiOneInjectiveInclusion_refl {M : Type u} [TopologicalSpace M] (W : Set M) :
    IsPiOneInjectiveInclusion W W := by
  refine ⟨Subset.rfl, fun _ _ g hg ↦ ?_⟩
  have hid : (ContinuousMap.inclusion (Subset.rfl : W ⊆ W)).comp g = g := by ext t; rfl
  rwa [hid] at hg

/-- Transitivity of $\pi_1$-injective inclusions. -/
theorem IsPiOneInjectiveInclusion.trans {M : Type u} [TopologicalSpace M] {W₁ W₂ W₃ : Set M}
    (h₁₂ : IsPiOneInjectiveInclusion W₁ W₂) (h₂₃ : IsPiOneInjectiveInclusion W₂ W₃) :
    IsPiOneInjectiveInclusion W₁ W₃ := by
  refine ⟨h₁₂.1.trans h₂₃.1, fun T hT g hg ↦ ?_⟩
  have hcomp :
      (ContinuousMap.inclusion h₂₃.1).comp ((ContinuousMap.inclusion h₁₂.1).comp g) =
        (ContinuousMap.inclusion (h₁₂.1.trans h₂₃.1)).comp g := by
    ext t; rfl
  exact h₁₂.2 T hT g (h₂₃.2 T hT _ (hcomp.symm ▸ hg))

/-- Any inclusion $W_1 \subseteq W_2$ whose source $W_1$ is contractible is automatically
$\pi_1$-injective. -/
theorem isPiOneInjectiveInclusion_of_contractibleSpace {M : Type u} [TopologicalSpace M]
    {W₁ W₂ : Set M} (hsub : W₁ ⊆ W₂) [ContractibleSpace W₁] :
    IsPiOneInjectiveInclusion W₁ W₂ := by
  refine ⟨hsub, fun _ _ g _ ↦ ?_⟩
  have hid : (ContinuousMap.id W₁).Nullhomotopic :=
    (contractible_iff_id_nullhomotopic W₁).mp ‹ContractibleSpace W₁›
  simpa using hid.comp_left g

/-- Any inclusion $W_1 \subseteq W_2$ whose source $W_1$ is nonempty and convex in a real
topological vector space is $\pi_1$-injective. -/
theorem isPiOneInjectiveInclusion_of_convex {V : Type u} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]
    {W₁ W₂ : Set V} (hsub : W₁ ⊆ W₂) (hconv : Convex ℝ W₁) (hne : W₁.Nonempty) :
    IsPiOneInjectiveInclusion W₁ W₂ := by
  have _ : ContractibleSpace W₁ := hconv.contractibleSpace hne
  exact isPiOneInjectiveInclusion_of_contractibleSpace hsub

/-- A universe-polymorphic **axiomatic symplectic capacity** on a smooth manifold $(M, I)$,
assigning a value $c(\sigma, W) \in [0, \infty]$ to each smooth two-form $\sigma$ and subset
$W \subseteq M$, satisfying:
1. empty-set normalization $c(\sigma, \emptyset) = 0$ for nondegenerate $\sigma$,
2. monotonicity on $\pi_1$-injective inclusions $W_1 \subseteq W_2$ for nondegenerate $\sigma$,
3. symplectomorphism invariance $c(\sigma_2, \psi(W)) = c(\sigma_1, W)$ whenever
   $\psi^* \sigma_2 = \sigma_1$ and $\sigma_2$ is nondegenerate, and
4. signed conformality $c(\alpha \sigma, W) = |\alpha|\, c(\sigma, W)$ for every nondegenerate
   $\sigma$ and nonzero scalar $\alpha \in \mathbb{R}^\times$. -/
structure AbstractSymplecticCapacity {E : Type u} {H : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type w) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] where
  /-- The capacity functional assigning an extended nonnegative real number to `(σ, W)`. -/
  cap : TauCeti.SmoothTwoForm I M → Set M → ℝ≥0∞
  /-- Empty-set normalization: $c(\sigma, \emptyset) = 0$ for nondegenerate $\sigma$. -/
  cap_empty : ∀ {σ : TauCeti.SmoothTwoForm I M}, σ.IsNondegenerate → cap σ ∅ = 0
  /-- Monotonicity under $\pi_1$-injective inclusions for nondegenerate two-forms. -/
  mono_piOne : ∀ {σ : TauCeti.SmoothTwoForm I M}, σ.IsNondegenerate →
    ∀ {W₁ W₂ : Set M}, IsPiOneInjectiveInclusion W₁ W₂ → cap σ W₁ ≤ cap σ W₂
  /-- Invariance under smooth diffeomorphisms pulling `σ₂` back to `σ₁`. -/
  symplectomorphism_invariant : ∀ {σ₁ σ₂ : TauCeti.SmoothTwoForm I M}, σ₂.IsNondegenerate →
    ∀ (ψ : M ≃ₘ⟮I, I⟯ M), TauCeti.SmoothForm.mpullback ψ ψ.contMDiff σ₂ = σ₁ →
      ∀ W : Set M, cap σ₂ (ψ '' W) = cap σ₁ W
  /-- Signed conformality: $c(\alpha \sigma, W) = |\alpha|\,c(\sigma, W)$ for $\alpha \neq 0$. -/
  conformal : ∀ {σ : TauCeti.SmoothTwoForm I M}, σ.IsNondegenerate →
    ∀ {α : ℝ}, α ≠ 0 → ∀ W : Set M, cap (α • σ) W = ENNReal.ofReal |α| * cap σ W

namespace AbstractSymplecticCapacity

variable {E : Type u} {H : Type v} {M : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Two `AbstractSymplecticCapacity` structures are equal iff their capacity functionals agree on
all smooth two-forms and subsets. -/
@[ext]
theorem ext {c₁ c₂ : AbstractSymplecticCapacity I M}
    (h : ∀ σ W, c₁.cap σ W = c₂.cap σ W) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; funext σ W; exact h σ W

/-- Positive conformality: $c(a \sigma, W) = a\, c(\sigma, W)$ for $a > 0$. -/
theorem conformal_pos (c : AbstractSymplecticCapacity I M) {σ : TauCeti.SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) {a : ℝ} (ha : 0 < a) (W : Set M) :
    c.cap (a • σ) W = ENNReal.ofReal a * c.cap σ W := by
  rw [c.conformal hσ ha.ne' W, abs_of_pos ha]

/-- Sign-reversal invariance: $c(-\sigma, W) = c(\sigma, W)$ for nondegenerate $\sigma$. -/
@[simp]
theorem cap_neg (c : AbstractSymplecticCapacity I M) {σ : TauCeti.SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (W : Set M) :
    c.cap (-σ) W = c.cap σ W := by
  have h := c.conformal hσ (neg_ne_zero.mpr one_ne_zero) W
  simpa using h

/-- Monotonicity for inclusions whose source subset is contractible. -/
theorem mono_of_contractibleSpace (c : AbstractSymplecticCapacity I M)
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {W₁ W₂ : Set M} (hsub : W₁ ⊆ W₂) [ContractibleSpace W₁] :
    c.cap σ W₁ ≤ c.cap σ W₂ :=
  c.mono_piOne hσ (isPiOneInjectiveInclusion_of_contractibleSpace hsub)

/-- Symplectomorphism invariance for a diffeomorphism stabilizing a nondegenerate two-form `σ`. -/
theorem cap_image_of_mem_diffeomorphStabilizer (c : AbstractSymplecticCapacity I M)
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {ψ : M ≃ₘ⟮I, I⟯ M} (hψ : ψ ∈ TauCeti.SmoothForm.diffeomorphStabilizer σ) (W : Set M) :
    c.cap σ (ψ '' W) = c.cap σ W :=
  c.symplectomorphism_invariant hσ ψ (TauCeti.SmoothForm.mem_diffeomorphStabilizer.mp hψ) W

/-- Exact symplectomorphism invariance for any `AbstractSymplecticCapacity`. -/
theorem cap_image_of_exactSymplectomorphism (c : AbstractSymplecticCapacity I M)
    {θ₁ θ₂ : TauCeti.SmoothForm I M ℝ 1}
    (hσ₂ : TauCeti.SmoothTwoForm.IsNondegenerate (-TauCeti.mextDerivₗ I 1 θ₂))
    {ψ : M ≃ₘ⟮I, I⟯ M} (hψ : PaperLib.Symplectic.IsExactSymplectomorphism ψ θ₁ θ₂) (W : Set M) :
    c.cap (-TauCeti.mextDerivₗ I 1 θ₂) (ψ '' W) = c.cap (-TauCeti.mextDerivₗ I 1 θ₁) W := by
  obtain ⟨g, hg⟩ := hψ
  exact c.symplectomorphism_invariant hσ₂ ψ hg.mpullback_neg_mextDerivₗ_eq W

/-- **Ball/cylinder normalization** for an `AbstractSymplecticCapacity` on Euclidean phase space
$(\mathbb{R}^n \times \mathbb{R}^n, \omega_{\mathrm{std}})$ ($n \ge 1$):
$c(\omega_{\mathrm{std}}, B^{2n}(1)) = c(\omega_{\mathrm{std}}, Z^{2n}(1)) = \pi$. -/
def IsEuclideanNormalized {n : ℕ} [NeZero n]
    (c : AbstractSymplecticCapacity
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : Prop :=
  let ω₀ := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth
  c.cap ω₀ (TauCeti.symplecticBall n 1) = ENNReal.ofReal Real.pi ∧
    c.cap ω₀ (TauCeti.symplecticCylinder n 1) = ENNReal.ofReal Real.pi

/-- Definitional unfolding of `AbstractSymplecticCapacity.IsEuclideanNormalized`. -/
theorem isEuclideanNormalized_def {n : ℕ} [NeZero n]
    (c : AbstractSymplecticCapacity
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    c.IsEuclideanNormalized =
      (c.cap (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth
          (TauCeti.symplecticBall n 1) = ENNReal.ofReal Real.pi ∧
        c.cap (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth
          (TauCeti.symplecticCylinder n 1) = ENNReal.ofReal Real.pi) := by
  rfl

/-- Characterization of `AbstractSymplecticCapacity.IsEuclideanNormalized`. -/
@[simp]
theorem isEuclideanNormalized_iff {n : ℕ} [NeZero n]
    {c : AbstractSymplecticCapacity
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    c.IsEuclideanNormalized ↔
      c.cap (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth
          (TauCeti.symplecticBall n 1) = ENNReal.ofReal Real.pi ∧
        c.cap (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth
          (TauCeti.symplecticCylinder n 1) = ENNReal.ofReal Real.pi :=
  Iff.rfl

private lemma mpullback_smulDiffeomorph_constSmooth {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (σ : TauCeti.SymplecticForm V) {r : ℝ} (hr : r ≠ 0) :
    let e : V ≃L[ℝ] V := Units.mk0 r hr • ContinuousLinearEquiv.refl ℝ V
    let ψ : V ≃ₘ⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V :=
      ⟨e.toHomeomorph.toEquiv, e.contDiff.contMDiff, e.symm.contDiff.contMDiff⟩
    TauCeti.SmoothForm.mpullback ψ ψ.contMDiff σ.constSmooth = (r ^ 2) • σ.constSmooth := by
  intro e ψ
  refine TauCeti.SmoothBundleForm.ext_eval₂ fun x u w ↦ ?_
  rw [TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.SmoothBundleForm.eval₂_apply,
    TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
  have hfun : (fun i ↦ mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ x (![u, w] i)) =
      ![mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ x u, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ x w] := by
    ext i; fin_cases i <;> rfl
  have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ x = e.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]; exact e.fderiv
  have hrhs : ((r ^ 2 • σ.constSmooth : TauCeti.SmoothTwoForm 𝓘(ℝ, V) V).1 x) ![u, w] =
      r ^ 2 * TauCeti.SmoothBundleForm.eval₂ σ.constSmooth x u w := by
    rw [TauCeti.SmoothBundleForm.eval₂_apply]
    rfl
  let u' : V := u
  let w' : V := w
  have hlhs : TauCeti.SmoothBundleForm.eval₂ σ.constSmooth (ψ x)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ x u) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ x w) =
      σ.toBilinForm (r • u') (r • w') := by
    have h1 := TauCeti.SymplecticForm.constSmooth_apply σ (ψ x)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ x u) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ x w)
    refine h1.trans ?_
    change σ.toBilinForm ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ x : V →L[ℝ] V) u')
      ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ x : V →L[ℝ] V) w') = σ.toBilinForm (r • u') (r • w')
    rw [hmf]; rfl
  have hrhs2 : TauCeti.SmoothBundleForm.eval₂ σ.constSmooth x u w = σ.toBilinForm u' w' :=
    TauCeti.SymplecticForm.constSmooth_apply σ x u' w'
  rw [hfun, ← TauCeti.SmoothBundleForm.eval₂_apply, hrhs, hlhs, hrhs2]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **Euclidean quadratic dilation law:** for any `AbstractSymplecticCapacity` on
$(\mathbb{R}^n \times \mathbb{R}^n, \omega_{\mathrm{std}})$ and $r > 0$,
$c(\omega_{\mathrm{std}}, r \cdot U) = r^2 c(\omega_{\mathrm{std}}, U)$. -/
theorem cap_smul_euclidean {n : ℕ}
    (c : AbstractSymplecticCapacity
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    {r : ℝ} (hr : 0 < r)
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    let ω₀ := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth
    c.cap ω₀ (r • U) = ENNReal.ofReal (r ^ 2) * c.cap ω₀ U := by
  intro ω₀
  let Eₙ := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  let e : Eₙ ≃L[ℝ] Eₙ := Units.mk0 r hr.ne' • ContinuousLinearEquiv.refl ℝ Eₙ
  let ψ : Eₙ ≃ₘ⟮𝓘(ℝ, Eₙ), 𝓘(ℝ, Eₙ)⟯ Eₙ :=
    ⟨e.toHomeomorph.toEquiv, e.contDiff.contMDiff, e.symm.contDiff.contMDiff⟩
  have hψ_apply : ∀ x : Eₙ, ψ x = r • x := fun _ ↦ rfl
  have himg : ψ '' U = r • U := by
    ext y
    simp only [Set.mem_image, Set.mem_smul_set, hψ_apply]
  have hnd : ω₀.IsNondegenerate :=
    (TauCeti.SymplecticForm.isSymplectic_constSmooth _).isNondegenerate
  have hpull : TauCeti.SmoothForm.mpullback ψ ψ.contMDiff ω₀ = (r ^ 2) • ω₀ :=
    mpullback_smulDiffeomorph_constSmooth _ hr.ne'
  rw [← himg, c.symplectomorphism_invariant hnd ψ hpull U, c.conformal_pos hnd (sq_pos_of_pos hr) U]

/-- Any Euclidean-normalized `AbstractSymplecticCapacity` evaluates to $\pi R^2$ on
$B^{2n}(R)$ ($R > 0$). -/
theorem IsEuclideanNormalized.cap_symplecticBall {n : ℕ} [NeZero n]
    {c : AbstractSymplecticCapacity
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hc : c.IsEuclideanNormalized) {R : ℝ} (hR : 0 < R) :
    c.cap (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth
        (TauCeti.symplecticBall n R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hsmul : R • TauCeti.symplecticBall n 1 = TauCeti.symplecticBall n R := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne', TauCeti.mem_symplecticBall_iff_sq zero_lt_one,
      TauCeti.mem_symplecticBall_iff_sq hR]
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), mul_pow, ← mul_add, one_pow]
    rw [inv_pow, inv_mul_lt_iff₀ (sq_pos_of_pos hR), mul_one]
  rw [← hsmul, c.cap_smul_euclidean hR, hc.1, ← ENNReal.ofReal_mul (sq_nonneg R), mul_comm]

/-- Any Euclidean-normalized `AbstractSymplecticCapacity` evaluates to $\pi r^2$ on
$Z^{2n}(r)$ ($r > 0$). -/
theorem IsEuclideanNormalized.cap_symplecticCylinder {n : ℕ} [NeZero n]
    {c : AbstractSymplecticCapacity
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hc : c.IsEuclideanNormalized) {r : ℝ} (hr : 0 < r) :
    c.cap (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth
        (TauCeti.symplecticCylinder n r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hsmul : r • TauCeti.symplecticCylinder n 1 = TauCeti.symplecticCylinder n r := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne',
      TauCeti.mem_symplecticCylinder_iff_sq zero_lt_one,
      TauCeti.mem_symplecticCylinder_iff_sq hr]
    simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, mul_pow, ← mul_add,
      one_pow]
    rw [inv_pow, inv_mul_lt_iff₀ (sq_pos_of_pos hr), mul_one]
  rw [← hsmul, c.cap_smul_euclidean hr, hc.2, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

/-- Bridge from a Euclidean-normalized `AbstractSymplecticCapacity` satisfying open symplectic
embedding monotonicity to `TauCeti.SymplecticCapacity n`. -/
def toSymplecticCapacity {n : ℕ} [NeZero n]
    (c : AbstractSymplecticCapacity
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hc : c.IsEuclideanNormalized)
    (hmono : ∀ {V U}, IsOpen V → IsOpen U →
      (∃ f, (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
        V U f) →
      c.cap (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth V ≤
        c.cap (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth U) :
    TauCeti.SymplecticCapacity n where
  toFun := c.cap (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth
  mono := hmono
  rescaling r U _ hr := c.cap_smul_euclidean hr U
  ball_pos := by rw [hc.1]; exact ENNReal.ofReal_pos.mpr Real.pi_pos
  ball_le_cylinder := by rw [hc.1, hc.2]
  cylinder_lt_top := by rw [hc.2]; exact ENNReal.ofReal_lt_top

/-- Evaluation of `AbstractSymplecticCapacity.toSymplecticCapacity`. -/
@[simp]
theorem toSymplecticCapacity_apply {n : ℕ} [NeZero n]
    (c : AbstractSymplecticCapacity
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hc : c.IsEuclideanNormalized) (hmono)
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    c.toSymplecticCapacity hc hmono U =
      c.cap (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth U := by
  rfl

/-- `AbstractSymplecticCapacity.toSymplecticCapacity` is a normalized
`TauCeti.SymplecticCapacity`. -/
theorem isNormalized_toSymplecticCapacity {n : ℕ} [NeZero n]
    (c : AbstractSymplecticCapacity
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hc : c.IsEuclideanNormalized) (hmono) :
    (c.toSymplecticCapacity hc hmono).IsNormalized :=
  TauCeti.SymplecticCapacity.isNormalized_iff.mpr hc

end AbstractSymplecticCapacity

end AbstractInterface

/-! ### 2. Signed Conformality and $\pi_1$-Injective Monotonicity of Hofer–Zehnder Capacities -/

section HoferZehnderProperties

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private lemma isMIntegralCurve_zero_const {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (0 : (x : M) → TangentSpace I x)) :
    ∀ t : ℝ, γ t = γ 0 := by
  have hloc : ∀ t₀ : ℝ, ∀ᶠ t in 𝓝 t₀, γ t = γ t₀ := by
    intro t₀
    have hcont : ContinuousAt γ t₀ := (hγ t₀).continuousAt
    have hmem : ∀ᶠ t in 𝓝 t₀, γ t ∈ (extChartAt I (γ t₀)).source :=
      hcont.eventually (extChartAt_source_mem_nhds (I := I) (γ t₀))
    have hderiv_at : ∀ t, γ t ∈ (extChartAt I (γ t₀)).source →
        HasDerivAt (extChartAt I (γ t₀) ∘ γ) 0 t := by
      intro t ht
      have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (0 : TangentSpace I (γ t))) := hγ t
      have h2 : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I (γ t₀)) (γ t)
          (mfderiv I 𝓘(ℝ, E) (extChartAt I (γ t₀)) (γ t)) :=
        (mdifferentiableAt_extChartAt ((extChartAt_source I (γ t₀)) ▸ ht)).hasMFDerivAt
      have hcomp := h2.comp t h1
      have hfd : HasDerivAt (extChartAt I (γ t₀) ∘ γ)
          ((mfderiv I 𝓘(ℝ, E) (extChartAt I (γ t₀)) (γ t) ∘SL
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (0 : TangentSpace I (γ t)))) 1) t :=
        HasFDerivAt.hasDerivAt hcomp.hasFDerivAt
      exact hfd.congr_deriv (by
        change mfderiv I 𝓘(ℝ, E) (extChartAt I (γ t₀)) (γ t)
          (((ContinuousLinearMap.id ℝ ℝ).smulRight (0 : TangentSpace I (γ t))) 1) = 0
        rw [ContinuousLinearMap.smulRight_apply, smul_zero]
        exact map_zero _)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmem
    refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun t ht ↦ ?_⟩
    have hconst : (extChartAt I (γ t₀) ∘ γ) t = (extChartAt I (γ t₀) ∘ γ) t₀ :=
      Convex.is_const_of_fderivWithin_eq_zero (convex_ball t₀ ε)
        (fun s hs ↦ ((hderiv_at s (hball hs)).hasFDerivAt.differentiableAt).differentiableWithinAt)
        (fun s hs ↦ by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hs,
            (hderiv_at s (hball hs)).hasFDerivAt.fderiv]
          ext; simp)
        ht (Metric.mem_ball_self hε)
    have h1 := (extChartAt I (γ t₀)).left_inv (hball ht)
    have h2 := (extChartAt I (γ t₀)).left_inv (mem_extChartAt_source (I := I) (γ t₀))
    exact h1.symm.trans ((congrArg (extChartAt I (γ t₀)).symm hconst).trans h2)
  have hopen : IsOpen {t : ℝ | γ t = γ 0} :=
    isOpen_iff_eventually.mpr fun t ht ↦ (hloc t).mono fun s hs ↦ hs.trans ht
  have hclosed : IsClosed {t : ℝ | γ t = γ 0} := by
    rw [← isOpen_compl_iff]
    exact isOpen_iff_eventually.mpr fun t ht ↦
      (hloc t).mono fun s hs h0 ↦ ht (hs.symm.trans h0)
  have huniv : {t : ℝ | γ t = γ 0} = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, rfl⟩
  intro t
  have : t ∈ ({t : ℝ | γ t = γ 0} : Set ℝ) := by rw [huniv]; trivial
  exact this

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma mvfderiv_eq_zero_of_isMinOn {F : M → ℝ} {x : M}
    (hF : ContMDiff I 𝓘(ℝ) ∞ F) (hmin : ∀ y, F x ≤ F y)
    (hx : x ∈ I.interior M) : mvfderiv I F x = 0 := by
  have hmd : MDifferentiableAt I 𝓘(ℝ) F x := (hF x).mdifferentiableAt (by simp)
  have hnhds : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hx)
  have hmin_chart : IsLocalMin (F ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    filter_upwards [hnhds] with y _
    simpa [Function.comp_apply, (extChartAt I x).left_inv (mem_extChartAt_source (I := I) x)]
      using hmin ((extChartAt I x).symm y)
  have hrange : range I ∈ 𝓝 (extChartAt I x x) :=
    Filter.mem_of_superset hnhds (extChartAt_target_subset_range (I := I) x)
  rw [hmd.mvfderiv]
  change fderivWithin ℝ (F ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) = 0
  rw [fderivWithin_of_mem_nhds hrange, hmin_chart.fderiv_eq_zero]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma isMIntegralCurve_neg_rev {X : (x : M) → TangentSpace I x} {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (-X)) : IsMIntegralCurve (fun t ↦ γ (-t)) X := by
  have hneg : (-X : (x : M) → TangentSpace I x) = (-1 : ℝ) • X := by
    funext x; simp
  rw [hneg] at hγ
  have hrev : (fun t : ℝ ↦ γ (-t)) = γ ∘ (· * (-1 : ℝ)) := by
    funext t; simp
  rw [hrev]
  have h := (isMIntegralCurve_comp_mul_ne_zero (γ := γ) (v := (-1 : ℝ) • X)
    (neg_ne_zero.mpr one_ne_zero)).mpr hγ
  simpa [smul_smul] using h

private lemma addCircle_neg_nullhomotopic {T : ℝ} {Y : Type*} [TopologicalSpace Y]
    {g : C(AddCircle T, Y)} (hg : g.Nullhomotopic) :
    (g.comp ⟨fun x : AddCircle T ↦ -x, continuous_neg⟩).Nullhomotopic :=
  hg.comp_left _

/-- Sign reversal preserves `IsContractibleHZAdmissible` for any nondegenerate two-form `σ`:
reversing time turns a periodic orbit of $X_F^{-\sigma} = -X_F^\sigma$ into a periodic orbit
of $X_F^\sigma$ with the same period and reversed nullhomotopic loop. -/
theorem isContractibleHZAdmissible_neg_iff {σ : TauCeti.SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) {W : Set M} {F : M → ℝ} :
    (-σ).IsContractibleHZAdmissible W F ↔ σ.IsContractibleHZAdmissible W F := by
  suffices hfwd : ∀ {τ : TauCeti.SmoothTwoForm I M}, τ.IsNondegenerate →
      τ.IsContractibleHZAdmissible W F → (-τ).IsContractibleHZAdmissible W F by
    refine ⟨fun h ↦ ?_, hfwd hσ⟩
    have h' := hfwd (TauCeti.SmoothTwoForm.isNondegenerate_neg_iff.mpr hσ) h
    rwa [neg_neg] at h'
  intro τ hτ hF
  refine ⟨hF.toIsHZNormalized, hF.exists_isOpen_isMaxOn, ?_⟩
  intro T γ hT hT1 hγ hper ⟨g, hg, hgγ⟩ t
  have hnegX : (-τ).hamiltonianVectorField F = -τ.hamiltonianVectorField F := by
    have h1 := hτ.hamiltonianVectorField_smul (neg_ne_zero.mpr one_ne_zero) F
    simpa [neg_one_smul] using h1
  rw [hnegX] at hγ
  have hγ_rev : IsMIntegralCurve (fun s ↦ γ (-s)) (τ.hamiltonianVectorField F) :=
    isMIntegralCurve_neg_rev hγ
  have hper_rev : Function.Periodic (fun s ↦ γ (-s)) T := by
    intro s
    have h1 := hper (-(s + T))
    have h2 : -(s + T) + T = -s := by ring
    rw [h2] at h1
    exact h1.symm
  have hloop_rev : ∃ g' : C(AddCircle T, W), g'.Nullhomotopic ∧
      ∀ s : ℝ, (g' s : M) = γ (-s) := by
    refine ⟨g.comp ⟨fun x : AddCircle T ↦ -x, continuous_neg⟩,
      addCircle_neg_nullhomotopic hg, fun s ↦ ?_⟩
    simpa [QuotientAddGroup.mk_neg] using hgγ (-s)
  have hconst := hF.eq_of_isMIntegralCurve T (fun s ↦ γ (-s)) hT hT1 hγ_rev hper_rev hloop_rev (-t)
  simpa using hconst

/-- Sign reversal preserves `TauCeti.SmoothTwoForm.contractibleHZCapacity` for nondegenerate
two-forms: $c^\circ_{\mathrm{HZ}}(W, -\sigma) = c^\circ_{\mathrm{HZ}}(W, \sigma)$. -/
@[simp]
theorem contractibleHZCapacity_neg {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (W : Set M) : (-σ).contractibleHZCapacity W = σ.contractibleHZCapacity W := by
  simp only [TauCeti.SmoothTwoForm.contractibleHZCapacity_def,
    isContractibleHZAdmissible_neg_iff hσ]

/-- **Full signed conformality of `contractibleHZCapacity`:** for every nondegenerate two-form
$\sigma$ and nonzero $\alpha \in \mathbb{R}$,
$c^\circ_{\mathrm{HZ}}(W, \alpha \sigma) = |\alpha|\, c^\circ_{\mathrm{HZ}}(W, \sigma)$. -/
theorem contractibleHZCapacity_smul_abs {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {α : ℝ} (hα : α ≠ 0) (W : Set M) :
    (α • σ).contractibleHZCapacity W = ENNReal.ofReal |α| * σ.contractibleHZCapacity W := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have hpos' : 0 < -α := neg_pos.mpr hneg
    have hsmul : α • σ = (-α) • (-σ) := by rw [smul_neg, neg_smul, neg_neg]
    rw [hsmul, (TauCeti.SmoothTwoForm.isNondegenerate_neg_iff.mpr hσ).contractibleHZCapacity_smul
      hpos' W, contractibleHZCapacity_neg hσ W, abs_of_neg hneg]
  · rw [hσ.contractibleHZCapacity_smul hpos W, abs_of_pos hpos]

/-- Sign reversal preserves `IsRelContractibleHZAdmissible` for any nondegenerate two-form `σ`. -/
theorem isRelContractibleHZAdmissible_neg_iff {σ : TauCeti.SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) {W V Z : Set M} {F : M → ℝ} :
    (-σ).IsRelContractibleHZAdmissible W V Z F ↔ σ.IsRelContractibleHZAdmissible W V Z F := by
  suffices hfwd : ∀ {τ : TauCeti.SmoothTwoForm I M}, τ.IsNondegenerate →
      τ.IsRelContractibleHZAdmissible W V Z F → (-τ).IsRelContractibleHZAdmissible W V Z F by
    refine ⟨fun h ↦ ?_, hfwd hσ⟩
    have h' := hfwd (TauCeti.SmoothTwoForm.isNondegenerate_neg_iff.mpr hσ) h
    rwa [neg_neg] at h'
  intro τ hτ hF
  refine ⟨hF.toIsHZNormalized, hF.isMaxOn, ?_⟩
  intro T γ hT hT1 hγ hper ⟨g, hg, hgγ⟩ t
  have hnegX : (-τ).hamiltonianVectorField F = -τ.hamiltonianVectorField F := by
    have h1 := hτ.hamiltonianVectorField_smul (neg_ne_zero.mpr one_ne_zero) F
    simpa [neg_one_smul] using h1
  rw [hnegX] at hγ
  have hγ_rev : IsMIntegralCurve (fun s ↦ γ (-s)) (τ.hamiltonianVectorField F) :=
    isMIntegralCurve_neg_rev hγ
  have hper_rev : Function.Periodic (fun s ↦ γ (-s)) T := by
    intro s
    have h1 := hper (-(s + T))
    have h2 : -(s + T) + T = -s := by ring
    rw [h2] at h1
    exact h1.symm
  have hloop_rev : ∃ g' : C(AddCircle T, W), g'.Nullhomotopic ∧
      ∀ s : ℝ, (g' s : M) = γ (-s) := by
    refine ⟨g.comp ⟨fun x : AddCircle T ↦ -x, continuous_neg⟩,
      addCircle_neg_nullhomotopic hg, fun s ↦ ?_⟩
    simpa [QuotientAddGroup.mk_neg] using hgγ (-s)
  have hconst := hF.eq_of_isMIntegralCurve T (fun s ↦ γ (-s)) hT hT1 hγ_rev hper_rev hloop_rev (-t)
  simpa using hconst

/-- Sign reversal preserves `TauCeti.SmoothTwoForm.relContractibleHZCapacity`. -/
@[simp]
theorem relContractibleHZCapacity_neg {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (W V Z : Set M) :
    (-σ).relContractibleHZCapacity W V Z = σ.relContractibleHZCapacity W V Z := by
  simp only [TauCeti.SmoothTwoForm.relContractibleHZCapacity_def,
    isRelContractibleHZAdmissible_neg_iff hσ]

/-- **Full signed conformality of `relContractibleHZCapacity`:** for every nondegenerate two-form
$\sigma$ and nonzero $\alpha \in \mathbb{R}$,
$c^\circ_{\mathrm{HZ}}(W, V, Z; \alpha \sigma) = |\alpha|\, c^\circ_{\mathrm{HZ}}(W, V, Z; \sigma)$.
-/
theorem relContractibleHZCapacity_smul_abs {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {α : ℝ} (hα : α ≠ 0) (W V Z : Set M) :
    (α • σ).relContractibleHZCapacity W V Z =
      ENNReal.ofReal |α| * σ.relContractibleHZCapacity W V Z := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have hpos' : 0 < -α := neg_pos.mpr hneg
    have hsmul : α • σ = (-α) • (-σ) := by rw [smul_neg, neg_smul, neg_neg]
    rw [hsmul, (TauCeti.SmoothTwoForm.isNondegenerate_neg_iff.mpr hσ).relContractibleHZCapacity_smul
      hpos' W V Z, relContractibleHZCapacity_neg hσ W V Z, abs_of_neg hneg]
  · rw [hσ.relContractibleHZCapacity_smul hpos W V Z, abs_of_pos hpos]

/-- Along any $\pi_1$-injective inclusion $W_1 \subseteq W_2$, every $W_1$-admissible Hamiltonian
for a nondegenerate two-form $\sigma$ remains $W_2$-admissible: any periodic orbit with
$F(\gamma(0)) = 0$ lies in the global minimum locus of $F$ and is constant, whereas any periodic
orbit with $F(\gamma(0)) > 0$ remains inside $\mathrm{supp}(F) \subseteq W_1$, where contractibility
in $W_2$ pulls back to contractibility in $W_1$. -/
theorem isContractibleHZAdmissible_mono_of_isPiOneInjective
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {W₁ W₂ : Set M} (hπ : IsPiOneInjectiveInclusion W₁ W₂) {F : M → ℝ}
    (hF : σ.IsContractibleHZAdmissible W₁ F) :
    σ.IsContractibleHZAdmissible W₂ F := by
  refine ⟨hF.toIsHZNormalized.mono hπ.subset, hF.exists_isOpen_isMaxOn, ?_⟩
  intro T γ hT hT1 hγ hper ⟨g, hg, hgγ⟩
  have hFconst : ∀ t : ℝ, F (γ t) = F (γ 0) := fun t ↦
    (hσ.isHamiltonianVectorField_hamiltonianVectorField F).apply_eq_of_isMIntegralCurve
      hγ (fun s ↦ (hF.contMDiff (γ s)).mdifferentiableAt (by simp)) 0 t
  by_cases h0 : F (γ 0) = 0
  · have hzero_vf : ∀ t : ℝ, σ.hamiltonianVectorField F (γ t) = 0 := by
      intro t
      by_cases hmem : γ t ∈ tsupport F
      · have hint : γ t ∈ I.interior M := hF.tsupport_subset_interior_manifold hmem
        have hmin : ∀ y, F (γ t) ≤ F y := fun y ↦ by rw [hFconst t, h0]; exact hF.nonneg y
        rw [hσ.hamiltonianVectorField_eq_zero_iff]
        exact mvfderiv_eq_zero_of_isMinOn hF.contMDiff hmin hint
      · have hzero_ev : F =ᶠ[𝓝 (γ t)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hmem] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        exact TauCeti.SmoothTwoForm.hamiltonianVectorField_eq_zero_of_eventuallyEq hzero_ev
    have hγ0 : IsMIntegralCurve γ (0 : (x : M) → TangentSpace I x) :=
      (TauCeti.isMIntegralCurve_congr_vectorField hzero_vf).mp hγ
    exact isMIntegralCurve_zero_const hγ0
  · have hmemW₁ : ∀ t : ℝ, γ t ∈ W₁ := fun t ↦ by
      have hne : F (γ t) ≠ 0 := by rw [hFconst t]; exact h0
      exact interior_subset (hF.tsupport_subset_interior (subset_tsupport F hne))
    have hmem_g : ∀ z : AddCircle T, (g z : M) ∈ W₁ := by
      intro z
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [hgγ t]
      exact hmemW₁ t
    let g₁ : C(AddCircle T, W₁) :=
      ⟨fun z ↦ ⟨(g z : M), hmem_g z⟩, (continuous_subtype_val.comp g.continuous).subtype_mk _⟩
    have hcomp : (ContinuousMap.inclusion hπ.subset).comp g₁ = g := by
      ext z; rfl
    have hg₁ : g₁.Nullhomotopic := hπ.2 T hT g₁ (hcomp.symm ▸ hg)
    exact hF.eq_of_isMIntegralCurve T γ hT hT1 hγ hper ⟨g₁, hg₁, hgγ⟩

/-- **$\pi_1$-injective monotonicity of `contractibleHZCapacity`:** if $W_1 \subseteq W_2$ is
$\pi_1$-injective and $\sigma$ is nondegenerate, then
$c^\circ_{\mathrm{HZ}}(W_1, \sigma) \le c^\circ_{\mathrm{HZ}}(W_2, \sigma)$. -/
theorem contractibleHZCapacity_mono_of_isPiOneInjective
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {W₁ W₂ : Set M} (hπ : IsPiOneInjectiveInclusion W₁ W₂) :
    σ.contractibleHZCapacity W₁ ≤ σ.contractibleHZCapacity W₂ := by
  rw [TauCeti.SmoothTwoForm.contractibleHZCapacity_le_iff]
  intro F hF
  exact (isContractibleHZAdmissible_mono_of_isPiOneInjective hσ hπ hF
    ).ofReal_iSup_le_contractibleHZCapacity

/-- Monotonicity of `contractibleHZCapacity` whenever the inner subset $W_1$ is contractible. -/
theorem contractibleHZCapacity_mono_of_contractibleSpace
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {W₁ W₂ : Set M} (hsub : W₁ ⊆ W₂) [ContractibleSpace W₁] :
    σ.contractibleHZCapacity W₁ ≤ σ.contractibleHZCapacity W₂ :=
  contractibleHZCapacity_mono_of_isPiOneInjective hσ
    (isPiOneInjectiveInclusion_of_contractibleSpace hsub)

omit [FiniteDimensional ℝ E] in
/-- The contractible Hofer–Zehnder capacity of the empty set vanishes. -/
@[simp]
theorem contractibleHZCapacity_empty (σ : TauCeti.SmoothTwoForm I M) :
    σ.contractibleHZCapacity ∅ = 0 := by
  rw [← nonpos_iff_eq_zero, TauCeti.SmoothTwoForm.contractibleHZCapacity_le_iff]
  intro F hF
  have hzero : ∀ x, F x = 0 := fun x ↦ by
    by_contra hne
    exact interior_subset (hF.tsupport_subset_interior (subset_tsupport F hne))
  simp [hzero]

end HoferZehnderProperties

/-- Packaging `TauCeti.SmoothTwoForm.contractibleHZCapacity` as a universe-polymorphic
`AbstractSymplecticCapacity` on any finite-dimensional smooth manifold $(M, I)$. -/
def contractibleHZAbstractCapacity {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    AbstractSymplecticCapacity I M where
  cap σ W := σ.contractibleHZCapacity W
  cap_empty := fun {σ} _ ↦ contractibleHZCapacity_empty σ
  mono_piOne := fun {_} hσ {_ _} hπ ↦ contractibleHZCapacity_mono_of_isPiOneInjective hσ hπ
  symplectomorphism_invariant := fun hσ₂ ψ hψ W ↦ hσ₂.contractibleHZCapacity_image ψ hψ W
  conformal := fun {_} hσ {_} hα W ↦ contractibleHZCapacity_smul_abs hσ hα W

section HoferZehnderPropertiesSummary

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Definitional formula for `contractibleHZAbstractCapacity`. -/
theorem contractibleHZAbstractCapacity_def (σ : TauCeti.SmoothTwoForm I M) (W : Set M) :
    (contractibleHZAbstractCapacity I M).cap σ W = σ.contractibleHZCapacity W := by
  rfl

/-- Evaluation of `contractibleHZAbstractCapacity` simplifies to `contractibleHZCapacity`. -/
@[simp]
theorem contractibleHZAbstractCapacity_cap (σ : TauCeti.SmoothTwoForm I M) (W : Set M) :
    (contractibleHZAbstractCapacity I M).cap σ W = σ.contractibleHZCapacity W := by
  rfl

/-- Bundled verification that `TauCeti.SmoothTwoForm.contractibleHZCapacity` satisfies
$\pi_1$-injective monotonicity, symplectomorphism invariance, and full signed conformality
$c^\circ_{\mathrm{HZ}}(W, \alpha \sigma) = |\alpha|\,c^\circ_{\mathrm{HZ}}(W, \sigma)$ for
all $\alpha \neq 0$. -/
theorem hoferZehnder_satisfies_monotonicity_conformality
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate) :
    (∀ {W₁ W₂ : Set M}, IsPiOneInjectiveInclusion W₁ W₂ →
        σ.contractibleHZCapacity W₁ ≤ σ.contractibleHZCapacity W₂) ∧
      (∀ {α : ℝ}, α ≠ 0 → ∀ W : Set M,
        (α • σ).contractibleHZCapacity W = ENNReal.ofReal |α| * σ.contractibleHZCapacity W) ∧
      (∀ (ψ : M ≃ₘ⟮I, I⟯ M), ψ ∈ TauCeti.SmoothForm.diffeomorphStabilizer σ → ∀ W : Set M,
        σ.contractibleHZCapacity (ψ '' W) = σ.contractibleHZCapacity W) :=
  ⟨fun hπ ↦ contractibleHZCapacity_mono_of_isPiOneInjective hσ hπ,
    fun hα W ↦ contractibleHZCapacity_smul_abs hσ hα W,
    fun ψ hψ W ↦ hσ.contractibleHZCapacity_image ψ
      (TauCeti.SmoothForm.mem_diffeomorphStabilizer.mp hψ) W⟩

end HoferZehnderPropertiesSummary

/-! ### 3. Exact Symplectomorphism Invariance, Relative Capacities, and Cohomological Contrast -/

section ExactAndRelativeBridge

variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-- **Relative-to-ambient capacity comparison:** whenever $V \subseteq W$ and
$\mathrm{int}(Z)$ is nonempty, the relative $\pi_1$-sensitive Hofer–Zehnder capacity is
bounded above by the ambient capacity $c^\circ_{\mathrm{HZ}}(W, \sigma)$. -/
theorem relCapacity_le_ambient_hzCapacity
    {σ : TauCeti.SmoothTwoForm I₁ M₁} {W V Z : Set M₁}
    (hV : V ⊆ W) (hZ : (interior Z).Nonempty) :
    σ.relContractibleHZCapacity W V Z ≤ σ.contractibleHZCapacity W :=
  σ.relContractibleHZCapacity_le_contractibleHZCapacity hV hZ

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]

/-- **Exact symplectomorphism invariance of `contractibleHZCapacity`:** if
$\psi \colon (M_1, \theta_1) \to (M_2, \theta_2)$ is an exact symplectomorphism and
$-d\theta_2$ is nondegenerate, then
$c^\circ_{\mathrm{HZ}}(\psi(W), -d\theta_2) = c^\circ_{\mathrm{HZ}}(W, -d\theta_1)$
for every $W \subseteq M_1$. -/
theorem exactSymplectomorphism_preserves_hzCapacity
    {θ₁ : TauCeti.SmoothForm I₁ M₁ ℝ 1} {θ₂ : TauCeti.SmoothForm I₂ M₂ ℝ 1}
    (hσ₂ : TauCeti.SmoothTwoForm.IsNondegenerate (-TauCeti.mextDerivₗ I₂ 1 θ₂))
    {ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂} (hψ : PaperLib.Symplectic.IsExactSymplectomorphism ψ θ₁ θ₂)
    (W : Set M₁) :
    TauCeti.SmoothTwoForm.contractibleHZCapacity (ψ '' W) (-TauCeti.mextDerivₗ I₂ 1 θ₂) =
      TauCeti.SmoothTwoForm.contractibleHZCapacity W (-TauCeti.mextDerivₗ I₁ 1 θ₁) := by
  obtain ⟨g, hg⟩ := hψ
  exact hσ₂.contractibleHZCapacity_image ψ hg.mpullback_neg_mextDerivₗ_eq W

/-- **Exact symplectomorphism invariance of `relContractibleHZCapacity`:** if
$\psi \colon (M_1, \theta_1) \to (M_2, \theta_2)$ is an exact symplectomorphism and
$-d\theta_2$ is nondegenerate, then
$c^\circ_{\mathrm{HZ}}(\psi(W), \psi(V), \psi(Z); -d\theta_2) =
c^\circ_{\mathrm{HZ}}(W, V, Z; -d\theta_1)$. -/
theorem exactSymplectomorphism_preserves_relHZCapacity
    {θ₁ : TauCeti.SmoothForm I₁ M₁ ℝ 1} {θ₂ : TauCeti.SmoothForm I₂ M₂ ℝ 1}
    (hσ₂ : TauCeti.SmoothTwoForm.IsNondegenerate (-TauCeti.mextDerivₗ I₂ 1 θ₂))
    {ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂} (hψ : PaperLib.Symplectic.IsExactSymplectomorphism ψ θ₁ θ₂)
    (W V Z : Set M₁) :
    TauCeti.SmoothTwoForm.relContractibleHZCapacity (-TauCeti.mextDerivₗ I₂ 1 θ₂)
        (ψ '' W) (ψ '' V) (ψ '' Z) =
      TauCeti.SmoothTwoForm.relContractibleHZCapacity (-TauCeti.mextDerivₗ I₁ 1 θ₁)
        W V Z := by
  obtain ⟨g, hg⟩ := hψ
  exact hσ₂.relContractibleHZCapacity_image ψ hg.mpullback_neg_mextDerivₗ_eq W V Z

/-- Subgroup form of exact symplectomorphism invariance on $(M_1, -d\theta_1)$. -/
theorem mem_exactSymplectomorphismSubgroup_preserves_hzCapacity
    {θ : TauCeti.SmoothForm I₁ M₁ ℝ 1}
    (hσ : TauCeti.SmoothTwoForm.IsNondegenerate (-TauCeti.mextDerivₗ I₁ 1 θ))
    {ψ : M₁ ≃ₘ⟮I₁, I₁⟯ M₁} (hψ : ψ ∈ PaperLib.Symplectic.exactSymplectomorphismSubgroup θ)
    (W : Set M₁) :
    TauCeti.SmoothTwoForm.contractibleHZCapacity (ψ '' W) (-TauCeti.mextDerivₗ I₁ 1 θ) =
      TauCeti.SmoothTwoForm.contractibleHZCapacity W (-TauCeti.mextDerivₗ I₁ 1 θ) :=
  exactSymplectomorphism_preserves_hzCapacity hσ
    (PaperLib.Symplectic.mem_exactSymplectomorphismSubgroup.mp hψ) W

/-- **Almost-existence of contractible closed characteristics from finite ambient capacity:**
bridging `Relative.lean` and `Monotonicity.lean`, if $c^\circ_{\mathrm{HZ}}(W, \sigma) < \infty$,
$\{F < b\} \subseteq W$, and $Z \subseteq \{F \le a\}$ has nonempty interior, then almost every
regular energy range in $(a, b)$ accumulates contractible closed characteristics of $F$ in $W$. -/
theorem ae_closedCharacteristic_of_contractibleHZCapacity_ne_top
    {σ : TauCeti.SmoothTwoForm I₁ M₁} (hσ : σ.IsNondegenerate)
    {W Z : Set M₁} {F : M₁ → ℝ} (hF : ContMDiff I₁ 𝓘(ℝ) ∞ F) {a b : ℝ}
    (hcpt : ∀ s < b, IsCompact {x | F x ≤ s})
    (hint : {x | F x < b} ⊆ I₁.interior M₁)
    (hsubW : {x | F x < b} ⊆ W)
    (hrange : Ioo a b ⊆ range F)
    (hZ : Z ⊆ {x | F x ≤ a})
    (hZint : (interior Z).Nonempty)
    (hcap : σ.contractibleHZCapacity W ≠ (∞ : ℝ≥0∞)) :
    ∀ᵐ s, s ∈ Ioo a b → ∃ K, ∀ δ > 0, ∃ c ∈ Icc s (s + δ),
      σ.HasContractibleClosedCharacteristicOfPeriodLE W F c K := by
  have hrel : σ.relContractibleHZCapacity W {x | F x < b} Z ≠ (∞ : ℝ≥0∞) :=
    ne_top_of_le_ne_top hcap (relCapacity_le_ambient_hzCapacity hsubW hZint)
  exact hσ.ae_forall_exists_hasContractibleClosedCharacteristicOfPeriodLE
    hF hcpt hint hrange hZ hrel

/-- **Cohomological exactness contrast on closed symplectic manifolds:** on a compact
boundaryless nonempty $2n$-dimensional ($n \ge 1$) symplectic manifold $(M, \sigma)$, $\sigma$
cannot be written as $-d\theta$ for any smooth one-form $\theta$, yet its symplectic stabilizer
still preserves `contractibleHZCapacity`. -/
theorem closed_symplectic_not_exact_capacity_contrast
    [BoundarylessManifold I₁ M₁] [T2Space M₁] [CompactSpace M₁] [Nonempty M₁]
    {σ : TauCeti.SmoothTwoForm I₁ M₁} (hσ : σ.IsSymplectic) {n : ℕ}
    (hn : Module.finrank ℝ E₁ = 2 * n) (hn₀ : 1 ≤ n) :
    (∀ θ : TauCeti.SmoothForm I₁ M₁ ℝ 1, σ ≠ -TauCeti.mextDerivₗ I₁ 1 θ) ∧
      (∀ (ψ : M₁ ≃ₘ⟮I₁, I₁⟯ M₁), ψ ∈ TauCeti.SmoothForm.diffeomorphStabilizer σ → ∀ W : Set M₁,
        σ.contractibleHZCapacity (ψ '' W) = σ.contractibleHZCapacity W) :=
  ⟨fun θ ↦ hσ.ne_neg_mextDerivₗ hn hn₀ θ,
    fun ψ hψ W ↦ hσ.isNondegenerate.contractibleHZCapacity_image ψ
      (TauCeti.SmoothForm.mem_diffeomorphStabilizer.mp hψ) W⟩

end ExactAndRelativeBridge

/-! ### 4. Gromov Non-Squeezing from Any Normalized Symplectic Capacity -/

section NonSqueezingBridge

/-- **Gromov non-squeezing from any normalized symplectic capacity:** if $c$ is any normalized
Euclidean symplectic capacity on $(\mathbb{R}^n \times \mathbb{R}^n, \omega_0)$ ($n \ge 1$) and
$f$ is a symplectic embedding of $B^{2n}(r)$ into $Z^{2n}(R)$ ($r, R > 0$), then $r \le R$.
This proof uses strictly the capacity axioms (monotonicity, conformality, and ball/cylinder
normalization). -/
theorem symplecticNonSqueezing_from_normalizedCapacity {n : ℕ} [NeZero n]
    (c : TauCeti.SymplecticCapacity n) (hc : c.IsNormalized) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hf : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
      (TauCeti.symplecticBall n r) (TauCeti.symplecticCylinder n R) f) :
    r ≤ R := by
  have hle : c (TauCeti.symplecticBall n r) ≤ c (TauCeti.symplecticCylinder n R) :=
    c.mono (TauCeti.isOpen_symplecticBall n r) (TauCeti.isOpen_symplecticCylinder n R) ⟨f, hf⟩
  rw [hc.apply_symplecticBall hr, hc.apply_symplecticCylinder hR] at hle
  have hreal : Real.pi * r ^ 2 ≤ Real.pi * R ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg Real.pi_pos.le (sq_nonneg R))).mp hle
  have hsq : r ^ 2 ≤ R ^ 2 := le_of_mul_le_mul_left hreal Real.pi_pos
  nlinarith

/-- Instantiation of `symplecticNonSqueezing_from_normalizedCapacity` using the Euclidean
Hofer–Zehnder symplectic capacity `TauCeti.hoferZehnderSymplecticCapacity`. -/
theorem symplecticNonSqueezing_from_hoferZehnderCapacity {n : ℕ} [NeZero n]
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hf : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
      (TauCeti.symplecticBall n r) (TauCeti.symplecticCylinder n R) f) :
    r ≤ R :=
  symplecticNonSqueezing_from_normalizedCapacity
    (TauCeti.hoferZehnderSymplecticCapacity n)
    (TauCeti.isNormalized_hoferZehnderSymplecticCapacity n) hr hR hf

/-- Every normalized Euclidean symplectic capacity is sandwiched between the Gromov width and the
cylindrical capacity on open subsets, and satisfies the sharp ball/cylinder values $\pi r^2$. -/
theorem normalizedCapacity_sandwiched_by_gromov_cylindrical {n : ℕ} [NeZero n]
    (c : TauCeti.SymplecticCapacity n) (hc : c.IsNormalized)
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    TauCeti.gromovWidth n U ≤ c U ∧ c U ≤ TauCeti.cylindricalCapacity n U :=
  ⟨c.gromovWidth_le_apply hc hU, c.apply_le_cylindricalCapacity hc hU⟩

end NonSqueezingBridge

/-! ### 5. Hofer Displacement Energy and Energy-Capacity Rigidity -/

section HoferOscillationBridge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Hofer-oscillation identity for `HZ°`-admissible Hamiltonians:** for every Hamiltonian $F$
that is Hofer–Zehnder normalized for $W$, its spatial oscillation and constant-in-time Hofer
oscillation both equal $\sup_M F$. -/
theorem hoferOscillation_eq_iSup_of_isHZNormalized {W : Set M} {F : M → ℝ}
    (hF : TauCeti.IsHZNormalized I W F) :
    TauCeti.Floer.spatialOscillation F = (⨆ x, F x) ∧
      TauCeti.Floer.hoferOscillation (fun _ ↦ F) = ⨆ x, F x := by
  obtain ⟨U, _, ⟨u₀, hu₀⟩, _, hzero⟩ := hF.exists_isOpen_eqOn_zero
  have hinf : sInf (range F) = 0 := by
    refine le_antisymm ?_ (le_csInf ⟨F u₀, u₀, rfl⟩ fun _ ⟨x, hx⟩ ↦ hx ▸ hF.nonneg x)
    have hbb : BddBelow (range F) := ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ hF.nonneg x⟩
    calc sInf (range F) ≤ F u₀ := csInf_le hbb ⟨u₀, rfl⟩
      _ = 0 := hzero hu₀
  have hspat : TauCeti.Floer.spatialOscillation F = ⨆ x, F x := by
    rw [TauCeti.Floer.spatialOscillation_def, hinf, sub_zero, sSup_range]
  refine ⟨hspat, ?_⟩
  rw [TauCeti.Floer.hoferOscillation_def]
  simp [hspat]

/-- **Oscillation-supremum formula for `contractibleHZCapacity`:** `contractibleHZCapacity`
coincides with the supremum of constant-in-time Hofer oscillations of `HZ°`-admissible
Hamiltonians. -/
theorem contractibleHZCapacity_eq_iSup_hoferOscillation [IsManifold I ∞ M]
    (σ : TauCeti.SmoothTwoForm I M) (W : Set M) :
    σ.contractibleHZCapacity W =
      ⨆ (F : M → ℝ) (_ : σ.IsContractibleHZAdmissible W F),
        ENNReal.ofReal (TauCeti.Floer.hoferOscillation (fun _ ↦ F)) := by
  rw [TauCeti.SmoothTwoForm.contractibleHZCapacity_def]
  refine iSup_congr fun F ↦ iSup_congr fun hF ↦ ?_
  rw [(hoferOscillation_eq_iSup_of_isHZNormalized hF.toIsHZNormalized).2]

end HoferOscillationBridge

section DisplacementEnergyBridge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma hoferOscillation_const_mul {X : Type*} (α : ℝ) (H : ℝ → X → ℝ) :
    TauCeti.Floer.hoferOscillation (fun t x ↦ α * H t x) =
      |α| * TauCeti.Floer.hoferOscillation H := by
  simp only [TauCeti.Floer.hoferOscillation_def, TauCeti.Floer.spatialOscillation_smul,
    intervalIntegral.integral_const_mul]

private lemma generatingOscillationSet_smul_eq {σ : TauCeti.SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) {α : ℝ} (hα : α ≠ 0) (φ : M → M) :
    (α • σ).GeneratingOscillationSet φ = (|α| * ·) '' (σ.GeneratingOscillationSet φ) := by
  ext v
  simp only [TauCeti.SmoothTwoForm.mem_generatingOscillationSet_iff, mem_image]
  constructor
  · rintro ⟨K_H, hKH, ⟨K, hK, hsupp⟩, hcomp, hflow, rfl⟩
    let H : ℝ → M → ℝ := fun t x ↦ α⁻¹ * K_H t x
    have hvf : (fun t ↦ σ.hamiltonianVectorField (H t)) =
        fun t ↦ (α • σ).hamiltonianVectorField (K_H t) := by
      funext t
      have h1 := (hσ.smul α hα).hamiltonianVectorField_smul_smul (inv_ne_zero hα) (K_H t)
      have h2 : α⁻¹ • (α • σ) = σ := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
      rw [h2] at h1
      exact h1
    refine ⟨TauCeti.Floer.hoferOscillation H, ?_, ?_⟩
    · refine ⟨H, (contDiff_const_smul α⁻¹).comp_contMDiff hKH,
        ⟨K, hK, fun t x hx ↦ by simp [H, hsupp t x hx]⟩, hvf ▸ hcomp, hvf ▸ hflow, rfl⟩
    · have hKH_eq : K_H = fun t x ↦ α * H t x := by
        funext t x; simp [H, mul_inv_cancel_left₀ hα]
      conv_rhs => rw [hKH_eq]
      exact (hoferOscillation_const_mul α H).symm
  · rintro ⟨u, ⟨H, hH, ⟨K, hK, hsupp⟩, hcomp, hflow, rfl⟩, rfl⟩
    let K_H : ℝ → M → ℝ := fun t x ↦ α * H t x
    have hvf : (fun t ↦ (α • σ).hamiltonianVectorField (K_H t)) =
        fun t ↦ σ.hamiltonianVectorField (H t) := by
      funext t
      exact hσ.hamiltonianVectorField_smul_smul hα (H t)
    refine ⟨K_H, (contDiff_const_smul α).comp_contMDiff hH,
      ⟨K, hK, fun t x hx ↦ by simp [K_H, hsupp t x hx]⟩, hvf ▸ hcomp, hvf ▸ hflow,
      hoferOscillation_const_mul α H⟩

variable [I.Boundaryless] [T2Space M]

/-- Rescaling a symplectic two-form by any nonzero scalar $\alpha \in \mathbb{R}^\times$ leaves
the compactly supported Hamiltonian subgroup $\mathrm{Ham}_c(M, \sigma)$ unchanged. -/
theorem mem_compactlySupportedHamiltonianSubgroup_smul_iff {σ : TauCeti.SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) {α : ℝ} (hα : α ≠ 0) (φ : M ≃ₘ⟮I, I⟯ M) :
    φ ∈ (α • σ).compactlySupportedHamiltonianSubgroup (hσ.smul α hα) ↔
      φ ∈ σ.compactlySupportedHamiltonianSubgroup hσ := by
  simp only [TauCeti.SmoothTwoForm.mem_compactlySupportedHamiltonianSubgroup_iff,
    TauCeti.SmoothTwoForm.isCompactlySupportedHamiltonianDiffeomorphism_iff]
  constructor
  · rintro ⟨K_H, hKH, ⟨K, hK, hsupp⟩, hcomp, hflow⟩
    let H : ℝ → M → ℝ := fun t x ↦ α⁻¹ * K_H t x
    have hvf : (fun t ↦ σ.hamiltonianVectorField (H t)) =
        fun t ↦ (α • σ).hamiltonianVectorField (K_H t) := by
      funext t
      have h1 := (hσ.isNondegenerate.smul α hα).hamiltonianVectorField_smul_smul
        (inv_ne_zero hα) (K_H t)
      have h2 : α⁻¹ • (α • σ) = σ := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
      rw [h2] at h1
      exact h1
    exact ⟨H, (contDiff_const_smul α⁻¹).comp_contMDiff hKH,
      ⟨K, hK, fun t x hx ↦ by simp [H, hsupp t x hx]⟩, hvf ▸ hcomp, hvf ▸ hflow⟩
  · rintro ⟨H, hH, ⟨K, hK, hsupp⟩, hcomp, hflow⟩
    let K_H : ℝ → M → ℝ := fun t x ↦ α * H t x
    have hvf : (fun t ↦ (α • σ).hamiltonianVectorField (K_H t)) =
        fun t ↦ σ.hamiltonianVectorField (H t) := by
      funext t
      exact hσ.isNondegenerate.hamiltonianVectorField_smul_smul hα (H t)
    exact ⟨K_H, (contDiff_const_smul α).comp_contMDiff hH,
      ⟨K, hK, fun t x hx ↦ by simp [K_H, hsupp t x hx]⟩, hvf ▸ hcomp, hvf ▸ hflow⟩

/-- The **Hofer displacement energy** of a subset $A \subseteq M$ in a symplectic manifold
$(M, \sigma)$:
$$e(A; M, \sigma) \coloneqq \inf \bigl\{ \|\varphi\|_{\mathrm{H}} \;\big|\;
  \varphi \in \mathrm{Ham}_c(M, \sigma),\; \varphi(A) \cap A = \emptyset \bigr\} \in [0, \infty].$$
When $A$ is non-displaceable by compactly supported Hamiltonian diffeomorphisms, the infimum over
the empty index set in $[0, \infty]$ equals $\infty$. -/
def displacementEnergy (σ : TauCeti.SmoothTwoForm I M) (hσ : σ.IsSymplectic) (A : Set M) :
    ℝ≥0∞ :=
  ⨅ (φ : σ.compactlySupportedHamiltonianSubgroup hσ) (_ : Disjoint (φ.1 '' A) A),
    ENNReal.ofReal (σ.hoferNorm hσ φ)

/-- Definitional formula for `displacementEnergy`. -/
theorem displacementEnergy_def (σ : TauCeti.SmoothTwoForm I M) (hσ : σ.IsSymplectic) (A : Set M) :
    displacementEnergy σ hσ A =
      ⨅ (φ : σ.compactlySupportedHamiltonianSubgroup hσ) (_ : Disjoint (φ.1 '' A) A),
        ENNReal.ofReal (σ.hoferNorm hσ φ) := by
  rfl

/-- Characterization of lower bounds on `displacementEnergy`. -/
theorem le_displacementEnergy_iff {σ : TauCeti.SmoothTwoForm I M} {hσ : σ.IsSymplectic}
    {A : Set M} {a : ℝ≥0∞} :
    a ≤ displacementEnergy σ hσ A ↔
      ∀ φ : σ.compactlySupportedHamiltonianSubgroup hσ, Disjoint (φ.1 '' A) A →
        a ≤ ENNReal.ofReal (σ.hoferNorm hσ φ) :=
  le_iInf₂_iff

/-- Any compactly supported Hamiltonian diffeomorphism displacing `A` provides an upper bound on
`displacementEnergy σ hσ A`. -/
theorem displacementEnergy_le_of_disjoint {σ : TauCeti.SmoothTwoForm I M} {hσ : σ.IsSymplectic}
    {A : Set M} (φ : σ.compactlySupportedHamiltonianSubgroup hσ) (hdisj : Disjoint (φ.1 '' A) A) :
    displacementEnergy σ hσ A ≤ ENNReal.ofReal (σ.hoferNorm hσ φ) :=
  iInf₂_le φ hdisj

/-- The empty set has zero displacement energy. -/
@[simp]
theorem displacementEnergy_empty (σ : TauCeti.SmoothTwoForm I M) (hσ : σ.IsSymplectic) :
    displacementEnergy σ hσ ∅ = 0 := by
  refine le_antisymm ?_ (bot_le)
  calc displacementEnergy σ hσ ∅
      ≤ ENNReal.ofReal (σ.hoferNorm hσ 1) :=
        displacementEnergy_le_of_disjoint 1 (by simp)
    _ = 0 := by simp [TauCeti.SmoothTwoForm.hoferNorm_one]

/-- Monotonicity of Hofer displacement energy under subset inclusion. -/
theorem displacementEnergy_mono {σ : TauCeti.SmoothTwoForm I M} {hσ : σ.IsSymplectic}
    {A B : Set M} (hAB : A ⊆ B) :
    displacementEnergy σ hσ A ≤ displacementEnergy σ hσ B := by
  rw [le_displacementEnergy_iff]
  intro φ hdisj
  exact displacementEnergy_le_of_disjoint φ (hdisj.mono (image_mono hAB) hAB)

/-- Symplectomorphism invariance of Hofer displacement energy: if
$\theta \in \mathrm{Symp}(M, \sigma)$, then $e(\theta(A); M, \sigma) = e(A; M, \sigma)$. -/
theorem displacementEnergy_image_of_mem_diffeomorphStabilizer
    {σ : TauCeti.SmoothTwoForm I M} {hσ : σ.IsSymplectic}
    {θ : M ≃ₘ⟮I, I⟯ M} (hθ : θ ∈ TauCeti.SmoothForm.diffeomorphStabilizer σ) (A : Set M) :
    displacementEnergy σ hσ (θ '' A) = displacementEnergy σ hσ A := by
  refine le_antisymm ?_ ?_
  · rw [le_displacementEnergy_iff]
    intro φ hdisj
    let ψ : σ.compactlySupportedHamiltonianSubgroup hσ :=
      ⟨Diffeomorph.diffCongr θ φ.1,
        TauCeti.SmoothTwoForm.diffCongr_mem_compactlySupportedHamiltonianSubgroup hσ hθ φ.2⟩
    have hdisj' : Disjoint (ψ.1 '' (θ '' A)) (θ '' A) := by
      have himg : ψ.1 '' (θ '' A) = θ '' (φ.1 '' A) := by
        ext y
        simp only [mem_image, ψ, Diffeomorph.diffCongr_apply]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨φ.1 a, ⟨a, ha, rfl⟩, by simp⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨θ a, ⟨a, ha, rfl⟩, by simp⟩
      rw [himg]
      exact Set.disjoint_image_of_injective θ.injective hdisj
    calc displacementEnergy σ hσ (θ '' A)
        ≤ ENNReal.ofReal (σ.hoferNorm hσ ψ) := displacementEnergy_le_of_disjoint ψ hdisj'
      _ = ENNReal.ofReal (σ.hoferNorm hσ φ) := by
          rw [TauCeti.SmoothTwoForm.hoferNorm_diffCongr hσ hθ φ]
  · rw [le_displacementEnergy_iff]
    intro φ hdisj
    have hθinv : θ.symm ∈ TauCeti.SmoothForm.diffeomorphStabilizer σ :=
      (TauCeti.SmoothForm.diffeomorphStabilizer σ).inv_mem hθ
    let ψ : σ.compactlySupportedHamiltonianSubgroup hσ :=
      ⟨Diffeomorph.diffCongr θ.symm φ.1,
        TauCeti.SmoothTwoForm.diffCongr_mem_compactlySupportedHamiltonianSubgroup hσ hθinv φ.2⟩
    have hdisj' : Disjoint (ψ.1 '' A) A := by
      rw [Set.disjoint_left] at hdisj ⊢
      rintro y ⟨a, ha, rfl⟩ hy
      have hmem1 : θ (ψ.1 a) ∈ φ.1 '' (θ '' A) := by
        refine ⟨θ a, ⟨a, ha, rfl⟩, ?_⟩
        simp [ψ, Diffeomorph.diffCongr_apply]
        rfl
      have hmem2 : θ (ψ.1 a) ∈ θ '' A := ⟨ψ.1 a, hy, rfl⟩
      exact hdisj hmem1 hmem2
    calc displacementEnergy σ hσ A
        ≤ ENNReal.ofReal (σ.hoferNorm hσ ψ) := displacementEnergy_le_of_disjoint ψ hdisj'
      _ = ENNReal.ofReal (σ.hoferNorm hσ φ) := by
          rw [TauCeti.SmoothTwoForm.hoferNorm_diffCongr hσ hθinv φ]

/-- Exact symplectomorphism invariance of Hofer displacement energy on $(M, -d\theta)$. -/
theorem displacementEnergy_image_of_exactSymplectomorphism
    {θ : TauCeti.SmoothForm I M ℝ 1}
    (hσ : TauCeti.SmoothTwoForm.IsSymplectic (-TauCeti.mextDerivₗ I 1 θ))
    {ψ : M ≃ₘ⟮I, I⟯ M} (hψ : ψ ∈ PaperLib.Symplectic.exactSymplectomorphismSubgroup θ)
    (A : Set M) :
    displacementEnergy (-TauCeti.mextDerivₗ I 1 θ) hσ (ψ '' A) =
      displacementEnergy (-TauCeti.mextDerivₗ I 1 θ) hσ A :=
  displacementEnergy_image_of_mem_diffeomorphStabilizer
    (PaperLib.Symplectic.exactSymplectomorphismSubgroup_le_diffeomorphStabilizer θ hψ) A

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma bddBelow_generatingOscillationSet_local {σ : TauCeti.SmoothTwoForm I M} (φ : M → M) :
    BddBelow (σ.GeneratingOscillationSet φ) := by
  refine ⟨0, fun w hw ↦ ?_⟩
  rcases hw with ⟨G, hG, ⟨K, hK, hsupp⟩, _, _, rfl⟩
  rcases isEmpty_or_nonempty M with hE | hNE
  · rw [show G = 0 from funext fun _ ↦ funext fun x ↦ hE.elim x,
      TauCeti.Floer.hoferOscillation_zero]
  · have hba : ∀ t ∈ Icc (0 : ℝ) 1, BddAbove (range (G t)) := fun t _ ↦ by
      have hcont : Continuous (G t) :=
        hG.continuous.comp (continuous_const.prodMk continuous_id)
      obtain ⟨C, hC⟩ := (hK.image hcont).bddAbove
      refine ⟨max C 0, ?_⟩
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ K
      · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      · rw [hsupp t x hx]; exact le_max_right _ _
    have hbb : ∀ t ∈ Icc (0 : ℝ) 1, BddBelow (range (G t)) := fun t _ ↦ by
      have hcont : Continuous (G t) :=
        hG.continuous.comp (continuous_const.prodMk continuous_id)
      obtain ⟨C, hC⟩ := (hK.image hcont).bddBelow
      refine ⟨min C 0, ?_⟩
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ K
      · exact (min_le_left _ _).trans (hC ⟨x, hx, rfl⟩)
      · rw [hsupp t x hx]; exact min_le_right _ _
    exact TauCeti.Floer.hoferOscillation_nonneg hba hbb

/-- **Signed conformality of the Hofer norm:** rescaling $\sigma$ by any $\alpha \neq 0$ scales
`TauCeti.SmoothTwoForm.hoferNorm` by $|\alpha|$. -/
theorem hoferNorm_smul_abs {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {α : ℝ} (hα : α ≠ 0) (φ : σ.compactlySupportedHamiltonianSubgroup hσ) :
    (α • σ).hoferNorm (hσ.smul α hα)
        ⟨φ.1, (mem_compactlySupportedHamiltonianSubgroup_smul_iff hσ hα φ.1).mpr φ.2⟩ =
      |α| * σ.hoferNorm hσ φ := by
  rw [TauCeti.SmoothTwoForm.hoferNorm_def, TauCeti.SmoothTwoForm.hoferNorm_def,
    generatingOscillationSet_smul_eq hσ.isNondegenerate hα φ.1]
  exact Real.sInf_smul_of_nonneg (abs_nonneg α) (σ.GeneratingOscillationSet φ.1)

/-- **Signed conformality of Hofer displacement energy:** for every symplectic two-form $\sigma$
and nonzero $\alpha \in \mathbb{R}$,
$e(A; M, \alpha\sigma) = |\alpha|\, e(A; M, \sigma)$. -/
theorem displacementEnergy_smul_abs {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {α : ℝ} (hα : α ≠ 0) (A : Set M) :
    displacementEnergy (α • σ) (hσ.smul α hα) A =
      ENNReal.ofReal |α| * displacementEnergy σ hσ A := by
  have hntop : ENNReal.ofReal |α| ≠ ⊤ := ENNReal.ofReal_ne_top
  have hne0 : ENNReal.ofReal |α| ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hα)).ne'
  refine le_antisymm ?_ ?_
  · rw [displacementEnergy_def, displacementEnergy_def, ENNReal.mul_iInf_of_ne hne0 hntop]
    refine le_iInf fun φ ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hne0 hntop]
    refine le_iInf fun hdisj ↦ ?_
    let φ' : (α • σ).compactlySupportedHamiltonianSubgroup (hσ.smul α hα) :=
      ⟨φ.1, (mem_compactlySupportedHamiltonianSubgroup_smul_iff hσ hα φ.1).mpr φ.2⟩
    have hle := displacementEnergy_le_of_disjoint (σ := α • σ) (hσ := hσ.smul α hα) φ' hdisj
    rw [hoferNorm_smul_abs hσ hα φ, ENNReal.ofReal_mul (abs_nonneg α)] at hle
    exact hle
  · rw [le_displacementEnergy_iff]
    intro φ' hdisj
    let φ : σ.compactlySupportedHamiltonianSubgroup hσ :=
      ⟨φ'.1, (mem_compactlySupportedHamiltonianSubgroup_smul_iff hσ hα φ'.1).mp φ'.2⟩
    have heq : (α • σ).hoferNorm (hσ.smul α hα) φ' = |α| * σ.hoferNorm hσ φ :=
      hoferNorm_smul_abs hσ hα φ
    rw [heq, ENNReal.ofReal_mul (abs_nonneg α)]
    exact mul_le_mul_right (displacementEnergy_le_of_disjoint φ hdisj) _

/-- **Non-displaceability of the full manifold:** on any nonempty symplectic manifold $(M, \sigma)$,
$e(M; M, \sigma) = \infty$. -/
@[simp]
theorem displacementEnergy_univ [Nonempty M] (σ : TauCeti.SmoothTwoForm I M)
    (hσ : σ.IsSymplectic) :
    displacementEnergy σ hσ Set.univ = ⊤ := by
  rw [eq_top_iff, le_displacementEnergy_iff]
  intro φ hdisj
  obtain ⟨x⟩ := ‹Nonempty M›
  exfalso
  exact Set.disjoint_left.mp hdisj ⟨φ.1.symm x, trivial, φ.1.apply_symm_apply x⟩ trivial

/-- **Liouville half-volume non-displaceability obstruction:** on a symplectic manifold
$(M, \sigma)$ of finite total Liouville measure (for example, any compact symplectic manifold),
if a measurable subset $A \subseteq M$ satisfies
$\mu_\sigma(M) < 2\,\mu_\sigma(A)$, then no compactly supported Hamiltonian diffeomorphism can
displace $A$, so $e(A; M, \sigma) = \infty$. -/
theorem displacementEnergy_eq_top_of_two_mul_liouvilleMeasure_gt
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsSymplectic) {n : ℕ}
    [Fact (Module.finrank ℝ E = 2 * n)]
    {A : Set M} (hA : MeasurableSet A)
    (hvol : σ.liouvilleMeasure n Set.univ < 2 * σ.liouvilleMeasure n A) :
    displacementEnergy σ hσ A = ⊤ := by
  rw [eq_top_iff, le_displacementEnergy_iff]
  intro φ hdisj
  exfalso
  have hstab : φ.1 ∈ TauCeti.SmoothForm.diffeomorphStabilizer σ :=
    TauCeti.SmoothTwoForm.hamiltonianSubgroup_le_diffeomorphStabilizer hσ
      (TauCeti.SmoothTwoForm.compactlySupportedHamiltonianSubgroup_le_hamiltonianSubgroup hσ φ.2)
  have hpull : TauCeti.mpullback I I φ.1 σ.1 = σ.1 := by
    have h1 := congrArg Subtype.val (TauCeti.SmoothForm.mem_diffeomorphStabilizer.mp hstab)
    rwa [TauCeti.SmoothForm.coe_mpullback] at h1
  have hmp : MeasurePreserving φ.1 (σ.liouvilleMeasure n) (σ.liouvilleMeasure n) :=
    φ.1.toHomeomorph.measurePreserving_liouvilleMeasure (n := n)
      (φ.1.contMDiff.mdifferentiable (by simp)) hpull
  have hmeas_img : MeasurableSet (φ.1 '' A) :=
    φ.1.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hA
  have hpre : φ.1 ⁻¹' (φ.1 '' A) = A := Set.preimage_image_eq A φ.1.injective
  have heq : σ.liouvilleMeasure n (φ.1 '' A) = σ.liouvilleMeasure n A := by
    rw [← hmp.measure_preimage hmeas_img.nullMeasurableSet, hpre]
  have hle : 2 * σ.liouvilleMeasure n A ≤ σ.liouvilleMeasure n Set.univ := by
    calc 2 * σ.liouvilleMeasure n A
        = σ.liouvilleMeasure n (φ.1 '' A) + σ.liouvilleMeasure n A := by rw [two_mul, heq]
      _ = σ.liouvilleMeasure n (φ.1 '' A ∪ A) := (measure_union hdisj hA).symm
      _ ≤ σ.liouvilleMeasure n Set.univ := measure_mono (subset_univ _)
  exact hvol.not_ge hle

/-- **Energy-capacity rigidity bundle:**
1. Every compactly supported Hamiltonian $\varphi \in \mathrm{Ham}_c(M, \sigma)$ generated by $H$
   that displaces $A$ gives $e(A; M, \sigma) \le \|\varphi\|_{\mathrm{H}} \le \|H\|_{\mathrm{osc}}$.
2. Every `HZ°`-admissible Hamiltonian $F$ for $A$ satisfies
   $\|F\|_{\mathrm{osc}} \le c^\circ_{\mathrm{HZ}}(A, \sigma)$.
3. For any non-displaceable subset $A \subseteq M$ (in particular any measurable set with
   $\mu_\sigma(M) < 2\,\mu_\sigma(A)$), $e(A; M, \sigma) = \infty$ dominates every
   `AbstractSymplecticCapacity` value $c(\sigma, A)$ and in particular
   $c^\circ_{\mathrm{HZ}}(A, \sigma) \le e(A; M, \sigma)$. -/
theorem displacementEnergy_capacity_inequality
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsSymplectic) (A : Set M) :
    (∀ (φ : σ.compactlySupportedHamiltonianSubgroup hσ), Disjoint (φ.1 '' A) A →
        ∀ {H : ℝ → M → ℝ},
          TauCeti.Floer.hoferOscillation H ∈ σ.GeneratingOscillationSet φ.1 →
          displacementEnergy σ hσ A ≤ ENNReal.ofReal (σ.hoferNorm hσ φ) ∧
            ENNReal.ofReal (σ.hoferNorm hσ φ) ≤ ENNReal.ofReal (TauCeti.Floer.hoferOscillation H)) ∧
      (∀ (F : M → ℝ), σ.IsContractibleHZAdmissible A F →
        ENNReal.ofReal (TauCeti.Floer.hoferOscillation (fun _ ↦ F)) ≤
          σ.contractibleHZCapacity A) ∧
      ((∀ φ : σ.compactlySupportedHamiltonianSubgroup hσ, ¬ Disjoint (φ.1 '' A) A) →
        ∀ (c : AbstractSymplecticCapacity I M),
          c.cap σ A ≤ displacementEnergy σ hσ A ∧
            σ.contractibleHZCapacity A ≤ displacementEnergy σ hσ A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ hdisj H hH
    refine ⟨displacementEnergy_le_of_disjoint φ hdisj, ENNReal.ofReal_le_ofReal ?_⟩
    rw [TauCeti.SmoothTwoForm.hoferNorm_def]
    exact csInf_le (bddBelow_generatingOscillationSet_local φ.1) hH
  · intro F hF
    rw [(hoferOscillation_eq_iSup_of_isHZNormalized hF.toIsHZNormalized).2]
    exact hF.ofReal_iSup_le_contractibleHZCapacity
  · intro hnd c
    have htop : displacementEnergy σ hσ A = ⊤ := by
      rw [eq_top_iff, le_displacementEnergy_iff]
      intro φ hdisj
      exact (hnd φ hdisj).elim
    rw [htop]
    exact ⟨le_top, le_top⟩

end DisplacementEnergyBridge

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on the symplectic cylinder $(\mathbb{R}/\mathbb{Z}) \times \mathbb{R}$:
the exact symplectomorphism `cylinderMomentumShift 1 0` preserves `contractibleHZCapacity`,
whereas nonzero shifts `cylinderMomentumShift 1 c` ($c \neq 0$) preserve the symplectic form and
its capacity without being exact symplectomorphisms. -/
theorem cylinder_exact_capacity_invariance_witness (c : ℝ) (hc : c ≠ 0)
    (W : Set (AddCircle (1 : ℝ) × ℝ)) :
    let σ : TauCeti.SmoothTwoForm (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle (1 : ℝ) × ℝ) :=
      -TauCeti.mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ)) 1 (PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ))
    (PaperLib.Symplectic.cylinderMomentumShift (1 : ℝ) 0 ∈
        PaperLib.Symplectic.exactSymplectomorphismSubgroup
          (PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ))) ∧
      (PaperLib.Symplectic.cylinderMomentumShift (1 : ℝ) c ∉
        PaperLib.Symplectic.exactSymplectomorphismSubgroup
          (PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ))) ∧
      (σ.contractibleHZCapacity (PaperLib.Symplectic.cylinderMomentumShift (1 : ℝ) c '' W) =
        σ.contractibleHZCapacity W) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [PaperLib.Symplectic.cylinderMomentumShift_mem_exactSymplectomorphismSubgroup_iff]
  · rw [PaperLib.Symplectic.cylinderMomentumShift_mem_exactSymplectomorphismSubgroup_iff]
    exact hc
  · exact (PaperLib.Symplectic.isSymplectic_neg_mextDerivₗ_cylinderLiouvilleForm
        (1 : ℝ)).isNondegenerate
      |>.contractibleHZCapacity_image (PaperLib.Symplectic.cylinderMomentumShift (1 : ℝ) c)
      (TauCeti.SmoothForm.mem_diffeomorphStabilizer.mp
        (PaperLib.Symplectic.cylinderMomentumShift_mem_diffeomorphStabilizer (1 : ℝ) c)) W

/-- Non-vacuity witness on the two-sphere $(S^2, \omega_{S^2})$: the area form is non-exact yet
its `AbstractSymplecticCapacity` (`contractibleHZAbstractCapacity`) satisfies signed conformality
and the full sphere has infinite Hofer displacement energy. -/
theorem sphereAreaForm_nondisplaceable_witness :
    (∀ θ : TauCeti.SmoothForm (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 1,
        TauCeti.sphereAreaForm ≠ -TauCeti.mextDerivₗ (𝓡 2) 1 θ) ∧
      ((-TauCeti.sphereAreaForm).contractibleHZCapacity Set.univ =
        TauCeti.sphereAreaForm.contractibleHZCapacity Set.univ) ∧
      (displacementEnergy TauCeti.sphereAreaForm TauCeti.isSymplectic_sphereAreaForm Set.univ =
        ⊤) := by
  have hsymp := TauCeti.isSymplectic_sphereAreaForm
  have _ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  refine ⟨?_, contractibleHZCapacity_neg hsymp.isNondegenerate Set.univ,
    displacementEnergy_univ TauCeti.sphereAreaForm hsymp⟩
  intro θ
  exact hsymp.ne_neg_mextDerivₗ (n := 1) (by simp) le_rfl θ

/-- Sharpness witness for normalized Euclidean capacities: in dimension $2n = 4$ ($n = 2$),
there is no symplectic embedding of $B^4(2)$ into $Z^4(1)$, while $B^4(1)$ embeds into $Z^4(2)$,
and every normalized capacity evaluates to $4\pi$ on $B^4(2)$ and $\pi$ on $Z^4(1)$. -/
theorem normalizedCapacity_ball_sharpness_witness (c : TauCeti.SymplecticCapacity 2)
    (hc : c.IsNormalized) :
    c (TauCeti.symplecticBall 2 2) = ENNReal.ofReal (4 * Real.pi) ∧
      c (TauCeti.symplecticCylinder 2 1) = ENNReal.ofReal Real.pi ∧
      (¬ ∃ f, (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).IsSymplecticEmbeddingOn
        (TauCeti.symplecticBall 2 2) (TauCeti.symplecticCylinder 2 1) f) ∧
      (∃ f, (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).IsSymplecticEmbeddingOn
        (TauCeti.symplecticBall 2 1) (TauCeti.symplecticCylinder 2 2) f) := by
  refine ⟨?_, ?_, ?_, TauCeti.exists_isSymplecticEmbeddingOn_ball_cylinder_of_le (by norm_num)⟩
  · rw [hc.apply_symplecticBall (by norm_num)]
    ring_nf
  · exact (TauCeti.SymplecticCapacity.isNormalized_iff.mp hc).2
  · rintro ⟨f, hf⟩
    have hle := symplecticNonSqueezing_from_normalizedCapacity c hc (by norm_num) (by norm_num) hf
    norm_num at hle

end Witnesses

end Symplectic.CapacityInterop
