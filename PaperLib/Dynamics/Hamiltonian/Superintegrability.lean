module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone

/-!
# Superintegrability, Particular Integrals, and the Isotropic Harmonic Oscillator

Framework for superintegrable and maximally superintegrable Hamiltonian systems, particular
integrals and particular involution on symplectic manifolds, polynomial regular-locus density over
`RCLike` fields, coordinate-free isotropic harmonic oscillator observables on real inner product
spaces, finite-index Euclidean realizations, and Liouville complete integrability (`d ≥ 1`) and
maximal superintegrability (`d ≥ 2`, including `d = 4`) of the $d$-dimensional isotropic harmonic
oscillator. All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.Dynamics.IsSuperintegrableSystem`, `PaperLib.Dynamics.IsMaximalSuperintegrableSystem`:
  superintegrable and maximally superintegrable systems on symplectic manifolds.
- `PaperLib.Dynamics.IsParticularIntegral`, `PaperLib.Dynamics.IsParticularIntegralOn`,
  `PaperLib.Dynamics.InParticularInvolutionOn`: global and submanifold-restricted particular
  integrals and particular involution, and conservation along integral curves
  (`apply_eq_of_isMIntegralCurveOn_of_isInvertible`, `apply_eq_of_isMIntegralCurveOn`).
- `PaperLib.Dynamics.dense_isRegularPoint_of_poly_fderiv`: dense regular locus for maps into
  `ι → 𝕜` (`[RCLike 𝕜]`, `[Fintype ι]`) with polynomial directional derivatives.
- `PaperLib.Dynamics.isotropicOscillatorHamiltonian`,
  `PaperLib.Dynamics.angularMomentumObservable`, `PaperLib.Dynamics.fradkinObservable`,
  `PaperLib.Dynamics.hilbertStdSymplecticForm`: coordinate-free observables, canonical constant
  symplectic form, gradients, orthonormal-basis trace (`sum_fradkinObservable_orthonormalBasis`),
  and Hilbert-space Poisson algebra.
- `PaperLib.Dynamics.EuclideanPhase`, `PaperLib.Dynamics.euclideanAngularMomentum`,
  `PaperLib.Dynamics.euclideanFradkinTensor`: arbitrary index `ι` and `RCLike 𝕜` coordinate
  observables and real symplectic Poisson algebra.
- `PaperLib.Dynamics.IsoPhase`, `PaperLib.Dynamics.isoOscillatorHamiltonian`,
  `PaperLib.Dynamics.isoAngularMomentum`, `PaperLib.Dynamics.fradkinTensor`,
  `PaperLib.Dynamics.isoOscillatorHamiltonianCommuting`,
  `PaperLib.Dynamics.isoOscillatorHamiltonianIntegrals`,
  `PaperLib.Dynamics.isIntegrableSystem_isoOscillatorHamiltonianCommuting`,
  `PaperLib.Dynamics.isMaximalSuperintegrableSystem_isoOscillatorHamiltonianIntegrals`,
  `PaperLib.Dynamics.isIntegrableSystem_isoOscillator4D`,
  `PaperLib.Dynamics.isMaximalSuperintegrableSystem_isoOscillator4D`: `Fin d` isotropic harmonic
  oscillator API, general $d$-dimensional integrability (`d ≥ 1`) and maximal superintegrability
  (`d ≥ 2`), and 4D specializations.

## References

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Graduate Texts in Mathematics,
  Springer (1989), DOI: 10.1007/978-1-4757-2063-1.
- N. W. Evans, *Superintegrability in classical mechanics*, Physical Review A **41** (1990),
  5666–5676, DOI: 10.1103/physreva.41.5666.
- F. Fassò, *Superintegrable Hamiltonian Systems: Geometry and Perturbations*, Acta Applicandae
  Mathematicae **87** (2005), 93–121, DOI: 10.1007/s10440-005-1139-8.
- W. Miller, S. Post, and P. Winternitz, *Classical and quantum superintegrability with
  applications*, J. Phys. A **46** (2013), 423001, DOI: 10.1088/1751-8113/46/42/423001.
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, Oxford University Press (2017),
  DOI: 10.1093/oso/9780198794899.001.0001.
-/

namespace PaperLib.Dynamics

open Function Module Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

/-! ### Superintegrable and maximally superintegrable Hamiltonian systems -/

section ManifoldSuperintegrability

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth family `G : M → κ → ℝ` of first integrals of a Hamiltonian `Ham : M → ℝ` on a
symplectic manifold `(M, σ)` is **superintegrable** if the differentials `dG_x` are surjective on a
dense set of points and `G` contains an `n`-degree-of-freedom Liouville--Arnold completely
integrable subsystem with strictly fewer than `Fintype.card κ` integrals. -/
@[expose] public def IsSuperintegrableSystem (σ : SmoothTwoForm I M) (Ham : M → ℝ)
    {κ : Type*} [Fintype κ] (G : M → κ → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ, κ → ℝ) ∞ G ∧
    (∀ a, σ.IsFirstIntegral Ham (G · a)) ∧
    Dense {x | IsRegularPoint I 𝓘(ℝ, κ → ℝ) G x} ∧
    ∃ (n : ℕ) (emb : Fin n ↪ κ),
      σ.IsIntegrableSystem (fun x i ↦ G x (emb i)) ∧ n < Fintype.card κ

/-- Unfolding lemma for `IsSuperintegrableSystem`. -/
public theorem isSuperintegrableSystem_iff (σ : SmoothTwoForm I M) (Ham : M → ℝ)
    {κ : Type*} [Fintype κ] (G : M → κ → ℝ) :
    IsSuperintegrableSystem σ Ham G ↔
      ContMDiff I 𝓘(ℝ, κ → ℝ) ∞ G ∧
        (∀ a, σ.IsFirstIntegral Ham (G · a)) ∧
        Dense {x | IsRegularPoint I 𝓘(ℝ, κ → ℝ) G x} ∧
        ∃ (n : ℕ) (emb : Fin n ↪ κ),
          σ.IsIntegrableSystem (fun x i ↦ G x (emb i)) ∧ n < Fintype.card κ :=
  Iff.rfl

/-- A superintegrable system `G : M → κ → ℝ` on a `2n`-dimensional symplectic manifold `(M, σ)` is
**maximally superintegrable** if it has `2n - 1` functionally independent integrals, i.e.
`Fintype.card κ + 1 = Module.finrank ℝ E`. -/
@[expose] public def IsMaximalSuperintegrableSystem (σ : SmoothTwoForm I M) (Ham : M → ℝ)
    {κ : Type*} [Fintype κ] (G : M → κ → ℝ) : Prop :=
  IsSuperintegrableSystem σ Ham G ∧ Fintype.card κ + 1 = Module.finrank ℝ E

/-- Unfolding lemma for `IsMaximalSuperintegrableSystem`. -/
public theorem isMaximalSuperintegrableSystem_iff (σ : SmoothTwoForm I M) (Ham : M → ℝ)
    {κ : Type*} [Fintype κ] (G : M → κ → ℝ) :
    IsMaximalSuperintegrableSystem σ Ham G ↔
      IsSuperintegrableSystem σ Ham G ∧ Fintype.card κ + 1 = Module.finrank ℝ E :=
  Iff.rfl

namespace IsSuperintegrableSystem

variable {σ : SmoothTwoForm I M} {Ham : M → ℝ} {κ : Type*} [Fintype κ] {G : M → κ → ℝ}

/-- Every component of a superintegrable system is constant along global integral curves of the
Hamiltonian vector field of `Ham` when `σ` is nondegenerate. -/
public theorem apply_eq_of_isMIntegralCurve (h : IsSuperintegrableSystem σ Ham G)
    (hσ : σ.IsNondegenerate) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField Ham)) (a : κ) (s t : ℝ) :
    G (γ t) a = G (γ s) a := by
  have hGa : MDifferentiable I 𝓘(ℝ) (G · a) :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) a).contMDiff.comp
      h.1)).mdifferentiable (by simp)
  exact (h.2.1 a).apply_eq_of_isMIntegralCurve hσ hγ (fun u ↦ hGa (γ u)) s t

/-- In a superintegrable system on a `2n`-dimensional manifold, the number of integrals strictly
exceeds half the dimension (`Module.finrank ℝ E < 2 * Fintype.card κ`). -/
public theorem finrank_lt_two_mul_card (h : IsSuperintegrableSystem σ Ham G) :
    Module.finrank ℝ E < 2 * Fintype.card κ := by
  obtain ⟨n, _, hint, hlt⟩ := h.2.2.2
  have hdim := hint.two_mul_card_eq_finrank
  simp only [Fintype.card_fin] at hdim
  omega

end IsSuperintegrableSystem

namespace IsMaximalSuperintegrableSystem

variable {σ : SmoothTwoForm I M} {Ham : M → ℝ} {κ : Type*} [Fintype κ] {G : M → κ → ℝ}

/-- In a maximally superintegrable system on a `2n`-dimensional manifold, the number of integrals
is `2 * n - 1` and `2 ≤ n`. -/
public theorem card_eq_two_mul_sub_one (h : IsMaximalSuperintegrableSystem σ Ham G) :
    ∃ n : ℕ, 2 ≤ n ∧ Module.finrank ℝ E = 2 * n ∧ Fintype.card κ = 2 * n - 1 := by
  obtain ⟨n, _, hint, hlt⟩ := h.1.2.2.2
  have hdim := hint.two_mul_card_eq_finrank
  simp only [Fintype.card_fin] at hdim
  have hmax := h.2
  refine ⟨n, ?_, hdim.symm, ?_⟩ <;> omega

end IsMaximalSuperintegrableSystem

end ManifoldSuperintegrability

/-! ### Particular integrals and particular involution -/

section ParticularIntegrability

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A smooth function `f : M → ℝ` is a global **particular integral** of a Hamiltonian `Ham`
with respect to `σ` if `f` is smooth (`ContMDiff I 𝓘(ℝ) ∞ f`) and there exists a smooth function
`a : M → ℝ` such that `{f, Ham}(x) = a(x) f(x)` for all `x ∈ M`. -/
@[expose] public def IsParticularIntegral (σ : SmoothTwoForm I M) (Ham f : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ f ∧
    ∃ a : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ a ∧ ∀ x, σ.poissonBracket f Ham x = a x * f x

/-- Unfolding lemma for `IsParticularIntegral`. -/
public theorem isParticularIntegral_iff (σ : SmoothTwoForm I M) (Ham f : M → ℝ) :
    IsParticularIntegral σ Ham f ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧
        ∃ a : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ a ∧ ∀ x, σ.poissonBracket f Ham x = a x * f x :=
  Iff.rfl

/-- Every global particular integral is smooth (`ContMDiff I 𝓘(ℝ) ∞ f`). -/
public theorem IsParticularIntegral.contMDiff {σ : SmoothTwoForm I M} {Ham f : M → ℝ}
    (hf : IsParticularIntegral σ Ham f) :
    ContMDiff I 𝓘(ℝ) ∞ f :=
  hf.1

/-- A smooth function whose Poisson bracket with `Ham` vanishes everywhere is both a global
particular integral (with zero multiplier `a = 0`) and a Liouville first integral. -/
public theorem IsParticularIntegral.isFirstIntegral_of_eq_zero {σ : SmoothTwoForm I M}
    {Ham f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (h : ∀ x, σ.poissonBracket f Ham x = 0) :
    IsParticularIntegral σ Ham f ∧ σ.IsFirstIntegral Ham f :=
  ⟨⟨hf, fun _ ↦ 0, contMDiff_const, fun x ↦ by simpa using h x⟩,
    (SmoothTwoForm.isFirstIntegral_iff).2 h⟩

/-- At every point where a global particular integral `f` vanishes, its Poisson bracket with `Ham`
vanishes. -/
public theorem IsParticularIntegral.poissonBracket_eq_zero_of_eq_zero {σ : SmoothTwoForm I M}
    {Ham f : M → ℝ} (hf : IsParticularIntegral σ Ham f) {x : M} (hx : f x = 0) :
    σ.poissonBracket f Ham x = 0 := by
  obtain ⟨_, a, _, ha⟩ := hf
  rw [ha x, hx, mul_zero]

/-- A function `f : M → ℝ` is a **particular integral on a subset** `S ⊆ M` (typically an invariant
submanifold or trajectory) if `{f, Ham}(x) = 0` for all `x ∈ S`. -/
@[expose] public def IsParticularIntegralOn (σ : SmoothTwoForm I M) (Ham f : M → ℝ)
    (S : Set M) : Prop :=
  ∀ x ∈ S, σ.poissonBracket f Ham x = 0

/-- Unfolding lemma for `IsParticularIntegralOn`. -/
public theorem isParticularIntegralOn_iff (σ : SmoothTwoForm I M) (Ham f : M → ℝ) (S : Set M) :
    IsParticularIntegralOn σ Ham f S ↔ ∀ x ∈ S, σ.poissonBracket f Ham x = 0 :=
  Iff.rfl

/-- Every global first integral is a particular integral on every subset `S ⊆ M`. -/
public theorem IsParticularIntegralOn.of_isFirstIntegral {σ : SmoothTwoForm I M} {Ham f : M → ℝ}
    (hf : σ.IsFirstIntegral Ham f) (S : Set M) :
    IsParticularIntegralOn σ Ham f S :=
  fun x _ ↦ (SmoothTwoForm.isFirstIntegral_iff).1 hf x

/-- If `f` is a particular integral of `Ham` on `S ⊆ M` and the flat map `σ.flat x` is invertible
at every `x ∈ S` (strong nondegeneracy on `S`), then `f` is constant along any integral curve of
`X_Ham` on a preconnected set of times `s` whose image remains in `S`. -/
public theorem IsParticularIntegralOn.apply_eq_of_isMIntegralCurveOn_of_isInvertible
    {σ : SmoothTwoForm I M} {Ham f : M → ℝ} {S : Set M}
    (hσ : ∀ x ∈ S, (σ.flat x).IsInvertible)
    (hf : IsParticularIntegralOn σ Ham f S) {γ : ℝ → M} {s : Set ℝ} (hs' : IsPreconnected s)
    (hγ : IsMIntegralCurveOn γ (σ.hamiltonianVectorField Ham) s)
    (hγS : ∀ t ∈ s, γ t ∈ S) (hfγ : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) f (γ t))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    f (γ t) = f (γ t₀) := by
  refine IsMIntegralCurveOn.apply_eq_of_mvfderiv_apply_eq_zero hγ hs' hfγ (fun u hu ↦ ?_) ht₀ ht
  have hflat : σ.flat (γ u) (σ.hamiltonianVectorField f (γ u)) = mvfderiv I f (γ u) := by
    rw [SmoothTwoForm.hamiltonianVectorField_def]
    exact (hσ (γ u) (hγS u hu)).self_apply_inverse _
  rw [← hflat, SmoothTwoForm.flat_apply, ← SmoothTwoForm.poissonBracket_def]
  exact hf (γ u) (hγS u hu)

/-- On a finite-dimensional symplectic manifold `(M, σ)`, if `f` is a particular integral of `Ham`
on `S ⊆ M`, then `f` is constant along any integral curve of `X_Ham` on a preconnected set of times
`s` whose image remains in `S`. This is the finite-dimensional nondegenerate specialization of
`IsParticularIntegralOn.apply_eq_of_isMIntegralCurveOn_of_isInvertible`. -/
public theorem IsParticularIntegralOn.apply_eq_of_isMIntegralCurveOn [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {Ham f : M → ℝ} {S : Set M}
    (hf : IsParticularIntegralOn σ Ham f S) {γ : ℝ → M} {s : Set ℝ} (hs' : IsPreconnected s)
    (hγ : IsMIntegralCurveOn γ (σ.hamiltonianVectorField Ham) s)
    (hγS : ∀ t ∈ s, γ t ∈ S) (hfγ : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) f (γ t))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    f (γ t) = f (γ t₀) := by
  refine IsMIntegralCurveOn.apply_eq_of_mvfderiv_apply_eq_zero hγ hs' hfγ (fun u hu ↦ ?_) ht₀ ht
  rw [← hσ.poissonBracket_eq_mvfderiv]
  exact hf (γ u) (hγS u hu)

/-- Two functions `f, g : M → ℝ` are in **particular involution on `S ⊆ M`** if their Poisson
bracket does not vanish identically on `M`, yet `{f, g}(x) = 0` for all `x ∈ S`. -/
@[expose] public def InParticularInvolutionOn (σ : SmoothTwoForm I M) (f g : M → ℝ)
    (S : Set M) : Prop :=
  (∃ x, σ.poissonBracket f g x ≠ 0) ∧ ∀ x ∈ S, σ.poissonBracket f g x = 0

/-- Unfolding lemma for `InParticularInvolutionOn`. -/
public theorem inParticularInvolutionOn_iff (σ : SmoothTwoForm I M) (f g : M → ℝ) (S : Set M) :
    InParticularInvolutionOn σ f g S ↔
      (∃ x, σ.poissonBracket f g x ≠ 0) ∧ ∀ x ∈ S, σ.poissonBracket f g x = 0 :=
  Iff.rfl

/-- Particular involution is symmetric in the two functions `f` and `g`. -/
public theorem InParticularInvolutionOn.symm {σ : SmoothTwoForm I M} {f g : M → ℝ} {S : Set M}
    (h : InParticularInvolutionOn σ f g S) :
    InParticularInvolutionOn σ g f S := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h.1
    exact ⟨x, fun h0 ↦ hx (by rw [← SmoothTwoForm.neg_poissonBracket, h0, neg_zero])⟩
  · rw [← SmoothTwoForm.neg_poissonBracket, h.2 x hx, neg_zero]

end ParticularIntegrability

/-! ### Density of regular points for polynomial Jacobian maps -/

section PolynomialRegularity

/-- If `F : W → (ι → 𝕜)` over an `RCLike` field `𝕜` is everywhere differentiable, `w : ι → W` are
test directions, there exists `x₀ : W` at which the Jacobian matrix `(fderiv 𝕜 (F · a) x₀ (w b))`
has nonzero determinant, and along every affine line `t ↦ x + t • y` each entry of this Jacobian
matrix is given by evaluating a polynomial `P x y a b`, then the regular locus
`{x | IsRegularPoint 𝓘(𝕜, W) 𝓘(𝕜, ι → 𝕜) F x}` is dense in `W`. -/
public theorem dense_isRegularPoint_of_poly_fderiv {𝕜 W ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [Fintype ι] [DecidableEq ι]
    {F : W → (ι → 𝕜)}
    (hF : ∀ x, DifferentiableAt 𝕜 F x) (w : ι → W)
    (P : W → W → Matrix ι ι (Polynomial 𝕜))
    (hP : ∀ x y a b (t : 𝕜),
      fderiv 𝕜 (fun u ↦ F u a) (x + t • y) (w b) = (P x y a b).eval t)
    {x₀ : W} (hx₀ : (Matrix.of fun a b ↦ fderiv 𝕜 (fun u ↦ F u a) x₀ (w b)).det ≠ 0) :
    Dense {x | IsRegularPoint 𝓘(𝕜, W) 𝓘(𝕜, ι → 𝕜) F x} := by
  have hsurj_of_det : ∀ x : W,
      (Matrix.of fun a b ↦ fderiv 𝕜 (fun u ↦ F u a) x (w b)).det ≠ 0 →
      IsRegularPoint 𝓘(𝕜, W) 𝓘(𝕜, ι → 𝕜) F x := by
    intro x hdet
    rw [isRegularPoint_iff_surjective_fderiv]
    let M : Matrix ι ι 𝕜 :=
      Matrix.of fun a b ↦ fderiv 𝕜 (fun u ↦ F u a) x (w b)
    have hunit : IsUnit M.det := Ne.isUnit hdet
    intro u
    let c : ι → 𝕜 := M⁻¹.mulVec u
    refine ⟨∑ b : ι, c b • w b, funext fun a ↦ ?_⟩
    rw [map_sum]
    have hproj : ∀ v : W,
        fderiv 𝕜 F x v a = fderiv 𝕜 (fun z ↦ F z a) x v := fun v ↦ by
      have hp := (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) a).hasFDerivAt.comp
        x (hF x).hasFDerivAt
      simpa [Function.comp_def] using (ContinuousLinearMap.ext_iff.1 hp.fderiv v).symm
    simp only [map_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, hproj]
    have hmul : M.mulVec c a = u a := by
      rw [show M.mulVec c = (M * M⁻¹).mulVec u from by simp [c, Matrix.mulVec_mulVec],
        Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using hmul
  rw [Metric.dense_iff]
  intro x ε hε
  let y : W := x₀ - x
  let q : Polynomial 𝕜 := (P x y).det
  have hq_eval : ∀ t : 𝕜,
      q.eval t = (Matrix.of fun a b ↦ fderiv 𝕜 (fun u ↦ F u a) (x + t • y) (w b)).det := by
    intro t
    have hmat : (Polynomial.evalRingHom t).mapMatrix (P x y) =
        Matrix.of fun a b ↦ fderiv 𝕜 (fun u ↦ F u a) (x + t • y) (w b) := by
      ext a b
      simp [hP x y a b t]
    rw [← hmat, ← RingHom.map_det (Polynomial.evalRingHom t) (P x y)]
    rfl
  have hq_ne : q ≠ 0 := by
    intro hq0
    have h1 : q.eval 1 = 0 := by simp [hq0]
    rw [hq_eval 1, show x + (1 : 𝕜) • y = x₀ by simp [y]] at h1
    exact hx₀ h1
  let δ : ℝ := if ‖y‖ = 0 then 1 else min 1 (ε / (2 * ‖y‖))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with hy
    · exact zero_lt_one
    · exact lt_min zero_lt_one
        (div_pos hε (mul_pos two_pos (norm_pos_iff.2 (norm_ne_zero_iff.1 hy))))
  have hinf : ((fun r : ℝ ↦ (r : 𝕜)) '' Set.Ioo (0 : ℝ) δ).Infinite :=
    (Set.Ioo_infinite hδ_pos).image RCLike.ofReal_injective.injOn
  have hfin : ({t : 𝕜 | q.eval t = 0}).Finite :=
    q.roots.toFinset.finite_toSet.subset fun t ht ↦ by
      simpa [Polynomial.mem_roots hq_ne] using ht
  obtain ⟨t, ⟨r, hr_mem, rfl⟩, ht_ne⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨x + (r : 𝕜) • y, ?_, hsurj_of_det (x + (r : 𝕜) • y) ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      RCLike.norm_ofReal]
    dsimp [δ] at hr_mem
    split_ifs at hr_mem with hy
    · simp [hy, hε]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 (norm_ne_zero_iff.1 hy)
      rw [abs_of_pos hr_mem.1]
      calc
        r * ‖y‖ < (ε / (2 * ‖y‖)) * ‖y‖ :=
          mul_lt_mul_of_pos_right (lt_of_lt_of_le hr_mem.2 (min_le_right _ _)) hy_pos
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
  · rw [← hq_eval (r : 𝕜)]
    exact ht_ne

end PolynomialRegularity

/-! ### Coordinate-free isotropic harmonic oscillator on real inner product spaces -/

section CoordinateFreeOscillator

/-- The Hamiltonian `H(q, p) = ‖p‖² / (2m) + (m freq² / 2) ‖q‖²` of the isotropic harmonic
oscillator of mass `m` and angular frequency `freq` on `E × E` for any normed additive commutative
group `E` (in particular, any real inner product space `E`). -/
@[expose] public noncomputable def isotropicOscillatorHamiltonian
    {E : Type*} [NormedAddCommGroup E] (m freq : ℝ) (x : E × E) : ℝ :=
  ‖x.2‖ ^ 2 / (2 * m) + (m * freq ^ 2 / 2) * ‖x.1‖ ^ 2

@[simp]
public theorem isotropicOscillatorHamiltonian_apply
    {E : Type*} [NormedAddCommGroup E] (m freq : ℝ) (q p : E) :
    isotropicOscillatorHamiltonian m freq (q, p) =
      ‖p‖ ^ 2 / (2 * m) + (m * freq ^ 2 / 2) * ‖q‖ ^ 2 :=
  rfl

/-- The coordinate-free angular momentum observable
`L(u, v)(q, p) = ⟪u, q⟫_ℝ * ⟪v, p⟫_ℝ - ⟪v, q⟫_ℝ * ⟪u, p⟫_ℝ` associated to vectors `u, v : E`. -/
@[expose] public noncomputable def angularMomentumObservable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (x : E × E) : ℝ :=
  ⟪u, x.1⟫_ℝ * ⟪v, x.2⟫_ℝ - ⟪v, x.1⟫_ℝ * ⟪u, x.2⟫_ℝ

@[simp]
public theorem angularMomentumObservable_apply
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v q p : E) :
    angularMomentumObservable u v (q, p) =
      ⟪u, q⟫_ℝ * ⟪v, p⟫_ℝ - ⟪v, q⟫_ℝ * ⟪u, p⟫_ℝ :=
  rfl

@[simp]
public theorem angularMomentumObservable_self
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (x : E × E) :
    angularMomentumObservable u u x = 0 := by
  simp [angularMomentumObservable]

public theorem angularMomentumObservable_swap
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (x : E × E) :
    angularMomentumObservable u v x = -angularMomentumObservable v u x := by
  simp [angularMomentumObservable]

/-- The coordinate-free **Fradkin observable**
`I(u, v)(q, p) = ⟪u, p⟫_ℝ * ⟪v, p⟫_ℝ / m + m * freq ^ 2 * ⟪u, q⟫_ℝ * ⟪v, q⟫_ℝ` associated to
vectors `u, v : E`. -/
@[expose] public noncomputable def fradkinObservable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m freq : ℝ) (u v : E) (x : E × E) : ℝ :=
  ⟪u, x.2⟫_ℝ * ⟪v, x.2⟫_ℝ / m + m * freq ^ 2 * ⟪u, x.1⟫_ℝ * ⟪v, x.1⟫_ℝ

@[simp]
public theorem fradkinObservable_apply
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m freq : ℝ) (u v q p : E) :
    fradkinObservable m freq u v (q, p) =
      ⟪u, p⟫_ℝ * ⟪v, p⟫_ℝ / m + m * freq ^ 2 * ⟪u, q⟫_ℝ * ⟪v, q⟫_ℝ :=
  rfl

public theorem fradkinObservable_swap
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m freq : ℝ) (u v : E) (x : E × E) :
    fradkinObservable m freq u v x = fradkinObservable m freq v u x := by
  simp only [fradkinObservable]
  ring

/-- Along any finite orthonormal basis `b : OrthonormalBasis ι ℝ E`, the trace of the Fradkin
observable equals `2 * isotropicOscillatorHamiltonian m freq x`. -/
public theorem sum_fradkinObservable_orthonormalBasis
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (m freq : ℝ) (x : E × E) :
    ∑ i : ι, fradkinObservable m freq (b i) (b i) x =
      2 * isotropicOscillatorHamiltonian m freq x := by
  simp only [fradkinObservable, isotropicOscillatorHamiltonian, Finset.sum_add_distrib,
    ← Finset.sum_div]
  have hp : (∑ i : ι, ⟪b i, x.2⟫_ℝ * ⟪b i, x.2⟫_ℝ) = ‖x.2‖ ^ 2 := by
    have h := b.sum_inner_mul_inner x.2 x.2
    simp only [real_inner_comm (b _) x.2, real_inner_self_eq_norm_sq] at h
    exact h
  have hq : (∑ i : ι, m * freq ^ 2 * ⟪b i, x.1⟫_ℝ * ⟪b i, x.1⟫_ℝ) =
      m * freq ^ 2 * ‖x.1‖ ^ 2 := by
    have h : (∑ i : ι, m * freq ^ 2 * ⟪b i, x.1⟫_ℝ * ⟪b i, x.1⟫_ℝ) =
        m * freq ^ 2 * ∑ i : ι, ⟪b i, x.1⟫_ℝ * ⟪b i, x.1⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h]
    have h' := b.sum_inner_mul_inner x.1 x.1
    simp only [real_inner_comm (b _) x.1, real_inner_self_eq_norm_sq] at h'
    rw [h']
  rw [hp, hq]
  ring

private lemma hasFDerivAt_inner_fst
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (x : E × E) :
    HasFDerivAt (fun y : E × E ↦ ⟪u, y.1⟫_ℝ)
      ((innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ E E)) x :=
  (show (fun y : E × E ↦ ⟪u, y.1⟫_ℝ) =
      ⇑((innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ E E)) from
    funext fun _ ↦ by simp) ▸ ContinuousLinearMap.hasFDerivAt _

private lemma hasFDerivAt_inner_snd
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (x : E × E) :
    HasFDerivAt (fun y : E × E ↦ ⟪u, y.2⟫_ℝ)
      ((innerSL ℝ u).comp (ContinuousLinearMap.snd ℝ E E)) x :=
  (show (fun y : E × E ↦ ⟪u, y.2⟫_ℝ) =
      ⇑((innerSL ℝ u).comp (ContinuousLinearMap.snd ℝ E E)) from
    funext fun _ ↦ by simp) ▸ ContinuousLinearMap.hasFDerivAt _

/-- Partial gradients of `isotropicOscillatorHamiltonian`:
`∇_q H = (m freq²) q` and `∇_p H = m⁻¹ p`. -/
public theorem hasFDerivAt_isotropicOscillatorHamiltonian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m freq : ℝ) (x : E × E) :
    HasFDerivAt (isotropicOscillatorHamiltonian m freq)
      ((innerSL ℝ ((m * freq ^ 2) • x.1)).coprod (innerSL ℝ (m⁻¹ • x.2))) x := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).norm_sq).const_mul (m * freq ^ 2 / 2)
  have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).norm_sq).mul_const (2 * m)⁻¹
  refine ((h2.add h1).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  · simp [isotropicOscillatorHamiltonian, div_eq_mul_inv]
  · simp
    ring

/-- Partial gradients of `angularMomentumObservable u v`:
`∇_q L(u, v) = ⟪v, p⟫ u - ⟪u, p⟫ v` and `∇_p L(u, v) = ⟪u, q⟫ v - ⟪v, q⟫ u`. -/
public theorem hasFDerivAt_angularMomentumObservable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (x : E × E) :
    HasFDerivAt (angularMomentumObservable u v)
      ((innerSL ℝ (⟪v, x.2⟫_ℝ • u - ⟪u, x.2⟫_ℝ • v)).coprod
        (innerSL ℝ (⟪u, x.1⟫_ℝ • v - ⟪v, x.1⟫_ℝ • u))) x := by
  have hq := fun w ↦ hasFDerivAt_inner_fst w x
  have hp := fun w ↦ hasFDerivAt_inner_snd w x
  refine (((hq u).mul (hp v)).sub ((hq v).mul (hp u))).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)
  simp
  ring

/-- Partial gradients of `fradkinObservable m freq u v`:
`∇_q I(u, v) = (m freq² ⟪v, q⟫) u + (m freq² ⟪u, q⟫) v` and
`∇_p I(u, v) = (m⁻¹ ⟪v, p⟫) u + (m⁻¹ ⟪u, p⟫) v`. -/
public theorem hasFDerivAt_fradkinObservable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m freq : ℝ) (u v : E) (x : E × E) :
    HasFDerivAt (fradkinObservable m freq u v)
      ((innerSL ℝ ((m * freq ^ 2 * ⟪v, x.1⟫_ℝ) • u +
          (m * freq ^ 2 * ⟪u, x.1⟫_ℝ) • v)).coprod
        (innerSL ℝ ((m⁻¹ * ⟪v, x.2⟫_ℝ) • u +
          (m⁻¹ * ⟪u, x.2⟫_ℝ) • v))) x := by
  have hq := fun w ↦ hasFDerivAt_inner_fst w x
  have hp := fun w ↦ hasFDerivAt_inner_snd w x
  have h := (((hp u).mul (hp v)).mul_const m⁻¹).add
    (((hq u).mul (hq v)).const_mul (m * freq ^ 2))
  refine (h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)
  · simp only [fradkinObservable, div_eq_mul_inv, Pi.add_apply, Pi.mul_apply]
    ring
  · simp
    ring

private noncomputable def stdSymplecticBilinL
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (V × V) →L[ℝ] (V × V) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (V × V) V ℝ).flip (.snd ℝ V V)).comp
      ((innerSL ℝ).comp (.fst ℝ V V)) -
    ((ContinuousLinearMap.compL ℝ (V × V) V ℝ).flip (.fst ℝ V V)).comp
      ((innerSL ℝ).comp (.snd ℝ V V))

@[simp]
private lemma stdSymplecticBilinL_apply
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u w : V × V) :
    stdSymplecticBilinL V u w = ⟪u.1, w.2⟫_ℝ - ⟪u.2, w.1⟫_ℝ := by
  simp [stdSymplecticBilinL]

/-- The constant canonical symplectic two-form
`Ω((q₁, p₁), (q₂, p₂)) = ⟪q₁, p₂⟫_ℝ - ⟪p₁, q₂⟫_ℝ` on `V × V` for any real inner product space `V`.
-/
public noncomputable def hilbertStdSymplecticForm
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    SmoothTwoForm (modelWithCornersSelf ℝ (V × V)) (V × V) :=
  SmoothTwoForm.const (stdSymplecticBilinL V)

private noncomputable def stdSymplecticBilinLEquiv
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] :
    (V × V) ≃L[ℝ] ((V × V) →L[ℝ] ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (stdSymplecticBilinL V)
    { toFun := fun α ↦
        ((InnerProductSpace.toDual ℝ V).symm (α.comp (.inr ℝ V V)),
          -(InnerProductSpace.toDual ℝ V).symm (α.comp (.inl ℝ V V)))
      map_add' := fun α β ↦ by
        ext <;> simp [add_comm]
      map_smul' := fun c α ↦ by
        ext <;> simp
      cont := by
        refine Continuous.prodMk ?_ ?_
        · exact (InnerProductSpace.toDual ℝ V).symm.continuous.comp
            ((ContinuousLinearMap.compL ℝ V (V × V) ℝ).flip
              (ContinuousLinearMap.inr ℝ V V)).continuous
        · exact ((InnerProductSpace.toDual ℝ V).symm.continuous.comp
            ((ContinuousLinearMap.compL ℝ V (V × V) ℝ).flip
              (ContinuousLinearMap.inl ℝ V V)).continuous).neg }
    (fun v ↦ by
      ext
      · apply (InnerProductSpace.toDual ℝ V).injective
        ext w
        simp
      · apply (InnerProductSpace.toDual ℝ V).injective
        ext w
        simp)
    (fun α ↦ ContinuousLinearMap.ext fun w ↦ by
      have h1 : α (w.1, 0) + α (0, w.2) = α w := by
        rw [← map_add]
        congr 1
        ext <;> simp
      simp [stdSymplecticBilinL_apply, add_comm, h1])

private lemma hilbertStdSymplecticForm_flat_eq
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : V × V) :
    (hilbertStdSymplecticForm V).flat x = stdSymplecticBilinL V := by
  ext v w
  rw [SmoothTwoForm.flat_apply, hilbertStdSymplecticForm]
  exact SmoothTwoForm.const_apply _
    (fun u ↦ by simp [stdSymplecticBilinL_apply, real_inner_comm]) x v w

/-- Evaluation of the flat map of `hilbertStdSymplecticForm V`:
`Ω_x(u, w) = ⟪u.1, w.2⟫_ℝ - ⟪u.2, w.1⟫_ℝ`. -/
@[simp]
public theorem hilbertStdSymplecticForm_flat_apply
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x u w : V × V) :
    (hilbertStdSymplecticForm V).flat x u w = ⟪u.1, w.2⟫_ℝ - ⟪u.2, w.1⟫_ℝ := by
  rw [hilbertStdSymplecticForm_flat_eq]
  exact stdSymplecticBilinL_apply u w

private lemma hilbertStdSymplecticForm_hamiltonianVectorField
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {H : V × V → ℝ} {x : V × V} {a b : V}
    (hH : HasFDerivAt H ((innerSL ℝ a).coprod (innerSL ℝ b)) x) :
    (hilbertStdSymplecticForm V).hamiltonianVectorField H x = (b, -a) := by
  have hinv : ((hilbertStdSymplecticForm V).flat x).IsInvertible := by
    rw [hilbertStdSymplecticForm_flat_eq]
    exact ⟨stdSymplecticBilinLEquiv V, rfl⟩
  rw [SmoothTwoForm.hamiltonianVectorField_def, mvfderiv_eq_fderiv, hH.fderiv]
  apply hinv.injective
  rw [hinv.self_apply_inverse, hilbertStdSymplecticForm_flat_eq]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change ⟪a, v.1⟫_ℝ + ⟪b, v.2⟫_ℝ = ⟪b, v.2⟫_ℝ - ⟪-a, v.1⟫_ℝ
  simp [inner_neg_left, add_comm]

private lemma hilbertStdSymplecticForm_poissonBracket
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {F G : V × V → ℝ} {x : V × V} {a b c d : V}
    (hF : HasFDerivAt F ((innerSL ℝ a).coprod (innerSL ℝ b)) x)
    (hG : HasFDerivAt G ((innerSL ℝ c).coprod (innerSL ℝ d)) x) :
    (hilbertStdSymplecticForm V).poissonBracket F G x = ⟪a, d⟫_ℝ - ⟪b, c⟫_ℝ := by
  rw [SmoothTwoForm.poissonBracket_def,
    hilbertStdSymplecticForm_hamiltonianVectorField hF,
    hilbertStdSymplecticForm_hamiltonianVectorField hG,
    hilbertStdSymplecticForm]
  change SmoothBundleForm.eval₂
      (SmoothTwoForm.const (stdSymplecticBilinL V)) x
      ((NormedSpace.fromTangentSpace x).symm (b, -a))
      ((NormedSpace.fromTangentSpace x).symm (d, -c)) = ⟪a, d⟫_ℝ - ⟪b, c⟫_ℝ
  rw [SmoothTwoForm.const_model_apply _
    (fun u ↦ by simp [stdSymplecticBilinL_apply, real_inner_comm])]
  simp [stdSymplecticBilinL_apply, inner_neg_left, inner_neg_right, sub_eq_add_neg, add_comm]

/-- Every coordinate-free angular momentum observable `L(u, v)` Poisson-commutes with the
isotropic oscillator Hamiltonian (`{L(u, v), H} = 0`). -/
public theorem poissonBracket_angularMomentumObservable_isotropicOscillatorHamiltonian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (m freq : ℝ) (u v : E) (x : E × E) :
    (hilbertStdSymplecticForm E).poissonBracket
      (angularMomentumObservable u v) (isotropicOscillatorHamiltonian m freq) x = 0 := by
  rw [hilbertStdSymplecticForm_poissonBracket
    (hasFDerivAt_angularMomentumObservable u v x)
    (hasFDerivAt_isotropicOscillatorHamiltonian m freq x)]
  simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Every coordinate-free Fradkin observable `I(u, v)` Poisson-commutes with the isotropic
oscillator Hamiltonian (`{I(u, v), H} = 0`). -/
public theorem poissonBracket_fradkinObservable_isotropicOscillatorHamiltonian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (m freq : ℝ) (u v : E) (x : E × E) :
    (hilbertStdSymplecticForm E).poissonBracket
      (fradkinObservable m freq u v) (isotropicOscillatorHamiltonian m freq) x = 0 := by
  rw [hilbertStdSymplecticForm_poissonBracket
    (hasFDerivAt_fradkinObservable m freq u v x)
    (hasFDerivAt_isotropicOscillatorHamiltonian m freq x)]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Coordinate-free Poisson bracket of two Fradkin observables (`m ≠ 0`):
`{I(u, v), I(w, z)} = freq² (⟪u, w⟫ L(v, z) + ⟪u, z⟫ L(v, w) + ⟪v, w⟫ L(u, z) + ⟪v, z⟫ L(u, w))`.
-/
public theorem poissonBracket_fradkinObservable_fradkinObservable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℝ} (hm : m ≠ 0) (freq : ℝ) (u v w z : E) (x : E × E) :
    (hilbertStdSymplecticForm E).poissonBracket
      (fradkinObservable m freq u v) (fradkinObservable m freq w z) x =
      freq ^ 2 * (⟪u, w⟫_ℝ * angularMomentumObservable v z x +
        ⟪u, z⟫_ℝ * angularMomentumObservable v w x +
        ⟪v, w⟫_ℝ * angularMomentumObservable u z x +
        ⟪v, z⟫_ℝ * angularMomentumObservable u w x) := by
  rw [hilbertStdSymplecticForm_poissonBracket
    (hasFDerivAt_fradkinObservable m freq u v x)
    (hasFDerivAt_fradkinObservable m freq w z x)]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    angularMomentumObservable]
  field_simp
  ring

/-- Coordinate-free Poisson bracket of two angular momentum observables:
`{L(u, v), L(w, z)} = ⟪u, w⟫ L(v, z) + ⟪v, z⟫ L(u, w) - ⟪u, z⟫ L(v, w) - ⟪v, w⟫ L(u, z)`. -/
public theorem poissonBracket_angularMomentumObservable_angularMomentumObservable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u v w z : E) (x : E × E) :
    (hilbertStdSymplecticForm E).poissonBracket
      (angularMomentumObservable u v) (angularMomentumObservable w z) x =
      ⟪u, w⟫_ℝ * angularMomentumObservable v z x +
        ⟪v, z⟫_ℝ * angularMomentumObservable u w x -
        ⟪u, z⟫_ℝ * angularMomentumObservable v w x -
        ⟪v, w⟫_ℝ * angularMomentumObservable u z x := by
  rw [hilbertStdSymplecticForm_poissonBracket
    (hasFDerivAt_angularMomentumObservable u v x)
    (hasFDerivAt_angularMomentumObservable w z x)]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    angularMomentumObservable]
  ring

/-- Coordinate-free mixed Poisson bracket of a Fradkin observable with an angular momentum
observable (`m ≠ 0`):
`{I(u, v), L(w, z)} = ⟪u, z⟫ I(v, w) - ⟪u, w⟫ I(v, z) + ⟪v, z⟫ I(u, w) - ⟪v, w⟫ I(u, z)`. -/
public theorem poissonBracket_fradkinObservable_angularMomentumObservable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℝ} (hm : m ≠ 0) (freq : ℝ) (u v w z : E) (x : E × E) :
    (hilbertStdSymplecticForm E).poissonBracket
      (fradkinObservable m freq u v) (angularMomentumObservable w z) x =
      ⟪u, z⟫_ℝ * fradkinObservable m freq v w x -
        ⟪u, w⟫_ℝ * fradkinObservable m freq v z x +
        ⟪v, z⟫_ℝ * fradkinObservable m freq u w x -
        ⟪v, w⟫_ℝ * fradkinObservable m freq u z x := by
  rw [hilbertStdSymplecticForm_poissonBracket
    (hasFDerivAt_fradkinObservable m freq u v x)
    (hasFDerivAt_angularMomentumObservable w z x)]
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    fradkinObservable]
  field_simp
  ring

end CoordinateFreeOscillator

/-! ### Arbitrary finite-index `EuclideanSpace` realization -/

section EuclideanFiniteIndex

/-- Real cotangent phase space `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι` indexed by an arbitrary
type `ι`. -/
public abbrev EuclideanPhase (ι : Type*) :=
  EuclideanSpace ℝ ι × EuclideanSpace ℝ ι

/-- Coordinate angular momentum generator `L_{ij}(q, p) = q_i p_j - q_j p_i` on
`EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι` over an `RCLike` field `𝕜`. -/
@[expose] public def euclideanAngularMomentum
    {𝕜 ι : Type*} [RCLike 𝕜] (i j : ι)
    (x : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι) : 𝕜 :=
  x.1 i * x.2 j - x.1 j * x.2 i

@[simp]
public theorem euclideanAngularMomentum_apply
    {𝕜 ι : Type*} [RCLike 𝕜] (i j : ι) (q p : EuclideanSpace 𝕜 ι) :
    euclideanAngularMomentum i j (q, p) = q i * p j - q j * p i :=
  rfl

@[simp]
public theorem euclideanAngularMomentum_self
    {𝕜 ι : Type*} [RCLike 𝕜] (i : ι)
    (x : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι) :
    euclideanAngularMomentum i i x = 0 := by
  simp [euclideanAngularMomentum]

public theorem euclideanAngularMomentum_swap
    {𝕜 ι : Type*} [RCLike 𝕜] (i j : ι)
    (x : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι) :
    euclideanAngularMomentum i j x = -euclideanAngularMomentum j i x := by
  simp [euclideanAngularMomentum]

/-- Coordinate **Fradkin tensor** component `I_{ij}(q, p) = p_i p_j / m + m freq² q_i q_j` on
`EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι` over an `RCLike` field `𝕜`. -/
@[expose] public noncomputable def euclideanFradkinTensor
    {𝕜 ι : Type*} [RCLike 𝕜] (m freq : 𝕜) (i j : ι)
    (x : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι) : 𝕜 :=
  x.2 i * x.2 j / m + m * freq ^ 2 * x.1 i * x.1 j

@[simp]
public theorem euclideanFradkinTensor_apply
    {𝕜 ι : Type*} [RCLike 𝕜] (m freq : 𝕜) (i j : ι)
    (q p : EuclideanSpace 𝕜 ι) :
    euclideanFradkinTensor m freq i j (q, p) = p i * p j / m + m * freq ^ 2 * q i * q j :=
  rfl

public theorem euclideanFradkinTensor_swap
    {𝕜 ι : Type*} [RCLike 𝕜] (m freq : 𝕜) (i j : ι)
    (x : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι) :
    euclideanFradkinTensor m freq i j x = euclideanFradkinTensor m freq j i x := by
  simp only [euclideanFradkinTensor]
  ring

@[simp]
private lemma inner_euclideanSingle_one_left
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (v : EuclideanSpace ℝ ι) :
    ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ = v i := by
  simpa using EuclideanSpace.inner_single_left i (1 : ℝ) v

@[simp]
private lemma inner_euclideanSingle_one_right
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (v : EuclideanSpace ℝ ι) :
    ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v i := by
  rw [real_inner_comm]
  exact inner_euclideanSingle_one_left i v

private lemma inner_euclideanSingle_one_single_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      if i = j then 1 else 0 := by
  rw [inner_euclideanSingle_one_right]
  simp [PiLp.single_apply, eq_comm]

private lemma euclideanAngularMomentum_eq_observable
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    euclideanAngularMomentum (𝕜 := ℝ) i j =
      angularMomentumObservable (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) := by
  ext x
  simp [euclideanAngularMomentum, angularMomentumObservable]

private lemma euclideanFradkinTensor_eq_observable
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m freq : ℝ) (i j : ι) :
    euclideanFradkinTensor (𝕜 := ℝ) m freq i j =
      fradkinObservable m freq (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) := by
  ext x
  simp [euclideanFradkinTensor, fradkinObservable]

/-- The trace of the finite-index Fradkin tensor equals `2 * H`:
`∑ i : ι, euclideanFradkinTensor m freq i i x = 2 * isotropicOscillatorHamiltonian m freq x`. -/
public theorem sum_euclideanFradkinTensor_diag
    {ι : Type*} [Fintype ι] (m freq : ℝ) (x : EuclideanPhase ι) :
    ∑ i : ι, euclideanFradkinTensor m freq i i x =
      2 * isotropicOscillatorHamiltonian m freq x := by
  classical
  have heq : (∑ i : ι, euclideanFradkinTensor m freq i i x) =
      ∑ i : ι, fradkinObservable m freq (EuclideanSpace.basisFun ι ℝ i)
        (EuclideanSpace.basisFun ι ℝ i) x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [euclideanFradkinTensor, fradkinObservable, EuclideanSpace.basisFun_apply]
  rw [heq, sum_fradkinObservable_orthonormalBasis]

/-- Partial gradients of `euclideanAngularMomentum i j` on `EuclideanPhase ι`. -/
public theorem hasFDerivAt_euclideanAngularMomentum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (x : EuclideanPhase ι) :
    HasFDerivAt (euclideanAngularMomentum i j)
      ((innerSL ℝ (x.2 j • EuclideanSpace.single i (1 : ℝ) -
          x.2 i • EuclideanSpace.single j (1 : ℝ))).coprod
        (innerSL ℝ (x.1 i • EuclideanSpace.single j (1 : ℝ) -
          x.1 j • EuclideanSpace.single i (1 : ℝ)))) x := by
  rw [euclideanAngularMomentum_eq_observable]
  simpa only [inner_euclideanSingle_one_left] using
    hasFDerivAt_angularMomentumObservable (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) x

/-- Partial gradients of `euclideanFradkinTensor m freq i j` on `EuclideanPhase ι`. -/
public theorem hasFDerivAt_euclideanFradkinTensor
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m freq : ℝ) (i j : ι) (x : EuclideanPhase ι) :
    HasFDerivAt (euclideanFradkinTensor m freq i j)
      ((innerSL ℝ ((m * freq ^ 2 * x.1 j) • EuclideanSpace.single i (1 : ℝ) +
          (m * freq ^ 2 * x.1 i) • EuclideanSpace.single j (1 : ℝ))).coprod
        (innerSL ℝ ((m⁻¹ * x.2 j) • EuclideanSpace.single i (1 : ℝ) +
          (m⁻¹ * x.2 i) • EuclideanSpace.single j (1 : ℝ)))) x := by
  rw [euclideanFradkinTensor_eq_observable]
  simpa only [inner_euclideanSingle_one_left] using
    hasFDerivAt_fradkinObservable m freq (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) x

/-- Every coordinate angular momentum generator `L_{ij}` Poisson-commutes with the isotropic
oscillator Hamiltonian on `EuclideanPhase ι`. -/
public theorem poissonBracket_euclideanAngularMomentum_hamiltonian
    {ι : Type*} [Fintype ι] (m freq : ℝ) (i j : ι) (x : EuclideanPhase ι) :
    (stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
      (euclideanAngularMomentum i j) (isotropicOscillatorHamiltonian m freq) x = 0 := by
  classical
  rw [stdSymplecticForm_poissonBracket (hasFDerivAt_euclideanAngularMomentum i j x)
    (hasFDerivAt_isotropicOscillatorHamiltonian m freq x)]
  simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    inner_euclideanSingle_one_left]
  ring

/-- Every coordinate Fradkin tensor component `I_{ij}` Poisson-commutes with the isotropic
oscillator Hamiltonian on `EuclideanPhase ι`. -/
public theorem poissonBracket_euclideanFradkinTensor_hamiltonian
    {ι : Type*} [Fintype ι] (m freq : ℝ) (i j : ι) (x : EuclideanPhase ι) :
    (stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
      (euclideanFradkinTensor m freq i j) (isotropicOscillatorHamiltonian m freq) x = 0 := by
  classical
  rw [stdSymplecticForm_poissonBracket (hasFDerivAt_euclideanFradkinTensor m freq i j x)
    (hasFDerivAt_isotropicOscillatorHamiltonian m freq x)]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
    inner_euclideanSingle_one_left]
  ring

/-- Poisson bracket of any two coordinate Fradkin tensor components on `EuclideanPhase ι`
(`m ≠ 0`):
`{I_{ij}, I_{kl}} = freq² (δ_{ik} L_{jl} + δ_{il} L_{jk} + δ_{jk} L_{il} + δ_{jl} L_{ik})`. -/
public theorem poissonBracket_euclideanFradkinTensor_euclideanFradkinTensor
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℝ} (hm : m ≠ 0)
    (freq : ℝ) (i j k l : ι) (x : EuclideanPhase ι) :
    (stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
      (euclideanFradkinTensor m freq i j) (euclideanFradkinTensor m freq k l) x =
      freq ^ 2 * (if i = k then euclideanAngularMomentum j l x else 0) +
      freq ^ 2 * (if i = l then euclideanAngularMomentum j k x else 0) +
      freq ^ 2 * (if j = k then euclideanAngularMomentum i l x else 0) +
      freq ^ 2 * (if j = l then euclideanAngularMomentum i k x else 0) := by
  rw [stdSymplecticForm_poissonBracket (hasFDerivAt_euclideanFradkinTensor m freq i j x)
    (hasFDerivAt_euclideanFradkinTensor m freq k l x)]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_euclideanSingle_one_single_one, euclideanAngularMomentum]
  field_simp
  split_ifs <;> ring

/-- All diagonal coordinate Fradkin tensor components mutually Poisson-commute (`m ≠ 0`):
`{I_{ii}, I_{jj}} = 0`. -/
public theorem poissonBracket_euclideanFradkinTensor_diag
    {ι : Type*} [Fintype ι] {m : ℝ} (hm : m ≠ 0) (freq : ℝ) (i j : ι) (x : EuclideanPhase ι) :
    (stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
      (euclideanFradkinTensor m freq i i) (euclideanFradkinTensor m freq j j) x = 0 := by
  classical
  rw [poissonBracket_euclideanFradkinTensor_euclideanFradkinTensor hm]
  split_ifs with h <;> simp [h]

/-- Coordinate angular momentum generators obey the orthogonal Lie algebra under the Poisson
bracket on `EuclideanPhase ι`:
`{L_{ij}, L_{kl}} = δ_{ik} L_{jl} + δ_{jl} L_{ik} - δ_{il} L_{jk} - δ_{jk} L_{il}`. -/
public theorem poissonBracket_euclideanAngularMomentum_euclideanAngularMomentum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i j k l : ι) (x : EuclideanPhase ι) :
    (stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
      (euclideanAngularMomentum i j) (euclideanAngularMomentum k l) x =
      (if i = k then euclideanAngularMomentum j l x else 0) +
      (if j = l then euclideanAngularMomentum i k x else 0) -
      (if i = l then euclideanAngularMomentum j k x else 0) -
      (if j = k then euclideanAngularMomentum i l x else 0) := by
  rw [stdSymplecticForm_poissonBracket (hasFDerivAt_euclideanAngularMomentum i j x)
    (hasFDerivAt_euclideanAngularMomentum k l x)]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_euclideanSingle_one_single_one, euclideanAngularMomentum]
  split_ifs <;> ring

/-- Mixed Poisson bracket of the coordinate Fradkin tensor with angular momentum (`m ≠ 0`):
`{I_{ij}, L_{kl}} = δ_{il} I_{jk} - δ_{ik} I_{jl} + δ_{jl} I_{ik} - δ_{jk} I_{il}`. -/
public theorem poissonBracket_euclideanFradkinTensor_euclideanAngularMomentum
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℝ} (hm : m ≠ 0)
    (freq : ℝ) (i j k l : ι) (x : EuclideanPhase ι) :
    (stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
      (euclideanFradkinTensor m freq i j) (euclideanAngularMomentum k l) x =
      (if i = l then euclideanFradkinTensor m freq j k x else 0) -
      (if i = k then euclideanFradkinTensor m freq j l x else 0) +
      (if j = l then euclideanFradkinTensor m freq i k x else 0) -
      (if j = k then euclideanFradkinTensor m freq i l x else 0) := by
  rw [stdSymplecticForm_poissonBracket (hasFDerivAt_euclideanFradkinTensor m freq i j x)
    (hasFDerivAt_euclideanAngularMomentum k l x)]
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_euclideanSingle_one_single_one, euclideanFradkinTensor, div_eq_mul_inv]
  apply mul_left_cancel₀ hm
  simp only [mul_add, mul_sub, mul_ite, mul_zero]
  split_ifs <;> ring

/-- For distinct indices `i ≠ j`, the diagonal Fradkin component `I_{ii}` satisfies
`{I_{ii}, L_{ij}} = -2 I_{ij}`. -/
public theorem poissonBracket_euclideanFradkinTensor_diag_euclideanAngularMomentum
    {ι : Type*} [Fintype ι] {m : ℝ} (hm : m ≠ 0) (freq : ℝ) {i j : ι} (hij : i ≠ j)
    (x : EuclideanPhase ι) :
    (stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
      (euclideanFradkinTensor m freq i i) (euclideanAngularMomentum i j) x =
      -2 * euclideanFradkinTensor m freq i j x := by
  classical
  rw [poissonBracket_euclideanFradkinTensor_euclideanAngularMomentum hm freq i i i j x]
  simp [hij]
  ring

end EuclideanFiniteIndex

/-! ### `Fin d` isotropic harmonic oscillator API -/

section IsotropicOscillatorFin

/-- Phase space `EuclideanPhase (Fin d)` of a $d$-dimensional mechanical system. -/
public abbrev IsoPhase (d : ℕ) : Type :=
  EuclideanPhase (Fin d)

/-- Hamiltonian of the $d$-dimensional isotropic harmonic oscillator on `IsoPhase d`. -/
@[expose] public noncomputable def isoOscillatorHamiltonian
    (d : ℕ) (m freq : ℝ) (x : IsoPhase d) : ℝ :=
  isotropicOscillatorHamiltonian m freq x

@[simp]
public theorem isoOscillatorHamiltonian_apply (d : ℕ) (m freq : ℝ)
    (q p : EuclideanSpace ℝ (Fin d)) :
    isoOscillatorHamiltonian d m freq (q, p) =
      ‖p‖ ^ 2 / (2 * m) + (m * freq ^ 2 / 2) * ‖q‖ ^ 2 :=
  rfl

/-- Angular momentum generator `L_{ij}(q, p) = q_i p_j - q_j p_i` on `IsoPhase d`. -/
@[expose] public noncomputable def isoAngularMomentum
    (d : ℕ) (i j : Fin d) (x : IsoPhase d) : ℝ :=
  euclideanAngularMomentum i j x

@[simp]
public theorem isoAngularMomentum_apply (d : ℕ) (i j : Fin d)
    (q p : EuclideanSpace ℝ (Fin d)) :
    isoAngularMomentum d i j (q, p) = q i * p j - q j * p i :=
  rfl

@[simp]
public theorem isoAngularMomentum_self (d : ℕ) (i : Fin d) (x : IsoPhase d) :
    isoAngularMomentum d i i x = 0 :=
  euclideanAngularMomentum_self i x

public theorem isoAngularMomentum_swap (d : ℕ) (i j : Fin d) (x : IsoPhase d) :
    isoAngularMomentum d i j x = -isoAngularMomentum d j i x :=
  euclideanAngularMomentum_swap i j x

/-- Symmetric Fradkin tensor component `I_{ij}` on `IsoPhase d`. -/
@[expose] public noncomputable def fradkinTensor
    (d : ℕ) (m freq : ℝ) (i j : Fin d) (x : IsoPhase d) : ℝ :=
  euclideanFradkinTensor m freq i j x

@[simp]
public theorem fradkinTensor_apply (d : ℕ) (m freq : ℝ) (i j : Fin d)
    (q p : EuclideanSpace ℝ (Fin d)) :
    fradkinTensor d m freq i j (q, p) = p i * p j / m + m * freq ^ 2 * q i * q j :=
  rfl

public theorem fradkinTensor_swap (d : ℕ) (m freq : ℝ) (i j : Fin d) (x : IsoPhase d) :
    fradkinTensor d m freq i j x = fradkinTensor d m freq j i x :=
  euclideanFradkinTensor_swap m freq i j x

/-- Trace of the Fradkin tensor equals `2 * H`. -/
public theorem sum_fradkinTensor_diag (d : ℕ) (m freq : ℝ) (x : IsoPhase d) :
    ∑ i : Fin d, fradkinTensor d m freq i i x =
      2 * isoOscillatorHamiltonian d m freq x :=
  sum_euclideanFradkinTensor_diag m freq x

/-- Partial gradients of `isoOscillatorHamiltonian`. -/
public theorem hasFDerivAt_isoOscillatorHamiltonian (d : ℕ) (m freq : ℝ) (x : IsoPhase d) :
    HasFDerivAt (isoOscillatorHamiltonian d m freq)
      ((innerSL ℝ ((m * freq ^ 2) • x.1)).coprod (innerSL ℝ (m⁻¹ • x.2))) x :=
  hasFDerivAt_isotropicOscillatorHamiltonian m freq x

/-- Partial gradients of `isoAngularMomentum d i j`. -/
public theorem hasFDerivAt_isoAngularMomentum (d : ℕ) (i j : Fin d) (x : IsoPhase d) :
    HasFDerivAt (isoAngularMomentum d i j)
      ((innerSL ℝ (x.2 j • EuclideanSpace.single i (1 : ℝ) -
          x.2 i • EuclideanSpace.single j (1 : ℝ))).coprod
        (innerSL ℝ (x.1 i • EuclideanSpace.single j (1 : ℝ) -
          x.1 j • EuclideanSpace.single i (1 : ℝ)))) x :=
  hasFDerivAt_euclideanAngularMomentum i j x

/-- Partial gradients of `fradkinTensor d m freq i j`. -/
public theorem hasFDerivAt_fradkinTensor (d : ℕ) (m freq : ℝ) (i j : Fin d) (x : IsoPhase d) :
    HasFDerivAt (fradkinTensor d m freq i j)
      ((innerSL ℝ ((m * freq ^ 2 * x.1 j) • EuclideanSpace.single i (1 : ℝ) +
          (m * freq ^ 2 * x.1 i) • EuclideanSpace.single j (1 : ℝ))).coprod
        (innerSL ℝ ((m⁻¹ * x.2 j) • EuclideanSpace.single i (1 : ℝ) +
          (m⁻¹ * x.2 i) • EuclideanSpace.single j (1 : ℝ)))) x :=
  hasFDerivAt_euclideanFradkinTensor m freq i j x

/-- Every angular momentum generator `L_{ij}` Poisson-commutes with `H`. -/
public theorem poissonBracket_isoAngularMomentum_isoOscillatorHamiltonian
    (d : ℕ) (m freq : ℝ) (i j : Fin d) (x : IsoPhase d) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin d))).poissonBracket
      (isoAngularMomentum d i j) (isoOscillatorHamiltonian d m freq) x = 0 :=
  poissonBracket_euclideanAngularMomentum_hamiltonian m freq i j x

/-- Every Fradkin tensor component `I_{ij}` Poisson-commutes with `H`. -/
public theorem poissonBracket_fradkinTensor_isoOscillatorHamiltonian
    (d : ℕ) (m freq : ℝ) (i j : Fin d) (x : IsoPhase d) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin d))).poissonBracket
      (fradkinTensor d m freq i j) (isoOscillatorHamiltonian d m freq) x = 0 :=
  poissonBracket_euclideanFradkinTensor_hamiltonian m freq i j x

/-- Poisson bracket of any two Fradkin tensor components (`m ≠ 0`). -/
public theorem poissonBracket_fradkinTensor_fradkinTensor
    (d : ℕ) {m : ℝ} (hm : m ≠ 0) (freq : ℝ) (i j k l : Fin d) (x : IsoPhase d) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin d))).poissonBracket
      (fradkinTensor d m freq i j) (fradkinTensor d m freq k l) x =
      freq ^ 2 * (if i = k then isoAngularMomentum d j l x else 0) +
      freq ^ 2 * (if i = l then isoAngularMomentum d j k x else 0) +
      freq ^ 2 * (if j = k then isoAngularMomentum d i l x else 0) +
      freq ^ 2 * (if j = l then isoAngularMomentum d i k x else 0) :=
  poissonBracket_euclideanFradkinTensor_euclideanFradkinTensor hm freq i j k l x

/-- All diagonal Fradkin tensor components mutually Poisson-commute (`m ≠ 0`). -/
public theorem poissonBracket_fradkinTensor_diag_fradkinTensor_diag
    (d : ℕ) {m : ℝ} (hm : m ≠ 0) (freq : ℝ) (i j : Fin d) (x : IsoPhase d) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin d))).poissonBracket
      (fradkinTensor d m freq i i) (fradkinTensor d m freq j j) x = 0 :=
  poissonBracket_euclideanFradkinTensor_diag hm freq i j x

/-- The angular momentum generators obey the $\mathfrak{so}(d)$ Lie algebra. -/
public theorem poissonBracket_isoAngularMomentum_isoAngularMomentum
    (d : ℕ) (i j k l : Fin d) (x : IsoPhase d) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin d))).poissonBracket
      (isoAngularMomentum d i j) (isoAngularMomentum d k l) x =
      (if i = k then isoAngularMomentum d j l x else 0) +
      (if j = l then isoAngularMomentum d i k x else 0) -
      (if i = l then isoAngularMomentum d j k x else 0) -
      (if j = k then isoAngularMomentum d i l x else 0) :=
  poissonBracket_euclideanAngularMomentum_euclideanAngularMomentum i j k l x

/-- Mixed Poisson bracket of the Fradkin tensor with angular momentum (`m ≠ 0`). -/
public theorem poissonBracket_fradkinTensor_isoAngularMomentum
    (d : ℕ) {m : ℝ} (hm : m ≠ 0) (freq : ℝ) (i j k l : Fin d) (x : IsoPhase d) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin d))).poissonBracket
      (fradkinTensor d m freq i j) (isoAngularMomentum d k l) x =
      (if i = l then fradkinTensor d m freq j k x else 0) -
      (if i = k then fradkinTensor d m freq j l x else 0) +
      (if j = l then fradkinTensor d m freq i k x else 0) -
      (if j = k then fradkinTensor d m freq i l x else 0) :=
  poissonBracket_euclideanFradkinTensor_euclideanAngularMomentum hm freq i j k l x

/-- Diagonal-off-diagonal Fradkin-angular momentum bracket `{I_{ii}, L_{ij}} = -2 I_{ij}`. -/
public theorem poissonBracket_fradkinTensor_diag_isoAngularMomentum
    (d : ℕ) {m : ℝ} (hm : m ≠ 0) (freq : ℝ) {i j : Fin d} (hij : i ≠ j) (x : IsoPhase d) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin d))).poissonBracket
      (fradkinTensor d m freq i i) (isoAngularMomentum d i j) x =
      -2 * fradkinTensor d m freq i j x :=
  poissonBracket_euclideanFradkinTensor_diag_euclideanAngularMomentum hm freq hij x

/-! ### Complete integrability and maximal superintegrability in arbitrary dimension `d` -/

/-- The `d` pairwise Poisson-commuting integrals `(I_{00}, ..., I_{d-2, d-2}, H_d)` of the
`d`-dimensional isotropic harmonic oscillator (`1 ≤ d`). -/
@[expose] public noncomputable def isoOscillatorHamiltonianCommuting
    (d : ℕ) (hd : 1 ≤ d) (m freq : ℝ) (x : IsoPhase d) (a : Fin d) : ℝ :=
  if a = ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ then
    isoOscillatorHamiltonian d m freq x
  else
    fradkinTensor d m freq a a x

@[simp]
public theorem isoOscillatorHamiltonianCommuting_of_lt
    {d : ℕ} (hd : 1 ≤ d) (m freq : ℝ) (x : IsoPhase d) {a : Fin d} (ha : a.1 + 1 < d) :
    isoOscillatorHamiltonianCommuting d hd m freq x a = fradkinTensor d m freq a a x := by
  have hne : a ≠ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  simp [isoOscillatorHamiltonianCommuting, hne]

@[simp]
public theorem isoOscillatorHamiltonianCommuting_last
    {d : ℕ} (hd : 1 ≤ d) (m freq : ℝ) (x : IsoPhase d) :
    isoOscillatorHamiltonianCommuting d hd m freq x ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ =
      isoOscillatorHamiltonian d m freq x := by
  simp [isoOscillatorHamiltonianCommuting]

private lemma isoOscillatorHamiltonianCommuting_of_not_lt
    {d : ℕ} (hd : 1 ≤ d) (m freq : ℝ) (x : IsoPhase d) {a : Fin d} (ha : ¬ a.1 + 1 < d) :
    isoOscillatorHamiltonianCommuting d hd m freq x a = isoOscillatorHamiltonian d m freq x := by
  have hlt := a.isLt
  rw [show a = ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ from Fin.ext (by dsimp; omega),
    isoOscillatorHamiltonianCommuting_last]

/-- The `2 * d - 1` functionally independent first integrals
`(I_{00}, ..., I_{d-2, d-2}, H_d, L_{0,1}, ..., L_{0,d-1})` of the `d`-dimensional isotropic
harmonic oscillator (`1 ≤ d`). -/
@[expose] public noncomputable def isoOscillatorHamiltonianIntegrals
    (d : ℕ) (hd : 1 ≤ d) (m freq : ℝ) (x : IsoPhase d) (a : Fin (2 * d - 1)) : ℝ :=
  if ha : a.1 < d then
    isoOscillatorHamiltonianCommuting d hd m freq x ⟨a.1, ha⟩
  else
    isoAngularMomentum d ⟨0, hd⟩ ⟨a.1 - d + 1, by omega⟩ x

@[simp]
public theorem isoOscillatorHamiltonianIntegrals_of_lt
    {d : ℕ} (hd : 1 ≤ d) (m freq : ℝ) (x : IsoPhase d) {a : Fin (2 * d - 1)} (ha : a.1 < d) :
    isoOscillatorHamiltonianIntegrals d hd m freq x a =
      isoOscillatorHamiltonianCommuting d hd m freq x ⟨a.1, ha⟩ :=
  dite_eq_left ha

@[simp]
public theorem isoOscillatorHamiltonianIntegrals_of_le
    {d : ℕ} (hd : 1 ≤ d) (m freq : ℝ) (x : IsoPhase d) {a : Fin (2 * d - 1)} (ha : d ≤ a.1) :
    isoOscillatorHamiltonianIntegrals d hd m freq x a =
      isoAngularMomentum d ⟨0, hd⟩ ⟨a.1 - d + 1, by omega⟩ x :=
  dite_eq_right (Nat.not_lt.2 ha)

private lemma contDiff_coord_fst (d : ℕ) (i : Fin d) :
    ContDiff ℝ ∞ (fun y : IsoPhase d ↦ y.1 i) :=
  (show (fun y : IsoPhase d ↦ y.1 i) =
      ⇑((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp (ContinuousLinearMap.fst ℝ _ _)) from
    funext fun _ ↦ by simp) ▸ ContinuousLinearMap.contDiff _

private lemma contDiff_coord_snd (d : ℕ) (i : Fin d) :
    ContDiff ℝ ∞ (fun y : IsoPhase d ↦ y.2 i) :=
  (show (fun y : IsoPhase d ↦ y.2 i) =
      ⇑((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp (ContinuousLinearMap.snd ℝ _ _)) from
    funext fun _ ↦ by simp) ▸ ContinuousLinearMap.contDiff _

private lemma contDiff_fradkinTensor (d : ℕ) (m freq : ℝ) (i j : Fin d) :
    ContDiff ℝ ∞ (fradkinTensor d m freq i j) := by
  rw [show fradkinTensor d m freq i j = fun y : IsoPhase d ↦
      (y.2 i * y.2 j) / m + m * freq ^ 2 * (y.1 i * y.1 j) from funext fun y ↦ by
    simp [fradkinTensor, euclideanFradkinTensor]; ring]
  exact (((contDiff_coord_snd d i).mul (contDiff_coord_snd d j)).div_const m).add
    (contDiff_const.mul ((contDiff_coord_fst d i).mul (contDiff_coord_fst d j)))

private lemma contDiff_isoAngularMomentum (d : ℕ) (i j : Fin d) :
    ContDiff ℝ ∞ (isoAngularMomentum d i j) :=
  ((contDiff_coord_fst d i).mul (contDiff_coord_snd d j)).sub
    ((contDiff_coord_fst d j).mul (contDiff_coord_snd d i))

private lemma contDiff_isoOscillatorHamiltonian (d : ℕ) (m freq : ℝ) :
    ContDiff ℝ ∞ (isoOscillatorHamiltonian d m freq) :=
  (((contDiff_norm_sq ℝ).comp contDiff_snd).div_const (2 * m)).add
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_fst))

private lemma contDiff_isoOscillatorHamiltonianCommuting
    {d : ℕ} (hd : 1 ≤ d) (m freq : ℝ) :
    ContDiff ℝ ∞ (isoOscillatorHamiltonianCommuting d hd m freq) := by
  refine contDiff_pi.2 fun a ↦ ?_
  by_cases ha : a.1 + 1 < d
  · convert contDiff_fradkinTensor d m freq a a using 1
    exact funext fun x ↦ isoOscillatorHamiltonianCommuting_of_lt hd m freq x ha
  · convert contDiff_isoOscillatorHamiltonian d m freq using 1
    exact funext fun x ↦ isoOscillatorHamiltonianCommuting_of_not_lt hd m freq x ha

private lemma contDiff_isoOscillatorHamiltonianIntegrals
    {d : ℕ} (hd : 1 ≤ d) (m freq : ℝ) :
    ContDiff ℝ ∞ (isoOscillatorHamiltonianIntegrals d hd m freq) := by
  refine contDiff_pi.2 fun a ↦ ?_
  by_cases ha : a.1 < d
  · convert (contDiff_pi.1 (contDiff_isoOscillatorHamiltonianCommuting hd m freq)) ⟨a.1, ha⟩
      using 1
    exact funext fun x ↦ isoOscillatorHamiltonianIntegrals_of_lt hd m freq x ha
  · convert contDiff_isoAngularMomentum d ⟨0, hd⟩ ⟨a.1 - d + 1, by omega⟩ using 1
    exact funext fun x ↦ isoOscillatorHamiltonianIntegrals_of_le hd m freq x (Nat.le_of_not_lt ha)

private noncomputable def isoWitness (d : ℕ) (hd : 1 ≤ d) : IsoPhase d :=
  (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ))

private lemma isoWitness_fst {d : ℕ} (hd : 1 ≤ d) (i : Fin d) :
    (isoWitness d hd).1 i = if i.1 = 0 then 1 else 0 := by
  simp [isoWitness, PiLp.single_apply, Fin.ext_iff]

private lemma isoWitness_snd {d : ℕ} (hd : 1 ≤ d) (i : Fin d) :
    (isoWitness d hd).2 i = 1 := by
  rw [← inner_euclideanSingle_one_left]
  simp [isoWitness, inner_sum]

private noncomputable def isoTestDir (d : ℕ) (hd : 1 ≤ d) (b : Fin (2 * d - 1)) : IsoPhase d :=
  if hb : b.1 < d then (0, EuclideanSpace.single ⟨b.1, hb⟩ (1 : ℝ))
  else (EuclideanSpace.single ⟨b.1 - d + 1, by omega⟩ (1 : ℝ), 0)

private lemma fderiv_isoOscillatorHamiltonianIntegrals_apply
    {d : ℕ} (hd : 1 ≤ d) (m freq : ℝ) (a : Fin (2 * d - 1)) (z v : IsoPhase d) :
    fderiv ℝ (fun u ↦ isoOscillatorHamiltonianIntegrals d hd m freq u a) z v =
      if _ : a.1 + 1 < d then
        2 * m * freq ^ 2 * z.1 ⟨a.1, by omega⟩ * v.1 ⟨a.1, by omega⟩ +
          2 * m⁻¹ * z.2 ⟨a.1, by omega⟩ * v.2 ⟨a.1, by omega⟩
      else if _ : a.1 < d then m * freq ^ 2 * ⟪z.1, v.1⟫_ℝ + m⁻¹ * ⟪z.2, v.2⟫_ℝ
      else
        z.2 ⟨a.1 - d + 1, by omega⟩ * v.1 ⟨0, hd⟩ -
          z.2 ⟨0, hd⟩ * v.1 ⟨a.1 - d + 1, by omega⟩ +
          z.1 ⟨0, hd⟩ * v.2 ⟨a.1 - d + 1, by omega⟩ -
          z.1 ⟨a.1 - d + 1, by omega⟩ * v.2 ⟨0, hd⟩ := by
  by_cases ha' : a.1 + 1 < d
  · have ha : a.1 < d := by omega
    rw [show (fun u ↦ isoOscillatorHamiltonianIntegrals d hd m freq u a) =
        fradkinTensor d m freq ⟨a.1, ha⟩ ⟨a.1, ha⟩ from funext fun u ↦ by
      rw [isoOscillatorHamiltonianIntegrals_of_lt hd m freq u ha,
        isoOscillatorHamiltonianCommuting_of_lt hd m freq u ha'],
      (hasFDerivAt_fradkinTensor d m freq ⟨a.1, ha⟩ ⟨a.1, ha⟩ z).fderiv, dite_eq_left ha']
    simp; ring
  · rw [dite_eq_right ha']
    by_cases ha : a.1 < d
    · rw [show (fun u ↦ isoOscillatorHamiltonianIntegrals d hd m freq u a) =
          isoOscillatorHamiltonian d m freq from funext fun u ↦ by
        rw [isoOscillatorHamiltonianIntegrals_of_lt hd m freq u ha,
          isoOscillatorHamiltonianCommuting_of_not_lt hd m freq u ha'],
        (hasFDerivAt_isoOscillatorHamiltonian d m freq z).fderiv, dite_eq_left ha]
      simp
    · rw [show (fun u ↦ isoOscillatorHamiltonianIntegrals d hd m freq u a) =
          isoAngularMomentum d ⟨0, hd⟩ ⟨a.1 - d + 1, by omega⟩ from funext fun u ↦
        isoOscillatorHamiltonianIntegrals_of_le hd m freq u (Nat.le_of_not_lt ha),
        (hasFDerivAt_isoAngularMomentum d ⟨0, hd⟩ ⟨a.1 - d + 1, by omega⟩ z).fderiv,
        dite_eq_right ha]
      simp; ring

private lemma fderiv_isoOscillatorHamiltonianIntegrals_eq_zero_of_lt
    {d : ℕ} (hd : 1 ≤ d) (m freq : ℝ) {a b : Fin (2 * d - 1)} (hab : a < b) :
    fderiv ℝ (fun u ↦ isoOscillatorHamiltonianIntegrals d hd m freq u a)
      (isoWitness d hd) (isoTestDir d hd b) = 0 := by
  rw [fderiv_isoOscillatorHamiltonianIntegrals_apply]
  have hlt_val : a.1 < b.1 := hab
  have hb_lt := b.isLt
  split_ifs with ha' ha
  · by_cases hb : b.1 < d
    · rw [isoTestDir, dite_eq_left hb]; dsimp
      rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]; simp
    · rw [isoTestDir, dite_eq_right hb, isoWitness_fst]; dsimp
      by_cases ha0 : a.1 = 0
      · rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]; simp
      · simp [ha0]
  · rw [isoTestDir, dite_eq_right (show ¬ b.1 < d from by omega)]
    dsimp [isoWitness]; rw [inner_euclideanSingle_one_left]; dsimp
    rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]; simp
  · rw [isoTestDir, dite_eq_right (show ¬ b.1 < d from by omega)]; dsimp
    rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]; simp

private lemma fderiv_isoOscillatorHamiltonianIntegrals_diag_ne_zero
    {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m ≠ 0) (freq : ℝ) (a : Fin (2 * d - 1)) :
    fderiv ℝ (fun u ↦ isoOscillatorHamiltonianIntegrals d hd m freq u a)
      (isoWitness d hd) (isoTestDir d hd a) ≠ 0 := by
  rw [fderiv_isoOscillatorHamiltonianIntegrals_apply]
  split_ifs with ha' ha
  · rw [isoTestDir, dite_eq_left (by omega), isoWitness_snd]
    simp [inv_ne_zero hm]
  · rw [isoTestDir, dite_eq_left ha]
    simp [inner_euclideanSingle_one_right, isoWitness_snd, inv_ne_zero hm]
  · rw [isoTestDir, dite_eq_right ha, isoWitness_snd, isoWitness_snd]; dsimp
    rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), Pi.single_eq_same]; simp

private lemma det_isoOscillatorHamiltonianIntegrals_at_witness
    {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m ≠ 0) (freq : ℝ) :
    (Matrix.of fun a b : Fin (2 * d - 1) ↦
      fderiv ℝ (fun u ↦ isoOscillatorHamiltonianIntegrals d hd m freq u a)
        (isoWitness d hd) (isoTestDir d hd b)).det ≠ 0 := by
  let M : Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℝ := Matrix.of fun a b ↦
    fderiv ℝ (fun u ↦ isoOscillatorHamiltonianIntegrals d hd m freq u a)
      (isoWitness d hd) (isoTestDir d hd b)
  change M.det ≠ 0
  rw [Matrix.det_of_isLowerTriangular M fun a b hab ↦
    fderiv_isoOscillatorHamiltonianIntegrals_eq_zero_of_lt hd m freq hab, Finset.prod_ne_zero_iff]
  exact fun a _ ↦ fderiv_isoOscillatorHamiltonianIntegrals_diag_ne_zero hd hm freq a

private lemma det_isoOscillatorHamiltonianCommuting_at_witness
    {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m ≠ 0) (freq : ℝ) :
    (Matrix.of fun a b : Fin d ↦
      fderiv ℝ (fun u ↦ isoOscillatorHamiltonianCommuting d hd m freq u a)
        (isoWitness d hd) (isoTestDir d hd ⟨b.1, by omega⟩)).det ≠ 0 := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b ↦
    fderiv ℝ (fun u ↦ isoOscillatorHamiltonianCommuting d hd m freq u a)
      (isoWitness d hd) (isoTestDir d hd ⟨b.1, by omega⟩)
  have hfun : ∀ a : Fin d, (fun u ↦ isoOscillatorHamiltonianCommuting d hd m freq u a) =
      fun u ↦ isoOscillatorHamiltonianIntegrals d hd m freq u ⟨a.1, by omega⟩ := fun a ↦
    funext fun u ↦ (isoOscillatorHamiltonianIntegrals_of_lt hd m freq u
      (a := ⟨a.1, by omega⟩) a.isLt).symm
  change M.det ≠ 0
  rw [Matrix.det_of_isLowerTriangular M (fun a b hab ↦ by
      dsimp [M]; rw [hfun a]
      exact fderiv_isoOscillatorHamiltonianIntegrals_eq_zero_of_lt hd m freq hab),
    Finset.prod_ne_zero_iff]
  intro a _; dsimp [M]; rw [hfun a]
  exact fderiv_isoOscillatorHamiltonianIntegrals_diag_ne_zero hd hm freq ⟨a.1, by omega⟩

private noncomputable def affinePoly (c₀ c₁ : ℝ) : Polynomial ℝ :=
  Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X

@[simp]
private lemma affinePoly_eval (c₀ c₁ t : ℝ) : (affinePoly c₀ c₁).eval t = c₀ + c₁ * t := by
  simp [affinePoly]

private lemma fderiv_isoOscillatorHamiltonianIntegrals_poly
    {d : ℕ} (hd : 1 ≤ d) (m freq : ℝ) :
    ∃ P : IsoPhase d → IsoPhase d → Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) (Polynomial ℝ),
      ∀ x y a b (t : ℝ),
        fderiv ℝ (fun u ↦ isoOscillatorHamiltonianIntegrals d hd m freq u a)
          (x + t • y) (isoTestDir d hd b) = (P x y a b).eval t := by
  let L : IsoPhase d → Fin (2 * d - 1) → Fin (2 * d - 1) → ℝ := fun z a b ↦
    fderiv ℝ (fun u ↦ isoOscillatorHamiltonianIntegrals d hd m freq u a) z (isoTestDir d hd b)
  refine ⟨fun x y ↦ Matrix.of fun a b ↦ affinePoly (L x a b) (L y a b), fun x y a b t ↦ ?_⟩
  simp only [Matrix.of_apply, affinePoly_eval, L, fderiv_isoOscillatorHamiltonianIntegrals_apply]
  split_ifs <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_add_left, real_inner_smul_left] <;> ring

/-- For every `d ≥ 1`, `m ≠ 0`, and `freq : ℝ`, the `d` commuting integrals
`(I_{00}, ..., I_{d-2, d-2}, H_d)` form a Liouville--Arnold completely integrable system
(`TauCeti.SmoothTwoForm.IsIntegrableSystem`) on the `2d`-dimensional phase space `IsoPhase d`. -/
public theorem isIntegrableSystem_isoOscillatorHamiltonianCommuting
    {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m ≠ 0) (freq : ℝ) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin d))).constSmooth.IsIntegrableSystem
      (isoOscillatorHamiltonianCommuting d hd m freq) := by
  have hcd : ContDiff ℝ ∞ (isoOscillatorHamiltonianCommuting d hd m freq) :=
    contDiff_isoOscillatorHamiltonianCommuting hd m freq
  have hcomp : ∀ k : Fin d,
      ((fun u ↦ isoOscillatorHamiltonianCommuting d hd m freq u k) =
        fradkinTensor d m freq k k) ∨
      ((fun u ↦ isoOscillatorHamiltonianCommuting d hd m freq u k) =
        isoOscillatorHamiltonian d m freq) := fun k ↦ by
    by_cases hk : k.1 + 1 < d
    · exact Or.inl (funext fun u ↦ isoOscillatorHamiltonianCommuting_of_lt hd m freq u hk)
    · exact Or.inr (funext fun u ↦ isoOscillatorHamiltonianCommuting_of_not_lt hd m freq u hk)
  refine
    { contMDiff := contMDiff_iff_contDiff.2 hcd
      poissonBracket_eq_zero := fun i j x ↦ ?_
      dense_setOf_isRegularPoint := ?_
      two_mul_card_eq_finrank := by simp [two_mul] }
  · rw [SymplecticForm.poissonBracket_constSmooth]
    rcases hcomp i with hi | hi <;> rcases hcomp j with hj | hj <;> rw [hi, hj]
    · exact poissonBracket_fradkinTensor_diag_fradkinTensor_diag d hm freq i j x
    · exact poissonBracket_fradkinTensor_isoOscillatorHamiltonian d m freq i i x
    · rw [← SymplecticForm.neg_poissonBracket,
        poissonBracket_fradkinTensor_isoOscillatorHamiltonian, neg_zero]
    · exact SymplecticForm.poissonBracket_self _ _ _
  · obtain ⟨P, hP⟩ := fderiv_isoOscillatorHamiltonianIntegrals_poly hd m freq
    refine dense_isRegularPoint_of_poly_fderiv
      (fun x ↦ hcd.differentiable (by simp) x)
      (fun b : Fin d ↦ isoTestDir d hd ⟨b.1, by omega⟩)
      (fun x y ↦ Matrix.of fun a b : Fin d ↦ P x y ⟨a.1, by omega⟩ ⟨b.1, by omega⟩)
      (fun x y a b t ↦ ?_) (det_isoOscillatorHamiltonianCommuting_at_witness hd hm freq)
    rw [show (fun u : IsoPhase d ↦ isoOscillatorHamiltonianCommuting d hd m freq u a) =
        fun u ↦ isoOscillatorHamiltonianIntegrals d hd m freq u ⟨a.1, by omega⟩ from
      funext fun u ↦ (isoOscillatorHamiltonianIntegrals_of_lt hd m freq u
        (a := ⟨a.1, by omega⟩) a.isLt).symm]
    exact hP x y ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ t

/-- For every `d ≥ 2`, `m ≠ 0`, and `freq : ℝ`, the `d`-dimensional isotropic harmonic oscillator
is **maximally superintegrable** on `IsoPhase d` with the `2 * d - 1` functionally independent
integrals `(I_{00}, ..., I_{d-2, d-2}, H_d, L_{0,1}, ..., L_{0,d-1})`. -/
public theorem isMaximalSuperintegrableSystem_isoOscillatorHamiltonianIntegrals
    {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : m ≠ 0) (freq : ℝ) :
    IsMaximalSuperintegrableSystem
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin d))).constSmooth
      (isoOscillatorHamiltonian d m freq)
      (isoOscillatorHamiltonianIntegrals d (by omega) m freq) := by
  have hd1 : 1 ≤ d := by omega
  have hcd := contDiff_isoOscillatorHamiltonianIntegrals hd1 m freq
  refine ⟨⟨contMDiff_iff_contDiff.2 hcd, fun a ↦ (SmoothTwoForm.isFirstIntegral_iff).2 fun x ↦ ?_,
    ?_, ⟨d, ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j h ↦ Fin.ext (Fin.mk.inj h)⟩, ?_, by
      simp only [Fintype.card_fin]; omega⟩⟩,
    by simp only [Fintype.card_fin, Module.finrank_prod, finrank_euclideanSpace_fin]; omega⟩
  · rw [SymplecticForm.poissonBracket_constSmooth]
    by_cases ha : a.1 < d
    · rw [show (fun u ↦ isoOscillatorHamiltonianIntegrals d hd1 m freq u a) =
          fun u ↦ isoOscillatorHamiltonianCommuting d hd1 m freq u ⟨a.1, ha⟩ from
        funext fun u ↦ isoOscillatorHamiltonianIntegrals_of_lt hd1 m freq u ha]
      by_cases ha' : a.1 + 1 < d
      · rw [show (fun u ↦ isoOscillatorHamiltonianCommuting d hd1 m freq u ⟨a.1, ha⟩) =
            fradkinTensor d m freq ⟨a.1, ha⟩ ⟨a.1, ha⟩ from
          funext fun u ↦ isoOscillatorHamiltonianCommuting_of_lt hd1 m freq u ha']
        exact poissonBracket_fradkinTensor_isoOscillatorHamiltonian d m freq _ _ x
      · rw [show (fun u ↦ isoOscillatorHamiltonianCommuting d hd1 m freq u ⟨a.1, ha⟩) =
            isoOscillatorHamiltonian d m freq from
          funext fun u ↦ isoOscillatorHamiltonianCommuting_of_not_lt hd1 m freq u ha']
        exact SymplecticForm.poissonBracket_self _ _ _
    · rw [show (fun u ↦ isoOscillatorHamiltonianIntegrals d hd1 m freq u a) =
          isoAngularMomentum d ⟨0, hd1⟩ ⟨a.1 - d + 1, by omega⟩ from
        funext fun u ↦ isoOscillatorHamiltonianIntegrals_of_le hd1 m freq u (Nat.le_of_not_lt ha)]
      exact poissonBracket_isoAngularMomentum_isoOscillatorHamiltonian d m freq _ _ x
  · obtain ⟨P, hP⟩ := fderiv_isoOscillatorHamiltonianIntegrals_poly hd1 m freq
    exact dense_isRegularPoint_of_poly_fderiv
      (fun x ↦ hcd.differentiable (by simp) x) (isoTestDir d hd1) P hP
      (det_isoOscillatorHamiltonianIntegrals_at_witness hd1 hm freq)
  · convert isIntegrableSystem_isoOscillatorHamiltonianCommuting hd1 hm freq using 1
    ext x i
    exact isoOscillatorHamiltonianIntegrals_of_lt hd1 m freq x i.isLt

/-! ### 4D isotropic harmonic oscillator specializations -/

/-- The 4 involutive integrals `(I_{00}, I_{11}, I_{22}, H_{4D})` of the 4D isotropic harmonic
oscillator. -/
@[expose] public noncomputable def isoOscillator4DCommuting
    (m freq : ℝ) (x : IsoPhase 4) : Fin 4 → ℝ
  | ⟨0, _⟩ => fradkinTensor 4 m freq 0 0 x
  | ⟨1, _⟩ => fradkinTensor 4 m freq 1 1 x
  | ⟨2, _⟩ => fradkinTensor 4 m freq 2 2 x
  | ⟨3, _⟩ => isoOscillatorHamiltonian 4 m freq x

/-- The 7 functionally independent integrals
`(I_{00}, I_{11}, I_{22}, H_{4D}, L_{01}, L_{02}, L_{03})` of the 4D isotropic harmonic
oscillator. -/
@[expose] public noncomputable def isoOscillator4DIntegrals
    (m freq : ℝ) (x : IsoPhase 4) : Fin 7 → ℝ
  | ⟨0, _⟩ => fradkinTensor 4 m freq 0 0 x
  | ⟨1, _⟩ => fradkinTensor 4 m freq 1 1 x
  | ⟨2, _⟩ => fradkinTensor 4 m freq 2 2 x
  | ⟨3, _⟩ => isoOscillatorHamiltonian 4 m freq x
  | ⟨4, _⟩ => isoAngularMomentum 4 0 1 x
  | ⟨5, _⟩ => isoAngularMomentum 4 0 2 x
  | ⟨6, _⟩ => isoAngularMomentum 4 0 3 x

/-- The 4 commuting integrals `(I_{00}, I_{11}, I_{22}, H_{4D})` form a completely integrable
system (`TauCeti.SmoothTwoForm.IsIntegrableSystem`) on the 8-dimensional phase space `IsoPhase 4`
for any `m ≠ 0` and `freq : ℝ`. -/
public theorem isIntegrableSystem_isoOscillator4D {m : ℝ} (hm : m ≠ 0) (freq : ℝ) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).constSmooth.IsIntegrableSystem
      (isoOscillator4DCommuting m freq) := by
  convert isIntegrableSystem_isoOscillatorHamiltonianCommuting (d := 4) (by decide) hm freq
    using 1
  ext x a
  fin_cases a <;> simp [isoOscillator4DCommuting, isoOscillatorHamiltonianCommuting]

/-- The 4-dimensional isotropic harmonic oscillator is **maximally superintegrable** on the
8-dimensional phase space `IsoPhase 4` with the 7 functionally independent integrals
`(I_{00}, I_{11}, I_{22}, H_{4D}, L_{01}, L_{02}, L_{03})` for any `m ≠ 0` and `freq : ℝ`. -/
public theorem isMaximalSuperintegrableSystem_isoOscillator4D
    {m : ℝ} (hm : m ≠ 0) (freq : ℝ) :
    IsMaximalSuperintegrableSystem
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).constSmooth
      (isoOscillatorHamiltonian 4 m freq) (isoOscillator4DIntegrals m freq) := by
  convert isMaximalSuperintegrableSystem_isoOscillatorHamiltonianIntegrals
    (d := 4) (by decide) hm freq using 1
  ext x a
  fin_cases a <;>
    simp [isoOscillator4DIntegrals, isoOscillatorHamiltonianIntegrals,
      isoOscillatorHamiltonianCommuting]

end IsotropicOscillatorFin

end PaperLib.Dynamics
