module

public import PaperLib.Probability.Malliavin.ClarkOconeStein.ClarkOcone
public import PaperLib.Probability.Malliavin.DensityRegularity.AbsoluteContinuity
public import PaperLib.Probability.Malliavin.DerivativeSkorokhod.HermiteSobolev
public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import PaperLib.Probability.Malliavin.IsonormalChaos.SpectralOU
public import PaperLib.Probability.Malliavin.WatanabeIBP
public import PaperLib.Probability.StochasticCalculus.MartingaleRepresentation

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Hilbert-Space Malliavin Calculus, Clark–Ocone Duality, and Malliavin Matrices

This module extends `PaperLib/Probability/Malliavin/*` and
`PaperLib/Probability/StochasticCalculus/MartingaleRepresentation` with:

1. **Cylindrical Malliavin Calculus on Hilbert-Space Isonormal Processes**:
   cylindrical observables $F(\omega) = f(W(h_1)(\omega), \dots, W(h_m)(\omega))$, Hilbert-valued
   Malliavin gradients $DF(\omega) = \sum_r \partial_r f(W(h)(\omega))\,h_r \in H$, higher-order
   coordinate and multilinear derivatives $D^k F$, Parseval norm identities on orthonormal families,
   and cylindrical Gaussian Skorohod integration-by-parts duality on arbitrary real inner product
   spaces $H$.
2. **Higher-Order Distributional Watanabe–Sobolev Spaces, Ornstein–Uhlenbeck Intertwining, and
   Continuous-Time Brownian Clark–Ocone Representation**:
   inductive distributional spaces $\mathbb{D}^{k, p}(\gamma^\iota)$ (`InWatanabeSobolev`) and
   $\mathbb{D}^\infty(\gamma^\iota)$ (`InWatanabeSmooth`), exact commutation
   $D_i P_t F = e^{-t} P_t D_i F$ between `malliavinDeriv` and `spectralOUSemigroup`, and Ocone's
   predictable Itô–Skorohod duality identification of `martingaleReprIntegrand`.
3. **Hilbert-Space Malliavin Covariance Matrix and Multivariate Chain-Rule Inversion**:
   abstract Gram matrix $\Gamma_F(\omega)_{j, k} = \langle D F_j(\omega), D F_k(\omega)\rangle_H$
   (`hilbertMalliavinMatrix`), distributional `Lp` Gram matrix (`malliavinGramMatrix`), positive
   semidefiniteness, rank/linear-independence characterization, and exact multivariate directional
   derivative inversion via $(\Gamma_F(x))^{-1}$.
4. **Base Cases, Canonical Witnesses, and Hypothesis Sharpness (under standard Lean axioms)**:
   unconditional base cases, non-degenerate coordinate witnesses, and sharpness counterexamples
   (including singular rank-deficient pushforwards and Nualart's cubic Gaussian observable
   $F(x) = x_0^3$ whose Malliavin determinant is a.e. positive yet has non-integrable inverse and
   no continuous Lebesgue density).

## Main declarations (in `namespace PaperLib.ProbabilityTheory`)

* `cylindricalObservable`, `cylindricalMalliavinGrad`, `iteratedMalliavinGrad`,
  `cylindricalIteratedDeriv`, `cylindricalSkorokhodDiv`,
  `IsIsonormalProcess.integral_inner_cylindricalMalliavinGrad_eq_skorokhod`
* `InWatanabeSobolev`, `InWatanabeSmooth`, `inWatanabeSmooth_eval`,
  `inMalliavinSobolev_spectralOUSemigroup`, `malliavinDeriv_spectralOUSemigroup`,
  `clark_ocone_of_ito_duality`
* `hilbertMalliavinMatrix`, `malliavinGramMatrix`, `HasNondegenerateMalliavinGram`,
  `coordPartial_comp_eq_sum_malliavinMatrix_inv`
* `exists_smooth_density_fin_zero`, `inWatanabeSmooth_coordProj`,
  `not_absolutelyContinuous_diagonal_pi_gaussianReal`,
  `cubic_gaussian_pos_gradSq_and_no_continuous_density`

## References

* J. M. C. Clark, *The representation of functionals of Brownian motion by stochastic integrals*,
  Annals of Mathematical Statistics 41:1282–1295, 1970.
* D. Ocone, *Malliavin's calculus and stochastic integral representations of functionals of
  diffusion processes*, Stochastics 12:161–185, 1984.
* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006
  (Prop. 1.3.14, Lemma 2.1.5, Example 2.1.1).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace PaperLib.ProbabilityTheory

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

/-! ### Section 1: Cylindrical Malliavin calculus on Hilbert-space isonormal processes -/

section CylindricalMalliavin

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Smooth cylindrical observable $F(\omega) = f(W(h_0)(\omega), \dots, W(h_{m-1})(\omega))$
associated to a linear Gaussian map $W : H \to (\Omega \to \mathbb{R})$, vectors
$h : \mathrm{Fin}\, m \to H$, and $f : (\mathrm{Fin}\, m \to \mathbb{R}) \to \mathbb{R}$. -/
def cylindricalObservable (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H)
    (f : (Fin m → ℝ) → ℝ) (ω : Ω) : ℝ :=
  f (fun r ↦ W (h r) ω)

lemma cylindricalObservable_def (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H)
    (f : (Fin m → ℝ) → ℝ) :
    cylindricalObservable W h f = fun ω ↦ f (fun r ↦ W (h r) ω) := by rfl

@[simp, grind =]
lemma cylindricalObservable_apply (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H)
    (f : (Fin m → ℝ) → ℝ) (ω : Ω) :
    cylindricalObservable W h f ω = f (fun r ↦ W (h r) ω) := by rfl

@[simp]
lemma cylindricalObservable_const (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H) (c : ℝ) :
    cylindricalObservable W h (fun _ ↦ c) = fun _ ↦ c := by rfl

lemma cylindricalObservable_add (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H)
    (f g : (Fin m → ℝ) → ℝ) :
    cylindricalObservable W h (f + g) =
      cylindricalObservable W h f + cylindricalObservable W h g := by rfl

lemma cylindricalObservable_smul (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H)
    (c : ℝ) (f : (Fin m → ℝ) → ℝ) :
    cylindricalObservable W h (c • f) = c • cylindricalObservable W h f := by rfl

/-- Hilbert-space cylindrical Malliavin gradient
$DF(\omega) = \sum_{r=0}^{m-1} \partial_r f(W(h_0)(\omega), \dots, W(h_{m-1})(\omega))\,h_r \in H$.
-/
def cylindricalMalliavinGrad (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H)
    (f : (Fin m → ℝ) → ℝ) (ω : Ω) : H :=
  ∑ r : Fin m, coordPartial r f (fun j ↦ W (h j) ω) • h r

lemma cylindricalMalliavinGrad_def (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H)
    (f : (Fin m → ℝ) → ℝ) :
    cylindricalMalliavinGrad W h f =
      fun ω ↦ ∑ r : Fin m, coordPartial r f (fun j ↦ W (h j) ω) • h r := by rfl

@[simp, grind =]
lemma cylindricalMalliavinGrad_apply (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H)
    (f : (Fin m → ℝ) → ℝ) (ω : Ω) :
    cylindricalMalliavinGrad W h f ω =
      ∑ r : Fin m, coordPartial r f (fun j ↦ W (h j) ω) • h r := by rfl

lemma cylindricalMalliavinGrad_const (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H)
    (c : ℝ) (ω : Ω) :
    cylindricalMalliavinGrad W h (fun _ ↦ c) ω = 0 := by
  simp [cylindricalMalliavinGrad_apply, coordPartial_const]

/-- Scalar chain rule for `cylindricalMalliavinGrad`: $D(\psi \circ F) = \psi'(F)\,DF$. -/
theorem cylindricalMalliavinGrad_comp (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H)
    {f : (Fin m → ℝ) → ℝ} {ψ : ℝ → ℝ} {ω : Ω}
    (hψ : DifferentiableAt ℝ ψ (f (fun j ↦ W (h j) ω)))
    (hf : DifferentiableAt ℝ f (fun j ↦ W (h j) ω)) :
    cylindricalMalliavinGrad W h (fun z ↦ ψ (f z)) ω =
      deriv ψ (cylindricalObservable W h f ω) • cylindricalMalliavinGrad W h f ω := by
  simp only [cylindricalMalliavinGrad_apply, cylindricalObservable_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [coordPartial_comp_of_differentiableAt r hψ hf, mul_smul]

/-- Recursive $k$-th coordinate Malliavin derivative
$(\partial_{i_0} \cdots \partial_{i_{k-1}} F)(x)$ on $\iota \to \mathbb{R}$. -/
def iteratedMalliavinGrad {ι : Type*} [DecidableEq ι] :
    (k : ℕ) → ((ι → ℝ) → ℝ) → (ι → ℝ) → (Fin k → ι) → ℝ
  | 0, F, x, _ => F x
  | k + 1, F, x, idx =>
      coordPartial (idx 0) (fun y ↦ iteratedMalliavinGrad k F y (Fin.tail idx)) x

@[simp, grind =]
lemma iteratedMalliavinGrad_zero {ι : Type*} [DecidableEq ι] (F : (ι → ℝ) → ℝ) (x : ι → ℝ)
    (idx : Fin 0 → ι) :
    iteratedMalliavinGrad 0 F x idx = F x := by rfl

@[simp, grind =]
lemma iteratedMalliavinGrad_succ {ι : Type*} [DecidableEq ι] (k : ℕ) (F : (ι → ℝ) → ℝ)
    (x : ι → ℝ) (idx : Fin (k + 1) → ι) :
    iteratedMalliavinGrad (k + 1) F x idx =
      coordPartial (idx 0) (fun y ↦ iteratedMalliavinGrad k F y (Fin.tail idx)) x := by rfl

/-- First-order `iteratedMalliavinGrad` coincides with `malliavinGrad`. -/
theorem iteratedMalliavinGrad_one {ι : Type*} [DecidableEq ι] (F : (ι → ℝ) → ℝ) (x : ι → ℝ)
    (idx : Fin 1 → ι) :
    iteratedMalliavinGrad 1 F x idx = malliavinGrad F x (idx 0) := by rfl

/-- For every positive order $k \ge 1$, `iteratedMalliavinGrad k` vanishes on constants. -/
theorem iteratedMalliavinGrad_const_of_pos {ι : Type*} [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k)
    (c : ℝ) (x : ι → ℝ) (idx : Fin k → ι) :
    iteratedMalliavinGrad k (fun _ ↦ c) x idx = 0 := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [iteratedMalliavinGrad_succ, iteratedMalliavinGrad_zero, coordPartial_const]
    | succ k' =>
      have h0 : (fun y ↦ iteratedMalliavinGrad (k' + 1) (fun _ ↦ c) y (Fin.tail idx)) =
          fun _ ↦ 0 :=
        funext fun y ↦ ih (Nat.succ_le_succ (Nat.zero_le _)) y (Fin.tail idx)
      rw [iteratedMalliavinGrad_succ, h0, coordPartial_const]

/-- Multilinear $k$-th cylindrical Malliavin derivative
$D^k F(\omega)(v_0, \dots, v_{k-1}) = \sum_{\mathrm{idx}} (\partial_{\mathrm{idx}} f)(W(h)(\omega))
\prod_{s=0}^{k-1} \langle h_{\mathrm{idx}(s)}, v_s \rangle_H$. -/
def cylindricalIteratedDeriv (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H) (k : ℕ)
    (f : (Fin m → ℝ) → ℝ) (ω : Ω) (v : Fin k → H) : ℝ :=
  ∑ idx : Fin k → Fin m,
    iteratedMalliavinGrad k f (fun j ↦ W (h j) ω) idx * ∏ s : Fin k, ⟪h (idx s), v s⟫_ℝ

lemma cylindricalIteratedDeriv_def (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H) (k : ℕ)
    (f : (Fin m → ℝ) → ℝ) :
    cylindricalIteratedDeriv W h k f = fun ω v ↦
      ∑ idx : Fin k → Fin m,
        iteratedMalliavinGrad k f (fun j ↦ W (h j) ω) idx *
          ∏ s : Fin k, ⟪h (idx s), v s⟫_ℝ := by rfl

@[simp, grind =]
lemma cylindricalIteratedDeriv_apply (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H) (k : ℕ)
    (f : (Fin m → ℝ) → ℝ) (ω : Ω) (v : Fin k → H) :
    cylindricalIteratedDeriv W h k f ω v =
      ∑ idx : Fin k → Fin m,
        iteratedMalliavinGrad k f (fun j ↦ W (h j) ω) idx *
          ∏ s : Fin k, ⟪h (idx s), v s⟫_ℝ := by rfl

/-- Order-one `cylindricalIteratedDeriv` evaluates the inner product against
`cylindricalMalliavinGrad`. -/
theorem cylindricalIteratedDeriv_one (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H)
    (f : (Fin m → ℝ) → ℝ) (ω : Ω) (v : Fin 1 → H) :
    cylindricalIteratedDeriv W h 1 f ω v = ⟪cylindricalMalliavinGrad W h f ω, v 0⟫_ℝ := by
  simp only [cylindricalIteratedDeriv_apply, cylindricalMalliavinGrad_apply, sum_inner,
    real_inner_smul_left, Fin.prod_univ_one, iteratedMalliavinGrad_one, malliavinGrad_apply]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)) _ _ fun _ ↦ rfl

/-- Cylindrical Skorohod divergence
$\delta(u)(\omega) = \sum_{r=0}^{m-1} \bigl(W(h_r)(\omega)\,u_r(W(h)(\omega))
- \partial_r u_r(W(h)(\omega))\bigr)$ along an orthonormal family $h : \mathrm{Fin}\, m \to H$. -/
def cylindricalSkorokhodDiv (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H)
    (u : Fin m → (Fin m → ℝ) → ℝ) (ω : Ω) : ℝ :=
  classicalSkorokhodDiv (fun z r ↦ u r z) (fun j ↦ W (h j) ω)

lemma cylindricalSkorokhodDiv_def (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H)
    (u : Fin m → (Fin m → ℝ) → ℝ) :
    cylindricalSkorokhodDiv W h u =
      fun ω ↦ classicalSkorokhodDiv (fun z r ↦ u r z) (fun j ↦ W (h j) ω) := by rfl

@[simp, grind =]
lemma cylindricalSkorokhodDiv_apply (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (h : Fin m → H)
    (u : Fin m → (Fin m → ℝ) → ℝ) (ω : Ω) :
    cylindricalSkorokhodDiv W h u ω =
      classicalSkorokhodDiv (fun z r ↦ u r z) (fun j ↦ W (h j) ω) := by rfl

/-- Orthonormal inner product expansion for `cylindricalMalliavinGrad` against a finite $h$-span
vector field. -/
theorem inner_cylindricalMalliavinGrad_sum_smul (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} {h : Fin m → H}
    (hortho : Orthonormal ℝ h) (f : (Fin m → ℝ) → ℝ) (c : Fin m → ℝ) (ω : Ω) :
    ⟪cylindricalMalliavinGrad W h f ω, ∑ r : Fin m, c r • h r⟫_ℝ =
      ∑ r : Fin m, coordPartial r f (fun j ↦ W (h j) ω) * c r := by
  have hite := orthonormal_iff_ite.mp hortho
  simp only [cylindricalMalliavinGrad_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, hite]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp; ring

/-- Parseval identity for the Hilbert norm of `cylindricalMalliavinGrad` along an orthonormal
family `h : Fin m → H`. -/
theorem norm_cylindricalMalliavinGrad_sq (W : H →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} {h : Fin m → H}
    (hortho : Orthonormal ℝ h) (f : (Fin m → ℝ) → ℝ) (ω : Ω) :
    ‖cylindricalMalliavinGrad W h f ω‖ ^ 2 = malliavinGradSq f (fun j ↦ W (h j) ω) := by
  rw [← real_inner_self_eq_norm_sq]
  nth_rw 2 [cylindricalMalliavinGrad_apply]
  rw [inner_cylindricalMalliavinGrad_sum_smul W hortho, malliavinGradSq_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

/-- Transfer of expectation from $(\Omega, P)$ to standard Gaussian space $\gamma^{\mathrm{Fin}\,m}$
for cylindrical observables along a joint standard Gaussian tuple. -/
theorem IsIsonormalProcess.integral_cylindricalObservable [MeasurableSpace Ω] {P : Measure Ω}
    {W : H →ₗ[ℝ] (Ω → ℝ)} (_hW : IsIsonormalProcess W P) {m : ℕ} {h : Fin m → H}
    (hjoint : HasLaw (fun ω (r : Fin m) ↦ W (h r) ω) γ^[Fin m] P)
    {f : (Fin m → ℝ) → ℝ} (hf : AEStronglyMeasurable f γ^[Fin m]) :
    ∫ ω, cylindricalObservable W h f ω ∂P = ∫ z, f z ∂γ^[Fin m] := by
  rw [← hjoint.map_eq, integral_map hjoint.aemeasurable (hjoint.map_eq.symm ▸ hf)]
  rfl

/-- **Hilbert-Space Cylindrical Malliavin Integration by Parts**: for an isonormal Gaussian process
`W` and an orthonormal tuple `h : Fin m → H` with standard Gaussian joint law `γ^[Fin m]`, the
Hilbert-space Malliavin gradient `cylindricalMalliavinGrad` is dual in $L^2(P; H)$ to
`cylindricalSkorokhodDiv`. -/
theorem IsIsonormalProcess.integral_inner_cylindricalMalliavinGrad_eq_skorokhod
    [MeasurableSpace Ω] {P : Measure Ω} {W : H →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    {m : ℕ} {h : Fin m → H} (hortho : Orthonormal ℝ h)
    (hjoint : HasLaw (fun ω (r : Fin m) ↦ W (h r) ω) γ^[Fin m] P)
    {f : (Fin m → ℝ) → ℝ} (hf : IsAdmissibleObservable f)
    {u : Fin m → (Fin m → ℝ) → ℝ} (hu : ∀ r, IsAdmissibleObservable (u r)) :
    ∫ ω, ⟪cylindricalMalliavinGrad W h f ω,
        ∑ r : Fin m, u r (fun j ↦ W (h j) ω) • h r⟫_ℝ ∂P =
      ∫ ω, cylindricalObservable W h f ω * cylindricalSkorokhodDiv W h u ω ∂P := by
  have hlhs_pt : (fun ω ↦ ⟪cylindricalMalliavinGrad W h f ω,
      ∑ r : Fin m, u r (fun j ↦ W (h j) ω) • h r⟫_ℝ) =
      cylindricalObservable W h (fun z ↦ ∑ r : Fin m, coordPartial r f z * u r z) :=
    funext fun ω ↦ inner_cylindricalMalliavinGrad_sum_smul W hortho f
      (fun r ↦ u r (fun j ↦ W (h j) ω)) ω
  have hcont_lhs : Continuous (fun z : Fin m → ℝ ↦ ∑ r : Fin m, coordPartial r f z * u r z) :=
    (ContDiff.sum fun r _ ↦
      (hf.coordPartial_contDiff_and_poly r).1.mul (hu r).contDiff).continuous
  have hcont_rhs :
      Continuous (fun z : Fin m → ℝ ↦ f z * classicalSkorokhodDiv (fun y r ↦ u r y) z) :=
    hf.contDiff.continuous.mul (continuous_classicalSkorokhodDiv hu)
  rw [hlhs_pt, IsIsonormalProcess.integral_cylindricalObservable hW hjoint
      hcont_lhs.aestronglyMeasurable,
    show (fun ω ↦ cylindricalObservable W h f ω * cylindricalSkorokhodDiv W h u ω) =
      cylindricalObservable W h (fun z ↦ f z * classicalSkorokhodDiv (fun y r ↦ u r y) z) from rfl,
    IsIsonormalProcess.integral_cylindricalObservable hW hjoint hcont_rhs.aestronglyMeasurable,
    integral_finsetSum Finset.univ (f := fun r z ↦ coordPartial r f z * u r z) (fun r _ ↦
      (hf.memLp_coordPartial_two_pi_gaussianReal r).integrable_mul
        (hu r).memLp_two_pi_gaussianReal),
    sum_integral_coordPartial_mul_eq_integral_mul_classicalSkorokhodDiv hf hu]

end CylindricalMalliavin

/-! ### Section 2: Watanabe–Sobolev spaces, OU commutation, and Brownian Clark–Ocone -/

section WatanabeSobolevAndClarkOcone

/-- Inductive distributional Watanabe–Sobolev membership $F \in \mathbb{D}^{k, p}(\gamma^\iota)$
built on the weak integration-by-parts Malliavin derivative `malliavinDeriv` on
$L^2(\gamma^\iota)$. -/
def InWatanabeSobolev {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ℕ → ℝ≥0∞ → Lp ℝ 2 γ^[ι] → Prop
  | 0, p, F => MemLp F p γ^[ι]
  | k + 1, p, F =>
      MemLp F p γ^[ι] ∧ InMalliavinSobolev F ∧ ∀ i : ι, InWatanabeSobolev k p (malliavinDeriv F i)

@[simp, grind =]
lemma inWatanabeSobolev_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ≥0∞) (F : Lp ℝ 2 γ^[ι]) :
    InWatanabeSobolev 0 p F ↔ MemLp F p γ^[ι] := Iff.rfl

@[grind =]
lemma inWatanabeSobolev_succ_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (p : ℝ≥0∞) (F : Lp ℝ 2 γ^[ι]) :
    InWatanabeSobolev (k + 1) p F ↔
      MemLp F p γ^[ι] ∧ InMalliavinSobolev F ∧
        ∀ i : ι, InWatanabeSobolev k p (malliavinDeriv F i) := Iff.rfl

/-- Smooth distributional Watanabe–Sobolev intersection space
$\mathbb{D}^\infty(\gamma^\iota) =
\bigcap_{k \ge 0,\, 1 \le p < \infty} \mathbb{D}^{k, p}(\gamma^\iota)$. -/
def InWatanabeSmooth {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Lp ℝ 2 γ^[ι]) : Prop :=
  ∀ (k : ℕ) (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → InWatanabeSobolev k p F

lemma inWatanabeSmooth_def {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Lp ℝ 2 γ^[ι]) :
    InWatanabeSmooth F = ∀ (k : ℕ) (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → InWatanabeSobolev k p F := by rfl

@[grind =]
lemma inWatanabeSmooth_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Lp ℝ 2 γ^[ι]} :
    InWatanabeSmooth F ↔ ∀ (k : ℕ) (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → InWatanabeSobolev k p F :=
  Iff.rfl

/-- Zero belongs to `InWatanabeSobolev k p` for all $k$ and $p$. -/
theorem inWatanabeSobolev_zero_elem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (p : ℝ≥0∞) : InWatanabeSobolev k p (0 : Lp ℝ 2 γ^[ι]) := by
  induction k with
  | zero => exact (MemLp.zero (p := p)).ae_eq (Lp.coeFn_zero ℝ 2 γ^[ι]).symm
  | succ k ih =>
    refine ⟨(MemLp.zero (p := p)).ae_eq (Lp.coeFn_zero ℝ 2 γ^[ι]).symm,
      ⟨0, HasMalliavinDerivative.zero⟩, fun i ↦ ?_⟩
    rw [HasMalliavinDerivative.zero.malliavinDeriv_eq, Pi.zero_apply]
    exact ih

/-- Every constant in $L^2(\gamma^\iota)$ belongs to `InWatanabeSmooth`. -/
theorem inWatanabeSmooth_const {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) :
    InWatanabeSmooth (Lp.const 2 γ^[ι] c) := by
  intro k p _ _
  cases k with
  | zero =>
    exact (memLp_const c).ae_eq (Lp.coeFn_const 2 γ^[ι] c).symm
  | succ k =>
    refine ⟨(memLp_const c).ae_eq (Lp.coeFn_const 2 γ^[ι] c).symm,
      ⟨0, HasMalliavinDerivative.const c⟩, fun i ↦ ?_⟩
    rw [(HasMalliavinDerivative.const c).malliavinDeriv_eq, Pi.zero_apply]
    exact inWatanabeSobolev_zero_elem k p

/-- Every linear coordinate evaluation $x \mapsto x_i$ on $\gamma^\iota$ belongs to
`InWatanabeSmooth`. -/
theorem inWatanabeSmooth_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    InWatanabeSmooth ((isAdmissibleObservable_eval i).memLp_two_pi_gaussianReal.toLp
      (fun x : ι → ℝ ↦ x i)) := by
  let h_adm := isAdmissibleObservable_eval (ι := ι) i
  have heval : HasLaw (fun x : ι → ℝ ↦ x i) (gaussianReal (0 : ℝ) (1 : ℝ≥0)) γ^[ι] :=
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)) i).map_eq⟩
  intro k p hp1 hp_top
  have hmem : MemLp (h_adm.memLp_two_pi_gaussianReal.toLp (fun x : ι → ℝ ↦ x i)) p γ^[ι] :=
    (heval.memLp (memLp_id_gaussianReal' p hp_top)).ae_eq
      h_adm.memLp_two_pi_gaussianReal.coeFn_toLp.symm
  cases k with
  | zero => exact hmem
  | succ k =>
    refine ⟨hmem, ⟨_, h_adm.hasMalliavinDerivative_toLp⟩, fun j ↦ ?_⟩
    have hderiv_eq :
        malliavinDeriv (h_adm.memLp_two_pi_gaussianReal.toLp (fun x : ι → ℝ ↦ x i)) j =
          Lp.const 2 γ^[ι] (if i = j then 1 else 0) := by
      rw [h_adm.hasMalliavinDerivative_toLp.malliavinDeriv_eq]
      apply Lp.ext
      filter_upwards [(h_adm.memLp_coordPartial_two_pi_gaussianReal j).coeFn_toLp,
        Lp.coeFn_const 2 γ^[ι] (if i = j then (1 : ℝ) else 0)] with x hx hc
      exact (hx.trans (by rw [coordPartial_eval]; rfl)).trans hc.symm
    rw [hderiv_eq]
    exact inWatanabeSmooth_const (if i = j then 1 else 0) k p hp1 hp_top

/-- Ornstein–Uhlenbeck smoothing preserves $\mathbb{D}^{1, 2}(\gamma^\iota)$. -/
theorem inMalliavinSobolev_spectralOUSemigroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ≥0) {F : Lp ℝ 2 γ^[ι]} (hF : InMalliavinSobolev F) :
    InMalliavinSobolev (spectralOUSemigroup ι t F) := by
  rw [inMalliavinSobolev_iff_summable] at hF ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun a ↦ ?_) hF
  rw [gaussianHermitePiBasis_repr_spectralOUSemigroup, norm_mul, mul_pow,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (-(multiIndexDeg a : ℝ) * (t : ℝ)) ^ 2 ≤ 1 := by
    have hle : -(multiIndexDeg a : ℝ) * (t : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) t.2
    nlinarith [Real.exp_le_one_iff.mpr hle, Real.exp_pos (-(multiIndexDeg a : ℝ) * (t : ℝ))]
  calc (∑ i : ι, (a i : ℝ)) * (Real.exp (-(multiIndexDeg a : ℝ) * (t : ℝ)) ^ 2 *
        ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2)
      ≤ (∑ i : ι, (a i : ℝ)) * (1 * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hexp (sq_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    _ = (∑ i : ι, (a i : ℝ)) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2 := by ring

/-- **Malliavin–Ornstein–Uhlenbeck Intertwining Relation**:
$D_i (P_t F) = e^{-t} P_t (D_i F)$ in $L^2(\gamma^\iota)$ for every $F \in \mathbb{D}^{1, 2}$
and $t \ge 0$. -/
theorem malliavinDeriv_spectralOUSemigroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ≥0) {F : Lp ℝ 2 γ^[ι]} (hF : InMalliavinSobolev F) (i : ι) :
    malliavinDeriv (spectralOUSemigroup ι t F) i =
      Real.exp (-(t : ℝ)) • spectralOUSemigroup ι t (malliavinDeriv F i) := by
  have hOU : InMalliavinSobolev (spectralOUSemigroup ι t F) :=
    inMalliavinSobolev_spectralOUSemigroup t hF
  apply (TauCeti.gaussianHermitePiBasis ℝ ι).repr.injective
  ext b
  have hlhs := hOU.hasMalliavinDerivative.gaussianHermitePiBasis_repr_eq i b
  rw [gaussianHermitePiBasis_repr_spectralOUSemigroup, multiIndexDeg_update_succ] at hlhs
  have hexp : Real.exp (-(↑(multiIndexDeg b + 1) : ℝ) * (t : ℝ)) =
      Real.exp (-(t : ℝ)) * Real.exp (-(multiIndexDeg b : ℝ) * (t : ℝ)) := by
    push_cast; rw [← Real.exp_add]; congr 1; ring
  rw [hlhs, hexp, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    gaussianHermitePiBasis_repr_spectralOUSemigroup,
    hF.hasMalliavinDerivative.gaussianHermitePiBasis_repr_eq i b]
  ring

/-- **Continuous-Time Brownian Clark–Ocone Representation via Itô–Skorohod Duality**
(Clark 1970; Ocone 1984): if $F \in L^2(\mathcal{F}_T, P)$ and a predictable process
$Z \in \mathrm{BrownianIntegrable}(\mathcal{F}, P)$ satisfies the Itô–Skorohod pairing
$\mathbb{E}\bigl[(F - \mathbb{E}[F]) \int_0^T u_s\,\mathrm{d}W_s\bigr] =
\int_{[0, T] \times \Omega} Z_s(\omega)\,u_s(\omega)\,\mathrm{d}(\mathrm{Leb} \otimes P)$ against
every $u \in \mathrm{BrownianIntegrable}(\mathcal{F}, P)$, then $Z$ coincides almost everywhere on
$[0, T] \times \Omega$ with `hW.martingaleReprIntegrand T F` and represents $F$ and all conditional
expectations $\mathbb{E}[F \mid \mathcal{F}_t]$ ($t \le T$). -/
theorem clark_ocone_of_ito_duality {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {F : Ω → ℝ} (hFm : StronglyMeasurable[ℱ T] F) (hF2 : MemLp F 2 P)
    {Z : ℝ≥0 → Ω → ℝ} (hZ : BrownianIntegrable ℱ P Z)
    (hdual : ∀ u : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P u →
      ∫ ω, (F ω - ∫ ω', F ω' ∂P) * hW.itoIntegral u T ω ∂P =
        ∫ q, Z q.1 q.2 * u q.1 q.2 ∂((timeMeasure T).prod P)) :
    Function.uncurry Z =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (hW.martingaleReprIntegrand T F) ∧
      (F =ᵐ[P] fun ω ↦ (∫ ω', F ω' ∂P) + hW.itoIntegral Z T ω) ∧
      ∀ ⦃t : ℝ≥0⦄, t ≤ T →
        P[F | ℱ t] =ᵐ[P] fun ω ↦ (∫ ω', F ω' ∂P) + hW.itoIntegral Z t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  set M := hW.martingaleReprIntegrand T F
  have hM_bi : BrownianIntegrable ℱ P M := hW.brownianIntegrable_martingaleReprIntegrand T F
  have hM_repr : F =ᵐ[P] fun ω ↦ (∫ ω', F ω' ∂P) + hW.itoIntegral M T ω :=
    hW.martingaleReprIntegrand_ae_eq hc hmeas hnat hFm hF2
  set D := Z - M
  have hD_bi : BrownianIntegrable ℱ P D :=
    ⟨hZ.isStronglyPredictable.sub hM_bi.isStronglyPredictable,
      fun S ↦ (hZ.memLp S).sub (hM_bi.memLp S)⟩
  have hM_dual : ∀ u : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P u →
      ∫ ω, (F ω - ∫ ω', F ω' ∂P) * hW.itoIntegral u T ω ∂P =
        ∫ q, M q.1 q.2 * u q.1 q.2 ∂((timeMeasure T).prod P) := by
    intro u hu
    have hmul_ae : (fun ω ↦ (F ω - ∫ ω', F ω' ∂P) * hW.itoIntegral u T ω) =ᵐ[P]
        fun ω ↦ hW.itoIntegral M T ω * hW.itoIntegral u T ω := by
      filter_upwards [hM_repr] with ω hω
      change F ω = (∫ ω', F ω' ∂P) + hW.itoIntegral M T ω at hω
      rw [hω]; ring
    rw [integral_congr_ae hmul_ae, hW.integral_mul_itoIntegral hc hM_bi hu T]
  have hID_sq_zero : ∫ ω, (hW.itoIntegral D T ω) ^ 2 ∂P = 0 := by
    have h1 : ∫ ω, (F ω - ∫ ω', F ω' ∂P) * hW.itoIntegral D T ω ∂P =
        ∫ ω, hW.itoIntegral Z T ω * hW.itoIntegral D T ω ∂P :=
      (hdual D hD_bi).trans (hW.integral_mul_itoIntegral hc hZ hD_bi T).symm
    have h2 : ∫ ω, (F ω - ∫ ω', F ω' ∂P) * hW.itoIntegral D T ω ∂P =
        ∫ ω, hW.itoIntegral M T ω * hW.itoIntegral D T ω ∂P :=
      (hM_dual D hD_bi).trans (hW.integral_mul_itoIntegral hc hM_bi hD_bi T).symm
    have hIZ_int : Integrable (fun ω ↦ hW.itoIntegral Z T ω * hW.itoIntegral D T ω) P :=
      (hW.memLp_itoIntegral hc hZ T).integrable_mul (hW.memLp_itoIntegral hc hD_bi T)
    have hIM_int : Integrable (fun ω ↦ hW.itoIntegral M T ω * hW.itoIntegral D T ω) P :=
      (hW.memLp_itoIntegral hc hM_bi T).integrable_mul (hW.memLp_itoIntegral hc hD_bi T)
    have hdiff : ∫ ω, (hW.itoIntegral Z T ω * hW.itoIntegral D T ω -
        hW.itoIntegral M T ω * hW.itoIntegral D T ω) ∂P = 0 := by
      rw [integral_sub hIZ_int hIM_int]; linarith
    have hae_eq : (fun ω ↦ (hW.itoIntegral D T ω) ^ 2) =ᵐ[P]
        fun ω ↦ hW.itoIntegral Z T ω * hW.itoIntegral D T ω -
          hW.itoIntegral M T ω * hW.itoIntegral D T ω := by
      filter_upwards [(hW.itoIntegral_sub_indist hc hZ hM_bi).ae_eq_eval T] with ω hsub
      simp only [Pi.sub_apply] at hsub
      rw [hsub]; ring
    exact (integral_congr_ae hae_eq).trans hdiff
  have hID_ae0 : (fun ω ↦ (hW.itoIntegral D T ω) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (hW.memLp_itoIntegral hc hD_bi T).integrable_sq).mp hID_sq_zero
  have hIZM : hW.itoIntegral Z T =ᵐ[P] hW.itoIntegral M T := by
    filter_upwards [hID_ae0, (hW.itoIntegral_sub_indist hc hZ hM_bi).ae_eq_eval T] with ω h0 hsub
    have hd0 : hW.itoIntegral D T ω = 0 := sq_eq_zero_iff.mp h0
    simp only [Pi.sub_apply] at hsub
    linarith
  have hZM_ae : Function.uncurry Z =ᵐ[(timeMeasure T).prod P] Function.uncurry M :=
    hW.brownianIntegrable_ae_eq_of_itoIntegral_ae_eq hc hZ hM_bi hIZM
  have hZ_repr : F =ᵐ[P] fun ω ↦ (∫ ω', F ω' ∂P) + hW.itoIntegral Z T ω := by
    filter_upwards [hM_repr, hIZM] with ω h1 h2
    exact h1.trans (congrArg ((∫ ω', F ω' ∂P) + ·) h2.symm)
  exact ⟨hZM_ae, hZ_repr,
    fun _ ht ↦ hW.condExp_ae_eq_integral_add_itoIntegral_of_repr hc hZ hZ_repr ht⟩

end WatanabeSobolevAndClarkOcone

/-! ### Section 3: Hilbert-space Malliavin covariance matrix and multivariate inversion -/

section HilbertMalliavinMatrix

/-- Abstract Hilbert-space Malliavin covariance (Gram) matrix
$(\Gamma_F(\omega))_{j, k} = \langle D(F_j)(\omega), D(F_k)(\omega) \rangle_H$
for an $\mathbb{R}^\kappa$-valued random vector $F : \Omega \to \kappa \to \mathbb{R}$ under an
$H$-valued Malliavin derivative $D : (\Omega \to \mathbb{R}) \to \Omega \to H$. -/
def hilbertMalliavinMatrix {Ω H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : (Ω → ℝ) → Ω → H) (F : Ω → κ → ℝ) (ω : Ω) : Matrix κ κ ℝ :=
  Matrix.of fun j k ↦ ⟪D (fun ω' ↦ F ω' j) ω, D (fun ω' ↦ F ω' k) ω⟫_ℝ

lemma hilbertMalliavinMatrix_def {Ω H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : (Ω → ℝ) → Ω → H) (F : Ω → κ → ℝ) (ω : Ω) :
    hilbertMalliavinMatrix D F ω =
      Matrix.of fun j k ↦ ⟪D (fun ω' ↦ F ω' j) ω, D (fun ω' ↦ F ω' k) ω⟫_ℝ := by rfl

@[simp, grind =]
lemma hilbertMalliavinMatrix_apply {Ω H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : (Ω → ℝ) → Ω → H) (F : Ω → κ → ℝ) (ω : Ω) (j k : κ) :
    hilbertMalliavinMatrix D F ω j k =
      ⟪D (fun ω' ↦ F ω' j) ω, D (fun ω' ↦ F ω' k) ω⟫_ℝ := by rfl

@[simp]
theorem transpose_hilbertMalliavinMatrix {Ω H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (D : (Ω → ℝ) → Ω → H) (F : Ω → κ → ℝ) (ω : Ω) :
    (hilbertMalliavinMatrix D F ω).transpose = hilbertMalliavinMatrix D F ω := by
  ext j k
  simp [hilbertMalliavinMatrix_apply, real_inner_comm]

theorem isSymm_hilbertMalliavinMatrix {Ω H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (D : (Ω → ℝ) → Ω → H) (F : Ω → κ → ℝ) (ω : Ω) :
    (hilbertMalliavinMatrix D F ω).IsSymm :=
  transpose_hilbertMalliavinMatrix D F ω

/-- Quadratic form identity $\xi^{\mathsf{T}} \Gamma_F(\omega)\,\xi =
\bigl\Vert \sum_{j \in \kappa} \xi_j\,D(F_j)(\omega)\bigr\Vert_H^2$. -/
theorem star_dotProduct_hilbertMalliavinMatrix_mulVec {Ω H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Fintype κ] (D : (Ω → ℝ) → Ω → H) (F : Ω → κ → ℝ) (ω : Ω)
    (ξ : κ → ℝ) :
    star ξ ⬝ᵥ (hilbertMalliavinMatrix D F ω).mulVec ξ =
      ‖∑ j : κ, ξ j • D (fun ω' ↦ F ω' j) ω‖ ^ 2 := by
  rw [show hilbertMalliavinMatrix D F ω =
      Matrix.gram ℝ (fun j : κ ↦ D (fun ω' ↦ F ω' j) ω) by
    ext j k; simp [hilbertMalliavinMatrix_apply, Matrix.gram_apply],
    Matrix.star_dotProduct_gram_mulVec, real_inner_self_eq_norm_sq]

/-- Positive semidefiniteness of `hilbertMalliavinMatrix`. -/
theorem posSemidef_hilbertMalliavinMatrix {Ω H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (D : (Ω → ℝ) → Ω → H) (F : Ω → κ → ℝ) (ω : Ω) :
    (hilbertMalliavinMatrix D F ω).PosSemidef := by
  rw [show hilbertMalliavinMatrix D F ω =
      Matrix.gram ℝ (fun j : κ ↦ D (fun ω' ↦ F ω' j) ω) by
    ext j k; simp [hilbertMalliavinMatrix_apply, Matrix.gram_apply]]
  exact Matrix.posSemidef_gram ℝ _

/-- Nonnegativity of the determinant of `hilbertMalliavinMatrix`. -/
theorem det_hilbertMalliavinMatrix_nonneg {Ω H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Fintype κ] [DecidableEq κ]
    (D : (Ω → ℝ) → Ω → H) (F : Ω → κ → ℝ) (ω : Ω) :
    0 ≤ (hilbertMalliavinMatrix D F ω).det :=
  (posSemidef_hilbertMalliavinMatrix D F ω).det_nonneg

/-- `hilbertMalliavinMatrix D F ω` is positive definite if and only if the Hilbert gradients
$(D(F_j)(\omega))_{j \in \kappa}$ are linearly independent over $\mathbb{R}$. -/
theorem posDef_hilbertMalliavinMatrix_iff_linearIndependent {Ω H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Finite κ] (D : (Ω → ℝ) → Ω → H) (F : Ω → κ → ℝ) (ω : Ω) :
    (hilbertMalliavinMatrix D F ω).PosDef ↔
      LinearIndependent ℝ (fun j : κ ↦ D (fun ω' ↦ F ω' j) ω) := by
  cases nonempty_fintype κ
  rw [show hilbertMalliavinMatrix D F ω =
      Matrix.gram ℝ (fun j : κ ↦ D (fun ω' ↦ F ω' j) ω) by
    ext j k; simp [hilbertMalliavinMatrix_apply, Matrix.gram_apply],
    Matrix.posDef_gram_iff_linearIndependent]

/-- Distributional Malliavin Gram matrix on $\gamma^\iota$ built from the weak $L^2$ derivatives
`malliavinDeriv (F j) i`. -/
def malliavinGramMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : κ → Lp ℝ 2 γ^[ι]) (x : ι → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun j k ↦ ∑ i : ι, malliavinDeriv (F j) i x * malliavinDeriv (F k) i x

lemma malliavinGramMatrix_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : κ → Lp ℝ 2 γ^[ι]) (x : ι → ℝ) :
    malliavinGramMatrix F x =
      Matrix.of fun j k ↦ ∑ i : ι, malliavinDeriv (F j) i x * malliavinDeriv (F k) i x := by rfl

@[simp, grind =]
lemma malliavinGramMatrix_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : κ → Lp ℝ 2 γ^[ι]) (x : ι → ℝ) (j k : κ) :
    malliavinGramMatrix F x j k =
      ∑ i : ι, malliavinDeriv (F j) i x * malliavinDeriv (F k) i x := by rfl

/-- Positive semidefiniteness of `malliavinGramMatrix`. -/
theorem posSemidef_malliavinGramMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : κ → Lp ℝ 2 γ^[ι]) (x : ι → ℝ) : (malliavinGramMatrix F x).PosSemidef := by
  rw [show malliavinGramMatrix F x = Matrix.gram ℝ (fun j : κ ↦
      WithLp.toLp 2 fun i : ι ↦ malliavinDeriv (F j) i x) by
    ext j k
    simp [malliavinGramMatrix_apply, Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, mul_comm]]
  exact Matrix.posSemidef_gram ℝ _

/-- For smooth admissible observables, `malliavinGramMatrix` agrees $\gamma^\iota$-almost
everywhere with the classical `malliavinMatrix`. -/
theorem malliavinGramMatrix_ae_eq_malliavinMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ] {F : (ι → ℝ) → κ → ℝ} (hF : ∀ j, IsAdmissibleObservable (fun x ↦ F x j)) :
    (fun x ↦ malliavinGramMatrix
        (fun j ↦ (hF j).memLp_two_pi_gaussianReal.toLp (fun x ↦ F x j)) x)
      =ᵐ[γ^[ι]] malliavinMatrix F := by
  cases nonempty_fintype κ
  have hcoord : ∀ (j : κ) (i : ι),
      (malliavinDeriv ((hF j).memLp_two_pi_gaussianReal.toLp (fun x ↦ F x j)) i : (ι → ℝ) → ℝ)
        =ᵐ[γ^[ι]] coordPartial i (fun x ↦ F x j) := fun j i ↦ by
    rw [(hF j).hasMalliavinDerivative_toLp.malliavinDeriv_eq]
    exact ((hF j).memLp_coordPartial_two_pi_gaussianReal i).coeFn_toLp
  have hall : ∀ᵐ x ∂γ^[ι], ∀ (j : κ) (i : ι),
      malliavinDeriv ((hF j).memLp_two_pi_gaussianReal.toLp (fun y ↦ F y j)) i x =
        coordPartial i (fun y ↦ F y j) x :=
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun i ↦ hcoord j i
  filter_upwards [hall] with x hx
  ext j k
  simp [malliavinGramMatrix_apply, malliavinMatrix_apply, hx]

/-- Malliavin non-degeneracy of a random vector $F : \kappa \to L^2(\gamma^\iota)$: almost-sure
positivity of $\det \Gamma_F$ together with $L^p(\gamma^\iota)$ integrability of
$(\det \Gamma_F)^{-1}$ for all $1 \le p < \infty$. -/
def HasNondegenerateMalliavinGram {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (F : κ → Lp ℝ 2 γ^[ι]) : Prop :=
  (∀ᵐ x ∂γ^[ι], 0 < (malliavinGramMatrix F x).det) ∧
    ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → MemLp (fun x ↦ ((malliavinGramMatrix F x).det)⁻¹) p γ^[ι]

lemma hasNondegenerateMalliavinGram_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (F : κ → Lp ℝ 2 γ^[ι]) :
    HasNondegenerateMalliavinGram F =
      ((∀ᵐ x ∂γ^[ι], 0 < (malliavinGramMatrix F x).det) ∧
        ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
          MemLp (fun x ↦ ((malliavinGramMatrix F x).det)⁻¹) p γ^[ι]) :=
  by rfl

@[grind =]
lemma hasNondegenerateMalliavinGram_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {F : κ → Lp ℝ 2 γ^[ι]} :
    HasNondegenerateMalliavinGram F ↔
      (∀ᵐ x ∂γ^[ι], 0 < (malliavinGramMatrix F x).det) ∧
        ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
          MemLp (fun x ↦ ((malliavinGramMatrix F x).det)⁻¹) p γ^[ι] :=
  Iff.rfl

/-- **Multivariate Malliavin Directional Chain-Rule Inversion** (Nualart 2006, Lemma 2.1.5):
whenever `(malliavinMatrix F x).PosDef`, every partial derivative $\partial_j \varphi(F(x))$ of a
differentiable test function $\varphi : (\kappa \to \mathbb{R}) \to \mathbb{R}$ is recovered from
the Malliavin derivatives $\partial_i (\varphi \circ F)(x)$ via $(\Gamma_F(x))^{-1}$. -/
theorem coordPartial_comp_eq_sum_malliavinMatrix_inv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {F : (ι → ℝ) → κ → ℝ} {x : ι → ℝ}
    (hF : ∀ k : κ, DifferentiableAt ℝ (fun y ↦ F y k) x)
    (hpos : (malliavinMatrix F x).PosDef)
    {φ : (κ → ℝ) → ℝ} (hφ : DifferentiableAt ℝ φ (F x)) (j : κ) :
    coordPartial j φ (F x) =
      ∑ i : ι, coordPartial i (fun y ↦ φ (F y)) x *
        ∑ k : κ, (malliavinMatrix F x)⁻¹ k j * coordPartial i (fun z ↦ F z k) x := by
  have hF_vec : DifferentiableAt ℝ F x := differentiableAt_pi.mpr hF
  have hchain : ∀ i : ι, coordPartial i (fun y ↦ φ (F y)) x =
      ∑ m : κ, coordPartial m φ (F x) * coordPartial i (fun z ↦ F z m) x := by
    intro i
    change lineDeriv ℝ (φ ∘ F) x (Pi.single i 1) = _
    rw [(hφ.comp x hF_vec).lineDeriv_eq_fderiv, fderiv_comp x hφ hF_vec,
      ContinuousLinearMap.comp_apply]
    have hvec_eq : fderiv ℝ F x (Pi.single i 1) =
        ∑ m : κ, coordPartial i (fun z ↦ F z m) x • Pi.single m (1 : ℝ) := by
      ext m
      rw [Finset.sum_apply, Finset.sum_eq_single m
        (fun b _ hb ↦ by simp [Pi.single_eq_of_ne (Ne.symm hb)])
        (fun hm ↦ False.elim (hm (mem_univ m)))]
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        coordPartial_apply, (hF m).lineDeriv_eq_fderiv]
      rw [fderiv_pi hF]; rfl
    rw [hvec_eq, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm, coordPartial_apply m φ (F x), hφ.lineDeriv_eq_fderiv]
  have hdet_unit : IsUnit (malliavinMatrix F x).det := isUnit_iff_ne_zero.mpr hpos.det_pos.ne'
  have hmul_inv : malliavinMatrix F x * (malliavinMatrix F x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (malliavinMatrix F x) hdet_unit
  have hstep1 : ∀ m : κ,
      coordPartial m φ (F x) * (malliavinMatrix F x * (malliavinMatrix F x)⁻¹) m j =
        ∑ i : ι, (coordPartial m φ (F x) * coordPartial i (fun z ↦ F z m) x) *
          ∑ k : κ, (malliavinMatrix F x)⁻¹ k j * coordPartial i (fun z ↦ F z k) x := by
    intro m
    rw [Matrix.mul_apply, Finset.mul_sum]
    simp_rw [malliavinMatrix_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  calc coordPartial j φ (F x)
      = ∑ m : κ, coordPartial m φ (F x) * (1 : Matrix κ κ ℝ) m j := by simp [Matrix.one_apply]
    _ = ∑ m : κ, coordPartial m φ (F x) *
          (malliavinMatrix F x * (malliavinMatrix F x)⁻¹) m j := by rw [hmul_inv]
    _ = ∑ m : κ, ∑ i : ι, (coordPartial m φ (F x) * coordPartial i (fun z ↦ F z m) x) *
          ∑ k : κ, (malliavinMatrix F x)⁻¹ k j * coordPartial i (fun z ↦ F z k) x :=
        Finset.sum_congr rfl fun m _ ↦ hstep1 m
    _ = ∑ i : ι, (∑ m : κ, coordPartial m φ (F x) * coordPartial i (fun z ↦ F z m) x) *
          ∑ k : κ, (malliavinMatrix F x)⁻¹ k j * coordPartial i (fun z ↦ F z k) x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ i : ι, coordPartial i (fun y ↦ φ (F y)) x *
          ∑ k : κ, (malliavinMatrix F x)⁻¹ k j * coordPartial i (fun z ↦ F z k) x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hchain i]

end HilbertMalliavinMatrix

/-! ### Section 4: Base cases, canonical witnesses, and sharpness counterexamples -/

section SmoothDensityCriteria

/-- **Unconditional Zero-Dimensional Base Case ($d = 0$)**: on $\mathbb{R}^0 = (\mathrm{Fin}\,0 \to
\mathbb{R})$, the constant unit density $\rho \equiv 1$ is $C^\infty$ and represents the pushforward
of any probability measure with respect to `volume`. -/
theorem exists_smooth_density_fin_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Ω → Fin 0 → ℝ) :
    ∃ ρ : (Fin 0 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ (∀ y, 0 ≤ ρ y) ∧
      P.map F = (volume : Measure (Fin 0 → ℝ)).withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := by
  refine ⟨fun _ ↦ 1, contDiff_const, fun _ ↦ zero_le_one, ?_⟩
  simp only [ENNReal.ofReal_one]
  have hF : Measurable F := measurable_pi_iff.mpr fun j ↦ Fin.elim0 j
  ext s hs
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨y, hy⟩
  · simp
  · have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun z ↦ by
      rw [Subsingleton.elim z y]; exact hy
    subst hs_univ
    rw [Measure.map_apply hF MeasurableSet.univ, Set.preimage_univ, measure_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_const, one_mul]
    change (1 : ℝ≥0∞) = (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ
    have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ ↦ Set.univ := by ext; simp
    rw [huniv, Measure.pi_pi]; simp

/-- **Canonical Non-Degenerate Gaussian Coordinate Witness**: on $\gamma^{\mathrm{Fin}\,d}$, the
coordinate projections $F_j(x) = x_j$ lie in `InWatanabeSmooth` and satisfy
`HasNondegenerateMalliavinGram` with unit Malliavin determinant a.e. -/
theorem inWatanabeSmooth_coordProj (d : ℕ) :
    let h_adm : ∀ j : Fin d, IsAdmissibleObservable (fun x : Fin d → ℝ ↦ x j) :=
      fun j ↦ isAdmissibleObservable_eval j
    let FLp : Fin d → Lp ℝ 2 γ^[Fin d] :=
      fun j ↦ (h_adm j).memLp_two_pi_gaussianReal.toLp (fun x ↦ x j)
    (∀ j : Fin d, InWatanabeSmooth (FLp j)) ∧ HasNondegenerateMalliavinGram FLp := by
  intro h_adm FLp
  have hmat : ∀ x : Fin d → ℝ, malliavinMatrix (fun (y : Fin d → ℝ) (j : Fin d) ↦ y j) x = 1 := by
    intro x
    ext j k
    rw [malliavinMatrix_apply, Matrix.one_apply]
    simp_rw [coordPartial_eval]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [ite_eq_right hjk]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [Ne.symm hjk]
      · simp [hji]
  have hgram := malliavinGramMatrix_ae_eq_malliavinMatrix h_adm
  have hdet_ae : (fun x ↦ (malliavinGramMatrix FLp x).det) =ᵐ[γ^[Fin d]] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hgram] with x hx
    change malliavinGramMatrix FLp x = malliavinMatrix (fun y j ↦ y j) x at hx
    rw [hx, hmat x, Matrix.det_one]
  refine ⟨fun j ↦ inWatanabeSmooth_eval j, ?_, fun p _ _ ↦ ?_⟩
  · filter_upwards [hdet_ae] with x hx
    change (malliavinGramMatrix FLp x).det = 1 at hx
    rw [hx]; exact zero_lt_one
  · refine (memLp_const (1 : ℝ)).ae_eq ?_
    filter_upwards [hdet_ae] with x hx
    change (malliavinGramMatrix FLp x).det = 1 at hx
    rw [hx, inv_one]

/-- **Sharpness of Malliavin Determinant Positivity**: the smooth diagonal map
$F(x) = (x_0, x_0)$ on $\gamma^{\mathrm{Fin}\,2}$ has components in `InWatanabeSmooth` and
identically zero Malliavin determinant, and its pushforward law is *not* absolutely continuous with
respect to 2D Lebesgue measure. -/
theorem not_absolutelyContinuous_diagonal_pi_gaussianReal :
    let F : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x _ ↦ x 0
    (∀ j : Fin 2, IsAdmissibleObservable (fun x ↦ F x j)) ∧
      (∀ x : Fin 2 → ℝ, (malliavinMatrix F x).det = 0) ∧
      ¬ (γ^[Fin 2].map F ≪ (volume : Measure (Fin 2 → ℝ))) := by
  intro F
  refine ⟨fun _ ↦ isAdmissibleObservable_eval 0, fun x ↦ ?_, fun hac ↦ ?_⟩
  · rw [Matrix.det_fin_two]
    dsimp [malliavinMatrix_apply, F]
    ring
  · let D : Set (Fin 2 → ℝ) := {y | y 0 = y 1}
    have hD_meas : MeasurableSet D :=
      measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)
    have hD_vol : (volume : Measure (Fin 2 → ℝ)) D = 0 := by
      let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
      have hmap : (volume : Measure (Fin 2 → ℝ)).map e = (volume : Measure ℝ).prod volume :=
        (MeasureTheory.volume_preserving_finTwoArrow ℝ).map_eq
      have hD_img : D = e ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by ext y; rfl
      have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      rw [hD_img, ← Measure.map_apply e.measurable hdiag_meas, hmap,
        Measure.prod_apply hdiag_meas]
      have hslice :
          ∀ a : ℝ, (volume : Measure ℝ) (Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
        intro a
        have heq : Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {a} := by ext b; simp [eq_comm]
        rw [heq, Real.volume_singleton]
      simp_rw [hslice]; simp
    have hF_meas : Measurable F := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply 0
    have hmap_D : (γ^[Fin 2].map F) D = 1 := by
      rw [Measure.map_apply hF_meas hD_meas]
      have hpre : F ⁻¹' D = Set.univ := by ext x; simp [F, D]
      rw [hpre, measure_univ]
    exact one_ne_zero (hmap_D.symm.trans (hac hD_vol))

/-- **Sharpness of Inverse Malliavin Determinant Integrability ($F(x) = x_0^3$)**
(Nualart 2006, Example 2.1.1): on $\gamma^{\mathrm{Fin}\,1}$, the smooth polynomial-growth cubic
observable $F(x) = x_0^3$ has strictly positive squared Malliavin gradient $9 x_0^4 > 0$
$\gamma^{\mathrm{Fin}\,1}$-almost everywhere, fails integrability of $(\sigma_F^2)^{-1}$, and its
pushforward law admits *no* continuous Lebesgue density on $\mathbb{R}^1$. -/
theorem cubic_gaussian_pos_gradSq_and_no_continuous_density :
    let F : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 3
    (ContDiff ℝ (⊤ : ℕ∞) F ∧ HasPolynomialGrowth F) ∧
      (∀ᵐ x ∂γ^[Fin 1], 0 < malliavinGradSq F x) ∧
      ¬ Integrable (fun x : Fin 1 → ℝ ↦ (malliavinGradSq F x)⁻¹) γ^[Fin 1] ∧
      ¬ ∃ ρ : (Fin 1 → ℝ) → ℝ, Continuous ρ ∧
          γ^[Fin 1].map (fun x (_ : Fin 1) ↦ F x) =
            (volume : Measure (Fin 1 → ℝ)).withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := by
  intro F
  have hF_reg : ContDiff ℝ (⊤ : ℕ∞) F ∧ HasPolynomialGrowth F := by
    have hx := isAdmissibleObservable_eval (0 : Fin 1)
    refine ⟨hx.contDiff.pow 3, ?_⟩
    simpa [F, pow_three, mul_assoc] using (hx.hasPolynomialGrowth.mul hx.hasPolynomialGrowth).mul
      hx.hasPolynomialGrowth
  have hgrad : ∀ x : Fin 1 → ℝ, malliavinGradSq F x = 9 * (x 0) ^ 4 := by
    intro x
    rw [malliavinGradSq_apply, Fin.sum_univ_one, coordPartial_eq_deriv_update]
    have hupd : (fun t : ℝ ↦ F (Function.update x 0 t)) = fun t : ℝ ↦ t ^ 3 := by
      ext t; simp [F]
    rw [hupd, (hasDerivAt_pow 3 (x 0)).deriv]
    ring
  have heval0 :
      MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0) γ^[Fin 1] (gaussianReal (0 : ℝ) (1 : ℝ≥0)) :=
    measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)) 0
  have hzero_null : γ^[Fin 1] {x : Fin 1 → ℝ | x 0 = 0} = 0 := by
    have hpre : {x : Fin 1 → ℝ | x 0 = 0} = (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' ({0} : Set ℝ) := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
      heval0.map_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero]
    simp
  have hae_pos : ∀ᵐ x ∂γ^[Fin 1], 0 < malliavinGradSq F x := by
    have hae_ne : ∀ᵐ x ∂γ^[Fin 1], x 0 ≠ 0 :=
      compl_mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using hzero_null)
    filter_upwards [hae_ne] with x hx
    rw [hgrad x]
    have hx2 : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx
    nlinarith
  have hnot_int : ¬ Integrable (fun x : Fin 1 → ℝ ↦ (malliavinGradSq F x)⁻¹) γ^[Fin 1] := by
    intro hint
    have hint1 : Integrable (fun z : ℝ ↦ (9 * z ^ 4)⁻¹) (gaussianReal (0 : ℝ) (1 : ℝ≥0)) := by
      have hmeas :
          AEStronglyMeasurable (fun z : ℝ ↦ (9 * z ^ 4)⁻¹) (gaussianReal (0 : ℝ) (1 : ℝ≥0)) :=
        (((continuous_const.mul (continuous_pow 4)).measurable).inv).aestronglyMeasurable
      have hmeas_map : AEStronglyMeasurable (fun z : ℝ ↦ (9 * z ^ 4)⁻¹)
          (γ^[Fin 1].map (fun x : Fin 1 → ℝ ↦ x 0)) := by rwa [heval0.map_eq]
      have hint_grad : Integrable (fun x : Fin 1 → ℝ ↦ (9 * (x 0) ^ 4)⁻¹) γ^[Fin 1] :=
        hint.congr (ae_of_all _ fun x ↦ congrArg Inv.inv (hgrad x))
      have hmap_int : Integrable (fun z : ℝ ↦ (9 * z ^ 4)⁻¹)
          (γ^[Fin 1].map (fun x : Fin 1 → ℝ ↦ x 0)) :=
        (integrable_map_measure hmeas_map (measurable_pi_apply 0).aemeasurable).mpr hint_grad
      rwa [heval0.map_eq] at hmap_int
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun z ↦ gaussianPDF_lt_top (μ := 0) (v := 1))] at hint1
    have hint_real : Integrable (fun z : ℝ ↦ (9 * z ^ 4)⁻¹ * gaussianPDFReal 0 1 z) :=
      hint1.congr (ae_of_all _ fun z ↦ by
        dsimp only
        rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z), mul_comm])
    set I := ∫ z, (9 * z ^ 4)⁻¹ * gaussianPDFReal 0 1 z
    have hpdf_pos : 0 < gaussianPDFReal 0 1 1 := gaussianPDFReal_pos 0 1 1 one_ne_zero
    let δ : ℝ := min 1 ((gaussianPDFReal 0 1 1 / (36 * max I 1)) ^ ((1 : ℝ) / 3))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ3 : δ ^ 3 ≤ gaussianPDFReal 0 1 1 / (36 * max I 1) := by
      have hle : δ ≤ (gaussianPDFReal 0 1 1 / (36 * max I 1)) ^ ((1 : ℝ) / 3) := min_le_right _ _
      calc δ ^ 3 ≤ ((gaussianPDFReal 0 1 1 / (36 * max I 1)) ^ ((1 : ℝ) / 3)) ^ 3 :=
            pow_le_pow_left₀ hδ_pos.le hle 3
        _ = ((gaussianPDFReal 0 1 1 / (36 * max I 1)) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := by norm_num
        _ = gaussianPDFReal 0 1 1 / (36 * max I 1) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
    have hs_meas : MeasurableSet (Set.Icc (δ / 2) δ) := measurableSet_Icc
    have hset := setIntegral_mono_on
      (integrableOn_const (C := gaussianPDFReal 0 1 1 / (9 * δ ^ 4)) (hs := measure_Icc_lt_top.ne))
      hint_real.integrableOn hs_meas (fun z hz ↦ by
        have hz_pos : 0 < z := by linarith [hz.1]
        have hz4 : z ^ 4 ≤ δ ^ 4 := pow_le_pow_left₀ hz_pos.le hz.2 4
        have hpdf_ge : gaussianPDFReal 0 1 1 ≤ gaussianPDFReal 0 1 z := by
          simp only [gaussianPDFReal, NNReal.coe_one, sub_zero]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.2, hδ_le1, hz_pos]
          linarith
        rw [div_eq_mul_inv, mul_comm (gaussianPDFReal 0 1 1)]
        exact mul_le_mul (inv_anti₀ (by positivity) (by nlinarith))
          hpdf_ge hpdf_pos.le (by positivity))
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hset
    have htot : (δ - δ / 2) * (gaussianPDFReal 0 1 1 / (9 * δ ^ 4)) ≤ I :=
      hset.trans (setIntegral_le_integral hint_real
        (ae_of_all _ fun z ↦ mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 z)))
    have halg : (δ - δ / 2) * (gaussianPDFReal 0 1 1 / (9 * δ ^ 4)) =
        gaussianPDFReal 0 1 1 / (18 * δ ^ 3) := by field_simp [hδ_pos.ne']; ring
    rw [halg, div_le_iff₀ (by positivity)] at htot
    have hI_le : I ≤ max I 1 := le_max_left I 1
    have hmax_pos : 0 < max I 1 := lt_of_lt_of_le zero_lt_one (le_max_right I 1)
    have hprod : 18 * δ ^ 3 * max I 1 ≤ gaussianPDFReal 0 1 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hδ3 (by positivity : (0 : ℝ) ≤ 18)) hmax_pos.le
      have h2 : 18 * (gaussianPDFReal 0 1 1 / (36 * max I 1)) * max I 1 =
          gaussianPDFReal 0 1 1 / 2 := by field_simp [hmax_pos.ne']; ring
      linarith
    have h3 : I * (18 * δ ^ 3) ≤ 18 * δ ^ 3 * max I 1 := by
      nlinarith [pow_pos hδ_pos 3]
    linarith
  refine ⟨hF_reg, hae_pos, hnot_int, ?_⟩
  rintro ⟨ρ, hρ_cont, hmap⟩
  let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he1_mp : MeasurePreserving e1 (volume : Measure (Fin 1 → ℝ)) volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1, ρ (fun _ ↦ t) ≤ M := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (-1 : ℝ) 1) (hρ_cont.comp (continuous_pi fun _ ↦ continuous_id)).continuousOn
    exact ⟨max C 0, le_max_right _ _, fun t ht ↦
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC t ht).trans (le_max_left _ _))⟩
  have hM_nn : 0 ≤ M := hM.1
  have hMp : 0 < M + 1 := by linarith [hM_nn]
  have hpdf0 : 0 < gaussianPDFReal 0 1 1 := gaussianPDFReal_pos 0 1 1 one_ne_zero
  let ε : ℝ := min (1 / 2) (Real.sqrt (gaussianPDFReal 0 1 1 / (4 * (M + 1))))
  have hε_pos : 0 < ε := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hε3_le1 : ε ^ 3 ≤ 1 := pow_le_one₀ hε_pos.le hε_le1
  let B : Set (Fin 1 → ℝ) := {y | y 0 ∈ Set.Icc (-(ε ^ 3)) (ε ^ 3)}
  have hB_meas : MeasurableSet B := measurableSet_Icc.preimage (measurable_pi_apply 0)
  have hF_vec_meas : Measurable (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ F x) :=
    measurable_pi_iff.mpr fun _ ↦ ((continuous_apply 0).pow 3).measurable
  have hprob_ge : ENNReal.ofReal (2 * ε * gaussianPDFReal 0 1 1) ≤
      (γ^[Fin 1].map (fun x (_ : Fin 1) ↦ F x)) B := by
    rw [Measure.map_apply hF_vec_meas hB_meas]
    have hsub : {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-ε) ε} ⊆
        (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ F x) ⁻¹' B := by
      intro x hx
      simp only [Set.mem_preimage, B, F, Set.mem_ofPred_eq, Set.mem_Icc] at hx ⊢
      exact ⟨by nlinarith [sq_nonneg (x 0 - ε), sq_nonneg (x 0 + ε), hx.1, hx.2, hε_pos],
        by nlinarith [sq_nonneg (x 0 - ε), sq_nonneg (x 0 + ε), hx.1, hx.2, hε_pos]⟩
    refine le_trans ?_ (measure_mono hsub)
    have hpre_eq : {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-ε) ε} =
        (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' Set.Icc (-ε) ε := rfl
    rw [hpre_eq, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Icc, heval0.map_eq,
      gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
    have hpdf_ge : ∀ z ∈ Set.Icc (-ε) ε,
        ENNReal.ofReal (gaussianPDFReal 0 1 1) ≤ gaussianPDF 0 1 z := by
      intro z hz
      rw [gaussianPDF]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [gaussianPDFReal, NNReal.coe_one, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2, hε_le1]
      linarith
    calc ENNReal.ofReal (2 * ε * gaussianPDFReal 0 1 1)
        = ENNReal.ofReal (gaussianPDFReal 0 1 1) * volume (Set.Icc (-ε) ε) := by
          rw [Real.volume_Icc, show ε - -ε = 2 * ε by ring,
            ← ENNReal.ofReal_mul (by positivity), mul_comm]
      _ = ∫⁻ _ in Set.Icc (-ε) ε, ENNReal.ofReal (gaussianPDFReal 0 1 1) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ z in Set.Icc (-ε) ε, gaussianPDF 0 1 z :=
          setLIntegral_mono (measurable_gaussianPDF 0 1) hpdf_ge
  have hprob_le :
      (γ^[Fin 1].map (fun x (_ : Fin 1) ↦ F x)) B ≤ ENNReal.ofReal (2 * ε ^ 3 * M) := by
    rw [hmap, withDensity_apply _ hB_meas]
    have hρ_le : ∀ y ∈ B, ENNReal.ofReal (ρ y) ≤ ENNReal.ofReal M := by
      intro y hy
      have hy_eq : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
      rw [hy_eq]
      refine ENNReal.ofReal_le_ofReal (hM.2 (y 0) ⟨?_, ?_⟩)
      · linarith [hy.1, hε3_le1]
      · linarith [hy.2, hε3_le1]
    have hvol_B : (volume : Measure (Fin 1 → ℝ)) B = ENNReal.ofReal (2 * ε ^ 3) := by
      have hB_pre : B = e1 ⁻¹' Set.Icc (-(ε ^ 3)) (ε ^ 3) := rfl
      rw [hB_pre, he1_mp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
      congr 1; ring
    calc ∫⁻ y in B, ENNReal.ofReal (ρ y) ∂volume
        ≤ ∫⁻ _ in B, ENNReal.ofReal M ∂volume := setLIntegral_mono measurable_const hρ_le
      _ = ENNReal.ofReal M * volume B := setLIntegral_const B (ENNReal.ofReal M)
      _ = ENNReal.ofReal (2 * ε ^ 3 * M) := by
          rw [hvol_B, ← ENNReal.ofReal_mul hM_nn, mul_comm]
  have hle_real : 2 * ε * gaussianPDFReal 0 1 1 ≤ 2 * ε ^ 3 * M :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hprob_ge.trans hprob_le)
  have hε2_le : ε ^ 2 ≤ gaussianPDFReal 0 1 1 / (4 * (M + 1)) := by
    have hle : ε ≤ Real.sqrt (gaussianPDFReal 0 1 1 / (4 * (M + 1))) := min_le_right _ _
    calc ε ^ 2 ≤ (Real.sqrt (gaussianPDFReal 0 1 1 / (4 * (M + 1)))) ^ 2 :=
          pow_le_pow_left₀ hε_pos.le hle 2
      _ = gaussianPDFReal 0 1 1 / (4 * (M + 1)) := Real.sq_sqrt (by positivity)
  have hdiv : gaussianPDFReal 0 1 1 ≤ ε ^ 2 * M := by nlinarith [hε_pos]
  have hprod : ε ^ 2 * M ≤ ε ^ 2 * (M + 1) := by nlinarith [sq_nonneg ε]
  have hbound : ε ^ 2 * (M + 1) ≤ gaussianPDFReal 0 1 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hε2_le hMp.le
    have h2 : gaussianPDFReal 0 1 1 / (4 * (M + 1)) * (M + 1) = gaussianPDFReal 0 1 1 / 4 := by
      field_simp [hMp.ne']
    linarith
  linarith

end SmoothDensityCriteria

end PaperLib.ProbabilityTheory
