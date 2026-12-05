module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.Asymptotics.SteepestDescent2D
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Planar Davies–Finsler Distances and Fourth-Order Gaussian Heat-Kernel Estimates

General theory for Davies' exponential-perturbation distance $d_M$,
Lipschitz Finsler distances $d$ with almost-everywhere gradient bounds, $L^\infty$ Lipschitz
approximation defects, and fourth-order Gaussian heat-kernel bounds on $\mathbb{R}^2$.

## Main declarations

- **Gradient and admissible $C^2$ classes**: `TauCeti.PDE.grad2D`,
  `TauCeti.PDE.secondPartialsBounded`, `TauCeti.PDE.admissibleTestClass`,
  `TauCeti.PDE.admissibleSubClass`.
- **Davies, Finsler, and $L^\infty$-Lipschitz distances**: `TauCeti.PDE.daviesDistM`,
  `TauCeti.PDE.finslerDist`, `TauCeti.PDE.lipDistLInfty`, `TauCeti.PDE.lipDistLInfty_congr_ae`,
  `TauCeti.PDE.daviesDistM_le_finslerDist`.
- **Rademacher–Fubini constant-coefficient dual-norm identification**:
  `TauCeti.PDE.sub_le_of_lipschitzWith_of_ae_grad2D_le`,
  `TauCeti.PDE.finslerDist_univ_bddAbove_of_dual_bound`,
  `TauCeti.PDE.finslerDist_univ_eq_of_dual_attained`.
- **Constant-coefficient fourth-order Fourier kernels**:
  `TauCeti.PDE.quarticFourierKernel`, `TauCeti.PDE.norm_quarticFourierKernel_le_gaussian`,
  `TauCeti.PDE.quarticFourierKernel_zero_re_pos`, `TauCeti.PDE.quarticFourierKernel_zero_ne_zero`.
- **Davies–Barbatis Gaussian bound predicate and biharmonic witnesses**:
  `TauCeti.PDE.SatisfiesDaviesBarbatisBound`,
  `TauCeti.PDE.quarticFourierKernel_satisfiesDaviesBarbatisBound`,
  `TauCeti.PDE.biharmonicSymbol`, `TauCeti.PDE.biharmonicSymbolC`,
  `TauCeti.PDE.biharmonicKernel_satisfiesDaviesBarbatisBound_witness`,
  `TauCeti.PDE.biharmonicKernel_zero_ne_zero_witness`,
  `TauCeti.PDE.exp_sq_not_satisfiesDaviesBarbatisBound_witness`.
-/

@[expose] public section

namespace TauCeti.PDE

open Complex MeasureTheory

/-! ### Gradient, Second-Partial Bounds, and Admissible Test Classes -/

/-- Coordinate gradient $\nabla \varphi(y) = (\partial_1 \varphi(y), \partial_2 \varphi(y))$
on $\mathbb{R}^2$ via the Fréchet derivative. -/
noncomputable def grad2D (φ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ φ y (1, 0), fderiv ℝ φ y (0, 1))

theorem grad2D_def (φ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    grad2D φ y = (fderiv ℝ φ y (1, 0), fderiv ℝ φ y (0, 1)) := rfl

@[simp, grind =] theorem grad2D_fst (φ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    (grad2D φ y).1 = fderiv ℝ φ y (1, 0) := rfl

@[simp, grind =] theorem grad2D_snd (φ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    (grad2D φ y).2 = fderiv ℝ φ y (0, 1) := rfl

@[simp] theorem grad2D_const (c : ℝ) (y : ℝ × ℝ) : grad2D (fun _ ↦ c) y = (0, 0) := by
  simp [grad2D_def]

/-- Directional evaluation of the Fréchet derivative on $\mathbb{R}^2$ as the Euclidean inner
product with `grad2D`. -/
theorem fderiv_apply_eq_grad2D_dot (φ : ℝ × ℝ → ℝ) (y v : ℝ × ℝ) :
    fderiv ℝ φ y v = (grad2D φ y).1 * v.1 + (grad2D φ y).2 * v.2 := by
  conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, grad2D_fst, grad2D_snd]; ring

/-- Uniform bound $|\partial_i \partial_j \varphi(y)| \le M$ on all second partial derivatives
of $\varphi$ over $\Omega$. -/
def secondPartialsBounded (Ω : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ e₁ e₂ : ℝ × ℝ,
    (e₁ = (1, 0) ∨ e₁ = (0, 1)) → (e₂ = (1, 0) ∨ e₂ = (0, 1)) →
      |iteratedFDeriv ℝ 2 φ y ![e₁, e₂]| ≤ M

theorem secondPartialsBounded_def (Ω : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) (M : ℝ) :
    secondPartialsBounded Ω φ M ↔ ∀ y ∈ Ω, ∀ e₁ e₂ : ℝ × ℝ,
      (e₁ = (1, 0) ∨ e₁ = (0, 1)) → (e₂ = (1, 0) ∨ e₂ = (0, 1)) →
        |iteratedFDeriv ℝ 2 φ y ![e₁, e₂]| ≤ M := Iff.rfl

@[simp] theorem secondPartialsBounded_const_iff {Ω : Set (ℝ × ℝ)} (hΩ : Ω.Nonempty) (c M : ℝ) :
    secondPartialsBounded Ω (fun _ ↦ c) M ↔ 0 ≤ M := by
  refine ⟨fun h ↦ ?_, fun hM _ _ _ _ _ _ ↦ by simpa [iteratedFDeriv_const_of_ne] using hM⟩
  obtain ⟨y, hy⟩ := hΩ
  simpa [iteratedFDeriv_const_of_ne] using h y hy (1, 0) (1, 0) (Or.inl rfl) (Or.inl rfl)

/-- Admissible $C^2$ test class $\mathcal{E}(\Omega)$ consisting of real-valued $C^2(\Omega)$
functions whose values, first derivatives, and second derivatives are uniformly bounded on
$\Omega$. -/
def admissibleTestClass (Ω : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) → ℝ) :=
  { φ | ContDiffOn ℝ 2 φ Ω ∧ (∃ C₀ : ℝ, ∀ y ∈ Ω, |φ y| ≤ C₀) ∧
      (∃ C₁ : ℝ, ∀ y ∈ Ω, ‖fderiv ℝ φ y‖ ≤ C₁) ∧
      (∃ C₂ : ℝ, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ 2 φ y‖ ≤ C₂) }

theorem admissibleTestClass_def (Ω : Set (ℝ × ℝ)) :
    admissibleTestClass Ω = { φ | ContDiffOn ℝ 2 φ Ω ∧ (∃ C₀ : ℝ, ∀ y ∈ Ω, |φ y| ≤ C₀) ∧
      (∃ C₁ : ℝ, ∀ y ∈ Ω, ‖fderiv ℝ φ y‖ ≤ C₁) ∧
      (∃ C₂ : ℝ, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ 2 φ y‖ ≤ C₂) } := rfl

@[simp, grind =] theorem mem_admissibleTestClass_iff {Ω : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} :
    φ ∈ admissibleTestClass Ω ↔ ContDiffOn ℝ 2 φ Ω ∧ (∃ C₀ : ℝ, ∀ y ∈ Ω, |φ y| ≤ C₀) ∧
      (∃ C₁ : ℝ, ∀ y ∈ Ω, ‖fderiv ℝ φ y‖ ≤ C₁) ∧
      (∃ C₂ : ℝ, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ 2 φ y‖ ≤ C₂) := Iff.rfl

/-- Every constant function belongs to `admissibleTestClass Ω`. -/
theorem const_mem_admissibleTestClass (Ω : Set (ℝ × ℝ)) (c : ℝ) :
    (fun _ : ℝ × ℝ ↦ c) ∈ admissibleTestClass Ω :=
  ⟨contDiffOn_const, ⟨|c|, fun _ _ ↦ le_rfl⟩, ⟨0, fun _ _ ↦ by simp⟩,
    ⟨0, fun _ _ ↦ by simp [iteratedFDeriv_const_of_ne]⟩⟩

/-- Davies subclass $\mathcal{E}_{A, M}(\Omega)$ of test functions $\varphi \in \mathcal{E}(\Omega)$
satisfying $A(y, \nabla \varphi(y)) \le 1$ on $\Omega$ and $|\partial_i \partial_j \varphi| \le M$
on $\Omega$. -/
def admissibleSubClass (Ω : Set (ℝ × ℝ)) (A : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (M : ℝ) :
    Set ((ℝ × ℝ) → ℝ) :=
  { φ ∈ admissibleTestClass Ω |
      (∀ y ∈ Ω, A y (grad2D φ y) ≤ 1) ∧ secondPartialsBounded Ω φ M }

theorem admissibleSubClass_def (Ω : Set (ℝ × ℝ)) (A : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (M : ℝ) :
    admissibleSubClass Ω A M = { φ ∈ admissibleTestClass Ω |
      (∀ y ∈ Ω, A y (grad2D φ y) ≤ 1) ∧ secondPartialsBounded Ω φ M } := rfl

@[simp, grind =] theorem mem_admissibleSubClass_iff {Ω : Set (ℝ × ℝ)}
    {A : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} {M : ℝ} {φ : ℝ × ℝ → ℝ} :
    φ ∈ admissibleSubClass Ω A M ↔ φ ∈ admissibleTestClass Ω ∧
      (∀ y ∈ Ω, A y (grad2D φ y) ≤ 1) ∧ secondPartialsBounded Ω φ M := Iff.rfl

/-- Every constant function belongs to `admissibleSubClass Ω A M` when $A(y, 0) \le 1$ on $\Omega$
and $M \ge 0$. -/
theorem const_mem_admissibleSubClass {Ω : Set (ℝ × ℝ)} {A : (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
    (hA0 : ∀ y ∈ Ω, A y (0, 0) ≤ 1) {M : ℝ} (hM : 0 ≤ M) (c : ℝ) :
    (fun _ : ℝ × ℝ ↦ c) ∈ admissibleSubClass Ω A M :=
  ⟨const_mem_admissibleTestClass Ω c, fun y hy ↦ by simpa using hA0 y hy,
    fun _ _ _ _ _ _ ↦ by simpa [iteratedFDeriv_const_of_ne] using hM⟩

/-! ### Davies Distance, Finsler Distance, and $L^\infty$ Lipschitz Defect -/

/-- Regularized Davies distance
$d_M(x, x') = \sup\{\varphi(x') - \varphi(x) : \varphi \in \mathcal{E}_{A, M}(\Omega)\}$. -/
noncomputable def daviesDistM (Ω : Set (ℝ × ℝ)) (A : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (M : ℝ)
    (x x' : ℝ × ℝ) : ℝ :=
  sSup { r : ℝ | ∃ φ ∈ admissibleSubClass Ω A M, r = φ x' - φ x }

theorem daviesDistM_def (Ω : Set (ℝ × ℝ)) (A : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (M : ℝ) (x x' : ℝ × ℝ) :
    daviesDistM Ω A M x x' =
      sSup { r : ℝ | ∃ φ ∈ admissibleSubClass Ω A M, r = φ x' - φ x } := by rfl

@[simp, grind =] theorem daviesDistM_self (Ω : Set (ℝ × ℝ)) (A : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (M : ℝ)
    (x : ℝ × ℝ) : daviesDistM Ω A M x x = 0 := by
  rw [daviesDistM_def]
  by_cases hne : { r : ℝ | ∃ φ ∈ admissibleSubClass Ω A M, r = φ x - φ x }.Nonempty
  · obtain ⟨r₀, φ₀, hφ₀, _⟩ := hne
    have hset : { r : ℝ | ∃ φ ∈ admissibleSubClass Ω A M, r = φ x - φ x } = {0} := by
      ext r; simp only [sub_self, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨φ₀, hφ₀, hr⟩⟩
    rw [hset, csSup_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Finsler-type distance
$d(x, x') = \sup\{\varphi(x') - \varphi(x) : \varphi \in \mathrm{Lip}(\Omega),\;
A(y, \nabla\varphi(y)) \le 1\text{ a.e. on }\Omega\}$. -/
noncomputable def finslerDist (Ω : Set (ℝ × ℝ)) (A : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (x x' : ℝ × ℝ) : ℝ :=
  sSup { r : ℝ | ∃ φ : ℝ × ℝ → ℝ, (∃ K : NNReal, LipschitzOnWith K φ Ω) ∧
    (∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), A y (grad2D φ y) ≤ 1) ∧
    r = φ x' - φ x }

theorem finslerDist_def (Ω : Set (ℝ × ℝ)) (A : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (x x' : ℝ × ℝ) :
    finslerDist Ω A x x' =
      sSup { r : ℝ | ∃ φ : ℝ × ℝ → ℝ, (∃ K : NNReal, LipschitzOnWith K φ Ω) ∧
        (∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), A y (grad2D φ y) ≤ 1) ∧
        r = φ x' - φ x } := by rfl

@[simp, grind =] theorem finslerDist_self (Ω : Set (ℝ × ℝ)) (A : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (x : ℝ × ℝ) : finslerDist Ω A x x = 0 := by
  rw [finslerDist_def]
  by_cases hne : { r : ℝ | ∃ φ : ℝ × ℝ → ℝ, (∃ K : NNReal, LipschitzOnWith K φ Ω) ∧
      (∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), A y (grad2D φ y) ≤ 1) ∧
      r = φ x - φ x }.Nonempty
  · obtain ⟨r₀, φ₀, hlip₀, hA₀, _⟩ := hne
    have hset : { r : ℝ | ∃ φ : ℝ × ℝ → ℝ, (∃ K : NNReal, LipschitzOnWith K φ Ω) ∧
        (∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), A y (grad2D φ y) ≤ 1) ∧
        r = φ x - φ x } = {0} := by
      ext r; simp only [sub_self, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, _, hr⟩ ↦ hr, fun hr ↦ ⟨φ₀, hlip₀, hA₀, hr⟩⟩
    rw [hset, csSup_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Essential-supremum distance
$d_{L^\infty}(f, \mathrm{Lip}(\Omega)) =
\inf_{g \in \mathrm{Lip}(\Omega)} \|f - g\|_{L^\infty(\Omega)}$. -/
noncomputable def lipDistLInfty (Ω : Set (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) : ℝ :=
  sInf { d : ℝ | ∃ g : ℝ × ℝ → ℝ, (∃ K : NNReal, LipschitzOnWith K g Ω) ∧
    0 ≤ d ∧ ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), |f x - g x| ≤ d }

theorem lipDistLInfty_def (Ω : Set (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) :
    lipDistLInfty Ω f = sInf { d : ℝ | ∃ g : ℝ × ℝ → ℝ, (∃ K : NNReal, LipschitzOnWith K g Ω) ∧
      0 ≤ d ∧ ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), |f x - g x| ≤ d } := by rfl

/-- Nonnegativity of `lipDistLInfty`. -/
theorem lipDistLInfty_nonneg (Ω : Set (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) : 0 ≤ lipDistLInfty Ω f :=
  Real.sInf_nonneg fun _ ⟨_, _, hd, _⟩ ↦ hd

/-- Every Lipschitz function on $\Omega$ has zero $L^\infty$ distance to $\mathrm{Lip}(\Omega)$. -/
theorem lipDistLInfty_eq_zero_of_lipschitzOn {Ω : Set (ℝ × ℝ)}
    {f : (ℝ × ℝ) → ℝ} {K : NNReal} (hf : LipschitzOnWith K f Ω) :
    lipDistLInfty Ω f = 0 :=
  le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, hd, _⟩ ↦ hd⟩
    ⟨f, ⟨K, hf⟩, le_rfl, Filter.Eventually.of_forall fun _ ↦ by simp⟩) (lipDistLInfty_nonneg Ω f)

/-- Null-set invariance of $d_{L^\infty}(f, \mathrm{Lip}(\Omega))$: functions that agree almost
everywhere on $\Omega$ have the same $L^\infty$ distance to $\mathrm{Lip}(\Omega)$. -/
theorem lipDistLInfty_congr_ae {Ω : Set (ℝ × ℝ)} {f₁ f₂ : (ℝ × ℝ) → ℝ}
    (h : f₁ =ᵐ[MeasureTheory.volume.restrict Ω] f₂) :
    lipDistLInfty Ω f₁ = lipDistLInfty Ω f₂ := by
  simp only [lipDistLInfty_def]; congr 1; ext d
  constructor <;> rintro ⟨g, hg, hd, hle⟩ <;> refine ⟨g, hg, hd, ?_⟩
  · filter_upwards [h, hle] with x hx hle'; rwa [← hx]
  · filter_upwards [h, hle] with x hx hle'; rwa [hx]

@[simp] theorem lipDistLInfty_const (Ω : Set (ℝ × ℝ)) (c : ℝ) :
    lipDistLInfty Ω (fun _ ↦ c) = 0 :=
  lipDistLInfty_eq_zero_of_lipschitzOn (LipschitzWith.const c).lipschitzOnWith

/-! ### Comparison $d_M \le d$ and Rademacher–Fubini Dual-Norm Identification -/

/-- Every admissible $C^2$ test function in `admissibleSubClass Ω A M` on an open convex domain
$\Omega$ is Lipschitz on $\Omega$ and satisfies $A(y, \nabla\varphi(y)) \le 1$ a.e. on $\Omega$. -/
theorem daviesDistM_set_subset_finslerDist_set {Ω : Set (ℝ × ℝ)} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) (A : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (M : ℝ) (x x' : ℝ × ℝ) :
    { r : ℝ | ∃ φ ∈ admissibleSubClass Ω A M, r = φ x' - φ x } ⊆
      { r : ℝ | ∃ φ : ℝ × ℝ → ℝ, (∃ K : NNReal, LipschitzOnWith K φ Ω) ∧
        (∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), A y (grad2D φ y) ≤ 1) ∧
        r = φ x' - φ x } := by
  rintro r ⟨φ, ⟨⟨hC2, _, ⟨C₁, hC₁⟩, _⟩, hA, _⟩, rfl⟩
  have hdiff : ∀ y ∈ Ω, DifferentiableAt ℝ φ y := fun y hy ↦
    (hC2.differentiableOn (by decide)).differentiableAt (hΩ_open.mem_nhds hy)
  exact ⟨φ, ⟨⟨max C₁ 0, le_max_right C₁ 0⟩,
    hΩ_conv.lipschitzOnWith_of_nnNorm_fderiv_le hdiff fun y hy ↦
      (hC₁ y hy).trans (le_max_left C₁ 0)⟩,
    ae_restrict_of_forall_mem hΩ_open.measurableSet hA, rfl⟩

/-- Comparison $d_M(x, x') \le d(x, x')$ between the regularized Davies distance and the
Finsler-type distance on an open convex domain $\Omega$ when $A(y, 0) \le 1$, $M \ge 0$, and the
Finsler defining set is bounded above. -/
theorem daviesDistM_le_finslerDist {Ω : Set (ℝ × ℝ)} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) {A : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} (hA0 : ∀ y ∈ Ω, A y (0, 0) ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (x x' : ℝ × ℝ)
    (hbdd : BddAbove { r : ℝ | ∃ φ : ℝ × ℝ → ℝ,
      (∃ K : NNReal, LipschitzOnWith K φ Ω) ∧
      (∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), A y (grad2D φ y) ≤ 1) ∧
      r = φ x' - φ x }) :
    daviesDistM Ω A M x x' ≤ finslerDist Ω A x x' :=
  csSup_le_csSup hbdd ⟨0, fun _ ↦ 0, const_mem_admissibleSubClass hA0 hM 0, by ring⟩
    (daviesDistM_set_subset_finslerDist_set hΩ_open hΩ_conv A M x x')

/-- Nonnegativity of `daviesDistM` when $A(y, 0) \le 1$, $M \ge 0$, and the defining set is
bounded above. -/
theorem daviesDistM_nonneg {Ω : Set (ℝ × ℝ)} {A : (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
    (hA0 : ∀ y ∈ Ω, A y (0, 0) ≤ 1) {M : ℝ} (hM : 0 ≤ M) (x x' : ℝ × ℝ)
    (hbdd : BddAbove { r : ℝ | ∃ φ ∈ admissibleSubClass Ω A M, r = φ x' - φ x }) :
    0 ≤ daviesDistM Ω A M x x' :=
  le_csSup hbdd ⟨fun _ ↦ 0, const_mem_admissibleSubClass hA0 hM 0, by ring⟩

private lemma fderiv_apply_le_of_dual_bound {A : ℝ × ℝ → ℝ} {p : ℝ} {x x' : ℝ × ℝ}
    (hp : 0 ≤ p) (hA_nn : ∀ η : ℝ × ℝ, 0 ≤ A η) (hA_even : ∀ η : ℝ × ℝ, A (-η) = A η)
    (hpair : ∀ η : ℝ × ℝ, (x - x').1 * η.1 + (x - x').2 * η.2 ≤ p * (A η) ^ ((1 : ℝ) / 4))
    {φ : ℝ × ℝ → ℝ} {y : ℝ × ℝ} (hA : A (grad2D φ y) ≤ 1) :
    fderiv ℝ φ y (x' - x) ≤ p := by
  have hgrad_le : fderiv ℝ φ y (x' - x) ≤ p * (A (-grad2D φ y)) ^ ((1 : ℝ) / 4) := by
    have hdot : (grad2D φ y).1 * (x' - x).1 + (grad2D φ y).2 * (x' - x).2 =
        (x - x').1 * (-grad2D φ y).1 + (x - x').2 * (-grad2D φ y).2 := by
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
    rw [fderiv_apply_eq_grad2D_dot, hdot]
    exact hpair (-grad2D φ y)
  have hA_le : (A (-grad2D φ y)) ^ ((1 : ℝ) / 4) ≤ 1 := by
    rw [hA_even]; conv_rhs => rw [← Real.one_rpow ((1 : ℝ) / 4)]
    exact Real.rpow_le_rpow (hA_nn _) hA (by norm_num)
  nlinarith

/-- Rademacher–Fubini upper bound for globally Lipschitz functions with an almost-everywhere
constant-coefficient symbol bound: if $A(-\eta) = A(\eta) \ge 0$ and
$(x - x') \cdot \eta \le p\,A(\eta)^{1/4}$ for all $\eta \in \mathbb{R}^2$, then every
$\varphi \in \mathrm{Lip}(\mathbb{R}^2)$ with $A(\nabla \varphi) \le 1$ a.e. satisfies
$\varphi(x') - \varphi(x) \le p$. -/
theorem sub_le_of_lipschitzWith_of_ae_grad2D_le {A : ℝ × ℝ → ℝ} {p : ℝ} {x x' : ℝ × ℝ}
    (hp : 0 ≤ p) (hA_nn : ∀ η : ℝ × ℝ, 0 ≤ A η) (hA_even : ∀ η : ℝ × ℝ, A (-η) = A η)
    (hpair : ∀ η : ℝ × ℝ, (x - x').1 * η.1 + (x - x').2 * η.2 ≤ p * (A η) ^ ((1 : ℝ) / 4))
    {φ : ℝ × ℝ → ℝ} {K : NNReal} (hlip : LipschitzOnWith K φ Set.univ)
    (hA : ∀ᵐ y ∂(MeasureTheory.volume.restrict Set.univ), A (grad2D φ y) ≤ 1) :
    φ x' - φ x ≤ p := by
  have hHaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hlip' : LipschitzWith K φ := lipschitzOnWith_univ.mp hlip
  have hgood : ∀ᵐ y : ℝ × ℝ, DifferentiableAt ℝ φ y ∧ A (grad2D φ y) ≤ 1 :=
    hlip'.ae_differentiableAt.and (by simpa only [Measure.restrict_univ] using hA)
  set v : ℝ × ℝ := x' - x
  by_cases hv : v = (0, 0)
  · rw [sub_eq_zero.mp hv, sub_self]; exact hp
  have hd_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_contra hle
    exact hv (Prod.ext (by nlinarith [sq_nonneg v.1, sq_nonneg v.2])
      (by nlinarith [sq_nonneg v.1, sq_nonneg v.2]))
  set w : ℝ × ℝ := (-v.2, v.1)
  set d : ℝ := v.1 ^ 2 + v.2 ^ 2
  let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun q ↦ q.2 • v + q.1 • w
      invFun := fun y ↦ ((-y.1 * v.2 + y.2 * v.1) / d, (y.1 * v.1 + y.2 * v.2) / d)
      map_add' := fun q₁ q₂ ↦ by ext <;> simp [w] <;> ring
      map_smul' := fun c q ↦ by ext <;> simp [w] <;> ring
      left_inv := fun q ↦ by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, w] <;> field_simp [hd_pos.ne'] <;> simp only [d] <;> ring
      right_inv := fun y ↦ by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, w] <;> field_simp [hd_pos.ne'] <;> simp only [d] <;> ring }
  have hgood_shift : ∀ᵐ y : ℝ × ℝ, DifferentiableAt ℝ φ (x + y) ∧ A (grad2D φ (x + y)) ≤ 1 :=
    (measurePreserving_add_left (volume : Measure (ℝ × ℝ)) x).quasiMeasurePreserving.ae hgood
  have hgood_L : ∀ᵐ q : ℝ × ℝ, DifferentiableAt ℝ φ (x + L q) ∧ A (grad2D φ (x + L q)) ≤ 1 := by
    rw [ae_iff] at hgood_shift ⊢
    change volume (L ⁻¹' {y | ¬ (DifferentiableAt ℝ φ (x + y) ∧ A (grad2D φ (x + y)) ≤ 1)}) = 0
    rw [Measure.addHaar_preimage_linearEquiv volume L, hgood_shift, mul_zero]
  have hgood_rs : ∀ᵐ r : ℝ, ∀ᵐ s : ℝ,
      DifferentiableAt ℝ φ (x + (s • v + r • w)) ∧ A (grad2D φ (x + (s • v + r • w))) ≤ 1 := by
    rw [Measure.volume_eq_prod] at hgood_L
    exact Measure.ae_ae_of_ae_prod hgood_L
  have hbound_ae : ∀ᵐ r : ℝ, φ (x' + r • w) - φ (x + r • w) ≤ p := by
    filter_upwards [hgood_rs] with r hr
    let γline : ℝ → ℝ × ℝ := fun s ↦ x + (s • v + r • w)
    have hγ_lip : LipschitzWith ‖v‖₊ γline :=
      lipschitzWith_iff_norm_sub_le.mpr fun s₁ s₂ ↦ by
        rw [show γline s₁ - γline s₂ = (s₁ - s₂) • v by simp only [γline]; ext <;> simp <;> ring,
          norm_smul, Real.norm_eq_abs, coe_nnNorm, mul_comm]
    let g : ℝ → ℝ := φ ∘ γline
    have hg_ac : AbsolutelyContinuousOnInterval g 0 1 :=
      (hlip'.comp hγ_lip).lipschitzOnWith.absolutelyContinuousOnInterval
    have hderiv_le : ∀ᵐ s : ℝ, deriv g s ≤ p := by
      filter_upwards [hr] with s ⟨hdiff_s, hA_s⟩
      have hline_d : HasDerivAt γline v s := by
        simpa [γline] using (((hasDerivAt_id s).smul_const v).add_const (r • w)).const_add x
      rw [(hdiff_s.hasFDerivAt.comp_hasDerivAt s hline_d).deriv]
      exact fderiv_apply_le_of_dual_bound hp hA_nn hA_even hpair hA_s
    have hint_le := intervalIntegral.integral_mono_ae (by norm_num : (0 : ℝ) ≤ 1)
      hg_ac.intervalIntegrable_deriv intervalIntegrable_const hderiv_le
    rw [hg_ac.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul,
      show g 0 = φ (x + r • w) by simp [g, γline],
      show g 1 = φ (x' + r • w) by
        simp only [g, Function.comp_apply, γline, one_smul]; congr 1
        ext <;> simp [v] <;> ring] at hint_le
    linarith
  by_contra hlt; push Not at hlt
  have hcont : Continuous (fun r : ℝ ↦ φ (x' + r • w) - φ (x + r • w)) :=
    (hlip'.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      (hlip'.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hpos : 0 < volume {r : ℝ | p < φ (x' + r • w) - φ (x + r • w)} :=
    (isOpen_lt continuous_const hcont).measure_pos volume ⟨0, by simpa using hlt⟩
  have hzero : volume {r : ℝ | p < φ (x' + r • w) - φ (x + r • w)} = 0 := by
    simpa only [ae_iff, not_le] using hbound_ae
  exact hpos.ne' hzero

/-- Upper boundedness of the constant-coefficient Finsler distance defining set on $\mathbb{R}^2$
from a dual-pairing bound. -/
theorem finslerDist_univ_bddAbove_of_dual_bound {A : ℝ × ℝ → ℝ} {p : ℝ} {x x' : ℝ × ℝ}
    (hp : 0 ≤ p) (hA_nn : ∀ η : ℝ × ℝ, 0 ≤ A η) (hA_even : ∀ η : ℝ × ℝ, A (-η) = A η)
    (hpair : ∀ η : ℝ × ℝ, (x - x').1 * η.1 + (x - x').2 * η.2 ≤ p * (A η) ^ ((1 : ℝ) / 4)) :
    BddAbove { r : ℝ | ∃ φ : ℝ × ℝ → ℝ, (∃ K : NNReal, LipschitzOnWith K φ Set.univ) ∧
      (∀ᵐ y ∂(MeasureTheory.volume.restrict Set.univ), A (grad2D φ y) ≤ 1) ∧
      r = φ x' - φ x } :=
  ⟨p, fun _ ⟨_, ⟨_, hlip⟩, hA, h⟩ ↦
    h ▸ sub_le_of_lipschitzWith_of_ae_grad2D_le hp hA_nn hA_even hpair hlip hA⟩

private lemma grad2D_and_lipschitz_linear_test (c₁ c₂ : ℝ) :
    (∀ y : ℝ × ℝ, grad2D (fun z : ℝ × ℝ ↦ c₁ * z.1 + c₂ * z.2) y = (c₁, c₂)) ∧
      ∃ K : NNReal, LipschitzOnWith K (fun z : ℝ × ℝ ↦ c₁ * z.1 + c₂ * z.2) Set.univ := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hEq : (fun z : ℝ × ℝ ↦ c₁ * z.1 + c₂ * z.2) = L := by ext z; simp [L]
  rw [hEq]
  exact ⟨fun y ↦ by rw [grad2D_def, L.hasFDerivAt.fderiv]; ext <;> simp [L],
    ‖L‖₊, L.lipschitzWith.lipschitzOnWith⟩

/-- Identification of the constant-coefficient Finsler distance $d(x, x')$ on $\mathbb{R}^2$
over $\mathrm{Lip}(\mathbb{R}^2)$ with a dual-norm value $p \ge 0$ attained by a linear test
gradient $\xi \in \mathbb{R}^2$ with $A(\xi) > 0$. -/
theorem finslerDist_univ_eq_of_dual_attained {A : ℝ × ℝ → ℝ} {p : ℝ} {x x' : ℝ × ℝ}
    (hp : 0 ≤ p) (hA0 : A (0, 0) ≤ 1)
    (hA_nn : ∀ η : ℝ × ℝ, 0 ≤ A η) (hA_even : ∀ η : ℝ × ℝ, A (-η) = A η)
    (hA_hom : ∀ (t : ℝ) (η : ℝ × ℝ), A (t * η.1, t * η.2) = t ^ 4 * A η)
    (hpair : ∀ η : ℝ × ℝ, (x - x').1 * η.1 + (x - x').2 * η.2 ≤ p * (A η) ^ ((1 : ℝ) / 4))
    (hatt : ∃ ξ : ℝ × ℝ, 0 < A ξ ∧
      p = ((x - x').1 * ξ.1 + (x - x').2 * ξ.2) / (A ξ) ^ ((1 : ℝ) / 4)) :
    finslerDist Set.univ (fun _ ↦ A) x x' = p := by
  rw [finslerDist_def]
  set S : Set ℝ := { r : ℝ | ∃ φ : ℝ × ℝ → ℝ, (∃ K : NNReal, LipschitzOnWith K φ Set.univ) ∧
    (∀ᵐ y ∂(MeasureTheory.volume.restrict Set.univ), A (grad2D φ y) ≤ 1) ∧
    r = φ x' - φ x }
  have hS_ne : S.Nonempty := ⟨0, fun _ ↦ 0, ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩,
    Filter.Eventually.of_forall fun _ ↦ by simpa using hA0, by ring⟩
  apply le_antisymm
    (csSup_le hS_ne fun _ ⟨_, ⟨_, hlip⟩, hA, hr⟩ ↦
      hr ▸ sub_le_of_lipschitzWith_of_ae_grad2D_le hp hA_nn hA_even hpair hlip hA)
  obtain ⟨ξ, hA_pos, hξ_eq⟩ := hatt
  let denom : ℝ := (A ξ) ^ ((1 : ℝ) / 4)
  have hdenom_pos : 0 < denom := Real.rpow_pos_of_pos hA_pos _
  obtain ⟨hgrad, hlip⟩ := grad2D_and_lipschitz_linear_test (-ξ.1 / denom) (-ξ.2 / denom)
  let φ : ℝ × ℝ → ℝ := fun z ↦ (-ξ.1 / denom) * z.1 + (-ξ.2 / denom) * z.2
  have hφ_mem : φ x' - φ x ∈ S := by
    refine ⟨φ, hlip, Filter.Eventually.of_forall fun y ↦ ?_, rfl⟩
    rw [hgrad y, show (-ξ.1 / denom, -ξ.2 / denom) = ((-1 / denom) * ξ.1, (-1 / denom) * ξ.2) by
      ext <;> ring, hA_hom]
    have hdenom4 : denom ^ 4 = A ξ := by
      rw [← Real.rpow_natCast denom 4, ← Real.rpow_mul hA_pos.le]; norm_num
    rw [show (-1 / denom) ^ 4 = 1 / denom ^ 4 by ring, hdenom4, one_div_mul_cancel hA_pos.ne']
  have hval : φ x' - φ x = p := by
    rw [hξ_eq]; simp only [φ, Prod.fst_sub, Prod.snd_sub, denom]; ring
  exact hval ▸ le_csSup (finslerDist_univ_bddAbove_of_dual_bound hp hA_nn hA_even hpair) hφ_mem

/-! ### Constant-Coefficient Fourth-Order Fourier Kernels -/

/-- Constant-coefficient planar fourth-order parabolic fundamental solution defined by the
Fourier integral
$G_A(x, t) = (2\pi)^{-2} \int_{\mathbb{R}^2} e^{i x \cdot \xi - t A(\xi)}\,d\xi$. -/
noncomputable def quarticFourierKernel (A : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (t : ℝ) : ℂ :=
  (1 / (2 * ↑Real.pi) ^ 2 : ℂ) *
    ∫ ξ : ℝ × ℝ,
      Complex.exp (Complex.I * ((ξ.1 : ℂ) * (x.1 : ℂ) + (ξ.2 : ℂ) * (x.2 : ℂ)) -
        (t : ℂ) * (A ξ : ℂ))

theorem quarticFourierKernel_def (A : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (t : ℝ) :
    quarticFourierKernel A x t =
      (1 / (2 * ↑Real.pi) ^ 2 : ℂ) *
        ∫ ξ : ℝ × ℝ,
          Complex.exp (Complex.I * ((ξ.1 : ℂ) * (x.1 : ℂ) + (ξ.2 : ℂ) * (x.2 : ℂ)) -
            (t : ℂ) * (A ξ : ℂ)) := by rfl

private lemma integrable_exp_neg_mul_pow_four {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ ↦ Real.exp (-a * u ^ 4)) := by
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < 2 * a)).const_mul (Real.exp a)).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (u ^ 2 - 1)])

private lemma integral_exp_neg_mul_pow_four {a : ℝ} (ha : 0 < a) :
    ∫ u : ℝ, Real.exp (-a * u ^ 4) = a ^ (-(1 : ℝ) / 4) * ∫ u : ℝ, Real.exp (-u ^ 4) := by
  let s : ℝ := a ^ ((1 : ℝ) / 4)
  have hs4 : s ^ 4 = a := by
    rw [← Real.rpow_natCast s 4, ← Real.rpow_mul ha.le]; norm_num
  have hrew : (fun u : ℝ ↦ Real.exp (-a * u ^ 4)) = fun u : ℝ ↦ Real.exp (-(s * u) ^ 4) := by
    ext u; rw [mul_pow, hs4]; ring_nf
  rw [hrew, Measure.integral_comp_mul_left (fun u : ℝ ↦ Real.exp (-u ^ 4)) s, smul_eq_mul,
    abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos ha _))]
  congr 1
  rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg ha.le]

private lemma norm_quarticFourierKernel_le_shifted_exp {A : ℝ × ℝ → ℝ} {AC : ℂ × ℂ → ℂ}
    {c₁ K : ℝ} (hc₁ : 0 < c₁)
    (hAC_real : ∀ ξ : ℝ × ℝ, AC (ξ.1, ξ.2) = (A ξ : ℂ))
    (hAC_diff₁ : ∀ z₂ : ℂ, Differentiable ℂ (fun z₁ ↦ AC (z₁, z₂)))
    (hAC_diff₂ : ∀ z₁ : ℂ, Differentiable ℂ (fun z₂ ↦ AC (z₁, z₂)))
    (hstrip : ∀ (x η : ℝ × ℝ) {t : ℝ}, 0 < t →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ ξ₁ ξ₂ : ℝ, ∀ y₁ ∈ Set.uIcc 0 η.1, ∀ y₂ ∈ Set.uIcc 0 η.2,
          ‖Complex.exp (Complex.I * (((ξ₁ : ℂ) + (y₁ : ℂ) * I) * (x.1 : ℂ) +
            ((ξ₂ : ℂ) + (y₂ : ℂ) * I) * (x.2 : ℂ)) -
            (t : ℂ) * AC ((ξ₁ : ℂ) + (y₁ : ℂ) * I, (ξ₂ : ℂ) + (y₂ : ℂ) * I))‖ ≤
            C * Real.exp (-c * (ξ₁ ^ 2 + ξ₂ ^ 2)))
    (hlb : ∀ ξ η : ℝ × ℝ,
      c₁ * (ξ.1 ^ 4 + ξ.2 ^ 4) - K * A η ≤ (AC (ξ.1 + η.1 * I, ξ.2 + η.2 * I)).re) :
    ∃ C > 0, ∀ x η : ℝ × ℝ, ∀ t > 0,
      ‖quarticFourierKernel A x t‖ ≤ C * t ^ (-(1 : ℝ) / 2) *
        Real.exp (-(x.1 * η.1 + x.2 * η.2) + t * K * A η) := by
  let I₀ : ℝ := ∫ u : ℝ, Real.exp (-u ^ 4)
  have hI₀_pos : 0 < I₀ := by
    simpa [I₀] using MeasureTheory.integral_exp_pos
      (by simpa using integrable_exp_neg_mul_pow_four (a := 1) one_pos)
  refine ⟨(1 / (2 * Real.pi) ^ 2) * c₁ ^ (-(1 : ℝ) / 2) * I₀ ^ 2, by positivity,
    fun x η t ht ↦ ?_⟩
  let F : ℂ × ℂ → ℂ := fun z ↦
    Complex.exp (Complex.I * (z.1 * (x.1 : ℂ) + z.2 * (x.2 : ℂ)) - (t : ℂ) * AC z)
  have hF₁ : ∀ z₂ : ℂ, Differentiable ℂ (fun z₁ ↦ F (z₁, z₂)) := fun z₂ ↦
    (((differentiable_id.mul_const (x.1 : ℂ)).add_const (z₂ * (x.2 : ℂ))).const_mul
      Complex.I |>.sub ((hAC_diff₁ z₂).const_mul (t : ℂ))).cexp
  have hF₂ : ∀ z₁ : ℂ, Differentiable ℂ (fun z₂ ↦ F (z₁, z₂)) := fun z₁ ↦
    (((differentiable_id.mul_const (x.2 : ℂ)).const_add (z₁ * (x.1 : ℂ))).const_mul
      Complex.I |>.sub ((hAC_diff₂ z₁).const_mul (t : ℂ))).cexp
  have hshift := Asymptotics.integral_shift_imag_2D (F := F) η.1 η.2 hF₁ hF₂ (hstrip x η ht)
  have hG_eq : quarticFourierKernel A x t =
      (1 / (2 * ↑Real.pi) ^ 2 : ℂ) *
        ∫ ξ : ℝ × ℝ, F ((ξ.1 : ℂ) + (η.1 : ℂ) * I, (ξ.2 : ℂ) + (η.2 : ℂ) * I) := by
    rw [quarticFourierKernel_def, ← hshift]; congr 2; ext ξ; simp only [F, hAC_real]
  rw [hG_eq, norm_mul]
  have hpre : ‖(1 / (2 * ↑Real.pi) ^ 2 : ℂ)‖ = 1 / (2 * Real.pi) ^ 2 := by
    rw [one_div, norm_inv, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_div]
  rw [hpre]
  set Eη : ℝ := Real.exp (-(x.1 * η.1 + x.2 * η.2) + t * K * A η)
  have hint_prod : Integrable (fun ξ : ℝ × ℝ ↦
      Eη * (Real.exp (-(t * c₁) * ξ.1 ^ 4) * Real.exp (-(t * c₁) * ξ.2 ^ 4))) :=
    ((integrable_exp_neg_mul_pow_four (mul_pos ht hc₁)).mul_prod
      (integrable_exp_neg_mul_pow_four (mul_pos ht hc₁))).const_mul Eη
  have hbound_int : ‖∫ ξ : ℝ × ℝ, F ((ξ.1 : ℂ) + (η.1 : ℂ) * I, (ξ.2 : ℂ) + (η.2 : ℂ) * I)‖ ≤
      ∫ ξ : ℝ × ℝ, Eη * (Real.exp (-(t * c₁) * ξ.1 ^ 4) * Real.exp (-(t * c₁) * ξ.2 ^ 4)) :=
    (norm_integral_le_integral_norm _).trans <|
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_prod
        (Filter.Eventually.of_forall fun ξ ↦ by
          simp only [F, Complex.norm_exp]; rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hre : (Complex.I * (((ξ.1 : ℂ) + (η.1 : ℂ) * I) * (x.1 : ℂ) +
              ((ξ.2 : ℂ) + (η.2 : ℂ) * I) * (x.2 : ℂ)) -
              (t : ℂ) * AC ((ξ.1 : ℂ) + (η.1 : ℂ) * I, (ξ.2 : ℂ) + (η.2 : ℂ) * I)).re =
              -(x.1 * η.1 + x.2 * η.2) - t * (AC (ξ.1 + η.1 * I, ξ.2 + η.2 * I)).re := by
            simp only [sub_re, mul_re, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_im,
              mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one]; ring
          rw [hre]; nlinarith [hlb ξ η])
  have heval_int :
      ∫ ξ : ℝ × ℝ, Eη * (Real.exp (-(t * c₁) * ξ.1 ^ 4) * Real.exp (-(t * c₁) * ξ.2 ^ 4)) =
        Eη * (c₁ ^ (-(1 : ℝ) / 2) * I₀ ^ 2 * t ^ (-(1 : ℝ) / 2)) := by
    rw [integral_const_mul, Measure.volume_eq_prod,
      integral_prod_mul (fun u : ℝ ↦ Real.exp (-(t * c₁) * u ^ 4))
        (fun u : ℝ ↦ Real.exp (-(t * c₁) * u ^ 4)),
      integral_exp_neg_mul_pow_four (mul_pos ht hc₁)]
    have hrpow : (t * c₁) ^ (-(1 : ℝ) / 4) * (t * c₁) ^ (-(1 : ℝ) / 4) =
        c₁ ^ (-(1 : ℝ) / 2) * t ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_add (mul_pos ht hc₁),
        show -(1 : ℝ) / 4 + -(1 : ℝ) / 4 = -(1 : ℝ) / 2 by ring,
        Real.mul_rpow ht.le hc₁.le, mul_comm]
    calc Eη * ((t * c₁) ^ (-(1 : ℝ) / 4) * I₀ * ((t * c₁) ^ (-(1 : ℝ) / 4) * I₀))
      _ = Eη * (((t * c₁) ^ (-(1 : ℝ) / 4) * (t * c₁) ^ (-(1 : ℝ) / 4)) * I₀ ^ 2) := by ring
      _ = Eη * (c₁ ^ (-(1 : ℝ) / 2) * I₀ ^ 2 * t ^ (-(1 : ℝ) / 2)) := by rw [hrpow]; ring
  rw [heval_int] at hbound_int
  calc 1 / (2 * Real.pi) ^ 2 *
        ‖∫ ξ : ℝ × ℝ, F ((ξ.1 : ℂ) + (η.1 : ℂ) * I, (ξ.2 : ℂ) + (η.2 : ℂ) * I)‖
    _ ≤ 1 / (2 * Real.pi) ^ 2 * (Eη * (c₁ ^ (-(1 : ℝ) / 2) * I₀ ^ 2 * t ^ (-(1 : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left hbound_int (by positivity)
    _ = 1 / (2 * Real.pi) ^ 2 * c₁ ^ (-(1 : ℝ) / 2) * I₀ ^ 2 * t ^ (-(1 : ℝ) / 2) * Eη := by
        ring

private lemma optimal_eta_exponent_eq {A : ℝ × ℝ → ℝ} {K t p s : ℝ} {x ξ : ℝ × ℝ}
    (hA_hom : ∀ (r : ℝ) (η : ℝ × ℝ), A (r * η.1, r * η.2) = r ^ 4 * A η)
    (hK : 0 < K) (ht : 0 < t) (hp : 0 < p) (hAξ : 0 < A ξ)
    (hxξ : p = (x.1 * ξ.1 + x.2 * ξ.2) / (A ξ) ^ ((1 : ℝ) / 4))
    (hs : s = (p / (4 * t * K)) ^ ((1 : ℝ) / 3) / (A ξ) ^ ((1 : ℝ) / 4)) :
    -(x.1 * (s * ξ.1) + x.2 * (s * ξ.2)) + t * K * A (s * ξ.1, s * ξ.2) =
      -(3 * (4 : ℝ) ^ (-(4 : ℝ) / 3) * K ^ (-(1 : ℝ) / 3) * p ^ ((4 : ℝ) / 3) /
        t ^ ((1 : ℝ) / 3)) := by
  subst hs
  have hA14 : 0 < (A ξ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hAξ _
  set s : ℝ := (p / (4 * t * K)) ^ ((1 : ℝ) / 3) / (A ξ) ^ ((1 : ℝ) / 4)
  have hdot : x.1 * (s * ξ.1) + x.2 * (s * ξ.2) =
      (4 * t * K) ^ (-(1 : ℝ) / 3) * p ^ ((4 : ℝ) / 3) := by
    have h1 : x.1 * ξ.1 + x.2 * ξ.2 = p * (A ξ) ^ ((1 : ℝ) / 4) := by
      rw [hxξ, div_mul_cancel₀ _ hA14.ne']
    calc x.1 * (s * ξ.1) + x.2 * (s * ξ.2)
      _ = (p / (4 * t * K)) ^ ((1 : ℝ) / 3) * p := by
          rw [show x.1 * (s * ξ.1) + x.2 * (s * ξ.2) = s * (x.1 * ξ.1 + x.2 * ξ.2) by ring, h1]
          simp only [s]; field_simp [hA14.ne']
      _ = (4 * t * K) ^ (-(1 : ℝ) / 3) * (p ^ ((1 : ℝ) / 3) * p ^ (1 : ℝ)) := by
          rw [Real.div_rpow hp.le (by positivity), Real.rpow_one,
            show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (by positivity),
            div_eq_mul_inv]; ring
      _ = (4 * t * K) ^ (-(1 : ℝ) / 3) * p ^ ((4 : ℝ) / 3) := by
          rw [← Real.rpow_add hp]; norm_num
  have hA_term : t * K * A (s * ξ.1, s * ξ.2) =
      (1 / 4) * (4 * t * K) ^ (-(1 : ℝ) / 3) * p ^ ((4 : ℝ) / 3) := by
    rw [hA_hom]
    have hs4 : s ^ 4 * A ξ = (p / (4 * t * K)) ^ ((4 : ℝ) / 3) := by
      have hden4 : ((A ξ) ^ ((1 : ℝ) / 4)) ^ 4 = A ξ := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hAξ.le]; norm_num
      have hnum4 : ((p / (4 * t * K)) ^ ((1 : ℝ) / 3)) ^ 4 = (p / (4 * t * K)) ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
      simp only [s, div_pow, hden4, hnum4]; exact div_mul_cancel₀ _ hAξ.ne'
    rw [mul_assoc, hs4, Real.div_rpow hp.le (by positivity), div_eq_mul_inv]
    have h4t : (4 * t * K) * ((4 * t * K) ^ ((4 : ℝ) / 3))⁻¹ = (4 * t * K) ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_neg (by positivity), ← show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring,
        ← Real.rpow_one_add' (by positivity : 0 ≤ 4 * t * K) (by norm_num)]
      norm_num
    calc t * (K * (p ^ ((4 : ℝ) / 3) * ((4 * t * K) ^ ((4 : ℝ) / 3))⁻¹))
      _ = (1 / 4) * ((4 * t * K) * ((4 * t * K) ^ ((4 : ℝ) / 3))⁻¹) * p ^ ((4 : ℝ) / 3) := by ring
      _ = (1 / 4) * (4 * t * K) ^ (-(1 : ℝ) / 3) * p ^ ((4 : ℝ) / 3) := by rw [h4t]
  have hsplit : (4 * t * K) ^ (-(1 : ℝ) / 3) =
      (4 : ℝ) ^ (-(1 : ℝ) / 3) * K ^ (-(1 : ℝ) / 3) / t ^ ((1 : ℝ) / 3) := by
    rw [show 4 * t * K = (4 * K) * t by ring, Real.mul_rpow (by positivity) ht.le,
      Real.mul_rpow (by norm_num) hK.le, show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring,
      Real.rpow_neg ht.le, ← div_eq_mul_inv]
  have h4pow : (3 / 4 : ℝ) * (4 : ℝ) ^ (-(1 : ℝ) / 3) = 3 * (4 : ℝ) ^ (-(4 : ℝ) / 3) := by
    rw [show (3 / 4 : ℝ) * (4 : ℝ) ^ (-(1 : ℝ) / 3) =
        3 * ((4 : ℝ) ^ (-1 : ℝ) * (4 : ℝ) ^ (-(1 : ℝ) / 3)) by
      rw [Real.rpow_neg_one, div_eq_mul_inv]; ring, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
    norm_num
  rw [hdot, hA_term, show -((4 * t * K) ^ (-(1 : ℝ) / 3) * p ^ ((4 : ℝ) / 3)) +
      (1 / 4) * (4 * t * K) ^ (-(1 : ℝ) / 3) * p ^ ((4 : ℝ) / 3) =
      -((3 / 4) * (4 * t * K) ^ (-(1 : ℝ) / 3) * p ^ ((4 : ℝ) / 3)) by ring, hsplit,
    show (3 / 4 : ℝ) * ((4 : ℝ) ^ (-(1 : ℝ) / 3) * K ^ (-(1 : ℝ) / 3) / t ^ ((1 : ℝ) / 3)) *
      p ^ ((4 : ℝ) / 3) = ((3 / 4 : ℝ) * (4 : ℝ) ^ (-(1 : ℝ) / 3)) * K ^ (-(1 : ℝ) / 3) *
      p ^ ((4 : ℝ) / 3) / t ^ ((1 : ℝ) / 3) by ring, h4pow]

/-- Unconditional constant-coefficient Gaussian upper bound for a planar fourth-order Fourier
kernel from a sharp lower bound $\mathrm{Re}\,A(\xi + i\eta) \ge -k_0 A(\eta)$, quartic
coercivity, and dual-norm attainment. -/
theorem norm_quarticFourierKernel_le_gaussian {A : ℝ × ℝ → ℝ} {AC : ℂ × ℂ → ℂ}
    {p : ℝ × ℝ → ℝ} {k₀ : ℝ}
    (hA0 : A (0, 0) = 0)
    (hA_hom : ∀ (r : ℝ) (η : ℝ × ℝ), A (r * η.1, r * η.2) = r ^ 4 * A η)
    (hAC_real : ∀ ξ : ℝ × ℝ, AC (ξ.1, ξ.2) = (A ξ : ℂ))
    (hAC_diff₁ : ∀ z₂ : ℂ, Differentiable ℂ (fun z₁ ↦ AC (z₁, z₂)))
    (hAC_diff₂ : ∀ z₁ : ℂ, Differentiable ℂ (fun z₂ ↦ AC (z₁, z₂)))
    (hstrip : ∀ (x η : ℝ × ℝ) {t : ℝ}, 0 < t →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ ξ₁ ξ₂ : ℝ, ∀ y₁ ∈ Set.uIcc 0 η.1, ∀ y₂ ∈ Set.uIcc 0 η.2,
          ‖Complex.exp (Complex.I * (((ξ₁ : ℂ) + (y₁ : ℂ) * I) * (x.1 : ℂ) +
            ((ξ₂ : ℂ) + (y₂ : ℂ) * I) * (x.2 : ℂ)) -
            (t : ℂ) * AC ((ξ₁ : ℂ) + (y₁ : ℂ) * I, (ξ₂ : ℂ) + (y₂ : ℂ) * I))‖ ≤
            C * Real.exp (-c * (ξ₁ ^ 2 + ξ₂ ^ 2)))
    (hquart : ∃ c₁ > 0, ∃ C₂ > 0, ∀ ξ η : ℝ × ℝ,
      c₁ * (ξ.1 ^ 4 + ξ.2 ^ 4) - C₂ * A η ≤ (AC (ξ.1 + η.1 * I, ξ.2 + η.2 * I)).re)
    (hp0 : p (0, 0) = 0)
    (hp_pos : ∀ x : ℝ × ℝ, x ≠ (0, 0) → 0 < p x)
    (hatt : ∀ x : ℝ × ℝ, ∃ ξ : ℝ × ℝ, 0 < A ξ ∧
      p x = (x.1 * ξ.1 + x.2 * ξ.2) / (A ξ) ^ ((1 : ℝ) / 4))
    (hk₀ : 0 < k₀)
    (hA_lb : ∀ ξ η : ℝ × ℝ, -k₀ * A η ≤ (AC (ξ.1 + η.1 * I, ξ.2 + η.2 * I)).re)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ cε > 0, ∀ x : ℝ × ℝ, ∀ t > 0,
      ‖quarticFourierKernel A x t‖ ≤ cε * t ^ (-(1 : ℝ) / 2) *
        Real.exp (-((3 * (4 : ℝ) ^ (-(4 : ℝ) / 3) * k₀ ^ (-(1 : ℝ) / 3) - ε) *
          (p x) ^ ((4 : ℝ) / 3) / t ^ ((1 : ℝ) / 3))) := by
  obtain ⟨c₁, hc₁, C₂, hC₂, hquart⟩ := hquart
  let Φ : ℝ → ℝ := fun θ ↦
    3 * (4 : ℝ) ^ (-(4 : ℝ) / 3) * ((1 - θ) * k₀ + θ * C₂) ^ (-(1 : ℝ) / 3)
  have hΦ_cont : ContinuousAt Φ 0 :=
    ContinuousAt.mul continuousAt_const
      (ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl (by simp [hk₀.ne'])))
  have hΦ0 : Φ 0 = 3 * (4 : ℝ) ^ (-(4 : ℝ) / 3) * k₀ ^ (-(1 : ℝ) / 3) := by simp [Φ]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hΦ_cont ε hε
  let θ : ℝ := min (1 / 2) (δ / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (half_pos hδ_pos)
  have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hΦ_ge : Φ 0 - ε ≤ Φ θ := by
    have hlt := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos))
    rw [Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).1]
  set Kθ : ℝ := (1 - θ) * k₀ + θ * C₂
  have hKθ_pos : 0 < Kθ := by nlinarith
  have hcomb : ∀ ξ η : ℝ × ℝ,
      (θ * c₁) * (ξ.1 ^ 4 + ξ.2 ^ 4) - Kθ * A η ≤
        (AC (ξ.1 + η.1 * I, ξ.2 + η.2 * I)).re := fun ξ η ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hA_lb ξ η) (by linarith : 0 ≤ 1 - θ)
    have h2 := mul_le_mul_of_nonneg_left (hquart ξ η) hθ_pos.le
    dsimp only [Kθ]; linarith
  obtain ⟨cε, hcε, hshifted⟩ := norm_quarticFourierKernel_le_shifted_exp (mul_pos hθ_pos hc₁)
    hAC_real hAC_diff₁ hAC_diff₂ hstrip hcomb
  refine ⟨cε, hcε, fun x t ht ↦ ?_⟩
  by_cases hx : x = (0, 0)
  · subst hx
    simpa [hA0, hp0, Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0)] using
      hshifted (0, 0) (0, 0) t ht
  · have hp_pos_x : 0 < p x := hp_pos x hx
    obtain ⟨ξ, hAξ_pos, hξ_eq⟩ := hatt x
    let s : ℝ := (p x / (4 * t * Kθ)) ^ ((1 : ℝ) / 3) / (A ξ) ^ ((1 : ℝ) / 4)
    have hmain := hshifted x (s * ξ.1, s * ξ.2) t ht
    rw [optimal_eta_exponent_eq hA_hom hKθ_pos ht hp_pos_x hAξ_pos hξ_eq rfl] at hmain
    have hexp_le : -(Φ θ * (p x) ^ ((4 : ℝ) / 3) / t ^ ((1 : ℝ) / 3)) ≤
        -((Φ 0 - ε) * (p x) ^ ((4 : ℝ) / 3) / t ^ ((1 : ℝ) / 3)) :=
      neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hΦ_ge (Real.rpow_nonneg hp_pos_x.le _)) (by positivity))
    rw [hΦ0] at hexp_le
    exact hmain.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))

/-- Strict positivity of the real part of `quarticFourierKernel A (0, 0) t` whenever
$\xi \mapsto e^{-t A(\xi)}$ is integrable on $\mathbb{R}^2$. -/
theorem quarticFourierKernel_zero_re_pos {A : ℝ × ℝ → ℝ} {t : ℝ}
    (hint : Integrable (fun ξ : ℝ × ℝ ↦ Real.exp (-t * A ξ))) :
    0 < (quarticFourierKernel A (0, 0) t).re := by
  have hreal : (quarticFourierKernel A (0, 0) t).re =
      (1 / (2 * Real.pi) ^ 2) * ∫ ξ : ℝ × ℝ, Real.exp (-t * A ξ) := by
    rw [quarticFourierKernel_def]
    have hfun : (fun ξ : ℝ × ℝ ↦ Complex.exp (Complex.I * ((ξ.1 : ℂ) * (0 : ℝ) +
          (ξ.2 : ℂ) * (0 : ℝ)) - (t : ℂ) * (A ξ : ℂ))) =
        fun ξ : ℝ × ℝ ↦ ((Real.exp (-t * A ξ) : ℝ) : ℂ) := by
      ext ξ; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hfun, integral_complex_ofReal,
      show (1 / (2 * ↑Real.pi) ^ 2 : ℂ) = ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_mul, ofReal_re]
  rw [hreal]
  exact mul_pos (by positivity) (MeasureTheory.integral_exp_pos hint)

/-- Nontriviality of `quarticFourierKernel A (0, 0) t` whenever $\xi \mapsto e^{-t A(\xi)}$ is
integrable on $\mathbb{R}^2$. -/
theorem quarticFourierKernel_zero_ne_zero {A : ℝ × ℝ → ℝ} {t : ℝ}
    (hint : Integrable (fun ξ : ℝ × ℝ ↦ Real.exp (-t * A ξ))) :
    quarticFourierKernel A (0, 0) t ≠ 0 := fun h ↦ by
  have hpos := quarticFourierKernel_zero_re_pos hint
  rw [h, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-! ### Davies–Barbatis Gaussian Heat-Kernel Bound Predicate and Witnesses -/

/-- Structural Davies–Barbatis Gaussian heat-kernel bound property for a variable-coefficient
fourth-order planar parabolic operator with real symbol `A`, complexification `AC`, and Lipschitz
coefficient approximation defect `D`: whenever $k_0 > 0$ satisfies
$\mathrm{Re}\,A(x, \xi + i\eta) \ge -k_0 A(x, \eta)$ for all $x \in \Omega$ and
$\xi, \eta \in \mathbb{R}^2$, for every $\varepsilon > 0$ there exists $c_\varepsilon > 0$ (uniform
in $M > 0$) such that for every $M > 0$ there exists $c_{\varepsilon, M} \in \mathbb{R}$ for which
the kernel `G` satisfies the Gaussian upper bound with exponential constant
$3 \cdot 4^{-4/3} k_0^{-1/3} - c D - \varepsilon$ and regularized Davies distance $d_M(x, x')$. -/
def SatisfiesDaviesBarbatisBound (Ω : Set (ℝ × ℝ))
    (A : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (AC : (ℝ × ℝ) → (ℂ × ℂ) → ℂ) (D : ℝ)
    (G : (ℝ × ℝ) → (ℝ × ℝ) → ℝ → ℂ) (c : ℝ) : Prop :=
  ∀ k₀ : ℝ, 0 < k₀ →
    (∀ x ∈ Ω, ∀ ξ η : ℝ × ℝ,
      -k₀ * A x η ≤ (AC x (ξ.1 + η.1 * I, ξ.2 + η.2 * I)).re) →
    ∀ ε > 0, ∃ cε > 0, ∀ M > 0, ∃ cεM : ℝ, ∀ x ∈ Ω, ∀ x' ∈ Ω, ∀ t > 0,
      ‖G x x' t‖ ≤ cε * t ^ (-(1 : ℝ) / 2) *
        Real.exp (-((3 * (4 : ℝ) ^ (-(4 : ℝ) / 3) * k₀ ^ (-(1 : ℝ) / 3) - c * D - ε) *
          (daviesDistM Ω A M x x') ^ ((4 : ℝ) / 3) / t ^ ((1 : ℝ) / 3)) + cεM * t)

@[simp] theorem satisfiesDaviesBarbatisBound_iff (Ω : Set (ℝ × ℝ))
    (A : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (AC : (ℝ × ℝ) → (ℂ × ℂ) → ℂ) (D : ℝ)
    (G : (ℝ × ℝ) → (ℝ × ℝ) → ℝ → ℂ) (c : ℝ) :
    SatisfiesDaviesBarbatisBound Ω A AC D G c ↔
      ∀ k₀ : ℝ, 0 < k₀ →
        (∀ x ∈ Ω, ∀ ξ η : ℝ × ℝ,
          -k₀ * A x η ≤ (AC x (ξ.1 + η.1 * I, ξ.2 + η.2 * I)).re) →
        ∀ ε > 0, ∃ cε > 0, ∀ M > 0, ∃ cεM : ℝ, ∀ x ∈ Ω, ∀ x' ∈ Ω, ∀ t > 0,
          ‖G x x' t‖ ≤ cε * t ^ (-(1 : ℝ) / 2) *
            Real.exp (-((3 * (4 : ℝ) ^ (-(4 : ℝ) / 3) * k₀ ^ (-(1 : ℝ) / 3) - c * D - ε) *
              (daviesDistM Ω A M x x') ^ ((4 : ℝ) / 3) / t ^ ((1 : ℝ) / 3)) + cεM * t) :=
  Iff.rfl

/-- Unconditional verification of `SatisfiesDaviesBarbatisBound` on $\mathbb{R}^2$ (with zero
Lipschitz defect $D = 0$) for any constant-coefficient fourth-order Fourier kernel satisfying
homogeneity, evenness, coercivity, strip decay, and dual-norm attainment. -/
theorem quarticFourierKernel_satisfiesDaviesBarbatisBound {A : ℝ × ℝ → ℝ} {AC : ℂ × ℂ → ℂ}
    {p : ℝ × ℝ → ℝ}
    (hA0 : A (0, 0) = 0) (hA_nn : ∀ η : ℝ × ℝ, 0 ≤ A η) (hA_even : ∀ η : ℝ × ℝ, A (-η) = A η)
    (hA_hom : ∀ (r : ℝ) (η : ℝ × ℝ), A (r * η.1, r * η.2) = r ^ 4 * A η)
    (hAC_real : ∀ ξ : ℝ × ℝ, AC (ξ.1, ξ.2) = (A ξ : ℂ))
    (hAC_diff₁ : ∀ z₂ : ℂ, Differentiable ℂ (fun z₁ ↦ AC (z₁, z₂)))
    (hAC_diff₂ : ∀ z₁ : ℂ, Differentiable ℂ (fun z₂ ↦ AC (z₁, z₂)))
    (hstrip : ∀ (x η : ℝ × ℝ) {t : ℝ}, 0 < t →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ ξ₁ ξ₂ : ℝ, ∀ y₁ ∈ Set.uIcc 0 η.1, ∀ y₂ ∈ Set.uIcc 0 η.2,
          ‖Complex.exp (Complex.I * (((ξ₁ : ℂ) + (y₁ : ℂ) * I) * (x.1 : ℂ) +
            ((ξ₂ : ℂ) + (y₂ : ℂ) * I) * (x.2 : ℂ)) -
            (t : ℂ) * AC ((ξ₁ : ℂ) + (y₁ : ℂ) * I, (ξ₂ : ℂ) + (y₂ : ℂ) * I))‖ ≤
            C * Real.exp (-c * (ξ₁ ^ 2 + ξ₂ ^ 2)))
    (hquart : ∃ c₁ > 0, ∃ C₂ > 0, ∀ ξ η : ℝ × ℝ,
      c₁ * (ξ.1 ^ 4 + ξ.2 ^ 4) - C₂ * A η ≤ (AC (ξ.1 + η.1 * I, ξ.2 + η.2 * I)).re)
    (hp0 : p (0, 0) = 0) (hp_nn : ∀ x : ℝ × ℝ, 0 ≤ p x)
    (hp_pos : ∀ x : ℝ × ℝ, x ≠ (0, 0) → 0 < p x)
    (hpair : ∀ x η : ℝ × ℝ, x.1 * η.1 + x.2 * η.2 ≤ p x * (A η) ^ ((1 : ℝ) / 4))
    (hatt : ∀ x : ℝ × ℝ, ∃ ξ : ℝ × ℝ, 0 < A ξ ∧
      p x = (x.1 * ξ.1 + x.2 * ξ.2) / (A ξ) ^ ((1 : ℝ) / 4))
    (c : ℝ) :
    SatisfiesDaviesBarbatisBound Set.univ (fun _ ↦ A) (fun _ ↦ AC) 0
      (fun x x' t ↦ quarticFourierKernel A (x - x') t) c := by
  intro k₀ hk₀ hA_lb ε hε
  set σ₀ : ℝ := 3 * (4 : ℝ) ^ (-(4 : ℝ) / 3) * k₀ ^ (-(1 : ℝ) / 3)
  set ε' : ℝ := min ε (σ₀ / 2)
  have hε'_pos : 0 < ε' := lt_min hε (half_pos (by positivity))
  obtain ⟨cε, hcε, hbound⟩ := norm_quarticFourierKernel_le_gaussian hA0 hA_hom hAC_real
    hAC_diff₁ hAC_diff₂ hstrip hquart hp0 hp_pos hatt hk₀ (hA_lb (0, 0) trivial) hε'_pos
  refine ⟨cε, hcε, fun M hM ↦ ⟨0, fun x _ x' _ t ht ↦ ?_⟩⟩
  rw [mul_zero, sub_zero, zero_mul, add_zero]
  have hA0_le : ∀ y ∈ (Set.univ : Set (ℝ × ℝ)), A (0, 0) ≤ 1 := fun _ _ ↦ by linarith
  have hbdd_f := finslerDist_univ_bddAbove_of_dual_bound (hp_nn (x - x')) hA_nn hA_even
    (hpair (x - x'))
  have hdM_le : daviesDistM Set.univ (fun _ ↦ A) M x x' ≤ p (x - x') := by
    rw [← finslerDist_univ_eq_of_dual_attained (hp_nn (x - x')) (by linarith) hA_nn hA_even
      hA_hom (hpair (x - x')) (hatt (x - x'))]
    exact daviesDistM_le_finslerDist isOpen_univ convex_univ hA0_le hM.le x x' hbdd_f
  have hdM_nn : 0 ≤ daviesDistM Set.univ (fun _ ↦ A) M x x' :=
    daviesDistM_nonneg hA0_le hM.le x x'
      (hbdd_f.mono (daviesDistM_set_subset_finslerDist_set isOpen_univ convex_univ _ M x x'))
  have hprod_le :
      (σ₀ - ε) * (daviesDistM Set.univ (fun _ ↦ A) M x x') ^ ((4 : ℝ) / 3) ≤
        (σ₀ - ε') * (p (x - x')) ^ ((4 : ℝ) / 3) :=
    (mul_le_mul_of_nonneg_right (by linarith [min_le_left ε (σ₀ / 2)])
      (Real.rpow_nonneg hdM_nn _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdM_nn hdM_le (by positivity))
        (by linarith [min_le_right ε (σ₀ / 2)]))
  refine (hbound (x - x') t ht).trans ?_
  gcongr

/-! ### Biharmonic Specialization and Non-Vacuity Witnesses -/

/-- Real planar biharmonic symbol $A_{\Delta^2}(\xi) = (\xi_1^2 + \xi_2^2)^2$. -/
def biharmonicSymbol (ξ : ℝ × ℝ) : ℝ := (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2

/-- Complexified planar biharmonic symbol $A_{\Delta^2}(z) = (z_1^2 + z_2^2)^2$. -/
def biharmonicSymbolC (z : ℂ × ℂ) : ℂ := (z.1 ^ 2 + z.2 ^ 2) ^ 2

@[simp] theorem biharmonicSymbol_def (ξ : ℝ × ℝ) :
    biharmonicSymbol ξ = (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2 := rfl

@[simp] theorem biharmonicSymbolC_def (z : ℂ × ℂ) :
    biharmonicSymbolC z = (z.1 ^ 2 + z.2 ^ 2) ^ 2 := rfl

private lemma biharmonicSymbolC_re_eq (ξ η : ℝ × ℝ) :
    (biharmonicSymbolC (ξ.1 + η.1 * I, ξ.2 + η.2 * I)).re =
      (ξ.1 ^ 2 + ξ.2 ^ 2 - (η.1 ^ 2 + η.2 ^ 2)) ^ 2 - 4 * (ξ.1 * η.1 + ξ.2 * η.2) ^ 2 := by
  simp only [biharmonicSymbolC_def, sq, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im,
    I_re, I_im]; ring

private lemma biharmonicSymbolC_re_ge_quartic (ξ η : ℝ × ℝ) :
    (1 / 2 : ℝ) * (ξ.1 ^ 4 + ξ.2 ^ 4) - 19 * biharmonicSymbol η ≤
      (biharmonicSymbolC (ξ.1 + η.1 * I, ξ.2 + η.2 * I)).re := by
  rw [biharmonicSymbolC_re_eq, biharmonicSymbol_def]
  set Rξ : ℝ := ξ.1 ^ 2 + ξ.2 ^ 2
  set Rη : ℝ := η.1 ^ 2 + η.2 ^ 2
  have hcs : (ξ.1 * η.1 + ξ.2 * η.2) ^ 2 ≤ Rξ * Rη := by
    have : Rξ * Rη - (ξ.1 * η.1 + ξ.2 * η.2) ^ 2 = (ξ.1 * η.2 - ξ.2 * η.1) ^ 2 := by
      simp only [Rξ, Rη]; ring
    nlinarith [sq_nonneg (ξ.1 * η.2 - ξ.2 * η.1)]
  have h1 : (Rξ - Rη) ^ 2 - 4 * (Rξ * Rη) = (1 / 2) * Rξ ^ 2 - 19 * Rη ^ 2 +
      (1 / 2) * (Rξ - 6 * Rη) ^ 2 + 2 * Rη ^ 2 := by ring
  have h2 : ξ.1 ^ 4 + ξ.2 ^ 4 ≤ Rξ ^ 2 := by
    nlinarith [sq_nonneg (ξ.1 * ξ.2), show Rξ ^ 2 - (ξ.1 ^ 4 + ξ.2 ^ 4) = 2 * (ξ.1 * ξ.2) ^ 2 by
      simp only [Rξ]; ring]
  nlinarith [sq_nonneg (Rξ - 6 * Rη), sq_nonneg Rη]

/-- Positive witness for `admissibleSubClass`: the zero function belongs to
$\mathcal{E}_{A_{\Delta^2}, 1}(\mathbb{R}^2)$. -/
theorem zero_mem_admissibleSubClass_witness :
    (fun _ : ℝ × ℝ ↦ (0 : ℝ)) ∈
      admissibleSubClass Set.univ (fun _ ↦ biharmonicSymbol) 1 :=
  const_mem_admissibleSubClass (fun _ _ ↦ by norm_num [biharmonicSymbol_def]) zero_le_one 0

/-- Negative witness for `admissibleSubClass`: the unbounded linear function $y \mapsto y_1$
does not belong to $\mathcal{E}_{A_{\Delta^2}, 1}(\mathbb{R}^2)$. -/
theorem fst_notMem_admissibleSubClass_witness :
    (fun y : ℝ × ℝ ↦ y.1) ∉
      admissibleSubClass Set.univ (fun _ ↦ biharmonicSymbol) 1 := by
  rw [mem_admissibleSubClass_iff, mem_admissibleTestClass_iff]
  rintro ⟨⟨_, ⟨C₀, hC₀⟩, _, _⟩, _, _⟩
  have h := hC₀ (|C₀| + 1, 0) trivial
  rw [abs_of_pos (by positivity : 0 < |C₀| + 1)] at h
  linarith [le_abs_self C₀]

private lemma biharmonic_strip_decay (x η : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧
      ∀ ξ₁ ξ₂ : ℝ, ∀ y₁ ∈ Set.uIcc 0 η.1, ∀ y₂ ∈ Set.uIcc 0 η.2,
        ‖Complex.exp (Complex.I * (((ξ₁ : ℂ) + (y₁ : ℂ) * I) * (x.1 : ℂ) +
          ((ξ₂ : ℂ) + (y₂ : ℂ) * I) * (x.2 : ℂ)) -
          (t : ℂ) * biharmonicSymbolC ((ξ₁ : ℂ) + (y₁ : ℂ) * I, (ξ₂ : ℂ) + (y₂ : ℂ) * I))‖ ≤
          C * Real.exp (-c₀ * (ξ₁ ^ 2 + ξ₂ ^ 2)) := by
  set R : ℝ := max |η.1| |η.2|
  have hR_le : ∀ {y b : ℝ}, y ∈ Set.uIcc 0 b → |y| ≤ |b| := fun hy ↦ by
    rcases Set.mem_uIcc.mp hy with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]; exact h1
    · rw [abs_of_nonpos h1, abs_of_nonpos (h0.trans h1)]; linarith
  refine ⟨Real.exp ((|x.1| + |x.2|) * R + 19 * t * (2 * R ^ 2) ^ 2 + t / 2), t / 4,
    Real.exp_pos _, by positivity, fun ξ₁ ξ₂ y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hy1 : |y₁| ≤ R := (hR_le hy₁).trans (le_max_left _ _)
  have hy2 : |y₂| ≤ R := (hR_le hy₂).trans (le_max_right _ _)
  have hy_sq : y₁ ^ 2 + y₂ ^ 2 ≤ 2 * R ^ 2 := by
    rw [← sq_abs y₁, ← sq_abs y₂]
    nlinarith [pow_le_pow_left₀ (abs_nonneg y₁) hy1 2, pow_le_pow_left₀ (abs_nonneg y₂) hy2 2]
  have hlin : -(x.1 * y₁ + x.2 * y₂) ≤ (|x.1| + |x.2|) * R := by
    have h1 : -(x.1 * y₁) ≤ |x.1| * R :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy1 (abs_nonneg _))
    have h2 : -(x.2 * y₂) ≤ |x.2| * R :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy2 (abs_nonneg _))
    linarith
  have hquart_y : (1 / 2 : ℝ) * (ξ₁ ^ 4 + ξ₂ ^ 4) - 19 * (2 * R ^ 2) ^ 2 ≤
      (biharmonicSymbolC (ξ₁ + y₁ * I, ξ₂ + y₂ * I)).re := by
    have hq := biharmonicSymbolC_re_ge_quartic (ξ₁, ξ₂) (y₁, y₂)
    rw [biharmonicSymbol_def] at hq
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ y₁ ^ 2 + y₂ ^ 2) hy_sq 2]
  rw [Complex.norm_exp, ← Real.exp_add]; apply Real.exp_le_exp.mpr
  have hre : (Complex.I * (((ξ₁ : ℂ) + (y₁ : ℂ) * I) * (x.1 : ℂ) +
      ((ξ₂ : ℂ) + (y₂ : ℂ) * I) * (x.2 : ℂ)) -
      (t : ℂ) * biharmonicSymbolC ((ξ₁ : ℂ) + (y₁ : ℂ) * I, (ξ₂ : ℂ) + (y₂ : ℂ) * I)).re =
      -(x.1 * y₁ + x.2 * y₂) - t * (biharmonicSymbolC (ξ₁ + y₁ * I, ξ₂ + y₂ * I)).re := by
    simp only [sub_re, mul_re, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_im,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one]; ring
  rw [hre]; nlinarith [sq_nonneg (ξ₁ ^ 2 - 1 / 2), sq_nonneg (ξ₂ ^ 2 - 1 / 2)]

/-- Positive nontrivial witness for `SatisfiesDaviesBarbatisBound`: the planar biharmonic
fundamental solution `quarticFourierKernel biharmonicSymbol (x - x') t` unconditionally satisfies
the Davies–Barbatis Gaussian bound on $\mathbb{R}^2$. -/
theorem biharmonicKernel_satisfiesDaviesBarbatisBound_witness (c : ℝ) :
    SatisfiesDaviesBarbatisBound Set.univ (fun _ ↦ biharmonicSymbol) (fun _ ↦ biharmonicSymbolC) 0
      (fun x x' t ↦ quarticFourierKernel biharmonicSymbol (x - x') t) c := by
  let p : ℝ × ℝ → ℝ := fun x ↦ Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
  have hA_rpow : ∀ η : ℝ × ℝ, (biharmonicSymbol η) ^ ((1 : ℝ) / 4) = p η := fun η ↦ by
    simp only [biharmonicSymbol_def, p]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (η.1 ^ 2 + η.2 ^ 2) 2,
      ← Real.rpow_mul (by positivity)]; norm_num
  have hpos_of_ne : ∀ {x : ℝ × ℝ}, x ≠ (0, 0) → 0 < x.1 ^ 2 + x.2 ^ 2 := fun {x} hx ↦ by
    by_contra hle; exact hx (Prod.ext (by nlinarith [sq_nonneg x.1, sq_nonneg x.2])
      (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]))
  refine quarticFourierKernel_satisfiesDaviesBarbatisBound (p := p)
    (by simp) (fun η ↦ by simp only [biharmonicSymbol_def]; positivity)
    (fun η ↦ by simp [biharmonicSymbol_def]) (fun r η ↦ by simp only [biharmonicSymbol_def]; ring)
    (fun ξ ↦ by simp only [biharmonicSymbolC_def, biharmonicSymbol_def]; push_cast; rfl)
    (fun z₂ ↦ by simp only [biharmonicSymbolC_def]; fun_prop)
    (fun z₁ ↦ by simp only [biharmonicSymbolC_def]; fun_prop) biharmonic_strip_decay
    ⟨1 / 2, by positivity, 19, by positivity, biharmonicSymbolC_re_ge_quartic⟩
    (by simp [p]) (fun _ ↦ Real.sqrt_nonneg _) (fun _ hx ↦ Real.sqrt_pos.mpr (hpos_of_ne hx))
    (fun x η ↦ by
      rw [hA_rpow]; simp only [p]; rw [← Real.sqrt_mul (by positivity)]
      exact (le_abs_self _).trans (by
        rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x.1 * η.2 - x.2 * η.1)])))
    (fun x ↦ by
      by_cases hx : x = (0, 0)
      · subst hx; exact ⟨(1, 0), by norm_num [biharmonicSymbol_def], by simp [p]⟩
      · refine ⟨x, by simp only [biharmonicSymbol_def]; exact sq_pos_of_pos (hpos_of_ne hx), ?_⟩
        rw [hA_rpow]; simp only [p]
        rw [eq_div_iff (Real.sqrt_pos.mpr (hpos_of_ne hx)).ne',
          Real.mul_self_sqrt (hpos_of_ne hx).le]; ring)
    c

/-- Nontriviality witness: the planar biharmonic fundamental solution is strictly nonzero at
$(x, t) = ((0, 0), 1)$. -/
theorem biharmonicKernel_zero_ne_zero_witness :
    quarticFourierKernel biharmonicSymbol (0, 0) 1 ≠ 0 := by
  refine quarticFourierKernel_zero_ne_zero ?_
  have hint1 : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 4)) := by
    simpa using integrable_exp_neg_mul_pow_four (a := 1) one_pos
  have hcont : Continuous (fun ξ : ℝ × ℝ ↦ Real.exp (-1 * biharmonicSymbol ξ)) := by
    simp only [biharmonicSymbol_def]; fun_prop
  refine (hint1.mul_prod hint1).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by simp only [biharmonicSymbol_def]; nlinarith [sq_nonneg (ξ.1 * ξ.2)])

/-- Negative witness for `SatisfiesDaviesBarbatisBound`: the super-exponentially growing kernel
$G(x, x', t) = e^{t^2}$ fails the Davies–Barbatis bound for the planar biharmonic symbol on
$\mathbb{R}^2$. -/
theorem exp_sq_not_satisfiesDaviesBarbatisBound_witness :
    ¬ SatisfiesDaviesBarbatisBound Set.univ (fun _ ↦ biharmonicSymbol) (fun _ ↦ biharmonicSymbolC) 0
      (fun _ _ t ↦ (Real.exp (t ^ 2) : ℂ)) 1 := by
  intro hGB
  have hbih_lb : ∀ x ∈ (Set.univ : Set (ℝ × ℝ)), ∀ ξ η : ℝ × ℝ,
      -8 * biharmonicSymbol η ≤ (biharmonicSymbolC (ξ.1 + η.1 * I, ξ.2 + η.2 * I)).re := by
    intro _ _ ξ η; rw [biharmonicSymbolC_re_eq, biharmonicSymbol_def]
    have hcs : (ξ.1 * η.1 + ξ.2 * η.2) ^ 2 ≤ (ξ.1 ^ 2 + ξ.2 ^ 2) * (η.1 ^ 2 + η.2 ^ 2) := by
      nlinarith [sq_nonneg (ξ.1 * η.2 - ξ.2 * η.1)]
    nlinarith [sq_nonneg (ξ.1 ^ 2 + ξ.2 ^ 2 - 3 * (η.1 ^ 2 + η.2 ^ 2))]
  obtain ⟨cε, hcε, hM⟩ := hGB 8 (by norm_num) hbih_lb 1 one_pos
  obtain ⟨cεM, hbound⟩ := hM 1 one_pos
  let t : ℝ := max 1 (|cεM| + |cε| + 2)
  have ht_ge1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht_ge1
  have hb := hbound (0, 0) trivial (0, 0) trivial t ht_pos
  rw [daviesDistM_self, Real.zero_rpow (by norm_num), mul_zero, zero_div, neg_zero, zero_add,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hb
  have ht_pow_le : t ^ (-(1 : ℝ) / 2) ≤ 1 := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg ht_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow ht_ge1 (by norm_num))
  have hcε_le_exp : cε ≤ Real.exp t :=
    (by linarith [le_max_right 1 (|cεM| + |cε| + 2), abs_nonneg cεM, le_abs_self cε] :
      cε ≤ t + 1).trans (Real.add_one_le_exp t)
  have hle : cε * t ^ (-(1 : ℝ) / 2) * Real.exp (cεM * t) ≤ Real.exp ((cεM + 1) * t) := by
    calc cε * t ^ (-(1 : ℝ) / 2) * Real.exp (cεM * t)
      _ ≤ cε * 1 * Real.exp (cεM * t) := by gcongr
      _ ≤ Real.exp t * Real.exp (cεM * t) := by rw [mul_one]; gcongr
      _ = Real.exp ((cεM + 1) * t) := by rw [← Real.exp_add]; congr 1; ring
  have hexp_lt : Real.exp ((cεM + 1) * t) < Real.exp (t ^ 2) := Real.exp_lt_exp.mpr <| by
    have : cεM + 1 < t := by
      linarith [le_max_right 1 (|cεM| + |cε| + 2), le_abs_self cεM, abs_nonneg cε]
    nlinarith
  linarith

end TauCeti.PDE
