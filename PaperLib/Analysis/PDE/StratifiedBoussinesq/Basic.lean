module

public import PaperLib.Analysis.Fourier.StripBasis.Basic
public import PaperLib.Analysis.Sobolev.PeriodicStrip.Basic
public import PaperLib.Analysis.Sobolev.PeriodicStrip.Operators
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Linearly Stratified Boussinesq Equations on a Horizontally Periodic Strip

Physical-space differential operators, periodic horizontal integration by parts and divergence
identities, classical global solutions, spatial-average conservation and damping laws, high-order
boundary compatibility, modal vertical boundary vanishing, Sobolev-space energy and decay
predicates, and positive/negative solution witnesses for the linearly stratified Boussinesq system
on $\Omega_k = \mathbb{T}^k \times [-1, 1]$ with linear damping ($\alpha = 0$) or viscous
diffusion and stress-free boundary conditions ($\alpha = 1$).
-/

open MeasureTheory Complex
open scoped BigOperators ENNReal ContDiff Topology

public section

namespace StratifiedBoussinesq

open StripFourier PeriodicStrip

variable {k : ℕ}

/-! ### Section 1: Physical-Space Differential Operators on `StripDomain k` -/

/-- Horizontal partial derivative $\partial_j f(x_h, z)$ along $j \in \mathrm{Fin}\,k$. -/
noncomputable def horizDerivPhys (j : Fin k) (f : StripDomain k → ℝ) (x : StripDomain k) : ℝ :=
  deriv (fun s : ℝ ↦ f (Function.update x.1 j (x.1 j + (s : AddCircle (1 : ℝ))), x.2)) 0

theorem horizDerivPhys_def (j : Fin k) (f : StripDomain k → ℝ) (x : StripDomain k) :
    horizDerivPhys j f x = deriv (fun s : ℝ ↦
      f (Function.update x.1 j (x.1 j + (s : AddCircle (1 : ℝ))), x.2)) 0 := by rfl

/-- Vertical partial derivative $\partial_z f(x_h, z)$ on $\mathbb{T}^k \times \mathbb{R}$. -/
noncomputable def vertDerivPhys (f : StripDomain k → ℝ) (x : StripDomain k) : ℝ :=
  deriv (fun z : ℝ ↦ f (x.1, z)) x.2

theorem vertDerivPhys_def (f : StripDomain k → ℝ) (x : StripDomain k) :
    vertDerivPhys f x = deriv (fun z : ℝ ↦ f (x.1, z)) x.2 := by rfl

/-- Iterated vertical derivative $\partial_z^n f(x_h, z)$ of order $n \in \mathbb{N}$. -/
noncomputable def iterVertDerivPhys (n : ℕ) (f : StripDomain k → ℝ) (x : StripDomain k) : ℝ :=
  iteratedDeriv n (fun z : ℝ ↦ f (x.1, z)) x.2

theorem iterVertDerivPhys_def (n : ℕ) (f : StripDomain k → ℝ) (x : StripDomain k) :
    iterVertDerivPhys n f x = iteratedDeriv n (fun z : ℝ ↦ f (x.1, z)) x.2 := by rfl

/-- Horizontal Laplacian $\Delta_h f = \sum_{j=1}^k \partial_j^2 f$ in physical space. -/
noncomputable def horizLaplacianPhys (f : StripDomain k → ℝ) (x : StripDomain k) : ℝ :=
  ∑ j : Fin k, horizDerivPhys j (horizDerivPhys j f) x

theorem horizLaplacianPhys_def (f : StripDomain k → ℝ) (x : StripDomain k) :
    horizLaplacianPhys f x = ∑ j : Fin k, horizDerivPhys j (horizDerivPhys j f) x := by rfl

/-- Full spatial Laplacian $\Delta f = \Delta_h f + \partial_z^2 f$ in physical space. -/
noncomputable def laplacianPhys (f : StripDomain k → ℝ) (x : StripDomain k) : ℝ :=
  horizLaplacianPhys f x + iterVertDerivPhys 2 f x

theorem laplacianPhys_def (f : StripDomain k → ℝ) (x : StripDomain k) :
    laplacianPhys f x = horizLaplacianPhys f x + iterVertDerivPhys 2 f x := by rfl

/-- Physical-space divergence $\nabla \cdot v = \sum_j \partial_j v_j + \partial_z v_d$. -/
noncomputable def divPhys (vh : Fin k → StripDomain k → ℝ) (vd : StripDomain k → ℝ)
    (x : StripDomain k) : ℝ := (∑ j : Fin k, horizDerivPhys j (vh j) x) + vertDerivPhys vd x

theorem divPhys_def (vh : Fin k → StripDomain k → ℝ) (vd : StripDomain k → ℝ) (x : StripDomain k) :
    divPhys vh vd x = (∑ j : Fin k, horizDerivPhys j (vh j) x) + vertDerivPhys vd x := by rfl

/-- Physical-space advection $(v \cdot \nabla) f = \sum_j v_j \partial_j f + v_d \partial_z f$. -/
noncomputable def advectPhys (vh : Fin k → StripDomain k → ℝ) (vd f : StripDomain k → ℝ)
    (x : StripDomain k) : ℝ :=
  (∑ j : Fin k, vh j x * horizDerivPhys j f x) + vd x * vertDerivPhys f x

theorem advectPhys_def (vh : Fin k → StripDomain k → ℝ) (vd f : StripDomain k → ℝ)
    (x : StripDomain k) : advectPhys vh vd f x =
      (∑ j : Fin k, vh j x * horizDerivPhys j f x) + vd x * vertDerivPhys f x := by rfl

/-- Dissipation operator for $\alpha \in \{0, 1\}$: linear damping $f$ when $\alpha = 0$, and
viscous diffusion $-\Delta f$ otherwise. -/
noncomputable def dissipPhys (α : ℕ) (f : StripDomain k → ℝ) (x : StripDomain k) : ℝ :=
  if α = 0 then f x else -laplacianPhys f x

theorem dissipPhys_def (α : ℕ) (f : StripDomain k → ℝ) (x : StripDomain k) :
    dissipPhys α f x = if α = 0 then f x else -laplacianPhys f x := by rfl

@[simp] theorem horizDerivPhys_zero (j : Fin k) (x : StripDomain k) :
    horizDerivPhys j (0 : StripDomain k → ℝ) x = 0 := by
  rw [horizDerivPhys_def]; exact deriv_const 0 0

@[simp] theorem horizDerivPhys_const (j : Fin k) (c : ℝ) (x : StripDomain k) :
    horizDerivPhys j (fun _ ↦ c) x = 0 := by rw [horizDerivPhys_def]; exact deriv_const 0 c

theorem horizDerivPhys_of_indep_horiz (j : Fin k) (g : ℝ → ℝ) (x : StripDomain k) :
    horizDerivPhys j (fun y ↦ g y.2) x = 0 := by
  rw [horizDerivPhys_def]; exact deriv_const 0 (g x.2)

theorem horizDerivPhys_eq_zero_of_slice_const (j : Fin k) {f : StripDomain k → ℝ}
    {x : StripDomain k} {c : ℝ} (h : ∀ xh : UnitAddTorus (Fin k), f (xh, x.2) = c) :
    horizDerivPhys j f x = 0 := by
  rw [horizDerivPhys_def, show (fun s : ℝ ↦
    f (Function.update x.1 j (x.1 j + (s : AddCircle (1 : ℝ))), x.2)) = fun _ ↦ c from
    funext fun _ ↦ h _]; exact deriv_const 0 c

@[simp] theorem vertDerivPhys_zero (x : StripDomain k) :
    vertDerivPhys (0 : StripDomain k → ℝ) x = 0 := by
  rw [vertDerivPhys_def]; exact deriv_const x.2 0

@[simp] theorem vertDerivPhys_const (c : ℝ) (x : StripDomain k) :
    vertDerivPhys (fun _ ↦ c) x = 0 := by rw [vertDerivPhys_def]; exact deriv_const x.2 c

@[simp] theorem iterVertDerivPhys_zero_order (f : StripDomain k → ℝ) (x : StripDomain k) :
    iterVertDerivPhys 0 f x = f x := by rw [iterVertDerivPhys_def, iteratedDeriv_zero]

@[simp] theorem iterVertDerivPhys_one_order (f : StripDomain k → ℝ) (x : StripDomain k) :
    iterVertDerivPhys 1 f x = vertDerivPhys f x := by
  rw [iterVertDerivPhys_def, vertDerivPhys_def, iteratedDeriv_one]

theorem iterVertDerivPhys_succ (n : ℕ) (f : StripDomain k → ℝ) (x : StripDomain k) :
    iterVertDerivPhys (n + 1) f x = vertDerivPhys (iterVertDerivPhys n f) x := by
  rw [iterVertDerivPhys_def, vertDerivPhys_def, iteratedDeriv_succ]; rfl

theorem iterVertDerivPhys_two_eq (f : StripDomain k → ℝ) (x : StripDomain k) :
    iterVertDerivPhys 2 f x = vertDerivPhys (vertDerivPhys f) x := by
  rw [iterVertDerivPhys_succ]; congr 1; exact funext (iterVertDerivPhys_one_order f)

@[simp] theorem iterVertDerivPhys_const_succ (n : ℕ) (c : ℝ) (x : StripDomain k) :
    iterVertDerivPhys (n + 1) (fun _ ↦ c) x = 0 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iterVertDerivPhys_succ, show iterVertDerivPhys (n + 1) (fun _ : StripDomain k ↦ c) = 0
      from funext ih, vertDerivPhys_zero]

@[simp] theorem horizLaplacianPhys_const (c : ℝ) (x : StripDomain k) :
    horizLaplacianPhys (fun _ ↦ c) x = 0 := by
  rw [horizLaplacianPhys_def]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [show horizDerivPhys j (fun _ : StripDomain k ↦ c) = 0 from
      funext (horizDerivPhys_const j c), horizDerivPhys_zero]

@[simp] theorem laplacianPhys_const (c : ℝ) (x : StripDomain k) :
    laplacianPhys (fun _ ↦ c) x = 0 := by
  rw [laplacianPhys_def, horizLaplacianPhys_const, iterVertDerivPhys_const_succ, add_zero]

@[simp] theorem divPhys_zero (x : StripDomain k) :
    divPhys (0 : Fin k → StripDomain k → ℝ) (0 : StripDomain k → ℝ) x = 0 := by
  rw [divPhys_def, vertDerivPhys_zero, add_zero]; exact Finset.sum_eq_zero fun j _ ↦ by simp

@[simp] theorem advectPhys_zero (vh : Fin k → StripDomain k → ℝ) (vd : StripDomain k → ℝ)
    (x : StripDomain k) : advectPhys vh vd (0 : StripDomain k → ℝ) x = 0 := by
  rw [advectPhys_def, vertDerivPhys_zero, mul_zero, add_zero]
  exact Finset.sum_eq_zero fun j _ ↦ by simp

@[simp] theorem dissipPhys_zero_order (f : StripDomain k → ℝ) (x : StripDomain k) :
    dissipPhys 0 f x = f x := by rw [dissipPhys_def]; simp

@[simp] theorem dissipPhys_one_order (f : StripDomain k → ℝ) (x : StripDomain k) :
    dissipPhys 1 f x = -laplacianPhys f x := by rw [dissipPhys_def]; simp

theorem horizDerivPhys_mul (j : Fin k) {f g : StripDomain k → ℝ} {x : StripDomain k}
    (hf : DifferentiableAt ℝ (fun s : ℝ ↦
      f (Function.update x.1 j (x.1 j + (s : AddCircle (1 : ℝ))), x.2)) 0)
    (hg : DifferentiableAt ℝ (fun s : ℝ ↦
      g (Function.update x.1 j (x.1 j + (s : AddCircle (1 : ℝ))), x.2)) 0) :
    horizDerivPhys j (fun y ↦ f y * g y) x =
      horizDerivPhys j f x * g x + f x * horizDerivPhys j g x := by
  rw [horizDerivPhys_def, horizDerivPhys_def, horizDerivPhys_def]
  have h0 : Function.update x.1 j (x.1 j + ((0 : ℝ) : AddCircle (1 : ℝ))) = x.1 := by simp
  simpa only [h0, Prod.mk.eta] using deriv_fun_mul hf hg

theorem vertDerivPhys_mul {f g : StripDomain k → ℝ} {x : StripDomain k}
    (hf : DifferentiableAt ℝ (fun z : ℝ ↦ f (x.1, z)) x.2)
    (hg : DifferentiableAt ℝ (fun z : ℝ ↦ g (x.1, z)) x.2) :
    vertDerivPhys (fun y ↦ f y * g y) x = vertDerivPhys f x * g x + f x * vertDerivPhys g x := by
  rw [vertDerivPhys_def, vertDerivPhys_def, vertDerivPhys_def]
  simpa only [Prod.mk.eta] using deriv_fun_mul hf hg

/-- Product-rule rewriting of advection as divergence of a flux when $\nabla \cdot v = 0$. -/
theorem advectPhys_eq_div_mul {vh : Fin k → StripDomain k → ℝ} {vd f : StripDomain k → ℝ}
    {x : StripDomain k} (hdiv : divPhys vh vd x = 0)
    (hvh : ∀ j : Fin k, DifferentiableAt ℝ (fun s : ℝ ↦
      vh j (Function.update x.1 j (x.1 j + (s : AddCircle (1 : ℝ))), x.2)) 0)
    (hf_h : ∀ j : Fin k, DifferentiableAt ℝ (fun s : ℝ ↦
      f (Function.update x.1 j (x.1 j + (s : AddCircle (1 : ℝ))), x.2)) 0)
    (hvd : DifferentiableAt ℝ (fun z : ℝ ↦ vd (x.1, z)) x.2)
    (hf_v : DifferentiableAt ℝ (fun z : ℝ ↦ f (x.1, z)) x.2) :
    advectPhys vh vd f x = (∑ j : Fin k, horizDerivPhys j (fun y ↦ vh j y * f y) x) +
      vertDerivPhys (fun y ↦ vd y * f y) x := by
  have hsum : ∑ j : Fin k, horizDerivPhys j (fun y ↦ vh j y * f y) x =
      (∑ j : Fin k, horizDerivPhys j (vh j) x * f x) +
        ∑ j : Fin k, vh j x * horizDerivPhys j f x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ horizDerivPhys_mul j (hvh j) (hf_h j)
  rw [hsum, vertDerivPhys_mul hvd hf_v, advectPhys_def]; rw [divPhys_def] at hdiv
  linarith [show (∑ j : Fin k, horizDerivPhys j (vh j) x * f x) + vertDerivPhys vd x * f x = 0 by
    rw [← Finset.sum_mul, ← add_mul, hdiv, zero_mul]]

/-! ### Section 2: Regularity, Horizontal Integration by Parts, and Divergence Theorem -/

/-- The physical strip domain $\mathbb{T}^k \times [-1, 1] \subseteq \mathrm{StripDomain}\,k$. -/
def stripSet (k : ℕ) : Set (StripDomain k) := Set.univ ×ˢ Set.Icc (-1 : ℝ) 1

theorem stripSet_def (k : ℕ) : stripSet k = Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 := by rfl

theorem isCompact_stripSet (k : ℕ) : IsCompact (stripSet k) := isCompact_univ.prod isCompact_Icc

/-- Classical $C^1$ spatial regularity on the strip $\mathbb{T}^k \times [-1, 1]$. -/
structure IsStripC1 (f : StripDomain k → ℝ) : Prop where
  continuousOn : ContinuousOn f (stripSet k)
  horiz_diff : ∀ (j : Fin k) (xh : UnitAddTorus (Fin k)) (z : ℝ), z ∈ Set.Icc (-1 : ℝ) 1 →
    DifferentiableAt ℝ (fun s : ℝ ↦ f (Function.update xh j (xh j + (s : AddCircle (1 : ℝ))), z)) 0
  horiz_cont : ∀ j : Fin k, ContinuousOn (horizDerivPhys j f) (stripSet k)
  vert_diff : ∀ (xh : UnitAddTorus (Fin k)) (z : ℝ), z ∈ Set.Icc (-1 : ℝ) 1 →
    DifferentiableAt ℝ (fun ζ : ℝ ↦ f (xh, ζ)) z
  vert_cont : ContinuousOn (vertDerivPhys f) (stripSet k)

/-- Classical $C^2$ spatial regularity on the strip $\mathbb{T}^k \times [-1, 1]$. -/
structure IsStripC2 (f : StripDomain k → ℝ) : Prop where
  c1 : IsStripC1 f
  horiz_c1 : ∀ j : Fin k, IsStripC1 (horizDerivPhys j f)
  vert_c1 : IsStripC1 (vertDerivPhys f)

private lemma stripMeasure_eq_restrict (k : ℕ) :
    stripMeasure k =
      ((volume : Measure (UnitAddTorus (Fin k))).prod volume).restrict (stripSet k) := by
  rw [stripMeasure_def, stripSet_def, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma ae_mem_stripSet (k : ℕ) : ∀ᵐ x ∂(stripMeasure k), x ∈ stripSet k := by
  rw [stripMeasure_eq_restrict]; exact ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)

theorem integrable_of_continuousOn_stripSet {f : StripDomain k → ℝ}
    (hf : ContinuousOn f (stripSet k)) : Integrable f (stripMeasure k) := by
  rw [stripMeasure_eq_restrict]; exact hf.integrableOn_compact (isCompact_stripSet k)

theorem IsStripC1.integrable {f : StripDomain k → ℝ} (hf : IsStripC1 f) :
    Integrable f (stripMeasure k) := integrable_of_continuousOn_stripSet hf.continuousOn

theorem IsStripC1.integrable_horizDerivPhys {f : StripDomain k → ℝ} (hf : IsStripC1 f)
    (j : Fin k) : Integrable (horizDerivPhys j f) (stripMeasure k) :=
  integrable_of_continuousOn_stripSet (hf.horiz_cont j)

theorem IsStripC1.integrable_vertDerivPhys {f : StripDomain k → ℝ} (hf : IsStripC1 f) :
    Integrable (vertDerivPhys f) (stripMeasure k) :=
  integrable_of_continuousOn_stripSet hf.vert_cont

private lemma isStripC1_of_vert {g g' : ℝ → ℝ} (hg : ∀ z, HasDerivAt g (g' z) z)
    (hg_cont : Continuous g) (hg'_cont : Continuous g') :
    IsStripC1 (fun x : StripDomain k ↦ g x.2) where
  continuousOn := (hg_cont.comp continuous_snd).continuousOn
  horiz_diff := fun _ _ z _ ↦ by dsimp only; exact differentiableAt_const (g z)
  horiz_cont := fun j ↦ by
    rw [show horizDerivPhys j (fun y : StripDomain k ↦ g y.2) = fun _ ↦ 0 from
      funext (horizDerivPhys_of_indep_horiz j g)]; exact continuousOn_const
  vert_diff := fun _ z _ ↦ (hg z).differentiableAt
  vert_cont := by
    rw [show vertDerivPhys (fun y : StripDomain k ↦ g y.2) = fun y ↦ g' y.2 from
      funext fun y ↦ by rw [vertDerivPhys_def]; exact (hg y.2).deriv]
    exact (hg'_cont.comp continuous_snd).continuousOn

theorem IsStripC1.const (c : ℝ) : IsStripC1 (fun _ : StripDomain k ↦ c) :=
  isStripC1_of_vert (fun z ↦ hasDerivAt_const z c) continuous_const continuous_const

theorem IsStripC2.const (c : ℝ) : IsStripC2 (fun _ : StripDomain k ↦ c) where
  c1 := IsStripC1.const c
  horiz_c1 := fun j ↦ by
    rw [show horizDerivPhys j (fun _ : StripDomain k ↦ c) = fun _ ↦ 0 from
      funext (horizDerivPhys_const j c)]; exact IsStripC1.const 0
  vert_c1 := by
    rw [show vertDerivPhys (fun _ : StripDomain k ↦ c) = fun _ ↦ 0 from
      funext (vertDerivPhys_const c)]; exact IsStripC1.const 0

theorem IsStripC1.mul {f g : StripDomain k → ℝ} (hf : IsStripC1 f) (hg : IsStripC1 g) :
    IsStripC1 (fun x ↦ f x * g x) where
  continuousOn := hf.continuousOn.mul hg.continuousOn
  horiz_diff := fun j xh z hz ↦ (hf.horiz_diff j xh z hz).mul (hg.horiz_diff j xh z hz)
  horiz_cont := fun j ↦ (((hf.horiz_cont j).mul hg.continuousOn).add
    (hf.continuousOn.mul (hg.horiz_cont j))).congr fun x hx ↦
      horizDerivPhys_mul j (hf.horiz_diff j x.1 x.2 hx.2) (hg.horiz_diff j x.1 x.2 hx.2)
  vert_diff := fun xh z hz ↦ (hf.vert_diff xh z hz).mul (hg.vert_diff xh z hz)
  vert_cont := ((hf.vert_cont.mul hg.continuousOn).add (hf.continuousOn.mul hg.vert_cont)).congr
    fun x hx ↦ vertDerivPhys_mul (hf.vert_diff x.1 x.2 hx.2) (hg.vert_diff x.1 x.2 hx.2)

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuousOn_finset_sum' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} {S : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Fubini's theorem on the strip integrating horizontally first and vertically over $[-1, 1]$. -/
theorem stripIntegral_eq_iterated_vert {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : StripDomain k → E} (hf : Integrable f (stripMeasure k)) :
    stripIntegral f = ∫ z in (-1 : ℝ)..1, horizIntegral f z := by
  rw [stripMeasure_def] at hf
  rw [stripIntegral_def, stripMeasure_def, MeasureTheory.integral_prod_symm _ hf,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  simp_rw [← horizIntegral_def]

private lemma hasDerivAt_horiz_line (j : Fin k) {f : StripDomain k → ℝ} {xh : UnitAddTorus (Fin k)}
    {z : ℝ} (hdiff : ∀ y : UnitAddTorus (Fin k), DifferentiableAt ℝ (fun s : ℝ ↦
      f (Function.update y j (y j + (s : AddCircle (1 : ℝ))), z)) 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (Function.update xh j (t : AddCircle (1 : ℝ)), z))
      (horizDerivPhys j f (Function.update xh j (s : AddCircle (1 : ℝ)), z)) s := by
  set y : UnitAddTorus (Fin k) := Function.update xh j (s : AddCircle (1 : ℝ))
  have hbase : HasDerivAt (fun h : ℝ ↦
      f (Function.update y j (y j + (h : AddCircle (1 : ℝ))), z))
      (horizDerivPhys j f (y, z)) (s - s) := by
    rw [sub_self, horizDerivPhys_def]; exact (hdiff y).hasDerivAt
  have hcomp := HasDerivAt.comp (h := fun t : ℝ ↦ t - s) s hbase ((hasDerivAt_id s).sub_const s)
  rw [mul_one] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  have hupd : Function.update y j (y j + ((t - s : ℝ) : AddCircle (1 : ℝ))) =
      Function.update xh j (t : AddCircle (1 : ℝ)) := by
    rw [show y j = (s : AddCircle (1 : ℝ)) by simp [y], ← QuotientAddGroup.mk_add, add_sub_cancel]
    simp [y]
  exact congrArg (fun u ↦ f (u, z)) hupd.symm

/-- Periodic horizontal integration by parts: the torus integral of any horizontal derivative
of a $C^1$ periodic field vanishes identically. -/
theorem integral_horizDerivPhys_eq_zero (j : Fin k) {f : StripDomain k → ℝ} {z : ℝ}
    (hdiff : ∀ y : UnitAddTorus (Fin k), DifferentiableAt ℝ (fun s : ℝ ↦
      f (Function.update y j (y j + (s : AddCircle (1 : ℝ))), z)) 0)
    (hcont : Continuous (fun y : UnitAddTorus (Fin k) ↦ horizDerivPhys j f (y, z))) :
    horizIntegral (horizDerivPhys j f) z = 0 := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ m =>
    rw [horizIntegral_def, MeasureTheory.volume_pi]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ UnitAddCircle) j
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ (volume : Measure UnitAddCircle)) j
    rw [← hmp.symm.integral_comp'
      (g := fun y : UnitAddTorus (Fin (m + 1)) ↦ horizDerivPhys j f (y, z))]
    have hcont_symm : Continuous (e.symm : UnitAddCircle × (Fin m → UnitAddCircle) →
        UnitAddTorus (Fin (m + 1))) := continuous_pi fun i ↦ j.succAboveCases
      (by simpa [e] using continuous_fst)
      (fun r ↦ by simpa [e, Function.comp_def] using (continuous_apply r).comp continuous_snd) i
    have hint_symm : Integrable
        (fun p : UnitAddCircle × (Fin m → UnitAddCircle) ↦ horizDerivPhys j f (e.symm p, z))
        (volume.prod (Measure.pi fun _ : Fin m ↦ (volume : Measure UnitAddCircle))) :=
      (hcont.comp hcont_symm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_prod_symm
      (fun p : UnitAddCircle × (Fin m → UnitAddCircle) ↦ horizDerivPhys j f (e.symm p, z))
      hint_symm]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
    have hupd : ∀ u : UnitAddCircle, e.symm (u, x') = Function.update (e.symm (0, x')) j u :=
      fun u ↦ funext fun i ↦ j.succAboveCases (by simp [e])
        (fun r ↦ by simp [e, Fin.insertNthEquiv_apply]) i
    dsimp only
    rw [show (fun u ↦ horizDerivPhys j f (e.symm (u, x'), z)) =
      fun u ↦ horizDerivPhys j f (Function.update (e.symm (0, x')) j u, z) from
        funext fun u ↦ by rw [hupd u]]
    have hper := UnitAddCircle.intervalIntegral_preimage (0 : ℝ)
      (fun u : UnitAddCircle ↦ horizDerivPhys j f (Function.update (e.symm (0, x')) j u, z))
    rw [zero_add] at hper; rw [← hper]
    have hcl : Continuous (fun s : ℝ ↦
        horizDerivPhys j f (Function.update (e.symm (0, x')) j (s : AddCircle (1 : ℝ)), z)) :=
      hcont.comp
        ((continuous_update j).comp (continuous_const.prodMk QuotientAddGroup.continuous_mk))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_horiz_line j hdiff s)
        (hcl.intervalIntegrable 0 1),
      show ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) by
        rw [AddCircle.coe_period, QuotientAddGroup.mk_zero], sub_self]
    rfl

/-- The strip integral of a horizontal partial derivative of a $C^1$ field vanishes. -/
theorem stripIntegral_horizDerivPhys_eq_zero (j : Fin k) {f : StripDomain k → ℝ}
    (hf : IsStripC1 f) : stripIntegral (horizDerivPhys j f) = 0 := by
  rw [stripIntegral_eq_iterated_vert (hf.integrable_horizDerivPhys j),
    intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
  filter_upwards with z hz
  have hz' : z ∈ Set.Icc (-1 : ℝ) 1 :=
    Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le (by norm_num)] at hz)
  exact integral_horizDerivPhys_eq_zero j (fun y ↦ hf.horiz_diff j y z hz')
    ((hf.horiz_cont j).comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, hz'⟩)

/-- Vertical fundamental theorem of calculus on the strip:
$\int_{\Omega_k} \partial_z f = \int_{\mathbb{T}^k} f(\cdot, 1) - \int_{\mathbb{T}^k} f(\cdot, -1)$.
-/
theorem stripIntegral_vertDerivPhys_eq_sub {f : StripDomain k → ℝ} (hf : IsStripC1 f) :
    stripIntegral (vertDerivPhys f) = horizIntegral f 1 - horizIntegral f (-1) := by
  rw [stripIntegral_eq_iterated hf.integrable_vertDerivPhys, horizIntegral_def, horizIntegral_def]
  have hslice : ∀ xh : UnitAddTorus (Fin k),
      (∫ z in (-1 : ℝ)..1, vertDerivPhys f (xh, z)) = f (xh, 1) - f (xh, -1) := fun xh ↦ by
    have hcont_v : ContinuousOn (fun z : ℝ ↦ vertDerivPhys f (xh, z)) (Set.Icc (-1 : ℝ) 1) :=
      hf.vert_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hz ↦ ⟨trivial, hz⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z ↦ f (xh, z))
      (fun z hz ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hz; rw [vertDerivPhys_def]
        exact (hf.vert_diff xh z hz).hasDerivAt)
      (hcont_v.intervalIntegrable_of_Icc (by norm_num))
  simp_rw [hslice]
  have hint_z : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      Integrable (fun xh : UnitAddTorus (Fin k) ↦ f (xh, z)) volume := fun z hz ↦
    (hf.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦
      ⟨trivial, hz⟩).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact MeasureTheory.integral_sub (hint_z 1 (by norm_num)) (hint_z (-1) (by norm_num))

/-- Strip integral of an advection term vanishes for divergence-free velocities satisfying
no-penetration $v_d|_{z = \pm 1} = 0$. -/
theorem stripIntegral_advectPhys_eq_zero {vh : Fin k → StripDomain k → ℝ} {vd f : StripDomain k → ℝ}
    (hvh : ∀ j : Fin k, IsStripC1 (vh j)) (hvd : IsStripC1 vd) (hf : IsStripC1 f)
    (hdiv : ∀ x : StripDomain k, x.2 ∈ Set.Icc (-1 : ℝ) 1 → divPhys vh vd x = 0)
    (hbc : ∀ xh : UnitAddTorus (Fin k), vd (xh, -1) = 0 ∧ vd (xh, 1) = 0) :
    stripIntegral (advectPhys vh vd f) = 0 := by
  have hae : advectPhys vh vd f =ᵐ[stripMeasure k]
      fun x ↦ (∑ j : Fin k, horizDerivPhys j (fun y ↦ vh j y * f y) x) +
        vertDerivPhys (fun y ↦ vd y * f y) x := by
    filter_upwards [ae_mem_stripSet k] with x hx
    exact advectPhys_eq_div_mul (hdiv x hx.2) (fun j ↦ (hvh j).horiz_diff j x.1 x.2 hx.2)
      (fun j ↦ hf.horiz_diff j x.1 x.2 hx.2) (hvd.vert_diff x.1 x.2 hx.2)
      (hf.vert_diff x.1 x.2 hx.2)
  have hint_h := fun j ↦ ((hvh j).mul hf).integrable_horizDerivPhys j
  rw [stripIntegral_def, MeasureTheory.integral_congr_ae hae,
    MeasureTheory.integral_add (integrable_finset_sum' _ fun j _ ↦ hint_h j)
      (hvd.mul hf).integrable_vertDerivPhys, integral_finset_sum' _ fun j _ ↦ hint_h j,
    Finset.sum_eq_zero fun j _ ↦ by
      rw [← stripIntegral_def]; exact stripIntegral_horizDerivPhys_eq_zero j ((hvh j).mul hf),
    zero_add, ← stripIntegral_def, stripIntegral_vertDerivPhys_eq_sub (hvd.mul hf),
    horizIntegral_def, horizIntegral_def,
    MeasureTheory.integral_eq_zero_of_ae
      (Filter.Eventually.of_forall fun xh ↦ by simp [(hbc xh).2]),
    MeasureTheory.integral_eq_zero_of_ae
      (Filter.Eventually.of_forall fun xh ↦ by simp [(hbc xh).1]),
    sub_self]

/-! ### Section 3: Classical Solutions to the Linearly Stratified Boussinesq Equations -/

/-- Classical global-in-time solution $(v_h, v_d, \theta, P)$ to the linearly stratified
Boussinesq equations on $[0, \infty) \times \Omega_k$ with damping ($\alpha = 0$) or viscous
diffusion and stress-free boundary conditions ($\alpha = 1$). -/
structure IsClassicalBoussinesqSol (α : ℕ) (vh : ℝ → Fin k → StripDomain k → ℝ)
    (vd θ P : ℝ → StripDomain k → ℝ) : Prop where
  alpha_mem : α = 0 ∨ α = 1
  vh_pde : ∀ t ≥ 0, ∀ (j : Fin k) (x : StripDomain k), x.2 ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun τ ↦ vh τ j x)
      (-(dissipPhys α (vh t j) x + advectPhys (vh t) (vd t) (vh t j) x +
        horizDerivPhys j (P t) x)) t
  vd_pde : ∀ t ≥ 0, ∀ x : StripDomain k, x.2 ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun τ ↦ vd τ x)
      (-(dissipPhys α (vd t) x + advectPhys (vh t) (vd t) (vd t) x +
        vertDerivPhys (P t) x - θ t x)) t
  theta_pde : ∀ t ≥ 0, ∀ x : StripDomain k, x.2 ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun τ ↦ θ τ x) (-(advectPhys (vh t) (vd t) (θ t) x + vd t x)) t
  div_free : ∀ t ≥ 0, ∀ x : StripDomain k, x.2 ∈ Set.Icc (-1 : ℝ) 1 → divPhys (vh t) (vd t) x = 0
  bc_dirichlet : ∀ t ≥ 0, ∀ xh : UnitAddTorus (Fin k),
    vd t (xh, -1) = 0 ∧ vd t (xh, 1) = 0 ∧ θ t (xh, -1) = 0 ∧ θ t (xh, 1) = 0
  bc_stress_free : α = 1 → ∀ t ≥ 0, ∀ (j : Fin k) (xh : UnitAddTorus (Fin k)),
    vertDerivPhys (vh t j) (xh, -1) = 0 ∧ vertDerivPhys (vh t j) (xh, 1) = 0
  vh_C2 : ∀ t ≥ 0, ∀ j : Fin k, IsStripC2 (vh t j)
  vd_C2 : ∀ t ≥ 0, IsStripC2 (vd t)
  theta_C1 : ∀ t ≥ 0, IsStripC1 (θ t)
  pressure_C1 : ∀ t ≥ 0, IsStripC1 (P t)
  vh_cont_tx : ∀ j : Fin k,
    ContinuousOn (fun p : ℝ × StripDomain k ↦ vh p.1 j p.2) (Set.Ici 0 ×ˢ stripSet k)
  vd_cont_tx : ContinuousOn (fun p : ℝ × StripDomain k ↦ vd p.1 p.2) (Set.Ici 0 ×ˢ stripSet k)
  theta_cont_tx : ContinuousOn (fun p : ℝ × StripDomain k ↦ θ p.1 p.2) (Set.Ici 0 ×ˢ stripSet k)
  vh_rhs_cont_tx : ∀ j : Fin k,
    ContinuousOn (fun p : ℝ × StripDomain k ↦
      -(dissipPhys α (vh p.1 j) p.2 + advectPhys (vh p.1) (vd p.1) (vh p.1 j) p.2 +
        horizDerivPhys j (P p.1) p.2)) (Set.Ici 0 ×ˢ stripSet k)
  theta_rhs_cont_tx :
    ContinuousOn (fun p : ℝ × StripDomain k ↦
      -(advectPhys (vh p.1) (vd p.1) (θ p.1) p.2 + vd p.1 p.2)) (Set.Ici 0 ×ˢ stripSet k)

/-! ### Section 4: Conservation and Decay of Spatial Averages -/

private lemma continuousOn_stripIntegral_Icc {u : ℝ → StripDomain k → ℝ} {T : ℝ}
    (hcont : ContinuousOn (fun p : ℝ × StripDomain k ↦ u p.1 p.2) (Set.Ici 0 ×ˢ stripSet k)) :
    ContinuousOn (fun t ↦ stripIntegral (u t)) (Set.Icc 0 T) := by
  have hsub : Set.Icc 0 T ×ˢ stripSet k ⊆ Set.Ici 0 ×ˢ stripSet k :=
    Set.prod_mono (fun _ hx ↦ hx.1) Set.Subset.rfl
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_stripSet k)).exists_bound_of_continuousOn (hcont.mono hsub)
  simpa only [stripIntegral_def] using MeasureTheory.continuousOn_of_dominated
    (F := fun t x ↦ u t x) (s := Set.Icc 0 T) (bound := fun _ ↦ C)
    (fun t ht ↦ (integrable_of_continuousOn_stripSet (hcont.comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨ht.1, hx⟩)).aestronglyMeasurable)
    (fun t ht ↦ by filter_upwards [ae_mem_stripSet k] with x hx; exact hC (t, x) ⟨ht, hx⟩)
    (integrable_const C) (by
      filter_upwards [ae_mem_stripSet k] with x hx
      exact (hcont.mono hsub).comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, hx⟩)

private lemma hasDerivAt_stripIntegral {u ut : ℝ → StripDomain k → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hu_cont : ContinuousOn (fun p : ℝ × StripDomain k ↦ u p.1 p.2) (Set.Ici 0 ×ˢ stripSet k))
    (hut_cont : ContinuousOn (fun p : ℝ × StripDomain k ↦ ut p.1 p.2) (Set.Ici 0 ×ˢ stripSet k))
    (hderiv : ∀ t ≥ 0, ∀ x : StripDomain k, x.2 ∈ Set.Icc (-1 : ℝ) 1 →
      HasDerivAt (fun τ ↦ u τ x) (ut t x) t) :
    HasDerivAt (fun t ↦ stripIntegral (u t)) (stripIntegral (ut t₀)) t₀ := by
  have hball : Metric.closedBall t₀ (t₀ / 2) ⊆ Set.Ici (0 : ℝ) := fun t ht ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht; simp only [Set.mem_Ici] at *; linarith
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t₀ (t₀ / 2)).prod (isCompact_stripSet k)
    ).exists_bound_of_continuousOn (hut_cont.mono (Set.prod_mono hball Set.Subset.rfl))
  have hslice : ∀ {f : ℝ → StripDomain k → ℝ}
      (_ : ContinuousOn (fun p : ℝ × StripDomain k ↦ f p.1 p.2) (Set.Ici 0 ×ˢ stripSet k))
      {t : ℝ} (_ : 0 ≤ t), Integrable (f t) (stripMeasure k) := fun hf _ ht ↦
    integrable_of_continuousOn_stripSet <|
      hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨ht, hx⟩
  simpa only [stripIntegral_def] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ (half_pos ht₀))
    (by filter_upwards [Metric.ball_mem_nhds t₀ (half_pos ht₀)] with t ht
        exact (hslice hu_cont (hball (Metric.ball_subset_closedBall ht))).aestronglyMeasurable)
    (hslice hu_cont ht₀.le) (hslice hut_cont ht₀.le).aestronglyMeasurable
    (by filter_upwards [ae_mem_stripSet k] with x hx; intro t ht
        exact hM (t, x) ⟨Metric.ball_subset_closedBall ht, hx⟩)
    (integrable_const M)
    (by filter_upwards [ae_mem_stripSet k] with x hx; intro t ht
        exact hderiv t (hball (Metric.ball_subset_closedBall ht)) x hx.2)).2

private lemma eq_const_of_hasDerivAt_zero {F : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn F (Set.Icc 0 t)) (hderiv : ∀ τ ∈ Set.Ioo 0 t, HasDerivAt F 0 τ) :
    F t = F 0 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rfl
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hpos hcont hderiv
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith)]

private lemma integrable_advectPhys {vh : Fin k → StripDomain k → ℝ} {vd f : StripDomain k → ℝ}
    (hvh : ∀ j : Fin k, IsStripC1 (vh j)) (hvd : IsStripC1 vd) (hf : IsStripC1 f) :
    Integrable (advectPhys vh vd f) (stripMeasure k) :=
  integrable_of_continuousOn_stripSet <|
    ((continuousOn_finset_sum' _ fun j _ ↦ (hvh j).continuousOn.mul (hf.horiz_cont j)).add
      (hvd.continuousOn.mul hf.vert_cont)).congr fun x _ ↦ advectPhys_def _ _ _ x

private lemma stripIntegral_vh_rhs {α : ℕ} {vh : ℝ → Fin k → StripDomain k → ℝ}
    {vd θ P : ℝ → StripDomain k → ℝ} (hsol : IsClassicalBoussinesqSol α vh vd θ P)
    {τ : ℝ} (hτ : 0 ≤ τ) (j : Fin k)
    (hint_diss : Integrable (dissipPhys α (vh τ j)) (stripMeasure k)) :
    stripIntegral (fun x ↦ -(dissipPhys α (vh τ j) x + advectPhys (vh τ) (vd τ) (vh τ j) x +
      horizDerivPhys j (P τ) x)) = -stripIntegral (dissipPhys α (vh τ j)) := by
  have ha := integrable_advectPhys (fun i ↦ (hsol.vh_C2 τ hτ i).c1)
    (hsol.vd_C2 τ hτ).c1 (hsol.vh_C2 τ hτ j).c1
  rw [stripIntegral_def, MeasureTheory.integral_neg,
    MeasureTheory.integral_add
      (f := fun x ↦ dissipPhys α (vh τ j) x + advectPhys (vh τ) (vd τ) (vh τ j) x)
      (hint_diss.add ha) ((hsol.pressure_C1 τ hτ).integrable_horizDerivPhys j),
    MeasureTheory.integral_add hint_diss ha, ← stripIntegral_def, ← stripIntegral_def,
    ← stripIntegral_def, stripIntegral_advectPhys_eq_zero (fun i ↦ (hsol.vh_C2 τ hτ i).c1)
      (hsol.vd_C2 τ hτ).c1 (hsol.vh_C2 τ hτ j).c1 (hsol.div_free τ hτ)
      (fun xh ↦ ⟨(hsol.bc_dirichlet τ hτ xh).1, (hsol.bc_dirichlet τ hτ xh).2.1⟩),
    stripIntegral_horizDerivPhys_eq_zero j (hsol.pressure_C1 τ hτ), add_zero, add_zero]

/-- For any classical Boussinesq solution, the horizontal average of the vertical velocity
vanishes identically at every height $z \in [-1, 1]$ and time $t \ge 0$. -/
theorem horizIntegral_vd_eq_zero {α : ℕ} {vh : ℝ → Fin k → StripDomain k → ℝ}
    {vd θ P : ℝ → StripDomain k → ℝ} (hsol : IsClassicalBoussinesqSol α vh vd θ P) :
    ∀ t ≥ 0, ∀ z ∈ Set.Icc (-1 : ℝ) 1, horizIntegral (vd t) z = 0 := by
  intro t ht z hz
  have hvd_c1 := (hsol.vd_C2 t ht).c1; have hvh_c1 := fun j ↦ (hsol.vh_C2 t ht j).c1
  have hsub : Set.Icc (-1 : ℝ) z ⊆ Set.Icc (-1 : ℝ) 1 := Set.Icc_subset_Icc_right hz.2
  have hftc : ∀ xh : UnitAddTorus (Fin k),
      (∫ ζ in (-1 : ℝ)..z, vertDerivPhys (vd t) (xh, ζ)) = vd t (xh, z) := fun xh ↦ by
    have hcont_v : ContinuousOn (fun ζ : ℝ ↦ vertDerivPhys (vd t) (xh, ζ)) (Set.Icc (-1 : ℝ) z) :=
      hvd_c1.vert_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hζ ↦ ⟨trivial, hsub hζ⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ζ ↦ vd t (xh, ζ))
        (fun ζ hζ ↦ by
          rw [Set.uIcc_of_le hz.1] at hζ; rw [vertDerivPhys_def]
          exact (hvd_c1.vert_diff xh ζ (hsub hζ)).hasDerivAt)
        (hcont_v.intervalIntegrable_of_Icc hz.1),
      (hsol.bc_dirichlet t ht xh).1, sub_zero]
  rw [horizIntegral_def]; simp_rw [← hftc]
  have hint_prod : Integrable (vertDerivPhys (vd t))
      ((volume : Measure (UnitAddTorus (Fin k))).prod (volume.restrict (Set.Icc (-1 : ℝ) z))) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (UnitAddTorus (Fin k)))),
      Measure.prod_restrict]
    exact (hvd_c1.vert_cont.mono (Set.prod_mono Set.Subset.rfl hsub)).integrableOn_compact
      (isCompact_univ.prod isCompact_Icc)
  rw [show (∫ xh : UnitAddTorus (Fin k), ∫ ζ in (-1 : ℝ)..z, vertDerivPhys (vd t) (xh, ζ)) =
      ∫ x, vertDerivPhys (vd t) x ∂((volume : Measure (UnitAddTorus (Fin k))).prod
        (volume.restrict (Set.Icc (-1 : ℝ) z))) by
      rw [MeasureTheory.integral_prod _ hint_prod]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hz.1]),
    MeasureTheory.integral_prod_symm _ hint_prod, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hz.1,
    intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
  filter_upwards with ζ hζ
  have hζ' : ζ ∈ Set.Icc (-1 : ℝ) 1 :=
    hsub (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hz.1] at hζ))
  have hcj : ∀ j : Fin k, Continuous (fun xh : UnitAddTorus (Fin k) ↦
      horizDerivPhys j (vh t j) (xh, ζ)) := fun j ↦
    ((hvh_c1 j).horiz_cont j).comp_continuous
      (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, hζ'⟩
  rw [show (fun xh : UnitAddTorus (Fin k) ↦ vertDerivPhys (vd t) (xh, ζ)) =
      fun xh ↦ -(∑ j : Fin k, horizDerivPhys j (vh t j) (xh, ζ)) from funext fun xh ↦ by
        have hd := hsol.div_free t ht (xh, ζ) hζ'; rw [divPhys_def] at hd; linarith,
    MeasureTheory.integral_neg,
    integral_finset_sum' Finset.univ fun j _ ↦
      (hcj j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    Finset.sum_eq_zero fun j _ ↦ by
      rw [← horizIntegral_def]
      exact integral_horizDerivPhys_eq_zero j (fun y ↦ (hvh_c1 j).horiz_diff j y ζ hζ') (hcj j),
    neg_zero]

/-- Conservation of the spatial average of temperature:
$\int_{\Omega_k} \theta(t) = \int_{\Omega_k} \theta(0)$ for all $t \ge 0$. -/
theorem stripIntegral_theta_eq {α : ℕ} {vh : ℝ → Fin k → StripDomain k → ℝ}
    {vd θ P : ℝ → StripDomain k → ℝ} (hsol : IsClassicalBoussinesqSol α vh vd θ P) :
    ∀ t ≥ 0, stripIntegral (θ t) = stripIntegral (θ 0) := fun t ht ↦
  eq_const_of_hasDerivAt_zero ht (continuousOn_stripIntegral_Icc hsol.theta_cont_tx) fun τ hτ ↦ by
    have hd :=
      hasDerivAt_stripIntegral hτ.1 hsol.theta_cont_tx hsol.theta_rhs_cont_tx hsol.theta_pde
    have hτ0 : 0 ≤ τ := hτ.1.le; have hint_vd := (hsol.vd_C2 τ hτ0).c1.integrable
    have hvd0 : stripIntegral (vd τ) = 0 := by
      rw [stripIntegral_eq_iterated_vert hint_vd,
        intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_,
        intervalIntegral.integral_zero]
      filter_upwards with z hz
      exact horizIntegral_vd_eq_zero hsol τ hτ0 z
        (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le (by norm_num)] at hz))
    rwa [show stripIntegral (fun x ↦ -(advectPhys (vh τ) (vd τ) (θ τ) x + vd τ x)) = 0 by
      rw [stripIntegral_def, MeasureTheory.integral_neg, MeasureTheory.integral_add
          (integrable_advectPhys (fun j ↦ (hsol.vh_C2 τ hτ0 j).c1) (hsol.vd_C2 τ hτ0).c1
            (hsol.theta_C1 τ hτ0)) hint_vd, ← stripIntegral_def, ← stripIntegral_def,
        stripIntegral_advectPhys_eq_zero (fun j ↦ (hsol.vh_C2 τ hτ0 j).c1) (hsol.vd_C2 τ hτ0).c1
          (hsol.theta_C1 τ hτ0) (hsol.div_free τ hτ0)
          (fun xh ↦ ⟨(hsol.bc_dirichlet τ hτ0 xh).1, (hsol.bc_dirichlet τ hτ0 xh).2.1⟩),
        hvd0, add_zero, neg_zero]] at hd

private lemma stripIntegral_laplacianPhys_of_stress_free {f : StripDomain k → ℝ} (hf : IsStripC2 f)
    (hbc : ∀ xh : UnitAddTorus (Fin k),
      vertDerivPhys f (xh, -1) = 0 ∧ vertDerivPhys f (xh, 1) = 0) :
    stripIntegral (laplacianPhys f) = 0 := by
  have hint_h := fun j ↦ (hf.horiz_c1 j).integrable_horizDerivPhys j
  have hv_eq : iterVertDerivPhys 2 f = vertDerivPhys (vertDerivPhys f) :=
    funext (iterVertDerivPhys_two_eq f)
  rw [show laplacianPhys f = fun x ↦ (∑ j : Fin k, horizDerivPhys j (horizDerivPhys j f) x) +
      iterVertDerivPhys 2 f x from funext fun x ↦ by rw [laplacianPhys_def, horizLaplacianPhys_def],
    stripIntegral_def, MeasureTheory.integral_add (integrable_finset_sum' _ fun j _ ↦ hint_h j)
      (by rw [hv_eq]; exact hf.vert_c1.integrable_vertDerivPhys),
    integral_finset_sum' _ fun j _ ↦ hint_h j,
    Finset.sum_eq_zero fun j _ ↦ by
      rw [← stripIntegral_def]; exact stripIntegral_horizDerivPhys_eq_zero j (hf.horiz_c1 j),
    zero_add, hv_eq, ← stripIntegral_def, stripIntegral_vertDerivPhys_eq_sub hf.vert_c1,
    horizIntegral_def, horizIntegral_def,
    MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun xh ↦ (hbc xh).2),
    MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun xh ↦ (hbc xh).1),
    sub_self]

/-- Conservation of horizontal velocity averages in the viscous case ($\alpha = 1$). -/
theorem stripIntegral_vh_eq_of_diffusion {vh : ℝ → Fin k → StripDomain k → ℝ}
    {vd θ P : ℝ → StripDomain k → ℝ} (hsol : IsClassicalBoussinesqSol 1 vh vd θ P) :
    ∀ t ≥ 0, ∀ j : Fin k, stripIntegral (vh t j) = stripIntegral (vh 0 j) := fun t ht j ↦
  eq_const_of_hasDerivAt_zero ht
    (continuousOn_stripIntegral_Icc (u := fun τ ↦ vh τ j) (hsol.vh_cont_tx j)) fun τ hτ ↦ by
    have hd := hasDerivAt_stripIntegral (u := fun s ↦ vh s j) hτ.1 (hsol.vh_cont_tx j)
      (hsol.vh_rhs_cont_tx j) (fun s hs x hx ↦ hsol.vh_pde s hs j x hx)
    have hτ0 : 0 ≤ τ := hτ.1.le
    have hint_diss : Integrable (dissipPhys 1 (vh τ j)) (stripMeasure k) := by
      rw [show dissipPhys 1 (vh τ j) = fun x ↦ -((∑ i : Fin k, horizDerivPhys i
          (horizDerivPhys i (vh τ j)) x) + vertDerivPhys (vertDerivPhys (vh τ j)) x) from
        funext fun x ↦ by
          rw [dissipPhys_one_order, laplacianPhys_def, horizLaplacianPhys_def,
            iterVertDerivPhys_two_eq]]
      exact ((integrable_finset_sum' _ fun i _ ↦
        ((hsol.vh_C2 τ hτ0 j).horiz_c1 i).integrable_horizDerivPhys i).add
        (hsol.vh_C2 τ hτ0 j).vert_c1.integrable_vertDerivPhys).neg
    rwa [stripIntegral_vh_rhs hsol hτ0 j hint_diss,
      show dissipPhys 1 (vh τ j) = fun x ↦ -laplacianPhys (vh τ j) x from
        funext (dissipPhys_one_order _), stripIntegral_def, MeasureTheory.integral_neg,
      ← stripIntegral_def, stripIntegral_laplacianPhys_of_stress_free (hsol.vh_C2 τ hτ0 j)
        (hsol.bc_stress_free rfl τ hτ0 j), neg_zero, neg_zero] at hd

/-- Exponential decay of horizontal velocity averages in the linearly damped case ($\alpha = 0$):
$\int_{\Omega_k} v_j(t) = e^{-t} \int_{\Omega_k} v_j(0)$ for all $t \ge 0$ and $j$. -/
theorem stripIntegral_vh_eq_of_damping {vh : ℝ → Fin k → StripDomain k → ℝ}
    {vd θ P : ℝ → StripDomain k → ℝ} (hsol : IsClassicalBoussinesqSol 0 vh vd θ P) :
    ∀ t ≥ 0, ∀ j : Fin k, stripIntegral (vh t j) = Real.exp (-t) * stripIntegral (vh 0 j) := by
  intro t ht j; let F : ℝ → ℝ := fun τ ↦ stripIntegral (vh τ j)
  have hG : Real.exp t * F t = Real.exp 0 * F 0 := eq_const_of_hasDerivAt_zero ht
    (Real.continuous_exp.continuousOn.mul
      (continuousOn_stripIntegral_Icc (u := fun τ ↦ vh τ j) (hsol.vh_cont_tx j))) fun τ hτ ↦ by
      have hdF := hasDerivAt_stripIntegral (u := fun s ↦ vh s j) hτ.1 (hsol.vh_cont_tx j)
        (hsol.vh_rhs_cont_tx j) (fun s hs x hx ↦ hsol.vh_pde s hs j x hx)
      have hint_diss : Integrable (dissipPhys 0 (vh τ j)) (stripMeasure k) := by
        rw [show dissipPhys 0 (vh τ j) = vh τ j from funext (dissipPhys_zero_order _)]
        exact (hsol.vh_C2 τ hτ.1.le j).c1.integrable
      rw [stripIntegral_vh_rhs hsol hτ.1.le j hint_diss,
        show dissipPhys 0 (vh τ j) = vh τ j from funext (dissipPhys_zero_order _)] at hdF
      simpa [show Real.exp τ * F τ + Real.exp τ * -F τ = 0 by ring] using
        (Real.hasDerivAt_exp τ).mul hdF
  rw [Real.exp_zero, one_mul] at hG
  calc F t = Real.exp (-t) * (Real.exp t * F t) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-t) * F 0 := by rw [hG]

/-- Non-decay of horizontal velocity average for $\alpha = 1$ when the initial average is
nonzero: $| \int_{\Omega_k} v_j(t) | = | \int_{\Omega_k} v_j(0) | > 0$ for all $t \ge 0$. -/
theorem abs_stripIntegral_vh_pos_of_diffusion {vh : ℝ → Fin k → StripDomain k → ℝ}
    {vd θ P : ℝ → StripDomain k → ℝ} (hsol : IsClassicalBoussinesqSol 1 vh vd θ P)
    {j : Fin k} (hne : stripIntegral (vh 0 j) ≠ 0) :
    ∀ t ≥ 0, |stripIntegral (vh t j)| = |stripIntegral (vh 0 j)| ∧
      0 < |stripIntegral (vh t j)| := fun t ht ↦ by
  rw [stripIntegral_vh_eq_of_diffusion hsol t ht j]; exact ⟨rfl, abs_pos.mpr hne⟩

/-- Cauchy--Schwarz lower bound on the $L^2(\Omega_k)$ energy of $v_j(t)$ for $\alpha = 1$:
$(\int_{\Omega_k} v_j(0))^2 \le 2 \int_{\Omega_k} v_j(t)^2$. -/
theorem l2_norm_sq_vh_ge_of_diffusion {vh : ℝ → Fin k → StripDomain k → ℝ}
    {vd θ P : ℝ → StripDomain k → ℝ} (hsol : IsClassicalBoussinesqSol 1 vh vd θ P) (j : Fin k) :
    ∀ t ≥ 0, stripIntegral (vh 0 j) ^ 2 ≤ 2 * stripIntegral (fun x ↦ (vh t j x) ^ 2) := by
  intro t ht; rw [← stripIntegral_vh_eq_of_diffusion hsol t ht j]
  let f : StripDomain k → ℝ := vh t j; let c : ℝ := stripIntegral f / 2
  have hf_int : Integrable f (stripMeasure k) := (hsol.vh_C2 t ht j).c1.integrable
  have hf2_int : Integrable (fun x ↦ f x ^ 2) (stripMeasure k) :=
    integrable_of_continuousOn_stripSet ((hsol.vh_C2 t ht j).c1.continuousOn.pow 2)
  have hnonneg : 0 ≤ ∫ x, (f x - c) ^ 2 ∂(stripMeasure k) :=
    MeasureTheory.integral_nonneg fun x ↦ sq_nonneg (f x - c)
  rw [show (fun x ↦ (f x - c) ^ 2) = fun x ↦ (f x ^ 2 - (2 * c) * f x) + c ^ 2 from
      funext fun _ ↦ by ring,
    MeasureTheory.integral_add (f := fun x ↦ f x ^ 2 - (2 * c) * f x) (g := fun _ ↦ c ^ 2)
      (hf2_int.sub (hf_int.const_mul (2 * c))) (integrable_const (c ^ 2)),
    MeasureTheory.integral_sub (f := fun x ↦ f x ^ 2) (g := fun x ↦ (2 * c) * f x)
      hf2_int (hf_int.const_mul (2 * c)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const, Measure.real,
    stripMeasure_univ, ENNReal.toReal_ofNat, smul_eq_mul, ← stripIntegral_def,
    ← stripIntegral_def] at hnonneg
  have hc_eq : 2 * c = stripIntegral f := by dsimp only [c]; ring
  nlinarith [sq_nonneg (stripIntegral f)]

/-! ### Section 5: Boundary Compatibility, Modal Vanishing, and Sobolev Predicates -/

private lemma deriv_eq_of_eqOn_Icc {g₁ g₂ : ℝ → ℝ} {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1)
    (heq : ∀ ζ ∈ Set.Icc (-1 : ℝ) 1, g₁ ζ = g₂ ζ)
    (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ z) : deriv g₁ z = deriv g₂ z := by
  have hu := uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) z hz
  rw [← (hg₁.hasDerivAt.hasDerivWithinAt (s := Set.Icc (-1 : ℝ) 1)).derivWithin hu,
    ((hg₂.hasDerivAt.hasDerivWithinAt
      (s := Set.Icc (-1 : ℝ) 1)).congr heq (heq z hz)).derivWithin hu]

private lemma deriv_eq_zero_of_eq_zero_Ici {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (heq : ∀ τ ≥ 0, g τ = 0) {d : ℝ} (hd : HasDerivAt g d t) : d = 0 := by
  have hu := uniqueDiffOn_Ici (0 : ℝ) t ht
  rw [← hd.hasDerivWithinAt.derivWithin hu,
    ((hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : ℝ)).congr heq (heq t ht)).derivWithin hu]

private lemma hasDerivAt_deriv_partials_of_contDiffAt {g : ℝ → ℝ → ℝ} {a b : ℝ}
    (hg : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ g p.1 p.2) (a, b)) :
    HasDerivAt (fun y ↦ deriv (fun x ↦ g x y) a)
      ((fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2)) (a, b) (0, 1)) (1, 0)) b ∧
    HasDerivAt (fun x ↦ deriv (fun y ↦ g x y) b)
      ((fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2)) (a, b) (1, 0)) (0, 1)) a := by
  let F : ℝ × ℝ → ℝ := fun p ↦ g p.1 p.2
  have hdiff : ∀ᶠ p in 𝓝 (a, b), DifferentiableAt ℝ F p :=
    ((hg.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by decide)).mono
      fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hfd := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt b
      (hfd.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id b)))
    ).congr_of_eventuallyEq (((continuousAt_const.prodMk continuousAt_id :
      ContinuousAt (fun y ↦ (a, y)) b).eventually hdiff).mono fun y hy ↦ by
        simpa [F, Function.comp_def] using (hy.hasFDerivAt.comp_hasDerivAt a
          ((hasDerivAt_id a).prodMk (hasDerivAt_const a y))).deriv),
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt a
      (hfd.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a b)))
    ).congr_of_eventuallyEq (((continuousAt_id.prodMk continuousAt_const :
      ContinuousAt (fun x ↦ (x, b)) a).eventually hdiff).mono fun x hx ↦ by
        simpa [F, Function.comp_def] using (hx.hasFDerivAt.comp_hasDerivAt b
          ((hasDerivAt_const b x).prodMk (hasDerivAt_id b))).deriv)⟩

private lemma deriv_comm_of_contDiffAt {g : ℝ → ℝ → ℝ} {a b : ℝ}
    (hg : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ g p.1 p.2) (a, b)) :
    deriv (fun y ↦ deriv (fun x ↦ g x y) a) b = deriv (fun x ↦ deriv (fun y ↦ g x y) b) a := by
  have h := hasDerivAt_deriv_partials_of_contDiffAt hg
  rw [h.1.deriv, h.2.deriv]; exact hg.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)

private lemma vert_horiz_comm (j : Fin k) {f : StripDomain k → ℝ} {xh : UnitAddTorus (Fin k)}
    {z : ℝ} (hf : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦
      f (Function.update xh j (xh j + (p.1 : AddCircle (1 : ℝ))), p.2)) (0, z)) :
    vertDerivPhys (horizDerivPhys j f) (xh, z) = horizDerivPhys j (vertDerivPhys f) (xh, z) := by
  rw [vertDerivPhys_def, horizDerivPhys_def]; exact deriv_comm_of_contDiffAt hf

/-- First-order boundary compatibility for $\alpha = 1$: $\partial_z^2 v_d|_{z = \pm 1} = 0$. -/
theorem iterVertDerivPhys_two_vd_boundary_zero {vh : ℝ → Fin k → StripDomain k → ℝ}
    {vd θ P : ℝ → StripDomain k → ℝ} (hsol : IsClassicalBoussinesqSol 1 vh vd θ P)
    {t : ℝ} (ht : 0 ≤ t) (xh : UnitAddTorus (Fin k)) {z : ℝ} (hz : z = -1 ∨ z = 1)
    (hvh_smooth : ∀ j : Fin k, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦
      vh t j (Function.update xh j (xh j + (p.1 : AddCircle (1 : ℝ))), p.2)) (0, z)) :
    iterVertDerivPhys 2 (vd t) (xh, z) = 0 := by
  have hzIcc : z ∈ Set.Icc (-1 : ℝ) 1 := by rcases hz with rfl | rfl <;> norm_num
  rw [iterVertDerivPhys_two_eq, vertDerivPhys_def]
  have hdn : HasDerivAt (fun ζ ↦ -(∑ j : Fin k, horizDerivPhys j (vh t j) (xh, ζ)))
      (-(∑ j : Fin k, deriv (fun ζ ↦ horizDerivPhys j (vh t j) (xh, ζ)) z)) z :=
    (HasDerivAt.fun_sum fun j _ ↦
      (((hsol.vh_C2 t ht j).horiz_c1 j).vert_diff xh z hzIcc).hasDerivAt).neg
  rw [deriv_eq_of_eqOn_Icc hzIcc (fun ζ hζ ↦ by
        have hd := hsol.div_free t ht (xh, ζ) hζ; rw [divPhys_def] at hd; linarith)
      ((hsol.vd_C2 t ht).vert_c1.vert_diff xh z hzIcc) hdn.differentiableAt,
    hdn.deriv, Finset.sum_eq_zero fun j _ ↦ ?_, neg_zero]
  change vertDerivPhys (horizDerivPhys j (vh t j)) (xh, z) = 0
  rw [vert_horiz_comm j (hvh_smooth j)]
  exact horizDerivPhys_eq_zero_of_slice_const (c := 0) j fun yh ↦
    hz.elim (fun h ↦ h ▸ (hsol.bc_stress_free rfl t ht j yh).1)
      (fun h ↦ h ▸ (hsol.bc_stress_free rfl t ht j yh).2)

/-- First-order pressure boundary compatibility for $\alpha = 1$:
$\partial_z P|_{z = \pm 1} = 0$. -/
theorem vertDerivPhys_pressure_boundary_zero {vh : ℝ → Fin k → StripDomain k → ℝ}
    {vd θ P : ℝ → StripDomain k → ℝ} (hsol : IsClassicalBoussinesqSol 1 vh vd θ P)
    {t : ℝ} (ht : 0 ≤ t) (xh : UnitAddTorus (Fin k)) {z : ℝ} (hz : z = -1 ∨ z = 1)
    (hvh_smooth : ∀ j : Fin k, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦
      vh t j (Function.update xh j (xh j + (p.1 : AddCircle (1 : ℝ))), p.2)) (0, z)) :
    vertDerivPhys (P t) (xh, z) = 0 := by
  have hzIcc : z ∈ Set.Icc (-1 : ℝ) 1 := by rcases hz with rfl | rfl <;> norm_num
  have hvd_bc : ∀ τ ≥ 0, ∀ yh, vd τ (yh, z) = 0 := fun τ hτ yh ↦
    hz.elim (fun h ↦ h ▸ (hsol.bc_dirichlet τ hτ yh).1)
      (fun h ↦ h ▸ (hsol.bc_dirichlet τ hτ yh).2.1)
  have hθ_bc : θ t (xh, z) = 0 :=
    hz.elim (fun h ↦ h ▸ (hsol.bc_dirichlet t ht xh).2.2.1)
      (fun h ↦ h ▸ (hsol.bc_dirichlet t ht xh).2.2.2)
  have hrhs0 := deriv_eq_zero_of_eq_zero_Ici ht (fun τ hτ ↦ hvd_bc τ hτ xh)
    (hsol.vd_pde t ht (xh, z) hzIcc)
  have hdh0 : ∀ (j : Fin k) yh, horizDerivPhys j (vd t) (yh, z) = 0 :=
    fun j _ ↦ horizDerivPhys_eq_zero_of_slice_const (c := 0) j (hvd_bc t ht)
  rw [dissipPhys_one_order, laplacianPhys_def, horizLaplacianPhys_def,
    Finset.sum_eq_zero fun j _ ↦ horizDerivPhys_eq_zero_of_slice_const (c := 0) j (hdh0 j),
    iterVertDerivPhys_two_vd_boundary_zero hsol ht xh hz hvh_smooth, add_zero, neg_zero,
    advectPhys_def, Finset.sum_eq_zero fun j _ ↦ by rw [hdh0 j xh, mul_zero], hvd_bc t ht xh,
    zero_mul, add_zero, hθ_bc] at hrhs0
  linarith

/-- First-order third vertical derivative compatibility for $\alpha = 1$:
$\partial_z^3 v_j|_{z = \pm 1} = 0$. -/
theorem iterVertDerivPhys_three_vh_boundary_zero {vh : ℝ → Fin k → StripDomain k → ℝ}
    {vd θ P : ℝ → StripDomain k → ℝ} (hsol : IsClassicalBoussinesqSol 1 vh vd θ P)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin k) (xh : UnitAddTorus (Fin k)) {z : ℝ} (hz : z = -1 ∨ z = 1)
    (hvh_time_z : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ vh p.1 j (xh, p.2)) (t, z))
    (hvh_hor_z : ∀ (i : Fin k) (yh : UnitAddTorus (Fin k)), ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦
      vh t j (Function.update yh i (yh i + (p.1 : AddCircle (1 : ℝ))), p.2)) (0, z))
    (hvh_hor2_z : ∀ i : Fin k, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦
      horizDerivPhys i (vh t j)
        (Function.update xh i (xh i + (p.1 : AddCircle (1 : ℝ))), p.2)) (0, z))
    (hvh_v3_diff : DifferentiableAt ℝ (fun ζ ↦ iterVertDerivPhys 2 (vh t j) (xh, ζ)) z)
    (hvh_all_smooth : ∀ (i : Fin k) (yh : UnitAddTorus (Fin k)), ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦
      vh t i (Function.update yh i (yh i + (p.1 : AddCircle (1 : ℝ))), p.2)) (0, z))
    (hP_smooth : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦
      P t (Function.update xh j (xh j + (p.1 : AddCircle (1 : ℝ))), p.2)) (0, z)) :
    iterVertDerivPhys 3 (vh t j) (xh, z) = 0 := by
  have hzIcc : z ∈ Set.Icc (-1 : ℝ) 1 := by rcases hz with rfl | rfl <;> norm_num
  have hsf : ∀ τ ≥ 0, ∀ (i : Fin k) yh, vertDerivPhys (vh τ i) (yh, z) = 0 := fun τ hτ i yh ↦
    hz.elim (fun h ↦ h ▸ (hsol.bc_stress_free rfl τ hτ i yh).1)
      (fun h ↦ h ▸ (hsol.bc_stress_free rfl τ hτ i yh).2)
  have hvd_bc : vd t (xh, z) = 0 :=
    hz.elim (fun h ↦ h ▸ (hsol.bc_dirichlet t ht xh).1)
      (fun h ↦ h ▸ (hsol.bc_dirichlet t ht xh).2.1)
  have hdt_z : deriv (fun ζ ↦ deriv (fun τ ↦ vh τ j (xh, ζ)) t) z = 0 := by
    rw [deriv_comm_of_contDiffAt hvh_time_z]
    exact deriv_eq_zero_of_eq_zero_Ici ht (fun τ hτ ↦ hsf τ hτ j xh)
      (hasDerivAt_deriv_partials_of_contDiffAt hvh_time_z).2.differentiableAt.hasDerivAt
  have hdz_h : ∀ (i : Fin k) yh, vertDerivPhys (horizDerivPhys i (vh t j)) (yh, z) = 0 :=
    fun i yh ↦ by
      rw [vert_horiz_comm i (hvh_hor_z i yh)]
      exact horizDerivPhys_eq_zero_of_slice_const (c := 0) i (hsf t ht j)
  have hdz_lap_h : ∀ i : Fin k,
      DifferentiableAt ℝ (fun ζ ↦ horizDerivPhys i (horizDerivPhys i (vh t j)) (xh, ζ)) z ∧
      deriv (fun ζ ↦ horizDerivPhys i (horizDerivPhys i (vh t j)) (xh, ζ)) z = 0 := fun i ↦
    ⟨(hasDerivAt_deriv_partials_of_contDiffAt (hvh_hor2_z i)).1.differentiableAt, by
      change vertDerivPhys (horizDerivPhys i (horizDerivPhys i (vh t j))) (xh, z) = 0
      rw [vert_horiz_comm i (hvh_hor2_z i)]
      exact horizDerivPhys_eq_zero_of_slice_const (c := 0) i (hdz_h i)⟩
  have hdz_adv : DifferentiableAt ℝ (fun ζ ↦ advectPhys (vh t) (vd t) (vh t j) (xh, ζ)) z ∧
      deriv (fun ζ ↦ advectPhys (vh t) (vd t) (vh t j) (xh, ζ)) z = 0 := by
    have hth : ∀ i : Fin k,
        DifferentiableAt ℝ (fun ζ ↦ vh t i (xh, ζ) * horizDerivPhys i (vh t j) (xh, ζ)) z ∧
        deriv (fun ζ ↦ vh t i (xh, ζ) * horizDerivPhys i (vh t j) (xh, ζ)) z = 0 := fun i ↦ by
      have h1 := (hsol.vh_C2 t ht i).c1.vert_diff xh z hzIcc
      have h2 := ((hsol.vh_C2 t ht j).horiz_c1 i).vert_diff xh z hzIcc
      exact ⟨h1.fun_mul h2, by
        rw [deriv_fun_mul h1 h2, show deriv (fun ζ ↦ vh t i (xh, ζ)) z = 0 from hsf t ht i xh,
          show deriv (fun ζ ↦ horizDerivPhys i (vh t j) (xh, ζ)) z = 0 from hdz_h i xh,
          zero_mul, mul_zero, add_zero]⟩
    have h1 := (hsol.vd_C2 t ht).c1.vert_diff xh z hzIcc
    have h2 := (hsol.vh_C2 t ht j).vert_c1.vert_diff xh z hzIcc
    rw [show (fun ζ ↦ advectPhys (vh t) (vd t) (vh t j) (xh, ζ)) = fun ζ ↦
      (∑ i : Fin k, vh t i (xh, ζ) * horizDerivPhys i (vh t j) (xh, ζ)) +
        vd t (xh, ζ) * vertDerivPhys (vh t j) (xh, ζ) from funext fun _ ↦ advectPhys_def _ _ _ _]
    exact ⟨(DifferentiableAt.fun_sum fun i _ ↦ (hth i).1).fun_add (h1.fun_mul h2), by
      rw [deriv_fun_add (DifferentiableAt.fun_sum fun i _ ↦ (hth i).1) (h1.fun_mul h2),
        deriv_fun_sum fun i _ ↦ (hth i).1, Finset.sum_eq_zero fun i _ ↦ (hth i).2,
        deriv_fun_mul h1 h2, hvd_bc, hsf t ht j xh, mul_zero, zero_mul, add_zero, add_zero]⟩
  have hdz_P : DifferentiableAt ℝ (fun ζ ↦ horizDerivPhys j (P t) (xh, ζ)) z ∧
      deriv (fun ζ ↦ horizDerivPhys j (P t) (xh, ζ)) z = 0 :=
    ⟨(hasDerivAt_deriv_partials_of_contDiffAt hP_smooth).1.differentiableAt, by
      change vertDerivPhys (horizDerivPhys j (P t)) (xh, z) = 0; rw [vert_horiz_comm j hP_smooth]
      exact horizDerivPhys_eq_zero_of_slice_const (c := 0) j fun yh ↦
        vertDerivPhys_pressure_boundary_zero hsol ht yh hz (fun i ↦ hvh_all_smooth i yh)⟩
  have hlap : (fun ζ ↦ laplacianPhys (vh t j) (xh, ζ)) = fun ζ ↦
      (∑ i : Fin k, horizDerivPhys i (horizDerivPhys i (vh t j)) (xh, ζ)) +
        iterVertDerivPhys 2 (vh t j) (xh, ζ) :=
    funext fun _ ↦ by rw [laplacianPhys_def, horizLaplacianPhys_def]
  have hdlap : DifferentiableAt ℝ (fun ζ ↦ laplacianPhys (vh t j) (xh, ζ)) z := by
    rw [hlap]; exact (DifferentiableAt.fun_sum fun i _ ↦ (hdz_lap_h i).1).fun_add hvh_v3_diff
  have heq := deriv_eq_of_eqOn_Icc hzIcc (fun ζ hζ ↦ by
      have hd := (hsol.vh_pde t ht j (xh, ζ) hζ).deriv; rw [dissipPhys_one_order] at hd; linarith)
    (hasDerivAt_deriv_partials_of_contDiffAt hvh_time_z).1.differentiableAt
    ((hdlap.fun_sub hdz_adv.1).fun_sub hdz_P.1)
  rw [hdt_z, deriv_fun_sub (hdlap.fun_sub hdz_adv.1) hdz_P.1, deriv_fun_sub hdlap hdz_adv.1,
    hdz_adv.2, hdz_P.2, sub_zero, sub_zero, hlap,
    deriv_fun_add (DifferentiableAt.fun_sum fun i _ ↦ (hdz_lap_h i).1) hvh_v3_diff,
    deriv_fun_sum fun i _ ↦ (hdz_lap_h i).1, Finset.sum_eq_zero fun i _ ↦ (hdz_lap_h i).2,
    zero_add] at heq
  rw [iterVertDerivPhys_succ, vertDerivPhys_def]; linarith

/-- High-order vertical boundary compatibility of order $n$ on $z \in \{-1, 1\}$. -/
abbrev SatisfiesHighOrderBoundaryCompat (α n : ℕ) (vh : ℝ → Fin k → StripDomain k → ℝ)
    (vd θ P : ℝ → StripDomain k → ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ n → ∀ t ≥ 0, ∀ (xh : UnitAddTorus (Fin k)) (z : ℝ), (z = -1 ∨ z = 1) →
    iterVertDerivPhys (2 * r) (vd t) (xh, z) = 0 ∧
    (∀ j : Fin k, iterVertDerivPhys (2 * r - 1 + 2 * α) (vh t j) (xh, z) = 0) ∧
    iterVertDerivPhys (2 * r) (θ t) (xh, z) = 0 ∧ iterVertDerivPhys (2 * r - 1) (P t) (xh, z) = 0

private lemma dirichletToNeumann_injective :
    Function.Injective (fun η : DirichletMode k ↦ ((η.1, η.2.1) : NeumannMode k)) := by
  rintro ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ h
  simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Subtype.ext h.2)

/-- Vertical differentiation of a Dirichlet Sobolev evaluation yields `PeriodicStrip.vertDerivD`. -/
theorem hasDerivAt_dirichletEval_vert {s : ℝ} (hs : ((k + 1 : ℕ) : ℝ) / 2 < s)
    (f : DirichletStripSobolev k (s + 1)) (xh : UnitAddTorus (Fin k)) (z : ℝ) :
    HasDerivAt (fun ζ : ℝ ↦ f.eval (xh, ζ)) ((vertDerivD f).eval (xh, z)) z := by
  let ι : DirichletMode k → NeumannMode k := fun η ↦ (η.1, η.2.1)
  have hι : Function.Injective ι := dirichletToNeumann_injective
  have htsum := hasDerivAt_tsum
    ((NeumannStripSobolev.summable_norm_coeff hs (vertDerivD f)).comp_injective hι)
    (fun η y ↦ (hasDerivAt_stripDirichletMode_vert η.1 η.2.1 xh y).const_mul (f.coeff η))
    (fun η _ ↦ by
      change _ ≤ ‖(vertDerivD f).coeff (η.1, η.2.1)‖
      rw [vertDerivD_coeff_pos f η.1 η.2.2, ← mul_assoc, norm_mul, mul_comm (f.coeff η)]
      exact (mul_le_mul_of_nonneg_left
        (norm_stripNeumannMode_le_one _ _ _) (norm_nonneg _)).trans_eq (mul_one _))
    (Summable.of_norm_bounded (f := fun η : DirichletMode k ↦
        f.coeff η * stripDirichletMode η.1 η.2.1 (xh, z))
      (DirichletStripSobolev.summable_norm_coeff (by linarith) f) fun η ↦ by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left
        (norm_stripDirichletMode_le_one _ _ _) (norm_nonneg _)).trans_eq (mul_one _)) z
  have hval : (vertDerivD f).eval (xh, z) = ∑' η : DirichletMode k,
      f.coeff η * ((vertFreq η.2.1 : ℂ) * stripNeumannMode η.1 η.2.1 (xh, z)) := by
    rw [NeumannStripSobolev.eval_def]
    refine tsum_eq_tsum_of_ne_zero_bij (α := ℂ) (fun η ↦ ι η.1) (fun _ _ h ↦ Subtype.ext (hι h))
      (fun μ hμ ↦ ?_) (fun ⟨⟨n, ⟨q, hq⟩⟩, _⟩ ↦ by
        simp only [ι]; rw [vertDerivD_coeff_pos f n hq]; ring)
    rcases Nat.eq_zero_or_pos μ.2 with h0 | hpos
    · exfalso; rcases μ with ⟨n, q⟩; dsimp only at h0; subst h0; simp at hμ
    · refine ⟨⟨(μ.1, ⟨μ.2, hpos⟩), ?_⟩, rfl⟩
      simp only [Function.mem_support, ne_eq] at hμ ⊢; intro hc; apply hμ
      rw [show μ = (μ.1, μ.2) from rfl, vertDerivD_coeff_pos f μ.1 hpos]; linear_combination hc
  simpa only [← DirichletStripSobolev.eval_def, ← hval] using htsum

/-- Vertical differentiation of a Neumann Sobolev evaluation yields `PeriodicStrip.vertDerivN`. -/
theorem hasDerivAt_neumannEval_vert {s : ℝ} (hs : ((k + 1 : ℕ) : ℝ) / 2 < s)
    (g : NeumannStripSobolev k (s + 1)) (xh : UnitAddTorus (Fin k)) (z : ℝ) :
    HasDerivAt (fun ζ : ℝ ↦ g.eval (xh, ζ)) ((vertDerivN g).eval (xh, z)) z := by
  let ι : DirichletMode k → NeumannMode k := fun η ↦ (η.1, η.2.1)
  have hι : Function.Injective ι := dirichletToNeumann_injective
  let u : NeumannMode k → ℝ := fun μ ↦
    if hq : 0 < μ.2 then ‖(vertDerivN g).coeff (μ.1, ⟨μ.2, hq⟩)‖ else 0
  have hu : Summable u := by
    rw [← hι.summable_iff (f := u) (fun μ hμ ↦ by
      simp only [u]; split_ifs with hq; exacts [absurd ⟨(μ.1, ⟨μ.2, hq⟩), rfl⟩ hμ, rfl])]
    convert DirichletStripSobolev.summable_norm_coeff hs (vertDerivN g) using 1
    ext η; simp [u, ι, η.2.2]
  have htsum := hasDerivAt_tsum hu
    (fun μ y ↦ (hasDerivAt_stripNeumannMode_vert μ.1 μ.2 xh y).const_mul (g.coeff μ))
    (fun μ _ ↦ by
      simp only [u]; split_ifs with hq
      · rw [vertDerivN_coeff g (μ.1, ⟨μ.2, hq⟩), ← mul_assoc, norm_mul, mul_comm (g.coeff μ)]
        exact (mul_le_mul_of_nonneg_left
          (norm_stripDirichletMode_le_one _ _ _) (norm_nonneg _)).trans_eq (mul_one _)
      · rw [Nat.eq_zero_of_not_pos hq, vertFreq_zero]; simp)
    (Summable.of_norm_bounded (f := fun μ : NeumannMode k ↦
        g.coeff μ * stripNeumannMode μ.1 μ.2 (xh, z))
      (NeumannStripSobolev.summable_norm_coeff (by linarith) g) fun μ ↦ by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left
        (norm_stripNeumannMode_le_one _ _ _) (norm_nonneg _)).trans_eq (mul_one _)) z
  have hval : (∑' μ : NeumannMode k,
      g.coeff μ * (-(vertFreq μ.2 : ℂ) * stripDirichletMode μ.1 μ.2 (xh, z))) =
      (vertDerivN g).eval (xh, z) := by
    rw [DirichletStripSobolev.eval_def]
    refine tsum_eq_tsum_of_ne_zero_bij (α := ℂ) (fun η ↦ ι η.1) (fun _ _ h ↦ Subtype.ext (hι h))
      (fun μ hμ ↦ ?_) (fun η ↦ by rw [vertDerivN_coeff g η.1]; ring)
    rcases Nat.eq_zero_or_pos μ.2 with h0 | hpos
    · exfalso; simp [h0, vertFreq_zero] at hμ
    · refine ⟨⟨(μ.1, ⟨μ.2, hpos⟩), ?_⟩, rfl⟩
      simp only [Function.mem_support, ne_eq] at hμ ⊢; intro hc; apply hμ
      rw [vertDerivN_coeff g (μ.1, ⟨μ.2, hpos⟩)] at hc; linear_combination hc
  simpa only [← NeumannStripSobolev.eval_def, hval] using htsum

/-- Every element of $X^{s + 2r}(\Omega_k)$ with $s > (k+1)/2$ has vanishing $2r$-th vertical
derivative at $z = \pm 1$. -/
theorem iteratedDeriv_dirichletEval_even_boundary {s : ℝ} (hs : ((k + 1 : ℕ) : ℝ) / 2 < s)
    (r : ℕ) : ∀ (f : DirichletStripSobolev k (s + 2 * (r : ℝ))) (xh : UnitAddTorus (Fin k)),
      iteratedDeriv (2 * r) (fun z : ℝ ↦ f.eval (xh, z)) (-1) = 0 ∧
      iteratedDeriv (2 * r) (fun z : ℝ ↦ f.eval (xh, z)) 1 = 0 := by
  induction r with
  | zero =>
    intro f xh; simp only [Nat.mul_zero, iteratedDeriv_zero]
    constructor <;> (
      rw [DirichletStripSobolev.eval_def, show (fun η : DirichletMode k ↦
        f.coeff η * stripDirichletMode η.1 η.2.1 (xh, _)) = fun _ ↦ 0 from funext fun η ↦ by
          rw [stripDirichletMode_def]; simp [dirichletMode_neg_one, dirichletMode_one], tsum_zero])
  | succ r ih =>
    intro f xh
    let f' : DirichletStripSobolev k ((s + 2 * (r : ℝ) + 1) + 1) :=
      f.inclusion (by push_cast; linarith)
    have hf : (fun ζ ↦ f.eval (xh, ζ)) = fun ζ ↦ f'.eval (xh, ζ) := funext fun _ ↦ by
      simp [f', DirichletStripSobolev.eval_def, DirichletStripSobolev.inclusion_coeff]
    have hd1 : deriv (fun z ↦ f.eval (xh, z)) = fun z ↦ (vertDerivD f').eval (xh, z) :=
      funext fun z ↦ by
        rw [hf]; exact (hasDerivAt_dirichletEval_vert (by linarith) f' xh z).deriv
    have hd2 : deriv (fun z ↦ (vertDerivD f').eval (xh, z)) =
        fun z ↦ (vertDerivN (vertDerivD f')).eval (xh, z) :=
      funext fun z ↦ (hasDerivAt_neumannEval_vert (by linarith) (vertDerivD f') xh z).deriv
    have hiter : ∀ z, iteratedDeriv (2 * (r + 1)) (fun ζ ↦ f.eval (xh, ζ)) z =
        iteratedDeriv (2 * r) (fun ζ ↦ (vertDerivN (vertDerivD f')).eval (xh, ζ)) z := fun _ ↦ by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, iteratedDeriv_succ', hd1,
        iteratedDeriv_succ', hd2]
    rw [hiter (-1), hiter 1]; exact ih (vertDerivN (vertDerivD f')) xh

/-- Every element of $Y^{s + 2r + 1}(\Omega_k)$ with $s > (k+1)/2$ has vanishing $(2r+1)$-th
vertical derivative at $z = \pm 1$. -/
theorem iteratedDeriv_neumannEval_odd_boundary {s : ℝ} (hs : ((k + 1 : ℕ) : ℝ) / 2 < s) (r : ℕ)
    (g : NeumannStripSobolev k (s + (2 * (r : ℝ) + 1))) (xh : UnitAddTorus (Fin k)) :
    iteratedDeriv (2 * r + 1) (fun z : ℝ ↦ g.eval (xh, z)) (-1) = 0 ∧
    iteratedDeriv (2 * r + 1) (fun z : ℝ ↦ g.eval (xh, z)) 1 = 0 := by
  let g' : NeumannStripSobolev k ((s + 2 * (r : ℝ)) + 1) := g.inclusion (by linarith)
  have hg : (fun ζ ↦ g.eval (xh, ζ)) = fun ζ ↦ g'.eval (xh, ζ) := funext fun _ ↦ by
    simp [g', NeumannStripSobolev.eval_def, NeumannStripSobolev.inclusion_coeff]
  have hd1 : deriv (fun z ↦ g.eval (xh, z)) = fun z ↦ (vertDerivN g').eval (xh, z) :=
    funext fun z ↦ by
      rw [hg]; exact (hasDerivAt_neumannEval_vert (by linarith) g' xh z).deriv
  have hiter : ∀ z, iteratedDeriv (2 * r + 1) (fun ζ ↦ g.eval (xh, ζ)) z =
      iteratedDeriv (2 * r) (fun ζ ↦ (vertDerivN g').eval (xh, ζ)) z := fun _ ↦ by
    rw [iteratedDeriv_succ', hd1]
  rw [hiter (-1), hiter 1]
  exact iteratedDeriv_dirichletEval_even_boundary hs r (vertDerivN g') xh

/-- Componentwise Sobolev inclusion `VelocityStripSobolev k s → VelocityStripSobolev k t`. -/
noncomputable abbrev velocityInclusion {t s : ℝ} (h : t ≤ s) (v : VelocityStripSobolev k s) :
    VelocityStripSobolev k t := (fun j ↦ (v.1 j).inclusion h, v.2.inclusion h)

/-- Squared Sobolev norm $\|v\|_{\mathbb{X}^s}^2 = \sum_j \|v_j\|_{Y^s}^2 + \|v_d\|_{X^s}^2$. -/
noncomputable def velocityNormSq {s : ℝ} (v : VelocityStripSobolev k s) : ℝ :=
  (∑ j : Fin k, ‖v.1 j‖ ^ 2) + ‖v.2‖ ^ 2

theorem velocityNormSq_def {s : ℝ} (v : VelocityStripSobolev k s) :
    velocityNormSq v = (∑ j : Fin k, ‖v.1 j‖ ^ 2) + ‖v.2‖ ^ 2 := by rfl

theorem velocityNormSq_nonneg {s : ℝ} (v : VelocityStripSobolev k s) : 0 ≤ velocityNormSq v :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

@[simp] theorem velocityNormSq_zero {s : ℝ} :
    velocityNormSq (0 : VelocityStripSobolev k s) = 0 := by rw [velocityNormSq_def]; simp

/-- Homogeneous squared velocity seminorm
$\sum_j \|v_j\|_{\dot{Y}^{s'}}^2 + \|v_d\|_{\dot{X}^{s'}}^2$. -/
noncomputable def velocityHomNormSq {s : ℝ} (s' : ℝ) (v : VelocityStripSobolev k s) : ℝ :=
  (∑ j : Fin k, (v.1 j).homNormSq s') + v.2.homNormSq s'

theorem velocityHomNormSq_def {s : ℝ} (s' : ℝ) (v : VelocityStripSobolev k s) :
    velocityHomNormSq s' v = (∑ j : Fin k, (v.1 j).homNormSq s') + v.2.homNormSq s' := by rfl

theorem velocityHomNormSq_le_velocityNormSq {s s' : ℝ} (hs' : 0 ≤ s') (hss' : s' ≤ s)
    (v : VelocityStripSobolev k s) : velocityHomNormSq s' v ≤ velocityNormSq v :=
  add_le_add (Finset.sum_le_sum fun j _ ↦ NeumannStripSobolev.homNormSq_le_norm_sq hs' hss' (v.1 j))
    (DirichletStripSobolev.homNormSq_le_norm_sq hs' hss' v.2)

/-- Squared full spatial gradient norm $\|\nabla v\|_{\mathbb{X}^s}^2$
for $v \in \mathbb{X}^{s+1}$. -/
noncomputable def velocityGradNormSq {s : ℝ} (v : VelocityStripSobolev k (s + 1)) : ℝ :=
  (∑ i : Fin k, ((∑ j : Fin k, ‖horizDerivN j (v.1 i)‖ ^ 2) + ‖vertDerivN (v.1 i)‖ ^ 2)) +
    ((∑ j : Fin k, ‖horizDerivD j v.2‖ ^ 2) + ‖vertDerivD v.2‖ ^ 2)

theorem velocityGradNormSq_def {s : ℝ} (v : VelocityStripSobolev k (s + 1)) :
    velocityGradNormSq v =
      (∑ i : Fin k, ((∑ j : Fin k, ‖horizDerivN j (v.1 i)‖ ^ 2) + ‖vertDerivN (v.1 i)‖ ^ 2)) +
        ((∑ j : Fin k, ‖horizDerivD j v.2‖ ^ 2) + ‖vertDerivD v.2‖ ^ 2) := by rfl

/-- Squared horizontal gradient norm $\|\nabla_h \theta\|_{X^s}^2$ for $\theta \in X^{s+1}$. -/
noncomputable def horizGradDirichletNormSq {s : ℝ} (θ : DirichletStripSobolev k (s + 1)) : ℝ :=
  ∑ j : Fin k, ‖horizDerivD j θ‖ ^ 2

theorem horizGradDirichletNormSq_def {s : ℝ} (θ : DirichletStripSobolev k (s + 1)) :
    horizGradDirichletNormSq θ = ∑ j : Fin k, ‖horizDerivD j θ‖ ^ 2 := by rfl

/-- Total squared Sobolev energy $E_s(v, \theta) = \|v\|_{\mathbb{X}^s}^2 + \|\theta\|_{X^s}^2$. -/
noncomputable def totalEnergySq {s : ℝ} (v : VelocityStripSobolev k s)
    (θ : DirichletStripSobolev k s) : ℝ := velocityNormSq v + ‖θ‖ ^ 2

theorem totalEnergySq_def {s : ℝ} (v : VelocityStripSobolev k s) (θ : DirichletStripSobolev k s) :
    totalEnergySq v θ = velocityNormSq v + ‖θ‖ ^ 2 := by rfl

theorem totalEnergySq_nonneg {s : ℝ} (v : VelocityStripSobolev k s)
    (θ : DirichletStripSobolev k s) : 0 ≤ totalEnergySq v θ :=
  add_nonneg (velocityNormSq_nonneg v) (sq_nonneg _)

/-- Cross-energy $\sum_{\eta \in \mathcal{I}_k^D} (W_s^D(\eta)^2 - 1)\,
\mathrm{Re}(\hat{v}_d(\eta)\overline{\hat{\theta}(\eta)})$. -/
noncomputable def crossEnergy {s : ℝ} (v : VelocityStripSobolev k s)
    (θ : DirichletStripSobolev k s) : ℝ :=
  ∑' η : DirichletMode k, (dirichletNormWeight s η ^ 2 - 1) * (v.2.coeff η * star (θ.coeff η)).re

theorem crossEnergy_def {s : ℝ} (v : VelocityStripSobolev k s) (θ : DirichletStripSobolev k s) :
    crossEnergy v θ = ∑' η : DirichletMode k,
      (dirichletNormWeight s η ^ 2 - 1) * (v.2.coeff η * star (θ.coeff η)).re := by rfl

/-- The cross-energy is dominated by half the total Sobolev energy for every $s \ge 0$. -/
theorem abs_crossEnergy_le_half_totalEnergySq {s : ℝ} (hs : 0 ≤ s)
    (v : VelocityStripSobolev k s) (θ : DirichletStripSobolev k s) :
    |crossEnergy v θ| ≤ (1 / 2 : ℝ) * totalEnergySq v θ := by
  let g : DirichletMode k → ℝ := fun η ↦ (1 / 2 : ℝ) *
    ((1 + modeFreqSq η.1 η.2.1) ^ s * ‖v.2.coeff η‖ ^ 2 +
      (1 + modeFreqSq η.1 η.2.1) ^ s * ‖θ.coeff η‖ ^ 2)
  have hg : HasSum g ((1 / 2 : ℝ) * (‖v.2‖ ^ 2 + ‖θ‖ ^ 2)) :=
    ((DirichletStripSobolev.hasSum_norm_sq v.2).add
      (DirichletStripSobolev.hasSum_norm_sq θ)).mul_left (1 / 2 : ℝ)
  have hterm : ∀ η : DirichletMode k,
      ‖(dirichletNormWeight s η ^ 2 - 1) * (v.2.coeff η * star (θ.coeff η)).re‖ ≤ g η := fun η ↦ by
    have hbase : (1 : ℝ) ≤ 1 + modeFreqSq η.1 η.2.1 := by linarith [modeFreqSq_nonneg η.1 η.2.1]
    have hw1 : (1 : ℝ) ≤ (1 + modeFreqSq η.1 η.2.1) ^ s := Real.one_le_rpow hbase hs
    have hre : |(v.2.coeff η * star (θ.coeff η)).re| ≤
        (1 / 2 : ℝ) * (‖v.2.coeff η‖ ^ 2 + ‖θ.coeff η‖ ^ 2) := by
      have h1 := (Complex.abs_re_le_norm (v.2.coeff η * star (θ.coeff η))).trans_eq
        (by rw [norm_mul, norm_star])
      nlinarith [sq_nonneg (‖v.2.coeff η‖ - ‖θ.coeff η‖)]
    rw [Real.norm_eq_abs, abs_mul, dirichletNormWeight_sq, abs_of_nonneg (by linarith)]
    calc ((1 + modeFreqSq η.1 η.2.1) ^ s - 1) * |(v.2.coeff η * star (θ.coeff η)).re|
        ≤ (1 + modeFreqSq η.1 η.2.1) ^ s *
            ((1 / 2 : ℝ) * (‖v.2.coeff η‖ ^ 2 + ‖θ.coeff η‖ ^ 2)) :=
          mul_le_mul (by linarith) hre (abs_nonneg _) (by linarith)
      _ = g η := by simp only [g]; ring
  have hsn := hg.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [crossEnergy_def, ← Real.norm_eq_abs]
  calc ‖∑' η : DirichletMode k,
        (dirichletNormWeight s η ^ 2 - 1) * (v.2.coeff η * star (θ.coeff η)).re‖
      ≤ ∑' η : DirichletMode k, g η :=
        (norm_tsum_le_tsum_norm hsn).trans (Summable.tsum_le_tsum hterm hsn hg.summable)
    _ ≤ (1 / 2 : ℝ) * totalEnergySq v θ := by
        rw [hg.tsum_eq, totalEnergySq_def, velocityNormSq_def]
        have hsum : 0 ≤ ∑ j : Fin k, ‖v.1 j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith

/-- Compatibility linking modal Sobolev fields $(v, \theta)$ to real physical fields
$(v_h, v_d, \theta_p)$ via pointwise evaluation. -/
abbrev RepresentsSobolevField {s : ℝ} (v : VelocityStripSobolev k s) (θ : DirichletStripSobolev k s)
    (vh : Fin k → StripDomain k → ℝ) (vd θp : StripDomain k → ℝ) : Prop :=
  (∀ j : Fin k, (v.1 j).IsRealValued) ∧ v.2.IsRealValued ∧ θ.IsRealValued ∧
    (∀ (j : Fin k) (x : StripDomain k), (vh j x : ℂ) = (v.1 j).eval x) ∧
    (∀ x : StripDomain k, (vd x : ℂ) = v.2.eval x) ∧ (∀ x : StripDomain k, (θp x : ℂ) = θ.eval x)

/-- Physical-space asymptotic vertical temperature profile
$\sigma(z) = \int_{\mathbb{T}^k} \theta_0(\cdot, z) - \int_{\mathbb{T}^k} \int_0^\infty
((v \cdot \nabla)\theta + v_d)\,dt$. -/
noncomputable def asymptoticProfilePhys (θ₀ : StripDomain k → ℝ)
    (vh : ℝ → Fin k → StripDomain k → ℝ) (vd θ : ℝ → StripDomain k → ℝ) (z : ℝ) : ℝ :=
  horizIntegral θ₀ z - horizIntegral
    (fun x ↦ ∫ t in Set.Ioi (0 : ℝ), (advectPhys (vh t) (vd t) (θ t) x + vd t x)) z

theorem asymptoticProfilePhys_def (θ₀ : StripDomain k → ℝ) (vh : ℝ → Fin k → StripDomain k → ℝ)
    (vd θ : ℝ → StripDomain k → ℝ) (z : ℝ) :
    asymptoticProfilePhys θ₀ vh vd θ z = horizIntegral θ₀ z - horizIntegral
      (fun x ↦ ∫ t in Set.Ioi (0 : ℝ), (advectPhys (vh t) (vd t) (θ t) x + vd t x)) z := by rfl

/-- Reindexing of $\theta \in X^m(\Omega_k)$ into $X^{(m - 1) + 1}(\Omega_k)$. -/
noncomputable abbrev dirichletCastPredSucc {m : ℕ} (θ : DirichletStripSobolev k m) :
    DirichletStripSobolev k (((m : ℝ) - 1) + 1) := θ.inclusion (by linarith)

/-- Reindexing of $\theta \in X^m(\Omega_k)$ into $X^{(m - (1 + \alpha)) + 1}(\Omega_k)$, so that
`horizDerivD` lands in $X^{m - 1}(\Omega_k)$ for $\alpha = 0$ and $X^{m - 2}(\Omega_k)$ for
$\alpha = 1$. -/
noncomputable abbrev dirichletCastAlphaSucc (α : ℕ) {m : ℕ} (θ : DirichletStripSobolev k m) :
    DirichletStripSobolev k (((m : ℝ) - (1 + (α : ℝ))) + 1) :=
  θ.inclusion (by have hα : (0 : ℝ) ≤ α := Nat.cast_nonneg α; linarith)

/-- Global-in-time Sobolev energy and dissipation inequality for $\alpha \in \{0, 1\}$, using
$\|\nabla_h \theta\|_{H^{m - 1 - \alpha}}^2$ for the horizontal temperature dissipation. -/
def SatisfiesGlobalEnergyBound (α : ℕ) {m : ℕ} (v : ℝ → VelocityStripSobolev k m)
    (θ : ℝ → DirichletStripSobolev k m) : Prop :=
  ContinuousOn v (Set.Ici 0) ∧ ContinuousOn θ (Set.Ici 0) ∧
    IntegrableOn (fun t ↦ horizGradDirichletNormSq (dirichletCastAlphaSucc α (θ t))) (Set.Ioi 0) ∧
    ∃ D : ℝ → ℝ, IntegrableOn D (Set.Ioi 0) ∧
      (if α = 0 then D = fun t ↦ velocityNormSq (v t)
       else ∃ v_hi : ℝ → VelocityStripSobolev k ((m : ℝ) + 1),
         (∀ t ≥ 0, velocityInclusion (by linarith) (v_hi t) = v t) ∧
         D = fun t ↦ velocityGradNormSq (v_hi t)) ∧
      ∀ t ≥ 0, totalEnergySq (v t) (θ t) + (∫ τ in Set.Ioi (0 : ℝ), D τ) +
        (∫ τ in Set.Ioi (0 : ℝ), horizGradDirichletNormSq (dirichletCastAlphaSucc α (θ τ))) ≤
          4 * totalEnergySq (v 0) (θ 0)

theorem satisfiesGlobalEnergyBound_def (α : ℕ) {m : ℕ} (v : ℝ → VelocityStripSobolev k m)
    (θ : ℝ → DirichletStripSobolev k m) :
    SatisfiesGlobalEnergyBound α v θ ↔ ContinuousOn v (Set.Ici 0) ∧ ContinuousOn θ (Set.Ici 0) ∧
      IntegrableOn
        (fun t ↦ horizGradDirichletNormSq (dirichletCastAlphaSucc α (θ t))) (Set.Ioi 0) ∧
      ∃ D : ℝ → ℝ, IntegrableOn D (Set.Ioi 0) ∧
        (if α = 0 then D = fun t ↦ velocityNormSq (v t)
         else ∃ v_hi : ℝ → VelocityStripSobolev k ((m : ℝ) + 1),
           (∀ t ≥ 0, velocityInclusion (by linarith) (v_hi t) = v t) ∧
           D = fun t ↦ velocityGradNormSq (v_hi t)) ∧
        ∀ t ≥ 0, totalEnergySq (v t) (θ t) + (∫ τ in Set.Ioi (0 : ℝ), D τ) +
          (∫ τ in Set.Ioi (0 : ℝ), horizGradDirichletNormSq (dirichletCastAlphaSucc α (θ τ))) ≤
            4 * totalEnergySq (v 0) (θ 0) := by rfl

@[simp] theorem satisfiesGlobalEnergyBound_zero {m : ℕ} (v : ℝ → VelocityStripSobolev k m)
    (θ : ℝ → DirichletStripSobolev k m) :
    SatisfiesGlobalEnergyBound 0 v θ ↔ ContinuousOn v (Set.Ici 0) ∧ ContinuousOn θ (Set.Ici 0) ∧
      IntegrableOn
        (fun t ↦ horizGradDirichletNormSq (dirichletCastAlphaSucc 0 (θ t))) (Set.Ioi 0) ∧
      IntegrableOn (fun t ↦ velocityNormSq (v t)) (Set.Ioi 0) ∧
      ∀ t ≥ 0, totalEnergySq (v t) (θ t) + (∫ τ in Set.Ioi (0 : ℝ), velocityNormSq (v τ)) +
        (∫ τ in Set.Ioi (0 : ℝ), horizGradDirichletNormSq (dirichletCastAlphaSucc 0 (θ τ))) ≤
          4 * totalEnergySq (v 0) (θ 0) := by
  rw [satisfiesGlobalEnergyBound_def]; simp only [ite_true]
  exact ⟨fun ⟨h1, h2, h3, D, hD, hDeq, hb⟩ ↦ by subst hDeq; exact ⟨h1, h2, h3, hD, hb⟩,
    fun ⟨h1, h2, h3, hD, hb⟩ ↦ ⟨h1, h2, h3, fun t ↦ velocityNormSq (v t), hD, rfl, hb⟩⟩

@[simp] theorem satisfiesGlobalEnergyBound_one {m : ℕ} (v : ℝ → VelocityStripSobolev k m)
    (θ : ℝ → DirichletStripSobolev k m) :
    SatisfiesGlobalEnergyBound 1 v θ ↔ ContinuousOn v (Set.Ici 0) ∧ ContinuousOn θ (Set.Ici 0) ∧
      IntegrableOn
        (fun t ↦ horizGradDirichletNormSq (dirichletCastAlphaSucc 1 (θ t))) (Set.Ioi 0) ∧
      ∃ v_hi : ℝ → VelocityStripSobolev k ((m : ℝ) + 1),
        (∀ t ≥ 0, velocityInclusion (by linarith) (v_hi t) = v t) ∧
        IntegrableOn (fun t ↦ velocityGradNormSq (v_hi t)) (Set.Ioi 0) ∧
        ∀ t ≥ 0, totalEnergySq (v t) (θ t) + (∫ τ in Set.Ioi (0 : ℝ), velocityGradNormSq (v_hi τ)) +
          (∫ τ in Set.Ioi (0 : ℝ), horizGradDirichletNormSq (dirichletCastAlphaSucc 1 (θ τ))) ≤
            4 * totalEnergySq (v 0) (θ 0) := by
  rw [satisfiesGlobalEnergyBound_def]; simp only [one_ne_zero, ite_false]
  exact ⟨fun ⟨h1, h2, h3, D, hD, ⟨vh, hinc, hDeq⟩, hb⟩ ↦ by
      subst hDeq; exact ⟨h1, h2, h3, vh, hinc, hD, hb⟩,
    fun ⟨h1, h2, h3, vh, hinc, hD, hb⟩ ↦
      ⟨h1, h2, h3, fun t ↦ velocityGradNormSq (vh t), hD, ⟨vh, hinc, rfl⟩, hb⟩⟩

/-- Algebraic convergence and decay rates in intermediate Sobolev norms $0 \le s \le m$. -/
def SatisfiesDecayRates (α : ℕ) {m : ℕ} (v : ℝ → VelocityStripSobolev k m)
    (θ : ℝ → DirichletStripSobolev k m) (σ : DirichletStripSobolev k m) : Prop :=
  horizAvgD σ = σ ∧ ∃ C > 0, ∀ s : ℝ, 0 ≤ s → ∀ hs : s ≤ m, ∀ t ≥ 0,
    (1 + t) ^ (((m : ℝ) - s) / (2 * (1 + (α : ℝ)))) * ‖(θ t - σ).inclusion hs‖ +
    (1 + t) ^ ((1 : ℝ) / 2 + ((m : ℝ) - s) / (2 * (1 + (α : ℝ)))) *
      Real.sqrt (velocityNormSq (velocityInclusion hs (v t))) +
    (1 + t) ^ ((1 : ℝ) + ((m : ℝ) - s) / (2 * (1 + (α : ℝ)))) * ‖(v t).2.inclusion hs‖ ≤ C

theorem satisfiesDecayRates_def (α : ℕ) {m : ℕ} (v : ℝ → VelocityStripSobolev k m)
    (θ : ℝ → DirichletStripSobolev k m) (σ : DirichletStripSobolev k m) :
    SatisfiesDecayRates α v θ σ ↔
      horizAvgD σ = σ ∧ ∃ C > 0, ∀ s : ℝ, 0 ≤ s → ∀ hs : s ≤ m, ∀ t ≥ 0,
        (1 + t) ^ (((m : ℝ) - s) / (2 * (1 + (α : ℝ)))) * ‖(θ t - σ).inclusion hs‖ +
        (1 + t) ^ ((1 : ℝ) / 2 + ((m : ℝ) - s) / (2 * (1 + (α : ℝ)))) *
          Real.sqrt (velocityNormSq (velocityInclusion hs (v t))) +
        (1 + t) ^ ((1 : ℝ) + ((m : ℝ) - s) / (2 * (1 + (α : ℝ)))) * ‖(v t).2.inclusion hs‖ ≤ C := by
  rfl

@[simp] theorem satisfiesDecayRates_zero {m : ℕ} (v : ℝ → VelocityStripSobolev k m)
    (θ : ℝ → DirichletStripSobolev k m) (σ : DirichletStripSobolev k m) :
    SatisfiesDecayRates 0 v θ σ ↔
      horizAvgD σ = σ ∧ ∃ C > 0, ∀ s : ℝ, 0 ≤ s → ∀ hs : s ≤ m, ∀ t ≥ 0,
        (1 + t) ^ (((m : ℝ) - s) / 2) * ‖(θ t - σ).inclusion hs‖ +
        (1 + t) ^ ((1 : ℝ) / 2 + ((m : ℝ) - s) / 2) *
          Real.sqrt (velocityNormSq (velocityInclusion hs (v t))) +
        (1 + t) ^ ((1 : ℝ) + ((m : ℝ) - s) / 2) * ‖(v t).2.inclusion hs‖ ≤ C := by
  rw [satisfiesDecayRates_def]; norm_num

@[simp] theorem satisfiesDecayRates_one {m : ℕ} (v : ℝ → VelocityStripSobolev k m)
    (θ : ℝ → DirichletStripSobolev k m) (σ : DirichletStripSobolev k m) :
    SatisfiesDecayRates 1 v θ σ ↔
      horizAvgD σ = σ ∧ ∃ C > 0, ∀ s : ℝ, 0 ≤ s → ∀ hs : s ≤ m, ∀ t ≥ 0,
        (1 + t) ^ (((m : ℝ) - s) / 4) * ‖(θ t - σ).inclusion hs‖ +
        (1 + t) ^ ((1 : ℝ) / 2 + ((m : ℝ) - s) / 4) *
          Real.sqrt (velocityNormSq (velocityInclusion hs (v t))) +
        (1 + t) ^ ((1 : ℝ) + ((m : ℝ) - s) / 4) * ‖(v t).2.inclusion hs‖ ≤ C := by
  rw [satisfiesDecayRates_def]; norm_num

/-! ### Section 6: Compiled Positive and Negative Classical Solution Witnesses -/

private lemma isClassicalBoussinesqSol_shear {α : ℕ} (hα : α = 0 ∨ α = 1)
    {g g' : ℝ → ℝ} (hg : ∀ t ≥ 0, HasDerivAt g (g' t) t) (hg_cont : Continuous g)
    (hg'_cont : Continuous g') (hode : ∀ t ≥ 0, g' t = -(if α = 0 then g t else 0))
    (c : Fin k → ℝ) :
    IsClassicalBoussinesqSol α (fun t j _ ↦ g t * c j) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) := by
  have hd : ∀ t j x, dissipPhys α (fun _ : StripDomain k ↦ g t * c j) x =
      if α = 0 then g t * c j else 0 := fun _ _ _ ↦ by rw [dissipPhys_def]; split_ifs <;> simp
  have hrhs : ∀ t ≥ 0, ∀ j x,
      -(dissipPhys α (fun _ : StripDomain k ↦ g t * c j) x +
        advectPhys (fun i _ ↦ g t * c i) (fun _ ↦ 0) (fun _ ↦ g t * c j) x +
        horizDerivPhys j (fun _ ↦ 0) x) = g' t * c j := fun t ht j x ↦ by
    rw [hode t ht, hd, horizDerivPhys_const, advectPhys_def]; by_cases h0 : α = 0 <;> simp [h0]
  refine ⟨hα, fun t ht j x _ ↦ ((hg t ht).mul_const (c j)).congr_deriv (hrhs t ht j x).symm,
    fun t _ _ _ ↦ by rw [dissipPhys_def, advectPhys_def]; simpa using hasDerivAt_const t (0 : ℝ),
    fun t _ _ _ ↦ by rw [advectPhys_def]; simpa using hasDerivAt_const t (0 : ℝ),
    fun _ _ x _ ↦ by
      rw [divPhys_def, vertDerivPhys_const, add_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by simp,
    fun _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩,
    fun _ _ _ _ _ ↦ ⟨vertDerivPhys_const _ _, vertDerivPhys_const _ _⟩,
    fun _ _ _ ↦ IsStripC2.const _, fun _ _ ↦ IsStripC2.const 0, fun _ _ ↦ IsStripC1.const 0,
    fun _ _ ↦ IsStripC1.const 0,
    fun _ ↦ ((hg_cont.mul continuous_const).comp continuous_fst).continuousOn,
    continuousOn_const, continuousOn_const, fun j ↦
      (((hg'_cont.mul continuous_const).comp continuous_fst).continuousOn :
        ContinuousOn (fun p : ℝ × StripDomain k ↦ g' p.1 * c j) (Set.Ici 0 ×ˢ stripSet k)).congr
          fun p hp ↦ hrhs p.1 hp.1 j p.2,
    (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ by rw [advectPhys_def]; simp⟩

/-- Positive witness 1 ($\alpha = 0$): exponentially damped uniform horizontal shear flow
$v_h(t, j, x) = e^{-t} c_j$, $v_d = \theta = P = 0$. -/
theorem isClassicalBoussinesqSol_dampedShear (c : Fin k → ℝ) :
    IsClassicalBoussinesqSol 0 (fun t j _ ↦ Real.exp (-t) * c j)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  isClassicalBoussinesqSol_shear (g := fun t ↦ Real.exp (-t)) (g' := fun t ↦ -Real.exp (-t))
    (Or.inl rfl) (fun t _ ↦ by simpa using (hasDerivAt_id t).neg.exp)
    (Real.continuous_exp.comp continuous_neg) (Real.continuous_exp.comp continuous_neg).neg
    (fun _ _ ↦ by simp) c

/-- Positive witness 2 ($\alpha = 1$): steady uniform horizontal shear flow
$v_h(t, j, x) = c_j$, $v_d = \theta = P = 0$, with nonzero conserved mean for $c_j \ne 0$. -/
theorem isClassicalBoussinesqSol_steadyShear (c : Fin k → ℝ) :
    IsClassicalBoussinesqSol 1 (fun _ j _ ↦ c j)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  simpa using isClassicalBoussinesqSol_shear (g := fun _ ↦ (1 : ℝ)) (g' := fun _ ↦ (0 : ℝ))
    (Or.inr rfl) (fun t _ ↦ hasDerivAt_const t (1 : ℝ)) continuous_const continuous_const
    (fun _ _ ↦ by simp) c

/-- Positive witness 3 ($\alpha \in \{0, 1\}$): nontrivial stationary hydrostatic equilibrium
$v = 0$, $\theta(x_h, z) = a \cos(\frac{\pi}{2} z)$,
$P(x_h, z) = \frac{2 a}{\pi} \sin(\frac{\pi}{2} z)$. -/
theorem isClassicalBoussinesqSol_hydrostatic {α : ℕ} (hα : α = 0 ∨ α = 1) (a : ℝ) :
    IsClassicalBoussinesqSol (k := k) α (fun _ _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ x ↦ a * Real.cos (Real.pi / 2 * x.2))
      (fun _ x ↦ (2 * a / Real.pi) * Real.sin (Real.pi / 2 * x.2)) := by
  have hP_hd : ∀ z : ℝ, HasDerivAt (fun ζ ↦ (2 * a / Real.pi) * Real.sin (Real.pi / 2 * ζ))
      (a * Real.cos (Real.pi / 2 * z)) z := fun z ↦
    (((Real.hasDerivAt_sin (Real.pi / 2 * z)).comp z
      ((hasDerivAt_id z).const_mul (Real.pi / 2))).const_mul (2 * a / Real.pi)).congr_deriv
      (by have hpi := Real.pi_ne_zero; field_simp)
  have hth_hd : ∀ z : ℝ, HasDerivAt (fun ζ ↦ a * Real.cos (Real.pi / 2 * ζ))
      (-(a * (Real.pi / 2) * Real.sin (Real.pi / 2 * z))) z := fun z ↦
    (((Real.hasDerivAt_cos (Real.pi / 2 * z)).comp z
      ((hasDerivAt_id z).const_mul (Real.pi / 2))).const_mul a).congr_deriv (by ring)
  have hd0 : ∀ x : StripDomain k, dissipPhys α (fun _ : StripDomain k ↦ (0 : ℝ)) x = 0 :=
    fun _ ↦ by rw [dissipPhys_def]; split_ifs <;> simp
  have ha0 : ∀ f x, advectPhys (k := k) (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ 0) f x = 0 :=
    fun _ _ ↦ by rw [advectPhys_def]; simp
  refine ⟨hα, fun t _ j x _ ↦ by
      simpa [hd0 x, ha0, horizDerivPhys_of_indep_horiz (k := k) j
        (fun z ↦ (2 * a / Real.pi) * Real.sin (Real.pi / 2 * z)) x] using
          hasDerivAt_const t (0 : ℝ),
    fun t _ x _ ↦ by
      have hv : vertDerivPhys
          (fun y : StripDomain k ↦ (2 * a / Real.pi) * Real.sin (Real.pi / 2 * y.2)) x =
          a * Real.cos (Real.pi / 2 * x.2) := by
        rw [vertDerivPhys_def]; exact (hP_hd x.2).deriv
      simpa [hd0 x, ha0, hv] using hasDerivAt_const t (0 : ℝ),
    fun t _ x _ ↦ by simpa [ha0] using hasDerivAt_const t (a * Real.cos (Real.pi / 2 * x.2)),
    fun _ _ x _ ↦ by
      rw [divPhys_def, vertDerivPhys_const, add_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by simp,
    fun _ _ _ ↦ ⟨rfl, rfl, by simp [Real.cos_neg, Real.cos_pi_div_two],
      by simp [Real.cos_pi_div_two]⟩,
    fun _ _ _ _ _ ↦ ⟨vertDerivPhys_const 0 _, vertDerivPhys_const 0 _⟩,
    fun _ _ _ ↦ IsStripC2.const 0, fun _ _ ↦ IsStripC2.const 0,
    fun _ _ ↦ isStripC1_of_vert hth_hd
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg),
    fun _ _ ↦ isStripC1_of_vert hP_hd
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))),
    fun _ ↦ continuousOn_const, continuousOn_const,
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_snd.comp continuous_snd)))).continuousOn,
    fun j ↦ (continuousOn_const (c := (0 : ℝ))).congr fun p _ ↦ by
      simp [hd0 p.2, ha0, horizDerivPhys_of_indep_horiz (k := k) j
        (fun z ↦ (2 * a / Real.pi) * Real.sin (Real.pi / 2 * z)) p.2],
    (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ by simp [ha0]⟩

/-- Negative witness 1: violating $v_d(\cdot, -1) = 0$ fails `IsClassicalBoussinesqSol`. -/
theorem not_isClassicalBoussinesqSol_of_vd_boundary_ne_zero {α : ℕ} :
    ¬ IsClassicalBoussinesqSol (k := k) α (fun _ _ _ ↦ 0) (fun _ _ ↦ 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) := fun hsol ↦ by
  have h0 := (hsol.bc_dirichlet 0 le_rfl 0).1; norm_num at h0

/-- Negative witness 2: satisfying $v_d|_{z = \pm 1} = 0$ while violating $\nabla \cdot v = 0$
fails `IsClassicalBoussinesqSol`. -/
theorem not_isClassicalBoussinesqSol_of_div_ne_zero {α : ℕ} :
    ¬ IsClassicalBoussinesqSol (k := k) α (fun _ _ _ ↦ 0) (fun _ x ↦ 1 - x.2 ^ 2)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) := fun hsol ↦ by
  have hdiv := hsol.div_free 0 le_rfl (0, (1 / 2 : ℝ)) (by norm_num)
  rw [divPhys_def, Finset.sum_eq_zero fun j _ ↦ horizDerivPhys_const j 0 _, zero_add,
    vertDerivPhys_def] at hdiv
  have hd : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-(2 * (1 / 2 : ℝ))) (1 / 2) := by
    simpa using (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id (1 / 2 : ℝ)).pow 2)
  rw [hd.deriv] at hdiv; norm_num at hdiv

end StratifiedBoussinesq
