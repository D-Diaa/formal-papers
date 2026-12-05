module

public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Periodic Differential Operators and Sobolev Spaces on the Unit Flat Torus

Foundational periodic calculus, spatial integration by parts, trigonometric Fourier modes, and weak
Sobolev spaces $H^1(\mathbb{T}^d)$ and $H^2(\mathbb{T}^d)$ on the $d$-dimensional unit flat torus
$\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ (`UnitAddTorus (Fin d)`).

## Main declarations

- `UnitAddTorus.mk`, `UnitAddTorus.coordTranslate`, `UnitAddTorus.DifferentiableCoord`,
  `UnitAddTorus.coordPartialDeriv`, `UnitAddTorus.IsSmoothTorus`, `UnitAddTorus.grad`,
  `UnitAddTorus.gradNormSq`, `UnitAddTorus.dotGrad`, `UnitAddTorus.div`,
  `UnitAddTorus.IsDivergenceFree`, `UnitAddTorus.laplacian`, `UnitAddTorus.l2NormSq`,
  `UnitAddTorus.dirichletEnergy`: periodic differential operators and energy functionals on
  `UnitAddTorus (Fin d)`.
- `UnitAddTorus.integral_coordPartialDeriv_mul`, `UnitAddTorus.integral_mul_laplacian`,
  `UnitAddTorus.integral_dotGrad_mul_of_isDivergenceFree`: spatial integration by parts,
  symmetry of `laplacian`, and skew-symmetry of `dotGrad u` for divergence-free `u`.
- `UnitAddTorus.cosMode`, `UnitAddTorus.sinMode`, `UnitAddTorus.IsMeanZero`, `UnitAddTorus.MemH1`,
  `UnitAddTorus.MemH2`: fundamental trigonometric Fourier modes, zero-mean predicate, and weak
  Sobolev spaces $H^1(\mathbb{T}^d)$ and $H^2(\mathbb{T}^d)$.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

namespace UnitAddTorus

variable {d : ℕ}

/-! ### Quotient projection, Haar probability volume, and coordinate translations -/

/-- Canonical quotient projection $\mathbb{R}^d \to \mathbb{T}^d$. -/
def mk (x : Fin d → ℝ) : UnitAddTorus (Fin d) := fun i ↦ (x i : UnitAddCircle)

lemma mk_def (x : Fin d → ℝ) : mk x = fun i ↦ (x i : UnitAddCircle) := rfl

@[simp] lemma mk_apply (x : Fin d → ℝ) (i : Fin d) : mk x i = (x i : UnitAddCircle) := rfl

@[simp] lemma mk_zero : mk (0 : Fin d → ℝ) = 0 := by ext i; simp

@[simp] lemma mk_add (x y : Fin d → ℝ) : mk (x + y) = mk x + mk y := by
  ext i; simp [mk_def, QuotientAddGroup.mk_add]

@[simp] lemma mk_neg (x : Fin d → ℝ) : mk (-x) = -mk x := by
  ext i; simp [mk_def, QuotientAddGroup.mk_neg]

@[simp] lemma mk_sub (x y : Fin d → ℝ) : mk (x - y) = mk x - mk y := by
  ext i; simp [mk_def, QuotientAddGroup.mk_sub]

/-- `UnitAddTorus.mk` is an open quotient map from `Fin d → ℝ` onto `UnitAddTorus (Fin d)`. -/
lemma isOpenQuotientMap_mk : IsOpenQuotientMap (@mk d) :=
  IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk

@[continuity, fun_prop] lemma continuous_mk : Continuous (@mk d) := isOpenQuotientMap_mk.continuous

lemma surjective_mk : Function.Surjective (@mk d) := isOpenQuotientMap_mk.surjective

@[simp] lemma continuous_comp_mk_iff {α : Type*} [TopologicalSpace α]
    {f : UnitAddTorus (Fin d) → α} :
    Continuous (f ∘ mk) ↔ Continuous f := isOpenQuotientMap_mk.continuous_comp_iff

/-- Total Haar probability measure of `UnitAddTorus (Fin d)` equals `1`. -/
lemma volume_univ_eq_one (d : ℕ) : volume (Set.univ : Set (UnitAddTorus (Fin d))) = 1 :=
  measure_univ

private lemma integrable_of_continuous {f : UnitAddTorus (Fin d) → ℝ} (hf : Continuous f) :
    Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Right translation preserves Haar volume on `UnitAddTorus (Fin d)`. -/
lemma measurePreserving_add_right (y : UnitAddTorus (Fin d)) :
    MeasurePreserving (fun x : UnitAddTorus (Fin d) ↦ x + y) volume volume :=
  volume_preserving_pi
    (α' := fun _ : Fin d ↦ UnitAddCircle) (β' := fun _ : Fin d ↦ UnitAddCircle)
    (fun i ↦ MeasureTheory.measurePreserving_add_right volume (y i))

lemma integral_add_right_eq_self (f : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d)) :
    (∫ x : UnitAddTorus (Fin d), f (x + y)) = ∫ x : UnitAddTorus (Fin d), f x :=
  (measurePreserving_add_right y).integral_comp (MeasurableEquiv.addRight y).measurableEmbedding f

private lemma measurePreserving_neg_unitAddCircle :
    MeasurePreserving (Neg.neg : UnitAddCircle → UnitAddCircle) volume volume := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [hvol]
  exact Measure.measurePreserving_neg AddCircle.haarAddCircle

/-- Negation preserves Haar volume on `UnitAddTorus (Fin d)`. -/
lemma measurePreserving_neg :
    MeasurePreserving (fun x : UnitAddTorus (Fin d) ↦ -x) volume volume :=
  volume_preserving_pi
    (α' := fun _ : Fin d ↦ UnitAddCircle) (β' := fun _ : Fin d ↦ UnitAddCircle)
    (fun _ ↦ measurePreserving_neg_unitAddCircle)

/-- Translation `y ↦ x - y` preserves Haar volume on `UnitAddTorus (Fin d)`. -/
lemma measurePreserving_sub_left (x : UnitAddTorus (Fin d)) :
    MeasurePreserving (fun y : UnitAddTorus (Fin d) ↦ x - y) volume volume := by
  have heq : (fun y : UnitAddTorus (Fin d) ↦ x - y) = (fun z ↦ z + x) ∘ Neg.neg := by
    ext y; simp [sub_eq_add_neg, add_comm]
  rw [heq]
  exact (measurePreserving_add_right x).comp measurePreserving_neg

/-- Translation of `x : UnitAddTorus (Fin d)` by `s : ℝ` along coordinate `i`. -/
def coordTranslate (x : UnitAddTorus (Fin d)) (i : Fin d) (s : ℝ) : UnitAddTorus (Fin d) :=
  x + Pi.single i (s : UnitAddCircle)

lemma coordTranslate_def (x : UnitAddTorus (Fin d)) (i : Fin d) (s : ℝ) :
    coordTranslate x i s = x + Pi.single i (s : UnitAddCircle) := rfl

@[simp] lemma coordTranslate_zero (x : UnitAddTorus (Fin d)) (i : Fin d) :
    coordTranslate x i 0 = x := by
  simp [coordTranslate_def]

lemma coordTranslate_add (x : UnitAddTorus (Fin d)) (i : Fin d) (s₁ s₂ : ℝ) :
    coordTranslate (coordTranslate x i s₁) i s₂ = coordTranslate x i (s₁ + s₂) := by
  simp [coordTranslate_def, add_assoc, Pi.single_add, QuotientAddGroup.mk_add]

@[simp] lemma coordTranslate_add_one (x : UnitAddTorus (Fin d)) (i : Fin d) (s : ℝ) :
    coordTranslate x i (s + 1) = coordTranslate x i s := by simp [coordTranslate_def]

lemma coordTranslate_mk (y : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    coordTranslate (mk y) i s = mk (y + Pi.single i s) := by
  ext j
  rcases eq_or_ne j i with rfl | hne
  · simp [coordTranslate_def, mk_def, QuotientAddGroup.mk_add]
  · simp [coordTranslate_def, mk_def, hne]

@[continuity, fun_prop]
lemma continuous_coordTranslate (x : UnitAddTorus (Fin d)) (i : Fin d) :
    Continuous (fun s : ℝ ↦ coordTranslate x i s) := by
  refine continuous_const.add (continuous_pi fun j ↦ ?_)
  by_cases h : j = i
  · subst h; simpa [Pi.single_eq_same] using QuotientAddGroup.isOpenQuotientMap_mk.continuous
  · simp [Pi.single_eq_of_ne h, continuous_const]

@[continuity, fun_prop]
lemma continuous_uncurry_coordTranslate (i : Fin d) :
    Continuous (fun p : UnitAddTorus (Fin d) × ℝ ↦ coordTranslate p.1 i p.2) := by
  have heq : (fun p : UnitAddTorus (Fin d) × ℝ ↦ coordTranslate p.1 i p.2) =
      fun p : UnitAddTorus (Fin d) × ℝ ↦ p.1 + coordTranslate 0 i p.2 := by
    ext p j; simp [coordTranslate_def]
  rw [heq]; exact continuous_fst.add ((continuous_coordTranslate 0 i).comp continuous_snd)

@[simp] lemma integral_coordTranslate_eq_self (f : UnitAddTorus (Fin d) → ℝ) (i : Fin d) (s : ℝ) :
    (∫ x : UnitAddTorus (Fin d), f (coordTranslate x i s)) = ∫ x : UnitAddTorus (Fin d), f x :=
  integral_add_right_eq_self f (Pi.single i (s : UnitAddCircle))

/-! ### Coordinate partial derivatives, smoothness, and spatial operators -/

/-- Coordinatewise differentiability of `f : UnitAddTorus (Fin d) → ℝ` along coordinate `i`. -/
def DifferentiableCoord (i : Fin d) (f : UnitAddTorus (Fin d) → ℝ) : Prop :=
  ∀ x : UnitAddTorus (Fin d), DifferentiableAt ℝ (fun s : ℝ ↦ f (coordTranslate x i s)) 0

@[simp] lemma differentiableCoord_iff {i : Fin d} {f : UnitAddTorus (Fin d) → ℝ} :
    DifferentiableCoord i f ↔
      ∀ x : UnitAddTorus (Fin d), DifferentiableAt ℝ (fun s : ℝ ↦ f (coordTranslate x i s)) 0 :=
  Iff.rfl

/-- Coordinate partial derivative $\partial_{x_i} f(x)$ on `UnitAddTorus (Fin d)`. -/
noncomputable def coordPartialDeriv (i : Fin d) (f : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  deriv (fun s : ℝ ↦ f (coordTranslate x i s)) 0

lemma coordPartialDeriv_def (i : Fin d) (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i f x = deriv (fun s : ℝ ↦ f (coordTranslate x i s)) 0 := rfl

lemma hasDerivAt_coordTranslate {i : Fin d} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : DifferentiableCoord i f) (x : UnitAddTorus (Fin d)) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (coordTranslate x i s))
      (coordPartialDeriv i f (coordTranslate x i s₀)) s₀ := by
  let g : ℝ → ℝ := fun s ↦ s - s₀
  have h0 : HasDerivAt (fun h : ℝ ↦ f (coordTranslate (coordTranslate x i s₀) i h))
      (coordPartialDeriv i f (coordTranslate x i s₀)) (g s₀) := by
    rw [show g s₀ = 0 from sub_self s₀]; exact (hf (coordTranslate x i s₀)).hasDerivAt
  have htr : HasDerivAt g 1 s₀ := by simpa [g] using (hasDerivAt_id s₀).sub_const s₀
  simpa [g, Function.comp_def, coordTranslate_add] using HasDerivAt.comp s₀ h0 htr

/-- Smoothness $C^n(\mathbb{T}^d)$ of `f : UnitAddTorus (Fin d) → ℝ` via its periodic lift;
`IsSmoothTorus (⊤ : ℕ∞) f` (`IsSmoothTorus ∞ f`) encodes $f \in C^\infty(\mathbb{T}^d)$. -/
def IsSmoothTorus (n : WithTop ℕ∞) (f : UnitAddTorus (Fin d) → ℝ) : Prop := ContDiff ℝ n (f ∘ mk)

@[simp] lemma isSmoothTorus_iff {n : WithTop ℕ∞} {f : UnitAddTorus (Fin d) → ℝ} :
    IsSmoothTorus n f ↔ ContDiff ℝ n (f ∘ mk) := Iff.rfl

lemma IsSmoothTorus.continuous {n : WithTop ℕ∞} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsSmoothTorus n f) : Continuous f :=
  continuous_comp_mk_iff.mp (ContDiff.continuous hf)

lemma IsSmoothTorus.hasDerivAt_coordTranslate_mk {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsSmoothTorus (⊤ : ℕ∞) f) (i : Fin d) (y : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (coordTranslate (mk y) i s))
      (fderiv ℝ (f ∘ mk) y (Pi.single i (1 : ℝ))) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ y + s • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add y
  have hfderiv : HasFDerivAt (f ∘ mk) (fderiv ℝ (f ∘ mk) y)
      (y + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
    simpa using (hf.differentiable (by simp) y).hasFDerivAt
  have hcomp := hfderiv.comp_hasDerivAt 0 hline
  have heq : ((f ∘ mk) ∘ fun s : ℝ ↦ y + s • Pi.single i (1 : ℝ)) =
      fun s : ℝ ↦ f (coordTranslate (mk y) i s) := by
    ext s
    have hsingle : s • Pi.single i (1 : ℝ) = Pi.single i s := by
      ext j; rcases eq_or_ne j i with rfl | hne <;> simp [*]
    simp [Function.comp_def, coordTranslate_mk, hsingle]
  rwa [heq] at hcomp

lemma IsSmoothTorus.differentiableCoord {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsSmoothTorus (⊤ : ℕ∞) f) (i : Fin d) : DifferentiableCoord i f := fun x ↦ by
  obtain ⟨y, rfl⟩ := surjective_mk x
  exact (hf.hasDerivAt_coordTranslate_mk i y).differentiableAt

lemma IsSmoothTorus.coordPartialDeriv_mk {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsSmoothTorus (⊤ : ℕ∞) f)
    (i : Fin d) (y : Fin d → ℝ) :
    coordPartialDeriv i f (mk y) = fderiv ℝ (f ∘ mk) y (Pi.single i (1 : ℝ)) :=
  (hf.hasDerivAt_coordTranslate_mk i y).deriv

lemma IsSmoothTorus.coordPartialDeriv {f : UnitAddTorus (Fin d) → ℝ} (hf : IsSmoothTorus (⊤ : ℕ∞) f)
    (i : Fin d) : IsSmoothTorus (⊤ : ℕ∞) (UnitAddTorus.coordPartialDeriv i f) := by
  rw [isSmoothTorus_iff]
  have heq : UnitAddTorus.coordPartialDeriv i f ∘ mk =
      fun y : Fin d → ℝ ↦ fderiv ℝ (f ∘ mk) y (Pi.single i (1 : ℝ)) :=
    funext (hf.coordPartialDeriv_mk i)
  rw [heq]
  exact (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

lemma IsSmoothTorus.memLp {n : WithTop ℕ∞} {f : UnitAddTorus (Fin d) → ℝ} (hf : IsSmoothTorus n f)
    (p : ENNReal) : MemLp f p volume := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  exact MemLp.of_bound hf.continuous.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))

lemma isSmoothTorus_const (n : WithTop ℕ∞) (c : ℝ) :
    IsSmoothTorus n (fun _ : UnitAddTorus (Fin d) ↦ c) := contDiff_const

/-- Spatial gradient $\nabla f(x) \in \mathbb{R}^d$ on `UnitAddTorus (Fin d)`. -/
noncomputable def grad (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  fun i ↦ coordPartialDeriv i f x

lemma grad_def (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    grad f x = fun i ↦ coordPartialDeriv i f x := rfl

@[simp] lemma grad_apply (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) (i : Fin d) :
    grad f x i = coordPartialDeriv i f x := rfl

/-- Squared Euclidean gradient norm $|\nabla f(x)|^2 = \sum_{i=0}^{d-1} (\partial_{x_i} f(x))^2$. -/
noncomputable def gradNormSq (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ i : Fin d, (coordPartialDeriv i f x) ^ 2

lemma gradNormSq_def (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    gradNormSq f x = ∑ i : Fin d, (coordPartialDeriv i f x) ^ 2 := rfl

lemma gradNormSq_nonneg (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    0 ≤ gradNormSq f x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Directional advection $(u \cdot \nabla f)(x) = \sum_{i=0}^{d-1} u_i(x) \partial_{x_i} f(x)$. -/
noncomputable def dotGrad (u : UnitAddTorus (Fin d) → Fin d → ℝ) (f : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ i : Fin d, u x i * coordPartialDeriv i f x

lemma dotGrad_def (u : UnitAddTorus (Fin d) → Fin d → ℝ) (f : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    dotGrad u f x = ∑ i : Fin d, u x i * coordPartialDeriv i f x := rfl

@[simp] lemma dotGrad_zero_left (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    dotGrad 0 f x = 0 := by simp [dotGrad_def]

/-- Spatial divergence $(\nabla \cdot u)(x) = \sum_{i=0}^{d-1} \partial_{x_i} u_i(x)$. -/
noncomputable def div (u : UnitAddTorus (Fin d) → Fin d → ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ i : Fin d, coordPartialDeriv i (fun y ↦ u y i) x

lemma div_def (u : UnitAddTorus (Fin d) → Fin d → ℝ) (x : UnitAddTorus (Fin d)) :
    div u x = ∑ i : Fin d, coordPartialDeriv i (fun y ↦ u y i) x := rfl

/-- Pointwise divergence-freeness $\nabla \cdot u = 0$ on `UnitAddTorus (Fin d)` with coordinatewise
differentiability of every component $u_i$ along $x_i$. -/
def IsDivergenceFree (u : UnitAddTorus (Fin d) → Fin d → ℝ) : Prop :=
  (∀ i : Fin d, DifferentiableCoord i (fun x ↦ u x i)) ∧
    ∀ x : UnitAddTorus (Fin d), div u x = 0

@[simp] lemma isDivergenceFree_iff {u : UnitAddTorus (Fin d) → Fin d → ℝ} :
    IsDivergenceFree u ↔
      (∀ i : Fin d, DifferentiableCoord i (fun x ↦ u x i)) ∧
        ∀ x : UnitAddTorus (Fin d), div u x = 0 := Iff.rfl

/-- Periodic spatial Laplacian $\Delta f(x) = \sum_{i=0}^{d-1} \partial_{x_i}^2 f(x)$. -/
noncomputable def laplacian (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ i : Fin d, coordPartialDeriv i (coordPartialDeriv i f) x

lemma laplacian_def (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    laplacian f x = ∑ i : Fin d, coordPartialDeriv i (coordPartialDeriv i f) x := rfl

/-- Squared $L^2(\mathbb{T}^d)$ norm $\int_{\mathbb{T}^d} f(x)^2 \, dx$. -/
noncomputable def l2NormSq (f : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  ∫ x : UnitAddTorus (Fin d), (f x) ^ 2

lemma l2NormSq_def (f : UnitAddTorus (Fin d) → ℝ) :
    l2NormSq f = ∫ x : UnitAddTorus (Fin d), (f x) ^ 2 := rfl

lemma l2NormSq_nonneg (f : UnitAddTorus (Fin d) → ℝ) : 0 ≤ l2NormSq f :=
  integral_nonneg fun x ↦ sq_nonneg (f x)

/-- Dirichlet energy $\mathcal{E}(f) = \int_{\mathbb{T}^d} |\nabla f(x)|^2 \, dx$. -/
noncomputable def dirichletEnergy (f : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  ∫ x : UnitAddTorus (Fin d), gradNormSq f x

lemma dirichletEnergy_def (f : UnitAddTorus (Fin d) → ℝ) :
    dirichletEnergy f = ∫ x : UnitAddTorus (Fin d), gradNormSq f x := rfl

lemma dirichletEnergy_nonneg (f : UnitAddTorus (Fin d) → ℝ) : 0 ≤ dirichletEnergy f :=
  integral_nonneg fun x ↦ gradNormSq_nonneg f x

@[simp] lemma coordPartialDeriv_const (i : Fin d) (c : ℝ) (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (fun _ ↦ c) x = 0 := deriv_const 0 c

@[simp] lemma gradNormSq_const (c : ℝ) (x : UnitAddTorus (Fin d)) :
    gradNormSq (fun _ ↦ c) x = 0 := by simp [gradNormSq_def]

@[simp] lemma dotGrad_const_right (u : UnitAddTorus (Fin d) → Fin d → ℝ) (c : ℝ)
    (x : UnitAddTorus (Fin d)) : dotGrad u (fun _ ↦ c) x = 0 := by simp [dotGrad_def]

@[simp] lemma laplacian_const (c : ℝ) (x : UnitAddTorus (Fin d)) :
    laplacian (fun _ ↦ c) x = 0 := by
  simp only [laplacian_def,
    show ∀ i : Fin d, coordPartialDeriv i (fun _ : UnitAddTorus (Fin d) ↦ c) = fun _ ↦ 0
      from fun i ↦ funext (coordPartialDeriv_const i c),
    coordPartialDeriv_const, Finset.sum_const_zero]

@[simp] lemma dirichletEnergy_const (c : ℝ) :
    dirichletEnergy (fun _ : UnitAddTorus (Fin d) ↦ c) = 0 := by simp [dirichletEnergy_def]

lemma coordPartialDeriv_add {i : Fin d} {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : DifferentiableCoord i f) (hg : DifferentiableCoord i g) (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (fun y ↦ f y + g y) x = coordPartialDeriv i f x + coordPartialDeriv i g x :=
  deriv_add (hf x) (hg x)

lemma coordPartialDeriv_sub {i : Fin d} {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : DifferentiableCoord i f) (hg : DifferentiableCoord i g) (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (fun y ↦ f y - g y) x = coordPartialDeriv i f x - coordPartialDeriv i g x :=
  deriv_sub (hf x) (hg x)

@[simp] lemma coordPartialDeriv_smul (i : Fin d) (c : ℝ) (f : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (fun y ↦ c * f y) x = c * coordPartialDeriv i f x := deriv_const_mul_field c

@[simp] lemma coordPartialDeriv_neg (i : Fin d) (f : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (fun y ↦ -f y) x = -coordPartialDeriv i f x := deriv.neg

lemma coordPartialDeriv_mul {i : Fin d} {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : DifferentiableCoord i f) (hg : DifferentiableCoord i g) (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (fun y ↦ f y * g y) x =
      coordPartialDeriv i f x * g x + f x * coordPartialDeriv i g x := by
  simpa [coordPartialDeriv_def, Pi.mul_def] using deriv_mul (hf x) (hg x)

lemma DifferentiableCoord.comp {i : Fin d} {Φ : ℝ → ℝ} {f : UnitAddTorus (Fin d) → ℝ}
    (hΦ : Differentiable ℝ Φ) (hf : DifferentiableCoord i f) :
    DifferentiableCoord i (fun x ↦ Φ (f x)) := fun x ↦ by
  simpa [Function.comp_def] using (hΦ (f (coordTranslate x i 0))).comp 0 (hf x)

lemma DifferentiableCoord.mul {i : Fin d} {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : DifferentiableCoord i f) (hg : DifferentiableCoord i g) :
    DifferentiableCoord i (fun x ↦ f x * g x) := fun x ↦ (hf x).mul (hg x)

lemma coordPartialDeriv_comp {i : Fin d} {Φ : ℝ → ℝ} {f : UnitAddTorus (Fin d) → ℝ}
    (hΦ : Differentiable ℝ Φ) (hf : DifferentiableCoord i f) (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (fun y ↦ Φ (f y)) x = deriv Φ (f x) * coordPartialDeriv i f x := by
  simpa [coordPartialDeriv_def, Function.comp_def] using
    deriv_comp 0 (hΦ (f (coordTranslate x i 0))) (hf x)

lemma dotGrad_comp {u : UnitAddTorus (Fin d) → Fin d → ℝ} {Φ : ℝ → ℝ}
    {f : UnitAddTorus (Fin d) → ℝ} (hΦ : Differentiable ℝ Φ)
    (hf : ∀ i, DifferentiableCoord i f) (x : UnitAddTorus (Fin d)) :
    dotGrad u (fun y ↦ Φ (f y)) x = deriv Φ (f x) * dotGrad u f x := by
  simp only [dotGrad_def, coordPartialDeriv_comp hΦ (hf _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma coordPartialDeriv_coordPartialDeriv_comp {i : Fin d} {Φ : ℝ → ℝ}
    {f : UnitAddTorus (Fin d) → ℝ}
    (hΦ : Differentiable ℝ Φ) (hΦ' : Differentiable ℝ (deriv Φ))
    (hf : DifferentiableCoord i f) (hf' : DifferentiableCoord i (coordPartialDeriv i f))
    (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (coordPartialDeriv i (fun y ↦ Φ (f y))) x =
      deriv (deriv Φ) (f x) * (coordPartialDeriv i f x) ^ 2 +
        deriv Φ (f x) * coordPartialDeriv i (coordPartialDeriv i f) x := by
  have h1 : coordPartialDeriv i (fun y ↦ Φ (f y)) =
      fun y ↦ deriv Φ (f y) * coordPartialDeriv i f y :=
    funext (coordPartialDeriv_comp hΦ hf)
  rw [h1, coordPartialDeriv_mul (DifferentiableCoord.comp hΦ' hf) hf' x,
    coordPartialDeriv_comp hΦ' hf x]
  ring

lemma laplacian_comp {Φ : ℝ → ℝ} {f : UnitAddTorus (Fin d) → ℝ}
    (hΦ : Differentiable ℝ Φ) (hΦ' : Differentiable ℝ (deriv Φ))
    (hf : ∀ i, DifferentiableCoord i f) (hf' : ∀ i, DifferentiableCoord i (coordPartialDeriv i f))
    (x : UnitAddTorus (Fin d)) :
    laplacian (fun y ↦ Φ (f y)) x =
      deriv (deriv Φ) (f x) * gradNormSq f x + deriv Φ (f x) * laplacian f x := by
  simp only [laplacian_def, gradNormSq_def,
    coordPartialDeriv_coordPartialDeriv_comp hΦ hΦ' (hf _) (hf' _),
    Finset.sum_add_distrib, Finset.mul_sum]

/-! ### Integration by parts on `UnitAddTorus (Fin d)` -/

lemma integral_coordTranslate_coordPartialDeriv_eq_zero {i : Fin d} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : DifferentiableCoord i f) (hcont : Continuous (coordPartialDeriv i f))
    (x : UnitAddTorus (Fin d)) :
    (∫ s in (0 : ℝ)..1, coordPartialDeriv i f (coordTranslate x i s)) = 0 := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ f (coordTranslate x i t))
        (coordPartialDeriv i f (coordTranslate x i s)) s :=
    fun s _ ↦ hasDerivAt_coordTranslate hf x s
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ coordPartialDeriv i f (coordTranslate x i s)) volume 0 1 :=
    (hcont.comp (continuous_coordTranslate x i)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : coordTranslate x i 1 = coordTranslate x i 0 := by
    simpa using coordTranslate_add_one x i 0
  simp [hper]

lemma integral_coordPartialDeriv_eq_zero {i : Fin d} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : DifferentiableCoord i f) (hcont : Continuous (coordPartialDeriv i f)) :
    (∫ x : UnitAddTorus (Fin d), coordPartialDeriv i f x) = 0 := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hμI : IsProbabilityMeasure μI := ⟨by simp [μI, Real.volume_Ioc]⟩
  have hcomp : Continuous
      (fun p : UnitAddTorus (Fin d) × ℝ ↦ coordPartialDeriv i f (coordTranslate p.1 i p.2)) :=
    hcont.comp (continuous_uncurry_coordTranslate i)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hint : Integrable (Function.uncurry fun (x : UnitAddTorus (Fin d)) (s : ℝ) ↦
      coordPartialDeriv i f (coordTranslate x i s)) (volume.prod μI) :=
    (integrable_const C).mono' hcomp.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hC (coordTranslate p.1 i p.2) (Set.mem_univ _))
  have hswap := MeasureTheory.integral_integral_swap hint
  have h1 : (∫ s, (∫ x : UnitAddTorus (Fin d), coordPartialDeriv i f (coordTranslate x i s)) ∂μI) =
      ∫ x : UnitAddTorus (Fin d), coordPartialDeriv i f x := by
    simp [μI, integral_coordTranslate_eq_self]
  have h2 : (∫ x : UnitAddTorus (Fin d),
      (∫ s, coordPartialDeriv i f (coordTranslate x i s) ∂μI)) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    have hI := integral_coordTranslate_coordPartialDeriv_eq_zero hf hcont x
    rwa [intervalIntegral.integral_of_le zero_le_one] at hI
  linarith

/-- Spatial integration by parts for `coordPartialDeriv` on `UnitAddTorus (Fin d)`. -/
lemma integral_coordPartialDeriv_mul {i : Fin d} {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hdf : DifferentiableCoord i f) (hdg : DifferentiableCoord i g)
    (hcdf : Continuous (coordPartialDeriv i f)) (hcdg : Continuous (coordPartialDeriv i g)) :
    (∫ x : UnitAddTorus (Fin d), coordPartialDeriv i f x * g x) =
      - ∫ x : UnitAddTorus (Fin d), f x * coordPartialDeriv i g x := by
  have heq : coordPartialDeriv i (fun x ↦ f x * g x) =
      fun x ↦ coordPartialDeriv i f x * g x + f x * coordPartialDeriv i g x :=
    funext (coordPartialDeriv_mul hdf hdg)
  have hfg_cont : Continuous (coordPartialDeriv i (fun x ↦ f x * g x)) := by
    rw [heq]; exact (hcdf.mul hg).add (hf.mul hcdg)
  have hzero := integral_coordPartialDeriv_eq_zero (hdf.mul hdg) hfg_cont
  have hsum : (∫ x : UnitAddTorus (Fin d), coordPartialDeriv i (fun y ↦ f y * g y) x) =
      (∫ x : UnitAddTorus (Fin d), coordPartialDeriv i f x * g x) +
        (∫ x : UnitAddTorus (Fin d), f x * coordPartialDeriv i g x) := by
    rw [heq]
    exact integral_add (f := fun x ↦ coordPartialDeriv i f x * g x)
      (g := fun x ↦ f x * coordPartialDeriv i g x)
      (integrable_of_continuous (hcdf.mul hg)) (integrable_of_continuous (hf.mul hcdg))
  linarith

lemma integral_laplacian_mul {f g : UnitAddTorus (Fin d) → ℝ} (hg : Continuous g)
    (hdf' : ∀ i, DifferentiableCoord i (coordPartialDeriv i f)) (hdg : ∀ i, DifferentiableCoord i g)
    (hcdf : ∀ i, Continuous (coordPartialDeriv i f))
    (hcdf' : ∀ i, Continuous (coordPartialDeriv i (coordPartialDeriv i f)))
    (hcdg : ∀ i, Continuous (coordPartialDeriv i g)) :
    (∫ x : UnitAddTorus (Fin d), laplacian f x * g x) =
      - ∑ i : Fin d,
        ∫ x : UnitAddTorus (Fin d), coordPartialDeriv i f x * coordPartialDeriv i g x := by
  have heq : (fun x : UnitAddTorus (Fin d) ↦ laplacian f x * g x) =
      fun x : UnitAddTorus (Fin d) ↦
        ∑ i : Fin d, coordPartialDeriv i (coordPartialDeriv i f) x * g x := by
    ext x; simp [laplacian_def, Finset.sum_mul]
  rw [heq, integral_finsetSum (f := fun i x ↦ coordPartialDeriv i (coordPartialDeriv i f) x * g x)
    Finset.univ (fun i _ ↦ integrable_of_continuous ((hcdf' i).mul hg)),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_coordPartialDeriv_mul (hcdf i) hg (hdf' i) (hdg i) (hcdf' i) (hcdg i)

/-- Symmetry of the periodic Laplacian in $L^2(\mathbb{T}^d)$. -/
lemma integral_mul_laplacian {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hdf' : ∀ i, DifferentiableCoord i (coordPartialDeriv i f))
    (hdg' : ∀ i, DifferentiableCoord i (coordPartialDeriv i g))
    (hdf : ∀ i, DifferentiableCoord i f) (hdg : ∀ i, DifferentiableCoord i g)
    (hcdf : ∀ i, Continuous (coordPartialDeriv i f))
    (hcdg : ∀ i, Continuous (coordPartialDeriv i g))
    (hcdf' : ∀ i, Continuous (coordPartialDeriv i (coordPartialDeriv i f)))
    (hcdg' : ∀ i, Continuous (coordPartialDeriv i (coordPartialDeriv i g))) :
    (∫ x : UnitAddTorus (Fin d), f x * laplacian g x) =
      ∫ x : UnitAddTorus (Fin d), laplacian f x * g x := by
  have hcomm : (∫ x : UnitAddTorus (Fin d), f x * laplacian g x) =
      ∫ x : UnitAddTorus (Fin d), laplacian g x * f x := by congr 1; ext x; ring
  rw [hcomm, integral_laplacian_mul hf hdg' hdf hcdg hcdg' hcdf,
    integral_laplacian_mul hg hdf' hdg hcdf hcdf' hcdg]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ext x; ring

/-- Skew-symmetry of `dotGrad u` on `UnitAddTorus (Fin d)` when `IsDivergenceFree u`. -/
lemma integral_dotGrad_mul_of_isDivergenceFree {u : UnitAddTorus (Fin d) → Fin d → ℝ}
    {f g : UnitAddTorus (Fin d) → ℝ} (hdiv : IsDivergenceFree u)
    (hu : ∀ i, Continuous (fun x ↦ u x i))
    (hcdu : ∀ i, Continuous (coordPartialDeriv i (fun x ↦ u x i)))
    (hf : Continuous f) (hg : Continuous g)
    (hdf : ∀ i, DifferentiableCoord i f) (hdg : ∀ i, DifferentiableCoord i g)
    (hcdf : ∀ i, Continuous (coordPartialDeriv i f))
    (hcdg : ∀ i, Continuous (coordPartialDeriv i g)) :
    (∫ x : UnitAddTorus (Fin d), dotGrad u f x * g x) =
      - ∫ x : UnitAddTorus (Fin d), f x * dotGrad u g x := by
  have hdu : ∀ i, DifferentiableCoord i (fun x ↦ u x i) := (isDivergenceFree_iff.mp hdiv).1
  have hprod : ∀ i x, coordPartialDeriv i (fun y ↦ u y i * (f y * g y)) x =
      coordPartialDeriv i (fun z ↦ u z i) x * (f x * g x) +
        u x i * (coordPartialDeriv i f x * g x + f x * coordPartialDeriv i g x) := fun i x ↦ by
    rw [coordPartialDeriv_mul (hdu i) ((hdf i).mul (hdg i)) x,
      coordPartialDeriv_mul (hdf i) (hdg i) x]
  have hpoint : ∀ x : UnitAddTorus (Fin d), dotGrad u f x * g x + f x * dotGrad u g x =
      ∑ i : Fin d, coordPartialDeriv i (fun y ↦ u y i * (f y * g y)) x := fun x ↦ by
    simp_rw [hprod, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [show (∑ i : Fin d, coordPartialDeriv i (fun z ↦ u z i) x) = 0 from
      (isDivergenceFree_iff.mp hdiv).2 x, zero_mul, zero_add]
    simp only [dotGrad_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint1 : Integrable (fun x ↦ dotGrad u f x * g x) volume :=
    integrable_of_continuous ((continuous_finsetSum _ fun i _ ↦ (hu i).mul (hcdf i)).mul hg)
  have hint2 : Integrable (fun x ↦ f x * dotGrad u g x) volume :=
    integrable_of_continuous (hf.mul (continuous_finsetSum _ fun i _ ↦ (hu i).mul (hcdg i)))
  have hsum_zero : (∫ x : UnitAddTorus (Fin d),
      (dotGrad u f x * g x + f x * dotGrad u g x)) = 0 := by
    simp only [hpoint]
    have hcont_i : ∀ i : Fin d, Continuous (coordPartialDeriv i (fun y ↦ u y i * (f y * g y))) :=
      fun i ↦ by
        rw [show coordPartialDeriv i (fun y ↦ u y i * (f y * g y)) = _ from funext (hprod i)]
        exact ((hcdu i).mul (hf.mul hg)).add
          ((hu i).mul (((hcdf i).mul hg).add (hf.mul (hcdg i))))
    rw [integral_finsetSum (f := fun i x ↦ coordPartialDeriv i (fun y ↦ u y i * (f y * g y)) x)
      Finset.univ (fun i _ ↦ integrable_of_continuous (hcont_i i))]
    exact Finset.sum_eq_zero fun i _ ↦
      integral_coordPartialDeriv_eq_zero ((hdu i).mul ((hdf i).mul (hdg i))) (hcont_i i)
  rw [integral_add (f := fun x ↦ dotGrad u f x * g x) (g := fun x ↦ f x * dotGrad u g x)
    hint1 hint2] at hsum_zero
  linarith

/-! ### Trigonometric Fourier modes and Sobolev spaces $H^1(\mathbb{T}^d)$, $H^2(\mathbb{T}^d)$ -/

/-- Fundamental cosine Fourier mode $\cos(2\pi x_i)$ on `UnitAddTorus (Fin d)`. -/
noncomputable def cosMode (i : Fin d) (x : UnitAddTorus (Fin d)) : ℝ :=
  (fourier (T := (1 : ℝ)) 1 (x i)).re

/-- Fundamental sine Fourier mode $\sin(2\pi x_i)$ on `UnitAddTorus (Fin d)`. -/
noncomputable def sinMode (i : Fin d) (x : UnitAddTorus (Fin d)) : ℝ :=
  (fourier (T := (1 : ℝ)) 1 (x i)).im

lemma cosMode_def (i : Fin d) (x : UnitAddTorus (Fin d)) :
    cosMode i x = (fourier (T := (1 : ℝ)) 1 (x i)).re := rfl

lemma sinMode_def (i : Fin d) (x : UnitAddTorus (Fin d)) :
    sinMode i x = (fourier (T := (1 : ℝ)) 1 (x i)).im := rfl

private lemma fourier_one_coe (t : ℝ) :
    fourier (T := (1 : ℝ)) 1 (t : UnitAddCircle) =
      Complex.exp (↑(2 * Real.pi * t) * Complex.I) := by
  rw [fourier_coe_apply]; congr 1; push_cast; ring

@[simp] lemma cosMode_mk (i : Fin d) (y : Fin d → ℝ) :
    cosMode i (mk y) = Real.cos (2 * Real.pi * y i) := by
  rw [cosMode_def, mk_apply, fourier_one_coe, Complex.exp_ofReal_mul_I_re]

@[simp] lemma sinMode_mk (i : Fin d) (y : Fin d → ℝ) :
    sinMode i (mk y) = Real.sin (2 * Real.pi * y i) := by
  rw [sinMode_def, mk_apply, fourier_one_coe, Complex.exp_ofReal_mul_I_im]

@[simp] lemma cosMode_zero (i : Fin d) : cosMode i (0 : UnitAddTorus (Fin d)) = 1 := by
  rw [← mk_zero, cosMode_mk]; simp

@[simp] lemma sinMode_zero (i : Fin d) : sinMode i (0 : UnitAddTorus (Fin d)) = 0 := by
  rw [← mk_zero, sinMode_mk]; simp

@[simp] lemma cosMode_neg (i : Fin d) (x : UnitAddTorus (Fin d)) :
    cosMode i (-x) = cosMode i x := by
  obtain ⟨y, rfl⟩ := surjective_mk x; rw [← mk_neg, cosMode_mk, cosMode_mk]; simp [Real.cos_neg]

lemma abs_cosMode_le_one (i : Fin d) (x : UnitAddTorus (Fin d)) : |cosMode i x| ≤ 1 := by
  obtain ⟨y, rfl⟩ := surjective_mk x; rw [cosMode_mk]; exact Real.abs_cos_le_one _

lemma isSmoothTorus_cosMode (n : WithTop ℕ∞) (i : Fin d) : IsSmoothTorus n (cosMode i) := by
  rw [isSmoothTorus_iff, show cosMode i ∘ mk = fun y : Fin d → ℝ ↦ Real.cos (2 * Real.pi * y i)
    from funext (cosMode_mk i)]
  exact Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i))

lemma isSmoothTorus_sinMode (n : WithTop ℕ∞) (i : Fin d) : IsSmoothTorus n (sinMode i) := by
  rw [isSmoothTorus_iff, show sinMode i ∘ mk = fun y : Fin d → ℝ ↦ Real.sin (2 * Real.pi * y i)
    from funext (sinMode_mk i)]
  exact Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i))

private lemma hasDerivAt_two_pi_mul_add (c : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (c + s)) (2 * Real.pi) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_add c).const_mul (2 * Real.pi)

lemma coordPartialDeriv_cosMode_same (i : Fin d) (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (cosMode i) x = -(2 * Real.pi) * sinMode i x := by
  obtain ⟨y, rfl⟩ := surjective_mk x
  rw [coordPartialDeriv_def, sinMode_mk,
    show (fun s ↦ cosMode i (coordTranslate (mk y) i s)) =
        fun s ↦ Real.cos (2 * Real.pi * (y i + s))
      from funext fun s ↦ by rw [coordTranslate_mk, cosMode_mk]; simp,
    (hasDerivAt_two_pi_mul_add (y i)).cos.deriv, add_zero]; ring

lemma coordPartialDeriv_cosMode_of_ne {i j : Fin d} (hij : i ≠ j) (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (cosMode j) x = 0 := by
  obtain ⟨y, rfl⟩ := surjective_mk x
  rw [coordPartialDeriv_def, show (fun s ↦ cosMode j (coordTranslate (mk y) i s)) =
    fun _ ↦ Real.cos (2 * Real.pi * y j) from funext fun s ↦ by
      rw [coordTranslate_mk, cosMode_mk]; simp [hij.symm]]
  exact deriv_const 0 _

lemma coordPartialDeriv_sinMode_same (i : Fin d) (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (sinMode i) x = 2 * Real.pi * cosMode i x := by
  obtain ⟨y, rfl⟩ := surjective_mk x
  rw [coordPartialDeriv_def, cosMode_mk,
    show (fun s ↦ sinMode i (coordTranslate (mk y) i s)) =
        fun s ↦ Real.sin (2 * Real.pi * (y i + s))
      from funext fun s ↦ by rw [coordTranslate_mk, sinMode_mk]; simp,
    (hasDerivAt_two_pi_mul_add (y i)).sin.deriv, add_zero]; ring

lemma laplacian_cosMode (i : Fin d) (x : UnitAddTorus (Fin d)) :
    laplacian (cosMode i) x = -(4 * Real.pi ^ 2) * cosMode i x := by
  rw [laplacian_def, Finset.sum_eq_single i]
  · rw [show coordPartialDeriv i (cosMode i) = fun z ↦ -(2 * Real.pi) * sinMode i z from
      funext (coordPartialDeriv_cosMode_same i),
      coordPartialDeriv_smul, coordPartialDeriv_sinMode_same]; ring
  · intro j _ hne
    rw [show coordPartialDeriv j (cosMode i) = fun _ ↦ 0 from
      funext (coordPartialDeriv_cosMode_of_ne hne), coordPartialDeriv_const]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma gradNormSq_cosMode (i : Fin d) (x : UnitAddTorus (Fin d)) :
    gradNormSq (cosMode i) x = 4 * Real.pi ^ 2 * (sinMode i x) ^ 2 := by
  rw [gradNormSq_def, Finset.sum_eq_single i]
  · rw [coordPartialDeriv_cosMode_same]; ring
  · intro j _ hne; rw [coordPartialDeriv_cosMode_of_ne hne]; simp
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma integral_cosMode_eq_zero (i : Fin d) :
    (∫ x : UnitAddTorus (Fin d), cosMode i x) = 0 := by
  have hsmooth := isSmoothTorus_sinMode (⊤ : ℕ∞) i
  have hzero := integral_coordPartialDeriv_eq_zero
    (hsmooth.differentiableCoord i) (hsmooth.coordPartialDeriv i).continuous
  simp_rw [coordPartialDeriv_sinMode_same, integral_const_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (by positivity)

/-- Both $\int_{\mathbb{T}^d} \cos^2(2\pi x_i)$ and $\int_{\mathbb{T}^d} \sin^2(2\pi x_i)$ equal
$1 / 2$. -/
lemma l2NormSq_cosMode_and_sinMode_eq_half (i : Fin d) :
    l2NormSq (cosMode i) = 1 / 2 ∧ l2NormSq (sinMode i) = 1 / 2 := by
  have hshift : ∀ x : UnitAddTorus (Fin d),
      (cosMode i (coordTranslate x i (1 / 4 : ℝ))) ^ 2 = (sinMode i x) ^ 2 := fun x ↦ by
    obtain ⟨y, rfl⟩ := surjective_mk x; rw [coordTranslate_mk, cosMode_mk, sinMode_mk]
    have harg : 2 * Real.pi * (y + Pi.single (M := fun _ ↦ ℝ) i (1 / 4 : ℝ)) i =
        2 * Real.pi * y i + Real.pi / 2 := by simp; ring
    rw [harg, Real.cos_add_pi_div_two]; ring
  have heq_int : l2NormSq (cosMode i) = l2NormSq (sinMode i) := by
    rw [l2NormSq_def, l2NormSq_def,
      ← integral_coordTranslate_eq_self (fun x ↦ (cosMode i x) ^ 2) i (1 / 4 : ℝ)]
    exact integral_congr_ae (Eventually.of_forall hshift)
  have hpyth : ∀ x : UnitAddTorus (Fin d), (cosMode i x) ^ 2 + (sinMode i x) ^ 2 = 1 := fun x ↦ by
    obtain ⟨y, rfl⟩ := surjective_mk x; rw [cosMode_mk, sinMode_mk]; exact Real.cos_sq_add_sin_sq _
  have hsum : l2NormSq (cosMode i) + l2NormSq (sinMode i) = 1 := by
    rw [l2NormSq_def, l2NormSq_def,
      ← integral_add (f := fun x ↦ (cosMode i x) ^ 2) (g := fun x ↦ (sinMode i x) ^ 2)
        (integrable_of_continuous ((isSmoothTorus_cosMode (⊤ : ℕ∞) i).continuous.pow 2))
        (integrable_of_continuous ((isSmoothTorus_sinMode (⊤ : ℕ∞) i).continuous.pow 2))]
    simp [hpyth]
  constructor <;> linarith

/-- Exact Dirichlet energy $\mathcal{E}(\cos(2\pi x_i)) = 2\pi^2$. -/
lemma dirichletEnergy_cosMode_eq (i : Fin d) :
    dirichletEnergy (cosMode i) = 2 * Real.pi ^ 2 := by
  rw [dirichletEnergy_def]; simp_rw [gradNormSq_cosMode, integral_const_mul]
  rw [← l2NormSq_def, (l2NormSq_cosMode_and_sinMode_eq_half i).2]; ring

lemma dirichletEnergy_cosMode_pos (i : Fin d) : 0 < dirichletEnergy (cosMode i) := by
  rw [dirichletEnergy_cosMode_eq]; positivity

/-- `cosMode i` is not almost everywhere zero on `UnitAddTorus (Fin d)`. -/
lemma not_ae_eq_zero_cosMode (i : Fin d) :
    ¬ (cosMode i =ᵐ[volume] (0 : UnitAddTorus (Fin d) → ℝ)) := by
  intro hae
  have hsq : (fun x : UnitAddTorus (Fin d) ↦ (cosMode i x) ^ 2) =ᵐ[volume] 0 :=
    hae.mono fun x hx ↦ by simp [hx]
  have h0 : l2NormSq (cosMode i) = 0 := by
    rw [l2NormSq_def, integral_congr_ae hsq]; simp
  linarith [(l2NormSq_cosMode_and_sinMode_eq_half i).1]

/-- Zero spatial mean on `UnitAddTorus (Fin d)` with explicit $L^1$ integrability guard. -/
def IsMeanZero (f : UnitAddTorus (Fin d) → ℝ) : Prop :=
  Integrable f volume ∧ (∫ x : UnitAddTorus (Fin d), f x) = 0

@[simp] lemma isMeanZero_iff {f : UnitAddTorus (Fin d) → ℝ} :
    IsMeanZero f ↔ Integrable f volume ∧ (∫ x : UnitAddTorus (Fin d), f x) = 0 := Iff.rfl

lemma isMeanZero_cosMode (i : Fin d) : IsMeanZero (cosMode i) :=
  ⟨((isSmoothTorus_cosMode (⊤ : ℕ∞) i).memLp 1).integrable le_rfl, integral_cosMode_eq_zero i⟩

/-- Any mean-zero function on `UnitAddTorus (Fin d)` that is not almost everywhere zero is not
almost everywhere equal to any real constant. -/
lemma not_ae_eq_const_of_isMeanZero_of_not_ae_zero {f : UnitAddTorus (Fin d) → ℝ}
    (hmean : IsMeanZero f) (hne : ¬ (f =ᵐ[volume] 0)) (b : ℝ) :
    ¬ (f =ᵐ[volume] fun _ : UnitAddTorus (Fin d) ↦ b) := by
  intro hb
  have hb0 : b = 0 := by
    have hint := integral_congr_ae hb
    rw [hmean.2, integral_const, probReal_univ, one_smul] at hint
    exact hint.symm
  subst hb0
  exact hne hb

/-- Weak Sobolev space $H^1(\mathbb{T}^d)$: `f ∈ L^2(\mathbb{T}^d)` with weak coordinate
derivatives `g i ∈ L^2(\mathbb{T}^d)` against all $C^\infty$ periodic test functions. -/
def MemH1 (f : UnitAddTorus (Fin d) → ℝ) : Prop :=
  MemLp f 2 volume ∧
    ∃ g : Fin d → UnitAddTorus (Fin d) → ℝ,
      (∀ i : Fin d, MemLp (g i) 2 volume) ∧
      ∀ (i : Fin d) (φ : UnitAddTorus (Fin d) → ℝ), IsSmoothTorus (⊤ : ℕ∞) φ →
        (∫ x : UnitAddTorus (Fin d), f x * coordPartialDeriv i φ x) =
          - ∫ x : UnitAddTorus (Fin d), g i x * φ x

@[simp] lemma memH1_iff {f : UnitAddTorus (Fin d) → ℝ} :
    MemH1 f ↔
      MemLp f 2 volume ∧
        ∃ g : Fin d → UnitAddTorus (Fin d) → ℝ,
          (∀ i : Fin d, MemLp (g i) 2 volume) ∧
          ∀ (i : Fin d) (φ : UnitAddTorus (Fin d) → ℝ), IsSmoothTorus (⊤ : ℕ∞) φ →
            (∫ x : UnitAddTorus (Fin d), f x * coordPartialDeriv i φ x) =
              - ∫ x : UnitAddTorus (Fin d), g i x * φ x := Iff.rfl

/-- Weak Sobolev space $H^2(\mathbb{T}^d) = W^{2,2}(\mathbb{T}^d)$ on `UnitAddTorus (Fin d)`
against all $C^\infty$ periodic test functions. -/
def MemH2 (f : UnitAddTorus (Fin d) → ℝ) : Prop :=
  MemLp f 2 volume ∧
    ∃ (g : Fin d → UnitAddTorus (Fin d) → ℝ) (h : Fin d → Fin d → UnitAddTorus (Fin d) → ℝ),
      (∀ i : Fin d, MemLp (g i) 2 volume) ∧
      (∀ i j : Fin d, MemLp (h i j) 2 volume) ∧
      (∀ (i : Fin d) (φ : UnitAddTorus (Fin d) → ℝ), IsSmoothTorus (⊤ : ℕ∞) φ →
        (∫ x : UnitAddTorus (Fin d), f x * coordPartialDeriv i φ x) =
          - ∫ x : UnitAddTorus (Fin d), g i x * φ x) ∧
      (∀ (i j : Fin d) (φ : UnitAddTorus (Fin d) → ℝ), IsSmoothTorus (⊤ : ℕ∞) φ →
        (∫ x : UnitAddTorus (Fin d), f x * coordPartialDeriv i (coordPartialDeriv j φ) x) =
          ∫ x : UnitAddTorus (Fin d), h i j x * φ x)

@[simp] lemma memH2_iff {f : UnitAddTorus (Fin d) → ℝ} :
    MemH2 f ↔
      MemLp f 2 volume ∧
        ∃ (g : Fin d → UnitAddTorus (Fin d) → ℝ)
          (h : Fin d → Fin d → UnitAddTorus (Fin d) → ℝ),
          (∀ i : Fin d, MemLp (g i) 2 volume) ∧
          (∀ i j : Fin d, MemLp (h i j) 2 volume) ∧
          (∀ (i : Fin d) (φ : UnitAddTorus (Fin d) → ℝ), IsSmoothTorus (⊤ : ℕ∞) φ →
            (∫ x : UnitAddTorus (Fin d), f x * coordPartialDeriv i φ x) =
              - ∫ x : UnitAddTorus (Fin d), g i x * φ x) ∧
          (∀ (i j : Fin d) (φ : UnitAddTorus (Fin d) → ℝ), IsSmoothTorus (⊤ : ℕ∞) φ →
            (∫ x : UnitAddTorus (Fin d), f x * coordPartialDeriv i (coordPartialDeriv j φ) x) =
              ∫ x : UnitAddTorus (Fin d), h i j x * φ x) := Iff.rfl

/-- Every $H^2(\mathbb{T}^d)$ function belongs to $H^1(\mathbb{T}^d)$. -/
lemma MemH2.memH1 {f : UnitAddTorus (Fin d) → ℝ} (hf : MemH2 f) : MemH1 f := by
  obtain ⟨hf2, g, _, hg, _, hibp, _⟩ := hf
  exact ⟨hf2, g, hg, hibp⟩

lemma IsSmoothTorus.memH2 {f : UnitAddTorus (Fin d) → ℝ} (hf : IsSmoothTorus (⊤ : ℕ∞) f) :
    MemH2 f := by
  refine ⟨hf.memLp 2, fun i ↦ UnitAddTorus.coordPartialDeriv i f,
    fun i j ↦ UnitAddTorus.coordPartialDeriv j (UnitAddTorus.coordPartialDeriv i f),
    fun i ↦ (hf.coordPartialDeriv i).memLp 2,
    fun i j ↦ ((hf.coordPartialDeriv i).coordPartialDeriv j).memLp 2, ?_, ?_⟩
  · intro i φ hφ
    linarith [integral_coordPartialDeriv_mul hf.continuous hφ.continuous
      (hf.differentiableCoord i) (hφ.differentiableCoord i)
      (hf.coordPartialDeriv i).continuous (hφ.coordPartialDeriv i).continuous]
  · intro i j φ hφ
    have h1 := integral_coordPartialDeriv_mul hf.continuous (hφ.coordPartialDeriv j).continuous
      (hf.differentiableCoord i) ((hφ.coordPartialDeriv j).differentiableCoord i)
      (hf.coordPartialDeriv i).continuous ((hφ.coordPartialDeriv j).coordPartialDeriv i).continuous
    have h2 := integral_coordPartialDeriv_mul (hf.coordPartialDeriv i).continuous hφ.continuous
      ((hf.coordPartialDeriv i).differentiableCoord j) (hφ.differentiableCoord j)
      ((hf.coordPartialDeriv i).coordPartialDeriv j).continuous (hφ.coordPartialDeriv j).continuous
    linarith

lemma memH2_cosMode (i : Fin d) : MemH2 (cosMode i) := (isSmoothTorus_cosMode (⊤ : ℕ∞) i).memH2

end UnitAddTorus
