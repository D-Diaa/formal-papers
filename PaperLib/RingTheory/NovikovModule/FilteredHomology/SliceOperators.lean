module

public import PaperLib.RingTheory.NovikovModule.Perturbation.StepFiltration

/-!
# Window Quotients, Associated Graded Symbol Maps, and Perturbation Invariance

An $R$-linear map $f : \widehat{M}_R(F_1) \to \widehat{M}_R(F_0)$ of potential shift at most $0$
(`TauCeti.NovikovModule.HasPotentialShift f 0`) preserves `potentialSubmodule` and
`strictPotentialSubmodule` at every cutoff $C \in \mathbb{R}$, restricting to stage maps
$U_C^R(F_1) \to U_C^R(F_0)$ (`restrictPotentialSubmodule`) and descending both to finite-window
quotients $U_C^R(F) / U_{C - \eta}^R(F)$ (`WindowQuotient`, `windowMap`) and associated graded
modules $\mathrm{gr}_C\,\widehat{M}_R(F)$ (`associatedGradedMap`, `associatedGradedFiberMap`).

This module establishes the functoriality and square-zero compatibility of stage, window, and
associated graded slice operators, explicit matrix-coefficient formulas on potential fibres via
`toKernel`, and perturbation invariance of associated graded and finite-window slices under
strictly potential-lowering perturbations.

## Main declarations

* `NovikovModule.WindowQuotient`,
  `NovikovModule.HasPotentialShift.mem_potentialSubmodule_of_nonpos`,
  `NovikovModule.HasPotentialShift.mem_potentialSubmodule_zero`,
  `NovikovModule.HasPotentialShift.mem_strictPotentialSubmodule`,
  `NovikovModule.HasPotentialShift.mem_strictPotentialSubmodule_zero`,
  `NovikovModule.restrictPotentialSubmodule`,
  `NovikovModule.windowMap`, `NovikovModule.associatedGradedMap`,
  `NovikovModule.associatedGradedFiberMap`,
  `NovikovModule.associatedGradedFiberMap_apply_eq_sum`,
  `NovikovModule.instSubsingletonWindowQuotientZero`,
  `NovikovModule.restrictPotentialSubmodule_comp_self`,
  `NovikovModule.windowMap_comp_self`,
  `NovikovModule.associatedGradedMap_comp_self`,
  `NovikovModule.restrictPotentialSubmodule_comp_eq_of_comp_eq`,
  `NovikovModule.windowMap_comp_eq_of_comp_eq`: window quotients, stage restrictions,
  associated graded symbol maps, fibre kernel formulas, and differential/chain-map compatibility.
* `NovikovModule.associatedGradedMapOfMapsTo`,
  `NovikovModule.associatedGradedMap_add_of_mapsTo_strictPotentialSubmodule`,
  `NovikovModule.hasPotentialShift_add_zero_of_neg`,
  `NovikovModule.associatedGradedMap_add_of_hasPotentialShift_neg`,
  `NovikovModule.windowMap_add_of_hasPotentialShift_neg`: levelwise and uniform
  negative-shift perturbation invariance of associated graded and finite-window slices.
-/

@[expose] public section

noncomputable section

namespace NovikovModule

open TauCeti (NovikovModule)
open TauCeti.NovikovModule
open PaperLib.NovikovModule

/-! ### 1. Window quotients, associated graded symbol maps, and restricted differentials -/

section SliceOperators

variable {R S S₁ S₂ S₀ : Type*} [Ring R]
  {F : S → ℝ} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ}

variable (R F) in
/-- The finite-window quotient $R$-module $U_C^R(F) / U_{C - \eta}^R(F)$ at cutoff $C$ and width
$\eta$, realized via preimage along the submodule inclusion of `potentialSubmodule R F C`. -/
abbrev WindowQuotient (C η : ℝ) : Type _ :=
  potentialSubmodule R F C ⧸
    (potentialSubmodule R F (C - η)).comap (potentialSubmodule R F C).subtype

/-- An $R$-linear map of nonpositive potential shift $C \le 0$ preserves `potentialSubmodule`. -/
theorem HasPotentialShift.mem_potentialSubmodule_of_nonpos
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {C : ℝ}
    (hf : HasPotentialShift f C) (hC : C ≤ 0) {D : ℝ} {a : NovikovModule R F₁}
    (ha : a ∈ potentialSubmodule R F₁ D) : f a ∈ potentialSubmodule R F₀ D := by
  rw [mem_potentialSubmodule_iff_mem_potentialFiltration] at ha ⊢
  exact monotone_potentialFiltration (by linarith) (hf D a ha)

/-- An $R$-linear map of potential shift at most $0$ preserves `potentialSubmodule` at every
cutoff $D \in \mathbb{R}$. -/
theorem HasPotentialShift.mem_potentialSubmodule_zero
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} (hf : HasPotentialShift f 0) {D : ℝ}
    {a : NovikovModule R F₁} (ha : a ∈ potentialSubmodule R F₁ D) :
    f a ∈ potentialSubmodule R F₀ D :=
  HasPotentialShift.mem_potentialSubmodule_of_nonpos hf le_rfl ha

/-- An $R$-linear map of potential shift at most $C$ maps `strictPotentialSubmodule R F₁ D` into
`strictPotentialSubmodule R F₀ (D + C)` for every cutoff $D \in \mathbb{R}$. -/
theorem HasPotentialShift.mem_strictPotentialSubmodule
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {C : ℝ}
    (hf : HasPotentialShift f C) {D : ℝ} {a : NovikovModule R F₁}
    (ha : a ∈ strictPotentialSubmodule R F₁ D) :
    f a ∈ strictPotentialSubmodule R F₀ (D + C) := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · have hsup : supPotential a < D := (mem_strictPotentialSubmodule_iff_supPotential_lt ha0).1 ha
    have hmem : a ∈ potentialFiltration R F₁ (supPotential a) :=
      mem_potentialSubmodule_iff_mem_potentialFiltration.1 (mem_potentialSubmodule_supPotential a)
    exact potentialSubmodule_le_strictPotentialSubmodule_of_lt (by linarith)
      (mem_potentialSubmodule_iff_mem_potentialFiltration.2 (hf (supPotential a) a hmem))

/-- An $R$-linear map of potential shift at most $0$ preserves `strictPotentialSubmodule` at every
cutoff $C \in \mathbb{R}$. -/
theorem HasPotentialShift.mem_strictPotentialSubmodule_zero
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} (hf : HasPotentialShift f 0) {C : ℝ}
    {a : NovikovModule R F₁} (ha : a ∈ strictPotentialSubmodule R F₁ C) :
    f a ∈ strictPotentialSubmodule R F₀ C := by
  simpa only [add_zero] using HasPotentialShift.mem_strictPotentialSubmodule hf ha

/-- Stage restriction $f^{\le C} : U_C^R(F_1) \to U_C^R(F_0)$ of a shift-$0$ linear map `f`. -/
def restrictPotentialSubmodule (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (C : ℝ) :
    potentialSubmodule R F₁ C →ₗ[R] potentialSubmodule R F₀ C :=
  f.restrict fun _ hx ↦ HasPotentialShift.mem_potentialSubmodule_zero hf hx

/-- Unfolding characterization of `restrictPotentialSubmodule`. -/
theorem restrictPotentialSubmodule_def (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (C : ℝ) :
    restrictPotentialSubmodule f hf C =
      f.restrict fun _ hx ↦ HasPotentialShift.mem_potentialSubmodule_zero hf hx :=
  rfl

/-- Underlying value in `NovikovModule R F₀` of `restrictPotentialSubmodule f hf C x`. -/
@[simp, grind =]
theorem restrictPotentialSubmodule_coe (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (C : ℝ) (x : potentialSubmodule R F₁ C) :
    (restrictPotentialSubmodule f hf C x : NovikovModule R F₀) = f x := rfl

/-- `restrictPotentialSubmodule` sends the identity endomorphism to `LinearMap.id`. -/
@[simp]
theorem restrictPotentialSubmodule_id (C : ℝ) :
    restrictPotentialSubmodule (LinearMap.id : Module.End R (NovikovModule R F))
      HasPotentialShift.id C = LinearMap.id := by ext x s; rfl

/-- `restrictPotentialSubmodule` sends the zero map to `0`. -/
@[simp]
theorem restrictPotentialSubmodule_zero (C : ℝ) :
    restrictPotentialSubmodule (0 : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
      (HasPotentialShift.zero 0) C = 0 := by ext x s; rfl

/-- `restrictPotentialSubmodule` preserves addition. -/
theorem restrictPotentialSubmodule_add (f g : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (hg : HasPotentialShift g 0) (C : ℝ) :
    restrictPotentialSubmodule (f + g) (hf.add hg) C =
      restrictPotentialSubmodule f hf C + restrictPotentialSubmodule g hg C := by ext x s; rfl

/-- `restrictPotentialSubmodule` preserves negation. -/
theorem restrictPotentialSubmodule_neg (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (C : ℝ) :
    restrictPotentialSubmodule (-f) hf.neg C = -restrictPotentialSubmodule f hf C := by ext x s; rfl

/-- `restrictPotentialSubmodule` preserves subtraction. -/
theorem restrictPotentialSubmodule_sub (f g : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (hg : HasPotentialShift g 0) (C : ℝ) :
    restrictPotentialSubmodule (f - g) (hf.sub hg) C =
      restrictPotentialSubmodule f hf C - restrictPotentialSubmodule g hg C := by ext x s; rfl

/-- `restrictPotentialSubmodule` preserves linear map composition. -/
theorem restrictPotentialSubmodule_comp (g : NovikovModule R F₂ →ₗ[R] NovikovModule R F₀)
    (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂)
    (hg : HasPotentialShift g 0) (hf : HasPotentialShift f 0) (C : ℝ) :
    restrictPotentialSubmodule (g ∘ₗ f) (by simpa only [add_zero] using hg.comp hf) C =
      restrictPotentialSubmodule g hg C ∘ₗ restrictPotentialSubmodule f hf C := by ext x s; rfl

/-- Window quotient map
$\overline{f}_{C, \eta} : U_C^R(F_1) / U_{C - \eta}^R(F_1) \to U_C^R(F_0) / U_{C - \eta}^R(F_0)$
induced by an $R$-linear map `f` of potential shift at most $0$. -/
def windowMap (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (C η : ℝ) :
    WindowQuotient R F₁ C η →ₗ[R] WindowQuotient R F₀ C η :=
  Submodule.mapQ
    ((potentialSubmodule R F₁ (C - η)).comap (potentialSubmodule R F₁ C).subtype)
    ((potentialSubmodule R F₀ (C - η)).comap (potentialSubmodule R F₀ C).subtype)
    (restrictPotentialSubmodule f hf C)
    fun _ hx ↦ HasPotentialShift.mem_potentialSubmodule_zero hf hx

/-- Unfolding characterization of `windowMap`. -/
theorem windowMap_def (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (C η : ℝ) :
    windowMap f hf C η = Submodule.mapQ
      ((potentialSubmodule R F₁ (C - η)).comap (potentialSubmodule R F₁ C).subtype)
      ((potentialSubmodule R F₀ (C - η)).comap (potentialSubmodule R F₀ C).subtype)
      (restrictPotentialSubmodule f hf C)
      (fun _ hx ↦ HasPotentialShift.mem_potentialSubmodule_zero hf hx) := rfl

/-- Action of `windowMap` on quotient classes `Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem windowMap_mk (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (C η : ℝ) (x : potentialSubmodule R F₁ C) :
    windowMap f hf C η (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (restrictPotentialSubmodule f hf C x) := rfl

/-- `windowMap` sends the identity endomorphism to `LinearMap.id`. -/
@[simp]
theorem windowMap_id (C η : ℝ) :
    windowMap (LinearMap.id : Module.End R (NovikovModule R F)) HasPotentialShift.id C η =
      LinearMap.id :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ by simp [Submodule.Quotient.mk''_eq_mk]

/-- `windowMap` sends the zero map to `0`. -/
@[simp]
theorem windowMap_zero (C η : ℝ) :
    windowMap (0 : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) (HasPotentialShift.zero 0) C η =
      0 :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ by simp [Submodule.Quotient.mk''_eq_mk]

/-- `windowMap` preserves addition. -/
theorem windowMap_add (f g : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (hg : HasPotentialShift g 0) (C η : ℝ) :
    windowMap (f + g) (hf.add hg) C η = windowMap f hf C η + windowMap g hg C η :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦ by
    rw [Submodule.Quotient.mk''_eq_mk, LinearMap.add_apply, windowMap_mk, windowMap_mk,
      windowMap_mk, ← Submodule.Quotient.mk_add]; rfl

/-- `windowMap` preserves negation. -/
theorem windowMap_neg (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (C η : ℝ) :
    windowMap (-f) hf.neg C η = -windowMap f hf C η :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦ by
    rw [Submodule.Quotient.mk''_eq_mk, LinearMap.neg_apply, windowMap_mk, windowMap_mk,
      ← Submodule.Quotient.mk_neg]; rfl

/-- `windowMap` preserves subtraction. -/
theorem windowMap_sub (f g : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (hg : HasPotentialShift g 0) (C η : ℝ) :
    windowMap (f - g) (hf.sub hg) C η = windowMap f hf C η - windowMap g hg C η :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦ by
    rw [Submodule.Quotient.mk''_eq_mk, LinearMap.sub_apply, windowMap_mk, windowMap_mk,
      windowMap_mk, ← Submodule.Quotient.mk_sub]; rfl

/-- `windowMap` preserves linear map composition. -/
theorem windowMap_comp (g : NovikovModule R F₂ →ₗ[R] NovikovModule R F₀)
    (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂)
    (hg : HasPotentialShift g 0) (hf : HasPotentialShift f 0) (C η : ℝ) :
    windowMap (g ∘ₗ f) (by simpa only [add_zero] using hg.comp hf) C η =
      windowMap g hg C η ∘ₗ windowMap f hf C η :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦ by
    rw [Submodule.Quotient.mk''_eq_mk, LinearMap.comp_apply, windowMap_mk, windowMap_mk,
      windowMap_mk]; rfl

/-- Level-$C$ associated graded symbol map
$\mathrm{gr}_C(f) : \mathrm{gr}_C\,\widehat{M}_R(F_1) \to \mathrm{gr}_C\,\widehat{M}_R(F_0)$
induced by an $R$-linear map `f` of potential shift at most $0$. -/
def associatedGradedMap (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (C : ℝ) :
    AssociatedGraded R F₁ C →ₗ[R] AssociatedGraded R F₀ C :=
  Submodule.mapQ
    ((strictPotentialSubmodule R F₁ C).comap (potentialSubmodule R F₁ C).subtype)
    ((strictPotentialSubmodule R F₀ C).comap (potentialSubmodule R F₀ C).subtype)
    (restrictPotentialSubmodule f hf C)
    fun _ hx ↦ HasPotentialShift.mem_strictPotentialSubmodule_zero hf hx

/-- Unfolding characterization of `associatedGradedMap`. -/
theorem associatedGradedMap_def (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (C : ℝ) :
    associatedGradedMap f hf C = Submodule.mapQ
      ((strictPotentialSubmodule R F₁ C).comap (potentialSubmodule R F₁ C).subtype)
      ((strictPotentialSubmodule R F₀ C).comap (potentialSubmodule R F₀ C).subtype)
      (restrictPotentialSubmodule f hf C)
      (fun _ hx ↦ HasPotentialShift.mem_strictPotentialSubmodule_zero hf hx) :=
  rfl

/-- Action of `associatedGradedMap` on quotient classes `Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem associatedGradedMap_mk (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (C : ℝ) (x : potentialSubmodule R F₁ C) :
    associatedGradedMap f hf C (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (restrictPotentialSubmodule f hf C x) := rfl

/-- `associatedGradedMap` sends the identity endomorphism to `LinearMap.id`. -/
@[simp]
theorem associatedGradedMap_id (C : ℝ) :
    associatedGradedMap (LinearMap.id : Module.End R (NovikovModule R F))
      HasPotentialShift.id C = LinearMap.id :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ by simp [Submodule.Quotient.mk''_eq_mk]

/-- `associatedGradedMap` sends the zero map to `0`. -/
@[simp]
theorem associatedGradedMap_zero (C : ℝ) :
    associatedGradedMap (0 : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
      (HasPotentialShift.zero 0) C = 0 :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ by simp [Submodule.Quotient.mk''_eq_mk]

/-- `associatedGradedMap` preserves addition. -/
theorem associatedGradedMap_add (f g : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (hg : HasPotentialShift g 0) (C : ℝ) :
    associatedGradedMap (f + g) (hf.add hg) C =
      associatedGradedMap f hf C + associatedGradedMap g hg C :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦ by
    rw [Submodule.Quotient.mk''_eq_mk, LinearMap.add_apply, associatedGradedMap_mk,
      associatedGradedMap_mk, associatedGradedMap_mk, ← Submodule.Quotient.mk_add]; rfl

/-- `associatedGradedMap` preserves negation. -/
theorem associatedGradedMap_neg (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (C : ℝ) :
    associatedGradedMap (-f) hf.neg C = -associatedGradedMap f hf C :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦ by
    rw [Submodule.Quotient.mk''_eq_mk, LinearMap.neg_apply, associatedGradedMap_mk,
      associatedGradedMap_mk, ← Submodule.Quotient.mk_neg]; rfl

/-- `associatedGradedMap` preserves subtraction. -/
theorem associatedGradedMap_sub (f g : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (hg : HasPotentialShift g 0) (C : ℝ) :
    associatedGradedMap (f - g) (hf.sub hg) C =
      associatedGradedMap f hf C - associatedGradedMap g hg C :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦ by
    rw [Submodule.Quotient.mk''_eq_mk, LinearMap.sub_apply, associatedGradedMap_mk,
      associatedGradedMap_mk, associatedGradedMap_mk, ← Submodule.Quotient.mk_sub]; rfl

/-- `associatedGradedMap` preserves linear map composition. -/
theorem associatedGradedMap_comp (g : NovikovModule R F₂ →ₗ[R] NovikovModule R F₀)
    (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂)
    (hg : HasPotentialShift g 0) (hf : HasPotentialShift f 0) (C : ℝ) :
    associatedGradedMap (g ∘ₗ f) (by simpa only [add_zero] using hg.comp hf) C =
      associatedGradedMap g hg C ∘ₗ associatedGradedMap f hf C :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦ by
    rw [Submodule.Quotient.mk''_eq_mk, LinearMap.comp_apply, associatedGradedMap_mk,
      associatedGradedMap_mk, associatedGradedMap_mk]; rfl

/-- Level-$C$ associated graded symbol map transported across `associatedGradedLinearEquiv` to
finitely supported combinations on the potential fibres $R^{(S_{1, C})} \to R^{(S_{0, C})}$. -/
def associatedGradedFiberMap (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (C : ℝ) :
    ({s₁ : S₁ // F₁ s₁ = C} →₀ R) →ₗ[R] ({s₀ : S₀ // F₀ s₀ = C} →₀ R) :=
  (associatedGradedLinearEquiv (R := R) (F := F₀) (C := C)).toLinearMap ∘ₗ
    associatedGradedMap f hf C ∘ₗ
      (associatedGradedLinearEquiv (R := R) (F := F₁) (C := C)).symm.toLinearMap

/-- Unfolding characterization of `associatedGradedFiberMap`. -/
theorem associatedGradedFiberMap_def (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hf : HasPotentialShift f 0) (C : ℝ) :
    associatedGradedFiberMap f hf C =
      (associatedGradedLinearEquiv (R := R) (F := F₀) (C := C)).toLinearMap ∘ₗ
        associatedGradedMap f hf C ∘ₗ
          (associatedGradedLinearEquiv (R := R) (F := F₁) (C := C)).symm.toLinearMap := rfl

/-- Compatibility of `associatedGradedMap` with `associatedGradedLinearEquiv` on classes. -/
theorem associatedGradedLinearEquiv_associatedGradedMap_mk
    (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) (hf : HasPotentialShift f 0)
    (C : ℝ) (x : potentialSubmodule R F₁ C) (s₀ : {s₀ : S₀ // F₀ s₀ = C}) :
    associatedGradedLinearEquiv (R := R) (F := F₀) (C := C)
        (associatedGradedMap f hf C (Submodule.Quotient.mk x)) s₀ = (f x).val s₀.val := by simp

/-- Fibre-coordinate evaluation of `associatedGradedFiberMap f hf C x` at `s₀`. -/
@[simp, grind =]
theorem associatedGradedFiberMap_apply
    (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) (hf : HasPotentialShift f 0)
    (C : ℝ) (x : {s₁ : S₁ // F₁ s₁ = C} →₀ R) (s₀ : {s₀ : S₀ // F₀ s₀ = C}) :
    associatedGradedFiberMap f hf C x s₀ =
      (f (ofFinsupp F₁ (x.mapDomain Subtype.val))).val s₀.val := by
  simp [associatedGradedFiberMap_def, liftFiberFinsupp_coe]

/-- Explicit matrix-coefficient formula for `associatedGradedFiberMap` in terms of `toKernel f` on
the level-$C$ potential fibres. -/
theorem associatedGradedFiberMap_apply_eq_sum
    (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) (hf : HasPotentialShift f 0)
    (C : ℝ) (x : {s₁ : S₁ // F₁ s₁ = C} →₀ R) (s₀ : {s₀ : S₀ // F₀ s₀ = C}) :
    associatedGradedFiberMap f hf C x s₀ =
      ∑ s₁ ∈ x.support, x s₁ * toKernel f s₁.val s₀.val := by
  classical
  rw [associatedGradedFiberMap_apply]
  have hval : (f (ofFinsupp F₁ (x.mapDomain Subtype.val))).val s₀.val =
      (kernelMap (potential_le_of_toKernel_ne_zero (hasPotentialShift_iff.1 hf)) (toKernel_mem f)
        (ofFinsupp F₁ (x.mapDomain Subtype.val))).val s₀.val :=
    congrArg (fun g : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀ ↦
      (g (ofFinsupp F₁ (x.mapDomain Subtype.val))).val s₀.val)
      (kernelMap_toKernel (hasPotentialShift_iff.1 hf)).symm
  rw [hval, kernelMap_apply_val_eq_sum _ _ _ s₀.val
      (s := x.support.map ⟨Subtype.val, Subtype.val_injective⟩)]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun s₁ _ ↦ by
      rw [ofFinsupp_apply_val, Function.Embedding.coeFn_mk,
        Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  · intro p₁ hp₁ _
    rw [ofFinsupp_apply_val] at hp₁
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
      (Finsupp.mem_support_iff.2 hp₁))
    exact Finset.mem_map.2 ⟨t, ht, rfl⟩

/-- At window width $\eta = 0$, the window quotient $U_C^R(F) / U_C^R(F)$ is a subsingleton. -/
instance instSubsingletonWindowQuotientZero (C : ℝ) :
    Subsingleton (WindowQuotient R F C 0) :=
  Submodule.Quotient.subsingleton_iff.2 (by rw [sub_zero, Submodule.comap_subtype_self])

/-- A square-zero shift-$0$ differential $d$ restricts to a square-zero differential on $U_C^R$. -/
theorem restrictPotentialSubmodule_comp_self
    {d : Module.End R (NovikovModule R F)} (hd : d ∘ₗ d = 0) (hd0 : HasPotentialShift d 0)
    (C : ℝ) : restrictPotentialSubmodule d hd0 C ∘ₗ restrictPotentialSubmodule d hd0 C = 0 := by
  rw [← restrictPotentialSubmodule_comp]; ext x s
  exact congrArg (fun a : NovikovModule R F ↦ a.val s) congr($hd x.1)

/-- A square-zero shift-$0$ differential $d$ induces a square-zero differential on
`WindowQuotient R F C η`. -/
theorem windowMap_comp_self
    {d : Module.End R (NovikovModule R F)} (hd : d ∘ₗ d = 0) (hd0 : HasPotentialShift d 0)
    (C η : ℝ) : windowMap d hd0 C η ∘ₗ windowMap d hd0 C η = 0 :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦ by
    rw [Submodule.Quotient.mk''_eq_mk, LinearMap.zero_apply, LinearMap.comp_apply, windowMap_mk,
      windowMap_mk, ← LinearMap.comp_apply (restrictPotentialSubmodule d hd0 C),
      restrictPotentialSubmodule_comp_self hd hd0 C, LinearMap.zero_apply,
      Submodule.Quotient.mk_zero]

/-- A square-zero shift-$0$ differential $d$ induces a square-zero differential on
`AssociatedGraded R F C`. -/
theorem associatedGradedMap_comp_self
    {d : Module.End R (NovikovModule R F)} (hd : d ∘ₗ d = 0) (hd0 : HasPotentialShift d 0)
    (C : ℝ) : associatedGradedMap d hd0 C ∘ₗ associatedGradedMap d hd0 C = 0 :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦ by
    rw [Submodule.Quotient.mk''_eq_mk, LinearMap.zero_apply, LinearMap.comp_apply,
      associatedGradedMap_mk, associatedGradedMap_mk,
      ← LinearMap.comp_apply (restrictPotentialSubmodule d hd0 C),
      restrictPotentialSubmodule_comp_self hd hd0 C, LinearMap.zero_apply,
      Submodule.Quotient.mk_zero]

/-- Stage restrictions of shift-$0$ chain maps commute with the restricted differentials. -/
theorem restrictPotentialSubmodule_comp_eq_of_comp_eq
    {d₁ : Module.End R (NovikovModule R F₁)} {d₀ : Module.End R (NovikovModule R F₀)}
    {φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀}
    (hd₁ : HasPotentialShift d₁ 0) (hd₀ : HasPotentialShift d₀ 0)
    (hφ : HasPotentialShift φ 0) (hcomm : φ ∘ₗ d₁ = d₀ ∘ₗ φ) (C : ℝ) :
    restrictPotentialSubmodule φ hφ C ∘ₗ restrictPotentialSubmodule d₁ hd₁ C =
      restrictPotentialSubmodule d₀ hd₀ C ∘ₗ restrictPotentialSubmodule φ hφ C := by
  ext x s; exact congrArg (fun a : NovikovModule R F₀ ↦ a.val s) congr($hcomm x.1)

/-- Window slices of shift-$0$ chain maps commute with the induced window differentials. -/
theorem windowMap_comp_eq_of_comp_eq
    {d₁ : Module.End R (NovikovModule R F₁)} {d₀ : Module.End R (NovikovModule R F₀)}
    {φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀}
    (hd₁ : HasPotentialShift d₁ 0) (hd₀ : HasPotentialShift d₀ 0)
    (hφ : HasPotentialShift φ 0) (hcomm : φ ∘ₗ d₁ = d₀ ∘ₗ φ) (C η : ℝ) :
    windowMap φ hφ C η ∘ₗ windowMap d₁ hd₁ C η =
      windowMap d₀ hd₀ C η ∘ₗ windowMap φ hφ C η := by
  rw [← windowMap_comp, ← windowMap_comp]
  exact LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦ by
    rw [Submodule.Quotient.mk''_eq_mk, windowMap_mk, windowMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext congr($hcomm x.1))

end SliceOperators

/-! ### 2. Perturbation invariance of associated graded and window slices -/

section PerturbationInvariance

variable {R S₁ S₀ : Type*} [Ring R] {F₁ : S₁ → ℝ} {F₀ : S₀ → ℝ}

/-- Level-$C$ associated graded map induced by any $R$-linear map `g` that preserves
`potentialSubmodule` and `strictPotentialSubmodule` at cutoff $C \in \mathbb{R}$. -/
def associatedGradedMapOfMapsTo (g : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) {C : ℝ}
    (hU : ∀ x ∈ potentialSubmodule R F₁ C, g x ∈ potentialSubmodule R F₀ C)
    (hUstrict : ∀ x ∈ strictPotentialSubmodule R F₁ C, g x ∈ strictPotentialSubmodule R F₀ C) :
    AssociatedGraded R F₁ C →ₗ[R] AssociatedGraded R F₀ C :=
  Submodule.mapQ
    ((strictPotentialSubmodule R F₁ C).comap (potentialSubmodule R F₁ C).subtype)
    ((strictPotentialSubmodule R F₀ C).comap (potentialSubmodule R F₀ C).subtype)
    (g.restrict hU) fun _ hx ↦ hUstrict _ hx

/-- Unfolding characterization of `associatedGradedMapOfMapsTo`. -/
theorem associatedGradedMapOfMapsTo_def (g : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) {C : ℝ}
    (hU : ∀ x ∈ potentialSubmodule R F₁ C, g x ∈ potentialSubmodule R F₀ C)
    (hUstrict : ∀ x ∈ strictPotentialSubmodule R F₁ C, g x ∈ strictPotentialSubmodule R F₀ C) :
    associatedGradedMapOfMapsTo g hU hUstrict = Submodule.mapQ
      ((strictPotentialSubmodule R F₁ C).comap (potentialSubmodule R F₁ C).subtype)
      ((strictPotentialSubmodule R F₀ C).comap (potentialSubmodule R F₀ C).subtype)
      (g.restrict hU) (fun _ hx ↦ hUstrict _ hx) := rfl

/-- Action of `associatedGradedMapOfMapsTo` on quotient classes `Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem associatedGradedMapOfMapsTo_mk (g : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) {C : ℝ}
    (hU : ∀ x ∈ potentialSubmodule R F₁ C, g x ∈ potentialSubmodule R F₀ C)
    (hUstrict : ∀ x ∈ strictPotentialSubmodule R F₁ C, g x ∈ strictPotentialSubmodule R F₀ C)
    (x : potentialSubmodule R F₁ C) :
    associatedGradedMapOfMapsTo g hU hUstrict (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨g x, hU x x.2⟩ := rfl

/-- When `g` has global shift $0$, `associatedGradedMapOfMapsTo` equals `associatedGradedMap`. -/
theorem associatedGradedMapOfMapsTo_eq_associatedGradedMap
    (g : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) (hg : HasPotentialShift g 0) (C : ℝ) :
    associatedGradedMapOfMapsTo g
      (fun _ hx ↦ HasPotentialShift.mem_potentialSubmodule_zero hg hx)
      (fun _ hx ↦ HasPotentialShift.mem_strictPotentialSubmodule_zero hg hx) =
      associatedGradedMap g hg C := rfl

/-- If $f_0$ has shift at most $0$ and $\delta(U_C^R(F_1)) \subseteq U_C^{R,<}(F_0)$, then
$f_0 + \delta$ maps $U_C^R(F_1)$ into $U_C^R(F_0)$. -/
theorem add_mem_potentialSubmodule_of_mapsTo_strictPotentialSubmodule
    {f₀ δ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} (hf₀ : HasPotentialShift f₀ 0) {C : ℝ}
    (hδ : ∀ x ∈ potentialSubmodule R F₁ C, δ x ∈ strictPotentialSubmodule R F₀ C)
    {x : NovikovModule R F₁} (hx : x ∈ potentialSubmodule R F₁ C) :
    (f₀ + δ) x ∈ potentialSubmodule R F₀ C :=
  add_mem (HasPotentialShift.mem_potentialSubmodule_zero hf₀ hx)
    (strictPotentialSubmodule_le_potentialSubmodule C (hδ x hx))

/-- If $f_0$ has shift at most $0$ and $\delta(U_C^R(F_1)) \subseteq U_C^{R,<}(F_0)$, then
$f_0 + \delta$ maps $U_C^{R,<}(F_1)$ into $U_C^{R,<}(F_0)$. -/
theorem add_mem_strictPotentialSubmodule_of_mapsTo_strictPotentialSubmodule
    {f₀ δ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} (hf₀ : HasPotentialShift f₀ 0) {C : ℝ}
    (hδ : ∀ x ∈ potentialSubmodule R F₁ C, δ x ∈ strictPotentialSubmodule R F₀ C)
    {x : NovikovModule R F₁} (hx : x ∈ strictPotentialSubmodule R F₁ C) :
    (f₀ + δ) x ∈ strictPotentialSubmodule R F₀ C :=
  add_mem (HasPotentialShift.mem_strictPotentialSubmodule_zero hf₀ hx)
    (hδ x (strictPotentialSubmodule_le_potentialSubmodule C hx))

/-- **Perturbation invariance of associated graded slices (levelwise form).** If $f_0$ has shift
at most $0$ and $\delta(U_C^R(F_1)) \subseteq U_C^{R,<}(F_0)$, then $f_0 + \delta$ preserves
$U_C^R$ and $U_C^{R,<}$ at level $C$ and induces the same map on `AssociatedGraded` as $f_0$. -/
theorem associatedGradedMap_add_of_mapsTo_strictPotentialSubmodule
    {f₀ δ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} (hf₀ : HasPotentialShift f₀ 0) {C : ℝ}
    (hδ : ∀ x ∈ potentialSubmodule R F₁ C, δ x ∈ strictPotentialSubmodule R F₀ C) :
    associatedGradedMapOfMapsTo (f₀ + δ)
      (fun _ hx ↦ add_mem_potentialSubmodule_of_mapsTo_strictPotentialSubmodule hf₀ hδ hx)
      (fun _ hx ↦ add_mem_strictPotentialSubmodule_of_mapsTo_strictPotentialSubmodule hf₀ hδ hx) =
      associatedGradedMap f₀ hf₀ C :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦ by
    rw [Submodule.Quotient.mk''_eq_mk, associatedGradedMapOfMapsTo_mk, associatedGradedMap_mk,
      Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
      restrictPotentialSubmodule_coe]
    change (f₀ + δ) x.1 - f₀ x.1 ∈ strictPotentialSubmodule R F₀ C
    rw [LinearMap.add_apply, add_sub_cancel_left]
    exact hδ x.1 x.2

/-- Adding a perturbation of shift at most $-\eta$ ($\eta > 0$) to a shift-$0$ map preserves
shift $0$. -/
theorem hasPotentialShift_add_zero_of_neg
    {f₀ δ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {η : ℝ}
    (hf₀ : HasPotentialShift f₀ 0) (hδ : HasPotentialShift δ (-η)) (hη : 0 < η) :
    HasPotentialShift (f₀ + δ) 0 := hf₀.add (hδ.mono (by linarith))

/-- **Perturbation invariance of associated graded slices (uniform negative-shift form).** -/
theorem associatedGradedMap_add_of_hasPotentialShift_neg
    {f₀ δ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {η : ℝ}
    (hf₀ : HasPotentialShift f₀ 0) (hδ : HasPotentialShift δ (-η)) (hη : 0 < η) (C : ℝ) :
    associatedGradedMap (f₀ + δ) (hasPotentialShift_add_zero_of_neg hf₀ hδ hη) C =
      associatedGradedMap f₀ hf₀ C :=
  associatedGradedMap_add_of_mapsTo_strictPotentialSubmodule hf₀ fun x hx ↦
    potentialSubmodule_le_strictPotentialSubmodule_of_lt (by linarith)
      (mem_potentialSubmodule_iff_mem_potentialFiltration.2
        (hδ C x (mem_potentialSubmodule_iff_mem_potentialFiltration.1 hx)))

/-- **Perturbation invariance of finite-window slices.** If $f_0$ has shift at most $0$ and
$\delta$ has shift at most $-\eta$ ($\eta > 0$), then
$\overline{(f_0 + \delta)}_{C, \eta} = \overline{(f_0)}_{C, \eta}$ for all $C \in \mathbb{R}$. -/
theorem windowMap_add_of_hasPotentialShift_neg
    {f₀ δ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {η : ℝ}
    (hf₀ : HasPotentialShift f₀ 0) (hδ : HasPotentialShift δ (-η)) (hη : 0 < η) (C : ℝ) :
    windowMap (f₀ + δ) (hasPotentialShift_add_zero_of_neg hf₀ hδ hη) C η =
      windowMap f₀ hf₀ C η :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦ by
    rw [Submodule.Quotient.mk''_eq_mk, windowMap_mk, windowMap_mk, Submodule.Quotient.eq,
      Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
      restrictPotentialSubmodule_coe, restrictPotentialSubmodule_coe, LinearMap.add_apply,
      add_sub_cancel_left, mem_potentialSubmodule_iff_mem_potentialFiltration]
    simpa only [sub_eq_add_neg] using
      hδ C x.1 (mem_potentialSubmodule_iff_mem_potentialFiltration.1 x.2)

end PerturbationInvariance

end NovikovModule
