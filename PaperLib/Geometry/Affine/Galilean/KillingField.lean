module

public import PaperLib.Geometry.Affine.Galilean.Metric

import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Flat Directional Connection and Galilean Killing Vector Fields

This module develops the canonical flat directional connection and infinitesimal symmetries
(Galilean Killing vector fields) on three-dimensional Galilean space $\mathbb{G}_3$. All results
are proved under standard Lean axioms.

- The flat directional covariant derivative `PaperLib.GalileanSpace.galileanCovDeriv`, directional
  and fieldwise $\mathbb{R}$-linearity, and curve chain-rule formulas
  (`PaperLib.GalileanSpace.hasDerivAt_comp_galileanCovDeriv`,
  `PaperLib.GalileanSpace.deriv_comp_eq_galileanCovDeriv`).
- Galilean Killing vector fields (`PaperLib.GalileanSpace.IsGalileanKillingField`), automatic
  isotropy of every directional covariant derivative
  (`PaperLib.GalileanSpace.IsGalileanKillingField.isIsotropicVec_galileanCovDeriv`), vector-space
  closure properties, and the bundled $\mathbb{R}$-submodule
  `PaperLib.GalileanSpace.killingFieldSubmodule`.
- Constant vector fields (`PaperLib.GalileanSpace.isGalileanKillingField_const`), the
  six-parameter family of affine Galilean shear-rotation vector fields
  (`PaperLib.GalileanSpace.galileanShearRotationCLM`,
  `PaperLib.GalileanSpace.galileanShearRotationField`,
  `PaperLib.GalileanSpace.isGalileanKillingField_galileanShearRotationField`), explicit non-Killing
  counterexamples (`PaperLib.GalileanSpace.not_isGalileanKillingField_id`,
  `PaperLib.GalileanSpace.spatialDilation`,
  `PaperLib.GalileanSpace.not_isGalileanKillingField_spatialDilation`), and non-vacuity and
  non-tautology witnesses.

## Main definitions

- `PaperLib.GalileanSpace.galileanCovDeriv`: flat directional covariant derivative on
  $\mathbb{G}_3$.
- `PaperLib.GalileanSpace.IsGalileanKillingField`,
  `PaperLib.GalileanSpace.killingFieldSubmodule`: Galilean Killing vector fields and the
  $\mathbb{R}$-submodule $\mathfrak{k}_{\mathbb{G}}$.
- `PaperLib.GalileanSpace.galileanShearRotationCLM`,
  `PaperLib.GalileanSpace.galileanShearRotationField`, `PaperLib.GalileanSpace.spatialDilation`:
  six-parameter Galilean shear-rotation generators and spatial dilation.

## Main results

- `PaperLib.GalileanSpace.hasDerivAt_comp_galileanCovDeriv`,
  `PaperLib.GalileanSpace.deriv_comp_eq_galileanCovDeriv`: curve chain rule for the flat
  directional covariant derivative.
- `PaperLib.GalileanSpace.IsGalileanKillingField.isIsotropicVec_galileanCovDeriv`,
  `PaperLib.GalileanSpace.IsGalileanKillingField.add`,
  `PaperLib.GalileanSpace.IsGalileanKillingField.smul`: automatic isotropy of Killing covariant
  derivatives and $\mathbb{R}$-vector-space closure of Galilean Killing vector fields.
- `PaperLib.GalileanSpace.isGalileanKillingField_const`,
  `PaperLib.GalileanSpace.isGalileanKillingField_galileanShearRotationField`,
  `PaperLib.GalileanSpace.not_isGalileanKillingField_id`,
  `PaperLib.GalileanSpace.not_isGalileanKillingField_spatialDilation`: Killing invariance of
  constant and shear-rotation fields and non-Killing counterexamples.

## References

- Isaak M. Yaglom, *A Simple Non-Euclidean Geometry and Its Physical Basis*, Springer, 1979,
  doi:10.1007/978-1-4612-6135-3.
- Marcel Berger, *Geometry I*, Springer, 1987, doi:10.1007/978-3-540-93815-6.
- Vladimir I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer, 1989,
  doi:10.1007/978-1-4757-2063-1.
- Bernard Julia and Hermann Nicolai, *Null-Killing vector dimensional reduction and Galilean
  geometrodynamics*, Nuclear Physics B, 1995, doi:10.1016/0550-3213(94)00584-2.
- Blaženka Divjak and Željka Milin Šipuš, *Special curves on ruled surfaces in Galilean and
  pseudo-Galilean spaces*, Acta Mathematica Hungarica, 2002, doi:10.1023/a:1022821824927.
-/

public section

namespace PaperLib.GalileanSpace

section FlatDirectionalConnection

/-- Flat directional covariant derivative $\nabla_X V(p) := DV_p(X)$ of a vector field
$V : \mathbb{G}_3 \to \mathbb{G}_3$ in direction $X \in \mathbb{G}_3$ at $p \in \mathbb{G}_3$,
defined via `fderiv ℝ V p X`. -/
@[expose] noncomputable def galileanCovDeriv (V : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (X p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fderiv ℝ V p X

/-- Definitional formula for `PaperLib.GalileanSpace.galileanCovDeriv`. -/
lemma galileanCovDeriv_def (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (X p : Fin 3 → ℝ) :
    galileanCovDeriv V X p = fderiv ℝ V p X := rfl

/-- Evaluation of `PaperLib.GalileanSpace.galileanCovDeriv` from an explicit `HasFDerivAt`
witness. -/
lemma galileanCovDeriv_of_hasFDerivAt {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ} (hV : HasFDerivAt V L p)
    (X : Fin 3 → ℝ) :
    galileanCovDeriv V X p = L X := by
  rw [galileanCovDeriv_def, hV.fderiv]

/-- The flat directional covariant derivative of a constant vector field vanishes. -/
@[simp]
lemma galileanCovDeriv_const (v X p : Fin 3 → ℝ) :
    galileanCovDeriv (fun _ ↦ v) X p = 0 := by
  rw [galileanCovDeriv_of_hasFDerivAt (hasFDerivAt_const v p)]
  simp

/-- The flat directional covariant derivative of `Function.const (Fin 3 → ℝ) v` vanishes. -/
@[simp, grind =]
lemma galileanCovDeriv_functionConst (v X p : Fin 3 → ℝ) :
    galileanCovDeriv (Function.const (Fin 3 → ℝ) v) X p = 0 :=
  galileanCovDeriv_const v X p

/-- The flat directional covariant derivative of the zero vector field vanishes. -/
@[simp, grind =]
lemma galileanCovDeriv_zero (X p : Fin 3 → ℝ) : galileanCovDeriv 0 X p = 0 :=
  galileanCovDeriv_const 0 X p

/-- The flat directional covariant derivative of the identity vector field in direction $X$ equals
$X$. -/
@[simp, grind =]
lemma galileanCovDeriv_id (X p : Fin 3 → ℝ) : galileanCovDeriv id X p = X := by
  rw [galileanCovDeriv_of_hasFDerivAt (hasFDerivAt_id p)]
  simp

/-- Evaluating `PaperLib.GalileanSpace.galileanCovDeriv` in the zero direction yields $0$. -/
@[simp, grind =]
lemma galileanCovDeriv_zero_dir (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (p : Fin 3 → ℝ) :
    galileanCovDeriv V 0 p = 0 := by
  rw [galileanCovDeriv_def, ContinuousLinearMap.map_zero]

/-- Additivity of `PaperLib.GalileanSpace.galileanCovDeriv` in the direction argument $X$. -/
lemma galileanCovDeriv_add_dir (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (X Y p : Fin 3 → ℝ) :
    galileanCovDeriv V (X + Y) p = galileanCovDeriv V X p + galileanCovDeriv V Y p := by
  rw [galileanCovDeriv_def, galileanCovDeriv_def, galileanCovDeriv_def,
    ContinuousLinearMap.map_add]

/-- Real scalar homogeneity of `PaperLib.GalileanSpace.galileanCovDeriv` in the direction argument
$X$. -/
lemma galileanCovDeriv_smul_dir (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (c : ℝ) (X p : Fin 3 → ℝ) :
    galileanCovDeriv V (c • X) p = c • galileanCovDeriv V X p := by
  rw [galileanCovDeriv_def, galileanCovDeriv_def, ContinuousLinearMap.map_smul]

/-- Additivity of `PaperLib.GalileanSpace.galileanCovDeriv` in the vector field when both
summands are Fréchet differentiable at $p$. -/
lemma galileanCovDeriv_add {V₁ V₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (h₁ : DifferentiableAt ℝ V₁ p) (h₂ : DifferentiableAt ℝ V₂ p) (X : Fin 3 → ℝ) :
    galileanCovDeriv (V₁ + V₂) X p = galileanCovDeriv V₁ X p + galileanCovDeriv V₂ X p := by
  rw [galileanCovDeriv_def, fderiv_add h₁ h₂, add_apply, ← galileanCovDeriv_def,
    ← galileanCovDeriv_def]

/-- Scalar-multiple rule for `PaperLib.GalileanSpace.galileanCovDeriv` when the vector field is
Fréchet differentiable at $p$. -/
lemma galileanCovDeriv_const_smul {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (c : ℝ) (hV : DifferentiableAt ℝ V p) (X : Fin 3 → ℝ) :
    galileanCovDeriv (c • V) X p = c • galileanCovDeriv V X p := by
  rw [galileanCovDeriv_def, fderiv_const_smul hV, smul_apply, ← galileanCovDeriv_def]

/-- Curve chain rule in `HasDerivAt` form: if $\gamma : \mathbb{R} \to \mathbb{G}_3$ is
differentiable at $s$ and $V : \mathbb{G}_3 \to \mathbb{G}_3$ is differentiable at $\gamma(s)$,
then $V \circ \gamma$ has derivative $\nabla_{\dot{\gamma}(s)} V(\gamma(s))$ at $s$. -/
theorem hasDerivAt_comp_galileanCovDeriv {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {γ : ℝ → Fin 3 → ℝ}
    {s : ℝ} (hV : DifferentiableAt ℝ V (γ s)) (hγ : DifferentiableAt ℝ γ s) :
    HasDerivAt (V ∘ γ) (galileanCovDeriv V (deriv γ s) (γ s)) s :=
  hV.hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt

/-- Curve chain-rule formula $\frac{d}{ds}(V \circ \gamma)(s) =
\nabla_{\dot{\gamma}(s)} V(\gamma(s))$ when $\gamma$ is differentiable at $s$ and $V$ is
differentiable at $\gamma(s)$. -/
theorem deriv_comp_eq_galileanCovDeriv {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {γ : ℝ → Fin 3 → ℝ}
    {s : ℝ} (hV : DifferentiableAt ℝ V (γ s)) (hγ : DifferentiableAt ℝ γ s) :
    deriv (V ∘ γ) s = galileanCovDeriv V (deriv γ s) (γ s) :=
  (hasDerivAt_comp_galileanCovDeriv hV hγ).deriv

end FlatDirectionalConnection

section GalileanKillingFields

/-- A vector field $V : \mathbb{G}_3 \to \mathbb{G}_3$ is a *Galilean Killing vector field* if $V$
is differentiable everywhere on $\mathbb{G}_3$ and its flat directional covariant derivative is
skew-symmetric with respect to `PaperLib.GalileanSpace.galileanInner` both on pairs of
non-isotropic directions ($X_0 \neq 0, Y_0 \neq 0$) and on pairs of isotropic directions
($U_0 = 0, W_0 = 0$). -/
@[expose] def IsGalileanKillingField (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  Differentiable ℝ V ∧
    (∀ p X Y : Fin 3 → ℝ, X 0 ≠ 0 → Y 0 ≠ 0 →
      galileanInner (galileanCovDeriv V X p) Y +
        galileanInner (galileanCovDeriv V Y p) X = 0) ∧
    (∀ p U W : Fin 3 → ℝ, U 0 = 0 → W 0 = 0 →
      galileanInner (galileanCovDeriv V U p) W +
        galileanInner (galileanCovDeriv V W p) U = 0)

/-- Definitional equality for `PaperLib.GalileanSpace.IsGalileanKillingField`. -/
lemma isGalileanKillingField_def (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    IsGalileanKillingField V =
      (Differentiable ℝ V ∧
        (∀ p X Y : Fin 3 → ℝ, X 0 ≠ 0 → Y 0 ≠ 0 →
          galileanInner (galileanCovDeriv V X p) Y +
            galileanInner (galileanCovDeriv V Y p) X = 0) ∧
        (∀ p U W : Fin 3 → ℝ, U 0 = 0 → W 0 = 0 →
          galileanInner (galileanCovDeriv V U p) W +
            galileanInner (galileanCovDeriv V W p) U = 0)) := rfl

/-- Unfolding equivalence for `PaperLib.GalileanSpace.IsGalileanKillingField`. -/
@[grind =]
lemma isGalileanKillingField_iff (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    IsGalileanKillingField V ↔
      Differentiable ℝ V ∧
        (∀ p X Y : Fin 3 → ℝ, X 0 ≠ 0 → Y 0 ≠ 0 →
          galileanInner (galileanCovDeriv V X p) Y +
            galileanInner (galileanCovDeriv V Y p) X = 0) ∧
        (∀ p U W : Fin 3 → ℝ, U 0 = 0 → W 0 = 0 →
          galileanInner (galileanCovDeriv V U p) W +
            galileanInner (galileanCovDeriv V W p) U = 0) := Iff.rfl

/-- Every Galilean Killing vector field is differentiable everywhere on $\mathbb{G}_3$. -/
lemma IsGalileanKillingField.differentiable {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hV : IsGalileanKillingField V) : Differentiable ℝ V := hV.1

/-- Non-isotropic skew-symmetry of the covariant derivative of a Galilean Killing vector field. -/
lemma IsGalileanKillingField.galileanInner_add_of_nonIsotropic {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hV : IsGalileanKillingField V) (p : Fin 3 → ℝ) {X Y : Fin 3 → ℝ}
    (hX : X 0 ≠ 0) (hY : Y 0 ≠ 0) :
    galileanInner (galileanCovDeriv V X p) Y + galileanInner (galileanCovDeriv V Y p) X = 0 :=
  hV.2.1 p X Y hX hY

/-- Isotropic skew-symmetry of the covariant derivative of a Galilean Killing vector field. -/
lemma IsGalileanKillingField.galileanInner_add_of_isotropic {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hV : IsGalileanKillingField V) (p : Fin 3 → ℝ) {U W : Fin 3 → ℝ}
    (hU : U 0 = 0) (hW : W 0 = 0) :
    galileanInner (galileanCovDeriv V U p) W + galileanInner (galileanCovDeriv V W p) U = 0 :=
  hV.2.2 p U W hU hW

/-- Every directional covariant derivative $\nabla_X V(p)$ of a Galilean Killing vector field $V$
is isotropic ($(\nabla_X V(p))_0 = 0$). -/
theorem IsGalileanKillingField.isIsotropicVec_galileanCovDeriv {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hV : IsGalileanKillingField V) (X p : Fin 3 → ℝ) :
    IsIsotropicVec (galileanCovDeriv V X p) := by
  have hnoniso : ∀ Y : Fin 3 → ℝ, Y 0 ≠ 0 → galileanCovDeriv V Y p 0 = 0 := by
    intro Y hY
    have hkill := hV.galileanInner_add_of_nonIsotropic p hY hY
    rw [galileanInner_of_nonIsotropic_right _ hY] at hkill
    exact (mul_eq_zero.mp (by linarith)).resolve_right hY
  rw [isIsotropicVec_iff]
  by_cases hX : X 0 = 0
  · have hXe₁ : (X + e₁) 0 ≠ 0 := by simp [hX]
    have h1 := hnoniso (X + e₁) hXe₁
    have h2 := hnoniso e₁ (by simp)
    rw [galileanCovDeriv_add_dir] at h1
    simp only [Pi.add_apply] at h1
    linarith
  · exact hnoniso X hX

/-- Every directional covariant derivative $\nabla_X V(p)$ of a Galilean Killing vector field $V$
belongs to `PaperLib.GalileanSpace.isotropicSubmodule`. -/
lemma IsGalileanKillingField.galileanCovDeriv_mem_isotropicSubmodule
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hV : IsGalileanKillingField V) (X p : Fin 3 → ℝ) :
    galileanCovDeriv V X p ∈ isotropicSubmodule :=
  (mem_isotropicSubmodule_iff_isIsotropicVec _).mpr (hV.isIsotropicVec_galileanCovDeriv X p)

/-- The zero vector field on $\mathbb{G}_3$ is a Galilean Killing vector field. -/
theorem isGalileanKillingField_zero : IsGalileanKillingField 0 :=
  ⟨differentiable_const 0, by simp, by simp⟩

/-- Galilean Killing vector fields are closed under pointwise addition. -/
theorem IsGalileanKillingField.add {V₁ V₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (h₁ : IsGalileanKillingField V₁) (h₂ : IsGalileanKillingField V₂) :
    IsGalileanKillingField (V₁ + V₂) := by
  refine ⟨h₁.differentiable.add h₂.differentiable, ?_, ?_⟩
  · intro p X Y hX hY
    have hsum0 : ∀ Z : Fin 3 → ℝ, galileanCovDeriv (V₁ + V₂) Z p 0 = 0 := fun Z ↦ by
      rw [galileanCovDeriv_add (h₁.differentiable p) (h₂.differentiable p)]
      exact (isIsotropicVec_iff _).mp
        ((h₁.isIsotropicVec_galileanCovDeriv Z p).add (h₂.isIsotropicVec_galileanCovDeriv Z p))
    rw [galileanInner_of_nonIsotropic_right _ hY, galileanInner_of_nonIsotropic_right _ hX,
      hsum0 X, hsum0 Y]
    ring
  · intro p U W hU hW
    have h₁U := (isIsotropicVec_iff _).mp (h₁.isIsotropicVec_galileanCovDeriv U p)
    have h₂U := (isIsotropicVec_iff _).mp (h₂.isIsotropicVec_galileanCovDeriv U p)
    have h₁W := (isIsotropicVec_iff _).mp (h₁.isIsotropicVec_galileanCovDeriv W p)
    have h₂W := (isIsotropicVec_iff _).mp (h₂.isIsotropicVec_galileanCovDeriv W p)
    rw [galileanCovDeriv_add (h₁.differentiable p) (h₂.differentiable p),
      galileanCovDeriv_add (h₁.differentiable p) (h₂.differentiable p),
      galileanInner_add_left_of_isotropic h₁U h₂U hW,
      galileanInner_add_left_of_isotropic h₁W h₂W hU]
    linarith [h₁.galileanInner_add_of_isotropic p hU hW,
      h₂.galileanInner_add_of_isotropic p hU hW]

/-- Galilean Killing vector fields are closed under real scalar multiplication. -/
theorem IsGalileanKillingField.smul (c : ℝ) {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hV : IsGalileanKillingField V) : IsGalileanKillingField (c • V) := by
  refine ⟨hV.differentiable.const_smul c, ?_, ?_⟩
  · intro p X Y hX hY
    rw [galileanCovDeriv_const_smul c (hV.differentiable p),
      galileanCovDeriv_const_smul c (hV.differentiable p),
      galileanInner_smul_left, galileanInner_smul_left, ← mul_add,
      hV.galileanInner_add_of_nonIsotropic p hX hY, mul_zero]
  · intro p U W hU hW
    rw [galileanCovDeriv_const_smul c (hV.differentiable p),
      galileanCovDeriv_const_smul c (hV.differentiable p),
      galileanInner_smul_left, galileanInner_smul_left, ← mul_add,
      hV.galileanInner_add_of_isotropic p hU hW, mul_zero]

/-- Galilean Killing vector fields are closed under pointwise negation. -/
theorem IsGalileanKillingField.neg {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hV : IsGalileanKillingField V) : IsGalileanKillingField (-V) := by
  simpa using hV.smul (-1)

/-- Galilean Killing vector fields are closed under pointwise subtraction. -/
theorem IsGalileanKillingField.sub {V₁ V₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (h₁ : IsGalileanKillingField V₁) (h₂ : IsGalileanKillingField V₂) :
    IsGalileanKillingField (V₁ - V₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- The $\mathbb{R}$-submodule $\mathfrak{k}_{\mathbb{G}}$ of all Galilean Killing vector fields
inside the space $(\mathbb{G}_3)^{\mathbb{G}_3}$ of vector fields on $\mathbb{G}_3$. -/
@[expose] def killingFieldSubmodule : Submodule ℝ ((Fin 3 → ℝ) → (Fin 3 → ℝ)) where
  carrier := {V : (Fin 3 → ℝ) → (Fin 3 → ℝ) | IsGalileanKillingField V}
  add_mem' {V₁ V₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    exact h₁.add h₂
  zero_mem' := isGalileanKillingField_zero
  smul_mem' c {V} hV := by
    rw [Set.mem_ofPred_eq] at hV ⊢
    exact hV.smul c

/-- Definitional carrier equality for `PaperLib.GalileanSpace.killingFieldSubmodule`. -/
lemma killingFieldSubmodule_def :
    (killingFieldSubmodule : Set ((Fin 3 → ℝ) → (Fin 3 → ℝ))) =
      {V : (Fin 3 → ℝ) → (Fin 3 → ℝ) | IsGalileanKillingField V} := rfl

/-- Membership in `PaperLib.GalileanSpace.killingFieldSubmodule` is equivalent to
`PaperLib.GalileanSpace.IsGalileanKillingField`. -/
@[simp, grind =]
lemma mem_killingFieldSubmodule_iff (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    V ∈ killingFieldSubmodule ↔ IsGalileanKillingField V := Iff.rfl

end GalileanKillingFields

section ShearRotationsAndWitnesses

/-- Every constant vector field $p \mapsto v$ on $\mathbb{G}_3$ is a Galilean Killing vector
field. -/
theorem isGalileanKillingField_const (v : Fin 3 → ℝ) :
    IsGalileanKillingField (fun _ ↦ v) :=
  ⟨differentiable_const v, by simp, by simp⟩

/-- Homogeneous continuous $\mathbb{R}$-linear map
$L_{\beta, \gamma, \omega}(X) = (0, \beta X_0 - \omega X_2, \gamma X_0 + \omega X_1)$
forming the linear part of a Galilean shear-rotation vector field. -/
@[expose] noncomputable def galileanShearRotationCLM (β γ ω : ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi
    ![0,
      β • ContinuousLinearMap.proj 0 - ω • ContinuousLinearMap.proj 2,
      γ • ContinuousLinearMap.proj 0 + ω • ContinuousLinearMap.proj 1]

/-- Definitional formula for `PaperLib.GalileanSpace.galileanShearRotationCLM`. -/
lemma galileanShearRotationCLM_def (β γ ω : ℝ) :
    galileanShearRotationCLM β γ ω =
      ContinuousLinearMap.pi
        ![0,
          β • ContinuousLinearMap.proj 0 - ω • ContinuousLinearMap.proj 2,
          γ • ContinuousLinearMap.proj 0 + ω • ContinuousLinearMap.proj 1] := rfl

/-- Explicit coordinate formula for `PaperLib.GalileanSpace.galileanShearRotationCLM` via
`PaperLib.GalileanSpace.vec3`. -/
@[simp, grind =]
lemma galileanShearRotationCLM_apply (β γ ω : ℝ) (X : Fin 3 → ℝ) :
    galileanShearRotationCLM β γ ω X = vec3 0 (β * X 0 - ω * X 2) (γ * X 0 + ω * X 1) := by
  ext i
  fin_cases i <;> simp [galileanShearRotationCLM_def]

/-- Six-parameter family of affine *Galilean shear-rotation vector fields*
$V_{c_1, b_1, b_2, \beta, \gamma, \omega}(p) =
(c_1, b_1 + \beta p_0 - \omega p_2, b_2 + \gamma p_0 + \omega p_1)$ on $\mathbb{G}_3$. -/
@[expose] def galileanShearRotationField (c₁ b₁ b₂ β γ ω : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  vec3 c₁ (b₁ + β * p 0 - ω * p 2) (b₂ + γ * p 0 + ω * p 1)

/-- Definitional formula for `PaperLib.GalileanSpace.galileanShearRotationField`. -/
lemma galileanShearRotationField_def (c₁ b₁ b₂ β γ ω : ℝ) (p : Fin 3 → ℝ) :
    galileanShearRotationField c₁ b₁ b₂ β γ ω p =
      vec3 c₁ (b₁ + β * p 0 - ω * p 2) (b₂ + γ * p 0 + ω * p 1) := rfl

/-- Zeroth coordinate of `PaperLib.GalileanSpace.galileanShearRotationField`. -/
@[simp, grind =]
lemma galileanShearRotationField_zero (c₁ b₁ b₂ β γ ω : ℝ) (p : Fin 3 → ℝ) :
    galileanShearRotationField c₁ b₁ b₂ β γ ω p 0 = c₁ := by
  rw [galileanShearRotationField_def, vec3_zero]

/-- First coordinate of `PaperLib.GalileanSpace.galileanShearRotationField`. -/
@[simp, grind =]
lemma galileanShearRotationField_one (c₁ b₁ b₂ β γ ω : ℝ) (p : Fin 3 → ℝ) :
    galileanShearRotationField c₁ b₁ b₂ β γ ω p 1 = b₁ + β * p 0 - ω * p 2 := by
  rw [galileanShearRotationField_def, vec3_one]

/-- Second coordinate of `PaperLib.GalileanSpace.galileanShearRotationField`. -/
@[simp, grind =]
lemma galileanShearRotationField_two (c₁ b₁ b₂ β γ ω : ℝ) (p : Fin 3 → ℝ) :
    galileanShearRotationField c₁ b₁ b₂ β γ ω p 2 = b₂ + γ * p 0 + ω * p 1 := by
  rw [galileanShearRotationField_def, vec3_two]

/-- Affine decomposition of `PaperLib.GalileanSpace.galileanShearRotationField` into a constant
translation plus `PaperLib.GalileanSpace.galileanShearRotationCLM`. -/
lemma galileanShearRotationField_eq_add_clm (c₁ b₁ b₂ β γ ω : ℝ) (p : Fin 3 → ℝ) :
    galileanShearRotationField c₁ b₁ b₂ β γ ω p =
      vec3 c₁ b₁ b₂ + galileanShearRotationCLM β γ ω p := by
  rw [galileanShearRotationField_def, galileanShearRotationCLM_apply, vec3_add, vec3_inj]
  exact ⟨by ring, by ring, by ring⟩

/-- Every `PaperLib.GalileanSpace.galileanShearRotationField` has Fréchet derivative
`PaperLib.GalileanSpace.galileanShearRotationCLM` at every point $p \in \mathbb{G}_3$. -/
lemma hasFDerivAt_galileanShearRotationField (c₁ b₁ b₂ β γ ω : ℝ) (p : Fin 3 → ℝ) :
    HasFDerivAt (galileanShearRotationField c₁ b₁ b₂ β γ ω)
      (galileanShearRotationCLM β γ ω) p := by
  have hfun : galileanShearRotationField c₁ b₁ b₂ β γ ω =
      fun q ↦ vec3 c₁ b₁ b₂ + galileanShearRotationCLM β γ ω q :=
    funext (galileanShearRotationField_eq_add_clm c₁ b₁ b₂ β γ ω)
  rw [hfun]
  have hadd := (hasFDerivAt_const (vec3 c₁ b₁ b₂) p).add
    (galileanShearRotationCLM β γ ω).hasFDerivAt
  rw [zero_add] at hadd
  exact hadd

/-- Explicit flat directional covariant derivative of
`PaperLib.GalileanSpace.galileanShearRotationField`. -/
@[simp, grind =]
lemma galileanCovDeriv_galileanShearRotationField (c₁ b₁ b₂ β γ ω : ℝ) (X p : Fin 3 → ℝ) :
    galileanCovDeriv (galileanShearRotationField c₁ b₁ b₂ β γ ω) X p =
      vec3 0 (β * X 0 - ω * X 2) (γ * X 0 + ω * X 1) := by
  rw [galileanCovDeriv_of_hasFDerivAt (hasFDerivAt_galileanShearRotationField c₁ b₁ b₂ β γ ω p),
    galileanShearRotationCLM_apply]

/-- Every Galilean shear-rotation vector field $V_{c_1, b_1, b_2, \beta, \gamma, \omega}$ is a
Galilean Killing vector field. -/
theorem isGalileanKillingField_galileanShearRotationField (c₁ b₁ b₂ β γ ω : ℝ) :
    IsGalileanKillingField (galileanShearRotationField c₁ b₁ b₂ β γ ω) := by
  refine ⟨fun p ↦ (hasFDerivAt_galileanShearRotationField c₁ b₁ b₂ β γ ω p).differentiableAt,
    ?_, ?_⟩
  · intro p X Y hX hY
    rw [galileanCovDeriv_galileanShearRotationField, galileanCovDeriv_galileanShearRotationField,
      galileanInner_of_nonIsotropic_right _ hY, galileanInner_of_nonIsotropic_right _ hX]
    simp
  · intro p U W hU hW
    rw [galileanCovDeriv_galileanShearRotationField, galileanCovDeriv_galileanShearRotationField,
      galileanInner_of_isotropic (by simp) hW, galileanInner_of_isotropic (by simp) hU]
    simp only [vec3_one, vec3_two, hU, hW, mul_zero, zero_sub]
    ring

/-- The radial Euler dilation $E(p) = p$ is not a Galilean Killing vector field. -/
theorem not_isGalileanKillingField_id : ¬ IsGalileanKillingField id := by
  intro h
  have h0 := (isIsotropicVec_iff _).mp (h.isIsotropicVec_galileanCovDeriv e₁ 0)
  simp at h0

/-- Purely spatial dilation $D_{\mathrm{sp}}(p) := (0, p_1, p_2)$ on $\mathbb{G}_3$, preserving
temporal fibers while scaling spatial coordinates. -/
@[expose] def spatialDilation (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  vec3 0 (p 1) (p 2)

/-- Definitional formula for `PaperLib.GalileanSpace.spatialDilation`. -/
lemma spatialDilation_def (p : Fin 3 → ℝ) : spatialDilation p = vec3 0 (p 1) (p 2) := rfl

/-- Zeroth coordinate of `PaperLib.GalileanSpace.spatialDilation`. -/
@[simp, grind =]
lemma spatialDilation_zero (p : Fin 3 → ℝ) : spatialDilation p 0 = 0 := by
  rw [spatialDilation_def, vec3_zero]

/-- First coordinate of `PaperLib.GalileanSpace.spatialDilation`. -/
@[simp, grind =]
lemma spatialDilation_one (p : Fin 3 → ℝ) : spatialDilation p 1 = p 1 := by
  rw [spatialDilation_def, vec3_one]

/-- Second coordinate of `PaperLib.GalileanSpace.spatialDilation`. -/
@[simp, grind =]
lemma spatialDilation_two (p : Fin 3 → ℝ) : spatialDilation p 2 = p 2 := by
  rw [spatialDilation_def, vec3_two]

/-- Explicit flat directional covariant derivative of `PaperLib.GalileanSpace.spatialDilation`:
$\nabla_X D_{\mathrm{sp}}(p) = (0, X_1, X_2)$. -/
@[simp, grind =]
lemma galileanCovDeriv_spatialDilation (X p : Fin 3 → ℝ) :
    galileanCovDeriv spatialDilation X p = vec3 0 (X 1) (X 2) := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![0, ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 2]
  have hL : ∀ q : Fin 3 → ℝ, L q = spatialDilation q := by
    intro q
    ext i
    fin_cases i <;> simp [L]
  have hderiv : HasFDerivAt spatialDilation L p := by
    simpa [funext hL] using L.hasFDerivAt (x := p)
  rw [galileanCovDeriv_of_hasFDerivAt hderiv, hL, spatialDilation_def]

/-- Every directional covariant derivative $\nabla_X D_{\mathrm{sp}}(p)$ of
`PaperLib.GalileanSpace.spatialDilation` is isotropic ($(\nabla_X D_{\mathrm{sp}}(p))_0 = 0$). -/
theorem isIsotropicVec_galileanCovDeriv_spatialDilation (X p : Fin 3 → ℝ) :
    IsIsotropicVec (galileanCovDeriv spatialDilation X p) := by
  simp

/-- Although `PaperLib.GalileanSpace.spatialDilation` has purely isotropic covariant derivatives,
it fails spatial skew-symmetry along $e_2$ and is therefore not a Galilean Killing vector
field. -/
theorem not_isGalileanKillingField_spatialDilation : ¬ IsGalileanKillingField spatialDilation := by
  intro h
  have hspatial := h.galileanInner_add_of_isotropic 0 (U := e₂) (W := e₂) (by simp) (by simp)
  rw [galileanCovDeriv_spatialDilation, galileanInner_of_isotropic (by simp) (by simp)] at hspatial
  simp at hspatial

/-- Nonconstant positive witness for `PaperLib.GalileanSpace.IsGalileanKillingField`: there
exists a Galilean Killing vector field taking distinct values at $0$ and $e_1$. -/
lemma exists_isGalileanKillingField_nonconst :
    ∃ V : (Fin 3 → ℝ) → (Fin 3 → ℝ), V 0 ≠ V e₁ ∧ IsGalileanKillingField V := by
  refine ⟨galileanShearRotationField 0 0 0 1 0 0, ?_,
    isGalileanKillingField_galileanShearRotationField 0 0 0 1 0 0⟩
  intro hEq
  have h1 := congrFun hEq 1
  simp at h1

/-- Negative non-tautology witness for `PaperLib.GalileanSpace.IsGalileanKillingField`. -/
lemma exists_not_isGalileanKillingField :
    ∃ V : (Fin 3 → ℝ) → (Fin 3 → ℝ), ¬ IsGalileanKillingField V :=
  ⟨id, not_isGalileanKillingField_id⟩

end ShearRotationsAndWitnesses

end PaperLib.GalileanSpace
