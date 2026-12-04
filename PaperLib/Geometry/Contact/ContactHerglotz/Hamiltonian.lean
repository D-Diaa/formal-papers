module

public import PaperLib.Analysis.Variational.EulerLagrange
public import PaperLib.Geometry.Poisson.Metriplectic.EuclideanOneJet
public import TauCeti.Geometry.Contact.Hamiltonian
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Bravetti Contact Hamiltonian Vector Fields and One-Jet Contact Hamilton Equations

This module develops Bravetti's sign convention for contact Hamiltonian vector fields on contact
manifolds, proves the Cartan-formula collapse showing why the Lie-derivative equation alone does
not determine the Hamiltonian vector field, derives the global coordinate-free and Euclidean
contact Hamilton equations on scalar one-jet bundles `J¹N = CotangentBundle I N × ℝ`, and
exhibits concrete damped free-particle witnesses on `J¹(EuclideanSpace ℝ (Fin 1))` and `[0, 1]`:

1. **Bravetti contact Hamiltonian formalism (`TauCeti.SmoothForm`)**:
   `TauCeti.SmoothForm.IsBravettiContactHamiltonianVectorField`,
   `TauCeti.SmoothForm.bravettiContactHamiltonianVectorField`, uniqueness on contact forms
   (`TauCeti.SmoothForm.IsContactForm.isBravettiContactHamiltonianVectorField_iff_eq`),
   the Lie-derivative identity
   (`TauCeti.SmoothForm.IsBravettiContactHamiltonianVectorField.mlieDerivForm_apply_eq`),
   the exponential energy dissipation law
   (`TauCeti.SmoothForm.IsBravettiContactHamiltonianVectorField.hasDerivAt_comp_of_reeb_eq`,
   `TauCeti.SmoothForm.IsBravettiContactHamiltonianVectorField.comp_eq_exp_mul`), and the
   Cartan-formula collapse lemmas (`TauCeti.SmoothForm.mextDeriv_sub_mlieDerivForm_apply`,
   `TauCeti.SmoothForm.mextDeriv_sub_mlieDerivForm_eq_mvfderiv_iff`,
   `TauCeti.SmoothForm.mextDeriv_sub_mlieDerivForm_add_of_mem_kerDistribution`).
2. **One-jet contact Hamilton equations (`TauCeti.CotangentBundle` and `EuclideanSpace`)**:
   the global coordinate-free splitting
   `TauCeti.CotangentBundle.bravettiContactHamiltonianVectorField_contactization_liouvilleForm`
   and its Euclidean `Fin n` coordinate equations
   `EuclideanSpace.mvfderiv_oneJetCoordQ_bravettiContactHamiltonianVectorField`,
   `EuclideanSpace.mvfderiv_oneJetCoordP_bravettiContactHamiltonianVectorField`, and
   `EuclideanSpace.mvfderiv_oneJetCoordZ_bravettiContactHamiltonianVectorField`.
3. **Non-vacuity and sharpness witnesses (`EuclideanSpace`)**:
   `EuclideanSpace.exists_nontrivial_contactDampedFreeWitness` and
   `EuclideanSpace.exists_herglotz_damped_free_witness`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Interval InnerProductSpace Manifold Topology

/-! ### Part 1: Bravetti Contact Hamiltonian Vector Fields -/

namespace TauCeti.SmoothForm

variable {E H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H₀]
  {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]

/-- A vector field `X` is a **Bravetti contact Hamiltonian vector field** of `H : M → ℝ` for the
one-form `η` when `η(X) = -H` and `ι_X dη = dH - (R_η H) η`, where `R_η` is the Reeb vector
field of `η`. -/
def IsBravettiContactHamiltonianVectorField (η : SmoothForm I M ℝ 1) (H : M → ℝ)
    (X : (x : M) → TangentSpace I x) : Prop :=
  ∀ x, η.1 x ![X x] = -H x ∧ ∀ v, mextDeriv η.1 x ![X x, v] =
    mvfderiv I H x v - mvfderiv I H x (η.reebVectorField x) * η.1 x ![v]

/-- Definitional characterization of
`TauCeti.SmoothForm.IsBravettiContactHamiltonianVectorField`. -/
theorem isBravettiContactHamiltonianVectorField_iff (η : SmoothForm I M ℝ 1) (H : M → ℝ)
    (X : (x : M) → TangentSpace I x) :
    η.IsBravettiContactHamiltonianVectorField H X ↔
      ∀ x, η.1 x ![X x] = -H x ∧ ∀ v, mextDeriv η.1 x ![X x, v] =
        mvfderiv I H x v - mvfderiv I H x (η.reebVectorField x) * η.1 x ![v] :=
  Iff.rfl

/-- Bravetti's sign convention for `H` coincides with the standard contact Hamiltonian condition
for `-H`. -/
@[simp, grind =]
theorem isBravettiContactHamiltonianVectorField_iff_isContactHamiltonianVectorField_neg
    (η : SmoothForm I M ℝ 1) (H : M → ℝ) (X : (x : M) → TangentSpace I x) :
    η.IsBravettiContactHamiltonianVectorField H X ↔ η.IsContactHamiltonianVectorField (-H) X := by
  rw [isBravettiContactHamiltonianVectorField_iff, isContactHamiltonianVectorField_iff]
  refine forall_congr' fun x ↦ and_congr Iff.rfl (forall_congr' fun v ↦ ?_)
  simp only [mvfderiv_neg, neg_apply]; ring_nf

/-- The **Bravetti contact Hamiltonian vector field** `X_H` of `H : M → ℝ`, defined as
`η.contactHamiltonianVectorField (-H)`. -/
def bravettiContactHamiltonianVectorField (η : SmoothForm I M ℝ 1) (H : M → ℝ) :
    (x : M) → TangentSpace I x :=
  η.contactHamiltonianVectorField (-H)

/-- Definitional expansion of `TauCeti.SmoothForm.bravettiContactHamiltonianVectorField`. -/
theorem bravettiContactHamiltonianVectorField_def (η : SmoothForm I M ℝ 1) (H : M → ℝ) :
    η.bravettiContactHamiltonianVectorField H = η.contactHamiltonianVectorField (-H) := by rfl

/-- Pointwise evaluation of `TauCeti.SmoothForm.bravettiContactHamiltonianVectorField`. -/
@[simp, grind =]
theorem bravettiContactHamiltonianVectorField_apply (η : SmoothForm I M ℝ 1) (H : M → ℝ) (x : M) :
    η.bravettiContactHamiltonianVectorField H x = η.contactHamiltonianVectorField (-H) x := by rfl

private theorem apply_add_vec (η : SmoothForm I M ℝ 1) (x : M) (u v : TangentSpace I x) :
    η.1 x ![u + v] = η.1 x ![u] + η.1 x ![v] := by
  rw [← degreeOneEquiv_apply_apply_vec, map_add,
    degreeOneEquiv_apply_apply_vec, degreeOneEquiv_apply_apply_vec]

private theorem mdifferentiableAt_add_vectorField {X Y : (y : M) → TangentSpace I y} {x : M}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hY : ContMDiff I I.tangent ∞ (T% Y)) :
    MDifferentiableAt I I.tangent
      (fun y ↦ ((X y + Y y : TangentSpace I y) : TangentBundle I M)) x :=
  ((⟨X, hX⟩ + ⟨Y, hY⟩ : ContMDiffSection I E ∞ (TangentSpace I)).contMDiff.mdifferentiable
    (by simp) x)

namespace IsBravettiContactHamiltonianVectorField

variable {η : SmoothForm I M ℝ 1} {H : M → ℝ} {X : (x : M) → TangentSpace I x}

/-- A Bravetti contact Hamiltonian vector field of `H` satisfies `η(X) = -H`. -/
theorem apply_eq (hX : η.IsBravettiContactHamiltonianVectorField H X) (x : M) :
    η.1 x ![X x] = -H x := (hX x).1

/-- Contraction of `dη` with a Bravetti contact Hamiltonian vector field of `H` is
`dH - (R_η H) η`. -/
theorem mextDeriv_apply_eq (hX : η.IsBravettiContactHamiltonianVectorField H X) (x : M)
    (v : TangentSpace I x) :
    mextDeriv η.1 x ![X x, v] =
      mvfderiv I H x v - mvfderiv I H x (η.reebVectorField x) * η.1 x ![v] := (hX x).2 v

/-- Cartan's formula for a differentiable Bravetti contact Hamiltonian vector field:
`L_X η = -(R_η H) η`. -/
theorem mlieDerivForm_apply_eq (hX : η.IsBravettiContactHamiltonianVectorField H X) {x : M}
    (hXd : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x) :
    mlieDerivForm X η.1 x = -mvfderiv I H x (η.reebVectorField x) • η.1 x := by
  have h := ((isBravettiContactHamiltonianVectorField_iff_isContactHamiltonianVectorField_neg
    η H X).1 hX).mlieDerivForm_apply_eq hXd
  rwa [mvfderiv_neg, neg_apply] at h

/-- Pointwise energy balance along a Bravetti contact Hamiltonian vector field:
`dH(X) = -(R_η H) H`. -/
theorem mvfderiv_apply_self (hX : η.IsBravettiContactHamiltonianVectorField H X) (x : M) :
    mvfderiv I H x (X x) = -mvfderiv I H x (η.reebVectorField x) * H x := by
  have h := ((isBravettiContactHamiltonianVectorField_iff_isContactHamiltonianVectorField_neg
    η H X).1 hX).mvfderiv_apply_self x
  simp only [mvfderiv_neg, neg_apply, Pi.neg_apply] at h; linarith

/-- Instantaneous exponential energy law along an integral curve on `s` when `R_η H = γ_damp`. -/
theorem hasDerivWithinAt_comp_of_reeb_eq
    (hX : η.IsBravettiContactHamiltonianVectorField H X) {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ X s) (hH : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) H (γ t))
    {γ_damp : ℝ} (hreeb : ∀ t ∈ s, mvfderiv I H (γ t) (η.reebVectorField (γ t)) = γ_damp)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (H ∘ γ) (-γ_damp * H (γ t)) s t := by
  have hd := TauCeti.Manifold.hasDerivWithinAt_comp_curve (hH t ht) (hγ t ht)
  rwa [hX.mvfderiv_apply_self (γ t), hreeb t ht] at hd

/-- Instantaneous exponential energy law along a global integral curve when `R_η H = γ_damp`. -/
theorem hasDerivAt_comp_of_reeb_eq
    (hX : η.IsBravettiContactHamiltonianVectorField H X) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ X) (hH : ∀ t, MDifferentiableAt I 𝓘(ℝ) H (γ t))
    {γ_damp : ℝ} (hreeb : ∀ t, mvfderiv I H (γ t) (η.reebVectorField (γ t)) = γ_damp) (t : ℝ) :
    HasDerivAt (H ∘ γ) (-γ_damp * H (γ t)) t := by
  have hd := TauCeti.Manifold.hasDerivAt_comp_curve (hH t) (hγ t)
  rwa [hX.mvfderiv_apply_self (γ t), hreeb t] at hd

/-- **Exponential Energy Law on `[a, b]`**: if `γ` is an integral curve of `X` on `Icc a b` along
which `R_η H = γ_damp`, then `H (γ t) = H (γ a) * Real.exp (-γ_damp * (t - a))` for all
`t ∈ Icc a b`. -/
theorem comp_eq_exp_mul
    (hX : η.IsBravettiContactHamiltonianVectorField H X) {γ : ℝ → M} {a b : ℝ}
    (hγ : IsMIntegralCurveOn γ X (Icc a b))
    (hH : ∀ t ∈ Icc a b, MDifferentiableAt I 𝓘(ℝ) H (γ t))
    {γ_damp : ℝ} (hreeb : ∀ t ∈ Icc a b, mvfderiv I H (γ t) (η.reebVectorField (γ t)) = γ_damp)
    {t : ℝ} (ht : t ∈ Icc a b) :
    H (γ t) = H (γ a) * Real.exp (-γ_damp * (t - a)) := by
  let g : ℝ → ℝ := fun s ↦ (H ∘ γ) s * Real.exp (γ_damp * (s - a))
  have hg_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt g 0 (Icc a b) s := fun s hs ↦ by
    have hd2 : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (γ_damp * (r - a)))
        (γ_damp * Real.exp (γ_damp * (s - a))) (Icc a b) s := by
      simpa [mul_comm] using (by simpa using ((hasDerivAt_id' s).sub_const a).const_mul γ_damp :
        HasDerivAt (fun r : ℝ ↦ γ_damp * (r - a)) γ_damp s).exp.hasDerivWithinAt
    refine ((hX.hasDerivWithinAt_comp_of_reeb_eq hγ hH hreeb hs).mul hd2).congr_deriv ?_
    dsimp only [Function.comp_apply]; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun s hs ↦ (hg_deriv s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt.mono
      (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ (hg_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint
  have hgt : g t = H (γ a) := by
    have hga : g a = H (γ a) := by simp [g]
    linarith
  have hexp : Real.exp (γ_damp * (t - a)) * Real.exp (-γ_damp * (t - a)) = 1 := by
    rw [← Real.exp_add]; simp
  calc H (γ t) = g t * Real.exp (-γ_damp * (t - a)) := by dsimp [g]; rw [mul_assoc, hexp, mul_one]
    _ = H (γ a) * Real.exp (-γ_damp * (t - a)) := by rw [hgt]

/-- **Global Exponential Energy Law**: if `γ` is a global integral curve of `X` along which
`R_η H = γ_damp`, then `H (γ t) = H (γ a) * Real.exp (-γ_damp * (t - a))` for all `a, t : ℝ`. -/
theorem comp_eq_exp_mul_of_isMIntegralCurve
    (hX : η.IsBravettiContactHamiltonianVectorField H X) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ X) (hH : ∀ t, MDifferentiableAt I 𝓘(ℝ) H (γ t))
    {γ_damp : ℝ} (hreeb : ∀ t, mvfderiv I H (γ t) (η.reebVectorField (γ t)) = γ_damp) (a t : ℝ) :
    H (γ t) = H (γ a) * Real.exp (-γ_damp * (t - a)) := by
  let hγ_on := hγ.isMIntegralCurveOn (Icc (min a t) (max a t))
  rw [hX.comp_eq_exp_mul hγ_on (fun s _ ↦ hH s) (fun s _ ↦ hreeb s)
      ⟨min_le_right a t, le_max_right a t⟩,
    hX.comp_eq_exp_mul hγ_on (fun s _ ↦ hH s) (fun s _ ↦ hreeb s)
      ⟨min_le_left a t, le_max_left a t⟩,
    mul_assoc, ← Real.exp_add]; congr 2; ring

end IsBravettiContactHamiltonianVectorField

namespace IsContactForm

variable [FiniteDimensional ℝ E] {η : SmoothForm I M ℝ 1} (hη : η.IsContactForm)
include hη

/-- For a contact form, `η.bravettiContactHamiltonianVectorField H` satisfies
`IsBravettiContactHamiltonianVectorField`. -/
theorem isBravettiContactHamiltonianVectorField_contactHamiltonianVectorField (H : M → ℝ) :
    η.IsBravettiContactHamiltonianVectorField H (η.bravettiContactHamiltonianVectorField H) :=
  (isBravettiContactHamiltonianVectorField_iff_isContactHamiltonianVectorField_neg
    η H (η.bravettiContactHamiltonianVectorField H)).2
    (hη.isContactHamiltonianVectorField_contactHamiltonianVectorField (-H))

/-- **Existence and uniqueness of Bravetti contact Hamiltonian vector fields** on a
finite-dimensional contact manifold. -/
theorem isBravettiContactHamiltonianVectorField_iff_eq (H : M → ℝ)
    (X : (x : M) → TangentSpace I x) :
    η.IsBravettiContactHamiltonianVectorField H X ↔
      X = η.bravettiContactHamiltonianVectorField H := by
  rw [isBravettiContactHamiltonianVectorField_iff_isContactHamiltonianVectorField_neg,
    hη.isContactHamiltonianVectorField_iff_eq]
  rfl

/-- Evaluation of `η` on `η.bravettiContactHamiltonianVectorField H` gives `-H`. -/
theorem apply_bravettiContactHamiltonianVectorField (H : M → ℝ) (x : M) :
    η.1 x ![η.bravettiContactHamiltonianVectorField H x] = -H x :=
  (hη.isBravettiContactHamiltonianVectorField_contactHamiltonianVectorField H).apply_eq x

/-- Contraction of `dη` with `η.bravettiContactHamiltonianVectorField H` is `dH - (R_η H) η`. -/
theorem mextDeriv_bravettiContactHamiltonianVectorField_left (H : M → ℝ) (x : M)
    (v : TangentSpace I x) :
    mextDeriv η.1 x ![η.bravettiContactHamiltonianVectorField H x, v] =
      mvfderiv I H x v - mvfderiv I H x (η.reebVectorField x) * η.1 x ![v] :=
  (hη.isBravettiContactHamiltonianVectorField_contactHamiltonianVectorField H).mextDeriv_apply_eq
    x v

/-- Regularity: for a `C^(n+1)` Hamiltonian `H`, `η.bravettiContactHamiltonianVectorField H` is a
`C^n` vector field for `n ≤ ∞`. -/
theorem contMDiff_bravettiContactHamiltonianVectorField {n : WithTop ℕ∞} (hn : n ≤ ∞)
    {H : M → ℝ} (hH : ContMDiff I 𝓘(ℝ) (n + 1) H) :
    ContMDiff I I.tangent n (T% (η.bravettiContactHamiltonianVectorField H)) :=
  hη.contMDiff_contactHamiltonianVectorField hn hH.neg

/-- Along an integral curve of `η.bravettiContactHamiltonianVectorField H`, `H ∘ γ` satisfies
`d/dt (H ∘ γ)(t) = -(R_η H)(γ t) * H(γ t)`. -/
theorem hasDerivAt_comp_bravettiContactHamiltonianVectorField {H : M → ℝ} {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (η.bravettiContactHamiltonianVectorField H))
    (hH : ∀ t, MDifferentiableAt I 𝓘(ℝ) H (γ t)) (t : ℝ) :
    HasDerivAt (H ∘ γ) (-mvfderiv I H (γ t) (η.reebVectorField (γ t)) * H (γ t)) t := by
  have hd := TauCeti.Manifold.hasDerivAt_comp_curve (hH t) (hγ t)
  rwa [(hη.isBravettiContactHamiltonianVectorField_contactHamiltonianVectorField
    H).mvfderiv_apply_self (γ t)] at hd

end IsContactForm

/-! #### Cartan-Formula Collapse of `dη(X, v) - L_X η(v)` -/

/-- **Cartan-formula collapse**: for any smooth one-form `η` and vector field `X` differentiable
at `x`, `dη(X, v) - (L_X η)(v) = -d(η(X))(v)`. -/
theorem mextDeriv_sub_mlieDerivForm_apply (η : SmoothForm I M ℝ 1)
    {X : (y : M) → TangentSpace I y} {x : M}
    (hXd : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (v : TangentSpace I x) :
    mextDeriv η.1 x ![X x, v] - mlieDerivForm X η.1 x ![v] =
      -mvfderiv I (fun y ↦ η.1 y ![X y]) x v := by
  have h := mlieDerivForm_apply_eq_mextDeriv_add (φ := η.1) (V := X)
    (f := fun y ↦ η.1 y ![X y]) (fun _ ↦ rfl) (η.mdifferentiableAt x) hXd v
  linarith

/-- The Lie-derivative identity `dη(X, v) - (L_X η)(v) = dH(v)` holds for all `v` at `x` if and
only if `d(H + η(X))_x = 0`, which leaves `H + η(X)` undetermined up to a locally constant
function. -/
theorem mextDeriv_sub_mlieDerivForm_eq_mvfderiv_iff (η : SmoothForm I M ℝ 1)
    {H : M → ℝ} {X : (y : M) → TangentSpace I y} {x : M}
    (hXd : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hHd : MDifferentiableAt I 𝓘(ℝ) H x) :
    (∀ v, mextDeriv η.1 x ![X x, v] - mlieDerivForm X η.1 x ![v] = mvfderiv I H x v) ↔
      mvfderiv I (fun y ↦ H y + η.1 y ![X y]) x = 0 := by
  have hηX : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ η.1 y ![X y]) x :=
    (η.mdifferentiableAt_apply_vectorField (V := fun _ y ↦ X y)
      (fun _ ↦ hXd)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ congrArg (η.1 y) (funext fun i ↦ by fin_cases i; rfl))
  have hsum : mvfderiv I (fun y ↦ H y + η.1 y ![X y]) x =
      mvfderiv I H x + mvfderiv I (fun y ↦ η.1 y ![X y]) x := mvfderiv_add hHd hηX
  constructor
  · intro h; ext v
    have hv := h v; rw [mextDeriv_sub_mlieDerivForm_apply η hXd v] at hv
    rw [hsum, add_apply, zero_apply]; linarith
  · intro h v
    have hv := DFunLike.congr_fun h v; rw [hsum, add_apply, zero_apply] at hv
    rw [mextDeriv_sub_mlieDerivForm_apply η hXd v]; linarith

private theorem mextDeriv_sub_mlieDerivForm_eq_mvfderiv_of_const_add (η : SmoothForm I M ℝ 1)
    {H : M → ℝ} {X : (y : M) → TangentSpace I y} {x : M} (c : ℝ)
    (hXd : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hHd : MDifferentiableAt I 𝓘(ℝ) H x)
    (hconst : ∀ y, H y + η.1 y ![X y] = c) (v : TangentSpace I x) :
    mextDeriv η.1 x ![X x, v] - mlieDerivForm X η.1 x ![v] = mvfderiv I H x v := by
  refine (mextDeriv_sub_mlieDerivForm_eq_mvfderiv_iff η hXd hHd).2 ?_ v
  rw [(funext hconst : (fun y ↦ H y + η.1 y ![X y]) = fun _ ↦ c), mvfderiv_const]

/-- Adding any differentiable vector field `Y` tangent to `ker η` leaves
`dη(X, v) - (L_X η)(v)` unchanged. -/
theorem mextDeriv_sub_mlieDerivForm_add_of_mem_kerDistribution (η : SmoothForm I M ℝ 1)
    {X Y : (y : M) → TangentSpace I y} {x : M}
    (hXd : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hYd : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x)
    (hY : ∀ y, Y y ∈ η.kerDistribution y) (v : TangentSpace I x) :
    mextDeriv η.1 x ![X x + Y x, v] - mlieDerivForm (fun y ↦ X y + Y y) η.1 x ![v] =
      mextDeriv η.1 x ![X x, v] - mlieDerivForm X η.1 x ![v] := by
  have hd : mextDeriv η.1 x ![X x + Y x, v] =
      mextDeriv η.1 x ![X x, v] + mextDeriv η.1 x ![Y x, v] := by
    simpa only [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using
      (mextDerivₗ I 1 η).eval₂_add_left x (X x) (Y x) v
  have hlie : mlieDerivForm (fun y ↦ X y + Y y) η.1 x ![v] =
      mlieDerivForm X η.1 x ![v] + mlieDerivForm Y η.1 x ![v] := by
    change mlieDerivForm (X + Y) η.1 x ![v] = _
    rw [mlieDerivForm_add_left η.1 hXd hYd, ContinuousAlternatingMap.add_apply]
  have hY0 : mextDeriv η.1 x ![Y x, v] - mlieDerivForm Y η.1 x ![v] = 0 := by
    rw [mextDeriv_sub_mlieDerivForm_apply η hYd v,
      (funext fun y ↦ mem_kerDistribution.1 (hY y) : (fun y ↦ η.1 y ![Y y]) = fun _ ↦ (0 : ℝ)),
      mvfderiv_const, zero_apply, neg_zero]
  linarith

end TauCeti.SmoothForm

/-! ### Part 2: Canonical Contact Hamilton Equations on One-Jet Bundles -/

namespace TauCeti.CotangentBundle

open PaperLib.Metriplectic

section OneJetContactHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] (I : ModelWithCorners ℝ E H₀)
  (N : Type*) [TopologicalSpace N] [ChartedSpace H₀ N] [IsManifold I ∞ N]

local notation "MJ¹" =>
  ModelWithCorners.prod (ModelWithCorners.prod I 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ)
local notation "J¹" => CotangentBundle I N × ℝ

private lemma liouvilleForm_verticalLift (p : CotangentBundle I N)
    (η : TangentSpace I p.proj →L[ℝ] ℝ) :
    (liouvilleForm I N).1 p ![PaperLib.Metriplectic.verticalLift I p η] = 0 := by
  rw [liouvilleForm_apply, Matrix.cons_val_zero]
  change p.2 (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj p
    (PaperLib.Metriplectic.verticalLift I p η)) = 0
  rw [PaperLib.Metriplectic.mfderiv_proj_verticalLift, map_zero]

private lemma liouvilleForm_sub_smul (p : CotangentBundle I N) (c : ℝ)
    (u v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p) :
    (liouvilleForm I N).1 p ![u - c • v] =
      (liouvilleForm I N).1 p ![u] - c * (liouvilleForm I N).1 p ![v] := by
  rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
    ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub, map_smul, smul_eq_mul]

private lemma cotangent_continuousLinearMapAt_eq (p : CotangentBundle I N)
    (η : TangentSpace I p.proj →L[ℝ] ℝ) :
    (trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ)
      p.proj).continuousLinearMapAt ℝ p.proj η = η := by
  ext v
  let eV := trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) p.proj
  have h1 : (eV.continuousLinearMapAt ℝ p.proj η) v = ((eV ⟨p.proj, η⟩).2) v :=
    congrArg (· v) (eV.continuousLinearMapAt_apply_of_mem (R := ℝ)
      (FiberBundle.mem_baseSet_trivializationAt (E →L[ℝ] ℝ) _ p.proj) η)
  rw [h1]; dsimp only [eV]; rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_apply, TauCeti.Manifold.symmL_trivializationAt_self]; rfl

private lemma verticalLift_eq_prod (p : CotangentBundle I N)
    (η : TangentSpace I p.proj →L[ℝ] ℝ) :
    (PaperLib.Metriplectic.verticalLift I p η : E × StrongDual ℝ E) = (0, η) := by
  rw [PaperLib.Metriplectic.verticalLift_apply]
  exact Prod.ext rfl (cotangent_continuousLinearMapAt_eq I N p η)

private lemma symplecticForm_verticalLift_left (p : CotangentBundle I N)
    (w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p) :
    (symplecticForm I N).1 p ![PaperLib.Metriplectic.verticalLift I p p.2, w] =
      -(liouvilleForm I N).1 p ![w] := by
  rw [← SmoothBundleForm.eval₂_apply, eval₂_symplecticForm]
  let Y : E × StrongDual ℝ E := PaperLib.Metriplectic.verticalLift I p p.2
  let W : E × StrongDual ℝ E := w
  change strongDualCotangentSymplecticForm (V := E) Y W = -(liouvilleForm I N).1 p ![w]
  have hL : (liouvilleForm I N).1 p ![w] = p.2 W.1 := by
    rw [liouvilleForm_apply, Matrix.cons_val_zero]
    change p.2 (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj p w) = _
    rw [Bundle.mfderiv_proj]; rfl
  rw [strongDualCotangentSymplecticForm_apply, congrArg Prod.fst (verticalLift_eq_prod I N p p.2),
    congrArg Prod.snd (verticalLift_eq_prod I N p p.2), hL]
  simp only [map_zero, zero_sub]; rfl

variable [FiniteDimensional ℝ E]

private lemma mfderiv_proj_hamiltonianVectorField_symplecticForm
    (f : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I N; ℝ⟯) (p : CotangentBundle I N) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj p
        ((symplecticForm I N).hamiltonianVectorField f p) = fiberDerivVec f p := by
  rw [eq_fiberDerivVec_iff]; intro η
  have hev := (isSymplectic_symplecticForm (I := I) (M := N)).isNondegenerate
    |>.eval₂_hamiltonianVectorField f p (PaperLib.Metriplectic.verticalLift I p η)
  rw [eval₂_symplecticForm] at hev
  have hlhs : strongDualCotangentSymplecticForm (V := E)
      ((symplecticForm I N).hamiltonianVectorField f p) (PaperLib.Metriplectic.verticalLift I p η) =
      η (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj p
        ((symplecticForm I N).hamiltonianVectorField f p)) := by
    let X : E × StrongDual ℝ E := (symplecticForm I N).hamiltonianVectorField f p
    let Y : E × StrongDual ℝ E := PaperLib.Metriplectic.verticalLift I p η
    change strongDualCotangentSymplecticForm (V := E) X Y = _
    have hX1 : X.1 = mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj p
        ((symplecticForm I N).hamiltonianVectorField f p) := by
      dsimp [X]; rw [Bundle.mfderiv_proj]; rfl
    rw [strongDualCotangentSymplecticForm_apply, congrArg Prod.fst (verticalLift_eq_prod I N p η),
      congrArg Prod.snd (verticalLift_eq_prod I N p η), hX1]
    simp only [map_zero, sub_zero]; rfl
  exact (hev.symm.trans hlhs).symm.trans
    (PaperLib.Metriplectic.mvfderiv_verticalLift_eq_fiberDeriv
      (f.contMDiff.mdifferentiableAt (by simp)) η)

private lemma symplecticForm_eval₂_hamiltonian_sub_verticalLift
    (f : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I N; ℝ⟯) (p : CotangentBundle I N)
    (c : ℝ) (u : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p) :
    (symplecticForm I N).eval₂ p
        ((symplecticForm I N).hamiltonianVectorField f p -
          c • PaperLib.Metriplectic.verticalLift I p p.2)
        u =
      mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) f p u + c * (liouvilleForm I N).1 p ![u] := by
  rw [sub_eq_add_neg, SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_neg_left,
    SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply,
    (isSymplectic_symplecticForm (I := I) (M := N)).isNondegenerate.apply_hamiltonianVectorField,
    symplecticForm_verticalLift_left]
  ring

/-- **Global coordinate-free splitting of the Bravetti contact Hamiltonian vector field on `J¹N`**:
for `η = dz - λ` on `CotangentBundle I N × ℝ`, `X_H(p, z)` splits into
`(X_{H_z}(p) - (∂_z H) • verticalLift p p.2, λ_p(X_{H_z}(p)) - H(p, z))`. -/
theorem bravettiContactHamiltonianVectorField_contactization_liouvilleForm
    (H : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    TauCeti.Manifold.tangentSpaceProdEquiv q
        (((liouvilleForm I N).contactization).bravettiContactHamiltonianVectorField H q) =
      ((symplecticForm I N).hamiltonianVectorField (oneJetSlice H q.2) q.1 -
          oneJetZDeriv I N H q • PaperLib.Metriplectic.verticalLift I q.1 q.1.2,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).symm
          ((liouvilleForm I N).1 q.1
              ![(symplecticForm I N).hamiltonianVectorField (oneJetSlice H q.2) q.1] - H q)) := by
  let X : (r : J¹) → TangentSpace MJ¹ r := fun r ↦
    (TauCeti.Manifold.tangentSpaceProdEquiv r).symm
      ((symplecticForm I N).hamiltonianVectorField (oneJetSlice H r.2) r.1 -
          oneJetZDeriv I N H r • PaperLib.Metriplectic.verticalLift I r.1 r.1.2,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) r.2).symm
          ((liouvilleForm I N).1 r.1
              ![(symplecticForm I N).hamiltonianVectorField (oneJetSlice H r.2) r.1] - H r))
  have hcf := isContactForm_contactization_liouvilleForm (I := I) (M := N)
  have hX : ((liouvilleForm I N).contactization).IsBravettiContactHamiltonianVectorField H X := by
    intro r
    have hX1 := congrArg Prod.fst ((TauCeti.Manifold.tangentSpaceProdEquiv r).apply_symm_apply
      ((symplecticForm I N).hamiltonianVectorField (oneJetSlice H r.2) r.1 -
          oneJetZDeriv I N H r • PaperLib.Metriplectic.verticalLift I r.1 r.1.2,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) r.2).symm
          ((liouvilleForm I N).1 r.1
              ![(symplecticForm I N).hamiltonianVectorField (oneJetSlice H r.2) r.1] - H r)))
    have hX2 := congrArg Prod.snd ((TauCeti.Manifold.tangentSpaceProdEquiv r).apply_symm_apply
      ((symplecticForm I N).hamiltonianVectorField (oneJetSlice H r.2) r.1 -
          oneJetZDeriv I N H r • PaperLib.Metriplectic.verticalLift I r.1 r.1.2,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) r.2).symm
          ((liouvilleForm I N).1 r.1
              ![(symplecticForm I N).hamiltonianVectorField (oneJetSlice H r.2) r.1] - H r)))
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [SmoothForm.contactization_apply, hX1, hX2, ContinuousLinearEquiv.apply_symm_apply,
        liouvilleForm_sub_smul, liouvilleForm_verticalLift, mul_zero, sub_zero]; ring
    · have hreeb : mvfderiv MJ¹ H r (((liouvilleForm I N).contactization).reebVectorField r) =
          oneJetZDeriv I N H r := by
        rw [reebVectorField_contactization_liouvilleForm I N r, ← oneJetZDeriv_apply_apply]
      calc
        mextDeriv ((liouvilleForm I N).contactization).1 r ![X r, v]
            = (symplecticForm I N).eval₂ r.1
                ((symplecticForm I N).hamiltonianVectorField (oneJetSlice H r.2) r.1 -
                  oneJetZDeriv I N H r • PaperLib.Metriplectic.verticalLift I r.1 r.1.2)
                (TauCeti.Manifold.tangentSpaceProdEquiv r v).1 := by
              rw [SmoothForm.mextDeriv_contactization_apply, hX1,
                ← symplecticForm_eq_neg_mextDerivₗ]
        _ = mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (oneJetSlice H r.2) r.1
                (TauCeti.Manifold.tangentSpaceProdEquiv r v).1 +
              oneJetZDeriv I N H r *
                (liouvilleForm I N).1 r.1 ![(TauCeti.Manifold.tangentSpaceProdEquiv r v).1] :=
              symplecticForm_eval₂_hamiltonian_sub_verticalLift I N (oneJetSlice H r.2) r.1 _ _
        _ = (mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (oneJetSlice H r.2) r.1
                (TauCeti.Manifold.tangentSpaceProdEquiv r v).1 +
              NormedSpace.fromTangentSpace (𝕜 := ℝ) r.2
                (TauCeti.Manifold.tangentSpaceProdEquiv r v).2 * oneJetZDeriv I N H r) -
            oneJetZDeriv I N H r *
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) r.2
                  (TauCeti.Manifold.tangentSpaceProdEquiv r v).2 -
                (liouvilleForm I N).1 r.1
                  ![(TauCeti.Manifold.tangentSpaceProdEquiv r v).1]) := by
              rw [mul_sub, mul_comm (NormedSpace.fromTangentSpace (𝕜 := ℝ) r.2 _) _]; abel
        _ = mvfderiv MJ¹ H r v -
              mvfderiv MJ¹ H r (((liouvilleForm I N).contactization).reebVectorField r) *
                ((liouvilleForm I N).contactization).1 r ![v] :=
              congrArg₂ (· - ·) (mvfderiv_oneJet_prod_apply I N H r v).symm
                (congrArg₂ (· * ·) hreeb.symm
                  (SmoothForm.contactization_apply (liouvilleForm I N) r v).symm)
  have heq := (hcf.isBravettiContactHamiltonianVectorField_iff_eq H X).1 hX
  rw [← heq]; exact (TauCeti.Manifold.tangentSpaceProdEquiv q).apply_symm_apply _

/-- Cotangent bundle component of
`TauCeti.CotangentBundle.bravettiContactHamiltonianVectorField_contactization_liouvilleForm`. -/
theorem bravettiContactHamiltonianVectorField_contactization_liouvilleForm_fst
    (H : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    (TauCeti.Manifold.tangentSpaceProdEquiv q
        (((liouvilleForm I N).contactization).bravettiContactHamiltonianVectorField H q)).1 =
      (symplecticForm I N).hamiltonianVectorField (oneJetSlice H q.2) q.1 -
        oneJetZDeriv I N H q • PaperLib.Metriplectic.verticalLift I q.1 q.1.2 := by
  rw [bravettiContactHamiltonianVectorField_contactization_liouvilleForm]

/-- Vertical `ℝ`-component of
`TauCeti.CotangentBundle.bravettiContactHamiltonianVectorField_contactization_liouvilleForm`. -/
theorem bravettiContactHamiltonianVectorField_contactization_liouvilleForm_snd
    (H : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    (TauCeti.Manifold.tangentSpaceProdEquiv q
        (((liouvilleForm I N).contactization).bravettiContactHamiltonianVectorField H q)).2 =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).symm
        ((liouvilleForm I N).1 q.1
            ![(symplecticForm I N).hamiltonianVectorField (oneJetSlice H q.2) q.1] - H q) := by
  rw [bravettiContactHamiltonianVectorField_contactization_liouvilleForm]

end OneJetContactHamiltonian

end TauCeti.CotangentBundle

/-! ### Part 3: Euclidean Specialization and Non-Vacuity / Sharpness Witnesses -/

namespace EuclideanSpace

open TauCeti.CotangentBundle PaperLib.Metriplectic PaperLib.Metriplectic.Euclidean

section EuclideanContactHamiltonODEs

variable {n : ℕ}

local notation "Euc" => EuclideanSpace ℝ (Fin n)
local notation "IEuc" => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
local notation "BEuc" =>
  ModelWithCorners.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
local notation "JEuc" =>
  ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    𝓘(ℝ)

private lemma mem_eucCotangent_chartAt_source (p : CotangentBundle IEuc Euc) :
    p ∈ (chartAt (ModelProd Euc (Euc →L[ℝ] ℝ))
      (TotalSpace.mk' (Euc →L[ℝ] ℝ) (0 : Euc) 0)).source :=
  mem_chartAt_cotangent_source_of_mem_chart_source IEuc Euc 0 (Set.mem_univ _)

private lemma oneJetZDeriv_oneJetCoordQ_eq_zero (i : Fin n) (q : CotangentBundle IEuc Euc × ℝ) :
    oneJetZDeriv IEuc Euc (oneJetCoordQ n i) q = 0 := by
  rw [oneJetZDeriv_apply_eq_deriv]; simp only [oneJetCoordQ_apply]
  exact deriv_const q.2 (q.1.proj i)

private lemma oneJetZDeriv_oneJetCoordP_eq_zero (k : Fin n) (q : CotangentBundle IEuc Euc × ℝ) :
    oneJetZDeriv IEuc Euc (oneJetCoordP n k) q = 0 := by
  rw [oneJetZDeriv_apply_eq_deriv]; simp only [oneJetCoordP_apply]
  exact deriv_const q.2 (q.1.2 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1.proj).symm
    (EuclideanSpace.basisFun (Fin n) ℝ k)))

private lemma mvfderiv_oneJetCoordQ_apply (q : CotangentBundle IEuc Euc × ℝ) (i : Fin n)
    (v : TangentSpace JEuc q) :
    mvfderiv JEuc (oneJetCoordQ n i) q v =
      oneJetDualCovector q.1.proj i (mfderiv BEuc IEuc TotalSpace.proj q.1
        (TauCeti.Manifold.tangentSpaceProdEquiv q v).1) := by
  have hfun : ⇑(oneJetCoordQ n i) = (fun p : CotangentBundle IEuc Euc ↦ p.proj i) ∘ Prod.fst :=
    funext fun r ↦ oneJetCoordQ_apply i r
  have h1 : mvfderiv JEuc (oneJetCoordQ n i) q v =
      mvfderiv BEuc (fun p : CotangentBundle IEuc Euc ↦ p.proj i) q.1
        (TauCeti.Manifold.tangentSpaceProdEquiv q v).1 := by
    rw [hfun, TauCeti.Manifold.tangentSpaceProdEquiv_apply]
    exact TauCeti.mvfderiv_comp_fst_apply (I := BEuc) (J := 𝓘(ℝ))
      (fun p : CotangentBundle IEuc Euc ↦ p.proj i) q v
  rw [h1]
  have h2 := (EuclideanSpace.proj i : Euc →L[ℝ] ℝ).mvfderiv_comp_apply
    ((contMDiff_proj (F := Euc →L[ℝ] ℝ) _ (n := ∞)).mdifferentiableAt (by simp))
    (TauCeti.Manifold.tangentSpaceProdEquiv q v).1
  refine h2.trans ?_; rw [oneJetDualCovector_apply]; rfl

private lemma mvfderiv_oneJetSlice_coordP_apply (p : CotangentBundle IEuc Euc) (k : Fin n) (z : ℝ)
    (v₁ : TangentSpace BEuc p) :
    mvfderiv BEuc (oneJetSlice (oneJetCoordP n k) z) p v₁ =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (extChartAt BEuc (TotalSpace.mk' (Euc →L[ℝ] ℝ) (0 : Euc) 0) p)
        (mfderiv BEuc 𝓘(ℝ, Euc × (Euc →L[ℝ] ℝ))
          (extChartAt BEuc (TotalSpace.mk' (Euc →L[ℝ] ℝ) (0 : Euc) 0)) p v₁)).2
        (EuclideanSpace.basisFun (Fin n) ℝ k) := by
  let z₀ : CotangentBundle IEuc Euc := TotalSpace.mk' (Euc →L[ℝ] ℝ) (0 : Euc) 0
  let L : (Euc × (Euc →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)).comp
      (ContinuousLinearMap.snd ℝ Euc (Euc →L[ℝ] ℝ))
  have hL : ⇑(oneJetSlice (oneJetCoordP n k) z) = L ∘ extChartAt BEuc z₀ := funext fun q ↦ by
    simp only [Function.comp_apply, oneJetSlice_apply, oneJetCoordP_apply, L,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.apply_apply, TauCeti.CotangentBundle.extChartAt_apply,
      TangentBundle.symmL_model_space]; rfl
  rw [hL, mvfderiv_comp_apply p L.mdifferentiableAt
    (mdifferentiableAt_extChartAt (mem_eucCotangent_chartAt_source p)),
    mvfderiv_eq_fderiv_apply, L.fderiv]; rfl

private lemma euc_tangent_sum_repr (x : Euc) (v : TangentSpace IEuc x) :
    v = ∑ j : Fin n, (oneJetDualCovector x j v) •
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective; rw [map_sum]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, oneJetDualCovector_apply,
    EuclideanSpace.basisFun_repr]

private lemma euc_cotangent_ext_of_coordP {p₁ p₂ : CotangentBundle IEuc Euc}
    (hproj : p₁.proj = p₂.proj)
    (hcoord : ∀ j : Fin n, oneJetCoordP n j (p₁, 0) = oneJetCoordP n j (p₂, 0)) :
    p₁ = p₂ := by
  rcases p₁ with ⟨x₁, ξ₁⟩; rcases p₂ with ⟨x₂, ξ₂⟩; dsimp at hproj; subst hproj
  refine congrArg (TotalSpace.mk' (Euc →L[ℝ] ℝ) x₁) (ContinuousLinearMap.ext fun v ↦ ?_)
  conv_lhs => rw [euc_tangent_sum_repr x₁ v]; rw [map_sum]
  conv_rhs => rw [euc_tangent_sum_repr x₁ v]; rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul]; congr 1
  have hj := hcoord j; rw [oneJetCoordP_apply, oneJetCoordP_apply] at hj; exact hj

private lemma mvfderiv_oneJetSlice_coordP_hamiltonian
    (H : C^∞⟮JEuc, CotangentBundle IEuc Euc × ℝ; ℝ⟯)
    (q : CotangentBundle IEuc Euc × ℝ) (k : Fin n) :
    mvfderiv BEuc (oneJetSlice (oneJetCoordP n k) q.2) q.1
        ((symplecticForm IEuc Euc).hamiltonianVectorField (oneJetSlice H q.2) q.1) =
      -deriv (fun s : ℝ ↦ H (oneJetBaseShift q.1 k s, q.2)) 0 := by
  let z₀ : CotangentBundle IEuc Euc := TotalSpace.mk' (Euc →L[ℝ] ℝ) (0 : Euc) 0
  let Φ := extChartAt BEuc z₀
  have htriv : q.1 ∈ Φ.source := by
    rw [extChartAt_source]; exact mem_eucCotangent_chartAt_source q.1
  have hrange : range BEuc = Set.univ := ModelWithCorners.range_eq_univ BEuc
  have hsymm_md : MDifferentiableAt 𝓘(ℝ, Euc × (Euc →L[ℝ] ℝ)) BEuc Φ.symm (Φ q.1) := by
    have hW := mdifferentiableWithinAt_extChartAt_symm (I := BEuc) (Φ.map_source htriv)
    rwa [hrange, mdifferentiableWithinAt_univ] at hW
  have hslice_md : MDifferentiableAt ((IEuc).prod 𝓘(ℝ, Euc →L[ℝ] ℝ)) 𝓘(ℝ)
      (oneJetSlice H q.2) (Φ.symm (Φ q.1)) := by
    rw [Φ.left_inv htriv]; exact (oneJetSlice H q.2).contMDiff.mdifferentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ ↦ Φ q.1 + s • (EuclideanSpace.basisFun (Fin n) ℝ k, 0))
      (EuclideanSpace.basisFun (Fin n) ℝ k, (0 : Euc →L[ℝ] ℝ)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
      (EuclideanSpace.basisFun (Fin n) ℝ k, (0 : Euc →L[ℝ] ℝ))).const_add (Φ q.1)
  have hg_fderiv : HasFDerivAt (oneJetSlice H q.2 ∘ Φ.symm)
      (fderiv ℝ (oneJetSlice H q.2 ∘ Φ.symm) (Φ q.1))
      (Φ q.1 + (0 : ℝ) • (EuclideanSpace.basisFun (Fin n) ℝ k, 0)) := by
    simpa using (hslice_md.comp (Φ q.1) hsymm_md).differentiableAt.hasFDerivAt
  have hcomp := hg_fderiv.comp_hasDerivAt 0 hline
  have hcurve : ((oneJetSlice H q.2 ∘ Φ.symm) ∘
      fun s : ℝ ↦ Φ q.1 + s • (EuclideanSpace.basisFun (Fin n) ℝ k, 0)) =
      fun s : ℝ ↦ H (oneJetBaseShift q.1 k s, q.2) := by
    funext s; rw [Function.comp_apply, Function.comp_apply, oneJetSlice_apply]; congr 1
    have hpair : Φ q.1 + s • (EuclideanSpace.basisFun (Fin n) ℝ k, (0 : Euc →L[ℝ] ℝ)) =
        (q.1.proj + s • EuclideanSpace.basisFun (Fin n) ℝ k, (Φ q.1).2) :=
      Prod.ext rfl (by simp)
    rw [hpair, TauCeti.CotangentBundle.extChartAt_symm_apply
      (I := IEuc) (M := Euc) z₀ (Φ q.1).2 (by simp)]
    refine Prod.ext (euc_cotangent_ext_of_coordP ?_ fun j ↦ ?_) rfl
    · rw [oneJetBaseShift_proj]; rfl
    · rw [oneJetCoordP_oneJetBaseShift, oneJetCoordP_apply, oneJetCoordP_apply]
      simp only [Φ, z₀, TauCeti.CotangentBundle.extChartAt_apply,
        TangentBundle.continuousLinearMapAt_model_space, TangentBundle.symmL_model_space]; rfl
  rw [hcurve] at hcomp
  have hderiv : deriv (fun s : ℝ ↦ H (oneJetBaseShift q.1 k s, q.2)) 0 =
      fderiv ℝ (oneJetSlice H q.2 ∘ Φ.symm) (Φ q.1) (EuclideanSpace.basisFun (Fin n) ℝ k, 0) := by
    simpa only [zero_smul, add_zero] using hcomp.deriv
  have hs := strongDualCotangentSymplecticForm_mfderiv_extChartAt_hamiltonianVectorField
    IEuc Euc 0 (oneJetSlice H q.2) (Set.mem_univ q.1.proj)
    (EuclideanSpace.basisFun (Fin n) ℝ k, (0 : Euc →L[ℝ] ℝ))
  rw [strongDualCotangentSymplecticForm_apply] at hs; simp only [zero_apply, zero_sub] at hs
  rw [mvfderiv_oneJetSlice_coordP_apply]
  change -_ = fderiv ℝ (oneJetSlice H q.2 ∘ Φ.symm) (Φ q.1)
    (EuclideanSpace.basisFun (Fin n) ℝ k, 0) at hs
  linarith

variable (n) in
/-- **Contact position equation** `q̇^i = ∂_{p_i} H` on `J¹(EuclideanSpace ℝ (Fin n))`. -/
theorem mvfderiv_oneJetCoordQ_bravettiContactHamiltonianVectorField
    (H : C^∞⟮JEuc, CotangentBundle IEuc Euc × ℝ; ℝ⟯)
    (q : CotangentBundle IEuc Euc × ℝ) (i : Fin n) :
    mvfderiv JEuc (oneJetCoordQ n i) q
        (((liouvilleForm IEuc Euc).contactization).bravettiContactHamiltonianVectorField H q) =
      deriv (fun s : ℝ ↦ H (⟨q.1.proj, q.1.2 + s • oneJetDualCovector q.1.proj i⟩, q.2)) 0 := by
  rw [mvfderiv_oneJetCoordQ_apply,
    bravettiContactHamiltonianVectorField_contactization_liouvilleForm_fst,
    map_sub, map_smul, PaperLib.Metriplectic.mfderiv_proj_verticalLift, smul_zero, sub_zero,
    TauCeti.CotangentBundle.mfderiv_proj_hamiltonianVectorField_symplecticForm,
    apply_fiberDerivVec]
  have hd := PaperLib.Metriplectic.fiberDeriv_apply_eq_deriv
    (PaperLib.Metriplectic.differentiableAt_fiber_of_mdifferentiableAt
      ((oneJetSlice H q.2).contMDiff.mdifferentiableAt (by simp)))
    (oneJetDualCovector q.1.proj i)
  simp_rw [oneJetSlice_apply] at hd; exact hd

variable (n) in
/-- **Contact momentum equation** `ṗ_k = -∂_{q^k} H - p_k ∂_z H` on
`J¹(EuclideanSpace ℝ (Fin n))`. -/
theorem mvfderiv_oneJetCoordP_bravettiContactHamiltonianVectorField
    (H : C^∞⟮JEuc, CotangentBundle IEuc Euc × ℝ; ℝ⟯)
    (q : CotangentBundle IEuc Euc × ℝ) (k : Fin n) :
    mvfderiv JEuc (oneJetCoordP n k) q
        (((liouvilleForm IEuc Euc).contactization).bravettiContactHamiltonianVectorField H q) =
      -deriv (fun s : ℝ ↦ H (oneJetBaseShift q.1 k s, q.2)) 0 -
        oneJetCoordP n k q * deriv (fun s : ℝ ↦ H (q.1, q.2 + s)) 0 := by
  let X_H := ((liouvilleForm IEuc Euc).contactization).bravettiContactHamiltonianVectorField H
  rw [mvfderiv_oneJet_prod_apply IEuc Euc (oneJetCoordP n k) q (X_H q),
    oneJetZDeriv_oneJetCoordP_eq_zero, mul_zero, add_zero,
    bravettiContactHamiltonianVectorField_contactization_liouvilleForm_fst,
    map_sub, map_smul, smul_eq_mul, mvfderiv_oneJetSlice_coordP_hamiltonian]
  have hvert : mvfderiv BEuc (oneJetSlice (oneJetCoordP n k) q.2) q.1
      (PaperLib.Metriplectic.verticalLift IEuc q.1 q.1.2) = oneJetCoordP n k q := by
    rw [PaperLib.Metriplectic.mvfderiv_verticalLift_eq_fiberDeriv
      ((oneJetSlice (oneJetCoordP n k) q.2).contMDiff.mdifferentiableAt (by simp)),
      PaperLib.Metriplectic.fiberDeriv_apply_eq_deriv
        (PaperLib.Metriplectic.differentiableAt_fiber_of_mdifferentiableAt
          ((oneJetSlice (oneJetCoordP n k) q.2).contMDiff.mdifferentiableAt (by simp)))]
    have hfun : (fun s : ℝ ↦ oneJetSlice (oneJetCoordP n k) q.2
          (TotalSpace.mk' (Euc →L[ℝ] ℝ) q.1.proj (q.1.2 + s • q.1.2))) =
        fun s : ℝ ↦ oneJetCoordP n k q + s * oneJetCoordP n k q := funext fun s ↦ by
      simp only [oneJetSlice_apply, oneJetCoordP_apply, add_apply, smul_apply, smul_eq_mul]
    rw [hfun]; simp
  have hzH : oneJetZDeriv IEuc Euc H q = deriv (fun s : ℝ ↦ H (q.1, q.2 + s)) 0 := by
    have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ H (q.1, s)) q.2 :=
      ((H.contMDiff.mdifferentiableAt (by simp)).comp q.2
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).differentiableAt
    have h0 : q.2 + (0 : ℝ) = q.2 := add_zero q.2
    have hc := ((h0 ▸ hdiff.hasDerivAt).comp (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_add q.2)).deriv
    simp only [Function.comp_def, mul_one, add_zero] at hc
    rw [oneJetZDeriv_apply_eq_deriv, hc]
  rw [hvert, hzH]; ring

private lemma mvfderiv_oneJetSlice_oneJetCoordZ (p : CotangentBundle IEuc Euc) (z : ℝ)
    (v₁ : TangentSpace BEuc p) :
    mvfderiv BEuc (oneJetSlice (oneJetCoordZ IEuc Euc) z) p v₁ = 0 := by
  have hfn : ⇑(oneJetSlice (oneJetCoordZ IEuc Euc) z) = fun _ ↦ z :=
    funext fun r ↦ by rw [oneJetSlice_apply, oneJetCoordZ_apply]
  rw [hfn, mvfderiv_const]; rfl

variable (n) in
/-- **Contact action equation** `ż = ∑ i, p_i ∂_{p_i} H - H` on
`J¹(EuclideanSpace ℝ (Fin n))`. -/
theorem mvfderiv_oneJetCoordZ_bravettiContactHamiltonianVectorField
    (H : C^∞⟮JEuc, CotangentBundle IEuc Euc × ℝ; ℝ⟯)
    (q : CotangentBundle IEuc Euc × ℝ) :
    mvfderiv JEuc (oneJetCoordZ IEuc Euc) q
        (((liouvilleForm IEuc Euc).contactization).bravettiContactHamiltonianVectorField H q) =
      (∑ i : Fin n, oneJetCoordP n i q *
        deriv (fun s : ℝ ↦ H (⟨q.1.proj, q.1.2 + s • oneJetDualCovector q.1.proj i⟩, q.2)) 0) -
        H q := by
  let X_H := ((liouvilleForm IEuc Euc).contactization).bravettiContactHamiltonianVectorField H
  rw [mvfderiv_oneJet_prod_apply IEuc Euc (oneJetCoordZ IEuc Euc) q (X_H q),
    mvfderiv_oneJetSlice_oneJetCoordZ, zero_add, oneJetZDeriv_oneJetCoordZ,
    ContMDiffMap.coe_one, Pi.one_apply, mul_one,
    bravettiContactHamiltonianVectorField_contactization_liouvilleForm_snd,
    ContinuousLinearEquiv.apply_symm_apply]
  congr 1
  rw [TauCeti.CotangentBundle.liouvilleForm_apply, Matrix.cons_val_zero]
  change q.1.2 (mfderiv BEuc IEuc TotalSpace.proj q.1
    ((symplecticForm IEuc Euc).hamiltonianVectorField (oneJetSlice H q.2) q.1)) = _
  rw [TauCeti.CotangentBundle.mfderiv_proj_hamiltonianVectorField_symplecticForm]
  set w : TangentSpace IEuc q.1.proj := fiberDerivVec (oneJetSlice H q.2) q.1
  conv_lhs => rw [euc_tangent_sum_repr q.1.proj w]; rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, ← oneJetCoordP_apply, apply_fiberDerivVec]
  have hd := PaperLib.Metriplectic.fiberDeriv_apply_eq_deriv
    (PaperLib.Metriplectic.differentiableAt_fiber_of_mdifferentiableAt
      ((oneJetSlice H q.2).contMDiff.mdifferentiableAt (by simp)))
    (oneJetDualCovector q.1.proj i)
  simp_rw [oneJetSlice_apply] at hd; rw [hd]

end EuclideanContactHamiltonODEs

/-! #### Concrete Non-Vacuity and Sharpness Witnesses on `Fin 1` -/

section ContactHerglotzWitnesses

local notation "Euc1" => EuclideanSpace ℝ (Fin 1)
local notation "IEuc1" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
local notation "BEuc1" =>
  ModelWithCorners.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
local notation "JEuc1" =>
  ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
    𝓘(ℝ)

/-- Damped free-particle contact Hamiltonian `H(q, p, z) = ‖p‖² / 2 + γ * z` on
`J¹(EuclideanSpace ℝ (Fin 1))`. -/
def contactDampedFreeHamiltonian (γ : ℝ) : C^∞⟮JEuc1, CotangentBundle IEuc1 Euc1 × ℝ; ℝ⟯ :=
  (1 / 2 : ℝ) • (oneJetCoordP 1 0) ^ 2 + γ • oneJetCoordZ IEuc1 Euc1

/-- Explicit exponentially damped contact Hamiltonian trajectory
`c(t) = ((1 - e^{-γ t})/γ, e^{-γ t}, (e^{-γ t} - e^{-2 γ t})/(2 γ))`. -/
def contactDampedFreeCurve (γ t : ℝ) : CotangentBundle IEuc1 Euc1 × ℝ :=
  (TotalSpace.mk' (Euc1 →L[ℝ] ℝ)
      (((1 - Real.exp (-γ * t)) / γ) • EuclideanSpace.basisFun (Fin 1) ℝ 0)
      (Real.exp (-γ * t) • oneJetDualCovector
        (((1 - Real.exp (-γ * t)) / γ) • EuclideanSpace.basisFun (Fin 1) ℝ 0) 0),
    (Real.exp (-γ * t) - Real.exp (-2 * γ * t)) / (2 * γ))

/-- Nontrivial smooth vertical-cotangent vector field lying in `ker (dz - λ)` on
`J¹(EuclideanSpace ℝ (Fin 1))`. -/
def contactDampedKerPerturbation (q : CotangentBundle IEuc1 Euc1 × ℝ) : TangentSpace JEuc1 q :=
  TauCeti.Manifold.prodVectorField
    (fun p : CotangentBundle IEuc1 Euc1 ↦
      PaperLib.Metriplectic.verticalLift IEuc1 p (oneJetDualCovector p.proj 0))
    (0 : Π z : ℝ, TangentSpace 𝓘(ℝ) z) q

private lemma hasDerivAt_exp_neg_mul (γ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-γ * s)) (-γ * Real.exp (-γ * t)) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ -γ * s) (-γ) t := by
    simpa using (hasDerivAt_id' t).const_mul (-γ)
  simpa [mul_comm] using hl.exp

private lemma norm_tangentSpace_euc1_eq {x : Euc1} (v : TangentSpace IEuc1 x) :
    ‖v‖ = ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) x v‖ := by
  have hsq : ‖v‖ ^ 2 = ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) x v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl
  exact (sq_eq_sq₀ (norm_nonneg v) (norm_nonneg _)).mp hsq

private lemma norm_sq_covector_euc1 {x : Euc1} (p : TangentSpace IEuc1 x →L[ℝ] ℝ) :
    ‖p‖ ^ 2 = (p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
      (EuclideanSpace.basisFun (Fin 1) ℝ 0))) ^ 2 := by
  let b : TangentSpace IEuc1 x :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  have hb : ‖b‖ = 1 := by
    rw [norm_tangentSpace_euc1_eq, ContinuousLinearEquiv.apply_symm_apply]
    simp [EuclideanSpace.basisFun_apply]
  have hle : ‖p‖ ≤ |p b| := ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ by
    have hv : v = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).ofLp 0 • b := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
      ext i; fin_cases i; simp [b, EuclideanSpace.basisFun_apply]
    conv_lhs => rw [hv, map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    rw [show ‖v‖ = |(NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).ofLp 0| by
      rw [norm_tangentSpace_euc1_eq]; simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs], mul_comm]
  have hge : |p b| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs, hb] using p.le_opNorm b
  rw [le_antisymm hle hge, sq_abs]

private lemma contactDampedFreeHamiltonian_apply_coord (γ : ℝ)
    (q : CotangentBundle IEuc1 Euc1 × ℝ) :
    contactDampedFreeHamiltonian γ q = (oneJetCoordP 1 0 q) ^ 2 / 2 + γ * q.2 := by
  change ((1 / 2 : ℝ) • (oneJetCoordP 1 0) ^ 2 + γ • oneJetCoordZ IEuc1 Euc1) q = _
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_pow,
    Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, oneJetCoordZ_apply]; ring

/-- Pointwise evaluation of `EuclideanSpace.contactDampedFreeHamiltonian` as
`‖p‖² / 2 + γ * z`. -/
theorem contactDampedFreeHamiltonian_apply (γ : ℝ) (q : CotangentBundle IEuc1 Euc1 × ℝ) :
    contactDampedFreeHamiltonian γ q = ‖q.1.2‖ ^ 2 / 2 + γ * q.2 := by
  rw [contactDampedFreeHamiltonian_apply_coord, norm_sq_covector_euc1, oneJetCoordP_apply]

private lemma deriv_contactDampedFreeHamiltonian_p (γ : ℝ)
    (q : CotangentBundle IEuc1 Euc1 × ℝ) :
    deriv (fun s : ℝ ↦ contactDampedFreeHamiltonian γ
      (⟨q.1.proj, q.1.2 + s • oneJetDualCovector q.1.proj 0⟩, q.2)) 0 = oneJetCoordP 1 0 q := by
  have hfun : (fun s : ℝ ↦ contactDampedFreeHamiltonian γ
        (⟨q.1.proj, q.1.2 + s • oneJetDualCovector q.1.proj 0⟩, q.2)) =
      fun s : ℝ ↦ (oneJetCoordP 1 0 q + s) * (oneJetCoordP 1 0 q + s) / 2 + γ * q.2 := by
    funext s; rw [contactDampedFreeHamiltonian_apply_coord, sq]
    have hp : oneJetCoordP 1 0 (⟨q.1.proj, q.1.2 + s • oneJetDualCovector q.1.proj 0⟩, q.2) =
        oneJetCoordP 1 0 q + s := by simp [oneJetCoordP_apply, oneJetDualCovector_apply]
    rw [hp]
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ oneJetCoordP 1 0 q + s) 1 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_add _
  have hd : HasDerivAt
      (fun s : ℝ ↦ (oneJetCoordP 1 0 q + s) * (oneJetCoordP 1 0 q + s) / 2 + γ * q.2)
      ((1 * (oneJetCoordP 1 0 q + 0) + (oneJetCoordP 1 0 q + 0) * 1) / 2) 0 :=
    ((h1.mul h1).div_const 2).add_const (γ * q.2)
  rw [hd.deriv]; ring

private lemma oneJetZDeriv_contactDampedFreeHamiltonian (γ : ℝ)
    (q : CotangentBundle IEuc1 Euc1 × ℝ) :
    oneJetZDeriv IEuc1 Euc1 (contactDampedFreeHamiltonian γ) q = γ := by
  rw [oneJetZDeriv_apply_eq_deriv]
  have hfun : (fun s : ℝ ↦ contactDampedFreeHamiltonian γ (q.1, s)) =
      fun s : ℝ ↦ (oneJetCoordP 1 0 q) ^ 2 / 2 + γ * s := funext fun s ↦ by
    rw [contactDampedFreeHamiltonian_apply_coord]; simp [oneJetCoordP_apply]
  have hd : HasDerivAt (fun s : ℝ ↦ (oneJetCoordP 1 0 q) ^ 2 / 2 + γ * s) γ q.2 := by
    simpa using ((hasDerivAt_id' q.2).const_mul γ).const_add ((oneJetCoordP 1 0 q) ^ 2 / 2)
  rw [hfun, hd.deriv]

private lemma contactDampedFree_coordRates (γ : ℝ) (q : CotangentBundle IEuc1 Euc1 × ℝ) :
    let η := (liouvilleForm IEuc1 Euc1).contactization
    let X := η.bravettiContactHamiltonianVectorField (contactDampedFreeHamiltonian γ)
    mvfderiv JEuc1 (oneJetCoordQ 1 0) q (X q) = oneJetCoordP 1 0 q ∧
      mvfderiv JEuc1 (oneJetCoordP 1 0) q (X q) = -γ * oneJetCoordP 1 0 q ∧
      mvfderiv JEuc1 (oneJetCoordZ IEuc1 Euc1) q (X q) =
        (oneJetCoordP 1 0 q) ^ 2 / 2 - γ * q.2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mvfderiv_oneJetCoordQ_bravettiContactHamiltonianVectorField,
      deriv_contactDampedFreeHamiltonian_p]
  · rw [mvfderiv_oneJetCoordP_bravettiContactHamiltonianVectorField]
    have hfun_q : (fun s : ℝ ↦ contactDampedFreeHamiltonian γ (oneJetBaseShift q.1 0 s, q.2)) =
        fun _ : ℝ ↦ (oneJetCoordP 1 0 q) ^ 2 / 2 + γ * q.2 := funext fun s ↦ by
      rw [contactDampedFreeHamiltonian_apply_coord, oneJetCoordP_oneJetBaseShift]
    have hfun_z : (fun s : ℝ ↦ contactDampedFreeHamiltonian γ (q.1, q.2 + s)) =
        fun s : ℝ ↦ (oneJetCoordP 1 0 q) ^ 2 / 2 + γ * (q.2 + s) := funext fun s ↦ by
      rw [contactDampedFreeHamiltonian_apply_coord]; simp [oneJetCoordP_apply]
    have hdz : HasDerivAt (fun s : ℝ ↦ (oneJetCoordP 1 0 q) ^ 2 / 2 + γ * (q.2 + s)) γ 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_add q.2).const_mul γ).const_add
        ((oneJetCoordP 1 0 q) ^ 2 / 2)
    rw [hfun_q, hfun_z, deriv_const', hdz.deriv]; ring
  · rw [mvfderiv_oneJetCoordZ_bravettiContactHamiltonianVectorField, Fin.sum_univ_one,
      deriv_contactDampedFreeHamiltonian_p, contactDampedFreeHamiltonian_apply_coord]; ring

private lemma contactDampedFreeCurve_coordP (γ t : ℝ) :
    oneJetCoordP 1 0 (contactDampedFreeCurve γ t) = Real.exp (-γ * t) := by
  simp [contactDampedFreeCurve, oneJetCoordP_apply, oneJetDualCovector_apply]

private lemma euc1_clm_eq_smul_proj (ξ : Euc1 →L[ℝ] ℝ) (c : ℝ)
    (hξ : ξ (EuclideanSpace.basisFun (Fin 1) ℝ 0) = c) :
    ξ = c • (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ) := by
  ext v
  have hv : v = v 0 • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
    ext i; fin_cases i; simp [EuclideanSpace.basisFun_apply]
  rw [hv, ξ.map_smul, hξ, smul_apply,
    (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ).map_smul, smul_eq_mul, smul_eq_mul]
  simp [EuclideanSpace.proj, EuclideanSpace.basisFun_apply]; ring

private lemma euc1_fromTangentSpace_mfderiv_fst_of_coordQ
    (q : CotangentBundle IEuc1 Euc1 × ℝ) (v : TangentSpace JEuc1 q) {dq : ℝ}
    (hq : mvfderiv JEuc1 (oneJetCoordQ 1 0) q v = dq) :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (extChartAt BEuc1 (TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0) q.1)
        (mfderiv BEuc1 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ))
          (extChartAt BEuc1 (TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0)) q.1
          (TauCeti.Manifold.tangentSpaceProdEquiv q v).1)).1 =
      dq • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  let z₀ : CotangentBundle IEuc1 Euc1 := TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0
  let L : (Euc1 × (Euc1 →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ Euc1 (Euc1 →L[ℝ] ℝ))
  have hL : ⇑(oneJetSlice (oneJetCoordQ 1 0) q.2) = L ∘ extChartAt BEuc1 z₀ := funext fun r ↦ by
    simp only [Function.comp_apply, oneJetSlice_apply, oneJetCoordQ_apply, L,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      TauCeti.CotangentBundle.extChartAt_apply, EuclideanSpace.proj, PiLp.proj_apply]
    rfl
  ext i; fin_cases i
  have hmfQ := mvfderiv_oneJet_prod_apply IEuc1 Euc1 (oneJetCoordQ 1 0) q v
  rw [oneJetZDeriv_oneJetCoordQ_eq_zero, mul_zero, add_zero, hL,
    mvfderiv_comp_apply q.1 L.mdifferentiableAt
      (mdifferentiableAt_extChartAt (mem_eucCotangent_chartAt_source (n := 1) q.1)),
    mvfderiv_eq_fderiv_apply, L.fderiv] at hmfQ
  have hdq : ∀ j : Fin 1, (dq • EuclideanSpace.basisFun (Fin 1) ℝ 0).ofLp j = dq :=
    fun j ↦ by fin_cases j; simp [EuclideanSpace.basisFun_apply]
  rw [hdq, ← hq, hmfQ]
  rfl

private lemma euc1_fromTangentSpace_mfderiv_snd_of_coordP
    (q : CotangentBundle IEuc1 Euc1 × ℝ) (v : TangentSpace JEuc1 q) {dp : ℝ}
    (hp : mvfderiv JEuc1 (oneJetCoordP 1 0) q v = dp) :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (extChartAt BEuc1 (TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0) q.1)
        (mfderiv BEuc1 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ))
          (extChartAt BEuc1 (TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0)) q.1
          (TauCeti.Manifold.tangentSpaceProdEquiv q v).1)).2 =
      dp • (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ) := by
  let z₀ : CotangentBundle IEuc1 Euc1 := TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0
  let L : (Euc1 × (Euc1 →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0)).comp
      (ContinuousLinearMap.snd ℝ Euc1 (Euc1 →L[ℝ] ℝ))
  have hL : ⇑(oneJetSlice (oneJetCoordP 1 0) q.2) = L ∘ extChartAt BEuc1 z₀ := funext fun r ↦ by
    simp only [Function.comp_apply, oneJetSlice_apply, oneJetCoordP_apply, L,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.apply_apply, TauCeti.CotangentBundle.extChartAt_apply,
      TangentBundle.symmL_model_space]
    rfl
  refine euc1_clm_eq_smul_proj _ dp ?_
  have hmfP := mvfderiv_oneJet_prod_apply IEuc1 Euc1 (oneJetCoordP 1 0) q v
  rw [oneJetZDeriv_oneJetCoordP_eq_zero, mul_zero, add_zero, hL,
    mvfderiv_comp_apply q.1 L.mdifferentiableAt
      (mdifferentiableAt_extChartAt (mem_eucCotangent_chartAt_source (n := 1) q.1)),
    mvfderiv_eq_fderiv_apply, L.fderiv] at hmfP
  exact hmfP.symm.trans hp

private lemma euc1_fromTangentSpace_prod_snd_of_coordZ
    (q : CotangentBundle IEuc1 Euc1 × ℝ) (v : TangentSpace JEuc1 q) {dz : ℝ}
    (hz : mvfderiv JEuc1 (oneJetCoordZ IEuc1 Euc1) q v = dz) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2
      (TauCeti.Manifold.tangentSpaceProdEquiv q v).2 = dz := by
  have hmfZ := mvfderiv_oneJet_prod_apply IEuc1 Euc1 (oneJetCoordZ IEuc1 Euc1) q v
  rw [mvfderiv_oneJetSlice_oneJetCoordZ, zero_add, oneJetZDeriv_oneJetCoordZ,
    ContMDiffMap.coe_one, Pi.one_apply, mul_one] at hmfZ
  exact hmfZ.symm.trans hz

private lemma isMIntegralCurve_contactDampedFreeCurve {γ : ℝ} (hγ : 0 < γ) :
    IsMIntegralCurve (contactDampedFreeCurve γ)
      (((liouvilleForm IEuc1 Euc1).contactization).bravettiContactHamiltonianVectorField
        (contactDampedFreeHamiltonian γ)) := by
  intro t
  let V := ((liouvilleForm IEuc1 Euc1).contactization).bravettiContactHamiltonianVectorField
    (contactDampedFreeHamiltonian γ)
  let c := contactDampedFreeCurve γ
  let z₀ : CotangentBundle IEuc1 Euc1 := TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0
  let Φ := extChartAt BEuc1 z₀
  have htriv : (c t).1 ∈ Φ.source := by
    rw [extChartAt_source]; exact mem_eucCotangent_chartAt_source (n := 1) (c t).1
  have hrange : range BEuc1 = Set.univ := ModelWithCorners.range_eq_univ BEuc1
  let c₁ : ℝ → CotangentBundle IEuc1 Euc1 := fun s ↦ (c s).1
  let c₂ : ℝ → ℝ := fun s ↦ (c s).2
  have hc₁_chart : Φ ∘ c₁ = fun s : ℝ ↦
      (((1 - Real.exp (-γ * s)) / γ) • EuclideanSpace.basisFun (Fin 1) ℝ 0,
        Real.exp (-γ * s) • (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ)) := by
    funext s; rw [Function.comp_apply, TauCeti.CotangentBundle.extChartAt_apply]
    refine Prod.ext rfl (ContinuousLinearMap.ext fun v ↦ ?_)
    change (Real.exp (-γ * s) • oneJetDualCovector _ 0)
      ((trivializationAt Euc1 (TangentSpace IEuc1) 0).symmL ℝ _ v) =
      Real.exp (-γ * s) * v.ofLp 0
    rw [TangentBundle.symmL_model_space, smul_apply, oneJetDualCovector_apply, smul_eq_mul]; rfl
  have hexp := hasDerivAt_exp_neg_mul γ t
  have hc₁_dchart : HasFDerivAt (Φ ∘ c₁)
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (Real.exp (-γ * t) • EuclideanSpace.basisFun (Fin 1) ℝ 0,
          (-γ * Real.exp (-γ * t)) • (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ))) t := by
    have hq : HasDerivAt
        (fun s : ℝ ↦ ((1 - Real.exp (-γ * s)) / γ) • EuclideanSpace.basisFun (Fin 1) ℝ 0)
        (Real.exp (-γ * t) • EuclideanSpace.basisFun (Fin 1) ℝ 0) t :=
      (((hexp.const_sub (1 : ℝ)).div_const γ).congr_deriv
        (by field_simp [hγ.ne'])).smul_const (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    have hp : HasDerivAt (fun s : ℝ ↦ Real.exp (-γ * s) • (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ))
        ((-γ * Real.exp (-γ * t)) • (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ)) t :=
      hexp.smul_const (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ)
    rw [hc₁_chart]
    exact (hq.hasFDerivAt.prodMk hp.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext_ring rfl)
  have hrates := contactDampedFree_coordRates γ (c t)
  have hq0 : mvfderiv JEuc1 (oneJetCoordQ 1 0) (c t) (V (c t)) = Real.exp (-γ * t) := by
    have h := hrates.1; rw [contactDampedFreeCurve_coordP] at h; exact h
  have hp0 : mvfderiv JEuc1 (oneJetCoordP 1 0) (c t) (V (c t)) = -γ * Real.exp (-γ * t) := by
    have h := hrates.2.1; rw [contactDampedFreeCurve_coordP] at h; exact h
  have hz0 : mvfderiv JEuc1 (oneJetCoordZ IEuc1 Euc1) (c t) (V (c t)) =
      (-Real.exp (-γ * t) + 2 * Real.exp (-2 * γ * t)) / 2 := by
    have h := hrates.2.2; rw [contactDampedFreeCurve_coordP] at h; refine h.trans ?_
    change (Real.exp (-γ * t)) ^ 2 / 2 -
      γ * ((Real.exp (-γ * t) - Real.exp (-2 * γ * t)) / (2 * γ)) = _
    rw [show (Real.exp (-γ * t)) ^ 2 = Real.exp (-2 * γ * t) by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
    field_simp [hγ.ne']; ring
  have hsplit1 : NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ (c t).1)
      (mfderiv BEuc1 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) Φ (c t).1
        (TauCeti.Manifold.tangentSpaceProdEquiv (c t) (V (c t))).1) =
      (Real.exp (-γ * t) • EuclideanSpace.basisFun (Fin 1) ℝ 0,
        (-γ * Real.exp (-γ * t)) • (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ)) :=
    Prod.ext (euc1_fromTangentSpace_mfderiv_fst_of_coordQ (c t) (V (c t)) hq0)
      (euc1_fromTangentSpace_mfderiv_snd_of_coordP (c t) (V (c t)) hp0)
  have hsplit2 := euc1_fromTangentSpace_prod_snd_of_coordZ (c t) (V (c t)) hz0
  have hc₁_m : HasMFDerivAt 𝓘(ℝ) BEuc1 c₁ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (TauCeti.Manifold.tangentSpaceProdEquiv (c t) (V (c t))).1) := by
    have hΦsymm : MDifferentiableAt 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) BEuc1 Φ.symm (Φ (c t).1) := by
      have hW := mdifferentiableWithinAt_extChartAt_symm (I := BEuc1) (Φ.map_source htriv)
      rwa [hrange, mdifferentiableWithinAt_univ] at hW
    have hcomp_m := HasMFDerivAt.comp t hΦsymm.hasMFDerivAt hc₁_dchart.hasMFDerivAt
    have hc₁_eq : Φ.symm ∘ (Φ ∘ c₁) = c₁ := funext fun s ↦ Φ.left_inv (by
      rw [extChartAt_source]; exact mem_eucCotangent_chartAt_source (n := 1) (c s).1)
    rw [hc₁_eq] at hcomp_m
    have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := BEuc1) htriv
    rw [hrange, mfderivWithin_univ] at hcomp
    have happ := congrArg (· (TauCeti.Manifold.tangentSpaceProdEquiv (c t) (V (c t))).1) hcomp
    change (mfderiv 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) BEuc1 Φ.symm (Φ (c t).1))
        ((mfderiv BEuc1 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) Φ (c t).1)
          (TauCeti.Manifold.tangentSpaceProdEquiv (c t) (V (c t))).1) =
      (TauCeti.Manifold.tangentSpaceProdEquiv (c t) (V (c t))).1 at happ
    let u : TangentSpace 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) (Φ (c t).1) :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ (c t).1)).symm
        (Real.exp (-γ * t) • EuclideanSpace.basisFun (Fin 1) ℝ 0,
          (-γ * Real.exp (-γ * t)) • (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ))
    have hV1' : u = (mfderiv BEuc1 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) Φ (c t).1)
        (TauCeti.Manifold.tangentSpaceProdEquiv (c t) (V (c t))).1 :=
      (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ (c t).1)).symm hsplit1.symm).trans
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ (c t).1)).symm_apply_apply _)
    have hLw := (congrArg (mfderiv 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) BEuc1 Φ.symm (Φ (c t).1))
      hV1').trans happ
    refine hcomp_m.congr_mfderiv (ContinuousLinearMap.ext fun x ↦ ?_)
    let r : ℝ := x
    change (mfderiv 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) BEuc1 Φ.symm (Φ (c t).1)) (r • u) = r • _
    rw [ContinuousLinearMap.map_smul, hLw]
  have hc₂_m : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) c₂ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (TauCeti.Manifold.tangentSpaceProdEquiv (c t) (V (c t))).2) := by
    have hd2 : HasDerivAt c₂ ((-Real.exp (-γ * t) + 2 * Real.exp (-2 * γ * t)) / 2) t := by
      have hexp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * γ * s))
          (-2 * γ * Real.exp (-2 * γ * t)) t := by
        simpa [mul_assoc] using hasDerivAt_exp_neg_mul (2 * γ) t
      refine ((hexp.sub hexp2).div_const (2 * γ)).congr_deriv ?_; field_simp [hγ.ne']; ring
    have hfd := hd2.hasFDerivAt.hasMFDerivAt; rw [← hsplit2] at hfd; exact hfd
  refine (hc₁_m.prodMk hc₂_m).congr_mfderiv (ContinuousLinearMap.ext fun x ↦ ?_)
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]; rfl

private lemma contMDiff_contactDampedKerPerturbation :
    ContMDiff JEuc1 (JEuc1).tangent ∞
      (fun q ↦ (⟨q, contactDampedKerPerturbation q⟩ :
        TangentBundle JEuc1 (CotangentBundle IEuc1 Euc1 × ℝ))) := by
  let α₀ : SmoothForm IEuc1 Euc1 ℝ 1 := SmoothForm.const
    (ContinuousAlternatingMap.ofSubsingleton ℝ Euc1 ℝ 0 (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ))
  have hs : ContMDiff BEuc1 BEuc1 ∞
      (fun p : CotangentBundle IEuc1 Euc1 ↦
        (TotalSpace.mk' (Euc1 →L[ℝ] ℝ) p.proj (oneJetDualCovector p.proj 0) :
          CotangentBundle IEuc1 Euc1)) := by
    refine ((SmoothForm.degreeOneEquiv α₀).contMDiff.comp
      (contMDiff_proj (F := Euc1 →L[ℝ] ℝ) (fun x : Euc1 ↦ TangentSpace IEuc1 x →L[ℝ] ℝ))).congr
      fun p ↦ TauCeti.CotangentBundle.ext rfl fun v ↦ ?_
    simp [α₀, oneJetDualCovector_apply]
  exact TauCeti.Manifold.contMDiff_prodVectorField
    (PaperLib.Metriplectic.contMDiff_verticalLift_section (IB := IEuc1) hs)
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)))

private lemma contactDampedKerPerturbation_ne_zero (q : CotangentBundle IEuc1 Euc1 × ℝ) :
    contactDampedKerPerturbation q ≠ 0 := by
  intro h0
  have h1 := congrArg (fun v ↦ (TauCeti.Manifold.tangentSpaceProdEquiv q v).1) h0
  rw [contactDampedKerPerturbation, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
    map_zero, Prod.fst_zero] at h1
  have h2 := congrArg (fun u : Euc1 × (Euc1 →L[ℝ] ℝ) ↦ u.2
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1.proj).symm
      (EuclideanSpace.basisFun (Fin 1) ℝ 0))) h1
  rw [TauCeti.CotangentBundle.verticalLift_eq_prod IEuc1 Euc1 q.1
    (oneJetDualCovector q.1.proj 0)] at h2
  change (oneJetDualCovector q.1.proj 0)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1.proj).symm
      (EuclideanSpace.basisFun (Fin 1) ℝ 0)) = 0 at h2
  rw [oneJetDualCovector_apply, ContinuousLinearEquiv.apply_symm_apply] at h2
  simp [EuclideanSpace.basisFun_apply] at h2

private lemma contactDampedKerPerturbation_mem_ker (q : CotangentBundle IEuc1 Euc1 × ℝ) :
    contactDampedKerPerturbation q ∈
      ((liouvilleForm IEuc1 Euc1).contactization).kerDistribution q := by
  rw [SmoothForm.mem_kerDistribution_contactization]; dsimp [contactDampedKerPerturbation]
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]; simp only [Pi.zero_apply, map_zero]
  exact (TauCeti.CotangentBundle.liouvilleForm_verticalLift IEuc1 Euc1 q.1
    (oneJetDualCovector q.1.proj 0)).symm

private lemma contactDampedFree_cartan_witnesses (γ : ℝ) :
    let η := (liouvilleForm IEuc1 Euc1).contactization
    let H := contactDampedFreeHamiltonian γ
    let X_H := η.bravettiContactHamiltonianVectorField H
    let Y := contactDampedKerPerturbation
    (∀ q v, mextDeriv η.1 q ![X_H q + Y q, v] -
      mlieDerivForm (fun y ↦ X_H y + Y y) η.1 q ![v] = mvfderiv JEuc1 H q v) ∧
    (∀ q, η.1 q ![X_H q + η.reebVectorField q] ≠ -H q) ∧
    (∀ q v, mextDeriv η.1 q ![X_H q + η.reebVectorField q, v] -
      mlieDerivForm (fun y ↦ X_H y + η.reebVectorField y) η.1 q ![v] =
        mvfderiv JEuc1 H q v) := by
  let η := (liouvilleForm IEuc1 Euc1).contactization
  let H := contactDampedFreeHamiltonian γ
  let X_H := η.bravettiContactHamiltonianVectorField H
  have hcf : η.IsContactForm := TauCeti.CotangentBundle.isContactForm_contactization_liouvilleForm
  have hX_smooth : ContMDiff JEuc1 (JEuc1).tangent ∞
      (fun q ↦ (⟨q, X_H q⟩ : TangentBundle JEuc1 (CotangentBundle IEuc1 Euc1 × ℝ))) :=
    hcf.contMDiff_bravettiContactHamiltonianVectorField le_rfl H.contMDiff
  refine ⟨fun q v ↦ ?_, fun q ↦ ?_, fun q v ↦ ?_⟩
  · rw [SmoothForm.mextDeriv_sub_mlieDerivForm_add_of_mem_kerDistribution η
      (hX_smooth.mdifferentiable (by simp) q)
      (contMDiff_contactDampedKerPerturbation.mdifferentiable (by simp) q)
      contactDampedKerPerturbation_mem_ker v]
    exact SmoothForm.mextDeriv_sub_mlieDerivForm_eq_mvfderiv_of_const_add η 0
      (hX_smooth.mdifferentiable (by simp) q) (H.contMDiff.mdifferentiableAt (by simp))
      (fun y ↦ by rw [hcf.apply_bravettiContactHamiltonianVectorField]; ring) v
  · rw [SmoothForm.apply_add_vec, hcf.apply_bravettiContactHamiltonianVectorField,
      hcf.apply_reebVectorField]; linarith
  · exact SmoothForm.mextDeriv_sub_mlieDerivForm_eq_mvfderiv_of_const_add η 1
      (SmoothForm.mdifferentiableAt_add_vectorField hX_smooth hcf.contMDiff_reebVectorField)
      (H.contMDiff.mdifferentiableAt (by simp))
      (fun y ↦ by rw [SmoothForm.apply_add_vec, hcf.apply_bravettiContactHamiltonianVectorField,
        hcf.apply_reebVectorField]; ring) v

/-- **Concrete contact damped free-particle witness and Cartan-collapse counterexample** on
`J¹(EuclideanSpace ℝ (Fin 1))` with `H(q, p, z) = ‖p‖² / 2 + γ * z` (`γ > 0`). -/
theorem exists_nontrivial_contactDampedFreeWitness {γ : ℝ} (hγ : 0 < γ) :
    let η := (liouvilleForm IEuc1 Euc1).contactization
    ∃ (H : C^∞⟮JEuc1, CotangentBundle IEuc1 Euc1 × ℝ; ℝ⟯)
      (c : ℝ → CotangentBundle IEuc1 Euc1 × ℝ)
      (Y : (q : CotangentBundle IEuc1 Euc1 × ℝ) → TangentSpace JEuc1 q),
      let X_H := η.bravettiContactHamiltonianVectorField H
      (∀ q, H q = ‖q.1.2‖ ^ 2 / 2 + γ * q.2) ∧
      X_H ≠ 0 ∧
      IsMIntegralCurve c X_H ∧
      H (c 0) ≠ 0 ∧
      (∀ t : ℝ, H (c t) = H (c 0) * Real.exp (-γ * t)) ∧
      ContMDiff JEuc1 (JEuc1).tangent ∞
        (fun q ↦ (⟨q, Y q⟩ : TangentBundle JEuc1 (CotangentBundle IEuc1 Euc1 × ℝ))) ∧
      Y ≠ 0 ∧
      (∀ q, Y q ∈ η.kerDistribution q) ∧
      (fun q ↦ X_H q + Y q) ≠ X_H ∧
      ¬ η.IsBravettiContactHamiltonianVectorField H (fun q ↦ X_H q + Y q) ∧
      (∀ q v, mextDeriv η.1 q ![X_H q + Y q, v] -
        mlieDerivForm (fun y ↦ X_H y + Y y) η.1 q ![v] = mvfderiv JEuc1 H q v) ∧
      (∀ q, η.1 q ![X_H q + η.reebVectorField q] ≠ -H q) ∧
      (∀ q v, mextDeriv η.1 q ![X_H q + η.reebVectorField q, v] -
        mlieDerivForm (fun y ↦ X_H y + η.reebVectorField y) η.1 q ![v] =
          mvfderiv JEuc1 H q v) := by
  let η := (liouvilleForm IEuc1 Euc1).contactization
  let H := contactDampedFreeHamiltonian γ
  let c := contactDampedFreeCurve γ
  let Y := contactDampedKerPerturbation
  let X_H := η.bravettiContactHamiltonianVectorField H
  have hcf : η.IsContactForm := TauCeti.CotangentBundle.isContactForm_contactization_liouvilleForm
  have hγ_int : IsMIntegralCurve c X_H := isMIntegralCurve_contactDampedFreeCurve hγ
  have hH0_ne : H (c 0) ≠ 0 := by
    have hH0 : H (c 0) = 1 / 2 := by
      rw [contactDampedFreeHamiltonian_apply_coord, contactDampedFreeCurve_coordP]
      simp [c, contactDampedFreeCurve]
    rw [hH0]; norm_num
  have hX_ne : X_H ≠ 0 := by
    intro h0; have hq0 := (contactDampedFree_coordRates γ (c 0)).1
    change mvfderiv JEuc1 (oneJetCoordQ 1 0) (c 0) (X_H (c 0)) = _ at hq0
    rw [h0, Pi.zero_apply, map_zero, contactDampedFreeCurve_coordP] at hq0
    simp only [mul_zero, Real.exp_zero] at hq0; exact zero_ne_one hq0
  have hXY_ne : (fun q ↦ X_H q + Y q) ≠ X_H := fun h0 ↦
    contactDampedKerPerturbation_ne_zero (c 0)
      (add_left_cancel ((congrFun h0 (c 0)).trans (add_zero (X_H (c 0))).symm))
  have hcart := contactDampedFree_cartan_witnesses γ
  exact ⟨H, c, Y, contactDampedFreeHamiltonian_apply γ, hX_ne, hγ_int, hH0_ne,
    (fun t ↦ by
      simpa using (hcf.isBravettiContactHamiltonianVectorField_contactHamiltonianVectorField
        H).comp_eq_exp_mul_of_isMIntegralCurve hγ_int
        (fun s ↦ H.contMDiff.mdifferentiableAt (by simp))
        (fun s ↦ by rw [PaperLib.Metriplectic.reebVectorField_contactization_liouvilleForm,
          ← oneJetZDeriv_apply_apply, oneJetZDeriv_contactDampedFreeHamiltonian]) 0 t),
    contMDiff_contactDampedKerPerturbation,
    fun h0 ↦ contactDampedKerPerturbation_ne_zero (c 0) (congrFun h0 (c 0)),
    contactDampedKerPerturbation_mem_ker, hXY_ne,
    fun hbrav ↦ hXY_ne ((hcf.isBravettiContactHamiltonianVectorField_iff_eq H _).1 hbrav),
    hcart.1, hcart.2.1, hcart.2.2⟩

private lemma exp_add_exp_neg_sub_two_gt_sq {γ : ℝ} (hγ : 0 < γ) :
    γ ^ 2 < Real.exp γ + Real.exp (-γ) - 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.exp t + Real.exp (-t) - 2 - t ^ 2
  let f' : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  let f'' : ℝ → ℝ := fun t ↦ Real.exp t + Real.exp (-t) - 2
  have hf''_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < f'' t := fun t ht ↦ by
    have h1 : 1 < Real.exp (t / 2) := Real.one_lt_exp_iff.mpr (half_pos ht)
    have h2 : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos ht))
    have he1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
    have hsq : f'' t = (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := by
      dsimp [f'']; rw [sub_sq, sq, sq, he1, he2, mul_assoc, he3, mul_one]; abel
    rw [hsq]; exact sq_pos_of_pos (sub_pos.mpr (h2.trans h1))
  have hf'_deriv : ∀ t ∈ Icc (0 : ℝ) γ, HasDerivAt f' (f'' t) t := fun t _ ↦ by
    refine (((Real.hasDerivAt_exp t).sub (by simpa using (hasDerivAt_neg t).exp)).sub
      (by simpa using (hasDerivAt_id' t).const_mul (2 : ℝ))).congr_deriv ?_; dsimp [f'']; ring
  have hf'_mono : StrictMonoOn f' (Icc 0 γ) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 γ)
      (fun t ht ↦ (hf'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hf'_deriv t (Ioo_subset_Icc_self ht)).deriv]
        exact hf''_pos t ht.1)
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) γ, HasDerivAt f (f' t) t := fun t _ ↦ by
    refine ((((Real.hasDerivAt_exp t).add (by simpa using (hasDerivAt_neg t).exp)).sub_const 2).sub
      (by simpa using hasDerivAt_pow 2 t)).congr_deriv ?_; dsimp [f']; ring
  have hf_mono : StrictMonoOn f (Icc 0 γ) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 γ)
      (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hf_deriv t (Ioo_subset_Icc_self ht)).deriv]
        have h0 := hf'_mono (left_mem_Icc.2 hγ.le) (Ioo_subset_Icc_self ht) ht.1
        rwa [(show f' 0 = 0 by simp [f'])] at h0)
  have h0 := hf_mono (left_mem_Icc.2 hγ.le) (right_mem_Icc.2 hγ.le) hγ
  rw [(show f 0 = 0 by simp [f]; norm_num)] at h0; exact sub_pos.mp h0

private lemma integral_exp_mul_zero_one (a : ℝ) (ha : a ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.exp (a * t) = (Real.exp a - 1) / a := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.exp (a * s) / a) (Real.exp (a * t)) t := fun t _ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
      simpa [mul_comm] using (by simpa using (hasDerivAt_id' t).const_mul a :
        HasDerivAt (fun s : ℝ ↦ a * s) a t).exp
    refine (hexp.div_const a).congr_deriv ?_; field_simp [ha]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp only [mul_one, mul_zero, Real.exp_zero]; ring

/-- **Damped free-particle Herglotz variational witness** on `EuclideanSpace ℝ (Fin 1)` and
`[0, 1]`, sharing the base trajectory `q(t) = ((1 - e^{-γ t})/γ) e_0` and action coordinate
`z(t) = (e^{-γ t} - e^{-2 γ t})/(2 γ)` with `contactDampedFreeCurve γ`. -/
theorem exists_herglotz_damped_free_witness {γ : ℝ} (hγ : 0 < γ) :
    ∃ (L : ℝ × Euc1 × Euc1 → ℝ) (Gq Gv : ℝ × Euc1 × Euc1 → Euc1)
      (q w : ℝ → Euc1) (z : ℝ → ℝ),
      (∀ p, L p = Real.exp (γ * p.1) * ((1 / 2 : ℝ) * ‖p.2.2‖ ^ 2)) ∧
      Continuous L ∧ Continuous Gq ∧ Continuous Gv ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x v : Euc1, HasFDerivAt (fun p : Euc1 × Euc1 ↦ L (t, p.1, p.2))
        ((innerSL ℝ (Gq (t, x, v))).coprod (innerSL ℝ (Gv (t, x, v)))) (x, v)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ConvexOn ℝ univ (fun p : Euc1 × Euc1 ↦ L (t, p.1, p.2))) ∧
      ContDiffOn ℝ 1 q (Icc 0 1) ∧ ContDiffOn ℝ 1 z (Icc 0 1) ∧ ContDiffOn ℝ 1 w (Icc 0 1) ∧
      q 0 = 0 ∧ z 0 = 0 ∧ w 0 = 0 ∧ w 1 = q 1 ∧
      (∀ t : ℝ, (contactDampedFreeCurve γ t).1.proj = q t ∧
        (contactDampedFreeCurve γ t).2 = z t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        derivWithin z (Icc 0 1) t = (1 / 2 : ℝ) * ‖derivWithin q (Icc 0 1) t‖ ^ 2 - γ * z t) ∧
      0 < TauCeti.intervalAction L q 0 1 ∧
      (∀ η : ℝ → Euc1, ContDiffOn ℝ 1 η (Icc 0 1) → η 0 = 0 → η 1 = 0 →
        TauCeti.firstVariation Gq Gv q η 0 1 = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        derivWithin (fun s ↦ Gv (s, q s, derivWithin q (Icc 0 1) s)) (Icc 0 1) t =
          Gq (t, q t, derivWithin q (Icc 0 1) t)) ∧
      (∀ u : ℝ → Euc1, ContDiffOn ℝ 1 u (Icc 0 1) → u 0 = q 0 → u 1 = q 1 →
        TauCeti.intervalAction L q 0 1 ≤ TauCeti.intervalAction L u 0 1) ∧
      TauCeti.intervalAction L q 0 1 < TauCeti.intervalAction L w 0 1 ∧
      (∃ η : ℝ → Euc1, ContDiffOn ℝ 1 η (Icc 0 1) ∧ η 0 = 0 ∧ η 1 = 0 ∧
        TauCeti.firstVariation Gq Gv w η 0 1 ≠ 0) := by
  let e₀ : Euc1 := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.basisFun_apply]
  let L : ℝ × Euc1 × Euc1 → ℝ := fun p ↦ Real.exp (γ * p.1) * ((1 / 2 : ℝ) * ‖p.2.2‖ ^ 2)
  let Gq : ℝ × Euc1 × Euc1 → Euc1 := fun _ ↦ 0
  let Gv : ℝ × Euc1 × Euc1 → Euc1 := fun p ↦ Real.exp (γ * p.1) • p.2.2
  let q : ℝ → Euc1 := fun t ↦ ((1 - Real.exp (-γ * t)) / γ) • e₀
  let w : ℝ → Euc1 := fun t ↦ (t * ((1 - Real.exp (-γ)) / γ)) • e₀
  let z : ℝ → ℝ := fun t ↦ (Real.exp (-γ * t) - Real.exp (-2 * γ * t)) / (2 * γ)
  have hL_cont : Continuous L := (Real.continuous_exp.comp
    (continuous_const.mul continuous_fst)).mul
      (continuous_const.mul (continuous_snd.snd.norm.pow 2))
  have hGv_cont : Continuous Gv :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul continuous_snd.snd
  have hL_fderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x v : Euc1,
      HasFDerivAt (fun p : Euc1 × Euc1 ↦ L (t, p.1, p.2))
        ((innerSL ℝ (Gq (t, x, v))).coprod (innerSL ℝ (Gv (t, x, v)))) (x, v) := fun t _ x v ↦ by
    refine ((((hasStrictFDerivAt_norm_sq (snd ℝ Euc1 Euc1 (x, v))).hasFDerivAt.comp (x, v)
      (snd ℝ Euc1 Euc1).hasFDerivAt).const_mul (1 / 2 : ℝ)).const_mul
        (Real.exp (γ * t))).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp only [Gq, Gv, coprod_apply, innerSL_apply_apply, inner_zero_left, zero_add, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', real_inner_smul_left,
      smul_eq_mul]; ring
  have hconv : ∀ t ∈ Icc (0 : ℝ) 1, ConvexOn ℝ univ (fun p : Euc1 × Euc1 ↦ L (t, p.1, p.2)) :=
    fun t _ ↦ ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ by
      simp only [L, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (a • p₁.2) (b • p₂.2)).trans_eq
        (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])) 2
      have hquad : (a * ‖p₁.2‖ + b * ‖p₂.2‖) ^ 2 ≤ a * ‖p₁.2‖ ^ 2 + b * ‖p₂.2‖ ^ 2 := by
        have h1 : (a * ‖p₁.2‖ + b * ‖p₂.2‖) ^ 2 ≤ (a + b) * (a * ‖p₁.2‖ ^ 2 + b * ‖p₂.2‖ ^ 2) := by
          nlinarith [sq_nonneg (‖p₁.2‖ - ‖p₂.2‖), mul_nonneg ha hb]
        rwa [hab, one_mul] at h1
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsq.trans hquad)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)) (Real.exp_pos (γ * t)).le).trans_eq (by ring)⟩
  have hq_cd : ContDiff ℝ 1 q := (((contDiff_const.sub (Real.contDiff_exp.comp
    (contDiff_const.mul contDiff_id))).div_const γ)).smul contDiff_const
  have hz_cd : ContDiff ℝ 1 z := ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).div_const (2 * γ)
  have hw_cd : ContDiff ℝ 1 w := (contDiff_id.mul contDiff_const).smul contDiff_const
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hq' : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin q (Icc 0 1) t = Real.exp (-γ * t) • e₀ := fun t ht ↦
    ((((hasDerivAt_exp_neg_mul γ t).const_sub (1 : ℝ)).div_const γ).congr_deriv
      (by field_simp [hγ.ne'])).smul_const e₀ |>.hasDerivWithinAt.derivWithin (hu t ht)
  have hw' : ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin w (Icc 0 1) t = ((1 - Real.exp (-γ)) / γ) • e₀ := fun t ht ↦
    ((by simpa using (hasDerivAt_id' t).mul_const ((1 - Real.exp (-γ)) / γ) :
      HasDerivAt (fun s : ℝ ↦ s * ((1 - Real.exp (-γ)) / γ)) _ t).smul_const e₀
      ).hasDerivWithinAt.derivWithin (hu t ht)
  have hz_ode : ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin z (Icc 0 1) t = (1 / 2 : ℝ) * ‖derivWithin q (Icc 0 1) t‖ ^ 2 - γ * z t :=
    fun t ht ↦ by
      have hexp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * γ * s))
          (-2 * γ * Real.exp (-2 * γ * t)) t := by
        simpa [mul_assoc] using hasDerivAt_exp_neg_mul (2 * γ) t
      have hzd : HasDerivAt z ((-Real.exp (-γ * t) + 2 * Real.exp (-2 * γ * t)) / 2) t :=
        (((hasDerivAt_exp_neg_mul γ t).sub hexp2).div_const (2 * γ)).congr_deriv
          (by field_simp [hγ.ne']; ring)
      rw [hzd.hasDerivWithinAt.derivWithin (hu t ht), hq' t ht, norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg (Real.exp_pos _).le,
        show (Real.exp (-γ * t)) ^ 2 = Real.exp (-2 * γ * t) by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
      dsimp [z]; field_simp [hγ.ne']; ring
  have hstat_q : ∀ η : ℝ → Euc1, ContDiffOn ℝ 1 η (Icc 0 1) → η 0 = 0 → η 1 = 0 →
      TauCeti.firstVariation Gq Gv q η 0 1 = 0 := fun η hη hη0 hη1 ↦ by
    have hcongr : TauCeti.firstVariation Gq Gv q η 0 1 =
        ∫ t in (0 : ℝ)..1, ⟪e₀, derivWithin η (Icc 0 1) t⟫_ℝ := by
      rw [TauCeti.firstVariation_def]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      have hGv : Gv (t, q t, derivWithin q (Icc 0 1) t) = e₀ := by
        rw [hq' t ht]; dsimp [Gv]; rw [smul_smul, ← Real.exp_add]
        rw [show γ * t + -γ * t = 0 by ring, Real.exp_zero, one_smul]
      simp [Gq, hGv]
    rw [hcongr]
    exact (TauCeti.du_bois_reymond_exists_const_iff (f := fun _ ↦ e₀) zero_lt_one
      continuousOn_const).2 ⟨e₀, fun _ _ ↦ rfl⟩ η hη hη0 hη1
  have hact_q : TauCeti.intervalAction L q 0 1 = (1 - Real.exp (-γ)) / (2 * γ) := by
    have hcongr : TauCeti.intervalAction L q 0 1 =
        ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * Real.exp (-γ * t) := by
      rw [TauCeti.intervalAction_def]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht; rw [hq' t ht]; dsimp [L]
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le, sq]
      calc Real.exp (γ * t) * (1 / 2 * (Real.exp (-γ * t) * Real.exp (-γ * t)))
          = (1 / 2 : ℝ) * (Real.exp (γ * t) * Real.exp (-γ * t)) * Real.exp (-γ * t) := by ring
        _ = 1 / 2 * Real.exp (-γ * t) := by rw [← Real.exp_add]; simp
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_exp_mul_zero_one (-γ) (neg_ne_zero.mpr hγ.ne')]; field_simp [hγ.ne']; ring
  have hact_w : TauCeti.intervalAction L w 0 1 =
      (Real.exp γ - 1) * (1 - Real.exp (-γ)) ^ 2 / (2 * γ ^ 3) := by
    let c := (1 - Real.exp (-γ)) / γ
    have hcongr : TauCeti.intervalAction L w 0 1 =
        ∫ t in (0 : ℝ)..1, ((1 / 2 : ℝ) * c ^ 2) * Real.exp (γ * t) := by
      rw [TauCeti.intervalAction_def]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht; rw [hw' t ht]; dsimp [L, c]
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_exp_mul_zero_one γ hγ.ne']
    dsimp [c]; field_simp [hγ.ne']
  have hpos_sub : 0 < 1 - Real.exp (-γ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  have hact_lt : TauCeti.intervalAction L q 0 1 < TauCeti.intervalAction L w 0 1 := by
    rw [hact_q, hact_w, ← sub_pos]
    have h1 : (Real.exp γ - 1) * (1 - Real.exp (-γ)) = Real.exp γ + Real.exp (-γ) - 2 := by
      have hexp1 : Real.exp γ * Real.exp (-γ) = 1 := by rw [← Real.exp_add]; simp
      linear_combination -hexp1
    have hdiff : (Real.exp γ - 1) * (1 - Real.exp (-γ)) ^ 2 / (2 * γ ^ 3) -
        (1 - Real.exp (-γ)) / (2 * γ) =
        ((1 - Real.exp (-γ)) / (2 * γ ^ 3)) * (Real.exp γ + Real.exp (-γ) - 2 - γ ^ 2) := by
      rw [sq, ← mul_assoc, h1]; field_simp [hγ.ne']
    rw [hdiff]; exact mul_pos (div_pos hpos_sub (mul_pos two_pos (pow_pos hγ 3)))
      (sub_pos.mpr (exp_add_exp_neg_sub_two_gt_sq hγ))
  have hw_nonstat : ∃ η : ℝ → Euc1, ContDiffOn ℝ 1 η (Icc 0 1) ∧ η 0 = 0 ∧ η 1 = 0 ∧
      TauCeti.firstVariation Gq Gv w η 0 1 ≠ 0 := by
    by_contra! hall
    obtain ⟨c₀, hc₀⟩ := TauCeti.exists_eq_add_integral_of_firstVariation_eq_zero zero_lt_one
      continuous_const hGv_cont hw_cd.contDiffOn hall
    have hc0 : Gv (0, w 0, derivWithin w (Icc 0 1) 0) = c₀ := by
      simpa [Gq] using hc₀ 0 (left_mem_Icc.2 zero_le_one)
    have hc1 : Gv (1, w 1, derivWithin w (Icc 0 1) 1) = c₀ := by
      simpa [Gq] using hc₀ 1 (right_mem_Icc.2 zero_le_one)
    rw [hw' 0 (left_mem_Icc.2 zero_le_one)] at hc0; rw [hw' 1 (right_mem_Icc.2 zero_le_one)] at hc1
    have hinner := congrArg (fun v : Euc1 ↦ ⟪e₀, v⟫_ℝ) (hc1.trans hc0.symm)
    dsimp [Gv] at hinner
    rw [inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, he₀_norm] at hinner
    simp only [mul_zero, Real.exp_zero, mul_one, one_pow] at hinner
    exact (Real.one_lt_exp_iff.mpr hγ).ne' (mul_right_cancel₀ (div_pos hpos_sub hγ).ne' hinner)
  exact ⟨L, Gq, Gv, q, w, z, fun _ ↦ rfl, hL_cont, continuous_const, hGv_cont, hL_fderiv,
    hconv, hq_cd.contDiffOn, hz_cd.contDiffOn, hw_cd.contDiffOn, by simp [q], by simp [z],
    by simp [w], by simp [w, q], fun t ↦ ⟨rfl, rfl⟩, hz_ode,
    hact_q ▸ div_pos hpos_sub (mul_pos two_pos hγ), hstat_q,
    (TauCeti.contDiffOn_momentum_and_eulerLagrange zero_lt_one continuous_const
      hGv_cont hq_cd.contDiffOn hstat_q).2,
    fun u hu hu0 hu1 ↦ TauCeti.intervalAction_le_of_convexOn zero_lt_one continuous_const
      hGv_cont hL_fderiv hconv hq_cd.contDiffOn
      (TauCeti.intervalIntegrable_lagrangian_of_continuous zero_lt_one hL_cont hq_cd.contDiffOn)
      hstat_q hu hu0 hu1, hact_lt, hw_nonstat⟩

end ContactHerglotzWitnesses

end EuclideanSpace
