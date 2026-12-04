/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
public import TauCeti.Geometry.Contact.Gray
public import TauCeti.Geometry.Contact.Hamiltonian
public import TauCeti.Geometry.Contact.Isotropic
public import TauCeti.Geometry.Contact.Symplectization.Lift
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Geometry.Contact.Rescale
import TauCeti.Geometry.Contact.Sphere
import TauCeti.Geometry.Contact.Symplectization.Hamiltonian
import TauCeti.Geometry.Contact.Volume
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Symplectic.CompatibleMetric

/-!
# Contact `1`-Forms, Reeb Dynamics, Contact Fields, Legendrians, and Gray Stability

This module develops the foundational differential-form, vector-field, symplectization, and
Legendrian theory of contact `1`-forms on finite-dimensional smooth manifolds under standard Lean
axioms: the top-form volume criterion `α ∧ (dα)^n ≠ 0` and conformal invariance, existence and
uniqueness of the Reeb vector field, the linear isomorphism between infinitesimal contact vector
fields and contact Hamiltonians, the Moser–Gray deformation equation and global Gray stability with
Legendrian transport, symplecticity and Liouville geometry of the exact symplectization, and
canonical witnesses on Darboux space and odd-dimensional unit spheres.

## Main definitions

- `PaperLib.LowDimTopology.Contact.IsContactOneForm`: top-form contact condition `α ∧ (dα)^n ≠ 0`
  on a `(2n + 1)`-dimensional smooth manifold.
- `PaperLib.LowDimTopology.Contact.IsInfinitesimalContactField`,
  `PaperLib.LowDimTopology.Contact.contactVectorFieldSubmodule`,
  `PaperLib.LowDimTopology.Contact.contactVectorFieldEquivHamiltonian`: infinitesimal contact vector
  fields `L_X α = g α`, their real vector subspace, and the linear isomorphism to `C^∞⟮I, M; ℝ⟯`.
- `PaperLib.LowDimTopology.Contact.timeSliceOneForm`: time-`t` slice `ι_t^* α` of a `1`-parameter
  family of `1`-forms on `ℝ × M`.
- `PaperLib.LowDimTopology.Contact.darbouxContactForm`,
  `PaperLib.LowDimTopology.Contact.darbouxLegendrianPlane`: standard Darboux contact form
  `dz - ∑ y_i dx_i` on `ℝ^{2n+1}` and the canonical Legendrian `n`-plane `q ↦ (q, 0, 0)`.
- `PaperLib.LowDimTopology.Contact.complexSphereLiouvilleContactForm`,
  `PaperLib.LowDimTopology.Contact.complexSphereGrayFamily`: standard Liouville contact `1`-form
  on `S^{2n+1} ⊂ ℂ^{n+1}` and its conformal Gray stability family `e^t α_{S^{2n+1}}`.

## Main results

- `PaperLib.LowDimTopology.Contact.isContactOneForm_iff_isContactForm`,
  `PaperLib.LowDimTopology.Contact.wedge_funSMul_mextDeriv_wedgePow`,
  `PaperLib.LowDimTopology.Contact.isContactOneForm_conformalRescale_iff`: equivalence with
  nondegenerate kernel hyperplanes, algebraic conformal top-form identity
  `(f α) ∧ (d(f α))^n = f^(n + 1) • (α ∧ (dα)^n)`, and conformal invariance.
- `PaperLib.LowDimTopology.Contact.reebVectorField_unique`,
  `PaperLib.LowDimTopology.Contact.mlieDerivForm_reebVectorField`,
  `PaperLib.LowDimTopology.Contact.reebVectorField_conformalRescale`,
  `PaperLib.LowDimTopology.Contact.mfderiv_reebVectorField_of_strictContactomorphism`: existence,
  uniqueness, Reeb Lie-derivative invariance, conformal rescaling law, and strict contactomorphism
  intertwining for the Reeb vector field.
- `PaperLib.LowDimTopology.Contact.isInfinitesimalContactField_iff_hamiltonian`,
  `PaperLib.LowDimTopology.Contact.IsInfinitesimalContactField.mlieDerivForm_eq`: characterization
  of infinitesimal contact fields as contact Hamiltonian vector fields with multiplier `R_α(α(X))`.
- `PaperLib.LowDimTopology.Contact.grayMoser_contactVectorField_eq`,
  `PaperLib.LowDimTopology.Contact.mpullback_grayDiffeomorph_of_isContactOneForm_apply`,
  `PaperLib.LowDimTopology.Contact.preservesCoorientation_grayDiffeomorph_of_isContactOneForm`,
  `PaperLib.LowDimTopology.Contact.isContactomorphism_grayDiffeomorph_of_isContactOneForm`,
  `PaperLib.LowDimTopology.Contact.isLegendrianImmersion_grayDiffeomorph_comp_iff`,
  `PaperLib.LowDimTopology.Contact.isLegendrianEmbedding_grayDiffeomorph_comp_iff`: Moser–Gray
  uniqueness, global Gray stability on compact boundaryless manifolds, and Legendrian transport.
- `PaperLib.LowDimTopology.Contact.symplectization_exactTwoForm_nondeg`,
  `PaperLib.LowDimTopology.Contact.symplectization_liouvilleField_interior`,
  `PaperLib.LowDimTopology.Contact.symplectizationLift_preserves_symplectization`: symplecticity
  of `(ℝ × M, d(e^t α))`, Liouville field `∂_t`, and exact symplectomorphism lifts.
- `PaperLib.LowDimTopology.Contact.isContactOneForm_darbouxContactForm`,
  `PaperLib.LowDimTopology.Contact.reebVectorField_darbouxContactForm`,
  `PaperLib.LowDimTopology.Contact.isLegendrianEmbedding_darbouxLegendrianPlane`,
  `PaperLib.LowDimTopology.Contact.isContactOneForm_complexSphereLiouvilleContactForm`,
  `PaperLib.LowDimTopology.Contact.grayStability_complexSphere_family`,
  `PaperLib.LowDimTopology.Contact.not_isContactOneForm_zero`,
  `PaperLib.LowDimTopology.Contact.not_isContactOneForm_const_R3`: Darboux, sphere, and negative
  sharpness witnesses.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][lee2012] (2012), Springer New York, Ch. 14, 22,
  doi:10.1007/978-1-4419-9982-5.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics
  **109**, Cambridge University Press, 2008, Chapters 1–2 (Sections 1.1, 1.5, 2.1–2.3).
* J. W. Gray, *Some global properties of contact structures*, Ann. of Math. (2) **69** (1959),
  421–450, Theorem 2.2.2.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Section 3.4.

## Tags

contact form, Reeb vector field, Gray stability, Moser trick, Legendrian, symplectization
-/

public section

noncomputable section

open Bundle Filter Function Metric Module Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

namespace PaperLib.LowDimTopology.Contact

/-! ### 1. Contact `1`-Forms, the Top-Form Criterion, and Conformal Invariance -/

section ContactOneFormAndConformal

section General

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth real `1`-form `α` on a `(2n + 1)`-dimensional manifold `M` is a **contact `1`-form**
(in the volume-form sense) if `dim E = 2 * n + 1` and the top-degree form `α ∧ (dα)^n` vanishes
nowhere on `M`. -/
def IsContactOneForm (n : ℕ) (α : SmoothForm I M ℝ 1) : Prop :=
  Module.finrank ℝ E = 2 * n + 1 ∧
    ∀ x : M, (SmoothForm.wedge α ((TauCeti.mextDerivₗ I 1 α).wedgePow n)).1 x ≠ 0

/-- Definitional unfolding of `IsContactOneForm`. -/
theorem isContactOneForm_def (n : ℕ) (α : SmoothForm I M ℝ 1) :
    IsContactOneForm n α =
      (Module.finrank ℝ E = 2 * n + 1 ∧
        ∀ x : M, (SmoothForm.wedge α ((TauCeti.mextDerivₗ I 1 α).wedgePow n)).1 x ≠ 0) := by
  unfold IsContactOneForm
  rfl

/-- Characterization of `IsContactOneForm`. -/
theorem isContactOneForm_iff (n : ℕ) (α : SmoothForm I M ℝ 1) :
    IsContactOneForm n α ↔
      Module.finrank ℝ E = 2 * n + 1 ∧
        ∀ x : M, (SmoothForm.wedge α ((TauCeti.mextDerivₗ I 1 α).wedgePow n)).1 x ≠ 0 :=
  Iff.rfl

/-- A manifold carrying a contact `1`-form has odd dimension. -/
theorem IsContactOneForm.odd_finrank {n : ℕ} {α : SmoothForm I M ℝ 1}
    (hα : IsContactOneForm n α) : Odd (Module.finrank ℝ E) :=
  ⟨n, hα.1⟩

/-- Pointwise exterior square of any real `1`-form vanishes: `a ∧ a = 0`. -/
private theorem pairedWedge_self_one_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (a : V [⋀^Fin 1]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a a = 0 := by
  ext v
  have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.pairedWedge_apply_one_one]
  simp [mul_comm]

/-- Pointwise associativity of `pairedWedge` with scalar multiplication. -/
private theorem pairedWedge_assoc_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {k l m : ℕ}
    (a : V [⋀^Fin k]→L[ℝ] ℝ) (b : V [⋀^Fin l]→L[ℝ] ℝ) (c : V [⋀^Fin m]→L[ℝ] ℝ)
    (v : Fin (k + (l + m)) → V) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
        (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ b c) v =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a b) c
        (v ∘ Fin.cast (Nat.add_assoc k l m)) := by
  set mulCLM := ContinuousLinearMap.mul ℝ ℝ
  set hmul := mulCLM.continuous₂
  have hmul_assoc : ∀ x y z : ℝ, mulCLM (mulCLM x y) z = mulCLM x (mulCLM y z) :=
    fun x y z ↦ by simp [mulCLM, mul_assoc]
  have hassoc := ContinuousAlternatingMap.pairedWedge_assoc mulCLM mulCLM mulCLM mulCLM
    hmul hmul hmul hmul hmul_assoc a b c (v ∘ Fin.cast (Nat.add_assoc k l m))
  simpa [Function.comp_def] using hassoc.symm

/-- Pointwise absorption law for `1`-forms: `a ∧ (df ∧ a + B)^m = a ∧ B^m`.
In particular, the `df ∧ α` term from the Leibniz rule `d(f α) = df ∧ α + f dα` drops out
identically when wedged with `α`. -/
private theorem pairedWedge_wedgePow_add_pairedWedge_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (a df : V [⋀^Fin 1]→L[ℝ] ℝ) (B : V [⋀^Fin 2]→L[ℝ] ℝ) (m : ℕ) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
        ((ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ df a + B).wedgePow m) =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a (B.wedgePow m) := by
  set mulCLM := ContinuousLinearMap.mul ℝ ℝ
  set hmul := mulCLM.continuous₂
  set C : V [⋀^Fin 2]→L[ℝ] ℝ := ContinuousAlternatingMap.pairedWedge mulCLM hmul df a
  induction m with
  | zero =>
    ext v
    have hL := ContinuousAlternatingMap.pairedWedge_apply_zero_right mulCLM hmul a
      ((C + B).wedgePow 0) v
    have hR := ContinuousAlternatingMap.pairedWedge_apply_zero_right mulCLM hmul a
      (B.wedgePow 0) v
    rw [hL, hR, ContinuousAlternatingMap.wedgePow_zero_apply,
      ContinuousAlternatingMap.wedgePow_zero_apply]
  | succ m ih =>
    rw [ContinuousAlternatingMap.wedgePow_succ, ContinuousAlternatingMap.wedgePow_succ,
      ContinuousAlternatingMap.pairedWedge_add_right,
      ContinuousAlternatingMap.pairedWedge_add_right]
    have haa : ContinuousAlternatingMap.pairedWedge mulCLM hmul a a = 0 :=
      pairedWedge_self_one_eq_zero a
    have hCa0 : ContinuousAlternatingMap.pairedWedge mulCLM hmul C a = 0 := by
      ext u
      have hu : u = (u ∘ Fin.cast (Nat.add_assoc 1 1 1)) ∘ Fin.cast (Nat.add_assoc 1 1 1).symm :=
        funext fun i ↦ by simp
      rw [hu, ← pairedWedge_assoc_apply df a a, haa,
        ContinuousAlternatingMap.pairedWedge_zero_right]
      rfl
    have hC_left : ContinuousAlternatingMap.pairedWedge mulCLM hmul C
        (ContinuousAlternatingMap.pairedWedge mulCLM hmul a ((C + B).wedgePow m)) = 0 := by
      ext w
      rw [pairedWedge_assoc_apply C a ((C + B).wedgePow m) w, hCa0,
        ContinuousAlternatingMap.pairedWedge_zero_left]
      rfl
    have hkill_aux : ContinuousAlternatingMap.pairedWedge mulCLM hmul
        (ContinuousAlternatingMap.pairedWedge mulCLM hmul a ((C + B).wedgePow m)) C = 0 := by
      ext u
      rw [ContinuousAlternatingMap.pairedWedge_comm hmul (fun x y ↦ mul_comm x y)
        (ContinuousAlternatingMap.pairedWedge mulCLM hmul a ((C + B).wedgePow m)) C u, hC_left]
      simp
    have hkill : ContinuousAlternatingMap.pairedWedge mulCLM hmul a
        (ContinuousAlternatingMap.pairedWedge mulCLM hmul ((C + B).wedgePow m) C) = 0 := by
      ext v
      rw [pairedWedge_assoc_apply a ((C + B).wedgePow m) C v, hkill_aux]
      rfl
    rw [hkill, zero_add]
    ext v
    rw [pairedWedge_assoc_apply a ((C + B).wedgePow m) B v, ih,
      ← pairedWedge_assoc_apply a (B.wedgePow m) B v]

/-- **Algebraic Top-Form Conformal Identity**: for any smooth real function `f : C^∞⟮I, M; ℝ⟯` and
smooth `1`-form `α`,
`(f • α) ∧ (d(f • α))^n = f^(n + 1) • (α ∧ (dα)^n)`
as smooth `(2n + 1)`-forms on `M`. -/
theorem wedge_funSMul_mextDeriv_wedgePow (n : ℕ) (f : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℝ 1) :
    SmoothForm.wedge (SmoothForm.funSMulₗ f α)
        ((TauCeti.mextDerivₗ I 1 (SmoothForm.funSMulₗ f α)).wedgePow n) =
      SmoothForm.funSMulₗ (f ^ (n + 1))
        (SmoothForm.wedge α ((TauCeti.mextDerivₗ I 1 α).wedgePow n)) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  apply Subtype.ext
  ext x v
  rw [SmoothForm.coe_wedge, TauCeti.RoughForm.wedge_def, TauCeti.RoughForm.wedgeWith_apply',
    SmoothForm.wedgePow_apply, TauCeti.mextDerivₗ_apply, SmoothForm.coe_funSMulₗ,
    SmoothForm.coe_funSMulₗ, SmoothForm.coe_wedge, TauCeti.RoughForm.wedge_def]
  dsimp only
  rw [TauCeti.RoughForm.wedgeWith_apply', SmoothForm.wedgePow_apply, TauCeti.mextDerivₗ_apply]
  set df : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
      (mvfderiv I f x)
  have hd_eq : TauCeti.mextDeriv (fun y ↦ f y • α.1 y) x =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ df (α.1 x) +
        f x • TauCeti.mextDeriv α.1 x := by
    ext u
    have hu : u = ![u 0, u 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hu, TauCeti.mextDeriv_fun_smul_apply
      ((f.contMDiff x).mdifferentiableAt (by simp)) (α.mdifferentiableAt x)]
    simp only [ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.pairedWedge_apply_one_one,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_fin_one,
      ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, df]
  rw [hd_eq]
  have habs := pairedWedge_wedgePow_add_pairedWedge_left (α.1 x) df
    (f x • TauCeti.mextDeriv α.1 x) n
  have habs_v := congrArg (fun η ↦ η v) habs
  rw [ContinuousAlternatingMap.pairedWedge_smul_left] at *
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at habs_v ⊢
  rw [habs_v, ContinuousAlternatingMap.wedgePow_smul,
    ContinuousAlternatingMap.pairedWedge_smul_right]
  have hpow : (f ^ (n + 1)) x = f x ^ (n + 1) := congrFun (ContMDiffMap.coe_pow f (n + 1)) x
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hpow]
  rw [pow_succ']
  ring

/-- **Conformal Invariance of Contact `1`-Forms**: for a nowhere-vanishing smooth function
`f : C^∞⟮I, M; ℝ⟯`, the rescaled form `f α` is a contact `1`-form of dimension `2n + 1` if and
only if `α` is. -/
theorem isContactOneForm_conformalRescale_iff (n : ℕ) (f : C^∞⟮I, M; ℝ⟯)
    (hf₀ : ∀ x : M, f x ≠ 0) (α : SmoothForm I M ℝ 1) :
    IsContactOneForm n (SmoothForm.funSMulₗ f α) ↔ IsContactOneForm n α := by
  refine and_congr Iff.rfl (forall_congr' fun x ↦ ?_)
  have htop := congrArg
    (fun η : SmoothForm I M ℝ (1 + 2 * n) ↦ η.1 x)
    (wedge_funSMul_mextDeriv_wedgePow n f α)
  rw [SmoothForm.coe_funSMulₗ] at htop
  dsimp only at htop
  have hpow : (f ^ (n + 1)) x = f x ^ (n + 1) := congrFun (ContMDiffMap.coe_pow f (n + 1)) x
  rw [htop, hpow, ne_eq, smul_eq_zero, or_iff_right (pow_ne_zero (n + 1) (hf₀ x))]

end General

section FiniteDim

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Equivalence between the top-form contact condition `IsContactOneForm n α` and the intrinsic
contact distribution condition `α.IsContactForm` on a `(2n + 1)`-dimensional manifold. -/
theorem isContactOneForm_iff_isContactForm {n : ℕ} (hn : Module.finrank ℝ E = 2 * n + 1)
    (α : SmoothForm I M ℝ 1) :
    IsContactOneForm n α ↔ α.IsContactForm := by
  rw [isContactOneForm_iff,
    TauCeti.SmoothForm.isContactForm_iff_wedge_wedgePow_apply_ne_zero hn α]
  exact and_iff_right hn

/-- Extract `TauCeti.SmoothForm.IsContactForm` from `IsContactOneForm n α`. -/
theorem IsContactOneForm.isContactForm {n : ℕ} {α : SmoothForm I M ℝ 1}
    (hα : IsContactOneForm n α) : α.IsContactForm :=
  (isContactOneForm_iff_isContactForm hα.1 α).mp hα

/-- A contact `1`-form vanishes nowhere on `M`. -/
theorem IsContactOneForm.apply_ne_zero {n : ℕ} {α : SmoothForm I M ℝ 1}
    (hα : IsContactOneForm n α) (x : M) : α.1 x ≠ 0 :=
  hα.isContactForm.apply_ne_zero x

/-- The kernel distribution of a contact `1`-form has codimension `1` (rank `2n`). -/
theorem IsContactOneForm.finrank_kerDistribution_add_one {n : ℕ} {α : SmoothForm I M ℝ 1}
    (hα : IsContactOneForm n α) (x : M) :
    Module.finrank ℝ (α.kerDistribution x) + 1 = Module.finrank ℝ E :=
  hα.isContactForm.finrank_kerDistribution_add_one x

end FiniteDim

end ContactOneFormAndConformal

/-! ### 2. Existence, Uniqueness, and Invariance of the Reeb Vector Field -/

section ReebVectorField

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Existence and Uniqueness of the Reeb Vector Field**: for a contact `1`-form `α` on `M`, there
exists a unique smooth vector field `R` on `M` (namely `α.reebVectorField`) satisfying `α(R) = 1`
and `ι_R dα = 0` everywhere on `M`. -/
theorem reebVectorField_unique {n : ℕ} {α : SmoothForm I M ℝ 1} (hα : IsContactOneForm n α) :
    ∃! R : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, R x⟩ : TangentBundle I M)) ∧
      (∀ x : M, α.1 x ![R x] = 1) ∧
      (∀ x : M, ∀ w : TangentSpace I x, TauCeti.mextDeriv α.1 x ![R x, w] = 0) := by
  have hc := hα.isContactForm
  refine ⟨α.reebVectorField,
    ⟨hc.contMDiff_reebVectorField, hc.apply_reebVectorField, hc.mextDeriv_reebVectorField_left⟩,
    fun R ⟨_, hR1, hR2⟩ ↦ funext fun x ↦ (hc.eq_reebVectorField_iff.mpr ⟨hR1 x, hR2 x⟩)⟩

/-- **Invariance of `α` under its Reeb Flow**: the Lie derivative of a contact `1`-form `α` along
its Reeb vector field `R_α` vanishes identically: `L_{R_α} α = 0`. -/
theorem mlieDerivForm_reebVectorField {n : ℕ} {α : SmoothForm I M ℝ 1}
    (hα : IsContactOneForm n α) :
    TauCeti.mlieDerivForm α.reebVectorField α.1 = 0 := by
  have hc := hα.isContactForm
  have hRd := (hc.contMDiff_reebVectorField).mdifferentiable (by simp)
  funext x
  ext v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, TauCeti.mlieDerivForm_apply_eq_mextDeriv_add hc.apply_reebVectorField
    (α.mdifferentiableAt x) (hRd x), hc.mextDeriv_reebVectorField_left,
    mvfderiv_const (I := I) (1 : ℝ), zero_apply, add_zero]
  rfl

/-- **Reeb Vector Field Rescaling Law**: for a nowhere-vanishing smooth function `f : C^∞⟮I, M; ℝ⟯`,
the rescaled form `f α` is a contact `1`-form and its Reeb vector field satisfies
`R_{f α}(x) = (f x)⁻¹ • R_α(x) + Y(x)` iff `Y(x) ∈ ker α_x` and
`dα_x(Y(x), w) = df_x(w) / (f x)^2` for all `w ∈ ker α_x`. -/
theorem reebVectorField_conformalRescale {n : ℕ} {α : SmoothForm I M ℝ 1}
    (hα : IsContactOneForm n α) (f : C^∞⟮I, M; ℝ⟯) (hf₀ : ∀ z : M, f z ≠ 0)
    {x : M} (y : TangentSpace I x) :
    IsContactOneForm n (SmoothForm.funSMulₗ f α) ∧
      ((SmoothForm.funSMulₗ f α).reebVectorField x = (f x)⁻¹ • α.reebVectorField x + y ↔
        α.1 x ![y] = 0 ∧
          ∀ w : TangentSpace I x, α.1 x ![w] = 0 →
            TauCeti.mextDeriv α.1 x ![y, w] = mvfderiv I f x w / f x ^ 2) :=
  ⟨(isContactOneForm_conformalRescale_iff n f hf₀ α).mpr hα,
    hα.isContactForm.reebVectorField_eq_inv_smul_add_iff
      ((f.contMDiff x).of_le (by simp)) (fun y ↦ by rw [SmoothForm.coe_funSMulₗ]) y⟩

/-- **Strict Contactomorphism Invariance of Reeb Vector Fields**: if `e : M ≃ₘ⟮I, J⟯ N` is a
strict contactomorphism (`e^* β = α`), then `de_x(R_α(x)) = R_β(e x)` at every point `x : M`. -/
theorem mfderiv_reebVectorField_of_strictContactomorphism
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {n : ℕ} {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1}
    (hβ : IsContactOneForm n β) {e : M ≃ₘ⟮I, J⟯ N}
    (he : e.IsStrictContactomorphism α β) (x : M) :
    mfderiv I J e x (α.reebVectorField x) = β.reebVectorField (e x) :=
  he.mfderiv_reebVectorField hβ.isContactForm x

end ReebVectorField

/-! ### 3. Infinitesimal Contact Vector Fields and Contact Hamiltonians -/

section ContactVectorFieldsAndHamiltonians

section General

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth vector field `X` on `(M, α)` is an **infinitesimal contact vector field** (or
conformal contact vector field) if `X` is smooth (`C^∞`) and its Lie derivative rescales `α` by a
smooth real-valued function: `∃ g : C^∞⟮I, M; ℝ⟯, L_X α = g • α`. -/
def IsInfinitesimalContactField (α : SmoothForm I M ℝ 1)
    (X : (x : M) → TangentSpace I x) : Prop :=
  ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) ∧
    ∃ g : C^∞⟮I, M; ℝ⟯, TauCeti.mlieDerivForm X α.1 = fun x ↦ g x • α.1 x

/-- Definitional unfolding of `IsInfinitesimalContactField`. -/
theorem isInfinitesimalContactField_def (α : SmoothForm I M ℝ 1)
    (X : (x : M) → TangentSpace I x) :
    IsInfinitesimalContactField α X =
      (ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) ∧
        ∃ g : C^∞⟮I, M; ℝ⟯, TauCeti.mlieDerivForm X α.1 = fun x ↦ g x • α.1 x) := by
  unfold IsInfinitesimalContactField
  rfl

/-- Characterization of `IsInfinitesimalContactField`. -/
theorem isInfinitesimalContactField_iff (α : SmoothForm I M ℝ 1)
    (X : (x : M) → TangentSpace I x) :
    IsInfinitesimalContactField α X ↔
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) ∧
        ∃ g : C^∞⟮I, M; ℝ⟯, TauCeti.mlieDerivForm X α.1 = fun x ↦ g x • α.1 x :=
  Iff.rfl

/-- Smooth evaluation of a smooth `1`-form `α` on a smooth vector field `X` yields a smooth
function `x ↦ α_x(X_x)` in `C^∞⟮I, M; ℝ⟯`. -/
private def pairingSmoothMap (α : SmoothForm I M ℝ 1)
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ α.1 x ![X x], by
    intro x
    have h1 : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y
          (TauCeti.SmoothForm.degreeOneEquiv α y)) x :=
      (TauCeti.SmoothForm.degreeOneEquiv α).contMDiff x
    have h2 := (Bundle.contMDiffAt_totalSpace_iff.1 (ContMDiffAt.clm_bundle_apply
      (E₂ := Trivial M ℝ) h1 (hX x))).2
    simpa [Trivial.eq_trivialization, TauCeti.SmoothForm.degreeOneEquiv_apply_apply] using h2⟩

end General

section FiniteDim

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Equivalence between Infinitesimal Contact Vector Fields and Contact Hamiltonian Fields**:
a smooth vector field `X` is an infinitesimal contact field for a contact `1`-form `α` if and only
if `X` is the contact Hamiltonian vector field of a smooth function `H : C^∞⟮I, M; ℝ⟯`, in which
case `H(x) = α_x(X_x)`. -/
theorem isInfinitesimalContactField_iff_hamiltonian {n : ℕ} {α : SmoothForm I M ℝ 1}
    (hα : IsContactOneForm n α) (X : (x : M) → TangentSpace I x) :
    IsInfinitesimalContactField α X ↔
      ∃ H : C^∞⟮I, M; ℝ⟯, α.IsContactHamiltonianVectorField H X := by
  have hc := hα.isContactForm
  constructor
  · rintro ⟨hX, g, hg⟩
    refine ⟨pairingSmoothMap α X hX, ?_⟩
    exact (hc.isContactHamiltonianVectorField_iff_mlieDerivForm
      (hX.mdifferentiable (by simp))).mpr ⟨fun _ ↦ rfl, g, hg⟩
  · rintro ⟨H, hH⟩
    have hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) :=
      hH.contMDiff hc le_rfl (by simpa using H.contMDiff)
    have hRf : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ mvfderiv I H x (α.reebVectorField x)) :=
      hc.contMDiff_mvfderiv_reebVectorField le_rfl (by simpa using H.contMDiff)
    refine ⟨hX, ⟨_, hRf⟩, hH.mlieDerivForm_eq (hX.mdifferentiable (by simp))⟩

/-- For an infinitesimal contact vector field `X` with Hamiltonian `H`, the Lie derivative
satisfies `L_X α = (R_α H) α`. -/
theorem IsInfinitesimalContactField.mlieDerivForm_eq {n : ℕ} {α : SmoothForm I M ℝ 1}
    (hα : IsContactOneForm n α) {X : (x : M) → TangentSpace I x}
    (hX : IsInfinitesimalContactField α X) :
    TauCeti.mlieDerivForm X α.1 =
      fun x ↦ mvfderiv I (fun y ↦ α.1 y ![X y]) x (α.reebVectorField x) • α.1 x := by
  have hc := hα.isContactForm
  have hXd := hX.1.mdifferentiable (by simp)
  have heq := hc.eq_contactHamiltonianVectorField_of_mlieDerivForm_eq_smul hXd hX.2.choose_spec
  have hH : α.IsContactHamiltonianVectorField (fun y ↦ α.1 y ![X y]) X :=
    hc.isContactHamiltonianVectorField_iff_eq.mpr heq
  exact hH.mlieDerivForm_eq hXd

/-- The Reeb vector field of a contact `1`-form is an infinitesimal contact vector field (with
multiplier `0` and Hamiltonian `1`). -/
theorem isInfinitesimalContactField_reebVectorField {n : ℕ} {α : SmoothForm I M ℝ 1}
    (hα : IsContactOneForm n α) :
    IsInfinitesimalContactField α α.reebVectorField := by
  refine ⟨hα.isContactForm.contMDiff_reebVectorField, 0, ?_⟩
  rw [mlieDerivForm_reebVectorField hα]
  ext x v
  simp

/-- The real vector submodule of all infinitesimal contact vector fields on `(M, α)`. -/
def contactVectorFieldSubmodule {n : ℕ} (α : SmoothForm I M ℝ 1) (hα : IsContactOneForm n α) :
    Submodule ℝ ((x : M) → TangentSpace I x) where
  carrier := {X | IsInfinitesimalContactField α X}
  zero_mem' := by
    refine ⟨Bundle.contMDiff_zeroSection ℝ (TangentSpace I), 0, ?_⟩
    funext x
    ext v
    have h0 := (hα.isContactForm.isContactHamiltonianVectorField_iff_eq.mpr
      (SmoothForm.contactHamiltonianVectorField_zero α).symm).mlieDerivForm_eq
      ((Bundle.contMDiff_zeroSection (n := ∞) ℝ (TangentSpace I)).mdifferentiable (by simp))
    have h0x := congrArg (fun η : TauCeti.RoughForm I M ℝ 1 ↦ η x v) h0
    simpa [mvfderiv_zero] using h0x
  add_mem' {X Y} hX hY := by
    obtain ⟨H, hH⟩ := (isInfinitesimalContactField_iff_hamiltonian hα X).mp hX
    obtain ⟨K, hK⟩ := (isInfinitesimalContactField_iff_hamiltonian hα Y).mp hY
    refine (isInfinitesimalContactField_iff_hamiltonian hα (X + Y)).mpr ⟨H + K, ?_⟩
    have hXY : X + Y = α.contactHamiltonianVectorField (H + K) := by
      funext y
      rw [Pi.add_apply, SmoothForm.contactHamiltonianVectorField_add
        ((H.contMDiff y).mdifferentiableAt (by simp))
        ((K.contMDiff y).mdifferentiableAt (by simp)),
        ← hα.isContactForm.isContactHamiltonianVectorField_iff_eq.mp hH,
        ← hα.isContactForm.isContactHamiltonianVectorField_iff_eq.mp hK]
    rw [hXY]
    exact hα.isContactForm.isContactHamiltonianVectorField_contactHamiltonianVectorField (H + K)
  smul_mem' c {X} hX := by
    obtain ⟨H, hH⟩ := (isInfinitesimalContactField_iff_hamiltonian hα X).mp hX
    refine (isInfinitesimalContactField_iff_hamiltonian hα (c • X)).mpr ⟨c • H, ?_⟩
    have hcX : c • X = α.contactHamiltonianVectorField (c • H) := by
      funext y
      rw [Pi.smul_apply, SmoothForm.contactHamiltonianVectorField_const_smul,
        ← hα.isContactForm.isContactHamiltonianVectorField_iff_eq.mp hH]
    rw [hcX]
    exact hα.isContactForm.isContactHamiltonianVectorField_contactHamiltonianVectorField (c • H)

/-- Membership characterization for `contactVectorFieldSubmodule`. -/
@[simp]
theorem mem_contactVectorFieldSubmodule_iff {n : ℕ} {α : SmoothForm I M ℝ 1}
    (hα : IsContactOneForm n α) (X : (x : M) → TangentSpace I x) :
    X ∈ contactVectorFieldSubmodule α hα ↔ IsInfinitesimalContactField α X :=
  Iff.rfl

/-- **Contact Vector Field ↔ Hamiltonian Linear Isomorphism**: for a contact `1`-form `α` on `M`,
the assignment `X ↦ (x ↦ α_x(X_x))` is a real linear equivalence between the space of
infinitesimal contact vector fields and `C^∞⟮I, M; ℝ⟯`, with inverse `H ↦ X_H`. -/
def contactVectorFieldEquivHamiltonian {n : ℕ} (α : SmoothForm I M ℝ 1)
    (hα : IsContactOneForm n α) :
    contactVectorFieldSubmodule α hα ≃ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun X := pairingSmoothMap α X.1 X.2.1
  map_add' X Y := by
    ext x
    have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    have h := (TauCeti.SmoothForm.degreeOneEquiv α x).map_add (X.1 x) (Y.1 x)
    rw [TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec,
      TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec,
      TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec] at h
    exact h
  map_smul' c X := by
    ext x
    have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    have h := (TauCeti.SmoothForm.degreeOneEquiv α x).map_smul c (X.1 x)
    rw [TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec,
      TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec] at h
    exact h
  invFun H :=
    ⟨α.contactHamiltonianVectorField H,
      (isInfinitesimalContactField_iff_hamiltonian hα _).mpr
        ⟨H, hα.isContactForm.isContactHamiltonianVectorField_contactHamiltonianVectorField H⟩⟩
  left_inv X := by
    ext x
    have hc := hα.isContactForm
    have heq := hc.eq_contactHamiltonianVectorField_of_mlieDerivForm_eq_smul
      (X.2.1.mdifferentiable (by simp)) X.2.2.choose_spec
    exact congrArg (fun f : (y : M) → TangentSpace I y ↦ f x) heq.symm
  right_inv H := by
    ext x
    exact hα.isContactForm.apply_contactHamiltonianVectorField H x

/-- Forward evaluation of `contactVectorFieldEquivHamiltonian`: `(Φ X) x = α_x(X_x)`. -/
@[simp]
theorem contactVectorFieldEquivHamiltonian_apply {n : ℕ} (α : SmoothForm I M ℝ 1)
    (hα : IsContactOneForm n α) (X : contactVectorFieldSubmodule α hα) (x : M) :
    contactVectorFieldEquivHamiltonian α hα X x = α.1 x ![X.1 x] := by
  unfold contactVectorFieldEquivHamiltonian
  rfl

/-- Inverse evaluation of `contactVectorFieldEquivHamiltonian`: `(Φ⁻¹ H).1 = X_H`. -/
@[simp]
theorem contactVectorFieldEquivHamiltonian_symm_coe {n : ℕ} (α : SmoothForm I M ℝ 1)
    (hα : IsContactOneForm n α) (H : C^∞⟮I, M; ℝ⟯) :
    ((contactVectorFieldEquivHamiltonian α hα).symm H : (x : M) → TangentSpace I x) =
      α.contactHamiltonianVectorField H := by
  unfold contactVectorFieldEquivHamiltonian
  rfl

end FiniteDim

end ContactVectorFieldsAndHamiltonians

/-! ### 4. Moser–Gray Deformation, Global Gray Stability, and Legendrian Transport -/

section GrayMoserAndLegendrians

section General

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The time-`t` slice `α_t = ι_t^* α` of a smooth family of `1`-forms `α` on `ℝ × M`. -/
@[expose] def timeSliceOneForm (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (t : ℝ) :
    SmoothForm I M ℝ 1 :=
  SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α

/-- Definitional unfolding of `timeSliceOneForm`. -/
theorem timeSliceOneForm_def (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (t : ℝ) :
    timeSliceOneForm α t =
      SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α :=
  rfl

end General

section FiniteDim

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Uniqueness and Characterization of the Moser–Gray Deformation Equation**:
for a smooth `1`-parameter family `α` on `ℝ × M` whose time slice `α_t` is a contact `1`-form, a
differentiable vector field `Y` on `M` and a scalar function `μ : M → ℝ` solve the Moser–Gray
homotopy equations
`α_t(Y) = 0` and `L_Y α_t + ∂_t α_t = μ α_t`
if and only if `Y = α.grayVectorField t` and `μ(x) = α.grayRate (t, x) = (∂_t α_t)(R_{α_t})(x)`.
-/
theorem grayMoser_contactVectorField_eq {n : ℕ}
    (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (t : ℝ)
    (ht : IsContactOneForm n (timeSliceOneForm α t))
    (Y : (x : M) → TangentSpace I x)
    (hYd : MDifferentiable I I.tangent (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    (μ : M → ℝ) :
    ((∀ x : M, (timeSliceOneForm α t).1 x ![Y x] = 0) ∧
      (∀ x : M, ∀ v : TangentSpace I x,
        TauCeti.mlieDerivForm Y (timeSliceOneForm α t).1 x ![v] +
          (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
            α.timeDeriv).1 x ![v] =
          μ x * (timeSliceOneForm α t).1 x ![v])) ↔
      Y = α.grayVectorField t ∧ μ = fun x : M ↦ α.grayRate (t, x) := by
  have hc := ht.isContactForm
  set αt := timeSliceOneForm α t
  constructor
  · rintro ⟨hY0, hGray⟩
    have hμ : μ = fun x : M ↦ α.grayRate (t, x) := by
      funext x
      have hRx := hGray x (αt.reebVectorField x)
      have hcart := TauCeti.mlieDerivForm_apply_eq_mextDeriv_add hY0 (αt.mdifferentiableAt x)
        (hYd x) (αt.reebVectorField x)
      rw [hcart, hc.mextDeriv_reebVectorField_right, mvfderiv_const (I := I) (0 : ℝ),
        zero_apply, add_zero, zero_add, hc.apply_reebVectorField, mul_one] at hRx
      rw [← hRx, TauCeti.SmoothForm.grayRate_def]
      rfl
    refine ⟨funext fun x ↦ ?_, hμ⟩
    refine (TauCeti.SmoothForm.eq_grayVectorField_iff hc).mpr ⟨hY0 x, fun w hw ↦ ?_⟩
    have hwx := hGray x w
    have hcart := TauCeti.mlieDerivForm_apply_eq_mextDeriv_add hY0 (αt.mdifferentiableAt x)
      (hYd x) w
    change w ∈ αt.kerDistribution x at hw
    rw [hcart, mvfderiv_const (I := I) (0 : ℝ), zero_apply, add_zero,
      SmoothForm.mem_kerDistribution.mp hw, mul_zero] at hwx
    exact hwx
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun x ↦ TauCeti.SmoothForm.apply_grayVectorField hc x,
      fun x v ↦ TauCeti.SmoothForm.mlieDerivForm_grayVectorField_add hc x v⟩

/-- **Global Gray Stability (Explicit Exponential Pullback Law)**:
on a compact boundaryless Hausdorff manifold `M`, if `α` is a smooth `1`-parameter family of
contact `1`-forms `α_t`, then Gray's isotopy `φ_{s,t} = grayDiffeomorph hc s t` satisfies
`φ_{s,t}^* α_t = exp(∫_s^t μ_u ∘ φ_{s,u} du) α_s`, where `μ_u = (∂_t α_u)(R_{α_u})`. -/
theorem mpullback_grayDiffeomorph_of_isContactOneForm_apply
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    {n : ℕ} (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (hc : ∀ t : ℝ, IsContactOneForm n (timeSliceOneForm α t)) (s t : ℝ) (x : M) :
    (SmoothForm.mpullback
        (TauCeti.SmoothForm.grayDiffeomorph (fun u ↦ (hc u).isContactForm) s t)
        (TauCeti.SmoothForm.grayDiffeomorph (fun u ↦ (hc u).isContactForm) s t).contMDiff
        (timeSliceOneForm α t)).1 x =
      Real.exp (∫ u in s..t, α.grayRate
          (u, TauCeti.SmoothForm.grayDiffeomorph (fun u ↦ (hc u).isContactForm) s u x)) •
        (timeSliceOneForm α s).1 x :=
  TauCeti.SmoothForm.mpullback_grayDiffeomorph_apply (fun u ↦ (hc u).isContactForm) s t x

/-- **Global Gray Stability (Coorientation-Preserving Contactomorphism)**:
on a compact boundaryless Hausdorff manifold `M`, if `α` is a smooth `1`-parameter family of
contact `1`-forms `α_t`, then Gray's isotopy `φ_{s,t} = grayDiffeomorph hc s t` is a
coorientation-preserving contactomorphism from `α_s` to `α_t` for all `s, t : ℝ`. -/
theorem preservesCoorientation_grayDiffeomorph_of_isContactOneForm
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    {n : ℕ} (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (hc : ∀ t : ℝ, IsContactOneForm n (timeSliceOneForm α t)) (s t : ℝ) :
    (TauCeti.SmoothForm.grayDiffeomorph
        (fun u ↦ (hc u).isContactForm) s t).PreservesCoorientation
      (timeSliceOneForm α s) (timeSliceOneForm α t) :=
  TauCeti.SmoothForm.preservesCoorientation_grayDiffeomorph (fun u ↦ (hc u).isContactForm) s t

/-- **Global Gray Stability (Contactomorphism)**:
for a smooth `1`-parameter family of contact `1`-forms on a compact boundaryless Hausdorff manifold,
Gray's isotopy `grayDiffeomorph` is a contactomorphism carrying `ker α_s` onto `ker α_t`. -/
theorem isContactomorphism_grayDiffeomorph_of_isContactOneForm
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    {n : ℕ} (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (hc : ∀ t : ℝ, IsContactOneForm n (timeSliceOneForm α t)) (s t : ℝ) :
    (TauCeti.SmoothForm.grayDiffeomorph
        (fun u ↦ (hc u).isContactForm) s t).IsContactomorphism
      (timeSliceOneForm α s) (timeSliceOneForm α t) :=
  TauCeti.SmoothForm.isContactomorphism_grayDiffeomorph (fun u ↦ (hc u).isContactForm) s t

section LegendrianTransport

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]

/-- **Legendrian Immersion Transport under Contactomorphisms**: if `ψ : M ≃ₘ⟮I, I⟯ M₂` is a
contactomorphism between contact `1`-forms `(M, α)` and `(M₂, β)` over a common complete
finite-dimensional model `I`, then `ψ ∘ f` is a Legendrian immersion into `(M₂, ker β)` if and
only if `f` is a Legendrian immersion into `(M, ker α)`. -/
theorem isLegendrianImmersion_diffeomorph_comp_iff [CompleteSpace E]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂]
    {n : ℕ} {α : SmoothForm I M ℝ 1} {β : SmoothForm I M₂ ℝ 1}
    (hα : IsContactOneForm n α) (hβ : IsContactOneForm n β)
    (ψ : M ≃ₘ⟮I, I⟯ M₂) (hψ : ψ.IsContactomorphism α β) (f : N → M) :
    TauCeti.IsLegendrianImmersion J β.kerDistribution (ψ ∘ f) ↔
      TauCeti.IsLegendrianImmersion J α.kerDistribution f := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M₂ := IsManifold.of_le (n := ∞) (by simp)
  exact TauCeti.isLegendrianImmersion_diffeomorph_comp_iff ψ
    hα.isContactForm.isContactDistribution_kerDistribution
    hβ.isContactForm.isContactDistribution_kerDistribution
    (fun x v ↦ (Diffeomorph.isContactomorphism_iff.mp hψ x v).symm)

/-- **Legendrian Embedding Transport under Contactomorphisms**: if `ψ : M ≃ₘ⟮I, I⟯ M₂` is a
contactomorphism between contact `1`-forms `(M, α)` and `(M₂, β)` over a common complete
finite-dimensional model `I`, then `ψ ∘ f` is a Legendrian embedding into `(M₂, ker β)` if and
only if `f` is a Legendrian embedding into `(M, ker α)`. -/
theorem isLegendrianEmbedding_diffeomorph_comp_iff [CompleteSpace E]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂]
    {n : ℕ} {α : SmoothForm I M ℝ 1} {β : SmoothForm I M₂ ℝ 1}
    (hα : IsContactOneForm n α) (hβ : IsContactOneForm n β)
    (ψ : M ≃ₘ⟮I, I⟯ M₂) (hψ : ψ.IsContactomorphism α β) (f : N → M) :
    TauCeti.IsLegendrianEmbedding J β.kerDistribution (ψ ∘ f) ↔
      TauCeti.IsLegendrianEmbedding J α.kerDistribution f := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M₂ := IsManifold.of_le (n := ∞) (by simp)
  exact TauCeti.isLegendrianEmbedding_diffeomorph_comp_iff ψ
    hα.isContactForm.isContactDistribution_kerDistribution
    hβ.isContactForm.isContactDistribution_kerDistribution
    (fun x v ↦ (Diffeomorph.isContactomorphism_iff.mp hψ x v).symm)

/-- **Legendrian Immersion Transport under Gray Isotopy**: on a compact boundaryless manifold `M`,
Gray's isotopy `φ_{s,t}` transports Legendrian immersions for `ker α_s` to Legendrian immersions
for `ker α_t`. -/
theorem isLegendrianImmersion_grayDiffeomorph_comp_iff
    [CompleteSpace E] [I.Boundaryless] [T2Space M] [CompactSpace M]
    {n : ℕ} (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (hc : ∀ t : ℝ, IsContactOneForm n (timeSliceOneForm α t))
    (s t : ℝ) (f : N → M) :
    TauCeti.IsLegendrianImmersion J (timeSliceOneForm α t).kerDistribution
        (TauCeti.SmoothForm.grayDiffeomorph (fun u ↦ (hc u).isContactForm) s t ∘ f) ↔
      TauCeti.IsLegendrianImmersion J (timeSliceOneForm α s).kerDistribution f :=
  isLegendrianImmersion_diffeomorph_comp_iff (hc s) (hc t)
    (TauCeti.SmoothForm.grayDiffeomorph (fun u ↦ (hc u).isContactForm) s t)
    (isContactomorphism_grayDiffeomorph_of_isContactOneForm α hc s t) f

/-- **Legendrian Embedding Transport under Gray Isotopy**: on a compact boundaryless manifold `M`,
Gray's isotopy `φ_{s,t}` transports Legendrian embeddings for `ker α_s` to Legendrian embeddings
for `ker α_t`. -/
theorem isLegendrianEmbedding_grayDiffeomorph_comp_iff
    [CompleteSpace E] [I.Boundaryless] [T2Space M] [CompactSpace M]
    {n : ℕ} (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (hc : ∀ t : ℝ, IsContactOneForm n (timeSliceOneForm α t))
    (s t : ℝ) (f : N → M) :
    TauCeti.IsLegendrianEmbedding J (timeSliceOneForm α t).kerDistribution
        (TauCeti.SmoothForm.grayDiffeomorph (fun u ↦ (hc u).isContactForm) s t ∘ f) ↔
      TauCeti.IsLegendrianEmbedding J (timeSliceOneForm α s).kerDistribution f :=
  isLegendrianEmbedding_diffeomorph_comp_iff (hc s) (hc t)
    (TauCeti.SmoothForm.grayDiffeomorph (fun u ↦ (hc u).isContactForm) s t)
    (isContactomorphism_grayDiffeomorph_of_isContactOneForm α hc s t) f

end LegendrianTransport

end FiniteDim

end GrayMoserAndLegendrians

/-! ### 5. Exact Symplectization of Contact `1`-Forms -/

section ExactSymplectization

section FiniteDim

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Symplecticity of the Exact Symplectization `(ℝ × M, d(e^t α))`**:
if `α` is a contact `1`-form of dimension `2n + 1` on `M`, then the exact `2`-form
`ω = d(e^t α)` on `ℝ × M` is fiberwise nondegenerate, closed, and hence symplectic. -/
theorem symplectization_exactTwoForm_nondeg {n : ℕ} {α : SmoothForm I M ℝ 1}
    (hα : IsContactOneForm n α) :
    TauCeti.SmoothTwoForm.IsNondegenerate
        (TauCeti.mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization) ∧
      (TauCeti.mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization).IsClosed ∧
      TauCeti.SmoothTwoForm.IsSymplectic
        (TauCeti.mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization) := by
  have hsymp : TauCeti.SmoothTwoForm.IsSymplectic
      (TauCeti.mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization) :=
    hα.isContactForm.isSymplectic_mextDerivₗ_symplectization
  exact ⟨hsymp.isNondegenerate, hsymp.isClosed, hsymp⟩

end FiniteDim

section General

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Liouville Vector Field of the Symplectization**:
the vertical coordinate vector field `∂_t` on `ℝ × M` satisfies `ι_{∂_t} d(e^t α) = e^t α` and is a
Liouville vector field for `d(e^t α)`. -/
theorem symplectization_liouvilleField_interior (α : SmoothForm I M ℝ 1) :
    (TauCeti.mextDeriv α.symplectization.1).interior
        (TauCeti.Manifold.prodVectorField (TauCeti.constVectorField (1 : ℝ))
          (0 : (x : M) → TangentSpace I x)) = α.symplectization.1 ∧
      TauCeti.IsLiouvilleVectorField (TauCeti.mextDeriv α.symplectization.1)
        (TauCeti.Manifold.prodVectorField (TauCeti.constVectorField (1 : ℝ))
          (0 : (x : M) → TangentSpace I x)) :=
  ⟨TauCeti.SmoothForm.interior_mextDeriv_symplectization α,
    TauCeti.SmoothForm.isLiouvilleVectorField_symplectization α⟩

/-- **Exact Symplectomorphism Lift of Coorientation-Preserving Contactomorphisms**:
if `e : M ≃ₘ⟮I, J⟯ N` satisfies `e^* β = f α` for a smooth positive function `f`, then the lifted
diffeomorphism `Ψ(t, x) = (t - log f(x), e(x))` preserves both the tautological Liouville
`1`-form `e^t α` and its exact symplectic exterior derivative `d(e^t α)`. -/
theorem symplectizationLift_preserves_symplectization
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1}
    (e : M ≃ₘ⟮I, J⟯ N) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x : M, 0 < f x)
    (hα : ∀ x : M, (SmoothForm.mpullback e e.contMDiff β).1 x = f x • α.1 x) :
    SmoothForm.mpullback (e.symplectizationLift f hf fun x ↦ (hf₀ x).ne')
        (e.symplectizationLift f hf fun x ↦ (hf₀ x).ne').contMDiff β.symplectization =
      α.symplectization ∧
    SmoothForm.mpullback (e.symplectizationLift f hf fun x ↦ (hf₀ x).ne')
        (e.symplectizationLift f hf fun x ↦ (hf₀ x).ne').contMDiff
        (TauCeti.mextDerivₗ (𝓘(ℝ).prod J) 1 β.symplectization) =
      TauCeti.mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization :=
  ⟨e.mpullback_symplectizationLift_symplectization hf hf₀ hα,
    e.mpullback_symplectizationLift_mextDerivₗ_symplectization hf hf₀ hα⟩

end General

end ExactSymplectization

/-! ### 6. Canonical Darboux, Sphere Witnesses, Gray Family Witness, and Negative Witnesses -/

section ConcreteWitnesses

/-- Standard Darboux contact space
`ℝ^{2n+1} = EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ`
equipped with `α_0 = dz - ∑_{i=0}^{n-1} y_i dx_i`. -/
def darbouxContactForm (n : ℕ) :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ℝ 1 :=
  TauCeti.innerProductContactForm (EuclideanSpace ℝ (Fin n))

/-- Unfolding lemma for `darbouxContactForm`. -/
theorem darbouxContactForm_def (n : ℕ) :
    darbouxContactForm n = TauCeti.innerProductContactForm (EuclideanSpace ℝ (Fin n)) := by
  unfold darbouxContactForm
  rfl

/-- Coordinate evaluation of `darbouxContactForm n`:
`(dz - ∑ y_i dx_i)(u, v, w) = w - ∑ y_i u_i`. -/
@[simp]
theorem darbouxContactForm_apply (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x) :
    (darbouxContactForm n).1 x ![v] = v.2.2 - ∑ i : Fin n, x.2.1 i * v.1 i :=
  TauCeti.innerProductContactForm_euclideanSpace_apply x v

/-- `darbouxContactForm n` is a contact `1`-form of dimension `2n + 1` for every `n : ℕ`. -/
theorem isContactOneForm_darbouxContactForm (n : ℕ) :
    IsContactOneForm n (darbouxContactForm n) := by
  have hdim : Module.finrank ℝ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) = 2 * n + 1 := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin,
      Module.finrank_self]
    omega
  exact (isContactOneForm_iff_isContactForm hdim (darbouxContactForm n)).mpr
    (TauCeti.isContactForm_innerProductContactForm (EuclideanSpace ℝ (Fin n)))

/-- The Reeb vector field of `darbouxContactForm n` is the constant coordinate field `(0, 0, 1)`.
-/
theorem reebVectorField_darbouxContactForm (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    (darbouxContactForm n).reebVectorField x =
      ((0, 0, (1 : ℝ)) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) := by
  let r : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x :=
    ((0, 0, (1 : ℝ)) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
  change (darbouxContactForm n).reebVectorField x = r
  symm
  refine ((isContactOneForm_darbouxContactForm n).isContactForm.eq_reebVectorField_iff).mpr
    ⟨?_, fun w ↦ ?_⟩
  · rw [darbouxContactForm_def, TauCeti.innerProductContactForm_apply]
    simp [r]
  · rw [darbouxContactForm_def, TauCeti.mextDeriv_innerProductContactForm_apply]
    simp [r]

/-- The canonical `n`-plane `q ↦ (q, 0, 0)` inside standard Darboux space `ℝ^{2n+1}`. -/
def darbouxLegendrianPlane (n : ℕ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ :=
  fun q ↦ (q, 0, 0)

/-- Unfolding lemma for `darbouxLegendrianPlane`. -/
theorem darbouxLegendrianPlane_def (n : ℕ) :
    darbouxLegendrianPlane n = fun q ↦ (q, 0, 0) := by
  unfold darbouxLegendrianPlane
  rfl

/-- Pointwise evaluation of `darbouxLegendrianPlane`. -/
theorem darbouxLegendrianPlane_apply (n : ℕ) (q : EuclideanSpace ℝ (Fin n)) :
    darbouxLegendrianPlane n q = (q, 0, 0) :=
  congrFun (darbouxLegendrianPlane_def n) q

/-- Positive Legendrian witness: `q ↦ (q, 0, 0)` is a Legendrian embedding of `ℝ^n` into
`(ℝ^{2n+1}, ker (dz - ∑ y_i dx_i))` for every `n : ℕ`. -/
theorem isLegendrianEmbedding_darbouxLegendrianPlane (n : ℕ) :
    TauCeti.IsLegendrianEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (darbouxContactForm n).kerDistribution (darbouxLegendrianPlane n) := by
  let V := EuclideanSpace ℝ (Fin n)
  let L : V →L[ℝ] V × V × ℝ :=
    (ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] V × ℝ)
  have hL_eq : darbouxLegendrianPlane n = ⇑L := by
    funext q
    exact darbouxLegendrianPlane_apply n q
  have hsmooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V × V × ℝ) ∞ (darbouxLegendrianPlane n) := by
    rw [hL_eq]
    exact L.contDiff.contMDiff
  have himm : Manifold.IsImmersion 𝓘(ℝ, V) 𝓘(ℝ, V × V × ℝ) ∞
      (darbouxLegendrianPlane n) := by
    refine hsmooth.isImmersion_of_injective_mfderiv (by simp) fun q u v huv ↦ ?_
    rw [hL_eq, L.mfderiv_eq] at huv
    exact congrArg Prod.fst huv
  have hemb : Topology.IsEmbedding (darbouxLegendrianPlane n) := by
    rw [hL_eq]
    exact isEmbedding_prodMkLeft ((0 : V), (0 : ℝ))
  have hhoriz : TauCeti.IsHorizontalMap 𝓘(ℝ, V) (darbouxContactForm n).kerDistribution
      (darbouxLegendrianPlane n) := by
    rw [TauCeti.SmoothForm.isHorizontalMap_kerDistribution_iff_mpullback_eq_zero _ hsmooth]
    apply Subtype.ext
    funext q
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv, TauCeti.SmoothForm.mpullback_apply]
    let w : TangentSpace 𝓘(ℝ, V × V × ℝ) (darbouxLegendrianPlane n q) :=
      L (NormedSpace.fromTangentSpace q (v 0))
    have hm : (fun i : Fin 1 ↦
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V × V × ℝ) (darbouxLegendrianPlane n) q (![v 0] i)) = ![w] := by
      ext i
      fin_cases i
      rw [hL_eq]
      change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V × V × ℝ) L q (v 0) = L (NormedSpace.fromTangentSpace q (v 0))
      rw [L.mfderiv_eq]
      rfl
    rw [hm, darbouxContactForm, TauCeti.innerProductContactForm_apply]
    simp [w, L, darbouxLegendrianPlane_apply]
  have hdim : 2 * Module.finrank ℝ V + 1 = Module.finrank ℝ (V × V × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, two_mul]
    ring
  exact ⟨⟨(isContactOneForm_darbouxContactForm n).isContactForm
      |>.isContactDistribution_kerDistribution,
    himm, hhoriz, hdim⟩, hemb⟩

/-- Orthogonal linear complex structure `v ↦ i • v` on `EuclideanSpace ℂ (Fin (n + 1))`. -/
private def complexEuclideanMulI (n : ℕ) :
    EuclideanSpace ℂ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) where
  toLinearMap :=
    { toFun v := Complex.I • v
      map_add' u v := smul_add Complex.I u v
      map_smul' r v := by
        rw [RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, mul_comm,
          ← smul_smul] }
  norm_map' v := by
    change ‖Complex.I • v‖ = ‖v‖
    rw [norm_smul, Complex.norm_I, one_mul]

/-- Almost complex structure `v ↦ i • v` on `EuclideanSpace ℂ (Fin (n + 1))`. -/
private def complexAlmostComplexStructure (n : ℕ) :
    TauCeti.AlmostComplexStructure (EuclideanSpace ℂ (Fin (n + 1))) where
  toLinearMap := (complexEuclideanMulI n).toLinearMap
  square_neg := by
    ext v j
    simp [complexEuclideanMulI, smul_smul]

/-- The linear symplectic form `ω(u, v) = ⟪i • u, v⟫_ℝ` on `ℂ^{n+1}`. -/
private def complexEuclideanSymplecticForm (n : ℕ) :
    TauCeti.SymplecticForm (EuclideanSpace ℂ (Fin (n + 1))) :=
  (complexAlmostComplexStructure n).symplecticForm fun u v ↦
    (complexEuclideanMulI n).inner_map_map u v

private theorem complexEuclideanSymplecticForm_apply (n : ℕ)
    (u v : EuclideanSpace ℂ (Fin (n + 1))) :
    complexEuclideanSymplecticForm n u v = inner ℝ (Complex.I • u) v :=
  TauCeti.AlmostComplexStructure.symplecticForm_apply
    (J := complexAlmostComplexStructure n)
    (fun x y ↦ (complexEuclideanMulI n).inner_map_map x y) u v

/-- Canonical Liouville contact `1`-form on the odd-dimensional unit sphere
`S^{2n+1} ⊂ EuclideanSpace ℂ (Fin (n + 1))` induced by the radial primitive of
`ω(u, v) = ⟪i • u, v⟫_ℝ`. -/
def complexSphereLiouvilleContactForm (n : ℕ) :
    SmoothForm (𝓡 (2 * n + 1)) (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) ℝ 1 :=
  (complexEuclideanSymplecticForm n).sphereContactForm (2 * n + 1)

/-- Pointwise evaluation of `complexSphereLiouvilleContactForm n`:
`α_{S^{2n+1}}(v) = (1 / 2) * ⟪i • x, d(coe)_x v⟫_ℝ`. -/
@[simp]
theorem complexSphereLiouvilleContactForm_apply (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (v : TangentSpace (𝓡 (2 * n + 1)) x) :
    (complexSphereLiouvilleContactForm n).1 x ![v] =
      2⁻¹ * inner ℝ (Complex.I • (x : EuclideanSpace ℂ (Fin (n + 1))))
        (mvfderiv (𝓡 (2 * n + 1))
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
            EuclideanSpace ℂ (Fin (n + 1))) x v) := by
  rw [complexSphereLiouvilleContactForm, TauCeti.SymplecticForm.sphereContactForm_apply]
  exact congrArg (2⁻¹ * ·) (complexEuclideanSymplecticForm_apply n _ _)

/-- Positive compact boundaryless witness: for every `n : ℕ`, `S^{2n+1} ⊂ ℂ^{n+1}` is compact,
boundaryless, Hausdorff, and carries the Liouville contact `1`-form
`complexSphereLiouvilleContactForm n`. -/
theorem isContactOneForm_complexSphereLiouvilleContactForm (n : ℕ) :
    CompactSpace (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) ∧
      (𝓡 (2 * n + 1)).Boundaryless ∧
      IsContactOneForm n (complexSphereLiouvilleContactForm n) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))) = 2 * n + 1 :=
    finrank_euclideanSpace_fin
  have hc : (complexSphereLiouvilleContactForm n).IsContactForm :=
    (complexEuclideanSymplecticForm n).isContactForm_sphereContactForm (n := 2 * n + 1)
  exact ⟨inferInstance, inferInstance,
    (isContactOneForm_iff_isContactForm hdim (complexSphereLiouvilleContactForm n)).mpr hc⟩

/-- Non-degenerate smooth `1`-parameter family of contact `1`-forms `α_t = e^t α_{S^{2n+1}}` on
`ℝ × S^{2n+1}`, realizing Gray's stability theorem on the compact boundaryless sphere `S^{2n+1}`.
-/
def complexSphereGrayFamily (n : ℕ) :
    SmoothForm (𝓘(ℝ, ℝ).prod (𝓡 (2 * n + 1)))
      (ℝ × sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) ℝ 1 :=
  (complexSphereLiouvilleContactForm n).symplectization

/-- Pointwise evaluation of `complexSphereGrayFamily n` at `(t, x) ∈ ℝ × S^{2n+1}`. -/
theorem complexSphereGrayFamily_apply (n : ℕ)
    (p : ℝ × sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 (2 * n + 1))) p) :
    (complexSphereGrayFamily n).1 p ![v] =
      Real.exp p.1 * (complexSphereLiouvilleContactForm n).1 p.2
        ![(TauCeti.Manifold.tangentSpaceProdEquiv p v).2] :=
  TauCeti.SmoothForm.symplectization_apply (complexSphereLiouvilleContactForm n) p v

/-- Time-`t` slice of `complexSphereGrayFamily n`: `(α_t) = e^t • α_{S^{2n+1}}`. -/
@[simp]
theorem timeSliceOneForm_complexSphereGrayFamily (n : ℕ) (t : ℝ) :
    timeSliceOneForm (complexSphereGrayFamily n) t =
      Real.exp t • complexSphereLiouvilleContactForm n := by
  apply Subtype.ext
  ext x v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  have h1 : MDifferentiableAt (𝓡 (2 * n + 1)) (𝓘(ℝ, ℝ).prod (𝓡 (2 * n + 1)))
      (Prod.mk t) x :=
    ((contMDiff_const (I := 𝓡 (2 * n + 1)) (I' := 𝓘(ℝ, ℝ)) (n := ∞) (c := t)).prodMk
      contMDiff_id x).mdifferentiableAt (by simp)
  have hsnd : (TauCeti.Manifold.tangentSpaceProdEquiv (t, x)
      (mfderiv (𝓡 (2 * n + 1)) (𝓘(ℝ, ℝ).prod (𝓡 (2 * n + 1)))
        (Prod.mk t) x (v 0))).2 = v 0 := by
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
    refine (h1.mfderiv_snd_apply (v 0)).symm.trans ?_
    change mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) id x (v 0) = v 0
    rw [mfderiv_id]
    rfl
  rw [hv, timeSliceOneForm, SmoothForm.mpullback_apply_one, complexSphereGrayFamily_apply, hsnd]
  rfl

/-- Non-vacuity witness for Gray stability on `S^{2n+1}`: every time slice of
`complexSphereGrayFamily n` is a contact `1`-form, and Gray's isotopy gives a coorientation-
preserving contactomorphism from `α_s` to `α_t`. -/
theorem grayStability_complexSphere_family (n : ℕ) (s t : ℝ) :
    (∀ u : ℝ, IsContactOneForm n (timeSliceOneForm (complexSphereGrayFamily n) u)) ∧
      ∃ ψ : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ≃ₘ⟮𝓡 (2 * n + 1), 𝓡 (2 * n + 1)⟯
          sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
        ψ.PreservesCoorientation
          (timeSliceOneForm (complexSphereGrayFamily n) s)
          (timeSliceOneForm (complexSphereGrayFamily n) t) := by
  have hc : ∀ u : ℝ, IsContactOneForm n (timeSliceOneForm (complexSphereGrayFamily n) u) := by
    intro u
    rw [timeSliceOneForm_complexSphereGrayFamily]
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))) = 2 * n + 1 :=
      finrank_euclideanSpace_fin
    exact (isContactOneForm_iff_isContactForm hdim _).mpr
      ((TauCeti.SmoothForm.isContactForm_smul_iff (Real.exp_pos u).ne').mpr
        (isContactOneForm_complexSphereLiouvilleContactForm n).2.2.isContactForm)
  exact ⟨hc, _, preservesCoorientation_grayDiffeomorph_of_isContactOneForm
    (complexSphereGrayFamily n) hc s t⟩

/-- Negative sharpness witness: the zero `1`-form on any nonempty `(2n + 1)`-manifold fails
`IsContactOneForm n`. -/
theorem not_isContactOneForm_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Nonempty M] (n : ℕ) :
    ¬ IsContactOneForm n (0 : SmoothForm I M ℝ 1) := by
  rintro ⟨_, hne⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have hzero : (SmoothForm.wedge (0 : SmoothForm I M ℝ 1)
      ((TauCeti.mextDerivₗ I 1 (0 : SmoothForm I M ℝ 1)).wedgePow n)).1 x = 0 := by
    simp
  exact hne x hzero

/-- Negative sharpness witness: on `ℝ³`, any constant `1`-form `SmoothForm.const A` has
`d(const A) = 0` and therefore fails `IsContactOneForm 1`. -/
theorem not_isContactOneForm_const_R3
    (A : (ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) :
    ¬ IsContactOneForm 1 (SmoothForm.const A) := by
  rintro ⟨_, hne⟩
  have hclosed : TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 1 (SmoothForm.const A) = 0 := by
    apply Subtype.ext
    rw [TauCeti.mextDerivₗ_apply]
    exact (TauCeti.SmoothForm.isClosed_def _).mp (TauCeti.SmoothForm.isClosed_const A)
  have hzero : (SmoothForm.wedge (SmoothForm.const A)
      ((TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 1 (SmoothForm.const A)).wedgePow 1)).1
      (0 : ℝ × ℝ × ℝ) = 0 := by
    rw [hclosed]
    simp [TauCeti.SmoothForm.wedgePow_succ]
  exact hne 0 hzero

end ConcreteWitnesses

end PaperLib.LowDimTopology.Contact

end
