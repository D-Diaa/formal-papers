/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
public import PaperLib.Algebra.KTheory.VoronoiTorsion.HermitianGeodesic
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.Instances.PositiveDefiniteMatrix

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Symmetric-Space Positive Cone, Invariant Cartan Forms, and Cartan's Closedness Theorem

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel`,
`PaperLib.Algebra.KTheory.VoronoiTorsion.HermitianGeodesic`, and
`PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar`, the archimedean symmetric-space
positive-definite cone `ArchPosCone F₀ N` and the canonical smooth lift of $K_\infty$-invariant
Cartan alternating forms:

1. **Symmetric-Space Cone and Invariant Forms**:
   defines `archCompactSubgroup`, `ArchHermSpace`, `tracelessHerm`, `ArchCartanSpace`,
   `archCartanIncl`, `InvCartanForm`, `invCartanWedge`, `cartanProj`, `ArchPosCone` (linked to
   `HermitianGeodesic.PosHerm` and convex via `HermitianGeodesic.posHerm_linComb`), and the left
   action `archConeAct`.
2. **Smooth Lift `invSmoothForm`, Cartan's Closedness, and Contractibility**:
   lifts every $\varphi \in \mathrm{InvCartanForm}\ F_0\ N\ q$ to a smooth $G$-invariant,
   scaling-invariant, wedge-multiplicative differential form `invSmoothForm φ`, proves
   Cartan's theorem `mextDerivₗ_invSmoothForm_eq_zero` via $P \mapsto P^{-1}$, and constructs the
   global exponential diffeomorphism `archConeExpDiffeomorph` proving
   `subsingleton_deRhamCohomology_archPosCone`.
3. **Block-Diagonal Embeddings, Determinant-Normalization Homotopy, and Pullbacks**:
   defines `archCartanUpperLeft`, `archCartanBlockDouble`, `invCartanUpperLeftPullback`,
   `invCartanBlockDoublePullback`, `archConeBlockDouble`, `archConeUpperLeft`, and
   `archConeDetHomotopy`, proving exact smooth-form pullbacks under doubling and under
   determinant-normalized upper-left stabilization (`1 ≤ N`).
-/

public noncomputable section

open Bundle Filter Function Matrix NumberField Set TopologicalSpace Topology
open PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.VoronoiTorsion.HermitianGeodesic
open TauCeti
open scoped BigOperators ContDiff Manifold Matrix MatrixGroups
  Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel

namespace PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### 1. Local Finite-Dimensional Operator and Open-Manifold Helpers -/
private def selfAdjointOne (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) := ⟨1, IsSelfAdjoint.one _⟩
private def selfAdjointValL (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) →L[ℝ] Matrix (Fin N) (Fin N) 𝕜 :=
  (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜)).subtypeL
private def toSelfAdjointL (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) →L[ℝ]
      selfAdjoint (Matrix (Fin N) (Fin N) 𝕜) :=
  { toFun := fun X ↦ ⟨X.1, X.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_induced_rng.2 continuous_subtype_val }
private def ofSelfAdjointL (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    selfAdjoint (Matrix (Fin N) (Fin N) 𝕜) →L[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) :=
  { toFun := fun X ↦ ⟨X.1, X.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_induced_rng.2 continuous_subtype_val }
private def selfAdjointProjL (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) :=
  (ofSelfAdjointL 𝕜 N).comp (selfAdjointPartL ℝ (Matrix (Fin N) (Fin N) 𝕜))
private theorem selfAdjointProjL_val_of_isSelfAdjoint {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    {X : Matrix (Fin N) (Fin N) 𝕜} (hX : IsSelfAdjoint X) : (selfAdjointProjL 𝕜 N X).1 = X :=
  congrArg Subtype.val (hX.selfAdjointPart_apply ℝ)
private def clmPiL {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ι → (E →L[ℝ] F)) →L[ℝ] (E →L[ℝ] (ι → F)) :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.pi
      map_add' := fun _ _ ↦ by ext _ _; rfl
      map_smul' := fun _ _ ↦ by ext _ _; rfl }
    1 (fun f ↦ by
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ ?_
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg f) (norm_nonneg x))]
      exact fun i ↦ ((f i).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (norm_le_pi_norm f i) (norm_nonneg x)))
private def clmProdL {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] :
    ((E →L[ℝ] A) × (E →L[ℝ] B)) →L[ℝ] (E →L[ℝ] A × B) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ p.1.prod p.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun p ↦ by
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun x ↦ max_le
        ((p.1.le_opNorm x).trans (mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg x)))
        ((p.2.le_opNorm x).trans (mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg x))))
private def clmPostCompL {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : A →L[ℝ] B) : (E →L[ℝ] A) →L[ℝ] (E →L[ℝ] B) :=
  LinearMap.mkContinuous
    { toFun := T.comp, map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ map_add T _ _
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ map_smul T _ _ }
    ‖T‖ (fun f ↦ ContinuousLinearMap.opNorm_comp_le T f)
private theorem contDiffOn_clmPi {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E}
    {f : ι → E → (E →L[ℝ] F)} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) s) :
    ContDiffOn ℝ ∞ (fun x ↦ ContinuousLinearMap.pi (fun i ↦ f i x)) s :=
  (clmPiL (ι := ι) (E := E) (F := F)).contDiff.comp_contDiffOn (contDiffOn_pi.2 hf)
private theorem contDiffOn_postComp_prod {E A B C : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C] {s : Set E}
    {f : E → (E →L[ℝ] A)} {g : E → (E →L[ℝ] B)} (hf : ContDiffOn ℝ ∞ f s)
    (hg : ContDiffOn ℝ ∞ g s) (T : A × B →L[ℝ] C) :
    ContDiffOn ℝ ∞ (fun x ↦ T.comp ((f x).prod (g x))) s :=
  (clmPostCompL (E := E) T).contDiff.comp_contDiffOn
    ((clmProdL (E := E) (A := A) (B := B)).contDiff.comp_contDiffOn (hf.prodMk hg))
section AltHelpers
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
private theorem contDiffOn_compCLM_fixed {q : ℕ} {s : Set E}
    {L : E → (E →L[ℝ] F)} (hL : ContDiffOn ℝ ∞ L s) (ψ : F [⋀^Fin q]→L[ℝ] ℝ) :
    ContDiffOn ℝ ∞ (fun x ↦ ψ.compContinuousLinearMap (L x)) s :=
  ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (E := E) (F := F)
    (G := ℝ) (ι := Fin q) ∞).comp_contDiffOn hL).clm_apply contDiffOn_const
private theorem compCLM_toContinuous_apply [FiniteDimensional ℝ F] {q : ℕ}
    (φ : F [⋀^Fin q]→ₗ[ℝ] ℝ) (L : E →L[ℝ] F) (v : Fin q → E) :
    (AlternatingMap.toContinuousAlternatingMap φ).compContinuousLinearMap L v =
      φ (fun i ↦ L (v i)) := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    AlternatingMap.coe_toContinuousAlternatingMap]; rfl
private theorem compCLM_toContinuous_add [FiniteDimensional ℝ F] {q : ℕ}
    (φ₁ φ₂ : F [⋀^Fin q]→ₗ[ℝ] ℝ) (L : E →L[ℝ] F) :
    (AlternatingMap.toContinuousAlternatingMap (φ₁ + φ₂)).compContinuousLinearMap L =
      (AlternatingMap.toContinuousAlternatingMap φ₁).compContinuousLinearMap L +
      (AlternatingMap.toContinuousAlternatingMap φ₂).compContinuousLinearMap L := by
  rw [map_add]; ext v; rfl
private theorem compCLM_toContinuous_smul [FiniteDimensional ℝ F] {q : ℕ}
    (c : ℝ) (φ : F [⋀^Fin q]→ₗ[ℝ] ℝ) (L : E →L[ℝ] F) :
    (AlternatingMap.toContinuousAlternatingMap (c • φ)).compContinuousLinearMap L =
      c • (AlternatingMap.toContinuousAlternatingMap φ).compContinuousLinearMap L := by
  rw [map_smul]; ext v; rfl
private theorem wedge_toAlternatingMap_apply [FiniteDimensional ℝ F] {p q : ℕ}
    (α : F [⋀^Fin p]→ₗ[ℝ] ℝ) (β : F [⋀^Fin q]→ₗ[ℝ] ℝ) (v : Fin (p + q) → F) :
    (((AlternatingMap.toContinuousAlternatingMap α).wedge
      (AlternatingMap.toContinuousAlternatingMap β)).toAlternatingMap) v =
    (((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹) •
      ∑ σ : Equiv.Perm (Fin (p + q)), Equiv.Perm.sign σ •
        (α (fun i ↦ v (σ (Fin.castAdd q i))) * β (fun j ↦ v (σ (Fin.natAdd p j)))) := by
  change ((AlternatingMap.toContinuousAlternatingMap α).wedge
      (AlternatingMap.toContinuousAlternatingMap β)) v = _
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
  simp only [ContinuousLinearMap.mul_apply', AlternatingMap.coe_toContinuousAlternatingMap]
end AltHelpers

section OpenManifoldHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Opens E}

private def toAmb {x : U} (v : TangentSpace 𝓘(ℝ, E) x) : E := v
private def ofAmb (x : U) (v : E) : TangentSpace 𝓘(ℝ, E) x := v

private theorem mfderiv_openSubmanifold_apply {f : U → U} {A : E → E} {L : E →L[ℝ] E}
    {x : U} (hcomp : ∀ y : U, (f y : E) = A y.1) (hA : HasFDerivAt A L x.1)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    toAmb (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v) = L (toAmb v) := by
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v : E) = L (v : E)
  rw [← Manifold.mfderiv_subtype_val_comp_apply (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)),
    show (Subtype.val : U → E) ∘ f = A ∘ Subtype.val from funext hcomp,
    Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)),
    mfderiv_eq_fderiv, hA.fderiv]; rfl

private theorem mpullback_apply_eq_eval {f : U → U}
    (hf_md : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) {x y : U} (hxy : f x = y) {r : ℕ}
    (η : SmoothForm 𝓘(ℝ, E) U ℝ r) (u : Fin r → TangentSpace 𝓘(ℝ, E) x)
    (w : Fin r → TangentSpace 𝓘(ℝ, E) y)
    (hderiv : ∀ i, toAmb (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (u i)) = toAmb (w i)) :
    (SmoothForm.mpullback f hf_md η).1 x u = η.1 y w := by
  rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
  cases hxy; exact congrArg (η.1 (f x)) (funext hderiv)

private theorem smoothForm_wedge_eval_eq {p q : ℕ}
    (η₁ : SmoothForm 𝓘(ℝ, E) U ℝ p) (η₂ : SmoothForm 𝓘(ℝ, E) U ℝ q)
    (η₃ : SmoothForm 𝓘(ℝ, E) U ℝ (p + q))
    (h : ∀ (x : U) (v : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x),
      η₃.1 x v =
        (((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹) •
          ∑ σ : Equiv.Perm (Fin (p + q)), Equiv.Perm.sign σ •
            (η₁.1 x (fun i ↦ v (σ (Fin.castAdd q i))) *
             η₂.1 x (fun j ↦ v (σ (Fin.natAdd p j))))) :
    η₃ = SmoothForm.wedge η₁ η₂ := by
  ext x v; rw [h x v, SmoothForm.wedge_apply]

private theorem mpullback_comm_of_invariant {f f' s : U → U}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f')
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s) (hcomm : s ∘ f = f' ∘ s) {q : ℕ}
    (η : SmoothForm 𝓘(ℝ, E) U ℝ q) (hinv : SmoothForm.mpullback f' hf' η = η) :
    SmoothForm.mpullback f hf (SmoothForm.mpullback s hs η) = SmoothForm.mpullback s hs η :=
  (SmoothForm.mpullback_mpullback_of_comp_eq hf hs hs hf' hcomm η).trans (by rw [hinv])

private theorem mextDerivₗ_mpullback_smul {s : U → U}
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s) {q : ℕ} (c : ℝ)
    (η : SmoothForm 𝓘(ℝ, E) U ℝ q) (h : SmoothForm.mpullback s hs η = c • η) :
    SmoothForm.mpullback s hs (mextDerivₗ 𝓘(ℝ, E) q η) = c • mextDerivₗ 𝓘(ℝ, E) q η := by
  rw [← SmoothForm.mextDerivₗ_mpullback, h, map_smul]

private theorem mextDerivₗ_mpullback_eq {f : U → U}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) {q : ℕ} (η : SmoothForm 𝓘(ℝ, E) U ℝ q)
    (h : SmoothForm.mpullback f hf η = η) :
    SmoothForm.mpullback f hf (mextDerivₗ 𝓘(ℝ, E) q η) = mextDerivₗ 𝓘(ℝ, E) q η := by
  rw [← SmoothForm.mextDerivₗ_mpullback, h]

private theorem smoothForm_eval_eq_zero_of_neg_pow {s : U → U}
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s) {x : U} {q : ℕ}
    (ξ : SmoothForm 𝓘(ℝ, E) U ℝ (q + 1))
    (hpull : SmoothForm.mpullback s hs ξ = (-1 : ℝ) ^ q • ξ)
    (heval : ∀ u : Fin (q + 1) → TangentSpace 𝓘(ℝ, E) x,
      (SmoothForm.mpullback s hs ξ).1 x u = (-1 : ℝ) ^ (q + 1) * ξ.1 x u) : ξ.1 x = 0 := by
  ext v; change ξ.1 x v = 0
  have heq := congrArg (fun η : SmoothForm 𝓘(ℝ, E) U ℝ (q + 1) ↦ η.1 x v) hpull
  rw [heval v] at heq
  simp only [Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, pow_succ] at heq
  have hmul : (-1 : ℝ) ^ q * (2 * ξ.1 x v) = 0 := by linarith
  rcases mul_eq_zero.1 hmul with h0 | h0
  · exact False.elim (pow_ne_zero q (by norm_num) h0)
  · linarith

end OpenManifoldHelpers

private theorem subsingleton_deRhamCohomology_of_diffeomorph {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    (Φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (q : ℕ) :
    Subsingleton (deRhamCohomology 𝓘(ℝ, E) M (q + 1)) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective _ _ c
  rw [deRhamCohomology.mk_eq_zero_iff, exactForms_succ, LinearMap.mem_range]
  have hpull_cl : SmoothForm.mpullback Φ Φ.contMDiff φ.1 ∈
      closedForms 𝓘(ℝ, E) E (q + 1) := by
    rw [mem_closedForms_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mpullback,
      (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1 φ.2, map_zero]
  rw [← exactForms_succ_eq_closedForms_normedSpace, exactForms_succ,
    LinearMap.mem_range] at hpull_cl
  obtain ⟨α, hα⟩ := hpull_cl
  exact ⟨SmoothForm.mpullback Φ.symm Φ.symm.contMDiff α, by
    rw [SmoothForm.mextDerivₗ_mpullback, hα, SmoothForm.mpullback_symm_mpullback]⟩

/-! ### 2. Symmetric-Space Cone, Invariant Cartan Forms, and Smooth Lift -/

section SymmetricSpace

variable {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}

variable (F₀ N) in
/-- Maximal compact subgroup $K_\infty = \prod_{w \text{ real}} \mathrm{SO}_N(\mathbb{R}) \times
\prod_{w \text{ cpx}} \mathrm{SU}_N(\mathbb{C})$ of `ArchProd F₀ N`
(`\label{def:br-scf-carriers}`). -/
def archCompactSubgroup : Subgroup (ArchProd F₀ N) where
  carrier := { g | (∀ w : RealPlace F₀, (g.1 w).1 ∈ Matrix.unitaryGroup (Fin N) ℝ) ∧
    (∀ w : ComplexPlace F₀, (g.2 w).1 ∈ Matrix.unitaryGroup (Fin N) ℂ) }
  one_mem' := ⟨fun _ ↦ one_mem _, fun _ ↦ one_mem _⟩
  mul_mem' ha hb := ⟨fun w ↦ mul_mem (ha.1 w) (hb.1 w), fun w ↦ mul_mem (ha.2 w) (hb.2 w)⟩
  inv_mem' hg := ⟨fun w ↦ sl_inv_mem_unitary (hg.1 w), fun w ↦ sl_inv_mem_unitary (hg.2 w)⟩

omit [NumberField F₀] in
/-- Membership characterization for `archCompactSubgroup F₀ N`
(`\label{def:br-scf-carriers}`). -/
@[simp]
theorem mem_archCompactSubgroup (g : ArchProd F₀ N) :
    g ∈ archCompactSubgroup F₀ N ↔
      (∀ w : RealPlace F₀, (g.1 w).1 ∈ Matrix.unitaryGroup (Fin N) ℝ) ∧
      (∀ w : ComplexPlace F₀, (g.2 w).1 ∈ Matrix.unitaryGroup (Fin N) ℂ) := by rfl

/-- Real subspace of traceless Hermitian $N \times N$ matrices over `𝕜`
(`\label{def:br-scf-carriers}`). -/
def tracelessHerm (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    Submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) where
  carrier := { X | IsSelfAdjoint X ∧ X.trace = 0 }
  zero_mem' := ⟨IsSelfAdjoint.zero _, Matrix.trace_zero _ _⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, by simp [Matrix.trace_add, ha.2, hb.2]⟩
  smul_mem' c _ ha :=
    ⟨by rw [IsSelfAdjoint, star_smul, star_trivial]; exact congrArg (c • ·) ha.1,
     by rw [Matrix.trace_smul, ha.2, smul_zero]⟩

/-- Membership characterization for `tracelessHerm 𝕜 N` (`\label{def:br-scf-carriers}`). -/
@[simp]
theorem mem_tracelessHerm {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (X : Matrix (Fin N) (Fin N) 𝕜) :
    X ∈ tracelessHerm 𝕜 N ↔ IsSelfAdjoint X ∧ X.trace = 0 := Iff.rfl

variable (F₀ N) in
/-- Ambient real normed space of tuples of real symmetric and complex Hermitian $N \times N$
matrices across all infinite places of `F₀` (`\label{def:br-scf-carriers}`). -/
abbrev ArchHermSpace : Type _ :=
  (RealPlace F₀ → selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) ×
    (ComplexPlace F₀ → selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ))

variable (F₀ N) in
/-- Cartan tangent space $\mathfrak{p}$ of traceless Hermitian tuples across infinite places
(`\label{def:br-scf-carriers}`). -/
abbrev ArchCartanSpace : Type _ :=
  (RealPlace F₀ → tracelessHerm ℝ N) × (ComplexPlace F₀ → tracelessHerm ℂ N)

variable (F₀ N) in
/-- Canonical inclusion of `ArchCartanSpace F₀ N` into `ArchHermSpace F₀ N`
(`\label{def:br-scf-carriers}`). -/
def archCartanIncl : ArchCartanSpace F₀ N →L[ℝ] ArchHermSpace F₀ N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V ↦
        (fun w ↦ ⟨(V.1 w).1, (V.1 w).2.1⟩, fun w ↦ ⟨(V.2 w).1, (V.2 w).2.1⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Linear action $V \mapsto (g_w V_w g_w^*)_w$ of `ArchProd F₀ N` on `ArchHermSpace F₀ N`
(`\label{def:br-scf-carriers}`). -/
def archHermAct (g : ArchProd F₀ N) : ArchHermSpace F₀ N →L[ℝ] ArchHermSpace F₀ N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V ↦
        (fun w ↦ ⟨(g.1 w).1 * (V.1 w).1 * (g.1 w).1ᴴ,
            isSelfAdjoint_conj (g.1 w).1 (V.1 w).2⟩,
         fun w ↦ ⟨(g.2 w).1 * (V.2 w).1 * (g.2 w).1ᴴ,
            isSelfAdjoint_conj (g.2 w).1 (V.2 w).2⟩)
      map_add' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul]))
        (funext fun _ ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul]))
      map_smul' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ Subtype.ext (by simp)) (funext fun _ ↦ Subtype.ext (by simp)) }

/-- Real-place matrix evaluation of `archHermAct` (`\label{def:br-scf-carriers}`). -/
theorem archHermAct_fst_val (g : ArchProd F₀ N) (V : ArchHermSpace F₀ N) (w : RealPlace F₀) :
    ((archHermAct g V).1 w).1 = (g.1 w).1 * (V.1 w).1 * (g.1 w).1ᴴ := by rfl

/-- Complex-place matrix evaluation of `archHermAct` (`\label{def:br-scf-carriers}`). -/
theorem archHermAct_snd_val (g : ArchProd F₀ N) (V : ArchHermSpace F₀ N) (w : ComplexPlace F₀) :
    ((archHermAct g V).2 w).1 = (g.2 w).1 * (V.2 w).1 * (g.2 w).1ᴴ := by rfl

/-- Identity law `archHermAct 1 V = V` (`\label{lem:br-scf-poscone}`). -/
theorem archHermAct_one (V : ArchHermSpace F₀ N) : archHermAct (1 : ArchProd F₀ N) V = V :=
  Prod.ext
    (funext fun w ↦ Subtype.ext (by
      change (1 : Matrix.SpecialLinearGroup (Fin N) ℝ).1 * (V.1 w).1 *
        (1 : Matrix.SpecialLinearGroup (Fin N) ℝ).1ᴴ = (V.1 w).1; simp))
    (funext fun w ↦ Subtype.ext (by
      change (1 : Matrix.SpecialLinearGroup (Fin N) ℂ).1 * (V.2 w).1 *
        (1 : Matrix.SpecialLinearGroup (Fin N) ℂ).1ᴴ = (V.2 w).1; simp))

/-- Multiplicativity `archHermAct (g * h) V = archHermAct g (archHermAct h V)`
(`\label{lem:br-scf-poscone}`). -/
theorem archHermAct_mul (g h : ArchProd F₀ N) (V : ArchHermSpace F₀ N) :
    archHermAct (g * h) V = archHermAct g (archHermAct h V) :=
  Prod.ext
    (funext fun w ↦ Subtype.ext (by
      change ((g.1 w).1 * (h.1 w).1) * (V.1 w).1 * ((g.1 w).1 * (h.1 w).1)ᴴ =
        (g.1 w).1 * ((h.1 w).1 * (V.1 w).1 * (h.1 w).1ᴴ) * (g.1 w).1ᴴ; simp [Matrix.mul_assoc]))
    (funext fun w ↦ Subtype.ext (by
      change ((g.2 w).1 * (h.2 w).1) * (V.2 w).1 * ((g.2 w).1 * (h.2 w).1)ᴴ =
        (g.2 w).1 * ((h.2 w).1 * (V.2 w).1 * (h.2 w).1ᴴ) * (g.2 w).1ᴴ
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]))

/-- Adjoint conjugation action of `archCompactSubgroup F₀ N` on `ArchCartanSpace F₀ N`
(`\label{def:br-scf-carriers}`). -/
def archCartanAct (k : archCompactSubgroup F₀ N) :
    ArchCartanSpace F₀ N →ₗ[ℝ] ArchCartanSpace F₀ N where
  toFun V :=
    (fun w ↦ ⟨(k.1.1 w).1 * (V.1 w).1 * (k.1.1 w).1ᴴ,
        ⟨isSelfAdjoint_conj (k.1.1 w).1 (V.1 w).2.1, by
          have hk : (k.1.1 w).1ᴴ * (k.1.1 w).1 = 1 := Matrix.mem_unitaryGroup_iff'.1 (k.2.1 w)
          rw [Matrix.trace_mul_cycle, hk, one_mul, (V.1 w).2.2]⟩⟩,
     fun w ↦ ⟨(k.1.2 w).1 * (V.2 w).1 * (k.1.2 w).1ᴴ,
        ⟨isSelfAdjoint_conj (k.1.2 w).1 (V.2 w).2.1, by
          have hk : (k.1.2 w).1ᴴ * (k.1.2 w).1 = 1 := Matrix.mem_unitaryGroup_iff'.1 (k.2.2 w)
          rw [Matrix.trace_mul_cycle, hk, one_mul, (V.2 w).2.2]⟩⟩)
  map_add' _ _ := Prod.ext
    (funext fun _ ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul]))
    (funext fun _ ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul]))
  map_smul' _ _ := Prod.ext
    (funext fun _ ↦ Subtype.ext (by simp)) (funext fun _ ↦ Subtype.ext (by simp))

omit [NumberField F₀] in
/-- Real-place matrix evaluation of `archCartanAct` (`\label{def:br-scf-carriers}`). -/
@[simp]
theorem archCartanAct_fst_val (k : archCompactSubgroup F₀ N) (V : ArchCartanSpace F₀ N)
    (w : RealPlace F₀) :
    ((archCartanAct k V).1 w).1 = (k.1.1 w).1 * (V.1 w).1 * (k.1.1 w).1ᴴ := by rfl

omit [NumberField F₀] in
/-- Complex-place matrix evaluation of `archCartanAct` (`\label{def:br-scf-carriers}`). -/
@[simp]
theorem archCartanAct_snd_val (k : archCompactSubgroup F₀ N) (V : ArchCartanSpace F₀ N)
    (w : ComplexPlace F₀) :
    ((archCartanAct k V).2 w).1 = (k.1.2 w).1 * (V.2 w).1 * (k.1.2 w).1ᴴ := by rfl

variable (F₀ N) in
/-- The space $\mathrm{Hom}_{K_\infty}(\Lambda^q \mathfrak{p}, \mathbb{R})$ of $K_\infty$-invariant
real alternating $q$-forms on `ArchCartanSpace F₀ N` (`\label{def:br-scf-carriers}`). -/
def InvCartanForm (q : ℕ) :
    Submodule ℝ (AlternatingMap ℝ (ArchCartanSpace F₀ N) ℝ (Fin q)) where
  carrier := { φ | ∀ (k : archCompactSubgroup F₀ N) (v : Fin q → ArchCartanSpace F₀ N),
    φ (fun i ↦ archCartanAct k (v i)) = φ v }
  zero_mem' := fun _ _ ↦ rfl
  add_mem' ha hb k v := by simp [ha k v, hb k v]
  smul_mem' c _ ha k v := by simp [ha k v]

omit [NumberField F₀] in
/-- Membership characterization for `InvCartanForm F₀ N q` (`\label{def:br-scf-carriers}`). -/
@[simp]
theorem mem_invCartanForm {q : ℕ} (φ : AlternatingMap ℝ (ArchCartanSpace F₀ N) ℝ (Fin q)) :
    φ ∈ InvCartanForm F₀ N q ↔
      ∀ (k : archCompactSubgroup F₀ N) (v : Fin q → ArchCartanSpace F₀ N),
        φ (fun i ↦ archCartanAct k (v i)) = φ v := by rfl

/-- Exterior wedge product on `InvCartanForm F₀ N` (`\label{def:br-scf-carriers}`). -/
def invCartanWedge {p q : ℕ}
    (α : InvCartanForm F₀ N p) (β : InvCartanForm F₀ N q) : InvCartanForm F₀ N (p + q) :=
  ⟨((AlternatingMap.toContinuousAlternatingMap α.1).wedge
      (AlternatingMap.toContinuousAlternatingMap β.1)).toAlternatingMap, by
    intro k v
    let L : ArchCartanSpace F₀ N →L[ℝ] ArchCartanSpace F₀ N :=
      (archCartanAct k).toContinuousLinearMap
    have hinv {r : ℕ} (φ : InvCartanForm F₀ N r) :
        (AlternatingMap.toContinuousAlternatingMap φ.1).compContinuousLinearMap L =
          AlternatingMap.toContinuousAlternatingMap φ.1 :=
      ContinuousAlternatingMap.ext fun u ↦ by
        rw [compCLM_toContinuous_apply, AlternatingMap.coe_toContinuousAlternatingMap]
        exact φ.2 k u
    have hw := ContinuousAlternatingMap.wedge_compContinuousLinearMap L
      (AlternatingMap.toContinuousAlternatingMap α.1)
      (AlternatingMap.toContinuousAlternatingMap β.1)
    rw [hinv α, hinv β] at hw
    exact congrArg (fun f : ArchCartanSpace F₀ N [⋀^Fin (p + q)]→L[ℝ] ℝ ↦ f v)
      hw.symm⟩

private theorem im_trace_selfAdjoint_cpx {N : ℕ}
    (X : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    Complex.im (X.1 : Matrix (Fin N) (Fin N) ℂ).trace = 0 := by
  rw [Matrix.trace, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Complex.conj_eq_iff_im.mp ?_
  simpa [Matrix.diag_apply, Matrix.conjTranspose_apply] using
    congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i i)
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2)

variable (F₀ N) in
/-- Trace-removing continuous linear projection from `ArchHermSpace F₀ N` onto
`ArchCartanSpace F₀ N` (`\label{def:br-scf-carriers}`). -/
def cartanProj : ArchHermSpace F₀ N →L[ℝ] ArchCartanSpace F₀ N :=
  if hN : N = 0 then 0
  else
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦
          (fun w ↦ ⟨(X.1 w).1 - ((X.1 w).1.trace / (N : ℝ)) • (1 : Matrix _ _ ℝ),
              ⟨(X.1 w - ((X.1 w).1.trace / (N : ℝ)) • selfAdjointOne ℝ N).2, by
                rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
                  smul_eq_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN), sub_self]⟩⟩,
           fun w ↦ ⟨(X.2 w).1 -
                (Complex.re (X.2 w).1.trace / (N : ℝ)) • (1 : Matrix _ _ ℂ),
              ⟨(X.2 w - (Complex.re (X.2 w).1.trace / (N : ℝ)) • selfAdjointOne ℂ N).2, by
                rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
                  Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast,
                  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]
                apply Complex.ext <;> simp [im_trace_selfAdjoint_cpx (X.2 w)]⟩⟩)
        map_add' := fun _ _ ↦ Prod.ext
          (funext fun _ ↦ Subtype.ext (by
            simp only [Prod.fst_add, Pi.add_apply, Submodule.coe_add, Matrix.trace_add,
              add_div, add_smul]; abel))
          (funext fun _ ↦ Subtype.ext (by
            simp only [Prod.snd_add, Pi.add_apply, Submodule.coe_add, Matrix.trace_add,
              Complex.add_re, add_div, add_smul]; abel))
        map_smul' := fun _ _ ↦ Prod.ext
          (funext fun _ ↦ Subtype.ext (by
            simp only [Prod.smul_fst, Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply,
              Matrix.trace_smul, smul_eq_mul, mul_div_assoc, mul_smul, smul_sub]))
          (funext fun _ ↦ Subtype.ext (by
            simp only [Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply,
              Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
              mul_div_assoc, mul_smul, smul_sub])) }

private theorem cartanProj_apply_mem (X : ArchCartanSpace F₀ N) :
    cartanProj F₀ N (archCartanIncl F₀ N X) = X := by
  by_cases hN : N = 0
  · subst hN
    exact Prod.ext (funext fun _ ↦ Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i))
      (funext fun _ ↦ Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i))
  · exact Prod.ext
      (funext fun w ↦ Subtype.ext (by simp [cartanProj, archCartanIncl, hN, (X.1 w).2.2]))
      (funext fun w ↦ Subtype.ext (by simp [cartanProj, archCartanIncl, hN, (X.2 w).2.2]))

private theorem unitary_conj_sub_smul_one {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {U X : Matrix (Fin N) (Fin N) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin N) 𝕜) (c : ℝ) :
    U * X * Uᴴ - c • (1 : Matrix (Fin N) (Fin N) 𝕜) = U * (X - c • 1) * Uᴴ := by
  have h1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, h1]

private theorem cartanProj_archHermAct_compact (k : archCompactSubgroup F₀ N)
    (X : ArchHermSpace F₀ N) :
    cartanProj F₀ N (archHermAct k.1 X) = archCartanAct k (cartanProj F₀ N X) := by
  by_cases hN : N = 0
  · subst hN; simp [cartanProj]
  · refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
    · have hU : (k.1.1 w).1ᴴ * (k.1.1 w).1 = 1 := Matrix.mem_unitaryGroup_iff'.1 (k.2.1 w)
      simp only [cartanProj, hN, ↓reduceDIte, archHermAct, archCartanAct,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.trace_mul_cycle, hU, one_mul, unitary_conj_sub_smul_one (k.2.1 w)]
    · have hU : (k.1.2 w).1ᴴ * (k.1.2 w).1 = 1 := Matrix.mem_unitaryGroup_iff'.1 (k.2.2 w)
      simp only [cartanProj, hN, ↓reduceDIte, archHermAct, archCartanAct,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.trace_mul_cycle, hU, one_mul, unitary_conj_sub_smul_one (k.2.2 w)]

/-- Equivalence between `Matrix.PosDef` over `ℂ` and `HermitianGeodesic.PosHerm`
(`\label{lem:br-scf-poscone}`). -/
theorem posDef_iff_posHerm {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) : P.PosDef ↔ PosHerm P := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, posHerm_iff]
  exact ⟨fun ⟨hH, hpos⟩ ↦ ⟨hH, fun v hv ↦ (Complex.pos_iff.1 (hpos hv)).1⟩,
    fun ⟨hH, hpos⟩ ↦ ⟨hH, fun {v} hv ↦
      Complex.pos_iff.2 ⟨hpos v hv, (hH.im_star_dotProduct_mulVec_self v).symm⟩⟩⟩

variable (F₀ N) in
/-- Open positive-definite symmetric-space cone inside `ArchHermSpace F₀ N`
(`\label{def:br-scf-cone}`). -/
def archPosConeOpens : Opens (ArchHermSpace F₀ N) :=
  ⟨{ P : ArchHermSpace F₀ N |
      (∀ w : RealPlace F₀, (P.1 w : Matrix (Fin N) (Fin N) ℝ).PosDef) ∧
      (∀ w : ComplexPlace F₀, (P.2 w : Matrix (Fin N) (Fin N) ℂ).PosDef) }, by
    have hR : { P : ArchHermSpace F₀ N |
        ∀ w : RealPlace F₀, (P.1 w : Matrix (Fin N) (Fin N) ℝ).PosDef } =
        ⋂ w : RealPlace F₀, ((toSelfAdjointL ℝ N) ∘
          (fun f : RealPlace F₀ → _ ↦ f w) ∘ Prod.fst) ⁻¹'
          {A | (A : Matrix (Fin N) (Fin N) ℝ).PosDef} := by
      ext P; simp [toSelfAdjointL]
    have hC : { P : ArchHermSpace F₀ N |
        ∀ w : ComplexPlace F₀, (P.2 w : Matrix (Fin N) (Fin N) ℂ).PosDef } =
        ⋂ w : ComplexPlace F₀, ((toSelfAdjointL ℂ N) ∘
          (fun f : ComplexPlace F₀ → _ ↦ f w) ∘ Prod.snd) ⁻¹'
          {A | (A : Matrix (Fin N) (Fin N) ℂ).PosDef} := by
      ext P; simp [toSelfAdjointL]
    exact (hR ▸ isOpen_iInter_of_finite fun w ↦
      (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin N) (𝕜 := ℝ)).preimage
        ((toSelfAdjointL ℝ N).continuous.comp ((continuous_apply w).comp continuous_fst))).inter
      (hC ▸ isOpen_iInter_of_finite fun w ↦
      (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin N) (𝕜 := ℂ)).preimage
        ((toSelfAdjointL ℂ N).continuous.comp ((continuous_apply w).comp continuous_snd)))⟩

/-- Membership characterization for `archPosConeOpens F₀ N` (`\label{def:br-scf-cone}`). -/
@[simp]
theorem mem_archPosConeOpens (P : ArchHermSpace F₀ N) :
    P ∈ archPosConeOpens F₀ N ↔
      (∀ w : RealPlace F₀, (P.1 w : Matrix (Fin N) (Fin N) ℝ).PosDef) ∧
      (∀ w : ComplexPlace F₀, (P.2 w : Matrix (Fin N) (Fin N) ℂ).PosDef) := Iff.rfl

variable (F₀ N) in
/-- The open symmetric-space positive cone manifold `ArchPosCone F₀ N`
(`\label{def:br-scf-cone}`). -/
abbrev ArchPosCone : Type _ := ↥(archPosConeOpens F₀ N)

variable (F₀ N) in
/-- Identity basepoint $I \in \mathrm{ArchPosCone}\ F_0\ N$ (`\label{def:br-scf-cone}`). -/
def archConeBasepoint : ArchPosCone F₀ N :=
  ⟨(fun _ ↦ selfAdjointOne ℝ N, fun _ ↦ selfAdjointOne ℂ N),
    ⟨fun _ ↦ Matrix.PosDef.one, fun _ ↦ Matrix.PosDef.one⟩⟩
/-- Real-place matrix evaluation of `archConeBasepoint` (`\label{def:br-scf-cone}`). -/
theorem archConeBasepoint_fst_val (w : RealPlace F₀) :
    ((archConeBasepoint F₀ N).1.1 w).1 = 1 := by rfl
/-- Complex-place matrix evaluation of `archConeBasepoint` (`\label{def:br-scf-cone}`). -/
theorem archConeBasepoint_snd_val (w : ComplexPlace F₀) :
    ((archConeBasepoint F₀ N).1.2 w).1 = 1 := by rfl
variable (F₀ N) in
/-- Convexity of `archPosConeOpens F₀ N`, via `HermitianGeodesic.posHerm_linComb` at complex
places (`\label{lem:br-scf-poscone}`). -/
theorem convex_archPosConeOpens :
    Convex ℝ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := by
  intro P hP Q hQ a b ha hb hab
  refine ⟨fun w ↦ TauCeti.convex_setOfPred_posDef (hP.1 w) (hQ.1 w) ha hb hab, fun w ↦ ?_⟩
  change (a • (P.2 w).1 + b • (Q.2 w).1).PosDef; rw [posDef_iff_posHerm]
  exact posHerm_linComb ((posDef_iff_posHerm _).1 (hP.2 w))
    ((posDef_iff_posHerm _).1 (hQ.2 w)) ha hb (by linarith)
/-- Smooth left action $g \cdot P = (g_w P_w g_w^*)_w$ of `ArchProd F₀ N` on `ArchPosCone F₀ N`
(`\label{def:br-scf-cone}`). -/
def archConeAct (g : ArchProd F₀ N) (P : ArchPosCone F₀ N) : ArchPosCone F₀ N :=
  ⟨archHermAct g P.1, ⟨fun w ↦ sl_mul_posDef_conj_posDef (g.1 w) (P.2.1 w),
    fun w ↦ sl_mul_posDef_conj_posDef (g.2 w) (P.2.2 w)⟩⟩
/-- Ambient evaluation `(archConeAct g P : ArchHermSpace F₀ N) = archHermAct g P.1`
(`\label{def:br-scf-cone}`). -/
@[simp] theorem coe_archConeAct (g : ArchProd F₀ N) (P : ArchPosCone F₀ N) :
    (archConeAct g P : ArchHermSpace F₀ N) = archHermAct g P.1 := by rfl

/-- Smoothness of `archConeAct g` (`\label{lem:br-scf-poscone}`). -/
theorem contMDiff_archConeAct (g : ArchProd F₀ N) :
    ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) ∞ (archConeAct g) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff (archPosConeOpens F₀ N) _).1
    ((archHermAct g).contDiff.contMDiff.comp contMDiff_subtype_val)

/-- Identity action law `archConeAct 1 P = P` (`\label{lem:br-scf-poscone}`). -/
@[simp]
theorem archConeAct_one (P : ArchPosCone F₀ N) : archConeAct (1 : ArchProd F₀ N) P = P :=
  Subtype.ext (archHermAct_one P.1)

/-- Multiplicativity `archConeAct (g * h) P = archConeAct g (archConeAct h P)`
(`\label{lem:br-scf-poscone}`). -/
@[simp]
theorem archConeAct_mul (g h : ArchProd F₀ N) (P : ArchPosCone F₀ N) :
    archConeAct (g * h) P = archConeAct g (archConeAct h P) :=
  Subtype.ext (archHermAct_mul g h P.1)

/-- The stabilizer of `archConeBasepoint F₀ N` is `archCompactSubgroup F₀ N`
(`\label{lem:br-scf-poscone}`). -/
theorem archConeAct_basepoint_eq_iff (g : ArchProd F₀ N) :
    archConeAct g (archConeBasepoint F₀ N) = archConeBasepoint F₀ N ↔
      g ∈ archCompactSubgroup F₀ N := by
  have haux : archConeAct g (archConeBasepoint F₀ N) = archConeBasepoint F₀ N ↔
      (∀ w : RealPlace F₀, (g.1 w).1 * (g.1 w).1ᴴ = 1) ∧
      (∀ w : ComplexPlace F₀, (g.2 w).1 * (g.2 w).1ᴴ = 1) := by
    simp [archConeAct, archHermAct, archConeBasepoint, selfAdjointOne, Subtype.ext_iff,
      Prod.ext_iff, funext_iff]
  rw [haux]
  exact and_congr (forall_congr' fun _ ↦ Matrix.mem_unitaryGroup_iff.symm)
    (forall_congr' fun _ ↦ Matrix.mem_unitaryGroup_iff.symm)

private def archConeScale
    (cR : RealPlace F₀ → ℝ) (cC : ComplexPlace F₀ → ℝ)
    (hcR : ∀ w, 0 < cR w) (hcC : ∀ w, 0 < cC w) (P : ArchPosCone F₀ N) : ArchPosCone F₀ N :=
  ⟨(fun w ↦ cR w • P.1.1 w, fun w ↦ cC w • P.1.2 w),
    ⟨fun w ↦ (P.2.1 w).smul (hcR w), fun w ↦ (P.2.2 w).smul (hcC w)⟩⟩

private def archHermScale (cR : RealPlace F₀ → ℝ) (cC : ComplexPlace F₀ → ℝ) :
    ArchHermSpace F₀ N →L[ℝ] ArchHermSpace F₀ N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V ↦ (fun w ↦ cR w • V.1 w, fun w ↦ cC w • V.2 w)
      map_add' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ smul_add _ _ _) (funext fun _ ↦ smul_add _ _ _)
      map_smul' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ Subtype.ext (smul_comm _ _ _))
        (funext fun _ ↦ Subtype.ext (smul_comm _ _ _)) }

private theorem contMDiff_archConeScale
    (cR : RealPlace F₀ → ℝ) (cC : ComplexPlace F₀ → ℝ)
    (hcR : ∀ w, 0 < cR w) (hcC : ∀ w, 0 < cC w) :
    ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) ∞
      (archConeScale (N := N) cR cC hcR hcC) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff (archPosConeOpens F₀ N) _).1
    ((archHermScale (N := N) cR cC).contDiff.contMDiff.comp contMDiff_subtype_val)

private theorem transitivity_archPosCone (hN : 1 ≤ N) (P : ArchPosCone F₀ N) :
    ∃ (cR : RealPlace F₀ → ℝ) (cC : ComplexPlace F₀ → ℝ)
      (hcR : ∀ w, 0 < cR w) (hcC : ∀ w, 0 < cC w) (g : ArchProd F₀ N),
      archConeScale cR cC hcR hcC (archConeAct g (archConeBasepoint F₀ N)) = P := by
  choose cR hcR gR hgR using fun w : RealPlace F₀ ↦ posDef_scale_factor hN (P.2.1 w)
  choose cC hcC gC hgC using fun w : ComplexPlace F₀ ↦ posDef_scale_factor hN (P.2.2 w)
  exact ⟨cR, cC, hcR, hcC, (gR, gC), Subtype.ext <| Prod.ext
    (funext fun w ↦ Subtype.ext (hgR w)) (funext fun w ↦ Subtype.ext (hgC w))⟩

private def rpowConjCLM {𝕜 : Type*} [RCLike 𝕜]
    (proj : ArchHermSpace F₀ N →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜))
    (P : ArchHermSpace F₀ N) :
    ArchHermSpace F₀ N →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) :=
  let A : Matrix (Fin N) (Fin N) 𝕜 := (proj P).1 ^ (-(1 / 2 : ℝ))
  ((selfAdjointProjL 𝕜 N).comp
    (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜) A).comp
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip A)).comp
      (selfAdjointValL 𝕜 N))).comp proj

private theorem contDiffOn_rpowConjCLM {𝕜 : Type*} [RCLike 𝕜]
    (proj : ArchHermSpace F₀ N →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜))
    (hpos : ∀ P ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), (proj P).1.PosDef) :
    ContDiffOn ℝ ∞ (rpowConjCLM proj) (archPosConeOpens F₀ N) := by
  have hrpow : ContDiffOn ℝ ∞ (fun P : ArchHermSpace F₀ N ↦ (proj P).1 ^ (-(1 / 2 : ℝ)))
      (archPosConeOpens F₀ N) :=
    ((Matrix.contDiffOn_rpow (n := Fin N) (𝕜 := 𝕜) (-(1 / 2 : ℝ))
      (k := ∞)).restrict_scalars ℝ).comp
      ((selfAdjointValL 𝕜 N).comp proj).contDiff.contDiffOn hpos
  have hconj := (contDiff_conjCLM (𝕜 := 𝕜) (N := N)).comp_contDiffOn hrpow
  exact ((contDiffOn_const (c := selfAdjointProjL 𝕜 N)).clm_comp
    (hconj.clm_comp (contDiffOn_const (c := selfAdjointValL 𝕜 N)))).clm_comp
    (contDiffOn_const (c := proj))

private def realPlaceProj (w : RealPlace F₀) :
    ArchHermSpace F₀ N →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) w).comp (ContinuousLinearMap.fst ℝ _ _)

private def cpxPlaceProj (w : ComplexPlace F₀) :
    ArchHermSpace F₀ N →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) :=
  (ContinuousLinearMap.proj (R := ℝ) w).comp (ContinuousLinearMap.snd ℝ _ _)

private def cartanFrameReal (P : ArchHermSpace F₀ N) :
    ArchHermSpace F₀ N →L[ℝ]
      (RealPlace F₀ → selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :=
  ContinuousLinearMap.pi fun w : RealPlace F₀ ↦ rpowConjCLM (realPlaceProj w) P

private def cartanFrameCpx (P : ArchHermSpace F₀ N) :
    ArchHermSpace F₀ N →L[ℝ]
      (ComplexPlace F₀ → selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :=
  ContinuousLinearMap.pi fun w : ComplexPlace F₀ ↦ rpowConjCLM (cpxPlaceProj w) P

private def cartanFrameAmbient (P : ArchHermSpace F₀ N) :
    ArchHermSpace F₀ N →L[ℝ] ArchCartanSpace F₀ N :=
  (cartanProj F₀ N).comp ((cartanFrameReal P).prod (cartanFrameCpx P))

private theorem contDiffOn_cartanFrameReal :
    ContDiffOn ℝ ∞ (cartanFrameReal (F₀ := F₀) (N := N)) (archPosConeOpens F₀ N) :=
  contDiffOn_clmPi fun w : RealPlace F₀ ↦
    contDiffOn_rpowConjCLM (realPlaceProj w) (fun _ hP ↦ hP.1 w)

private theorem contDiffOn_cartanFrameCpx :
    ContDiffOn ℝ ∞ (cartanFrameCpx (F₀ := F₀) (N := N)) (archPosConeOpens F₀ N) :=
  contDiffOn_clmPi fun w : ComplexPlace F₀ ↦
    contDiffOn_rpowConjCLM (cpxPlaceProj w) (fun _ hP ↦ hP.2 w)

private theorem contDiffOn_cartanFrameAmbient :
    ContDiffOn ℝ ∞ (cartanFrameAmbient (F₀ := F₀) (N := N)) (archPosConeOpens F₀ N) :=
  contDiffOn_postComp_prod contDiffOn_cartanFrameReal contDiffOn_cartanFrameCpx (cartanProj F₀ N)

private theorem cartanFrameAmbient_apply (P : ArchPosCone F₀ N) (V : ArchHermSpace F₀ N) :
    cartanFrameAmbient P.1 V = cartanProj F₀ N
      (fun w ↦ ⟨(P.1.1 w).1 ^ (-(1 / 2 : ℝ)) * (V.1 w).1 * (P.1.1 w).1 ^ (-(1 / 2 : ℝ)),
          isSelfAdjoint_rpow_conj (P.2.1 w) (V.1 w).2⟩,
       fun w ↦ ⟨(P.1.2 w).1 ^ (-(1 / 2 : ℝ)) * (V.2 w).1 * (P.1.2 w).1 ^ (-(1 / 2 : ℝ)),
          isSelfAdjoint_rpow_conj (P.2.2 w) (V.2 w).2⟩) := by
  apply congrArg (cartanProj F₀ N)
  refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
  · change (selfAdjointProjL ℝ N
      ((P.1.1 w).1 ^ (-(1 / 2 : ℝ)) * ((V.1 w).1 * (P.1.1 w).1 ^ (-(1 / 2 : ℝ))))).1 = _
    rw [← Matrix.mul_assoc]
    exact selfAdjointProjL_val_of_isSelfAdjoint (isSelfAdjoint_rpow_conj (P.2.1 w) (V.1 w).2)
  · change (selfAdjointProjL ℂ N
      ((P.1.2 w).1 ^ (-(1 / 2 : ℝ)) * ((V.2 w).1 * (P.1.2 w).1 ^ (-(1 / 2 : ℝ))))).1 = _
    rw [← Matrix.mul_assoc]
    exact selfAdjointProjL_val_of_isSelfAdjoint (isSelfAdjoint_rpow_conj (P.2.2 w) (V.2 w).2)

/-- Canonical smooth lift sending $\varphi \in \mathrm{Hom}_{K_\infty}(\Lambda^q \mathfrak{p},
\mathbb{R})$ to a $G$-invariant smooth $q$-form on `ArchPosCone F₀ N`
(`\label{def:br-scf-invform}`). -/
def invSmoothForm {q : ℕ} :
    InvCartanForm F₀ N q →ₗ[ℝ]
      SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q where
  toFun φ :=
    ⟨fun P ↦ (AlternatingMap.toContinuousAlternatingMap φ.1).compContinuousLinearMap
        (cartanFrameAmbient P.1),
      ((isSmoothForm_opens_iff (U := archPosConeOpens F₀ N)
        (ω₀ := fun P ↦ (AlternatingMap.toContinuousAlternatingMap φ.1).compContinuousLinearMap
          (cartanFrameAmbient P))
        (fun _ ↦ rfl)).2 (contDiffOn_compCLM_fixed contDiffOn_cartanFrameAmbient
          (AlternatingMap.toContinuousAlternatingMap φ.1))).mem_smoothBundleForms⟩
  map_add' φ₁ φ₂ := Subtype.ext <| funext fun P ↦
    compCLM_toContinuous_add φ₁.1 φ₂.1 (cartanFrameAmbient P.1)
  map_smul' c φ := Subtype.ext <| funext fun P ↦
    compCLM_toContinuous_smul c φ.1 (cartanFrameAmbient P.1)

private theorem invSmoothForm_apply {q : ℕ} (φ : InvCartanForm F₀ N q) (P : ArchPosCone F₀ N)
    (v : Fin q → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P) :
    (invSmoothForm φ).1 P v = φ.1 (fun i ↦ cartanFrameAmbient P.1 (toAmb (v i))) :=
  compCLM_toContinuous_apply φ.1 (cartanFrameAmbient P.1) (fun i ↦ toAmb (v i))

/-- Evaluating `invSmoothForm φ` at the basepoint `I` on `ArchCartanSpace F₀ N` recovers `φ`
(`\label{prop:br-scf-invform}`). -/
@[simp]
theorem invSmoothForm_apply_basepoint {q : ℕ}
    (φ : InvCartanForm F₀ N q) (v : Fin q → ArchCartanSpace F₀ N) :
    (invSmoothForm φ).1 (archConeBasepoint F₀ N)
      (fun i ↦ archCartanIncl F₀ N (v i)) = φ.1 v := by
  change (invSmoothForm φ).1 (archConeBasepoint F₀ N)
    (fun i ↦ ofAmb (archConeBasepoint F₀ N) (archCartanIncl F₀ N (v i))) = φ.1 v
  rw [invSmoothForm_apply]
  congr 1; funext i; change cartanFrameAmbient _ (archCartanIncl F₀ N (v i)) = v i
  rw [cartanFrameAmbient_apply]
  convert cartanProj_apply_mem (v i) using 2
  exact Prod.ext
    (funext fun _ ↦ Subtype.ext (by
      dsimp only [archConeBasepoint, selfAdjointOne]; rw [one_rpow, one_mul, mul_one]))
    (funext fun _ ↦ Subtype.ext (by
      dsimp only [archConeBasepoint, selfAdjointOne]; rw [one_rpow, one_mul, mul_one]))

/-- `invSmoothForm` is injective (`\label{prop:br-scf-invform}`). -/
theorem invSmoothForm_injective {q : ℕ} :
    Function.Injective (invSmoothForm (F₀ := F₀) (N := N) (q := q)) := by
  intro φ₁ φ₂ h
  apply Subtype.ext; apply AlternatingMap.ext; intro v
  have hv := congrArg
    (fun η : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q ↦
      η.1 (archConeBasepoint F₀ N) (fun i ↦ archCartanIncl F₀ N (v i))) h
  simpa only [invSmoothForm_apply_basepoint] using hv

/-- Exact $G$-invariance of `invSmoothForm φ` under `archConeAct`
(`\label{prop:br-scf-invform}`). -/
@[simp]
theorem mpullback_archConeAct_invSmoothForm {q : ℕ} (g : ArchProd F₀ N)
    (φ : InvCartanForm F₀ N q) :
    SmoothForm.mpullback (archConeAct g) (contMDiff_archConeAct g) (invSmoothForm φ) =
      invSmoothForm φ := by
  ext P v
  rw [mpullback_apply_eq_eval (contMDiff_archConeAct g) rfl (invSmoothForm φ) v
      (fun i ↦ ofAmb (archConeAct g P) (archHermAct g (toAmb (v i))))
      (fun i ↦ mfderiv_openSubmanifold_apply
        (f := archConeAct g) (fun _ ↦ rfl) (archHermAct g).hasFDerivAt (v i)),
    invSmoothForm_apply, invSmoothForm_apply]
  let k : archCompactSubgroup F₀ N :=
    ⟨(fun w ↦ ⟨((g.1 w).1 * (P.1.1 w).1 * (g.1 w).1ᴴ) ^ (-(1 / 2 : ℝ)) *
          (g.1 w).1 * (P.1.1 w).1 ^ (1 / 2 : ℝ), (polar_factor_spec (g.1 w) (P.2.1 w)).2⟩,
      fun w ↦ ⟨((g.2 w).1 * (P.1.2 w).1 * (g.2 w).1ᴴ) ^ (-(1 / 2 : ℝ)) *
          (g.2 w).1 * (P.1.2 w).1 ^ (1 / 2 : ℝ), (polar_factor_spec (g.2 w) (P.2.2 w)).2⟩),
     ⟨fun w ↦ (polar_factor_spec (g.1 w) (P.2.1 w)).1,
      fun w ↦ (polar_factor_spec (g.2 w) (P.2.2 w)).1⟩⟩
  have hframe (V : ArchHermSpace F₀ N) :
      cartanFrameAmbient (archConeAct g P).1 (archHermAct g V) =
        archCartanAct k (cartanFrameAmbient P.1 V) := by
    rw [cartanFrameAmbient_apply, cartanFrameAmbient_apply, ← cartanProj_archHermAct_compact k]
    exact congrArg (cartanProj F₀ N) <| Prod.ext
      (funext fun w ↦ Subtype.ext (polar_frame_conj (g.1 w) (P.2.1 w) (V.1 w).1))
      (funext fun w ↦ Subtype.ext (polar_frame_conj (g.2 w) (P.2.2 w) (V.2 w).1))
  change φ.1 (fun i ↦ cartanFrameAmbient (archConeAct g P).1 (archHermAct g (toAmb (v i)))) = _
  simp_rw [hframe]; exact φ.2 k _

private theorem mpullback_archConeScale_invSmoothForm {q : ℕ}
    (cR : RealPlace F₀ → ℝ) (cC : ComplexPlace F₀ → ℝ)
    (hcR : ∀ w, 0 < cR w) (hcC : ∀ w, 0 < cC w) (φ : InvCartanForm F₀ N q) :
    SmoothForm.mpullback (archConeScale (N := N) cR cC hcR hcC)
      (contMDiff_archConeScale cR cC hcR hcC) (invSmoothForm φ) = invSmoothForm φ := by
  ext P v
  rw [mpullback_apply_eq_eval (contMDiff_archConeScale cR cC hcR hcC) rfl (invSmoothForm φ) v
      (fun i ↦ ofAmb (archConeScale cR cC hcR hcC P) (archHermScale cR cC (toAmb (v i))))
      (fun i ↦ mfderiv_openSubmanifold_apply
        (f := archConeScale (N := N) cR cC hcR hcC) (fun _ ↦ rfl)
        (archHermScale cR cC).hasFDerivAt (v i)),
    invSmoothForm_apply, invSmoothForm_apply]
  congr 1; funext i
  change cartanFrameAmbient (archConeScale cR cC hcR hcC P).1 (archHermScale cR cC (toAmb (v i))) =
    cartanFrameAmbient P.1 (toAmb (v i))
  rw [cartanFrameAmbient_apply, cartanFrameAmbient_apply]
  exact congrArg (cartanProj F₀ N) <| Prod.ext
    (funext fun w ↦ Subtype.ext (posDef_rpow_smul_conj (P.2.1 w) (hcR w) ((toAmb (v i)).1 w).1))
    (funext fun w ↦ Subtype.ext (posDef_rpow_smul_conj (P.2.2 w) (hcC w) ((toAmb (v i)).2 w).1))

/-- Multiplicativity of `invSmoothForm` under the exterior wedge product
(`\label{prop:br-scf-invform}`). -/
theorem invSmoothForm_wedge {p q : ℕ}
    (α : InvCartanForm F₀ N p) (β : InvCartanForm F₀ N q) :
    invSmoothForm (invCartanWedge α β) =
      SmoothForm.wedge (invSmoothForm α) (invSmoothForm β) := by
  refine smoothForm_wedge_eval_eq (invSmoothForm α) (invSmoothForm β)
    (invSmoothForm (invCartanWedge α β)) fun P v ↦ ?_
  have h1 := invSmoothForm_apply (invCartanWedge α β) P v
  have h2 := fun σ : Equiv.Perm (Fin (p + q)) ↦
    invSmoothForm_apply α P (fun i ↦ v (σ (Fin.castAdd q i)))
  have h3 := fun σ : Equiv.Perm (Fin (p + q)) ↦
    invSmoothForm_apply β P (fun j ↦ v (σ (Fin.natAdd p j)))
  rw [h1]
  simp_rw [h2, h3]
  exact wedge_toAlternatingMap_apply α.1 β.1 (fun i ↦ cartanFrameAmbient P.1 (toAmb (v i)))

/-! ### 3. Cartan's Closedness Theorem and Exponential Contractibility -/

private def cartanInvolution (P : ArchPosCone F₀ N) : ArchPosCone F₀ N :=
  ⟨(fun w ↦ ⟨(P.1.1 w).1⁻¹, Matrix.isHermitian_iff_isSelfAdjoint.1 (P.2.1 w).inv.1⟩,
    fun w ↦ ⟨(P.1.2 w).1⁻¹, Matrix.isHermitian_iff_isSelfAdjoint.1 (P.2.2 w).inv.1⟩),
   ⟨fun w ↦ (P.2.1 w).inv, fun w ↦ (P.2.2 w).inv⟩⟩

private theorem contMDiff_inv_place {𝕜 : Type*} [RCLike 𝕜]
    (proj : ArchHermSpace F₀ N →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜))
    (hpos : ∀ P : ArchPosCone F₀ N, (proj P.1).1.PosDef) :
    ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N)
      𝓘(ℝ, selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜)) ∞
      (fun P : ArchPosCone F₀ N ↦
        (⟨(proj P.1).1⁻¹, Matrix.isHermitian_iff_isSelfAdjoint.1 (hpos P).inv.1⟩ :
          selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜))) := by
  have hmat : ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, Matrix (Fin N) (Fin N) 𝕜) ∞
      (fun P : ArchPosCone F₀ N ↦ (proj P.1).1) :=
    ((selfAdjointValL 𝕜 N).comp proj).contDiff.contMDiff.comp contMDiff_subtype_val
  have hinv := ((Matrix.contDiffOn_rpow (n := Fin N) (𝕜 := 𝕜) (-1 : ℝ)
    (k := ∞)).restrict_scalars ℝ).contMDiffOn.comp_contMDiff hmat hpos
  refine ((selfAdjointProjL 𝕜 N).contDiff.contMDiff.comp hinv).congr fun P ↦ Subtype.ext ?_
  dsimp only [Function.comp_apply]; rw [posDef_rpow_neg_one (hpos P)]
  exact (selfAdjointProjL_val_of_isSelfAdjoint
    (Matrix.isHermitian_iff_isSelfAdjoint.1 (hpos P).inv.1)).symm

private theorem contMDiff_cartanInvolution :
    ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) ∞
      (cartanInvolution (F₀ := F₀) (N := N)) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff (archPosConeOpens F₀ N) _).1 <|
    (contMDiff_pi_module_iff.2 fun w ↦ contMDiff_inv_place (realPlaceProj w)
        (fun P ↦ P.2.1 w)).prodMk_space
      (contMDiff_pi_module_iff.2 fun w ↦ contMDiff_inv_place (cpxPlaceProj w)
        (fun P ↦ P.2.2 w))

private theorem hasFDerivAt_inv_place {𝕜 : Type*} [RCLike 𝕜]
    (proj : ArchHermSpace F₀ N →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜))
    (hbase : (proj (archConeBasepoint F₀ N).1).1 = 1) :
    HasFDerivAt (fun X : ArchHermSpace F₀ N ↦ selfAdjointProjL 𝕜 N (Ring.inverse (proj X).1))
      (-proj) (archConeBasepoint F₀ N).1 := by
  have hmat_inv :
      HasFDerivAt (Ring.inverse : Matrix (Fin N) (Fin N) 𝕜 → Matrix (Fin N) (Fin N) 𝕜)
        (-(ContinuousLinearMap.id ℝ (Matrix (Fin N) (Fin N) 𝕜))) 1 :=
    ((hasFDerivAt_ringInverse (𝕜 := 𝕜) (1 : (Matrix (Fin N) (Fin N) 𝕜)ˣ)).restrictScalars
      ℝ).congr_fderiv (ContinuousLinearMap.ext fun X ↦ by simp)
  have h1 := ((selfAdjointProjL 𝕜 N).hasFDerivAt.comp _ (hbase ▸ hmat_inv)).comp
    (archConeBasepoint F₀ N).1 (((selfAdjointValL 𝕜 N).comp proj).hasFDerivAt)
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun V ↦ Subtype.ext ?_)
  change (selfAdjointProjL 𝕜 N (-(proj V).1)).1 = -(proj V).1
  exact selfAdjointProjL_val_of_isSelfAdjoint (proj V).2.neg

private theorem mfderiv_cartanInvolution_basepoint
    (v : TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) (archConeBasepoint F₀ N)) :
    toAmb (mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
      (cartanInvolution (F₀ := F₀) (N := N)) (archConeBasepoint F₀ N) v) =
      toAmb ((-1 : ℝ) • v) := by
  have hR := hasFDerivAt_pi.2 fun w : RealPlace F₀ ↦
    hasFDerivAt_inv_place (F₀ := F₀) (N := N) (realPlaceProj w) rfl
  have hC := hasFDerivAt_pi.2 fun w : ComplexPlace F₀ ↦
    hasFDerivAt_inv_place (F₀ := F₀) (N := N) (cpxPlaceProj w) rfl
  have h := mfderiv_openSubmanifold_apply (f := cartanInvolution (F₀ := F₀) (N := N))
    (x := archConeBasepoint F₀ N) (fun Q ↦ Prod.ext
      (funext fun w ↦ Subtype.ext (by
        dsimp only [cartanInvolution]; rw [← Matrix.nonsing_inv_eq_ringInverse]
        exact (selfAdjointProjL_val_of_isSelfAdjoint
          (Matrix.isHermitian_iff_isSelfAdjoint.1 (Q.2.1 w).inv.1)).symm))
      (funext fun w ↦ Subtype.ext (by
        dsimp only [cartanInvolution]; rw [← Matrix.nonsing_inv_eq_ringInverse]
        exact (selfAdjointProjL_val_of_isSelfAdjoint
          (Matrix.isHermitian_iff_isSelfAdjoint.1 (Q.2.2 w).inv.1)).symm)))
    ((hR.prodMk hC).congr_fderiv (f' := -(ContinuousLinearMap.id ℝ (ArchHermSpace F₀ N)))
      (ContinuousLinearMap.ext fun V ↦ Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl))) v
  exact h.trans (by
    rw [FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.id_apply, ← neg_one_smul ℝ]
    rfl)

private def cartanGroupAut (g : ArchProd F₀ N) : ArchProd F₀ N :=
  (fun w ↦ ⟨(g.1 w)⁻¹.1ᴴ, by rw [Matrix.det_conjTranspose, (g.1 w)⁻¹.2, star_one]⟩,
   fun w ↦ ⟨(g.2 w)⁻¹.1ᴴ, by rw [Matrix.det_conjTranspose, (g.2 w)⁻¹.2, star_one]⟩)

private theorem cartanInvolution_archConeAct (g : ArchProd F₀ N) (P : ArchPosCone F₀ N) :
    cartanInvolution (archConeAct g P) = archConeAct (cartanGroupAut g) (cartanInvolution P) :=
  Subtype.ext <| Prod.ext
    (funext fun w ↦ Subtype.ext (sl_conj_inv_eq (g.1 w) (P.2.1 w)))
    (funext fun w ↦ Subtype.ext (sl_conj_inv_eq (g.2 w) (P.2.2 w)))

private theorem cartanInvolution_archConeScale
    (cR : RealPlace F₀ → ℝ) (cC : ComplexPlace F₀ → ℝ)
    (hcR : ∀ w, 0 < cR w) (hcC : ∀ w, 0 < cC w) (P : ArchPosCone F₀ N) :
    cartanInvolution (archConeScale cR cC hcR hcC P) =
      archConeScale (fun w ↦ (cR w)⁻¹) (fun w ↦ (cC w)⁻¹)
        (fun w ↦ inv_pos.mpr (hcR w)) (fun w ↦ inv_pos.mpr (hcC w)) (cartanInvolution P) :=
  Subtype.ext <| Prod.ext
    (funext fun w ↦ Subtype.ext (posDef_smul_inv_eq (P.2.1 w) (hcR w)))
    (funext fun w ↦ Subtype.ext (posDef_smul_inv_eq (P.2.2 w) (hcC w)))

private theorem cartanInvolution_basepoint :
    cartanInvolution (archConeBasepoint F₀ N) = archConeBasepoint F₀ N :=
  Subtype.ext <| Prod.ext (funext fun _ ↦ Subtype.ext (Matrix.inv_eq_right_inv (mul_one 1)))
    (funext fun _ ↦ Subtype.ext (Matrix.inv_eq_right_inv (mul_one 1)))

private theorem mpullback_scaleAct_invSmoothForm {q : ℕ}
    (cR : RealPlace F₀ → ℝ) (cC : ComplexPlace F₀ → ℝ)
    (hcR : ∀ w, 0 < cR w) (hcC : ∀ w, 0 < cC w) (g : ArchProd F₀ N)
    (φ : InvCartanForm F₀ N q) :
    SmoothForm.mpullback (archConeScale (N := N) cR cC hcR hcC ∘ archConeAct g)
      ((contMDiff_archConeScale cR cC hcR hcC).comp (contMDiff_archConeAct g))
      (invSmoothForm φ) = invSmoothForm φ := by
  rw [← SmoothForm.mpullback_mpullback (archConeAct g) (archConeScale (N := N) cR cC hcR hcC)
      (contMDiff_archConeAct g) (contMDiff_archConeScale cR cC hcR hcC),
    mpullback_archConeScale_invSmoothForm, mpullback_archConeAct_invSmoothForm]

private theorem mextDerivₗ_invSmoothForm_eq_zero_of_zero {q : ℕ} (φ : InvCartanForm F₀ 0 q) :
    mextDerivₗ 𝓘(ℝ, ArchHermSpace F₀ 0) q (invSmoothForm φ) = 0 := by
  ext P v
  have : Subsingleton (ArchHermSpace F₀ 0) :=
    ⟨fun _ _ ↦ Prod.ext (funext fun _ ↦ Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i))
      (funext fun _ ↦ Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i))⟩
  have hfin : Module.finrank ℝ (ArchHermSpace F₀ 0) ≤ q := by
    rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le q
  rw [mextDerivₗ_apply, mextDeriv_eq_zero_of_finrank_le hfin]; rfl

private theorem mfderiv_scaleAct_basepoint {r : ℕ}
    (cR : RealPlace F₀ → ℝ) (cC : ComplexPlace F₀ → ℝ) (hcR : ∀ w, 0 < cR w)
    (hcC : ∀ w, 0 < cC w) (g : ArchProd F₀ N) (P : ArchPosCone F₀ N)
    (v : Fin r → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P) (i : Fin r) :
    toAmb (mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
      (archConeScale (N := N) cR cC hcR hcC ∘ archConeAct g) (archConeBasepoint F₀ N)
      (ofAmb (archConeBasepoint F₀ N) (archHermAct g⁻¹
        (archHermScale (fun w ↦ (cR w)⁻¹) (fun w ↦ (cC w)⁻¹) (toAmb (v i)))))) =
      toAmb (v i) := by
  rw [mfderiv_openSubmanifold_apply (f := archConeScale (N := N) cR cC hcR hcC ∘ archConeAct g)
    (fun _ ↦ rfl) ((archHermScale cR cC).comp (archHermAct g)).hasFDerivAt]
  change archHermScale cR cC (archHermAct g (archHermAct g⁻¹
    (archHermScale (fun w ↦ (cR w)⁻¹) (fun w ↦ (cC w)⁻¹) (toAmb (v i))))) = toAmb (v i)
  rw [← archHermAct_mul, mul_inv_cancel, archHermAct_one]
  refine Prod.ext
    (funext fun w ↦ Subtype.ext (by
      change cR w • ((cR w)⁻¹ • _) = _; rw [smul_smul, mul_inv_cancel₀ (hcR w).ne', one_smul]))
    (funext fun w ↦ Subtype.ext (by
      change cC w • ((cC w)⁻¹ • _) = _; rw [smul_smul, mul_inv_cancel₀ (hcC w).ne', one_smul]))

private theorem mpullback_cartanInvolution_basepoint {r : ℕ}
    (η : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ r)
    (u : Fin r → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) (archConeBasepoint F₀ N)) :
    (SmoothForm.mpullback (cartanInvolution (F₀ := F₀) (N := N))
      (contMDiff_cartanInvolution (F₀ := F₀) (N := N)) η).1
      (archConeBasepoint F₀ N) u = (-1 : ℝ) ^ r * η.1 (archConeBasepoint F₀ N) u := by
  rw [mpullback_apply_eq_eval contMDiff_cartanInvolution cartanInvolution_basepoint η u
    (fun i ↦ (-1 : ℝ) • u i) (fun i ↦ mfderiv_cartanInvolution_basepoint (u i)),
    ContinuousAlternatingMap.map_smul_univ]; simp [Fintype.card_fin]

private theorem eval_of_mpullback_scaleAct {r : ℕ}
    (η : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ r)
    (P : ArchPosCone F₀ N) (v : Fin r → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P)
    {cR : RealPlace F₀ → ℝ} {cC : ComplexPlace F₀ → ℝ}
    {hcR : ∀ w, 0 < cR w} {hcC : ∀ w, 0 < cC w} {g : ArchProd F₀ N}
    (hP : archConeScale (N := N) cR cC hcR hcC (archConeAct g (archConeBasepoint F₀ N)) = P)
    (hinv : SmoothForm.mpullback (archConeScale (N := N) cR cC hcR hcC ∘ archConeAct g)
      ((contMDiff_archConeScale (N := N) cR cC hcR hcC).comp (contMDiff_archConeAct g)) η =
        η) :
    η.1 P v = η.1 (archConeBasepoint F₀ N)
      (fun i ↦ ofAmb (archConeBasepoint F₀ N) (archHermAct g⁻¹
        (archHermScale (fun w ↦ (cR w)⁻¹) (fun w ↦ (cC w)⁻¹) (toAmb (v i))))) := by
  let u : Fin r → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) (archConeBasepoint F₀ N) :=
    fun i ↦ ofAmb (archConeBasepoint F₀ N) (archHermAct g⁻¹
      (archHermScale (fun w ↦ (cR w)⁻¹) (fun w ↦ (cC w)⁻¹) (toAmb (v i))))
  have hf : ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) ∞
      (archConeScale (N := N) cR cC hcR hcC ∘ archConeAct g) :=
    (contMDiff_archConeScale (N := N) cR cC hcR hcC).comp (contMDiff_archConeAct g)
  have h1 := congrArg (fun ξ : SmoothForm _ _ ℝ r ↦ ξ.1 (archConeBasepoint F₀ N) u) hinv
  exact (mpullback_apply_eq_eval hf hP η u v
    (mfderiv_scaleAct_basepoint cR cC hcR hcC g P v)).symm.trans h1

private theorem mpullback_cartanInvolution_invSmoothForm {q : ℕ} (hN1 : 1 ≤ N)
    (φ : InvCartanForm F₀ N q) :
    SmoothForm.mpullback (cartanInvolution (F₀ := F₀) (N := N))
      (contMDiff_cartanInvolution (F₀ := F₀) (N := N)) (invSmoothForm φ) =
      (-1 : ℝ) ^ q • invSmoothForm φ := by
  ext P v; obtain ⟨cR, cC, hcR, hcC, g, hP⟩ := transitivity_archPosCone hN1 P
  have hL := (contMDiff_archConeScale (N := N) cR cC hcR hcC).comp (contMDiff_archConeAct g)
  have hL' := (contMDiff_archConeScale (N := N) (fun w ↦ (cR w)⁻¹) (fun w ↦ (cC w)⁻¹)
    (fun w ↦ inv_pos.mpr (hcR w)) (fun w ↦ inv_pos.mpr (hcC w))).comp
    (contMDiff_archConeAct (cartanGroupAut g))
  have hcomm : cartanInvolution ∘ (archConeScale (N := N) cR cC hcR hcC ∘ archConeAct g) =
      (archConeScale (N := N) (fun w ↦ (cR w)⁻¹) (fun w ↦ (cC w)⁻¹)
        (fun w ↦ inv_pos.mpr (hcR w)) (fun w ↦ inv_pos.mpr (hcC w)) ∘
        archConeAct (cartanGroupAut g)) ∘ cartanInvolution := funext fun Q ↦
    (cartanInvolution_archConeScale _ _ _ _ _).trans
      (congrArg _ (cartanInvolution_archConeAct g Q))
  have hLs := mpullback_comm_of_invariant hL hL'
    (contMDiff_cartanInvolution (F₀ := F₀) (N := N)) hcomm (invSmoothForm φ)
    (mpullback_scaleAct_invSmoothForm _ _ _ _ _ φ)
  have h1 := eval_of_mpullback_scaleAct _ P v hP hLs
  have h2 := mpullback_cartanInvolution_basepoint (invSmoothForm φ)
    (fun i ↦ ofAmb (archConeBasepoint F₀ N) (archHermAct g⁻¹
      (archHermScale (fun w ↦ (cR w)⁻¹) (fun w ↦ (cC w)⁻¹) (toAmb (v i)))))
  have h3 := eval_of_mpullback_scaleAct (invSmoothForm φ) P v hP
    (mpullback_scaleAct_invSmoothForm cR cC hcR hcC g φ)
  exact h1.trans (h2.trans (congrArg ((-1 : ℝ) ^ q * ·) h3.symm))

/-- **Cartan's Theorem**: every $G$-invariant smooth form `invSmoothForm φ` on `ArchPosCone F₀ N`
is closed, i.e., `d(invSmoothForm φ) = 0` (`\label{thm:br-scf-cartan-closed}`). -/
@[simp]
theorem mextDerivₗ_invSmoothForm_eq_zero {q : ℕ} (φ : InvCartanForm F₀ N q) :
    mextDerivₗ 𝓘(ℝ, ArchHermSpace F₀ N) q (invSmoothForm φ) = 0 := by
  by_cases hN : N = 0
  · subst hN; exact mextDerivₗ_invSmoothForm_eq_zero_of_zero φ
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have hds := mextDerivₗ_mpullback_smul (contMDiff_cartanInvolution (F₀ := F₀) (N := N))
    ((-1 : ℝ) ^ q) (invSmoothForm φ) (mpullback_cartanInvolution_invSmoothForm hN1 φ)
  have hd_base := smoothForm_eval_eq_zero_of_neg_pow
    (contMDiff_cartanInvolution (F₀ := F₀) (N := N))
    (mextDerivₗ 𝓘(ℝ, ArchHermSpace F₀ N) q (invSmoothForm φ)) hds
    (mpullback_cartanInvolution_basepoint _)
  ext P v; obtain ⟨cR, cC, hcR, hcC, g, hP⟩ := transitivity_archPosCone hN1 P
  have hLpull := mextDerivₗ_mpullback_eq
    ((contMDiff_archConeScale (N := N) cR cC hcR hcC).comp (contMDiff_archConeAct g))
    (invSmoothForm φ) (mpullback_scaleAct_invSmoothForm cR cC hcR hcC g φ)
  rw [eval_of_mpullback_scaleAct _ P v hP hLpull, hd_base]; rfl

private theorem contMDiff_proj_posDefOpens {𝕜 : Type*} [RCLike 𝕜]
    (proj : ArchHermSpace F₀ N →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜))
    (hpos : ∀ P : ArchPosCone F₀ N, (proj P.1).1.PosDef) :
    ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N)
      𝓘(ℝ, selfAdjoint (Matrix (Fin N) (Fin N) 𝕜)) ∞
      (fun P : ArchPosCone F₀ N ↦
        (⟨toSelfAdjointL 𝕜 N (proj P.1), (Matrix.mem_posDefOpens _).2 (hpos P)⟩ :
          Matrix.posDefOpens (Fin N) 𝕜)) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff (Matrix.posDefOpens (Fin N) 𝕜) _).1
    (((toSelfAdjointL 𝕜 N).comp proj).contDiff.contMDiff.comp contMDiff_subtype_val)

variable (F₀ N) in
/-- Global diffeomorphism `ArchHermSpace F₀ N ≃ₘ^∞ ArchPosCone F₀ N` via placewise matrix
exponentials `Matrix.hermitianExpDiffeomorph` (`\label{thm:br-scf-contractible}`). -/
def archConeExpDiffeomorph :
    ArchHermSpace F₀ N ≃ₘ^∞⟮𝓘(ℝ, ArchHermSpace F₀ N),
      𝓘(ℝ, ArchHermSpace F₀ N)⟯ ArchPosCone F₀ N where
  toFun X :=
    ⟨(fun w ↦ ofSelfAdjointL ℝ N (Matrix.hermitianExpDiffeomorph (Fin N) ℝ ∞
        (toSelfAdjointL ℝ N (X.1 w))).1,
      fun w ↦ ofSelfAdjointL ℂ N (Matrix.hermitianExpDiffeomorph (Fin N) ℂ ∞
        (toSelfAdjointL ℂ N (X.2 w))).1),
     ⟨fun w ↦ (Matrix.mem_posDefOpens _).1
        (Matrix.hermitianExpDiffeomorph (Fin N) ℝ ∞ (toSelfAdjointL ℝ N (X.1 w))).2,
      fun w ↦ (Matrix.mem_posDefOpens _).1
        (Matrix.hermitianExpDiffeomorph (Fin N) ℂ ∞ (toSelfAdjointL ℂ N (X.2 w))).2⟩⟩
  invFun P :=
    (fun w ↦ ofSelfAdjointL ℝ N ((Matrix.hermitianExpDiffeomorph (Fin N) ℝ ∞).symm
        ⟨toSelfAdjointL ℝ N (P.1.1 w), (Matrix.mem_posDefOpens _).2 (P.2.1 w)⟩),
     fun w ↦ ofSelfAdjointL ℂ N ((Matrix.hermitianExpDiffeomorph (Fin N) ℂ ∞).symm
        ⟨toSelfAdjointL ℂ N (P.1.2 w), (Matrix.mem_posDefOpens _).2 (P.2.2 w)⟩))
  left_inv X := Prod.ext
    (funext fun w ↦ Subtype.ext <| congrArg Subtype.val <|
      (Matrix.hermitianExpDiffeomorph (Fin N) ℝ ∞).left_inv (toSelfAdjointL ℝ N (X.1 w)))
    (funext fun w ↦ Subtype.ext <| congrArg Subtype.val <|
      (Matrix.hermitianExpDiffeomorph (Fin N) ℂ ∞).left_inv (toSelfAdjointL ℂ N (X.2 w)))
  right_inv P := Subtype.ext <| Prod.ext
    (funext fun w ↦ Subtype.ext <| congrArg (fun q : Matrix.posDefOpens (Fin N) ℝ ↦ q.1.1) <|
      (Matrix.hermitianExpDiffeomorph (Fin N) ℝ ∞).right_inv
        ⟨toSelfAdjointL ℝ N (P.1.1 w), (Matrix.mem_posDefOpens _).2 (P.2.1 w)⟩)
    (funext fun w ↦ Subtype.ext <| congrArg (fun q : Matrix.posDefOpens (Fin N) ℂ ↦ q.1.1) <|
      (Matrix.hermitianExpDiffeomorph (Fin N) ℂ ∞).right_inv
        ⟨toSelfAdjointL ℂ N (P.1.2 w), (Matrix.mem_posDefOpens _).2 (P.2.2 w)⟩)
  contMDiff_toFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff (archPosConeOpens F₀ N) _).1
    refine (contMDiff_pi_module_iff.2 fun w : RealPlace F₀ ↦ ?_).prodMk_space
      (contMDiff_pi_module_iff.2 fun w : ComplexPlace F₀ ↦ ?_)
    · exact (ofSelfAdjointL ℝ N).contDiff.contMDiff.comp <| contMDiff_subtype_val.comp <|
        (Matrix.hermitianExpDiffeomorph (Fin N) ℝ ∞).contMDiff.comp
          ((toSelfAdjointL ℝ N).comp (realPlaceProj w)).contDiff.contMDiff
    · exact (ofSelfAdjointL ℂ N).contDiff.contMDiff.comp <| contMDiff_subtype_val.comp <|
        (Matrix.hermitianExpDiffeomorph (Fin N) ℂ ∞).contMDiff.comp
          ((toSelfAdjointL ℂ N).comp (cpxPlaceProj w)).contDiff.contMDiff
  contMDiff_invFun := by
    refine (contMDiff_pi_module_iff.2 fun w : RealPlace F₀ ↦ ?_).prodMk_space
      (contMDiff_pi_module_iff.2 fun w : ComplexPlace F₀ ↦ ?_)
    · exact (ofSelfAdjointL ℝ N).contDiff.contMDiff.comp <|
        (Matrix.hermitianExpDiffeomorph (Fin N) ℝ ∞).symm.contMDiff.comp <|
          contMDiff_proj_posDefOpens (realPlaceProj w) (fun P ↦ P.2.1 w)
    · exact (ofSelfAdjointL ℂ N).contDiff.contMDiff.comp <|
        (Matrix.hermitianExpDiffeomorph (Fin N) ℂ ∞).symm.contMDiff.comp <|
          contMDiff_proj_posDefOpens (cpxPlaceProj w) (fun P ↦ P.2.2 w)

variable (F₀ N) in
/-- **De Rham Contractibility of `ArchPosCone F₀ N`**: positive-degree de Rham cohomology
vanishes identically (`\label{thm:br-scf-contractible}`). -/
theorem subsingleton_deRhamCohomology_archPosCone (q : ℕ) :
    Subsingleton (deRhamCohomology 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) (q + 1)) :=
  subsingleton_deRhamCohomology_of_diffeomorph (archConeExpDiffeomorph F₀ N) q

end SymmetricSpace

/-! ### 3. Block-Diagonal Embeddings, Determinant-Normalization Homotopy, and Pullbacks -/

section BlockEmbeddingAndDetNorm
private def slPair {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ}
    (A : Matrix.SpecialLinearGroup (Fin N) 𝕜) (B : Matrix.SpecialLinearGroup (Fin M) 𝕜) :
    Matrix.SpecialLinearGroup (Fin (N + M)) 𝕜 :=
  ⟨blockPairAlgHom 𝕜 N M (A.1, B.1), by
    rw [(blockPairAlgHom_det_and_unitary A.1 B.1).1, A.2, B.2, mul_one]⟩
private def archHermBlockL (F₀ : Type) [Field F₀] (N M : ℕ) :
    (ArchHermSpace F₀ N × ArchHermSpace F₀ M) →L[ℝ] ArchHermSpace F₀ (N + M) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun w ↦ (blockPairSelfAdjointL ℝ N M).comp
      (((realPlaceProj w).comp (.fst ℝ _ _)).prod ((realPlaceProj w).comp (.snd ℝ _ _))))
    (ContinuousLinearMap.pi fun w ↦ (blockPairSelfAdjointL ℂ N M).comp
      (((cpxPlaceProj w).comp (.fst ℝ _ _)).prod ((cpxPlaceProj w).comp (.snd ℝ _ _))))
private def archCartanBlockL (F₀ : Type) [Field F₀] (N M : ℕ) :
    (ArchCartanSpace F₀ N × ArchCartanSpace F₀ M) →ₗ[ℝ] ArchCartanSpace F₀ (N + M) :=
  let mk {𝕜 : Type} [RCLike 𝕜] (A : tracelessHerm 𝕜 N) (B : tracelessHerm 𝕜 M) :
      tracelessHerm 𝕜 (N + M) :=
    ⟨(blockPairSelfAdjointL 𝕜 N M (⟨A.1, A.2.1⟩, ⟨B.1, B.2.1⟩)).1,
      ⟨(blockPairSelfAdjointL 𝕜 N M _).2, by
        rw [blockPairSelfAdjointL_apply, blockPairAlgHom_trace, A.2.2, B.2.2, add_zero]⟩⟩
  { toFun := fun V ↦ (fun w ↦ mk (V.1.1 w) (V.2.1 w), fun w ↦ mk (V.1.2 w) (V.2.2 w))
    map_add' := fun _ _ ↦ Prod.ext
      (funext fun _ ↦ Subtype.ext (by simp [mk, blockPairSelfAdjointL_apply, ← map_add]))
      (funext fun _ ↦ Subtype.ext (by simp [mk, blockPairSelfAdjointL_apply, ← map_add]))
    map_smul' := fun c _ ↦ Prod.ext
      (funext fun _ ↦ Subtype.ext (by
        simp only [mk, RingHom.id_apply, blockPairSelfAdjointL_apply]
        change blockPairAlgHom ℝ N M (c • _, c • _) = c • blockPairAlgHom ℝ N M _
        rw [← map_smul]; rfl))
      (funext fun _ ↦ Subtype.ext (by
        simp only [mk, RingHom.id_apply, blockPairSelfAdjointL_apply]
        change blockPairAlgHom ℂ N M (c • _, c • _) = c • blockPairAlgHom ℂ N M _
        rw [← map_smul]; rfl)) }
/-- Upper-left stabilization `V ↦ diag(V, 0)` on `ArchCartanSpace` (`\label{def:br-scf-block}`). -/
def archCartanUpperLeft (F₀ : Type) [Field F₀] (N M : ℕ) :
    ArchCartanSpace F₀ N →ₗ[ℝ] ArchCartanSpace F₀ (N + M) :=
  (archCartanBlockL F₀ N M).comp (LinearMap.inl ℝ _ _)
/-- Block-diagonal doubling `V ↦ diag(V, V)` on `ArchCartanSpace` (`\label{def:br-scf-block}`). -/
def archCartanBlockDouble (F₀ : Type) [Field F₀] (N : ℕ) :
    ArchCartanSpace F₀ N →ₗ[ℝ] ArchCartanSpace F₀ (N + N) :=
  (archCartanBlockL F₀ N N).comp ((LinearMap.id).prod (LinearMap.id))
private def archCompactPair {F₀ : Type} [Field F₀] {N M : ℕ}
    (k₁ : archCompactSubgroup F₀ N) (k₂ : archCompactSubgroup F₀ M) :
    archCompactSubgroup F₀ (N + M) :=
  ⟨(fun w ↦ slPair (k₁.1.1 w) (k₂.1.1 w), fun w ↦ slPair (k₁.1.2 w) (k₂.1.2 w)),
   ⟨fun w ↦ Matrix.mem_unitaryGroup_iff.2 ((blockPairAlgHom_det_and_unitary (k₁.1.1 w).1 _).2.1
      (Matrix.mem_unitaryGroup_iff.1 (k₁.2.1 w)) (Matrix.mem_unitaryGroup_iff.1 (k₂.2.1 w))),
    fun w ↦ Matrix.mem_unitaryGroup_iff.2 ((blockPairAlgHom_det_and_unitary (k₁.1.2 w).1 _).2.1
      (Matrix.mem_unitaryGroup_iff.1 (k₁.2.2 w)) (Matrix.mem_unitaryGroup_iff.1 (k₂.2.2 w)))⟩⟩
private lemma archCartanBlockL_act {F₀ : Type} [Field F₀] {N M : ℕ}
    (k₁ : archCompactSubgroup F₀ N) (k₂ : archCompactSubgroup F₀ M) (V₁ : ArchCartanSpace F₀ N)
    (V₂ : ArchCartanSpace F₀ M) :
    archCartanBlockL F₀ N M (archCartanAct k₁ V₁, archCartanAct k₂ V₂) =
      archCartanAct (archCompactPair k₁ k₂) (archCartanBlockL F₀ N M (V₁, V₂)) :=
  Prod.ext
    (funext fun w ↦ Subtype.ext <| by
      simpa [archCartanBlockL, archCartanAct, archCompactPair, blockPairSelfAdjointL_apply, slPair]
        using (blockPairAlgHom_det_and_unitary (k₁.1.1 w).1 (k₂.1.1 w).1).2.2 (V₁.1 w).1 (V₂.1 w).1)
    (funext fun w ↦ Subtype.ext <| by
      simpa [archCartanBlockL, archCartanAct, archCompactPair, blockPairSelfAdjointL_apply, slPair]
        using (blockPairAlgHom_det_and_unitary (k₁.1.2 w).1 (k₂.1.2 w).1).2.2 (V₁.2 w).1 (V₂.2 w).1)
private def invCartanPullbackAux {F₀ : Type} [Field F₀] {N N' q : ℕ}
    (L : ArchCartanSpace F₀ N →ₗ[ℝ] ArchCartanSpace F₀ N')
    (f : archCompactSubgroup F₀ N → archCompactSubgroup F₀ N')
    (h : ∀ k V, L (archCartanAct k V) = archCartanAct (f k) (L V)) :
    InvCartanForm F₀ N' q →ₗ[ℝ] InvCartanForm F₀ N q where
  toFun φ := ⟨φ.1.compLinearMap L, fun k v ↦ by
    simpa only [AlternatingMap.compLinearMap_apply, h] using φ.2 (f k) (fun i ↦ L (v i))⟩
  map_add' _ _ := Subtype.ext (AlternatingMap.add_compLinearMap _ _ _)
  map_smul' _ _ := Subtype.ext (AlternatingMap.ext fun _ ↦ rfl)
/-- Pullback of `InvCartanForm F₀ (N + M) q` along `archCartanUpperLeft`
(`\label{def:br-scf-block}`). -/
def invCartanUpperLeftPullback (F₀ : Type) [Field F₀] (N M q : ℕ) :
    InvCartanForm F₀ (N + M) q →ₗ[ℝ] InvCartanForm F₀ N q :=
  invCartanPullbackAux (archCartanUpperLeft F₀ N M) (fun k ↦ archCompactPair k 1)
    (fun k V ↦ by
      have h0 : archCartanAct (1 : archCompactSubgroup F₀ M) (0 : ArchCartanSpace F₀ M) = 0 :=
        Prod.ext (funext fun _ ↦ Subtype.ext (by simp [archCartanAct]))
          (funext fun _ ↦ Subtype.ext (by simp [archCartanAct]))
      simpa only [archCartanUpperLeft, LinearMap.comp_apply, LinearMap.inl_apply, h0] using
        archCartanBlockL_act k (1 : archCompactSubgroup F₀ M) V 0)
/-- Pullback of `InvCartanForm F₀ (N + N) q` along `archCartanBlockDouble`
(`\label{def:br-scf-block}`). -/
def invCartanBlockDoublePullback (F₀ : Type) [Field F₀] (N q : ℕ) :
    InvCartanForm F₀ (N + N) q →ₗ[ℝ] InvCartanForm F₀ N q :=
  invCartanPullbackAux (archCartanBlockDouble F₀ N) (fun k ↦ archCompactPair k k)
    (fun k V ↦ archCartanBlockL_act k k V V)
/-- Coordinate and evaluation formulas for `archCartanUpperLeft`, `archCartanBlockDouble`,
`invCartanUpperLeftPullback`, and `invCartanBlockDoublePullback` (`\label{def:br-scf-block}`). -/
theorem archCartanBlock_specs {F₀ : Type} [Field F₀] {N M q : ℕ} :
    (∀ V w, ((archCartanUpperLeft F₀ N M V).1 w).1 =
        Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks (V.1 w).1 0 0 0)) ∧
    (∀ V w, ((archCartanUpperLeft F₀ N M V).2 w).1 =
        Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv (Matrix.fromBlocks (V.2 w).1 0 0 0)) ∧
    (∀ V w, ((archCartanBlockDouble F₀ N V).1 w).1 =
        Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks (V.1 w).1 0 0 (V.1 w).1)) ∧
    (∀ V w, ((archCartanBlockDouble F₀ N V).2 w).1 =
        Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv (Matrix.fromBlocks (V.2 w).1 0 0 (V.2 w).1)) ∧
    (∀ (φ : InvCartanForm F₀ (N + M) q) v,
      (invCartanUpperLeftPullback F₀ N M q φ).1 v =
        φ.1 (fun i ↦ archCartanUpperLeft F₀ N M (v i))) ∧
    (∀ (φ : InvCartanForm F₀ (N + N) q) v,
      (invCartanBlockDoublePullback F₀ N q φ).1 v =
        φ.1 (fun i ↦ archCartanBlockDouble F₀ N (v i))) :=
  ⟨fun _ _ ↦ (blockPairSelfAdjointL_apply _ _ _ _ _).trans (blockPairAlgHom_apply _ _),
   fun _ _ ↦ (blockPairSelfAdjointL_apply _ _ _ _ _).trans (blockPairAlgHom_apply _ _),
   fun _ _ ↦ (blockPairSelfAdjointL_apply _ _ _ _ _).trans (blockPairAlgHom_apply _ _),
   fun _ _ ↦ (blockPairSelfAdjointL_apply _ _ _ _ _).trans (blockPairAlgHom_apply _ _),
   fun _ _ ↦ by rfl, fun _ _ ↦ by rfl⟩
private lemma archHermBlockL_act {F₀ : Type} [Field F₀] [NumberField F₀] {N M : ℕ}
    (g₁ : ArchProd F₀ N) (g₂ : ArchProd F₀ M) (g' : ArchProd F₀ (N + M))
    (h1 : ∀ w, (g'.1 w).1 = Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv
      (Matrix.fromBlocks (g₁.1 w).1 0 0 (g₂.1 w).1))
    (h2 : ∀ w, (g'.2 w).1 = Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv
      (Matrix.fromBlocks (g₁.2 w).1 0 0 (g₂.2 w).1))
    (P₁ : ArchHermSpace F₀ N) (P₂ : ArchHermSpace F₀ M) :
    archHermBlockL F₀ N M (archHermAct g₁ P₁, archHermAct g₂ P₂) =
      archHermAct g' (archHermBlockL F₀ N M (P₁, P₂)) :=
  Prod.ext
    (funext fun w ↦ Subtype.ext <| by
      have h := (blockPairAlgHom_det_and_unitary (g₁.1 w).1 (g₂.1 w).1).2.2 (P₁.1 w).1 (P₂.1 w).1
      rw [show blockPairAlgHom ℝ N M ((g₁.1 w).1, (g₂.1 w).1) = (g'.1 w).1 from
        (blockPairAlgHom_apply _ _).trans (h1 w).symm] at h
      simpa [archHermAct, archHermBlockL, realPlaceProj, blockPairSelfAdjointL_apply] using h)
    (funext fun w ↦ Subtype.ext <| by
      have h := (blockPairAlgHom_det_and_unitary (g₁.2 w).1 (g₂.2 w).1).2.2 (P₁.2 w).1 (P₂.2 w).1
      rw [show blockPairAlgHom ℂ N M ((g₁.2 w).1, (g₂.2 w).1) = (g'.2 w).1 from
        (blockPairAlgHom_apply _ _).trans (h2 w).symm] at h
      simpa [archHermAct, archHermBlockL, cpxPlaceProj, blockPairSelfAdjointL_apply] using h)
private theorem mfderiv_openSub_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {U₁ : TopologicalSpace.Opens E₁}
    {U₂ : TopologicalSpace.Opens E₂} {f : U₁ → U₂} {A : E₁ → E₂} {L : E₁ →L[ℝ] E₂} {x : U₁}
    (hcomp : ∀ y : U₁, (f y : E₂) = A y.1) (hA : HasFDerivAt A L x.1)
    (v : TangentSpace 𝓘(ℝ, E₁) x) :
    toAmb (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x v) = L (toAmb v) := by
  have h1 : (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ((Subtype.val : U₂ → E₂) ∘ f) x v : E₂) =
      (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x v : E₂) :=
    Manifold.mfderiv_subtype_val_comp_apply (f := f) (x := x) v
  rw [show toAmb (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x v) = _ from h1.symm,
    show (Subtype.val : U₂ → E₂) ∘ f = A ∘ Subtype.val from funext hcomp,
    Manifold.mfderiv_comp_subtype_val_apply (f := A) (x := x) v, mfderiv_eq_fderiv, hA.fderiv]; rfl
/-- Block-diagonal doubling `P ↦ diag(P, P)` on `ArchPosCone` (`\label{def:br-scf-cone-emb}`). -/
def archConeBlockDouble {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (P : ArchPosCone F₀ N) : ArchPosCone F₀ (N + N) :=
  ⟨archHermBlockL F₀ N N (P.1, P.1),
    ⟨fun w ↦ by simpa [archHermBlockL, realPlaceProj, blockPairSelfAdjointL_apply] using
        blockPairAlgHom_posDef (P.2.1 w) (P.2.1 w),
     fun w ↦ by simpa [archHermBlockL, cpxPlaceProj, blockPairSelfAdjointL_apply] using
        blockPairAlgHom_posDef (P.2.2 w) (P.2.2 w)⟩⟩
/-- Smoothness of `archConeBlockDouble` (`\label{lem:br-scf-block-pullback}`). -/
theorem contMDiff_archConeBlockDouble (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ (N + N)) ∞
      (archConeBlockDouble (F₀ := F₀) (N := N)) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff (archPosConeOpens F₀ (N + N)) _).1
    (((archHermBlockL F₀ N N).comp (.prod (.id ℝ _) (.id ℝ _))).contDiff.contMDiff.comp
      contMDiff_subtype_val)
/-- Basepoint, equivariance, and convex-combination laws for `archConeBlockDouble`
(`\label{lem:br-scf-block-pullback}`). -/
theorem archConeBlockDouble_laws {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} :
    archConeBlockDouble (archConeBasepoint F₀ N) = archConeBasepoint F₀ (N + N) ∧
    (∀ (g : ArchProd F₀ N) (g' : ArchProd F₀ (N + N)),
      (∀ w, (g'.1 w).1 = Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv
        (Matrix.fromBlocks (g.1 w).1 0 0 (g.1 w).1)) →
      (∀ w, (g'.2 w).1 = Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv
        (Matrix.fromBlocks (g.2 w).1 0 0 (g.2 w).1)) →
      ∀ P : ArchPosCone F₀ N,
        archConeBlockDouble (archConeAct g P) = archConeAct g' (archConeBlockDouble P)) ∧
    (∀ {ι : Type*} [Fintype ι] (c : ι → ℝ) (P : ι → ArchPosCone F₀ N) (Q : ArchPosCone F₀ N),
      Q.1 = ∑ i, c i • (P i).1 →
      (archConeBlockDouble Q).1 = ∑ i, c i • (archConeBlockDouble (P i)).1) :=
  ⟨Subtype.ext <| Prod.ext
      (funext fun _ ↦ Subtype.ext ((blockPairSelfAdjointL_apply ℝ N N _ _).trans (map_one _)))
      (funext fun _ ↦ Subtype.ext ((blockPairSelfAdjointL_apply ℂ N N _ _).trans (map_one _))),
   fun g g' h1 h2 P ↦ Subtype.ext (archHermBlockL_act g g g' h1 h2 P.1 P.1),
   fun c P Q hQ ↦ by
      change archHermBlockL F₀ N N (Q.1, Q.1) = _
      rw [show (Q.1, Q.1) = ∑ i, c i • ((P i).1, (P i).1) from
        Prod.ext (by rw [Prod.fst_sum]; simp [hQ]) (by rw [Prod.snd_sum]; simp [hQ]), map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul (archHermBlockL F₀ N N) (c i) _⟩
/-- Exact smooth-form pullback of `invSmoothForm` under `archConeBlockDouble`
(`\label{lem:br-scf-block-pullback}`). -/
theorem mpullback_archConeBlockDouble_invSmoothForm (F₀ : Type) [Field F₀] [NumberField F₀]
    (N q : ℕ) (φ : InvCartanForm F₀ (N + N) q) :
    SmoothForm.mpullback (archConeBlockDouble (F₀ := F₀) (N := N))
        (contMDiff_archConeBlockDouble F₀ N) (invSmoothForm φ) =
      invSmoothForm (invCartanBlockDoublePullback F₀ N q φ) := by
  ext P v; rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply, invSmoothForm_apply,
    invSmoothForm_apply]
  refine congrArg φ.1 <| funext fun i ↦ ?_
  let diagL : ArchHermSpace F₀ N →L[ℝ] ArchHermSpace F₀ (N + N) :=
    (archHermBlockL F₀ N N).comp (.prod (.id ℝ _) (.id ℝ _))
  dsimp only
  rw [mfderiv_openSub_apply (f := archConeBlockDouble) (fun _ ↦ rfl) diagL.hasFDerivAt (v i),
    cartanFrameAmbient_apply, cartanFrameAmbient_apply]
  by_cases hN : N = 0
  · subst hN; exact Prod.ext (funext fun _ ↦ Subtype.ext (Matrix.ext fun j _ ↦ Fin.elim0 j))
      (funext fun _ ↦ Subtype.ext (Matrix.ext fun j _ ↦ Fin.elim0 j))
  · have h2N : N + N ≠ 0 := by omega
    refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
    · simpa [cartanProj, archCartanBlockDouble, archCartanBlockL, archConeBlockDouble, diagL,
        archHermBlockL, realPlaceProj, blockPairSelfAdjointL_apply, hN, h2N]
        using blockPair_double_rpow_cartan (P.2.1 w) ((toAmb (v i)).1 w).1
    · simpa [cartanProj, archCartanBlockDouble, archCartanBlockL, archConeBlockDouble, diagL,
        archHermBlockL, cpxPlaceProj, blockPairSelfAdjointL_apply, hN, h2N]
        using blockPair_double_rpow_cartan (P.2.2 w) ((toAmb (v i)).2 w).1
/-- Upper-left stabilization `P ↦ diag(P, I_M)` on `ArchPosCone` (`\label{def:br-scf-cone-emb}`). -/
def archConeUpperLeft {F₀ : Type} [Field F₀] [NumberField F₀] {N M : ℕ}
    (P : ArchPosCone F₀ N) : ArchPosCone F₀ (N + M) :=
  ⟨archHermBlockL F₀ N M (P.1, (archConeBasepoint F₀ M).1),
   ⟨fun w ↦ by simpa [archHermBlockL, archConeBasepoint, selfAdjointOne, realPlaceProj,
      blockPairSelfAdjointL_apply] using blockPairAlgHom_posDef (P.2.1 w) Matrix.PosDef.one,
    fun w ↦ by simpa [archHermBlockL, archConeBasepoint, selfAdjointOne, cpxPlaceProj,
      blockPairSelfAdjointL_apply] using blockPairAlgHom_posDef (P.2.2 w) Matrix.PosDef.one⟩⟩
/-- Smoothness of `archConeUpperLeft` (`\label{lem:br-scf-det-homotopy}`). -/
theorem contMDiff_archConeUpperLeft (F₀ : Type) [Field F₀] [NumberField F₀] (N M : ℕ) :
    ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ (N + M)) ∞
      (archConeUpperLeft (F₀ := F₀) (N := N) (M := M)) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff (archPosConeOpens F₀ (N + M)) _).1
    ((archHermBlockL F₀ N M).contDiff.contMDiff.comp
      (contMDiff_subtype_val.prodMk_space contMDiff_const))
/-- Basepoint, equivariance, and affine-combination laws for `archConeUpperLeft`
(`\label{lem:br-scf-det-homotopy}`). -/
theorem archConeUpperLeft_laws {F₀ : Type} [Field F₀] [NumberField F₀] {N M : ℕ} :
    archConeUpperLeft (M := M) (archConeBasepoint F₀ N) = archConeBasepoint F₀ (N + M) ∧
    (∀ (g : ArchProd F₀ N) (g' : ArchProd F₀ (N + M)),
      (∀ w, (g'.1 w).1 = Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv
        (Matrix.fromBlocks (g.1 w).1 0 0 1)) →
      (∀ w, (g'.2 w).1 = Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv
        (Matrix.fromBlocks (g.2 w).1 0 0 1)) →
      ∀ P : ArchPosCone F₀ N,
        archConeUpperLeft (M := M) (archConeAct g P) =
          archConeAct g' (archConeUpperLeft (M := M) P)) ∧
    (∀ {ι : Type*} [Fintype ι] (c : ι → ℝ), ∑ i, c i = 1 → ∀ (P : ι → ArchPosCone F₀ N)
      (Q : ArchPosCone F₀ N), Q.1 = ∑ i, c i • (P i).1 →
      (archConeUpperLeft (M := M) Q).1 = ∑ i, c i • (archConeUpperLeft (M := M) (P i)).1) :=
  ⟨Subtype.ext <| Prod.ext
      (funext fun _ ↦ Subtype.ext ((blockPairSelfAdjointL_apply ℝ N M _ _).trans (map_one _)))
      (funext fun _ ↦ Subtype.ext ((blockPairSelfAdjointL_apply ℂ N M _ _).trans (map_one _))),
   fun g g' h1 h2 P ↦ Subtype.ext <| by
      have h1M : archHermAct (1 : ArchProd F₀ M) (archConeBasepoint F₀ M).1 =
          (archConeBasepoint F₀ M).1 :=
        congrArg Subtype.val (archConeAct_one (archConeBasepoint F₀ M))
      simpa only [archConeUpperLeft, archConeAct, h1M] using
        archHermBlockL_act g 1 g' h1 h2 P.1 (archConeBasepoint F₀ M).1,
   fun c hc P Q hQ ↦ by
      change archHermBlockL F₀ N M (Q.1, (archConeBasepoint F₀ M).1) = _
      rw [show (Q.1, (archConeBasepoint F₀ M).1) =
          ∑ i, c i • ((P i).1, (archConeBasepoint F₀ M).1) from
        Prod.ext (by rw [Prod.fst_sum]; simp [hQ])
          (by rw [Prod.snd_sum]; simp [← Finset.sum_smul, hc]), map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul (archHermBlockL F₀ N M) (c i) _⟩
/-- Determinant-normalization homotopy `H(P, t)_w = ((1 - t) + t · (det P_w)^(-1/N)) • P_w` on
`ArchPosCone F₀ N × [0, 1]` (`\label{def:br-scf-cone-emb}`). -/
def archConeDetHomotopy {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (x : ArchPosCone F₀ N × Set.Icc (0 : ℝ) 1) : ArchPosCone F₀ N :=
  let s (c : ℝ) : ℝ := (1 - x.2.1) + x.2.1 * c
  have hs {c : ℝ} (hc : 0 < c) : 0 < s c := by
    rcases eq_or_lt_of_le x.2.2.1 with ht | ht
    · simp [s, ← ht]
    · have : 0 < x.2.1 * c := mul_pos ht hc; have := x.2.2.2; linarith
  ⟨(fun w ↦ s (detScale N (x.1.1.1 w).1) • x.1.1.1 w,
    fun w ↦ s (detScale N (x.1.1.2 w).1) • x.1.1.2 w),
   ⟨fun w ↦ (x.1.2.1 w).smul (hs (detScale_pos (x.1.2.1 w))),
    fun w ↦ (x.1.2.2 w).smul (hs (detScale_pos (x.1.2.2 w)))⟩⟩
/-- Smoothness, `t = 0` endpoint, and $G$-equivariance of `archConeDetHomotopy`
(`\label{lem:br-scf-det-homotopy}`). -/
theorem archConeDetHomotopy_specs (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    ContMDiff (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1)) 𝓘(ℝ, ArchHermSpace F₀ N) ∞
      (archConeDetHomotopy (F₀ := F₀) (N := N)) ∧
    (∀ P : ArchPosCone F₀ N, archConeDetHomotopy (P, (0 : Set.Icc (0 : ℝ) 1)) = P) ∧
    (∀ (g : ArchProd F₀ N) (P : ArchPosCone F₀ N) (t : Set.Icc (0 : ℝ) 1),
      archConeDetHomotopy (archConeAct g P, t) = archConeAct g (archConeDetHomotopy (P, t))) := by
  refine ⟨(TauCeti.ContMDiff.subtypeVal_comp_iff (archPosConeOpens F₀ N) _).1 ?_,
    fun P ↦ Subtype.ext <| Prod.ext (funext fun _ ↦ Subtype.ext (by simp [archConeDetHomotopy]))
      (funext fun _ ↦ Subtype.ext (by simp [archConeDetHomotopy])),
    fun g P t ↦ Subtype.ext <| Prod.ext
      (funext fun w ↦ Subtype.ext <| by
        have h := detScale_sl_conj (g.1 w) (P.1.1 w).1
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
        simp [archConeDetHomotopy, archConeAct, archHermAct, h])
      (funext fun w ↦ Subtype.ext (by simp [archConeDetHomotopy, archConeAct, archHermAct,
        detScale_sl_conj]))⟩
  have ht : ContMDiff (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun x : ArchPosCone F₀ N × Set.Icc (0 : ℝ) 1 ↦ (x.2 : ℝ)) :=
    (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)).comp contMDiff_snd
  have hP : ContMDiff (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1)) 𝓘(ℝ, ArchHermSpace F₀ N) ∞
      (fun x : ArchPosCone F₀ N × Set.Icc (0 : ℝ) 1 ↦ (x.1 : ArchHermSpace F₀ N)) :=
    contMDiff_subtype_val.comp contMDiff_fst
  let hplace {𝕜 : Type} [RCLike 𝕜] (pr : ArchHermSpace F₀ N →L[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜))
      (hpos : ∀ x : ArchPosCone F₀ N × Set.Icc (0 : ℝ) 1, (pr x.1.1).1.PosDef) :=
    (((contMDiff_const (c := (1 : ℝ))).sub ht).add (contDiff_mul.contMDiff.comp (ht.prodMk_space
      (show ContMDiff (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
          (fun x : ArchPosCone F₀ N × Set.Icc (0 : ℝ) 1 ↦ detScale N (pr x.1.1).1) from fun x ↦
        ((contDiffOn_detScale (pr x.1.1).1 (hpos x)).contMDiffWithinAt.comp x
          ((((selfAdjointValL 𝕜 N).contDiff.contMDiff.comp (pr.contDiff.contMDiff.comp hP))
            x).contMDiffWithinAt)
          (fun y _ ↦ hpos y)).contMDiffAt Filter.univ_mem)))).smul (pr.contDiff.contMDiff.comp hP)
  exact ContMDiff.prodMk_space
    (contMDiff_pi_module_iff.2 fun w ↦ hplace (realPlaceProj w) fun x ↦ x.1.2.1 w)
    (contMDiff_pi_module_iff.2 fun w ↦ hplace (cpxPlaceProj w) fun x ↦ x.1.2.2 w)
/-- Exact smooth-form pullback at the `t = 1` determinant-normalized slice (`1 ≤ N`)
(`\label{lem:br-scf-det-homotopy}`). -/
theorem mpullback_upperLeft_detNorm_invSmoothForm (F₀ : Type) [Field F₀] [NumberField F₀]
    {N M q : ℕ} (hN : 1 ≤ N) (φ : InvCartanForm F₀ (N + M) q) :
    TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ (N + M))
        (fun P ↦ archConeUpperLeft (M := M) (archConeDetHomotopy (P, (1 : Set.Icc (0 : ℝ) 1))))
        (invSmoothForm φ).1 =
      (invSmoothForm (invCartanUpperLeftPullback F₀ N M q φ)).1 := by
  funext P; ext v; rw [TauCeti.mpullback_apply, invSmoothForm_apply, invSmoothForm_apply]
  refine congrArg φ.1 <| funext fun i ↦ ?_
  choose LR hLR hdR using fun w : RealPlace F₀ ↦
    hasFDerivAt_detNorm_upperLeft_selfAdjoint (M := M) (P.2.1 w)
  choose LC hLC hdC using fun w : ComplexPlace F₀ ↦
    hasFDerivAt_detNorm_upperLeft_selfAdjoint (M := M) (P.2.2 w)
  have hA := (hasFDerivAt_pi.2 fun w ↦ (hdR w).comp P.1 (realPlaceProj w).hasFDerivAt).prodMk
    (hasFDerivAt_pi.2 fun w ↦ (hdC w).comp P.1 (cpxPlaceProj w).hasFDerivAt)
  dsimp only
  rw [mfderiv_openSub_apply (fun Q ↦ Prod.ext
      (funext fun _ ↦ Subtype.ext (by simp [archConeUpperLeft, archConeDetHomotopy, archHermBlockL,
        archConeBasepoint, selfAdjointOne, realPlaceProj, blockPairSelfAdjointL_apply]))
      (funext fun _ ↦ Subtype.ext (by simp [archConeUpperLeft, archConeDetHomotopy, archHermBlockL,
        archConeBasepoint, selfAdjointOne, cpxPlaceProj, blockPairSelfAdjointL_apply]))) hA (v i),
    cartanFrameAmbient_apply, cartanFrameAmbient_apply]
  have hN0 : N ≠ 0 := by omega
  have hNM0 : N + M ≠ 0 := by omega
  refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
  · simpa [cartanProj, archCartanUpperLeft, archCartanBlockL, archConeUpperLeft,
      archConeDetHomotopy, archHermBlockL, archConeBasepoint, selfAdjointOne, realPlaceProj,
      blockPairSelfAdjointL_apply, hN0, hNM0, hLR] using blockPair_upperLeft_detNorm_cartan
        (M := M) hN0 (P.2.1 w) ((toAmb (v i)).1 w).2
  · simpa [cartanProj, archCartanUpperLeft, archCartanBlockL, archConeUpperLeft,
      archConeDetHomotopy, archHermBlockL, archConeBasepoint, selfAdjointOne, cpxPlaceProj,
      blockPairSelfAdjointL_apply, hN0, hNM0, hLC] using blockPair_upperLeft_detNorm_cartan
        (M := M) hN0 (P.2.2 w) ((toAmb (v i)).2 w).2
end BlockEmbeddingAndDetNorm
end PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
end
