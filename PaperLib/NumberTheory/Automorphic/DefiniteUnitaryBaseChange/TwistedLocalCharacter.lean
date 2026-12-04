/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Trace
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArthurParameterWeights
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.CompactWeylCharacter
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.EndoscopicCharacterLift
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedWeylIntegration
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Twisted Local Characters, Shintani–Clozel Base-Change Identities, and Endoscopic Transfer

Develops the unconditional theory of twisted Harish-Chandra characters, $\theta$-intertwining
normalizations, Shintani–Clozel local base-change character identities on $\mathrm{U}(n) \times
\mathrm{U}(n)$, twisted Schur–Weyl orthonormality and spectral separation, elliptic endoscopic and
multi-block Adams–Johnson character transfers, low-rank explicit realizations ($n = 1, 2, 3$), and
hypothesis-sharpness counterexamples under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) (Arthur–Clozel 1989, Ch. 1; Clozel 1990; Labesse 2011, Ch. 3–4; Weyl 1939, Ch. VII).
-/

public noncomputable section

open Complex MeasureTheory
open scoped BigOperators ComplexConjugate Matrix TensorProduct Topology

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
private lemma continuous_finset_sum_tlc {X A ι : Type*} [TopologicalSpace X] [AddCommMonoid A]
    [TopologicalSpace A] [ContinuousAdd A] (s : Finset ι) {f : ι → X → A}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma continuous_finset_prod_tlc {X M ι : Type*} [TopologicalSpace X] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.prod_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Twisted Characters and $\theta$-Intertwining Normalization -/

section TwistedCharactersAndNormalization
section GeneralRing
variable {G K V V₁ V₂ : Type*} [Group G] [CommRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
/-- Twisted group conjugation $h \cdot_\theta g = h g \theta(h)^{-1}$ (Arthur–Clozel 1989). -/
@[expose] def twistedGroupConj (θ : G ≃* G) (h g : G) : G := h * g * (θ h)⁻¹
/-- Linear $\theta$-intertwiner predicate $I \circ \rho(g) = \rho(\theta(g)) \circ I$. -/
@[expose] def IsLinearTwistedIntertwiner (ρ : G →* (V ≃ₗ[K] V)) (θ : G ≃* G)
    (I : V →ₗ[K] V) : Prop :=
  ∀ g : G, I.comp (ρ g).toLinearMap = (ρ (θ g)).toLinearMap.comp I
/-- Invertible linear $\theta$-intertwiner predicate on `I : V ≃ₗ[K] V`. -/
@[expose] def IsLinearEquivTwistedIntertwiner (ρ : G →* (V ≃ₗ[K] V)) (θ : G ≃* G)
    (I : V ≃ₗ[K] V) : Prop :=
  IsLinearTwistedIntertwiner ρ θ I.toLinearMap
/-- Schur-scalar endomorphism property: every $G$-equivariant endomorphism is a scalar. -/
@[expose] def IsSchurScalarSpace (ρ : G →* (V ≃ₗ[K] V)) : Prop :=
  ∀ T : V →ₗ[K] V, (∀ g : G, T.comp (ρ g).toLinearMap = (ρ g).toLinearMap.comp T) →
    ∃ c : K, T = c • LinearMap.id
/-- Algebraic irreducibility of a linear representation $\rho : G \to \mathrm{GL}_K(V)$. -/
@[expose] def IsIrreducibleLinearRep (ρ : G →* (V ≃ₗ[K] V)) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule K V, (∀ (g : G) (v : V), v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤
/-- Twisted trace character $\Theta_\rho^\theta(g) = \mathrm{tr}_K(\rho(g) \circ I_\theta)$. -/
@[expose] def twistedTraceChar (ρ : G →* (V ≃ₗ[K] V)) (I : V →ₗ[K] V) (g : G) : K :=
  LinearMap.trace K V ((ρ g).toLinearMap.comp I)
@[simp] theorem twistedTraceChar_one (ρ : G →* (V ≃ₗ[K] V)) (I : V →ₗ[K] V) :
    twistedTraceChar ρ I 1 = LinearMap.trace K V I := by unfold twistedTraceChar; rw [map_one]; rfl
@[simp] theorem twistedTraceChar_smul_intertwiner (ρ : G →* (V ≃ₗ[K] V)) (I : V →ₗ[K] V)
    (c : K) (g : G) : twistedTraceChar ρ (c • I) g = c * twistedTraceChar ρ I g := by
  unfold twistedTraceChar; rw [LinearMap.comp_smul, map_smul, smul_eq_mul]
@[simp] theorem twistedTraceChar_neg_intertwiner (ρ : G →* (V ≃ₗ[K] V)) (I : V →ₗ[K] V) (g : G) :
    twistedTraceChar ρ (-I) g = -twistedTraceChar ρ I g := by
  unfold twistedTraceChar; rw [LinearMap.comp_neg, map_neg]
/-- **$\theta$-Conjugacy Invariance**: $\Theta_\rho^\theta(h g \theta(h)^{-1}) =
\Theta_\rho^\theta(g)$. -/
theorem twistedTraceChar_twistedConj_invariant [Module.Free K V] [Module.Finite K V]
    {ρ : G →* (V ≃ₗ[K] V)} {θ : G ≃* G} {I : V →ₗ[K] V}
    (hI : IsLinearTwistedIntertwiner ρ θ I) (h g : G) :
    twistedTraceChar ρ I (twistedGroupConj θ h g) = twistedTraceChar ρ I g := by
  unfold twistedTraceChar twistedGroupConj
  have hinter : (ρ (θ h)⁻¹).toLinearMap.comp I = I.comp (ρ h⁻¹).toLinearMap := by
    rw [← map_inv θ]; exact (hI h⁻¹).symm
  have hcancel : (ρ h⁻¹).toLinearMap.comp (ρ h).toLinearMap = LinearMap.id :=
    LinearMap.ext fun v ↦ by
      change (ρ h⁻¹ * ρ h) v = v; rw [← map_mul, inv_mul_cancel, map_one]; rfl
  rw [show (ρ (h * g * (θ h)⁻¹)).toLinearMap = (ρ h).toLinearMap.comp
        ((ρ g).toLinearMap.comp (ρ (θ h)⁻¹).toLinearMap) from by rw [map_mul, map_mul]; rfl,
    LinearMap.comp_assoc, LinearMap.comp_assoc, hinter,
    LinearMap.trace_comp_comm' ((ρ g).toLinearMap.comp (I.comp (ρ h⁻¹).toLinearMap))
      (ρ h).toLinearMap, LinearMap.comp_assoc, LinearMap.comp_assoc, hcancel, LinearMap.comp_id]
/-- **Scalar Ambiguity of $\theta$-Intertwiners on Schur-Scalar Spaces**. -/
theorem existsUnique_smul_of_isSchurScalarSpace [IsDomain K] [Module.IsTorsionFree K V]
    [Nontrivial V] {ρ : G →* (V ≃ₗ[K] V)} {θ : G ≃* G} (hschur : IsSchurScalarSpace ρ)
    {I₁ : V ≃ₗ[K] V} {I₂ : V →ₗ[K] V}
    (hI₁ : IsLinearEquivTwistedIntertwiner ρ θ I₁) (hI₂ : IsLinearTwistedIntertwiner ρ θ I₂) :
    ∃! c : K, I₂ = c • I₁.toLinearMap := by
  obtain ⟨c, hc⟩ := hschur (I₁.symm.toLinearMap.comp I₂) fun g ↦ by
    have h1 : I₁.symm.toLinearMap.comp (ρ (θ g)).toLinearMap =
        (ρ g).toLinearMap.comp I₁.symm.toLinearMap := LinearMap.ext fun v ↦ I₁.injective <| by
      simpa using (LinearMap.congr_fun (hI₁ g) (I₁.symm v)).symm
    rw [LinearMap.comp_assoc, hI₂ g, ← LinearMap.comp_assoc, h1, LinearMap.comp_assoc]
  have hI₂_eq : I₂ = c • I₁.toLinearMap := by
    rw [show I₂ = I₁.toLinearMap.comp (I₁.symm.toLinearMap.comp I₂) from LinearMap.ext fun _ ↦ by
      simp, hc, LinearMap.comp_smul, LinearMap.comp_id]
  refine ⟨c, hI₂_eq, fun c' hc' ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  exact smul_left_injective K (fun h0 ↦ hv₀ (I₁.injective (h0.trans (map_zero I₁).symm))) <| by
    simpa [LinearMap.smul_apply] using LinearMap.congr_fun (hc'.symm.trans hI₂_eq) v₀
/-- **Canonical $\pm 1$ Sign Uniqueness for Involutive $\theta$-Intertwiners**. -/
theorem eq_or_eq_neg_of_involutive_intertwiner [IsDomain K] [Module.IsTorsionFree K V]
    [Nontrivial V] {ρ : G →* (V ≃ₗ[K] V)} {θ : G ≃* G} (hschur : IsSchurScalarSpace ρ)
    {I₁ I₂ : V ≃ₗ[K] V} (hI₁ : IsLinearEquivTwistedIntertwiner ρ θ I₁)
    (hI₂ : IsLinearEquivTwistedIntertwiner ρ θ I₂)
    (hsq₁ : I₁.toLinearMap.comp I₁.toLinearMap = LinearMap.id)
    (hsq₂ : I₂.toLinearMap.comp I₂.toLinearMap = LinearMap.id) :
    (I₂.toLinearMap = I₁.toLinearMap ∨ I₂.toLinearMap = -I₁.toLinearMap) ∧
      ((∀ g : G, twistedTraceChar ρ I₂.toLinearMap g = twistedTraceChar ρ I₁.toLinearMap g) ∨
        (∀ g : G, twistedTraceChar ρ I₂.toLinearMap g = -twistedTraceChar ρ I₁.toLinearMap g)) := by
  obtain ⟨c, hc, _⟩ := existsUnique_smul_of_isSchurScalarSpace hschur hI₁ hI₂
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hsq_id : (c * c) • (LinearMap.id : V →ₗ[K] V) = LinearMap.id := by
    conv_lhs => rw [← hsq₁, ← smul_smul, ← LinearMap.comp_smul, ← LinearMap.smul_comp, ← hc, hsq₂]
  have hv : (c * c) • v₀ = v₀ := by
    simpa [LinearMap.smul_apply] using LinearMap.congr_fun hsq_id v₀
  have hcc : c * c = 1 := smul_left_injective K hv₀ (hv.trans (one_smul K v₀).symm)
  rcases mul_eq_zero.mp (by linear_combination hcc : (c - 1) * (c + 1) = 0) with h1 | h2
  · have hc1 : c = 1 := sub_eq_zero.mp h1; subst hc1; rw [one_smul] at hc
    exact ⟨Or.inl hc, Or.inl fun g ↦ by rw [hc]⟩
  · have hc2 : c = -1 := eq_neg_of_add_eq_zero_left h2; subst hc2; rw [neg_one_smul] at hc
    exact ⟨Or.inr hc, Or.inr fun g ↦ by rw [hc, twistedTraceChar_neg_intertwiner]⟩
/-- Direct sum representation $\rho_1 \oplus \rho_2$. -/
@[expose] def directSumRep (ρ₁ : G →* (V₁ ≃ₗ[K] V₁)) (ρ₂ : G →* (V₂ ≃ₗ[K] V₂)) :
    G →* ((V₁ × V₂) ≃ₗ[K] (V₁ × V₂)) where
  toFun g := LinearEquiv.prodCongr (ρ₁ g) (ρ₂ g)
  map_one' := LinearEquiv.ext fun ⟨_, _⟩ ↦ by simp
  map_mul' _ _ := LinearEquiv.ext fun ⟨_, _⟩ ↦ by simp
/-- **Direct-Sum Additivity**: $\Theta_{\rho_1 \oplus \rho_2}^\theta = \Theta_{\rho_1}^\theta +
\Theta_{\rho_2}^\theta$. -/
theorem twistedTraceChar_directSum [Module.Free K V₁] [Module.Finite K V₁]
    [Module.Free K V₂] [Module.Finite K V₂] (ρ₁ : G →* (V₁ ≃ₗ[K] V₁)) (ρ₂ : G →* (V₂ ≃ₗ[K] V₂))
    (I₁ : V₁ →ₗ[K] V₁) (I₂ : V₂ →ₗ[K] V₂) (g : G) :
    twistedTraceChar (directSumRep ρ₁ ρ₂) (LinearMap.prodMap I₁ I₂) g =
      twistedTraceChar ρ₁ I₁ g + twistedTraceChar ρ₂ I₂ g := by
  classical
  let b₁ := Module.Free.chooseBasis K V₁; let b₂ := Module.Free.chooseBasis K V₂
  unfold twistedTraceChar
  rw [LinearMap.trace_eq_matrix_trace K (b₁.prod b₂), LinearMap.trace_eq_matrix_trace K b₁,
    LinearMap.trace_eq_matrix_trace K b₂, Matrix.trace, Matrix.trace, Matrix.trace,
    Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ by simp [LinearMap.toMatrix_apply, directSumRep])
    (Finset.sum_congr rfl fun _ _ ↦ by simp [LinearMap.toMatrix_apply, directSumRep])
/-- Off-diagonal block swap operator $(v_1, v_2) \mapsto (J_{12} v_2, J_{21} v_1)$. -/
@[expose] def prodSwapLinearMap (J₁₂ : V₂ →ₗ[K] V₁) (J₂₁ : V₁ →ₗ[K] V₂) :
    (V₁ × V₂) →ₗ[K] (V₁ × V₂) :=
  LinearMap.prod (J₁₂.comp (LinearMap.snd K V₁ V₂)) (J₂₁.comp (LinearMap.fst K V₁ V₂))
/-- **Off-Diagonal Block-Swap Trace Vanishing**. -/
theorem twistedTraceChar_directSum_offDiagSwap_eq_zero [Module.Free K V₁] [Module.Finite K V₁]
    [Module.Free K V₂] [Module.Finite K V₂] (ρ₁ : G →* (V₁ ≃ₗ[K] V₁)) (ρ₂ : G →* (V₂ ≃ₗ[K] V₂))
    (J₁₂ : V₂ →ₗ[K] V₁) (J₂₁ : V₁ →ₗ[K] V₂) (g : G) :
    twistedTraceChar (directSumRep ρ₁ ρ₂) (prodSwapLinearMap J₁₂ J₂₁) g = 0 := by
  classical
  unfold twistedTraceChar
  rw [LinearMap.trace_eq_matrix_trace K ((Module.Free.chooseBasis K V₁).prod
      (Module.Free.chooseBasis K V₂)), Matrix.trace, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun _ _ ↦ by
      simp [LinearMap.toMatrix_apply, directSumRep, prodSwapLinearMap],
    Finset.sum_eq_zero fun _ _ ↦ by
      simp [LinearMap.toMatrix_apply, directSumRep, prodSwapLinearMap], add_zero]
/-- Diagonal tensor product representation $\rho_1 \otimes \rho_2$. -/
@[expose] def tensorProdRep (ρ₁ : G →* (V₁ ≃ₗ[K] V₁)) (ρ₂ : G →* (V₂ ≃ₗ[K] V₂)) :
    G →* ((V₁ ⊗[K] V₂) ≃ₗ[K] (V₁ ⊗[K] V₂)) where
  toFun g := TensorProduct.congr (ρ₁ g) (ρ₂ g)
  map_one' := LinearEquiv.toLinearMap_injective <| TensorProduct.ext' fun _ _ ↦ by simp
  map_mul' _ _ := LinearEquiv.toLinearMap_injective <| TensorProduct.ext' fun _ _ ↦ by simp
/-- **Tensor-Product Multiplicativity**: $\Theta_{\rho_1 \otimes \rho_2}^\theta =
\Theta_{\rho_1}^\theta \cdot \Theta_{\rho_2}^\theta$. -/
theorem twistedTraceChar_tensorProd [Module.Free K V₁] [Module.Finite K V₁]
    [Module.Free K V₂] [Module.Finite K V₂] (ρ₁ : G →* (V₁ ≃ₗ[K] V₁)) (ρ₂ : G →* (V₂ ≃ₗ[K] V₂))
    (I₁ : V₁ →ₗ[K] V₁) (I₂ : V₂ →ₗ[K] V₂) (g : G) :
    twistedTraceChar (tensorProdRep ρ₁ ρ₂) (TensorProduct.map I₁ I₂) g =
      twistedTraceChar ρ₁ I₁ g * twistedTraceChar ρ₂ I₂ g := by
  unfold twistedTraceChar
  rw [show (tensorProdRep ρ₁ ρ₂ g).toLinearMap.comp (TensorProduct.map I₁ I₂) =
        TensorProduct.map ((ρ₁ g).toLinearMap.comp I₁) ((ρ₂ g).toLinearMap.comp I₂) from
      TensorProduct.ext' fun _ _ ↦ by simp [tensorProdRep], LinearMap.trace_tensorProduct']
/-- Outer tensor product representation $\rho_1 \boxtimes \rho_2$ on $G_1 \times G_2$. -/
@[expose] def outerTensorProdRep {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ρ₁ : G₁ →* (V₁ ≃ₗ[K] V₁)) (ρ₂ : G₂ →* (V₂ ≃ₗ[K] V₂)) :
    (G₁ × G₂) →* ((V₁ ⊗[K] V₂) ≃ₗ[K] (V₁ ⊗[K] V₂)) where
  toFun p := TensorProduct.congr (ρ₁ p.1) (ρ₂ p.2)
  map_one' := LinearEquiv.toLinearMap_injective <| TensorProduct.ext' fun _ _ ↦ by simp
  map_mul' _ _ := LinearEquiv.toLinearMap_injective <| TensorProduct.ext' fun _ _ ↦ by simp
/-- Contragredient (dual) representation $\rho^\vee(g) = (\rho(g^{-1}))^*$. -/
@[expose] def contragredientLinearRep (ρ : G →* (V ≃ₗ[K] V)) :
    G →* (Module.Dual K V ≃ₗ[K] Module.Dual K V) where
  toFun g := (ρ g⁻¹).dualMap
  map_one' := LinearEquiv.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp
  map_mul' g₁ g₂ := LinearEquiv.ext fun φ ↦ LinearMap.ext fun v ↦ by
    change φ (ρ (g₁ * g₂)⁻¹ v) = φ (ρ g₂⁻¹ (ρ g₁⁻¹ v)); rw [mul_inv_rev, map_mul]; rfl
@[simp] theorem contragredientLinearRep_apply (ρ : G →* (V ≃ₗ[K] V)) (g : G)
    (φ : Module.Dual K V) (v : V) : contragredientLinearRep ρ g φ v = φ (ρ g⁻¹ v) := rfl
end GeneralRing

/-- **Schur's Lemma for Finite-Dimensional Irreducible Complex Representations**. -/
theorem isSchurScalarSpace_of_irreducible {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : G →* (V ≃ₗ[ℂ] V)} (hirr : IsIrreducibleLinearRep ρ) : IsSchurScalarSpace ρ := by
  have _ : Nontrivial V := hirr.1; intro T hT
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  let W : Submodule ℂ V := Module.End.eigenspace T c
  have hW_top : W = ⊤ := (hirr.2 W fun g v hv ↦ by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have hc' := LinearMap.congr_fun (hT g) v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc'; rw [hc', hv, map_smul]
  ).resolve_left hc
  refine ⟨c, LinearMap.ext fun v ↦ ?_⟩
  have hv : v ∈ W := hW_top.symm ▸ Submodule.mem_top
  exact Module.End.mem_eigenspace_iff.mp hv
end TwistedCharactersAndNormalization

/-! ### 2. Swap-Contragredient Twist on $\mathrm{U}(n) \times \mathrm{U}(n)$ and Shintani–Clozel -/

section SwapContragredientAndShintaniClozel
private lemma trace_dualMap_eq {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (f : V →ₗ[R] V) :
    LinearMap.trace R (Module.Dual R V) f.dualMap = LinearMap.trace R V f := by
  classical
  let b := Module.Free.chooseBasis R V
  rw [LinearMap.trace_eq_matrix_trace R b.dualBasis, LinearMap.trace_eq_matrix_trace R b,
    Matrix.trace, Matrix.trace]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      b.dualBasis_repr, LinearMap.dualMap_apply, b.dualBasis_apply]
/-- Swap permutation matrix $S \in M_{m^2}(\mathbb{C})$ sending $(i, j) \mapsto (j, i)$. -/
@[expose] def matrixSwapPerm (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  Matrix.of fun p q ↦ if p = (q.2, q.1) then 1 else 0
/-- **Matrix Kronecker-Adjoint Swap Trace Identity**:
$\mathrm{tr}((A \otimes B^*) \circ S) = \mathrm{tr}(A B^*)$. -/
theorem matrix_trace_kronecker_conjTranspose_mul_swap {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    (Matrix.kroneckerMap (· * ·) A Bᴴ * matrixSwapPerm m).trace = (A * Bᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j
      (fun _ _ hkj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [matrixSwapPerm, hkj])
      (fun h ↦ absurd (Finset.mem_univ j) h),
    Finset.sum_eq_single i (fun _ _ hli ↦ by simp [matrixSwapPerm, hli])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp [matrixSwapPerm, Matrix.kroneckerMap_apply]
/-- **Linear-Algebra Adjoint Swap Trace Identity**:
$\mathrm{tr}_{V \otimes V}((A \otimes B^*) \circ \mathrm{swap}) = \mathrm{tr}_V(A \circ B^*)$. -/
theorem trace_tensorMap_adjoint_comp_swap {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (A B : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ (V ⊗[ℂ] V)
        ((TensorProduct.map A (LinearMap.adjoint B)).comp (TensorProduct.comm ℂ V V).toLinearMap) =
      LinearMap.trace ℂ V (A.comp (LinearMap.adjoint B)) := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℂ (b.tensorProduct b), LinearMap.trace_eq_matrix_trace ℂ b,
    LinearMap.toMatrix_comp b b b, Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
      Module.Basis.tensorProduct_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
      TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, mul_comm]
private def dualSwapCross {R V₁ V₂ ι₁ ι₂ : Type*} [CommRing R] [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (b₁ : Module.Basis ι₁ R V₁) (b₂ : Module.Basis ι₂ R V₂) :
    (V₁ ⊗[R] Module.Dual R V₂) ≃ₗ[R] (V₂ ⊗[R] Module.Dual R V₁) :=
  (TensorProduct.congr (LinearEquiv.refl R V₁) (b₂.equiv b₂.dualBasis (Equiv.refl ι₂)).symm).trans
    ((TensorProduct.comm R V₁ V₂).trans
      (TensorProduct.congr (LinearEquiv.refl R V₂) (b₁.equiv b₁.dualBasis (Equiv.refl ι₁))))
private lemma dualSwapCross_tmul {R V₁ V₂ ι₁ ι₂ : Type*} [CommRing R] [AddCommGroup V₁]
    [Module R V₁] [AddCommGroup V₂] [Module R V₂] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (b₁ : Module.Basis ι₁ R V₁) (b₂ : Module.Basis ι₂ R V₂) (i : ι₁) (j : ι₂) :
    dualSwapCross b₁ b₂ (b₁ i ⊗ₜ[R] b₂.dualBasis j) = b₂ j ⊗ₜ[R] b₁.dualBasis i := by
  let φ₁ := b₁.equiv b₁.dualBasis (Equiv.refl ι₁); let φ₂ := b₂.equiv b₂.dualBasis (Equiv.refl ι₂)
  change (TensorProduct.congr (LinearEquiv.refl R V₂) φ₁) ((TensorProduct.comm R V₁ V₂)
    ((TensorProduct.congr (LinearEquiv.refl R V₁) φ₂.symm) (b₁ i ⊗ₜ[R] b₂.dualBasis j))) = _
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    show b₂.dualBasis j = φ₂ (b₂ j) by simp [φ₂, Module.Basis.equiv_apply],
    φ₂.symm_apply_apply, TensorProduct.comm_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  simp [φ₁, Module.Basis.equiv_apply]
private lemma dualSwapCross_symm_eq {R V₁ V₂ ι₁ ι₂ : Type*} [CommRing R] [AddCommGroup V₁]
    [Module R V₁] [AddCommGroup V₂] [Module R V₂] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (b₁ : Module.Basis ι₁ R V₁) (b₂ : Module.Basis ι₂ R V₂) :
    (dualSwapCross b₁ b₂).symm = dualSwapCross b₂ b₁ :=
  LinearEquiv.toLinearMap_injective <| (b₂.tensorProduct b₁.dualBasis).ext fun ⟨_, _⟩ ↦
    (dualSwapCross b₁ b₂).injective <| by
      simp only [LinearEquiv.coe_toLinearMap, Module.Basis.tensorProduct_apply,
        LinearEquiv.apply_symm_apply, dualSwapCross_tmul]
/-- Canonical basis-induced dual-space swap $S_b : V \otimes_R V^* \simeq_R V \otimes_R V^*$. -/
def dualTensorSwap {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R V) :
    (V ⊗[R] Module.Dual R V) ≃ₗ[R] (V ⊗[R] Module.Dual R V) :=
  dualSwapCross b b
theorem dualTensorSwap_tmul {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R V) (i j : ι) :
    dualTensorSwap b (b i ⊗ₜ[R] b.dualBasis j) = b j ⊗ₜ[R] b.dualBasis i :=
  dualSwapCross_tmul b b i j
theorem dualTensorSwap_involutive {R V ι : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R V) :
    (dualTensorSwap b).toLinearMap.comp (dualTensorSwap b).toLinearMap = LinearMap.id :=
  LinearMap.ext fun u ↦ by
    change dualSwapCross b b (dualSwapCross b b u) = u
    conv_lhs => arg 2; rw [← dualSwapCross_symm_eq b b]
    exact (dualSwapCross b b).apply_symm_apply u
/-- **Dual-Space Swap Trace Identity**: $\mathrm{tr}_{V \otimes V^*}((A \otimes B^*) \circ S_b)
= \mathrm{tr}(M_b(A)\,M_b(B)^{\mathsf{T}})$. -/
theorem trace_tensorMap_dualMap_comp_dualTensorSwap {R V ι : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R V)
    (A B : V →ₗ[R] V) :
    LinearMap.trace R (V ⊗[R] Module.Dual R V)
        ((TensorProduct.map A B.dualMap).comp (dualTensorSwap b).toLinearMap) =
      (LinearMap.toMatrix b b A * (LinearMap.toMatrix b b B)ᵀ).trace := by
  rw [LinearMap.trace_eq_matrix_trace R (b.tensorProduct b.dualBasis), Matrix.trace, Matrix.trace,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
      Module.Basis.tensorProduct_apply, LinearEquiv.coe_toLinearMap, dualTensorSwap_tmul,
      TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
      LinearMap.toMatrix_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply, b.dualBasis_repr,
      LinearMap.dualMap_apply, b.dualBasis_apply, mul_comm]
/-- Swap-contragredient involution $\theta(\theta_1, \theta_2) = (-\theta_2, -\theta_1)$. -/
@[expose] def torusSwapContra (n : ℕ) (θ₁ θ₂ : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) := (-θ₂, -θ₁)
/-- Base-change norm map $N(\theta_1, \theta_2) = \theta_1 - \theta_2$. -/
@[expose] def torusNormMap (n : ℕ) (θ₁ θ₂ : Fin n → ℝ) : Fin n → ℝ := θ₁ - θ₂
/-- Swap-contragredient automorphism $(z_1, z_2) \mapsto (z_2^{-1}, z_1^{-1})$ on
$(S^1)^n \times (S^1)^n$. -/
@[expose] def circleTorusSwapContraAut (n : ℕ) :
    ((Fin n → Circle) × (Fin n → Circle)) ≃* ((Fin n → Circle) × (Fin n → Circle)) where
  toFun p := (p.2⁻¹, p.1⁻¹); invFun p := (p.2⁻¹, p.1⁻¹)
  left_inv p := by ext k <;> simp
  right_inv p := by ext k <;> simp
  map_mul' p q := by ext k <;> simp [mul_comm]
/-- Multiplicative norm homomorphism $N(z_1, z_2) = z_1 z_2^{-1}$ on $(S^1)^n \times (S^1)^n$. -/
@[expose] def circleTorusNormHom (n : ℕ) :
    ((Fin n → Circle) × (Fin n → Circle)) →* (Fin n → Circle) where
  toFun p := p.1 * p.2⁻¹
  map_one' := by simp
  map_mul' p q := by ext k; simp [mul_comm, mul_left_comm, mul_assoc]
theorem circleTorusNormHom_twistedConj (n : ℕ) (h g : (Fin n → Circle) × (Fin n → Circle)) :
    circleTorusNormHom n (twistedGroupConj (circleTorusSwapContraAut n) h g) =
      circleTorusNormHom n g := by
  funext k; apply Subtype.ext
  change ((h.1 k * g.1 k * ((h.2 k)⁻¹)⁻¹) * (h.2 k * g.2 k * ((h.1 k)⁻¹)⁻¹)⁻¹ : Circle).val = _
  congr 1; simp only [inv_inv, mul_inv_rev]
  calc h.1 k * g.1 k * h.2 k * ((h.1 k)⁻¹ * ((g.2 k)⁻¹ * (h.2 k)⁻¹))
      = (h.1 k * (h.1 k)⁻¹) * (h.2 k * (h.2 k)⁻¹) * (g.1 k * (g.2 k)⁻¹) := by ac_rfl
    _ = g.1 k * (g.2 k)⁻¹ := by rw [mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]
theorem circleTorusNormHom_exp (n : ℕ) (θ₁ θ₂ : Fin n → ℝ) :
    circleTorusNormHom n (fun k ↦ Circle.exp (θ₁ k), fun k ↦ Circle.exp (θ₂ k)) =
      fun k ↦ Circle.exp (torusNormMap n θ₁ θ₂ k) := by
  funext k; change Circle.exp (θ₁ k) * (Circle.exp (θ₂ k))⁻¹ = Circle.exp (θ₁ k - θ₂ k)
  rw [← Circle.exp_neg, ← Circle.exp_add, sub_eq_add_neg]
/-- Canonical finite-dimensional tableau weight space $V_d$. -/
abbrev WeylWeightSpace {n : ℕ} (d : TauCeti.DominantWeight n) : Type :=
  TauCeti.BoundedSSYT n d.detShiftShape → ℂ
/-- Integer torus weight tuple $\mu_T(k) = \mathrm{wt}(T)_k + d_{\mathrm{det}}$ of a tableau. -/
@[expose] def tableauWeight {n : ℕ} (d : TauCeti.DominantWeight n)
    (T : TauCeti.BoundedSSYT n d.detShiftShape) (k : Fin n) : ℤ :=
  (TauCeti.BoundedSSYT.weight T k : ℤ) + d.detShift
theorem finrank_weylWeightSpace {n : ℕ} (d : TauCeti.DominantWeight n) :
    Module.finrank ℂ (WeylWeightSpace d) = TauCeti.weylDimension d := by
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
  have h1 := compactWeylCharacter_zero_eq_weylDimension d
  rw [compactWeylCharacter_zero_angle, show (1 : Fin n → ℂ) = fun _ ↦ (1 : ℂ) from rfl,
    TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT] at h1
  exact Nat.cast_injective h1
/-- Explicit diagonal torus representation $\pi_d : (S^1)^n \to \mathrm{GL}_{\mathbb{C}}(V_d)$. -/
@[expose] def weylTorusRep {n : ℕ} (d : TauCeti.DominantWeight n) :
    (Fin n → Circle) →* (WeylWeightSpace d ≃ₗ[ℂ] WeylWeightSpace d) where
  toFun z :=
    { toFun := fun v T ↦ (compactTorusChar (tableauWeight d T) z : ℂ) * v T
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm]
      invFun := fun v T ↦ (compactTorusChar (tableauWeight d T) z⁻¹ : ℂ) * v T
      left_inv := fun _ ↦ funext fun _ ↦ by
        simp only [← mul_assoc]; rw [← Units.val_mul, ← map_mul, inv_mul_cancel]; simp
      right_inv := fun _ ↦ funext fun _ ↦ by
        simp only [← mul_assoc]; rw [← Units.val_mul, ← map_mul, mul_inv_cancel]; simp }
  map_one' := LinearEquiv.ext fun _ ↦ funext fun _ ↦ by simp
  map_mul' z₁ z₂ := LinearEquiv.ext fun v ↦ funext fun T ↦ by
    change (compactTorusChar (tableauWeight d T) (z₁ * z₂) : ℂ) * v T =
      (compactTorusChar (tableauWeight d T) z₁ : ℂ) *
        ((compactTorusChar (tableauWeight d T) z₂ : ℂ) * v T)
    rw [map_mul, Units.val_mul, mul_assoc]
@[simp] theorem weylTorusRep_apply {n : ℕ} (d : TauCeti.DominantWeight n) (z : Fin n → Circle)
    (v : WeylWeightSpace d) (T : TauCeti.BoundedSSYT n d.detShiftShape) :
    weylTorusRep d z v T = (compactTorusChar (tableauWeight d T) z : ℂ) * v T := rfl
private lemma eval_alternant_exp_tlc {n : ℕ} (β : Fin n → ℕ) (θ : Fin n → ℝ) :
    MvPolynomial.eval (fun k : Fin n ↦ (Circle.exp (θ k) : ℂ))
        (TauCeti.alternant (Fin n) ℂ β) = compactWeylNumerator (fun k ↦ (β k : ℤ)) θ := by
  rw [TauCeti.alternant_eq_sum, map_sum, compactWeylNumerator_eq_det, Matrix.det_apply',
    ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change MvPolynomial.eval _ (Equiv.Perm.sign σ⁻¹ • ∏ i : Fin n, MvPolynomial.X (σ⁻¹ i) ^ β i) = _
  rw [Equiv.Perm.sign_inv, Units.smul_def, map_zsmul, map_prod, zsmul_eq_mul]
  simp only [Matrix.of_apply]; congr 1; rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hinv : σ⁻¹ (σ k) = k := by change (σ⁻¹ * σ) k = k; rw [inv_mul_cancel, Equiv.Perm.one_apply]
  simp only [hinv, map_pow, MvPolynomial.eval_X, Circle.coe_exp, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring
/-- **Exact Torus Trace Formula**: $\mathrm{tr}_{V_d}(\pi_d(e^{i\theta})) = \chi_d(\theta)$. -/
theorem trace_weylTorusRep_exp_eq_compactWeylCharacter {n : ℕ}
    (d : TauCeti.DominantWeight n) (θ : Fin n → ℝ) :
    LinearMap.trace ℂ (WeylWeightSpace d)
        (weylTorusRep d (fun k ↦ Circle.exp (θ k))).toLinearMap = compactWeylCharacter d θ := by
  classical
  let F : (Fin n → ℝ) → ℂ := fun φ ↦
    LinearMap.trace ℂ (WeylWeightSpace d) (weylTorusRep d (fun k ↦ Circle.exp (φ k))).toLinearMap
  have htr : ∀ z : Fin n → Circle,
      LinearMap.trace ℂ (WeylWeightSpace d) (weylTorusRep d z).toLinearMap =
        ∑ T : TauCeti.BoundedSSYT n d.detShiftShape,
          ∏ k : Fin n, ((Circle.toUnits (z k) : ℂˣ) : ℂ) ^ tableauWeight d T k := fun z ↦ by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _), Matrix.trace]
    exact Finset.sum_congr rfl fun T _ ↦ by simp [Matrix.diag_apply, coe_compactTorusChar]
  have hF_cont : Continuous F := by
    rw [show F = fun φ ↦ ∑ T : TauCeti.BoundedSSYT n d.detShiftShape, ∏ k : Fin n,
        Complex.exp (Complex.I * (tableauWeight d T k : ℂ) * (φ k : ℂ)) from funext fun φ ↦ by
      rw [show F φ = _ from htr _]
      exact Finset.sum_congr rfl fun T _ ↦ Finset.prod_congr rfl fun k _ ↦ by
        rw [show ((Circle.toUnits (Circle.exp (φ k)) : ℂˣ) : ℂ) =
            Complex.exp ((φ k : ℂ) * Complex.I) from Circle.coe_exp (φ k), ← Complex.exp_int_mul]
        congr 1; ring]
    exact continuous_finset_sum_tlc Finset.univ fun _ _ ↦ continuous_finset_prod_tlc Finset.univ
      fun k _ ↦ Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply k)))
  exact congrFun (Continuous.ext_on (dense_weylRegularAngles n) hF_cont
    (continuous_compactWeylCharacter d) fun φ hφ ↦ mul_right_cancel₀ hφ <| by
      rw [show F φ = (((∏ k : Fin n, Circle.toUnits (Circle.exp (φ k))) ^ d.detShift : ℂˣ) : ℂ) *
            MvPolynomial.eval (fun k ↦ (Circle.exp (φ k) : ℂ))
              (TauCeti.diagramSchurPoly n ℂ d.detShiftShape) from by
          rw [show F φ = _ from htr _, TauCeti.eval_diagramSchurPoly, Finset.mul_sum]
          exact Finset.sum_congr rfl fun T _ ↦ by
            rw [← Finset.prod_zpow, Units.coe_prod, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun k _ ↦ by
              rw [tableauWeight, Units.val_zpow_eq_zpow_val,
                zpow_add₀ (Circle.toUnits (Circle.exp (φ k))).ne_zero, zpow_natCast, mul_comm]; rfl,
        compactWeylCharacter_mul_denom, mul_assoc]
      have hpoly := congrArg (MvPolynomial.eval (fun k : Fin n ↦ (Circle.exp (φ k) : ℂ)))
        (TauCeti.diagramSchurPoly_mul_alternant (R := ℂ) n d.detShiftShape
          d.colLen_zero_detShiftShape_le)
      rw [map_mul, eval_alternant_exp_tlc, eval_alternant_exp_tlc,
        show (fun k : Fin n ↦ ((n - 1 - k.1 : ℕ) : ℤ)) = compactWeylShift n from funext fun k ↦ by
          have h := compactWeylShift_rev n (Fin.rev k)
          rw [Fin.rev_rev, Fin.val_rev] at h; omega] at hpoly
      rw [hpoly, compactWeylNumerator_eq_det, compactWeylNumerator_eq_det, Matrix.det_apply',
        Matrix.det_apply', Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Matrix.of_apply]; rw [mul_left_comm]; congr 1
      rw [← Finset.prod_zpow, Units.coe_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Units.val_zpow_eq_zpow_val, show ((Circle.toUnits (Circle.exp (φ k)) : ℂˣ) : ℂ) =
          Complex.exp ((φ k : ℂ) * Complex.I) from Circle.coe_exp (φ k),
        ← Complex.exp_int_mul, ← Complex.exp_add]
      have hbc : ((d.detShiftShape.betaNumber n (σ k) : ℕ) : ℂ) + (d.detShift : ℂ) =
          ((d.1 (σ k) + compactWeylShift n (σ k) : ℤ) : ℂ) := by
        exact_mod_cast (show ((d.detShiftShape.betaNumber n (σ k) : ℕ) : ℤ) + d.detShift =
            d.1 (σ k) + compactWeylShift n (σ k) by
          have := TauCeti.DominantWeight.natCast_rowLen_detShiftShape_add_detShift d (σ k)
          have h := compactWeylShift_rev n (Fin.rev (σ k)); rw [Fin.rev_rev, Fin.val_rev] at h
          have := (σ k).2; rw [YoungDiagram.betaNumber_def]; push_cast; omega)
      congr 1; simp only [Int.cast_natCast]; rw [← hbc]; ring) θ
/-- Negating angles conjugates `compactWeylCharacter`: $\chi_d(-\theta) = \overline{\chi_d(\theta)}
= \chi_{d^*}(\theta)$. -/
theorem compactWeylCharacter_neg_eq_star {n : ℕ} (d : TauCeti.DominantWeight n) (θ : Fin n → ℝ) :
    compactWeylCharacter d (-θ) = star (compactWeylCharacter d θ) := by
  have hnum : ∀ (μ : Fin n → ℤ) (φ : Fin n → ℝ),
      compactWeylNumerator μ (-φ) = star (compactWeylNumerator μ φ) := fun μ φ ↦ by
    rw [star_compactWeylNumerator, compactWeylNumerator_eq_det, compactWeylNumerator_eq_det]
    congr 1; ext r c; simp only [Matrix.of_apply, Pi.neg_apply, Complex.ofReal_neg, Int.cast_neg]
    congr 1; ring
  exact congrFun (Continuous.ext_on (dense_weylRegularAngles n)
    ((continuous_compactWeylCharacter d).comp continuous_neg)
    (continuous_star.comp (continuous_compactWeylCharacter d)) fun φ hφ ↦ by
      dsimp only [Function.comp_apply]
      have hstar : star (compactWeylNumerator (compactWeylShift n) φ) ≠ 0 := by
        simpa [star_eq_zero] using hφ
      refine mul_right_cancel₀ hstar ?_
      conv_lhs => rw [← hnum]
      rw [compactWeylCharacter_mul_denom, hnum, ← compactWeylCharacter_mul_denom,
        star_mul', mul_comm]) θ
theorem trace_contragredient_weylTorusRep_exp {n : ℕ} (d : TauCeti.DominantWeight n)
    (θ : Fin n → ℝ) :
    LinearMap.trace ℂ (Module.Dual ℂ (WeylWeightSpace d))
        (contragredientLinearRep (weylTorusRep d) (fun k ↦ Circle.exp (θ k))).toLinearMap =
      compactWeylCharacter d.dual θ := by
  change LinearMap.trace ℂ (Module.Dual ℂ (WeylWeightSpace d))
    (weylTorusRep d (fun k ↦ Circle.exp (θ k))⁻¹).toLinearMap.dualMap = _
  rw [trace_dualMap_eq, show (fun k : Fin n ↦ Circle.exp (θ k))⁻¹ = fun k ↦ Circle.exp ((-θ) k) from
      funext fun k ↦ (Circle.exp_neg (θ k)).symm, trace_weylTorusRep_exp_eq_compactWeylCharacter,
    compactWeylCharacter_neg_eq_star, compactWeylCharacter_dual]
/-- Base-change representation $\pi_d \boxtimes \pi_d^\vee$ on $V_d \otimes_{\mathbb{C}} V_d^*$. -/
@[expose] def baseChangeTorusRep {n : ℕ} (d : TauCeti.DominantWeight n) :
    ((Fin n → Circle) × (Fin n → Circle)) →*
      ((WeylWeightSpace d ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d)) ≃ₗ[ℂ]
        (WeylWeightSpace d ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d))) :=
  outerTensorProdRep (weylTorusRep d) (contragredientLinearRep (weylTorusRep d))
/-- Canonical involutive swap intertwiner $S_d : V_d \otimes_{\mathbb{C}} V_d^* \simeq
V_d \otimes_{\mathbb{C}} V_d^*$. -/
def baseChangeSwapIntertwiner {n : ℕ} (d : TauCeti.DominantWeight n) :
    (WeylWeightSpace d ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d)) ≃ₗ[ℂ]
      (WeylWeightSpace d ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d)) := by
  classical exact dualTensorSwap (Pi.basisFun ℂ (TauCeti.BoundedSSYT n d.detShiftShape))
private lemma weylTorusRep_basisFun {n : ℕ} (d : TauCeti.DominantWeight n)
    (z : Fin n → Circle) (T : TauCeti.BoundedSSYT n d.detShiftShape) :
    weylTorusRep d z (Pi.basisFun ℂ (TauCeti.BoundedSSYT n d.detShiftShape) T) =
      (compactTorusChar (tableauWeight d T) z : ℂ) •
        Pi.basisFun ℂ (TauCeti.BoundedSSYT n d.detShiftShape) T := by
  classical ext T'; by_cases h : T' = T <;> simp [h, Pi.basisFun_apply, Pi.single_eq_of_ne]
private lemma contragredient_weylTorusRep_dualBasis {n : ℕ} (d : TauCeti.DominantWeight n)
    [DecidableEq (TauCeti.BoundedSSYT n d.detShiftShape)] (z : Fin n → Circle)
    (T : TauCeti.BoundedSSYT n d.detShiftShape) :
    contragredientLinearRep (weylTorusRep d) z
        ((Pi.basisFun ℂ (TauCeti.BoundedSSYT n d.detShiftShape)).dualBasis T) =
      (compactTorusChar (tableauWeight d T) z⁻¹ : ℂ) •
        (Pi.basisFun ℂ (TauCeti.BoundedSSYT n d.detShiftShape)).dualBasis T := by
  apply (Pi.basisFun ℂ (TauCeti.BoundedSSYT n d.detShiftShape)).ext; intro T'
  rw [contragredientLinearRep_apply, weylTorusRep_basisFun, map_smul, LinearMap.smul_apply,
    Module.Basis.dualBasis_apply_self, smul_eq_mul, smul_eq_mul]
  by_cases h : T' = T <;> simp [h]
private lemma dualSwapCross_intertwines {n : ℕ} (d₁ d₂ : TauCeti.DominantWeight n)
    [DecidableEq (TauCeti.BoundedSSYT n d₁.detShiftShape)]
    [DecidableEq (TauCeti.BoundedSSYT n d₂.detShiftShape)]
    (p : (Fin n → Circle) × (Fin n → Circle)) :
    let b₁ := Pi.basisFun ℂ (TauCeti.BoundedSSYT n d₁.detShiftShape)
    let b₂ := Pi.basisFun ℂ (TauCeti.BoundedSSYT n d₂.detShiftShape)
    (dualSwapCross b₁ b₂).toLinearMap.comp
        (outerTensorProdRep (weylTorusRep d₁) (contragredientLinearRep (weylTorusRep d₂))
          p).toLinearMap =
      (outerTensorProdRep (weylTorusRep d₂) (contragredientLinearRep (weylTorusRep d₁))
          (circleTorusSwapContraAut n p)).toLinearMap.comp
        (dualSwapCross b₁ b₂).toLinearMap := by
  intro b₁ b₂
  exact (b₁.tensorProduct b₂.dualBasis).ext fun ⟨T₁, T₂⟩ ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.tensorProduct_apply,
      outerTensorProdRep, MonoidHom.coe_mk, OneHom.coe_mk, TensorProduct.congr_tmul, b₁, b₂,
      weylTorusRep_basisFun, contragredient_weylTorusRep_dualBasis, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, map_smul, dualSwapCross_tmul, circleTorusSwapContraAut,
      MulEquiv.coe_mk, Equiv.coe_fn_mk, inv_inv]; rw [smul_comm]
theorem isLinearEquivTwistedIntertwiner_baseChangeSwapIntertwiner {n : ℕ}
    (d : TauCeti.DominantWeight n) :
    IsLinearEquivTwistedIntertwiner (baseChangeTorusRep d) (circleTorusSwapContraAut n)
      (baseChangeSwapIntertwiner d) := by
  classical exact fun p ↦ dualSwapCross_intertwines d d p
/-- Canonical twisted base-change character $\Theta^{\mathrm{BC}}_d(\theta_1, \theta_2)$
(Arthur–Clozel 1989, Ch. 1; Clozel 1990; Labesse 2011, Ch. 3–4). -/
@[expose] def twistedBaseChangeChar {n : ℕ} (d : TauCeti.DominantWeight n)
    (θ₁ θ₂ : Fin n → ℝ) : ℂ :=
  twistedTraceChar (baseChangeTorusRep d) (baseChangeSwapIntertwiner d).toLinearMap
    (fun k ↦ Circle.exp (θ₁ k), fun k ↦ Circle.exp (θ₂ k))
/-- **MAIN THEOREM (Shintani–Clozel Local Base-Change Character Identity)**:
$\Theta^{\mathrm{BC}}_d(\theta_1, \theta_2) = \chi_d(\theta_1 - \theta_2)$. -/
theorem twistedBaseChangeChar_eq_compactWeylCharacter {n : ℕ}
    (d : TauCeti.DominantWeight n) (θ₁ θ₂ : Fin n → ℝ) :
    twistedBaseChangeChar d θ₁ θ₂ = compactWeylCharacter d (torusNormMap n θ₁ θ₂) := by
  classical
  let b := Pi.basisFun ℂ (TauCeti.BoundedSSYT n d.detShiftShape)
  let z₁ : Fin n → Circle := fun k ↦ Circle.exp (θ₁ k)
  let z₂ : Fin n → Circle := fun k ↦ Circle.exp (θ₂ k)
  have hdiag : ∀ (z : Fin n → Circle) (T₁ T₂ : TauCeti.BoundedSSYT n d.detShiftShape),
      LinearMap.toMatrix b b (weylTorusRep d z).toLinearMap T₁ T₂ =
        if T₁ = T₂ then (compactTorusChar (tableauWeight d T₂) z : ℂ) else 0 := fun z T₁ T₂ ↦ by
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, weylTorusRep_basisFun, map_smul,
      b.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases h : T₁ = T₂ <;> simp [h, eq_comm]
  unfold twistedBaseChangeChar twistedTraceChar baseChangeTorusRep baseChangeSwapIntertwiner
  change LinearMap.trace ℂ (WeylWeightSpace d ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d))
    ((TensorProduct.map (weylTorusRep d z₁).toLinearMap
      (weylTorusRep d z₂⁻¹).toLinearMap.dualMap).comp (dualTensorSwap b).toLinearMap) = _
  rw [trace_tensorMap_dualMap_comp_dualTensorSwap b,
    ← trace_weylTorusRep_exp_eq_compactWeylCharacter d (torusNormMap n θ₁ θ₂),
    ← circleTorusNormHom_exp n θ₁ θ₂, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
    Matrix.trace]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_eq_single T (fun T' _ hne ↦ by rw [hdiag z₁ T T', ite_eq_right hne.symm, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ T) h),
    Matrix.transpose_apply, hdiag z₁ T T, hdiag z₂⁻¹ T T, hdiag _ T T,
    ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ← Units.val_mul, ← map_mul]; rfl
theorem twistedBaseChangeChar_zero_zero {n : ℕ} (d : TauCeti.DominantWeight n) :
    twistedBaseChangeChar d 0 0 = (weylDimRat d : ℂ) := by
  rw [twistedBaseChangeChar_eq_compactWeylCharacter]
  simp [torusNormMap, compactWeylCharacter_zero_eq_weylDimRat]
@[simp] theorem twistedBaseChangeChar_diag {n : ℕ} (d : TauCeti.DominantWeight n) (θ : Fin n → ℝ) :
    twistedBaseChangeChar d θ θ = (weylDimRat d : ℂ) := by
  rw [twistedBaseChangeChar_eq_compactWeylCharacter]
  simp [torusNormMap, compactWeylCharacter_zero_eq_weylDimRat]
@[simp] theorem twistedBaseChangeChar_zero_weight (n : ℕ) (θ₁ θ₂ : Fin n → ℝ) :
    twistedBaseChangeChar (0 : TauCeti.DominantWeight n) θ₁ θ₂ = 1 := by
  rw [twistedBaseChangeChar_eq_compactWeylCharacter]; exact compactWeylCharacter_zero n _
@[fun_prop] theorem continuous_twistedBaseChangeChar {n : ℕ} (d : TauCeti.DominantWeight n) :
    Continuous (Function.uncurry (twistedBaseChangeChar d)) := by
  rw [show Function.uncurry (twistedBaseChangeChar d) =
      fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ compactWeylCharacter d (p.1 - p.2) from
    funext fun ⟨θ₁, θ₂⟩ ↦ twistedBaseChangeChar_eq_compactWeylCharacter d θ₁ θ₂]
  exact (continuous_compactWeylCharacter d).comp (continuous_fst.sub continuous_snd)
end SwapContragredientAndShintaniClozel

/-! ### 3. Twisted Schur–Weyl Orthogonality and Spectral Separation on $T^n \times T^n$ -/

section TwistedSchurWeylOrthogonality
private lemma torusIntegral_eq_Icc {n : ℕ} (f : (Fin n → ℝ) → ℂ) :
    torusIntegral f = ((2 * Real.pi : ℂ) ^ n)⁻¹ *
      ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi), f θ := by
  rw [torusIntegral_eq_Ioc]; congr 1
  have h1 : (MeasureTheory.volume : Measure (Fin n → ℝ)).restrict
        (Set.univ.pi (fun _ : Fin n ↦ Set.Ioc (0 : ℝ) (2 * Real.pi))) =
      Measure.pi fun _ : Fin n ↦ MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)) :=
    Measure.restrict_pi_pi (fun _ : Fin n ↦ MeasureTheory.volume) _
  have h2 : (MeasureTheory.volume : Measure (Fin n → ℝ)).restrict
        (Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi)) =
      Measure.pi fun _ : Fin n ↦ MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    rw [show Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi) =
        Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) by
      ext θ; simp [Set.mem_Icc, Pi.le_def]]
    exact Measure.restrict_pi_pi (fun _ : Fin n ↦ MeasureTheory.volume) _
  change ∫ θ, f θ ∂(MeasureTheory.volume.restrict _) = ∫ θ, f θ ∂(MeasureTheory.volume.restrict _)
  rw [h1, h2]
  simp_rw [Measure.restrict_congr_set (MeasureTheory.Ioc_ae_eq_Icc (μ := MeasureTheory.volume))]
private lemma torusIntegral_double_finset_sum {n₁ n₂ : ℕ} {ι : Type*} (s : Finset ι)
    {H : ι → (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → ℂ}
    (hH : ∀ i ∈ s, Continuous (Function.uncurry (H i))) :
    torusIntegral (fun x ↦ torusIntegral (fun y ↦ ∑ i ∈ s, H i x y)) =
      ∑ i ∈ s, torusIntegral (fun x ↦ torusIntegral (fun y ↦ H i x y)) := by
  simp_rw [show ∀ x, torusIntegral (fun y ↦ ∑ i ∈ s, H i x y) =
      ∑ i ∈ s, torusIntegral (fun y ↦ H i x y) from fun x ↦
    torusIntegral_finset_sum s (f := fun i y ↦ H i x y) fun i hi ↦
      ((hH i hi).comp (continuous_const.prodMk continuous_id)).integrableOn_Icc]
  refine torusIntegral_finset_sum s (f := fun i x ↦ torusIntegral (fun y ↦ H i x y)) fun i hi ↦ ?_
  rw [show (fun x ↦ torusIntegral (fun y ↦ H i x y)) = fun x ↦ ((2 * Real.pi : ℂ) ^ n₂)⁻¹ *
      ∫ y in Set.Icc (0 : Fin n₂ → ℝ) (fun _ ↦ 2 * Real.pi), H i x y from
    funext fun _ ↦ torusIntegral_eq_Icc _]
  have hint := (hH i hi).continuousOn.integrableOn_compact
    ((isCompact_Icc.prod isCompact_Icc) : IsCompact (Set.Icc (0 : Fin n₁ → ℝ) (fun _ ↦ 2 * Real.pi)
      ×ˢ Set.Icc (0 : Fin n₂ → ℝ) (fun _ ↦ 2 * Real.pi)))
    (μ := MeasureTheory.volume.prod MeasureTheory.volume)
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  exact (hint.integral_prod_left).const_mul _
/-- **Translation Invariance of `torusIntegral` on Fourier Characters**. -/
theorem torusIntegral_torusFourierChar_sub_right {n : ℕ} (μ : Fin n → ℤ) (a : Fin n → ℝ) :
    torusIntegral (fun θ ↦ torusFourierChar μ (θ - a)) = torusIntegral (torusFourierChar μ) := by
  have hfac : (fun θ ↦ torusFourierChar μ (θ - a)) =
      fun θ ↦ torusFourierChar (-μ) a * torusFourierChar μ θ := funext fun θ ↦ by
    simp only [torusFourierChar_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_add]; congr 1
    simp only [Pi.sub_apply, Pi.neg_apply, Complex.ofReal_sub, Int.cast_neg]; ring
  rw [hfac, torusIntegral_const_mul, torusIntegral_torusFourierChar]
  by_cases hμ : μ = 0
  · subst hμ; rw [ite_eq_left rfl, neg_zero, torusFourierChar_eq_prod]; simp
  · simp [hμ]
/-- **Twisted Weyl Inner Product on $T^n \times T^n$** against $|D_n(\theta_1 - \theta_2)|^2 / n!$.
-/
@[expose] def twistedWeylInner {n : ℕ} (F G : (Fin n → ℝ) → (Fin n → ℝ) → ℂ) : ℂ :=
  ((Nat.factorial n : ℝ) : ℂ)⁻¹ *
    torusIntegral (fun θ₁ ↦ torusIntegral (fun θ₂ ↦
      star (F θ₁ θ₂) * G θ₁ θ₂ * (weylIntegrationWeight n (θ₁ - θ₂) : ℂ)))
theorem twistedWeylInner_const_mul_right {n : ℕ} (c : ℂ) (F G : (Fin n → ℝ) → (Fin n → ℝ) → ℂ) :
    twistedWeylInner F (fun θ₁ θ₂ ↦ c * G θ₁ θ₂) = c * twistedWeylInner F G := by
  unfold twistedWeylInner
  simp_rw [show ∀ θ₁, (fun θ₂ ↦ star (F θ₁ θ₂) * (c * G θ₁ θ₂) *
      (weylIntegrationWeight n (θ₁ - θ₂) : ℂ)) =
    fun θ₂ ↦ c * (star (F θ₁ θ₂) * G θ₁ θ₂ * (weylIntegrationWeight n (θ₁ - θ₂) : ℂ)) from
      fun _ ↦ funext fun _ ↦ by ring, torusIntegral_const_mul]; ring
theorem twistedWeylInner_conj_symm {n : ℕ} (F G : (Fin n → ℝ) → (Fin n → ℝ) → ℂ) :
    twistedWeylInner G F = star (twistedWeylInner F G) := by
  unfold twistedWeylInner
  rw [star_mul', show star (((Nat.factorial n : ℝ) : ℂ)⁻¹) = ((Nat.factorial n : ℝ) : ℂ)⁻¹ from by
    rw [show ((Nat.factorial n : ℝ) : ℂ)⁻¹ = (((Nat.factorial n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.star_def, Complex.conj_ofReal], ← torusIntegral_star]
  congr 1; congr 1; funext θ₁; rw [← torusIntegral_star]; congr 1; funext θ₂
  rw [star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal]; ring
theorem twistedWeylInner_finset_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℂ} {G : ι → (Fin n → ℝ) → (Fin n → ℝ) → ℂ}
    (hF : Continuous (Function.uncurry F))
    (hG : ∀ i ∈ s, Continuous (Function.uncurry (G i))) :
    twistedWeylInner F (fun θ₁ θ₂ ↦ ∑ i ∈ s, G i θ₁ θ₂) = ∑ i ∈ s, twistedWeylInner F (G i) := by
  unfold twistedWeylInner
  simp_rw [show ∀ θ₁ θ₂, star (F θ₁ θ₂) * (∑ i ∈ s, G i θ₁ θ₂) *
      (weylIntegrationWeight n (θ₁ - θ₂) : ℂ) =
    ∑ i ∈ s, star (F θ₁ θ₂) * G i θ₁ θ₂ * (weylIntegrationWeight n (θ₁ - θ₂) : ℂ) from
      fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]]
  rw [torusIntegral_double_finset_sum s (H := fun i θ₁ θ₂ ↦
      star (F θ₁ θ₂) * G i θ₁ θ₂ * (weylIntegrationWeight n (θ₁ - θ₂) : ℂ)) fun i hi ↦
    ((continuous_star.comp hF).mul (hG i hi)).mul
      ((Complex.continuous_ofReal.comp (continuous_weylIntegrationWeight n)).comp
        (continuous_fst.sub continuous_snd)), Finset.mul_sum]
/-- **MAIN THEOREM (Twisted Schur–Weyl Orthonormality on $T^n \times T^n$)**:
$\langle \Theta^{\mathrm{BC}}_{d_1}, \Theta^{\mathrm{BC}}_{d_2} \rangle_{\mathrm{twisted}} =
\delta_{d_1, d_2}$. -/
theorem twistedWeylInner_twistedBaseChangeChar {n : ℕ} (d₁ d₂ : TauCeti.DominantWeight n) :
    twistedWeylInner (twistedBaseChangeChar d₁) (twistedBaseChangeChar d₂) =
      if d₁ = d₂ then 1 else 0 := by
  let μ₁ : Fin n → ℤ := fun k ↦ d₁.1 k + compactWeylShift n k
  let μ₂ : Fin n → ℤ := fun k ↦ d₂.1 k + compactWeylShift n k
  have hexp : ∀ (μ : Fin n → ℤ) (θ : Fin n → ℝ), compactWeylNumerator μ θ =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * torusFourierChar (μ ∘ σ) θ :=
    fun μ θ ↦ by
      rw [compactWeylNumerator_eq_det, Matrix.det_apply']
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Matrix.of_apply, torusFourierChar_eq_prod]; rfl
  have hprod : ∀ θ : Fin n → ℝ, star (compactWeylNumerator μ₁ θ) * compactWeylNumerator μ₂ θ =
      ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        ((Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 : ℤˣ) : ℂ) *
          torusFourierChar (μ₂ ∘ p.2 - μ₁ ∘ p.1) θ := fun θ ↦ by
    rw [Fintype.sum_prod_type, hexp μ₁ θ, hexp μ₂ θ, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    rw [star_mul', star_intCast, star_torusFourierChar, sub_eq_add_neg, add_comm,
      torusFourierChar_add]; push_cast; ring
  have hshift : ∀ θ₂ : Fin n → ℝ,
      torusIntegral (fun θ₁ ↦ star (compactWeylNumerator μ₁ (θ₁ - θ₂)) *
        compactWeylNumerator μ₂ (θ₁ - θ₂)) =
      torusIntegral (fun θ₁ ↦ star (compactWeylNumerator μ₁ θ₁) * compactWeylNumerator μ₂ θ₁) :=
    fun θ₂ ↦ by
      simp_rw [hprod]
      rw [torusIntegral_finset_sum Finset.univ (f := fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)
            ↦ fun θ₁ ↦ ((Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 : ℤˣ) : ℂ) *
              torusFourierChar (μ₂ ∘ p.2 - μ₁ ∘ p.1) (θ₁ - θ₂)) fun _ _ ↦
            (continuous_const.mul ((continuous_torusFourierChar _).comp
              (continuous_id.sub continuous_const))).integrableOn_Icc,
          torusIntegral_finset_sum Finset.univ (f := fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)
            ↦ fun θ₁ ↦ ((Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 : ℤˣ) : ℂ) *
              torusFourierChar (μ₂ ∘ p.2 - μ₁ ∘ p.1) θ₁) fun _ _ ↦
            (continuous_const.mul (continuous_torusFourierChar _)).integrableOn_Icc]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [torusIntegral_const_mul, torusIntegral_const_mul,
          torusIntegral_torusFourierChar_sub_right]
  unfold twistedWeylInner
  simp_rw [show ∀ θ₁ θ₂ : Fin n → ℝ,
      star (twistedBaseChangeChar d₁ θ₁ θ₂) * twistedBaseChangeChar d₂ θ₁ θ₂ *
          (weylIntegrationWeight n (θ₁ - θ₂) : ℂ) =
        star (compactWeylNumerator μ₁ (θ₁ - θ₂)) * compactWeylNumerator μ₂ (θ₁ - θ₂) from
    fun θ₁ θ₂ ↦ by
      rw [twistedBaseChangeChar_eq_compactWeylCharacter,
        twistedBaseChangeChar_eq_compactWeylCharacter, torusNormMap, ofReal_weylIntegrationWeight,
        ← compactWeylCharacter_mul_denom, ← compactWeylCharacter_mul_denom, star_mul']; ring]
  rw [torusIntegral_fubini (f := fun θ₁ θ₂ ↦ star (compactWeylNumerator μ₁ (θ₁ - θ₂)) *
        compactWeylNumerator μ₂ (θ₁ - θ₂))
      (((continuous_star.comp (continuous_compactWeylNumerator μ₁)).mul
        (continuous_compactWeylNumerator μ₂)).comp (continuous_fst.sub continuous_snd))]
  simp_rw [hshift]
  rw [torusIntegral_const, torusIntegral_star_mul_compactWeylNumerator
    (strictAnti_add_compactWeylShift d₁.2) (strictAnti_add_compactWeylShift d₂.2)]
  have hiff : μ₁ = μ₂ ↔ d₁ = d₂ :=
    ⟨fun h ↦ Subtype.ext <| funext fun k ↦ add_right_cancel (congrFun h k), fun h ↦ by subst h; rfl⟩
  change ((Nat.factorial n : ℝ) : ℂ)⁻¹ * (if μ₁ = μ₂ then ((Nat.factorial n : ℝ) : ℂ) else 0) = _
  by_cases h : d₁ = d₂
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
    exact inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n)
  · rw [ite_eq_right (fun hm ↦ h (hiff.mp hm)), ite_eq_right h, mul_zero]
/-- **Twisted Character Multiplicity Extraction**. -/
theorem twistedWeylInner_twistedBaseChangeChar_sum {n : ℕ}
    (S : Finset (TauCeti.DominantWeight n)) (c : TauCeti.DominantWeight n → ℂ)
    (d₀ : TauCeti.DominantWeight n) :
    twistedWeylInner (twistedBaseChangeChar d₀)
        (fun θ₁ θ₂ ↦ ∑ d ∈ S, c d * twistedBaseChangeChar d θ₁ θ₂) =
      if d₀ ∈ S then c d₀ else 0 := by
  rw [twistedWeylInner_finset_sum_right S
    (G := fun d θ₁ θ₂ ↦ c d * twistedBaseChangeChar d θ₁ θ₂) (continuous_twistedBaseChangeChar d₀)
    (fun d _ ↦ continuous_const.mul (continuous_twistedBaseChangeChar d))]
  simp_rw [twistedWeylInner_const_mul_right, twistedWeylInner_twistedBaseChangeChar]
  by_cases hmem : d₀ ∈ S
  · rw [ite_eq_left hmem, Finset.sum_eq_single d₀
      (fun _ _ hne ↦ by rw [ite_eq_right hne.symm, mul_zero]) (fun h ↦ absurd hmem h)]; simp
  · exact (Finset.sum_eq_zero fun d hd ↦ by
      rw [ite_eq_right (fun h : d₀ = d ↦ hmem (h ▸ hd)), mul_zero]).trans (ite_eq_right hmem).symm
/-- **Twisted Plancherel $L^2$-Norm Identity**. -/
theorem twistedWeylInner_twistedCharSum_self {n : ℕ}
    (S : Finset (TauCeti.DominantWeight n)) (c : TauCeti.DominantWeight n → ℂ) :
    twistedWeylInner (fun θ₁ θ₂ ↦ ∑ d ∈ S, c d * twistedBaseChangeChar d θ₁ θ₂)
        (fun θ₁ θ₂ ↦ ∑ d ∈ S, c d * twistedBaseChangeChar d θ₁ θ₂) =
      ∑ d ∈ S, ((‖c d‖ ^ 2 : ℝ) : ℂ) := by
  have hcont : Continuous (Function.uncurry fun θ₁ θ₂ ↦
      ∑ d ∈ S, c d * twistedBaseChangeChar d θ₁ θ₂) :=
    continuous_finset_sum_tlc S fun d _ ↦ continuous_const.mul (continuous_twistedBaseChangeChar d)
  rw [← star_star (twistedWeylInner _ _), ← twistedWeylInner_conj_symm,
    twistedWeylInner_finset_sum_right S (G := fun d θ₁ θ₂ ↦ c d * twistedBaseChangeChar d θ₁ θ₂)
      hcont (fun d _ ↦ continuous_const.mul (continuous_twistedBaseChangeChar d)), star_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [twistedWeylInner_const_mul_right, star_mul', ← twistedWeylInner_conj_symm,
    twistedWeylInner_twistedBaseChangeChar_sum, ite_eq_left hd, Complex.star_def, mul_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
/-- **Spectral Separation & Conjugate-Self-Duality Obstruction ($d_1 \neq d_2$)**:
$\pi_{d_1} \boxtimes \pi_{d_2}^\vee$ admits NO invertible $\theta$-intertwiner when $d_1 \neq d_2$.
-/
theorem not_exists_linearEquivTwistedIntertwiner_of_ne {n : ℕ}
    {d₁ d₂ : TauCeti.DominantWeight n} (hne : d₁ ≠ d₂) :
    ¬ ∃ I : (WeylWeightSpace d₁ ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d₂)) ≃ₗ[ℂ]
        (WeylWeightSpace d₁ ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d₂)),
      IsLinearEquivTwistedIntertwiner
        (outerTensorProdRep (weylTorusRep d₁) (contragredientLinearRep (weylTorusRep d₂)))
        (circleTorusSwapContraAut n) I := by
  rintro ⟨I, hI⟩
  let ρ := outerTensorProdRep (weylTorusRep d₁) (contragredientLinearRep (weylTorusRep d₂))
  have htr_eq : (fun θ₁ θ₂ ↦ compactWeylCharacter d₁ θ₁ * compactWeylCharacter d₂.dual θ₂) =
      fun θ₁ θ₂ ↦ compactWeylCharacter d₂ θ₁ * compactWeylCharacter d₁.dual θ₂ :=
    funext fun θ₁ ↦ funext fun θ₂ ↦ by
      let p : (Fin n → Circle) × (Fin n → Circle) :=
        (fun k ↦ Circle.exp (θ₁ k), fun k ↦ Circle.exp (θ₂ k))
      have hconj : LinearMap.trace ℂ _ (ρ p).toLinearMap =
          LinearMap.trace ℂ _ (ρ (circleTorusSwapContraAut n p)).toLinearMap := by
        rw [show (ρ (circleTorusSwapContraAut n p)).toLinearMap = I.conj (ρ p).toLinearMap from
          LinearMap.ext fun v ↦ by simpa using (LinearMap.congr_fun (hI p) (I.symm v)).symm,
          LinearMap.trace_conj' (ρ p).toLinearMap I]
      change LinearMap.trace ℂ _ (TensorProduct.map (weylTorusRep d₁ p.1).toLinearMap
          (contragredientLinearRep (weylTorusRep d₂) p.2).toLinearMap) =
        LinearMap.trace ℂ _ (TensorProduct.map
          (weylTorusRep d₁ (circleTorusSwapContraAut n p).1).toLinearMap
          (contragredientLinearRep (weylTorusRep d₂)
            (circleTorusSwapContraAut n p).2).toLinearMap) at hconj
      rw [LinearMap.trace_tensorProduct', LinearMap.trace_tensorProduct',
        show (circleTorusSwapContraAut n p).1 = fun k ↦ Circle.exp ((-θ₂) k) from
          funext fun k ↦ (Circle.exp_neg (θ₂ k)).symm,
        show (circleTorusSwapContraAut n p).2 = fun k ↦ Circle.exp ((-θ₁) k) from
          funext fun k ↦ (Circle.exp_neg (θ₁ k)).symm,
        trace_weylTorusRep_exp_eq_compactWeylCharacter, trace_contragredient_weylTorusRep_exp,
        trace_weylTorusRep_exp_eq_compactWeylCharacter, trace_contragredient_weylTorusRep_exp,
        compactWeylCharacter_neg_eq_star, compactWeylCharacter_neg_eq_star,
        ← compactWeylCharacter_dual, ← compactWeylCharacter_dual,
        TauCeti.DominantWeight.dual_dual] at hconj
      simpa [mul_comm] using hconj
  have h1 := weylProductInner_outerChar d₁ d₁ d₂.dual d₂.dual; simp only [and_self, ite_true] at h1
  have h0 := weylProductInner_outerChar d₁ d₂ d₂.dual d₁.dual
  rw [ite_eq_right (fun hp ↦ hne hp.1), ← htr_eq, h1] at h0; exact one_ne_zero h0
/-- Canonical involutive block-swap intertwiner on $(V_{d_1} \otimes V_{d_2}^*) \oplus
(V_{d_2} \otimes V_{d_1}^*)$. -/
def nonSelfTwistedBlockSwap {n : ℕ} (d₁ d₂ : TauCeti.DominantWeight n) :
    ((WeylWeightSpace d₁ ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d₂)) ×
      (WeylWeightSpace d₂ ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d₁))) ≃ₗ[ℂ]
    ((WeylWeightSpace d₁ ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d₂)) ×
      (WeylWeightSpace d₂ ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d₁))) := by
  classical
  let S := dualSwapCross (Pi.basisFun ℂ (TauCeti.BoundedSSYT n d₁.detShiftShape))
    (Pi.basisFun ℂ (TauCeti.BoundedSSYT n d₂.detShiftShape))
  exact ⟨⟨⟨fun p ↦ (S.symm p.2, S p.1), fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩,
    fun p ↦ (S.symm p.2, S p.1),
    fun ⟨u, v⟩ ↦ Prod.ext (S.symm_apply_apply u) (S.apply_symm_apply v),
    fun ⟨u, v⟩ ↦ Prod.ext (S.symm_apply_apply u) (S.apply_symm_apply v)⟩
/-- **Vanishing of the Twisted Trace on Non-Self-Twisted Induced Pairs**. -/
theorem nonSelfTwistedBlockSwap_intertwines_and_trace_zero {n : ℕ}
    (d₁ d₂ : TauCeti.DominantWeight n) :
    let ρ₁₂ := outerTensorProdRep (weylTorusRep d₁) (contragredientLinearRep (weylTorusRep d₂))
    let ρ₂₁ := outerTensorProdRep (weylTorusRep d₂) (contragredientLinearRep (weylTorusRep d₁))
    IsLinearEquivTwistedIntertwiner (directSumRep ρ₁₂ ρ₂₁) (circleTorusSwapContraAut n)
        (nonSelfTwistedBlockSwap d₁ d₂) ∧
      (nonSelfTwistedBlockSwap d₁ d₂).toLinearMap.comp
          (nonSelfTwistedBlockSwap d₁ d₂).toLinearMap = LinearMap.id ∧
      ∀ p : (Fin n → Circle) × (Fin n → Circle),
        twistedTraceChar (directSumRep ρ₁₂ ρ₂₁) (nonSelfTwistedBlockSwap d₁ d₂).toLinearMap p =
          0 := by
  classical
  intro ρ₁₂ ρ₂₁
  let b₁ := Pi.basisFun ℂ (TauCeti.BoundedSSYT n d₁.detShiftShape)
  let b₂ := Pi.basisFun ℂ (TauCeti.BoundedSSYT n d₂.detShiftShape)
  have hS : (nonSelfTwistedBlockSwap d₁ d₂).toLinearMap =
      prodSwapLinearMap (dualSwapCross b₂ b₁).toLinearMap (dualSwapCross b₁ b₂).toLinearMap :=
    LinearMap.ext fun ⟨u, v⟩ ↦ by
      change ((dualSwapCross b₁ b₂).symm v, dualSwapCross b₁ b₂ u) = _; rw [dualSwapCross_symm_eq]
      rfl
  exact ⟨fun p ↦ hS ▸ LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext
      (LinearMap.congr_fun (dualSwapCross_intertwines d₂ d₁ p) v)
      (LinearMap.congr_fun (dualSwapCross_intertwines d₁ d₂ p) u),
    LinearMap.ext fun ⟨u, v⟩ ↦ (nonSelfTwistedBlockSwap d₁ d₂).left_inv (u, v),
    fun p ↦ hS ▸ twistedTraceChar_directSum_offDiagSwap_eq_zero ρ₁₂ ρ₂₁ _ _ p⟩
end TwistedSchurWeylOrthogonality

/-! ### 4. Endoscopic Twisted Character Transfer and Adams–Johnson $L$-Packet Identities -/

section EndoscopicTwistedTransferAndAdamsJohnson
private lemma append_sub_eq {n₁ n₂ : ℕ} (α₁ α₂ : Fin n₁ → ℝ) (β₁ β₂ : Fin n₂ → ℝ) :
    Fin.append (α₁ - α₂) (β₁ - β₂) = Fin.append α₁ β₁ - Fin.append α₂ β₂ := by
  ext k; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp
/-- **Twisted Endoscopic Character Transfer** from $\mathrm{U}(n_1 + n_2)$ to
$\mathrm{U}(n_1) \times \mathrm{U}(n_2)$ (Labesse 2011, Ch. 3–4; Arthur–Clozel 1989, Ch. 1). -/
@[expose] def twistedEndoscopicTransfer {n₁ n₂ : ℕ} (d : TauCeti.DominantWeight (n₁ + n₂))
    (α₁ α₂ : Fin n₁ → ℝ) (β₁ β₂ : Fin n₂ → ℝ) : ℂ :=
  ∑ w ∈ (shufflePermFinset n₁ n₂).attach, ((Equiv.Perm.sign w.1 : ℤ) : ℂ) *
    (twistedBaseChangeChar (endoscopicWeightLeft d w.1 ((mem_shufflePermFinset w.1).mp w.2))
        α₁ α₂ *
      twistedBaseChangeChar (endoscopicWeightRight d w.1 ((mem_shufflePermFinset w.1).mp w.2))
        β₁ β₂)
theorem twistedEndoscopicTransfer_eq_endoscopicCharacterTransfer {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) (α₁ α₂ : Fin n₁ → ℝ) (β₁ β₂ : Fin n₂ → ℝ) :
    twistedEndoscopicTransfer d α₁ α₂ β₁ β₂ =
      endoscopicCharacterTransfer d (α₁ - α₂) (β₁ - β₂) := by
  unfold twistedEndoscopicTransfer
  simp_rw [twistedBaseChangeChar_eq_compactWeylCharacter, torusNormMap]
  exact (endoscopicCharacterTransfer_eq_sum_shuffle d (α₁ - α₂) (β₁ - β₂)).symm
/-- **Everywhere-Valid Cross-Vandermonde Twisted Character Transfer Identity**. -/
theorem twistedEndoscopicTransfer_eq_crossVandermonde_mul {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) (α₁ α₂ : Fin n₁ → ℝ) (β₁ β₂ : Fin n₂ → ℝ) :
    twistedEndoscopicTransfer d α₁ α₂ β₁ β₂ =
      endoscopicCrossVandermonde (α₁ - α₂) (β₁ - β₂) *
        twistedBaseChangeChar d (Fin.append α₁ β₁) (Fin.append α₂ β₂) := by
  rw [twistedEndoscopicTransfer_eq_endoscopicCharacterTransfer,
    endoscopicCharacterTransfer_eq_crossVandermonde_mul,
    twistedBaseChangeChar_eq_compactWeylCharacter, torusNormMap, append_sub_eq]
/-- **Regular Norm-Pair Transfer Quotient Identity**. -/
theorem twistedBaseChangeChar_eq_div_crossVandermonde_of_regular {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) {α₁ α₂ : Fin n₁ → ℝ} {β₁ β₂ : Fin n₂ → ℝ}
    (hreg : compactWeylNumerator (compactWeylShift (n₁ + n₂))
      (Fin.append (α₁ - α₂) (β₁ - β₂)) ≠ 0) :
    endoscopicCrossVandermonde (α₁ - α₂) (β₁ - β₂) ≠ 0 ∧
      twistedBaseChangeChar d (Fin.append α₁ β₁) (Fin.append α₂ β₂) =
        twistedEndoscopicTransfer d α₁ α₂ β₁ β₂ /
          endoscopicCrossVandermonde (α₁ - α₂) (β₁ - β₂) := by
  have hcr : endoscopicCrossVandermonde (α₁ - α₂) (β₁ - β₂) ≠ 0 :=
    right_ne_zero_of_mul (compactWeylNumerator_shift_append _ _ ▸ hreg)
  exact ⟨hcr, eq_div_of_mul_eq hcr <|
    (mul_comm _ _).trans (twistedEndoscopicTransfer_eq_crossVandermonde_mul d α₁ α₂ β₁ β₂).symm⟩
/-- Product twisted Weyl inner product on $(T^{n_1})^2 \times (T^{n_2})^2$. -/
@[expose] def twistedProductWeylInner {n₁ n₂ : ℕ}
    (F G : (Fin n₁ → ℝ) → (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → (Fin n₂ → ℝ) → ℂ) : ℂ :=
  ((Nat.factorial n₁ : ℝ) * (Nat.factorial n₂ : ℝ) : ℂ)⁻¹ *
    torusIntegral (fun α₁ ↦ torusIntegral (fun α₂ ↦ torusIntegral (fun β₁ ↦
      torusIntegral (fun β₂ ↦ star (F α₁ α₂ β₁ β₂) * G α₁ α₂ β₁ β₂ *
        ((weylIntegrationWeight n₁ (α₁ - α₂) : ℂ) *
          (weylIntegrationWeight n₂ (β₁ - β₂) : ℂ))))))
private lemma twistedProductWeylInner_sum_sep_right {n₁ n₂ : ℕ} {ι : Type*}
    (s : Finset ι) {F₁ : (Fin n₁ → ℝ) → (Fin n₁ → ℝ) → ℂ} {F₂ : (Fin n₂ → ℝ) → (Fin n₂ → ℝ) → ℂ}
    {c : ι → ℂ} {G₁ : ι → (Fin n₁ → ℝ) → (Fin n₁ → ℝ) → ℂ}
    {G₂ : ι → (Fin n₂ → ℝ) → (Fin n₂ → ℝ) → ℂ}
    (hF₁ : Continuous (Function.uncurry F₁)) (hF₂ : Continuous (Function.uncurry F₂))
    (hG₁ : ∀ i ∈ s, Continuous (Function.uncurry (G₁ i)))
    (hG₂ : ∀ i ∈ s, Continuous (Function.uncurry (G₂ i))) :
    twistedProductWeylInner (fun α₁ α₂ β₁ β₂ ↦ F₁ α₁ α₂ * F₂ β₁ β₂)
        (fun α₁ α₂ β₁ β₂ ↦ ∑ i ∈ s, c i * (G₁ i α₁ α₂ * G₂ i β₁ β₂)) =
      ∑ i ∈ s, c i * (twistedWeylInner F₁ (G₁ i) * twistedWeylInner F₂ (G₂ i)) := by
  let K {m : ℕ} (F G : (Fin m → ℝ) → (Fin m → ℝ) → ℂ) (x y : Fin m → ℝ) : ℂ :=
    star (F x y) * G x y * (weylIntegrationWeight m (x - y) : ℂ)
  have hKc : ∀ {m : ℕ} {F G : (Fin m → ℝ) → (Fin m → ℝ) → ℂ},
      Continuous (Function.uncurry F) → Continuous (Function.uncurry G) →
      Continuous (Function.uncurry (K F G)) := fun {m} {_ _} hF hG ↦
    ((continuous_star.comp hF).mul hG).mul
      ((Complex.continuous_ofReal.comp (continuous_weylIntegrationWeight m)).comp
        (continuous_fst.sub continuous_snd))
  unfold twistedProductWeylInner twistedWeylInner
  simp_rw [show ∀ α₁ α₂ β₁ β₂, star (F₁ α₁ α₂ * F₂ β₁ β₂) *
        (∑ i ∈ s, c i * (G₁ i α₁ α₂ * G₂ i β₁ β₂)) *
        ((weylIntegrationWeight n₁ (α₁ - α₂) : ℂ) * (weylIntegrationWeight n₂ (β₁ - β₂) : ℂ)) =
      ∑ i ∈ s, (c i * K F₁ (G₁ i) α₁ α₂) * K F₂ (G₂ i) β₁ β₂ from fun _ _ _ _ ↦ by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [K]; rw [star_mul']; ring,
    show ∀ α₁ α₂, torusIntegral (fun β₁ ↦ torusIntegral (fun β₂ ↦
        ∑ i ∈ s, (c i * K F₁ (G₁ i) α₁ α₂) * K F₂ (G₂ i) β₁ β₂)) =
      ∑ i ∈ s, (c i * torusIntegral (fun β₁ ↦ torusIntegral (fun β₂ ↦ K F₂ (G₂ i) β₁ β₂))) *
        K F₁ (G₁ i) α₁ α₂ from fun α₁ α₂ ↦ by
      rw [torusIntegral_double_finset_sum s (H := fun i β₁ β₂ ↦
            (c i * K F₁ (G₁ i) α₁ α₂) * K F₂ (G₂ i) β₁ β₂)
          fun i hi ↦ continuous_const.mul (hKc hF₂ (hG₂ i hi))]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [torusIntegral_const_mul]; ring]
  rw [torusIntegral_double_finset_sum s (H := fun i α₁ α₂ ↦
      (c i * torusIntegral (fun β₁ ↦ torusIntegral (fun β₂ ↦ K F₂ (G₂ i) β₁ β₂))) *
        K F₁ (G₁ i) α₁ α₂)
    fun i hi ↦ continuous_const.mul (hKc hF₁ (hG₁ i hi)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [torusIntegral_const_mul]; rw [mul_inv]; ring
/-- **Exact Weyl Inner Product Projections against Endoscopic Outer Products**. -/
theorem endoscopicTransfer_innerProduct_projections {n₁ n₂ : ℕ}
    (d d' : TauCeti.DominantWeight (n₁ + n₂))
    (w : Equiv.Perm (Fin (n₁ + n₂))) (hw : IsShufflePerm n₁ n₂ w)
    (d₁ : TauCeti.DominantWeight n₁) (d₂ : TauCeti.DominantWeight n₂)
    (hnot : ∀ (u : Equiv.Perm (Fin (n₁ + n₂))) (hu : IsShufflePerm n₁ n₂ u),
      ¬ (d₁ = endoscopicWeightLeft d u hu ∧ d₂ = endoscopicWeightRight d u hu)) :
    weylProductInner
        (fun φ₁ φ₂ ↦ compactWeylCharacter (endoscopicWeightLeft d w hw) φ₁ *
          compactWeylCharacter (endoscopicWeightRight d w hw) φ₂)
        (fun φ₁ φ₂ ↦ twistedEndoscopicTransfer d φ₁ 0 φ₂ 0) = ((Equiv.Perm.sign w : ℤ) : ℂ) ∧
      weylProductInner (fun φ₁ φ₂ ↦ compactWeylCharacter d₁ φ₁ * compactWeylCharacter d₂ φ₂)
        (fun φ₁ φ₂ ↦ twistedEndoscopicTransfer d φ₁ 0 φ₂ 0) = 0 ∧
      twistedProductWeylInner
        (fun α₁ α₂ β₁ β₂ ↦ twistedBaseChangeChar (endoscopicWeightLeft d w hw) α₁ α₂ *
          twistedBaseChangeChar (endoscopicWeightRight d w hw) β₁ β₂)
        (twistedEndoscopicTransfer d) = ((Equiv.Perm.sign w : ℤ) : ℂ) ∧
      twistedProductWeylInner
        (fun α₁ α₂ β₁ β₂ ↦ twistedBaseChangeChar d₁ α₁ α₂ * twistedBaseChangeChar d₂ β₁ β₂)
        (twistedEndoscopicTransfer d) = 0 ∧
      weylProductInner (fun φ₁ φ₂ ↦ twistedEndoscopicTransfer d φ₁ 0 φ₂ 0)
        (fun φ₁ φ₂ ↦ twistedEndoscopicTransfer d' φ₁ 0 φ₂ 0) =
        if d = d' then ((Nat.choose (n₁ + n₂) n₁ : ℕ) : ℂ) else 0 := by
  have htr0 : ∀ x : TauCeti.DominantWeight (n₁ + n₂),
      (fun (φ₁ : Fin n₁ → ℝ) (φ₂ : Fin n₂ → ℝ) ↦ twistedEndoscopicTransfer x φ₁ 0 φ₂ 0) =
        endoscopicCharacterTransfer x := fun x ↦ funext fun _ ↦ funext fun _ ↦ by
    rw [twistedEndoscopicTransfer_eq_endoscopicCharacterTransfer, sub_zero, sub_zero]
  have hproj : ∀ (u₁ : TauCeti.DominantWeight n₁) (u₂ : TauCeti.DominantWeight n₂),
      twistedProductWeylInner
          (fun α₁ α₂ β₁ β₂ ↦ twistedBaseChangeChar u₁ α₁ α₂ * twistedBaseChangeChar u₂ β₁ β₂)
          (twistedEndoscopicTransfer d) =
        ∑ v ∈ (shufflePermFinset n₁ n₂).attach,
          if u₁ = endoscopicWeightLeft d v.1 ((mem_shufflePermFinset v.1).mp v.2) ∧
              u₂ = endoscopicWeightRight d v.1 ((mem_shufflePermFinset v.1).mp v.2) then
            ((Equiv.Perm.sign v.1 : ℤ) : ℂ) else 0 := fun u₁ u₂ ↦ by
    unfold twistedEndoscopicTransfer
    rw [twistedProductWeylInner_sum_sep_right _ (continuous_twistedBaseChangeChar u₁)
      (continuous_twistedBaseChangeChar u₂) (fun _ _ ↦ continuous_twistedBaseChangeChar _)
      (fun _ _ ↦ continuous_twistedBaseChangeChar _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [twistedWeylInner_twistedBaseChangeChar, twistedWeylInner_twistedBaseChangeChar]
    by_cases h1 : u₁ = endoscopicWeightLeft d v.1 ((mem_shufflePermFinset v.1).mp v.2) <;>
      by_cases h2 : u₂ = endoscopicWeightRight d v.1 ((mem_shufflePermFinset v.1).mp v.2) <;>
      simp [h1, h2]
  refine ⟨htr0 d ▸ weylProductInner_endoscopicCharacterTransfer_of_shuffle d w hw,
    htr0 d ▸ weylProductInner_endoscopicCharacterTransfer_eq_zero_of_not_mem d d₁ d₂ hnot, ?_, ?_,
    by rw [htr0 d, htr0 d', weylProductInner_endoscopicCharacterTransfer_orthogonality]⟩
  · rw [hproj]; let w₀ : {u // u ∈ shufflePermFinset n₁ n₂} := ⟨w, (mem_shufflePermFinset w).mpr hw⟩
    rw [Finset.sum_eq_single w₀ (fun u _ hne ↦ ite_eq_right fun ⟨hl, hr⟩ ↦
        hne (Subtype.ext (endoscopicWeight_injective_pair hw _ hl hr).2.symm))
      (fun h ↦ absurd (Finset.mem_attach _ w₀) h)]; simp [w₀]
  · exact (hproj d₁ d₂).trans <| Finset.sum_eq_zero fun v _ ↦
      ite_eq_right (hnot v.1 ((mem_shufflePermFinset v.1).mp v.2))
/-- Shifted multi-block Adams–Johnson weight on block $a$. -/
@[expose] def adamsJohnsonShiftedBlockWeight {r : ℕ} {m : Fin r → ℕ}
    (d : TauCeti.DominantWeight (∑ a, m a)) (w : Equiv.Perm (Fin (∑ a, m a)))
    (hw : IsBlockShuffle m w) (a : Fin r) : TauCeti.DominantWeight (m a) :=
  (blockShuffleWeight d w hw a).shift (((∑ b : Fin r, m b : ℕ) : ℤ) - (m a : ℤ))
/-- **Multi-Block Adams–Johnson Twisted Character Transfer**. -/
@[expose] def adamsJohnsonTwistedTransfer {r : ℕ} (m : Fin r → ℕ)
    (d : TauCeti.DominantWeight (∑ a, m a)) (θ₁ θ₂ : (a : Fin r) → Fin (m a) → ℝ) : ℂ :=
  ∑ w ∈ (blockShuffleFinset m).attach, (adamsJohnsonSign (m := m) w.1 : ℂ) *
    ∏ a : Fin r, twistedBaseChangeChar
      (adamsJohnsonShiftedBlockWeight d w.1 ((mem_blockShuffleFinset m w.1).mp w.2) a)
      (θ₁ a) (θ₂ a)
/-- **Master Multi-Block Adams–Johnson Twisted Character Transfer Identity**. -/
theorem adamsJohnsonTwistedTransfer_mul_denom {r : ℕ} (m : Fin r → ℕ)
    (d : TauCeti.DominantWeight (∑ a, m a)) (θ₁ θ₂ : (a : Fin r) → Fin (m a) → ℝ) :
    (∏ a : Fin r, compactWeylNumerator (compactWeylShift (m a)) (θ₁ a - θ₂ a)) *
        adamsJohnsonTwistedTransfer m d θ₁ θ₂ =
      compactWeylNumerator (compactWeylShift (∑ a, m a))
          (fun k ↦ θ₁ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 -
            θ₂ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) *
        twistedBaseChangeChar d
          (fun k ↦ θ₁ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2)
          (fun k ↦ θ₂ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) := by
  unfold adamsJohnsonTwistedTransfer
  rw [Finset.mul_sum, show (∑ w ∈ (blockShuffleFinset m).attach,
        (∏ a : Fin r, compactWeylNumerator (compactWeylShift (m a)) (θ₁ a - θ₂ a)) *
          ((adamsJohnsonSign (m := m) w.1 : ℂ) * ∏ a : Fin r, twistedBaseChangeChar
            (adamsJohnsonShiftedBlockWeight d w.1 ((mem_blockShuffleFinset m w.1).mp w.2) a)
            (θ₁ a) (θ₂ a))) =
      ∑ w ∈ blockShuffleFinset m, (adamsJohnsonSign (m := m) w : ℂ) *
        ∏ a : Fin r, compactWeylNumerator
          (fun j ↦ (fun k ↦ d.1 k + compactWeylShift (∑ b, m b) k)
            (w (finSigmaFinEquiv ⟨a, j⟩))) (θ₁ a - θ₂ a) from by
    rw [← Finset.sum_attach (blockShuffleFinset m)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [mul_left_comm, ← Finset.prod_mul_distrib]; congr 1
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [mul_comm, twistedBaseChangeChar_eq_compactWeylCharacter, torusNormMap,
      compactWeylCharacter_mul_denom]
    congr 1; funext j
    have h1 := compactWeylShift_rev (m a) (Fin.rev j); rw [Fin.rev_rev, Fin.val_rev] at h1
    have h2 := compactWeylShift_rev (∑ b, m b) (Fin.rev (w.1 (finSigmaFinEquiv ⟨a, j⟩)))
    rw [Fin.rev_rev, Fin.val_rev] at h2
    have := j.2; have := (w.1 (finSigmaFinEquiv ⟨a, j⟩)).2
    simp only [adamsJohnsonShiftedBlockWeight, TauCeti.DominantWeight.shift_apply,
      blockShuffleWeight_apply]; omega,
    sum_adamsJohnsonSign_mul_prod_compactWeylNumerator m
      (fun k ↦ d.1 k + compactWeylShift (∑ b, m b) k) (fun a ↦ θ₁ a - θ₂ a),
    twistedBaseChangeChar_eq_compactWeylCharacter, mul_comm]
  exact (compactWeylCharacter_mul_denom d (fun k ↦
    θ₁ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 -
      θ₂ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2)).symm
/-- Contragredient shuffle invariance of `weylDimRat (blockShuffleWeight d w hw a)`. -/
theorem weylDimRat_blockShuffleWeight_dual {r : ℕ} {m : Fin r → ℕ}
    (d : TauCeti.DominantWeight (∑ a, m a)) (w : Equiv.Perm (Fin (∑ a, m a)))
    (hw : IsBlockShuffle m w) (a : Fin r) :
    weylDimRat (blockShuffleWeight d.dual (blockShuffleDual m w)
        (isBlockShuffle_blockShuffleDual hw) a) =
      weylDimRat (blockShuffleWeight d w hw a) := by
  rw [show blockShuffleWeight d.dual (blockShuffleDual m w) (isBlockShuffle_blockShuffleDual hw) a =
      (blockShuffleWeight d w hw a).dual.shift (-(((∑ b : Fin r, m b : ℕ) : ℤ) - (m a : ℤ))) from
    injective_hcInfChar (m a) <| funext fun j ↦ by
      have h1 := hcInfChar_blockShuffleWeight_dual d w hw a j
      rw [hcInfChar_shift, hcInfChar_dual]
      rw [show arthurBlockParityShift m a = (((∑ b : Fin r, m b : ℕ) : ℚ) - (m a : ℚ)) / 2
        from rfl] at h1
      rw [Int.cast_neg, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; linarith,
    weylDimRat_shift, weylDimRat_dual]
/-- **Exact Euler–Poincaré Cancellation on Odd Cross-Dimensions**. -/
theorem adamsJohnsonTwistedTransfer_eulerPoincare_cancel_of_odd_cross {r : ℕ} {m : Fin r → ℕ}
    (hodd : Odd (∑ a : Fin r, ∑ b ∈ Finset.Ioi a, m a * m b))
    {d : TauCeti.DominantWeight (∑ a, m a)} (hd : d.dual = d)
    (θ : (a : Fin r) → Fin (m a) → ℝ) :
    (∑ w ∈ blockShuffleFinset m, adamsJohnsonSign (m := m) w) = 0 ∧
      (∑ w ∈ (blockShuffleFinset m).attach, (adamsJohnsonSign (m := m) w.1 : ℚ) *
        ∏ a : Fin r, weylDimRat
          (blockShuffleWeight d w.1 ((mem_blockShuffleFinset m w.1).mp w.2) a)) = 0 ∧
      adamsJohnsonTwistedTransfer m d θ θ = 0 := by
  have hdim_sum : (∑ w ∈ (blockShuffleFinset m).attach, (adamsJohnsonSign (m := m) w.1 : ℚ) *
      ∏ a : Fin r, weylDimRat
        (blockShuffleWeight d w.1 ((mem_blockShuffleFinset m w.1).mp w.2) a)) = 0 := by
    let f : {w // w ∈ blockShuffleFinset m} → ℚ := fun w ↦ (adamsJohnsonSign (m := m) w.1 : ℚ) *
      ∏ a : Fin r, weylDimRat (blockShuffleWeight d w.1 ((mem_blockShuffleFinset m w.1).mp w.2) a)
    let inv : {w // w ∈ blockShuffleFinset m} → {w // w ∈ blockShuffleFinset m} := fun w ↦
      ⟨blockShuffleDual m w.1, (mem_blockShuffleFinset m _).mpr
        (isBlockShuffle_blockShuffleDual ((mem_blockShuffleFinset m w.1).mp w.2))⟩
    have hbij : ∑ w ∈ (blockShuffleFinset m).attach, f (inv w) =
        ∑ w ∈ (blockShuffleFinset m).attach, f w :=
      Finset.sum_nbij' inv inv (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ ↦ Finset.mem_attach _ _)
        (fun w _ ↦ Subtype.ext (blockShuffleDual_involutive m w.1))
        (fun w _ ↦ Subtype.ext (blockShuffleDual_involutive m w.1)) (fun _ _ ↦ rfl)
    have hneg : ∑ w ∈ (blockShuffleFinset m).attach, f (inv w) =
        -(∑ w ∈ (blockShuffleFinset m).attach, f w) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp only [f, inv]
      rw [show adamsJohnsonSign (m := m) (blockShuffleDual m w.1) =
            -(adamsJohnsonSign (m := m) w.1) from by
          change (Equiv.Perm.sign (blockShuffleDual m w.1) : ℤ) = -(Equiv.Perm.sign w.1 : ℤ)
          rw [sign_blockShuffleDual, hodd.neg_one_pow, Units.val_mul, Units.val_neg, Units.val_one]
          ring,
        Finset.prod_congr (s₁ := (Finset.univ : Finset (Fin r))) rfl fun a _ ↦ by
          simpa only [hd] using
            weylDimRat_blockShuffleWeight_dual d w.1 ((mem_blockShuffleFinset m w.1).mp w.2) a]
      push_cast; ring
    linarith
  refine ⟨sum_adamsJohnsonSign_eq_zero_of_odd_cross hodd, hdim_sum, ?_⟩
  have hcast := congrArg (Rat.cast : ℚ → ℂ) hdim_sum
  simp only [Rat.cast_zero, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_prod] at hcast
  rw [← hcast]; unfold adamsJohnsonTwistedTransfer
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by
    rw [twistedBaseChangeChar_diag, adamsJohnsonShiftedBlockWeight, weylDimRat_shift])
/-- **Non-Vanishing on Regular Elliptic Norms** for all $(n_1, n_2)$ and $d$. -/
theorem exists_regular_norm_twistedEndoscopicTransfer_ne_zero {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) :
    ∃ (α₁ α₂ : Fin n₁ → ℝ) (β₁ β₂ : Fin n₂ → ℝ),
      compactWeylNumerator (compactWeylShift (n₁ + n₂)) (Fin.append (α₁ - α₂) (β₁ - β₂)) ≠ 0 ∧
        endoscopicCrossVandermonde (α₁ - α₂) (β₁ - β₂) ≠ 0 ∧
        twistedBaseChangeChar d (Fin.append α₁ β₁) (Fin.append α₂ β₂) ≠ 0 ∧
        twistedEndoscopicTransfer d α₁ α₂ β₁ β₂ ≠ 0 := by
  have h0_ne : compactWeylCharacter d 0 ≠ 0 := by
    rw [compactWeylCharacter_zero_eq_weylDimRat]; exact Rat.cast_ne_zero.mpr (weylDimRat_pos d).ne'
  obtain ⟨φ, hφ_nz, hφ_reg⟩ := (dense_weylRegularAngles (n₁ + n₂)).inter_open_nonempty _
    (isOpen_ne_fun (continuous_compactWeylCharacter d) (continuous_const (y := (0 : ℂ)))) ⟨0, h0_ne⟩
  let α₁ : Fin n₁ → ℝ := fun i ↦ φ (Fin.castAdd n₂ i)
  let β₁ : Fin n₂ → ℝ := fun j ↦ φ (Fin.natAdd n₁ j)
  have happ : Fin.append α₁ β₁ = φ := funext fun k ↦ by
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp [α₁, β₁]
  have hreg : compactWeylNumerator (compactWeylShift (n₁ + n₂))
      (Fin.append (α₁ - 0) (β₁ - 0)) ≠ 0 := by rw [sub_zero, sub_zero, happ]; exact hφ_reg
  have hcr := (twistedBaseChangeChar_eq_div_crossVandermonde_of_regular d hreg).1
  have hbc : twistedBaseChangeChar d (Fin.append α₁ β₁) (Fin.append 0 0) ≠ 0 := by
    rw [twistedBaseChangeChar_eq_compactWeylCharacter, torusNormMap, ← append_sub_eq, sub_zero,
      sub_zero, happ]; exact hφ_nz
  exact ⟨α₁, 0, β₁, 0, hreg, hcr, hbc,
    (twistedEndoscopicTransfer_eq_crossVandermonde_mul d α₁ 0 β₁ 0).symm ▸ mul_ne_zero hcr hbc⟩
end EndoscopicTwistedTransferAndAdamsJohnson

/-! ### 5. Low-Rank Explicit Realizations ($n = 1, 2, 3$) and Sharpness Counterexamples -/

section ConcreteRealizationsAndSharpness
/-- **Rank-$1$ Concrete Twisted Base-Change Realization**. -/
theorem concrete_twistedBaseChangeChar_rank1 (d : TauCeti.DominantWeight 1) (θ₁ θ₂ : Fin 1 → ℝ) :
    twistedBaseChangeChar d θ₁ θ₂ =
        Complex.exp (Complex.I * (d.1 0 : ℂ) * ((θ₁ 0 - θ₂ 0 : ℝ) : ℂ)) ∧
      twistedBaseChangeChar d 0 0 = 1 ∧
      twistedWeylInner (twistedBaseChangeChar d) (twistedBaseChangeChar d) = 1 := by
  have hmul := compactWeylCharacter_mul_denom d (θ₁ - θ₂)
  rw [compactWeylNumerator_shift_one, mul_one, compactWeylNumerator_eq_det,
    Matrix.det_fin_one] at hmul
  have h0 : compactWeylShift 1 0 = 0 := compactWeylShift_rev 1 0
  exact ⟨(twistedBaseChangeChar_eq_compactWeylCharacter d θ₁ θ₂).trans (by
      simpa [h0, torusNormMap] using hmul),
    by rw [twistedBaseChangeChar_zero_zero, weylDimRat_fin_one]; norm_num,
    by rw [twistedWeylInner_twistedBaseChangeChar, ite_eq_left rfl]⟩
/-- **Rank-$2$ Fundamental Representation Realization** ($d = (1, 0)$ on $\mathrm{U}(2)$). -/
theorem concrete_twistedBaseChangeChar_u2_std :
    let d₁₀ : TauCeti.DominantWeight 2 :=
      ⟨![1, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
    (∀ θ₁ θ₂ : Fin 2 → ℝ, twistedBaseChangeChar d₁₀ θ₁ θ₂ =
        Complex.exp (Complex.I * ((θ₁ 0 - θ₂ 0 : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((θ₁ 1 - θ₂ 1 : ℝ) : ℂ))) ∧
      twistedBaseChangeChar d₁₀ 0 0 = 2 ∧
      twistedWeylInner (twistedBaseChangeChar d₁₀) (twistedBaseChangeChar d₁₀) = 1 ∧
      twistedWeylInner (twistedBaseChangeChar d₁₀) (twistedBaseChangeChar 0) = 0 ∧
      twistedEndoscopicTransfer (n₁ := 1) (n₂ := 1) d₁₀ (fun _ ↦ 0) 0 (fun _ ↦ Real.pi / 2) 0 =
        2 := by
  intro d₁₀
  have hne : d₁₀ ≠ (0 : TauCeti.DominantWeight 2) := fun h ↦ by
    have := congrFun (congrArg Subtype.val h) 0; norm_num [d₁₀] at this
  refine ⟨fun θ₁ θ₂ ↦ (twistedBaseChangeChar_eq_compactWeylCharacter d₁₀ θ₁ θ₂).trans
      (compactWeylCharacter_std_fin2 (θ₁ - θ₂)),
    by rw [twistedBaseChangeChar_zero_zero, weylDimRat_fin_two]; norm_num [d₁₀],
    by rw [twistedWeylInner_twistedBaseChangeChar, ite_eq_left rfl],
    by rw [twistedWeylInner_twistedBaseChangeChar, ite_eq_right hne], ?_⟩
  rw [twistedEndoscopicTransfer_eq_endoscopicCharacterTransfer, sub_zero, sub_zero,
    (endoscopicCharacterTransfer_one_one d₁₀ _ _).1]
  simp only [d₁₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.cast_add, Int.cast_one, Int.cast_zero, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, one_mul, mul_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [show Complex.I * (1 + 1) * ((Real.pi : ℂ) / 2) = (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_pi_mul_I]; norm_num
/-- **Rank-$3$ Adjoint Realization and $\mathrm{U}(3) \to \mathrm{U}(2) \times \mathrm{U}(1)$
Transfer**. -/
theorem concrete_twistedBaseChangeChar_u3_transfer :
    let d_adj : TauCeti.DominantWeight 3 :=
      ⟨![2, 1, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
    twistedBaseChangeChar d_adj 0 0 = 8 ∧
      twistedWeylInner (twistedBaseChangeChar d_adj) (twistedBaseChangeChar d_adj) = 1 ∧
      (∀ (α₁ α₂ : Fin 2 → ℝ) (β₁ β₂ : Fin 1 → ℝ),
        twistedEndoscopicTransfer (n₁ := 2) (n₂ := 1) 0 α₁ α₂ β₁ β₂ =
          (Complex.exp (Complex.I * ((α₁ 0 - α₂ 0 : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((β₁ 0 - β₂ 0 : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((α₁ 1 - α₂ 1 : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((β₁ 0 - β₂ 0 : ℝ) : ℂ)))) ∧
      weylProductInner
          (fun φ₁ φ₂ ↦ twistedEndoscopicTransfer (n₁ := 2) (n₂ := 1) 0 φ₁ 0 φ₂ 0)
          (fun φ₁ φ₂ ↦ twistedEndoscopicTransfer (n₁ := 2) (n₂ := 1) 0 φ₁ 0 φ₂ 0) = 3 ∧
      twistedEndoscopicTransfer (n₁ := 2) (n₂ := 1) 0 ![0, Real.pi / 2] 0 ![Real.pi] 0 =
        2 * (1 + Complex.I) := by
  intro d_adj
  have htr : ∀ (α₁ α₂ : Fin 2 → ℝ) (β₁ β₂ : Fin 1 → ℝ),
      twistedEndoscopicTransfer (n₁ := 2) (n₂ := 1) 0 α₁ α₂ β₁ β₂ =
        (Complex.exp (Complex.I * ((α₁ 0 - α₂ 0 : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((β₁ 0 - β₂ 0 : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((α₁ 1 - α₂ 1 : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((β₁ 0 - β₂ 0 : ℝ) : ℂ))) := fun α₁ α₂ β₁ β₂ ↦ by
    rw [twistedEndoscopicTransfer_eq_endoscopicCharacterTransfer]
    exact (endoscopicNumeratorTransfer_two_one 0 (α₁ - α₂) (β₁ - β₂)).2.1
  have hexpI : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hexpPi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  refine ⟨by rw [twistedBaseChangeChar_zero_zero, weylDimRat_fin_three]; norm_num [d_adj],
    by rw [twistedWeylInner_twistedBaseChangeChar, ite_eq_left rfl], htr,
    by rw [show (fun (φ₁ : Fin 2 → ℝ) (φ₂ : Fin 1 → ℝ) ↦
            twistedEndoscopicTransfer (n₁ := 2) (n₂ := 1) 0 φ₁ 0 φ₂ 0) =
          endoscopicCharacterTransfer (n₁ := 2) (n₂ := 1) 0 from funext fun _ ↦ funext fun _ ↦ by
            rw [twistedEndoscopicTransfer_eq_endoscopicCharacterTransfer, sub_zero, sub_zero],
        weylProductInner_endoscopicCharacterTransfer_two_one],
    by rw [htr]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.zero_apply, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexpI, hexpPi]
       ring⟩
/-- **Sharpness Counterexample 1 (Conjugate-Self-Duality $d_1 = d_2$ Necessary)**. -/
theorem sharpness_nonSelfDual_twistedTrace_vanishes :
    let d₁ : TauCeti.DominantWeight 2 :=
      ⟨![1, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
    let d₂ : TauCeti.DominantWeight 2 := 0
    d₁ ≠ d₂ ∧
      (¬ ∃ I : (WeylWeightSpace d₁ ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d₂)) ≃ₗ[ℂ]
          (WeylWeightSpace d₁ ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d₂)),
        IsLinearEquivTwistedIntertwiner
          (outerTensorProdRep (weylTorusRep d₁) (contragredientLinearRep (weylTorusRep d₂)))
          (circleTorusSwapContraAut 2) I) ∧
      (∀ p : (Fin 2 → Circle) × (Fin 2 → Circle),
        twistedTraceChar (directSumRep
            (outerTensorProdRep (weylTorusRep d₁) (contragredientLinearRep (weylTorusRep d₂)))
            (outerTensorProdRep (weylTorusRep d₂) (contragredientLinearRep (weylTorusRep d₁))))
          (nonSelfTwistedBlockSwap d₁ d₂).toLinearMap p = 0) ∧
      twistedBaseChangeChar d₁ 0 0 ≠ 0 := by
  intro d₁ d₂
  have hne : d₁ ≠ d₂ := fun h ↦ by
    have := congrFun (congrArg Subtype.val h) 0; norm_num [d₁, d₂] at this
  exact ⟨hne, not_exists_linearEquivTwistedIntertwiner_of_ne hne,
    (nonSelfTwistedBlockSwap_intertwines_and_trace_zero d₁ d₂).2.2,
    by rw [concrete_twistedBaseChangeChar_u2_std.2.1]; norm_num⟩
/-- **Sharpness Counterexample 2 (Intertwining Condition Necessary for $\theta$-Conjugacy
Invariance)**. -/
theorem sharpness_nonIntertwiner_breaks_twistedConj :
    ∃ (θ : ℂˣ ≃* ℂˣ) (ρ : ℂˣ →* (ℂ ≃ₗ[ℂ] ℂ)) (J : ℂ →ₗ[ℂ] ℂ) (h g : ℂˣ),
      Function.Involutive θ ∧ ¬ IsLinearTwistedIntertwiner ρ θ J ∧
        twistedTraceChar ρ J (twistedGroupConj θ h g) ≠ twistedTraceChar ρ J g := by
  let θ : ℂˣ ≃* ℂˣ :=
    { toFun := Inv.inv, invFun := Inv.inv, left_inv := inv_inv, right_inv := inv_inv,
      map_mul' := fun _ _ ↦ by rw [mul_inv_rev, mul_comm] }
  let ρ : ℂˣ →* (ℂ ≃ₗ[ℂ] ℂ) :=
    { toFun := fun u ↦
        ⟨⟨⟨fun v ↦ (u : ℂ) * v, fun _ _ ↦ mul_add _ _ _⟩, fun _ _ ↦ mul_left_comm _ _ _⟩,
          fun v ↦ ((u⁻¹ : ℂˣ) : ℂ) * v, fun _ ↦ by simp, fun _ ↦ by simp⟩
      map_one' := LinearEquiv.ext fun _ ↦ one_mul _
      map_mul' := fun _ _ ↦ LinearEquiv.ext fun _ ↦ by simp [mul_assoc] }
  let h : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have htr : ∀ u : ℂˣ, twistedTraceChar ρ LinearMap.id u = (u : ℂ) := fun u ↦ by
    unfold twistedTraceChar
    rw [LinearMap.comp_id, show (ρ u).toLinearMap = (u : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) from
      LinearMap.ext fun _ ↦ rfl, map_smul, LinearMap.trace_id]; simp
  refine ⟨θ, ρ, LinearMap.id, h, 1, inv_inv, fun hI ↦ ?_, ?_⟩
  · have hv := LinearMap.congr_fun (hI h) 1
    have hEq : Complex.I = Complex.I⁻¹ := by simpa [ρ, θ, h] using hv
    have him := congrArg Complex.im hEq; norm_num at him
  · rw [htr, htr, show ((twistedGroupConj θ h (1 : ℂˣ) : ℂˣ) : ℂ) = -1 from by
      change ((h * 1 * (h⁻¹)⁻¹ : ℂˣ) : ℂ) = -1; rw [mul_one, inv_inv, Units.val_mul]; simp [h]]
    norm_num
/-- **Sharpness Counterexample 3 (Regularity Necessary for Nonzero Weyl Denominator)**. -/
theorem sharpness_singularNorm_zeroWeylDenom :
    compactWeylNumerator (compactWeylShift 2) (0 - 0) = 0 ∧
      endoscopicCrossVandermonde (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) = 0 ∧
      twistedEndoscopicTransfer (n₁ := 1) (n₂ := 1) 0 0 0 0 0 = 0 ∧
      twistedBaseChangeChar (0 : TauCeti.DominantWeight 2) 0 0 = 1 := by
  have hcv : endoscopicCrossVandermonde (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) = 0 := by
    have h := compactWeylNumerator_shift_append (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ)
    rw [compactWeylNumerator_shift_one, compactWeylNumerator_shift_two,
      show Fin.append (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) 0 = 0 from rfl,
      show Fin.append (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) 1 = 0 from rfl] at h; simpa using h.symm
  exact ⟨by rw [sub_self, compactWeylNumerator_shift_two]; simp, hcv,
    by rw [twistedEndoscopicTransfer_eq_crossVandermonde_mul, sub_self, hcv, zero_mul],
    twistedBaseChangeChar_zero_weight 2 0 0⟩
/-- **Sharpness Counterexample 4 (Alternating Shuffle Signs Necessary for Transfer and
Orthogonality)**. -/
theorem sharpness_unsignedShuffle_breaks_transfer_and_orthogonality :
    let d₀ : TauCeti.DominantWeight 2 := 0
    let hw2 : IsShufflePerm 1 1 (Equiv.swap 0 1) :=
      (mem_shufflePermFinset _).mp (by rw [shufflePermFinset_one_one.1]; simp)
    let U₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℂ := fun α₁ α₂ β₁ β₂ ↦
      ∑ w ∈ (shufflePermFinset 1 1).attach,
        twistedBaseChangeChar (endoscopicWeightLeft d₀ w.1 ((mem_shufflePermFinset w.1).mp w.2))
            α₁ α₂ *
          twistedBaseChangeChar (endoscopicWeightRight d₀ w.1 ((mem_shufflePermFinset w.1).mp w.2))
            β₁ β₂
    U₀ (fun _ ↦ 0) 0 (fun _ ↦ Real.pi) 0 = 0 ∧
      twistedEndoscopicTransfer (n₁ := 1) (n₂ := 1) d₀ (fun _ ↦ 0) 0 (fun _ ↦ Real.pi) 0 = 2 ∧
      twistedProductWeylInner (fun α₁ α₂ β₁ β₂ ↦
          twistedBaseChangeChar (endoscopicWeightLeft d₀ (Equiv.swap 0 1) hw2) α₁ α₂ *
            twistedBaseChangeChar (endoscopicWeightRight d₀ (Equiv.swap 0 1) hw2) β₁ β₂) U₀ = 1 ∧
      twistedProductWeylInner (fun α₁ α₂ β₁ β₂ ↦
          twistedBaseChangeChar (endoscopicWeightLeft d₀ (Equiv.swap 0 1) hw2) α₁ α₂ *
            twistedBaseChangeChar (endoscopicWeightRight d₀ (Equiv.swap 0 1) hw2) β₁ β₂)
        (twistedEndoscopicTransfer (n₁ := 1) (n₂ := 1) d₀) = -1 := by
  intro d₀ hw2 U₀
  let w₁ : {w // w ∈ shufflePermFinset 1 1} := ⟨1, (mem_shufflePermFinset 1).mpr
    (isShufflePerm_one 1 1)⟩
  let w₂ : {w // w ∈ shufflePermFinset 1 1} := ⟨Equiv.swap 0 1, (mem_shufflePermFinset _).mpr hw2⟩
  have hwne : w₁ ≠ w₂ := fun h ↦
    Fin.zero_ne_one (congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) (congrArg Subtype.val h))
  have hatt : (shufflePermFinset 1 1).attach = {w₁, w₂} := by
    ext ⟨w, hw⟩; simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq, true_iff, w₁, w₂]
    have hw' := hw; rw [shufflePermFinset_one_one.1] at hw'
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hw'
  have hexpPi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hsh10 : compactWeylShift 1 0 = 0 := compactWeylShift_rev 1 0
  have hsh20 : compactWeylShift 2 0 = 1 := compactWeylShift_rev 2 1
  have hsh21 : compactWeylShift 2 1 = 0 := compactWeylShift_rev 2 0
  have hLR : ∀ (w : Equiv.Perm (Fin 2)) (hw : IsShufflePerm 1 1 w),
      (endoscopicWeightLeft (n₁ := 1) (n₂ := 1) d₀ w hw).1 0 = compactWeylShift 2 (w 0) ∧
        (endoscopicWeightRight (n₁ := 1) (n₂ := 1) d₀ w hw).1 0 = compactWeylShift 2 (w 1) :=
    fun w hw ↦ by
      have hs := endoscopicWeight_shifted_append (n₁ := 1) (n₂ := 1) d₀ w hw
      refine ⟨by have h := congrFun hs (Fin.castAdd 1 0); rw [Fin.append_left] at h
                 simpa [hsh10, d₀] using h,
              by have h := congrFun hs (Fin.natAdd 1 0); rw [Fin.append_right] at h
                 simpa [hsh10, d₀] using h⟩
  have hLne : endoscopicWeightLeft d₀ (Equiv.swap 0 1) hw2 ≠
      endoscopicWeightLeft d₀ 1 (isShufflePerm_one 1 1) := fun h ↦ by
    have := congrFun (congrArg Subtype.val h) 0
    have h1 := (hLR 1 (isShufflePerm_one 1 1)).1; have h2 := (hLR _ hw2).1
    simp [hsh20, hsh21] at h1 h2; omega
  have hproj_c : ∀ c : {w // w ∈ shufflePermFinset 1 1} → ℂ,
      twistedProductWeylInner (fun α₁ α₂ β₁ β₂ ↦
          twistedBaseChangeChar (endoscopicWeightLeft d₀ (Equiv.swap 0 1) hw2) α₁ α₂ *
            twistedBaseChangeChar (endoscopicWeightRight d₀ (Equiv.swap 0 1) hw2) β₁ β₂)
        (fun α₁ α₂ β₁ β₂ ↦ ∑ w ∈ (shufflePermFinset 1 1).attach, c w *
          (twistedBaseChangeChar (endoscopicWeightLeft d₀ w.1 ((mem_shufflePermFinset w.1).mp w.2))
              α₁ α₂ *
            twistedBaseChangeChar (endoscopicWeightRight d₀ w.1
              ((mem_shufflePermFinset w.1).mp w.2)) β₁ β₂)) = c w₂ := fun c ↦ by
    rw [twistedProductWeylInner_sum_sep_right _ (continuous_twistedBaseChangeChar _)
      (continuous_twistedBaseChangeChar _) (fun _ _ ↦ continuous_twistedBaseChangeChar _)
      (fun _ _ ↦ continuous_twistedBaseChangeChar _), hatt, Finset.sum_pair hwne]
    simp [w₁, w₂, twistedWeylInner_twistedBaseChangeChar, hLne]
  refine ⟨?_, ?_, by simpa [U₀] using hproj_c (fun _ ↦ 1), ?_⟩
  · dsimp only [U₀]; rw [hatt, Finset.sum_pair hwne]
    simp only [w₁, w₂, (concrete_twistedBaseChangeChar_rank1 _ _ _).1,
      (hLR 1 (isShufflePerm_one 1 1)).1, (hLR 1 (isShufflePerm_one 1 1)).2, (hLR _ hw2).1,
      (hLR _ hw2).2, Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      hsh20, hsh21, Pi.zero_apply, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul]
    norm_num; rw [hexpPi]; norm_num
  · rw [twistedEndoscopicTransfer_eq_endoscopicCharacterTransfer, sub_zero, sub_zero,
      (endoscopicCharacterTransfer_one_one d₀ _ _).1]
    simp only [d₀, TauCeti.DominantWeight.zero_apply, zero_add, Int.cast_one, Int.cast_zero,
      Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, mul_one, hexpPi]
    norm_num
  · change twistedProductWeylInner _ (fun α₁ α₂ β₁ β₂ ↦
      twistedEndoscopicTransfer (n₁ := 1) (n₂ := 1) d₀ α₁ α₂ β₁ β₂) = -1
    unfold twistedEndoscopicTransfer
    simpa [w₂, shufflePermFinset_one_one.2.2.2] using
      hproj_c fun w ↦ ((Equiv.Perm.sign w.1 : ℤ) : ℂ)
end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
