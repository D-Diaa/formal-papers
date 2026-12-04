module

public import PaperLib.RepresentationTheory.QuasiSplitUnitaryEndoscopy.UnitaryInnerForms
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Twisted Norm Map, Base Change, and $\sigma$-Self-Reciprocity for $U_{E/F}(n)$

This module develops the twisted norm correspondence and characteristic-polynomial self-reciprocity
for the quasi-split unitary group $U_{E/F}(n)$ attached to a separable quadratic field extension
$E / F$ with nontrivial Galois automorphism $\sigma \ne 1$, under standard Lean axioms.

## Main declarations

* **Section 1 (Twisted conjugacy and base-change stable conjugacy)**:
  `UnitaryEndoscopy.IsThetaConjugate`, `UnitaryEndoscopy.equivalence_isThetaConjugate`,
  `UnitaryEndoscopy.weilResSigmaMap`, `UnitaryEndoscopy.weilResBaseChangeEquiv`,
  `UnitaryEndoscopy.quasiSplitUnitaryGroupBaseChangeEquiv`,
  `UnitaryEndoscopy.IsStablyThetaConjugate`, `UnitaryEndoscopy.IsStablyConjugateUnitary`,
  `UnitaryEndoscopy.isStablyConjugateUnitary_iff_isConj_baseChange`.
* **Section 2 (Twisted norm map and geometric conjugacy)**:
  `UnitaryEndoscopy.pinnedTwistedNorm`, `UnitaryEndoscopy.twistedNormIter`,
  `UnitaryEndoscopy.twistedNorm_conj`, `UnitaryEndoscopy.pinnedTheta_twistedNorm_eq_conj`,
  `UnitaryEndoscopy.det_twistedNorm`, `UnitaryEndoscopy.det_twistedNorm_mul_sigma`,
  `UnitaryEndoscopy.isStablyThetaConjugate_iff_isConj_twistedNorm_algebraicClosure`.
* **Section 3 (Inverse characteristic polynomial and $\sigma$-self-reciprocity)**:
  `UnitaryEndoscopy.charpoly_inv_mul_coeff_zero`, `UnitaryEndoscopy.charpoly_pinnedTheta`,
  `UnitaryEndoscopy.IsSigmaSelfReciprocal`,
  `UnitaryEndoscopy.charpoly_isSigmaSelfReciprocal_of_mem_quasiSplitUnitaryGroup`,
  `UnitaryEndoscopy.charpoly_twistedNorm_isSigmaSelfReciprocal`,
  `UnitaryEndoscopy.IsSigmaSelfReciprocal.mul`.
-/

public section

open Matrix Polynomial
open scoped BigOperators TensorProduct

namespace UnitaryEndoscopy

/-! ### 1. Twisted Conjugacy and Base-Change Stable Conjugacy -/

section ThetaConjugacy

variable {E : Type*} [CommRing E]

/-- Twisted ($\theta$-)conjugacy on $\mathrm{GL}_n(E)$: $\delta \sim_\theta \delta'$ iff there
exists $g \in \mathrm{GL}_n(E)$ with $g \delta \theta(g)^{-1} = \delta'$. -/
@[expose] def IsThetaConjugate (σ : E →+* E) {n : ℕ} (δ δ' : GL (Fin n) E) : Prop :=
  ∃ g : GL (Fin n) E, g * δ * (pinnedTheta σ n g)⁻¹ = δ'

/-- Definitional formula for `IsThetaConjugate`. -/
theorem isThetaConjugate_def (σ : E →+* E) {n : ℕ} (δ δ' : GL (Fin n) E) :
    IsThetaConjugate σ δ δ' = (∃ g : GL (Fin n) E, g * δ * (pinnedTheta σ n g)⁻¹ = δ') :=
  rfl

/-- Characterization of `IsThetaConjugate`. -/
@[simp, grind =]
theorem isThetaConjugate_iff (σ : E →+* E) {n : ℕ} (δ δ' : GL (Fin n) E) :
    IsThetaConjugate σ δ δ' ↔ ∃ g : GL (Fin n) E, g * δ * (pinnedTheta σ n g)⁻¹ = δ' :=
  Iff.rfl

/-- Alternative left-inverse convention for twisted conjugacy:
$\delta \sim_\theta \delta' \iff \exists h \in \mathrm{GL}_n(E),\,
h^{-1} \delta \theta(h) = \delta'$. -/
theorem isThetaConjugate_iff_inv_mul (σ : E →+* E) {n : ℕ} (δ δ' : GL (Fin n) E) :
    IsThetaConjugate σ δ δ' ↔ ∃ h : GL (Fin n) E, h⁻¹ * δ * pinnedTheta σ n h = δ' := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    rw [inv_inv, map_inv]
  · rintro ⟨h, rfl⟩
    refine ⟨h⁻¹, ?_⟩
    rw [map_inv, inv_inv]

/-- Reflexivity of `IsThetaConjugate`. -/
theorem isThetaConjugate_refl (σ : E →+* E) {n : ℕ} (δ : GL (Fin n) E) :
    IsThetaConjugate σ δ δ :=
  ⟨1, by simp⟩

/-- Symmetry of `IsThetaConjugate`. -/
theorem isThetaConjugate_symm {σ : E →+* E} {n : ℕ} {δ δ' : GL (Fin n) E}
    (h : IsThetaConjugate σ δ δ') : IsThetaConjugate σ δ' δ := by
  rcases h with ⟨g, rfl⟩
  refine ⟨g⁻¹, ?_⟩
  rw [map_inv, inv_inv]
  group

/-- Transitivity of `IsThetaConjugate`. -/
theorem isThetaConjugate_trans {σ : E →+* E} {n : ℕ} {δ₁ δ₂ δ₃ : GL (Fin n) E}
    (h₁₂ : IsThetaConjugate σ δ₁ δ₂) (h₂₃ : IsThetaConjugate σ δ₂ δ₃) :
    IsThetaConjugate σ δ₁ δ₃ := by
  rcases h₁₂ with ⟨g₁, rfl⟩
  rcases h₂₃ with ⟨g₂, rfl⟩
  refine ⟨g₂ * g₁, ?_⟩
  rw [map_mul, _root_.mul_inv_rev]
  group

/-- `IsThetaConjugate σ` is an equivalence relation on `GL (Fin n) E`. -/
theorem equivalence_isThetaConjugate (σ : E →+* E) (n : ℕ) :
    Equivalence (IsThetaConjugate σ (n := n)) where
  refl := isThetaConjugate_refl σ
  symm := isThetaConjugate_symm
  trans := isThetaConjugate_trans

/-- Setoid of $\theta$-conjugacy on `GL (Fin n) E`. -/
def thetaConjSetoid (σ : E →+* E) (n : ℕ) : Setoid (GL (Fin n) E) :=
  ⟨IsThetaConjugate σ, equivalence_isThetaConjugate σ n⟩

@[simp]
theorem thetaConjSetoid_iff (σ : E →+* E) (n : ℕ) (δ₁ δ₂ : GL (Fin n) E) :
    (thetaConjSetoid σ n).r δ₁ δ₂ ↔ IsThetaConjugate σ δ₁ δ₂ :=
  Iff.rfl

end ThetaConjugacy

section WeilRestrictionBaseChange

/-- The involution $\sigma \otimes \mathrm{id}_K$ on the base change $E \otimes_F K$. -/
@[expose] noncomputable def weilResSigmaMap (F E : Type*) [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (K : Type*) [CommRing K] [Algebra F K] :
    (E ⊗[F] K) →+* (E ⊗[F] K) :=
  (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id F K)).toRingHom

/-- Evaluation of `weilResSigmaMap` on a pure tensor $e \otimes k$. -/
@[simp, grind =]
theorem weilResSigmaMap_tmul (F E : Type*) [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (K : Type*) [CommRing K] [Algebra F K] (e : E) (k : K) :
    weilResSigmaMap F E σ K (e ⊗ₜ[F] k) = σ e ⊗ₜ[F] k := rfl

/-- Involutivity of `weilResSigmaMap` when $\sigma^2 = \mathrm{id}$. -/
theorem weilResSigmaMap_involutive (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (σ : E ≃ₐ[F] E) (K : Type*) [CommRing K] [Algebra F K] :
    Function.Involutive (weilResSigmaMap F E σ K) := by
  have hσσ : ∀ e : E, σ (σ e) = e :=
    fun e ↦ DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) e
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul e k => simp [hσσ]
  | add x y hx hy => simp [map_add, hx, hy]

private noncomputable def weilResBaseChangeToAlgHom {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) {K : Type*} [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] :
    let _ : Algebra K (E ⊗[F] K) := Algebra.TensorProduct.rightAlgebra
    (E ⊗[F] K) →ₐ[K] K × K :=
  let _ : Algebra K (E ⊗[F] K) := Algebra.TensorProduct.rightAlgebra
  let φ₁ : E →ₐ[F] K := IsScalarTower.toAlgHom F E K
  let φ₂ : E →ₐ[F] K := φ₁.comp σ.toAlgHom
  let φ : E →ₐ[F] K × K := φ₁.prod φ₂
  let ψ : K →ₐ[F] K × K := AlgHom.prod (AlgHom.id F K) (AlgHom.id F K)
  let h : (E ⊗[F] K) →ₐ[F] K × K := Algebra.TensorProduct.productMap φ ψ
  { toRingHom := h.toRingHom
    commutes' := fun k ↦ by
      change h (1 ⊗ₜ[F] k) = (k, k)
      simp [h, φ, ψ] }

private lemma tmul_algebraMap_eq {F E K : Type*} [Field F] [Field E] [Algebra F E]
    [Field K] [Algebra F K] (c : F) :
    (1 : E) ⊗ₜ[F] algebraMap F K c = algebraMap F E c ⊗ₜ[F] (1 : K) := by
  calc (1 : E) ⊗ₜ[F] algebraMap F K c
      = (1 : E) ⊗ₜ[F] (c • (1 : K)) := by rw [Algebra.smul_def, mul_one]
    _ = (c • (1 : E)) ⊗ₜ[F] (1 : K) := (TensorProduct.smul_tmul c (1 : E) (1 : K)).symm
    _ = algebraMap F E c ⊗ₜ[F] (1 : K) := by rw [Algebra.smul_def, mul_one]

private lemma weilResBaseChange_elem_mul_eq_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {K : Type*} [Field K]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] (θ : E) :
    ((θ ⊗ₜ[F] (1 : K)) - (1 : E) ⊗ₜ[F] algebraMap E K (σ θ)) *
      ((1 : E) ⊗ₜ[F] algebraMap E K θ - (θ ⊗ₜ[F] (1 : K))) = 0 := by
  have htr : algebraMap F E (Algebra.trace F E θ) = θ + σ θ :=
    Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ θ
  have hnm : algebraMap F E (Algebra.norm F θ) = θ * σ θ :=
    Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E hσ θ
  have hadd : (1 : E) ⊗ₜ[F] (algebraMap E K θ + algebraMap E K (σ θ)) =
      (θ + σ θ) ⊗ₜ[F] (1 : K) := by
    rw [← map_add, ← htr, ← IsScalarTower.algebraMap_apply F E K (Algebra.trace F E θ),
      tmul_algebraMap_eq]
  have hmul : (1 : E) ⊗ₜ[F] (algebraMap E K θ * algebraMap E K (σ θ)) =
      (θ * σ θ) ⊗ₜ[F] (1 : K) := by
    rw [← map_mul, ← hnm, ← IsScalarTower.algebraMap_apply F E K (Algebra.norm F θ),
      tmul_algebraMap_eq]
  have hid : (θ ^ 2 - (θ + σ θ) * θ + θ * σ θ) ⊗ₜ[F] (1 : K) = 0 := by
    have hz : θ ^ 2 - (θ + σ θ) * θ + θ * σ θ = 0 := by ring
    rw [hz, TensorProduct.zero_tmul]
  have hL : ((θ ⊗ₜ[F] (1 : K)) - (1 : E) ⊗ₜ[F] algebraMap E K (σ θ)) *
      ((1 : E) ⊗ₜ[F] algebraMap E K θ - (θ ⊗ₜ[F] (1 : K))) =
      -((θ ^ 2) ⊗ₜ[F] (1 : K)) +
        θ ⊗ₜ[F] (algebraMap E K θ + algebraMap E K (σ θ)) -
        (1 : E) ⊗ₜ[F] (algebraMap E K θ * algebraMap E K (σ θ)) := by
    rw [sub_mul, mul_sub, mul_sub]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      TensorProduct.tmul_add, mul_comm (algebraMap E K (σ θ)) (algebraMap E K θ)]
    rw [← sq θ]
    abel_nf
  rw [hL]
  have hmid : θ ⊗ₜ[F] (algebraMap E K θ + algebraMap E K (σ θ)) =
      ((θ * (θ + σ θ)) ⊗ₜ[F] (1 : K)) := by
    calc θ ⊗ₜ[F] (algebraMap E K θ + algebraMap E K (σ θ))
        = (θ ⊗ₜ[F] (1 : K)) *
            ((1 : E) ⊗ₜ[F] (algebraMap E K θ + algebraMap E K (σ θ))) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = (θ ⊗ₜ[F] (1 : K)) * ((θ + σ θ) ⊗ₜ[F] (1 : K)) := by rw [hadd]
      _ = (θ * (θ + σ θ)) ⊗ₜ[F] (1 : K) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [hmid, hmul]
  calc -((θ ^ 2) ⊗ₜ[F] (1 : K)) + (θ * (θ + σ θ)) ⊗ₜ[F] (1 : K) -
        (θ * σ θ) ⊗ₜ[F] (1 : K)
      = -((θ ^ 2 - (θ + σ θ) * θ + θ * σ θ) ⊗ₜ[F] (1 : K)) := by
        simp only [← TensorProduct.add_tmul, ← TensorProduct.sub_tmul, ← TensorProduct.neg_tmul]
        congr 1; ring
    _ = 0 := by rw [hid, neg_zero]

/-- Base-change splitting of the quadratic extension $E / F$ over any extension $K / E$:
$E \otimes_F K \simeq_K K \times K$ via $e \otimes k \mapsto (\iota(e)k, \iota(\sigma(e))k)$. -/
noncomputable def weilResBaseChangeEquiv (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {K : Type*} [Field K]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] :
    let _ : Algebra K (E ⊗[F] K) := Algebra.TensorProduct.rightAlgebra
    (E ⊗[F] K) ≃ₐ[K] K × K := by
  let _ : Algebra K (E ⊗[F] K) := Algebra.TensorProduct.rightAlgebra
  let θ : E := (Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E).choose
  have hθ : θ ∉ Set.range (algebraMap F E) :=
    (Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E).choose_spec
  have hd_ne : θ - σ θ ≠ 0 := fun h0 ↦
    Algebra.IsQuadraticExtension.apply_sub_self_ne_zero F E hσ hθ
      (sub_eq_zero.mpr (sub_eq_zero.mp h0).symm)
  let α : K := algebraMap E K θ
  let β : K := algebraMap E K (σ θ)
  let d : K := α - β
  have hd : d ≠ 0 := by
    change algebraMap E K θ - algebraMap E K (σ θ) ≠ 0
    rw [← map_sub]
    exact (map_ne_zero (algebraMap E K)).mpr hd_ne
  let e₁ : E ⊗[F] K := ((θ ⊗ₜ[F] (1 : K)) - (1 : E) ⊗ₜ[F] β) * ((1 : E) ⊗ₜ[F] d⁻¹)
  let e₂ : E ⊗[F] K := ((1 : E) ⊗ₜ[F] α - (θ ⊗ₜ[F] (1 : K))) * ((1 : E) ⊗ₜ[F] d⁻¹)
  have hsum : e₁ + e₂ = 1 := by
    dsimp [e₁, e₂]
    rw [← add_mul]
    have h12 : ((θ ⊗ₜ[F] (1 : K)) - (1 : E) ⊗ₜ[F] β) +
        ((1 : E) ⊗ₜ[F] α - (θ ⊗ₜ[F] (1 : K))) = (1 : E) ⊗ₜ[F] d := by
      calc ((θ ⊗ₜ[F] (1 : K)) - (1 : E) ⊗ₜ[F] β) +
            ((1 : E) ⊗ₜ[F] α - (θ ⊗ₜ[F] (1 : K)))
          = (1 : E) ⊗ₜ[F] α - (1 : E) ⊗ₜ[F] β := by abel
        _ = (1 : E) ⊗ₜ[F] d := (TensorProduct.tmul_sub _ _ _).symm
    rw [h12, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ hd,
      Algebra.TensorProduct.one_def]
  have hprod : e₁ * e₂ = 0 := by
    dsimp [e₁, e₂]
    rw [mul_assoc, mul_left_comm ((1 : E) ⊗ₜ[F] d⁻¹), ← mul_assoc,
      weilResBaseChange_elem_mul_eq_zero hσ θ, zero_mul]
  have he₁_sq : e₁ * e₁ = e₁ := by
    have h1 : 1 - e₂ = e₁ := (eq_sub_of_add_eq hsum).symm
    calc e₁ * e₁ = e₁ * (1 - e₂) := by rw [h1]
      _ = e₁ * 1 - e₁ * e₂ := mul_sub _ _ _
      _ = e₁ := by rw [mul_one, hprod, sub_zero]
  have he₂_sq : e₂ * e₂ = e₂ := by
    have h2 : 1 - e₁ = e₂ := (eq_sub_of_add_eq' hsum).symm
    calc e₂ * e₂ = e₂ * (1 - e₁) := by rw [h2]
      _ = e₂ * 1 - e₂ * e₁ := mul_sub _ _ _
      _ = e₂ := by rw [mul_one, mul_comm e₂ e₁, hprod, sub_zero]
  let fwd : (E ⊗[F] K) →ₐ[K] K × K := weilResBaseChangeToAlgHom σ
  let bwd : K × K →ₐ[K] (E ⊗[F] K) :=
    { toFun := fun p ↦ p.1 • e₁ + p.2 • e₂
      map_one' := by simp [hsum]
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, smul_mul_smul_comm,
          he₁_sq, he₂_sq, hprod, mul_comm e₂ e₁, smul_zero, add_zero, zero_add]
      map_zero' := by simp
      map_add' := fun p q ↦ by simp [add_smul]; abel
      commutes' := fun k ↦ by
        change k • e₁ + k • e₂ = algebraMap K (E ⊗[F] K) k
        rw [← smul_add, hsum, Algebra.smul_def, mul_one] }
  have h1 : fwd e₁ = (1, 0) := by
    ext
    · simp [fwd, e₁, weilResBaseChangeToAlgHom, d, α, β, mul_inv_cancel₀ hd]
    · simp [fwd, e₁, weilResBaseChangeToAlgHom, β]
  have h2 : fwd e₂ = (0, 1) := by
    ext
    · simp [fwd, e₂, weilResBaseChangeToAlgHom, α]
    · simp [fwd, e₂, weilResBaseChangeToAlgHom, d, α, β, mul_inv_cancel₀ hd]
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext
    rintro ⟨u, v⟩
    change fwd (u • e₁ + v • e₂) = (u, v)
    simp only [map_add, map_smul, h1, h2, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
      Prod.mk_add_mk, add_zero, zero_add]
  · apply AlgHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul e k =>
      obtain ⟨a, b, rfl⟩ :=
        Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul F E hθ e
      have hθ_eq : α • e₁ + β • e₂ = θ ⊗ₜ[F] (1 : K) := by
        have he1d : e₁ * ((1 : E) ⊗ₜ[F] d) = (θ ⊗ₜ[F] (1 : K)) - (1 : E) ⊗ₜ[F] β := by
          dsimp [e₁]
          rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_cancel₀ hd,
            ← Algebra.TensorProduct.one_def, mul_one]
        have he2d : e₂ * ((1 : E) ⊗ₜ[F] d) = (1 : E) ⊗ₜ[F] α - (θ ⊗ₜ[F] (1 : K)) := by
          dsimp [e₂]
          rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_cancel₀ hd,
            ← Algebra.TensorProduct.one_def, mul_one]
        have heq_mul : (α • e₁ + β • e₂) * ((1 : E) ⊗ₜ[F] d) =
            (θ ⊗ₜ[F] (1 : K)) * ((1 : E) ⊗ₜ[F] d) := by
          rw [add_mul, smul_mul_assoc, smul_mul_assoc, he1d, he2d]
          simp only [Algebra.smul_def, Algebra.TensorProduct.right_algebraMap_apply,
            mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [mul_comm β α]
          have hsub : (θ ⊗ₜ[F] α - (1 : E) ⊗ₜ[F] (α * β)) +
              ((1 : E) ⊗ₜ[F] (α * β) - θ ⊗ₜ[F] β) = θ ⊗ₜ[F] α - θ ⊗ₜ[F] β := by abel
          rw [hsub, ← TensorProduct.tmul_sub]
        have hunit : IsUnit ((1 : E) ⊗ₜ[F] d) :=
          ⟨⟨(1 : E) ⊗ₜ[F] d, (1 : E) ⊗ₜ[F] d⁻¹,
            by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ hd,
              ← Algebra.TensorProduct.one_def],
            by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_cancel₀ hd,
              ← Algebra.TensorProduct.one_def]⟩, rfl⟩
        exact hunit.mul_right_cancel heq_mul
      have hfwd_e : fwd ((algebraMap F E b + algebraMap F E a * θ) ⊗ₜ[F] k) =
          ((algebraMap F K b + algebraMap F K a * α) * k,
           (algebraMap F K b + algebraMap F K a * β) * k) := by
        ext <;> simp [fwd, weilResBaseChangeToAlgHom, α, β, IsScalarTower.algebraMap_apply F E K,
          add_mul, mul_assoc]
      change bwd (fwd ((algebraMap F E b + algebraMap F E a * θ) ⊗ₜ[F] k)) =
        (algebraMap F E b + algebraMap F E a * θ) ⊗ₜ[F] k
      rw [hfwd_e]
      dsimp [bwd]
      have hsc1 : ((algebraMap F K b + algebraMap F K a * α) * k) • e₁ +
          ((algebraMap F K b + algebraMap F K a * β) * k) • e₂ =
          (algebraMap F K b * k) • (e₁ + e₂) + (algebraMap F K a * k) • (α • e₁ + β • e₂) := by
        rw [smul_add, smul_add]
        simp only [add_mul, add_smul, smul_smul, mul_right_comm _ α k, mul_right_comm _ β k]
        abel_nf
      rw [hsc1, hsum, hθ_eq]
      simp only [Algebra.smul_def, Algebra.TensorProduct.right_algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [TensorProduct.add_tmul]
      have hbf : (algebraMap F E b) ⊗ₜ[F] k = (1 : E) ⊗ₜ[F] (algebraMap F K b * k) := by
        rw [← mul_one (algebraMap F E b), ← Algebra.smul_def, TensorProduct.smul_tmul,
          Algebra.smul_def]
      have haf : (algebraMap F E a * θ) ⊗ₜ[F] k = θ ⊗ₜ[F] (algebraMap F K a * k) := by
        rw [← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def]
      rw [hbf, haf]
    | add x y hx hy => simp [map_add, hx, hy]

/-- Evaluation of `weilResBaseChangeEquiv` on a pure tensor $e \otimes k$. -/
@[simp, grind =]
theorem weilResBaseChangeEquiv_tmul (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {K : Type*} [Field K]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] (e : E) (k : K) :
    weilResBaseChangeEquiv F E hσ (e ⊗ₜ[F] k) =
      (algebraMap E K e * k, algebraMap E K (σ e) * k) := by
  change (weilResBaseChangeToAlgHom σ (e ⊗ₜ[F] k)) = _
  ext <;> simp [weilResBaseChangeToAlgHom]

/-- `weilResBaseChangeEquiv` intertwines `weilResSigmaMap F E σ K` with `Prod.swap`. -/
@[simp, grind =]
theorem weilResBaseChangeEquiv_weilResSigmaMap (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {K : Type*} [Field K]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] (z : E ⊗[F] K) :
    weilResBaseChangeEquiv F E hσ (weilResSigmaMap F E σ K z) =
      (weilResBaseChangeEquiv F E hσ z).swap := by
  have hσσ : ∀ e : E, σ (σ e) = e :=
    fun e ↦ DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) e
  induction z using TensorProduct.inductionOn with
  | tmul e k => simp [hσσ]
  | add x y hx hy =>
    simp only [map_add, hx, hy, Prod.swap_add]

/-- Canonical ring isomorphism $E \otimes_F K \simeq K \times K$. -/
noncomputable def weilResBaseChangeRingEquiv (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (K : Type*) [Field K]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] :
    (E ⊗[F] K) ≃+* K × K := by
  let _ : Algebra K (E ⊗[F] K) := Algebra.TensorProduct.rightAlgebra
  exact (weilResBaseChangeEquiv F E hσ (K := K)).toRingEquiv

@[simp, grind =]
theorem weilResBaseChangeRingEquiv_tmul (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {K : Type*} [Field K]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] (e : E) (k : K) :
    weilResBaseChangeRingEquiv F E hσ K (e ⊗ₜ[F] k) =
      (algebraMap E K e * k, algebraMap E K (σ e) * k) :=
  weilResBaseChangeEquiv_tmul F E hσ e k

@[simp, grind =]
theorem weilResBaseChangeRingEquiv_weilResSigmaMap (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {K : Type*} [Field K]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] (z : E ⊗[F] K) :
    weilResBaseChangeRingEquiv F E hσ K (weilResSigmaMap F E σ K z) =
      (weilResBaseChangeRingEquiv F E hσ K z).swap :=
  weilResBaseChangeEquiv_weilResSigmaMap F E hσ z

private lemma coe_gl_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (g : GL (Fin n) R) :
    ((Matrix.GeneralLinearGroup.map f g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) =
      (g : Matrix (Fin n) (Fin n) R).map f :=
  rfl

private def glMapRingEquiv {R S : Type*} [CommRing R] [CommRing S] (n : ℕ) (e : R ≃+* S) :
    GL (Fin n) R ≃* GL (Fin n) S where
  toFun := Matrix.GeneralLinearGroup.map e.toRingHom
  invFun := Matrix.GeneralLinearGroup.map e.symm.toRingHom
  left_inv g := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    change e.symm (e (g.1 i j)) = g.1 i j
    exact e.symm_apply_apply _
  right_inv g := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    change e (e.symm (g.1 i j)) = g.1 i j
    exact e.apply_symm_apply _
  map_mul' := map_mul (Matrix.GeneralLinearGroup.map e.toRingHom)

private def glProdMulEquiv (R S : Type*) [CommRing R] [CommRing S] (n : ℕ) :
    GL (Fin n) (R × S) ≃* GL (Fin n) R × GL (Fin n) S where
  toFun g :=
    (Matrix.GeneralLinearGroup.map (RingHom.fst R S) g,
     Matrix.GeneralLinearGroup.map (RingHom.snd R S) g)
  invFun p :=
    { val := Matrix.of fun i j ↦ (p.1.1 i j, p.2.1 i j)
      inv := Matrix.of fun i j ↦
        (((p.1⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j,
         ((p.2⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i j)
      val_inv := by
        refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_
        · have h := congrFun (congrFun p.1.val_inv i) j
          simpa [Matrix.mul_apply, Matrix.one_apply, Prod.fst_sum, apply_ite Prod.fst] using h
        · have h := congrFun (congrFun p.2.val_inv i) j
          simpa [Matrix.mul_apply, Matrix.one_apply, Prod.snd_sum, apply_ite Prod.snd] using h
      inv_val := by
        refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_
        · have h := congrFun (congrFun p.1.inv_val i) j
          simpa [Matrix.mul_apply, Matrix.one_apply, Prod.fst_sum, apply_ite Prod.fst] using h
        · have h := congrFun (congrFun p.2.inv_val i) j
          simpa [Matrix.mul_apply, Matrix.one_apply, Prod.snd_sum, apply_ite Prod.snd] using h }
  left_inv g := by
    apply Units.ext; refine Matrix.ext fun i j ↦ rfl
  right_inv p :=
    Prod.ext (Units.ext (Matrix.ext fun i j ↦ rfl)) (Units.ext (Matrix.ext fun i j ↦ rfl))
  map_mul' g h := by
    simp only [map_mul, Prod.mk_mul_mk]

private lemma pinnedTheta_mapHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {σR : R →+* R} {σS : S →+* S} (hσ : ∀ x, f (σR x) = σS (f x)) (n : ℕ)
    (g : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.map f (pinnedTheta σR n g) =
      pinnedTheta σS n (Matrix.GeneralLinearGroup.map f g) := by
  apply Units.ext
  ext a b
  have hinv : (((Matrix.GeneralLinearGroup.map f g)⁻¹ : GL (Fin n) S) :
      Matrix (Fin n) (Fin n) S) =
      (((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).map f) := by
    rw [← map_inv, coe_gl_map]
  simp only [coe_gl_map, Matrix.map_apply, pinnedTheta_apply, map_mul, map_pow, map_neg, map_one,
    hσ, hinv]

private noncomputable def glWeilResEquiv {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (K : Type*) [Field K]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] (n : ℕ) :
    GL (Fin n) (E ⊗[F] K) ≃* GL (Fin n) K × GL (Fin n) K :=
  (glMapRingEquiv n (weilResBaseChangeRingEquiv F E hσ K)).trans (glProdMulEquiv K K n)

private lemma glWeilResEquiv_fst_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (K : Type*) [Field K]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] (n : ℕ) (g : GL (Fin n) (E ⊗[F] K))
    (a b : Fin n) :
    (((glWeilResEquiv hσ K n g).1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b =
      (weilResBaseChangeRingEquiv F E hσ K (g.1 a b)).1 :=
  rfl

private lemma glWeilResEquiv_snd_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (K : Type*) [Field K]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] (n : ℕ) (g : GL (Fin n) (E ⊗[F] K))
    (a b : Fin n) :
    (((glWeilResEquiv hσ K n g).2 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b =
      (weilResBaseChangeRingEquiv F E hσ K (g.1 a b)).2 :=
  rfl

private lemma glWeilResEquiv_pinnedTheta {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (K : Type*) [Field K]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] (n : ℕ) (g : GL (Fin n) (E ⊗[F] K)) :
    glWeilResEquiv hσ K n (pinnedTheta (weilResSigmaMap F E σ K) n g) =
      (pinnedTheta (RingHom.id K) n (glWeilResEquiv hσ K n g).2,
       pinnedTheta (RingHom.id K) n (glWeilResEquiv hσ K n g).1) := by
  let e : (E ⊗[F] K) ≃+* K × K := weilResBaseChangeRingEquiv F E hσ K
  let swapHom : (K × K) →+* (K × K) :=
    { toFun := Prod.swap, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hswap : ∀ x : E ⊗[F] K, e (weilResSigmaMap F E σ K x) = swapHom (e x) :=
    fun x ↦ weilResBaseChangeRingEquiv_weilResSigmaMap F E hσ x
  let B : GL (Fin n) (K × K) := Matrix.GeneralLinearGroup.map e.toRingHom g
  have hfst : (((glProdMulEquiv K K n B).1)⁻¹ : GL (Fin n) K) =
      Matrix.GeneralLinearGroup.map (RingHom.fst K K) B⁻¹ :=
    (map_inv (Matrix.GeneralLinearGroup.map (RingHom.fst K K)) B).symm
  have hsnd : (((glProdMulEquiv K K n B).2)⁻¹ : GL (Fin n) K) =
      Matrix.GeneralLinearGroup.map (RingHom.snd K K) B⁻¹ :=
    (map_inv (Matrix.GeneralLinearGroup.map (RingHom.snd K K)) B).symm
  have hθ : Matrix.GeneralLinearGroup.map e.toRingHom
      (pinnedTheta (weilResSigmaMap F E σ K) n g) = pinnedTheta swapHom n B :=
    pinnedTheta_mapHom e.toRingHom hswap n g
  have h1 : (glWeilResEquiv hσ K n g).1 = (glProdMulEquiv K K n B).1 := rfl
  have h2 : (glWeilResEquiv hσ K n g).2 = (glProdMulEquiv K K n B).2 := rfl
  refine Prod.ext (Units.ext (Matrix.ext fun a b ↦ ?_)) (Units.ext (Matrix.ext fun a b ↦ ?_))
  · have hL : (((glWeilResEquiv hσ K n (pinnedTheta (weilResSigmaMap F E σ K) n g)).1 :
          GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b =
        ((Matrix.GeneralLinearGroup.map (RingHom.fst K K)
            (pinnedTheta swapHom n B) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b := by
      rw [← hθ]; rfl
    rw [hL, h2, coe_gl_map, Matrix.map_apply, pinnedTheta_apply, pinnedTheta_apply, hsnd,
      coe_gl_map, Matrix.map_apply]
    simp [swapHom]
  · have hR : (((glWeilResEquiv hσ K n (pinnedTheta (weilResSigmaMap F E σ K) n g)).2 :
          GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b =
        ((Matrix.GeneralLinearGroup.map (RingHom.snd K K)
            (pinnedTheta swapHom n B) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b := by
      rw [← hθ]; rfl
    rw [hR, h1, coe_gl_map, Matrix.map_apply, pinnedTheta_apply, pinnedTheta_apply, hfst,
      coe_gl_map, Matrix.map_apply]
    simp [swapHom]

private lemma glWeilResEquiv_includeLeft {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (K : Type*) [Field K]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] (n : ℕ) (δ : GL (Fin n) E) :
    glWeilResEquiv hσ K n
        (Matrix.GeneralLinearGroup.map Algebra.TensorProduct.includeLeftRingHom δ) =
      (Matrix.GeneralLinearGroup.map (algebraMap E K) δ,
       Matrix.GeneralLinearGroup.map ((algebraMap E K).comp σ.toRingHom) δ) := by
  refine Prod.ext (Units.ext (Matrix.ext fun a b ↦ ?_)) (Units.ext (Matrix.ext fun a b ↦ ?_))
  · rw [glWeilResEquiv_fst_apply, coe_gl_map, Matrix.map_apply,
      Algebra.TensorProduct.includeLeftRingHom_apply, weilResBaseChangeRingEquiv_tmul, mul_one,
      coe_gl_map, Matrix.map_apply]
  · rw [glWeilResEquiv_snd_apply, coe_gl_map, Matrix.map_apply,
      Algebra.TensorProduct.includeLeftRingHom_apply, weilResBaseChangeRingEquiv_tmul,
      coe_gl_map, Matrix.map_apply, RingHom.comp_apply]
    dsimp only
    rw [mul_one]
    rfl

/-- Base change of the quasi-split unitary group:
$U_{E/F}(n)(E \otimes_F K) \simeq \mathrm{GL}_n(K)$. -/
noncomputable def quasiSplitUnitaryGroupBaseChangeEquiv (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (K : Type*) [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] (n : ℕ) :
    quasiSplitUnitaryGroup (weilResSigmaMap F E σ K) n ≃* GL (Fin n) K :=
  let θ₀ : GL (Fin n) K →* GL (Fin n) K := pinnedTheta (RingHom.id K) n
  let hθ₀_invol : Function.Involutive θ₀ := pinnedTheta_involutive (fun _ ↦ rfl) n
  let splitEquiv : GL (Fin n) (E ⊗[F] K) ≃* GL (Fin n) K × GL (Fin n) K :=
    glWeilResEquiv hσ K n
  { toFun := fun γ ↦ (splitEquiv γ.1).1
    invFun := fun g ↦ ⟨splitEquiv.symm (g, θ₀ g), by
      rw [mem_quasiSplitUnitaryGroup_iff_pinnedTheta_eq]
      apply splitEquiv.injective
      rw [glWeilResEquiv_pinnedTheta, MulEquiv.apply_symm_apply]
      exact Prod.ext (hθ₀_invol g) rfl⟩
    left_inv := fun γ ↦ by
      apply Subtype.ext
      apply splitEquiv.injective
      dsimp only
      rw [MulEquiv.apply_symm_apply]
      have hfix := (mem_quasiSplitUnitaryGroup_iff_pinnedTheta_eq _ n γ.1).mp γ.2
      have hpair := congrArg splitEquiv hfix
      rw [glWeilResEquiv_pinnedTheta] at hpair
      exact Prod.ext rfl (by simpa [splitEquiv, θ₀] using congrArg Prod.snd hpair)
    right_inv := fun g ↦ by
      simp [splitEquiv]
    map_mul' := fun γ₁ γ₂ ↦ by
      simp [splitEquiv] }

private lemma quasiSplitUnitaryGroupBaseChangeEquiv_apply {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (K : Type*) [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] (n : ℕ)
    (γ : quasiSplitUnitaryGroup (weilResSigmaMap F E σ K) n) :
    quasiSplitUnitaryGroupBaseChangeEquiv F E hσ K n γ = (glWeilResEquiv hσ K n γ.1).1 :=
  rfl

private lemma glWeilResEquiv_symm_apply_entry {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (K : Type*) [Field K]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] (n : ℕ)
    (p : GL (Fin n) K × GL (Fin n) K) (a b : Fin n) :
    (((glWeilResEquiv hσ K n).symm p : GL (Fin n) (E ⊗[F] K)) :
        Matrix (Fin n) (Fin n) (E ⊗[F] K)) a b =
      (weilResBaseChangeRingEquiv F E hσ K).symm
        ((p.1 : Matrix (Fin n) (Fin n) K) a b, (p.2 : Matrix (Fin n) (Fin n) K) a b) := by
  have hp : p = glWeilResEquiv hσ K n ((glWeilResEquiv hσ K n).symm p) :=
    (MulEquiv.apply_symm_apply _ _).symm
  have hp1 : ((p.1 : Matrix (Fin n) (Fin n) K) a b, (p.2 : Matrix (Fin n) (Fin n) K) a b) =
      weilResBaseChangeRingEquiv F E hσ K
        ((((glWeilResEquiv hσ K n).symm p : GL (Fin n) (E ⊗[F] K)) :
          Matrix (Fin n) (Fin n) (E ⊗[F] K)) a b) := by
    conv_lhs => rw [hp]
    exact Prod.ext (glWeilResEquiv_fst_apply hσ K n _ a b) (glWeilResEquiv_snd_apply hσ K n _ a b)
  exact ((Equiv.symm_apply_eq (weilResBaseChangeRingEquiv F E hσ K).toEquiv).mpr hp1).symm

private lemma quasiSplitUnitaryGroupBaseChangeEquiv_symm_val {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (K : Type*) [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] (n : ℕ)
    (g : GL (Fin n) K) :
    (((quasiSplitUnitaryGroupBaseChangeEquiv F E hσ K n).symm g :
        quasiSplitUnitaryGroup (weilResSigmaMap F E σ K) n) : GL (Fin n) (E ⊗[F] K)) =
      (glWeilResEquiv hσ K n).symm (g, pinnedTheta (RingHom.id K) n g) :=
  rfl

/-- Matrix-entry evaluation of `quasiSplitUnitaryGroupBaseChangeEquiv`. -/
@[simp, grind =]
theorem quasiSplitUnitaryGroupBaseChangeEquiv_apply_entry (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (K : Type*) [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] {n : ℕ}
    (γ : quasiSplitUnitaryGroup (weilResSigmaMap F E σ K) n) (a b : Fin n) :
    ((quasiSplitUnitaryGroupBaseChangeEquiv F E hσ K n γ : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) a b =
      (weilResBaseChangeRingEquiv F E hσ K
        (((γ : GL (Fin n) (E ⊗[F] K)) : Matrix (Fin n) (Fin n) (E ⊗[F] K)) a b)).1 := by
  rw [quasiSplitUnitaryGroupBaseChangeEquiv_apply, glWeilResEquiv_fst_apply]

/-- Matrix-entry evaluation of `(quasiSplitUnitaryGroupBaseChangeEquiv ...).symm`. -/
@[simp, grind =]
theorem quasiSplitUnitaryGroupBaseChangeEquiv_symm_apply_entry (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (K : Type*) [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] {n : ℕ}
    (g : GL (Fin n) K) (a b : Fin n) :
    ((((quasiSplitUnitaryGroupBaseChangeEquiv F E hσ K n).symm g :
        quasiSplitUnitaryGroup (weilResSigmaMap F E σ K) n) :
        GL (Fin n) (E ⊗[F] K)) : Matrix (Fin n) (Fin n) (E ⊗[F] K)) a b =
      (weilResBaseChangeRingEquiv F E hσ K).symm
        ((g : Matrix (Fin n) (Fin n) K) a b,
         (pinnedTheta (RingHom.id K) n g : Matrix (Fin n) (Fin n) K) a b) := by
  rw [quasiSplitUnitaryGroupBaseChangeEquiv_symm_val, glWeilResEquiv_symm_apply_entry]

/-- Under `quasiSplitUnitaryGroupBaseChangeEquiv`, the image of $\gamma \in U_{E/F}(n)(F)$
under $e \mapsto e \otimes 1$ maps to its base change $\gamma_K \in \mathrm{GL}_n(K)$. -/
@[simp, grind =]
theorem quasiSplitUnitaryGroupBaseChangeEquiv_includeLeft (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    {K : Type*} [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] {n : ℕ}
    (γ : GL (Fin n) E)
    (hγ : Matrix.GeneralLinearGroup.map
        (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[F] K) γ ∈
      quasiSplitUnitaryGroup (weilResSigmaMap F E σ K) n) :
    quasiSplitUnitaryGroupBaseChangeEquiv F E hσ K n
        ⟨Matrix.GeneralLinearGroup.map
          (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[F] K) γ, hγ⟩ =
      Matrix.GeneralLinearGroup.map (algebraMap E K) γ := by
  rw [quasiSplitUnitaryGroupBaseChangeEquiv_apply, glWeilResEquiv_includeLeft]

/-- Inverse of `quasiSplitUnitaryGroupBaseChangeEquiv_includeLeft`. -/
theorem quasiSplitUnitaryGroupBaseChangeEquiv_symm_includeLeft (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    {K : Type*} [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] {n : ℕ}
    (γ : GL (Fin n) E)
    (hγ : Matrix.GeneralLinearGroup.map
        (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[F] K) γ ∈
      quasiSplitUnitaryGroup (weilResSigmaMap F E σ K) n) :
    (quasiSplitUnitaryGroupBaseChangeEquiv F E hσ K n).symm
        (Matrix.GeneralLinearGroup.map (algebraMap E K) γ) =
      ⟨Matrix.GeneralLinearGroup.map
        (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[F] K) γ, hγ⟩ :=
  (Equiv.symm_apply_eq _).mpr
    (quasiSplitUnitaryGroupBaseChangeEquiv_includeLeft F E hσ γ hγ).symm

/-- Geometric-points stable $\theta$-conjugacy: $\delta_1, \delta_2 \in \mathrm{GL}_n(E)$ are
stably $\theta$-conjugate iff their images in $\mathrm{GL}_n(E \otimes_F \overline{E})$ are
$\theta$-conjugate. -/
@[expose] def IsStablyThetaConjugate (F E : Type*) [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) {n : ℕ} (δ₁ δ₂ : GL (Fin n) E) : Prop :=
  IsThetaConjugate (weilResSigmaMap F E σ (AlgebraicClosure E))
    (Matrix.GeneralLinearGroup.map
      (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[F] AlgebraicClosure E) δ₁)
    (Matrix.GeneralLinearGroup.map
      (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[F] AlgebraicClosure E) δ₂)

theorem isStablyThetaConjugate_def (F E : Type*) [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) {n : ℕ} (δ₁ δ₂ : GL (Fin n) E) :
    IsStablyThetaConjugate F E σ δ₁ δ₂ =
      IsThetaConjugate (weilResSigmaMap F E σ (AlgebraicClosure E))
        (Matrix.GeneralLinearGroup.map
          (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[F] AlgebraicClosure E) δ₁)
        (Matrix.GeneralLinearGroup.map
          (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[F] AlgebraicClosure E) δ₂) :=
  rfl

@[simp, grind =]
theorem isStablyThetaConjugate_iff (F E : Type*) [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) {n : ℕ} (δ₁ δ₂ : GL (Fin n) E) :
    IsStablyThetaConjugate F E σ δ₁ δ₂ ↔
      IsThetaConjugate (weilResSigmaMap F E σ (AlgebraicClosure E))
        (Matrix.GeneralLinearGroup.map
          (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[F] AlgebraicClosure E) δ₁)
        (Matrix.GeneralLinearGroup.map
          (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[F] AlgebraicClosure E) δ₂) :=
  Iff.rfl

theorem equivalence_isStablyThetaConjugate (F E : Type*) [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (n : ℕ) :
    Equivalence (IsStablyThetaConjugate F E σ (n := n)) where
  refl _ := isThetaConjugate_refl _ _
  symm h := isThetaConjugate_symm h
  trans h₁ h₂ := isThetaConjugate_trans h₁ h₂

/-- Rational $\theta$-conjugacy implies stable $\theta$-conjugacy. -/
theorem isThetaConjugate_implies_isStablyThetaConjugate (F E : Type*) [Field F] [Field E]
    [Algebra F E] (σ : E ≃ₐ[F] E) {n : ℕ} {δ₁ δ₂ : GL (Fin n) E}
    (h : IsThetaConjugate σ.toRingHom δ₁ δ₂) :
    IsStablyThetaConjugate F E σ δ₁ δ₂ := by
  rcases h with ⟨g, rfl⟩
  let i : E →+* E ⊗[F] AlgebraicClosure E := Algebra.TensorProduct.includeLeftRingHom
  refine ⟨Matrix.GeneralLinearGroup.map i g, ?_⟩
  have hθ : Matrix.GeneralLinearGroup.map i (pinnedTheta σ.toRingHom n g) =
      pinnedTheta (weilResSigmaMap F E σ (AlgebraicClosure E)) n
        (Matrix.GeneralLinearGroup.map i g) :=
    pinnedTheta_mapHom i (fun x ↦ by simp [i, Algebra.TensorProduct.includeLeftRingHom_apply]) n g
  rw [map_mul, map_mul, map_inv, hθ]

/-- Stable conjugacy in $U_{E/F}(n)$: two elements $\gamma_1, \gamma_2 \in U_{E/F}(n)(F)$ are
stably conjugate iff their images in $\mathrm{GL}_n(\overline{E})$ are conjugate. -/
@[expose] def IsStablyConjugateUnitary {E : Type*} [Field E] {σ : E →+* E} {n : ℕ}
    (γ₁ γ₂ : quasiSplitUnitaryGroup σ n) : Prop :=
  IsConj
    (Matrix.GeneralLinearGroup.map (algebraMap E (AlgebraicClosure E)) (γ₁ : GL (Fin n) E))
    (Matrix.GeneralLinearGroup.map (algebraMap E (AlgebraicClosure E)) (γ₂ : GL (Fin n) E))

theorem isStablyConjugateUnitary_def {E : Type*} [Field E] {σ : E →+* E} {n : ℕ}
    (γ₁ γ₂ : quasiSplitUnitaryGroup σ n) :
    IsStablyConjugateUnitary γ₁ γ₂ =
      IsConj
        (Matrix.GeneralLinearGroup.map (algebraMap E (AlgebraicClosure E)) (γ₁ : GL (Fin n) E))
        (Matrix.GeneralLinearGroup.map (algebraMap E (AlgebraicClosure E)) (γ₂ : GL (Fin n) E)) :=
  rfl

@[simp, grind =]
theorem isStablyConjugateUnitary_iff {E : Type*} [Field E] {σ : E →+* E} {n : ℕ}
    (γ₁ γ₂ : quasiSplitUnitaryGroup σ n) :
    IsStablyConjugateUnitary γ₁ γ₂ ↔
      IsConj
        (Matrix.GeneralLinearGroup.map (algebraMap E (AlgebraicClosure E)) (γ₁ : GL (Fin n) E))
        (Matrix.GeneralLinearGroup.map (algebraMap E (AlgebraicClosure E)) (γ₂ : GL (Fin n) E)) :=
  Iff.rfl

theorem equivalence_isStablyConjugateUnitary {E : Type*} [Field E] (σ : E →+* E) (n : ℕ) :
    Equivalence (IsStablyConjugateUnitary (E := E) (σ := σ) (n := n)) where
  refl _ := IsConj.refl _
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- `IsStablyConjugateUnitary` agrees with conjugacy in the base-changed unitary group
`quasiSplitUnitaryGroup (weilResSigmaMap F E σ (AlgebraicClosure E)) n`. -/
theorem isStablyConjugateUnitary_iff_isConj_baseChange (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    (γ₁ γ₂ : quasiSplitUnitaryGroup σ.toRingHom n) :
    let i : E →+* E ⊗[F] AlgebraicClosure E := Algebra.TensorProduct.includeLeftRingHom
    have hmem : ∀ γ : quasiSplitUnitaryGroup σ.toRingHom n,
        Matrix.GeneralLinearGroup.map i (γ : GL (Fin n) E) ∈
          quasiSplitUnitaryGroup (weilResSigmaMap F E σ (AlgebraicClosure E)) n := by
      intro γ
      rw [mem_quasiSplitUnitaryGroup_iff]
      have h0 := (mem_quasiSplitUnitaryGroup_iff _ _ _).mp γ.2
      have hcomp : (weilResSigmaMap F E σ (AlgebraicClosure E)).comp i = i.comp σ.toRingHom :=
        RingHom.ext fun x ↦ by simp [i, Algebra.TensorProduct.includeLeftRingHom_apply]
      have hm := congrArg (Matrix.map · i) h0
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.map_map,
        pinnedAntidiagMatrix_map] at hm
      have hlhs : ((Matrix.GeneralLinearGroup.map i (γ : GL (Fin n) E) :
            GL (Fin n) (E ⊗[F] AlgebraicClosure E)) :
            Matrix (Fin n) (Fin n) (E ⊗[F] AlgebraicClosure E)).map
            (weilResSigmaMap F E σ (AlgebraicClosure E)) =
          ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map (i.comp σ.toRingHom) := by
        rw [coe_gl_map, Matrix.map_map, ← RingHom.coe_comp, hcomp]
      rw [hlhs, coe_gl_map]
      exact hm
    IsStablyConjugateUnitary γ₁ γ₂ ↔
      IsConj
        (⟨Matrix.GeneralLinearGroup.map i (γ₁ : GL (Fin n) E), hmem γ₁⟩ :
          quasiSplitUnitaryGroup (weilResSigmaMap F E σ (AlgebraicClosure E)) n)
        ⟨Matrix.GeneralLinearGroup.map i (γ₂ : GL (Fin n) E), hmem γ₂⟩ := by
  intro i hmem
  let Φ := quasiSplitUnitaryGroupBaseChangeEquiv F E hσ (AlgebraicClosure E) n
  have h1 : Φ ⟨Matrix.GeneralLinearGroup.map i (γ₁ : GL (Fin n) E), hmem γ₁⟩ =
      Matrix.GeneralLinearGroup.map (algebraMap E (AlgebraicClosure E)) (γ₁ : GL (Fin n) E) :=
    quasiSplitUnitaryGroupBaseChangeEquiv_includeLeft F E hσ _ (hmem γ₁)
  have h2 : Φ ⟨Matrix.GeneralLinearGroup.map i (γ₂ : GL (Fin n) E), hmem γ₂⟩ =
      Matrix.GeneralLinearGroup.map (algebraMap E (AlgebraicClosure E)) (γ₂ : GL (Fin n) E) :=
    quasiSplitUnitaryGroupBaseChangeEquiv_includeLeft F E hσ _ (hmem γ₂)
  rw [isStablyConjugateUnitary_iff, ← h1, ← h2]
  exact ⟨fun hc ↦ by simpa using Φ.symm.toMonoidHom.map_isConj hc,
    fun hc ↦ Φ.toMonoidHom.map_isConj hc⟩

end WeilRestrictionBaseChange

/-! ### 2. Twisted Norm Map $N_2(\delta) = \delta \cdot \theta(\delta)$ -/

section TwistedNormCommRing

variable {E : Type*} [CommRing E]

/-- The twisted norm map $N_2(\delta) = \delta \cdot \theta(\delta)$ on $\mathrm{GL}_n(E)$. -/
@[expose] def pinnedTwistedNorm (σ : E →+* E) (n : ℕ) (δ : GL (Fin n) E) : GL (Fin n) E :=
  δ * pinnedTheta σ n δ

theorem pinnedTwistedNorm_def (σ : E →+* E) (n : ℕ) (δ : GL (Fin n) E) :
    pinnedTwistedNorm σ n δ = δ * pinnedTheta σ n δ := rfl

/-- The iterated $k$-fold twisted norm
$N_k(\delta) = \delta \theta(\delta) \cdots \theta^{k-1}(\delta)$ defined recursively by
$N_0(\delta) = 1$ and $N_{k+1}(\delta) = \delta \cdot \theta(N_k(\delta))$. -/
@[expose] def twistedNormIter (σ : E →+* E) (n : ℕ) : ℕ → GL (Fin n) E → GL (Fin n) E
  | 0, _ => 1
  | k + 1, δ => δ * pinnedTheta σ n (twistedNormIter σ n k δ)

@[simp, grind =]
theorem twistedNormIter_zero (σ : E →+* E) (n : ℕ) (δ : GL (Fin n) E) :
    twistedNormIter σ n 0 δ = 1 := rfl

@[simp, grind =]
theorem twistedNormIter_succ (σ : E →+* E) (n k : ℕ) (δ : GL (Fin n) E) :
    twistedNormIter σ n (k + 1) δ = δ * pinnedTheta σ n (twistedNormIter σ n k δ) := rfl

theorem twistedNormIter_one (σ : E →+* E) (n : ℕ) (δ : GL (Fin n) E) :
    twistedNormIter σ n 1 δ = δ := by
  simp [twistedNormIter_succ]

theorem twistedNormIter_two (σ : E →+* E) (n : ℕ) (δ : GL (Fin n) E) :
    twistedNormIter σ n 2 δ = pinnedTwistedNorm σ n δ := by
  rw [twistedNormIter_succ, twistedNormIter_one, pinnedTwistedNorm_def]

/-- Twisted conjugacy compatibility: $N_2(g \delta \theta(g)^{-1}) = g N_2(\delta) g^{-1}$
whenever $\sigma$ is involutive. -/
@[simp, grind =]
theorem twistedNorm_conj {σ : E →+* E} (hσ : Function.Involutive σ) (n : ℕ)
    (g δ : GL (Fin n) E) :
    pinnedTwistedNorm σ n (g * δ * (pinnedTheta σ n g)⁻¹) = g * pinnedTwistedNorm σ n δ * g⁻¹ := by
  rw [pinnedTwistedNorm_def, pinnedTwistedNorm_def, map_mul, map_mul, map_inv,
    pinnedTheta_involutive hσ n g]
  group

/-- The $\theta$-image of $N_2(\delta)$ is conjugate to $N_2(\delta)$:
$\theta(N_2(\delta)) = \delta^{-1} N_2(\delta) \delta$. -/
theorem pinnedTheta_twistedNorm_eq_conj {σ : E →+* E} (hσ : Function.Involutive σ) (n : ℕ)
    (δ : GL (Fin n) E) :
    pinnedTheta σ n (pinnedTwistedNorm σ n δ) = δ⁻¹ * pinnedTwistedNorm σ n δ * δ := by
  rw [pinnedTwistedNorm_def, map_mul, pinnedTheta_involutive hσ n δ]
  group

/-- Twisted conjugacy preserves the characteristic polynomial of $N_2(\delta)$. -/
theorem charpoly_twistedNorm_conj {σ : E →+* E} (hσ : Function.Involutive σ) (n : ℕ)
    (g δ : GL (Fin n) E) :
    ((pinnedTwistedNorm σ n (g * δ * (pinnedTheta σ n g)⁻¹) : GL (Fin n) E) :
        Matrix (Fin n) (Fin n) E).charpoly =
      ((pinnedTwistedNorm σ n δ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly := by
  rw [twistedNorm_conj hσ, Units.val_mul, Units.val_mul]
  calc (g.1 * (pinnedTwistedNorm σ n δ).1 *
        ((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)).charpoly
      = (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *
          (g.1 * (pinnedTwistedNorm σ n δ).1)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = ((pinnedTwistedNorm σ n δ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly := by
          rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

/-- Determinant of the twisted norm over a commutative ring:
$\det(N_2(\delta)) = \det(\delta) \cdot \sigma(\det(\delta^{-1}))$. -/
theorem det_twistedNorm_commRing (σ : E →+* E) (n : ℕ) (δ : GL (Fin n) E) :
    ((pinnedTwistedNorm σ n δ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det =
      (δ : Matrix (Fin n) (Fin n) E).det *
        σ (((δ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det) := by
  rw [pinnedTwistedNorm_def, Units.val_mul, Matrix.det_mul, det_pinnedTheta]

/-- Norm-one determinant property: $\det(N_2(\delta)) \cdot \sigma(\det(N_2(\delta))) = 1$
whenever $\sigma$ is involutive. -/
theorem det_twistedNorm_mul_sigma {σ : E →+* E} (hσ : Function.Involutive σ) (n : ℕ)
    (δ : GL (Fin n) E) :
    ((pinnedTwistedNorm σ n δ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det *
        σ (((pinnedTwistedNorm σ n δ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det) = 1 := by
  rw [det_twistedNorm_commRing, map_mul, hσ]
  have h1 : (δ : Matrix (Fin n) (Fin n) E).det *
      (((δ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det) = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  calc (δ.1.det * σ ((δ⁻¹ : GL (Fin n) E).1.det)) *
        (σ δ.1.det * ((δ⁻¹ : GL (Fin n) E).1.det))
      = (δ.1.det * ((δ⁻¹ : GL (Fin n) E).1.det)) *
          (σ ((δ⁻¹ : GL (Fin n) E).1.det) * σ δ.1.det) := by ring
    _ = 1 * σ (((δ⁻¹ : GL (Fin n) E).1.det) * δ.1.det) := by rw [h1, ← map_mul]
    _ = 1 := by
        rw [one_mul, mul_comm, h1, map_one]

end TwistedNormCommRing

section TwistedNormField

/-- Over a field, $\det(N_2(\delta)) = \det(\delta) \cdot (\sigma(\det \delta))^{-1}$. -/
@[simp, grind =]
theorem det_twistedNorm {K : Type*} [Field K] (σ : K →+* K) (n : ℕ) (δ : GL (Fin n) K) :
    ((pinnedTwistedNorm σ n δ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det =
      (δ : Matrix (Fin n) (Fin n) K).det * (σ ((δ : Matrix (Fin n) (Fin n) K).det))⁻¹ := by
  rw [det_twistedNorm_commRing]
  congr 1
  have h1 : (δ : Matrix (Fin n) (Fin n) K).det *
      (((δ⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det) = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  rw [← map_inv₀]
  congr 1
  exact eq_inv_of_mul_eq_one_right h1

/-- Geometric characterization of stable $\theta$-conjugacy: $\delta_1, \delta_2 \in
\mathrm{GL}_n(E)$ are stably $\theta$-conjugate iff $N_2(\delta_1)$ and $N_2(\delta_2)$
are conjugate in $\mathrm{GL}_n(\overline{E})$. -/
theorem isStablyThetaConjugate_iff_isConj_twistedNorm_algebraicClosure (F E : Type*) [Field F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    {n : ℕ} (δ₁ δ₂ : GL (Fin n) E) :
    IsStablyThetaConjugate F E σ δ₁ δ₂ ↔
      IsConj
        (Matrix.GeneralLinearGroup.map (algebraMap E (AlgebraicClosure E))
          (pinnedTwistedNorm σ.toRingHom n δ₁))
        (Matrix.GeneralLinearGroup.map (algebraMap E (AlgebraicClosure E))
          (pinnedTwistedNorm σ.toRingHom n δ₂)) := by
  let K := AlgebraicClosure E
  let θ₀ : GL (Fin n) K →* GL (Fin n) K := pinnedTheta (RingHom.id K) n
  have hθ₀_invol : Function.Involutive θ₀ := pinnedTheta_involutive (fun _ ↦ rfl) n
  let splitEquiv : GL (Fin n) (E ⊗[F] K) ≃* GL (Fin n) K × GL (Fin n) K :=
    glWeilResEquiv hσ K n
  have hsplit_theta : ∀ g : GL (Fin n) (E ⊗[F] K),
      splitEquiv (pinnedTheta (weilResSigmaMap F E σ K) n g) =
        (θ₀ (splitEquiv g).2, θ₀ (splitEquiv g).1) :=
    glWeilResEquiv_pinnedTheta hσ K n
  let ι : E →+* K := algebraMap E K
  let i : E →+* E ⊗[F] K := Algebra.TensorProduct.includeLeftRingHom
  let d₁ := Matrix.GeneralLinearGroup.map ι δ₁
  let d₂ := Matrix.GeneralLinearGroup.map ι δ₂
  let s₁ := Matrix.GeneralLinearGroup.map (ι.comp σ.toRingHom) δ₁
  let s₂ := Matrix.GeneralLinearGroup.map (ι.comp σ.toRingHom) δ₂
  have hsplit_incl : ∀ δ : GL (Fin n) E,
      splitEquiv (Matrix.GeneralLinearGroup.map i δ) =
        (Matrix.GeneralLinearGroup.map ι δ,
         Matrix.GeneralLinearGroup.map (ι.comp σ.toRingHom) δ) :=
    glWeilResEquiv_includeLeft hσ K n
  have hθ₀_s : ∀ δ : GL (Fin n) E,
      θ₀ (Matrix.GeneralLinearGroup.map (ι.comp σ.toRingEquiv.toRingHom) δ) =
        Matrix.GeneralLinearGroup.map ι (pinnedTheta σ.toRingEquiv.toRingHom n δ) := by
    intro δ
    apply Units.ext; refine Matrix.ext fun a b ↦ ?_
    have hinv1 : ((Matrix.GeneralLinearGroup.map (ι.comp σ.toRingEquiv.toRingHom) δ)⁻¹ :
          GL (Fin n) K) =
        Matrix.GeneralLinearGroup.map (ι.comp σ.toRingEquiv.toRingHom) δ⁻¹ :=
      (map_inv (Matrix.GeneralLinearGroup.map (ι.comp σ.toRingEquiv.toRingHom)) δ).symm
    rw [coe_gl_map, Matrix.map_apply, pinnedTheta_apply, pinnedTheta_apply, hinv1, coe_gl_map,
      Matrix.map_apply]
    simp only [RingHom.id_apply, map_mul, map_pow, map_neg, map_one, RingHom.comp_apply]
  have hN1 : Matrix.GeneralLinearGroup.map ι (pinnedTwistedNorm σ.toRingHom n δ₁) =
      d₁ * θ₀ s₁ := by
    rw [pinnedTwistedNorm_def, map_mul, hθ₀_s]
  have hN2 : Matrix.GeneralLinearGroup.map ι (pinnedTwistedNorm σ.toRingHom n δ₂) =
      d₂ * θ₀ s₂ := by
    rw [pinnedTwistedNorm_def, map_mul, hθ₀_s]
  rw [hN1, hN2, isConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    have hpair := congrArg splitEquiv hg
    rw [map_mul, map_mul, map_inv, hsplit_theta, hsplit_incl, hsplit_incl] at hpair
    obtain ⟨hL, hR⟩ := Prod.ext_iff.mp hpair
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv] at hL hR
    have hRθ := congrArg θ₀ hR
    rw [map_mul, map_mul, map_inv, hθ₀_invol] at hRθ
    refine ⟨(splitEquiv g).1, ?_⟩
    calc (splitEquiv g).1 * (d₁ * θ₀ s₁) * ((splitEquiv g).1)⁻¹
        = ((splitEquiv g).1 * d₁ * (θ₀ (splitEquiv g).2)⁻¹) *
            (θ₀ (splitEquiv g).2 * θ₀ s₁ * ((splitEquiv g).1)⁻¹) := by
          group
      _ = d₂ * θ₀ s₂ := by
          rw [hL, hRθ]
  · rintro ⟨g₁, hg₁⟩
    let g₂ : GL (Fin n) K := θ₀ (d₂⁻¹ * g₁ * d₁)
    refine ⟨splitEquiv.symm (g₁, g₂), ?_⟩
    apply splitEquiv.injective
    rw [map_mul, map_mul, map_inv, hsplit_theta, MulEquiv.apply_symm_apply, hsplit_incl,
      hsplit_incl]
    have hθg₂ : θ₀ g₂ = d₂⁻¹ * g₁ * d₁ := hθ₀_invol _
    ext1
    · simp only [Prod.fst_mul, Prod.fst_inv]
      rw [hθg₂]; dsimp only [d₁, d₂]; group
    · simp only [Prod.snd_mul, Prod.snd_inv]
      apply hθ₀_invol.injective
      rw [map_mul, map_mul, map_inv, hθg₂, hθ₀_invol]
      calc d₂⁻¹ * g₁ * d₁ * θ₀ s₁ * g₁⁻¹
          = d₂⁻¹ * (g₁ * (d₁ * θ₀ s₁) * g₁⁻¹) := by group
        _ = d₂⁻¹ * (d₂ * θ₀ s₂) := by rw [hg₁]
        _ = θ₀ s₂ := by group

end TwistedNormField

/-! ### 3. Inverse Characteristic Polynomial and $\sigma$-Self-Reciprocity -/

section SelfReciprocity

private lemma coeff_zero_charpoly {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M.charpoly.coeff 0 = (-1 : R) ^ n * M.det := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly]
  have hsub : Matrix.scalar (Fin n) (0 : R) - M = (-1 : R) • M := by
    ext i j; simp
  rw [hsub, Matrix.det_smul, Fintype.card_fin]

/-- Characteristic polynomial of the inverse of a matrix $g \in \mathrm{GL}_n(R)$:
$P_g(0) \cdot P_{g^{-1}}(X) = P_g^{\mathrm{rev}}(X)$ over any commutative ring $R$. -/
theorem charpoly_inv_mul_coeff_zero {R : Type*} [CommRing R] {n : ℕ} (g : GL (Fin n) R) :
    C (g.1.charpoly.coeff 0) * ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).charpoly =
      g.1.charpoly.reverse := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · exact Subsingleton.elim _ _
  let L := LaurentPolynomial R
  let C_L : R →+* L := LaurentPolynomial.C
  let invToL : R[X] →+* L := LaurentPolynomial.invert.toRingHom.comp Polynomial.toLaurent
  have hrev_det : Polynomial.toLaurent g.1.charpoly.reverse =
      ((1 : Matrix (Fin n) (Fin n) L) - (LaurentPolynomial.T 1 : L) • g.1.map C_L).det := by
    rw [LaurentPolynomial.toLaurent_reverse, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hinv_mat : LaurentPolynomial.invert (Polynomial.toLaurent g.1.charpoly) =
        (Matrix.scalar (Fin n) (LaurentPolynomial.T (-1) : L) - g.1.map C_L).det := by
      change invToL (Matrix.charmatrix g.1).det = _
      rw [RingHom.map_det]
      congr 1; refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply_eq,
          Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, map_sub]
        simp [invToL, C_L, LaurentPolynomial.invert_T]
      · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply_ne _ _ _ hij,
          Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, zero_sub, map_neg]
        simp [invToL, C_L]
    rw [hinv_mat]
    have hdetT : (LaurentPolynomial.T 1 : L) ^ n =
        (Matrix.scalar (Fin n) (LaurentPolynomial.T 1 : L)).det := by
      change _ = (Matrix.diagonal fun _ : Fin n ↦ (LaurentPolynomial.T 1 : L)).det
      rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_fin]
    have hTpow : ∀ m : ℕ, (LaurentPolynomial.T (m : ℤ) : L) = (LaurentPolynomial.T 1 : L) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [Nat.cast_succ, LaurentPolynomial.T_add, ihk, pow_succ]
    rw [hTpow n, hdetT, ← Matrix.det_mul]
    congr 1; refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single j
      (fun k _ hk ↦ by simp [Matrix.scalar_apply, hk])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.sub_apply,
        Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, sub_mul]
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
      ring
    · simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ hij,
        Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
        sub_mul, zero_mul]
      ring
  let gi : Matrix (Fin n) (Fin n) R := ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)
  have hchar_inv : Matrix.charmatrix gi * g.1.map C = -(1 - (X : R[X]) • g.1.map C) := by
    have hsm : Matrix.scalar (Fin n) (X : R[X]) * g.1.map C = (X : R[X]) • g.1.map C := by
      ext i j; simp [Matrix.scalar, Matrix.diagonal_mul]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.sub_mul,
      hsm, ← Matrix.map_mul]
    have hmul1' : gi * g.1 = 1 := by
      change ((g⁻¹ : GL (Fin n) R) * g : GL (Fin n) R).1 = (1 : GL (Fin n) R).1
      rw [inv_mul_cancel]
    rw [hmul1', Matrix.map_one C (map_zero C) (map_one C)]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
        Matrix.one_apply_eq]; ring
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
        Matrix.one_apply_ne hij]; ring
  have hdet_inv : C (g.1.det) * gi.charpoly =
      (-1 : R[X]) ^ n * (1 - (X : R[X]) • g.1.map C).det := by
    calc C (g.1.det) * gi.charpoly
        = gi.charpoly * C (g.1.det) := mul_comm _ _
      _ = (Matrix.charmatrix gi).det * (g.1.map C).det := by
          rw [Matrix.charpoly, ← RingHom.mapMatrix_apply, RingHom.map_det]
      _ = (Matrix.charmatrix gi * g.1.map C).det := (Matrix.det_mul _ _).symm
      _ = (-(1 - (X : R[X]) • g.1.map C)).det := by rw [hchar_inv]
      _ = (-1 : R[X]) ^ n * (1 - (X : R[X]) • g.1.map C).det := by
          rw [← neg_one_smul R[X] _, Matrix.det_smul, Fintype.card_fin]
  apply Polynomial.toLaurent_injective
  have hCneg : Polynomial.toLaurent (C ((-1 : R) ^ n)) = C_L ((-1 : R) ^ n) := by simp [C_L]
  have hXneg : Polynomial.toLaurent ((-1 : R[X]) ^ n) = C_L ((-1 : R) ^ n) := by
    rw [map_pow, map_neg, map_one, ← map_one C_L, ← map_neg, ← map_pow]
  have hmap : Polynomial.toLaurent (1 - (X : R[X]) • g.1.map C).det =
      ((1 : Matrix (Fin n) (Fin n) L) - (LaurentPolynomial.T 1 : L) • g.1.map C_L).det := by
    rw [RingHom.map_det]
    congr 1; refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [C_L, Polynomial.toLaurent_X]
    · simp [C_L, hij]
  rw [show C (g.1.charpoly.coeff 0) = C ((-1 : R) ^ n) * C (g.1.det) by
    rw [coeff_zero_charpoly, map_mul], mul_assoc, hdet_inv, map_mul, map_mul,
    hCneg, hXneg, ← mul_assoc, ← map_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, map_one, one_mul, hrev_det, hmap]

/-- Characteristic polynomial of $\theta(g)$ equals the $\sigma$-image of the characteristic
polynomial of $g^{-1}$: $P_{\theta(g)} = \sigma(P_{g^{-1}})$. -/
@[simp, grind =]
theorem charpoly_pinnedTheta {R : Type*} [CommRing R] (σ : R →+* R) (n : ℕ) (g : GL (Fin n) R) :
    (pinnedTheta σ n g : Matrix (Fin n) (Fin n) R).charpoly =
      (((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).charpoly).map σ := by
  have h1 : (pinnedTheta σ n g : Matrix (Fin n) (Fin n) R) =
      (pinnedAntidiagGL R n : Matrix (Fin n) (Fin n) R) *
        ((((BruhatTits.sigmaTransposeGL σ g)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
        (((pinnedAntidiagGL R n)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) := by
    simp only [pinnedTheta_def, Units.val_mul, Matrix.mul_assoc]
  have hconj : (pinnedTheta σ n g : Matrix (Fin n) (Fin n) R).charpoly =
      (((BruhatTits.sigmaTransposeGL σ g)⁻¹ : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R).charpoly := by
    rw [h1, Matrix.charpoly_mul_comm, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.mul_one]
  rw [hconj]
  have hinv : (((BruhatTits.sigmaTransposeGL σ g)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).map σ)ᵀ := by
    rw [← BruhatTits.sigmaTransposeGL_inv, BruhatTits.coe_sigmaTransposeGL]
  rw [hinv, Matrix.charpoly_transpose, Matrix.charpoly_map]

/-- A degree-$n$ monic polynomial $P \in E[X]$ with $P(0) \ne 0$ is **$\sigma$-self-reciprocal**
when $P^{\mathrm{rev}} = P(0) \cdot \sigma(P)$ (equivalently
$P(T) = P(0) T^n \sigma(P)(T^{-1}) = \sigma(P(0))^{-1} T^n \sigma(P)(T^{-1})$). -/
@[expose] def IsSigmaSelfReciprocal {E : Type*} [CommRing E] (σ : E →+* E) (n : ℕ)
    (P : E[X]) : Prop :=
  P.Monic ∧ P.natDegree = n ∧ P.coeff 0 ≠ 0 ∧ P.reverse = C (P.coeff 0) * P.map σ

theorem isSigmaSelfReciprocal_def {E : Type*} [CommRing E] (σ : E →+* E) (n : ℕ)
    (P : E[X]) :
    IsSigmaSelfReciprocal σ n P =
      (P.Monic ∧ P.natDegree = n ∧ P.coeff 0 ≠ 0 ∧ P.reverse = C (P.coeff 0) * P.map σ) :=
  rfl

@[simp, grind =]
theorem isSigmaSelfReciprocal_iff {E : Type*} [CommRing E] (σ : E →+* E) (n : ℕ)
    (P : E[X]) :
    IsSigmaSelfReciprocal σ n P ↔
      P.Monic ∧ P.natDegree = n ∧ P.coeff 0 ≠ 0 ∧ P.reverse = C (P.coeff 0) * P.map σ :=
  Iff.rfl

/-- Equivalent $T^{-1}$-evaluation identity for a $\sigma$-self-reciprocal polynomial over a field:
$P(t) = t^n P(0) (\sigma(P))(t^{-1})$ for all $t \ne 0$. -/
theorem IsSigmaSelfReciprocal.eval_eq_pow_mul_eval_inv {E : Type*} [Field E] {σ : E →+* E}
    {n : ℕ} {P : E[X]} (hP : IsSigmaSelfReciprocal σ n P) {t : E} (ht : t ≠ 0) :
    P.eval t = t ^ n * P.coeff 0 * (P.map σ).eval t⁻¹ := by
  have hrev : (P.reverse).eval t⁻¹ * t ^ P.natDegree = P.eval t :=
    Polynomial.eval₂_inv_reverse_mul_pow P (RingHom.id E) ht
  rw [hP.2.1, hP.2.2.2, Polynomial.eval_mul, Polynomial.eval_C] at hrev
  calc P.eval t = (P.coeff 0 * (P.map σ).eval t⁻¹) * t ^ n := hrev.symm
    _ = t ^ n * P.coeff 0 * (P.map σ).eval t⁻¹ := by ring

/-- Constant-term norm-one identity for $\sigma$-self-reciprocal polynomials:
$P(0) \sigma(P(0)) = 1$, hence $P(0) = \sigma(P(0))^{-1}$ and
$P(t) = t^n \sigma(P(0))^{-1} (\sigma(P))(t^{-1})$. -/
theorem IsSigmaSelfReciprocal.coeff_zero_mul_sigma {E : Type*} [CommRing E] {σ : E →+* E}
    {n : ℕ} {P : E[X]} (hP : IsSigmaSelfReciprocal σ n P) :
    P.coeff 0 * σ (P.coeff 0) = 1 := by
  have h0 := congrArg (fun q : E[X] ↦ q.coeff 0) hP.2.2.2
  rw [Polynomial.coeff_zero_reverse, hP.1.leadingCoeff, Polynomial.mul_coeff_zero,
    Polynomial.coeff_C_zero, Polynomial.coeff_map] at h0
  exact h0.symm

private lemma gl_det_ne_zero {E : Type*} [Field E] {n : ℕ} (g : GL (Fin n) E) :
    (g : Matrix (Fin n) (Fin n) E).det ≠ 0 := by
  intro h0
  have h1 : g.1.det * ((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  rw [h0, zero_mul] at h1
  exact one_ne_zero h1.symm

/-- Every $\gamma \in U_{E/F}(n)(F)$ has a $\sigma$-self-reciprocal characteristic polynomial. -/
theorem charpoly_isSigmaSelfReciprocal_of_mem_quasiSplitUnitaryGroup {E : Type*} [Field E]
    {σ : E →+* E} {n : ℕ} {γ : GL (Fin n) E} (hγ : γ ∈ quasiSplitUnitaryGroup σ n) :
    IsSigmaSelfReciprocal σ n (γ : Matrix (Fin n) (Fin n) E).charpoly := by
  refine ⟨Matrix.charpoly_monic γ.1, by simp, ?_, ?_⟩
  · rw [coeff_zero_charpoly]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) (gl_det_ne_zero γ)
  · have hθ_inv : pinnedTheta σ n γ⁻¹ = γ⁻¹ := by
      rw [map_inv, (mem_quasiSplitUnitaryGroup_iff_pinnedTheta_eq σ n γ).mp hγ]
    have hPinv : (((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly) =
        (γ.1.charpoly).map σ := by
      have hch := charpoly_pinnedTheta σ n γ⁻¹
      rwa [hθ_inv, inv_inv] at hch
    rw [← hPinv, charpoly_inv_mul_coeff_zero γ]

/-- Every norm $N_2(\delta) = \delta \cdot \theta(\delta)$ (for $\sigma$ involutive) has a
$\sigma$-self-reciprocal characteristic polynomial. -/
theorem charpoly_twistedNorm_isSigmaSelfReciprocal {E : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {n : ℕ} (δ : GL (Fin n) E) :
    IsSigmaSelfReciprocal σ n
      ((pinnedTwistedNorm σ n δ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly := by
  let g := pinnedTwistedNorm σ n δ
  refine ⟨Matrix.charpoly_monic g.1, by simp, ?_, ?_⟩
  · rw [coeff_zero_charpoly]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) (gl_det_ne_zero g)
  · have hθ_inv : pinnedTheta σ n g⁻¹ = δ⁻¹ * g⁻¹ * δ := by
      rw [map_inv]
      dsimp only [g]
      rw [pinnedTheta_twistedNorm_eq_conj hσ n δ, _root_.mul_inv_rev,
        _root_.mul_inv_rev, inv_inv]
      group
    have hPinv : (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly) =
        (g.1.charpoly).map σ := by
      have hch := charpoly_pinnedTheta σ n g⁻¹
      rw [inv_inv] at hch
      rw [← hch, hθ_inv, Units.val_mul, Units.val_mul, Matrix.mul_assoc,
        Matrix.charpoly_mul_comm, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.mul_one]
    rw [← hPinv, charpoly_inv_mul_coeff_zero g]

/-- The product of two $\sigma$-self-reciprocal polynomials is $\sigma$-self-reciprocal. -/
theorem IsSigmaSelfReciprocal.mul {E : Type*} [Field E] {σ : E →+* E} {n₁ n₂ : ℕ}
    {P₁ P₂ : E[X]} (h₁ : IsSigmaSelfReciprocal σ n₁ P₁)
    (h₂ : IsSigmaSelfReciprocal σ n₂ P₂) :
    IsSigmaSelfReciprocal σ (n₁ + n₂) (P₁ * P₂) := by
  refine ⟨h₁.1.mul h₂.1, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_mul h₁.1.ne_zero h₂.1.ne_zero, h₁.2.1, h₂.2.1]
  · rw [Polynomial.mul_coeff_zero]
    exact mul_ne_zero h₁.2.2.1 h₂.2.2.1
  · rw [Polynomial.reverse_mul_of_domain, h₁.2.2.2, h₂.2.2.2, Polynomial.map_mul,
      Polynomial.mul_coeff_zero, map_mul]
    ring

end SelfReciprocity

end UnitaryEndoscopy
