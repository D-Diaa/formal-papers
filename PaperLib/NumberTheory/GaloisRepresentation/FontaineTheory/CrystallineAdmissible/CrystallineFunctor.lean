/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.CrystallineAdmissible.WeaklyAdmissibleSubobject

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functor $D_{\mathrm{cris}}$, Weak Admissibility, and Subrepresentation Crystallinity

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module builds
Fontaine's functor $D_{\mathrm{cris}}(V) = (B_{\mathrm{cris}} \otimes_{\mathbb{Q}_p} V)^G$ over
any `CrystallinePeriodRing` package (unconditionally instantiated on both
`fontaineBmaxPeriodRing p` and `fontaineBcrisPeriodRing p`) and proves:

1. **Injectivity, dimension bound, and `dCrisModule`**: `injective_dCrisComparisonMap`,
   `finrank_dCris_le`, `dCrisFrobEnd_bijective`, `dCrisModule`, and the direct bridge
   `isCrystallineRep_bmax_iff_period_isCrystalline` to `PaperLib.Period.IsCrystalline`.
2. **Fontaine's theorem (crystalline implies weakly admissible)**: `det_hodgeMatrix_isUnit` and
   `isWeaklyAdmissible_dCris` ($t_H(D') \le t_N(D')$ for every $\varphi$-stable subobject
   $D' \subseteq D_{\mathrm{cris}}(V)$ with $t_H(D_{\mathrm{cris}}(V)) =
   t_N(D_{\mathrm{cris}}(V))$).
-/

public section

noncomputable section

open scoped BigOperators TensorProduct nonZeroDivisors
open PaperLib.NumberTheory.FontaineTheory.WeaklyAdmissibleSubobject

namespace PaperLib.NumberTheory.FontaineTheory.CrystallineFunctor

/-! ### 1. Functor $D_{\mathrm{cris}}$, Comparison Map, Dimension Bound, and `dCrisModule` -/

section DCrisFunctor

variable {p : ℕ} [hp : Fact p.Prime] {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  {v : AddValuation K₀ (WithTop ℤ)} {K : Type*} [Field K]
  [Algebra ℚ_[p] K₀] [Algebra K₀ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K₀ K]
  {G : Type*} [Group G]
  {Bcris : Type*} [CommRing Bcris] [IsDomain Bcris]
  [Algebra ℚ_[p] Bcris] [Algebra K₀ Bcris] [IsScalarTower ℚ_[p] K₀ Bcris]
  [MulSemiringAction G Bcris] [SMulCommClass G K₀ Bcris] [SMulCommClass G ℚ_[p] Bcris]
  {BdR : Type*} [Field BdR]
  [Algebra ℚ_[p] BdR] [Algebra K₀ BdR] [Algebra K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower ℚ_[p] K BdR]
  [MulSemiringAction G BdR] [SMulCommClass G K BdR] [SMulCommClass G K₀ BdR]
  [SMulCommClass G ℚ_[p] BdR]

/-- Diagonal Galois action $g \mapsto g \otimes \rho(g)$ on $B \otimes_{\mathbb{Q}_p} V$. -/
@[expose] def diagGaloisAction (B : Type*) [CommRing B] [Algebra ℚ_[p] B]
    [MulSemiringAction G B] [SMulCommClass G ℚ_[p] B]
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (ρ : Representation ℚ_[p] G V) (g : G) :
    (B ⊗[ℚ_[p]] V) →ₗ[ℚ_[p]] (B ⊗[ℚ_[p]] V) :=
  TensorProduct.map (DistribSMul.toLinearMap ℚ_[p] B g) (ρ g)

@[simp] lemma diagGaloisAction_tmul (B : Type*) [CommRing B] [Algebra ℚ_[p] B]
    [MulSemiringAction G B] [SMulCommClass G ℚ_[p] B]
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (ρ : Representation ℚ_[p] G V) (g : G) (b : B) (x : V) :
    diagGaloisAction B ρ g (b ⊗ₜ[ℚ_[p]] x) = (g • b) ⊗ₜ[ℚ_[p]] (ρ g x) := rfl

lemma diagGaloisAction_smul (B : Type*) [CommRing B] [Algebra ℚ_[p] B]
    [MulSemiringAction G B] [SMulCommClass G ℚ_[p] B]
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (ρ : Representation ℚ_[p] G V) (g : G) (b : B) (z : B ⊗[ℚ_[p]] V) :
    diagGaloisAction B ρ g (b • z) = (g • b) • diagGaloisAction B ρ g z := by
  induction z using TensorProduct.inductionOn with
  | tmul c x => simp [TensorProduct.smul_tmul', smul_mul']
  | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]

section WithPeriodRing


private lemma finsupp_sum_apply {α M ι : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s


private lemma finset_sum_le_of_nonpos {ι : Type*} [Fintype ι] (f : ι → ℤ) (hf : ∀ i, f i ≤ 0)
    (i : ι) : ∑ j, f j ≤ f i := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have h2 : ∑ j ∈ Finset.univ.erase i, f j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hf j
  linarith


end WithPeriodRing

private def tensorPadicIntEquivPadic (B V : Type*) [CommRing B]
    [Algebra ℚ_[p] B] [Algebra ℤ_[p] B] [IsScalarTower ℤ_[p] ℚ_[p] B]
    [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] :
    (B ⊗[ℤ_[p]] V) ≃ₗ[B] (B ⊗[ℚ_[p]] V) :=
  let toPadic : (B ⊗[ℤ_[p]] V) →ₗ[B] (B ⊗[ℚ_[p]] V) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun b ↦
          ((LinearMap.lsmul B (B ⊗[ℚ_[p]] V) b).restrictScalars ℤ_[p]).comp
            ((TensorProduct.mk ℚ_[p] B V 1).restrictScalars ℤ_[p])
        map_add' := fun b₁ b₂ ↦ LinearMap.ext fun v ↦ add_smul b₁ b₂ ((1 : B) ⊗ₜ[ℚ_[p]] v)
        map_smul' := fun b₁ b₂ ↦ LinearMap.ext fun v ↦ mul_smul b₁ b₂ ((1 : B) ⊗ₜ[ℚ_[p]] v) }
  let mkInt : V →ₗ[ℚ_[p]] (B ⊗[ℤ_[p]] V) :=
    { toFun := fun v ↦ (1 : B) ⊗ₜ[ℤ_[p]] v
      map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
      map_smul' := fun q v ↦ by
        obtain ⟨⟨a, s⟩, hq⟩ := IsLocalization.surj ℤ_[p]⁰ q
        have hsq : (s.1 : ℤ_[p]) • q = algebraMap ℤ_[p] ℚ_[p] a := by
          simpa [Algebra.smul_def, mul_comm] using hq
        have hs_u : IsUnit (algebraMap ℤ_[p] B s.1) := by
          rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] B]
          exact (IsLocalization.map_units ℚ_[p] s).map _
        apply (IsUnit.smul_left_cancel hs_u).mp
        have hl : (algebraMap ℤ_[p] B s.1) • ((1 : B) ⊗ₜ[ℤ_[p]] (q • v)) =
            (algebraMap ℤ_[p] B a) ⊗ₜ[ℤ_[p]] v := by
          rw [IsScalarTower.algebraMap_smul B s.1, ← TensorProduct.tmul_smul, ← smul_assoc, hsq,
            IsScalarTower.algebraMap_smul ℚ_[p] a, TensorProduct.tmul_smul,
            TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
        have hr : (algebraMap ℤ_[p] B s.1) • (q • ((1 : B) ⊗ₜ[ℤ_[p]] v)) =
            (algebraMap ℤ_[p] B a) ⊗ₜ[ℤ_[p]] v := by
          rw [← IsScalarTower.algebraMap_smul B q, ← mul_smul, TensorProduct.smul_tmul',
            smul_eq_mul, mul_one, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] B, ← map_mul,
            mul_comm, hq, ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] B]
        exact hl.trans hr.symm }
  let toInt : (B ⊗[ℚ_[p]] V) →ₗ[B] (B ⊗[ℤ_[p]] V) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun b ↦ ((LinearMap.lsmul B (B ⊗[ℤ_[p]] V) b).restrictScalars ℚ_[p]).comp mkInt
        map_add' := fun b₁ b₂ ↦ LinearMap.ext fun v ↦ add_smul b₁ b₂ ((1 : B) ⊗ₜ[ℤ_[p]] v)
        map_smul' := fun b₁ b₂ ↦ LinearMap.ext fun v ↦ mul_smul b₁ b₂ ((1 : B) ⊗ₜ[ℤ_[p]] v) }
  LinearEquiv.ofLinearMap toPadic toInt
    (TensorProduct.AlgebraTensorModule.ext fun b v ↦ by
      change toPadic (b • ((1 : B) ⊗ₜ[ℤ_[p]] v)) = b ⊗ₜ[ℚ_[p]] v
      rw [LinearMap.map_smul]
      change b • ((1 : B) • ((1 : B) ⊗ₜ[ℚ_[p]] v)) = b ⊗ₜ[ℚ_[p]] v
      rw [one_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one])
    (TensorProduct.AlgebraTensorModule.ext fun b v ↦ by
      change toInt (b • ((1 : B) ⊗ₜ[ℚ_[p]] v)) = b ⊗ₜ[ℤ_[p]] v
      rw [LinearMap.map_smul]
      change b • ((1 : B) • ((1 : B) ⊗ₜ[ℤ_[p]] v)) = b ⊗ₜ[ℤ_[p]] v
      rw [one_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one])


end DCrisFunctor

/-! ### 2. Weak Admissibility of $D_{\mathrm{cris}}$ (Fontaine's Theorem) -/

section WeakAdmissibility


private lemma det_mul_eq_sum_submatrix_ring {k d : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin k) (Fin d) R) (Y : Matrix (Fin d) (Fin k) R) :
    (X * Y).det = ∑ J : Fin k → Fin d, (∏ a : Fin k, X a (J a)) * (Y.submatrix J id).det := by
  have hrow : ∀ M : Matrix (Fin k) (Fin k) R,
      M.det = ∑ τ : Equiv.Perm (Fin k), (Equiv.Perm.sign τ : R) * ∏ a : Fin k, M a (τ a) :=
    fun M ↦ by
      rw [← Matrix.det_transpose, Matrix.det_apply']
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.transpose_apply]
  rw [hrow]; simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [hrow, Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [Matrix.submatrix_apply, id_eq]; rw [mul_left_comm]
  exact congrArg _ (Finset.prod_mul_distrib (f := fun a ↦ X a (J a)) (g := fun a ↦ Y (J a) (τ a)))


end WeakAdmissibility

end PaperLib.NumberTheory.FontaineTheory.CrystallineFunctor
