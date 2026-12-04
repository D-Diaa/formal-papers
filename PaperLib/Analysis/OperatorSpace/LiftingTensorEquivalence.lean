/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.ChoiEffrosLifting
public import PaperLib.Analysis.OperatorSpace.BilateralShift
public import PaperLib.Analysis.OperatorSpace.OperatorSystemLifting
public import PaperLib.Analysis.OperatorSpace.OperatorSystemTensor
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.DualSystemRealization
import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.KirchbergFreeTensor
import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.MaxTensorCommuting
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Operator-System Lifting Property and Tensor-Product Equivalence on $\mathcal{B}(\ell^2)$

This module establishes, entirely under standard Lean axioms, the finite-dimensional
lifting-property tensor-product characterization of Kavruk, Paulsen, Todorov, and Tomforde
(2013, Theorem 8.6): a finite-dimensional operator system $S$ in a nontrivial unital
$C^*$-algebra has the lifting property if and only if
$S \otimes_{\min} \mathcal{B}(\ell^2(\mathbb{N})) =
S \otimes_{\max} \mathcal{B}(\ell^2(\mathbb{N}))$.

## Main declarations

- **Base-case witness and hypothesis-sharpness counterexamples**:
  - `Submodule.top_complex_hasLiftingProperty_and_isMinMaxTensorEq_ell2`: $\mathbb{C}$ satisfies
    both the lifting property and $S \otimes_{\min} \mathcal{B}(\ell^2) =
    S \otimes_{\max} \mathcal{B}(\ell^2)$.
  - `Submodule.isOMAX_lInfModC0_not_hasLiftingProperty_sharpness`: the non-separable commutative
    unital $C^*$-algebra $\ell^\infty(\mathbb{N}) / c_0(\mathbb{N})$ satisfies
    $S \otimes_{\min} \mathcal{B}(\ell^2) = S \otimes_{\max} \mathcal{B}(\ell^2)$ yet fails
    `Submodule.HasLiftingProperty`, proving sharpness of `[FiniteDimensional ℂ S]`.
  - `Submodule.cstarMatrix_fin_zero_isMinMaxTensorEq_and_not_hasLiftingProperty`: the trivial
    $0 \times 0$ matrix $C^*$-algebra satisfies `Submodule.IsMinMaxTensorEq` with
    $\mathcal{B}(\ell^2)$ yet fails `Submodule.HasLiftingProperty`, proving sharpness of
    `[Nontrivial A]`.
- **Kavruk–Paulsen–Todorov–Tomforde Lifting–Tensor Equivalence (proved under standard Lean
  axioms)**:
  - `Submodule.isMinMaxTensorEq_ell2_of_hasLiftingProperty` (forward direction via commuting-range
    characterization of the maximal cone, free-group $C^*$-algebra surjection, lifting property,
    and Kirchberg's theorem for $C^*(\mathbb{F}_m) \otimes \mathcal{B}(\ell^2)$).
  - `Submodule.hasLiftingProperty_of_isMinMaxTensorEq_ell2` (backward direction via concrete dual
    operator-system realization on $\mathcal{B}(\ell^2)$, approximate CP lifting, continuous
    functional-calculus UCP renormalization, and finite-dimensional point-norm compactness).
  - `Submodule.kavruk_lifting_iff_isMinMaxTensorEq` (Kavruk, Paulsen, Todorov, and Tomforde
    2013, *Adv. Math.* 235, 321–360, Theorem 8.6).
  - `Submodule.hasLiftingProperty_of_isCStarNuclear_of_finiteDimensional`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder TensorProduct

namespace Submodule

/-! ### Section 1: Base-Case Witness and Sharpness Counterexamples -/

section BaseAndSharpness

/-- **Base-case witness (standard Lean axioms):** the one-dimensional complex operator system
`⊤ : Submodule ℂ ℂ` satisfies both `HasLiftingProperty` (at every target universe `v`) and
`IsMinMaxTensorEq` with $\mathcal{B}(\ell^2(\mathbb{N}))$. -/
theorem top_complex_hasLiftingProperty_and_isMinMaxTensorEq_ell2.{v} :
    (⊤ : Submodule ℂ ℂ).HasLiftingProperty.{0, v} PaperLib.Submodule.isOperatorSystem_top ∧
      (⊤ : Submodule ℂ ℂ).IsMinMaxTensorEq PaperLib.Submodule.isOperatorSystem_top
        (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2) := by
  have : CStarAlgebra.IsNuclearCStarAlgebra ℂ := CStarAlgebra.isNuclearCStarAlgebra_of_comm
  exact ⟨hasLiftingProperty_top_complex.{v},
    isCStarNuclear_top_of_isNuclearCStarAlgebra.{0, 0}
      (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2)⟩

/-- **Finite-dimensionality sharpness (standard Lean axioms):** the infinite-dimensional
commutative unital $C^*$-algebra $\ell^\infty(\mathbb{N}) / c_0(\mathbb{N})$
(`CStarAlgebra.LInfModC0`) is nuclear — hence satisfies $S \otimes_{\min} \mathcal{B}(\ell^2) =
S \otimes_{\max} \mathcal{B}(\ell^2)$ — yet fails `Submodule.HasLiftingProperty`. Thus
`[FiniteDimensional ℂ S]` cannot be omitted from Kavruk–Paulsen–Todorov–Tomforde
Theorem 8.6. -/
theorem isOMAX_lInfModC0_not_hasLiftingProperty_sharpness :
    (⊤ : Submodule ℂ CStarAlgebra.LInfModC0).IsMinMaxTensorEq
        PaperLib.Submodule.isOperatorSystem_top (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2) ∧
      ¬ (⊤ : Submodule ℂ CStarAlgebra.LInfModC0).HasLiftingProperty.{0, 0}
        PaperLib.Submodule.isOperatorSystem_top := by
  have h := CStarAlgebra.isOMAX_lInfModC0_and_not_hasLiftingProperty
  exact ⟨(@isCStarNuclear_top_of_isNuclearCStarAlgebra.{0, 0} CStarAlgebra.LInfModC0 _ _ _ h.2.1)
      (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2),
    h.2.2⟩

/-- **Nontriviality sharpness (standard Lean axioms):** the zero-dimensional $C^*$-algebra
$M_0(\mathbb{C})$ (`CStarMatrix (Fin 0) (Fin 0) ℂ`) trivially satisfies `IsMinMaxTensorEq` with
$\mathcal{B}(\ell^2)$, yet fails `Submodule.HasLiftingProperty` (since the zero map into the
trivial quotient $\mathbb{C} / \mathbb{C}$ cannot lift to a unital map into $\mathbb{C}$). Thus
`[Nontrivial A]` is strictly sharp. -/
theorem cstarMatrix_fin_zero_isMinMaxTensorEq_and_not_hasLiftingProperty :
    (⊤ : Submodule ℂ (CStarMatrix (Fin 0) (Fin 0) ℂ)).IsMinMaxTensorEq
        PaperLib.Submodule.isOperatorSystem_top (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2) ∧
      ¬ (⊤ : Submodule ℂ (CStarMatrix (Fin 0) (Fin 0) ℂ)).HasLiftingProperty.{0, 0}
        PaperLib.Submodule.isOperatorSystem_top := by
  let A₀ := CStarMatrix (Fin 0) (Fin 0) ℂ
  have hsubA : Subsingleton A₀ := ⟨fun a b ↦ by ext i; exact i.elim0⟩
  have hsubS : Subsingleton (⊤ : Submodule ℂ A₀) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  have hsubT : Subsingleton ((⊤ : Submodule ℂ A₀) ⊗[ℂ]
      (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2)) := by
    refine ⟨fun x y ↦ ?_⟩
    have hzero (z : (⊤ : Submodule ℂ A₀) ⊗[ℂ]
        (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2)) : z = 0 := by
      induction z using TensorProduct.inductionOn with
      | tmul s b => rw [Subsingleton.elim s 0, TensorProduct.zero_tmul]
      | add _ _ hx hy => rw [hx, hy, add_zero]
    exact (hzero x).trans (hzero y).symm
  refine ⟨fun n ↦ Set.Subset.antisymm (fun M _ ε _ ↦ ?_)
      (opSysTensorMaxCone_subset_minCone _ _ _ n), fun hLP ↦ ?_⟩
  · have hM0 :
        M + (ε : ℂ) • opSysTensorUnit (⊤ : Submodule ℂ A₀)
          PaperLib.Submodule.isOperatorSystem_top
          (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2) n = 0 := by
      ext i j; exact Subsingleton.elim _ 0
    rw [hM0]
    exact AddSubmonoid.zero_mem _
  · have : IsClosed ((⊤ : TwoSidedIdeal ℂ) : Set ℂ) := isClosed_univ
    let _ : PartialOrder (ℂ ⧸ (⊤ : TwoSidedIdeal ℂ)) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (ℂ ⧸ (⊤ : TwoSidedIdeal ℂ)) := CStarAlgebra.spectralOrderedRing _
    have h1q : (1 : ℂ ⧸ (⊤ : TwoSidedIdeal ℂ)) = 0 := by
      rw [← map_one (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (⊤ : TwoSidedIdeal ℂ)),
        TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      trivial
    have : Subsingleton (ℂ ⧸ (⊤ : TwoSidedIdeal ℂ)) :=
      subsingleton_of_zero_eq_one h1q.symm
    let φ : (⊤ : Submodule ℂ A₀) →ₗ[ℂ] (ℂ ⧸ (⊤ : TwoSidedIdeal ℂ)) := 0
    have hφ_ucp : (⊤ : Submodule ℂ A₀).IsUCPOn PaperLib.Submodule.isOperatorSystem_top φ :=
      ⟨Subsingleton.elim _ _, fun k M _ ↦ by
        have : Subsingleton (CStarMatrix (Fin k) (Fin k) (ℂ ⧸ (⊤ : TwoSidedIdeal ℂ))) :=
          ⟨fun X Y ↦ by ext i j; exact Subsingleton.elim _ _⟩
        exact le_of_eq (Subsingleton.elim _ _)⟩
    obtain ⟨ψ, hψ_ucp, -⟩ := hLP ℂ (⊤ : TwoSidedIdeal ℂ) φ hφ_ucp
    have h1eq : (⟨1, Submodule.mem_top⟩ : (⊤ : Submodule ℂ A₀)) = 0 :=
      Subsingleton.elim _ 0
    have h10 : (1 : ℂ) = 0 := by
      calc (1 : ℂ) = ψ ⟨1, Submodule.mem_top⟩ := hψ_ucp.1.symm
        _ = ψ 0 := by rw [h1eq]
        _ = 0 := map_zero ψ
    exact one_ne_zero h10

end BaseAndSharpness

/-! ### Section 2: Forward Direction (Lifting Property Implies Tensor Equality) -/

section ForwardDirection

private def cstarMatrixMapNonUnitalHom {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (k : ℕ) (f : A →⋆ₙₐ[ℂ] B) :
    CStarMatrix (Fin k) (Fin k) A →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) B where
  toFun M := M.map f
  map_zero' := by ext i j; simp
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  map_mul' _ _ := by ext i j; simp [CStarMatrix.mul_apply, map_sum, map_mul]
  map_star' _ := by ext i j; simp [CStarMatrix.star_apply, map_star]

private lemma cstarMatrix_nonneg_of_map_injective_starAlgHom {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {k : ℕ} (f : A →⋆ₐ[ℂ] B) (hf : Function.Injective f) {M : CStarMatrix (Fin k) (Fin k) A}
    (hM : 0 ≤ M.map f) : 0 ≤ M := by
  let F := cstarMatrixMapNonUnitalHom k f.toNonUnitalStarAlgHom
  have hFinj : Function.Injective F := fun X Y hXY ↦
    CStarMatrix.ext fun i j ↦ hf (congrArg (fun Z : CStarMatrix (Fin k) (Fin k) B ↦ Z i j) hXY)
  rw [← map_zero F] at hM
  exact (NonUnitalStarAlgHom.map_le_map_iff F hFinj).mp hM

private lemma mem_opSysTensorMinCone_map_ucp {A B C : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {S : Submodule ℂ A} {hS : PaperLib.Submodule.IsOperatorSystem S}
    (ψ : S →ₗ[ℂ] C) (hψ : S.IsUCPOn hS ψ)
    {n : ℕ} {M : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)}
    (hM : M ∈ OpSysTensorMinCone S hS B n) :
    let ψTop : S →ₗ[ℂ] (⊤ : Submodule ℂ C) :=
      { toFun := fun s ↦ ⟨ψ s, Submodule.mem_top⟩
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
    M.map (TensorProduct.map ψTop LinearMap.id) ∈
      OpSysTensorMinCone (⊤ : Submodule ℂ C) PaperLib.Submodule.isOperatorSystem_top B n := by
  intro ψTop p q α β hα hβ
  have hαψ : S.IsUCPOn hS (α.comp ψTop) := by
    refine ⟨?_, fun k P hP ↦ ?_⟩
    · change α ⟨ψ ⟨1, hS.one_mem⟩, Submodule.mem_top⟩ = 1
      have h1 : (⟨ψ ⟨1, hS.one_mem⟩, Submodule.mem_top⟩ : (⊤ : Submodule ℂ C)) =
          ⟨1, PaperLib.Submodule.isOperatorSystem_top.one_mem⟩ := Subtype.ext hψ.1
      rw [h1, hα.1]
    · have hP' : 0 ≤ (P.map ψTop).map (⊤ : Submodule ℂ C).subtype := by
        have heq : (P.map ψTop).map (⊤ : Submodule ℂ C).subtype = P.map ψ := by ext; rfl
        rw [heq]; exact hψ.2 k P hP
      have hmap : P.map (α.comp ψTop) = (P.map ψTop).map α := by ext; rfl
      rw [hmap]; exact hα.2 k (P.map ψTop) hP'
  have heval : opSysTensorKronEval α β.toLinearMap (M.map (TensorProduct.map ψTop LinearMap.id)) =
      opSysTensorKronEval (α.comp ψTop) β.toLinearMap M := by
    ext r c
    simp only [opSysTensorKronEval_apply, CStarMatrix.map_apply]
    have hlin : (opSysTensorKronEntry α β.toLinearMap r.2.1 c.2.1 r.2.2 c.2.2).comp
        (TensorProduct.map ψTop LinearMap.id) =
        opSysTensorKronEntry (α.comp ψTop) β.toLinearMap r.2.1 c.2.1 r.2.2 c.2.2 := by
      ext s b; simp [opSysTensorKronEntry_tmul]
    exact DFunLike.congr_fun hlin (M r.1 c.1)
  rw [heval]
  exact hM p q (α.comp ψTop) β hαψ hβ

/-- Forward direction of Kavruk–Paulsen–Todorov–Tomforde Theorem 8.6 (proved under standard Lean
axioms): every finite-dimensional operator system `S ≤ A` with the lifting property satisfies
$S \otimes_{\min} \mathcal{B}(\ell^2(\mathbb{N})) =
S \otimes_{\max} \mathcal{B}(\ell^2(\mathbb{N}))$. -/
theorem isMinMaxTensorEq_ell2_of_hasLiftingProperty.{u, v}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : Submodule ℂ A) [FiniteDimensional ℂ S] (hS : PaperLib.Submodule.IsOperatorSystem S)
    (hLP : S.HasLiftingProperty.{u, v} hS) :
    S.IsMinMaxTensorEq hS (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2) := by
  classical
  let B_ell2 := CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2
  have hLP0 : S.HasLiftingProperty.{u, 0} hS :=
    PaperLib.Submodule.HasLiftingProperty.lower_universe hLP
  intro n
  refine Set.Subset.antisymm (fun M hM ↦ ?_) (opSysTensorMaxCone_subset_minCone S hS B_ell2 n)
  refine PaperLib.Submodule.mem_opSysTensorMaxCone_of_forall_commuting_rep.{u, 0} S hS hM
    fun K _ _ _ π Φ hΦ hcomm ↦ ?_
  let d := Module.finrank ℂ S
  let bS := Module.finBasis ℂ S
  let x : Fin d → (K →L[ℂ] K) := fun i ↦ Φ (bS i)
  let C : StarSubalgebra ℂ (K →L[ℂ] K) := StarSubalgebra.cstarGen (Set.range x)
  have hC_closed : IsClosed (C : Set (K →L[ℂ] K)) := isClosed_closure
  let _ : PartialOrder C := CStarAlgebra.spectralOrder C
  have _ : StarOrderedRing C := CStarAlgebra.spectralOrderedRing C
  have hΦ_mem (s : S) : Φ s ∈ C := by
    rw [← bS.sum_repr s, map_sum]
    exact Subalgebra.sum_mem C.toSubalgebra fun i _ ↦ by
      rw [map_smul]
      exact Subalgebra.smul_mem C.toSubalgebra (StarSubalgebra.subset_cstarGen _ ⟨i, rfl⟩) _
  have hC_comm (c : C) (b : B_ell2) : (c : K →L[ℂ] K) * π b = π b * (c : K →L[ℂ] K) := by
    let commSub : StarSubalgebra ℂ (K →L[ℂ] K) :=
      { carrier := {T : K →L[ℂ] K | ∀ b' : B_ell2, T * π b' = π b' * T}
        mul_mem' := fun {T₁ T₂} h₁ h₂ b' ↦ by rw [mul_assoc, h₂ b', ← mul_assoc, h₁ b', mul_assoc]
        one_mem' := fun b' ↦ by rw [one_mul, mul_one]
        add_mem' := fun {T₁ T₂} h₁ h₂ b' ↦ by rw [add_mul, mul_add, h₁ b', h₂ b']
        zero_mem' := fun b' ↦ by rw [zero_mul, mul_zero]
        algebraMap_mem' := fun z b' ↦ Algebra.commutes z (π b')
        star_mem' := fun {T} hT b' ↦ by
          have h1 : T * π (star b') = π (star b') * T := hT (star b')
          have h2 := congrArg star h1
          simp only [star_mul, map_star, star_star] at h2
          exact h2.symm }
    have hcommSub_closed : IsClosed (commSub : Set (K →L[ℂ] K)) := by
      have hset : (commSub : Set (K →L[ℂ] K)) =
          ⋂ b' : B_ell2, {T : K →L[ℂ] K | T * π b' = π b' * T} := by
        ext T; simp [commSub]
      rw [hset]
      exact isClosed_iInter fun b' ↦
        isClosed_eq (continuous_mul_const (π b')) (continuous_const_mul (π b'))
    have hle : C ≤ commSub := (StarSubalgebra.cstarGen_le_iff hcommSub_closed).mpr <| by
      rintro _ ⟨i, rfl⟩ b'; exact hcomm (bS i) b'
    exact hle c.2 b
  let Φ_C : S →ₗ[ℂ] C := Φ.codRestrict C.toSubmodule hΦ_mem
  have hΦ_C_ucp : S.IsUCPOn hS Φ_C := by
    refine ⟨Subtype.ext hΦ.1, fun k P hP ↦ ?_⟩
    refine cstarMatrix_nonneg_of_map_injective_starAlgHom C.subtype Subtype.val_injective ?_
    have heq : (P.map Φ_C).map C.subtype = P.map Φ := by ext; rfl
    rw [heq]; exact hΦ.2 k P hP
  obtain ⟨q, hq_surj⟩ := PaperLib.CStarAlgebra.exists_surjective_freeGroupCStar_of_finite_gen x
  let I : TwoSidedIdeal (CStarAlgebra.FreeGroupCStar (4 * d)) := TwoSidedIdeal.ker q
  have _ : IsClosed (I : Set (CStarAlgebra.FreeGroupCStar (4 * d))) :=
    TwoSidedIdeal.isClosed_ker (map_continuous q)
  let _ : PartialOrder (CStarAlgebra.FreeGroupCStar (4 * d) ⧸ I) := CStarAlgebra.spectralOrder _
  have _ : StarOrderedRing (CStarAlgebra.FreeGroupCStar (4 * d) ⧸ I) :=
    CStarAlgebra.spectralOrderedRing _
  let eQ : (CStarAlgebra.FreeGroupCStar (4 * d) ⧸ I) ≃⋆ₐ[ℂ] C :=
    q.quotientKerEquivOfSurjective hq_surj
  let φ : S →ₗ[ℂ] (CStarAlgebra.FreeGroupCStar (4 * d) ⧸ I) :=
    eQ.symm.toAlgEquiv.toLinearMap.comp Φ_C
  have hφ_ucp : S.IsUCPOn hS φ := by
    refine ⟨(congrArg eQ.symm hΦ_C_ucp.1).trans (map_one eQ.symm), fun k P hP ↦ ?_⟩
    have hpos := map_nonneg (cstarMatrixMapNonUnitalHom k eQ.symm.toNonUnitalStarAlgHom)
      (hΦ_C_ucp.2 k P hP)
    exact (CStarMatrix.ext fun _ _ ↦ rfl :
      cstarMatrixMapNonUnitalHom k eQ.symm.toNonUnitalStarAlgHom (P.map Φ_C) = P.map φ) ▸ hpos
  obtain ⟨ψ, hψ_ucp, hψ_lift⟩ := hLP0 (CStarAlgebra.FreeGroupCStar (4 * d)) I φ hφ_ucp
  have hqψ (s : S) : (q (ψ s) : K →L[ℂ] K) = Φ s := by
    have h1 : q (ψ s) = eQ (TwoSidedIdeal.Quotient.mk I (ψ s)) :=
      (q.quotientKerEquivOfSurjective_mk hq_surj (ψ s)).symm
    have h2 : TwoSidedIdeal.Quotient.mk I (ψ s) = φ s := by
      rw [← TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]; exact hψ_lift s
    have h3 : q (ψ s) = Φ_C s := by
      rw [h1, h2]; exact eQ.apply_symm_apply (Φ_C s)
    exact congrArg Subtype.val h3
  let ψTop : S →ₗ[ℂ] (⊤ : Submodule ℂ (CStarAlgebra.FreeGroupCStar (4 * d))) :=
    { toFun := fun s ↦ ⟨ψ s, Submodule.mem_top⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  let X := M.map (TensorProduct.map ψTop LinearMap.id)
  have hX_min : X ∈ OpSysTensorMinCone (⊤ : Submodule ℂ (CStarAlgebra.FreeGroupCStar (4 * d)))
      PaperLib.Submodule.isOperatorSystem_top B_ell2 n :=
    mem_opSysTensorMinCone_map_ucp ψ hψ_ucp hM
  let qK : CStarAlgebra.FreeGroupCStar (4 * d) →⋆ₐ[ℂ] (K →L[ℂ] K) := C.subtype.comp q
  have hcomm_qK (a : CStarAlgebra.FreeGroupCStar (4 * d)) (b : B_ell2) :
      qK a * π b = π b * qK a := hC_comm (q a) b
  have hKirch :=
    PaperLib.CStarAlgebra.kirchberg_freeGroupCStar_commuting_nonneg (4 * d) qK π hcomm_qK hX_min
  let θK : ((⊤ : Submodule ℂ (CStarAlgebra.FreeGroupCStar (4 * d))) ⊗[ℂ] B_ell2) →ₗ[ℂ]
      (K →L[ℂ] K) :=
    TensorProduct.lift
      ({ toFun := fun a : (⊤ : Submodule ℂ (CStarAlgebra.FreeGroupCStar (4 * d))) ↦
           { toFun := fun b : B_ell2 ↦ qK a.1 * π b
             map_add' := fun _ _ ↦ by simp [mul_add]
             map_smul' := fun _ _ ↦ by simp }
         map_add' := fun _ _ ↦ by ext; simp [add_mul]
         map_smul' := fun _ _ ↦ by ext; simp } :
        (⊤ : Submodule ℂ (CStarAlgebra.FreeGroupCStar (4 * d))) →ₗ[ℂ] B_ell2 →ₗ[ℂ] (K →L[ℂ] K))
  have hcomp : θK.comp (TensorProduct.map ψTop LinearMap.id) =
      PaperLib.Submodule.opSysTensorCommMul Φ π := by
    refine TensorProduct.ext' fun s b ↦ ?_
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, θK,
      TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, ψTop,
      PaperLib.Submodule.opSysTensorCommMul_tmul]
    exact congrArg (· * π b) (hqψ s)
  have hmap_eq : X.map θK = M.map (PaperLib.Submodule.opSysTensorCommMul Φ π) :=
    CStarMatrix.ext fun i j ↦ DFunLike.congr_fun hcomp (M i j)
  rwa [hmap_eq] at hKirch

end ForwardDirection

/-! ### Section 3: Backward Direction (Tensor Equality Implies Lifting Property) -/

section BackwardDirection

private lemma cfc_mul_id_mul {B : Type*} [CStarAlgebra B] {x : B} (hx : IsSelfAdjoint x)
    {f : ℝ → ℝ} (hf : Continuous f) :
    cfc f x * x * cfc f x = cfc (fun t : ℝ ↦ f t * t * f t) x := by
  rw [show cfc f x * x = cfc (fun t : ℝ ↦ f t * t) x by
      conv_lhs => arg 2; rw [← cfc_id' ℝ x hx]
      exact (cfc_mul f id x hf.continuousOn continuous_id.continuousOn).symm,
    ← cfc_mul (fun t : ℝ ↦ f t * t) f x (hf.mul continuous_id).continuousOn hf.continuousOn]

private lemma starAlgHom_map_cfc_real_const {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
    (π : B →⋆ₐ[ℂ] C) (hπ_cont : Continuous π) (f : ℝ → ℝ) (hf : Continuous f)
    {h : B} (hh : IsSelfAdjoint h) {α : ℝ} (hπh : π h = (α : ℂ) • (1 : C)) :
    π (cfc f h) = (f α : ℂ) • (1 : C) := by
  rw [← Algebra.algebraMap_eq_smul_one] at hπh ⊢
  rw [StarAlgHom.map_cfc π f h hf.continuousOn hπ_cont (ha := hh) (hφa := hh.map π), hπh,
    ← Complex.coe_algebraMap, ← IsScalarTower.algebraMap_apply ℝ ℂ C, cfc_algebraMap,
    IsScalarTower.algebraMap_apply ℝ ℂ C, Complex.coe_algebraMap]

private lemma isCompletelyPositiveOn_of_pos_func {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {S : Submodule ℂ A} (hS : PaperLib.Submodule.IsOperatorSystem S)
      (ω : S →ₗ[ℂ] ℂ)
    (hω : ∀ x : S, 0 ≤ (x : A) → 0 ≤ ω x) : PaperLib.Submodule.IsCompletelyPositiveOn S ω := by
  obtain ⟨g, hg_pos, hg_ext⟩ :=
    PaperLib.Submodule.exists_positive_extension_of_isOperatorSystem S hS ω hω
  intro k M hM; rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
  rw [show (∑ i : Fin k, ∑ j : Fin k, star (v i) * (M.map ω) i j * v j) =
      g (∑ i : Fin k, ∑ j : Fin k, star (v i • (1 : A)) * (M i j : A) * (v j • (1 : A))) by
    simp only [map_sum, star_smul, star_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      map_smul, smul_eq_mul, CStarMatrix.map_apply, hg_ext]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact hg_pos _ (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM (fun i ↦ v i • (1 : A)))

private lemma exists_approx_ucp_lift_of_isMinMaxTensorEq_ell2
    {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : Submodule ℂ A) [FiniteDimensional ℂ S] (hS : PaperLib.Submodule.IsOperatorSystem S)
    (hEq : S.IsMinMaxTensorEq hS (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2))
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)] [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)]
    (φ : S →ₗ[ℂ] (B ⧸ I)) (hφ : S.IsUCPOn hS φ)
    (ω : S →ₗ[ℂ] ℂ) (hω1 : ω ⟨1, hS.one_mem⟩ = 1) (hω_pos : ∀ x : S, 0 ≤ (x : A) → 0 ≤ ω x)
    (hω_cp : PaperLib.Submodule.IsCompletelyPositiveOn S ω)
    (ι : (S →ₗ[ℂ] ℂ) →ₗ[ℂ] (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2))
    (hι_inj : Function.Injective ι) (hιω : ι ω = 1)
    (hι_star : ∀ f : S →ₗ[ℂ] ℂ, star (ι f) = ι (PaperLib.Submodule.dualStarLin S hS f))
    (hι_cp : ∀ (k : ℕ) (Φ : CStarMatrix (Fin k) (Fin k) (S →ₗ[ℂ] ℂ)),
      PaperLib.Submodule.IsCompletelyPositiveOn S (PaperLib.Submodule.dualEvalMat Φ) ↔ 0 ≤ Φ.map ι)
    (G : Finset S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : S →ₗ[ℂ] B, PaperLib.Submodule.IsCompletelyPositiveOn S ψ ∧ ψ ⟨1, hS.one_mem⟩ = 1 ∧
      ∀ x ∈ G, ‖TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ψ x) - φ x‖ < δ := by
  classical
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  have hφ1 : φ ⟨1, hS.one_mem⟩ = 1 := hφ.1
  let supG : NNReal := G.sup fun x ↦ ⟨‖ω x • (1 : B ⧸ I) - φ x‖, norm_nonneg _⟩
  let MG : ℝ := 1 + (supG : ℝ)
  have hMG_pos : 0 < MG := by dsimp only [MG]; positivity
  have hMG_gt (x : S) (hx : x ∈ G) : ‖ω x • (1 : B ⧸ I) - φ x‖ < MG := by
    have hle : ‖ω x • (1 : B ⧸ I) - φ x‖ ≤ (supG : ℝ) :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun y ↦
        (⟨‖ω y • (1 : B ⧸ I) - φ y‖, norm_nonneg _⟩ : NNReal)) hx)
    dsimp only [MG]; linarith
  let ε : ℝ := δ / (2 * MG)
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨ψε, hψε_cp, hψε_quot⟩ :=
    PaperLib.Submodule.exists_approx_cp_lift_of_isMinMaxTensorEq_ell2 S hS hEq I φ
      hφ ω hω1 hω_pos ι hι_inj hιω hι_star hι_cp hε
  let h : B := ψε ⟨1, hS.one_mem⟩
  have hh_sa : IsSelfAdjoint h := IsSelfAdjoint.of_nonneg (hψε_cp.map_nonneg zero_le_one)
  let α : ℝ := 1 + 2 * ε
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  let f : ℝ → ℝ := fun t ↦ 1 / Real.sqrt (max α t)
  have hden_pos (t : ℝ) : 0 < Real.sqrt (max α t) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le hα_pos (le_max_left α t))
  have hf_cont : Continuous f := continuous_const.div
    (Real.continuous_sqrt.comp (continuous_const.max continuous_id)) fun t ↦ (hden_pos t).ne'
  let c : B := cfc f h
  have hc_sa : IsSelfAdjoint c := cfc_predicate f h
  have hπh : π h = (α : ℂ) • (1 : B ⧸ I) := by
    have h1 := hψε_quot ⟨1, hS.one_mem⟩
    change π h = φ ⟨1, hS.one_mem⟩ + ((2 * ε : ℝ) : ℂ) • (ω ⟨1, hS.one_mem⟩ • (1 : B ⧸ I)) at h1
    rw [h1, hφ1, hω1]; simp only [Algebra.smul_def, mul_one, map_one]
    rw [← map_one (algebraMap ℂ (B ⧸ I)), ← map_add]; congr 1; dsimp only [α]; push_cast; rfl
  have hπc : π c = ((1 / Real.sqrt α : ℝ) : ℂ) • (1 : B ⧸ I) := by
    rw [starAlgHom_map_cfc_real_const π (TwoSidedIdeal.Quotient.coe_mkUnitalStarAlgHom I ▸
      TwoSidedIdeal.Quotient.continuous_mk I) f hf_cont hh_sa hπh]; dsimp only [f]; rw [max_self]
  have hchc_le : star c * h * c ≤ 1 := by
    rw [hc_sa.star_eq, cfc_mul_id_mul hh_sa hf_cont, ← cfc_const_one ℝ h]
    refine cfc_mono (hf := ((hf_cont.mul continuous_id).mul hf_cont).continuousOn)
      (hg := continuous_const.continuousOn) fun t _ ↦ ?_
    have hm_pos : 0 < max α t := lt_of_lt_of_le hα_pos (le_max_left α t); dsimp only [f]
    rw [show 1 / Real.sqrt (max α t) * t * (1 / Real.sqrt (max α t)) = t / max α t by
      field_simp [(hden_pos t).ne', hm_pos.ne']; rw [Real.sq_sqrt hm_pos.le, mul_comm],
      div_le_one hm_pos]
    exact le_max_right α t
  let r : B := 1 - star c * h * c
  have hπr : π r = 0 := by
    change π (1 - star c * h * c) = 0
    rw [map_sub, map_one, map_mul, map_mul, map_star, hπc, hπh, star_smul, star_one,
      Complex.star_def, Complex.conj_ofReal]
    simp only [Algebra.smul_def, mul_one, ← map_mul]
    rw [show (((1 / Real.sqrt α : ℝ) : ℂ) * (α : ℂ) * ((1 / Real.sqrt α : ℝ) : ℂ)) = 1 by
        norm_cast; field_simp [(Real.sqrt_pos.mpr hα_pos).ne']; linarith [Real.sq_sqrt hα_pos.le],
      map_one, sub_self]
  let ψ : S →ₗ[ℂ] B := (CompletelyPositiveMap.conj c).toLinearMap.comp ψε + LinearMap.smulRight ω r
  refine ⟨ψ, fun m M hM ↦ by
      rw [show M.map ψ = (M.map ψε).map (CompletelyPositiveMap.conj c) +
          (M.map ω).map (fun z : ℂ ↦ z • r) by ext; rfl]
      exact add_nonneg
        ((CompletelyPositiveMap.conj c).map_cstarMatrix_nonneg (M.map ψε) (hψε_cp m M hM))
        (Submodule.cstarMatrix_smul_nonneg (hω_cp m M hM) (sub_nonneg.mpr hchc_le)),
    by change star c * h * c + ω ⟨1, hS.one_mem⟩ • (1 - star c * h * c) = 1
       simp [hω1], fun x hx ↦ ?_⟩
  rw [show π (ψ x) - φ x = ((2 * ε / α : ℝ) : ℂ) • (ω x • (1 : B ⧸ I) - φ x) by
    change π (star c * ψε x * c + ω x • r) - φ x = _
    rw [map_add, map_mul, map_mul, map_star, hπc, hψε_quot x, map_smul, hπr, star_smul, star_one,
      Complex.star_def, Complex.conj_ofReal]
    simp only [Algebra.smul_def, mul_one, mul_zero, add_zero]
    have hsq : ((1 / Real.sqrt α : ℝ) : ℂ) * ((1 / Real.sqrt α : ℝ) : ℂ) = ((α⁻¹ : ℝ) : ℂ) := by
      norm_cast; field_simp [(Real.sqrt_pos.mpr hα_pos).ne', hα_pos.ne']
      linarith [Real.sq_sqrt hα_pos.le]
    have hcomm (z : ℂ) (q : B ⧸ I) : q * algebraMap ℂ (B ⧸ I) z = algebraMap ℂ (B ⧸ I) z * q :=
      (Algebra.commutes z q).symm
    rw [hcomm, ← mul_assoc, ← map_mul, hsq, mul_add, ← mul_assoc, ← map_mul,
      show ((α⁻¹ : ℝ) : ℂ) * ((2 * ε : ℝ) : ℂ) = ((2 * ε / α : ℝ) : ℂ) by norm_cast; ring,
      mul_sub]
    have hsub : algebraMap ℂ (B ⧸ I) ((α⁻¹ : ℝ) : ℂ) * φ x - φ x =
        -(algebraMap ℂ (B ⧸ I) ((2 * ε / α : ℝ) : ℂ) * φ x) := by
      conv_lhs => arg 2; rw [← one_mul (φ x), ← map_one (algebraMap ℂ (B ⧸ I))]
      rw [← sub_mul, ← map_sub, show ((α⁻¹ : ℝ) : ℂ) - 1 = -((2 * ε / α : ℝ) : ℂ) by
        norm_cast; dsimp only [α]; field_simp [hα_pos.ne']; ring, map_neg, neg_mul]
    rw [show algebraMap ℂ (B ⧸ I) ((α⁻¹ : ℝ) : ℂ) * φ x +
          algebraMap ℂ (B ⧸ I) ((2 * ε / α : ℝ) : ℂ) * algebraMap ℂ (B ⧸ I) (ω x) - φ x =
        algebraMap ℂ (B ⧸ I) ((2 * ε / α : ℝ) : ℂ) * algebraMap ℂ (B ⧸ I) (ω x) +
          (algebraMap ℂ (B ⧸ I) ((α⁻¹ : ℝ) : ℂ) * φ x - φ x) by abel, hsub, sub_eq_add_neg]]
  have hns (z : ℂ) (q : B ⧸ I) : ‖z • q‖ ≤ ‖z‖ * ‖q‖ := by
    rw [Algebra.smul_def]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [show algebraMap ℂ (B ⧸ I) z = TwoSidedIdeal.Quotient.mk I (algebraMap ℂ B z) from by
      rw [← TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]; exact (π.commutes z).symm]
    refine (TwoSidedIdeal.Quotient.norm_mk_le I _).trans ?_
    rw [Algebra.algebraMap_eq_smul_one, norm_smul]
    exact (mul_le_mul_of_nonneg_left CStarRing.norm_one_le (norm_nonneg z)).trans_eq (mul_one _)
  calc ‖((2 * ε / α : ℝ) : ℂ) • (ω x • (1 : B ⧸ I) - φ x)‖
      ≤ ‖((2 * ε / α : ℝ) : ℂ)‖ * ‖ω x • (1 : B ⧸ I) - φ x‖ := hns _ _
    _ = (2 * ε / α) * ‖ω x • (1 : B ⧸ I) - φ x‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (div_pos (by positivity) hα_pos).le]
    _ ≤ (2 * ε) * ‖ω x • (1 : B ⧸ I) - φ x‖ := mul_le_mul_of_nonneg_right
        (div_le_self (by positivity) (by dsimp only [α]; linarith)) (norm_nonneg _)
    _ < (2 * ε) * MG := mul_lt_mul_of_pos_left (hMG_gt x hx) (by positivity)
    _ = δ := by dsimp only [ε]; field_simp [hMG_pos.ne']

/-- Backward direction of Kavruk–Paulsen–Todorov–Tomforde Theorem 8.6 (proved under standard Lean
axioms): every finite-dimensional operator system `S ≤ A` (`[Nontrivial A]`) satisfying
$S \otimes_{\min} \mathcal{B}(\ell^2(\mathbb{N})) =
S \otimes_{\max} \mathcal{B}(\ell^2(\mathbb{N}))$ has the lifting property. -/
theorem hasLiftingProperty_of_isMinMaxTensorEq_ell2.{u, v}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (S : Submodule ℂ A) [FiniteDimensional ℂ S] (hS : PaperLib.Submodule.IsOperatorSystem S)
    (hEq : S.IsMinMaxTensorEq hS (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2)) :
    S.HasLiftingProperty.{u, v} hS := by
  classical
  intro B _ _ _ I _ _ _ φ hφ
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  by_cases hB : Nontrivial B
  · obtain ⟨ω, ι, hω1, hω_pos, -, hι_inj, hιω, hι_star, hι_cp⟩ :=
      PaperLib.Submodule.exists_dualSystem_embedding_ell2 S hS
    have hω_cp := isCompletelyPositiveOn_of_pos_func hS ω hω_pos
    by_cases hBI : Nontrivial (B ⧸ I)
    · have _ : ProperSpace S := FiniteDimensional.proper_rclike ℂ S
      have _ : TopologicalSpace.SeparableSpace S := inferInstance
      obtain ⟨Ψ, hΨ_cp, hΨ1, hΨ_lift⟩ :=
        Submodule.exists_ucp_lift_of_pointNorm_limit S hS I φ hφ.2 hφ.1
          (fun G _ hδ ↦ exists_approx_ucp_lift_of_isMinMaxTensorEq_ell2 S hS hEq I φ hφ ω hω1
            hω_pos hω_cp ι hι_inj hιω hι_star hι_cp G hδ)
      exact ⟨Ψ, ⟨hΨ1, hΨ_cp⟩, hΨ_lift⟩
    · have _ : Subsingleton (B ⧸ I) := not_nontrivial_iff_subsingleton.mp hBI
      refine ⟨LinearMap.smulRight ω (1 : B), ⟨by simp [hω1], fun k M hM ↦
          (show M.map (LinearMap.smulRight ω (1 : B)) = (M.map ω).map (fun z : ℂ ↦ z • (1 : B))
            by ext; rfl) ▸ Submodule.cstarMatrix_smul_nonneg (hω_cp k M hM) zero_le_one⟩,
        fun _ ↦ Subsingleton.elim _ _⟩
  · have _ : Subsingleton B := not_nontrivial_iff_subsingleton.mp hB
    have h10 : (1 : B ⧸ I) = 0 := by rw [← map_one π, Subsingleton.elim (1 : B) 0, map_zero]
    have _ : Subsingleton (B ⧸ I) := subsingleton_of_zero_eq_one h10.symm
    refine ⟨0, ⟨Subsingleton.elim _ _, fun k _ _ ↦ by
      have : Subsingleton (CStarMatrix (Fin k) (Fin k) B) :=
        ⟨fun _ _ ↦ by ext; exact Subsingleton.elim _ _⟩
      exact le_of_eq (Subsingleton.elim _ _)⟩, fun _ ↦ Subsingleton.elim _ _⟩

end BackwardDirection

/-! ### Section 4: Kavruk–Paulsen–Todorov–Tomforde Lifting–Tensor Equivalence -/

section KavrukTensorEquivalence

/-- **Kavruk–Paulsen–Todorov–Tomforde Lifting–Tensor Equivalence (2013, *Adv. Math.* 235,
Theorem 8.6; proved under standard Lean axioms):** a finite-dimensional operator system `S ≤ A`
inside a nontrivial unital $C^*$-algebra `A` satisfies the operator-system lifting property
(`Submodule.HasLiftingProperty`) if and only if
$S \otimes_{\min} \mathcal{B}(\ell^2(\mathbb{N})) =
S \otimes_{\max} \mathcal{B}(\ell^2(\mathbb{N}))$. -/
theorem kavruk_lifting_iff_isMinMaxTensorEq.{u, v}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (S : Submodule ℂ A) [FiniteDimensional ℂ S] (hS : PaperLib.Submodule.IsOperatorSystem S) :
    S.HasLiftingProperty.{u, v} hS ↔
      S.IsMinMaxTensorEq hS (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2) :=
  ⟨isMinMaxTensorEq_ell2_of_hasLiftingProperty.{u, v} S hS,
    hasLiftingProperty_of_isMinMaxTensorEq_ell2.{u, v} S hS⟩

/-- Every finite-dimensional $C^*$-nuclear operator system `S ≤ A` (`[Nontrivial A]`) satisfies
the operator-system lifting property at every target universe `v`. -/
theorem hasLiftingProperty_of_isCStarNuclear_of_finiteDimensional.{u, v}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (S : Submodule ℂ A) [FiniteDimensional ℂ S] (hS : PaperLib.Submodule.IsOperatorSystem S)
    (hnuc : S.IsCStarNuclear.{u, 0} hS) :
    S.HasLiftingProperty.{u, v} hS :=
  hasLiftingProperty_of_isMinMaxTensorEq_ell2.{u, v} S hS
    (hnuc (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2))

end KavrukTensorEquivalence

end Submodule

end
