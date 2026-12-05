/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorSpace.OperatorSystemTensor
public import PaperLib.Analysis.OperatorSpace.UniversalCStar

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Commuting-Range Characterization of the Maximal Operator System Tensor Cone and Lifting Utilities

Under standard Lean axioms, this module develops three operator-space tools supporting the
lifting-property characterization of operator system tensor products:

1. **Commuting-range multiplication map** `PaperLib.Submodule.opSysTensorCommMul` and its
   pure-tensor evaluation `PaperLib.Submodule.opSysTensorCommMul_tmul`.
2. **Commuting-range characterization of `OpSysTensorMaxCone`**
   (`PaperLib.Submodule.mem_opSysTensorMaxCone_of_forall_commuting_rep`): a matrix
   $M \in C_n^{\min}(S, B)$ belongs to $C_n^{\max}(S, B)$ whenever $M$ maps positively under
   every commuting pair $(\Phi, \pi)$ consisting of a UCP map $\Phi : S \to \mathcal{B}(K)$
   and a unital $*$-representation $\pi : B \to \mathcal{B}(K)$ on a Hilbert space $K$ in the
   universe of $B$. The proof combines Hahn–Banach separation on the algebraic core of the
   algebraic maximal cone with Arveson's completely positive Radon–Nikodym theorem.
3. **Universe lowering for the lifting property**
   (`PaperLib.Submodule.HasLiftingProperty.lower_universe`) and **surjections from finite free
   group $C^*$-algebras onto finitely generated $C^*$-subalgebras**
   (`PaperLib.CStarAlgebra.exists_surjective_freeGroupCStar_of_finite_gen`).

## Main definitions

- `PaperLib.Submodule.opSysTensorCommMul`

## Main results

- `PaperLib.Submodule.opSysTensorCommMul_tmul`
- `PaperLib.Submodule.mem_opSysTensorMaxCone_of_forall_commuting_rep`
- `PaperLib.Submodule.HasLiftingProperty.lower_universe`
- `PaperLib.CStarAlgebra.exists_surjective_freeGroupCStar_of_finite_gen`

## References

- W. Arveson, *Subalgebras of $C^*$-algebras*, Acta Math. **123** (1969), 141–224.
- A. S. Kavruk, V. I. Paulsen, I. G. Todorov, and M. Tomforde, *Tensor products of operator
  systems*, J. Funct. Anal. **261** (2011), 267–299.
- A. S. Kavruk, V. I. Paulsen, I. G. Todorov, and M. Tomforde, *Quotients, exactness, and
  nuclearity in the operator system category*, Adv. Math. **235** (2013), 321–360.
-/

public section

noncomputable section

open Submodule
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix TensorProduct Topology

namespace PaperLib.Submodule

/-! ### Section 1: Commuting-Range Multiplication Map -/

section CommMul

/-- The `ℂ`-linear multiplication map `(S ⊗[ℂ] B) →ₗ[ℂ] (K →L[ℂ] K)` sending `s ⊗ₜ b` to
`Φ s * π b`, for a linear map `Φ : S →ₗ[ℂ] (K →L[ℂ] K)` and a unital $*$-representation
`π : B →⋆ₐ[ℂ] (K →L[ℂ] K)`. -/
def opSysTensorCommMul {A B K : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : Submodule ℂ A} (Φ : S →ₗ[ℂ] (K →L[ℂ] K))
    (π : B →⋆ₐ[ℂ] (K →L[ℂ] K)) : (S ⊗[ℂ] B) →ₗ[ℂ] (K →L[ℂ] K) :=
  TensorProduct.lift
    { toFun := fun s ↦
        { toFun := fun b ↦ Φ s * π b
          map_add' := fun _ _ ↦ by simp [mul_add]
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext; simp }

/-- Evaluation of `Submodule.opSysTensorCommMul` on a pure tensor `s ⊗ₜ[ℂ] b`. -/
@[simp, grind =] theorem opSysTensorCommMul_tmul {A B K : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : Submodule ℂ A} (Φ : S →ₗ[ℂ] (K →L[ℂ] K))
    (π : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (s : S) (b : B) :
    opSysTensorCommMul Φ π (s ⊗ₜ[ℂ] b) = Φ s * π b := by
  unfold opSysTensorCommMul; rfl

end CommMul

/-! ### Section 2: Commuting-Range Characterization of `OpSysTensorMaxCone` -/

section MaxTensorCommuting

/-- Private wrapper equipping a complex vector space with the conjugate scalar multiplication,
used to lift conjugate-linear involutions out of `S ⊗[ℂ] B`. -/
private structure ConjVec (E : Type*) where
  val : E

private instance instAddCommGroupConjVec (E : Type*) [AddCommGroup E] :
    AddCommGroup (ConjVec E) :=
  Equiv.addCommGroup ⟨ConjVec.val, ConjVec.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instModuleConjVec (E : Type*) [AddCommGroup E] [Module ℂ E] :
    Module ℂ (ConjVec E) where
  smul c x := ⟨star c • x.val⟩
  one_smul _ := congrArg ConjVec.mk (by simp)
  mul_smul c d x := congrArg ConjVec.mk (by
    change star (c * d) • x.val = star c • (star d • x.val)
    rw [star_mul, mul_comm, mul_smul])
  smul_zero _ := congrArg ConjVec.mk (smul_zero _)
  smul_add _ _ _ := congrArg ConjVec.mk (smul_add _ _ _)
  add_smul c d x := congrArg ConjVec.mk (by
    change star (c + d) • x.val = star c • x.val + star d • x.val
    rw [star_add, add_smul])
  zero_smul _ := congrArg ConjVec.mk (by simp)

section StarOps
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {S : Submodule ℂ A}

private def tensorStar (hS : PaperLib.Submodule.IsOperatorSystem S) : (S ⊗[ℂ] B) → (S ⊗[ℂ] B) :=
  fun z ↦ (TensorProduct.lift
    ({ toFun := fun s : S ↦
        { toFun := fun b : B ↦
            ⟨(⟨star (s : A), hS.star_mem s.2⟩ : S) ⊗ₜ[ℂ] star b⟩
          map_add' := fun b₁ b₂ ↦ congrArg ConjVec.mk (by rw [star_add, TensorProduct.tmul_add])
          map_smul' := fun c b ↦ congrArg ConjVec.mk (by
            change (⟨star (s : A), hS.star_mem s.2⟩ : S) ⊗ₜ[ℂ] star (c • b) =
              star c • ((⟨star (s : A), hS.star_mem s.2⟩ : S) ⊗ₜ[ℂ] star b)
            rw [star_smul, TensorProduct.tmul_smul]) }
       map_add' := fun s₁ s₂ ↦ by
         ext b; change ConjVec.mk _ = ConjVec.mk (_ + _); congr 1
         rw [show (⟨star ((s₁ + s₂ : S) : A), hS.star_mem (s₁ + s₂).2⟩ : S) =
             ⟨star (s₁ : A), hS.star_mem s₁.2⟩ + ⟨star (s₂ : A), hS.star_mem s₂.2⟩ by ext; simp,
           TensorProduct.add_tmul]; rfl
       map_smul' := fun c s ↦ by
         ext b; change ConjVec.mk _ = ConjVec.mk (star c • _); congr 1
         rw [show (⟨star ((c • s : S) : A), hS.star_mem (c • s).2⟩ : S) =
             star c • ⟨star (s : A), hS.star_mem s.2⟩ by ext; simp,
           ← TensorProduct.smul_tmul']; rfl } :
      S →ₗ[ℂ] B →ₗ[ℂ] ConjVec (S ⊗[ℂ] B)) z).val

private lemma tensorStar_tmul (hS : PaperLib.Submodule.IsOperatorSystem S) (s : S) (b : B) :
    tensorStar hS (s ⊗ₜ[ℂ] b) = (⟨star (s : A), hS.star_mem s.2⟩ : S) ⊗ₜ[ℂ] star b := rfl

private lemma tensorStar_zero (hS : PaperLib.Submodule.IsOperatorSystem S) :
    tensorStar hS (0 : S ⊗[ℂ] B) = 0 := congrArg ConjVec.val (map_zero _)

private lemma tensorStar_add (hS : PaperLib.Submodule.IsOperatorSystem S) (x y : S ⊗[ℂ] B) :
    tensorStar hS (x + y) = tensorStar hS x + tensorStar hS y :=
      congrArg ConjVec.val (map_add _ x y)

private lemma tensorStar_smul (hS : PaperLib.Submodule.IsOperatorSystem S) (c : ℂ) (x : S ⊗[ℂ] B) :
    tensorStar hS (c • x) = star c • tensorStar hS x := congrArg ConjVec.val (map_smul _ c x)

private lemma tensorStar_neg (hS : PaperLib.Submodule.IsOperatorSystem S) (x : S ⊗[ℂ] B) :
    tensorStar hS (-x) = -tensorStar hS x := by
  rw [← neg_one_smul ℂ x, tensorStar_smul, star_neg, star_one]
  exact neg_one_smul ℂ (tensorStar hS x)

private lemma tensorStar_sub (hS : PaperLib.Submodule.IsOperatorSystem S) (x y : S ⊗[ℂ] B) :
    tensorStar hS (x - y) = tensorStar hS x - tensorStar hS y := by
  rw [sub_eq_add_neg, tensorStar_add, tensorStar_neg, sub_eq_add_neg]

private lemma tensorStar_sum {ι : Type*} (hS : PaperLib.Submodule.IsOperatorSystem S) (t : Finset ι)
    (f : ι → S ⊗[ℂ] B) :
    tensorStar hS (∑ i ∈ t, f i) = ∑ i ∈ t, tensorStar hS (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [tensorStar_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, tensorStar_add, ih, Finset.sum_insert ha]

private lemma tensorStar_involutive (hS : PaperLib.Submodule.IsOperatorSystem S) (z : S ⊗[ℂ] B) :
    tensorStar hS (tensorStar hS z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul s b =>
    rw [tensorStar_tmul, tensorStar_tmul]
    congr 1
    · ext; simp
    · exact star_star b
  | add x y hx hy => rw [tensorStar_add, tensorStar_add, hx, hy]

private def matStar (hS : PaperLib.Submodule.IsOperatorSystem S) {n : ℕ}
    (X : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦ tensorStar hS (X j i))

private lemma matStar_apply (hS : PaperLib.Submodule.IsOperatorSystem S) {n : ℕ}
    (X : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) (i j : Fin n) :
    matStar hS X i j = tensorStar hS (X j i) := rfl

private lemma matStar_zero (hS : PaperLib.Submodule.IsOperatorSystem S) {n : ℕ} :
    matStar hS (0 : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) = 0 := by
  ext i j; simp [matStar_apply, tensorStar_zero]

private lemma matStar_add (hS : PaperLib.Submodule.IsOperatorSystem S) {n : ℕ}
    (X Y : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) :
    matStar hS (X + Y) = matStar hS X + matStar hS Y := by
      ext i j; simp [matStar_apply, tensorStar_add]

private lemma matStar_smul (hS : PaperLib.Submodule.IsOperatorSystem S) {n : ℕ} (c : ℂ)
    (X : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) :
    matStar hS (c • X) = star c • matStar hS X := by ext i j; simp [matStar_apply, tensorStar_smul]

private lemma matStar_sub (hS : PaperLib.Submodule.IsOperatorSystem S) {n : ℕ}
    (X Y : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) :
    matStar hS (X - Y) = matStar hS X - matStar hS Y := by
      ext i j; simp [matStar_apply, tensorStar_sub]

private lemma matStar_involutive (hS : PaperLib.Submodule.IsOperatorSystem S) {n : ℕ}
    (X : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) :
    matStar hS (matStar hS X) = X := by ext i j; simp [matStar_apply, tensorStar_involutive]

private lemma matStar_opSysTensorUnit (hS : PaperLib.Submodule.IsOperatorSystem S) (n : ℕ) :
    matStar hS (opSysTensorUnit S hS B n) = opSysTensorUnit S hS B n := by
  ext i j; rw [matStar_apply, opSysTensorUnit_apply, opSysTensorUnit_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, tensorStar_tmul, star_one]
  · simp [hij, Ne.symm hij, tensorStar_zero]

end StarOps

private lemma matStar_mem_algMaxCone {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A} (hS : PaperLib.Submodule.IsOperatorSystem S) {n : ℕ}
    {X : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)} (hX : X ∈ OpSysTensorAlgMaxCone S B n) :
    matStar hS X = X := by
  refine AddSubmonoid.closure_induction ?_ (matStar_zero hS)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [matStar_add, h₁, h₂]) hX
  rintro _ ⟨p, q, P, Q, α, hP, hQ, rfl⟩
  have hPsa : star (P.map S.subtype) = P.map S.subtype := (IsSelfAdjoint.of_nonneg hP).star_eq
  have hQsa : star Q = Q := (IsSelfAdjoint.of_nonneg hQ).star_eq
  ext i j
  rw [matStar_apply, opSysTensorCongr_apply, opSysTensorCongr_apply, tensorStar_sum]
  simp_rw [tensorStar_sum, tensorStar_smul, tensorStar_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hPuv : (⟨star (P v.1 u.1 : A), hS.star_mem (P v.1 u.1).2⟩ : S) = P u.1 v.1 :=
    Subtype.ext <| by
    simpa [CStarMatrix.star_apply] using congrArg (fun Z : CStarMatrix _ _ A ↦ Z u.1 v.1) hPsa
  have hQuv : star (Q v.2 u.2) = Q u.2 v.2 := by
    simpa [CStarMatrix.star_apply] using congrArg (fun Z : CStarMatrix _ _ B ↦ Z u.2 v.2) hQsa
  rw [hPuv, hQuv, star_mul, star_star]

private lemma cstar_eq_zero_of_forall_state {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] (c : C) (hc : ∀ f : C →ₚ[ℂ] ℂ, f 1 = 1 → f c = 0) : c = 0 := by
  by_cases hnt : Nontrivial C
  · have hst : ∀ φ ∈ TauCeti.stateSpace C, φ c = 0 := fun φ hφ ↦ by
      obtain ⟨f, -, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ
      exact hc f (TauCeti.map_one_of_mem_stateSpace hφ)
    exact le_antisymm (neg_nonneg.mp <| TauCeti.nonneg_iff_forall_stateSpace_nonneg.mpr fun φ hφ ↦
      by rw [map_neg, hst φ hφ, neg_zero])
      (TauCeti.nonneg_iff_forall_stateSpace_nonneg.mpr fun φ hφ ↦ by rw [hst φ hφ])
  · rw [not_nontrivial_iff_subsingleton] at hnt; exact Subsingleton.elim c 0

private def rank1UCP {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (h : C →ₚ[ℂ] ℂ) : C →CP CStarMatrix (Fin 1) (Fin 1) ℂ where
  toLinearMap :=
    { toFun := fun c ↦ CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ h c)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  map_cstarMatrix_nonneg' := fun l Y hY ↦ by
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro w
    have hY' := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hY (fun p ↦ w (p, 0) • (1 : C))
    have hsum : (∑ p : Fin l × Fin 1, ∑ q : Fin l × Fin 1,
          star (w p) * CStarMatrix.blockNonUnitalStarAlgEquiv
            (Y.map fun c ↦ CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ h c)) p q * w q) =
        h (∑ p : Fin l, ∑ q : Fin l, star (w (p, 0) • (1 : C)) * Y p q *
          (w (q, 0) • (1 : C))) := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one]
      simp only [map_sum, star_smul, star_one, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one, smul_smul, map_smul, smul_eq_mul,
        CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply,
        CStarMatrix.ofMatrix_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    exact hsum.symm ▸ map_nonneg h hY'

private lemma matStar_eq_of_mem_minCone {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A} (hS : PaperLib.Submodule.IsOperatorSystem S) {n : ℕ}
    {M : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)} (hM : M ∈ OpSysTensorMinCone S hS B n) :
    matStar hS M = M := by
  classical
  let prodFunc (f : A →ₚ[ℂ] ℂ) (g : B →ₚ[ℂ] ℂ) : (S ⊗[ℂ] B) →ₗ[ℂ] ℂ :=
    TensorProduct.lift
      ({ toFun := fun s : S ↦
           { toFun := fun b : B ↦ f s * g b
             map_add' := fun _ _ ↦ by simp [mul_add]
             map_smul' := fun _ _ ↦ by simp; ring }
         map_add' := fun _ _ ↦ by ext; simp [add_mul]
         map_smul' := fun _ _ ↦ by ext; simp; ring } : S →ₗ[ℂ] B →ₗ[ℂ] ℂ)
  have htensor_sep (z : S ⊗[ℂ] B)
      (hz : ∀ (f : A →ₚ[ℂ] ℂ) (g : B →ₚ[ℂ] ℂ), f 1 = 1 → g 1 = 1 → prodFunc f g z = 0) :
      z = 0 := by
    let bB := Module.Basis.ofVectorSpace ℂ B
    obtain ⟨U, hU⟩ := TensorProduct.exists_finset z
    let Tfin : Finset (Module.Basis.ofVectorSpaceIndex ℂ B) :=
      U.biUnion fun p ↦ (bB.repr p.2).support
    let coeff (j : Module.Basis.ofVectorSpaceIndex ℂ B) : S :=
      ∑ p ∈ U, (bB.repr p.2 j) • p.1
    have hz_eq : z = ∑ j ∈ Tfin, coeff j ⊗ₜ[ℂ] bB j := by
      rw [hU]
      have hterm (p : S × B) (hp : p ∈ U) :
          p.1 ⊗ₜ[ℂ] p.2 = ∑ j ∈ Tfin, ((bB.repr p.2 j) • p.1) ⊗ₜ[ℂ] bB j := by
        have hrep : p.2 = ∑ j ∈ Tfin, (bB.repr p.2 j) • bB j := by
          conv_lhs => rw [← bB.linearCombination_repr p.2]
          rw [Finsupp.linearCombination_apply, Finsupp.sum]
          refine Finset.sum_subset (fun j hj ↦ Finset.mem_biUnion.mpr ⟨p, hp, hj⟩) fun j _ hj ↦ ?_
          rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
        conv_lhs => rw [hrep]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ (TensorProduct.smul_tmul _ _ _).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ (TensorProduct.sum_tmul _ _ _).symm
    have hcoeff_zero (j : Module.Basis.ofVectorSpaceIndex ℂ B) (hj : j ∈ Tfin) : coeff j = 0 := by
      ext; refine cstar_eq_zero_of_forall_state (coeff j : A) fun f hf1 ↦ ?_
      have hb_zero : ∑ l ∈ Tfin, f (coeff l) • bB l = 0 := by
        refine cstar_eq_zero_of_forall_state _ fun g hg1 ↦ ?_
        have hfg := hz f g hf1 hg1
        rw [hz_eq, map_sum] at hfg
        simpa [prodFunc, map_sum, map_smul] using hfg
      exact (linearIndependent_iff'.mp bB.linearIndependent) Tfin (fun l ↦ f (coeff l))
        hb_zero j hj
    rw [hz_eq]
    exact Finset.sum_eq_zero fun j hj ↦ by rw [hcoeff_zero j hj, TensorProduct.zero_tmul]
  have hprod_star (f : A →ₚ[ℂ] ℂ) (g : B →ₚ[ℂ] ℂ) (z : S ⊗[ℂ] B) :
      prodFunc f g (tensorStar hS z) = star (prodFunc f g z) := by
    have hf_star (a : A) : f (star a) = star (f a) :=
      map_star_of_positive PaperLib.Submodule.isOperatorSystem_top
        (f.toLinearMap.comp (⊤ : Submodule ℂ A).subtype)
        (fun x hx ↦ map_nonneg f hx) (Submodule.mem_top (x := a))
    have hg_star (b : B) : g (star b) = star (g b) :=
      map_star_of_positive PaperLib.Submodule.isOperatorSystem_top
        (g.toLinearMap.comp (⊤ : Submodule ℂ B).subtype)
        (fun x hx ↦ map_nonneg g hx) (Submodule.mem_top (x := b))
    induction z using TensorProduct.inductionOn with
    | tmul s b =>
      change f (star (s : A)) * g (star b) = star (f (s : A) * g b)
      rw [hf_star, hg_star, star_mul, mul_comm]
    | add x y hx hy => rw [tensorStar_add, map_add, map_add, star_add, hx, hy]
  ext i j; rw [matStar_apply, ← sub_eq_zero]
  refine htensor_sep _ fun f g hf1 hg1 ↦ ?_
  let fCP := rank1UCP f; let ψ1 := rank1UCP g
  let φ1 : S →ₗ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ := fCP.toLinearMap.comp S.subtype
  have hφ1_ucp : S.IsUCPOn hS φ1 :=
    ⟨by ext a b; fin_cases a; fin_cases b; change f 1 = (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) 0 0
        simpa [CStarMatrix.one_apply] using hf1,
     fun m X hX ↦ (show X.map φ1 = (X.map S.subtype).map fCP by ext; rfl) ▸
       fCP.map_cstarMatrix_nonneg (X.map S.subtype) hX⟩
  have hψ1_one : ψ1 1 = 1 := by
    ext a b; fin_cases a; fin_cases b; change g 1 = (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) 0 0
    simpa [CStarMatrix.one_apply] using hg1
  have hentry := congrArg (fun X : CStarMatrix _ _ ℂ ↦ X (i, 0, 0) (j, 0, 0))
    (IsSelfAdjoint.of_nonneg (hM 1 1 φ1 ψ1 hφ1_ucp hψ1_one)).star_eq
  rw [CStarMatrix.star_apply] at hentry
  rw [map_sub, sub_eq_zero, hprod_star]; exact hentry

private lemma smul_mem_algMaxCone {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A} {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {X : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)} (hX : X ∈ OpSysTensorAlgMaxCone S B n) :
    (r : ℂ) • X ∈ OpSysTensorAlgMaxCone S B n := by
  refine AddSubmonoid.closure_induction ?_ (by rw [smul_zero]; exact zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [smul_add]; exact add_mem h₁ h₂) hX
  rintro _ ⟨p, q, P, Q, α, hP, hQ, rfl⟩
  refine AddSubmonoid.subset_closure ⟨p, q, P, Q, (Real.sqrt r : ℂ) • α, hP, hQ, ?_⟩
  ext i j; simp only [CStarMatrix.smul_apply, opSysTensorCongr_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1; rw [star_mul, Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hr
  rw [← hsq]; ring

private lemma opSysTensorUnit_mem_algMaxCone {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S)
    (B : Type*) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (n : ℕ) :
    opSysTensorUnit S hS B n ∈ OpSysTensorAlgMaxCone S B n := by
  let P : CStarMatrix (Fin n) (Fin n) S :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin n ↦ ⟨1, hS.one_mem⟩)
  let α : Matrix (Fin n × Fin 1) (Fin n) ℂ := Matrix.of fun u j ↦ if u.1 = j then 1 else 0
  have hP : 0 ≤ P.map S.subtype :=
    (show P.map S.subtype = 1 by ext i j; by_cases hij : i =
      j <;> simp [P, CStarMatrix.one_apply, hij]) ▸
      zero_le_one
  refine AddSubmonoid.subset_closure ⟨n, 1, P, (1 : CStarMatrix (Fin 1) (Fin 1) B), α, hP,
    zero_le_one, ?_⟩
  ext i j
  simp only [opSysTensorCongr_apply, Fintype.sum_prod_type, Fin.sum_univ_one, α, Matrix.of_apply]
  rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha]) (fun hi ↦ absurd (Finset.mem_univ i) hi),
    Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (fun hj ↦ absurd (Finset.mem_univ j) hj),
    opSysTensorUnit_apply]
  by_cases hij : i = j <;> [ (subst hij; simp [P]) ; simp [P, hij] ]

private def singleEntry {E : Type*} [Zero E] {n : ℕ} (i j : Fin n) (z : E) :
    CStarMatrix (Fin n) (Fin n) E :=
  CStarMatrix.ofMatrix (Matrix.of fun u v ↦ if u = i ∧ v = j then z else 0)

private lemma singleEntry_apply {E : Type*} [Zero E] {n : ℕ} (i j u v : Fin n) (z : E) :
    singleEntry i j z u v = if u = i ∧ v = j then z else 0 := rfl

private lemma singleEntry_tmul_pair_add_unit_mem {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A} (hS : PaperLib.Submodule.IsOperatorSystem S) {n : ℕ} (i j : Fin n) (x : S)
      (y : B) :
    ∃ r : ℝ, 0 < r ∧
      singleEntry i j (x ⊗ₜ[ℂ] y) +
      singleEntry j i (tensorStar hS (x ⊗ₜ[ℂ] y)) +
      (r : ℂ) • opSysTensorUnit S hS B n ∈ OpSysTensorAlgMaxCone S B n := by
  classical
  let r₁ : ℝ := max 1 ‖(x : A)‖; let r₂ : ℝ := max 1 ‖y‖
  have hr₁ : 0 < r₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hr₂ : 0 < r₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let s : S := ((r₁⁻¹ : ℝ) : ℂ) • x; let b : B := ((r₂⁻¹ : ℝ) : ℂ) • y
  have hs : ‖(s : A)‖ ≤ 1 := by
    change ‖((r₁⁻¹ : ℝ) : ℂ) • (x : A)‖ ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr₁.le)]
    exact (inv_mul_le_one₀ hr₁).mpr (le_max_right _ _)
  have hb : ‖b‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr₂.le)]
    exact (inv_mul_le_one₀ hr₂).mpr (le_max_right _ _)
  let P₁ : CStarMatrix (Fin 2) (Fin 2) S :=
    CStarMatrix.twoByTwo ⟨1, hS.one_mem⟩ s ⟨star (s : A), hS.star_mem s.2⟩ ⟨1, hS.one_mem⟩
  let P₂ : CStarMatrix (Fin 2) (Fin 2) S :=
    CStarMatrix.twoByTwo ⟨1, hS.one_mem⟩ (-s) ⟨star (-s : A), hS.star_mem (-s).2⟩ ⟨1, hS.one_mem⟩
  let Q₁ : CStarMatrix (Fin 2) (Fin 2) B := CStarMatrix.twoByTwo 1 b (star b) 1
  let Q₂ : CStarMatrix (Fin 2) (Fin 2) B := CStarMatrix.twoByTwo 1 (-b) (star (-b)) 1
  have hP₁ : 0 ≤ P₁.map S.subtype :=
    (show P₁.map S.subtype = CStarMatrix.twoByTwo 1 (s : A) (star (s : A)) 1 by
      ext u v; fin_cases u <;> fin_cases v <;> rfl) ▸
      (CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one (s : A)).mpr hs
  have hP₂ : 0 ≤ P₂.map S.subtype :=
    (show P₂.map S.subtype = CStarMatrix.twoByTwo 1 (-(s : A)) (star (-(s : A))) 1 by
      ext u v; fin_cases u <;> fin_cases v <;> rfl) ▸
      (CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one _).mpr (by simpa using hs)
  have hQ₁ : 0 ≤ Q₁ := (CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one b).mpr hb
  have hQ₂ : 0 ≤ Q₂ :=
    (CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one (-b)).mpr (by simpa using hb)
  let α : Matrix (Fin 2 × Fin 2) (Fin n) ℂ := Matrix.of fun u k ↦
    (if u = (0, 0) ∧ k = i then 1 else 0) + (if u = (1, 1) ∧ k = j then 1 else 0)
  have hbase : opSysTensorCongr P₁ Q₁ α + opSysTensorCongr P₂ Q₂ α ∈
      OpSysTensorAlgMaxCone S B n :=
    add_mem (AddSubmonoid.subset_closure ⟨2, 2, P₁, Q₁, α, hP₁, hQ₁, rfl⟩)
      (AddSubmonoid.subset_closure ⟨2, 2, P₂, Q₂, α, hP₂, hQ₂, rfl⟩)
  let cDiag : Fin n → ℝ := fun u ↦ 4 - (if u = i then 1 else 0) - (if u = j then 1 else 0)
  have hcDiag_nn (u : Fin n) : 0 ≤ cDiag u := by dsimp only [cDiag]; split_ifs <;> norm_num
  let Pd : CStarMatrix (Fin n) (Fin n) S :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun u : Fin n ↦ ((cDiag u : ℝ) : ℂ) • ⟨1, hS.one_mem⟩)
  have hPd : 0 ≤ Pd.map S.subtype := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro w
    have hsum : (∑ u : Fin n, ∑ v : Fin n, star (w u) * (Pd.map S.subtype) u v * w v) =
        ∑ u : Fin n, cDiag u • (star (w u) * w u) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single u (fun v _ hv ↦ by simp [Pd, Matrix.diagonal_apply_ne _ hv.symm])
        (fun h ↦ absurd (Finset.mem_univ u) h)]
      simp [Pd, Matrix.diagonal_apply_eq]
    rw [hsum]; exact Finset.sum_nonneg fun u _ ↦ smul_nonneg (hcDiag_nn u) (star_mul_self_nonneg _)
  let β : Matrix (Fin n × Fin 1) (Fin n) ℂ := Matrix.of fun u k ↦ if u.1 = k then 1 else 0
  let r : ℝ := r₁ * r₂
  have hr : 0 < r := mul_pos hr₁ hr₂
  refine ⟨4 * r, by positivity, ?_⟩
  have hcomb : ((r / 2 : ℝ) : ℂ) • (opSysTensorCongr P₁ Q₁ α + opSysTensorCongr P₂ Q₂ α) +
      (r : ℂ) • opSysTensorCongr Pd (1 : CStarMatrix (Fin 1) (Fin 1) B) β ∈
      OpSysTensorAlgMaxCone S B n :=
    add_mem (smul_mem_algMaxCone (r := r / 2) (by positivity) hbase)
      (smul_mem_algMaxCone (r := r) hr.le
        (AddSubmonoid.subset_closure ⟨n, 1, Pd, 1, β, hPd, zero_le_one, rfl⟩))
  have heq : ((r / 2 : ℝ) : ℂ) • (opSysTensorCongr P₁ Q₁ α + opSysTensorCongr P₂ Q₂ α) +
      (r : ℂ) • opSysTensorCongr Pd (1 : CStarMatrix (Fin 1) (Fin 1) B) β =
      singleEntry i j (x ⊗ₜ[ℂ] y) + singleEntry j i (tensorStar hS (x ⊗ₜ[ℂ] y)) +
      ((4 * r : ℝ) : ℂ) • opSysTensorUnit S hS B n := by
    have h1s : (r : ℂ) • (s ⊗ₜ[ℂ] b) = x ⊗ₜ[ℂ] y := by
      have hsr : ((r₁ : ℝ) : ℂ) • s = x := by
        ext; change ((r₁ : ℝ) : ℂ) • (((r₁⁻¹ : ℝ) : ℂ) • (x : A)) = (x : A)
        rw [smul_smul]; norm_cast; rw [mul_inv_cancel₀ hr₁.ne', one_smul]
      have hbr : ((r₂ : ℝ) : ℂ) • b = y := by
        change ((r₂ : ℝ) : ℂ) • (((r₂⁻¹ : ℝ) : ℂ) • y) = y
        rw [smul_smul]; norm_cast; rw [mul_inv_cancel₀ hr₂.ne', one_smul]
      rw [Complex.ofReal_mul, mul_smul, ← TensorProduct.tmul_smul, hbr, ← TensorProduct.smul_tmul']
      exact congrArg (· ⊗ₜ[ℂ] y) hsr
    have h1ss : (r : ℂ) • ((⟨star (s : A), hS.star_mem s.2⟩ : S) ⊗ₜ[ℂ] star b) =
        tensorStar hS (x ⊗ₜ[ℂ] y) := by
      rw [← tensorStar_tmul hS s b, ← h1s, tensorStar_smul]; simp [Complex.conj_ofReal]
    have hneg1 : (-s) ⊗ₜ[ℂ] (-b) = s ⊗ₜ[ℂ] b := by
      rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
    have hneg2 : (⟨star (-s : A), hS.star_mem (-s).2⟩ : S) ⊗ₜ[ℂ] star (-b) =
        ⟨star (s : A), hS.star_mem s.2⟩ ⊗ₜ[ℂ] star b := by
      rw [show (⟨star (-s : A), hS.star_mem (-s).2⟩ : S) = -⟨star (s : A), hS.star_mem s.2⟩ by
        ext; simp, star_neg, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
    ext u v
    have hPd_uv : opSysTensorCongr Pd (1 : CStarMatrix (Fin 1) (Fin 1) B) β u v =
        if u = v then ((cDiag u : ℝ) : ℂ) • ((⟨1, hS.one_mem⟩ : S) ⊗ₜ[ℂ] (1 : B)) else 0 := by
      simp only [opSysTensorCongr_apply, Fintype.sum_prod_type, Fin.sum_univ_one, β,
        Matrix.of_apply]
      rw [Finset.sum_eq_single u (fun _ _ ha ↦ by simp [ha]) (fun h ↦ absurd (Finset.mem_univ u) h),
        Finset.sum_eq_single v (fun _ _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ v) h)]
      by_cases huv : u = v <;> [ (subst huv; simp [Pd, TensorProduct.smul_tmul']) ; simp [Pd, huv] ]
    have hbase_uv : (opSysTensorCongr P₁ Q₁ α + opSysTensorCongr P₂ Q₂ α) u v =
        (if u = i ∧ v = i then (2 : ℂ) • ((⟨1, hS.one_mem⟩ : S) ⊗ₜ[ℂ] (1 : B)) else 0) +
        (if u = j ∧ v = j then (2 : ℂ) • ((⟨1, hS.one_mem⟩ : S) ⊗ₜ[ℂ] (1 : B)) else 0) +
        (if u = i ∧ v = j then (2 : ℂ) • (s ⊗ₜ[ℂ] b) else 0) +
        (if u = j ∧ v = i then
          (2 : ℂ) • (⟨star (s : A), hS.star_mem s.2⟩ ⊗ₜ[ℂ] star b) else 0) := by
      let u0 : Fin 2 × Fin 2 := (0, 0); let u1 : Fin 2 × Fin 2 := (1, 1)
      have hα_zero : ∀ p : Fin 2 × Fin 2, p ≠ u0 → p ≠ u1 → ∀ k : Fin n, α p k = 0 :=
        fun p hp0 hp1 k ↦ by simp [α, u0, u1, hp0, hp1]
      have hsum_alpha (P : CStarMatrix (Fin 2) (Fin 2) S) (Q : CStarMatrix (Fin 2) (Fin 2) B) :
          opSysTensorCongr P Q α u v =
            (star (α u0 u) * α u0 v) • (P 0 0 ⊗ₜ[ℂ] Q 0 0) +
            (star (α u0 u) * α u1 v) • (P 0 1 ⊗ₜ[ℂ] Q 0 1) +
            (star (α u1 u) * α u0 v) • (P 1 0 ⊗ₜ[ℂ] Q 1 0) +
            (star (α u1 u) * α u1 v) • (P 1 1 ⊗ₜ[ℂ] Q 1 1) := by
        rw [opSysTensorCongr_apply,
          ← Finset.sum_subset (s₁ := ({u0, u1} : Finset (Fin 2 × Fin 2))) (Finset.subset_univ _)
            (fun p _ hp ↦ Finset.sum_eq_zero fun _ _ ↦ by
              simp [hα_zero p (fun h ↦ hp (by simp [h])) (fun h ↦ hp (by simp [h])) u])]
        rw [Finset.sum_congr rfl fun p _ ↦
          (Finset.sum_subset (s₁ := ({u0, u1} : Finset (Fin 2 × Fin 2))) (Finset.subset_univ _)
            fun q _ hq ↦ by
              simp [hα_zero q (fun h ↦ hq (by simp [h])) (fun h ↦ hq (by simp [h])) v]).symm]
        rw [Finset.sum_pair (show u0 ≠ u1 by decide), Finset.sum_pair (show u0 ≠ u1 by decide),
          Finset.sum_pair (show u0 ≠ u1 by decide)]
        dsimp only [u0, u1]; abel
      rw [CStarMatrix.add_apply, hsum_alpha P₁ Q₁, hsum_alpha P₂ Q₂]
      have hpair (p q : Prop) [Decidable p] [Decidable q] (z : S ⊗[ℂ] B) :
          (star (if p then (1 : ℂ) else 0) * if q then (1 : ℂ) else 0) • z +
            (star (if p then (1 : ℂ) else 0) * if q then (1 : ℂ) else 0) • z =
            if p ∧ q then (2 : ℂ) • z else 0 := by
        by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, two_smul]
      change ((star (α u0 u) * α u0 v) • (⟨1, hS.one_mem⟩ ⊗ₜ[ℂ] (1 : B)) +
          (star (α u0 u) * α u1 v) • (s ⊗ₜ[ℂ] b) +
          (star (α u1 u) * α u0 v) • (⟨star (s : A), hS.star_mem s.2⟩ ⊗ₜ[ℂ] star b) +
          (star (α u1 u) * α u1 v) • (⟨1, hS.one_mem⟩ ⊗ₜ[ℂ] (1 : B))) +
        ((star (α u0 u) * α u0 v) • (⟨1, hS.one_mem⟩ ⊗ₜ[ℂ] (1 : B)) +
          (star (α u0 u) * α u1 v) • ((-s) ⊗ₜ[ℂ] (-b)) +
          (star (α u1 u) * α u0 v) • (⟨star (-s : A), hS.star_mem (-s).2⟩ ⊗ₜ[ℂ] star (-b)) +
          (star (α u1 u) * α u1 v) • (⟨1, hS.one_mem⟩ ⊗ₜ[ℂ] (1 : B))) = _
      rw [hneg1, hneg2]
      have hα_apply : α u0 u = (if u = i then 1 else 0) ∧ α u0 v = (if v = i then 1 else 0) ∧
          α u1 u = (if u = j then 1 else 0) ∧ α u1 v = (if v = j then 1 else 0) := by
        simp [α, u0, u1]
      rw [hα_apply.1, hα_apply.2.1, hα_apply.2.2.1, hα_apply.2.2.2,
        show ∀ a₁ b₁ c₁ d₁ : S ⊗[ℂ] B, (a₁ + b₁ + c₁ + d₁) + (a₁ + b₁ + c₁ + d₁) =
          (a₁ + a₁) + (d₁ + d₁) + (b₁ + b₁) + (c₁ + c₁) by intros; abel,
        hpair, hpair, hpair, hpair]
    simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, hbase_uv, hPd_uv,
      singleEntry_apply, opSysTensorUnit_apply]
    have hsmul_if (p : Prop) [Decidable p] (z : S ⊗[ℂ] B) :
        ((r / 2 : ℝ) : ℂ) • (if p then (2 : ℂ) • z else 0) = if p then (r : ℂ) • z else 0 := by
      split_ifs <;> [ (rw [smul_smul]; congr 1; push_cast; ring) ; simp ]
    simp only [smul_add, hsmul_if, h1s, h1ss]
    by_cases huv : u = v
    · subst huv; simp only [↓reduceIte]
      set e1 : S ⊗[ℂ] B := (⟨1, hS.one_mem⟩ : S) ⊗ₜ[ℂ] (1 : B)
      have hdiag_coeff :
          (if u = i ∧ u = i then (r : ℂ) else 0) + (if u = j ∧ u = j then (r : ℂ) else 0) +
            ((r : ℂ) * (cDiag u : ℂ)) = ((4 * r : ℝ) : ℂ) := by
        by_cases hui : u = i <;> by_cases huj : u = j <;> by_cases hij : i = j <;>
          simp [hui, huj, hij, Ne.symm, cDiag] <;> ring
      have hdiag_vec :
          ((if u = i ∧ u = i then (r : ℂ) • e1 else 0) +
            (if u = j ∧ u = j then (r : ℂ) • e1 else 0)) +
            (r : ℂ) • ((cDiag u : ℂ) • e1) = ((4 * r : ℝ) : ℂ) • e1 := by
        rw [← hdiag_coeff, add_smul, add_smul, smul_smul]
        congr 1; congr 1 <;> (split_ifs <;> simp only [zero_smul])
      rw [show ∀ a₁ b₁ c₁ d₁ e₁ : S ⊗[ℂ] B, a₁ + b₁ + c₁ + d₁ + e₁ = (a₁ + b₁ + e₁) + (c₁ + d₁) by
        intros; abel, hdiag_vec]; abel
    · have h1 : ¬ (u = i ∧ v = i) := fun h ↦ huv (h.1.trans h.2.symm)
      have h2 : ¬ (u = j ∧ v = j) := fun h ↦ huv (h.1.trans h.2.symm)
      simp only [huv, h1, h2, ↓reduceIte, smul_zero, add_zero, zero_add]
  exact heq ▸ hcomb

private lemma hermitian_add_unit_mem_algMaxCone {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A} (hS : PaperLib.Submodule.IsOperatorSystem S) {n : ℕ}
    (X : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) (hX : matStar hS X = X) :
    ∃ R : ℝ, 0 < R ∧ X + (R : ℂ) • opSysTensorUnit S hS B n ∈ OpSysTensorAlgMaxCone S B n := by
  classical
  choose U hU using fun i j : Fin n ↦ TensorProduct.exists_finset (X i j)
  choose rPair hrPair_pos hrPair_mem using fun (i j : Fin n) (p : S × B) ↦
    singleEntry_tmul_pair_add_unit_mem hS i j p.1 p.2
  let R₀ : ℝ := ∑ i : Fin n, ∑ j : Fin n, ∑ p ∈ U i j, rPair i j p
  have hR₀ : 0 ≤ R₀ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun p _ ↦ (hrPair_pos i j p).le
  have hsum : (∑ i : Fin n, ∑ j : Fin n, ∑ p ∈ U i j,
      (singleEntry i j (p.1 ⊗ₜ[ℂ] p.2) + singleEntry j i (tensorStar hS (p.1 ⊗ₜ[ℂ] p.2)) +
       (rPair i j p : ℂ) • opSysTensorUnit S hS B n)) ∈ OpSysTensorAlgMaxCone S B n :=
    sum_mem fun i _ ↦ sum_mem fun j _ ↦ sum_mem fun p _ ↦ hrPair_mem i j p
  have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, ∑ p ∈ U i j,
      (singleEntry i j (p.1 ⊗ₜ[ℂ] p.2) + singleEntry j i (tensorStar hS (p.1 ⊗ₜ[ℂ] p.2)) +
       (rPair i j p : ℂ) • opSysTensorUnit S hS B n)) =
      (2 : ℂ) • X + (R₀ : ℂ) • opSysTensorUnit S hS B n := by
    ext u v
    simp only [CStarMatrix.sum_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply,
      singleEntry_apply, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ p ∈ U i j,
        if u = i ∧ v = j then p.1 ⊗ₜ[ℂ] p.2 else 0) = X u v := by
      rw [Finset.sum_eq_single u (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦
            Finset.sum_eq_zero fun p _ ↦ by simp [hi.symm])
          (fun h ↦ absurd (Finset.mem_univ u) h),
        Finset.sum_eq_single v (fun j _ hj ↦ Finset.sum_eq_zero fun p _ ↦ by simp [hj.symm])
          (fun h ↦ absurd (Finset.mem_univ v) h)]
      simpa using (hU u v).symm
    have h2 : (∑ i : Fin n, ∑ j : Fin n, ∑ p ∈ U i j,
        if u = j ∧ v = i then tensorStar hS (p.1 ⊗ₜ[ℂ] p.2) else 0) = X u v := by
      rw [Finset.sum_eq_single v (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦
            Finset.sum_eq_zero fun p _ ↦ by simp [hi.symm])
          (fun h ↦ absurd (Finset.mem_univ v) h),
        Finset.sum_eq_single u (fun j _ hj ↦ Finset.sum_eq_zero fun p _ ↦ by simp [hj.symm])
          (fun h ↦ absurd (Finset.mem_univ u) h)]
      simp only [and_self, ↓reduceIte]
      rw [← tensorStar_sum, ← hU v u]
      have := congrArg (fun Z : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) ↦ Z u v) hX
      simpa [matStar_apply] using this
    have h3 : (∑ i : Fin n, ∑ j : Fin n, ∑ p ∈ U i j,
        (rPair i j p : ℂ) • opSysTensorUnit S hS B n u v) =
        (R₀ : ℂ) • opSysTensorUnit S hS B n u v := by
      simp_rw [← Finset.sum_smul]; congr 1; simp [R₀]
    rw [h1, h2, h3, two_smul]
  have hhalf : ((2⁻¹ : ℝ) : ℂ) • ((2 : ℂ) • X + (R₀ : ℂ) • opSysTensorUnit S hS B n) ∈
      OpSysTensorAlgMaxCone S B n :=
    smul_mem_algMaxCone (by positivity) (hsum_eq ▸ hsum)
  refine ⟨R₀ / 2 + 1, by linarith, ?_⟩
  have hadd := add_mem hhalf (opSysTensorUnit_mem_algMaxCone S hS B n)
  have hfin : ((2⁻¹ : ℝ) : ℂ) • ((2 : ℂ) • X + (R₀ : ℂ) • opSysTensorUnit S hS B n) +
      opSysTensorUnit S hS B n =
      X + ((R₀ / 2 + 1 : ℝ) : ℂ) • opSysTensorUnit S hS B n := by
    rw [smul_add, smul_smul, smul_smul, add_assoc]
    have hc1 : ((2⁻¹ : ℝ) : ℂ) * (2 : ℂ) = 1 := by push_cast; ring
    have hc2 : (((2⁻¹ : ℝ) : ℂ) * (R₀ : ℂ)) • opSysTensorUnit S hS B n +
        opSysTensorUnit S hS B n = ((R₀ / 2 + 1 : ℝ) : ℂ) • opSysTensorUnit S hS B n := by
      conv_lhs => rhs; rw [← one_smul ℂ (opSysTensorUnit S hS B n)]
      rw [← add_smul]; congr 1; push_cast; ring
    rw [hc1, one_smul, hc2]
  exact hfin ▸ hadd

private lemma exists_real_separating_functional_of_core {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : PointedCone ℝ V) (e : V) (he_core : ∀ x : V, ∃ t : ℝ, 0 < t ∧ e + t • x ∈ C)
    {xM : V} {ε : ℝ} (hε : 0 < ε) (hx₀ : xM + ε • e ∉ (C : Set V)) :
    ∃ f : V →ₗ[ℝ] ℝ, (∀ c ∈ C, 0 ≤ f c) ∧ f xM < 0 := by
  have heC : e ∈ C := by obtain ⟨t, -, ht⟩ := he_core 0; simpa only [smul_zero, add_zero] using ht
  let S0 : Set V := {y | e + y ∈ C ∧ e - y ∈ C}
  have hS0_zero : (0 : V) ∈ S0 := ⟨by simpa only [add_zero] using heC,
    by simpa only [sub_zero] using heC⟩
  have hS0_conv : Convex ℝ S0 := fun x hx y hy a b ha hb hab ↦ ⟨
    (show a • (e + x) + b • (e + y) = e + (a • x + b • y) by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]) ▸
      C.convex hx.1 hy.1 ha hb hab,
    (show a • (e - x) + b • (e - y) = e - (a • x + b • y) by
      simp only [sub_eq_add_neg, smul_add, smul_neg]
      rw [add_add_add_comm, ← add_smul, hab, one_smul, neg_add]) ▸
      C.convex hx.2 hy.2 ha hb hab⟩
  have hS0_bal : Balanced ℝ S0 := (balanced_iff_neg_mem hS0_conv).mpr fun y hy ↦
    ⟨by simpa [sub_eq_add_neg] using hy.2, by simpa [sub_neg_eq_add] using hy.1⟩
  have hS0_abs : Absorbent ℝ S0 := absorbent_iff_eventually_nhdsNE_zero.mpr fun x ↦ by
    obtain ⟨t₁, ht₁, h1⟩ := he_core x; obtain ⟨t₂, ht₂, h2⟩ := he_core (-x)
    set t₀ := min t₁ t₂; have ht₀ : 0 < t₀ := lt_min ht₁ ht₂
    have ht₀_mem : t₀ • x ∈ S0 := ⟨
      (show (t₀ / t₁) • (e + t₁ • x) + (1 - t₀ / t₁) • e = e + t₀ • x by
        rw [smul_add, smul_smul, div_mul_cancel₀ _ ht₁.ne', add_right_comm, ← add_smul]; simp) ▸
        C.convex h1 heC (div_nonneg ht₀.le ht₁.le)
          (sub_nonneg.mpr ((div_le_one ht₁).mpr (min_le_left t₁ t₂))) (by ring),
      (show (t₀ / t₂) • (e + t₂ • (-x)) + (1 - t₀ / t₂) • e = e - t₀ • x by
        rw [smul_add, smul_smul, div_mul_cancel₀ _ ht₂.ne', add_right_comm, ← add_smul]
        simp [sub_eq_add_neg]) ▸
        C.convex h2 heC (div_nonneg ht₀.le ht₂.le)
          (sub_nonneg.mpr ((div_le_one ht₂).mpr (min_le_right t₁ t₂))) (by ring)⟩
    refine Filter.mem_of_superset (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 ht₀)) fun c hc ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hc
    have hle : ‖c / t₀‖ ≤ 1 := by
      rw [norm_div, Real.norm_of_nonneg ht₀.le]; exact (div_le_one ht₀).mpr hc.le
    simpa [smul_smul, div_mul_cancel₀ _ ht₀.ne'] using hS0_bal (c / t₀) hle ⟨t₀ • x, ht₀_mem, rfl⟩
  let p : Seminorm ℝ V := gaugeSeminorm hS0_bal hS0_conv hS0_abs
  let fam : SeminormFamily ℝ V Unit := fun _ ↦ p
  let _ : TopologicalSpace V := fam.moduleFilterBasis.topology
  have hwp : WithSeminorms fam := ⟨rfl⟩
  have := hwp.isTopologicalAddGroup; have := hwp.continuousSMul; have := hwp.toLocallyConvexSpace
  have hp_cont : Continuous p := hwp.continuous_seminorm ()
  have hadd_int (c : V) (hc : c ∈ C) (δ : ℝ) (hδ : 0 < δ) : c + δ • e ∈ interior (C : Set V) := by
    refine mem_interior.mpr ⟨{z | p (z - (c + δ • e)) < δ}, fun z hz ↦ ?_,
      isOpen_Iio.preimage (hp_cont.comp (continuous_id.sub continuous_const)),
      by change p ((c + δ • e) - (c + δ • e)) < δ; rw [sub_self, map_zero]; exact hδ⟩
    let y : V := δ⁻¹ • (z - (c + δ • e))
    have hpy : p y < 1 := by
      change p (δ⁻¹ • (z - (c + δ • e))) < 1
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      exact (inv_mul_lt_iff₀ hδ).mpr (by simpa using hz)
    have hyS0 : y ∈ S0 := setOfPred_gauge_lt_one_subset_self hS0_conv hS0_zero hS0_abs hpy
    have hz_eq : c + δ • (e + y) = z := by
      simp only [y, smul_add, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]; abel
    exact hz_eq ▸ C.add_mem hc (C.smul_mem hδ.le hyS0.1)
  have he_int : e ∈ interior (C : Set V) := by simpa using hadd_int 0 C.zero_mem 1 zero_lt_one
  let x₀ : V := xM + ε • e
  obtain ⟨g, hg⟩ := geometric_hahn_banach_open_point C.convex.interior isOpen_interior
    (fun h ↦ hx₀ (interior_subset h))
  let f : V →ₗ[ℝ] ℝ := -g.toLinearMap
  have hf_lt : ∀ y ∈ interior (C : Set V), f x₀ < f y := fun y hy ↦ by
    change -g x₀ < -g y; linarith [hg y hy]
  have hf_nn : ∀ c ∈ C, 0 ≤ f c := fun c hc ↦ by
    by_contra hneg; push Not at hneg
    have hlt_e : f x₀ < f e := hf_lt e he_int
    let t : ℝ := (f e - f x₀ + 1) / (-f c)
    have ht : 0 < t := div_pos (by linarith) (neg_pos.mpr hneg)
    have hmem : t • c + (1 : ℝ) • e ∈ interior (C : Set V) :=
      hadd_int (t • c) (C.smul_mem ht.le hc) 1 zero_lt_one
    have hlt : f x₀ < t * f c + f e :=
      (hf_lt _ hmem).trans_eq (by rw [one_smul, map_add, map_smul, smul_eq_mul])
    have hmul : t * f c = -(f e - f x₀ + 1) := by dsimp only [t]; field_simp [ne_of_lt hneg]
    linarith
  have hf_x₀ : f x₀ ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hfe : 0 ≤ f e := hf_nn e (interior_subset he_int)
    let δ : ℝ := f x₀ / (f e + 1)
    have hmem : δ • e ∈ interior (C : Set V) := by
      simpa using hadd_int 0 C.zero_mem δ (div_pos hpos (by linarith))
    have hlt : f x₀ < δ * f e := (hf_lt _ hmem).trans_eq (by rw [map_smul, smul_eq_mul])
    have hmul : δ * f e < f x₀ := by
      calc δ * f e = f x₀ * (f e / (f e + 1)) := by dsimp only [δ]; ring
        _ < f x₀ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith)) hpos
        _ = f x₀ := mul_one _
    linarith
  refine ⟨f, hf_nn, ?_⟩
  have hfe : 0 ≤ f e := hf_nn e (interior_subset he_int)
  have hlt_e : f x₀ < f e := hf_lt e he_int
  have hx₀_eq : f x₀ = f xM + ε * f e := by
    change f (xM + ε • e) = _; rw [map_add, map_smul, smul_eq_mul]
  rcases eq_or_lt_of_le hfe with h0 | hpos
  · rw [← h0, mul_zero, add_zero] at hx₀_eq; linarith
  · nlinarith

private lemma exists_separating_functional_of_not_mem_maxCone {A B : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A} (hS : PaperLib.Submodule.IsOperatorSystem S) {n : ℕ}
    {M : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)} (hM_sa : matStar hS M = M)
    (hM_not : M ∉ OpSysTensorMaxCone S hS B n) :
    ∃ fC : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) →ₗ[ℂ] ℂ,
      (∀ X ∈ OpSysTensorAlgMaxCone S B n, 0 ≤ fC X) ∧ (fC M).re < 0 := by
  let V : Submodule ℝ (CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) :=
    { carrier := {X | matStar hS X = X}
      add_mem' := fun hx hy ↦ by change matStar hS _ = _; rw [matStar_add, hx, hy]
      zero_mem' := matStar_zero hS
      smul_mem' := fun r x hx ↦ by
        change matStar hS ((r : ℂ) • x) = (r : ℂ) • x
        rw [matStar_smul, Complex.star_def, Complex.conj_ofReal, hx] }
  let C : PointedCone ℝ V :=
    { carrier := {x : V | (x : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) ∈
        OpSysTensorAlgMaxCone S B n}
      zero_mem' := by
        change (0 : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) ∈ OpSysTensorAlgMaxCone S B n
        exact zero_mem _
      add_mem' := fun {a b} hx hy ↦ by
        change (a.1 + b.1) ∈ OpSysTensorAlgMaxCone S B n; exact add_mem hx hy
      smul_mem' := fun c _ hx ↦ smul_mem_algMaxCone c.2 hx }
  let e : V := ⟨opSysTensorUnit S hS B n, matStar_opSysTensorUnit hS n⟩
  have he_core : ∀ x : V, ∃ t : ℝ, 0 < t ∧ e + t • x ∈ C := fun x ↦ by
    obtain ⟨R, hR, hmem⟩ := hermitian_add_unit_mem_algMaxCone hS x.1 x.2
    refine ⟨R⁻¹, inv_pos.mpr hR, ?_⟩
    have heq : ((R⁻¹ : ℝ) : ℂ) • (x.1 + (R : ℂ) • opSysTensorUnit S hS B n) =
        ((e + R⁻¹ • x : V) : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) := by
      change ((R⁻¹ : ℝ) : ℂ) • (x.1 + (R : ℂ) • opSysTensorUnit S hS B n) =
        opSysTensorUnit S hS B n + ((R⁻¹ : ℝ) : ℂ) • x.1
      rw [smul_add, smul_smul, show ((R⁻¹ : ℝ) : ℂ) * (R : ℂ) = 1 by
        exact_mod_cast inv_mul_cancel₀ hR.ne', one_smul, add_comm]
    change ((e + R⁻¹ • x : V) : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) ∈
      OpSysTensorAlgMaxCone S B n
    rw [← heq]; exact smul_mem_algMaxCone (inv_nonneg.mpr hR.le) hmem
  simp only [mem_opSysTensorMaxCone_iff, not_forall] at hM_not
  obtain ⟨ε, hε, hMε⟩ := hM_not
  obtain ⟨f, hf_nn, hf_M⟩ :=
    exists_real_separating_functional_of_core C e he_core hε (xM := (⟨M, hM_sa⟩ : V)) hMε
  let reP (X : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) : V :=
    ⟨((2⁻¹ : ℝ) : ℂ) • (X + matStar hS X), by
      change matStar hS (((2⁻¹ : ℝ) : ℂ) • (X + matStar hS X)) = _
      rw [matStar_smul, Complex.star_def, Complex.conj_ofReal, matStar_add,
        matStar_involutive, add_comm]⟩
  let imP (X : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) : V :=
    ⟨(-(Complex.I / 2)) • (X - matStar hS X), by
      change matStar hS ((-(Complex.I / 2)) • (X - matStar hS X)) = _
      rw [matStar_smul, matStar_sub, matStar_involutive,
        show star (-(Complex.I / 2)) = Complex.I / 2 by simp; ring,
        ← neg_sub X (matStar hS X), smul_neg, ← neg_smul]⟩
  have hreP_add (X Y) : reP (X + Y) = reP X + reP Y := Subtype.ext <| by
    change ((2⁻¹ : ℝ) : ℂ) • ((X + Y) + matStar hS (X + Y)) =
      ((2⁻¹ : ℝ) : ℂ) • (X + matStar hS X) + ((2⁻¹ : ℝ) : ℂ) • (Y + matStar hS Y)
    rw [matStar_add, show X + Y + (matStar hS X + matStar hS Y) =
      (X + matStar hS X) + (Y + matStar hS Y) by abel, smul_add]
  have himP_add (X Y) : imP (X + Y) = imP X + imP Y := Subtype.ext <| by
    change (-(Complex.I / 2)) • ((X + Y) - matStar hS (X + Y)) =
      (-(Complex.I / 2)) • (X - matStar hS X) + (-(Complex.I / 2)) • (Y - matStar hS Y)
    rw [matStar_add, show X + Y - (matStar hS X + matStar hS Y) =
      (X - matStar hS X) + (Y - matStar hS Y) by abel, smul_add]
  have hreP_real (r : ℝ) (X) : reP ((r : ℂ) • X) = r • reP X := Subtype.ext <| by
    change ((2⁻¹ : ℝ) : ℂ) • ((r : ℂ) • X + matStar hS ((r : ℂ) • X)) =
      (r : ℂ) • (((2⁻¹ : ℝ) : ℂ) • (X + matStar hS X))
    rw [matStar_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add, smul_comm]
  have himP_real (r : ℝ) (X) : imP ((r : ℂ) • X) = r • imP X := Subtype.ext <| by
    change (-(Complex.I / 2)) • ((r : ℂ) • X - matStar hS ((r : ℂ) • X)) =
      (r : ℂ) • ((-(Complex.I / 2)) • (X - matStar hS X))
    have hsub : (r : ℂ) • (X - matStar hS X) = (r : ℂ) • X - (r : ℂ) • matStar hS X :=
      smul_sub _ _ _
    rw [matStar_smul, Complex.star_def, Complex.conj_ofReal, ← hsub, smul_comm]
  have hreP_I (X) : reP (Complex.I • X) = -imP X := Subtype.ext <| by
    change ((2⁻¹ : ℝ) : ℂ) • (Complex.I • X + matStar hS (Complex.I • X)) =
      -((-(Complex.I / 2)) • (X - matStar hS X))
    have hneg1 : (-Complex.I) • matStar hS X = -(Complex.I • matStar hS X) :=
      neg_smul Complex.I (matStar hS X)
    have hneg2 : -((-(Complex.I / 2)) • (X - matStar hS X)) =
        (Complex.I / 2) • (X - matStar hS X) :=
      (congrArg Neg.neg (neg_smul (Complex.I / 2) (X - matStar hS X))).trans (neg_neg _)
    have hsub : Complex.I • (X - matStar hS X) = Complex.I • X - Complex.I • matStar hS X :=
      smul_sub _ _ _
    rw [matStar_smul, Complex.star_def, Complex.conj_I, hneg1, ← sub_eq_add_neg, ← hsub,
      smul_smul, hneg2, show ((2⁻¹ : ℝ) : ℂ) * Complex.I = Complex.I / 2 by push_cast; ring]
  have himP_I (X) : imP (Complex.I • X) = reP X := Subtype.ext <| by
    change (-(Complex.I / 2)) • (Complex.I • X - matStar hS (Complex.I • X)) =
      ((2⁻¹ : ℝ) : ℂ) • (X + matStar hS X)
    have hneg1 : (-Complex.I) • matStar hS X = -(Complex.I • matStar hS X) :=
      neg_smul Complex.I (matStar hS X)
    rw [matStar_smul, Complex.star_def, Complex.conj_I, hneg1, sub_neg_eq_add, ← smul_add,
      smul_smul, show -(Complex.I / 2) * Complex.I = ((2⁻¹ : ℝ) : ℂ) by
        rw [show -(Complex.I / 2) * Complex.I = -(Complex.I * Complex.I) / 2 by ring,
          Complex.I_mul_I]; push_cast; ring]
  let fC : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ (f (reP X) : ℂ) + Complex.I * (f (imP X) : ℂ)
      map_add' := fun X Y ↦ by rw [hreP_add, himP_add, map_add, map_add]; push_cast; ring
      map_smul' := fun c X ↦ by
        have hc : c • X = (c.re : ℂ) • X + (c.im : ℂ) • (Complex.I • X) := by
          rw [smul_smul, ← add_smul, Complex.re_add_im c]
        have hneg : f (-imP X) = -f (imP X) := map_neg f (imP X)
        rw [hc, hreP_add, himP_add, hreP_real, himP_real, hreP_real, himP_real, hreP_I, himP_I,
          map_add, map_add, map_smul, map_smul, map_smul, map_smul, hneg]
        simp only [smul_eq_mul, RingHom.id_apply]; apply Complex.ext <;> simp; ring }
  have hfC_sa (X : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)) (hX : matStar hS X = X) :
      fC X = (f ⟨X, hX⟩ : ℂ) := by
    have h1 : reP X = ⟨X, hX⟩ := by
      ext i j; simp only [reP, hX, CStarMatrix.smul_apply, CStarMatrix.add_apply]
      rw [← two_smul ℂ (X i j), smul_smul, show ((2⁻¹ : ℝ) : ℂ) * 2 = 1 by push_cast; ring,
        one_smul]
    have h2 : imP X = 0 := by ext i j; simp [imP, hX]
    change (f (reP X) : ℂ) + Complex.I * (f (imP X) : ℂ) = _
    rw [h1, h2, map_zero, Complex.ofReal_zero, mul_zero, add_zero]
  refine ⟨fC, fun X hX ↦ ?_, by rw [hfC_sa M hM_sa, Complex.ofReal_re]; exact hf_M⟩
  have hXsa := matStar_mem_algMaxCone hS hX
  rw [hfC_sa X hXsa, Complex.le_def]
  exact ⟨by simpa using hf_nn ⟨X, hXsa⟩ hX, by simp⟩

section OpOfSB
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {S : Submodule ℂ A} {n : ℕ}

private lemma singleEntry_add {E : Type*} [AddZeroClass E] (i j : Fin n) (x y : E) :
    singleEntry i j (x + y) = singleEntry i j x + singleEntry i j y := by
  ext u v; simp only [singleEntry_apply, CStarMatrix.add_apply]; split_ifs <;> simp

private lemma singleEntry_smul {E : Type*} [AddCommMonoid E] [Module ℂ E] (i j : Fin n)
    (c : ℂ) (x : E) : singleEntry i j (c • x) = c • singleEntry i j x := by
  ext u v; simp only [singleEntry_apply, CStarMatrix.smul_apply]; split_ifs <;> simp

private def opOfSB (fC : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) →ₗ[ℂ] ℂ) (s : S) :
    B →ₗ[ℂ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) where
  toFun b :=
    ({ toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦
        ∑ j : Fin n, fC (singleEntry i j (s ⊗ₜ[ℂ] b)) * x j)
       map_add' := fun _ _ ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
       map_smul' := fun _ _ ↦ by
         ext i
         simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
         exact Finset.sum_congr rfl fun _ _ ↦ by ring } :
      EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)).toContinuousLinearMap
  map_add' b₁ b₂ := by
    ext x i; simp only [add_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.tmul_add, singleEntry_add, map_add, add_mul]
  map_smul' c b := by
    ext x i; simp only [RingHom.id_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.tmul_smul, singleEntry_smul, map_smul, smul_eq_mul]; ring

private lemma inner_opOfSB (fC : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) →ₗ[ℂ] ℂ) (s : S) (b : B)
    (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪x, opOfSB fC s b y⟫_ℂ =
      ∑ i : Fin n, ∑ j : Fin n, star (x i) * fC (singleEntry i j (s ⊗ₜ[ℂ] b)) * y j := by
  rw [PiLp.inner_apply]
  simp only [opOfSB, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_toContinuousLinearMap',
    RCLike.inner_apply, starRingEnd_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma opOfSB_add_s (fC : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) →ₗ[ℂ] ℂ)
    (s₁ s₂ : S) (b : B) : opOfSB fC (s₁ + s₂) b = opOfSB fC s₁ b + opOfSB fC s₂ b := by
  ext x i
  simp only [add_apply, opOfSB, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.coe_toContinuousLinearMap', PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TensorProduct.add_tmul, singleEntry_add, map_add, add_mul]

private lemma opOfSB_smul_s (fC : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) →ₗ[ℂ] ℂ)
    (c : ℂ) (s : S) (b : B) : opOfSB fC (c • s) b = c • opOfSB fC s b := by
  ext x i
  simp only [smul_apply, opOfSB, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.coe_toContinuousLinearMap', PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TensorProduct.smul_tmul', singleEntry_smul, map_smul, smul_eq_mul]; ring

private lemma opOfSB_sub_s (fC : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) →ₗ[ℂ] ℂ)
    (s₁ s₂ : S) (b : B) : opOfSB fC (s₁ - s₂) b = opOfSB fC s₁ b - opOfSB fC s₂ b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, opOfSB_add_s, ← neg_one_smul ℂ s₂, opOfSB_smul_s]
  congr 1; exact neg_one_smul ℂ (opOfSB fC s₂ b)

private def cpOfPosS [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    (fC : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) →ₗ[ℂ] ℂ)
    (hfC : ∀ X ∈ OpSysTensorAlgMaxCone S B n, 0 ≤ fC X) (s : S) (hs : 0 ≤ (s : A)) :
    B →CP (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) where
  toLinearMap := opOfSB fC s
  map_cstarMatrix_nonneg' := fun m Q hQ ↦ by
    rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]; intro ξ
    let P₁ : CStarMatrix (Fin 1) (Fin 1) S := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ s)
    have hP₁ : 0 ≤ P₁.map S.subtype := CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun w ↦ by
      simpa [Fin.sum_univ_one, P₁] using star_left_conjugate_nonneg hs (w 0)
    let α : Matrix (Fin 1 × Fin m) (Fin n) ℂ := Matrix.of fun u j ↦ ξ u.2 j
    have hmem : opSysTensorCongr P₁ Q α ∈ OpSysTensorAlgMaxCone S B n :=
      AddSubmonoid.subset_closure ⟨1, m, P₁, Q, α, hP₁, hQ, rfl⟩
    have hmat : opSysTensorCongr P₁ Q α =
        ∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          (star (ξ k i) * ξ l j) • singleEntry i j (s ⊗ₜ[ℂ] Q k l) := by
      ext i j
      simp only [opSysTensorCongr_apply, Fintype.sum_prod_type, Fin.sum_univ_one, P₁, α,
        CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply,
        singleEntry_apply]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm])
            (fun h ↦ absurd (Finset.mem_univ i) h),
          Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm])
            (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp
    have hsum : (∑ k : Fin m, ∑ l : Fin m, ⟪ξ k, (Q.map (opOfSB fC s)) k l (ξ l)⟫_ℂ) =
        fC (opSysTensorCongr P₁ Q α) := by
      rw [hmat, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [CStarMatrix.map_apply, inner_opOfSB, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]; ring
    exact hsum.symm ▸ hfC _ hmem

end OpOfSB

private lemma inner_commutant_rep_apply {B H K : Type*} [CStarAlgebra B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) (T : K →L[ℂ] K)
    (hT : T ∈ π.toNonUnitalStarAlgHom.commutant) (a b : B) (ξ η : H) :
    ⟪π a (V ξ), T (π b (V η))⟫_ℂ =
      ⟪ξ, (V.adjoint.comp (T.comp ((π (star a * b)).comp V))) η⟫_ℂ := by
  have hTc : T.comp (π (star a)) = (π (star a)).comp T :=
    NonUnitalStarAlgHom.mem_commutant_iff.mp hT (star a)
  calc ⟪π a (V ξ), T (π b (V η))⟫_ℂ
    _ = ⟪V ξ, (π a).adjoint (T (π b (V η)))⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪V ξ, π (star a) (T (π b (V η)))⟫_ℂ := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    _ = ⟪V ξ, T (π (star a) (π b (V η)))⟫_ℂ := by
        rw [← ContinuousLinearMap.comp_apply (π (star a)) T, ← hTc]; rfl
    _ = ⟪ξ, (V.adjoint.comp (T.comp ((π (star a * b)).comp V))) η⟫_ℂ := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, map_mul, ContinuousLinearMap.adjoint_inner_right]; rfl

private lemma exists_commutant_lift_of_dilation.{u, w, v}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : Type w} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S) {n : ℕ}
    (fC : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) →ₗ[ℂ] ℂ)
    (hfC_pos : ∀ X ∈ OpSysTensorAlgMaxCone S B n, 0 ≤ fC X)
    (π : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : EuclideanSpace ℂ (Fin n) →L[ℂ] K)
    (hcomp : CStarAlgebra.IsStinespringDilation
      (cpOfPosS fC hfC_pos ⟨1, hS.one_mem⟩ zero_le_one).toLinearMap π V)
    (hmin : (CStarAlgebra.StinespringDilation.mk (Space := K) π V hcomp).IsMinimal) :
    ∃ Φ : S →ₗ[ℂ] (K →L[ℂ] K),
      Φ ⟨1, hS.one_mem⟩ = 1 ∧
      (∀ s : S, Φ s ∈ π.toNonUnitalStarAlgHom.commutant) ∧
      ∀ (s : S) (b : B), opOfSB fC s b = V.adjoint.comp ((Φ s).comp ((π b).comp V)) := by
  classical
  let D : CStarAlgebra.StinespringDilation
      (cpOfPosS fC hfC_pos ⟨1, hS.one_mem⟩ zero_le_one).toLinearMap := ⟨K, π, V, hcomp⟩
  have hdense : DenseRange D.evalTensor := D.isMinimal_iff_denseRange_evalTensor.mp hmin
  have huniq (s : S) {T₁ T₂ : K →L[ℂ] K}
      (hT₁c : T₁ ∈ π.toNonUnitalStarAlgHom.commutant)
      (hT₂c : T₂ ∈ π.toNonUnitalStarAlgHom.commutant)
      (hT₁r : ∀ b : B, opOfSB fC s b = V.adjoint.comp (T₁.comp ((π b).comp V)))
      (hT₂r : ∀ b : B, opOfSB fC s b = V.adjoint.comp (T₂.comp ((π b).comp V))) :
      T₁ = T₂ := by
    ext w; apply ext_inner_left ℂ; intro v
    refine hdense.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun z₁ ↦ ?_
    refine hdense.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun z₂ ↦ ?_
    induction z₁ using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, inner_add_left, hx, hy]
    | tmul a ξ =>
      induction z₂ using TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [map_add, inner_add_right, hx, hy]
      | tmul b η =>
        change ⟪π a (V ξ), T₁ (π b (V η))⟫_ℂ = ⟪π a (V ξ), T₂ (π b (V η))⟫_ℂ
        rw [inner_commutant_rep_apply π V T₁ hT₁c, inner_commutant_rep_apply π V T₂ hT₂c,
          ← hT₁r (star a * b), ← hT₂r (star a * b)]
  have hcomm_smul (c : ℂ) {T : K →L[ℂ] K} (hT : T ∈ π.toNonUnitalStarAlgHom.commutant) :
      c • T ∈ π.toNonUnitalStarAlgHom.commutant :=
    NonUnitalStarAlgHom.mem_commutant_iff.mpr fun a ↦ by
      have hc : T * π a = π a * T := NonUnitalStarAlgHom.mem_commutant_iff.mp hT a
      change (c • T) * π a = π a * (c • T); rw [smul_mul_assoc, mul_smul_comm, hc]
  have hcomm_add {T₁ T₂ : K →L[ℂ] K} (h1 : T₁ ∈ π.toNonUnitalStarAlgHom.commutant)
      (h2 : T₂ ∈ π.toNonUnitalStarAlgHom.commutant) :
      T₁ + T₂ ∈ π.toNonUnitalStarAlgHom.commutant :=
    NonUnitalStarAlgHom.mem_commutant_iff.mpr fun a ↦ by
      have hc₁ : T₁ * π a = π a * T₁ := NonUnitalStarAlgHom.mem_commutant_iff.mp h1 a
      have hc₂ : T₂ * π a = π a * T₂ := NonUnitalStarAlgHom.mem_commutant_iff.mp h2 a
      change (T₁ + T₂) * π a = π a * (T₁ + T₂); rw [add_mul, mul_add, hc₁, hc₂]
  have hcomm_sub {T₁ T₂ : K →L[ℂ] K} (h1 : T₁ ∈ π.toNonUnitalStarAlgHom.commutant)
      (h2 : T₂ ∈ π.toNonUnitalStarAlgHom.commutant) :
      T₁ - T₂ ∈ π.toNonUnitalStarAlgHom.commutant :=
    NonUnitalStarAlgHom.mem_commutant_iff.mpr fun a ↦ by
      have hc₁ : T₁ * π a = π a * T₁ := NonUnitalStarAlgHom.mem_commutant_iff.mp h1 a
      have hc₂ : T₂ * π a = π a * T₂ := NonUnitalStarAlgHom.mem_commutant_iff.mp h2 a
      change (T₁ - T₂) * π a = π a * (T₁ - T₂); rw [sub_mul, mul_sub, hc₁, hc₂]
  have hex_pos (s : S) (hs : 0 ≤ (s : A)) :
      ∃ T : K →L[ℂ] K, T ∈ π.toNonUnitalStarAlgHom.commutant ∧
        ∀ b : B, opOfSB fC s b = V.adjoint.comp (T.comp ((π b).comp V)) := by
    let r : ℝ := max 1 ‖(s : A)‖
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let s' : S := ((r⁻¹ : ℝ) : ℂ) • s
    have hs'_nn : 0 ≤ (s' : A) := by
      change 0 ≤ ((r⁻¹ : ℝ) : ℂ) • (s : A)
      rw [Complex.coe_smul]; exact smul_nonneg (inv_nonneg.mpr hr.le) hs
    have hs'_norm : ‖(s' : A)‖ ≤ 1 := by
      change ‖((r⁻¹ : ℝ) : ℂ) • (s : A)‖ ≤ 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (inv_mul_le_one₀ hr).mpr (le_max_right _ _)
    have hs'_le : (s' : A) ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg (s' : A) hs'_nn).mp hs'_norm
    let Ψ := cpOfPosS fC hfC_pos ⟨1, hS.one_mem⟩ zero_le_one
    let Ψs' := cpOfPosS fC hfC_pos s' hs'_nn
    let Ψdiff := cpOfPosS fC hfC_pos (⟨1, hS.one_mem⟩ - s') (sub_nonneg.mpr hs'_le)
    have hle : ∀ (k : ℕ) (Q : CStarMatrix (Fin k) (Fin k) B),
        0 ≤ Q → 0 ≤ Q.map (Ψ.toLinearMap - Ψs'.toLinearMap) := fun k Q hQ ↦ by
      have hdiff : Ψ.toLinearMap - Ψs'.toLinearMap = Ψdiff.toLinearMap := by
        ext b x i; change (opOfSB fC ⟨1, hS.one_mem⟩ b - opOfSB fC s' b) x i = _
        rw [← opOfSB_sub_s]; rfl
      rw [hdiff]; exact Ψdiff.map_cstarMatrix_nonneg Q hQ
    obtain ⟨T', ⟨_, _, hT'c, hT'r⟩, _⟩ :=
      CStarAlgebra.exists_commutant_cp_of_le_compression hle π V hcomp hmin
    refine ⟨(r : ℂ) • T', hcomm_smul (r : ℂ) hT'c, fun b ↦ ?_⟩
    have hrs : (r : ℂ) • s' = s := by
      ext; change (r : ℂ) • (((r⁻¹ : ℝ) : ℂ) • (s : A)) = (s : A)
      rw [smul_smul]; norm_cast; rw [mul_inv_cancel₀ hr.ne', one_smul]
    calc opOfSB fC s b = opOfSB fC ((r : ℂ) • s') b := by rw [hrs]
      _ = (r : ℂ) • opOfSB fC s' b := opOfSB_smul_s fC (r : ℂ) s' b
      _ = (r : ℂ) • V.adjoint.comp (T'.comp ((π b).comp V)) := congrArg ((r : ℂ) • ·) (hT'r b)
      _ = V.adjoint.comp (((r : ℂ) • T').comp ((π b).comp V)) := by
          ext x; simp [ContinuousLinearMap.comp_apply]
  have hex_sa (h : S) (hh : IsSelfAdjoint (h : A)) :
      ∃ T : K →L[ℂ] K, T ∈ π.toNonUnitalStarAlgHom.commutant ∧
        ∀ b : B, opOfSB fC h b = V.adjoint.comp (T.comp ((π b).comp V)) := by
    let p₁ : S := ((‖(h : A)‖ : ℝ) : ℂ) • ⟨1, hS.one_mem⟩ + h
    let p₂ : S := ((‖(h : A)‖ : ℝ) : ℂ) • ⟨1, hS.one_mem⟩
    have hp₂ : 0 ≤ (p₂ : A) := by
      change 0 ≤ ((‖(h : A)‖ : ℝ) : ℂ) • (1 : A)
      rw [Complex.coe_smul]; exact smul_nonneg (norm_nonneg _) zero_le_one
    have hp₁ : 0 ≤ (p₁ : A) := by
      have hneg := hh.neg_algebraMap_norm_le_self
      rw [Algebra.algebraMap_eq_smul_one, neg_le_iff_add_nonneg'] at hneg
      simpa [p₁, Complex.coe_smul] using hneg
    obtain ⟨T₁, hT₁c, hT₁r⟩ := hex_pos p₁ hp₁
    obtain ⟨T₂, hT₂c, hT₂r⟩ := hex_pos p₂ hp₂
    refine ⟨T₁ - T₂, hcomm_sub hT₁c hT₂c, fun b ↦ ?_⟩
    rw [show h = p₁ - p₂ by ext; simp [p₁, p₂], opOfSB_sub_s, hT₁r b, hT₂r b]
    ext x; simp [ContinuousLinearMap.comp_apply]
  have hex_all (s : S) :
      ∃ T : K →L[ℂ] K, T ∈ π.toNonUnitalStarAlgHom.commutant ∧
        ∀ b : B, opOfSB fC s b = V.adjoint.comp (T.comp ((π b).comp V)) := by
    let h : S := ((2⁻¹ : ℝ) : ℂ) • (s + ⟨star (s : A), hS.star_mem s.2⟩)
    let k : S := (-(Complex.I / 2)) • (s - ⟨star (s : A), hS.star_mem s.2⟩)
    have hh : IsSelfAdjoint (h : A) := by
      rw [IsSelfAdjoint]; change star (((2⁻¹ : ℝ) : ℂ) • ((s : A) + star (s : A))) = _
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_add, star_star, add_comm]; rfl
    have hk : IsSelfAdjoint (k : A) := by
      rw [IsSelfAdjoint]; change star ((-(Complex.I / 2)) • ((s : A) - star (s : A))) = _
      rw [star_smul, show star (-(Complex.I / 2)) = Complex.I / 2 by simp; ring,
        star_sub, star_star, ← neg_sub (s : A) (star (s : A)), smul_neg, ← neg_smul]; rfl
    obtain ⟨Th, hThc, hThr⟩ := hex_sa h hh
    obtain ⟨Tk, hTkc, hTkr⟩ := hex_sa k hk
    refine ⟨Th + Complex.I • Tk, hcomm_add hThc (hcomm_smul Complex.I hTkc), fun b ↦ ?_⟩
    have hs_eq : s = h + Complex.I • k := by
      ext; change (s : A) = ((2⁻¹ : ℝ) : ℂ) • ((s : A) + star (s : A)) +
        Complex.I • ((-(Complex.I / 2)) • ((s : A) - star (s : A)))
      rw [smul_smul, show Complex.I * -(Complex.I / 2) = ((2⁻¹ : ℝ) : ℂ) by
        rw [show Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 by ring,
          Complex.I_mul_I]; push_cast; ring,
        ← smul_add, add_add_sub_cancel, ← two_smul ℂ (s : A), smul_smul,
        show ((2⁻¹ : ℝ) : ℂ) * 2 = 1 by push_cast; ring, one_smul]
    rw [hs_eq, opOfSB_add_s, hThr b, opOfSB_smul_s, hTkr b]
    ext x; simp [ContinuousLinearMap.comp_apply]
  choose ΦFun hΦ_comm' hΦ_rep using hex_all
  let Φ : S →ₗ[ℂ] (K →L[ℂ] K) :=
    { toFun := ΦFun
      map_add' := fun s₁ s₂ ↦ huniq (s₁ + s₂) (hΦ_comm' (s₁ + s₂))
        (hcomm_add (hΦ_comm' s₁) (hΦ_comm' s₂)) (hΦ_rep (s₁ + s₂)) (fun b ↦ by
          rw [opOfSB_add_s, hΦ_rep s₁ b, hΦ_rep s₂ b]; ext x; simp [ContinuousLinearMap.comp_apply])
      map_smul' := fun c s ↦ huniq (c • s) (hΦ_comm' (c • s)) (hcomm_smul c (hΦ_comm' s))
        (hΦ_rep (c • s)) (fun b ↦ by
          rw [opOfSB_smul_s, hΦ_rep s b]; ext x; simp [ContinuousLinearMap.comp_apply]) }
  refine ⟨Φ, ?_, hΦ_comm', hΦ_rep⟩
  exact huniq ⟨1, hS.one_mem⟩ (hΦ_comm' ⟨1, hS.one_mem⟩)
    (by rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro a; simp)
    (hΦ_rep ⟨1, hS.one_mem⟩) (fun b ↦ (hcomp b).symm.trans (by ext x; rfl))

private lemma isCompletelyPositiveOn_commutant_lift.{u, w, v}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : Type w} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S) {n : ℕ}
    (fC : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B) →ₗ[ℂ] ℂ)
    (hfC_pos : ∀ X ∈ OpSysTensorAlgMaxCone S B n, 0 ≤ fC X)
    (π : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : EuclideanSpace ℂ (Fin n) →L[ℂ] K)
    (hcomp : CStarAlgebra.IsStinespringDilation
      (cpOfPosS fC hfC_pos ⟨1, hS.one_mem⟩ zero_le_one).toLinearMap π V)
    (hmin : (CStarAlgebra.StinespringDilation.mk (Space := K) π V hcomp).IsMinimal)
    (Φ : S →ₗ[ℂ] (K →L[ℂ] K))
    (hΦ_comm' : ∀ s : S, Φ s ∈ π.toNonUnitalStarAlgHom.commutant)
    (hΦ_rep : ∀ (s : S) (b : B), opOfSB fC s b = V.adjoint.comp ((Φ s).comp ((π b).comp V))) :
    PaperLib.Submodule.IsCompletelyPositiveOn S Φ := by
  classical
  let D : CStarAlgebra.StinespringDilation
      (cpOfPosS fC hfC_pos ⟨1, hS.one_mem⟩ zero_le_one).toLinearMap := ⟨K, π, V, hcomp⟩
  have hdense : DenseRange D.evalTensor := D.isMinimal_iff_denseRange_evalTensor.mp hmin
  intro k P hP
  rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]; intro w
  have hdense_vec (u : Fin k → B ⊗[ℂ] EuclideanSpace ℂ (Fin n)) :
      0 ≤ ∑ p : Fin k, ∑ q : Fin k,
        ⟪D.evalTensor (u p), (P.map Φ) p q (D.evalTensor (u q))⟫_ℂ := by
    have hexU (p : Fin k) : ∃ U : Finset (B × EuclideanSpace ℂ (Fin n)),
        u p = ∑ x ∈ U, x.1 ⊗ₜ[ℂ] x.2 := TensorProduct.exists_finset (u p)
    choose U hU using hexU
    let N : ℕ := Finset.univ.sup fun p : Fin k ↦ (U p).card
    let bF : Fin k → Fin N → B := fun p r ↦
      if hr : r.1 < (U p).card then ((U p).equivFin.symm ⟨r.1, hr⟩).1.1 else 0
    let ξF : Fin k → Fin N → EuclideanSpace ℂ (Fin n) := fun p r ↦
      if hr : r.1 < (U p).card then ((U p).equivFin.symm ⟨r.1, hr⟩).1.2 else 0
    have hu_eq (p : Fin k) : D.evalTensor (u p) =
        ∑ r : Fin N, D.rep (bF p r) (D.op (ξF p r)) := by
      rw [hU p, map_sum]
      have hcard : (U p).card ≤ N := Finset.le_sup (f := fun q : Fin k ↦ (U q).card)
        (Finset.mem_univ p)
      have hstep : (∑ x ∈ U p, D.evalTensor (x.1 ⊗ₜ[ℂ] x.2)) =
          ∑ r : Fin (U p).card,
            D.rep (((U p).equivFin.symm r).1.1) (D.op (((U p).equivFin.symm r).1.2)) := by
        rw [← Finset.sum_coe_sort (U p), ← Equiv.sum_comp (U p).equivFin.symm]; rfl
      rw [hstep]; symm
      refine Finset.sum_bij_ne_zero
        (fun r _ hr ↦ ⟨r.1, by by_contra h; simp [bF, ξF, h] at hr⟩)
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun r₁ r₂ _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun r _ hr ↦ ⟨⟨r.1, lt_of_lt_of_le r.2 hcard⟩, Finset.mem_univ _, by
          simpa [bF, ξF, r.2] using hr, by ext; rfl⟩)
        (fun r _ hr ↦ by
          have hlt : r.1 < (U p).card := by by_contra h; simp [bF, ξF, h] at hr
          simp [bF, ξF, hlt])
    by_cases hkN : k * N = 0
    · have hzero : ∀ p : Fin k, D.evalTensor (u p) = 0 := fun p ↦ by
        have hN0 : N = 0 := by
          rcases Nat.mul_eq_zero.mp hkN with hk0 | hN0
          · exfalso; have := p.2; omega
          · exact hN0
        rw [hu_eq p]; exact Finset.sum_eq_zero fun r _ ↦ by exfalso; have := r.2; omega
      simp [hzero]
    · let i0 : Fin (k * N) := ⟨0, Nat.pos_of_ne_zero hkN⟩
      let R : CStarMatrix (Fin (k * N)) (Fin (k * N)) B :=
        CStarMatrix.ofMatrix (Matrix.of fun a c ↦
          if a = i0 then bF (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2 else 0)
      let Q : CStarMatrix (Fin (k * N)) (Fin (k * N)) B := star R * R
      have hQ : 0 ≤ Q := star_mul_self_nonneg R
      have hQ_apply (p q : Fin k) (r t : Fin N) :
          Q (finProdFinEquiv (p, r)) (finProdFinEquiv (q, t)) = star (bF p r) * bF q t := by
        simp only [Q, CStarMatrix.mul_apply, CStarMatrix.star_apply, R,
          CStarMatrix.ofMatrix_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single i0 (fun a _ ha ↦ by simp [ha])
          (fun h ↦ absurd (Finset.mem_univ i0) h)]
        simp
      let α : Matrix (Fin k × Fin (k * N)) (Fin n) ℂ := Matrix.of fun idx i ↦
        if (finProdFinEquiv.symm idx.2).1 = idx.1 then
          ξF idx.1 (finProdFinEquiv.symm idx.2).2 i
        else 0
      have hmem : opSysTensorCongr P Q α ∈ OpSysTensorAlgMaxCone S B n :=
        AddSubmonoid.subset_closure ⟨k, k * N, P, Q, α, hP, hQ, rfl⟩
      have hsum_eq : (∑ p : Fin k, ∑ q : Fin k,
            ⟪D.evalTensor (u p), (P.map Φ) p q (D.evalTensor (u q))⟫_ℂ) =
          fC (opSysTensorCongr P Q α) := by
        have h1 : (∑ p : Fin k, ∑ q : Fin k,
              ⟪D.evalTensor (u p), (P.map Φ) p q (D.evalTensor (u q))⟫_ℂ) =
            ∑ p : Fin k, ∑ q : Fin k, ∑ r : Fin N, ∑ t : Fin N, ∑ i : Fin n, ∑ j : Fin n,
              (star (ξF p r i) * ξF q t j) *
                fC (singleEntry i j (P p q ⊗ₜ[ℂ] (star (bF p r) * bF q t))) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [CStarMatrix.map_apply, hu_eq p, hu_eq q, sum_inner]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_sum, inner_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [inner_commutant_rep_apply π V (Φ (P p q)) (hΦ_comm' (P p q)),
            ← hΦ_rep (P p q), inner_opOfSB]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        have hmat : opSysTensorCongr P Q α =
            ∑ p : Fin k, ∑ q : Fin k, ∑ r : Fin N, ∑ t : Fin N, ∑ i : Fin n, ∑ j : Fin n,
              (star (ξF p r i) * ξF q t j) •
                singleEntry i j (P p q ⊗ₜ[ℂ] (star (bF p r) * bF q t)) := by
          ext i j
          simp only [opSysTensorCongr_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply,
            singleEntry_apply, Fintype.sum_prod_type]
          have hcollapse (p q : Fin k) :
              (∑ r : Fin N, ∑ t : Fin N, ∑ a : Fin n, ∑ b : Fin n,
                (star (ξF p r a) * ξF q t b) •
                  (if i = a ∧ j = b then P p q ⊗ₜ[ℂ] (star (bF p r) * bF q t) else 0)) =
              ∑ r : Fin N, ∑ t : Fin N,
                (star (ξF p r i) * ξF q t j) • (P p q ⊗ₜ[ℂ] (star (bF p r) * bF q t)) :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ by
              rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by
                    simp [ha.symm]) (fun h ↦ absurd (Finset.mem_univ i) h),
                  Finset.sum_eq_single j (fun _ _ hb ↦ by simp [hb.symm])
                    (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
          simp_rw [hcollapse]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
            Finset.sum_eq_single p (fun _ _ hp' ↦ Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun _ _ ↦ by
                simp only [α, Matrix.of_apply, Equiv.symm_apply_apply, hp', ↓reduceIte,
                  star_zero, zero_mul, zero_smul])
              (fun h ↦ absurd (Finset.mem_univ p) h)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
            Finset.sum_eq_single q (fun _ _ hq' ↦ Finset.sum_eq_zero fun _ _ ↦ by
                simp only [α, Matrix.of_apply, Equiv.symm_apply_apply, hq', ↓reduceIte,
                  mul_zero, zero_smul])
              (fun h ↦ absurd (Finset.mem_univ q) h)]
          exact Finset.sum_congr rfl fun t _ ↦ by
            simp only [α, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte, hQ_apply]
        rw [h1, hmat]; simp_rw [map_sum, map_smul, smul_eq_mul]
      exact hsum_eq.symm ▸ hfC_pos _ hmem
  have happrox (p : Fin k) (m : ℕ) :
      ∃ z : B ⊗[ℂ] EuclideanSpace ℂ (Fin n), dist (w p) (D.evalTensor z) < 1 / (m + 1 : ℝ) := by
    obtain ⟨_, ⟨z, rfl⟩, hy⟩ :=
      Metric.mem_closure_iff.mp (hdense (w p)) (1 / (m + 1 : ℝ)) (by positivity)
    exact ⟨z, hy⟩
  choose seq hseq using happrox
  have hlim (p : Fin k) :
      Filter.Tendsto (fun m : ℕ ↦ D.evalTensor (seq p m)) Filter.atTop (𝓝 (w p)) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨m₀, fun m hm ↦ (dist_comm (D.evalTensor (seq p m)) (w p) ▸ hseq p m).trans ?_⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m + 1)]
    have hm' : (m₀ : ℝ) ≤ m := Nat.cast_le.mpr hm
    exact ((div_lt_iff₀ hε).mp (by linarith)).trans_eq (mul_comm _ _)
  exact (isClosed_Ici (a := (0 : ℂ))).mem_of_tendsto
    (tendsto_finsetSum Finset.univ fun p _ ↦ tendsto_finsetSum Finset.univ fun q _ ↦
      (hlim p).inner (((P.map Φ) p q).continuous.continuousAt.tendsto.comp (hlim q)))
    (Filter.Eventually.of_forall fun m ↦ hdense_vec fun p ↦ seq p m)

/-- **Commuting-range characterization of `OpSysTensorMaxCone`**: a matrix
`M ∈ OpSysTensorMinCone S hS B n` belongs to `OpSysTensorMaxCone S hS B n` whenever `M` maps
positively under `opSysTensorCommMul Φ π` for every Hilbert space `K : Type w`, every unital
$*$-representation `π : B →⋆ₐ[ℂ] (K →L[ℂ] K)`, and every UCP map `Φ : S →ₗ[ℂ] (K →L[ℂ] K)` whose
range commutes with the range of `π`. -/
theorem mem_opSysTensorMaxCone_of_forall_commuting_rep.{u, w}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : Type w} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : Submodule ℂ A) (hS : PaperLib.Submodule.IsOperatorSystem S)
    {n : ℕ} {M : CStarMatrix (Fin n) (Fin n) (S ⊗[ℂ] B)}
    (hM : M ∈ OpSysTensorMinCone S hS B n)
    (hcomm : ∀ (K : Type w) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (π : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (Φ : S →ₗ[ℂ] (K →L[ℂ] K)),
      S.IsUCPOn hS Φ → (∀ (s : S) (b : B), Φ s * π b = π b * Φ s) →
      0 ≤ M.map (opSysTensorCommMul Φ π)) :
    M ∈ OpSysTensorMaxCone S hS B n := by
  classical
  by_contra hM_not
  have hM_sa : matStar hS M = M := matStar_eq_of_mem_minCone hS hM
  obtain ⟨fC, hfC_pos, hfC_neg⟩ :=
    exists_separating_functional_of_not_mem_maxCone hS hM_sa hM_not
  let Ψ := cpOfPosS fC hfC_pos ⟨1, hS.one_mem⟩ zero_le_one
  let D := Ψ.stinespringDilation
  have hD_min : (CStarAlgebra.StinespringDilation.mk (Space := D.Space) D.rep D.op
      D.compress_eq).IsMinimal := Ψ.isMinimal_stinespringDilation
  obtain ⟨Φ, hΦ_one, hΦ_comm', hΦ_rep⟩ :=
    exists_commutant_lift_of_dilation S hS fC hfC_pos D.rep D.op D.compress_eq hD_min
  have hΦ_cp : PaperLib.Submodule.IsCompletelyPositiveOn S Φ :=
    isCompletelyPositiveOn_commutant_lift S hS fC hfC_pos D.rep D.op D.compress_eq hD_min Φ
      hΦ_comm' hΦ_rep
  have hΦ_comm (s : S) (b : B) : Φ s * D.rep b = D.rep b * Φ s :=
    NonUnitalStarAlgHom.mem_commutant_iff.mp (hΦ_comm' s) b
  have hM_pos := hcomm D.Space D.rep Φ ⟨hΦ_one, hΦ_cp⟩ hΦ_comm
  let eBasis : Fin n → EuclideanSpace ℂ (Fin n) :=
    fun i ↦ WithLp.toLp 2 fun a : Fin n ↦ if a = i then (1 : ℂ) else 0
  let wD : WithLp 2 (Fin n → D.Space) := WithLp.toLp 2 fun i ↦ D.op (eBasis i)
  have hquad := (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM _).mp hM_pos wD
  have hentry_eq (i j : Fin n) (z : S ⊗[ℂ] B) :
      ⟪D.op (eBasis i), opSysTensorCommMul Φ D.rep z (D.op (eBasis j))⟫_ℂ =
        fC (singleEntry i j z) := by
    induction z using TensorProduct.inductionOn with
    | tmul s b =>
      rw [opSysTensorCommMul_tmul]
      have h1 : ⟪D.op (eBasis i), (Φ s * D.rep b) (D.op (eBasis j))⟫_ℂ =
          ⟪eBasis i, opOfSB fC s b (eBasis j)⟫_ℂ := by
        rw [hΦ_rep s b, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]; rfl
      rw [h1, inner_opOfSB,
        Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun c _ ↦ by
            simp [eBasis, ha])
          (fun h ↦ absurd (Finset.mem_univ i) h),
        Finset.sum_eq_single j (fun c _ hc ↦ by simp [eBasis, hc])
          (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp [eBasis]
    | add x y hx hy =>
      rw [map_add, add_apply, inner_add_right, hx, hy, singleEntry_add, map_add]
  have hM_sum : M = ∑ i : Fin n, ∑ j : Fin n, singleEntry i j (M i j) := by
    ext u v; simp only [CStarMatrix.sum_apply, singleEntry_apply]
    rw [Finset.sum_eq_single u (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm])
          (fun h ↦ absurd (Finset.mem_univ u) h),
        Finset.sum_eq_single v (fun j _ hj ↦ by simp [hj.symm])
          (fun h ↦ absurd (Finset.mem_univ v) h)]; simp
  have hfCM_nonneg : 0 ≤ fC M := by
    have hq_eq : (∑ i : Fin n, ∑ j : Fin n,
          ⟪wD i, (M.map (opSysTensorCommMul Φ D.rep)) i j (wD j)⟫_ℂ) = fC M := by
      conv_rhs => rw [hM_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ hentry_eq i j (M i j)
    exact hq_eq ▸ hquad
  exact not_le_of_gt hfC_neg (Complex.le_def.mp hfCM_nonneg).1

end MaxTensorCommuting

/-! ### Section 3: Universe Lowering for `HasLiftingProperty` -/

section LowerUniverse

private def cstarMatrixMapHom {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (k : ℕ) (f : A →⋆ₙₐ[ℂ] B) :
    CStarMatrix (Fin k) (Fin k) A →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) B where
  toFun M := M.map f
  map_zero' := by ext i j; simp
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  map_mul' _ _ := by ext i j; simp [CStarMatrix.mul_apply, map_sum, map_mul]
  map_star' _ := by ext i j; simp [CStarMatrix.star_apply, map_star]

/-- **Universe lowering for the lifting property**: if an operator system `S ≤ A` satisfies
`HasLiftingProperty` for target $C^*$-algebras in universe `v`, then it satisfies
`HasLiftingProperty` for target $C^*$-algebras in `Type 0`. -/
theorem HasLiftingProperty.lower_universe.{u, v}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : Submodule ℂ A} {hS : PaperLib.Submodule.IsOperatorSystem S}
    (hLP : S.HasLiftingProperty.{u, v} hS) :
    S.HasLiftingProperty.{u, 0} hS :=
  fun B _ _ _ I _ _ _ φ hφ ↦ by
  let Bv : Type v := PUnit.{v + 1} → B
  let ev : Bv →⋆ₐ[ℂ] B :=
    { toFun := fun f ↦ f PUnit.unit, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl,
      map_star' := fun _ ↦ rfl }
  let const : B →⋆ₐ[ℂ] Bv :=
    { toFun := fun b _ ↦ b, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl,
      map_star' := fun _ ↦ rfl }
  let Iv : TwoSidedIdeal Bv := TwoSidedIdeal.mk' {f : Bv | f PUnit.unit ∈ I} I.zero_mem
    (fun hf hg ↦ I.add_mem hf hg) (fun hf ↦ I.neg_mem hf)
    (fun {a _} hf ↦ I.mul_mem_left (a PUnit.unit) _ hf)
    (fun {_ b} hf ↦ I.mul_mem_right _ (b PUnit.unit) hf)
  have hIv_mem (f : Bv) : f ∈ Iv ↔ f PUnit.unit ∈ I := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f
  have hIv_closed : IsClosed (Iv : Set Bv) :=
    (show (Iv : Set Bv) = (fun f : Bv ↦ f PUnit.unit) ⁻¹' (I : Set B) by ext f; exact hIv_mem f) ▸
      IsClosed.preimage (continuous_apply PUnit.unit) inferInstance
  let _ : PartialOrder (Bv ⧸ Iv) := CStarAlgebra.spectralOrder (Bv ⧸ Iv)
  let _ : StarOrderedRing (Bv ⧸ Iv) := CStarAlgebra.spectralOrderedRing (Bv ⧸ Iv)
  have hfQ_ker : ∀ b ∈ I, ((TwoSidedIdeal.Quotient.mkUnitalStarAlgHom Iv).comp const) b = 0 :=
    fun b hb ↦ by
      rw [StarAlgHom.comp_apply, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem, hIv_mem]; exact hb
  have hgQ_ker : ∀ f ∈ Iv, ((TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I).comp ev) f = 0 :=
    fun f hf ↦ by
      rw [StarAlgHom.comp_apply, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem]; exact (hIv_mem f).mp hf
  let fQ : (B ⧸ I) →⋆ₐ[ℂ] (Bv ⧸ Iv) := TwoSidedIdeal.Quotient.liftUnitalStarAlgHom I _ hfQ_ker
  let gQ : (Bv ⧸ Iv) →⋆ₐ[ℂ] (B ⧸ I) := TwoSidedIdeal.Quotient.liftUnitalStarAlgHom Iv _ hgQ_ker
  have hgf (q : B ⧸ I) : gQ (fQ q) = q := by
    obtain ⟨b, rfl⟩ := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective I q
    have h1 := DFunLike.congr_fun
      (TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_comp_mkUnitalStarAlgHom I _ hfQ_ker) b
    have h2 := DFunLike.congr_fun
      (TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_comp_mkUnitalStarAlgHom Iv _ hgQ_ker) (const b)
    change gQ (fQ (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I b)) = _
    rw [show fQ (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I b) =
        TwoSidedIdeal.Quotient.mkUnitalStarAlgHom Iv (const b) from h1,
      show gQ (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom Iv (const b)) =
        TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ev (const b)) from h2]; rfl
  let φv : S →ₗ[ℂ] (Bv ⧸ Iv) := fQ.toLinearMap.comp φ
  have hφv : S.IsUCPOn hS φv :=
    ⟨(congrArg fQ hφ.1).trans (map_one fQ), fun k M hM ↦
      (show M.map φv = cstarMatrixMapHom k fQ.toNonUnitalStarAlgHom (M.map φ) by ext; rfl) ▸
        map_nonneg (cstarMatrixMapHom k fQ.toNonUnitalStarAlgHom) (hφ.2 k M hM)⟩
  obtain ⟨ψv, hψv, hliftv⟩ := hLP Bv Iv φv hφv
  let ψ : S →ₗ[ℂ] B := ev.toLinearMap.comp ψv
  refine ⟨ψ, ⟨(congrArg ev hψv.1).trans (map_one ev), fun k M hM ↦
      (show M.map ψ = cstarMatrixMapHom k ev.toNonUnitalStarAlgHom (M.map ψv) by ext; rfl) ▸
        map_nonneg (cstarMatrixMapHom k ev.toNonUnitalStarAlgHom) (hψv.2 k M hM)⟩, fun x ↦ ?_⟩
  have h2 := DFunLike.congr_fun
    (TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_comp_mkUnitalStarAlgHom Iv _ hgQ_ker) (ψv x)
  calc TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ψ x)
    _ = gQ (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom Iv (ψv x)) := h2.symm
    _ = gQ (fQ (φ x)) := congrArg gQ (hliftv x)
    _ = φ x := hgf (φ x)

end LowerUniverse

end PaperLib.Submodule

/-! ### Section 4: Surjection from `FreeGroupCStar (4 * d)` onto `d`-Generated $C^*$-Subalgebras -/

namespace PaperLib.CStarAlgebra

section FreeGroupSurjection

open _root_.CStarAlgebra

/-- Every unital $C^*$-subalgebra generated by a `d`-tuple `x : Fin d → B` is a quotient of the
universal free group $C^*$-algebra `FreeGroupCStar (4 * d)`. -/
theorem exists_surjective_freeGroupCStar_of_finite_gen {B : Type*} [CStarAlgebra B]
    {d : ℕ} (x : Fin d → B) :
    ∃ q : FreeGroupCStar (4 * d) →⋆ₐ[ℂ] StarSubalgebra.cstarGen (Set.range x),
      Function.Surjective q := by
  let C := StarSubalgebra.cstarGen (Set.range x)
  choose u c huc _ using fun i : Fin d ↦
    CStarAlgebra.exists_sum_four_unitary (⟨x i, StarSubalgebra.subset_cstarGen _ ⟨i, rfl⟩⟩ : C)
  let w : Fin (4 * d) → unitary C := fun k ↦
    u (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  let q : FreeGroupCStar (4 * d) →⋆ₐ[ℂ] C := FreeGroupCStar.lift w
  refine ⟨q, StarAlgHom.surjective_of_denseRange ?_⟩
  let qB : FreeGroupCStar (4 * d) →⋆ₐ[ℂ] B := C.subtype.comp q
  have hrange_x : Set.range x ⊆ (qB.range : Set B) := by
    rintro _ ⟨i, rfl⟩
    refine ⟨∑ j : Fin 4, c i j • freeUnitaryTuple (4 * d) (finProdFinEquiv (j, i)), ?_⟩
    change (q (∑ j : Fin 4, c i j • freeUnitaryTuple (4 * d) (finProdFinEquiv (j, i))) : B) = x i
    rw [map_sum]
    have hq_eq : (∑ j : Fin 4, q (c i j • freeUnitaryTuple (4 * d) (finProdFinEquiv (j, i)))) =
        (⟨x i, StarSubalgebra.subset_cstarGen _ ⟨i, rfl⟩⟩ : C) := by
      rw [huc i]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul,
        FreeGroupCStar.lift_freeUnitaryTuple]; dsimp only [w]; rw [Equiv.symm_apply_apply]
    exact congrArg Subtype.val hq_eq
  have hadj : StarAlgebra.adjoin ℂ (Set.range x) ≤ qB.range := StarAlgebra.adjoin_le hrange_x
  intro y; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨z, hz_mem, hdist⟩ := Metric.mem_closure_iff.mp y.2 ε hε
  obtain ⟨a, ha⟩ := hadj hz_mem
  exact ⟨q a, ⟨a, rfl⟩, by change dist (y : B) (q a : B) < ε; rwa [show (q a : B) = z from ha]⟩

end FreeGroupSurjection

end PaperLib.CStarAlgebra

end
