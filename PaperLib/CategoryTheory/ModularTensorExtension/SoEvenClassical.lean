/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenContinuity
public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenWeyl
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.Basis
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.Killing
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.Serre.Presentation
public import TauCeti.Algebra.Lie.Presentation.Serre.Injective
public import TauCeti.Algebra.Lie.HighestWeight.Basis
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Classical $\mathfrak{so}_{2r}$ Serre Bridge and Tensor-Word Lie Modules

Connects the combinatorial `MinusculeRep r` and tensor-word classical limits (`t = 0`) to
`TauCeti`'s split orthogonal Lie algebra `LieAlgebra.Orthogonal.typeD (Fin r) ℂ`:

* `typeDSerreEquiv`: Serre isomorphism `Matrix.ToLieAlgebra ℂ (CartanMatrix.D r) ≃ₗ⁅ℂ⁆ typeDLie r`.
* `soEvenWeightDual`: injective additive identification `SoEvenWt r → Module.Dual ℂ (typeDCartan r)`
  matching `soEvenCartanPair`, `soEvenSimpleRoot`, `soEvenTwoRho`, and `soEvenDominant`.
* `MinusculeRep.isSerreSystem_classical`, `ClassicalMinMod`, and `ClassicalWordMod`:
  `LieModule ℂ (typeDLie r)` on every minuscule module and tensor word matching `tensorWordClOpE`
  and `tensorWordClOpF`.
-/

@[expose] public section

open scoped BigOperators TensorProduct Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CategoryTheory

/-! ### Local Unfolding Helpers -/

private lemma soEvenSimpleRootVec_eq (r : ℕ) (i a : Fin r) :
    soEvenSimpleRootVec r i a =
      if i.1 + 1 < r then
        (if a.1 = i.1 then 2 else 0) - (if a.1 = i.1 + 1 then 2 else 0)
      else
        (if a.1 = r - 2 then 2 else 0) + (if a.1 = r - 1 then 2 else 0) := rfl

private lemma soEvenInner4_eq {r : ℕ} (w u : Fin r → ℤ) :
    soEvenInner4 w u = ∑ a : Fin r, w a * u a := rfl

private lemma opE_eq {r : ℕ} (M : MinusculeRep r) (i : Fin r) :
    M.opE i = partialStepOp (M.eStep i) := rfl

private lemma opF_eq {r : ℕ} (M : MinusculeRep r) (i : Fin r) :
    M.opF i = partialStepOp (M.fStep i) := rfl

private lemma wtProj_apply_eq {r : ℕ} (M : MinusculeRep r) (w : SoEvenWt r)
    (v : M.idx → ℂ) (q : M.idx) :
    M.wtProj w v q = if M.wt q = w then v q else 0 := rfl

private lemma partialStepOp_apply_eq {idx : Type} [Fintype idx] [DecidableEq idx]
    (step : idx → Option idx) (v : idx → ℂ) (u : idx) :
    partialStepOp step v u = ∑ q : idx, if step q = some u then v q else 0 := rfl

private lemma tensorWordClOpE_cons {r : ℕ} (G : MinusculeRep r) (L : List (MinusculeRep r))
    (i : Fin r) :
    tensorWordClOpE (G :: L) i =
      kroneckerMap (G.opE i) (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) +
        kroneckerMap (G.opKInvExt 0 i) (tensorWordClOpE L i) := rfl

private lemma tensorWordClOpF_cons {r : ℕ} (G : MinusculeRep r) (L : List (MinusculeRep r))
    (i : Fin r) :
    tensorWordClOpF (G :: L) i =
      kroneckerMap (G.opF i) (tensorWordOpKExt L 0 i) +
        kroneckerMap (LinearMap.id : (G.idx → ℂ) →ₗ[ℂ] _) (tensorWordClOpF L i) := rfl

private lemma tensorWordWt_nil {r : ℕ} (p : TensorWordIdx ([] : List (MinusculeRep r))) :
    tensorWordWt [] p = 0 := rfl

private lemma tensorWordWt_cons {r : ℕ} (G : MinusculeRep r) (L : List (MinusculeRep r))
    (a : G.idx) (b : TensorWordIdx L) :
    tensorWordWt (G :: L) (a, b) = G.wt a + tensorWordWt L b := rfl

/-! ### Type-D Serre Equivalence and Weight Dictionary -/

/-- The complex split orthogonal Lie algebra $\mathfrak{so}_{2r}(\mathbb{C})$. -/
abbrev typeDLie (r : ℕ) : Type := LieAlgebra.Orthogonal.typeD (Fin r) ℂ

/-- The diagonal Cartan subalgebra of $\mathfrak{so}_{2r}(\mathbb{C})$. -/
abbrev typeDCartan (r : ℕ) : LieSubalgebra ℂ (typeDLie r) :=
  TauCeti.typeDDiagonalCartan ℂ (Fin r)

/-- The standard Chevalley basis of $\mathfrak{so}_{2r}(\mathbb{C})$ for $r \ge 4$. -/
noncomputable abbrev typeDBasis (r : ℕ) (hr : 4 ≤ r) :
    LieAlgebra.Basis (Fin r) (typeDCartan r) :=
  TauCeti.TypeDStd.lieBasis (K := ℂ) r hr

/-- Nondegeneracy of the Killing form of $\mathfrak{so}_{2r}(\mathbb{C})$ for $r \ge 4$. -/
lemma isKilling_typeDLie (r : ℕ) (hr : 4 ≤ r) : LieAlgebra.IsKilling ℂ (typeDLie r) :=
  TauCeti.TypeDStd.isKilling_typeD (K := ℂ) r hr

/-- Bijectivity of `TauCeti.TypeDStd.serreRepresentation` for $r \ge 4$. -/
theorem bijective_typeDSerreRep (r : ℕ) (hr : 4 ≤ r) :
    Function.Bijective (TauCeti.TypeDStd.serreRepresentation (K := ℂ) r hr) := by
  let _ := isKilling_typeDLie r hr
  let b := typeDBasis r hr
  have hAt : b.Aᵀ = CartanMatrix.D r := by
    rw [TauCeti.TypeDStd.lieBasis_A_eq]
    exact CartanMatrix.D_isSymm r
  have hsys : TauCeti.IsSerreSystem ℂ (CartanMatrix.D r)
      (TauCeti.serreH ℂ b.Aᵀ) (TauCeti.serreE ℂ b.Aᵀ) (TauCeti.serreF ℂ b.Aᵀ) := by
    rw [← hAt]; exact TauCeti.isSerreSystem_serre ℂ b.Aᵀ
  have hsysInv : TauCeti.IsSerreSystem ℂ b.Aᵀ
      (TauCeti.serreH ℂ (CartanMatrix.D r)) (TauCeti.serreE ℂ (CartanMatrix.D r))
      (TauCeti.serreF ℂ (CartanMatrix.D r)) := by
    rw [hAt]; exact TauCeti.isSerreSystem_serre ℂ (CartanMatrix.D r)
  let f := TauCeti.serreLift hsys
  let g := TauCeti.serreLift hsysInv
  have hgf : g.comp f = LieHom.id := by
    have h1 : g.comp f = TauCeti.serreLift (TauCeti.isSerreSystem_serre ℂ (CartanMatrix.D r)) := by
      refine TauCeti.eq_serreLift (fun i ↦ ?_) (fun i ↦ ?_)
      · simp only [LieHom.comp_apply, f, g, TauCeti.serreLift_serreE]
      · simp only [LieHom.comp_apply, f, g, TauCeti.serreLift_serreF]
    have h2 : (LieHom.id : Matrix.ToLieAlgebra ℂ (CartanMatrix.D r) →ₗ⁅ℂ⁆ _) =
        TauCeti.serreLift (TauCeti.isSerreSystem_serre ℂ (CartanMatrix.D r)) := by
      refine TauCeti.eq_serreLift (fun i ↦ rfl) (fun i ↦ rfl)
    exact h1.trans h2.symm
  have hfg : f.comp g = LieHom.id := by
    have h1 : f.comp g = TauCeti.serreLift (TauCeti.isSerreSystem_serre ℂ b.Aᵀ) := by
      refine TauCeti.eq_serreLift (fun i ↦ ?_) (fun i ↦ ?_)
      · simp only [LieHom.comp_apply, f, g, TauCeti.serreLift_serreE]
      · simp only [LieHom.comp_apply, f, g, TauCeti.serreLift_serreF]
    have h2 : (LieHom.id : Matrix.ToLieAlgebra ℂ b.Aᵀ →ₗ⁅ℂ⁆ _) =
        TauCeti.serreLift (TauCeti.isSerreSystem_serre ℂ b.Aᵀ) := by
      refine TauCeti.eq_serreLift (fun i ↦ rfl) (fun i ↦ rfl)
    exact h1.trans h2.symm
  have hEq : TauCeti.TypeDStd.serreRepresentation (K := ℂ) r hr =
      (TauCeti.serreLift (TauCeti.isSerreSystem_lieBasis b)).comp f := by
    have h1 : TauCeti.TypeDStd.serreRepresentation (K := ℂ) r hr =
        TauCeti.serreLift (TauCeti.TypeDStd.isSerreSystem_rootGenerator (K := ℂ) r hr) := by
      refine TauCeti.eq_serreLift (fun i ↦ ?_) (fun i ↦ ?_)
      · exact TauCeti.TypeDStd.serreRepresentation_serreE r hr i
      · exact TauCeti.TypeDStd.serreRepresentation_serreF r hr i
    have h2 : (TauCeti.serreLift (TauCeti.isSerreSystem_lieBasis b)).comp f =
        TauCeti.serreLift (TauCeti.TypeDStd.isSerreSystem_rootGenerator (K := ℂ) r hr) := by
      refine TauCeti.eq_serreLift (fun i ↦ ?_) (fun i ↦ ?_)
      · simp only [LieHom.comp_apply, f, TauCeti.serreLift_serreE, b, typeDBasis,
          TauCeti.TypeDStd.lieBasis_e]
      · simp only [LieHom.comp_apply, f, TauCeti.serreLift_serreF, b, typeDBasis,
          TauCeti.TypeDStd.lieBasis_f]
    exact h1.trans h2.symm
  have hinj1 : Function.Injective f := Function.LeftInverse.injective fun x ↦ by
    simpa [LieHom.comp_apply] using congrArg (fun h ↦ h x) hgf
  have hsurj1 : Function.Surjective f := Function.RightInverse.surjective fun x ↦ by
    simpa [LieHom.comp_apply] using congrArg (fun h ↦ h x) hfg
  have hinj : Function.Injective (TauCeti.TypeDStd.serreRepresentation (K := ℂ) r hr) := by
    rw [hEq]
    exact b.serreLift_injective.comp hinj1
  have hsurj : Function.Surjective (TauCeti.TypeDStd.serreRepresentation (K := ℂ) r hr) := by
    rw [hEq]
    exact (TauCeti.serreLift_surjective (TauCeti.isSerreSystem_lieBasis b) b.span_ef).comp hsurj1
  exact ⟨hinj, hsurj⟩

/-- Serre presentation isomorphism for $\mathfrak{so}_{2r}(\mathbb{C})$ ($r \ge 4$). -/
noncomputable def typeDSerreEquiv (r : ℕ) (hr : 4 ≤ r) :
    Matrix.ToLieAlgebra ℂ (CartanMatrix.D r) ≃ₗ⁅ℂ⁆ typeDLie r :=
  LieEquiv.ofBijective (TauCeti.TypeDStd.serreRepresentation (K := ℂ) r hr)
    (bijective_typeDSerreRep r hr)

@[simp] lemma typeDSerreEquiv_serreH (r : ℕ) (hr : 4 ≤ r) (i : Fin r) :
    typeDSerreEquiv r hr (TauCeti.serreH ℂ (CartanMatrix.D r) i) =
      (typeDBasis r hr).h i := by
  simp [typeDSerreEquiv, typeDBasis]

@[simp] lemma typeDSerreEquiv_serreE (r : ℕ) (hr : 4 ≤ r) (i : Fin r) :
    typeDSerreEquiv r hr (TauCeti.serreE ℂ (CartanMatrix.D r) i) =
      (typeDBasis r hr).e i := by
  simp [typeDSerreEquiv, typeDBasis]

@[simp] lemma typeDSerreEquiv_serreF (r : ℕ) (hr : 4 ≤ r) (i : Fin r) :
    typeDSerreEquiv r hr (TauCeti.serreF ℂ (CartanMatrix.D r) i) =
      (typeDBasis r hr).f i := by
  simp [typeDSerreEquiv, typeDBasis]

lemma typeDSerreEquiv_symm_h (r : ℕ) (hr : 4 ≤ r) (i : Fin r) :
    (typeDSerreEquiv r hr).symm ((typeDBasis r hr).h i) =
      TauCeti.serreH ℂ (CartanMatrix.D r) i := by
  rw [← typeDSerreEquiv_serreH r hr i, LieEquiv.symm_apply_apply]

lemma typeDSerreEquiv_symm_e (r : ℕ) (hr : 4 ≤ r) (i : Fin r) :
    (typeDSerreEquiv r hr).symm ((typeDBasis r hr).e i) =
      TauCeti.serreE ℂ (CartanMatrix.D r) i := by
  rw [← typeDSerreEquiv_serreE r hr i, LieEquiv.symm_apply_apply]

lemma typeDSerreEquiv_symm_f (r : ℕ) (hr : 4 ≤ r) (i : Fin r) :
    (typeDSerreEquiv r hr).symm ((typeDBasis r hr).f i) =
      TauCeti.serreF ℂ (CartanMatrix.D r) i := by
  rw [← typeDSerreEquiv_serreF r hr i, LieEquiv.symm_apply_apply]

/-- Doubled Weyl vector $2\rho \in \mathrm{SoEvenWt}\ r$, with $a$-th entry $2(r - 1 - a)$. -/
def soEvenTwoRho (r : ℕ) : SoEvenWt r :=
  ⟨fun a ↦ 2 * ((r : ℤ) - 1 - (a.1 : ℤ)), fun a b ↦ by
    change (2 * ((r : ℤ) - 1 - (a.1 : ℤ))) % 2 = (2 * ((r : ℤ) - 1 - (b.1 : ℤ))) % 2
    omega⟩

@[simp] lemma soEvenTwoRho_val (r : ℕ) (a : Fin r) :
    (soEvenTwoRho r).1 a = 2 * ((r : ℤ) - 1 - (a.1 : ℤ)) := rfl

lemma two_smul_soEvenTwoRho (r : ℕ) : (2 : ℤ) • soEvenTwoRho r = soEvenFourRho r := by
  apply Subtype.ext; funext a
  change 2 * (2 * ((r : ℤ) - 1 - (a.1 : ℤ))) = 4 * ((r : ℤ) - 1 - (a.1 : ℤ))
  ring

lemma soEvenCartanPair_twoRho {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    soEvenCartanPair r (soEvenTwoRho r) i = 1 := by
  have h := soEvenCartanPair_fourRho hr i
  rw [← two_smul_soEvenTwoRho, soEvenCartanPair_zsmul] at h
  omega

/-- Dominance predicate on `SoEvenWt r`: every simple-coroot pairing is nonnegative. -/
def soEvenDominant (r : ℕ) (w : SoEvenWt r) : Prop :=
  ∀ i : Fin r, 0 ≤ soEvenCartanPair r w i

instance instDecidablePredSoEvenDominant (r : ℕ) : DecidablePred (soEvenDominant r) :=
  fun _ ↦ Fintype.decidableForallFintype

lemma soEvenDominant_zero (r : ℕ) : soEvenDominant r 0 := fun i ↦ by simp

lemma soEvenDominant_add {r : ℕ} {w u : SoEvenWt r}
    (hw : soEvenDominant r w) (hu : soEvenDominant r u) :
    soEvenDominant r (w + u) := fun i ↦ by
  rw [soEvenCartanPair_add]
  exact add_nonneg (hw i) (hu i)

private lemma soEvenCartanPair_eq (r : ℕ) (w : SoEvenWt r) (i : Fin r) :
    soEvenCartanPair r w i =
      if h : i.1 + 1 < r then
        (w.1 i - w.1 ⟨i.1 + 1, h⟩) / 2
      else if 2 ≤ r then
        (w.1 ⟨r - 2, by omega⟩ + w.1 ⟨r - 1, by omega⟩) / 2
      else 0 := rfl

lemma soEvenDominant_alcove {r k : ℕ} (hr : 2 ≤ r) (w : soEvenAlcove r k) :
    soEvenDominant r (soEvenAlcoveToWt w) := by
  intro i
  rw [soEvenCartanPair_eq]
  simp only [soEvenAlcoveToWt_val]
  by_cases h : i.1 + 1 < r
  · simp only [h, ↓reduceDIte]
    have hlt : i < ⟨i.1 + 1, h⟩ := Nat.lt_succ_self i.1
    have hmono := (abs_le.mp (w.2.2.2.1 i ⟨i.1 + 1, h⟩ hlt)).2
    have hpar := w.2.1 i ⟨i.1 + 1, h⟩
    omega
  · simp only [h, ↓reduceDIte, hr]
    have hlt : (⟨r - 2, by omega⟩ : Fin r) < ⟨r - 1, by omega⟩ := by
      change r - 2 < r - 1; omega
    have hfork := (abs_le.mp (w.2.2.2.1 ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ hlt)).1
    have hpar := w.2.1 ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩
    omega

/-- Identify `w ∈ SoEvenWt r` ($w = 2\lambda$) with the Cartan linear functional
$\lambda \in \mathfrak{h}^*$. -/
noncomputable def soEvenWeightDual (r : ℕ) (w : SoEvenWt r) :
    Module.Dual ℂ (typeDCartan r) :=
  TauCeti.typeDWeightEquiv (K := ℂ) (fun a ↦ (w.1 a : ℂ) / 2)

lemma soEvenWeightDual_def (r : ℕ) (w : SoEvenWt r) :
    soEvenWeightDual r w =
      TauCeti.typeDWeightEquiv (K := ℂ) (fun a ↦ (w.1 a : ℂ) / 2) := rfl

@[simp] lemma soEvenWeightDual_zero (r : ℕ) : soEvenWeightDual r 0 = 0 := by
  rw [soEvenWeightDual]
  have hz : (fun a : Fin r ↦ (((0 : SoEvenWt r).1 a : ℂ) / 2)) = 0 := by
    funext a; simp
  rw [hz, map_zero]

lemma soEvenWeightDual_add (r : ℕ) (w u : SoEvenWt r) :
    soEvenWeightDual r (w + u) = soEvenWeightDual r w + soEvenWeightDual r u := by
  rw [soEvenWeightDual, soEvenWeightDual, soEvenWeightDual, ← map_add]
  congr 1; funext a
  simp only [AddSubgroup.coe_add, Pi.add_apply, Int.cast_add, add_div]

lemma soEvenWeightDual_neg (r : ℕ) (w : SoEvenWt r) :
    soEvenWeightDual r (-w) = -soEvenWeightDual r w := by
  rw [soEvenWeightDual, soEvenWeightDual, ← map_neg]
  congr 1; funext a
  simp only [AddSubgroup.coe_neg, Pi.neg_apply, Int.cast_neg, neg_div]

lemma soEvenWeightDual_sub (r : ℕ) (w u : SoEvenWt r) :
    soEvenWeightDual r (w - u) = soEvenWeightDual r w - soEvenWeightDual r u := by
  rw [sub_eq_add_neg, soEvenWeightDual_add, soEvenWeightDual_neg, sub_eq_add_neg]

lemma soEvenWeightDual_zsmul (r : ℕ) (c : ℤ) (w : SoEvenWt r) :
    soEvenWeightDual r (c • w) = c • soEvenWeightDual r w := by
  induction c using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_zsmul, one_zsmul, soEvenWeightDual_add, ih, add_zsmul, one_zsmul]
  | pred n ih =>
    rw [sub_zsmul, one_zsmul, soEvenWeightDual_add, soEvenWeightDual_neg, ih,
      sub_zsmul, one_zsmul]

lemma soEvenWeightDual_nsmul (r : ℕ) (n : ℕ) (w : SoEvenWt r) :
    soEvenWeightDual r (n • w) = n • soEvenWeightDual r w := by
  simpa using soEvenWeightDual_zsmul r (n : ℤ) w

lemma soEvenWeightDual_sum {r : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SoEvenWt r) :
    soEvenWeightDual r (∑ i ∈ s, f i) = ∑ i ∈ s, soEvenWeightDual r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, soEvenWeightDual_add, ih]

lemma soEvenWeightDual_injective (r : ℕ) : Function.Injective (soEvenWeightDual r) := by
  intro w u h
  have h1 := TauCeti.typeDWeightEquiv.injective h
  apply Subtype.ext; funext a
  have ha : ((w.1 a : ℂ) / 2) = ((u.1 a : ℂ) / 2) := congrFun h1 a
  have ha' : (w.1 a : ℂ) = (u.1 a : ℂ) := by
    have := congrArg (· * (2 : ℂ)) ha
    simpa using this
  exact Int.cast_injective ha'

/-- Exact agreement between our doubled simple root vectors and `TauCeti`'s `typeDSimpleRoot`. -/
lemma soEvenSimpleRootVec_eq_two_mul_typeDSimpleRoot {r : ℕ} (hr : 4 ≤ r) (i a : Fin r) :
    soEvenSimpleRootVec r i a = 2 * TauCeti.DynkinType.typeDSimpleRoot r hr i a := by
  rw [soEvenSimpleRootVec_eq]
  by_cases h : i.1 + 1 < r
  · simp only [h, ↓reduceIte, TauCeti.DynkinType.typeDSimpleRoot_of_add_one_lt hr h,
      Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  · simp only [h, ↓reduceIte, TauCeti.DynkinType.typeDSimpleRoot_of_not_add_one_lt hr h,
      Pi.add_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega

/-- Our `soEvenCartanMat` agrees identically with Mathlib's `CartanMatrix.D`. -/
lemma soEvenCartanMat_eq_cartanMatrixD {r : ℕ} (hr : 4 ≤ r) (i j : Fin r) :
    soEvenCartanMat r i j = CartanMatrix.D r i j := by
  have hdot := TauCeti.DynkinType.typeDSimpleRoot_dotProduct_typeDSimpleRoot hr j i
  have hmul : 4 * soEvenCartanMat r i j = 4 * CartanMatrix.D r j i := by
    rw [← soEvenInner4_simpleRoot_simpleRoot (by omega : 2 ≤ r) j i, soEvenInner4_eq]
    rw [← hdot, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [soEvenSimpleRoot_val, soEvenSimpleRootVec_eq_two_mul_typeDSimpleRoot hr]
    ring
  have hsym := (CartanMatrix.D_isSymm r).apply i j
  omega

/-- Evaluation of `soEvenWeightDual r w` on the Chevalley Cartan generator `b.h' i` equals
`soEvenCartanPair r w i`. -/
lemma soEvenWeightDual_apply_h' {r : ℕ} (hr : 4 ≤ r) (w : SoEvenWt r) (i : Fin r) :
    soEvenWeightDual r w ((typeDBasis r hr).h' i) = (soEvenCartanPair r w i : ℂ) := by
  have hmat : (((typeDBasis r hr).h' i : typeDCartan r) :
      Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) =
      ((TauCeti.typeDDiagonalEquiv (K := ℂ) (ι := Fin r)
        (fun a ↦ (TauCeti.DynkinType.typeDSimpleRoot r hr i a : ℂ)) :
          typeDCartan r) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) := by
    have h1 : (((typeDBasis r hr).h' i : typeDCartan r) : typeDLie r) =
        TauCeti.TypeDStd.cartanGenerator (K := ℂ) r hr i :=
      TauCeti.TypeDStd.lieBasis_h (K := ℂ) r hr i
    have h2 := TauCeti.TypeDStd.cartanGenerator_eq_typeDDiagonalEquiv (K := ℂ) r hr i
    exact congrArg Subtype.val (h1.trans h2)
  rw [soEvenWeightDual, TauCeti.typeDWeightEquiv_apply, hmat]
  have hdiag : ∀ a : Fin r,
      (((TauCeti.typeDDiagonalEquiv (K := ℂ) (ι := Fin r)
        (fun j ↦ (TauCeti.DynkinType.typeDSimpleRoot r hr i j : ℂ)) :
          typeDCartan r) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ)) (.inl a) (.inl a) =
        (TauCeti.DynkinType.typeDSimpleRoot r hr i a : ℂ) := fun a ↦ by
    have h := TauCeti.typeDDiagonalEquiv_symm_apply (K := ℂ) (ι := Fin r)
      (TauCeti.typeDDiagonalEquiv (K := ℂ) (ι := Fin r)
        (fun j ↦ (TauCeti.DynkinType.typeDSimpleRoot r hr i j : ℂ))) a
    rw [LinearEquiv.symm_apply_apply] at h
    exact h.symm
  simp_rw [hdiag]
  have hinner : (4 : ℂ) * (soEvenCartanPair r w i : ℂ) =
      ∑ a : Fin r, (w.1 a : ℂ) * (2 * (TauCeti.DynkinType.typeDSimpleRoot r hr i a : ℂ)) := by
    have hi := soEvenInner4_simpleRoot (by omega : 2 ≤ r) w i
    have hi' : ((4 * soEvenCartanPair r w i : ℤ) : ℂ) =
        ((soEvenInner4 w.1 (soEvenSimpleRoot r i).1 : ℤ) : ℂ) := congrArg Int.cast hi.symm
    push_cast at hi'
    rw [hi', soEvenInner4_eq]
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [soEvenSimpleRoot_val, soEvenSimpleRootVec_eq_two_mul_typeDSimpleRoot hr]
    push_cast; ring
  have hsum : ∑ a : Fin r, ((w.1 a : ℂ) / 2) * (TauCeti.DynkinType.typeDSimpleRoot r hr i a : ℂ) =
      (∑ a : Fin r, (w.1 a : ℂ) * (2 * (TauCeti.DynkinType.typeDSimpleRoot r hr i a : ℂ))) / 4 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum, ← hinner]; ring

/-- `soEvenWeightDual` sends our `soEvenSimpleRoot r i` to `(typeDBasis r hr).baseSupp i`. -/
lemma soEvenWeightDual_simpleRoot {r : ℕ} (hr : 4 ≤ r) (i : Fin r) :
    soEvenWeightDual r (soEvenSimpleRoot r i) = (typeDBasis r hr).baseSupp i := by
  let _ := isKilling_typeDLie r hr
  apply (typeDBasis r hr).cartanBasis.ext; intro j
  rw [LieAlgebra.Basis.cartanBasis_apply, soEvenWeightDual_apply_h' hr,
    LieAlgebra.Basis.baseSupp_apply_h', TauCeti.TypeDStd.lieBasis_A_eq]
  have hpair : soEvenCartanPair r (soEvenSimpleRoot r i) j = soEvenCartanMat r j i := rfl
  rw [hpair, soEvenCartanMat_eq_cartanMatrixD hr, (CartanMatrix.D_isSymm r).apply j i]

/-- `soEvenWeightDual` sends `soEvenTwoRho r` to the Weyl vector $\rho$ of `typeDBasis r hr`. -/
lemma soEvenWeightDual_twoRho {r : ℕ} (hr : 4 ≤ r) :
    let _ := isKilling_typeDLie r hr
    let _ := (typeDBasis r hr).isCartanSubalgebra
    let _ := (typeDBasis r hr).isTriangularizable
    soEvenWeightDual r (soEvenTwoRho r) =
      TauCeti.weylVector (LieAlgebra.IsKilling.rootSystem (typeDCartan r))
        (typeDBasis r hr).base := by
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  apply (typeDBasis r hr).cartanBasis.ext; intro j
  rw [LieAlgebra.Basis.cartanBasis_apply, soEvenWeightDual_apply_h' hr,
    soEvenCartanPair_twoRho (by omega : 2 ≤ r) j, Int.cast_one]
  have hcor := TauCeti.coroot'_weylVector (LieAlgebra.IsKilling.rootSystem (typeDCartan r))
    (typeDBasis r hr).base ((typeDBasis r hr).baseSupportEquiv j).2
  simpa [TauCeti.rootSystem_coroot'_apply,
    LieAlgebra.Basis.coroot_eq_h'] using hcor.symm

/-- Dominance in `SoEvenWt r` agrees with `TauCeti.IsDominantIntegral` on `soEvenWeightDual`. -/
lemma isDominantIntegral_soEvenWeightDual_iff {r : ℕ} (hr : 4 ≤ r) (w : SoEvenWt r) :
    let _ := isKilling_typeDLie r hr
    let _ := (typeDBasis r hr).isCartanSubalgebra
    let _ := (typeDBasis r hr).isTriangularizable
    TauCeti.IsDominantIntegral (typeDBasis r hr).base (soEvenWeightDual r w) ↔
      soEvenDominant r w := by
  dsimp only
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  rw [LieAlgebra.Basis.isDominantIntegral_base_iff (typeDBasis r hr)]
  constructor
  · intro h i
    rcases h i with ⟨n, hn⟩
    rw [soEvenWeightDual_apply_h' hr] at hn
    have hz : soEvenCartanPair r w i = (n : ℤ) := Int.cast_injective (by simpa using hn)
    omega
  · intro h i
    refine ⟨(soEvenCartanPair r w i).toNat, ?_⟩
    rw [soEvenWeightDual_apply_h' hr, ← Int.cast_natCast (R := ℂ), Int.toNat_of_nonneg (h i)]

/-! ### Classical Serre Relations for Every Minuscule Representation -/

namespace MinusculeRep

variable {r : ℕ} (M : MinusculeRep r)

/-- Diagonal classical Cartan operator $H_i$ on `M.idx → ℂ`. -/
def opH (i : Fin r) : (M.idx → ℂ) →ₗ[ℂ] (M.idx → ℂ) where
  toFun v p := (soEvenCartanPair r (M.wt p) i : ℂ) * v p
  map_add' _ _ := by ext p; simp [mul_add]
  map_smul' _ _ := by ext p; simp [mul_left_comm]

@[simp] lemma opH_single (i : Fin r) (p : M.idx) :
    M.opH i (Pi.single p (1 : ℂ)) = (soEvenCartanPair r (M.wt p) i : ℂ) • Pi.single p 1 := by
  ext q
  simp only [opH, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

lemma opE_comp_opE_self (i : Fin r) : M.opE i ∘ₗ M.opE i = 0 := by
  apply (Pi.basisFun ℂ M.idx).ext; intro p
  simp only [Pi.basisFun_apply, opE_eq, partialStepOp_comp_single, LinearMap.zero_apply]
  cases h1 : M.eStep i p with
  | none => rfl
  | some q =>
    simp only [Option.bind_some]
    have hf : M.fStep i q = some p := (M.eStep_iff_fStep i p q).mp h1
    cases h2 : M.eStep i q with
    | none => rfl
    | some u =>
      exact (M.eStep_fStep_disjoint i q (by simp [h2]) (by simp [hf])).elim

lemma opE_comp_opE_comp_opE_of_adj {hr : 4 ≤ r} {i j : Fin r}
    (hadj : CartanMatrix.D r i j = -1) :
    M.opE i ∘ₗ M.opE j ∘ₗ M.opE i = 0 := by
  apply (Pi.basisFun ℂ M.idx).ext; intro p
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, opE_eq, partialStepOp_single,
    LinearMap.zero_apply]
  cases h1 : M.eStep i p with
  | none => simp
  | some q =>
    simp only [partialStepOp_single]
    cases h2 : M.eStep j q with
    | none => simp
    | some u =>
      simp only [partialStepOp_single]
      cases h3 : M.eStep i u with
      | none => rfl
      | some v =>
        exfalso
        have hp : soEvenCartanPair r (M.wt p) i = -1 := by
          have hc := M.cartan_eq i p
          have hnf : (M.fStep i p).isSome = false := by
            cases hf : M.fStep i p with
            | none => rfl
            | some w => exact (M.eStep_fStep_disjoint i p (by simp [h1]) (by simp [hf])).elim
          simp only [h1, Option.isSome_some, hnf, Bool.false_eq_true, ↓reduceIte] at hc
          exact hc
        have hu : soEvenCartanPair r (M.wt u) i = -1 := by
          have hc := M.cartan_eq i u
          have hnf : (M.fStep i u).isSome = false := by
            cases hf : M.fStep i u with
            | none => rfl
            | some w => exact (M.eStep_fStep_disjoint i u (by simp [h3]) (by simp [hf])).elim
          simp only [h3, Option.isSome_some, hnf, Bool.false_eq_true, ↓reduceIte] at hc
          exact hc
        have hwtu : M.wt u = M.wt p + soEvenSimpleRoot r i + soEvenSimpleRoot r j := by
          rw [M.eStep_wt j q u h2, M.eStep_wt i p q h1]
        have hpair : soEvenCartanPair r (M.wt u) i = 0 := by
          rw [hwtu, soEvenCartanPair_add, soEvenCartanPair_add, hp]
          have hdi : soEvenCartanPair r (soEvenSimpleRoot r i) i = 2 :=
            soEvenCartanMat_diag (by omega : 2 ≤ r) i
          have hdj : soEvenCartanPair r (soEvenSimpleRoot r j) i = -1 := by
            change soEvenCartanMat r i j = -1
            rw [soEvenCartanMat_eq_cartanMatrixD hr, hadj]
          omega
        omega

lemma lie_opE_opE_of_zero {hr : 4 ≤ r} {i j : Fin r}
    (hij : i ≠ j) (hzero : CartanMatrix.D r i j = 0) :
    ⁅M.opE i, M.opE j⁆ = 0 := by
  classical
  let X : (M.idx → ℂ) →ₗ[ℂ] (M.idx → ℂ) := ⁅M.opE i, M.opE j⁆
  have hH_E : ∀ a b : Fin r, ⁅M.opH a, M.opE b⁆ =
      (CartanMatrix.D r a b : ℂ) • M.opE b := fun a b ↦ by
    apply (Pi.basisFun ℂ M.idx).ext; intro p
    simp only [Pi.basisFun_apply, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
      opH_single, map_smul, LinearMap.smul_apply, opE_eq, partialStepOp_single]
    cases he : M.eStep b p with
    | none => simp
    | some q =>
      simp only [opH_single, M.eStep_wt b p q he, soEvenCartanPair_add, Int.cast_add]
      have hcm : soEvenCartanPair r (soEvenSimpleRoot r b) a = CartanMatrix.D r a b := by
        change soEvenCartanMat r a b = CartanMatrix.D r a b
        exact soEvenCartanMat_eq_cartanMatrixD hr a b
      rw [hcm, ← sub_smul]; congr 1; ring
  have hEF : ∀ a b : Fin r, ⁅M.opE a, M.opF b⁆ = if a = b then M.opH a else 0 := fun a b ↦ by
    apply (Pi.basisFun ℂ M.idx).ext; intro p
    simp only [Pi.basisFun_apply, Ring.lie_def]
    change (M.opE a ∘ₗ M.opF b - M.opF b ∘ₗ M.opE a) (Pi.single p 1) = _
    rw [M.comm_EF_classical a b p]
    split_ifs <;> simp
  have hcommF : ∀ k : Fin r, ⁅M.opF k, X⁆ = 0 := fun k ↦ by
    change ⁅M.opF k, ⁅M.opE i, M.opE j⁆⁆ = 0
    rw [leibniz_lie, ← lie_skew (M.opF k) (M.opE i), ← lie_skew (M.opF k) (M.opE j),
      hEF i k, hEF j k]
    by_cases hki : i = k
    · subst hki
      have hjk : j ≠ i := Ne.symm hij
      simp only [↓reduceIte, hjk, neg_zero, lie_zero, add_zero, neg_lie, hH_E i j, hzero,
        Int.cast_zero, zero_smul, neg_zero]
    · by_cases hkj : j = k
      · subst hkj
        simp only [hki, ↓reduceIte, neg_zero, zero_lie, zero_add, lie_neg]
        have hji : CartanMatrix.D r j i = 0 :=
          ((CartanMatrix.D_isSymm r).apply i j).trans hzero
        rw [lie_skew, hH_E j i, hji, Int.cast_zero, zero_smul]
      · simp [hki, hkj]
  have hXF : ∀ k : Fin r, ∀ v : M.idx → ℂ, M.opF k (X v) = X (M.opF k v) := fun k v ↦ by
    have h0 := congrArg (fun f : (M.idx → ℂ) →ₗ[ℂ] _ ↦ f v) (hcommF k)
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply,
      sub_eq_zero] at h0
    exact h0
  let ht : M.idx → ℤ := fun p ↦ soEvenInner4 (M.wt p).1 (soEvenFourRho r).1
  have hX_wt : ∀ p : M.idx,
      M.wtProj (M.wt p + soEvenSimpleRoot r i + soEvenSimpleRoot r j)
        (X (Pi.single p 1)) = X (Pi.single p 1) := fun p ↦ by
    have h1 := M.opE_wtProj i (M.wt p + soEvenSimpleRoot r j)
    have h2 := M.opE_wtProj j (M.wt p)
    have h3 := M.opE_wtProj j (M.wt p + soEvenSimpleRoot r i)
    have h4 := M.opE_wtProj i (M.wt p)
    have hcomm_add : M.wt p + soEvenSimpleRoot r j + soEvenSimpleRoot r i =
        M.wt p + soEvenSimpleRoot r i + soEvenSimpleRoot r j := by abel
    have hA : M.wtProj (M.wt p + soEvenSimpleRoot r i + soEvenSimpleRoot r j)
        (M.opE i (M.opE j (Pi.single p 1))) = M.opE i (M.opE j (Pi.single p 1)) := by
      rw [← hcomm_add]
      have a1 := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f (M.opE j (Pi.single p 1))) h1
      have a2 := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f (Pi.single p 1)) h2
      simp only [LinearMap.comp_apply, wtProj_single, ↓reduceIte] at a1 a2
      rw [a1, a2]
    have hB : M.wtProj (M.wt p + soEvenSimpleRoot r i + soEvenSimpleRoot r j)
        (M.opE j (M.opE i (Pi.single p 1))) = M.opE j (M.opE i (Pi.single p 1)) := by
      have b1 := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f (M.opE i (Pi.single p 1))) h3
      have b2 := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f (Pi.single p 1)) h4
      simp only [LinearMap.comp_apply, wtProj_single, ↓reduceIte] at b1 b2
      rw [b1, b2]
    have hXapp : X (Pi.single p 1) =
        M.opE i (M.opE j (Pi.single p 1)) - M.opE j (M.opE i (Pi.single p 1)) := by
      simp only [X, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp]
    rw [hXapp, map_sub, hA, hB]
  let S : Finset M.idx := Finset.univ.filter fun p ↦ X (Pi.single p 1) ≠ 0
  have hSempty : S = ∅ := by
    by_contra hne
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨p, hpS, hpMin⟩ := S.exists_min_image ht hSne
    have hpX : X (Pi.single p 1) ≠ 0 := (Finset.mem_filter.mp hpS).2
    have hFzero : ∀ k : Fin r, M.opF k (X (Pi.single p 1)) = 0 := fun k ↦ by
      rw [hXF k, opF_eq, partialStepOp_single]
      cases hf : M.fStep k p with
      | none => simp
      | some q =>
        by_contra hq0
        have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq0⟩
        have hle := hpMin q hqS
        have hwtq : M.wt p = M.wt q + soEvenSimpleRoot r k :=
          M.eStep_wt k q p ((M.eStep_iff_fStep k q p).mpr hf)
        have hgt : ht p = ht q + 8 := by
          simp only [ht, hwtq, AddSubgroup.coe_add, soEvenInner4_add_left,
            soEvenInner4_comm (soEvenSimpleRoot r k).1,
            soEvenInner4_simpleRoot (by omega : 2 ≤ r),
            soEvenCartanPair_fourRho (by omega : 2 ≤ r)]
          ring
        omega
    have hsupp : ∀ q : M.idx, X (Pi.single p 1) q ≠ 0 →
        M.wt q = M.wt p + soEvenSimpleRoot r i + soEvenSimpleRoot r j := fun q hq ↦ by
      have hqw := congrFun (hX_wt p) q
      rw [wtProj_apply_eq] at hqw
      split_ifs at hqw with h
      · exact h
      · exact (hq hqw.symm).elim
    obtain ⟨q, hq⟩ : ∃ q : M.idx, X (Pi.single p 1) q ≠ 0 := by
      by_contra hall; push Not at hall
      exact hpX (funext hall)
    have hqne : q ≠ M.pMin := by
      intro hqmin; subst hqmin
      have h1 : ht M.pMin ≤ ht p := M.ht_ge_min p
      have h2 := hsupp M.pMin hq
      have hgt : ht M.pMin = ht p + 16 := by
        simp only [ht, h2, AddSubgroup.coe_add, soEvenInner4_add_left,
          soEvenInner4_comm (soEvenSimpleRoot r i).1,
          soEvenInner4_comm (soEvenSimpleRoot r j).1,
          soEvenInner4_simpleRoot (by omega : 2 ≤ r),
          soEvenCartanPair_fourRho (by omega : 2 ≤ r)]
        ring
      omega
    obtain ⟨k, hk⟩ := M.unique_lw q hqne
    cases hfk : M.fStep k q with
    | none => simp [hfk] at hk
    | some u =>
      have hFk0 := congrFun (hFzero k) u
      have hcalc : M.opF k (X (Pi.single p 1)) u = X (Pi.single p 1) q := by
        rw [opF_eq, partialStepOp_apply_eq]
        rw [Finset.sum_eq_single q]
        · simp [hfk]
        · intro q' _ hq'ne
          by_cases hfq' : M.fStep k q' = some u
          · have h1 := (M.eStep_iff_fStep k u q).mpr hfk
            have h2 := (M.eStep_iff_fStep k u q').mpr hfq'
            rw [h1] at h2
            exact (hq'ne (Option.some.inj h2).symm).elim
          · simp [hfq']
        · intro hq'; exact (hq' (Finset.mem_univ q)).elim
      rw [hcalc] at hFk0
      exact hq hFk0
  apply (Pi.basisFun ℂ M.idx).ext; intro p
  simp only [Pi.basisFun_apply, LinearMap.zero_apply]
  by_contra hne
  have hmem : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩
  rw [hSempty] at hmem
  exact Finset.notMem_empty p hmem

/-- Every `MinusculeRep r` ($r \ge 4$) satisfies the type-$D_r$ Serre relations classically. -/
theorem isSerreSystem_classical (hr : 4 ≤ r) :
    TauCeti.IsSerreSystem ℂ (CartanMatrix.D r) M.opH M.opE M.opF where
  lie_H_H i j := by
    apply (Pi.basisFun ℂ M.idx).ext; intro p
    simp only [Pi.basisFun_apply, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
      opH_single, map_smul, LinearMap.zero_apply]
    rw [smul_comm, sub_self]
  lie_E_F_self i := by
    apply (Pi.basisFun ℂ M.idx).ext; intro p
    simp only [Pi.basisFun_apply, Ring.lie_def]
    change (M.opE i ∘ₗ M.opF i - M.opF i ∘ₗ M.opE i) (Pi.single p 1) = _
    rw [M.comm_EF_classical i i p]
    simp
  lie_E_F_of_ne i j hij := by
    apply (Pi.basisFun ℂ M.idx).ext; intro p
    simp only [Pi.basisFun_apply, Ring.lie_def]
    change (M.opE i ∘ₗ M.opF j - M.opF j ∘ₗ M.opE i) (Pi.single p 1) = _
    rw [M.comm_EF_classical i j p]
    simp [hij]
  lie_H_E i j := by
    apply (Pi.basisFun ℂ M.idx).ext; intro p
    simp only [Pi.basisFun_apply, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
      opH_single, map_smul, LinearMap.smul_apply, opE_eq, partialStepOp_single]
    cases he : M.eStep j p with
    | none => simp
    | some q =>
      simp only [opH_single, M.eStep_wt j p q he, soEvenCartanPair_add, Int.cast_add]
      have hcm : soEvenCartanPair r (soEvenSimpleRoot r j) i = CartanMatrix.D r i j := by
        change soEvenCartanMat r i j = CartanMatrix.D r i j
        exact soEvenCartanMat_eq_cartanMatrixD hr i j
      rw [hcm, ← sub_smul, ← Int.cast_smul_eq_zsmul ℂ]
      congr 1; ring
  lie_H_F i j := by
    apply (Pi.basisFun ℂ M.idx).ext; intro p
    simp only [Pi.basisFun_apply, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
      opH_single, map_smul, opF_eq, partialStepOp_single]
    cases hf : M.fStep j p with
    | none => simp [hf]
    | some q =>
      have hwt : M.wt q = M.wt p - soEvenSimpleRoot r j := by
        have h := M.eStep_wt j q p ((M.eStep_iff_fStep j q p).mpr hf)
        rw [h]; abel
      simp only [opH_single, hwt, soEvenCartanPair_sub, Int.cast_sub, LinearMap.neg_apply,
        LinearMap.smul_apply, partialStepOp_single, hf]
      have hcm : soEvenCartanPair r (soEvenSimpleRoot r j) i = CartanMatrix.D r i j := by
        change soEvenCartanMat r i j = CartanMatrix.D r i j
        exact soEvenCartanMat_eq_cartanMatrixD hr i j
      rw [hcm, ← sub_smul, ← Int.cast_smul_eq_zsmul ℂ, ← neg_smul]
      congr 1; ring
  ad_pow_lie_E_E i j := by
    by_cases hzero : CartanMatrix.D r i j = 0
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hzero, M.lie_opE_opE_of_zero (hr := hr) hij hzero]
    · by_cases hij : i = j
      · subst hij; simp
      · rcases CartanMatrix.isSimplyLaced_D r hij with h0 | hadj
        · exact (hzero h0).elim
        · have h1 : (-CartanMatrix.D r i j).toNat = 1 := by simp [hadj]
          rw [h1, pow_one, LieAlgebra.ad_apply]
          have hE2 : M.opE i * M.opE i = 0 := M.opE_comp_opE_self i
          have hE3 : M.opE i * M.opE j * M.opE i = 0 :=
            M.opE_comp_opE_comp_opE_of_adj (hr := hr) hadj
          rw [Ring.lie_def, Ring.lie_def, mul_sub, sub_mul, ← mul_assoc, hE2, zero_mul,
            zero_sub, mul_assoc (M.opE j), hE2, mul_zero, sub_zero, ← mul_assoc, hE3, neg_zero,
            sub_zero]
  ad_pow_lie_F_F i j := by
    have htr : ∀ A B : (M.idx → ℂ) →ₗ[ℂ] (M.idx → ℂ),
        (∀ p q, A (Pi.single p 1) q = B (Pi.single q 1) p) → B = 0 → A = 0 := by
      intro A B hAB hB
      apply (Pi.basisFun ℂ M.idx).ext; intro p
      ext q; simp only [Pi.basisFun_apply, LinearMap.zero_apply, Pi.zero_apply]
      rw [hAB p q, hB]; rfl
    have htr_comp : ∀ A₁ A₂ B₁ B₂ : (M.idx → ℂ) →ₗ[ℂ] (M.idx → ℂ),
        (∀ p q, A₁ (Pi.single p 1) q = B₁ (Pi.single q 1) p) →
        (∀ p q, A₂ (Pi.single p 1) q = B₂ (Pi.single q 1) p) →
        ∀ p q, (A₁ * A₂) (Pi.single p 1) q = (B₂ * B₁) (Pi.single q 1) p := by
      intro A₁ A₂ B₁ B₂ h1 h2 p q
      have hvec : ∀ (T : (M.idx → ℂ) →ₗ[ℂ] (M.idx → ℂ)) (v : M.idx → ℂ),
          T v = ∑ u : M.idx, v u • T (Pi.single u 1) := fun T v ↦ by
        conv_lhs => rw [← Finset.univ_sum_single v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [show Pi.single u (v u) = v u • Pi.single u (1 : ℂ) by
          ext w; simp [Pi.single_apply], map_smul]
      simp only [mul_apply_eq_comp]
      rw [hvec A₁ (A₂ (Pi.single p 1)), hvec B₂ (B₁ (Pi.single q 1))]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [h1 u q, h2 p u, mul_comm]
    have hEF_tr : ∀ a : Fin r, ∀ p q,
        M.opF a (Pi.single p 1) q = M.opE a (Pi.single q 1) p :=
      fun a p q ↦ (M.opE_transpose_opF a q p).symm
    by_cases hzero : CartanMatrix.D r i j = 0
    · by_cases hij : i = j
      · subst hij; simp
      · simp only [hzero, neg_zero, Int.toNat_zero, pow_zero, one_apply_eq_self]
        refine htr ⁅M.opF i, M.opF j⁆ (-⁅M.opE i, M.opE j⁆) (fun p q ↦ ?_) ?_
        · simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.neg_apply, Pi.sub_apply,
            Pi.neg_apply, htr_comp _ _ _ _ (hEF_tr i) (hEF_tr j),
            htr_comp _ _ _ _ (hEF_tr j) (hEF_tr i)]
          ring
        · rw [M.lie_opE_opE_of_zero (hr := hr) hij hzero, neg_zero]
    · by_cases hij : i = j
      · subst hij; simp
      · rcases CartanMatrix.isSimplyLaced_D r hij with h0 | hadj
        · exact (hzero h0).elim
        · have h1 : (-CartanMatrix.D r i j).toNat = 1 := by simp [hadj]
          rw [h1, pow_one, LieAlgebra.ad_apply]
          have hF2 : M.opF i * M.opF i = 0 :=
            htr _ (M.opE i * M.opE i)
              (htr_comp _ _ _ _ (hEF_tr i) (hEF_tr i)) (M.opE_comp_opE_self i)
          have hF3 : M.opF i * M.opF j * M.opF i = 0 := by
            refine htr _ (M.opE i * (M.opE j * M.opE i)) ?_ ?_
            · exact htr_comp _ _ _ _
                (htr_comp _ _ _ _ (hEF_tr i) (hEF_tr j)) (hEF_tr i)
            · rw [← mul_assoc]
              exact M.opE_comp_opE_comp_opE_of_adj (hr := hr) hadj
          rw [Ring.lie_def, Ring.lie_def, mul_sub, sub_mul, ← mul_assoc, hF2, zero_mul,
            zero_sub, mul_assoc (M.opF j), hF2, mul_zero, sub_zero, ← mul_assoc, hF3, neg_zero,
            sub_zero]

/-- Classical Lie algebra representation of $\mathfrak{so}_{2r}(\mathbb{C})$ on `M.idx → ℂ`. -/
noncomputable def toClassicalLieHom (hr : 4 ≤ r) :
    typeDLie r →ₗ⁅ℂ⁆ Module.End ℂ (M.idx → ℂ) :=
  (TauCeti.serreLift (M.isSerreSystem_classical hr)).comp (typeDSerreEquiv r hr).symm.toLieHom

lemma toClassicalLieHom_h (hr : 4 ≤ r) (i : Fin r) :
    M.toClassicalLieHom hr ((typeDBasis r hr).h i) = M.opH i := by
  rw [toClassicalLieHom, LieHom.comp_apply, LieEquiv.coe_toLieHom,
    ← typeDSerreEquiv_serreH r hr i, LieEquiv.symm_apply_apply, TauCeti.serreLift_serreH]

lemma toClassicalLieHom_e (hr : 4 ≤ r) (i : Fin r) :
    M.toClassicalLieHom hr ((typeDBasis r hr).e i) = M.opE i := by
  rw [toClassicalLieHom, LieHom.comp_apply, LieEquiv.coe_toLieHom,
    ← typeDSerreEquiv_serreE r hr i, LieEquiv.symm_apply_apply, TauCeti.serreLift_serreE]

lemma toClassicalLieHom_f (hr : 4 ≤ r) (i : Fin r) :
    M.toClassicalLieHom hr ((typeDBasis r hr).f i) = M.opF i := by
  rw [toClassicalLieHom, LieHom.comp_apply, LieEquiv.coe_toLieHom,
    ← typeDSerreEquiv_serreF r hr i, LieEquiv.symm_apply_apply, TauCeti.serreLift_serreF]

end MinusculeRep

/-! ### Classical `LieModule` Structures on Minuscule Modules and Tensor Words -/

/-- Kronecker-product tensor representation of a Lie algebra on `(ι₁ × ι₂ → ℂ)`. -/
noncomputable def kroneckerLieHom {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (ρ₁ : L →ₗ⁅ℂ⁆ Module.End ℂ (ι₁ → ℂ))
    (ρ₂ : L →ₗ⁅ℂ⁆ Module.End ℂ (ι₂ → ℂ)) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (ι₁ × ι₂ → ℂ) where
  toFun x := kroneckerMap (ρ₁ x) LinearMap.id + kroneckerMap LinearMap.id (ρ₂ x)
  map_add' x y := by
    classical
    apply (Pi.basisFun ℂ (ι₁ × ι₂)).ext; rintro ⟨a, b⟩
    ext ⟨c, d⟩
    simp only [Pi.basisFun_apply, map_add, LinearMap.add_apply, Pi.add_apply,
      kroneckerMap_single_apply, LinearMap.id_apply]
    ring
  map_smul' c x := by
    classical
    apply (Pi.basisFun ℂ (ι₁ × ι₂)).ext; rintro ⟨a, b⟩
    ext ⟨u, v⟩
    simp only [Pi.basisFun_apply, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, kroneckerMap_single_apply, LinearMap.id_apply,
      RingHom.id_apply]
    ring
  map_lie' {x y} := by
    classical
    have hcomp : ∀ (A₁ B₁ : (ι₁ → ℂ) →ₗ[ℂ] (ι₁ → ℂ)) (A₂ B₂ : (ι₂ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)),
        kroneckerMap A₁ A₂ * kroneckerMap B₁ B₂ = kroneckerMap (A₁ * B₁) (A₂ * B₂) := by
      intro A₁ B₁ A₂ B₂
      exact kroneckerMap_comp A₁ B₁ A₂ B₂
    have haddL : ∀ (A B : (ι₁ → ℂ) →ₗ[ℂ] (ι₁ → ℂ)) (C : (ι₂ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)),
        kroneckerMap (A - B) C = kroneckerMap A C - kroneckerMap B C := by
      intro A B C
      apply (Pi.basisFun ℂ (ι₁ × ι₂)).ext; rintro ⟨a, b⟩
      ext ⟨u, v⟩
      simp only [Pi.basisFun_apply, LinearMap.sub_apply, Pi.sub_apply, kroneckerMap_single_apply]
      ring
    have haddR : ∀ (C : (ι₁ → ℂ) →ₗ[ℂ] (ι₁ → ℂ)) (A B : (ι₂ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)),
        kroneckerMap C (A - B) = kroneckerMap C A - kroneckerMap C B := by
      intro C A B
      apply (Pi.basisFun ℂ (ι₁ × ι₂)).ext; rintro ⟨a, b⟩
      ext ⟨u, v⟩
      simp only [Pi.basisFun_apply, LinearMap.sub_apply, Pi.sub_apply, kroneckerMap_single_apply]
      ring
    have hidL1 : ∀ A : (ι₁ → ℂ) →ₗ[ℂ] (ι₁ → ℂ), A * LinearMap.id = A := fun _ ↦ rfl
    have hidR1 : ∀ A : (ι₁ → ℂ) →ₗ[ℂ] (ι₁ → ℂ), LinearMap.id * A = A := fun _ ↦ rfl
    have hidL2 : ∀ A : (ι₂ → ℂ) →ₗ[ℂ] (ι₂ → ℂ), A * LinearMap.id = A := fun _ ↦ rfl
    have hidR2 : ∀ A : (ι₂ → ℂ) →ₗ[ℂ] (ι₂ → ℂ), LinearMap.id * A = A := fun _ ↦ rfl
    simp only [LieHom.map_lie, Ring.lie_def, mul_add, add_mul, hcomp, haddL, haddR,
      hidL1, hidR1, hidL2, hidR2]
    abel

/-- Classical $\mathfrak{so}_{2r}(\mathbb{C})$ Lie representation on `TensorWordIdx L → ℂ`. -/
noncomputable def tensorWordClassicalLieHom {r : ℕ} (hr : 4 ≤ r) :
    (L : List (MinusculeRep r)) → typeDLie r →ₗ⁅ℂ⁆ Module.End ℂ (TensorWordIdx L → ℂ)
  | [] => 0
  | G :: L => kroneckerLieHom (G.toClassicalLieHom hr) (tensorWordClassicalLieHom hr L)

lemma tensorWordClassicalLieHom_e {r : ℕ} (hr : 4 ≤ r) (L : List (MinusculeRep r)) (i : Fin r) :
    tensorWordClassicalLieHom hr L ((typeDBasis r hr).e i) = tensorWordClOpE L i := by
  induction L with
  | nil => rfl
  | cons G L ih =>
    simp only [tensorWordClassicalLieHom, kroneckerLieHom, LieHom.coe_mk,
      MinusculeRep.toClassicalLieHom_e, ih, tensorWordClOpE_cons, MinusculeRep.opKInvExt_zero]

lemma tensorWordClassicalLieHom_f {r : ℕ} (hr : 4 ≤ r) (L : List (MinusculeRep r)) (i : Fin r) :
    tensorWordClassicalLieHom hr L ((typeDBasis r hr).f i) = tensorWordClOpF L i := by
  induction L with
  | nil => rfl
  | cons G L ih =>
    simp only [tensorWordClassicalLieHom, kroneckerLieHom, LieHom.coe_mk,
      MinusculeRep.toClassicalLieHom_f, ih, tensorWordClOpF_cons, tensorWordOpKExt_zero]

lemma tensorWordClassicalLieHom_h_single {r : ℕ} (hr : 4 ≤ r) (L : List (MinusculeRep r))
    (i : Fin r) (p : TensorWordIdx L) :
    tensorWordClassicalLieHom hr L ((typeDBasis r hr).h i) (Pi.single p 1) =
      (soEvenCartanPair r (tensorWordWt L p) i : ℂ) • Pi.single p 1 := by
  induction L with
  | nil => simp [tensorWordClassicalLieHom, tensorWordWt_nil]
  | cons G L ih =>
    rcases p with ⟨a, b⟩
    simp only [tensorWordClassicalLieHom, kroneckerLieHom, LieHom.coe_mk, LinearMap.add_apply,
      MinusculeRep.toClassicalLieHom_h]
    ext ⟨u, v⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kroneckerMap_single_apply,
      LinearMap.id_apply, MinusculeRep.opH_single, ih b, tensorWordWt_cons, soEvenCartanPair_add,
      Int.cast_add]
    by_cases h : (u, v) = (a, b)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
    · have h' : u ≠ a ∨ v ≠ b := by
        by_contra hboth; push Not at hboth; exact h (Prod.ext hboth.1 hboth.2)
      rcases h' with hu | hv
      · simp [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne h]
      · simp [Pi.single_eq_of_ne hv, Pi.single_eq_of_ne h]

/-- Thin wrapper giving `M.idx → ℂ` a canonical `LieModule ℂ (typeDLie r)` structure. -/
structure ClassicalMinMod {r : ℕ} (M : MinusculeRep r) (hr : 4 ≤ r) where
  /-- Underlying coordinate vector in `M.idx → ℂ`. -/
  val : M.idx → ℂ

/-- Thin wrapper giving `TensorWordIdx L → ℂ` a canonical `LieModule ℂ (typeDLie r)` structure. -/
structure ClassicalWordMod {r : ℕ} (L : List (MinusculeRep r)) (hr : 4 ≤ r) where
  /-- Underlying coordinate vector in `TensorWordIdx L → ℂ`. -/
  val : TensorWordIdx L → ℂ

namespace ClassicalMinMod

variable {r : ℕ} {M : MinusculeRep r} {hr : 4 ≤ r}

instance : AddCommGroup (ClassicalMinMod M hr) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  add_assoc a b c := by cases a; cases b; cases c; exact congrArg mk (add_assoc _ _ _)
  zero_add a := by cases a; exact congrArg mk (zero_add _)
  add_zero a := by cases a; exact congrArg mk (add_zero _)
  neg_add_cancel a := by cases a; exact congrArg mk (neg_add_cancel _)
  add_comm a b := by cases a; cases b; exact congrArg mk (add_comm _ _)
  sub_eq_add_neg a b := by cases a; cases b; exact congrArg mk (sub_eq_add_neg _ _)
  nsmul_zero a := by cases a; exact congrArg mk (zero_nsmul _)
  nsmul_succ n a := by cases a; exact congrArg mk (succ_nsmul _ _)
  zsmul_zero' a := by cases a; exact congrArg mk (zero_zsmul _)
  zsmul_succ' n a := by cases a; exact congrArg mk (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n a := by cases a; exact congrArg mk (SubNegMonoid.zsmul_neg' n _)

instance : Module ℂ (ClassicalMinMod M hr) where
  smul c a := ⟨c • a.val⟩
  one_smul a := by cases a; exact congrArg mk (one_smul _ _)
  mul_smul c d a := by cases a; exact congrArg mk (mul_smul _ _ _)
  smul_zero c := congrArg mk (smul_zero c)
  smul_add c a b := by cases a; cases b; exact congrArg mk (smul_add _ _ _)
  add_smul c d a := by cases a; exact congrArg mk (add_smul _ _ _)
  zero_smul a := by cases a; exact congrArg mk (zero_smul _ _)

/-- Coordinate linear equivalence `ClassicalMinMod M hr ≃ₗ[ℂ] (M.idx → ℂ)`. -/
def toFunEquiv (M : MinusculeRep r) (hr : 4 ≤ r) :
    ClassicalMinMod M hr ≃ₗ[ℂ] (M.idx → ℂ) where
  toFun := ClassicalMinMod.val
  invFun := ClassicalMinMod.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℂ (ClassicalMinMod M hr) :=
  (toFunEquiv M hr).symm.finiteDimensional

noncomputable instance : LieRingModule (typeDLie r) (ClassicalMinMod M hr) where
  bracket x v := ⟨M.toClassicalLieHom hr x v.val⟩
  add_lie x y v := by cases v; exact congrArg mk (by simp)
  lie_add x v w := by cases v; cases w; exact congrArg mk (map_add _ _ _)
  leibniz_lie x y v := by
    cases v
    exact congrArg mk (by
      rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
        mul_apply_eq_comp, sub_add_cancel])

noncomputable instance : LieModule ℂ (typeDLie r) (ClassicalMinMod M hr) where
  smul_lie c x v := by cases v; exact congrArg mk (by rw [map_smul, LinearMap.smul_apply]; rfl)
  lie_smul c x v := by cases v; exact congrArg mk (map_smul _ _ _)

lemma bracket_val (x : typeDLie r) (v : ClassicalMinMod M hr) :
    ⁅x, v⁆.val = M.toClassicalLieHom hr x v.val := rfl

lemma cartan_bracket_single (p : M.idx) (x : typeDCartan r) :
    ⁅(x : typeDLie r), (⟨Pi.single p 1⟩ : ClassicalMinMod M hr)⁆ =
      soEvenWeightDual r (M.wt p) x • (⟨Pi.single p 1⟩ : ClassicalMinMod M hr) := by
  let b := typeDBasis r hr
  have hx : x = ∑ i : Fin r, b.cartanBasis.repr x i • b.h' i := by
    conv_lhs => rw [← b.cartanBasis.sum_repr x]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [LieAlgebra.Basis.cartanBasis_apply]
  apply (toFunEquiv M hr).injective
  change M.toClassicalLieHom hr (x : typeDLie r) (Pi.single p 1) =
    soEvenWeightDual r (M.wt p) x • Pi.single p 1
  have hval : (x : typeDLie r) = ∑ i : Fin r, b.cartanBasis.repr x i • b.h i := by
    conv_lhs => rw [hx]
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [hval, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [hx]
  rw [map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, MinusculeRep.toClassicalLieHom_h, MinusculeRep.opH_single,
    map_smul, soEvenWeightDual_apply_h' hr, smul_eq_mul, smul_smul]

end ClassicalMinMod

namespace ClassicalWordMod

variable {r : ℕ} {L : List (MinusculeRep r)} {hr : 4 ≤ r}

instance : AddCommGroup (ClassicalWordMod L hr) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  add_assoc a b c := by cases a; cases b; cases c; exact congrArg mk (add_assoc _ _ _)
  zero_add a := by cases a; exact congrArg mk (zero_add _)
  add_zero a := by cases a; exact congrArg mk (add_zero _)
  neg_add_cancel a := by cases a; exact congrArg mk (neg_add_cancel _)
  add_comm a b := by cases a; cases b; exact congrArg mk (add_comm _ _)
  sub_eq_add_neg a b := by cases a; cases b; exact congrArg mk (sub_eq_add_neg _ _)
  nsmul_zero a := by cases a; exact congrArg mk (zero_nsmul _)
  nsmul_succ n a := by cases a; exact congrArg mk (succ_nsmul _ _)
  zsmul_zero' a := by cases a; exact congrArg mk (zero_zsmul _)
  zsmul_succ' n a := by cases a; exact congrArg mk (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n a := by cases a; exact congrArg mk (SubNegMonoid.zsmul_neg' n _)

instance : Module ℂ (ClassicalWordMod L hr) where
  smul c a := ⟨c • a.val⟩
  one_smul a := by cases a; exact congrArg mk (one_smul _ _)
  mul_smul c d a := by cases a; exact congrArg mk (mul_smul _ _ _)
  smul_zero c := congrArg mk (smul_zero c)
  smul_add c a b := by cases a; cases b; exact congrArg mk (smul_add _ _ _)
  add_smul c d a := by cases a; exact congrArg mk (add_smul _ _ _)
  zero_smul a := by cases a; exact congrArg mk (zero_smul _ _)

/-- Coordinate linear equivalence `ClassicalWordMod L hr ≃ₗ[ℂ] (TensorWordIdx L → ℂ)`. -/
def toFunEquiv (L : List (MinusculeRep r)) (hr : 4 ≤ r) :
    ClassicalWordMod L hr ≃ₗ[ℂ] (TensorWordIdx L → ℂ) where
  toFun := ClassicalWordMod.val
  invFun := ClassicalWordMod.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℂ (ClassicalWordMod L hr) :=
  (toFunEquiv L hr).symm.finiteDimensional

noncomputable instance : LieRingModule (typeDLie r) (ClassicalWordMod L hr) where
  bracket x v := ⟨tensorWordClassicalLieHom hr L x v.val⟩
  add_lie x y v := by cases v; exact congrArg mk (by simp)
  lie_add x v w := by cases v; cases w; exact congrArg mk (map_add _ _ _)
  leibniz_lie x y v := by
    cases v
    exact congrArg mk (by
      rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
        mul_apply_eq_comp, sub_add_cancel])

noncomputable instance : LieModule ℂ (typeDLie r) (ClassicalWordMod L hr) where
  smul_lie c x v := by cases v; exact congrArg mk (by rw [map_smul, LinearMap.smul_apply]; rfl)
  lie_smul c x v := by cases v; exact congrArg mk (map_smul _ _ _)

lemma cartan_bracket_single (p : TensorWordIdx L) (x : typeDCartan r) :
    ⁅(x : typeDLie r), (⟨Pi.single p 1⟩ : ClassicalWordMod L hr)⁆ =
      soEvenWeightDual r (tensorWordWt L p) x • (⟨Pi.single p 1⟩ : ClassicalWordMod L hr) := by
  let b := typeDBasis r hr
  have hx : x = ∑ i : Fin r, b.cartanBasis.repr x i • b.h' i := by
    conv_lhs => rw [← b.cartanBasis.sum_repr x]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [LieAlgebra.Basis.cartanBasis_apply]
  apply (toFunEquiv L hr).injective
  change tensorWordClassicalLieHom hr L (x : typeDLie r) (Pi.single p 1) =
    soEvenWeightDual r (tensorWordWt L p) x • Pi.single p 1
  have hval : (x : typeDLie r) = ∑ i : Fin r, b.cartanBasis.repr x i • b.h i := by
    conv_lhs => rw [hx]
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [hval, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [hx]
  rw [map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, tensorWordClassicalLieHom_h_single, map_smul,
    soEvenWeightDual_apply_h' hr, smul_eq_mul, smul_smul]

end ClassicalWordMod


end CategoryTheory
