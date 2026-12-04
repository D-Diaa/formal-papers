/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.AlgebraicTopology.SimplicialObject.Bisimplicial

import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Homotopy
import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
import TauCeti.Algebra.Homology.TotalComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.EilenbergZilber

/-!
# Generalized Eilenberg--Zilber Theorem for Bisimplicial `ℤ`-Modules

Establishes the Dold--Puppe generalized Eilenberg--Zilber chain homotopy equivalence for
bisimplicial `ℤ`-modules:

* `diagShuffle`: for every bisimplicial `ℤ`-module
  `X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ))`, constructs the bisimplicial
  shuffle map from the total complex of `doubleComplex X` to the alternating face map complex of
  `diag X`.
* `diagEilenbergZilberHomotopyEquiv`: proves that `diagShuffle X` is a chain homotopy inverse to
  `SimplicialObject.diagAlexanderWhitney X` by transporting the natural acyclic-models homotopies
  of `SSet.eilenbergZilberHomotopyEquiv` along universal model evaluations on `Δ[a] × Δ[b]`.

## References

* A. Dold and D. Puppe, *Homologie nicht-additiver Funktoren. Anwendungen*, Ann. Inst. Fourier 11
  (1961), 201–312, Section 2.
* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Birkhäuser, 1999,
  Chapter IV, Section 2.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicTopology
open scoped Simplicial

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BisimplicialEilenbergZilber

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

/-! ### 1. Universal Model Evaluations and Coefficient Maps -/

private abbrev R₀ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

private abbrev R₀₂ : ModuleCat.{0} ℤ := R₀ ⊗ R₀

private abbrev oneTmulOne : ↑R₀₂ := TensorProduct.tmul ℤ (1 : ℤ) (1 : ℤ)

/-- The canonical morphism `ℤ ⊗ ℤ ⟶ M` sending `r ⊗ s` to `(r * s) • v`. -/
private def evalCoef {M : ModuleCat.{0} ℤ} (v : M) : R₀₂ ⟶ M :=
  (ModuleCat.ofHom (TensorProduct.lid ℤ ℤ).toLinearMap : R₀₂ ⟶ R₀) ≫
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M v)

private theorem int_smul_eq_zsmul {M : Type*} [AddCommGroup M] [mM : Module ℤ M] (k : ℤ) (v : M) :
    @HSMul.hSMul ℤ M M (@instHSMul ℤ M mM.toSMul) k v =
      @HSMul.hSMul ℤ M M (@instHSMul ℤ M ZSMul.toSMul) k v := by
  have hm : mM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  subst hm
  rfl

private theorem modHom_zsmul_apply {M N : ModuleCat.{0} ℤ} (c : ℤ) (f : M ⟶ N) (x : M) :
    (c • f) x = c • f x := by
  induction c using Int.induction_on with
  | zero => simp
  | succ n _ => simp [add_zsmul]
  | pred n _ => simp [sub_zsmul]

private theorem modHom_sum_apply {ι : Type*} {M N : ModuleCat.{0} ℤ}
    (s : Finset ι) (f : ι → (M ⟶ N)) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha _ => simp [Finset.sum_cons]

@[simp]
private theorem evalCoef_tmul {M : ModuleCat.{0} ℤ} (v : M) (r s : ℤ) :
    evalCoef v (TensorProduct.tmul ℤ r s) = (r * s) • v := by
  dsimp only [evalCoef, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  rw [LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, smul_eq_mul,
    LinearMap.toSpanSingleton_apply]
  exact int_smul_eq_zsmul (r * s) v

private theorem evalCoef_one {M : ModuleCat.{0} ℤ} (v : M) :
    evalCoef v oneTmulOne = v := by
  rw [oneTmulOne, evalCoef_tmul, one_mul, one_zsmul]

@[reassoc]
private theorem evalCoef_comp {M N : ModuleCat.{0} ℤ} (v : M) (f : M ⟶ N) :
    evalCoef v ≫ f = evalCoef (f v) := by
  refine ModuleCat.hom_ext <| TensorProduct.ext' fun (r s : ℤ) ↦ ?_
  change f (evalCoef v (TensorProduct.tmul ℤ r s)) = evalCoef (f v) (TensorProduct.tmul ℤ r s)
  rw [evalCoef_tmul, evalCoef_tmul]
  exact map_zsmul f.hom (r * s) v

private theorem evalCoef_zero {M : ModuleCat.{0} ℤ} :
    evalCoef (0 : M) = 0 := by
  refine ModuleCat.hom_ext <| TensorProduct.ext' fun (r s : ℤ) ↦ ?_
  change evalCoef (0 : M) (TensorProduct.tmul ℤ r s) = 0
  rw [evalCoef_tmul, zsmul_zero]

private theorem evalCoef_add {M : ModuleCat.{0} ℤ} (v₁ v₂ : M) :
    evalCoef (v₁ + v₂) = evalCoef v₁ + evalCoef v₂ := by
  refine ModuleCat.hom_ext <| TensorProduct.ext' fun (r s : ℤ) ↦ ?_
  change evalCoef (v₁ + v₂) (TensorProduct.tmul ℤ r s) =
    evalCoef v₁ (TensorProduct.tmul ℤ r s) + evalCoef v₂ (TensorProduct.tmul ℤ r s)
  rw [evalCoef_tmul, evalCoef_tmul, evalCoef_tmul, zsmul_add]

private theorem evalCoef_zsmul {M : ModuleCat.{0} ℤ} (k : ℤ) (v : M) :
    evalCoef (k • v) = k • evalCoef v := by
  refine ModuleCat.hom_ext <| TensorProduct.ext' fun (r s : ℤ) ↦ ?_
  change evalCoef (k • v) (TensorProduct.tmul ℤ r s) = k • evalCoef v (TensorProduct.tmul ℤ r s)
  rw [evalCoef_tmul, evalCoef_tmul, ← mul_smul, ← mul_smul, mul_comm]

/-- The bisimplicial action map `(X _⦋n⦌) _⦋m⦌ ⟶ (X _⦋p⦌) _⦋q⦌` induced by `f` in the outer
direction and `g` in the inner direction. -/
private def bimap (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    {n m p q : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋m⦌) :
    (X _⦋n⦌) _⦋m⦌ ⟶ (X _⦋p⦌) _⦋q⦌ :=
  (X.map f.op).app _ ≫ (X _⦋p⦌).map g.op

@[reassoc]
private theorem bimap_comp (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    {n m p q p' q' : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋m⦌)
    (f' : ⦋p'⦌ ⟶ ⦋p⦌) (g' : ⦋q'⦌ ⟶ ⦋q⦌) :
    bimap X f g ≫ bimap X f' g' = bimap X (f' ≫ f) (g' ≫ g) := by
  simp only [bimap, Category.assoc, ← NatTrans.naturality_assoc, op_comp, Functor.map_comp,
    NatTrans.comp_app]

@[simp]
private theorem bimap_id (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ))) (n m : ℕ) :
    bimap X (𝟙 ⦋n⦌) (𝟙 ⦋m⦌) = 𝟙 ((X _⦋n⦌) _⦋m⦌) := by
  simp [bimap]

private theorem δ_app_eq_bimap (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    {p : ℕ} (i : Fin (p + 2)) (q : ℕ) :
    (X.δ i).app (op ⦋q⦌) = bimap X (SimplexCategory.δ i) (𝟙 ⦋q⦌) := by
  simp [bimap, SimplicialObject.δ]

private theorem δ_eq_bimap (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (p : ℕ) {q : ℕ} (j : Fin (q + 2)) :
    (X _⦋p⦌).δ j = bimap X (𝟙 ⦋p⦌) (SimplexCategory.δ j) := by
  simp [bimap, SimplicialObject.δ]

private theorem diag_δ_eq_bimap (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    {n : ℕ} (i : Fin (n + 2)) :
    ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X).δ i =
      bimap X (SimplexCategory.δ i) (SimplexCategory.δ i) :=
  rfl

/-- Explicit definitional isomorphism identifying `((doubleComplex X).X p).X q` with
`(X _⦋p⦌) _⦋q⦌` so rewrites stay well-typed at implicit transparency. -/
private def dcIso (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ))) (p q : ℕ) :
    (((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).X p).X q ≅ (X _⦋p⦌) _⦋q⦌ where
  hom := 𝟙 ((X _⦋p⦌) _⦋q⦌)
  inv := 𝟙 ((X _⦋p⦌) _⦋q⦌)
  hom_inv_id := Category.id_comp _
  inv_hom_id := Category.id_comp _

private def ιTot (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (p q n : ℕ) (h : p + q = n) :
    (X _⦋p⦌) _⦋q⦌ ⟶ (((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).total
      (ComplexShape.down ℕ)).X n :=
  (dcIso X p q).inv ≫
    ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).ιTotal (ComplexShape.down ℕ) p q n h

private theorem ιTot_eq (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (p q n : ℕ) (h : p + q = n) :
    (dcIso X p q).hom ≫ ιTot X p q n h =
      ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).ιTotal (ComplexShape.down ℕ)
        p q n h := by
  rw [ιTot, Iso.hom_inv_id_assoc]

private theorem ιTot_D₁ (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (r s n : ℕ) (h : r + 1 + s = n + 1) :
    ιTot X (r + 1) s (n + 1) h ≫
        ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).D₁
          (ComplexShape.down ℕ) (n + 1) n =
      ∑ i : Fin (r + 2), (-1 : ℤ) ^ (i : ℕ) •
        (bimap X (SimplexCategory.δ i) (𝟙 ⦋s⦌) ≫ ιTot X r s n (by omega)) := by
  have h₁ := ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).ι_D₁
    (ComplexShape.down ℕ) (n + 1) n (r + 1) s h
  rw [HomologicalComplex₂.d₁_eq _ _ (ComplexShape.down_mk (r + 1) r rfl) _ _
    (by
      simp
      omega), SimplicialObject.doubleComplex_obj_d_f] at h₁
  simp only [ComplexShape.ε₁_def, one_smul] at h₁
  have h₂ : ((dcIso X (r + 1) s).inv ≫
      ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).ιTotal
        (ComplexShape.down ℕ) (r + 1) s (n + 1) h) ≫
      ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).D₁
        (ComplexShape.down ℕ) (n + 1) n =
      (∑ i : Fin (r + 2), (-1 : ℤ) ^ (i : ℕ) • (X.δ i).app (op ⦋s⦌)) ≫
        ιTot X r s n (by omega) := by
    rw [Category.assoc, h₁]
    rfl
  refine h₂.trans ((Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [Preadditive.zsmul_comp, δ_app_eq_bimap]

private theorem ιTot_D₁_zero (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ))) (n : ℕ) :
    ιTot X 0 (n + 1) (n + 1) (by omega) ≫
        ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).D₁
          (ComplexShape.down ℕ) (n + 1) n = 0 := by
  rw [ιTot, Category.assoc,
    ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).ι_D₁,
    HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), comp_zero]

private theorem ιTot_D₂ (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (r s n : ℕ) (h : r + (s + 1) = n + 1) :
    ιTot X r (s + 1) (n + 1) h ≫
        ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).D₂
          (ComplexShape.down ℕ) (n + 1) n =
      (-1 : ℤ) ^ r • ∑ j : Fin (s + 2), (-1 : ℤ) ^ (j : ℕ) •
        (bimap X (𝟙 ⦋r⦌) (SimplexCategory.δ j) ≫ ιTot X r s n (by omega)) := by
  have h₁ := ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).ι_D₂
    (ComplexShape.down ℕ) (n + 1) n r (s + 1) h
  rw [HomologicalComplex₂.d₂_eq _ _ _ (ComplexShape.down_mk (s + 1) s rfl) _
    (by
      simp
      omega), SimplicialObject.doubleComplex_obj_X_d] at h₁
  simp only [ComplexShape.ε₂_def, ComplexShape.ε_down_ℕ, Units.smul_def, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one] at h₁
  have h₂ : ((dcIso X r (s + 1)).inv ≫
      ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).ιTotal
        (ComplexShape.down ℕ) r (s + 1) (n + 1) h) ≫
      ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).D₂
        (ComplexShape.down ℕ) (n + 1) n =
      (-1 : ℤ) ^ r • ((∑ j : Fin (s + 2), (-1 : ℤ) ^ (j : ℕ) • (X _⦋r⦌).δ j) ≫
        ιTot X r s n (by omega)) := by
    rw [Category.assoc, h₁]
    rfl
  refine h₂.trans (congrArg _ ((Preadditive.sum_comp _ _ _).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)))
  rw [Preadditive.zsmul_comp, δ_eq_bimap]

private theorem ιTot_D₂_zero (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ))) (n : ℕ) :
    ιTot X (n + 1) 0 (n + 1) (by omega) ≫
        ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).D₂
          (ComplexShape.down ℕ) (n + 1) n = 0 := by
  rw [ιTot, Category.assoc,
    ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).ι_D₂,
    HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp), comp_zero]

/-- Bisimplicial action associated with an `n`-simplex of `Δ[a] ⊗ Δ[b]`. -/
private def prodEv (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b n : ℕ) (x : ((Δ[a] : SSet.{0}) ⊗ Δ[b]) _⦋n⦌) :
    (X _⦋a⦌) _⦋b⦌ ⟶ (X _⦋n⦌) _⦋n⦌ :=
  bimap X (SSet.stdSimplex.objEquiv x.1) (SSet.stdSimplex.objEquiv x.2)

private theorem prodEv_δ (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b n : ℕ) (x : ((Δ[a] : SSet.{0}) ⊗ Δ[b]) _⦋n + 1⦌) (i : Fin (n + 2)) :
    prodEv X a b n (((Δ[a] : SSet.{0}) ⊗ Δ[b]).δ i x) =
      prodEv X a b (n + 1) x ≫ bimap X (SimplexCategory.δ i) (SimplexCategory.δ i) := by
  rw [prodEv, prodEv, bimap_comp]
  rfl

private def evalDiagX (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b n : ℕ) (v : (X _⦋a⦌) _⦋b⦌) :
    (((Δ[a] : SSet.{0}) ⊗ Δ[b]).chainComplex R₀₂).X n ⟶
      ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
        ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X)).X n :=
  Cofan.IsColimit.desc (((Δ[a] : SSet.{0}) ⊗ Δ[b]).isColimitChainComplexXCofan R₀₂ n)
    fun x ↦ evalCoef (prodEv X a b n x v)

@[reassoc (attr := simp)]
private theorem ιChainComplex_evalDiagX (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b n : ℕ) (v : (X _⦋a⦌) _⦋b⦌) (x : ((Δ[a] : SSet.{0}) ⊗ Δ[b]) _⦋n⦌) :
    ((Δ[a] : SSet.{0}) ⊗ Δ[b]).ιChainComplex (R := R₀₂) x ≫ evalDiagX X a b n v =
      evalCoef (prodEv X a b n x v) :=
  Cofan.IsColimit.fac _ _ x

/-- Universal model chain map `C(Δ[a] × Δ[b]; ℤ ⊗ ℤ) ⟶ C_alt(diag X)` evaluating on an
`(a, b)`-bisimplex `v ∈ (X _⦋a⦌) _⦋b⦌`. -/
private def evalDiag (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b : ℕ) (v : (X _⦋a⦌) _⦋b⦌) :
    ((Δ[a] : SSet.{0}) ⊗ Δ[b]).chainComplex R₀₂ ⟶
      (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
        ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X) where
  f n := evalDiagX X a b n v
  comm' := by
    rintro _ n rfl
    refine (((Δ[a] : SSet.{0}) ⊗ Δ[b]).isColimitChainComplexXCofan R₀₂ (n + 1)).hom_ext
      fun ⟨x⟩ ↦ ?_
    change ((Δ[a] : SSet.{0}) ⊗ Δ[b]).ιChainComplex (R := R₀₂) x ≫
        (evalDiagX X a b (n + 1) v ≫ _) =
      ((Δ[a] : SSet.{0}) ⊗ Δ[b]).ιChainComplex (R := R₀₂) x ≫
        ((((Δ[a] : SSet.{0}) ⊗ Δ[b]).chainComplex R₀₂).d (n + 1) n ≫ evalDiagX X a b n v)
    rw [← Category.assoc, ← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp,
      ιChainComplex_evalDiagX, alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD]
    refine (Preadditive.comp_sum Finset.univ
      (f := (evalCoef (prodEv X a b (n + 1) x v) : R₀₂ ⟶
        ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
          ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X)).X (n + 1))) _).trans
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, ιChainComplex_evalDiagX]
    congr 1
    exact (evalCoef_comp (prodEv X a b (n + 1) x v)
        (((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X).δ i)).trans
      (congrArg evalCoef (ConcreteCategory.congr_hom (prodEv_δ X a b n x i) v).symm)

@[reassoc (attr := simp)]
private theorem ιChainComplex_evalDiag_f (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b : ℕ) (v : (X _⦋a⦌) _⦋b⦌) {n : ℕ} (x : ((Δ[a] : SSet.{0}) ⊗ Δ[b]) _⦋n⦌) :
    ((Δ[a] : SSet.{0}) ⊗ Δ[b]).ιChainComplex (R := R₀₂) x ≫ (evalDiag X a b v).f n =
      evalCoef (prodEv X a b n x v) :=
  ιChainComplex_evalDiagX X a b n v x

private theorem evalDiag_zero (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b : ℕ) :
    evalDiag X a b (0 : (X _⦋a⦌) _⦋b⦌) = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦
    (((Δ[a] : SSet.{0}) ⊗ Δ[b]).isColimitChainComplexXCofan R₀₂ n).hom_ext fun ⟨x⟩ ↦ ?_
  change ((Δ[a] : SSet.{0}) ⊗ Δ[b]).ιChainComplex (R := R₀₂) x ≫ (evalDiag X a b 0).f n =
    ((Δ[a] : SSet.{0}) ⊗ Δ[b]).ιChainComplex (R := R₀₂) x ≫ 0
  rw [ιChainComplex_evalDiag_f, map_zero, evalCoef_zero, comp_zero]
  rfl

private theorem evalDiag_add (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b : ℕ) (v₁ v₂ : (X _⦋a⦌) _⦋b⦌) :
    evalDiag X a b (v₁ + v₂) = evalDiag X a b v₁ + evalDiag X a b v₂ := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦
    (((Δ[a] : SSet.{0}) ⊗ Δ[b]).isColimitChainComplexXCofan R₀₂ n).hom_ext fun ⟨x⟩ ↦ ?_
  change ((Δ[a] : SSet.{0}) ⊗ Δ[b]).ιChainComplex (R := R₀₂) x ≫ (evalDiag X a b (v₁ + v₂)).f n =
    ((Δ[a] : SSet.{0}) ⊗ Δ[b]).ιChainComplex (R := R₀₂) x ≫
      ((evalDiag X a b v₁).f n + (evalDiag X a b v₂).f n)
  rw [Preadditive.comp_add, ιChainComplex_evalDiag_f, ιChainComplex_evalDiag_f,
    ιChainComplex_evalDiag_f, map_add, evalCoef_add]
  rfl

private theorem evalDiag_zsmul (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b : ℕ) (k : ℤ) (v : (X _⦋a⦌) _⦋b⦌) :
    evalDiag X a b (k • v) = k • evalDiag X a b v := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦
    (((Δ[a] : SSet.{0}) ⊗ Δ[b]).isColimitChainComplexXCofan R₀₂ n).hom_ext fun ⟨x⟩ ↦ ?_
  change ((Δ[a] : SSet.{0}) ⊗ Δ[b]).ιChainComplex (R := R₀₂) x ≫ (evalDiag X a b (k • v)).f n =
    ((Δ[a] : SSet.{0}) ⊗ Δ[b]).ιChainComplex (R := R₀₂) x ≫ (k • (evalDiag X a b v).f n)
  rw [Preadditive.comp_zsmul, ιChainComplex_evalDiag_f, ιChainComplex_evalDiag_f, map_zsmul,
    evalCoef_zsmul]
  rfl

@[reassoc]
private theorem chainComplexMap_evalDiag (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    {a a' b b' : ℕ} (u : ⦋a'⦌ ⟶ ⦋a⦌) (w : ⦋b'⦌ ⟶ ⦋b⦌) (v : (X _⦋a⦌) _⦋b⦌) :
    SSet.chainComplexMap (SSet.stdSimplex.map u ⊗ₘ SSet.stdSimplex.map w) R₀₂ ≫
        evalDiag X a b v =
      evalDiag X a' b' (bimap X u w v) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦
    (((Δ[a'] : SSet.{0}) ⊗ Δ[b']).isColimitChainComplexXCofan R₀₂ n).hom_ext fun ⟨x⟩ ↦ ?_
  change ((Δ[a'] : SSet.{0}) ⊗ Δ[b']).ιChainComplex (R := R₀₂) x ≫
      (SSet.chainComplexMap (SSet.stdSimplex.map u ⊗ₘ SSet.stdSimplex.map w) R₀₂).f n ≫
        (evalDiag X a b v).f n =
    ((Δ[a'] : SSet.{0}) ⊗ Δ[b']).ιChainComplex (R := R₀₂) x ≫
      (evalDiag X a' b' (bimap X u w v)).f n
  rw [SSet.ι_chainComplexMap_f_assoc, ιChainComplex_evalDiag_f, ιChainComplex_evalDiag_f]
  congr 1
  change bimap X (SSet.stdSimplex.objEquiv x.1 ≫ u) (SSet.stdSimplex.objEquiv x.2 ≫ w) v =
    (bimap X u w ≫ bimap X (SSet.stdSimplex.objEquiv x.1) (SSet.stdSimplex.objEquiv x.2)) v
  rw [bimap_comp]

/-- Universal model chain map `C(Δ[a]; ℤ) ⊗ C(Δ[b]; ℤ) ⟶ Tot(doubleComplex X)` evaluating on an
`(a, b)`-bisimplex `v ∈ (X _⦋a⦌) _⦋b⦌`. -/
private def evalTot (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b : ℕ) (v : (X _⦋a⦌) _⦋b⦌) :
    (Δ[a] : SSet.{0}).chainComplex R₀ ⊗ (Δ[b] : SSet.{0}).chainComplex R₀ ⟶
      ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).total (ComplexShape.down ℕ) where
  f n := HomologicalComplex.mapBifunctorDesc fun p q h ↦
    SSet.tensorChainComplexXDesc fun x y ↦
      evalCoef (bimap X (SSet.stdSimplex.objEquiv x) (SSet.stdSimplex.objEquiv y) v) ≫
        ιTot X p q n h
  comm' := by
    rintro _ n rfl
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦
      SSet.tensorChainComplexX_hom_ext fun x y ↦ ?_
    have hdL : ((Δ[a] : SSet.{0}).chainComplex R₀ ⊗ (Δ[b] : SSet.{0}).chainComplex R₀).d (n + 1) n =
        HomologicalComplex.mapBifunctor.D₁ _ _ (curriedTensor (ModuleCat.{0} ℤ))
            (ComplexShape.down ℕ) (n + 1) n +
          HomologicalComplex.mapBifunctor.D₂ _ _ (curriedTensor (ModuleCat.{0} ℤ))
            (ComplexShape.down ℕ) (n + 1) n :=
      HomologicalComplex.mapBifunctor.d_eq _ _ _ _ _ _
    rw [hdL, HomologicalComplex₂.total_d, Preadditive.comp_add, Preadditive.add_comp,
      Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add,
      HomologicalComplex.ι_mapBifunctorDesc_assoc, HomologicalComplex.ι_mapBifunctorDesc_assoc,
      SSet.ιChainComplex_tensorHom_ιChainComplex_tensorChainComplexXDesc_assoc,
      SSet.ιChainComplex_tensorHom_ιChainComplex_tensorChainComplexXDesc_assoc,
      Category.assoc, Category.assoc]
    congr 1
    · rcases p with _ | p
      · obtain rfl : q = n + 1 := by
          simp at h
          omega
        rw [ChainComplex.ιTensorObj_D₁_zero_assoc, zero_comp, comp_zero, ιTot_D₁_zero, comp_zero]
      · rw [ChainComplex.ιTensorObj_D₁_succ_assoc, tensorHom_comp_whiskerRight_assoc,
          SSet.ιChainComplex_d, sum_tensor, Preadditive.sum_comp, ιTot_D₁, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [zsmul_tensorHom, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
          HomologicalComplex.ιTensorObj, HomologicalComplex.ι_mapBifunctorDesc,
          SSet.ιChainComplex_tensorHom_ιChainComplex_tensorChainComplexXDesc,
          evalCoef_comp_assoc]
        congr 3
        change (bimap X (SSet.stdSimplex.objEquiv x) (SSet.stdSimplex.objEquiv y) ≫
            bimap X (SimplexCategory.δ i) (𝟙 ⦋q⦌)) v =
          bimap X (SimplexCategory.δ i ≫ SSet.stdSimplex.objEquiv x)
            (SSet.stdSimplex.objEquiv y) v
        rw [bimap_comp, Category.id_comp]
    · rcases q with _ | q
      · obtain rfl : p = n + 1 := by
          simp at h
          omega
        rw [ChainComplex.ιTensorObj_D₂_zero_assoc, zero_comp, comp_zero, ιTot_D₂_zero, comp_zero]
      · rw [ChainComplex.ιTensorObj_D₂_succ_assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
          Category.assoc, tensorHom_comp_whiskerLeft_assoc, SSet.ιChainComplex_d, tensor_sum,
          Preadditive.sum_comp, ιTot_D₂, Preadditive.comp_zsmul, Preadditive.comp_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [tensorHom_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
          HomologicalComplex.ιTensorObj, HomologicalComplex.ι_mapBifunctorDesc,
          SSet.ιChainComplex_tensorHom_ιChainComplex_tensorChainComplexXDesc,
          evalCoef_comp_assoc]
        congr 3
        change (bimap X (SSet.stdSimplex.objEquiv x) (SSet.stdSimplex.objEquiv y) ≫
            bimap X (𝟙 ⦋p⦌) (SimplexCategory.δ j)) v =
          bimap X (SSet.stdSimplex.objEquiv x)
            (SimplexCategory.δ j ≫ SSet.stdSimplex.objEquiv y) v
        rw [bimap_comp, Category.id_comp]

@[reassoc (attr := simp)]
private theorem ι_evalTot_f (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b : ℕ) (v : (X _⦋a⦌) _⦋b⦌) {p q n : ℕ}
    (x : (Δ[a] : SSet.{0}) _⦋p⦌) (y : (Δ[b] : SSet.{0}) _⦋q⦌) (h : p + q = n) :
    ((Δ[a] : SSet.{0}).ιChainComplex (R := R₀) x ⊗ₘ (Δ[b] : SSet.{0}).ιChainComplex (R := R₀) y) ≫
        HomologicalComplex.ιTensorObj _ _ p q n h ≫ (evalTot X a b v).f n =
      evalCoef (bimap X (SSet.stdSimplex.objEquiv x) (SSet.stdSimplex.objEquiv y) v) ≫
        ιTot X p q n h := by
  simp [evalTot]

private theorem evalTot_zero (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b : ℕ) :
    evalTot X a b (0 : (X _⦋a⦌) _⦋b⦌) = 0 := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦
    SSet.tensorChainComplexX_hom_ext fun x y ↦ ?_
  simp [map_zero, evalCoef_zero]

private theorem evalTot_add (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b : ℕ) (v₁ v₂ : (X _⦋a⦌) _⦋b⦌) :
    evalTot X a b (v₁ + v₂) = evalTot X a b v₁ + evalTot X a b v₂ := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦
    SSet.tensorChainComplexX_hom_ext fun x y ↦ ?_
  simp [map_add, evalCoef_add, Preadditive.add_comp]

private theorem evalTot_zsmul (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b : ℕ) (k : ℤ) (v : (X _⦋a⦌) _⦋b⦌) :
    evalTot X a b (k • v) = k • evalTot X a b v := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦
    SSet.tensorChainComplexX_hom_ext fun x y ↦ ?_
  simp [map_zsmul, evalCoef_zsmul]

@[reassoc]
private theorem chainComplexMap_evalTot (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    {a a' b b' : ℕ} (u : ⦋a'⦌ ⟶ ⦋a⦌) (w : ⦋b'⦌ ⟶ ⦋b⦌) (v : (X _⦋a⦌) _⦋b⦌) :
    (SSet.chainComplexMap (SSet.stdSimplex.map u) R₀ ⊗ₘ
        SSet.chainComplexMap (SSet.stdSimplex.map w) R₀) ≫ evalTot X a b v =
      evalTot X a' b' (bimap X u w v) := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦
    SSet.tensorChainComplexX_hom_ext fun x y ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.tensorHom_eq_mapBifunctorMap,
    HomologicalComplex.ι_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, ι_evalTot_f, ι_evalTot_f]
  congr 2
  change bimap X (SSet.stdSimplex.objEquiv x ≫ u) (SSet.stdSimplex.objEquiv y ≫ w) v =
    (bimap X u w ≫ bimap X (SSet.stdSimplex.objEquiv x) (SSet.stdSimplex.objEquiv y)) v
  rw [bimap_comp]

/-- Compatibility of `evalDiag` and `evalTot` with the Alexander--Whitney maps. -/
@[reassoc]
private theorem alexanderWhitney_comp_evalTot
    (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b : ℕ) (v : (X _⦋a⦌) _⦋b⦌) :
    SSet.alexanderWhitney (Δ[a] : SSet.{0}) Δ[b] R₀ R₀ ≫ evalTot X a b v =
      evalDiag X a b v ≫ SimplicialObject.diagAlexanderWhitney X := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦
    (((Δ[a] : SSet.{0}) ⊗ Δ[b]).isColimitChainComplexXCofan R₀₂ n).hom_ext fun ⟨x⟩ ↦ ?_
  change ((Δ[a] : SSet.{0}) ⊗ Δ[b]).ιChainComplex (R := R₀₂) x ≫
      (SSet.alexanderWhitney (Δ[a] : SSet.{0}) Δ[b] R₀ R₀).f n ≫ (evalTot X a b v).f n =
    ((Δ[a] : SSet.{0}) ⊗ Δ[b]).ιChainComplex (R := R₀₂) x ≫
      (evalDiag X a b v).f n ≫ (SimplicialObject.diagAlexanderWhitney X).f n
  rw [SSet.ιChainComplex_alexanderWhitney_f_assoc, ιChainComplex_evalDiag_f_assoc,
    SimplicialObject.diagAlexanderWhitney_f]
  refine (Preadditive.sum_comp _ _ _).trans ((Finset.sum_congr rfl fun p _ ↦ ?_).trans
    (Preadditive.comp_sum _ _ _).symm)
  rw [Category.assoc, ι_evalTot_f]
  have hι : ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).ιTotal
      (ComplexShape.down ℕ) p (n - p) n (show (p : ℕ) + (n - p) = n by omega) =
      (dcIso X p (n - p)).hom ≫ ιTot X p (n - p) n (show (p : ℕ) + (n - p) = n by omega) :=
    (ιTot_eq X p (n - p) n _).symm
  rw [hι]
  change _ = evalCoef (prodEv X a b n x v) ≫
    bimap X (SimplexCategory.subinterval (n := n) 0 p (by omega))
      (SimplexCategory.subinterval (n := n) p (n - p) (by omega)) ≫
    ιTot X p (n - p) n (by omega)
  rw [evalCoef_comp_assoc]
  congr 1
  change evalCoef (bimap X
        (SimplexCategory.subinterval (n := n) 0 p (by omega) ≫ SSet.stdSimplex.objEquiv x.1)
        (SimplexCategory.subinterval (n := n) p (n - p) (by omega) ≫
          SSet.stdSimplex.objEquiv x.2) v) =
    evalCoef ((prodEv X a b n x ≫
      bimap X (SimplexCategory.subinterval (n := n) 0 p (by omega))
        (SimplexCategory.subinterval (n := n) p (n - p) (by omega))) v)
  rw [prodEv, bimap_comp]

/-! ### 2. Bisimplicial Shuffle Map and Acyclic-Models Homotopy Equivalence -/

/-- Evaluating a fixed model diagonal chain `c` across bisimplices `v ∈ (X _⦋a⦌) _⦋b⦌` is linear. -/
private def evalDiagAt (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b m : ℕ) (c : (((Δ[a] : SSet.{0}) ⊗ Δ[b]).chainComplex R₀₂).X m) :
    (X _⦋a⦌) _⦋b⦌ ⟶
      ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
        ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X)).X m :=
  ModuleCat.ofHom
    { toFun := fun v ↦ (evalDiag X a b v).f m c
      map_add' := fun v₁ v₂ ↦ congrArg (fun φ ↦ (φ.f m) c) (evalDiag_add X a b v₁ v₂)
      map_smul' := fun k v ↦
        (congrArg (fun u ↦ (evalDiag X a b u).f m c) (int_smul_eq_zsmul k v)).trans <|
          (congrArg (fun φ ↦ (φ.f m) c) (evalDiag_zsmul X a b k v)).trans
            (int_smul_eq_zsmul k ((evalDiag X a b v).f m c)).symm }

/-- Evaluating a fixed model tensor chain `c` across bisimplices `v ∈ (X _⦋a⦌) _⦋b⦌` is linear. -/
private def evalTotAt (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b m : ℕ) (c : ((Δ[a] : SSet.{0}).chainComplex R₀ ⊗ (Δ[b] : SSet.{0}).chainComplex R₀).X m) :
    (X _⦋a⦌) _⦋b⦌ ⟶
      (((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).total
        (ComplexShape.down ℕ)).X m :=
  ModuleCat.ofHom
    { toFun := fun v ↦ (evalTot X a b v).f m c
      map_add' := fun v₁ v₂ ↦ congrArg (fun φ ↦ (φ.f m) c) (evalTot_add X a b v₁ v₂)
      map_smul' := fun k v ↦
        (congrArg (fun u ↦ (evalTot X a b u).f m c) (int_smul_eq_zsmul k v)).trans <|
          (congrArg (fun φ ↦ (φ.f m) c) (evalTot_zsmul X a b k v)).trans
            (int_smul_eq_zsmul k ((evalTot X a b v).f m c)).symm }

/-- The degree-`n` component of the bisimplicial shuffle map `Tot(doubleComplex X) ⟶ C_alt(diag X)`.
-/
private def diagShuffleX (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ))) (n : ℕ) :
    (((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).total (ComplexShape.down ℕ)).X n ⟶
      ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
        ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X)).X n :=
  ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).totalDesc fun p q h ↦
    (dcIso X p q).hom ≫ evalDiagAt X p q n (SSet.shuffleChain R₀₂ p q n h oneTmulOne)

private theorem ιTot_diagShuffleX (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (p q n : ℕ) (h : p + q = n) :
    ιTot X p q n h ≫ diagShuffleX X n =
      evalDiagAt X p q n (SSet.shuffleChain R₀₂ p q n h oneTmulOne) := by
  rw [ιTot, diagShuffleX, Category.assoc, HomologicalComplex₂.ι_totalDesc, Iso.inv_hom_id_assoc]

private theorem shuffle_f_comp_evalDiag_f
    (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (a b : ℕ) (v : (X _⦋a⦌) _⦋b⦌) (n : ℕ) :
    (SSet.shuffle (Δ[a] : SSet.{0}) Δ[b] R₀ R₀).f n ≫ (evalDiag X a b v).f n =
      (evalTot X a b v).f n ≫ diagShuffleX X n := by
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦
    SSet.tensorChainComplexX_hom_ext fun x y ↦ ?_
  rw [SSet.ιChainComplex_tensorHom_ιChainComplex_shuffle_f_assoc, ι_evalTot_f_assoc,
    ιTot_diagShuffleX]
  have hyx : SSet.yonedaEquiv.symm x = SSet.stdSimplex.map (SSet.stdSimplex.objEquiv x) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    cases x with
    | up f =>
      exact congrArg ULift.up (Category.id_comp f).symm
  have hyy : SSet.yonedaEquiv.symm y = SSet.stdSimplex.map (SSet.stdSimplex.objEquiv y) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    cases y with
    | up f =>
      exact congrArg ULift.up (Category.id_comp f).symm
  rw [hyx, hyy]
  have hnat := congrArg (fun φ ↦ φ.f n)
    (chainComplexMap_evalDiag X (SSet.stdSimplex.objEquiv x) (SSet.stdSimplex.objEquiv y) v)
  rw [HomologicalComplex.comp_f] at hnat
  change SSet.shuffleChain R₀₂ p q n h ≫
      ((SSet.chainComplexMap
          (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv x) ⊗ₘ
            SSet.stdSimplex.map (SSet.stdSimplex.objEquiv y)) R₀₂).f n ≫
        (evalDiag X a b v).f n) = _
  rw [hnat]
  refine ModuleCat.hom_ext <| TensorProduct.ext' fun (r s : ℤ) ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  have hts : (TensorProduct.tmul ℤ r s : ↑R₀₂) = (r * s) • oneTmulOne := by
    calc TensorProduct.tmul ℤ r s
        = TensorProduct.tmul ℤ (r • (1 : ℤ)) (s • (1 : ℤ)) := by simp
      _ = r • TensorProduct.tmul ℤ (1 : ℤ) (s • (1 : ℤ)) :=
            (TensorProduct.smul_tmul' r (1 : ℤ) (s • (1 : ℤ))).symm
      _ = r • (s • TensorProduct.tmul ℤ (1 : ℤ) (1 : ℤ)) :=
            congrArg (r • ·) (TensorProduct.tmul_smul s (1 : ℤ) (1 : ℤ))
      _ = (r * s) • oneTmulOne := (mul_smul r s oneTmulOne).symm
  rw [hts, map_zsmul, map_zsmul, map_zsmul, evalCoef_one]
  have hz := congrArg (fun φ ↦ (φ.f n) (SSet.shuffleChain R₀₂ p q n h oneTmulOne))
    (evalDiag_zsmul X p q (r * s)
      (bimap X (SSet.stdSimplex.objEquiv x) (SSet.stdSimplex.objEquiv y) v))
  exact hz.symm

private def diagTopSimplex (n : ℕ) : ((Δ[n] : SSet.{0}) ⊗ Δ[n]) _⦋n⦌ :=
  (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))

private def diagTopChain (n : ℕ) :
    (((Δ[n] : SSet.{0}) ⊗ Δ[n]).chainComplex R₀₂).X n :=
  (((Δ[n] : SSet.{0}) ⊗ Δ[n]).ιChainComplex (R := R₀₂) (diagTopSimplex n)) oneTmulOne

private def topTensorChain (p q n : ℕ) (h : p + q = n) :
    ((Δ[p] : SSet.{0}).chainComplex R₀ ⊗ (Δ[q] : SSet.{0}).chainComplex R₀).X n :=
  ((((Δ[p] : SSet.{0}).ιChainComplex (R := R₀) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌)) ⊗ₘ
      (Δ[q] : SSet.{0}).ιChainComplex (R := R₀) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q⦌))) ≫
    HomologicalComplex.ιTensorObj _ _ p q n h) : R₀₂ ⟶ _) oneTmulOne

private theorem evalTot_topTensorChain (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (p q n : ℕ) (h : p + q = n) (v : (X _⦋p⦌) _⦋q⦌) :
    (evalTot X p q v).f n (topTensorChain p q n h) = ιTot X p q n h v := by
  dsimp only [topTensorChain]
  rw [← ConcreteCategory.comp_apply, Category.assoc, ι_evalTot_f, ConcreteCategory.comp_apply]
  simp

private theorem evalDiag_diagTopChain (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (n : ℕ) (v : (X _⦋n⦌) _⦋n⦌) :
    (evalDiag X n n v).f n (diagTopChain n) = v := by
  dsimp only [diagTopChain]
  rw [← ConcreteCategory.comp_apply, ιChainComplex_evalDiag_f]
  simp only [prodEv, diagTopSimplex, Equiv.apply_symm_apply, bimap_id, ModuleCat.id_apply]
  exact evalCoef_one v

/-- **The bisimplicial shuffle map** `Tot(doubleComplex X) ⟶ C_alt(diag X)` for any bisimplicial
`ℤ`-module `X` (`\label{def:ph-ez-shuffle}`). -/
def diagShuffle (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ))) :
    ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).total (ComplexShape.down ℕ) ⟶
      (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
        ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X) where
  f := diagShuffleX X
  comm' := by
    rintro _ n rfl
    refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
    rw [← ιTot_eq X p q (n + 1) h, Category.assoc, Category.assoc]
    congr 1
    refine ModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
    change ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
        ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X)).d (n + 1) n
        ((diagShuffleX X (n + 1)) (ιTot X p q (n + 1) h v)) =
      (diagShuffleX X n)
        ((((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).total
          (ComplexShape.down ℕ)).d (n + 1) n (ιTot X p q (n + 1) h v))
    rw [← evalTot_topTensorChain X p q (n + 1) h v]
    have hL := ConcreteCategory.congr_hom (shuffle_f_comp_evalDiag_f X p q v (n + 1))
      (topTensorChain p q (n + 1) h)
    have hR := ConcreteCategory.congr_hom (shuffle_f_comp_evalDiag_f X p q v n)
      ((((Δ[p] : SSet.{0}).chainComplex R₀ ⊗ (Δ[q] : SSet.{0}).chainComplex R₀).d (n + 1) n)
        (topTensorChain p q (n + 1) h))
    have hcd := ConcreteCategory.congr_hom ((evalDiag X p q v).comm (n + 1) n)
      ((SSet.shuffle (Δ[p] : SSet.{0}) Δ[q] R₀ R₀).f (n + 1) (topTensorChain p q (n + 1) h))
    have hcs := ConcreteCategory.congr_hom
      ((SSet.shuffle (Δ[p] : SSet.{0}) Δ[q] R₀ R₀).comm (n + 1) n)
      (topTensorChain p q (n + 1) h)
    have hct := ConcreteCategory.congr_hom ((evalTot X p q v).comm (n + 1) n)
      (topTensorChain p q (n + 1) h)
    simp only [ModuleCat.comp_apply] at hL hR hcd hcs hct
    rw [← hL, hcd, hcs, hR, ← hct]

/-- Explicit acyclic-models homotopy `shuffle ∘ AW ≃ id` exposed via `prodChainComplexHomotopy`
so its naturality lemma `SSet.prodChainComplexHomotopy_hom_naturality` applies directly. -/
private def awShuffleHomotopy (K L : SSet.{0}) :
    Homotopy (K.alexanderWhitney L R₀ R₀ ≫ K.shuffle L R₀ R₀) (𝟙 _) :=
  SSet.prodChainComplexHomotopy
    (fun K L ↦ K.alexanderWhitney L R₀ R₀ ≫ K.shuffle L R₀ R₀)
    (fun _ _ ↦ 𝟙 _)
    (fun _ _ _ _ f g ↦ by
      rw [SSet.alexanderWhitney_naturality_assoc, SSet.shuffle_naturality, Category.assoc])
    (fun _ _ _ _ _ _ ↦ by rw [Category.comp_id, Category.id_comp])
    (fun _ _ ↦ by simp) K L

/-- Homotopy `diagShuffle X ∘ diagAlexanderWhitney X ≃ id` on `C_alt(diag X)`. -/
private def diagAlexanderWhitneyShuffleHomotopy
    (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ))) :
    Homotopy (SimplicialObject.diagAlexanderWhitney X ≫ diagShuffle X) (𝟙 _) where
  hom i j :=
    if _ : i + 1 = j then
      evalDiagAt X i i j (((awShuffleHomotopy (Δ[i] : SSet.{0}) Δ[i]).hom i j) (diagTopChain i))
    else 0
  zero _ _ h := dite_eq_right_iff.mpr fun h' ↦ absurd h' h
  comm i := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
    let K := (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
      ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X)
    let hfun : (a b : ℕ) → K.X a ⟶ K.X b := fun a b ↦
      if _ : a + 1 = b then evalDiagAt X a a b
        (((awShuffleHomotopy (Δ[a] : SSet.{0}) Δ[a]).hom a b) (diagTopChain a)) else 0
    let v' : (X _⦋i⦌) _⦋i⦌ := v
    change ((SimplicialObject.diagAlexanderWhitney X ≫ diagShuffle X).f i) v' =
      (dNext i hfun + prevD i hfun + HomologicalComplex.Hom.f (𝟙 K) i) v'
    let hM := awShuffleHomotopy (Δ[i] : SSet.{0}) Δ[i]
    let ι₀ := diagTopChain i
    have hcommM := ConcreteCategory.congr_hom (hM.comm i) ι₀
    have hAW := ConcreteCategory.congr_hom
      (congrArg (fun φ ↦ φ.f i) (alexanderWhitney_comp_evalTot X i i v')) ι₀
    have hSh := ConcreteCategory.congr_hom (shuffle_f_comp_evalDiag_f X i i v' i)
      ((SSet.alexanderWhitney (Δ[i] : SSet.{0}) Δ[i] R₀ R₀).f i ι₀)
    have hLHS : ((SimplicialObject.diagAlexanderWhitney X ≫ diagShuffle X).f i) v' =
        (evalDiag X i i v').f i
          (((SSet.alexanderWhitney (Δ[i] : SSet.{0}) Δ[i] R₀ R₀ ≫
            SSet.shuffle (Δ[i] : SSet.{0}) Δ[i] R₀ R₀).f i) ι₀) := by
      simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hAW hSh ⊢
      change (diagShuffleX X i) ((SimplicialObject.diagAlexanderWhitney X).f i v') = _
      conv_lhs => rw [← evalDiag_diagTopChain X i v']
      rw [← hAW]
      exact hSh.symm
    have hprevM : (evalDiag X i i v').f i (prevD i hM.hom ι₀) =
        (((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
          ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X)).d (i + 1) i)
          ((evalDiagAt X i i (i + 1) (hM.hom i (i + 1) ι₀)) v') := by
      rw [_root_.prevD_eq hM.hom (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl)]
      have hc := ConcreteCategory.congr_hom ((evalDiag X i i v').comm (i + 1) i)
        (hM.hom i (i + 1) ι₀)
      exact (ModuleCat.comp_apply _ _ _).symm.trans (hc.symm.trans (ModuleCat.comp_apply _ _ _))
    cases i with
    | zero =>
      rw [_root_.dNext_eq_zero _ 0 (by simp),
        _root_.prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl)] at hcommM ⊢
      rw [hLHS, hcommM]
      simp only [ModuleCat.hom_add, LinearMap.add_apply, HomologicalComplex.id_f, ModuleCat.hom_id,
        LinearMap.id_apply, zero_add, map_add, ModuleCat.comp_apply]
      have h0 : (evalDiag X 0 0 v').f 0
          ((((Δ[0] : SSet.{0}) ⊗ Δ[0]).chainComplex R₀₂).d 1 0 (hM.hom 0 1 ι₀)) =
          (((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
            ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X)).d 1 0)
            ((evalDiagAt X 0 0 1 (hM.hom 0 1 ι₀)) v') := by
        simpa [_root_.prevD_eq hM.hom (show (ComplexShape.down ℕ).Rel 1 0 from rfl)] using hprevM
      rw [h0]
      dsimp only [ι₀]
      rw [evalDiag_diagTopChain]
      rfl
    | succ m =>
      have hdNextM : (evalDiag X (m + 1) (m + 1) v').f (m + 1) (dNext (m + 1) hM.hom ι₀) =
          (evalDiagAt X m m (m + 1)
            (((awShuffleHomotopy (Δ[m] : SSet.{0}) Δ[m]).hom m (m + 1)) (diagTopChain m)))
            ((((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
              ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X)).d (m + 1) m) v') := by
        rw [_root_.dNext_eq hM.hom (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl)]
        have hdι : (((Δ[m + 1] : SSet.{0}) ⊗ Δ[m + 1]).chainComplex R₀₂).d (m + 1) m ι₀ =
            ∑ k : Fin (m + 2), (-1 : ℤ) ^ (k : ℕ) •
              ((SSet.chainComplexMap
                (SSet.stdSimplex.map (SimplexCategory.δ k) ⊗ₘ
                  SSet.stdSimplex.map (SimplexCategory.δ k)) R₀₂).f m
                (diagTopChain m)) := by
          dsimp only [ι₀, diagTopChain]
          rw [← ConcreteCategory.comp_apply, SSet.ιChainComplex_d]
          simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← ConcreteCategory.comp_apply, SSet.ι_chainComplexMap_f]
          congr 2
        rw [ModuleCat.comp_apply, hdι, map_sum, map_sum]
        have hd_rhs : (evalDiagAt X m m (m + 1)
            (((awShuffleHomotopy (Δ[m] : SSet.{0}) Δ[m]).hom m (m + 1)) (diagTopChain m)))
            ((((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
              ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X)).d (m + 1) m) v') =
            ∑ k : Fin (m + 2), (-1 : ℤ) ^ (k : ℕ) •
              (evalDiagAt X m m (m + 1)
                (((awShuffleHomotopy (Δ[m] : SSet.{0}) Δ[m]).hom m (m + 1)) (diagTopChain m)))
                (((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X).δ k v') := by
          let ev := evalDiagAt X m m (m + 1)
            (((awShuffleHomotopy (Δ[m] : SSet.{0}) Δ[m]).hom m (m + 1)) (diagTopChain m))
          have hd_eq : (((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
              ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X)).d (m + 1) m) v' =
              ∑ k : Fin (m + 2), (-1 : ℤ) ^ (k : ℕ) •
                (((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X).δ k) v' :=
            (ConcreteCategory.congr_hom
              (alternatingFaceMapComplex_obj_d ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X) m)
              v').trans <|
            (modHom_sum_apply Finset.univ
              (fun k : Fin (m + 2) ↦ (-1 : ℤ) ^ (k : ℕ) •
                ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X).δ k) v').trans
              (Finset.sum_congr rfl fun k _ ↦ modHom_zsmul_apply _ _ v')
          exact (congrArg ev hd_eq).trans <|
            (map_sum ev.hom _ _).trans (Finset.sum_congr rfl fun k _ ↦ map_zsmul ev.hom _ _)
        rw [hd_rhs]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_zsmul, map_zsmul]
        congr 1
        have hnat_h := ConcreteCategory.congr_hom
          (SSet.prodChainComplexHomotopy_hom_naturality
            (fun K L ↦ SSet.alexanderWhitney K L R₀ R₀ ≫ SSet.shuffle K L R₀ R₀)
            (fun _ _ ↦ 𝟙 _)
            (fun _ _ _ _ f g ↦ by
              rw [SSet.alexanderWhitney_naturality_assoc, SSet.shuffle_naturality, Category.assoc])
            (fun _ _ _ _ _ _ ↦ by rw [Category.comp_id, Category.id_comp])
            (fun _ _ ↦ by simp)
            (SSet.stdSimplex.map (SimplexCategory.δ k))
            (SSet.stdSimplex.map (SimplexCategory.δ k)) m (m + 1))
          (diagTopChain m)
        have hnat_e := ConcreteCategory.congr_hom
          (congrArg (fun φ ↦ φ.f (m + 1))
            (chainComplexMap_evalDiag X (SimplexCategory.δ k) (SimplexCategory.δ k) v'))
          (((awShuffleHomotopy (Δ[m] : SSet.{0}) Δ[m]).hom m (m + 1)) (diagTopChain m))
        simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hnat_h hnat_e
        exact (congrArg ((evalDiag X (m + 1) (m + 1) v').f (m + 1)) hnat_h).trans hnat_e
      rw [_root_.dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
        _root_.prevD_eq _ (show (ComplexShape.down ℕ).Rel (m + 2) (m + 1) from rfl)]
      rw [hLHS, hcommM]
      simp only [ModuleCat.hom_add, LinearMap.add_apply, HomologicalComplex.id_f, ModuleCat.hom_id,
        LinearMap.id_apply, map_add, hfun, ↓reduceDIte]
      rw [hdNextM, hprevM]
      dsimp only [ι₀]
      rw [evalDiag_diagTopChain]
      rfl

/-- Homotopy `diagAlexanderWhitney X ∘ diagShuffle X ≃ id` on `Tot(doubleComplex X)`. -/
private def diagShuffleAlexanderWhitneyHomotopy
    (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ))) :
    Homotopy (diagShuffle X ≫ SimplicialObject.diagAlexanderWhitney X) (𝟙 _) where
  hom i j :=
    if _ : i + 1 = j then
      ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).totalDesc fun p q hpq ↦
        (dcIso X p q).hom ≫ evalTotAt X p q j
          (((SSet.shuffleAlexanderWhitneyHomotopy (Δ[p] : SSet.{0}) Δ[q] R₀ R₀).hom i j)
            (topTensorChain p q i hpq))
    else 0
  zero _ _ h := dite_eq_right_iff.mpr fun h' ↦ absurd h' h
  comm i := by
    refine HomologicalComplex₂.total.hom_ext _ fun p q hpq ↦ ?_
    rw [← ιTot_eq X p q i hpq, Category.assoc, Category.assoc]
    congr 1
    refine ModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
    let hM := SSet.shuffleAlexanderWhitneyHomotopy (Δ[p] : SSet.{0}) Δ[q] R₀ R₀
    let τ₀ := topTensorChain p q i hpq
    have hcommM := ConcreteCategory.congr_hom (hM.comm i) τ₀
    have hSh := ConcreteCategory.congr_hom (shuffle_f_comp_evalDiag_f X p q v i) τ₀
    have hAW := ConcreteCategory.congr_hom
      (congrArg (fun φ ↦ φ.f i) (alexanderWhitney_comp_evalTot X p q v))
      ((SSet.shuffle (Δ[p] : SSet.{0}) Δ[q] R₀ R₀).f i τ₀)
    have hLHS : ((diagShuffle X ≫ SimplicialObject.diagAlexanderWhitney X).f i)
        (ιTot X p q i hpq v) =
        (evalTot X p q v).f i
          (((SSet.shuffle (Δ[p] : SSet.{0}) Δ[q] R₀ R₀ ≫
            SSet.alexanderWhitney (Δ[p] : SSet.{0}) Δ[q] R₀ R₀).f i) τ₀) := by
      simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hSh hAW ⊢
      rw [← evalTot_topTensorChain X p q i hpq v]
      change (SimplicialObject.diagAlexanderWhitney X).f i
          ((diagShuffleX X i) ((evalTot X p q v).f i τ₀)) = _
      rw [← hSh, ← hAW]
    have hprevM : (evalTot X p q v).f i (prevD i hM.hom τ₀) =
        ((((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).total
          (ComplexShape.down ℕ)).d (i + 1) i)
          ((evalTotAt X p q (i + 1) (hM.hom i (i + 1) τ₀)) v) := by
      rw [_root_.prevD_eq hM.hom (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl)]
      have hc := ConcreteCategory.congr_hom ((evalTot X p q v).comm (i + 1) i) (hM.hom i (i + 1) τ₀)
      exact (ModuleCat.comp_apply _ _ _).symm.trans (hc.symm.trans (ModuleCat.comp_apply _ _ _))
    have hιDesc : ∀ (a b n m : ℕ) (hab : a + b = n), n + 1 = m →
        ιTot X a b n hab ≫
          ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).totalDesc
            (fun p' q' h' ↦ (dcIso X p' q').hom ≫ evalTotAt X p' q' m
              (((SSet.shuffleAlexanderWhitneyHomotopy (Δ[p'] : SSet.{0}) Δ[q'] R₀ R₀).hom n m)
                (topTensorChain p' q' n h'))) =
          evalTotAt X a b m
            (((SSet.shuffleAlexanderWhitneyHomotopy (Δ[a] : SSet.{0}) Δ[b] R₀ R₀).hom n m)
              (topTensorChain a b n hab)) := fun a b n m hab _ ↦ by
      rw [ιTot, Category.assoc, HomologicalComplex₂.ι_totalDesc, Iso.inv_hom_id_assoc]
    cases i with
    | zero =>
      rw [_root_.dNext_eq_zero _ 0 (by simp),
        _root_.prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl)] at hcommM ⊢
      rw [ModuleCat.comp_apply, hLHS, hcommM]
      simp only [ModuleCat.hom_add, LinearMap.add_apply, HomologicalComplex.id_f, ModuleCat.hom_id,
        LinearMap.id_apply, zero_add, map_add, ↓reduceDIte, ModuleCat.comp_apply]
      have h0 : (evalTot X p q v).f 0
          ((((Δ[p] : SSet.{0}).chainComplex R₀ ⊗ (Δ[q] : SSet.{0}).chainComplex R₀).d 1 0)
            (hM.hom 0 1 τ₀)) =
          ((((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).total
            (ComplexShape.down ℕ)).d 1 0)
            ((evalTotAt X p q 1 (hM.hom 0 1 τ₀)) v) := by
        simpa [_root_.prevD_eq hM.hom (show (ComplexShape.down ℕ).Rel 1 0 from rfl)] using hprevM
      have hι0 := ConcreteCategory.congr_hom (hιDesc p q 0 1 hpq rfl) v
      simp only [ModuleCat.comp_apply] at hι0
      rw [h0, hι0]
      dsimp only [τ₀]
      rw [evalTot_topTensorChain]
    | succ m =>
      change p + q = m + 1 at hpq
      have hdNextM : (evalTot X p q v).f (m + 1) (dNext (m + 1) hM.hom τ₀) =
          (((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).totalDesc fun p' q' h' ↦
            (dcIso X p' q').hom ≫ evalTotAt X p' q' (m + 1)
              (((SSet.shuffleAlexanderWhitneyHomotopy (Δ[p'] : SSet.{0}) Δ[q'] R₀ R₀).hom m (m + 1))
                (topTensorChain p' q' m h')))
            ((((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).total
              (ComplexShape.down ℕ)).d (m + 1) m (ιTot X p q (m + 1) hpq v)) := by
        rw [_root_.dNext_eq hM.hom (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
          ModuleCat.comp_apply]
        have hd_split :
            (((Δ[p] : SSet.{0}).chainComplex R₀ ⊗ (Δ[q] : SSet.{0}).chainComplex R₀).d (m + 1) m) =
            HomologicalComplex.mapBifunctor.D₁ _ _ (curriedTensor (ModuleCat.{0} ℤ))
                (ComplexShape.down ℕ) (m + 1) m +
              HomologicalComplex.mapBifunctor.D₂ _ _ (curriedTensor (ModuleCat.{0} ℤ))
                (ComplexShape.down ℕ) (m + 1) m :=
          HomologicalComplex.mapBifunctor.d_eq _ _ _ _ _ _
        rw [hd_split, HomologicalComplex₂.total_d]
        simp only [ModuleCat.hom_add, LinearMap.add_apply, map_add]
        congr 1
        · rcases p with _ | p
          · obtain rfl : q = m + 1 := by omega
            have hL0 : (HomologicalComplex.mapBifunctor.D₁ _ _ (curriedTensor (ModuleCat.{0} ℤ))
                (ComplexShape.down ℕ) (m + 1) m) τ₀ = 0 := by
              dsimp only [τ₀, topTensorChain]
              rw [← ConcreteCategory.comp_apply, Category.assoc, ChainComplex.ιTensorObj_D₁_zero,
                comp_zero]
              rfl
            have hR0 : (((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).D₁
                (ComplexShape.down ℕ) (m + 1) m) (ιTot X 0 (m + 1) (m + 1) hpq v) = 0 := by
              rw [← ConcreteCategory.comp_apply, ιTot_D₁_zero]
              rfl
            rw [hL0, hR0, map_zero, map_zero, map_zero]
          · have hD1_L : (HomologicalComplex.mapBifunctor.D₁ _ _ (curriedTensor (ModuleCat.{0} ℤ))
                (ComplexShape.down ℕ) (m + 1) m) τ₀ =
                ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) •
                  ((SSet.chainComplexMap (SSet.stdSimplex.map (SimplexCategory.δ k)) R₀ ⊗ₘ
                    SSet.chainComplexMap (SSet.stdSimplex.map (𝟙 ⦋q⦌)) R₀).f m
                    (topTensorChain p q m (by omega))) := by
              dsimp only [τ₀, topTensorChain]
              rw [← ConcreteCategory.comp_apply, Category.assoc,
                ChainComplex.ιTensorObj_D₁_succ, tensorHom_comp_whiskerRight_assoc,
                SSet.ιChainComplex_d, sum_tensor, Preadditive.sum_comp]
              simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← ConcreteCategory.comp_apply, Category.assoc,
                HomologicalComplex.tensorHom_eq_mapBifunctorMap,
                HomologicalComplex.ι_tensorHom, tensorHom_comp_tensorHom_assoc,
                SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f,
                zsmul_tensorHom, Preadditive.zsmul_comp]
              simp only [ModuleCat.hom_zsmul]
              congr 1
            have hD1_R : (((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).D₁
                (ComplexShape.down ℕ) (m + 1) m) (ιTot X (p + 1) q (m + 1) hpq v) =
                ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) •
                  ιTot X p q m (by omega) (bimap X (SimplexCategory.δ k) (𝟙 ⦋q⦌) v) := by
              rw [← ConcreteCategory.comp_apply, ιTot_D₁]
              simp
            rw [hD1_L, hD1_R, map_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [map_zsmul]
            congr 1
            have hnat_h := ConcreteCategory.congr_hom
              (SSet.shuffleAlexanderWhitneyHomotopy_hom_naturality R₀ R₀
                (SSet.stdSimplex.map (SimplexCategory.δ k))
                (SSet.stdSimplex.map (𝟙 ⦋q⦌)) m (m + 1))
              (topTensorChain p q m (by omega))
            have hnat_e := ConcreteCategory.congr_hom
              (congrArg (fun φ ↦ φ.f (m + 1))
                (chainComplexMap_evalTot X (SimplexCategory.δ k) (𝟙 ⦋q⦌) v))
              (((SSet.shuffleAlexanderWhitneyHomotopy (Δ[p] : SSet.{0}) Δ[q] R₀ R₀).hom m (m + 1))
                (topTensorChain p q m (by omega)))
            have hιk := ConcreteCategory.congr_hom (hιDesc p q m (m + 1) (by omega) rfl)
              (bimap X (SimplexCategory.δ k) (𝟙 ⦋q⦌) v)
            simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hnat_h hnat_e hιk
            rw [hnat_h, hnat_e, hιk]
            rfl
        · rcases q with _ | q
          · obtain rfl : p = m + 1 := by omega
            have hL0 : (HomologicalComplex.mapBifunctor.D₂ _ _ (curriedTensor (ModuleCat.{0} ℤ))
                (ComplexShape.down ℕ) (m + 1) m) τ₀ = 0 := by
              dsimp only [τ₀, topTensorChain]
              rw [← ConcreteCategory.comp_apply, Category.assoc, ChainComplex.ιTensorObj_D₂_zero,
                comp_zero]
              rfl
            have hR0 : (((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).D₂
                (ComplexShape.down ℕ) (m + 1) m) (ιTot X (m + 1) 0 (m + 1) hpq v) = 0 := by
              rw [← ConcreteCategory.comp_apply, ιTot_D₂_zero]
              rfl
            rw [hL0, hR0, map_zero, map_zero, map_zero]
          · have hD2_L : (HomologicalComplex.mapBifunctor.D₂ _ _ (curriedTensor (ModuleCat.{0} ℤ))
                (ComplexShape.down ℕ) (m + 1) m) τ₀ =
                (-1 : ℤ) ^ p • ∑ k : Fin (q + 2), (-1 : ℤ) ^ (k : ℕ) •
                  ((SSet.chainComplexMap (SSet.stdSimplex.map (𝟙 ⦋p⦌)) R₀ ⊗ₘ
                    SSet.chainComplexMap (SSet.stdSimplex.map (SimplexCategory.δ k)) R₀).f m
                    (topTensorChain p q m (by omega))) := by
              dsimp only [τ₀, topTensorChain]
              rw [← ConcreteCategory.comp_apply, Category.assoc,
                ChainComplex.ιTensorObj_D₂_succ, Preadditive.comp_zsmul,
                tensorHom_comp_whiskerLeft_assoc, SSet.ιChainComplex_d,
                tensor_sum, Preadditive.sum_comp, modHom_zsmul_apply, modHom_sum_apply]
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← ConcreteCategory.comp_apply, Category.assoc,
                HomologicalComplex.tensorHom_eq_mapBifunctorMap,
                HomologicalComplex.ι_tensorHom, tensorHom_comp_tensorHom_assoc,
                SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f,
                tensorHom_zsmul, Preadditive.zsmul_comp, modHom_zsmul_apply]
              congr 1
            have hD2_R : (((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).D₂
                (ComplexShape.down ℕ) (m + 1) m) (ιTot X p (q + 1) (m + 1) hpq v) =
                (-1 : ℤ) ^ p • ∑ k : Fin (q + 2), (-1 : ℤ) ^ (k : ℕ) •
                  ιTot X p q m (by omega) (bimap X (𝟙 ⦋p⦌) (SimplexCategory.δ k) v) := by
              rw [← ConcreteCategory.comp_apply, ιTot_D₂]
              simp
            rw [hD2_L, hD2_R, map_zsmul, map_zsmul, map_zsmul, map_sum, map_sum, map_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [map_zsmul]
            congr 1
            have hnat_h := ConcreteCategory.congr_hom
              (SSet.shuffleAlexanderWhitneyHomotopy_hom_naturality R₀ R₀
                (SSet.stdSimplex.map (𝟙 ⦋p⦌))
                (SSet.stdSimplex.map (SimplexCategory.δ k)) m (m + 1))
              (topTensorChain p q m (by omega))
            have hnat_e := ConcreteCategory.congr_hom
              (congrArg (fun φ ↦ φ.f (m + 1))
                (chainComplexMap_evalTot X (𝟙 ⦋p⦌) (SimplexCategory.δ k) v))
              (((SSet.shuffleAlexanderWhitneyHomotopy (Δ[p] : SSet.{0}) Δ[q] R₀ R₀).hom m (m + 1))
                (topTensorChain p q m (by omega)))
            have hιk := ConcreteCategory.congr_hom (hιDesc p q m (m + 1) (by omega) rfl)
              (bimap X (𝟙 ⦋p⦌) (SimplexCategory.δ k) v)
            simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hnat_h hnat_e hιk
            rw [hnat_h, hnat_e, hιk]
            rfl
      rw [_root_.dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
        _root_.prevD_eq _ (show (ComplexShape.down ℕ).Rel (m + 2) (m + 1) from rfl)]
      rw [ModuleCat.comp_apply, hLHS, hcommM]
      simp only [ModuleCat.hom_add, LinearMap.add_apply, HomologicalComplex.id_f, ModuleCat.hom_id,
        LinearMap.id_apply, map_add, ↓reduceDIte, ModuleCat.comp_apply]
      have hιm := ConcreteCategory.congr_hom (hιDesc p q (m + 1) (m + 2) hpq rfl) v
      simp only [ModuleCat.comp_apply] at hιm
      rw [hdNextM, hprevM, hιm]
      dsimp only [τ₀]
      rw [evalTot_topTensorChain]

/-- **Generalized Eilenberg--Zilber Theorem** (`\label{thm:ph-ez-bisimp}`): for every bisimplicial
`ℤ`-module `X`, the Alexander--Whitney map `diagAlexanderWhitney X` is a chain homotopy
equivalence between the alternating face map complex of the diagonal `diag X` and the total
complex of `doubleComplex X`, with homotopy inverse `diagShuffle X`. -/
def diagEilenbergZilberHomotopyEquiv
    (X : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ))) :
    HomotopyEquiv
      ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
        ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj X))
      (((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj X).total (ComplexShape.down ℕ)) where
  hom := SimplicialObject.diagAlexanderWhitney X
  inv := diagShuffle X
  homotopyHomInvId := diagAlexanderWhitneyShuffleHomotopy X
  homotopyInvHomId := diagShuffleAlexanderWhitneyHomotopy X

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BisimplicialEilenbergZilber

end
