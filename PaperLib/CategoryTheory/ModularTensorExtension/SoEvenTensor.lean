module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenModule
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Monoidal Category Structure on Type-1 $U_q(\mathfrak{so}_{2r})$-Modules

This module equips `SoEvenMod r hr t ht` with its `ℂ`-linear category structure, zero object,
finite biproducts, and `ℂ`-linear monoidal structure (`unitMod`, `tensorMod`, associator, and
unitors) induced by the twisted Lusztig coproduct `rCoprod`.
-/

@[expose] public section

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CategoryTheory

/-! ### Morphisms, Preadditive, `ℂ`-Linear, and Finite Biproduct Structure -/

/-- Morphism of $U_q(\mathfrak{so}_{2r})$-modules preserving weights, $E_i$, and $F_i$. -/
@[ext]
structure SoEvenModHom {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    (X Y : SoEvenMod r hr t ht) : Type 0 where
  /-- Underlying `ℂ`-linear map. -/
  toLinearMap : X.carrier →ₗ[ℂ] Y.carrier
  map_wtProj : ∀ w, toLinearMap ∘ₗ X.wtProj w = Y.wtProj w ∘ₗ toLinearMap
  map_opE : ∀ i, toLinearMap ∘ₗ X.opE i = Y.opE i ∘ₗ toLinearMap
  map_opF : ∀ i, toLinearMap ∘ₗ X.opF i = Y.opF i ∘ₗ toLinearMap

namespace SoEvenMod

variable {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}

instance instCategory : Category.{0} (SoEvenMod r hr t ht) where
  Hom := SoEvenModHom
  id X :=
    { toLinearMap := LinearMap.id
      map_wtProj := fun _ ↦ by simp
      map_opE := fun _ ↦ by simp
      map_opF := fun _ ↦ by simp }
  comp f g :=
    { toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
      map_wtProj := fun w ↦ by
        rw [LinearMap.comp_assoc, f.map_wtProj, ← LinearMap.comp_assoc, g.map_wtProj,
          LinearMap.comp_assoc]
      map_opE := fun i ↦ by
        rw [LinearMap.comp_assoc, f.map_opE, ← LinearMap.comp_assoc, g.map_opE,
          LinearMap.comp_assoc]
      map_opF := fun i ↦ by
        rw [LinearMap.comp_assoc, f.map_opF, ← LinearMap.comp_assoc, g.map_opF,
          LinearMap.comp_assoc] }

@[simp] lemma id_toLinearMap (X : SoEvenMod r hr t ht) :
    (𝟙 X : X ⟶ X).toLinearMap = LinearMap.id := rfl

@[simp] lemma comp_toLinearMap {X Y Z : SoEvenMod r hr t ht} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := rfl

lemma hom_map_wtDiag {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y) (g : SoEvenWt r → ℂ) :
    f.toLinearMap ∘ₗ X.wtDiag g = Y.wtDiag g ∘ₗ f.toLinearMap := by
  rw [X.wtDiag_eq_sum_of_subset g Finset.subset_union_left,
    Y.wtDiag_eq_sum_of_subset g Finset.subset_union_right,
    linearMap_comp_sum, linearMap_sum_comp]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [LinearMap.comp_smul, LinearMap.smul_comp, f.map_wtProj w]

lemma hom_map_opK {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y) (i : Fin r) :
    f.toLinearMap ∘ₗ X.opK i = Y.opK i ∘ₗ f.toLinearMap := hom_map_wtDiag f _

lemma hom_map_opKInv {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y) (i : Fin r) :
    f.toLinearMap ∘ₗ X.opKInv i = Y.opKInv i ∘ₗ f.toLinearMap := hom_map_wtDiag f _

lemma hom_map_opK2Rho {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y) :
    f.toLinearMap ∘ₗ X.opK2Rho = Y.opK2Rho ∘ₗ f.toLinearMap := hom_map_wtDiag f _

lemma hom_map_wordOp_opE {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y) (w : List (Fin r)) :
    f.toLinearMap ∘ₗ wordOp X.opE w = wordOp Y.opE w ∘ₗ f.toLinearMap :=
  wordOp_comp_eq_of_comm X.opE Y.opE f.toLinearMap f.map_opE w

lemma hom_map_wordOp_opF {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y) (w : List (Fin r)) :
    f.toLinearMap ∘ₗ wordOp X.opF w = wordOp Y.opF w ∘ₗ f.toLinearMap :=
  wordOp_comp_eq_of_comm X.opF Y.opF f.toLinearMap f.map_opF w

lemma hom_map_wordEval_opE {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y) {ν : Fin r → ℕ}
    (g : Word r ν → ℂ) :
    f.toLinearMap ∘ₗ wordEval X.opE g = wordEval Y.opE g ∘ₗ f.toLinearMap :=
  wordEval_comp_eq_of_comm X.opE Y.opE f.toLinearMap f.map_opE g

lemma hom_map_wordEval_opF {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y) {ν : Fin r → ℕ}
    (g : Word r ν → ℂ) :
    f.toLinearMap ∘ₗ wordEval X.opF g = wordEval Y.opF g ∘ₗ f.toLinearMap :=
  wordEval_comp_eq_of_comm X.opF Y.opF f.toLinearMap f.map_opF g

/-- Construct an isomorphism in `SoEvenMod` from a bijective morphism. -/
noncomputable def isoOfBijective {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y)
    (hf : Function.Bijective f.toLinearMap) : X ≅ Y :=
  let e : X.carrier ≃ₗ[ℂ] Y.carrier := LinearEquiv.ofBijective f.toLinearMap hf
  { hom := f
    inv :=
      { toLinearMap := e.symm.toLinearMap
        map_wtProj := fun w ↦ by
          ext y
          apply e.injective
          have h1 := congrArg (fun L : X.carrier →ₗ[ℂ] Y.carrier ↦ L (e.symm y)) (f.map_wtProj w)
          simpa [e] using h1.symm
        map_opE := fun i ↦ by
          ext y
          apply e.injective
          have h1 := congrArg (fun L : X.carrier →ₗ[ℂ] Y.carrier ↦ L (e.symm y)) (f.map_opE i)
          simpa [e] using h1.symm
        map_opF := fun i ↦ by
          ext y
          apply e.injective
          have h1 := congrArg (fun L : X.carrier →ₗ[ℂ] Y.carrier ↦ L (e.symm y)) (f.map_opF i)
          simpa [e] using h1.symm }
    hom_inv_id := by apply SoEvenModHom.ext; ext x; exact e.symm_apply_apply x
    inv_hom_id := by apply SoEvenModHom.ext; ext y; exact e.apply_symm_apply y }

instance instAddCommGroupHom (X Y : SoEvenMod r hr t ht) : AddCommGroup (X ⟶ Y) where
  zero :=
    { toLinearMap := 0
      map_wtProj := fun _ ↦ by simp
      map_opE := fun _ ↦ by simp
      map_opF := fun _ ↦ by simp }
  add f g :=
    { toLinearMap := f.toLinearMap + g.toLinearMap
      map_wtProj := fun w ↦ by
        rw [LinearMap.add_comp, LinearMap.comp_add, f.map_wtProj, g.map_wtProj]
      map_opE := fun i ↦ by
        rw [LinearMap.add_comp, LinearMap.comp_add, f.map_opE, g.map_opE]
      map_opF := fun i ↦ by
        rw [LinearMap.add_comp, LinearMap.comp_add, f.map_opF, g.map_opF] }
  neg f :=
    { toLinearMap := -f.toLinearMap
      map_wtProj := fun w ↦ by
        rw [LinearMap.neg_comp, LinearMap.comp_neg, f.map_wtProj]
      map_opE := fun i ↦ by
        rw [LinearMap.neg_comp, LinearMap.comp_neg, f.map_opE]
      map_opF := fun i ↦ by
        rw [LinearMap.neg_comp, LinearMap.comp_neg, f.map_opF] }
  sub f g :=
    { toLinearMap := f.toLinearMap - g.toLinearMap
      map_wtProj := fun w ↦ by
        rw [LinearMap.sub_comp, LinearMap.comp_sub, f.map_wtProj, g.map_wtProj]
      map_opE := fun i ↦ by
        rw [LinearMap.sub_comp, LinearMap.comp_sub, f.map_opE, g.map_opE]
      map_opF := fun i ↦ by
        rw [LinearMap.sub_comp, LinearMap.comp_sub, f.map_opF, g.map_opF] }
  nsmul n f :=
    { toLinearMap := n • f.toLinearMap
      map_wtProj := fun w ↦ by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, f.map_wtProj]
      map_opE := fun i ↦ by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, f.map_opE]
      map_opF := fun i ↦ by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, f.map_opF] }
  zsmul n f :=
    { toLinearMap := n • f.toLinearMap
      map_wtProj := fun w ↦ by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, f.map_wtProj]
      map_opE := fun i ↦ by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, f.map_opE]
      map_opF := fun i ↦ by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, f.map_opF] }
  add_assoc f g h := SoEvenModHom.ext (add_assoc _ _ _)
  zero_add f := SoEvenModHom.ext (zero_add _)
  add_zero f := SoEvenModHom.ext (add_zero _)
  nsmul_zero f := SoEvenModHom.ext (zero_nsmul _)
  nsmul_succ n f := SoEvenModHom.ext (succ_nsmul _ _)
  zsmul_zero' f := SoEvenModHom.ext (zero_zsmul _)
  zsmul_succ' n f := SoEvenModHom.ext (by
    change ((n.succ : ℕ) : ℤ) • f.toLinearMap = (n : ℤ) • f.toLinearMap + f.toLinearMap
    rw [Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' n f := SoEvenModHom.ext (by
    change (-(n + 1 : ℤ)) • f.toLinearMap = -(((n + 1 : ℕ) : ℤ) • f.toLinearMap)
    rw [neg_smul]; push_cast; rfl)
  sub_eq_add_neg f g := SoEvenModHom.ext (sub_eq_add_neg _ _)
  neg_add_cancel f := SoEvenModHom.ext (neg_add_cancel _)
  add_comm f g := SoEvenModHom.ext (add_comm _ _)

@[simp] lemma zero_toLinearMap (X Y : SoEvenMod r hr t ht) :
    (0 : X ⟶ Y).toLinearMap = 0 := rfl

@[simp] lemma add_toLinearMap {X Y : SoEvenMod r hr t ht} (f g : X ⟶ Y) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl

@[simp] lemma neg_toLinearMap {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y) :
    (-f).toLinearMap = -f.toLinearMap := rfl

@[simp] lemma sub_toLinearMap {X Y : SoEvenMod r hr t ht} (f g : X ⟶ Y) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := rfl

instance instPreadditive : Preadditive (SoEvenMod r hr t ht) where
  add_comp _ _ _ f f' g := SoEvenModHom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ f g g' := SoEvenModHom.ext (LinearMap.add_comp _ _ _)

instance instModuleHom (X Y : SoEvenMod r hr t ht) : Module ℂ (X ⟶ Y) where
  smul c f :=
    { toLinearMap := c • f.toLinearMap
      map_wtProj := fun w ↦ by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, f.map_wtProj]
      map_opE := fun i ↦ by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, f.map_opE]
      map_opF := fun i ↦ by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, f.map_opF] }
  one_smul f := SoEvenModHom.ext (one_smul _ _)
  mul_smul a b f := SoEvenModHom.ext (mul_smul _ _ _)
  smul_zero a := SoEvenModHom.ext (smul_zero _)
  smul_add a f g := SoEvenModHom.ext (smul_add _ _ _)
  add_smul a b f := SoEvenModHom.ext (add_smul _ _ _)
  zero_smul f := SoEvenModHom.ext (zero_smul _ _)

@[simp] lemma smul_toLinearMap {X Y : SoEvenMod r hr t ht} (c : ℂ) (f : X ⟶ Y) :
    (c • f).toLinearMap = c • f.toLinearMap := rfl

instance instLinear : Linear ℂ (SoEvenMod r hr t ht) where
  smul_comp _ _ _ c f g := SoEvenModHom.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ f c g := SoEvenModHom.ext (LinearMap.smul_comp _ _ _)

lemma sum_toLinearMap {ι : Type*} (s : Finset ι) {X Y : SoEvenMod r hr t ht}
    (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).toLinearMap = ∑ i ∈ s, (f i).toLinearMap := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_toLinearMap, ih]

/-- Zero module in `SoEvenMod`. -/
def zeroMod (r : ℕ) (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) : SoEvenMod r hr t ht where
  carrier := PUnit
  wtSupp := ∅
  wtProj := fun _ ↦ 0
  wtProj_idem := fun _ ↦ by simp
  wtProj_orth := fun _ _ _ ↦ by simp
  wtProj_eq_zero_of_notMem := fun _ _ ↦ rfl
  sum_wtProj := by ext ⟨⟩
  opE := fun _ ↦ 0
  opF := fun _ ↦ 0
  opE_wtProj := fun _ _ ↦ by simp
  opF_wtProj := fun _ _ ↦ by simp
  comm_EF := fun _ _ ↦ by ext ⟨⟩
  radE_zero := fun _ _ _ ↦ by ext ⟨⟩
  radF_zero := fun _ _ _ ↦ by ext ⟨⟩

instance instHasZeroObject : HasZeroObject (SoEvenMod r hr t ht) :=
  ⟨⟨zeroMod r hr t ht,
    { unique_to := fun Y ↦
        ⟨⟨0⟩, fun f ↦ by
          apply SoEvenModHom.ext; ext ⟨⟩; change f.toLinearMap 0 = 0; exact map_zero f.toLinearMap⟩
      unique_from := fun X ↦ ⟨⟨0⟩, fun _ ↦ by apply SoEvenModHom.ext; ext _; rfl⟩ }⟩⟩

/-- Finite direct sum (biproduct) object in `SoEvenMod`. -/
noncomputable def piMod {J : Type} [Fintype J] (F : J → SoEvenMod r hr t ht) :
    SoEvenMod r hr t ht where
  carrier := ∀ j : J, (F j).carrier
  wtSupp := Finset.univ.biUnion fun j ↦ (F j).wtSupp
  wtProj w := LinearMap.pi fun j ↦ (F j).wtProj w ∘ₗ LinearMap.proj j
  wtProj_idem w := by
    ext x j
    exact congrArg (fun L : (F j).carrier →ₗ[ℂ] (F j).carrier ↦ L (x j)) ((F j).wtProj_idem w)
  wtProj_orth w₁ w₂ h := by
    ext x j
    have h0 := congrArg (fun L : (F j).carrier →ₗ[ℂ] (F j).carrier ↦ L (x j))
      ((F j).wtProj_orth w₁ w₂ h)
    simpa using h0
  wtProj_eq_zero_of_notMem w hw := by
    ext x j
    have hnot : w ∉ (F j).wtSupp := fun hmem ↦
      hw (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩)
    simp [(F j).wtProj_eq_zero_of_notMem w hnot]
  sum_wtProj := by
    ext x j
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.id_apply]
    have hsub : (F j).wtSupp ⊆ Finset.univ.biUnion fun k ↦ (F k).wtSupp :=
      fun w hw ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hw⟩
    rw [← Finset.sum_subset hsub (fun w _ hw ↦ by simp [(F j).wtProj_eq_zero_of_notMem w hw])]
    simpa using congrArg (fun L : (F j).carrier →ₗ[ℂ] (F j).carrier ↦ L (x j)) (F j).sum_wtProj
  opE i := LinearMap.pi fun j ↦ (F j).opE i ∘ₗ LinearMap.proj j
  opF i := LinearMap.pi fun j ↦ (F j).opF i ∘ₗ LinearMap.proj j
  opE_wtProj i w := by
    ext x j
    exact congrArg (fun L : (F j).carrier →ₗ[ℂ] (F j).carrier ↦ L (x j)) ((F j).opE_wtProj i w)
  opF_wtProj i w := by
    ext x j
    exact congrArg (fun L : (F j).carrier →ₗ[ℂ] (F j).carrier ↦ L (x j)) ((F j).opF_wtProj i w)
  comm_EF i j := by
    ext x k
    have hck := congrArg (fun L : (F k).carrier →ₗ[ℂ] (F k).carrier ↦ L (x k)) ((F k).comm_EF i j)
    have hsub : (F k).wtSupp ⊆ Finset.univ.biUnion fun m ↦ (F m).wtSupp :=
      fun w hw ↦ Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hw⟩
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply, LinearMap.pi_apply,
      LinearMap.proj_apply] at hck ⊢
    rw [hck]
    split_ifs
    · simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, Pi.smul_apply,
        LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      congr 1
      exact Finset.sum_subset hsub fun w _ hw ↦ by
        simp [(F k).wtProj_eq_zero_of_notMem w hw]
    · simp
  radE_zero ν f hf := by
    have hword : ∀ (w : List (Fin r)) (x : ∀ j, (F j).carrier) (k : J),
        wordOp (fun i ↦ LinearMap.pi fun j ↦ (F j).opE i ∘ₗ LinearMap.proj j) w x k =
          wordOp (F k).opE w (x k) := by
      intro w; induction w with
      | nil => intro x k; rfl
      | cons i xs ih => intro x k; simp [wordOp_cons, ih x k]
    ext x k
    simp only [wordEval_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      Pi.smul_apply, LinearMap.zero_apply, Pi.zero_apply]
    simp_rw [hword]
    have h0 := congrArg (fun L : (F k).carrier →ₗ[ℂ] (F k).carrier ↦ L (x k))
      ((F k).radE_zero ν f hf)
    simpa [wordEval_apply] using h0
  radF_zero ν f hf := by
    have hword : ∀ (w : List (Fin r)) (x : ∀ j, (F j).carrier) (k : J),
        wordOp (fun i ↦ LinearMap.pi fun j ↦ (F j).opF i ∘ₗ LinearMap.proj j) w x k =
          wordOp (F k).opF w (x k) := by
      intro w; induction w with
      | nil => intro x k; rfl
      | cons i xs ih => intro x k; simp [wordOp_cons, ih x k]
    ext x k
    simp only [wordEval_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      Pi.smul_apply, LinearMap.zero_apply, Pi.zero_apply]
    simp_rw [hword]
    have h0 := congrArg (fun L : (F k).carrier →ₗ[ℂ] (F k).carrier ↦ L (x k))
      ((F k).radF_zero ν f hf)
    simpa [wordEval_apply] using h0

instance instHasFiniteBiproducts : HasFiniteBiproducts (SoEvenMod r hr t ht) where
  out n := ⟨fun F ↦ by
    classical
    refine hasBiproduct_of_total
      { pt := piMod F
        π := fun j ↦
          { toLinearMap := LinearMap.proj j
            map_wtProj := fun _ ↦ by ext _; rfl
            map_opE := fun _ ↦ by ext _; rfl
            map_opF := fun _ ↦ by ext _; rfl }
        ι := fun j ↦
          { toLinearMap := LinearMap.single ℂ (fun k ↦ (F k).carrier) j
            map_wtProj := fun w ↦ by
              change LinearMap.single ℂ (fun k ↦ (F k).carrier) j ∘ₗ (F j).wtProj w =
                (LinearMap.pi fun k ↦ (F k).wtProj w ∘ₗ LinearMap.proj k) ∘ₗ
                  LinearMap.single ℂ (fun k ↦ (F k).carrier) j
              ext x k
              simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
                LinearMap.single_apply]
              by_cases hk : k = j
              · subst hk; simp
              · simp [Pi.single_eq_of_ne hk]
            map_opE := fun i ↦ by
              change LinearMap.single ℂ (fun k ↦ (F k).carrier) j ∘ₗ (F j).opE i =
                (LinearMap.pi fun k ↦ (F k).opE i ∘ₗ LinearMap.proj k) ∘ₗ
                  LinearMap.single ℂ (fun k ↦ (F k).carrier) j
              ext x k
              simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
                LinearMap.single_apply]
              by_cases hk : k = j
              · subst hk; simp
              · simp [Pi.single_eq_of_ne hk]
            map_opF := fun i ↦ by
              change LinearMap.single ℂ (fun k ↦ (F k).carrier) j ∘ₗ (F j).opF i =
                (LinearMap.pi fun k ↦ (F k).opF i ∘ₗ LinearMap.proj k) ∘ₗ
                  LinearMap.single ℂ (fun k ↦ (F k).carrier) j
              ext x k
              simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
                LinearMap.single_apply]
              by_cases hk : k = j
              · subst hk; simp
              · simp [Pi.single_eq_of_ne hk] }
        ι_π := fun j j' ↦ by
          by_cases h : j = j'
          · subst h; simp only [↓reduceDIte, eqToHom_refl]; apply SoEvenModHom.ext
            change LinearMap.proj j ∘ₗ LinearMap.single ℂ (fun k ↦ (F k).carrier) j = LinearMap.id
            ext x; simp
          · simp only [h, ↓reduceDIte]; apply SoEvenModHom.ext
            change LinearMap.proj j' ∘ₗ LinearMap.single ℂ (fun k ↦ (F k).carrier) j = 0
            ext x; simp [Pi.single_eq_of_ne (Ne.symm h)] } ?_
    apply SoEvenModHom.ext
    rw [sum_toLinearMap, id_toLinearMap]
    change (∑ j : Fin n, LinearMap.single ℂ (fun k ↦ (F k).carrier) j ∘ₗ LinearMap.proj j) =
      LinearMap.id
    apply LinearMap.ext; intro x; funext k
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.single_apply, LinearMap.id_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · intro h; exact (h (Finset.mem_univ k)).elim⟩

/-! ### Monoidal Structure (`unitMod` and `tensorMod`) -/

/-- Trivial (tensor unit) $U_q(\mathfrak{so}_{2r})$-module on `ℂ` with weight `0`. -/
noncomputable def unitMod (r : ℕ) (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    SoEvenMod r hr t ht where
  carrier := ℂ
  wtSupp := {0}
  wtProj w := if w = 0 then LinearMap.id else 0
  wtProj_idem w := by split_ifs <;> simp
  wtProj_orth w₁ w₂ h := by
    by_cases h1 : w₁ = 0 <;> by_cases h2 : w₂ = 0 <;> simp [h1, h2] at h ⊢
  wtProj_eq_zero_of_notMem w hw := by
    have hne : w ≠ 0 := fun h ↦ hw (by simp [h])
    simp [hne]
  sum_wtProj := by simp
  opE := fun _ ↦ 0
  opF := fun _ ↦ 0
  opE_wtProj := fun _ _ ↦ by simp
  opF_wtProj := fun _ _ ↦ by simp
  comm_EF i j := by
    simp only [LinearMap.zero_comp, sub_self, Finset.sum_singleton, soEvenCartanPair_zero,
      neg_zero, zpow_zero, sub_self, zero_smul, smul_zero, ite_self]
  radE_zero ν f hf := by
    by_cases hν : ν = 0
    · subst hν
      have h0 := (mem_lusztigRad_iff r t 0 f).mp hf (Pi.single (nilWord r) 1)
      rw [lusztigForm_single_right, Finset.sum_eq_single (nilWord r)] at h0
      · simp only [nilWord_val, lusztigPair_nil_nil, mul_one] at h0
        rw [wordEval_apply, Finset.sum_eq_single (nilWord r)]
        · simp [h0]
        · intro w _ hw; exact (hw (word_zero_eq_nil w)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro w _ hw; exact (hw (word_zero_eq_nil w)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [wordEval_apply]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      cases hw : w.1 with
      | nil => exact (hν (by rw [← w.2, hw, wordDeg_nil])).elim
      | cons i xs => simp [wordOp_cons]
  radF_zero ν f hf := by
    by_cases hν : ν = 0
    · subst hν
      have h0 := (mem_lusztigRad_iff r t 0 f).mp hf (Pi.single (nilWord r) 1)
      rw [lusztigForm_single_right, Finset.sum_eq_single (nilWord r)] at h0
      · simp only [nilWord_val, lusztigPair_nil_nil, mul_one] at h0
        rw [wordEval_apply, Finset.sum_eq_single (nilWord r)]
        · simp [h0]
        · intro w _ hw; exact (hw (word_zero_eq_nil w)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro w _ hw; exact (hw (word_zero_eq_nil w)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [wordEval_apply]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      cases hw : w.1 with
      | nil => exact (hν (by rw [← w.2, hw, wordDeg_nil])).elim
      | cons i xs => simp [wordOp_cons]

/-- Weight projection on `X.carrier ⊗[ℂ] Y.carrier` for total weight `w`. -/
noncomputable def tensorWtProj (X Y : SoEvenMod r hr t ht) (w : SoEvenWt r) :
    (X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier) :=
  ∑ p ∈ (X.wtSupp ×ˢ Y.wtSupp).filter (fun p ↦ p.1 + p.2 = w),
    TensorProduct.map (X.wtProj p.1) (Y.wtProj p.2)

/-- Raising generator $\Delta(E_i) = E_i \otimes 1 + K_i^{-1} \otimes E_i$ on $X \otimes Y$. -/
noncomputable def tensorOpE (X Y : SoEvenMod r hr t ht) (i : Fin r) :
    (X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier) :=
  TensorProduct.map (X.opE i) LinearMap.id + TensorProduct.map (X.opKInv i) (Y.opE i)

/-- Lowering generator $\Delta(F_i) = F_i \otimes K_i + 1 \otimes F_i$ on $X \otimes Y$. -/
noncomputable def tensorOpF (X Y : SoEvenMod r hr t ht) (i : Fin r) :
    (X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier) :=
  TensorProduct.map (X.opF i) (Y.opK i) + TensorProduct.map LinearMap.id (Y.opF i)

private lemma tensorMap_sub_left {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup N₁] [Module ℂ N₁] [AddCommGroup N₂] [Module ℂ N₂]
    (f₁ f₂ : M₁ →ₗ[ℂ] M₂) (g : N₁ →ₗ[ℂ] N₂) :
    TensorProduct.map (f₁ - f₂) g = TensorProduct.map f₁ g - TensorProduct.map f₂ g := by
  apply TensorProduct.ext'; intro x y; simp [TensorProduct.sub_tmul]

private lemma tensorMap_sub_right {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup N₁] [Module ℂ N₁] [AddCommGroup N₂] [Module ℂ N₂]
    (f : M₁ →ₗ[ℂ] M₂) (g₁ g₂ : N₁ →ₗ[ℂ] N₂) :
    TensorProduct.map f (g₁ - g₂) = TensorProduct.map f g₁ - TensorProduct.map f g₂ := by
  apply TensorProduct.ext'; intro x y; simp [TensorProduct.tmul_sub]

private lemma tensorMap_sum_left {ι : Type*} {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup N₁] [Module ℂ N₁] [AddCommGroup N₂] [Module ℂ N₂]
    (s : Finset ι) (f : ι → (M₁ →ₗ[ℂ] M₂)) (g : N₁ →ₗ[ℂ] N₂) :
    TensorProduct.map (∑ i ∈ s, f i) g = ∑ i ∈ s, TensorProduct.map (f i) g := by
  apply TensorProduct.ext'; intro x y
  simp [TensorProduct.sum_tmul]

private lemma tensorMap_sum_right {ι : Type*} {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁]
    [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup N₁] [Module ℂ N₁] [AddCommGroup N₂]
    [Module ℂ N₂] (f : M₁ →ₗ[ℂ] M₂) (s : Finset ι) (g : ι → (N₁ →ₗ[ℂ] N₂)) :
    TensorProduct.map f (∑ i ∈ s, g i) = ∑ i ∈ s, TensorProduct.map f (g i) := by
  apply TensorProduct.ext'; intro x y
  simp [TensorProduct.tmul_sum]

private lemma sum_add_pair_smul {A : Type*} [AddCommGroup A] [Module ℂ A]
    (g : List (Fin r) × List (Fin r) → A)
    (u v : (List (Fin r) × List (Fin r)) →₀ ℂ) :
    ((u + v).sum fun p c ↦ c • g p) =
      (u.sum fun p c ↦ c • g p) + (v.sum fun p c ↦ c • g p) :=
  Finsupp.sum_add_index' (f := u) (g := v) (h := fun p c ↦ c • g p)
    (fun _ ↦ zero_smul ℂ _) (fun _ _ _ ↦ add_smul _ _ _)

private lemma sum_single_pair_smul {A : Type*} [AddCommGroup A] [Module ℂ A]
    (g : List (Fin r) × List (Fin r) → A)
    (p : List (Fin r) × List (Fin r)) (c : ℂ) :
    ((Finsupp.single p c).sum fun q a ↦ a • g q) = c • g p :=
  Finsupp.sum_single_index (zero_smul ℂ _)

lemma wordOp_tensorOpE (X Y : SoEvenMod r hr t ht) (w : List (Fin r)) :
    wordOp (tensorOpE X Y) w =
      (rCoprod r t w).sum fun p c ↦
        c • TensorProduct.map (wordOp X.opE p.1 ∘ₗ X.opKDegInv (wordDeg p.2))
              (wordOp Y.opE p.2) := by
  let G : List (Fin r) × List (Fin r) →
      ((X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier)) :=
    fun p ↦ TensorProduct.map (wordOp X.opE p.1 ∘ₗ X.opKDegInv (wordDeg p.2)) (wordOp Y.opE p.2)
  change wordOp (tensorOpE X Y) w = (rCoprod r t w).sum fun p c ↦ c • G p
  induction w with
  | nil => simp [G, opKDegInv_zero]
  | cons i xs ih =>
    rw [wordOp_cons, ih, rCoprod_cons, tensorOpE]
    rw [Finsupp.sum_sum_index (h := fun p (c : ℂ) ↦ c • G p)
      (fun _ ↦ zero_smul ℂ _) (fun _ _ _ ↦ add_smul _ _ _)]
    simp_rw [sum_add_pair_smul G, sum_single_pair_smul G]
    simp only [Finsupp.sum, linearMap_comp_sum, LinearMap.add_comp, LinearMap.comp_smul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [G, ← TensorProduct.map_comp, LinearMap.id_comp, wordOp_cons, wordDeg_cons,
      opKDegInv_add, opKDegInv_single]
    congr 1
    rw [mul_smul]
    congr 1
    rw [← LinearMap.comp_assoc, opKInv_comp_wordOp_opE, LinearMap.smul_comp,
      TensorProduct.map_smul_left, LinearMap.comp_assoc]

lemma wordOp_tensorOpF (X Y : SoEvenMod r hr t ht) (w : List (Fin r)) :
    wordOp (tensorOpF X Y) w =
      (rCoprod r t w).sum fun p c ↦
        c • TensorProduct.map (wordOp X.opF p.2)
              (wordOp Y.opF p.1 ∘ₗ Y.opKDeg (wordDeg p.2)) := by
  let G : List (Fin r) × List (Fin r) →
      ((X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier)) :=
    fun p ↦ TensorProduct.map (wordOp X.opF p.2) (wordOp Y.opF p.1 ∘ₗ Y.opKDeg (wordDeg p.2))
  change wordOp (tensorOpF X Y) w = (rCoprod r t w).sum fun p c ↦ c • G p
  induction w with
  | nil => simp [G, opKDeg_zero]
  | cons i xs ih =>
    rw [wordOp_cons, ih, rCoprod_cons, tensorOpF]
    rw [Finsupp.sum_sum_index (h := fun p (c : ℂ) ↦ c • G p)
      (fun _ ↦ zero_smul ℂ _) (fun _ _ _ ↦ add_smul _ _ _)]
    simp_rw [sum_add_pair_smul G, sum_single_pair_smul G]
    simp only [Finsupp.sum, linearMap_comp_sum, LinearMap.add_comp, LinearMap.comp_smul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [G, ← TensorProduct.map_comp, LinearMap.id_comp, wordOp_cons, wordDeg_cons,
      opKDeg_add, opKDeg_single]
    rw [add_comm]
    congr 1
    rw [mul_smul]
    congr 1
    rw [← LinearMap.comp_assoc, opK_comp_wordOp_opF, LinearMap.smul_comp,
      TensorProduct.map_smul_right, LinearMap.comp_assoc]

private lemma sum_rCoprod_split_deg {r : ℕ} {t : ℝ} {ν : Fin r → ℕ}
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (f : Word r ν → ℂ)
    (G : ∀ (ν₁ ν₂ : Fin r → ℕ), Word r ν₁ → Word r ν₂ → A)
    (hG : ∀ (ν₁ ν₂ : Fin r → ℕ) (_hν : ν₁ + ν₂ = ν),
      ∑ w : Word r ν, ∑ x : Word r ν₁, ∑ y : Word r ν₂,
        (f w * rCoprod r t w.1 (x.1, y.1)) • G ν₁ ν₂ x y = 0) :
    ∑ w : Word r ν, f w •
      ((rCoprod r t w.1).sum fun p c ↦
        c • G (wordDeg p.1) (wordDeg p.2) ⟨p.1, rfl⟩ ⟨p.2, rfl⟩) = 0 := by
  classical
  have hG_cast : ∀ {ν₁ ν₁' ν₂ ν₂' : Fin r → ℕ} (h1 : ν₁ = ν₁') (h2 : ν₂ = ν₂')
      (x : Word r ν₁) (x' : Word r ν₁') (y : Word r ν₂) (y' : Word r ν₂'),
      x.1 = x'.1 → y.1 = y'.1 → G ν₁ ν₂ x y = G ν₁' ν₂' x' y' := by
    rintro _ _ _ _ rfl rfl ⟨xs, hxs⟩ ⟨xs', hxs'⟩ ⟨ys, hys⟩ ⟨ys', hys'⟩ hx hy
    simp only at hx hy; subst hx hy; rfl
  let box : Finset (Fin r → ℕ) := Fintype.piFinset fun i : Fin r ↦ Finset.range (ν i + 1)
  let S : Finset ((Fin r → ℕ) × (Fin r → ℕ)) :=
    (box ×ˢ box).filter fun d ↦ d.1 + d.2 = ν
  have hinner : ∀ w : Word r ν,
      ((rCoprod r t w.1).sum fun p c ↦
          c • G (wordDeg p.1) (wordDeg p.2) ⟨p.1, rfl⟩ ⟨p.2, rfl⟩) =
        ∑ d ∈ S, ∑ x : Word r d.1, ∑ y : Word r d.2,
          rCoprod r t w.1 (x.1, y.1) • G d.1 d.2 x y := by
    intro w
    rw [Finsupp.sum]
    have hsplit : ∀ p ∈ (rCoprod r t w.1).support,
        (wordDeg p.1, wordDeg p.2) ∈ S := by
      intro p hp
      have hd := rCoprod_support_deg hp
      rw [w.2] at hd
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mpr ?_, Fintype.mem_piFinset.mpr ?_⟩, hd⟩
      · intro i; dsimp only; rw [Finset.mem_range]
        have := congrFun hd i; simp only [Pi.add_apply] at this; omega
      · intro i; dsimp only; rw [Finset.mem_range]
        have := congrFun hd i; simp only [Pi.add_apply] at this; omega
    have hfiber : ∀ d ∈ S,
        (∑ p ∈ (rCoprod r t w.1).support.filter (fun p ↦ (wordDeg p.1, wordDeg p.2) = d),
            rCoprod r t w.1 p • G (wordDeg p.1) (wordDeg p.2) ⟨p.1, rfl⟩ ⟨p.2, rfl⟩) =
          ∑ x : Word r d.1, ∑ y : Word r d.2, rCoprod r t w.1 (x.1, y.1) • G d.1 d.2 x y := by
      intro ⟨ν₁, ν₂⟩ _
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij_ne_zero
        (fun p hp _ ↦ (⟨p.1, (Prod.mk.inj (Finset.mem_filter.mp hp).2).1⟩,
          ⟨p.2, (Prod.mk.inj (Finset.mem_filter.mp hp).2).2⟩))
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun p₁ _ _ p₂ _ _ heq ↦ Prod.ext
          (congrArg Subtype.val (Prod.mk.inj heq).1) (congrArg Subtype.val (Prod.mk.inj heq).2))
        (fun ⟨x, y⟩ _ hnz ↦ ⟨(x.1, y.1), Finset.mem_filter.mpr
          ⟨Finsupp.mem_support_iff.mpr fun h0 ↦ by simp [h0] at hnz,
            Prod.ext x.2 y.2⟩, ?_, Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩)
        (fun p hp _ ↦ ?_)
      · rw [hG_cast x.2 y.2 ⟨x.1, rfl⟩ x ⟨y.1, rfl⟩ y rfl rfl]; exact hnz
      · rcases Prod.mk.inj (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
        exact congrArg (rCoprod r t w.1 p • ·) (hG_cast h1 h2 ⟨p.1, rfl⟩ _ ⟨p.2, rfl⟩ _ rfl rfl)
    rw [← Finset.sum_fiberwise_of_maps_to hsplit]
    exact Finset.sum_congr rfl fun d hd ↦ hfiber d hd
  simp_rw [hinner, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd ↦ hG d.1 d.2 (Finset.mem_filter.mp hd).2

private lemma tensorWtProj_sum_eq_id (X Y : SoEvenMod r hr t ht) :
    ∑ p ∈ X.wtSupp ×ˢ Y.wtSupp, TensorProduct.map (X.wtProj p.1) (Y.wtProj p.2) =
      LinearMap.id := by
  rw [Finset.sum_product]
  have h1 : ∀ w₁ ∈ X.wtSupp,
      (∑ w₂ ∈ Y.wtSupp, TensorProduct.map (X.wtProj w₁) (Y.wtProj w₂)) =
        TensorProduct.map (X.wtProj w₁) LinearMap.id := fun w₁ _ ↦ by
    rw [← tensorMap_sum_right, Y.sum_wtProj]
  rw [Finset.sum_congr rfl h1, ← tensorMap_sum_left, X.sum_wtProj, TensorProduct.map_id]

private lemma tensorWtProj_comp_map (X Y : SoEvenMod r hr t ht) (v a₁ a₂ : SoEvenWt r) :
    tensorWtProj X Y v ∘ₗ TensorProduct.map (X.wtProj a₁) (Y.wtProj a₂) =
      if a₁ + a₂ = v then TensorProduct.map (X.wtProj a₁) (Y.wtProj a₂) else 0 := by
  simp only [tensorWtProj, linearMap_sum_comp, ← TensorProduct.map_comp]
  by_cases hmem : (a₁, a₂) ∈ (X.wtSupp ×ˢ Y.wtSupp).filter (fun p ↦ p.1 + p.2 = v)
  · have heq : a₁ + a₂ = v := (Finset.mem_filter.mp hmem).2
    simp only [heq, ↓reduceIte]
    rw [Finset.sum_eq_single (a₁, a₂)]
    · rw [X.wtProj_idem, Y.wtProj_idem]
    · intro q _ hq
      by_cases h1 : q.1 = a₁
      · rw [Y.wtProj_orth q.2 a₂ (fun h2 ↦ hq (Prod.ext h1 h2)), TensorProduct.map_zero_right]
      · rw [X.wtProj_orth q.1 a₁ h1, TensorProduct.map_zero_left]
    · intro h; exact (h hmem).elim
  · by_cases heq : a₁ + a₂ = v
    · simp only [heq, ↓reduceIte]
      have hnot : a₁ ∉ X.wtSupp ∨ a₂ ∉ Y.wtSupp := by
        by_contra hboth
        have ⟨ha1, ha2⟩ : a₁ ∈ X.wtSupp ∧ a₂ ∈ Y.wtSupp :=
          ⟨by_contra fun h ↦ hboth (Or.inl h), by_contra fun h ↦ hboth (Or.inr h)⟩
        exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha1, ha2⟩, heq⟩)
      rcases hnot with ha1 | ha2
      · rw [X.wtProj_eq_zero_of_notMem a₁ ha1, TensorProduct.map_zero_left]
        exact Finset.sum_eq_zero fun q _ ↦ by
          rw [LinearMap.comp_zero, TensorProduct.map_zero_left]
      · rw [Y.wtProj_eq_zero_of_notMem a₂ ha2, TensorProduct.map_zero_right]
        exact Finset.sum_eq_zero fun q _ ↦ by
          rw [LinearMap.comp_zero, TensorProduct.map_zero_right]
    · simp only [heq, ↓reduceIte]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hneq : q ≠ (a₁, a₂) := fun h ↦ heq (by subst h; exact (Finset.mem_filter.mp hq).2)
      by_cases h1 : q.1 = a₁
      · rw [Y.wtProj_orth q.2 a₂ (fun h2 ↦ hneq (Prod.ext h1 h2)), TensorProduct.map_zero_right]
      · rw [X.wtProj_orth q.1 a₁ h1, TensorProduct.map_zero_left]

private lemma eq_of_comp_tensorWtProj {X Y : SoEvenMod r hr t ht}
    {A B : (X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier)}
    (h : ∀ p ∈ X.wtSupp ×ˢ Y.wtSupp,
      A ∘ₗ TensorProduct.map (X.wtProj p.1) (Y.wtProj p.2) =
      B ∘ₗ TensorProduct.map (X.wtProj p.1) (Y.wtProj p.2)) : A = B := by
  calc A = A ∘ₗ LinearMap.id := (LinearMap.comp_id A).symm
    _ = ∑ p ∈ X.wtSupp ×ˢ Y.wtSupp, A ∘ₗ TensorProduct.map (X.wtProj p.1) (Y.wtProj p.2) := by
          rw [← tensorWtProj_sum_eq_id X Y, linearMap_comp_sum]
    _ = ∑ p ∈ X.wtSupp ×ˢ Y.wtSupp, B ∘ₗ TensorProduct.map (X.wtProj p.1) (Y.wtProj p.2) :=
          Finset.sum_congr rfl h
    _ = B := by rw [← linearMap_comp_sum, tensorWtProj_sum_eq_id X Y, LinearMap.comp_id]

private lemma tensorWtProj_wtDiag_mul (X Y : SoEvenMod r hr t ht) (f : SoEvenWt r → ℂ)
    (hf : ∀ w₁ w₂, f (w₁ + w₂) = f w₁ * f w₂) :
    ∑ w ∈ (X.wtSupp ×ˢ Y.wtSupp).image (fun p ↦ p.1 + p.2), f w • tensorWtProj X Y w =
      TensorProduct.map (X.wtDiag f) (Y.wtDiag f) := by
  simp only [tensorWtProj, Finset.smul_sum]
  have hrw : ∀ w ∈ (X.wtSupp ×ˢ Y.wtSupp).image (fun p ↦ p.1 + p.2),
      (∑ p ∈ (X.wtSupp ×ˢ Y.wtSupp).filter (fun p ↦ p.1 + p.2 = w),
          f w • TensorProduct.map (X.wtProj p.1) (Y.wtProj p.2)) =
        ∑ p ∈ (X.wtSupp ×ˢ Y.wtSupp).filter (fun p ↦ p.1 + p.2 = w),
          f (p.1 + p.2) • TensorProduct.map (X.wtProj p.1) (Y.wtProj p.2) :=
    fun _ _ ↦ Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hrw,
    Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image.mpr ⟨p, hp, rfl⟩),
    Finset.sum_product, wtDiag_def, wtDiag_def, tensorMap_sum_left]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [TensorProduct.map_smul_left, tensorMap_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [TensorProduct.map_smul_right, smul_smul, hf]

/-- Tensor product of two $U_q(\mathfrak{so}_{2r})$-modules. -/
noncomputable def tensorMod (X Y : SoEvenMod r hr t ht) : SoEvenMod r hr t ht where
  carrier := X.carrier ⊗[ℂ] Y.carrier
  wtSupp := (X.wtSupp ×ˢ Y.wtSupp).image fun p ↦ p.1 + p.2
  wtProj := tensorWtProj X Y
  wtProj_idem w := by
    simp only [tensorWtProj, linearMap_sum_comp, linearMap_comp_sum, ← TensorProduct.map_comp]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.sum_eq_single p]
    · rw [X.wtProj_idem, Y.wtProj_idem]
    · intro q _ hqp
      by_cases h1 : q.1 = p.1
      · have h2 : q.2 ≠ p.2 := fun h2 ↦ hqp (Prod.ext h1 h2)
        rw [Y.wtProj_orth q.2 p.2 h2, TensorProduct.map_zero_right]
      · rw [X.wtProj_orth q.1 p.1 h1, TensorProduct.map_zero_left]
    · intro h; exact (h hp).elim
  wtProj_orth w₁ w₂ hne := by
    simp only [tensorWtProj, linearMap_sum_comp, linearMap_comp_sum, ← TensorProduct.map_comp]
    refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ ?_
    have hneq : q ≠ p := fun heq ↦ by
      subst heq
      exact hne ((Finset.mem_filter.mp hq).2.symm.trans (Finset.mem_filter.mp hp).2)
    by_cases h1 : q.1 = p.1
    · have h2 : q.2 ≠ p.2 := fun h2 ↦ hneq (Prod.ext h1 h2)
      rw [Y.wtProj_orth q.2 p.2 h2, TensorProduct.map_zero_right]
    · rw [X.wtProj_orth q.1 p.1 h1, TensorProduct.map_zero_left]
  wtProj_eq_zero_of_notMem w hw := by
    rw [tensorWtProj]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hmem, hsum⟩
    exact (hw (Finset.mem_image.mpr ⟨p, hmem, hsum⟩)).elim
  sum_wtProj := by
    simp only [tensorWtProj]
    rw [Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image.mpr ⟨p, hp, rfl⟩)]
    exact tensorWtProj_sum_eq_id X Y
  opE := tensorOpE X Y
  opF := tensorOpF X Y
  opE_wtProj i w := by
    refine eq_of_comp_tensorWtProj fun ⟨u₁, u₂⟩ _ ↦ ?_
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, tensorWtProj_comp_map]
    simp only [tensorOpE, LinearMap.add_comp, LinearMap.comp_add, ← TensorProduct.map_comp,
      LinearMap.id_comp, ← X.opE_wtProj i u₁, ← Y.opE_wtProj i u₂, opKInv_def, wtDiag_comp_wtProj,
      TensorProduct.map_smul_left]
    have h1 : TensorProduct.map (X.wtProj (u₁ + soEvenSimpleRoot r i) ∘ₗ X.opE i) (Y.wtProj u₂) =
        TensorProduct.map (X.wtProj (u₁ + soEvenSimpleRoot r i)) (Y.wtProj u₂) ∘ₗ
          TensorProduct.map (X.opE i) LinearMap.id := by
      rw [← TensorProduct.map_comp, LinearMap.comp_id]
    have h2 : TensorProduct.map (X.wtProj u₁) (Y.wtProj (u₂ + soEvenSimpleRoot r i) ∘ₗ Y.opE i) =
        TensorProduct.map (X.wtProj u₁) (Y.wtProj (u₂ + soEvenSimpleRoot r i)) ∘ₗ
          TensorProduct.map LinearMap.id (Y.opE i) := by
      rw [← TensorProduct.map_comp, LinearMap.comp_id]
    rw [h1, h2, LinearMap.comp_smul, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      tensorWtProj_comp_map, tensorWtProj_comp_map]
    have heq1 : (u₁ + soEvenSimpleRoot r i + u₂ = w + soEvenSimpleRoot r i) ↔ (u₁ + u₂ = w) := by
      constructor
      · intro h; exact add_right_cancel (by rw [← h]; abel)
      · intro h; rw [← h]; abel
    have heq2 : (u₁ + (u₂ + soEvenSimpleRoot r i) = w + soEvenSimpleRoot r i) ↔ (u₁ + u₂ = w) := by
      constructor
      · intro h; exact add_right_cancel (by rw [← h]; abel)
      · intro h; rw [← h]; abel
    by_cases h : u₁ + u₂ = w
    · simp only [heq1.mpr h, heq2.mpr h, h, ↓reduceIte,
        ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp, ← X.opE_wtProj i u₁,
        ← Y.opE_wtProj i u₂, wtDiag_comp_wtProj, TensorProduct.map_smul_left]
    · simp only [mt heq1.mp h, mt heq2.mp h, h, ↓reduceIte, LinearMap.zero_comp,
        LinearMap.comp_zero, smul_zero, add_zero]
  opF_wtProj i w := by
    refine eq_of_comp_tensorWtProj fun ⟨u₁, u₂⟩ _ ↦ ?_
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, tensorWtProj_comp_map]
    simp only [tensorOpF, LinearMap.add_comp, LinearMap.comp_add, ← TensorProduct.map_comp,
      LinearMap.id_comp, ← X.opF_wtProj i u₁, ← Y.opF_wtProj i u₂, opK_def, wtDiag_comp_wtProj,
      TensorProduct.map_smul_right]
    have h1 : TensorProduct.map (X.wtProj (u₁ - soEvenSimpleRoot r i) ∘ₗ X.opF i) (Y.wtProj u₂) =
        TensorProduct.map (X.wtProj (u₁ - soEvenSimpleRoot r i)) (Y.wtProj u₂) ∘ₗ
          TensorProduct.map (X.opF i) LinearMap.id := by
      rw [← TensorProduct.map_comp, LinearMap.comp_id]
    have h2 : TensorProduct.map (X.wtProj u₁) (Y.wtProj (u₂ - soEvenSimpleRoot r i) ∘ₗ Y.opF i) =
        TensorProduct.map (X.wtProj u₁) (Y.wtProj (u₂ - soEvenSimpleRoot r i)) ∘ₗ
          TensorProduct.map LinearMap.id (Y.opF i) := by
      rw [← TensorProduct.map_comp, LinearMap.comp_id]
    rw [h1, h2, LinearMap.comp_smul, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      tensorWtProj_comp_map, tensorWtProj_comp_map]
    have heq1 : (u₁ - soEvenSimpleRoot r i + u₂ = w - soEvenSimpleRoot r i) ↔ (u₁ + u₂ = w) := by
      constructor
      · intro h
        calc u₁ + u₂ = (u₁ - soEvenSimpleRoot r i + u₂) + soEvenSimpleRoot r i := by abel
          _ = (w - soEvenSimpleRoot r i) + soEvenSimpleRoot r i := by rw [h]
          _ = w := by abel
      · intro h; rw [← h]; abel
    have heq2 : (u₁ + (u₂ - soEvenSimpleRoot r i) = w - soEvenSimpleRoot r i) ↔ (u₁ + u₂ = w) := by
      constructor
      · intro h
        calc u₁ + u₂ = (u₁ + (u₂ - soEvenSimpleRoot r i)) + soEvenSimpleRoot r i := by abel
          _ = (w - soEvenSimpleRoot r i) + soEvenSimpleRoot r i := by rw [h]
          _ = w := by abel
      · intro h; rw [← h]; abel
    by_cases h : u₁ + u₂ = w
    · simp only [heq1.mpr h, heq2.mpr h, h, ↓reduceIte,
        ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp, ← X.opF_wtProj i u₁,
        ← Y.opF_wtProj i u₂, wtDiag_comp_wtProj, TensorProduct.map_smul_right]
    · simp only [mt heq1.mp h, mt heq2.mp h, h, ↓reduceIte, LinearMap.zero_comp,
        LinearMap.comp_zero, smul_zero, add_zero]
  comm_EF i j := by
    have hcross : TensorProduct.map (X.opKInv i ∘ₗ X.opF j) (Y.opE i ∘ₗ Y.opK j) =
        TensorProduct.map (X.opF j ∘ₗ X.opKInv i) (Y.opK j ∘ₗ Y.opE i) := by
      rw [opKInv_comp_opF, opE_comp_opK, soEvenCartanMat_symm r j i,
        TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul,
        ← zpow_add₀ (qParam_ne_zero t), add_neg_cancel, zpow_zero, one_smul]
    have hexp : tensorOpE X Y i ∘ₗ tensorOpF X Y j - tensorOpF X Y j ∘ₗ tensorOpE X Y i =
        TensorProduct.map (X.opE i ∘ₗ X.opF j - X.opF j ∘ₗ X.opE i) (Y.opK j) +
          TensorProduct.map (X.opKInv i) (Y.opE i ∘ₗ Y.opF j - Y.opF j ∘ₗ Y.opE i) := by
      simp only [tensorOpE, tensorOpF, LinearMap.add_comp, LinearMap.comp_add,
        ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id, tensorMap_sub_left,
        tensorMap_sub_right, hcross]
      abel
    rw [hexp, comm_EF_eq, comm_EF_eq]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
        ← smul_add, tensorMap_sub_left, tensorMap_sub_right]
      congr 1
      have hcancel : TensorProduct.map (X.opK i) (Y.opK i) -
            TensorProduct.map (X.opKInv i) (Y.opK i) +
            (TensorProduct.map (X.opKInv i) (Y.opK i) -
              TensorProduct.map (X.opKInv i) (Y.opKInv i)) =
          TensorProduct.map (X.opK i) (Y.opK i) -
            TensorProduct.map (X.opKInv i) (Y.opKInv i) := by abel
      rw [hcancel]
      have h1 := (tensorWtProj_wtDiag_mul X Y (fun w ↦ qParam t ^ soEvenCartanPair r w i)
        fun _ _ ↦ by rw [soEvenCartanPair_add, zpow_add₀ (qParam_ne_zero t)]).symm
      have hm1 := (tensorWtProj_wtDiag_mul X Y (fun w ↦ qParam t ^ (-soEvenCartanPair r w i))
        fun _ _ ↦ by rw [soEvenCartanPair_add, neg_add, zpow_add₀ (qParam_ne_zero t)]).symm
      simp only [opK_def, opKInv_def]
      rw [h1, hm1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ ↦ (sub_smul _ _ _).symm
    · simp [hij]
  radE_zero ν f hf := by
    rw [wordEval_apply]
    simp_rw [wordOp_tensorOpE]
    refine sum_rCoprod_split_deg f (fun ν₁ ν₂ x y ↦
      TensorProduct.map (wordOp X.opE x.1 ∘ₗ X.opKDegInv ν₂) (wordOp Y.opE y.1))
      fun ν₁ ν₂ hν ↦ ?_
    let M : (Word r ν₁ → ℂ) →ₗ[ℂ] (Word r ν₂ → ℂ) →ₗ[ℂ]
        ((X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier)) :=
      LinearMap.mk₂ ℂ (fun u v ↦
          TensorProduct.map (wordEval X.opE u ∘ₗ X.opKDegInv ν₂) (wordEval Y.opE v))
        (fun u₁ u₂ v ↦ by simp [LinearMap.add_comp, TensorProduct.map_add_left])
        (fun c u v ↦ by simp [LinearMap.smul_comp, TensorProduct.map_smul_left])
        (fun u v₁ v₂ ↦ by simp [TensorProduct.map_add_right])
        (fun c u v ↦ by simp [TensorProduct.map_smul_right])
    have hM := rCoprod_sum_eq_zero_of_mem_lusztigRad hν M
      (fun u hu v ↦ by simp [M, X.radE_zero ν₁ u hu])
      (fun u v hv ↦ by simp [M, Y.radE_zero ν₂ v hv]) hf
    simpa [M] using hM
  radF_zero ν f hf := by
    rw [wordEval_apply]
    simp_rw [wordOp_tensorOpF]
    refine sum_rCoprod_split_deg f (fun ν₁ ν₂ x y ↦
      TensorProduct.map (wordOp X.opF y.1) (wordOp Y.opF x.1 ∘ₗ Y.opKDeg ν₂))
      fun ν₁ ν₂ hν ↦ ?_
    let M : (Word r ν₁ → ℂ) →ₗ[ℂ] (Word r ν₂ → ℂ) →ₗ[ℂ]
        ((X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier)) :=
      LinearMap.mk₂ ℂ (fun u v ↦
          TensorProduct.map (wordEval X.opF v) (wordEval Y.opF u ∘ₗ Y.opKDeg ν₂))
        (fun u₁ u₂ v ↦ by simp [LinearMap.add_comp, TensorProduct.map_add_right])
        (fun c u v ↦ by simp [LinearMap.smul_comp, TensorProduct.map_smul_right])
        (fun u v₁ v₂ ↦ by simp [TensorProduct.map_add_left])
        (fun c u v ↦ by simp [TensorProduct.map_smul_left])
    have hM := rCoprod_sum_eq_zero_of_mem_lusztigRad hν M
      (fun u hu v ↦ by simp [M, Y.radF_zero ν₁ u hu])
      (fun u v hv ↦ by simp [M, X.radF_zero ν₂ v hv]) hf
    simpa [M] using hM

lemma tensorWtProj_eq_sum_of_subset {X Y : SoEvenMod r hr t ht}
    {sX sY : Finset (SoEvenWt r)} (hsX : X.wtSupp ⊆ sX) (hsY : Y.wtSupp ⊆ sY) (w : SoEvenWt r) :
    tensorWtProj X Y w =
      ∑ p ∈ (sX ×ˢ sY).filter (fun p ↦ p.1 + p.2 = w),
        TensorProduct.map (X.wtProj p.1) (Y.wtProj p.2) := by
  rw [tensorWtProj]
  refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.product_subset_product hsX hsY))
    fun p hp hnot ↦ ?_
  have hnotprod : p ∉ X.wtSupp ×ˢ Y.wtSupp := fun h ↦
    hnot (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hp).2⟩)
  by_cases h1 : p.1 ∈ X.wtSupp
  · have h2 : p.2 ∉ Y.wtSupp := fun h2 ↦ hnotprod (Finset.mem_product.mpr ⟨h1, h2⟩)
    rw [Y.wtProj_eq_zero_of_notMem p.2 h2, TensorProduct.map_zero_right]
  · rw [X.wtProj_eq_zero_of_notMem p.1 h1, TensorProduct.map_zero_left]

lemma tensorMod_wtProj_eq_sum_of_subset {X Y : SoEvenMod r hr t ht}
    {sX sY : Finset (SoEvenWt r)} (hsX : X.wtSupp ⊆ sX) (hsY : Y.wtSupp ⊆ sY) (w : SoEvenWt r) :
    (tensorMod X Y).wtProj w =
      ∑ p ∈ (sX ×ˢ sY).filter (fun p ↦ p.1 + p.2 = w),
        TensorProduct.map (X.wtProj p.1) (Y.wtProj p.2) :=
  tensorWtProj_eq_sum_of_subset hsX hsY w

/-- Tensor product of morphisms in `SoEvenMod`. -/
noncomputable def tensorModHom {X₁ Y₁ X₂ Y₂ : SoEvenMod r hr t ht}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : tensorMod X₁ X₂ ⟶ tensorMod Y₁ Y₂ where
  toLinearMap := TensorProduct.map f.toLinearMap g.toLinearMap
  map_wtProj w := by
    change TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ tensorWtProj X₁ X₂ w =
      tensorWtProj Y₁ Y₂ w ∘ₗ TensorProduct.map f.toLinearMap g.toLinearMap
    rw [tensorWtProj_eq_sum_of_subset (Finset.subset_union_left (s₂ := Y₁.wtSupp))
        (Finset.subset_union_left (s₂ := Y₂.wtSupp)),
      tensorWtProj_eq_sum_of_subset (Finset.subset_union_right (s₁ := X₁.wtSupp))
        (Finset.subset_union_right (s₁ := X₂.wtSupp)),
      linearMap_comp_sum, linearMap_sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, f.map_wtProj p.1, g.map_wtProj p.2]
  map_opE i := by
    change TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ tensorOpE X₁ X₂ i =
      tensorOpE Y₁ Y₂ i ∘ₗ TensorProduct.map f.toLinearMap g.toLinearMap
    simp only [tensorOpE, LinearMap.comp_add, LinearMap.add_comp, ← TensorProduct.map_comp,
      LinearMap.comp_id, LinearMap.id_comp, f.map_opE, g.map_opE, hom_map_opKInv]
  map_opF i := by
    change TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ tensorOpF X₁ X₂ i =
      tensorOpF Y₁ Y₂ i ∘ₗ TensorProduct.map f.toLinearMap g.toLinearMap
    simp only [tensorOpF, LinearMap.comp_add, LinearMap.add_comp, ← TensorProduct.map_comp,
      LinearMap.comp_id, LinearMap.id_comp, f.map_opF, g.map_opF, hom_map_opK]

private lemma tensorMod_wtDiag_mul (X Y : SoEvenMod r hr t ht) (f : SoEvenWt r → ℂ)
    (hf : ∀ w₁ w₂, f (w₁ + w₂) = f w₁ * f w₂) :
    (tensorMod X Y).wtDiag f = TensorProduct.map (X.wtDiag f) (Y.wtDiag f) := by
  rw [wtDiag_def]
  exact tensorWtProj_wtDiag_mul X Y f hf

lemma tensorMod_opK (X Y : SoEvenMod r hr t ht) (i : Fin r) :
    (tensorMod X Y).opK i = TensorProduct.map (X.opK i) (Y.opK i) :=
  tensorMod_wtDiag_mul X Y _ fun _ _ ↦ by
    rw [soEvenCartanPair_add, zpow_add₀ (qParam_ne_zero t)]

lemma tensorMod_opKInv (X Y : SoEvenMod r hr t ht) (i : Fin r) :
    (tensorMod X Y).opKInv i = TensorProduct.map (X.opKInv i) (Y.opKInv i) :=
  tensorMod_wtDiag_mul X Y _ fun _ _ ↦ by
    rw [soEvenCartanPair_add, neg_add, zpow_add₀ (qParam_ne_zero t)]

lemma tensorMod_opK2Rho (X Y : SoEvenMod r hr t ht) :
    (tensorMod X Y).opK2Rho = TensorProduct.map X.opK2Rho Y.opK2Rho :=
  tensorMod_wtDiag_mul X Y _ fun _ _ ↦ by
    rw [AddSubgroup.coe_add, soEvenInner4_add_left, zpow_add₀ (qZeta_ne_zero t)]

/-- Associator isomorphism `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` in `SoEvenMod`. -/
noncomputable def assocIso (X Y Z : SoEvenMod r hr t ht) :
    tensorMod (tensorMod X Y) Z ≅ tensorMod X (tensorMod Y Z) := by
  refine isoOfBijective
    { toLinearMap := (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap
      map_wtProj := fun w ↦ by
        change (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap ∘ₗ
            tensorWtProj (tensorMod X Y) Z w =
          tensorWtProj X (tensorMod Y Z) w ∘ₗ
            (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap
        rw [tensorWtProj, tensorWtProj]
        dsimp +instances only [tensorMod]
        apply TensorProduct.ext_threefold
        intro x y z
        let sXY := (X.wtSupp ×ˢ Y.wtSupp).image fun p ↦ p.1 + p.2
        let sYZ := (Y.wtSupp ×ˢ Z.wtSupp).image fun p ↦ p.1 + p.2
        have hL : (∑ p ∈ (sXY ×ˢ Z.wtSupp).filter (fun p ↦ p.1 + p.2 = w),
              TensorProduct.map (tensorWtProj X Y p.1) (Z.wtProj p.2)) ((x ⊗ₜ y) ⊗ₜ z) =
            ∑ w₁ ∈ X.wtSupp, ∑ w₂ ∈ Y.wtSupp, ∑ w₃ ∈ Z.wtSupp,
              if w₁ + w₂ + w₃ = w then
                (X.wtProj w₁ x ⊗ₜ[ℂ] Y.wtProj w₂ y) ⊗ₜ[ℂ] Z.wtProj w₃ z
              else 0 := by
          simp only [LinearMap.coe_sum, Finset.sum_apply, TensorProduct.map_tmul]
          have h1 : ∀ p ∈ (sXY ×ˢ Z.wtSupp).filter (fun p ↦ p.1 + p.2 = w),
              (tensorWtProj X Y p.1 (x ⊗ₜ y)) ⊗ₜ[ℂ] Z.wtProj p.2 z =
                ∑ q ∈ (X.wtSupp ×ˢ Y.wtSupp).filter (fun q ↦ q.1 + q.2 = p.1),
                  (X.wtProj q.1 x ⊗ₜ[ℂ] Y.wtProj q.2 y) ⊗ₜ[ℂ] Z.wtProj p.2 z := fun p _ ↦ by
            simp only [tensorWtProj, LinearMap.coe_sum, Finset.sum_apply, TensorProduct.map_tmul,
              TensorProduct.sum_tmul]
          rw [Finset.sum_congr rfl h1, Finset.sum_filter, Finset.sum_product]
          have h2 : (∑ p₁ ∈ sXY, ∑ p₂ ∈ Z.wtSupp,
                if p₁ + p₂ = w then
                  ∑ q ∈ (X.wtSupp ×ˢ Y.wtSupp).filter (fun q ↦ q.1 + q.2 = p₁),
                    (X.wtProj q.1 x ⊗ₜ[ℂ] Y.wtProj q.2 y) ⊗ₜ[ℂ] Z.wtProj p₂ z
                else 0) =
              ∑ p₁ ∈ sXY, ∑ p₂ ∈ Z.wtSupp, ∑ w₁ ∈ X.wtSupp, ∑ w₂ ∈ Y.wtSupp,
                if p₁ + p₂ = w then
                  if w₁ + w₂ = p₁ then (X.wtProj w₁ x ⊗ₜ[ℂ] Y.wtProj w₂ y) ⊗ₜ[ℂ] Z.wtProj p₂ z
                  else 0
                else 0 := by
            refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
            by_cases h12 : p₁ + p₂ = w
            · simp only [h12, ↓reduceIte, Finset.sum_filter, Finset.sum_product]
            · simp [h12]
          rw [h2]
          conv_lhs => arg 2; ext p₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext w₁; arg 2; ext p₁; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext w₁; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w₁ hw₁ ↦ Finset.sum_congr rfl fun w₂ hw₂ ↦ ?_
          have hmem : w₁ + w₂ ∈ sXY :=
            Finset.mem_image.mpr ⟨(w₁, w₂), Finset.mem_product.mpr ⟨hw₁, hw₂⟩, rfl⟩
          rw [Finset.sum_eq_single (w₁ + w₂)]
          · exact Finset.sum_congr rfl fun w₃ _ ↦ by simp
          · intro p₁ _ hp₁
            exact Finset.sum_eq_zero fun p₂ _ ↦ by simp [Ne.symm hp₁]
          · intro h; exact (h hmem).elim
        have hR : (∑ p ∈ (X.wtSupp ×ˢ sYZ).filter (fun p ↦ p.1 + p.2 = w),
              TensorProduct.map (X.wtProj p.1) (tensorWtProj Y Z p.2)) (x ⊗ₜ (y ⊗ₜ z)) =
            ∑ w₁ ∈ X.wtSupp, ∑ w₂ ∈ Y.wtSupp, ∑ w₃ ∈ Z.wtSupp,
              if w₁ + w₂ + w₃ = w then
                X.wtProj w₁ x ⊗ₜ[ℂ] (Y.wtProj w₂ y ⊗ₜ[ℂ] Z.wtProj w₃ z)
              else 0 := by
          simp only [LinearMap.coe_sum, Finset.sum_apply, TensorProduct.map_tmul]
          have h1 : ∀ p ∈ (X.wtSupp ×ˢ sYZ).filter (fun p ↦ p.1 + p.2 = w),
              X.wtProj p.1 x ⊗ₜ[ℂ] (tensorWtProj Y Z p.2 (y ⊗ₜ z)) =
                ∑ q ∈ (Y.wtSupp ×ˢ Z.wtSupp).filter (fun q ↦ q.1 + q.2 = p.2),
                  X.wtProj p.1 x ⊗ₜ[ℂ] (Y.wtProj q.1 y ⊗ₜ[ℂ] Z.wtProj q.2 z) := fun p _ ↦ by
            simp only [tensorWtProj, LinearMap.coe_sum, Finset.sum_apply, TensorProduct.map_tmul,
              TensorProduct.tmul_sum]
          rw [Finset.sum_congr rfl h1, Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
          have h2 : (∑ p₂ ∈ sYZ,
                if w₁ + p₂ = w then
                  ∑ q ∈ (Y.wtSupp ×ˢ Z.wtSupp).filter (fun q ↦ q.1 + q.2 = p₂),
                    X.wtProj w₁ x ⊗ₜ[ℂ] (Y.wtProj q.1 y ⊗ₜ[ℂ] Z.wtProj q.2 z)
                else 0) =
              ∑ p₂ ∈ sYZ, ∑ w₂ ∈ Y.wtSupp, ∑ w₃ ∈ Z.wtSupp,
                if w₁ + p₂ = w then
                  if w₂ + w₃ = p₂ then
                    X.wtProj w₁ x ⊗ₜ[ℂ] (Y.wtProj w₂ y ⊗ₜ[ℂ] Z.wtProj w₃ z)
                  else 0
                else 0 := by
            refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
            by_cases h12 : w₁ + p₂ = w
            · simp only [h12, ↓reduceIte, Finset.sum_filter, Finset.sum_product]
            · simp [h12]
          rw [h2, Finset.sum_comm]
          conv_lhs => arg 2; ext w₂; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w₂ hw₂ ↦ Finset.sum_congr rfl fun w₃ hw₃ ↦ ?_
          have hmem : w₂ + w₃ ∈ sYZ :=
            Finset.mem_image.mpr ⟨(w₂, w₃), Finset.mem_product.mpr ⟨hw₂, hw₃⟩, rfl⟩
          rw [Finset.sum_eq_single (w₂ + w₃)]
          · simp [add_assoc]
          · intro p₂ _ hp₂; simp [Ne.symm hp₂]
          · intro h; exact (h hmem).elim
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
        rw [hL, hR]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦
          Finset.sum_congr rfl fun w₃ _ ↦ ?_
        split_ifs <;> simp
      map_opE := fun i ↦ by
        change (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap ∘ₗ
            tensorOpE (tensorMod X Y) Z i =
          tensorOpE X (tensorMod Y Z) i ∘ₗ
            (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap
        rw [tensorOpE, tensorOpE, tensorMod_opKInv]
        dsimp +instances only [tensorMod]
        apply TensorProduct.ext_threefold; intro x y z
        simp [tensorOpE, TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]
      map_opF := fun i ↦ by
        change (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap ∘ₗ
            tensorOpF (tensorMod X Y) Z i =
          tensorOpF X (tensorMod Y Z) i ∘ₗ
            (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap
        rw [tensorOpF, tensorOpF, tensorMod_opK]
        dsimp +instances only [tensorMod]
        apply TensorProduct.ext_threefold; intro x y z
        simp [tensorOpF, TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc] }
    (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).bijective

/-- Left unitor isomorphism `𝟙 ⊗ X ≅ X` in `SoEvenMod`. -/
noncomputable def leftUnitorIso (X : SoEvenMod r hr t ht) :
    tensorMod (unitMod r hr t ht) X ≅ X := by
  refine isoOfBijective
    { toLinearMap := (TensorProduct.lid ℂ X.carrier).toLinearMap
      map_wtProj := fun w ↦ by
        change (TensorProduct.lid ℂ X.carrier).toLinearMap ∘ₗ
            tensorWtProj (unitMod r hr t ht) X w =
          X.wtProj w ∘ₗ (TensorProduct.lid ℂ X.carrier).toLinearMap
        rw [tensorWtProj]; dsimp +instances only [unitMod]
        apply TensorProduct.ext'; intro c x
        simp only [Finset.singleton_product, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.coe_sum, Finset.sum_apply, TensorProduct.map_tmul,
          map_sum, TensorProduct.lid_tmul, map_smul]
        by_cases hw : w ∈ X.wtSupp
        · rw [Finset.sum_eq_single ((0 : SoEvenWt r), w)]
          · simp
          · intro p hp hne
            rcases Finset.mem_filter.mp hp with ⟨hmem, hsum⟩
            rcases Finset.mem_map.mp hmem with ⟨y, _, rfl⟩
            simp only [Function.Embedding.sectR_apply, zero_add] at hsum
            exact (hne (Prod.ext rfl hsum)).elim
          · intro h
            exact (h (Finset.mem_filter.mpr
              ⟨Finset.mem_map.mpr ⟨w, hw, rfl⟩, zero_add w⟩)).elim
        · rw [X.wtProj_eq_zero_of_notMem w hw, LinearMap.zero_apply, smul_zero]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          rcases Finset.mem_filter.mp hp with ⟨hmem, hsum⟩
          rcases Finset.mem_map.mp hmem with ⟨y, hy, rfl⟩
          simp only [Function.Embedding.sectR_apply, zero_add] at hsum
          exact (hw (hsum ▸ hy)).elim
      map_opE := fun i ↦ by
        have hK : (unitMod r hr t ht).opKInv i = LinearMap.id := by
          ext; simp [opKInv_def, wtDiag_def, unitMod]; rfl
        change (TensorProduct.lid ℂ X.carrier).toLinearMap ∘ₗ
            tensorOpE (unitMod r hr t ht) X i =
          X.opE i ∘ₗ (TensorProduct.lid ℂ X.carrier).toLinearMap
        rw [tensorOpE, hK]; dsimp +instances only [unitMod]
        apply TensorProduct.ext'; intro c x; simp
      map_opF := fun i ↦ by
        change (TensorProduct.lid ℂ X.carrier).toLinearMap ∘ₗ
            tensorOpF (unitMod r hr t ht) X i =
          X.opF i ∘ₗ (TensorProduct.lid ℂ X.carrier).toLinearMap
        rw [tensorOpF]; dsimp +instances only [unitMod]
        apply TensorProduct.ext'; intro c x; simp }
    (TensorProduct.lid ℂ X.carrier).bijective

/-- Right unitor isomorphism `X ⊗ 𝟙 ≅ X` in `SoEvenMod`. -/
noncomputable def rightUnitorIso (X : SoEvenMod r hr t ht) :
    tensorMod X (unitMod r hr t ht) ≅ X := by
  refine isoOfBijective
    { toLinearMap := (TensorProduct.rid ℂ X.carrier).toLinearMap
      map_wtProj := fun w ↦ by
        change (TensorProduct.rid ℂ X.carrier).toLinearMap ∘ₗ
            tensorWtProj X (unitMod r hr t ht) w =
          X.wtProj w ∘ₗ (TensorProduct.rid ℂ X.carrier).toLinearMap
        rw [tensorWtProj]; dsimp +instances only [unitMod]
        apply TensorProduct.ext'; intro x c
        simp only [Finset.product_singleton, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.coe_sum, Finset.sum_apply, TensorProduct.map_tmul,
          map_sum, TensorProduct.rid_tmul, map_smul]
        by_cases hw : w ∈ X.wtSupp
        · rw [Finset.sum_eq_single (w, (0 : SoEvenWt r))]
          · simp
          · intro p hp hne
            rcases Finset.mem_filter.mp hp with ⟨hmem, hsum⟩
            rcases Finset.mem_map.mp hmem with ⟨y, _, rfl⟩
            simp only [Function.Embedding.sectL_apply, add_zero] at hsum
            exact (hne (Prod.ext hsum rfl)).elim
          · intro h
            exact (h (Finset.mem_filter.mpr
              ⟨Finset.mem_map.mpr ⟨w, hw, rfl⟩, add_zero w⟩)).elim
        · rw [X.wtProj_eq_zero_of_notMem w hw, LinearMap.zero_apply, smul_zero]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          rcases Finset.mem_filter.mp hp with ⟨hmem, hsum⟩
          rcases Finset.mem_map.mp hmem with ⟨y, hy, rfl⟩
          simp only [Function.Embedding.sectL_apply, add_zero] at hsum
          exact (hw (hsum ▸ hy)).elim
      map_opE := fun i ↦ by
        change (TensorProduct.rid ℂ X.carrier).toLinearMap ∘ₗ
            tensorOpE X (unitMod r hr t ht) i =
          X.opE i ∘ₗ (TensorProduct.rid ℂ X.carrier).toLinearMap
        rw [tensorOpE]; dsimp +instances only [unitMod]
        apply TensorProduct.ext'; intro x c; simp
      map_opF := fun i ↦ by
        have hK : (unitMod r hr t ht).opK i = LinearMap.id := by
          ext; simp [opK_def, wtDiag_def, unitMod]; rfl
        change (TensorProduct.rid ℂ X.carrier).toLinearMap ∘ₗ
            tensorOpF X (unitMod r hr t ht) i =
          X.opF i ∘ₗ (TensorProduct.rid ℂ X.carrier).toLinearMap
        rw [tensorOpF, hK]; dsimp +instances only [unitMod]
        apply TensorProduct.ext'; intro x c; simp }
    (TensorProduct.rid ℂ X.carrier).bijective

noncomputable instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (SoEvenMod r hr t ht) where
  tensorObj := tensorMod
  whiskerLeft X _ _ f := tensorModHom (𝟙 X) f
  whiskerRight f Y := tensorModHom f (𝟙 Y)
  tensorHom f g := tensorModHom f g
  tensorUnit := unitMod r hr t ht
  associator := assocIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso

noncomputable instance instMonoidalCategory : MonoidalCategory (SoEvenMod r hr t ht) where
  tensorHom_def f g := by
    apply SoEvenModHom.ext
    change TensorProduct.map f.toLinearMap g.toLinearMap =
      TensorProduct.map LinearMap.id g.toLinearMap ∘ₗ TensorProduct.map f.toLinearMap LinearMap.id
    rw [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
  id_tensorHom_id X Y := by
    apply SoEvenModHom.ext
    change TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier)
      (LinearMap.id : Y.carrier →ₗ[ℂ] Y.carrier) = LinearMap.id
    exact TensorProduct.map_id
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    apply SoEvenModHom.ext
    change TensorProduct.map g₁.toLinearMap g₂.toLinearMap ∘ₗ
        TensorProduct.map f₁.toLinearMap f₂.toLinearMap =
      TensorProduct.map (g₁.toLinearMap ∘ₗ f₁.toLinearMap) (g₂.toLinearMap ∘ₗ f₂.toLinearMap)
    exact (TensorProduct.map_comp _ _ _ _).symm
  whiskerLeft_id X Y := by
    apply SoEvenModHom.ext
    change TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier)
      (LinearMap.id : Y.carrier →ₗ[ℂ] Y.carrier) = LinearMap.id
    exact TensorProduct.map_id
  id_whiskerRight X Y := by
    apply SoEvenModHom.ext
    change TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier)
      (LinearMap.id : Y.carrier →ₗ[ℂ] Y.carrier) = LinearMap.id
    exact TensorProduct.map_id
  associator_naturality f₁ f₂ f₃ := by
    apply SoEvenModHom.ext
    change (TensorProduct.assoc ℂ _ _ _).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.map f₁.toLinearMap f₂.toLinearMap) f₃.toLinearMap =
      TensorProduct.map f₁.toLinearMap (TensorProduct.map f₂.toLinearMap f₃.toLinearMap) ∘ₗ
        (TensorProduct.assoc ℂ _ _ _).toLinearMap
    apply TensorProduct.ext_threefold; intro x y z; simp
  leftUnitor_naturality f := by
    apply SoEvenModHom.ext
    change (TensorProduct.lid ℂ _).toLinearMap ∘ₗ TensorProduct.map LinearMap.id f.toLinearMap =
      f.toLinearMap ∘ₗ (TensorProduct.lid ℂ _).toLinearMap
    apply TensorProduct.ext'; intro c x; simp
  rightUnitor_naturality f := by
    apply SoEvenModHom.ext
    change (TensorProduct.rid ℂ _).toLinearMap ∘ₗ TensorProduct.map f.toLinearMap LinearMap.id =
      f.toLinearMap ∘ₗ (TensorProduct.rid ℂ _).toLinearMap
    apply TensorProduct.ext'; intro x c; simp
  pentagon W X Y Z := by
    apply SoEvenModHom.ext
    change TensorProduct.map LinearMap.id
        (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap ∘ₗ
        (TensorProduct.assoc ℂ W.carrier (X.carrier ⊗[ℂ] Y.carrier) Z.carrier).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.assoc ℂ W.carrier X.carrier Y.carrier).toLinearMap
          LinearMap.id =
      (TensorProduct.assoc ℂ W.carrier X.carrier (Y.carrier ⊗[ℂ] Z.carrier)).toLinearMap ∘ₗ
        (TensorProduct.assoc ℂ (W.carrier ⊗[ℂ] X.carrier) Y.carrier Z.carrier).toLinearMap
    apply TensorProduct.ext'; intro wx yz
    induction wx using TensorProduct.inductionOn with
    | tmul wx₁ wx₂ =>
      induction wx₁ using TensorProduct.inductionOn with
      | tmul w x => simp
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  triangle X Y := by
    apply SoEvenModHom.ext
    change TensorProduct.map LinearMap.id (TensorProduct.lid ℂ Y.carrier).toLinearMap ∘ₗ
        (TensorProduct.assoc ℂ X.carrier ℂ Y.carrier).toLinearMap =
      TensorProduct.map (TensorProduct.rid ℂ X.carrier).toLinearMap LinearMap.id
    apply TensorProduct.ext_threefold; intro x c y; simp [TensorProduct.smul_tmul]

@[simp] lemma tensorHom_toLinearMap {X₁ Y₁ X₂ Y₂ : SoEvenMod r hr t ht}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).toLinearMap = TensorProduct.map f.toLinearMap g.toLinearMap := rfl

@[simp] lemma whiskerLeft_toLinearMap (X : SoEvenMod r hr t ht) {Y Z : SoEvenMod r hr t ht}
    (f : Y ⟶ Z) :
    (X ◁ f).toLinearMap = TensorProduct.map LinearMap.id f.toLinearMap := rfl

@[simp] lemma whiskerRight_toLinearMap {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y)
    (Z : SoEvenMod r hr t ht) :
    (f ▷ Z).toLinearMap = TensorProduct.map f.toLinearMap LinearMap.id := rfl

@[simp] lemma associator_hom_toLinearMap (X Y Z : SoEvenMod r hr t ht) :
    (α_ X Y Z).hom.toLinearMap =
      (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap := rfl

private lemma eq_symm_toLinearMap_of_comp {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (e : M ≃ₗ[ℂ] N) (f : N →ₗ[ℂ] M)
    (h : e.toLinearMap ∘ₗ f = LinearMap.id) : f = e.symm.toLinearMap := by
  calc f = (e.symm.toLinearMap ∘ₗ e.toLinearMap) ∘ₗ f := by
          rw [LinearEquiv.symm_comp, LinearMap.id_comp]
    _ = e.symm.toLinearMap ∘ₗ (e.toLinearMap ∘ₗ f) := LinearMap.comp_assoc _ _ _
    _ = e.symm.toLinearMap := by rw [h, LinearMap.comp_id]

@[simp] lemma associator_inv_toLinearMap (X Y Z : SoEvenMod r hr t ht) :
    (α_ X Y Z).inv.toLinearMap =
      (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).symm.toLinearMap := by
  refine eq_symm_toLinearMap_of_comp (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier) _ ?_
  have h := congrArg SoEvenModHom.toLinearMap (α_ X Y Z).inv_hom_id
  rwa [comp_toLinearMap, id_toLinearMap, associator_hom_toLinearMap] at h

@[simp] lemma leftUnitor_hom_toLinearMap (X : SoEvenMod r hr t ht) :
    (λ_ X).hom.toLinearMap = (TensorProduct.lid ℂ X.carrier).toLinearMap := rfl

@[simp] lemma leftUnitor_inv_toLinearMap (X : SoEvenMod r hr t ht) :
    (λ_ X).inv.toLinearMap = (TensorProduct.lid ℂ X.carrier).symm.toLinearMap := by
  refine eq_symm_toLinearMap_of_comp (TensorProduct.lid ℂ X.carrier) _ ?_
  have h := congrArg SoEvenModHom.toLinearMap (λ_ X).inv_hom_id
  rwa [comp_toLinearMap, id_toLinearMap, leftUnitor_hom_toLinearMap] at h

@[simp] lemma rightUnitor_hom_toLinearMap (X : SoEvenMod r hr t ht) :
    (ρ_ X).hom.toLinearMap = (TensorProduct.rid ℂ X.carrier).toLinearMap := rfl

@[simp] lemma rightUnitor_inv_toLinearMap (X : SoEvenMod r hr t ht) :
    (ρ_ X).inv.toLinearMap = (TensorProduct.rid ℂ X.carrier).symm.toLinearMap := by
  refine eq_symm_toLinearMap_of_comp (TensorProduct.rid ℂ X.carrier) _ ?_
  have h := congrArg SoEvenModHom.toLinearMap (ρ_ X).inv_hom_id
  rwa [comp_toLinearMap, id_toLinearMap, rightUnitor_hom_toLinearMap] at h

noncomputable instance instMonoidalPreadditive : MonoidalPreadditive (SoEvenMod r hr t ht) where
  whiskerLeft_zero := fun {_ _ _} ↦ by
    apply SoEvenModHom.ext
    simp only [whiskerLeft_toLinearMap, zero_toLinearMap]
    exact TensorProduct.map_zero_right _
  zero_whiskerRight := fun {_ _ _} ↦ by
    apply SoEvenModHom.ext
    simp only [whiskerRight_toLinearMap, zero_toLinearMap]
    exact TensorProduct.map_zero_left _
  whiskerLeft_add := fun {_ _ _} _ _ ↦ by
    apply SoEvenModHom.ext
    simp only [whiskerLeft_toLinearMap, add_toLinearMap]
    exact TensorProduct.map_add_right _ _ _
  add_whiskerRight := fun {_ _ _} _ _ ↦ by
    apply SoEvenModHom.ext
    simp only [whiskerRight_toLinearMap, add_toLinearMap]
    exact TensorProduct.map_add_left _ _ _

noncomputable instance instMonoidalLinear : MonoidalLinear ℂ (SoEvenMod r hr t ht) where
  whiskerLeft_smul := by
    intro X Y Z c f
    apply SoEvenModHom.ext
    change TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier) (c • f.toLinearMap) =
      c • TensorProduct.map LinearMap.id f.toLinearMap
    exact TensorProduct.map_smul_right _ _ _
  smul_whiskerRight := by
    intro c X Y f Z
    apply SoEvenModHom.ext
    change TensorProduct.map (c • f.toLinearMap) (LinearMap.id : Z.carrier →ₗ[ℂ] Z.carrier) =
      c • TensorProduct.map f.toLinearMap LinearMap.id
    exact TensorProduct.map_smul_left _ _ _

end SoEvenMod

end CategoryTheory
