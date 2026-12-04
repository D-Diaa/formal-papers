/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.PersistentHomology.StabilityInterop.BarcodeWassersteinHierarchy

import PaperLib.AlgebraicTopology.PersistentHomology.BarcodeDecomposition.Theorem
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# Bauer--Lesnick Algebraic Stability Bridge (`InterleavingPoset` to `BottleneckMatching`)

Proves the Bauer--Lesnick algebraic stability theorem completely under standard Lean axioms,
bridging `InterleavingPoset` functors and $\delta$-interleavings of interval-decomposed persistence
modules over an arbitrary field $K$ to `diagramBottleneckDist` and `IsDiagBottleneckMatched`.

## Main declarations
* `interleaving_bounds_bottleneck_bridge`: if a functor on `InterleavingPoset δ` restricts along
  `embed₀ δ` and `embed₁ δ` to finite direct sums of bounded nonempty order-convex interval
  persistence modules, then their endpoint diagrams satisfy `diagramBottleneckDist ≤ δ` and
  `IsDiagBottleneckMatched`.
* `icoInterleaving_bounds_bottleneck`: half-open interval specialization of Bauer--Lesnick
  algebraic stability.
* `ofReal_bottleneck_le_realInterleavingDist`: extended-real comparison against
  `realInterleavingDist`.
* `algebraic_stability_single_bar_witness`: sharpness witness on $[0, 2)$ and $[1, 3)$ achieving
  equality $d_\infty = 1$ under a $1$-interleaving.
-/

public section

noncomputable section

open CategoryTheory PaperLib.CategoryTheory
open scoped NNReal ENNReal DirectSum

namespace AlgebraicTopology.PersistentHomology.StabilityInterop

/-! ### 1. Bauer--Lesnick Algebraic Stability Theorem via `InterleavingPoset` -/

section AlgebraicStability

universe u v

private def interleavingCongrIso {C : Type*} [Category* C] {F F' G G' : Preorder.Diagram ℝ C}
    {δ : ℝ} {hδ : 0 ≤ δ} (e₁ : F ≅ F') (e₂ : G ≅ G') (d : Interleaving F G hδ) :
    Interleaving F' G' hδ where
  φ t := e₁.inv.app t ≫ d.φ t ≫ e₂.hom.app (t + δ)
  ψ t := e₂.inv.app t ≫ d.ψ t ≫ e₁.hom.app (t + δ)
  naturality_φ h := by rw [e₁.inv.naturality_assoc, d.naturality_φ_assoc h, e₂.hom.naturality]; simp
  naturality_ψ h := by rw [e₂.inv.naturality_assoc, d.naturality_ψ_assoc h, e₁.hom.naturality]; simp
  φ_ψ t := by
    simp only [Category.assoc]; rw [← Category.assoc (e₂.hom.app _), Iso.hom_inv_id_app,
      Category.id_comp, ← Category.assoc (d.φ t), d.φ_ψ t, e₁.hom.naturality,
      Iso.inv_hom_id_app_assoc]
  ψ_φ t := by
    simp only [Category.assoc]; rw [← Category.assoc (e₁.hom.app _), Iso.hom_inv_id_app,
      Category.id_comp, ← Category.assoc (d.ψ t), d.ψ_φ t, e₂.hom.naturality,
      Iso.inv_hom_id_app_assoc]

private lemma proj_ι_apply_self {K : Type u} [Field K] {κ : Type v}
    (F : κ → Preorder.Diagram ℝ (ModuleCat.{max u v} K)) (j : κ) (t : ℝ) (x : (F j).obj t) :
    ((Preorder.directSumDiagram.proj F j).app t).hom
      (((Preorder.directSumDiagram.ι F j).app t).hom x) = x := by
  have h := congrArg (fun φ : F j ⟶ F j ↦ (φ.app t).hom x)
    (Preorder.directSumDiagram.ι_proj_self F j)
  dsimp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app,
    ModuleCat.hom_id, LinearMap.id_apply] at h; exact h

private lemma proj_ι_apply_of_ne {K : Type u} [Field K] {κ : Type v}
    (F : κ → Preorder.Diagram ℝ (ModuleCat.{max u v} K)) {i j : κ} (hij : i ≠ j) (t : ℝ)
    (x : (F i).obj t) :
    ((Preorder.directSumDiagram.proj F j).app t).hom
      (((Preorder.directSumDiagram.ι F i).app t).hom x) = 0 := by
  have h := congrArg (fun φ : F i ⟶ F j ↦ (φ.app t).hom x)
    (Preorder.directSumDiagram.ι_proj_of_ne F hij)
  dsimp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.app_zero,
    ModuleCat.hom_zero, LinearMap.zero_apply] at h; exact h

private lemma directSum_obj_ext {K : Type u} [Field K] {κ : Type v}
    (F : κ → Preorder.Diagram ℝ (ModuleCat.{max u v} K)) {t : ℝ}
    {x y : (Preorder.directSumDiagram F).obj t}
    (h : ∀ r : κ, ((Preorder.directSumDiagram.proj F r).app t).hom x =
      ((Preorder.directSumDiagram.proj F r).app t).hom y) : x = y :=
  DirectSum.ext_component K h

private def icoSub (K : Type u) [Field K] {n : ℕ} (B : Fin n → ℝ × ℝ) (t : ℝ) :
    Submodule K (Fin n → K) where
  carrier := {x | ∀ i, t ∉ Set.Ico (B i).1 (B i).2 → x i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

private def finIcoMap (K : Type u) [Field K] {n : ℕ} (B : Fin n → ℝ × ℝ) (s t : ℝ) :
    ↥(icoSub K B s) →ₗ[K] ↥(icoSub K B t) where
  toFun x := ⟨fun i ↦ @ite _ (t ∈ Set.Ico (B i).1 (B i).2) (Classical.propDecidable _) (x.1 i) 0,
    fun i ht ↦ by dsimp; split_ifs; rfl⟩
  map_add' x y := Subtype.ext <| funext fun i ↦ by
    simp only [Submodule.coe_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := Subtype.ext <| funext fun i ↦ by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply]; split_ifs <;> simp

private lemma finIcoMap_val (K : Type u) [Field K] {n : ℕ} (B : Fin n → ℝ × ℝ) (s t : ℝ)
    (x : ↥(icoSub K B s)) (i : Fin n) [Decidable (t ∈ Set.Ico (B i).1 (B i).2)] :
    (finIcoMap K B s t x : Fin n → K) i =
      if t ∈ Set.Ico (B i).1 (B i).2 then (x : Fin n → K) i else 0 := by
  dsimp [finIcoMap]; congr!

private def finIcoDiagram (K : Type u) [Field K] {n : ℕ} (B : Fin n → ℝ × ℝ) :
    Preorder.Diagram ℝ (ModuleCat.{u} K) where
  obj t := ModuleCat.of K ↥(icoSub K B t)
  map {s t} _ := ModuleCat.ofHom (finIcoMap K B s t)
  map_id t := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| funext fun i ↦ by
    classical
    change (finIcoMap K B t t x : Fin n → K) i = (x : Fin n → K) i
    rw [finIcoMap_val]; split_ifs with ht <;> [rfl; exact (x.2 i ht).symm]
  map_comp {r s t} f g := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <|
      funext fun i ↦ by
    classical
    change (finIcoMap K B r t x : Fin n → K) i =
      (finIcoMap K B s t (finIcoMap K B r s x) : Fin n → K) i
    rw [finIcoMap_val, finIcoMap_val, finIcoMap_val]
    split_ifs with ht hs
    · rfl
    · exact x.2 i fun hr ↦ hs ⟨hr.1.trans f.le, lt_of_le_of_lt g.le ht.2⟩
    · rfl

@[simp] private lemma finIcoDiagram_map_hom (K : Type u) [Field K] {n : ℕ} (B : Fin n → ℝ × ℝ)
    {s t : ℝ} (f : s ⟶ t) : ((finIcoDiagram K B).map f).hom = finIcoMap K B s t := rfl

private instance instPFD_finIcoDiagram {K : Type u} [Field K] {n : ℕ} (B : Fin n → ℝ × ℝ) :
    Preorder.IsPointwiseFiniteDimensional (finIcoDiagram K B) :=
  ⟨fun t ↦ by change Module.Finite K ↥(icoSub K B t); infer_instance⟩

private def shiftFinIcoDiagramIso (K : Type u) [Field K] {n : ℕ} (B : Fin n → ℝ × ℝ) (δ : ℝ) :
    (Preorder.shiftDiagramFunctor δ).obj (finIcoDiagram K B) ≅
      finIcoDiagram K (fun j ↦ ((B j).1 - δ, (B j).2 - δ)) :=
  have hmem (t : ℝ) (j : Fin n) :
      t + δ ∈ Set.Ico (B j).1 (B j).2 ↔ t ∈ Set.Ico ((B j).1 - δ) ((B j).2 - δ) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  NatIso.ofComponents
    (fun t ↦ LinearEquiv.toModuleIso
      { toFun := fun x ↦ ⟨x.1, fun j hj ↦ x.2 j (mt (hmem t j).mp hj)⟩
        invFun := fun y ↦ ⟨y.1, fun j hj ↦ y.2 j (mt (hmem t j).mpr hj)⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })
    fun {s t} _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun (x : ↥(icoSub K B (s + δ))) ↦
      Subtype.ext <| funext fun j ↦ by
        classical
        change (finIcoMap K B (s + δ) (t + δ) x : Fin n → K) j =
          (finIcoMap K _ s t ⟨x.1, _⟩ : Fin n → K) j
        rw [finIcoMap_val, finIcoMap_val]; simp only [hmem]

private def imDiagram {K : Type u} [Field K]
    {A B : Preorder.Diagram ℝ (ModuleCat.{u} K)} (f : A ⟶ B) :
    Preorder.Diagram ℝ (ModuleCat.{u} K) where
  obj t := ModuleCat.of K ↥(LinearMap.range (f.app t).hom)
  map {_ _} h := ModuleCat.ofHom <| LinearMap.codRestrict (LinearMap.range (f.app _).hom)
    ((B.map h).hom.comp (LinearMap.range (f.app _).hom).subtype) fun y ↦ by
      obtain ⟨x, hx⟩ := y.2; have hn := congrArg (fun m ↦ m.hom x) (f.naturality h)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
      exact ⟨(A.map h).hom x, hn.trans (congrArg _ hx)⟩
  map_id _ := by apply ModuleCat.hom_ext; ext ⟨y, _⟩; simp
  map_comp _ _ := by apply ModuleCat.hom_ext; ext ⟨y, _⟩; simp

private def imDiagramQuot {K : Type u} [Field K]
    {A B : Preorder.Diagram ℝ (ModuleCat.{u} K)} (f : A ⟶ B) : A ⟶ imDiagram f where
  app t := ModuleCat.ofHom (f.app t).hom.rangeRestrict
  naturality {_ _} h := by
    apply ModuleCat.hom_ext; ext x; exact Subtype.ext (congrArg (fun m ↦ m.hom x) (f.naturality h))

private def imDiagramIncl {K : Type u} [Field K]
    {A B : Preorder.Diagram ℝ (ModuleCat.{u} K)} (f : A ⟶ B) : imDiagram f ⟶ B where
  app t := ModuleCat.ofHom (LinearMap.range (f.app t).hom).subtype
  naturality _ _ _ := rfl

private instance instPFD_imDiagram {K : Type u} [Field K]
    {A B : Preorder.Diagram ℝ (ModuleCat.{u} K)} [Preorder.IsPointwiseFiniteDimensional A]
    (f : A ⟶ B) : Preorder.IsPointwiseFiniteDimensional (imDiagram f) :=
  ⟨fun t ↦ Module.Finite.range (f.app t).hom⟩

private lemma surjective_finIco_map_of_no_birth (K : Type u) [Field K] {n : ℕ}
    (B : Fin n → ℝ × ℝ) {s t : ℝ} (hst : s ≤ t)
    (hno : ∀ i : Fin n, ¬ (s < (B i).1 ∧ (B i).1 ≤ t)) :
    Function.Surjective (((finIcoDiagram K B).map (homOfLE hst)).hom) :=
    fun (y : ↥(icoSub K B t)) ↦ by
  classical
  have hmem (i : Fin n) (hs : s ∉ Set.Ico (B i).1 (B i).2) : y.1 i = 0 := y.2 i fun ht ↦
    hs ⟨by by_contra hlt; exact hno i ⟨lt_of_not_ge hlt, ht.1⟩, lt_of_le_of_lt hst ht.2⟩
  refine ⟨(⟨y.1, hmem⟩ : ↥(icoSub K B s)), Subtype.ext <| funext fun i ↦ ?_⟩
  change (finIcoMap K B s t ⟨y.1, hmem⟩ : Fin n → K) i = y.1 i
  rw [finIcoMap_val]; split_ifs with ht <;> [rfl; exact (y.2 i ht).symm]

private lemma injective_finIco_map_of_no_death (K : Type u) [Field K] {n : ℕ}
    (B : Fin n → ℝ × ℝ) {s u : ℝ} (hsu : s ≤ u)
    (hno : ∀ j : Fin n, ¬ (s < (B j).2 ∧ (B j).2 ≤ u)) :
    Function.Injective (((finIcoDiagram K B).map (homOfLE hsu)).hom) :=
    fun (x₁ : ↥(icoSub K B s)) (x₂ : ↥(icoSub K B s)) heq ↦ by
  classical
  refine Subtype.ext <| funext fun j ↦ ?_
  by_cases hs : s ∈ Set.Ico (B j).1 (B j).2
  · have hu : u ∈ Set.Ico (B j).1 (B j).2 :=
      ⟨hs.1.trans hsu, by by_contra hle; exact hno j ⟨hs.2, le_of_not_gt hle⟩⟩
    have hj : (finIcoMap K B s u x₁ : Fin n → K) j = (finIcoMap K B s u x₂ : Fin n → K) j :=
      congrFun (congrArg Subtype.val heq) j
    rwa [finIcoMap_val, finIcoMap_val, ite_eq_left hu, ite_eq_left hu] at hj
  · rw [x₁.2 j hs, x₂.2 j hs]

private lemma exists_pos_disjoint_Ioc (S : Finset ℝ) (x : ℝ) :
    ∃ δ > 0, ∀ b ∈ S, ¬ (x < b ∧ b ≤ x + δ) := by
  let F := S.filter (x < ·)
  by_cases hF : F.Nonempty
  · have hlt : x < F.inf' hF (fun y ↦ y) :=
      (Finset.lt_inf'_iff hF).mpr fun _ hv ↦ (Finset.mem_filter.mp hv).2
    exact ⟨(F.inf' hF (fun y ↦ y) - x) / 2, by linarith, fun b hb ⟨h1, h2⟩ ↦ by
      linarith [Finset.inf'_le (fun y : ℝ ↦ y) (Finset.mem_filter.mpr ⟨hb, h1⟩)]⟩
  · exact ⟨1, zero_lt_one, fun b hb ⟨h1, _⟩ ↦ hF ⟨b, Finset.mem_filter.mpr ⟨hb, h1⟩⟩⟩

private lemma finite_mem_of_iso_directSum_type0 {K : Type u} [Field K] {κ : Type}
    (M : Preorder.Diagram ℝ (ModuleCat.{u} K)) [Preorder.IsPointwiseFiniteDimensional M]
    (J : κ → Set ℝ) [∀ r, (J r).OrdConnected]
    (eM : M ≅ Preorder.directSumDiagram fun r : κ ↦ intervalModule K (J r)) (t : ℝ) :
    {r : κ | t ∈ J r}.Finite := by
  classical
  let FJ : κ → Preorder.Diagram ℝ (ModuleCat.{u} K) := fun r ↦ intervalModule K (J r)
  have hfin : Module.Finite K ((Preorder.directSumDiagram FJ).obj t) :=
    Module.Finite.equiv (eM.app t).toLinearEquiv
  let b : {r : κ // t ∈ J r} → (Preorder.directSumDiagram FJ).obj t := fun r ↦
    ((Preorder.directSumDiagram.ι FJ r.1).app t).hom
      ((intervalModuleObjLinearEquiv (P := ℝ) K r.2).symm 1)
  have hb : LinearIndependent K b := linearIndependent_iff'.mpr fun s g hsum j hj ↦ by
    have hcomp := congrArg (((Preorder.directSumDiagram.proj FJ j.1).app t).hom) hsum
    rw [map_sum, map_zero, Finset.sum_eq_single j] at hcomp
    · rw [map_smul, proj_ι_apply_self] at hcomp
      simpa [map_smul, map_zero] using
        congrArg (intervalModuleObjLinearEquiv (P := ℝ) K j.2) hcomp
    · intro i _ hij
      rw [map_smul, proj_ι_apply_of_ne FJ (fun h ↦ hij (Subtype.ext h)), smul_zero]
    · exact fun hjn ↦ (hjn hj).elim
  by_contra hinf
  exact @Module.Finite.not_linearIndependent_of_infinite K _ _ _ _ hfin _ {r : κ // t ∈ J r}
    (Set.Infinite.to_subtype hinf) b hb

private def uliftDirectSumIso {K : Type u} [Field K] {κ : Type}
    (F : κ → Preorder.Diagram ℝ (ModuleCat.{u} K)) :
    Preorder.directSumDiagram F ≅
      Preorder.directSumDiagram (fun s : ULift.{u} κ ↦ F s.down) where
  hom := Preorder.directSumDiagram.desc F fun r ↦
    Preorder.directSumDiagram.ι (fun s : ULift.{u} κ ↦ F s.down) ⟨r⟩
  inv := Preorder.directSumDiagram.desc (fun s : ULift.{u} κ ↦ F s.down) fun s ↦
    Preorder.directSumDiagram.ι F s.down
  hom_inv_id := Preorder.directSumDiagram.hom_ext F fun r ↦ by
    rw [← Category.assoc, Preorder.directSumDiagram.ι_desc,
      Preorder.directSumDiagram.ι_desc, Category.comp_id]
  inv_hom_id := Preorder.directSumDiagram.hom_ext _ fun s ↦ by
    rw [← Category.assoc, Preorder.directSumDiagram.ι_desc,
      Preorder.directSumDiagram.ι_desc, Category.comp_id]

private def directSumToFinIcoIso {K : Type u} [Field K] {κ : Type u}
    (J : κ → Set ℝ) [∀ r, (J r).OrdConnected] {m : ℕ} (eqv : Fin m ≃ κ)
    (U : Fin m → ℝ × ℝ) (hJU : ∀ s : Fin m, J (eqv s) = Set.Ico (U s).1 (U s).2) :
    Preorder.directSumDiagram (fun r : κ ↦ intervalModule K (J r)) ≅ finIcoDiagram K U := by
  classical
  let FJ : κ → Preorder.Diagram ℝ (ModuleCat.{u} K) := fun r ↦ intervalModule K (J r)
  have hmem (t : ℝ) (s : Fin m) : t ∈ Set.Ico (U s).1 (U s).2 ↔ t ∈ J (eqv s) := by rw [hJU s]
  let fwdRaw (t : ℝ) : (Preorder.directSumDiagram FJ).obj t →ₗ[K] (Fin m → K) :=
    LinearMap.pi fun s : Fin m ↦ if ht : t ∈ J (eqv s) then
      (intervalModuleObjLinearEquiv K ht).toLinearMap.comp
        (((Preorder.directSumDiagram.proj FJ (eqv s)).app t).hom) else 0
  let fwdLin (t : ℝ) : (Preorder.directSumDiagram FJ).obj t →ₗ[K] ↥(icoSub K U t) :=
    (fwdRaw t).codRestrict (icoSub K U t) fun x s hns ↦ by
      simp only [fwdRaw, LinearMap.pi_apply]; rw [dite_eq_right (mt (hmem t s).mpr hns)]; rfl
  have hfwd (t : ℝ) (x : (Preorder.directSumDiagram FJ).obj t) (s : Fin m) :
      (fwdLin t x : Fin m → K) s = if ht : t ∈ J (eqv s) then
        intervalModuleObjLinearEquiv K ht
          (((Preorder.directSumDiagram.proj FJ (eqv s)).app t).hom x) else 0 := by
    change (if ht : t ∈ J (eqv s) then _ else (0 : _ →ₗ[K] K)) x = _; split_ifs <;> rfl
  let invTermLin (t : ℝ) (s : Fin m) : ↥(icoSub K U t) →ₗ[K] (Preorder.directSumDiagram FJ).obj t :=
    if ht : t ∈ J (eqv s) then
      (((Preorder.directSumDiagram.ι FJ (eqv s)).app t).hom).comp
        (((intervalModuleObjLinearEquiv K ht).symm.toLinearMap).comp
          ((LinearMap.proj s).comp (icoSub K U t).subtype)) else 0
  let invLin (t : ℝ) : ↥(icoSub K U t) →ₗ[K] (Preorder.directSumDiagram FJ).obj t :=
    ∑ s : Fin m, invTermLin t s
  have hinv (t : ℝ) (g : ↥(icoSub K U t)) : invLin t g = ∑ s : Fin m,
      if ht : t ∈ J (eqv s) then ((Preorder.directSumDiagram.ι FJ (eqv s)).app t).hom
        ((intervalModuleObjLinearEquiv K ht).symm (g.1 s)) else 0 := by
    simp only [invLin, LinearMap.sum_apply, invTermLin]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> rfl
  refine NatIso.ofComponents (fun t ↦
    { hom := ModuleCat.ofHom (fwdLin t)
      inv := ModuleCat.ofHom (invLin t)
      hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ directSum_obj_ext FJ fun r ↦ by
        obtain ⟨s₀, rfl⟩ := eqv.surjective r
        change ((Preorder.directSumDiagram.proj FJ (eqv s₀)).app t).hom (invLin t (fwdLin t x)) =
          ((Preorder.directSumDiagram.proj FJ (eqv s₀)).app t).hom x
        rw [hinv, map_sum]
        by_cases ht : t ∈ J (eqv s₀)
        · rw [Finset.sum_eq_single s₀]
          · rw [dite_eq_left ht, proj_ι_apply_self, hfwd, dite_eq_left ht,
              LinearEquiv.symm_apply_apply]
          · intro s _ hss₀; split_ifs with hts
            · exact proj_ι_apply_of_ne FJ (eqv.injective.ne hss₀) t _
            · exact map_zero _
          · exact fun h ↦ (h (Finset.mem_univ s₀)).elim
        · exact (subsingleton_intervalModule_obj_of_notMem K ht).elim _ _
      inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun (g : ↥(icoSub K U t)) ↦
        Subtype.ext <| funext fun s ↦ by
          change (fwdLin t (invLin t g) : Fin m → K) s = g.1 s
          rw [hfwd]
          by_cases ht : t ∈ J (eqv s)
          · rw [dite_eq_left ht, hinv, map_sum, Finset.sum_eq_single s]
            · rw [dite_eq_left ht, proj_ι_apply_self, LinearEquiv.apply_symm_apply]
            · intro s' _ hs'; split_ifs with hts'
              · exact proj_ι_apply_of_ne FJ (eqv.injective.ne hs') t _
              · exact map_zero _
            · exact fun h ↦ (h (Finset.mem_univ s)).elim
          · rw [dite_eq_right ht]; exact (g.2 s (mt (hmem t s).mp ht)).symm })
    fun {s t} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| funext fun r ↦ by
      change (fwdLin t (((Preorder.directSumDiagram FJ).map f).hom x) : Fin m → K) r =
        (finIcoMap K U s t (fwdLin s x) : Fin m → K) r
      rw [hfwd, finIcoMap_val, hfwd]; simp only [hmem t r]
      by_cases ht : t ∈ J (eqv r)
      · rw [dite_eq_left ht, ite_eq_left ht]
        have hp := congrArg (fun φ ↦ φ.hom x)
          ((Preorder.directSumDiagram.proj FJ (eqv r)).naturality f)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hp; rw [hp]
        by_cases hs : s ∈ J (eqv r)
        · rw [dite_eq_left hs]; exact intervalModuleObjLinearEquiv_map_apply K f hs ht _
        · rw [dite_eq_right hs, intervalModule_map_eq_zero_of_notMem_left K f hs,
            ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
      · rw [dite_eq_right ht, ite_eq_right ht]

private theorem exists_finIcoDecomposition_of_epi_mono {K : Type u} [Field K] {n₁ n₂ : ℕ}
    {B₁ : Fin n₁ → ℝ × ℝ} {B₂ : Fin n₂ → ℝ × ℝ}
    {M : Preorder.Diagram ℝ (ModuleCat.{u} K)} [Preorder.IsPointwiseFiniteDimensional M]
    (q : finIcoDiagram K B₁ ⟶ M) (hq : ∀ t, Function.Surjective (q.app t).hom)
    (ι : M ⟶ finIcoDiagram K B₂) (hι : ∀ t, Function.Injective (ι.app t).hom) :
    ∃ (m : ℕ) (U : Fin m → ℝ × ℝ), (∀ r : Fin m, (U r).1 < (U r).2) ∧
      Nonempty (M ≅ finIcoDiagram K U) := by
  classical
  obtain ⟨κ, J, hJ, ⟨eM⟩⟩ := Preorder.exists_iso_directSum_intervalModule_real M
  let _ : ∀ r : κ, (J r).OrdConnected := fun r ↦ (hJ r).2
  let FJ : κ → Preorder.Diagram ℝ (ModuleCat.{u} K) := fun e ↦ intervalModule K (J e)
  let D := Preorder.directSumDiagram FJ
  let unitD (r : κ) {t : ℝ} (ht : t ∈ J r) : D.obj t :=
    ((Preorder.directSumDiagram.ι FJ r).app t).hom
      ((intervalModuleObjLinearEquiv K ht).symm (1 : K))
  have hntM_of_mem : ∀ (r : κ) {t : ℝ}, t ∈ J r → Nontrivial (M.obj t) := fun r {t} ht ↦ by
    refine ⟨⟨0, (eM.inv.app t).hom (unitD r ht), fun h0 ↦ zero_ne_one (α := K) ?_⟩⟩
    have hz := (eM.symm.app t).toLinearEquiv.injective (h0.symm.trans (map_zero _).symm)
    have hp := congrArg (((Preorder.directSumDiagram.proj FJ r).app t).hom) hz
    rw [proj_ι_apply_self, map_zero] at hp
    have h01 := congrArg (intervalModuleObjLinearEquiv K ht) hp.symm
    rwa [map_zero, LinearEquiv.apply_symm_apply] at h01
  let amin : ℝ := -∑ i : Fin n₁, |(B₁ i).1|; let dmax : ℝ := (∑ j : Fin n₂, |(B₂ j).2|) + 1
  have hmem_bounds : ∀ (r : κ) {t : ℝ}, t ∈ J r → amin ≤ t ∧ t < dmax := fun r {t} ht ↦ by
    have hntM := hntM_of_mem r ht; refine ⟨?_, ?_⟩
    · by_contra hlt
      have hsub : Subsingleton ((finIcoDiagram K B₁).obj t) := ⟨fun (x : ↥(icoSub K B₁ t))
        (y : ↥(icoSub K B₁ t)) ↦ Subtype.ext <| funext fun i ↦ by
          have hn : t ∉ Set.Ico (B₁ i).1 (B₁ i).2 := fun hi ↦ by
            linarith [Finset.single_le_sum (f := fun i' : Fin n₁ ↦ |(B₁ i').1|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i), neg_abs_le (B₁ i).1, hi.1]
          rw [x.2 i hn, y.2 i hn]⟩
      exact not_subsingleton_iff_nontrivial.mpr hntM (Function.Surjective.subsingleton (hq t))
    · by_contra hge
      have hsub : Subsingleton ((finIcoDiagram K B₂).obj t) := ⟨fun (x : ↥(icoSub K B₂ t))
        (y : ↥(icoSub K B₂ t)) ↦ Subtype.ext <| funext fun j ↦ by
          have hn : t ∉ Set.Ico (B₂ j).1 (B₂ j).2 := fun hj ↦ by
            linarith [Finset.single_le_sum (f := fun j' : Fin n₂ ↦ |(B₂ j').2|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j), le_abs_self (B₂ j).2, hj.2]
          rw [x.2 j hn, y.2 j hn]⟩
      exact not_subsingleton_iff_nontrivial.mpr hntM (Function.Injective.subsingleton (hι t))
  have hbddL : ∀ r : κ, BddBelow (J r) := fun r ↦ ⟨amin, fun _ ht ↦ (hmem_bounds r ht).1⟩
  have hbddU : ∀ r : κ, BddAbove (J r) := fun r ↦ ⟨dmax, fun _ ht ↦ (hmem_bounds r ht).2.le⟩
  have hsurj_mem : ∀ (r : κ) {s t : ℝ} (hst : s ≤ t),
      (∀ i : Fin n₁, ¬ (s < (B₁ i).1 ∧ (B₁ i).1 ≤ t)) → t ∈ J r → s ∈ J r := by
    intro r s t hst hno ht; by_contra hs
    have hMsurj : Function.Surjective ((M.map (homOfLE hst)).hom) := fun y ↦ by
      obtain ⟨u, rfl⟩ := hq t y
      obtain ⟨x, hx⟩ := surjective_finIco_map_of_no_birth K B₁ hst hno u
      have hn := congrArg (fun φ ↦ φ.hom x) (q.naturality (homOfLE hst))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
      exact ⟨(q.app s).hom x, hn.symm.trans (congrArg _ hx)⟩
    obtain ⟨m₀, hm₀⟩ := hMsurj ((eM.inv.app t).hom (unitD r ht))
    have hnat := congrArg (fun φ ↦ ((Preorder.directSumDiagram.proj FJ r).app t).hom (φ.hom m₀))
      (eM.hom.naturality (homOfLE hst))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    have hid : (eM.hom.app t).hom ((eM.inv.app t).hom (unitD r ht)) = unitD r ht :=
      congrArg (fun φ : D ⟶ D ↦ (φ.app t).hom (unitD r ht)) eM.inv_hom_id
    have hL : ((Preorder.directSumDiagram.proj FJ r).app t).hom
        (((D.map (homOfLE hst)).hom) ((eM.hom.app s).hom m₀)) = 0 := by
      have hp := congrArg (fun φ ↦ φ.hom ((eM.hom.app s).hom m₀))
        ((Preorder.directSumDiagram.proj FJ r).naturality (homOfLE hst))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hp
      rw [hp, intervalModule_map_eq_zero_of_notMem_left K (homOfLE hst) hs,
        ModuleCat.hom_zero, LinearMap.zero_apply]
    rw [hm₀, hid, proj_ι_apply_self, hL] at hnat
    have h01 := congrArg (intervalModuleObjLinearEquiv K ht) hnat
    rw [LinearEquiv.apply_symm_apply, map_zero] at h01; exact one_ne_zero (α := K) h01
  have hinj_mem : ∀ (r : κ) {s u : ℝ} (hsu : s ≤ u),
      (∀ j : Fin n₂, ¬ (s < (B₂ j).2 ∧ (B₂ j).2 ≤ u)) → s ∈ J r → u ∈ J r := by
    intro r s u hsu hno hs; by_contra hu
    have hMinj : Function.Injective ((M.map (homOfLE hsu)).hom) := fun x₁ x₂ heq ↦ by
      apply hι s; apply injective_finIco_map_of_no_death K B₂ hsu hno
      have h1 := congrArg (fun φ ↦ φ.hom x₁) (ι.naturality (homOfLE hsu))
      have h2 := congrArg (fun φ ↦ φ.hom x₂) (ι.naturality (homOfLE hsu))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2; rw [← h1, ← h2, heq]
    have hz_map : ((M.map (homOfLE hsu)).hom) ((eM.inv.app s).hom (unitD r hs)) = 0 := by
      apply (eM.app u).toLinearEquiv.injective; rw [map_zero]
      have hnat := congrArg (fun φ ↦ φ.hom ((eM.inv.app s).hom (unitD r hs)))
        (eM.hom.naturality (homOfLE hsu))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
      have hid : (eM.hom.app s).hom ((eM.inv.app s).hom (unitD r hs)) = unitD r hs :=
        congrArg (fun φ : D ⟶ D ↦ (φ.app s).hom (unitD r hs)) eM.inv_hom_id
      change (eM.hom.app u).hom (((M.map (homOfLE hsu)).hom)
        ((eM.inv.app s).hom (unitD r hs))) = 0
      rw [hnat, hid]
      have h0 : ((Preorder.directSumDiagram.ι FJ r).app s ≫ D.map (homOfLE hsu)) = 0 := by
        rw [← (Preorder.directSumDiagram.ι FJ r).naturality,
          intervalModule_map_eq_zero_of_notMem_right K (homOfLE hsu) hu, Limits.zero_comp]
      exact congrArg (fun φ ↦ φ.hom ((intervalModuleObjLinearEquiv K hs).symm (1 : K))) h0
    have hz0 : unitD r hs = 0 := (eM.symm.app s).toLinearEquiv.injective
      ((hMinj (hz_map.trans (map_zero _).symm)).trans (map_zero _).symm)
    have hproj := congrArg (((Preorder.directSumDiagram.proj FJ r).app s).hom) hz0
    rw [proj_ι_apply_self, map_zero] at hproj
    have h10 := congrArg (intervalModuleObjLinearEquiv K hs) hproj
    rw [LinearEquiv.apply_symm_apply, map_zero] at h10; exact one_ne_zero (α := K) h10
  have hu_mem : ∀ r : κ, sInf (J r) ∈ J r := fun r ↦ by
    obtain ⟨δ, hδ, hdisj⟩ := exists_pos_disjoint_Ioc
      (Finset.univ.image fun i : Fin n₁ ↦ (B₁ i).1) (sInf (J r))
    obtain ⟨w, hwJ, hw_lt⟩ := exists_lt_of_csInf_lt (hJ r).1 (lt_add_of_pos_right (sInf (J r)) hδ)
    exact hsurj_mem r (csInf_le (hbddL r) hwJ) (fun i ⟨h1, h2⟩ ↦
      hdisj (B₁ i).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i)) ⟨h1, h2.trans hw_lt.le⟩) hwJ
  have hu_eq_birth : ∀ r : κ, ∃ i : Fin n₁, sInf (J r) = (B₁ i).1 := fun r ↦ by
    by_contra hall; push Not at hall
    obtain ⟨δ, hδ, hdisj⟩ := exists_pos_disjoint_Ioc
      (Finset.univ.image fun i : Fin n₁ ↦ -(B₁ i).1) (-sInf (J r))
    have hsJ : sInf (J r) - δ ∈ J r := hsurj_mem r (by linarith) (fun i ⟨h1, h2⟩ ↦ by
      have hlt : (B₁ i).1 < sInf (J r) := lt_of_le_of_ne h2 (hall i).symm
      exact hdisj (-(B₁ i).1) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        ⟨by linarith, by linarith⟩) (hu_mem r)
    linarith [csInf_le (hbddL r) hsJ]
  have hv_notMem : ∀ r : κ, sSup (J r) ∉ J r := fun r hvr ↦ by
    obtain ⟨δ, hδ, hdisj⟩ := exists_pos_disjoint_Ioc
      (Finset.univ.image fun j : Fin n₂ ↦ (B₂ j).2) (sSup (J r))
    have huJ : sSup (J r) + δ ∈ J r := hinj_mem r (by linarith) (fun j ⟨h1, h2⟩ ↦
      hdisj (B₂ j).2 (Finset.mem_image_of_mem _ (Finset.mem_univ j)) ⟨h1, h2⟩) hvr
    linarith [le_csSup (hbddU r) huJ]
  have hJ_eq : ∀ r : κ, J r = Set.Ico (sInf (J r)) (sSup (J r)) ∧ sInf (J r) < sSup (J r) :=
    fun r ↦ ⟨Set.ext fun x ↦ ⟨fun hx ↦ ⟨csInf_le (hbddL r) hx,
          lt_of_le_of_ne (le_csSup (hbddU r) hx) fun heq ↦ hv_notMem r (heq ▸ hx)⟩,
        fun ⟨hx1, hx2⟩ ↦ by
          obtain ⟨y, hyJ, hxy⟩ := exists_lt_of_lt_csSup (hJ r).1 hx2
          exact (hJ r).2.out (hu_mem r) hyJ ⟨hx1, hxy.le⟩⟩,
      lt_of_le_of_ne ((csInf_le (hbddL r) (hu_mem r)).trans (le_csSup (hbddU r) (hu_mem r)))
        fun heq ↦ hv_notMem r (heq ▸ hu_mem r)⟩
  have hfin_univ : (Set.univ : Set κ).Finite :=
    Set.Finite.subset (Set.finite_iUnion fun i : Fin n₁ ↦
      finite_mem_of_iso_directSum_type0 M J eM (B₁ i).1) fun r _ ↦ by
        obtain ⟨i, hi⟩ := hu_eq_birth r; exact Set.mem_iUnion.mpr ⟨i, hi ▸ hu_mem r⟩
  let _ : Fintype ↥(Set.univ : Set κ) := hfin_univ.fintype
  let _ : Fintype κ := Fintype.ofEquiv _ (Equiv.Set.univ κ)
  let eqv : Fin (Fintype.card (ULift.{u} κ)) ≃ ULift.{u} κ :=
    (Fintype.equivFin (ULift.{u} κ)).symm
  let U : Fin (Fintype.card (ULift.{u} κ)) → ℝ × ℝ := fun s ↦
    (sInf (J (eqv s).down), sSup (J (eqv s).down))
  exact ⟨_, U, fun s ↦ (hJ_eq (eqv s).down).2,
    ⟨eM ≪≫ uliftDirectSumIso FJ ≪≫
      directSumToFinIcoIso (fun s : ULift.{u} κ ↦ J s.down) eqv U
        fun s ↦ (hJ_eq (eqv s).down).1⟩⟩

private def finIcoValLin (K : Type u) [Field K] {n : ℕ} (B : Fin n → ℝ × ℝ) (t : ℝ) :
    ((finIcoDiagram K B).obj t) →ₗ[K] (Fin n → K) where
  toFun (x : ↥(icoSub K B t)) := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finrank_icoSubquot_eq_card {K : Type u} [Field K] {n : ℕ}
    {B : Fin n → ℝ × ℝ} {t : ℝ} (N D : Submodule K ((finIcoDiagram K B).obj t))
    (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ i : Fin n, P i → t ∈ Set.Ico (B i).1 (B i).2)
    (hN : ∀ x : (finIcoDiagram K B).obj t, x ∈ N ↔ ∀ i : Fin n, finIcoValLin K B t x i ≠ 0 → P i)
    (hD : ∀ x : ↥N, x.1 ∈ D ↔ ∀ i : Fin n, finIcoValLin K B t x.1 i ≠ 0 → Q i) :
    Module.finrank K (↥N ⧸ D.comap N.subtype) =
      (Finset.univ.filter fun i : Fin n ↦ P i ∧ ¬ Q i).card := by
  let Rset := {i : Fin n // P i ∧ ¬ Q i}
  let proj : ↥N →ₗ[K] (Rset → K) :=
    LinearMap.pi fun r : Rset ↦ (LinearMap.proj r.1).comp ((finIcoValLin K B t).comp N.subtype)
  have hsurj : Function.Surjective proj := fun f ↦ by
    let g : Fin n → K := fun i ↦ if h : P i ∧ ¬ Q i then f ⟨i, h⟩ else 0
    have hgIco : g ∈ icoSub K B t := fun i hnt ↦ dite_eq_right fun h ↦ hnt (hP i h.1)
    let x₀ : (finIcoDiagram K B).obj t := (⟨g, hgIco⟩ : ↥(icoSub K B t))
    have hgN : x₀ ∈ N := (hN x₀).mpr fun i hne ↦ by
      change g i ≠ 0 at hne; dsimp [g] at hne
      by_cases h : P i ∧ ¬ Q i
      · exact h.1
      · rw [dite_eq_right h] at hne; exact (hne rfl).elim
    exact ⟨⟨x₀, hgN⟩, funext fun ⟨i, hi⟩ ↦ dite_eq_left hi⟩
  have hker : LinearMap.ker proj = D.comap N.subtype := by
    ext x; rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, hD]
    exact ⟨fun h0 i hne ↦ by
        by_contra hQi
        exact hne (congrArg (fun f : Rset → K ↦ f ⟨i, (hN x.1).mp x.2 i hne, hQi⟩) h0),
      fun hQ ↦ funext fun ⟨i, _, hnQ⟩ ↦ not_not.mp fun hne ↦ hnQ (hQ i hne)⟩
  have hequiv : (↥N ⧸ D.comap N.subtype) ≃ₗ[K] (Rset → K) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (proj.quotKerEquivOfSurjective hsurj)
  rw [hequiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

private abbrev birthNum {K : Type u} [Field K]
    (M : Preorder.Diagram ℝ (ModuleCat.{u} K)) {a d : ℝ} (had : a ≤ d) : Submodule K (M.obj d) :=
  LinearMap.range (M.map (homOfLE had)).hom

private abbrev birthDen {K : Type u} [Field K]
    (M : Preorder.Diagram ℝ (ModuleCat.{u} K)) {a d : ℝ} (had : a ≤ d) : Submodule K (M.obj d) :=
  ⨆ (s : ℝ) (hs : s < a), LinearMap.range (M.map (homOfLE (hs.le.trans had))).hom

private abbrev birthSubquot {K : Type u} [Field K]
    (M : Preorder.Diagram ℝ (ModuleCat.{u} K)) {a d : ℝ} (had : a ≤ d) : Type u :=
  ↥(birthNum M had) ⧸ (birthDen M had).comap (birthNum M had).subtype

private lemma finrank_birthSubquot_finIco (K : Type u) [Field K] {n : ℕ}
    (B : Fin n → ℝ × ℝ) {a d : ℝ} (had : a ≤ d) :
    Module.finrank K (birthSubquot (finIcoDiagram K B) had) =
      (Finset.univ.filter fun i : Fin n ↦ (B i).1 = a ∧ d < (B i).2).card := by
  classical
  have hcard := finrank_icoSubquot_eq_card (B := B) (t := d)
    (birthNum (finIcoDiagram K B) had) (birthDen (finIcoDiagram K B) had)
    (fun i ↦ (B i).1 ≤ a ∧ d < (B i).2) (fun i ↦ (B i).1 < a)
    (fun _ h ↦ ⟨h.1.trans had, h.2⟩)
    (fun (x : ↥(icoSub K B d)) ↦ ⟨fun ⟨(w : ↥(icoSub K B a)), hw⟩ i hne ↦ by
        rw [← hw, finIcoDiagram_map_hom] at hne
        change (finIcoMap K B a d w : Fin n → K) i ≠ 0 at hne; rw [finIcoMap_val] at hne
        by_cases hd : d ∈ Set.Ico (B i).1 (B i).2
        · rw [ite_eq_left hd] at hne
          exact ⟨(not_not.mp fun hna ↦ hne (w.2 i hna)).1, hd.2⟩
        · rw [ite_eq_right hd] at hne; exact (hne rfl).elim,
      fun hx ↦ ⟨(⟨fun i ↦ if a ∈ Set.Ico (B i).1 (B i).2 then x.1 i else 0,
        fun i hna ↦ ite_eq_right hna⟩ : ↥(icoSub K B a)), Subtype.ext <| funext fun i ↦ by
          change (finIcoMap K B a d ⟨_, _⟩ : Fin n → K) i = x.1 i
          rw [finIcoMap_val]; dsimp
          by_cases h0 : x.1 i = 0
          · simp [h0]
          · obtain ⟨ha, hd⟩ := hx i h0
            rw [ite_eq_left ⟨ha.trans had, hd⟩, ite_eq_left ⟨ha, had.trans_lt hd⟩]⟩⟩)
    (fun x ↦ ⟨fun hx ↦ by
        let Ksub : Submodule K ((finIcoDiagram K B).obj d) := LinearMap.ker (LinearMap.pi
          fun i : {i : Fin n // a ≤ (B i).1} ↦ (LinearMap.proj i.1).comp (finIcoValLin K B d))
        have hle : birthDen (finIcoDiagram K B) had ≤ Ksub := by
          refine iSup₂_le fun s hs _ hw ↦ ?_; obtain ⟨w, rfl⟩ := hw
          rw [LinearMap.mem_ker]; ext ⟨i, hai⟩
          let w₀ : ↥(icoSub K B s) := w
          change (finIcoMap K B s d w₀ : Fin n → K) i = 0; rw [finIcoMap_val]
          split_ifs with hd <;> [exact w₀.2 i fun hsi ↦ not_lt_of_ge (hai.trans hsi.1) hs; rfl]
        intro i hne; by_contra hge
        exact hne (congrArg (fun f : {i : Fin n // a ≤ (B i).1} → K ↦ f ⟨i, le_of_not_gt hge⟩)
          (LinearMap.mem_ker.mp (hle hx))),
      fun hx ↦ by
        let x₀ : ↥(icoSub K B d) := x.1
        let Ssupp := Finset.univ.filter fun i : Fin n ↦ x₀.1 i ≠ 0
        by_cases hS : Ssupp.Nonempty
        · let s := Ssupp.sup' hS fun i ↦ (B i).1
          have hsa : s < a :=
            (Finset.sup'_lt_iff hS).mpr fun i hi ↦ hx i (Finset.mem_filter.mp hi).2
          refine Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hsa
            ⟨(⟨fun i ↦ if s ∈ Set.Ico (B i).1 (B i).2 then x₀.1 i else 0,
              fun i hns ↦ ite_eq_right hns⟩ : ↥(icoSub K B s)), Subtype.ext <| funext fun i ↦ ?_⟩)
          change (finIcoMap K B s d ⟨_, _⟩ : Fin n → K) i = x₀.1 i; rw [finIcoMap_val]; dsimp
          by_cases h0 : x₀.1 i = 0
          · simp [h0]
          · have hdi : d ∈ Set.Ico (B i).1 (B i).2 := not_not.mp fun hnd ↦ h0 (x₀.2 i hnd)
            have hsi : s ∈ Set.Ico (B i).1 (B i).2 :=
              ⟨Finset.le_sup' (fun j : Fin n ↦ (B j).1)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩),
                hsa.trans (had.trans_lt hdi.2)⟩
            rw [ite_eq_left hdi, ite_eq_left hsi]
        · have hx0 : x.1 = 0 := Subtype.ext <| funext fun i ↦
            not_not.mp fun hne ↦ hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
          rw [hx0]; exact Submodule.zero_mem _⟩)
  refine hcard.trans (congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_))
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨le_antisymm h1 (not_lt.mp h3), h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, not_lt_of_ge h1.ge⟩⟩

private lemma finrank_birthSubquot_le_of_surjective {K : Type u} [Field K]
    {A M : Preorder.Diagram ℝ (ModuleCat.{u} K)}
    [Preorder.IsPointwiseFiniteDimensional A]
    (q : A ⟶ M) (hq : ∀ t, Function.Surjective (q.app t).hom) {a d : ℝ} (had : a ≤ d) :
    Module.finrank K (birthSubquot M had) ≤ Module.finrank K (birthSubquot A had) := by
  let fNum : ↥(birthNum A had) →ₗ[K] ↥(birthNum M had) :=
    LinearMap.codRestrict (birthNum M had) ((q.app d).hom.comp (birthNum A had).subtype) fun x ↦ by
      obtain ⟨u, hu⟩ := x.2; have hn := congrArg (fun φ ↦ φ.hom u) (q.naturality (homOfLE had))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
      exact ⟨(q.app a).hom u, hn.symm.trans (congrArg _ hu)⟩
  have hden : birthDen A had ≤ (birthDen M had).comap (q.app d).hom := by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_iSup]; refine iSup_le fun s ↦ ?_
    rw [Submodule.map_iSup]; refine iSup_le fun hs ↦ ?_; rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    have hn := congrArg (fun φ ↦ φ.hom u) (q.naturality (homOfLE (hs.le.trans had)))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
    exact Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs ⟨(q.app s).hom u, hn.symm⟩)
  refine LinearMap.finrank_le_finrank_of_surjective
    (f := Submodule.mapQ _ _ fNum fun x hx ↦ hden hx) fun z ↦ ?_
  obtain ⟨⟨_, ⟨w, rfl⟩⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z; obtain ⟨u, rfl⟩ := hq a w
  have hn := congrArg (fun φ ↦ φ.hom u) (q.naturality (homOfLE had))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
  exact ⟨Submodule.Quotient.mk ⟨(A.map (homOfLE had)).hom u, ⟨u, rfl⟩⟩,
    congrArg Submodule.Quotient.mk (Subtype.ext hn)⟩

private lemma finrank_birthSubquot_shift_le_of_ker {K : Type u} [Field K]
    {A M : Preorder.Diagram ℝ (ModuleCat.{u} K)}
    [Preorder.IsPointwiseFiniteDimensional M]
    (q : A ⟶ M) (hq : ∀ t, Function.Surjective (q.app t).hom) {η : ℝ} (hη : 0 ≤ η)
    (hker : ∀ (t : ℝ) (x : A.obj t), (q.app t).hom x = 0 →
      (A.map (homOfLE (le_add_of_nonneg_right hη : t ≤ t + η))).hom x = 0)
    {a d : ℝ} (had : a ≤ d) :
    Module.finrank K (birthSubquot A (had.trans (le_add_of_nonneg_right hη))) ≤
      Module.finrank K (birthSubquot M had) := by
  have hd_le : d ≤ d + η := le_add_of_nonneg_right hη
  let eQ := (q.app d).hom.quotKerEquivOfSurjective (hq d)
  let liftD : M.obj d →ₗ[K] A.obj (d + η) :=
    ((LinearMap.ker (q.app d).hom).liftQ ((A.map (homOfLE hd_le)).hom)
      fun x hx ↦ hker d x hx).comp eQ.symm.toLinearMap
  have hlift : ∀ x : A.obj d, liftD ((q.app d).hom x) = (A.map (homOfLE hd_le)).hom x := fun x ↦ by
    have heq : eQ.symm ((q.app d).hom x) = Submodule.Quotient.mk x := eQ.injective (by simp [eQ])
    dsimp [liftD]; rw [heq]; rfl
  have hcomp_map : ∀ {s : ℝ} (hsd : s ≤ d) (u : A.obj s),
      liftD ((M.map (homOfLE hsd)).hom ((q.app s).hom u)) =
        (A.map (homOfLE (hsd.trans hd_le))).hom u := fun {s} hsd u ↦ by
    have hnat := congrArg (fun φ ↦ φ.hom u) (q.naturality (homOfLE hsd))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    rw [← hnat, hlift, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← A.map_comp,
      Subsingleton.elim (homOfLE hsd ≫ homOfLE hd_le) (homOfLE (hsd.trans hd_le))]
  let fNum : ↥(birthNum M had) →ₗ[K] ↥(birthNum A (had.trans hd_le)) :=
    LinearMap.codRestrict (birthNum A (had.trans hd_le)) (liftD.comp (birthNum M had).subtype)
      fun y ↦ by obtain ⟨v, hv⟩ := y.2; obtain ⟨u, rfl⟩ := hq a v
                 exact ⟨u, (hcomp_map had u).symm.trans (congrArg liftD hv)⟩
  have hden : birthDen M had ≤ (birthDen A (had.trans hd_le)).comap liftD := by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_iSup]; refine iSup_le fun s ↦ ?_
    rw [Submodule.map_iSup]; refine iSup_le fun hs ↦ ?_; rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    obtain ⟨u, rfl⟩ := hq s v
    exact Submodule.mem_iSup_of_mem s
      (Submodule.mem_iSup_of_mem hs ⟨u, (hcomp_map (hs.le.trans had) u).symm⟩)
  refine LinearMap.finrank_le_finrank_of_surjective
    (f := Submodule.mapQ _ _ fNum fun y hy ↦ hden hy) fun z ↦ ?_
  obtain ⟨⟨_, ⟨u, rfl⟩⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  exact ⟨Submodule.Quotient.mk ⟨(M.map (homOfLE had)).hom ((q.app a).hom u), ⟨_, rfl⟩⟩,
    congrArg Submodule.Quotient.mk (Subtype.ext (hcomp_map had u))⟩

private abbrev deathNum {K : Type u} [Field K]
    (M : Preorder.Diagram ℝ (ModuleCat.{u} K)) {c b : ℝ} (hcb : c < b) : Submodule K (M.obj c) :=
  LinearMap.ker (M.map (homOfLE hcb.le)).hom

private abbrev deathDen {K : Type u} [Field K]
    (M : Preorder.Diagram ℝ (ModuleCat.{u} K)) {c b : ℝ} (_hcb : c < b) : Submodule K (M.obj c) :=
  ⨆ (w : {w : ℝ // c ≤ w ∧ w < b}), LinearMap.ker (M.map (homOfLE w.2.1)).hom

private abbrev deathSubquot {K : Type u} [Field K]
    (M : Preorder.Diagram ℝ (ModuleCat.{u} K)) {c b : ℝ} (hcb : c < b) : Type u :=
  ↥(deathNum M hcb) ⧸ (deathDen M hcb).comap (deathNum M hcb).subtype

private lemma mem_deathDen_iff {K : Type u} [Field K]
    (M : Preorder.Diagram ℝ (ModuleCat.{u} K)) {c b : ℝ} (hcb : c < b) (x : M.obj c) :
    x ∈ deathDen M hcb ↔ ∃ (w : ℝ) (hw : c ≤ w ∧ w < b), (M.map (homOfLE hw.1)).hom x = 0 := by
  have : Nonempty {w : ℝ // c ≤ w ∧ w < b} := ⟨⟨c, le_rfl, hcb⟩⟩
  have hdir : Directed (· ≤ ·)
      (fun w : {w : ℝ // c ≤ w ∧ w < b} ↦ LinearMap.ker (M.map (homOfLE w.2.1)).hom) :=
    fun w₁ w₂ ↦ ⟨⟨max w₁.1 w₂.1, le_max_of_le_left w₁.2.1, max_lt w₁.2.2 w₂.2.2⟩,
      fun z hz ↦ by
        rw [LinearMap.mem_ker] at hz ⊢
        rw [Subsingleton.elim (homOfLE _) (homOfLE w₁.2.1 ≫ homOfLE (le_max_left w₁.1 w₂.1)),
          M.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hz, map_zero],
      fun z hz ↦ by
        rw [LinearMap.mem_ker] at hz ⊢
        rw [Subsingleton.elim (homOfLE _) (homOfLE w₂.2.1 ≫ homOfLE (le_max_right w₁.1 w₂.1)),
          M.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hz, map_zero]⟩
  rw [Submodule.mem_iSup_of_directed _ hdir]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w.1, w.2, hw⟩, fun ⟨w, hw, hx⟩ ↦ ⟨⟨w, hw⟩, hx⟩⟩

private lemma finrank_deathSubquot_finIco (K : Type u) [Field K] {n : ℕ}
    (B : Fin n → ℝ × ℝ) {c b : ℝ} (hcb : c < b) :
    Module.finrank K (deathSubquot (finIcoDiagram K B) hcb) =
      (Finset.univ.filter fun j : Fin n ↦ (B j).1 ≤ c ∧ (B j).2 = b).card := by
  classical
  have hcard := finrank_icoSubquot_eq_card (B := B) (t := c)
    (deathNum (finIcoDiagram K B) hcb) (deathDen (finIcoDiagram K B) hcb)
    (fun j ↦ c ∈ Set.Ico (B j).1 (B j).2 ∧ (B j).2 ≤ b) (fun j ↦ (B j).2 < b)
    (fun _ h ↦ h.1)
    (fun x ↦ by
      let x₀ : ↥(icoSub K B c) := x
      rw [LinearMap.mem_ker]; refine ⟨fun hx0 j hne ↦ ?_, fun hx ↦ Subtype.ext <| funext fun j ↦ ?_⟩
      · have hcj : c ∈ Set.Ico (B j).1 (B j).2 := not_not.mp fun hnc ↦ hne (x₀.2 j hnc)
        refine ⟨hcj, le_of_not_gt fun hgt ↦ hne ?_⟩
        have hcoord : (finIcoMap K B c b x₀ : Fin n → K) j = 0 :=
          congrFun (congrArg Subtype.val hx0) j
        rwa [finIcoMap_val, ite_eq_left ⟨hcj.1.trans hcb.le, hgt⟩] at hcoord
      · change (finIcoMap K B c b x₀ : Fin n → K) j = 0; rw [finIcoMap_val]
        split_ifs with hbj
        · exact not_not.mp fun hne ↦ not_lt_of_ge (hx j hne).2 hbj.2
        · rfl)
    (fun x ↦ by
      let x₀ : ↥(icoSub K B c) := x.1
      rw [mem_deathDen_iff]; refine ⟨fun ⟨w, ⟨hcw, hwb⟩, hwx⟩ j hne ↦ ?_, fun hx ↦ ?_⟩
      · have hcj : c ∈ Set.Ico (B j).1 (B j).2 := not_not.mp fun hnc ↦ hne (x₀.2 j hnc)
        by_contra hge
        have hcoord : (finIcoMap K B c w x₀ : Fin n → K) j = 0 :=
          congrFun (congrArg Subtype.val hwx) j
        rw [finIcoMap_val, ite_eq_left ⟨hcj.1.trans hcw, hwb.trans_le (le_of_not_gt hge)⟩] at hcoord
        exact hne hcoord
      · let Ssupp := Finset.univ.filter fun j : Fin n ↦ x₀.1 j ≠ 0
        by_cases hS : Ssupp.Nonempty
        · refine ⟨max c (Ssupp.sup' hS fun j ↦ (B j).2),
            ⟨le_max_left _ _, max_lt hcb
              ((Finset.sup'_lt_iff hS).mpr fun j hj ↦ hx j (Finset.mem_filter.mp hj).2)⟩,
            Subtype.ext <| funext fun j ↦ ?_⟩
          change (finIcoMap K B c _ x₀ : Fin n → K) j = 0; rw [finIcoMap_val]
          split_ifs with hwj
          · by_contra hne
            have hjS : j ∈ Ssupp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
            exact not_lt_of_ge ((Finset.le_sup' (fun j' : Fin n ↦ (B j').2) hjS).trans
              (le_max_right _ _)) hwj.2
          · rfl
        · refine ⟨c, ⟨le_rfl, hcb⟩, ?_⟩
          have hx0 : x.1 = 0 := Subtype.ext <| funext fun j ↦
            not_not.mp fun hne ↦ hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩⟩
          rw [hx0, map_zero])
  refine hcard.trans (congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_))
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1.1, le_antisymm h2 (not_lt.mp h3)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨⟨h1, h2 ▸ hcb⟩, h2.le⟩, not_lt_of_ge h2.ge⟩⟩

private lemma finrank_deathSubquot_le_of_injective {K : Type u} [Field K]
    {M B : Preorder.Diagram ℝ (ModuleCat.{u} K)}
    [Preorder.IsPointwiseFiniteDimensional B]
    (ι : M ⟶ B) (hι : ∀ t, Function.Injective (ι.app t).hom) {c b : ℝ} (hcb : c < b) :
    Module.finrank K (deathSubquot M hcb) ≤ Module.finrank K (deathSubquot B hcb) := by
  let fNum : ↥(deathNum M hcb) →ₗ[K] ↥(deathNum B hcb) :=
    LinearMap.codRestrict (deathNum B hcb) ((ι.app c).hom.comp (deathNum M hcb).subtype) fun x ↦ by
      rw [LinearMap.mem_ker]; dsimp only [LinearMap.comp_apply, Submodule.coe_subtype]
      have hnat := congrArg (fun φ ↦ φ.hom x.1) (ι.naturality (homOfLE hcb.le))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
      rw [← hnat, LinearMap.mem_ker.mp x.2, map_zero]
  have hf_den : ∀ x : ↥(deathNum M hcb), x.1 ∈ deathDen M hcb → (fNum x).1 ∈ deathDen B hcb := by
    intro x hx; rw [mem_deathDen_iff] at hx ⊢; obtain ⟨w, hw, hwx⟩ := hx; refine ⟨w, hw, ?_⟩
    have hnat := congrArg (fun φ ↦ φ.hom x.1) (ι.naturality (homOfLE hw.1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    change (B.map (homOfLE hw.1)).hom ((ι.app c).hom x.1) = 0; rw [← hnat, hwx, map_zero]
  let barF : deathSubquot M hcb →ₗ[K] deathSubquot B hcb :=
    Submodule.mapQ _ _ fNum fun x hx ↦ hf_den x hx
  refine LinearMap.finrank_le_finrank_of_injective (f := barF) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [LinearMap.mem_ker] at hz; change Submodule.Quotient.mk (fNum x) = 0 at hz
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
    mem_deathDen_iff] at hz ⊢
  obtain ⟨w, hw, hwx⟩ := hz; refine ⟨w, hw, hι w ?_⟩
  have hnat := congrArg (fun φ ↦ φ.hom x.1) (ι.naturality (homOfLE hw.1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat; rw [hnat, map_zero]; exact hwx

private lemma finrank_deathSubquot_shift_le_of_range {K : Type u} [Field K]
    {M B : Preorder.Diagram ℝ (ModuleCat.{u} K)}
    [Preorder.IsPointwiseFiniteDimensional M]
    (ι : M ⟶ B) (hι : ∀ t, Function.Injective (ι.app t).hom) {η : ℝ} (hη : 0 ≤ η)
    (hrange : ∀ t : ℝ,
      LinearMap.range (B.map (homOfLE (le_add_of_nonneg_right hη : t ≤ t + η))).hom ≤
        LinearMap.range (ι.app (t + η)).hom)
    {c b : ℝ} (hcb : c + η < b) :
    Module.finrank K (deathSubquot B (lt_of_le_of_lt (le_add_of_nonneg_right hη) hcb)) ≤
      Module.finrank K (deathSubquot M hcb) := by
  have hc_le : c ≤ c + η := le_add_of_nonneg_right hη; have hcb₀ : c < b := lt_of_le_of_lt hc_le hcb
  let eI := LinearEquiv.ofInjective (ι.app (c + η)).hom (hι (c + η))
  let liftC : B.obj c →ₗ[K] M.obj (c + η) := eI.symm.toLinearMap.comp
    (LinearMap.codRestrict (LinearMap.range (ι.app (c + η)).hom)
      (B.map (homOfLE hc_le)).hom fun x ↦ hrange c ⟨x, rfl⟩)
  have hcomp_map : ∀ {w : ℝ} (hcw : c + η ≤ w) (x : B.obj c),
      (ι.app w).hom ((M.map (homOfLE hcw)).hom (liftC x)) =
        (B.map (homOfLE (hc_le.trans hcw))).hom x := fun {w} hcw x ↦ by
    have hnat := congrArg (fun φ ↦ φ.hom (liftC x)) (ι.naturality (homOfLE hcw))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    have hlift : (ι.app (c + η)).hom (liftC x) = (B.map (homOfLE hc_le)).hom x :=
      congrArg Subtype.val (eI.apply_symm_apply _)
    rw [hnat, hlift, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← B.map_comp,
      Subsingleton.elim (homOfLE hc_le ≫ homOfLE hcw) (homOfLE (hc_le.trans hcw))]
  let fNum : ↥(deathNum B hcb₀) →ₗ[K] ↥(deathNum M hcb) :=
    LinearMap.codRestrict (deathNum M hcb) (liftC.comp (deathNum B hcb₀).subtype) fun x ↦ by
      rw [LinearMap.mem_ker]; dsimp only [LinearMap.comp_apply, Submodule.coe_subtype]; apply hι b
      rw [hcomp_map hcb.le x.1, map_zero]; exact LinearMap.mem_ker.mp x.2
  have hf_den : ∀ x : ↥(deathNum B hcb₀),
      x.1 ∈ deathDen B hcb₀ → (fNum x).1 ∈ deathDen M hcb := by
    intro x hx; rw [mem_deathDen_iff] at hx ⊢; obtain ⟨w, ⟨hcw, hwb⟩, hwx⟩ := hx
    refine ⟨max (c + η) w, ⟨le_max_left _ _, max_lt hcb hwb⟩, hι _ ?_⟩
    change (ι.app _).hom ((M.map _).hom (liftC x.1)) = _
    rw [hcomp_map (le_max_left _ _) x.1, map_zero,
      Subsingleton.elim (homOfLE _) (homOfLE hcw ≫ homOfLE (le_max_right (c + η) w)),
      B.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hwx, map_zero]
  let barF : deathSubquot B hcb₀ →ₗ[K] deathSubquot M hcb :=
    Submodule.mapQ _ _ fNum fun x hx ↦ hf_den x hx
  refine LinearMap.finrank_le_finrank_of_injective (f := barF) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [LinearMap.mem_ker] at hz; change Submodule.Quotient.mk (fNum x) = 0 at hz
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
    mem_deathDen_iff] at hz ⊢
  obtain ⟨w, ⟨hcw, hwb⟩, hwx⟩ := hz
  change (M.map (homOfLE hcw)).hom (liftC x.1) = 0 at hwx
  exact ⟨w, ⟨hc_le.trans hcw, hwb⟩, by rw [← hcomp_map hcw x.1, hwx, map_zero]⟩

private def sortFinsetByScore {m : ℕ} (S : Finset (Fin m)) (score : Fin m → ℝ) :
    Fin S.card ≃ S := by
  classical
  let emb : Fin m ↪ ℝ ×ₗ Fin m :=
    ⟨fun i ↦ toLex (score i, i), fun _ _ h ↦ (Prod.ext_iff.mp (ofLex_inj.mp h)).2⟩
  let T : Finset (ℝ ×ₗ Fin m) := S.map emb
  exact (finCongr (Finset.card_map emb).symm).trans ((T.orderIsoOfFin rfl).toEquiv.trans
    { toFun := fun y ↦ ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
      invFun := fun x ↦ ⟨emb x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun y ↦ Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2
      right_inv := fun x ↦ Subtype.ext (emb.injective
        (Finset.mem_map.mp (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)).choose_spec.2) })

private lemma sortFinsetByScore_mono {m : ℕ} (S : Finset (Fin m)) (score : Fin m → ℝ)
    {p q : Fin S.card} (hpq : p ≤ q) :
    score (sortFinsetByScore S score p).1 ≤ score (sortFinsetByScore S score q).1 := by
  classical
  let emb : Fin m ↪ ℝ ×ₗ Fin m :=
    ⟨fun i ↦ toLex (score i, i), fun _ _ h ↦ (Prod.ext_iff.mp (ofLex_inj.mp h)).2⟩
  let T : Finset (ℝ ×ₗ Fin m) := S.map emb; let iso : Fin T.card ≃o T := T.orderIsoOfFin rfl
  let c := finCongr (Finset.card_map (s := S) emb).symm
  have hp' : emb (sortFinsetByScore S score p).1 = (iso (c p)).1 :=
    (Finset.mem_map.mp (iso (c p)).2).choose_spec.2
  have hq' : emb (sortFinsetByScore S score q).1 = (iso (c q)).1 :=
    (Finset.mem_map.mp (iso (c q)).2).choose_spec.2
  have hle : emb (sortFinsetByScore S score p).1 ≤ emb (sortFinsetByScore S score q).1 := by
    rw [hp', hq']; exact iso.monotone (by simpa [c] using hpq)
  exact (Prod.Lex.le_iff.mp hle).elim le_of_lt fun h ↦ h.1.le

private lemma card_filter_score_lt_le {m : ℕ} (S : Finset (Fin m)) (score : Fin m → ℝ)
    {v : ℝ} (k : ℕ) (hk : ∀ q : Fin S.card, k ≤ q.1 → v ≤ score (sortFinsetByScore S score q).1) :
    (S.filter fun a ↦ score a < v).card ≤ k := by
  classical
  let g := sortFinsetByScore S score
  by_cases hlt : k < S.card
  · have hsub : S.filter (fun a ↦ score a < v) ⊆
        (Finset.Iio (⟨k, hlt⟩ : Fin S.card)).map ⟨fun q ↦ (g q).1,
          fun _ _ h ↦ g.injective (Subtype.ext h)⟩ := fun a ha ↦ by
      obtain ⟨haS, hav⟩ := Finset.mem_filter.mp ha; let q := g.symm ⟨a, haS⟩
      have hgq : (g q).1 = a := congrArg Subtype.val (g.apply_symm_apply _)
      refine Finset.mem_map.mpr ⟨q, Finset.mem_Iio.mpr ?_, hgq⟩; by_contra hge
      exact not_le_of_gt (hgq ▸ hav) (hk q (Nat.le_of_not_lt fun h ↦ hge (Fin.lt_def.mpr h)))
    simpa [Fin.card_Iio] using Finset.card_le_card hsub
  · exact (Finset.card_filter_le S _).trans (Nat.le_of_not_lt hlt)

private lemma succ_le_card_filter_score {m : ℕ} (S : Finset (Fin m)) (score : Fin m → ℝ)
    {P : ℝ → Prop} [DecidablePred P] (s : Fin S.card)
    (hP : ∀ q : Fin S.card, q ≤ s → P (score (sortFinsetByScore S score q).1)) :
    s.1 + 1 ≤ (S.filter fun a ↦ P (score a)).card := by
  classical
  let g := sortFinsetByScore S score
  have hsub : (Finset.Iic s).map ⟨fun q ↦ (g q).1, fun _ _ h ↦ g.injective (Subtype.ext h)⟩ ⊆
      S.filter fun a ↦ P (score a) := fun a ha ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_filter.mpr ⟨(g q).2, hP q (Finset.mem_Iic.mp hq)⟩
  simpa [Fin.card_Iic] using Finset.card_le_card hsub

private theorem exists_birthFiber_injection {m n : ℕ}
    (U : Fin m → ℝ × ℝ) (hU : ∀ r, (U r).1 < (U r).2)
    (B : Fin n → ℝ × ℝ) (hB : ∀ i, (B i).1 < (B i).2) {η : ℝ} (_hη : 0 ≤ η)
    (hle₁ : ∀ x d : ℝ, x ≤ d →
      (Finset.univ.filter fun r : Fin m ↦ (U r).1 = x ∧ d < (U r).2).card ≤
        (Finset.univ.filter fun i : Fin n ↦ (B i).1 = x ∧ d < (B i).2).card)
    (hle₂ : ∀ x d : ℝ, x ≤ d →
      (Finset.univ.filter fun i : Fin n ↦ (B i).1 = x ∧ d + η < (B i).2).card ≤
        (Finset.univ.filter fun r : Fin m ↦ (U r).1 = x ∧ d < (U r).2).card) :
    ∃ α : Fin m ↪ Fin n,
      (∀ r : Fin m, (B (α r)).1 = (U r).1 ∧ (U r).2 ≤ (B (α r)).2 ∧
        (B (α r)).2 ≤ (U r).2 + η) ∧
      (∀ i : Fin n, i ∉ Set.range α → (B i).2 - (B i).1 ≤ η) := by
  classical
  let Kx (x : ℝ) := Finset.univ.filter fun r : Fin m ↦ (U r).1 = x
  let Ix (x : ℝ) := Finset.univ.filter fun i : Fin n ↦ (B i).1 = x
  let scU : Fin m → ℝ := fun r ↦ -(U r).2; let scB : Fin n → ℝ := fun i ↦ -(B i).2
  have hfiltU (x d : ℝ) : (Kx x).filter (fun r ↦ scU r < -d) =
      Finset.univ.filter fun r : Fin m ↦ (U r).1 = x ∧ d < (U r).2 := by ext r; simp [Kx, scU]
  have hfiltB (x d : ℝ) : (Ix x).filter (fun i ↦ scB i < -d) =
      Finset.univ.filter fun i : Fin n ↦ (B i).1 = x ∧ d < (B i).2 := by ext i; simp [Ix, scB]
  have hcard_le (x : ℝ) : (Kx x).card ≤ (Ix x).card := by
    have hF {k : ℕ} (X : Fin k → ℝ × ℝ) (hX : ∀ a, (X a).1 < (X a).2) :
        (Finset.univ.filter fun a ↦ (X a).1 = x) =
          Finset.univ.filter fun a ↦ (X a).1 = x ∧ x < (X a).2 := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h, h ▸ hX a⟩, And.left⟩
    rw [show Kx x = _ from hF U hU, show Ix x = _ from hF B hB]; exact hle₁ x x le_rfl
  let gK (x : ℝ) := sortFinsetByScore (Kx x) scU; let gI (x : ℝ) := sortFinsetByScore (Ix x) scB
  let castE (x : ℝ) : Fin (Kx x).card ↪ Fin (Ix x).card :=
    ⟨Fin.castLE (hcard_le x), fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let embF (x : ℝ) : ↥(Kx x) ↪ ↥(Ix x) :=
    (gK x).symm.toEmbedding.trans ((castE x).trans (gI x).toEmbedding)
  let memK (r : Fin m) : r ∈ Kx (U r).1 := Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩
  let αFun : Fin m → Fin n := fun r ↦ (embF (U r).1 ⟨r, memK r⟩).1
  have hkey (r : Fin m) : (B (αFun r)).1 = (U r).1 :=
    (Finset.mem_filter.mp (embF (U r).1 ⟨r, memK r⟩).2).2
  have hemb_congr {x₁ x₂ : ℝ} (hx : x₁ = x₂) (r : Fin m) (h₁ : r ∈ Kx x₁) (h₂ : r ∈ Kx x₂) :
      (embF x₁ ⟨r, h₁⟩).1 = (embF x₂ ⟨r, h₂⟩).1 := by subst hx; rfl
  have hinj : Function.Injective αFun := fun r₁ r₂ heq ↦ by
    have hx : (U r₁).1 = (U r₂).1 :=
      (hkey r₁).symm.trans ((congrArg (fun i ↦ (B i).1) heq).trans (hkey r₂))
    let z₂ : ↥(Kx (U r₁).1) := ⟨r₂, Finset.mem_filter.mpr ⟨Finset.mem_univ r₂, hx.symm⟩⟩
    have hemb : embF (U r₁).1 ⟨r₁, memK r₁⟩ = embF (U r₁).1 z₂ :=
      Subtype.ext (heq.trans (hemb_congr hx.symm r₂ (memK r₂) z₂.2))
    exact congrArg Subtype.val ((embF (U r₁).1).injective hemb)
  refine ⟨⟨αFun, hinj⟩, fun r ↦ ?_, fun i hi ↦ ?_⟩
  · let x := (U r).1; let s := (gK x).symm ⟨r, memK r⟩
    let q : Fin (Ix x).card := Fin.castLE (hcard_le x) s
    have hgs : (gK x s).1 = r := congrArg Subtype.val ((gK x).apply_symm_apply _)
    refine ⟨hkey r, ?_, ?_⟩
    · change (U r).2 ≤ (B (gI x q).1).2; by_contra hgt; push Not at hgt; set d := (B (gI x q).1).2
      have hxd : x ≤ d := (Finset.mem_filter.mp (gI x q).2).2 ▸ (hB _).le
      have hK_ge := succ_le_card_filter_score (Kx x) scU (P := (· < -d)) s fun p hp ↦
        (sortFinsetByScore_mono (Kx x) scU hp).trans_lt
          (by rw [← hgs] at hgt; dsimp [scU, d]; linarith)
      have hI_le := card_filter_score_lt_le (Ix x) scB q.1 fun p hp ↦
        sortFinsetByScore_mono (Ix x) scB (Fin.le_def.mpr hp)
      rw [hfiltU] at hK_ge; rw [hfiltB] at hI_le; linarith [hle₁ x d hxd, show q.1 = s.1 from rfl]
    · change (B (gI x q).1).2 ≤ (U r).2 + η; by_contra hgt; push Not at hgt; set d := (U r).2
      have hI_ge := succ_le_card_filter_score (Ix x) scB (P := (· < -(d + η))) q fun p hp ↦
        (sortFinsetByScore_mono (Ix x) scB hp).trans_lt (by dsimp [scB, d]; linarith)
      have hK_le := card_filter_score_lt_le (Kx x) scU s.1 fun p hp ↦ by
        have hm := sortFinsetByScore_mono (Kx x) scU (Fin.le_def.mpr hp); rwa [hgs] at hm
      rw [hfiltB] at hI_ge; rw [hfiltU] at hK_le
      linarith [hle₂ x d (hU r).le, show q.1 = s.1 from rfl]
  · let x := (B i).1
    let q := (gI x).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    have hgq : (gI x q).1 = i := congrArg Subtype.val ((gI x).apply_symm_apply _)
    have hq_ge : (Kx x).card ≤ q.1 := by
      by_contra hlt; have hlt' : q.1 < (Kx x).card := Nat.lt_of_not_ge hlt
      let r_sub := gK x ⟨q.1, hlt'⟩; apply hi; refine ⟨r_sub.1, ?_⟩
      have hr_x : (U r_sub.1).1 = x := (Finset.mem_filter.mp r_sub.2).2
      change (embF (U r_sub.1).1 ⟨r_sub.1, memK r_sub.1⟩).1 = i
      rw [hemb_congr hr_x r_sub.1 (memK r_sub.1) r_sub.2]
      dsimp [embF, castE]; rw [(gK x).symm_apply_apply]; exact hgq
    by_contra hgt; push Not at hgt
    have hgt' : x + η < (B (gI x q).1).2 := by rw [hgq]; dsimp [x]; linarith
    have hI_ge := succ_le_card_filter_score (Ix x) scB (P := (· < -(x + η))) q fun p hp ↦
      (sortFinsetByScore_mono (Ix x) scB hp).trans_lt (by dsimp [scB]; linarith)
    rw [hfiltB] at hI_ge
    have hK_le : (Finset.univ.filter fun r' : Fin m ↦ (U r').1 = x ∧ x < (U r').2).card ≤
        (Kx x).card := Finset.card_le_card fun r' hr' ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ r', (Finset.mem_filter.mp hr').2.1⟩
    linarith [hle₂ x x le_rfl]

private lemma exists_lt_iff_le (A : Finset ℝ) (t : ℝ) : ∃ c < t, ∀ a ∈ A, (a < t ↔ a ≤ c) := by
  let F := A.filter (· < t)
  by_cases hF : F.Nonempty
  · have hlt : F.sup' hF (fun y ↦ y) < t :=
      (Finset.sup'_lt_iff hF).mpr fun _ hv ↦ (Finset.mem_filter.mp hv).2
    exact ⟨F.sup' hF (fun y ↦ y), hlt, fun a ha ↦
      ⟨fun h ↦ Finset.le_sup' (fun y : ℝ ↦ y) (Finset.mem_filter.mpr ⟨ha, h⟩),
        fun h ↦ h.trans_lt hlt⟩⟩
  · exact ⟨t - 1, by linarith, fun a ha ↦
      ⟨fun h ↦ (hF ⟨a, Finset.mem_filter.mpr ⟨ha, h⟩⟩).elim, fun h ↦ by linarith⟩⟩

private theorem exists_deathFiber_injection {m n : ℕ}
    (U : Fin m → ℝ × ℝ) (hU : ∀ r, (U r).1 < (U r).2)
    (C : Fin n → ℝ × ℝ) (hC : ∀ j, (C j).1 < (C j).2) {η : ℝ} (hη : 0 ≤ η)
    (hle₁ : ∀ c y : ℝ, c < y →
      (Finset.univ.filter fun r : Fin m ↦ (U r).1 ≤ c ∧ (U r).2 = y).card ≤
        (Finset.univ.filter fun j : Fin n ↦ (C j).1 ≤ c ∧ (C j).2 = y).card)
    (hle₂ : ∀ c y : ℝ, c + η < y →
      (Finset.univ.filter fun j : Fin n ↦ (C j).1 ≤ c ∧ (C j).2 = y).card ≤
        (Finset.univ.filter fun r : Fin m ↦ (U r).1 ≤ c + η ∧ (U r).2 = y).card) :
    ∃ β : Fin m ↪ Fin n,
      (∀ r : Fin m, (C (β r)).2 = (U r).2 ∧ (C (β r)).1 ≤ (U r).1 ∧ (U r).1 ≤ (C (β r)).1 + η) ∧
      (∀ j : Fin n, j ∉ Set.range β → (C j).2 - (C j).1 ≤ η) := by
  classical
  let U' : Fin m → ℝ × ℝ := fun r ↦ (-(U r).2, -(U r).1)
  let C' : Fin n → ℝ × ℝ := fun j ↦ (-(C j).2, -(C j).1)
  let A : Finset ℝ :=
    (Finset.univ.image fun r : Fin m ↦ (U r).1) ∪ (Finset.univ.image fun j : Fin n ↦ (C j).1)
  have hEq {k : ℕ} (X : Fin k → ℝ × ℝ) (hXA : ∀ s, (X s).1 ∈ A) (x w c : ℝ)
      (hc : ∀ a ∈ A, (a < -w ↔ a ≤ c)) :
      (Finset.univ.filter fun s ↦ -(X s).2 = x ∧ w < -(X s).1) =
        Finset.univ.filter fun s ↦ (X s).1 ≤ c ∧ (X s).2 = -x := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hc _ (hXA s)).mp (by linarith), by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith [(hc _ (hXA s)).mpr h1]⟩⟩
  have hUA (r : Fin m) : (U r).1 ∈ A :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  have hCA (j : Fin n) : (C j).1 ∈ A :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨β, hβ₁, hβ₂⟩ := exists_birthFiber_injection U' (fun r ↦ neg_lt_neg (hU r))
    C' (fun j ↦ neg_lt_neg (hC j)) hη
    (fun x d hxd ↦ by
      obtain ⟨c, hc_lt, hc_iff⟩ := exists_lt_iff_le A (-d)
      rw [hEq U hUA x d c hc_iff, hEq C hCA x d c hc_iff]
      exact hle₁ c (-x) (hc_lt.trans_le (neg_le_neg hxd)))
    (fun x d hxd ↦ by
      obtain ⟨c, hc_lt, hc_iff⟩ := exists_lt_iff_le A (-(d + η))
      rw [hEq C hCA x (d + η) c hc_iff]
      exact (hle₂ c (-x) (by linarith)).trans (Finset.card_le_card fun r hr ↦ by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hr).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, by dsimp [U']; linarith,
          by dsimp [U']; linarith⟩))
  exact ⟨β, fun r ↦ by obtain ⟨h1, h2, h3⟩ := hβ₁ r; dsimp [U', C'] at *; exact
    ⟨by linarith, by linarith, by linarith⟩,
    fun j hj ↦ by have h := hβ₂ j hj; dsimp [C'] at h; linarith⟩

private theorem finIcoInterleaving_bounds_bottleneck {K : Type u} [Field K] {n₁ n₂ : ℕ}
    (D₁ : Fin n₁ → ℝ × ℝ) (hD₁ : ∀ i, (D₁ i).1 < (D₁ i).2)
    (D₂ : Fin n₂ → ℝ × ℝ) (hD₂ : ∀ j, (D₂ j).1 < (D₂ j).2)
    {δ : ℝ} (hδ : 0 ≤ δ) (d' : Interleaving (finIcoDiagram K D₁) (finIcoDiagram K D₂) hδ) :
    diagramBottleneckDist D₁ D₂ ≤ δ := by
  classical
  let D₂s : Fin n₂ → ℝ × ℝ := fun j ↦ ((D₂ j).1 - δ, (D₂ j).2 - δ)
  have hD₂s : ∀ j, (D₂s j).1 < (D₂s j).2 := fun j ↦ by dsimp [D₂s]; linarith [hD₂ j]
  let eShift := shiftFinIcoDiagramIso K D₂ δ
  let f : finIcoDiagram K D₁ ⟶ finIcoDiagram K D₂s :=
    ((AsymmetricInterleaving.symmShiftEquiv _ _ hδ).symm d').φNatTrans ≫ eShift.hom
  let M := imDiagram f
  obtain ⟨m, U, hU, ⟨eM⟩⟩ := exists_finIcoDecomposition_of_epi_mono (imDiagramQuot f)
    (fun t ↦ LinearMap.surjective_rangeRestrict (f.app t).hom)
    (imDiagramIncl f) (fun _ ↦ Submodule.subtype_injective _)
  let q' : finIcoDiagram K D₁ ⟶ finIcoDiagram K U := imDiagramQuot f ≫ eM.hom
  let ι' : finIcoDiagram K U ⟶ finIcoDiagram K D₂s := eM.inv ≫ imDiagramIncl f
  have hq'_surj (t : ℝ) : Function.Surjective (q'.app t).hom :=
    (eM.app t).toLinearEquiv.surjective.comp (LinearMap.surjective_rangeRestrict (f.app t).hom)
  have hι'_inj (t : ℝ) : Function.Injective (ι'.app t).hom :=
    (Submodule.subtype_injective _).comp (eM.symm.app t).toLinearEquiv.injective
  have h2δ : 0 ≤ 2 * δ := mul_nonneg zero_le_two hδ
  have hker_q' (t : ℝ) (x : (finIcoDiagram K D₁).obj t) (hx : (q'.app t).hom x = 0) :
      ((finIcoDiagram K D₁).map (homOfLE (le_add_of_nonneg_right h2δ : t ≤ t + 2 * δ))).hom x =
        0 := by
    have h0 : ((imDiagramQuot f).app t).hom x = 0 :=
      (eM.app t).toLinearEquiv.injective ((by simpa [q'] using hx :
        (eM.hom.app t).hom (((imDiagramQuot f).app t).hom x) = 0).trans (map_zero _).symm)
    have hfx : (f.app t).hom x = 0 := congrArg Subtype.val h0
    have hφx : (d'.φ t).hom x = 0 :=
      (eShift.app t).toLinearEquiv.injective (hfx.trans (map_zero _).symm)
    have htri := congrArg (fun φ ↦ φ.hom x) (d'.φ_ψ t)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hφx, map_zero] at htri
    have heq_map : (finIcoDiagram K D₁).map (homOfLE (le_add_of_nonneg_right h2δ : t ≤ t + 2 * δ)) =
        (finIcoDiagram K D₁).map
          (homOfLE ((le_add_of_nonneg_right hδ).trans (le_add_of_nonneg_right hδ))) ≫
          (finIcoDiagram K D₁).map (homOfLE (by linarith : (t + δ) + δ ≤ t + 2 * δ)) := by
      rw [← Functor.map_comp]; congr 1
    rw [heq_map, ModuleCat.hom_comp, LinearMap.comp_apply, ← htri, map_zero]
  have hrange_ι' (t : ℝ) :
      LinearMap.range ((finIcoDiagram K D₂s).map
        (homOfLE (le_add_of_nonneg_right h2δ : t ≤ t + 2 * δ))).hom ≤
      LinearMap.range (ι'.app (t + 2 * δ)).hom := by
    rintro _ ⟨y, rfl⟩; let y₀ : (finIcoDiagram K D₂).obj (t + δ) := (eShift.inv.app t).hom y
    have hle_t : (t + δ) + δ ≤ t + 2 * δ := by linarith
    let x₁ := ((finIcoDiagram K D₁).map (homOfLE hle_t)).hom ((d'.ψ (t + δ)).hom y₀)
    refine ⟨(eM.hom.app (t + 2 * δ)).hom ⟨(f.app (t + 2 * δ)).hom x₁, ⟨x₁, rfl⟩⟩, ?_⟩
    have hcan : (ι'.app (t + 2 * δ)).hom
        ((eM.hom.app (t + 2 * δ)).hom ⟨(f.app (t + 2 * δ)).hom x₁, ⟨x₁, rfl⟩⟩) =
        (f.app (t + 2 * δ)).hom x₁ := congrArg Subtype.val
      (congrArg (fun φ : M ⟶ M ↦ (φ.app (t + 2 * δ)).hom _) eM.hom_inv_id)
    rw [hcan]; apply (eShift.symm.app (t + 2 * δ)).toLinearEquiv.injective
    have hnat_e := congrArg (fun φ ↦ φ.hom y)
      (eShift.inv.naturality (homOfLE (le_add_of_nonneg_right h2δ)))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat_e
    change (eShift.inv.app (t + 2 * δ)).hom ((f.app (t + 2 * δ)).hom x₁) =
      (eShift.inv.app (t + 2 * δ)).hom (((finIcoDiagram K D₂s).map _).hom y)
    rw [hnat_e, show (eShift.inv.app (t + 2 * δ)).hom ((f.app (t + 2 * δ)).hom x₁) =
      (d'.φ (t + 2 * δ)).hom x₁ from congrArg
        (fun φ : _ ⟶ _ ↦ (φ.app (t + 2 * δ)).hom ((d'.φ (t + 2 * δ)).hom x₁)) eShift.hom_inv_id]
    have hnat_φ := congrArg (fun φ ↦ φ.hom ((d'.ψ (t + δ)).hom y₀)) (d'.naturality_φ hle_t)
    have htri := congrArg (fun φ ↦ φ.hom y₀) (d'.ψ_φ (t + δ))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat_φ htri
    rw [show x₁ = ((finIcoDiagram K D₁).map (homOfLE hle_t)).hom ((d'.ψ (t + δ)).hom y₀) from rfl,
      hnat_φ, htri, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ← (finIcoDiagram K D₂).map_comp]; congr 2
  obtain ⟨α, hα₁, hα₂⟩ := exists_birthFiber_injection U hU D₁ hD₁ h2δ
    (fun x d hxd ↦ by
      rw [← finrank_birthSubquot_finIco K U hxd, ← finrank_birthSubquot_finIco K D₁ hxd]
      exact finrank_birthSubquot_le_of_surjective q' hq'_surj hxd)
    (fun x d hxd ↦ by
      rw [← finrank_birthSubquot_finIco K D₁ (hxd.trans (le_add_of_nonneg_right h2δ)),
        ← finrank_birthSubquot_finIco K U hxd]
      exact finrank_birthSubquot_shift_le_of_ker q' hq'_surj h2δ hker_q' hxd)
  obtain ⟨β, hβ₁, hβ₂⟩ := exists_deathFiber_injection U hU D₂s hD₂s h2δ
    (fun c y hcy ↦ by
      rw [← finrank_deathSubquot_finIco K U hcy, ← finrank_deathSubquot_finIco K D₂s hcy]
      exact finrank_deathSubquot_le_of_injective ι' hι'_inj hcy)
    (fun c y hcy ↦ by
      rw [← finrank_deathSubquot_finIco K D₂s (lt_of_le_of_lt (le_add_of_nonneg_right h2δ) hcy),
        ← finrank_deathSubquot_finIco K U hcy]
      exact finrank_deathSubquot_shift_le_of_range ι' hι'_inj h2δ hrange_ι' hcy)
  let invF : Fin n₂ → Option (Fin n₁) :=
    fun j ↦ if hj : ∃ r : Fin m, β r = j then some (α hj.choose) else none
  let mFin : Fin n₁ ≃. Fin n₂ :=
    { toFun := fun i ↦ if hi : ∃ r : Fin m, α r = i then some (β hi.choose) else none
      invFun := invF
      inv := fun i j ↦ by
        dsimp only [invF]; constructor <;> intro h
        · split_ifs at h with hj; injection h with h_eq
          have hi : ∃ r : Fin m, α r = i := ⟨hj.choose, h_eq⟩
          rw [dite_eq_left hi, α.injective (hi.choose_spec.trans h_eq.symm), hj.choose_spec]
        · split_ifs at h with hi; injection h with h_eq
          have hj : ∃ r : Fin m, β r = j := ⟨hi.choose, h_eq⟩
          rw [dite_eq_left hj, β.injective (hj.choose_spec.trans h_eq.symm), hi.choose_spec] }
  refine (diagramBottleneckDist_le_diagramBottleneckCost D₁ D₂ mFin).trans
    (diagramBottleneckCost_le_of_bounds hδ
      (fun i j hij ↦ by
        dsimp [mFin] at hij; split_ifs at hij with hex; injection hij with hj_eq; subst hj_eq
        set r := hex.choose; have hr_i : α r = i := hex.choose_spec
        obtain ⟨ha1, ha2, ha3⟩ := hα₁ r; obtain ⟨hb1, hb2, hb3⟩ := hβ₁ r
        dsimp [D₂s] at hb1 hb2 hb3; rw [← hr_i, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_le (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
          (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩))
      (fun i hi ↦ by
        dsimp [mFin] at hi
        have hnot : i ∉ Set.range α := fun ⟨r, hr⟩ ↦ by rw [dite_eq_left ⟨r, hr⟩] at hi; cases hi
        rw [dist_diagonalProj, abs_of_pos (sub_pos.mpr (hD₁ i))]; linarith [hα₂ i hnot])
      (fun j hj ↦ by
        have hj' : invF j = none := hj
        have hnot : j ∉ Set.range β := fun ⟨r, hr⟩ ↦ by
          have hs : invF j = some _ := dite_eq_left ⟨r, hr⟩; rw [hj'] at hs; cases hs
        have hlen := hβ₂ j hnot; dsimp [D₂s] at hlen
        rw [dist_diagonalProj, abs_of_pos (sub_pos.mpr (hD₂ j))]; linarith))

private lemma intMap_eq_comp_iso {K : Type u} [Field K] {A : Set ℝ} [A.OrdConnected]
    {p q : ℝ} (f : p ⟶ q) (hp : p ∈ A) (hq : q ∈ A) :
    (intervalModule K A).map f =
      (intervalModuleObjIso K hp).hom ≫ (intervalModuleObjIso K hq).inv := by
  apply (cancel_mono (intervalModuleObjIso K hq).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]; apply ModuleCat.hom_ext; ext x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, intervalModuleObjIso_hom]
  exact intervalModuleObjLinearEquiv_map_apply K f hp hq x

private def intTrans {K : Type u} [Field K] (A B : Set ℝ) [A.OrdConnected] [B.OrdConnected]
    (p q : ℝ) : (intervalModule K A).obj p ⟶ (intervalModule K B).obj q :=
  @dite _ (p ∈ A ∧ q ∈ B) (Classical.propDecidable _)
    (fun h ↦ (intervalModuleObjIso K h.1).hom ≫ (intervalModuleObjIso K h.2).inv) fun _ ↦ 0

private lemma intTrans_comp {K : Type u} [Field K] {A B C : Set ℝ}
    [A.OrdConnected] [B.OrdConnected] [C.OrdConnected] {p q r : ℝ}
    (himp : p ∈ A → r ∈ C → q ∈ B) :
    intTrans (K := K) A B p q ≫ intTrans B C q r = intTrans A C p r := by
  by_cases hp : p ∈ A
  · by_cases hr : r ∈ C
    · have hq := himp hp hr
      unfold intTrans
      rw [dite_eq_left ⟨hp, hq⟩, dite_eq_left ⟨hq, hr⟩, dite_eq_left ⟨hp, hr⟩,
        Category.assoc, Iso.inv_hom_id_assoc]
    · exact (isZero_intervalModule_obj_of_notMem K hr).eq_of_tgt _ _
  · exact (isZero_intervalModule_obj_of_notMem K hp).eq_of_src _ _

private lemma intMap_eq_intTrans {K : Type u} [Field K] (A : Set ℝ) [A.OrdConnected]
    {p q : ℝ} (f : p ⟶ q) : (intervalModule K A).map f = intTrans A A p q := by
  by_cases hp : p ∈ A
  · by_cases hq : q ∈ A
    · unfold intTrans
      rw [dite_eq_left ⟨hp, hq⟩]
      exact intMap_eq_comp_iso f hp hq
    · exact (isZero_intervalModule_obj_of_notMem K hq).eq_of_tgt _ _
  · exact (isZero_intervalModule_obj_of_notMem K hp).eq_of_src _ _

private def singleIntervalApproxInterleaving (K : Type u) [Field K] (A : Set ℝ)
    (hne : A.Nonempty) [hord : A.OrdConnected] (hbL : BddBelow A) (hbU : BddAbove A)
    {ε : ℝ} (hε : 0 < ε) :
    Interleaving (intervalModule K A)
      (intervalModule K (Set.Ico (sInf A) (max (sSup A) (sInf A + ε / 2)))) hε.le := by
  let B : Set ℝ := Set.Ico (sInf A) (max (sSup A) (sInf A + ε / 2))
  have hmem_int {t : ℝ} (hat : sInf A < t) (htb : t < sSup A) : t ∈ A := by
    obtain ⟨x, hxA, hxt⟩ := exists_lt_of_csInf_lt hne hat
    obtain ⟨y, hyA, hty⟩ := exists_lt_of_lt_csSup hne htb
    exact hord.out hxA hyA ⟨hxt.le, hty.le⟩
  have himp_φ {s t : ℝ} (hst : s ≤ t) (hsA : s ∈ A) (htB : t + ε ∈ B) :
      t ∈ A ∧ s + ε ∈ B :=
    ⟨(eq_or_lt_of_le hst).elim (fun h ↦ h ▸ hsA) fun hlt ↦
      hmem_int (lt_of_le_of_lt (csInf_le hbL hsA) hlt) (by
        have ht2 : t + ε < max (sSup A) (sInf A + ε / 2) := htB.2
        rcases max_cases (sSup A) (sInf A + ε / 2) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
          rw [hm] at ht2 <;> linarith [csInf_le hbL hsA]),
      ⟨(csInf_le hbL hsA).trans (by linarith), lt_of_le_of_lt (by linarith) htB.2⟩⟩
  have himp_ψ {s t : ℝ} (hst : s ≤ t) (hsB : s ∈ B) (htA : t + ε ∈ A) :
      t ∈ B ∧ s + ε ∈ A :=
    ⟨⟨hsB.1.trans hst, (by linarith [le_csSup hbU htA] : t < sSup A).trans_le (le_max_left _ _)⟩,
      (eq_or_lt_of_le hst).elim (fun h ↦ h ▸ htA) fun _ ↦
        hmem_int (by linarith [hsB.1]) (by linarith [le_csSup hbU htA])⟩
  exact
    { φ := fun t ↦ intTrans A B t (t + ε)
      ψ := fun t ↦ intTrans B A t (t + ε)
      naturality_φ := fun hst ↦ by
        rw [intMap_eq_intTrans, intMap_eq_intTrans,
          intTrans_comp (B := A) (fun hs htB ↦ (himp_φ hst hs htB).1),
          intTrans_comp (B := B) (fun hs htB ↦ (himp_φ hst hs htB).2)]
      naturality_ψ := fun hst ↦ by
        rw [intMap_eq_intTrans, intMap_eq_intTrans,
          intTrans_comp (B := B) (fun hsB htA ↦ (himp_ψ hst hsB htA).1),
          intTrans_comp (B := A) (fun hsB htA ↦ (himp_ψ hst hsB htA).2)]
      φ_ψ := fun t ↦ by
        rw [intMap_eq_intTrans, intTrans_comp (B := B) (fun htA ht2A ↦
          ⟨(csInf_le hbL htA).trans (by linarith),
            (by linarith [le_csSup hbU ht2A] : t + ε < sSup A).trans_le (le_max_left _ _)⟩)]
      ψ_φ := fun t ↦ by
        rw [intMap_eq_intTrans, intTrans_comp (B := A) (fun htB ht2B ↦
          hmem_int (by linarith [htB.1]) (by
            have hj2 : (t + ε) + ε < max (sSup A) (sInf A + ε / 2) := ht2B.2
            rcases max_cases (sSup A) (sInf A + ε / 2) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
              rw [hm] at hj2 <;> linarith [htB.1]))] }

private lemma lmap_comp_eq {K : Type u} [Field K] {ι : Type u}
    {A B C : ι → ModuleCat.{u} K} (f : ∀ i, A i ⟶ B i) (g : ∀ i, B i ⟶ C i)
    (h : ∀ i, A i ⟶ C i) (heq : ∀ i, f i ≫ g i = h i) :
    (ModuleCat.ofHom (DirectSum.lmap fun i ↦ (f i).hom) :
      ModuleCat.of K (⨁ i, (A i : Type u)) ⟶ ModuleCat.of K (⨁ i, (B i : Type u))) ≫
      ModuleCat.ofHom (DirectSum.lmap fun i ↦ (g i).hom) =
      ModuleCat.ofHom (DirectSum.lmap fun i ↦ (h i).hom) := by
  classical
  apply ModuleCat.hom_ext; apply DirectSum.linearMap_ext; intro i; apply LinearMap.ext; intro x
  simpa [ModuleCat.hom_comp] using
    congrArg (DirectSum.lof K ι (fun j ↦ (C j : Type u)) i)
      (congrArg (fun m ↦ m.hom x) (heq i))

private def directSumInterleaving {K : Type u} [Field K] {ι : Type u}
    {F G : ι → Preorder.Diagram ℝ (ModuleCat.{u} K)} {δ : ℝ} {hδ : 0 ≤ δ}
    (d : ∀ i, Interleaving (F i) (G i) hδ) :
    Interleaving (Preorder.directSumDiagram F) (Preorder.directSumDiagram G) hδ where
  φ t := ModuleCat.ofHom (DirectSum.lmap fun i ↦ ((d i).φ t).hom)
  ψ t := ModuleCat.ofHom (DirectSum.lmap fun i ↦ ((d i).ψ t).hom)
  naturality_φ h := (lmap_comp_eq _ _ _ fun i ↦ (d i).naturality_φ h).trans
    (lmap_comp_eq _ _ _ fun _ ↦ rfl).symm
  naturality_ψ h := (lmap_comp_eq _ _ _ fun i ↦ (d i).naturality_ψ h).trans
    (lmap_comp_eq _ _ _ fun _ ↦ rfl).symm
  φ_ψ t := lmap_comp_eq _ _ _ fun i ↦ (d i).φ_ψ t
  ψ_φ t := lmap_comp_eq _ _ _ fun i ↦ (d i).ψ_φ t

private def approxToFinIco (K : Type u) [Field K] {ι : Type u} [Fintype ι]
    (I : ι → Set ℝ) (hne : ∀ i, (I i).Nonempty) [∀ i, (I i).OrdConnected]
    (hbL : ∀ i, BddBelow (I i)) (hbU : ∀ i, BddAbove (I i)) {ε : ℝ} (hε : 0 < ε) :
    Interleaving (Preorder.directSumDiagram fun i : ι ↦ intervalModule K (I i))
      (finIcoDiagram K fun s : Fin (Fintype.card ι) ↦
        (sInf (I ((Fintype.equivFin ι).symm s)),
          max (sSup (I ((Fintype.equivFin ι).symm s)))
            (sInf (I ((Fintype.equivFin ι).symm s)) + ε / 2))) hε.le :=
  let eqv := (Fintype.equivFin ι).symm
  interleavingCongrIso (Iso.refl _)
    (directSumToFinIcoIso
      (fun i : ι ↦ Set.Ico (sInf (I i)) (max (sSup (I i)) (sInf (I i) + ε / 2)))
      eqv (fun s ↦ (sInf (I (eqv s)), max (sSup (I (eqv s))) (sInf (I (eqv s)) + ε / 2)))
      fun _ ↦ rfl)
    (directSumInterleaving fun i ↦
      singleIntervalApproxInterleaving K (I i) (hne i) (hbL i) (hbU i) hε)

private lemma bottleneckDist_max_perturb_le {ι : Type*} [Fintype ι]
    (I : ι → Set ℝ) (hne : ∀ i, (I i).Nonempty)
    (hbL : ∀ i, BddBelow (I i)) (hbU : ∀ i, BddAbove (I i)) {ε : ℝ} (hε : 0 ≤ ε) :
    diagramBottleneckDist (fun i ↦ (sInf (I i), sSup (I i)))
      (fun i ↦ (sInf (I i), max (sSup (I i)) (sInf (I i) + ε))) ≤ ε := by
  refine (diagramBottleneckDist_le_diagramBottleneckCost _ _ (PEquiv.refl ι)).trans ?_
  refine diagramBottleneckCost_le_of_bounds hε
    (fun i j hij ↦ ?_) (fun _ hi ↦ by simp at hi) (fun _ hj ↦ by simp [PEquiv.symm_refl] at hj)
  simp only [PEquiv.refl_apply, Option.some.injEq] at hij; subst hij
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]; refine max_le hε ?_
  obtain ⟨x, hx⟩ := hne i
  have hab : sInf (I i) ≤ sSup (I i) := (csInf_le (hbL i) hx).trans (le_csSup (hbU i) hx)
  rcases max_cases (sSup (I i)) (sInf (I i) + ε) with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm, sub_self, abs_zero]; exact hε
  · rw [hm, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩

/-- **Algebraic Stability Bridge (`InterleavingPoset` to `BottleneckMatching`)**: if a functor on
`InterleavingPoset δ` restricts along `embed₀ δ` and `embed₁ δ` to bounded interval-decomposed
persistence modules $V_1$ and $V_2$, then their endpoint diagrams satisfy
`diagramBottleneckDist ≤ δ` and `IsDiagBottleneckMatched`. -/
theorem interleaving_bounds_bottleneck_bridge {K : Type u} [Field K]
    {ι₁ ι₂ : Type u} [Fintype ι₁] [Fintype ι₂]
    (I : ι₁ → Set ℝ) (hI_ne : ∀ i, (I i).Nonempty) [∀ i, (I i).OrdConnected]
    (hI_bL : ∀ i, BddBelow (I i)) (hI_bU : ∀ i, BddAbove (I i))
    (J : ι₂ → Set ℝ) (hJ_ne : ∀ j, (J j).Nonempty) [∀ j, (J j).OrdConnected]
    (hJ_bL : ∀ j, BddBelow (J j)) (hJ_bU : ∀ j, BddAbove (J j))
    {V₁ V₂ : Preorder.Diagram ℝ (ModuleCat.{u} K)}
    (e₁ : V₁ ≅ Preorder.directSumDiagram fun i : ι₁ ↦ intervalModule K (I i))
    (e₂ : V₂ ≅ Preorder.directSumDiagram fun j : ι₂ ↦ intervalModule K (J j))
    {δ : ℝ≥0} (Z : Preorder.Diagram (InterleavingPoset δ) (ModuleCat.{u} K))
    (z₀ : InterleavingPoset.embed₀ δ ⋙ Z ≅ V₁) (z₁ : InterleavingPoset.embed₁ δ ⋙ Z ≅ V₂) :
    diagramBottleneckDist (fun i ↦ (sInf (I i), sSup (I i)))
        (fun j ↦ (sInf (J j), sSup (J j))) ≤ (δ : ℝ) ∧
      IsDiagBottleneckMatched (fun i ↦ (sInf (I i), sSup (I i)))
        (fun j ↦ (sInf (J j), sSup (J j))) (δ : ℝ) := by
  set D₁ : ι₁ → ℝ × ℝ := fun i ↦ (sInf (I i), sSup (I i))
  set D₂ : ι₂ → ℝ × ℝ := fun j ↦ (sInf (J j), sSup (J j))
  let dSum := interleavingCongrIso e₁ e₂ (Interleaving.ofPosetFunctor Z z₀ z₁)
  have hd_le : diagramBottleneckDist D₁ D₂ ≤ (δ : ℝ) := by
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    set ε : ℝ := η / 4 with hε_def; have hε : 0 < ε := by linarith
    let eqv₁ := (Fintype.equivFin ι₁).symm; let eqv₂ := (Fintype.equivFin ι₂).symm
    let D₁p : ι₁ → ℝ × ℝ := fun i ↦ (sInf (I i), max (sSup (I i)) (sInf (I i) + ε / 2))
    let D₂p : ι₂ → ℝ × ℝ := fun j ↦ (sInf (J j), max (sSup (J j)) (sInf (J j) + ε / 2))
    let app₁ := approxToFinIco K I hI_ne hI_bL hI_bU hε
    let app₂ := approxToFinIco K J hJ_ne hJ_bL hJ_bU hε
    have hmid := finIcoInterleaving_bounds_bottleneck (D₁p ∘ eqv₁)
      (fun r ↦ (by linarith : sInf (I (eqv₁ r)) < sInf (I (eqv₁ r)) + ε / 2).trans_le
        (le_max_right _ _))
      (D₂p ∘ eqv₂)
      (fun r ↦ (by linarith : sInf (J (eqv₂ r)) < sInf (J (eqv₂ r)) + ε / 2).trans_le
        (le_max_right _ _))
      (add_nonneg (add_nonneg hε.le δ.coe_nonneg) hε.le) ((app₁.symm.trans dSum).trans app₂)
    rw [diagramBottleneckDist_comp_equiv D₁p D₂p eqv₁ eqv₂] at hmid
    have hp₁ := bottleneckDist_max_perturb_le I hI_ne hI_bL hI_bU (by linarith : 0 ≤ ε / 2)
    have hp₂ : diagramBottleneckDist D₂p D₂ ≤ ε / 2 := by
      rw [diagramBottleneckDist_comm]
      exact bottleneckDist_max_perturb_le J hJ_ne hJ_bL hJ_bU (by linarith : 0 ≤ ε / 2)
    have htri1 := diagramBottleneckDist_triangle D₁ D₁p D₂
    have htri2 := diagramBottleneckDist_triangle D₁p D₂p D₂
    rw [hε_def] at hp₁ hp₂ hmid; linarith
  exact ⟨hd_le, (diagramBottleneckDist_le_iff_isDiagBottleneckMatched D₁ D₂ (δ : ℝ)).mp hd_le⟩

/-- **Bauer--Lesnick algebraic stability for half-open interval decompositions**: if two finite
direct sums of half-open interval persistence modules over a field $K$ are $\delta$-interleaved,
then $d_\infty(B_1, B_2) \le \delta$ and `IsDiagBottleneckMatched B₁ B₂ δ`. -/
theorem icoInterleaving_bounds_bottleneck {K : Type u} [Field K]
    {ι₁ ι₂ : Type u} [Fintype ι₁] [Fintype ι₂]
    (B₁ : ι₁ → ℝ × ℝ) (hB₁ : ∀ i, (B₁ i).1 < (B₁ i).2)
    (B₂ : ι₂ → ℝ × ℝ) (hB₂ : ∀ j, (B₂ j).1 < (B₂ j).2)
    {δ : ℝ} (hδ : 0 ≤ δ) {V₁ V₂ : Preorder.Diagram ℝ (ModuleCat.{u} K)}
    (e₁ : V₁ ≅ Preorder.directSumDiagram fun i : ι₁ ↦ intervalModule K (Set.Ico (B₁ i).1 (B₁ i).2))
    (e₂ : V₂ ≅ Preorder.directSumDiagram fun j : ι₂ ↦ intervalModule K (Set.Ico (B₂ j).1 (B₂ j).2))
    (dInt : Interleaving V₁ V₂ hδ) :
    diagramBottleneckDist B₁ B₂ ≤ δ ∧ IsDiagBottleneckMatched B₁ B₂ δ := by
  let δnn : ℝ≥0 := ⟨δ, hδ⟩
  have hd : Interleaving V₁ V₂ δnn.coe_nonneg := dInt
  have hbr := interleaving_bounds_bottleneck_bridge
    (fun i ↦ Set.Ico (B₁ i).1 (B₁ i).2) (fun i ↦ Set.nonempty_Ico.mpr (hB₁ i))
    (fun _ ↦ bddBelow_Ico) (fun _ ↦ bddAbove_Ico)
    (fun j ↦ Set.Ico (B₂ j).1 (B₂ j).2) (fun j ↦ Set.nonempty_Ico.mpr (hB₂ j))
    (fun _ ↦ bddBelow_Ico) (fun _ ↦ bddAbove_Ico)
    e₁ e₂ (Interleaving.toPosetFunctor hd) (Interleaving.toPosetFunctorEmbed₀Iso hd)
      (Interleaving.toPosetFunctorEmbed₁Iso hd)
  have heq₁ :
      (fun i ↦ (sInf (Set.Ico (B₁ i).1 (B₁ i).2), sSup (Set.Ico (B₁ i).1 (B₁ i).2))) = B₁ :=
    funext fun i ↦ Prod.ext (csInf_Ico (hB₁ i)) (csSup_Ico (hB₁ i))
  have heq₂ :
      (fun j ↦ (sInf (Set.Ico (B₂ j).1 (B₂ j).2), sSup (Set.Ico (B₂ j).1 (B₂ j).2))) = B₂ :=
    funext fun j ↦ Prod.ext (csInf_Ico (hB₂ j)) (csSup_Ico (hB₂ j))
  rwa [heq₁, heq₂] at hbr

/-- Extended-real form of algebraic stability against `realInterleavingDist`. -/
theorem ofReal_bottleneck_le_realInterleavingDist {K : Type u} [Field K]
    {ι₁ ι₂ : Type u} [Fintype ι₁] [Fintype ι₂]
    (I : ι₁ → Set ℝ) (hI_ne : ∀ i, (I i).Nonempty) [∀ i, (I i).OrdConnected]
    (hI_bL : ∀ i, BddBelow (I i)) (hI_bU : ∀ i, BddAbove (I i))
    (J : ι₂ → Set ℝ) (hJ_ne : ∀ j, (J j).Nonempty) [∀ j, (J j).OrdConnected]
    (hJ_bL : ∀ j, BddBelow (J j)) (hJ_bU : ∀ j, BddAbove (J j))
    {V₁ V₂ : Preorder.Diagram ℝ (ModuleCat.{u} K)}
    (e₁ : V₁ ≅ Preorder.directSumDiagram fun i : ι₁ ↦ intervalModule K (I i))
    (e₂ : V₂ ≅ Preorder.directSumDiagram fun j : ι₂ ↦ intervalModule K (J j)) :
    ENNReal.ofReal (diagramBottleneckDist
      (fun i ↦ (sInf (I i), sSup (I i))) (fun j ↦ (sInf (J j), sSup (J j)))) ≤
      realInterleavingDist V₁ V₂ := by
  rw [realInterleavingDist_def, interleavingDist_def, le_sInf_iff]
  rintro _ ⟨δ, ⟨dInt⟩, rfl⟩
  have hle := (interleaving_bounds_bottleneck_bridge I hI_ne hI_bL hI_bU J hJ_ne hJ_bL hJ_bU
    e₁ e₂ (Interleaving.toPosetFunctor dInt) (Interleaving.toPosetFunctorEmbed₀Iso dInt)
    (Interleaving.toPosetFunctorEmbed₁Iso dInt)).1
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_coe_nnreal

/-! ### 2. Sharpness Witness for Bauer--Lesnick Algebraic Stability -/

/-- Sharpness witness for Bauer--Lesnick algebraic stability: the shifted interval persistence
modules $K_{[0, 2)}$ and $K_{[1, 3)}$ over any field $K$ admit an explicit $1$-interleaving and
satisfy $d_\infty([(0, 2)], [(1, 3)]) = 1$. -/
theorem algebraic_stability_single_bar_witness (K : Type u) [Field K] :
    let B₁ : ULift.{u} (Fin 1) → ℝ × ℝ := fun _ ↦ (0, 2)
    let B₂ : ULift.{u} (Fin 1) → ℝ × ℝ := fun _ ↦ (1, 3)
    Nonempty (Interleaving
      (Preorder.directSumDiagram fun i ↦ intervalModule K (Set.Ico (B₁ i).1 (B₁ i).2))
      (Preorder.directSumDiagram fun j ↦ intervalModule K (Set.Ico (B₂ j).1 (B₂ j).2))
      zero_le_one) ∧
    diagramBottleneckDist B₁ B₂ = 1 := by
  intro B₁ B₂
  let A : Set ℝ := Set.Ico 0 2
  let C : Set ℝ := Set.Ico 1 3
  have hd_bar : Interleaving (intervalModule K A) (intervalModule K C) zero_le_one :=
    { φ := fun t ↦ intTrans A C t (t + 1)
      ψ := fun t ↦ intTrans C A t (t + 1)
      naturality_φ := fun hst ↦ by
        rw [intMap_eq_intTrans, intMap_eq_intTrans,
          intTrans_comp (A := A) (B := A) (C := C)
            (fun (hs : _ ∈ A) (htC : _ ∈ C) ↦ ⟨hs.1.trans hst, by linarith [htC.2]⟩),
          intTrans_comp (A := A) (B := C) (C := C)
            (fun (hs : _ ∈ A) (htC : _ ∈ C) ↦ ⟨by linarith [hs.1], by linarith [htC.2]⟩)]
      naturality_ψ := fun hst ↦ by
        rw [intMap_eq_intTrans, intMap_eq_intTrans,
          intTrans_comp (A := C) (B := C) (C := A)
            (fun (hsC : _ ∈ C) (htA : _ ∈ A) ↦ by linarith [hsC.1, htA.2]),
          intTrans_comp (A := C) (B := A) (C := A)
            (fun (hsC : _ ∈ C) (htA : _ ∈ A) ↦ by linarith [hsC.1, htA.2])]
      φ_ψ := fun t ↦ by
        rw [intMap_eq_intTrans,
          intTrans_comp (A := A) (B := C) (C := A)
            (fun (htA : _ ∈ A) (ht2A : _ ∈ A) ↦ by linarith [htA.1, ht2A.2])]
      ψ_φ := fun t ↦ by
        rw [intMap_eq_intTrans,
          intTrans_comp (A := C) (B := A) (C := C)
            (fun (htC : _ ∈ C) (ht2C : _ ∈ C) ↦ by linarith [htC.1, ht2C.2])] }
  have hd_sum : Interleaving
      (Preorder.directSumDiagram fun i ↦ intervalModule K (Set.Ico (B₁ i).1 (B₁ i).2))
      (Preorder.directSumDiagram fun j ↦ intervalModule K (Set.Ico (B₂ j).1 (B₂ j).2))
      zero_le_one :=
    directSumInterleaving fun _ ↦ hd_bar
  have hle : diagramBottleneckDist B₁ B₂ ≤ 1 :=
    (icoInterleaving_bounds_bottleneck B₁ (fun _ ↦ by norm_num [B₁])
      B₂ (fun _ ↦ by norm_num [B₂]) zero_le_one (Iso.refl _) (Iso.refl _) hd_sum).1
  have hge : 1 ≤ diagramBottleneckDist B₁ B₂ := by
    obtain ⟨m, hm⟩ := exists_pequiv_diagramBottleneckCost_eq B₁ B₂
    rw [← hm]
    refine le_trans ?_ (diagramBottleneckLeftCost_le_diagramBottleneckCost B₁ B₂ m ⟨0⟩)
    rcases hm0 : m ⟨0⟩ with _ | j
    · rw [diagramBottleneckLeftCost_of_eq_none _ _ _ hm0, dist_diagonalProj]
      dsimp [B₁]
      norm_num
    · rw [diagramBottleneckLeftCost_of_eq_some _ _ _ hm0, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp [B₁, B₂]
      norm_num
  exact ⟨⟨hd_sum⟩, le_antisymm hle hge⟩

end AlgebraicStability

end AlgebraicTopology.PersistentHomology.StabilityInterop
