module

public import PaperLib.GroupTheory.Automorphism.Outer
public import Mathlib.GroupTheory.Torsion
public import TauCeti.GroupTheory.SurfaceGroup.Basic

import PaperLib.GroupTheory.FreeGroup.FoxCalculus
import PaperLib.GroupTheory.LimitGroup.BiOrderability
import PaperLib.Topology.SurfaceMappingClass.SerreResolution
import PaperLib.Topology.SurfaceMappingClass.SurfaceGroupTorelli
import TauCeti.GroupTheory.SurfaceGroup.LowGenus

/-!
# Torsion-Freeness of the Closed Surface-Group Torelli Kernel (under standard Lean axioms)

Pure-proof under standard Lean axioms that `(MulAut.OutAut.toAbelianizationAut
(TauCeti.SurfaceGroup.Orientable g 0)).ker`
is torsion-free for every genus `g : ℕ`, with low-genus triviality (`g = 0`, `1`) and genus-`2`
infinitude.

## Main declarations

* `TauCeti.SurfaceGroup.Orientable.ker_toAbelianizationAut_zero_zero_eq_bot`
* `TauCeti.SurfaceGroup.Orientable.ker_toAbelianizationAut_one_zero_eq_bot`
* `TauCeti.SurfaceGroup.Orientable.isMulTorsionFree_ker_toAbelianizationAut_orientable_of_two_le`
* `TauCeti.SurfaceGroup.Orientable.isMulTorsionFree_ker_toAbelianizationAut_orientable_zero`
* `TauCeti.SurfaceGroup.Orientable.infinite_ker_toAbelianizationAut_orientable_two_zero`
-/

namespace TauCeti.SurfaceGroup.Orientable

section ClosedFoxHelpers

open _root_.MonoidAlgebra (of single mapDomainRingHom)
open FreeGroup (foxDeriv foxGroupDeriv)

private abbrev MA (H : Type*) := MonoidAlgebra ℤ H

private noncomputable abbrev aug (H : Type*) [Monoid H] := MonoidAlgebra.augmentation ℤ H

private theorem aug_of {G : Type*} [Monoid G] (g : G) : aug G (of ℤ G g) = 1 := by
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.augmentation_single]

private theorem mapDomain_of {G H : Type*} [Monoid G] [Monoid H] (f : G →* H) (g : G) :
    mapDomainRingHom ℤ f (of ℤ G g) = of ℤ H (f g) := by
  simp [mapDomainRingHom, MonoidAlgebra.of_apply]

private theorem mapDomain_comp {G H K : Type*} [Monoid G] [Monoid H] [Monoid K]
    (g : H →* K) (f : G →* H) (r : MA G) :
    mapDomainRingHom ℤ g (mapDomainRingHom ℤ f r) = mapDomainRingHom ℤ (g.comp f) r := by
  induction r using MonoidAlgebra.induction_on with
  | of _ => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | smul _ _ hr => rw [map_zsmul, map_zsmul, map_zsmul, hr]

private theorem aug_mapDomain {G H : Type*} [Monoid G] [Monoid H] (f : G →* H) (r : MA G) :
    aug H (mapDomainRingHom ℤ f r) = aug G r := by
  induction r using MonoidAlgebra.induction_on with
  | of g => rw [mapDomain_of, aug_of, aug_of]
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | smul _ _ hr => rw [map_zsmul, map_zsmul, map_zsmul, hr]

private theorem mapDomain_surj {G H : Type*} [Monoid G] [Monoid H]
    {f : G →* H} (hf : Function.Surjective f) : Function.Surjective (mapDomainRingHom ℤ f) := by
  intro y; induction y using MonoidAlgebra.induction_on with
  | of h => obtain ⟨g, rfl⟩ := hf h; exact ⟨of ℤ G g, mapDomain_of f g⟩
  | add _ _ h₁ h₂ => obtain ⟨x₁, rfl⟩ := h₁; obtain ⟨x₂, rfl⟩ := h₂; exact ⟨x₁ + x₂, map_add _ _ _⟩
  | smul c _ hy => obtain ⟨x, rfl⟩ := hy; exact ⟨c • x, map_zsmul _ _ _⟩

private noncomputable def foxD0 {G : Type*} [Group G] {m : ℕ} (gens : Fin m → G) :
    (Fin m → MA G) →ₗ[MA G] MA G where
  toFun v := ∑ j, v j * (of ℤ G (gens j) - 1)
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_assoc, Finset.mul_sum]

private noncomputable def semilinMat {G : Type*} [Group G] {m : ℕ}
    (σ : MA G →+* MA G) (M : Fin m → Fin m → MA G) : (Fin m → MA G) →ₛₗ[σ] (Fin m → MA G) where
  toFun v j := ∑ i, σ (v i) * M i j
  map_add' _ _ := funext fun _ ↦ by simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp [map_mul, mul_assoc, Finset.mul_sum]

private theorem foxD0_semilinMat {G : Type*} [Group G] {m : ℕ}
    (gens : Fin m → G) (θ : MulAut G) (M : Fin m → Fin m → MA G)
    (hM : ∀ i, ∑ j, M i j * (of ℤ G (gens j) - 1) = of ℤ G (θ (gens i)) - 1) (v : Fin m → MA G) :
    mapDomainRingHom ℤ θ.toMonoidHom (foxD0 gens v) =
      foxD0 gens (semilinMat (mapDomainRingHom ℤ θ.toMonoidHom) M v) := by
  change mapDomainRingHom ℤ θ.toMonoidHom (∑ i, v i * (of ℤ G (gens i) - 1)) =
    ∑ j, (∑ i, mapDomainRingHom ℤ θ.toMonoidHom (v i) * M i j) * (of ℤ G (gens j) - 1)
  rw [map_sum]; simp_rw [map_mul, map_sub, map_one, mapDomain_of, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hM i]; rfl

private theorem foxDeriv_sum {α : Type*} [Fintype α] (v : α → MA (FreeGroup α)) (k : α) :
    foxDeriv k (∑ j : α, v j * (of ℤ (FreeGroup α) (FreeGroup.of j) - 1)) = v k := by
  classical
  have ht (j : α) : foxDeriv k (v j * (of ℤ (FreeGroup α) (.of j) - 1)) =
      if j = k then v j else 0 := by
    rw [FreeGroup.foxDeriv_mul, map_sub, aug_of, map_one, sub_self, zero_smul, zero_add,
      map_sub, FreeGroup.foxDeriv_of_generator, FreeGroup.foxDeriv_one, sub_zero]
    split_ifs <;> simp
  rw [map_sum]; simp_rw [ht]; rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (by simp)]; simp

private noncomputable def augFoxDerivHom {α : Type*} (j : α) : FreeGroup α →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (aug (FreeGroup α) (foxGroupDeriv j u))
  map_one' := by simp
  map_mul' _ _ := by simp [FreeGroup.foxGroupDeriv_mul, ofAdd_add]

private def closedRelator (g : ℕ) : FreeGroup (OrientableGenerator g 0) :=
  orientableWord (fun i ↦ .of (.a i)) (fun i ↦ .of (.b i)) Fin.elim0

private def closedQuot (g : ℕ) : FreeGroup (OrientableGenerator g 0) →* Orientable g 0 :=
  FreeGroup.lift fun | .a i => a g 0 i | .b i => b g 0 i | .peripheral j => Fin.elim0 j

private theorem closedQuot_relator (g : ℕ) : closedQuot g (closedRelator g) = 1 := by
  rw [closedRelator, map_orientableWord,
    show (fun i ↦ closedQuot g (.of (.a i))) = a g 0 from funext fun _ ↦ FreeGroup.lift_apply_of,
    show (fun i ↦ closedQuot g (.of (.b i))) = b g 0 from funext fun _ ↦ FreeGroup.lift_apply_of,
    show (fun j ↦ closedQuot g (Fin.elim0 j)) = peripheral g 0 from funext fun j ↦ Fin.elim0 j]
  exact orientableWord_a_b_peripheral g 0

private theorem closedQuot_surjective (g : ℕ) : Function.Surjective (closedQuot g) := fun x ↦ by
  let f : Orientable g 0 →* (closedQuot g).range := Orientable.lift
    (fun i ↦ ⟨a g 0 i, .of (.a i), FreeGroup.lift_apply_of⟩)
    (fun i ↦ ⟨b g 0 i, .of (.b i), FreeGroup.lift_apply_of⟩) Fin.elim0 (Subtype.ext <| by
      change (closedQuot g).range.subtype (orientableWord _ _ _) = 1
      rw [map_orientableWord, show (fun j ↦ (closedQuot g).range.subtype (Fin.elim0 j)) =
        peripheral g 0 from funext fun j ↦ Fin.elim0 j]; exact orientableWord_a_b_peripheral g 0)
  have h : (closedQuot g).range.subtype.comp f = MonoidHom.id _ :=
    Orientable.hom_ext (fun _ ↦ by simp [f]) (fun _ ↦ by simp [f]) fun j ↦ Fin.elim0 j
  exact (show (f x).1 = x from DFunLike.congr_fun h x) ▸ (f x).2

private theorem exists_factor_closedQuot {g : ℕ} {H : Type*} [Group H]
    (f : FreeGroup (OrientableGenerator g 0) →* H) (hf : f (closedRelator g) = 1) :
    ∃ fG : Orientable g 0 →* H, fG.comp (closedQuot g) = f :=
  ⟨Orientable.lift (fun i ↦ f (.of (.a i))) (fun i ↦ f (.of (.b i))) Fin.elim0 (by
      rw [show (Fin.elim0 : Fin 0 → H) = f ∘ Fin.elim0 from funext fun j ↦ Fin.elim0 j]
      simpa [closedRelator, Function.comp_def] using (map_orientableWord f _ _ _).symm.trans hf),
    FreeGroup.ext_hom _ _ fun
      | .a i => by simp [closedQuot] | .b i => by simp [closedQuot] | .peripheral j => Fin.elim0 j⟩

private def orientableGenEquiv (g : ℕ) : Fin (2 * g) ≃ OrientableGenerator g 0 :=
  (finCongr (two_mul g)).trans <| finSumFinEquiv.symm.trans
    { toFun := Sum.elim OrientableGenerator.a OrientableGenerator.b
      invFun := fun | .a i => .inl i | .b i => .inr i | .peripheral j => Fin.elim0 j
      left_inv := fun | .inl _ => rfl | .inr _ => rfl
      right_inv := fun | .a _ => rfl | .b _ => rfl | .peripheral j => Fin.elim0 j }

private def heisenbergRelHom (g : ℕ) (hg : 1 ≤ g) :
    FreeGroup (OrientableGenerator g 0) →* TauCeti.HeisenbergGroup ℤ :=
  FreeGroup.lift fun
    | .a i => if i = ⟨0, hg⟩ then ⟨1, 0, 0⟩ else 1
    | .b i => if i = ⟨0, hg⟩ then ⟨0, 1, 0⟩ else 1
    | .peripheral j => Fin.elim0 j

private theorem heisenberg_comm (a b : TauCeti.HeisenbergGroup ℤ) :
    a⁻¹ * b⁻¹ * a * b = ⟨0, 0, a.x * b.y - b.x * a.y⟩ := by ext <;> simp; ring

private theorem heisenbergRelHom_relator {g : ℕ} (hg : 1 ≤ g) :
    heisenbergRelHom g hg (closedRelator g) = ⟨0, 0, 1⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  rw [closedRelator, orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one,
    List.ofFn_succ, List.prod_cons, map_mul]
  have hrest : heisenbergRelHom (m + 1) hg (List.ofFn fun i : Fin m ↦
      (FreeGroup.of (.a i.succ))⁻¹ * (FreeGroup.of (.b i.succ))⁻¹ *
        FreeGroup.of (.a i.succ) * FreeGroup.of (.b i.succ)).prod = 1 := by
    rw [map_list_prod, List.map_ofFn]; refine List.prod_eq_one fun _ hx ↦ ?_
    rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩; simp [heisenbergRelHom]
  rw [hrest, mul_one, map_mul, map_mul, map_mul, map_inv, map_inv]
  simp only [heisenbergRelHom, FreeGroup.lift_apply_of, show (0 : Fin (m + 1)) = ⟨0, hg⟩ from rfl,
    ↓reduceIte, heisenberg_comm]; ext <;> simp

private theorem foxGroupDeriv_relator_a0 {g : ℕ} (hg : 1 ≤ g) :
    foxGroupDeriv (OrientableGenerator.a (m := 0) ⟨0, hg⟩) (closedRelator g) =
      of ℤ (FreeGroup (OrientableGenerator g 0)) (FreeGroup.of (.a ⟨0, hg⟩))⁻¹ *
        (of ℤ (FreeGroup (OrientableGenerator g 0)) (FreeGroup.of (.b ⟨0, hg⟩))⁻¹ - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  rw [closedRelator, orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one,
    List.ofFn_succ, List.prod_cons, FreeGroup.foxGroupDeriv_mul]
  have h0 : ∀ {n : ℕ} (f : Fin n → FreeGroup (OrientableGenerator (m + 1) 0)),
      (∀ i, foxGroupDeriv (.a ⟨0, hg⟩) (f i) = 0) →
        foxGroupDeriv (.a ⟨0, hg⟩) (List.ofFn f).prod = 0 := by
    intro n; induction n with
    | zero => intro _ _; simp
    | succ _ ih => intro f hf; rw [List.ofFn_succ, List.prod_cons, FreeGroup.foxGroupDeriv_mul,
        hf 0, ih _ (fun i ↦ hf i.succ), mul_zero, add_zero]
  rw [h0 _ (fun _ ↦ by simp), mul_zero, add_zero, show (0 : Fin (m + 1)) = ⟨0, hg⟩ from rfl]
  have hba : OrientableGenerator.b (m := 0) (⟨0, hg⟩ : Fin (m + 1)) ≠ .a ⟨0, hg⟩ := by rintro ⟨⟩
  simp only [FreeGroup.foxGroupDeriv_mul, FreeGroup.foxGroupDeriv_inv,
    FreeGroup.foxGroupDeriv_of_self, FreeGroup.foxGroupDeriv_of_ne hba,
    mul_zero, add_zero, mul_one, _root_.map_mul, mul_sub]; abel

private theorem exists_relator_factor {g : ℕ} (hg : 1 ≤ g)
    {w : FreeGroup (OrientableGenerator g 0)} (hw : closedQuot g w = 1) :
    ∃ u : MA (Orientable g 0),
      (∀ x : OrientableGenerator g 0,
        mapDomainRingHom ℤ (closedQuot g) (foxGroupDeriv x w) =
          u * mapDomainRingHom ℤ (closedQuot g) (foxGroupDeriv x (closedRelator g))) ∧
      heisenbergRelHom g hg w = ⟨0, 0, aug (Orientable g 0) u⟩ := by
  let q := closedQuot g; let qR := mapDomainRingHom ℤ q; let η := heisenbergRelHom g hg
  let N : Subgroup (FreeGroup (OrientableGenerator g 0)) :=
    { carrier := {t | q t = 1 ∧ ∃ u : MA (Orientable g 0),
        (∀ x, qR (foxGroupDeriv x t) = u * qR (foxGroupDeriv x (closedRelator g))) ∧
        η t = ⟨0, 0, aug (Orientable g 0) u⟩}
      one_mem' := ⟨map_one _, 0, fun _ ↦ by simp, by simp [η]; rfl⟩
      mul_mem' := by
        rintro t₁ t₂ ⟨ht₁, u₁, h₁, hη₁⟩ ⟨ht₂, u₂, h₂, hη₂⟩
        refine ⟨by rw [map_mul, ht₁, ht₂, mul_one], u₁ + u₂, fun x ↦ ?_, ?_⟩
        · rw [FreeGroup.map_foxGroupDeriv_mul_of_map_left_eq_one qR x t₁ t₂
            (by rw [mapDomain_of, ht₁, map_one]), h₁ x, h₂ x, add_mul]
        · rw [map_mul, hη₁, hη₂, map_add]; ext <;> simp
      inv_mem' := by
        rintro t ⟨ht, u, h, hη⟩
        refine ⟨by rw [map_inv, ht, inv_one], -u, fun x ↦ ?_, ?_⟩
        · rw [FreeGroup.foxGroupDeriv_inv, map_mul, map_neg,
            show qR (of ℤ _ t⁻¹) = 1 by rw [mapDomain_of, map_inv, ht, inv_one, map_one],
            h x, neg_one_mul, neg_mul]
        · rw [map_inv, hη, map_neg]; ext <;> simp }
  have : N.Normal := ⟨by
    rintro t ⟨ht, u, h, hη⟩ s
    refine ⟨by rw [map_mul, map_mul, map_inv, ht, mul_one, mul_inv_cancel],
      of ℤ (Orientable g 0) (q s) * u, fun x ↦ ?_, ?_⟩
    · rw [FreeGroup.map_foxGroupDeriv_conj_of_map_eq_one qR x s t
        (by rw [mapDomain_of, ht, map_one]), mapDomain_of, h x, mul_assoc]
    · rw [map_mul, map_mul, map_inv, hη, map_mul, aug_of, one_mul]; ext <;> simp; ring⟩
  have hR : closedRelator g ∈ N :=
    ⟨closedQuot_relator g, 1, fun _ ↦ by simp, by rw [map_one]; exact heisenbergRelHom_relator hg⟩
  obtain ⟨f, hfq⟩ := exists_factor_closedQuot (QuotientGroup.mk' N)
    ((QuotientGroup.eq_one_iff _).mpr hR)
  have hwN : w ∈ N := (QuotientGroup.eq_one_iff w).mp <| by
    have h := DFunLike.congr_fun hfq w; simp only [MonoidHom.comp_apply] at h
    change QuotientGroup.mk' N w = 1; rw [← h, hw, map_one]
  exact hwN.2

private theorem ker_mapDomain_foxDeriv {g : ℕ} (hg : 1 ≤ g)
    {y : MA (FreeGroup (OrientableGenerator g 0))} (hy : mapDomainRingHom ℤ (closedQuot g) y = 0) :
    ∃ u : MA (Orientable g 0), ∀ x : OrientableGenerator g 0,
      mapDomainRingHom ℤ (closedQuot g) (foxDeriv x y) =
        u * mapDomainRingHom ℤ (closedQuot g) (foxGroupDeriv x (closedRelator g)) := by
  let F := FreeGroup (OrientableGenerator g 0)
  let q := closedQuot g; let qR := mapDomainRingHom ℤ q
  let sec (a : Orientable g 0) : F := Classical.choose (closedQuot_surjective g a)
  have hsec (a) : q (sec a) = a := Classical.choose_spec (closedQuot_surjective g a)
  let S : MA (Orientable g 0) →ₗ[ℤ] MA F :=
    (Finsupp.linearCombination ℤ fun a ↦ of ℤ F (sec a)).comp
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  have hmain : ∀ r : MA F, ∃ u : MA (Orientable g 0), ∀ x,
      qR (foxDeriv x (r - S (qR r))) = u * qR (foxGroupDeriv x (closedRelator g)) := fun r ↦ by
    induction r using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, fun _ ↦ by simp⟩
    | add _ _ h₁ h₂ =>
        rcases h₁ with ⟨u₁, hu₁⟩; rcases h₂ with ⟨u₂, hu₂⟩
        exact ⟨u₁ + u₂, fun x ↦ by
          rw [map_add, map_add, add_sub_add_comm, map_add, map_add, hu₁ x, hu₂ x, add_mul]⟩
    | single f c =>
        let w : F := (sec (q f))⁻¹ * f
        obtain ⟨uw, huw, _⟩ := exists_relator_factor hg (show q w = 1 by simp [w, hsec])
        have hS : S (qR (single f c)) = c • of ℤ F (sec (q f)) := by
          change Finsupp.linearCombination ℤ _ ((MonoidAlgebra.mapDomain q (single f c)).coeff) = _
          rw [MonoidAlgebra.mapDomain_single]; exact Finsupp.linearCombination_single ℤ c (q f)
        have hdiff : single f c - S (qR (single f c)) =
            c • (of ℤ F (sec (q f)) * (of ℤ F w - 1)) := by
          rw [hS, mul_sub, mul_one, ← map_mul, mul_inv_cancel_left, smul_sub]
          simp only [MonoidAlgebra.smul_of]
        refine ⟨c • (of ℤ (Orientable g 0) (q f) * uw), fun x ↦ ?_⟩
        rw [hdiff, map_zsmul, map_zsmul, FreeGroup.foxDeriv_mul, map_sub, aug_of, map_one,
          sub_self, zero_smul, zero_add, map_sub, FreeGroup.foxDeriv_of, FreeGroup.foxDeriv_one,
          sub_zero, map_mul, mapDomain_of, hsec, huw x, ← mul_assoc, smul_mul_assoc]
  have h := hmain y; rwa [show qR y = 0 from hy, map_zero, sub_zero] at h

private noncomputable def closedFoxD1 (g : ℕ) :
    (Fin 1 → MA (Orientable g 0)) →ₗ[MA (Orientable g 0)] (Fin (2 * g) → MA (Orientable g 0)) where
  toFun u j := u 0 * mapDomainRingHom ℤ (closedQuot g)
    (foxGroupDeriv (orientableGenEquiv g j) (closedRelator g))
  map_add' _ _ := funext fun _ ↦ by simp [add_mul]
  map_smul' _ _ := funext fun _ ↦ by simp [mul_assoc]

private theorem closedFoxD1_injective {g : ℕ} (hg : 2 ≤ g) :
    Function.Injective (closedFoxD1 g) := by
  have hg1 : 1 ≤ g := by omega
  obtain ⟨_, _⟩ := (isFullyResiduallyFree_zero hg).isBiOrderable.isLeftOrderable
  have : TwoUniqueProds (Orientable g 0) := TwoUniqueProds.of_covariant_right
  have : UniqueProds (Orientable g 0) := TwoUniqueProds.toUniqueProds _
  let q := closedQuot g; let qR := mapDomainRingHom ℤ q; let eGen := orientableGenEquiv g
  intro u₁ u₂ hu
  have h0 : (u₁ 0 - u₂ 0) * qR (foxGroupDeriv (.a ⟨0, hg1⟩) (closedRelator g)) = 0 := by
    have hj := congrFun hu (eGen.symm (.a ⟨0, hg1⟩))
    change u₁ 0 * qR (foxGroupDeriv (eGen (eGen.symm _)) _) =
      u₂ 0 * qR (foxGroupDeriv (eGen (eGen.symm _)) _) at hj
    rw [Equiv.apply_symm_apply] at hj; rw [sub_mul, hj, sub_self]
  have hne : qR (foxGroupDeriv (.a ⟨0, hg1⟩) (closedRelator g)) ≠ 0 := fun hz ↦ by
    rw [foxGroupDeriv_relator_a0 hg1, map_mul, map_sub, map_one, mapDomain_of, mapDomain_of] at hz
    have hsub0 : of ℤ (Orientable g 0) (b g 0 ⟨0, hg1⟩)⁻¹ - 1 = 0 := by
      have hm := congrArg (of ℤ (Orientable g 0) (q (.of (.a ⟨0, hg1⟩))) * ·) hz
      rwa [mul_zero, ← mul_assoc, ← map_mul, map_inv, mul_inv_cancel, map_one, one_mul, map_inv,
        show q (.of (.b ⟨0, hg1⟩)) = b g 0 ⟨0, hg1⟩ from FreeGroup.lift_apply_of] at hm
    have hb1 : (b g 0 ⟨0, hg1⟩)⁻¹ ≠ 1 := fun h ↦ by
      simpa using congrArg
        (fun t ↦ Multiplicative.toAdd (cappedHomologyHom g 0 t) (.inr ⟨0, hg1⟩)) (inv_eq_one.mp h)
    have hc := congrArg (fun r : MA (Orientable g 0) ↦ r.coeff 1) (sub_eq_zero.mp hsub0)
    rw [MonoidAlgebra.one_def, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hb1.symm] at hc
    omega
  funext i; fin_cases i; exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hne)

private theorem not_exists_prime_aut_orientable_zero {g : ℕ} (hg : 2 ≤ g)
    {p : ℕ} (hp : p.Prime) {φ : MulAut (Orientable g 0)} {w : Orientable g 0}
    (hφ_out : φ ∉ MulAut.innerAut (Orientable g 0)) (hφw : φ w = w) (hφp : φ ^ p = MulAut.conj w)
    (hφ_hom : ∀ u : Orientable g 0, cappedHomologyHom g 0 (φ u) = cappedHomologyHom g 0 u)
    (hφ_ab : ∀ u : Orientable g 0, u⁻¹ * φ u ∈ commutator (Orientable g 0)) : False := by
  have hg1 : 1 ≤ g := by omega
  have hE_tf := isMulTorsionFree_cyclicExt (isFullyResiduallyFree_zero hg).isResiduallyFree
    (center_eq_bot_of_zero hg) hp hφ_out hφp hφ_ab
  let F := FreeGroup (OrientableGenerator g 0); let G := Orientable g 0
  let q : F →* G := closedQuot g; let qR := mapDomainRingHom ℤ q
  let R_rel : F := closedRelator g; let eGen := orientableGenEquiv g
  have : Fintype (OrientableGenerator g 0) := Fintype.ofEquiv (Fin (2 * g)) eGen
  have : DecidableEq (OrientableGenerator g 0) := fun a b ↦
    decidable_of_iff (eGen.symm a = eGen.symm b) eGen.symm.injective.eq_iff
  have hsumE (f : OrientableGenerator g 0 → MA G) :
      ∑ j : Fin (2 * g), f (eGen j) = ∑ x : OrientableGenerator g 0, f x :=
    Fintype.sum_equiv eGen _ f fun _ ↦ rfl
  let gens (j : Fin (2 * g)) : G := q (.of (eGen j))
  have hfox (t : F) : ∑ j : Fin (2 * g), qR (foxGroupDeriv (eGen j) t) * (of ℤ G (gens j) - 1) =
      of ℤ G (q t) - 1 := by
    simp_rw [gens, ← mapDomain_of q]
    rw [hsumE (fun x ↦ qR (foxGroupDeriv x t) * (qR (of ℤ F (.of x)) - 1)),
      FreeGroup.sum_map_foxGroupDeriv_mul_sub_one qR t, mapDomain_of]
  let d0 := foxD0 gens; let d1 := closedFoxD1 g
  have hq_surj := closedQuot_surjective g
  have hgen (x : G) : ∃ y, d0 y = of ℤ G x - 1 := by
    obtain ⟨t, rfl⟩ := hq_surj x; exact ⟨fun j ↦ qR (foxGroupDeriv (eGen j) t), hfox t⟩
  have hex1 : LinearMap.range d1 = LinearMap.ker d0 := by
    ext v; constructor
    · rintro ⟨u, rfl⟩; rw [LinearMap.mem_ker]
      change ∑ j, u 0 * qR (foxGroupDeriv (eGen j) R_rel) * (of ℤ G (gens j) - 1) = 0
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hfox R_rel, closedQuot_relator g, map_one, sub_self, mul_zero]
    · intro hv
      have hqR_surj := mapDomain_surj hq_surj
      let vhat (j : Fin (2 * g)) : MA F := Classical.choose (hqR_surj (v j))
      have hvhat (j) : qR (vhat j) = v j := Classical.choose_spec (hqR_surj (v j))
      let y := ∑ j : Fin (2 * g), vhat j * (of ℤ F (.of (eGen j)) - 1)
      have hy0 : qR y = 0 := by
        rw [show qR y = d0 v by
          change qR (∑ j, _) = _; rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [map_mul, map_sub, map_one, hvhat j, mapDomain_of]]
        exact LinearMap.mem_ker.mp hv
      obtain ⟨u, hu⟩ := ker_mapDomain_foxDeriv hg1 hy0
      refine ⟨fun _ ↦ u, funext fun j ↦ ?_⟩
      have hval := hu (eGen j)
      rw [show y = ∑ x : OrientableGenerator g 0, vhat (eGen.symm x) * (of ℤ F (.of x) - 1) by
        simpa [y] using Fintype.sum_equiv eGen (fun k ↦ vhat k * (of ℤ F (.of (eGen k)) - 1))
          (fun x ↦ vhat (eGen.symm x) * (of ℤ F (.of x) - 1)) fun _ ↦ by simp,
        foxDeriv_sum, Equiv.symm_apply_apply, hvhat j] at hval
      exact hval.symm
  let sec (x : G) : F := Classical.choose (hq_surj x)
  have hsec (x : G) : q (sec x) = x := Classical.choose_spec (hq_surj x)
  let φhat : F →* F := FreeGroup.lift fun x ↦ sec (φ (q (.of x)))
  have hqφ_hom : q.comp φhat = φ.toMonoidHom.comp q := FreeGroup.ext_hom _ _ fun _ ↦ by
    simp [φhat, hsec]
  have hqφ (t : F) : q (φhat t) = φ (q t) := DFunLike.congr_fun hqφ_hom t
  let φR := mapDomainRingHom ℤ φ.toMonoidHom
  have hqRφ (r : MA F) : qR (mapDomainRingHom ℤ φhat r) = φR (qR r) := by
    rw [mapDomain_comp, mapDomain_comp, hqφ_hom]
  let M (i j : Fin (2 * g)) : MA G := qR (foxGroupDeriv (eGen j) (φhat (.of (eGen i))))
  let τ1 := semilinMat φR M
  have hτ1_aug (i j : Fin (2 * g)) : aug G (τ1 (Pi.single i 1) j) = if i = j then 1 else 0 := by
    change aug G (∑ k, φR ((Pi.single i (1 : MA G) : Fin (2 * g) → MA G) k) * M k j) = _
    rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (by simp)]
    simp only [Pi.single_eq_same, map_one, one_mul, M, qR, aug_mapDomain]
    have hR1 : augFoxDerivHom (eGen j) R_rel = 1 := by
      rw [show R_rel = closedRelator g from rfl, closedRelator, map_orientableWord,
        orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one]
      refine List.prod_eq_one fun _ hx ↦ ?_; rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩
      rw [mul_right_comm _ _ (augFoxDerivHom _ _), mul_assoc (_⁻¹), inv_mul_cancel, mul_one,
        inv_mul_cancel]
    obtain ⟨fJ, hfJ⟩ := exists_factor_closedQuot (augFoxDerivHom (eGen j)) hR1
    have hfJ_q : ∀ t, fJ (q t) = augFoxDerivHom (eGen j) t := DFunLike.congr_fun hfJ
    have h1 : fJ ((gens i)⁻¹ * φ (gens i)) = 1 :=
      Group.Abelianization.commutator_le_ker fJ (hφ_ab (gens i))
    rw [map_mul, map_inv, inv_mul_eq_one, show φ (gens i) = q (φhat (.of (eGen i))) from
      (hqφ _).symm, hfJ_q, hfJ_q] at h1
    have h2 : aug F (foxGroupDeriv (eGen j) (φhat (.of (eGen i)))) =
        aug F (foxGroupDeriv (eGen j) (.of (eGen i))) := congrArg Multiplicative.toAdd h1.symm
    rw [h2, FreeGroup.foxGroupDeriv_of]; by_cases hij : i = j <;> simp [hij]
  obtain ⟨uφ, huφ_fox, huφ_heis⟩ := exists_relator_factor hg1
    (by rw [hqφ, closedQuot_relator g, map_one])
  let τ2 : (Fin 1 → MA G) →ₛₗ[φR] (Fin 1 → MA G) :=
    { toFun := fun u _ ↦ φR (u 0) * uφ
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [map_add, add_mul]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [map_mul, mul_assoc] }
  have hτ1 (u : Fin 1 → MA G) : τ1 (d1 u) = d1 (τ2 u) := funext fun j ↦ by
    change ∑ i, φR (u 0 * qR (foxGroupDeriv (eGen i) R_rel)) * M i j =
      (φR (u 0) * uφ) * qR (foxGroupDeriv (eGen j) R_rel)
    simp_rw [map_mul, mul_assoc, ← Finset.mul_sum, ← hqRφ]; congr 1
    rw [hsumE (fun x ↦ qR (mapDomainRingHom ℤ φhat (foxGroupDeriv x R_rel)) *
      qR (foxGroupDeriv (eGen j) (φhat (.of x))))]
    simp_rw [← map_mul, ← map_sum, show ∀ x, φhat (.of x) = sec (φ (q (.of x))) from fun _ ↦
      FreeGroup.lift_apply_of]
    rw [← FreeGroup.foxGroupDeriv_lift (fun x ↦ sec (φ (q (.of x)))) R_rel (eGen j),
      huφ_fox (eGen j)]
  have hτ2_aug (i j : Fin 1) : aug G (τ2 (Pi.single i 1) j) = if i = j then 1 else 0 := by
    fin_cases i; fin_cases j; change aug G (φR 1 * uφ) = 1; rw [map_one, one_mul]
    let pxy : TauCeti.HeisenbergGroup ℤ →* Multiplicative (ℤ × ℤ) :=
      { toFun := fun h ↦ .ofAdd (h.x, h.y), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    let cxy : Multiplicative (Fin g ⊕ Fin g → ℤ) →* Multiplicative (ℤ × ℤ) :=
      { toFun := fun v ↦ .ofAdd (Multiplicative.toAdd v (.inl ⟨0, hg1⟩),
          Multiplicative.toAdd v (.inr ⟨0, hg1⟩)), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have hqa (k : Fin g) : q (.of (.a k)) = a g 0 k := FreeGroup.lift_apply_of
    have hqb (k : Fin g) : q (.of (.b k)) = b g 0 k := FreeGroup.lift_apply_of
    have hηxy : pxy.comp (heisenbergRelHom g hg1) = cxy.comp ((cappedHomologyHom g 0).comp q) :=
      FreeGroup.ext_hom _ _ fun
        | .a k => by
            change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
            by_cases hk : k = ⟨0, hg1⟩
            · subst hk; simp [heisenbergRelHom, hqa]
            · simp [heisenbergRelHom, hqa, hk, Ne.symm hk]
        | .b k => by
            change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
            by_cases hk : k = ⟨0, hg1⟩
            · subst hk; simp [heisenbergRelHom, hqb]
            · simp [heisenbergRelHom, hqb, hk, Ne.symm hk]
        | .peripheral k => Fin.elim0 k
    have hxy (t : F) := Prod.mk.inj (Multiplicative.ofAdd.injective (DFunLike.congr_fun hηxy t))
    have hη_rel : heisenbergRelHom g hg1 (φhat R_rel) = heisenbergRelHom g hg1 R_rel := by
      rw [show R_rel = closedRelator g from rfl, closedRelator, map_orientableWord,
        map_orientableWord, map_orientableWord]
      simp only [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one]
      exact congrArg List.prod <| congrArg List.ofFn <| funext fun _ ↦ by
        simp only [heisenberg_comm, (hxy _).1, (hxy _).2, MonoidHom.comp_apply, hqφ, hφ_hom]
    rw [hη_rel, heisenbergRelHom_relator hg1] at huφ_heis
    exact (congrArg TauCeti.HeisenbergGroup.z huφ_heis).symm
  have hchi := euler_char_eq_zero_of_torsionFree_cyclicExt φ w p hp hφw hφp hE_tf
    d0 d1 (fun _ ↦ by simp [d0, foxD0, map_sum, map_mul, map_sub]) hgen (closedFoxD1_injective hg)
    hex1 τ1 τ2 (foxD0_semilinMat gens φ M fun i ↦ by rw [hfox, hqφ]) hτ1 hτ1_aug hτ2_aug
  omega

private lemma isMulTorsionFree_ker_of_eq_bot {G : Type*} [Group G]
    (h : (MulAut.OutAut.toAbelianizationAut G).ker = ⊥) :
    IsMulTorsionFree (MulAut.OutAut.toAbelianizationAut G).ker := by
  have h1 : ∀ z : (MulAut.OutAut.toAbelianizationAut G).ker, z.1 = 1 := fun z ↦
    Subgroup.mem_bot.mp ((SetLike.ext_iff.mp h z.1).mp z.2)
  have : Subsingleton (MulAut.OutAut.toAbelianizationAut G).ker :=
    ⟨fun x y ↦ Subtype.ext ((h1 x).trans (h1 y).symm)⟩
  exact isMulTorsionFree_iff_not_isOfFinOrder.mpr fun x hx _ ↦ hx (Subsingleton.elim x 1)

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

end ClosedFoxHelpers

end TauCeti.SurfaceGroup.Orientable

public section

namespace TauCeti.SurfaceGroup.Orientable

/-- On the sphere group `Orientable 0 0`, the outer abelianization-action kernel
`(MulAut.OutAut.toAbelianizationAut (Orientable 0 0)).ker` is trivial. -/
theorem ker_toAbelianizationAut_zero_zero_eq_bot :
    (MulAut.OutAut.toAbelianizationAut (Orientable 0 0)).ker = ⊥ := by
  have : Subsingleton (MulAut (Orientable 0 0)) :=
    ⟨fun _ _ ↦ MulEquiv.ext fun _ ↦ Subsingleton.elim _ _⟩
  have : Subsingleton (MulAut.OutAut (Orientable 0 0)) := ⟨fun x y ↦ by
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨ψ, rfl⟩ := QuotientGroup.mk_surjective y; rw [Subsingleton.elim φ ψ]⟩
  rw [Subgroup.eq_bot_iff_forall]; exact fun x _ ↦ Subsingleton.elim x 1

/-- On the torus group `Orientable 1 0`, the outer abelianization-action kernel
`(MulAut.OutAut.toAbelianizationAut (Orientable 1 0)).ker` is trivial. -/
theorem ker_toAbelianizationAut_one_zero_eq_bot :
    (MulAut.OutAut.toAbelianizationAut (Orientable 1 0)).ker = ⊥ := by
  have hinj : Function.Injective (Group.Abelianization.of (G := Orientable 1 0)) := by
    let desc := Group.Abelianization.lift torusEquiv.toMonoidHom
    exact Function.Injective.of_comp (f := desc) <| by
      change Function.Injective (Group.Abelianization.lift.symm desc)
      rw [Group.Abelianization.lift.symm_apply_apply]; exact torusEquiv.injective
  rw [Subgroup.eq_bot_iff_forall]; intro x hx
  obtain ⟨φ, rfl⟩ := MulAut.outAutMk_surjective (Orientable 1 0) x
  rw [MonoidHom.mem_ker, MulAut.outAutMk_apply, MulAut.OutAut.toAbelianizationAut_mk] at hx
  have hφ1 : φ = 1 := MulEquiv.ext fun u ↦ hinj <| by
    simpa [Group.abelianizationCongr_of] using DFunLike.congr_fun hx (.of u)
  rw [hφ1, map_one]

/-- For every closed orientable surface group `Orientable g 0` of genus `g ≥ 2`, the outer
abelianization-action kernel `(MulAut.OutAut.toAbelianizationAut (Orientable g 0)).ker` is
torsion-free. -/
theorem isMulTorsionFree_ker_toAbelianizationAut_orientable_of_two_le {g : ℕ} (hg : 2 ≤ g) :
    IsMulTorsionFree (MulAut.OutAut.toAbelianizationAut (Orientable g 0)).ker := by
  by_contra hnot
  rw [isMulTorsionFree_iff_not_isOfFinOrder] at hnot; push Not at hnot
  obtain ⟨x, hx1, hfin⟩ := hnot
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd fun h1 ↦ hx1 (orderOf_eq_one_iff.mp h1)
  let y : (MulAut.OutAut.toAbelianizationAut (Orientable g 0)).ker := x ^ (orderOf x / p)
  have hyp : y ^ p = 1 := by
    change (x ^ (orderOf x / p)) ^ p = 1
    rw [← pow_mul, Nat.div_mul_cancel hdvd, pow_orderOf_eq_one]
  have hy1 : y ≠ 1 := fun h ↦ Nat.not_dvd_of_pos_of_lt
    (Nat.div_pos (Nat.le_of_dvd hfin.orderOf_pos hdvd) hp.pos)
    (Nat.div_lt_self hfin.orderOf_pos hp.one_lt) (orderOf_dvd_of_pow_eq_one h)
  obtain ⟨φ, hφ⟩ := MulAut.outAutMk_surjective (Orientable g 0) y.1
  have hφ_out : φ ∉ MulAut.innerAut (Orientable g 0) := fun hin ↦
    hy1 (Subtype.ext (hφ.symm.trans ((QuotientGroup.eq_one_iff _).mpr hin)))
  have hφp_out : MulAut.outAutMk (Orientable g 0) (φ ^ p) = 1 := by
    rw [map_pow, hφ]; exact congrArg Subtype.val hyp
  obtain ⟨w, hw⟩ := MulAut.mem_innerAut_iff.mp ((QuotientGroup.eq_one_iff _).mp hφp_out)
  have hφ_congr : φ.abelianizationCongr = 1 := by
    have hy_ker : MulAut.OutAut.toAbelianizationAut (Orientable g 0) y.1 = 1 := y.2
    rwa [← hφ, MulAut.outAutMk_apply, MulAut.OutAut.toAbelianizationAut_mk] at hy_ker
  have hφ_ab (u : Orientable g 0) : u⁻¹ * φ u ∈ commutator (Orientable g 0) := by
    have hof : Group.Abelianization.of (φ u) = Group.Abelianization.of u := by
      simpa [Group.abelianizationCongr_of] using DFunLike.congr_fun hφ_congr (.of u)
    exact Group.Abelianization.ker_of (Orientable g 0) ▸
      MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hof, inv_mul_cancel])
  have hφ_hom (u : Orientable g 0) : cappedHomologyHom g 0 (φ u) = cappedHomologyHom g 0 u := by
    have h1 : cappedHomologyHom g 0 (u⁻¹ * φ u) = 1 :=
      Group.Abelianization.commutator_le_ker (cappedHomologyHom g 0) (hφ_ab u)
    rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at h1
  exact not_exists_prime_aut_orientable_zero hg hp hφ_out
    (apply_eq_self_of_pow_eq_conj (center_eq_bot_of_zero hg) hw.symm) hw.symm hφ_hom hφ_ab

/-- For every genus `g : ℕ`, the outer abelianization-action kernel
`(MulAut.OutAut.toAbelianizationAut (Orientable g 0)).ker` of the closed orientable surface group
`Orientable g 0` is torsion-free. -/
theorem isMulTorsionFree_ker_toAbelianizationAut_orientable_zero (g : ℕ) :
    IsMulTorsionFree (MulAut.OutAut.toAbelianizationAut (Orientable g 0)).ker :=
  match g with
  | 0 => isMulTorsionFree_ker_of_eq_bot ker_toAbelianizationAut_zero_zero_eq_bot
  | 1 => isMulTorsionFree_ker_of_eq_bot ker_toAbelianizationAut_one_zero_eq_bot
  | _ + 2 => isMulTorsionFree_ker_toAbelianizationAut_orientable_of_two_le (by omega)

/-- The outer abelianization-action kernel
`(MulAut.OutAut.toAbelianizationAut (Orientable 2 0)).ker` of the closed genus-`2` orientable
surface group is infinite. -/
theorem infinite_ker_toAbelianizationAut_orientable_two_zero :
    Infinite (MulAut.OutAut.toAbelianizationAut (Orientable 2 0)).ker := by
  have hmem (z : Multiplicative ℤ) :
      (genusTwoWaistHom 0 z).1.1 ∈ (MulAut.OutAut.toAbelianizationAut (Orientable 2 0)).ker := by
    let n : ℤ := Multiplicative.toAdd z
    change MulAut.OutAut.toAbelianizationAut (Orientable 2 0)
        (MulAut.outAutMk (Orientable 2 0) (genusTwoWaistAut 0 n)) = 1
    rw [MulAut.outAutMk_apply, MulAut.OutAut.toAbelianizationAut_mk]
    apply MulEquiv.toMonoidHom_injective; apply Group.Abelianization.hom_ext
    refine Orientable.hom_ext (fun i ↦ ?_) (fun i ↦ ?_) fun j ↦ Fin.elim0 j
    · rcases fin_two_cases i with rfl | rfl <;> simp
    · rcases fin_two_cases i with rfl | rfl <;> simp
  let f : Multiplicative ℤ → (MulAut.OutAut.toAbelianizationAut (Orientable 2 0)).ker :=
    fun z ↦ ⟨(genusTwoWaistHom 0 z).1.1, hmem z⟩
  refine Infinite.of_injective f fun z₁ z₂ h ↦ injective_genusTwoWaistHom 0 ?_
  have hval : (f z₁).1 = (f z₂).1 := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext hval)

end TauCeti.SurfaceGroup.Orientable
