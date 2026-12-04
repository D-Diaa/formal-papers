module

public import PaperLib.NumberTheory.LocalField.IwahoriSymmetricOrbit

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.SquareClass
import TauCeti.NumberTheory.LocalField.Squares

/-!
# Existence of Iwahori Symmetric Orbit Representatives

Existence and uniqueness of canonical monomial representatives for congruence orbits of
nondegenerate symmetric matrices over a non-dyadic non-archimedean local field under the
Iwahori subgroup $\Gamma_0 \le \mathrm{GL}_n(\mathcal{O}_F)$ (Hironaka–Sato, Theorem 2.1).

## Main declarations

* `IsNonarchimedeanLocalField.exists_iwahoriRepIndex`: every nondegenerate symmetric matrix
  $Y \in S_n(F)$ belongs to the Iwahori congruence orbit of an admissible monomial representative
  $S(\sigma, h, \varepsilon)$.
* `IsNonarchimedeanLocalField.existsUnique_iwahoriRepIndex`: bundled existence and uniqueness of
  the admissible representative index $(\sigma, h, \varepsilon)$ for every $Y \in S_n(F)$.
* `IsNonarchimedeanLocalField.nondegSymSet_eq_iUnion_iwahoriOrbitSet`: orbit-partition identity
  expressing $S_n(F)$ as the union of the Iwahori congruence orbits of all admissible
  representatives $S(\sigma, h, \varepsilon)$.
-/

open IsLocalRing Multiplicative Set
open scoped ValuativeRel IsNonarchimedeanLocalField Matrix

namespace IsNonarchimedeanLocalField

public section

section Classification

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem perm_apply_apply_of_mul_self_eq_one {α : Type*} {σ : Equiv.Perm α}
    (hσ : σ * σ = 1) (i : α) : σ (σ i) = i :=
  Equiv.Perm.ext_iff.mp hσ i

private theorem mem_maximalIdeal_iff_coe_mem_valuationBall_one {x : 𝒪[F]} :
    x ∈ 𝓂[F] ↔ (x : F) ∈ TauCeti.valuationBall F 1 := by
  have h := TauCeti.image_maximalIdeal_pow_eq_valuationBall (K := F) 1
  simp only [pow_one, Nat.cast_one] at h
  rw [← h]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy⟩

private theorem isUnit_integer_iff_coe_mem_valuationSphere_zero {x : 𝒪[F]} :
    IsUnit x ↔ (x : F) ∈ TauCeti.valuationSphere F 0 := by
  rw [← notMem_maximalIdeal, mem_maximalIdeal_iff_coe_mem_valuationBall_one,
    TauCeti.valuationSphere_eq_sdiff, Set.mem_sdiff, TauCeti.valuationBall_zero, zero_add]
  exact ⟨fun h ↦ ⟨x.2, h⟩, fun h ↦ h.2⟩

private def unipGL {R : Type*} [CommRing R] {n : ℕ} (N : Matrix (Fin n) (Fin n) R)
    (hsq : N * N = 0) : GL (Fin n) R where
  val := 1 + N
  inv := 1 - N
  val_inv := by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hsq]; abel
  inv_val := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hsq]; abel

private theorem unipGL_mem_iwahoriSubgroup {n : ℕ} (N : Matrix (Fin n) (Fin n) 𝒪[F])
    (hsq : N * N = 0) (hlow : ∀ i j : Fin n, j < i → N i j ∈ 𝓂[F]) :
    unipGL N hsq ∈ iwahoriSubgroup F n := by
  rw [mem_iwahoriSubgroup_iff]
  intro i j hji
  change (1 + N) i j ∈ 𝓂[F]
  rw [Matrix.add_apply, Matrix.one_apply_ne hji.ne', zero_add]
  exact hlow i j hji

private def diagGL {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → Rˣ) : GL (Fin n) R where
  val := Matrix.diagonal fun i ↦ (d i : R)
  inv := Matrix.diagonal fun i ↦ ((d i)⁻¹ : Rˣ)
  val_inv := by simp [Matrix.diagonal_mul_diagonal]
  inv_val := by simp [Matrix.diagonal_mul_diagonal]

private theorem diagGL_mem_iwahoriSubgroup {n : ℕ} (d : Fin n → 𝒪[F]ˣ) :
    diagGL d ∈ iwahoriSubgroup F n := by
  rw [mem_iwahoriSubgroup_iff]
  intro i j hji
  change Matrix.diagonal (fun k ↦ (d k : 𝒪[F])) i j ∈ 𝓂[F]
  rw [Matrix.diagonal_apply_ne _ hji.ne']; exact Ideal.zero_mem _

private def liftIwahoriMat {R : Type*} [CommRing R] {n m : ℕ} {U : Finset (Fin n)}
    (e : Fin m ≃o U) (A : Matrix (Fin m) (Fin m) R) : Matrix (Fin n) (Fin n) R :=
  fun i j ↦
    if hi : i ∈ U then
      if hj : j ∈ U then A (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩) else 0
    else if i = j then 1 else 0

private theorem liftIwahoriMat_mul {R : Type*} [CommRing R] {n m : ℕ} {U : Finset (Fin n)}
    (e : Fin m ≃o U) (A B : Matrix (Fin m) (Fin m) R) :
    liftIwahoriMat e A * liftIwahoriMat e B = liftIwahoriMat e (A * B) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ U
  · by_cases hj : j ∈ U
    · simp only [liftIwahoriMat, hi, hj, ↓reduceDIte, Matrix.mul_apply]
      have hsumU : (∑ k : Fin n,
          (if hk : k ∈ U then A (e.symm ⟨i, hi⟩) (e.symm ⟨k, hk⟩) else 0) *
            (if hk : k ∈ U then B (e.symm ⟨k, hk⟩) (e.symm ⟨j, hj⟩)
              else if k = j then 1 else 0)) =
          ∑ k ∈ U.attach,
            A (e.symm ⟨i, hi⟩) (e.symm k) * B (e.symm k) (e.symm ⟨j, hj⟩) := by
        rw [← Finset.sum_subset (Finset.subset_univ U) (fun k _ hk ↦ by simp [hk]),
          ← Finset.sum_attach U]
        refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
        simp [hk]
      rw [hsumU]
      exact (Equiv.sum_comp e.toEquiv.symm
        (fun x ↦ A (e.symm ⟨i, hi⟩) x * B x (e.symm ⟨j, hj⟩)))
    · simp only [liftIwahoriMat, hi, hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k ∈ U
      · simp [hk]
      · simp [hk]
  · simp only [liftIwahoriMat, hi, ↓reduceDIte]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hk; rw [ite_eq_right_iff.mpr fun hik ↦ (hk hik.symm).elim, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem liftIwahoriMat_one {R : Type*} [CommRing R] {n m : ℕ} {U : Finset (Fin n)}
    (e : Fin m ≃o U) : liftIwahoriMat e (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  simp only [liftIwahoriMat, Matrix.one_apply]
  by_cases hi : i ∈ U
  · by_cases hj : j ∈ U
    · simp only [hi, hj, ↓reduceDIte, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [hi, hj, hne]
  · simp [hi]

private noncomputable def liftIwahoriGL {n m : ℕ} {U : Finset (Fin n)} (e : Fin m ≃o U)
    (g : GL (Fin m) 𝒪[F]) : GL (Fin n) 𝒪[F] where
  val := liftIwahoriMat e g.val
  inv := liftIwahoriMat e (g⁻¹).val
  val_inv := by rw [liftIwahoriMat_mul, g.mul_inv, liftIwahoriMat_one]
  inv_val := by rw [liftIwahoriMat_mul, g.inv_mul, liftIwahoriMat_one]

private theorem liftIwahoriGL_mem_iwahoriSubgroup {n m : ℕ} {U : Finset (Fin n)}
    (e : Fin m ≃o U) {g : GL (Fin m) 𝒪[F]} (hg : g ∈ iwahoriSubgroup F m) :
    liftIwahoriGL e g ∈ iwahoriSubgroup F n := by
  rw [mem_iwahoriSubgroup_iff]
  intro i j hji
  change liftIwahoriMat e g.val i j ∈ 𝓂[F]
  dsimp [liftIwahoriMat]
  by_cases hi : i ∈ U
  · by_cases hj : j ∈ U
    · simp only [hi, hj, ↓reduceDIte]
      have hlt_sub : (⟨j, hj⟩ : U) < ⟨i, hi⟩ := hji
      exact (mem_iwahoriSubgroup_iff.mp hg) _ _ (e.symm.lt_iff_lt.mpr hlt_sub)
    · simp [hi, hj]
  · simp [hi, hji.ne']

private theorem iwahori_block_descent {δ : 𝒪[F]ˣ} {ϖ : Fˣ} {n m : ℕ}
    {U : Finset (Fin n)} (e : Fin m ≃o U) {Y₂ : symSubmodule F n} (hY₂ : Y₂ ∈ nondegSymSet F n)
    {σ_c : Equiv.Perm (Fin n)} {h_c : Fin n → ℤ} {ε_c : Fin n → 𝒪[F]ˣ}
    (hσc : σ_c * σ_c = 1) (hσc_U : ∀ i ∈ U, σ_c i = i)
    (hhc : ∀ i ∉ U, h_c (σ_c i) = h_c i)
    (hεc : ∀ i ∉ U, ε_c i = 1 ∨ ε_c i = δ)
    (hεc_ne : ∀ i ∉ U, σ_c i ≠ i → ε_c i = 1)
    (hout : ∀ i j : Fin n, ¬ (i ∈ U ∧ j ∈ U) →
      (Y₂ : Matrix (Fin n) (Fin n) F) i j = iwahoriRepMat ϖ σ_c h_c ε_c i j)
    (ih : ∀ Z : symSubmodule F m, Z ∈ nondegSymSet F m →
      ∃ (σ_s : Equiv.Perm (Fin m)) (h_s : Fin m → ℤ) (ε_s : Fin m → 𝒪[F]ˣ)
        (h_idx_s : IsIwahoriRepIndex δ σ_s h_s ε_s),
        Z ∈ iwahoriOrbitSet F m (iwahoriRepSym ϖ h_idx_s)) :
    ∃ (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) (ε : Fin n → 𝒪[F]ˣ)
      (h_idx : IsIwahoriRepIndex δ σ h ε),
      Y₂ ∈ iwahoriOrbitSet F n (iwahoriRepSym ϖ h_idx) := by
  have hσc_notMem : ∀ j ∉ U, σ_c j ∉ U := fun j hj hmem ↦ by
    have hfix := hσc_U (σ_c j) hmem
    rw [perm_apply_apply_of_mul_self_eq_one hσc j] at hfix
    exact hj (hfix ▸ hmem)
  have hcross1 : ∀ i ∈ U, ∀ j ∉ U, (Y₂ : Matrix (Fin n) (Fin n) F) i j = 0 := fun i hi j hj ↦ by
    rw [hout i j (fun h ↦ hj h.2), iwahoriRepMat_apply]
    have hne : i ≠ σ_c j := fun heq ↦ hσc_notMem j hj (heq ▸ hi)
    simp [hne]
  have hcross2 : ∀ i ∉ U, ∀ j ∈ U, (Y₂ : Matrix (Fin n) (Fin n) F) i j = 0 := fun i hi j hj ↦ by
    rw [(isSymm_coe Y₂).apply j i]; exact hcross1 j hj i hi
  let Y_sub : symSubmodule F m :=
    mkSym (fun a b ↦ (Y₂ : Matrix (Fin n) (Fin n) F) (e a).1 (e b).1) (by
      ext a b; exact (isSymm_coe Y₂).apply (e a).1 (e b).1)
  have hY_sub_coe : (Y_sub : Matrix (Fin m) (Fin m) F) =
      fun a b ↦ (Y₂ : Matrix (Fin n) (Fin n) F) (e a).1 (e b).1 :=
    coe_mkSym _ _
  have hY_sub_nondeg : Y_sub ∈ nondegSymSet F m := by
    rw [mem_nondegSymSet_iff]
    intro hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let w : Fin n → F := fun k ↦ if hk : k ∈ U then v (e.symm ⟨k, hk⟩) else 0
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv_ne; ext a
      have ha := congrFun hw0 (e a).1
      simp only [w, (e a).2, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply,
        Pi.zero_apply] at ha
      exact ha
    have hY₂w : (Y₂ : Matrix (Fin n) (Fin n) F) *ᵥ w = 0 := by
      ext i
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      by_cases hi : i ∈ U
      · have hsumU : (∑ j : Fin n, (Y₂ : Matrix (Fin n) (Fin n) F) i j * w j) =
            ∑ b : Fin m, (Y₂ : Matrix (Fin n) (Fin n) F) i (e b).1 * v b := by
          rw [← Finset.sum_subset (Finset.subset_univ U) (fun j _ hj ↦ by simp [w, hj]),
            ← Finset.sum_coe_sort U]
          exact Fintype.sum_equiv e.toEquiv.symm _ _ fun j ↦ by simp [w, j.2]
        rw [hsumU]
        have hva := congrFun hv0 (e.symm ⟨i, hi⟩)
        have hei : (e (e.symm ⟨i, hi⟩)).1 = i := by simp
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply, hY_sub_coe] at hva
        simpa only [hei] using hva
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j ∈ U
        · rw [hcross2 i hi j hj, zero_mul]
        · simp [w, hj]
    exact (mem_nondegSymSet_iff.mp hY₂)
      (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hY₂w⟩)
  obtain ⟨σ_s, h_s, ε_s, h_idx_s, h_orb_s⟩ := ih Y_sub hY_sub_nondeg
  have h_idx_s' := isIwahoriRepIndex_iff.mp h_idx_s
  obtain ⟨g_s, hg_s, hcongr_s⟩ := mem_iwahoriOrbitSet_iff_exists_iwahoriSubgroup.mp h_orb_s
  let σ_fun : Fin n → Fin n := fun i ↦
    if hi : i ∈ U then (e (σ_s (e.symm ⟨i, hi⟩))).1 else σ_c i
  have hσ_invol : ∀ i : Fin n, σ_fun (σ_fun i) = i := fun i ↦ by
    by_cases hi : i ∈ U
    · have hmem : σ_fun i ∈ U := by simp [σ_fun, hi]
      have h1 : σ_fun i = (e (σ_s (e.symm ⟨i, hi⟩))).1 := dite_eq_left hi
      rw [show σ_fun (σ_fun i) = (e (σ_s (e.symm ⟨σ_fun i, hmem⟩))).1 from dite_eq_left hmem]
      have hsub : (⟨σ_fun i, hmem⟩ : U) = e (σ_s (e.symm ⟨i, hi⟩)) := Subtype.ext h1
      rw [hsub, OrderIso.symm_apply_apply, perm_apply_apply_of_mul_self_eq_one h_idx_s'.1,
        OrderIso.apply_symm_apply]
    · have hnot : σ_c i ∉ U := hσc_notMem i hi
      simp [σ_fun, hi, hnot, perm_apply_apply_of_mul_self_eq_one hσc i]
  let σ : Equiv.Perm (Fin n) :=
    { toFun := σ_fun, invFun := σ_fun, left_inv := hσ_invol, right_inv := hσ_invol }
  let h : Fin n → ℤ := fun i ↦ if hi : i ∈ U then h_s (e.symm ⟨i, hi⟩) else h_c i
  let ε : Fin n → 𝒪[F]ˣ := fun i ↦ if hi : i ∈ U then ε_s (e.symm ⟨i, hi⟩) else ε_c i
  have h_idx : IsIwahoriRepIndex δ σ h ε := by
    rw [isIwahoriRepIndex_iff]
    refine ⟨Equiv.ext hσ_invol, fun i ↦ ?_, fun i ↦ ?_, fun i hne ↦ ?_⟩
    · by_cases hi : i ∈ U
      · have hmem : σ i ∈ U := by change σ_fun i ∈ U; simp [σ_fun, hi]
        have hsub : (⟨σ i, hmem⟩ : U) = e (σ_s (e.symm ⟨i, hi⟩)) := Subtype.ext (dite_eq_left hi)
        simp only [h, hi, hmem, ↓reduceDIte, hsub, OrderIso.symm_apply_apply]
        exact h_idx_s'.2.1 _
      · have hnot : σ_c i ∉ U := hσc_notMem i hi
        have hσi : σ i = σ_c i := dite_eq_right hi
        simp only [h, hi, hσi, hnot, ↓reduceDIte]
        exact hhc i hi
    · by_cases hi : i ∈ U
      · simp only [ε, hi, ↓reduceDIte]; exact h_idx_s'.2.2.1 _
      · simp only [ε, hi, ↓reduceDIte]; exact hεc i hi
    · by_cases hi : i ∈ U
      · simp only [ε, hi, ↓reduceDIte]
        refine h_idx_s'.2.2.2 _ fun heq ↦ hne ?_
        change σ_fun i = i
        simp [σ_fun, hi, heq]
      · simp only [ε, hi, ↓reduceDIte]
        exact hεc_ne i hi fun heq ↦ hne (by change σ_fun i = i; simp [σ_fun, hi, heq])
  refine ⟨σ, h, ε, h_idx, mem_iwahoriOrbitSet_iff_exists_iwahoriSubgroup.mpr
    ⟨liftIwahoriGL e g_s, liftIwahoriGL_mem_iwahoriSubgroup e hg_s, ?_⟩⟩
  ext i j
  rw [coe_symCongr, coe_iwahoriRepSym]
  let G_F := (liftIwahoriGL e g_s).val.map (algebraMap 𝒪[F] F)
  let gs_F := g_s.val.map (algebraMap 𝒪[F] F)
  have hcs_mat : gs_F * iwahoriRepMat ϖ σ_s h_s ε_s * gs_Fᵀ =
      fun a b ↦ (Y₂ : Matrix (Fin n) (Fin n) F) (e a).1 (e b).1 := by
    have hsub := congrArg (fun Z : symSubmodule F m ↦ (Z : Matrix (Fin m) (Fin m) F)) hcongr_s
    rw [coe_symCongr, coe_iwahoriRepSym, hY_sub_coe] at hsub
    exact hsub
  change (G_F * iwahoriRepMat ϖ σ h ε * G_Fᵀ) i j = (Y₂ : Matrix (Fin n) (Fin n) F) i j
  have hGF : ∀ a b : Fin n, G_F a b =
      if ha : a ∈ U then
        if hb : b ∈ U then gs_F (e.symm ⟨a, ha⟩) (e.symm ⟨b, hb⟩) else 0
      else if a = b then 1 else 0 := fun a b ↦ by
    change algebraMap 𝒪[F] F (liftIwahoriMat e g_s.val a b) = _
    dsimp [liftIwahoriMat, gs_F]
    split_ifs <;> simp
  have hmul1 : ∀ a b : Fin n, (G_F * iwahoriRepMat ϖ σ h ε) a b =
      if ha : a ∈ U then
        if hb : b ∈ U then (gs_F * iwahoriRepMat ϖ σ_s h_s ε_s) (e.symm ⟨a, ha⟩) (e.symm ⟨b, hb⟩)
        else 0
      else if ¬ b ∈ U then iwahoriRepMat ϖ σ_c h_c ε_c a b else 0 := by
    intro a b
    rw [Matrix.mul_apply]
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · simp only [ha, hb, ↓reduceDIte]
        have hsumU : (∑ k : Fin n, G_F a k * iwahoriRepMat ϖ σ h ε k b) =
            (gs_F * iwahoriRepMat ϖ σ_s h_s ε_s) (e.symm ⟨a, ha⟩) (e.symm ⟨b, hb⟩) := by
          rw [← Finset.sum_subset (Finset.subset_univ U) (fun k _ hk ↦ by simp [hGF a k, ha, hk]),
            ← Finset.sum_coe_sort U, Matrix.mul_apply]
          refine Fintype.sum_equiv e.toEquiv.symm _ _ fun k ↦ ?_
          have hk : k.1 ∈ U := k.2
          simp only [hGF a k.1, ha, hk, ↓reduceDIte, Subtype.coe_eta, iwahoriRepMat_apply, h, ε]
          have hσb : σ b = (e (σ_s (e.symm ⟨b, hb⟩))).1 := dite_eq_left hb
          have hkiff : k.1 = σ b ↔ e.symm k = σ_s (e.symm ⟨b, hb⟩) := by
            rw [hσb]
            exact ⟨fun hkeq ↦ by
                have hsub : k = e (σ_s (e.symm ⟨b, hb⟩)) := Subtype.ext hkeq
                rw [hsub, OrderIso.symm_apply_apply],
              fun hkeq ↦ by
                have hsub := congrArg (fun x : U ↦ x.1) (congrArg e hkeq)
                simpa using hsub⟩
          congr 1; exact if_congr hkiff rfl rfl
        exact hsumU
      · simp only [ha, hb, ↓reduceDIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k ∈ U
        · have hnot : σ b ∉ U := by
            change σ_fun b ∉ U; simp only [σ_fun, hb, ↓reduceDIte]; exact hσc_notMem b hb
          have hne : k ≠ σ b := fun heq ↦ hnot (heq ▸ hk)
          simp [iwahoriRepMat_apply, hne]
        · simp [hGF a k, ha, hk]
    · simp only [ha, ↓reduceDIte]
      rw [Finset.sum_eq_single a]
      · simp only [hGF a a, ha, ↓reduceDIte]
        by_cases hb : b ∈ U
        · have hmem : σ b ∈ U := by change σ_fun b ∈ U; simp [σ_fun, hb]
          have hne : a ≠ σ b := fun heq ↦ ha (heq ▸ hmem)
          simp [hb, iwahoriRepMat_apply, hne]
        · have hσb : σ b = σ_c b := dite_eq_right hb
          simp [hb, iwahoriRepMat_apply, hσb, h, ε, ha]
      · intro k _ hk; simp [hGF a k, ha, Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ U
  · by_cases hj : j ∈ U
    · have hsumU : (∑ k : Fin n, (G_F * iwahoriRepMat ϖ σ h ε) i k * G_Fᵀ k j) =
          (Y₂ : Matrix (Fin n) (Fin n) F) i j := by
        rw [← Finset.sum_subset (Finset.subset_univ U)
            (fun k _ hk ↦ by simp [hmul1 i k, hi, hk]),
          ← Finset.sum_coe_sort U]
        have h1 : (∑ k : U, (G_F * iwahoriRepMat ϖ σ h ε) i k.1 * G_Fᵀ k.1 j) =
            ∑ b : Fin m, (gs_F * iwahoriRepMat ϖ σ_s h_s ε_s) (e.symm ⟨i, hi⟩) b *
              gs_F (e.symm ⟨j, hj⟩) b := by
          refine Fintype.sum_equiv e.toEquiv.symm _ _ fun k ↦ ?_
          simp [hmul1 i k.1, hi, k.2, Matrix.transpose_apply, hGF j k.1, hj]
        rw [h1]
        have hval := congrFun (congrFun hcs_mat (e.symm ⟨i, hi⟩)) (e.symm ⟨j, hj⟩)
        simp only [Matrix.mul_apply, Matrix.transpose_apply, OrderIso.apply_symm_apply] at hval
        exact hval
      exact hsumU
    · rw [hcross1 i hi j hj]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k ∈ U
      · have hjk : j ≠ k := fun hjk ↦ hj (hjk ▸ hk)
        simp [Matrix.transpose_apply, hGF j k, hj, hjk]
      · simp [hmul1 i k, hi, hk]
  · rw [Finset.sum_eq_single j]
    · by_cases hj : j ∈ U
      · simp [hmul1 i j, hi, hj, hcross2 i hi j hj]
      · simp [hmul1 i j, hi, hj, Matrix.transpose_apply, hGF j j,
          hout i j (fun h0 ↦ hi h0.1)]
    · intro k _ hk
      by_cases hj : j ∈ U
      · by_cases hkU : k ∈ U
        · simp [hmul1 i k, hi, hkU]
        · simp [Matrix.transpose_apply, hGF j k, hj, hkU]
      · simp [Matrix.transpose_apply, hGF j k, hj, Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Existence of Iwahori symmetric orbit representatives** (Hironaka–Sato, Theorem 2.1): on a
non-dyadic local field ($2 \in \mathcal{O}_F^\times$), for any non-square unit
$\delta \in \mathcal{O}_F^\times$ and uniformizer $\varpi \in F^\times$, every nondegenerate
symmetric matrix $Y \in S_n(F)$ belongs to the Iwahori congruence orbit of an admissible monomial
representative $S(\sigma, h, \varepsilon)$. -/
theorem exists_iwahoriRepIndex (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ}
    {Y : symSubmodule F n} (hY : Y ∈ nondegSymSet F n) :
    ∃ (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) (ε : Fin n → 𝒪[F]ˣ)
      (h_idx : IsIwahoriRepIndex δ σ h ε),
      Y ∈ iwahoriOrbitSet F n (iwahoriRepSym ϖ h_idx) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have h_idx0 : IsIwahoriRepIndex δ (1 : Equiv.Perm (Fin 0)) Fin.elim0 Fin.elim0 :=
        isIwahoriRepIndex_iff.mpr
          ⟨rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      exact ⟨1, Fin.elim0, Fin.elim0, h_idx0,
        mem_iwahoriOrbitSet_iff.mpr ⟨1, one_mem_iwahoriSet F 0, Subsingleton.elim _ _⟩⟩
    · classical
      let Ym : Matrix (Fin n) (Fin n) F := Y
      have hYne0 : ∃ q : Fin n × Fin n, Ym q.1 q.2 ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 : Ym = 0 := by ext i j; exact hall (i, j)
        have : NeZero n := ⟨hn_pos.ne'⟩
        exact (mem_nondegSymSet_iff.mp hY) (by change Ym.det = 0; rw [h0, Matrix.det_zero])
      let S_nz : Finset (Fin n × Fin n) := Finset.univ.filter fun q ↦ Ym q.1 q.2 ≠ 0
      have hSnz_ne : S_nz.Nonempty := by
        obtain ⟨q, hq⟩ := hYne0; exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩
      let valFun : {q // q ∈ S_nz} → ℤ := fun q ↦
        (TauCeti.normalizedValuation F
          (Units.mk0 (Ym q.1.1 q.1.2) (Finset.mem_filter.mp q.2).2)).toAdd
      let m₀ : ℤ := (S_nz.attach.image valFun).min' (by simpa using hSnz_ne.attach)
      obtain ⟨q₀_min, _, hq₀_min⟩ := Finset.mem_image.mp
        (Finset.min'_mem (S_nz.attach.image valFun) (by simpa using hSnz_ne.attach))
      have hint_scaled : ∀ i j : Fin n, ((ϖ ^ (-m₀) : Fˣ) : F) * Ym i j ∈ 𝒪[F] := by
        intro i j
        by_cases hij0 : Ym i j = 0
        · rw [hij0, mul_zero]; exact zero_mem _
        · have hmem : (i, j) ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij0⟩
          have hm₀_le : m₀ ≤ valFun ⟨(i, j), hmem⟩ :=
            Finset.min'_le _ _ (Finset.mem_image_of_mem valFun (Finset.mem_attach _ _))
          let uij : Fˣ := ϖ ^ (-m₀) * Units.mk0 (Ym i j) hij0
          change (uij : F) ∈ 𝒪[F]
          rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg]
          simp only [uij, map_mul, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ,
            toAdd_mul, toAdd_ofAdd]
          change 0 ≤ -m₀ + valFun ⟨(i, j), hmem⟩
          omega
      let M : Matrix (Fin n) (Fin n) 𝒪[F] :=
        fun i j ↦ ⟨((ϖ ^ (-m₀) : Fˣ) : F) * Ym i j, hint_scaled i j⟩
      have hMsymm : M.IsSymm := by
        ext i j; change _ * Ym j i = _ * Ym i j
        dsimp [Ym]; rw [(isSymm_coe Y).apply j i]
      have hM_unit_exists : ∃ i j : Fin n, IsUnit (M i j) := by
        refine ⟨q₀_min.1.1, q₀_min.1.2, ?_⟩
        rw [isUnit_integer_iff_coe_mem_valuationSphere_zero]
        have hnz := (Finset.mem_filter.mp q₀_min.2).2
        let u₀ : Fˣ := ϖ ^ (-m₀) * Units.mk0 (Ym q₀_min.1.1 q₀_min.1.2) hnz
        change (u₀ : F) ∈ TauCeti.valuationSphere F 0
        rw [TauCeti.mem_valuationSphere_iff, TauCeti.normalizedValuationWithZero_coe,
          ← ofAdd_toAdd (TauCeti.normalizedValuation F u₀), ← WithZero.exp_eq_coe_ofAdd,
          WithZero.exp_inj]
        simp only [u₀, map_mul, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ,
          toAdd_mul, toAdd_ofAdd]
        change -m₀ + valFun q₀_min = 0
        omega
      suffices hscaled : ∃ (σ : Equiv.Perm (Fin n)) (h' : Fin n → ℤ) (ε : Fin n → 𝒪[F]ˣ)
          (h_idx' : IsIwahoriRepIndex δ σ h' ε),
          (((ϖ ^ (-m₀) : Fˣ) : F) • Y) ∈ iwahoriOrbitSet F n (iwahoriRepSym ϖ h_idx') by
        obtain ⟨σ, h', ε, h_idx', hscaled_orb⟩ := hscaled
        obtain ⟨γ, hγ, hcongr'⟩ := mem_iwahoriOrbitSet_iff.mp hscaled_orb
        have h_idx'_un := isIwahoriRepIndex_iff.mp h_idx'
        let h : Fin n → ℤ := fun i ↦ h' i + m₀
        have h_idx : IsIwahoriRepIndex δ σ h ε := isIwahoriRepIndex_iff.mpr
          ⟨h_idx'_un.1, fun i ↦ by dsimp [h]; rw [h_idx'_un.2.1 i],
            h_idx'_un.2.2.1, h_idx'_un.2.2.2⟩
        refine ⟨σ, h, ε, h_idx, mem_iwahoriOrbitSet_iff.mpr ⟨γ, hγ, ?_⟩⟩
        ext i j
        have hij := congrFun (congrFun (congrArg Subtype.val hcongr') i) j
        simp only [coe_symCongr, coe_iwahoriRepSym, Submodule.coe_smul_of_tower,
          Matrix.smul_apply, smul_eq_mul] at hij ⊢
        have hrep_scale : iwahoriRepMat ϖ σ h ε =
            ((ϖ ^ m₀ : Fˣ) : F) • iwahoriRepMat ϖ σ h' ε := by
          ext a b; simp only [iwahoriRepMat_apply, Matrix.smul_apply, smul_eq_mul, h]
          split_ifs
          · rw [zpow_add₀ ϖ.ne_zero, show ((ϖ ^ m₀ : Fˣ) : F) = (ϖ : F) ^ m₀ by simp]; ring
          · simp
        rw [hrep_scale, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hij,
          ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
          one_mul]
      let Y₀s : symSubmodule F n := ((ϖ ^ (-m₀) : Fˣ) : F) • Y
      have hY₀s_nondeg : Y₀s ∈ nondegSymSet F n := by
        rw [mem_nondegSymSet_iff]
        change (((ϖ ^ (-m₀) : Fˣ) : F) • Ym).det ≠ 0
        rw [Matrix.det_smul]
        exact mul_ne_zero (pow_ne_zero _ (ϖ ^ (-m₀)).ne_zero) (mem_nondegSymSet_iff.mp hY)
      have hM_map : M.map (algebraMap 𝒪[F] F) = (Y₀s : Matrix (Fin n) (Fin n) F) := by
        ext i j; rfl
      let S_row : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ∃ j : Fin n, IsUnit (M i j)
      have hS_row_ne : S_row.Nonempty := by
        obtain ⟨i, j, hij⟩ := hM_unit_exists
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hij⟩⟩
      let p : Fin n := S_row.max' hS_row_ne
      have hp_mem : ∃ j : Fin n, IsUnit (M p j) :=
        (Finset.mem_filter.mp (Finset.max'_mem S_row hS_row_ne)).2
      have hp_max : ∀ k : Fin n, p < k → ∀ j : Fin n, M k j ∈ 𝓂[F] := by
        intro k hpk j
        rw [mem_maximalIdeal]; intro hu
        have hk_mem : k ∈ S_row := Finset.mem_filter.mpr ⟨Finset.mem_univ k, j, hu⟩
        exact not_le_of_gt hpk (Finset.le_max' S_row k hk_mem)
      by_cases hpp : IsUnit (M p p)
      · -- Case 1: M p p is a unit
        let u_pp : 𝒪[F]ˣ := hpp.unit
        have hu_pp : (u_pp : 𝒪[F]) = M p p := hpp.unit_spec
        let N₁ : Matrix (Fin n) (Fin n) 𝒪[F] :=
          fun i j ↦ if i ≠ p ∧ j = p then -(M i p * (u_pp⁻¹ : 𝒪[F]ˣ)) else 0
        have hN₁_sq : N₁ * N₁ = 0 := by
          apply Matrix.ext; intro i j
          rw [Matrix.mul_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hkp : k = p <;> simp [N₁, hkp]
        have hg₁_mem : unipGL N₁ hN₁_sq ∈ iwahoriSubgroup F n :=
          unipGL_mem_iwahoriSubgroup N₁ hN₁_sq fun i j hji ↦ by
            dsimp [N₁]
            by_cases hjp : j = p
            · subst hjp; rw [ite_eq_left ⟨hji.ne', rfl⟩]
              exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ (hp_max i hji p))
            · simp [hjp]
        have hsq_or : IsSquare (Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u_pp) ∨
            IsSquare (Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u_pp *
              Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) δ⁻¹) := by
          refine TauCeti.isSquare_or_isSquare_mul_of_isUnit_two h2u
            (by rw [TauCeti.normalizedValuation_integerUnits, toAdd_one]; exact Even.zero)
            (fun ⟨z, hz⟩ ↦ ?_)
            (by rw [TauCeti.normalizedValuation_integerUnits, toAdd_one]; exact Even.zero)
          have hz0 : (TauCeti.normalizedValuation F z).toAdd = 0 := by
            have h2z : (TauCeti.normalizedValuation F (z * z)).toAdd = 0 := by
              rw [← hz, TauCeti.normalizedValuation_integerUnits, toAdd_one]
            rw [map_mul, toAdd_mul] at h2z; omega
          have hzm : z ∈ TauCeti.unitFiltration F 0 :=
            (TauCeti.mem_unitFiltration_zero z).mpr
              ((TauCeti.normalizedValuation_eq_one_iff z).mp (toAdd.injective hz0))
          let z₀ : 𝒪[F]ˣ := TauCeti.unitFiltrationZeroEquivIntegerUnits ⟨z, hzm⟩
          have hz₀ : Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) z₀ = z :=
            Units.ext (TauCeti.coe_unitFiltrationZeroEquivIntegerUnits ⟨z, hzm⟩)
          exact hδ ⟨z₀⁻¹, Units.ext (Subtype.ext (by
            have hc := congrArg Units.val hz
            rw [← hz₀] at hc
            have hinv : δ = (z₀⁻¹) * (z₀⁻¹) := by
              apply mul_left_cancel (a := δ⁻¹)
              have h1 : δ⁻¹ = z₀ * z₀ := Units.ext (Subtype.ext hc)
              rw [inv_mul_cancel, h1]; group
            exact congrArg Subtype.val (congrArg Units.val hinv)))⟩
        have hex_w : ∃ (w ε_p : 𝒪[F]ˣ), (ε_p = 1 ∨ ε_p = δ) ∧ u_pp = w * w * ε_p := by
          rcases hsq_or with ⟨z, hz⟩ | ⟨z, hz⟩
          · have hz0 : (TauCeti.normalizedValuation F z).toAdd = 0 := by
              have h2z : (TauCeti.normalizedValuation F (z * z)).toAdd = 0 := by
                rw [← hz, TauCeti.normalizedValuation_integerUnits, toAdd_one]
              rw [map_mul, toAdd_mul] at h2z; omega
            have hzm : z ∈ TauCeti.unitFiltration F 0 :=
              (TauCeti.mem_unitFiltration_zero z).mpr
                ((TauCeti.normalizedValuation_eq_one_iff z).mp (toAdd.injective hz0))
            let w : 𝒪[F]ˣ := TauCeti.unitFiltrationZeroEquivIntegerUnits ⟨z, hzm⟩
            have hw : Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) w = z :=
              Units.ext (TauCeti.coe_unitFiltrationZeroEquivIntegerUnits ⟨z, hzm⟩)
            refine ⟨w, 1, Or.inl rfl, Units.ext (Subtype.ext ?_)⟩
            have hc := congrArg Units.val hz; rw [← hw] at hc; simpa using hc
          · have hz0 : (TauCeti.normalizedValuation F z).toAdd = 0 := by
              have h2z : (TauCeti.normalizedValuation F (z * z)).toAdd = 0 := by
                rw [← hz, map_mul, TauCeti.normalizedValuation_integerUnits,
                  TauCeti.normalizedValuation_integerUnits, one_mul, toAdd_one]
              rw [map_mul, toAdd_mul] at h2z; omega
            have hzm : z ∈ TauCeti.unitFiltration F 0 :=
              (TauCeti.mem_unitFiltration_zero z).mpr
                ((TauCeti.normalizedValuation_eq_one_iff z).mp (toAdd.injective hz0))
            let w : 𝒪[F]ˣ := TauCeti.unitFiltrationZeroEquivIntegerUnits ⟨z, hzm⟩
            have hw : Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) w = z :=
              Units.ext (TauCeti.coe_unitFiltrationZeroEquivIntegerUnits ⟨z, hzm⟩)
            refine ⟨w, δ, Or.inr rfl, ?_⟩
            have hu_eq : u_pp * δ⁻¹ = w * w := Units.ext (Subtype.ext (by
              have hc := congrArg Units.val hz; rw [← hw] at hc; exact hc))
            rw [← hu_eq]; group
        obtain ⟨w, ε_p, hε_p, hu_pp_eq⟩ := hex_w
        let d_sc : Fin n → 𝒪[F]ˣ := Function.update 1 p w⁻¹
        let g_tot : GL (Fin n) 𝒪[F] := diagGL d_sc * unipGL N₁ hN₁_sq
        have hg_tot : g_tot ∈ iwahoriSubgroup F n :=
          (iwahoriSubgroup F n).mul_mem (diagGL_mem_iwahoriSubgroup d_sc) hg₁_mem
        let Y₂ : symSubmodule F n := symCongr (g_tot.val.map (algebraMap 𝒪[F] F)) Y₀s
        have hY₂_orb : Y₂ ∈ iwahoriOrbitSet F n Y₀s :=
          mem_iwahoriOrbitSet_iff_exists_iwahoriSubgroup.mpr ⟨g_tot, hg_tot, rfl⟩
        have hY₂_nondeg : Y₂ ∈ nondegSymSet F n :=
          iwahoriOrbitSet_subset_nondegSymSet hY₀s_nondeg hY₂_orb
        let U : Finset (Fin n) := Finset.univ.erase p
        have hU_card : U.card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]
        let e : Fin (n - 1) ≃o U := U.orderIsoOfFin hU_card
        have hout1 : ∀ i j : Fin n, ¬ (i ∈ U ∧ j ∈ U) →
            (Y₂ : Matrix (Fin n) (Fin n) F) i j =
              iwahoriRepMat ϖ 1 (fun _ ↦ 0) (fun _ ↦ ε_p) i j := by
          let M₁ : Matrix (Fin n) (Fin n) 𝒪[F] := (1 + N₁) * M * (1 + N₁)ᵀ
          have hM₁_p : ∀ k : Fin n, k ≠ p → M₁ k p = 0 := by
            intro k hkp
            have hrow_k : ((1 + N₁) * M) k p = 0 := by
              rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
                Finset.sum_eq_single p]
              · dsimp [N₁]; rw [ite_eq_left ⟨hkp, rfl⟩, ← hu_pp]
                calc M k p + -(M k p * (u_pp⁻¹ : 𝒪[F]ˣ)) * (u_pp : 𝒪[F])
                    = M k p - M k p * ((u_pp⁻¹ * u_pp : 𝒪[F]ˣ) : 𝒪[F]) := by
                      push_cast; ring
                  _ = 0 := by simp
              · intro x _ hxp; simp [N₁, hxp]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            dsimp [M₁]
            rw [Matrix.mul_apply, Finset.sum_eq_single p]
            · rw [hrow_k, zero_mul]
            · intro x _ hxp
              rw [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply_ne hxp.symm, zero_add]
              dsimp [N₁]; simp
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          have hM₁_pp : M₁ p p = M p p := by
            have h1N : (1 + N₁) p p = 1 := by
              rw [Matrix.add_apply, Matrix.one_apply_eq]; dsimp [N₁]; simp
            dsimp [M₁]
            rw [Matrix.mul_apply, Finset.sum_eq_single p]
            · rw [Matrix.mul_apply, Finset.sum_eq_single p]
              · rw [Matrix.transpose_apply, h1N, one_mul, mul_one]
              · intro x _ hxp
                rw [Matrix.add_apply, Matrix.one_apply_ne hxp.symm, zero_add]
                dsimp [N₁]; simp
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro x _ hxp
              rw [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply_ne hxp.symm, zero_add]
              dsimp [N₁]; simp
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          have hM₂_eq_gtot : g_tot.val * M * g_tot.valᵀ =
              Matrix.diagonal (fun k ↦ (d_sc k : 𝒪[F])) * M₁ *
                (Matrix.diagonal fun k ↦ (d_sc k : 𝒪[F]))ᵀ := by
            dsimp [g_tot, M₁, diagGL, unipGL]
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          have hM₂_eq : (g_tot.val * M * g_tot.valᵀ).map (algebraMap 𝒪[F] F) =
              (Y₂ : Matrix (Fin n) (Fin n) F) := by
            dsimp [Y₂]
            rw [coe_symCongr, ← hM_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
              ← RingHom.mapMatrix_apply]
            have hT : ((algebraMap 𝒪[F] F).mapMatrix g_tot.val)ᵀ =
                (algebraMap 𝒪[F] F).mapMatrix g_tot.valᵀ := rfl
            rw [hT, ← map_mul, ← map_mul]
          intro i j hnotU
          rw [← hM₂_eq, Matrix.map_apply, hM₂_eq_gtot, Matrix.diagonal_transpose,
            Matrix.mul_diagonal, Matrix.diagonal_mul]
          have hpor : i = p ∨ j = p := by
            by_contra hne_both; push Not at hne_both
            exact hnotU ⟨Finset.mem_erase.mpr ⟨hne_both.1, Finset.mem_univ i⟩,
              Finset.mem_erase.mpr ⟨hne_both.2, Finset.mem_univ j⟩⟩
          rcases hpor with rfl | rfl
          · by_cases hjp : p = j
            · subst hjp
              rw [hM₁_pp, ← hu_pp, hu_pp_eq]
              simp only [d_sc, Function.update_self, iwahoriRepMat_apply, Equiv.Perm.one_apply,
                ↓reduceIte, zpow_zero, mul_one]
              push_cast
              have hw1 : ((w⁻¹ * w : 𝒪[F]ˣ) : 𝒪[F]) = 1 := by simp
              have hwF : (((w⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) * ((w : 𝒪[F]) : F) = 1 := by
                exact_mod_cast hw1
              calc (((w⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) *
                    ((((w : 𝒪[F]) : F) * ((w : 𝒪[F]) : F) * ((ε_p : 𝒪[F]) : F))) *
                    (((w⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F)
                  = ((((w⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) * ((w : 𝒪[F]) : F)) *
                      ((((w⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) * ((w : 𝒪[F]) : F)) *
                      ((ε_p : 𝒪[F]) : F) := by ring
                _ = ((ε_p : 𝒪[F]) : F) := by rw [hwF, one_mul, one_mul]
            · have hsym1 : M₁ p j = 0 := by
                have hT1 : M₁.IsSymm := by
                  dsimp [M₁]
                  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
                    Matrix.transpose_transpose, hMsymm.eq, ← Matrix.mul_assoc]
                rw [hT1.apply j p]; exact hM₁_p j (Ne.symm hjp)
              rw [hsym1, mul_zero, zero_mul, map_zero, iwahoriRepMat_apply, Equiv.Perm.one_apply]
              simp [hjp]
          · by_cases hip : i = p
            · subst hip
              rw [hM₁_pp, ← hu_pp, hu_pp_eq]
              simp only [d_sc, Function.update_self, iwahoriRepMat_apply, Equiv.Perm.one_apply,
                ↓reduceIte, zpow_zero, mul_one]
              push_cast
              have hw1 : ((w⁻¹ * w : 𝒪[F]ˣ) : 𝒪[F]) = 1 := by simp
              have hwF : (((w⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) * ((w : 𝒪[F]) : F) = 1 := by
                exact_mod_cast hw1
              calc (((w⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) *
                    ((((w : 𝒪[F]) : F) * ((w : 𝒪[F]) : F) * ((ε_p : 𝒪[F]) : F))) *
                    (((w⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F)
                  = ((((w⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) * ((w : 𝒪[F]) : F)) *
                      ((((w⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) * ((w : 𝒪[F]) : F)) *
                      ((ε_p : 𝒪[F]) : F) := by ring
                _ = ((ε_p : 𝒪[F]) : F) := by rw [hwF, one_mul, one_mul]
            · rw [hM₁_p i hip, mul_zero, zero_mul, map_zero, iwahoriRepMat_apply,
                Equiv.Perm.one_apply]
              simp [hip]
        obtain ⟨σ, h, ε, h_idx, hY₂_rep⟩ :=
          iwahori_block_descent e hY₂_nondeg (mul_one 1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
            (fun _ _ ↦ hε_p) (fun _ _ hne ↦ (hne rfl).elim) hout1
            (fun Z hZ ↦ ih (n - 1) (by omega) hZ)
        have h_eq : iwahoriOrbitSet F n Y₀s = iwahoriOrbitSet F n (iwahoriRepSym ϖ h_idx) :=
          (iwahoriOrbitSet_eq_of_mem hY₂_orb).symm.trans (iwahoriOrbitSet_eq_of_mem hY₂_rep)
        exact ⟨σ, h, ε, h_idx, h_eq ▸ self_mem_iwahoriOrbitSet Y₀s⟩
      · -- Case 2: M p p ∈ 𝓂[F]
        have hpp_mem : M p p ∈ 𝓂[F] := (mem_maximalIdeal (M p p)).mpr hpp
        let S_col : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ IsUnit (M p j)
        have hS_col_ne : S_col.Nonempty := by
          obtain ⟨j, hj⟩ := hp_mem; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        let q₀ : Fin n := S_col.max' hS_col_ne
        have hq₀_unit : IsUnit (M p q₀) :=
          (Finset.mem_filter.mp (Finset.max'_mem S_col hS_col_ne)).2
        have hq₀_lt_p : q₀ < p := by
          have hle : q₀ ≤ p := by
            by_contra hgt; push Not at hgt
            exact (notMem_maximalIdeal.mpr hq₀_unit)
              (by rw [hMsymm.apply q₀ p]; exact hp_max q₀ hgt p)
          exact lt_of_le_of_ne hle fun heq ↦ hpp (heq ▸ hq₀_unit)
        have hq₀_max : ∀ j : Fin n, q₀ < j → M p j ∈ 𝓂[F] := by
          intro j hj
          rw [mem_maximalIdeal]; intro hu
          exact not_le_of_gt hj (Finset.le_max' S_col j
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hu⟩))
        let u₀ : 𝒪[F]ˣ := hq₀_unit.unit
        have hu₀_pq : (u₀ : 𝒪[F]) = M p q₀ := hq₀_unit.unit_spec
        have hu₀_qp : (u₀ : 𝒪[F]) = M q₀ p := hu₀_pq.trans (hMsymm.apply q₀ p)
        -- Step 2.1: clear (k, p) and (p, k) for all k ∉ {q₀, p}
        let N₁ : Matrix (Fin n) (Fin n) 𝒪[F] :=
          fun i j ↦ if (i ≠ q₀ ∧ i ≠ p) ∧ j = q₀ then -(M i p * (u₀⁻¹ : 𝒪[F]ˣ)) else 0
        have hN₁_sq : N₁ * N₁ = 0 := by
          apply Matrix.ext; intro i j
          rw [Matrix.mul_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hkq : k = q₀ <;> simp [N₁, hkq]
        have hg₁ : unipGL N₁ hN₁_sq ∈ iwahoriSubgroup F n :=
          unipGL_mem_iwahoriSubgroup N₁ hN₁_sq fun i j hji ↦ by
            dsimp [N₁]
            by_cases hjq : j = q₀
            · subst hjq
              by_cases hip : i ≠ q₀ ∧ i ≠ p
              · rw [ite_eq_left ⟨hip, rfl⟩]
                have hMip : M i p ∈ 𝓂[F] := by
                  rw [← hMsymm.apply i p]; exact hq₀_max i hji
                exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ hMip)
              · simp [hip]
            · simp [hjq]
        let M₁ : Matrix (Fin n) (Fin n) 𝒪[F] := (1 + N₁) * M * (1 + N₁)ᵀ
        have hM₁_symm : M₁.IsSymm := by
          dsimp [M₁]
          rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hMsymm.eq, Matrix.mul_assoc]
        have hN₁_row_qp : ∀ i : Fin n, (i = q₀ ∨ i = p) → ∀ l : Fin n, (1 + N₁) i l =
            (1 : Matrix (Fin n) (Fin n) 𝒪[F]) i l := by
          rintro i (rfl | rfl) l <;>
            · rw [Matrix.add_apply]; dsimp [N₁]; simp
        have hM₁_on_qp : ∀ i j : Fin n, (i = q₀ ∨ i = p) → (j = q₀ ∨ j = p) →
            M₁ i j = M i j := by
          intro i j hi hj
          dsimp [M₁]
          rw [Matrix.mul_apply, Finset.sum_eq_single j]
          · rw [Matrix.transpose_apply, hN₁_row_qp j hj j, Matrix.one_apply_eq, mul_one,
              Matrix.mul_apply, Finset.sum_eq_single i]
            · rw [hN₁_row_qp i hi i, Matrix.one_apply_eq, one_mul]
            · intro k _ hk; rw [hN₁_row_qp i hi k, Matrix.one_apply_ne (Ne.symm hk), zero_mul]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro k _ hk
            rw [Matrix.transpose_apply, hN₁_row_qp j hj k, Matrix.one_apply_ne (Ne.symm hk),
              mul_zero]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hM₁_kp : ∀ k : Fin n, k ≠ q₀ → k ≠ p → M₁ k p = 0 := by
          intro k hkq hkp
          dsimp [M₁]
          rw [Matrix.mul_apply, Finset.sum_eq_single p]
          · rw [Matrix.transpose_apply, hN₁_row_qp p (Or.inr rfl) p, Matrix.one_apply_eq, mul_one,
              Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
              Finset.sum_eq_single q₀]
            · dsimp [N₁]; rw [ite_eq_left ⟨⟨hkq, hkp⟩, rfl⟩, ← hu₀_qp]
              calc M k p + -(M k p * (u₀⁻¹ : 𝒪[F]ˣ)) * (u₀ : 𝒪[F])
                  = M k p - M k p * ((u₀⁻¹ * u₀ : 𝒪[F]ˣ) : 𝒪[F]) := by push_cast; ring
                _ = 0 := by simp
            · intro x _ hxq; simp [N₁, hxq]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro x _ hxp
            rw [Matrix.transpose_apply, hN₁_row_qp p (Or.inr rfl) x,
              Matrix.one_apply_ne (Ne.symm hxp), mul_zero]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hM₁_kq_gt : ∀ k : Fin n, p < k → M₁ k q₀ ∈ 𝓂[F] := by
          intro k hpk
          dsimp [M₁]
          rw [Matrix.mul_apply, Finset.sum_eq_single q₀]
          · rw [Matrix.transpose_apply, hN₁_row_qp q₀ (Or.inl rfl) q₀, Matrix.one_apply_eq,
              mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
              Finset.sum_eq_single q₀]
            · have hkq : k ≠ q₀ := (hq₀_lt_p.trans hpk).ne'
              dsimp [N₁]; rw [ite_eq_left ⟨⟨hkq, hpk.ne'⟩, rfl⟩]
              exact Ideal.add_mem _ (hp_max k hpk q₀)
                (Ideal.mul_mem_right _ _
                  (Submodule.neg_mem _ (Ideal.mul_mem_right _ _ (hp_max k hpk p))))
            · intro x _ hxq; simp [N₁, hxq]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro x _ hxq
            rw [Matrix.transpose_apply, hN₁_row_qp q₀ (Or.inl rfl) x,
              Matrix.one_apply_ne (Ne.symm hxq), mul_zero]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        -- Step 2.2: kill (p, p) via Hensel square root of 1 - a * b * u₀⁻²
        let a₁ : 𝒪[F] := M₁ q₀ q₀
        let b₁ : 𝒪[F] := M₁ p p
        have hb₁_mem : b₁ ∈ 𝓂[F] := by
          dsimp [b₁]; rw [hM₁_on_qp p p (Or.inr rfl) (Or.inr rfl)]; exact hpp_mem
        have hu₀_m1 : (u₀ : 𝒪[F]) = M₁ q₀ p := by
          rw [hM₁_on_qp q₀ p (Or.inl rfl) (Or.inr rfl), hu₀_qp]
        let Z₁ : Matrix (Fin 1) (Fin 1) 𝒪[F] :=
          fun _ _ ↦ -(a₁ * b₁ * ((u₀⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) ^ 2)
        have hZ₁_mem : ∀ i j : Fin 1, Z₁ i j ∈ 𝓂[F] ^ 1 := fun _ _ ↦ by
          rw [pow_one]
          exact Submodule.neg_mem _
            (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hb₁_mem))
        obtain ⟨R₁, hR₁_mod, hR₁_sq, _, _⟩ :=
          exists_integral_matrix_sq_eq_one_add F h2u (m := 1) (r := 1) le_rfl hZ₁_mem
        let r₀ : 𝒪[F] := R₁.val 0 0
        have hr₀_mod : r₀ - 1 ∈ 𝓂[F] := by
          have h0 := hR₁_mod 0 0; rwa [pow_one] at h0
        have hr₀_sq : r₀ ^ 2 = 1 - a₁ * b₁ * ((u₀⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) ^ 2 := by
          have h0 := congrFun (congrFun hR₁_sq 0) 0
          have hsq0 : (R₁.val ^ 2) 0 0 = r₀ ^ 2 := by
            simp [sq, Matrix.mul_apply, r₀]
          rw [hsq0, Matrix.add_apply, Matrix.one_apply_eq] at h0
          simpa [Z₁, sub_eq_add_neg] using h0
        have h1r_unit : IsUnit (1 + r₀) := by
          rw [← notMem_maximalIdeal]; intro hm
          have h2m : (2 : 𝒪[F]) ∈ 𝓂[F] := by
            have : (2 : 𝒪[F]) = (1 + r₀) - (r₀ - 1) := by ring
            rw [this]; exact Ideal.sub_mem _ hm hr₀_mod
          exact (notMem_maximalIdeal.mpr h2u) h2m
        let den_u : 𝒪[F]ˣ := u₀ * h1r_unit.unit
        let z₀ : 𝒪[F] := -b₁ * ((den_u⁻¹ : 𝒪[F]ˣ) : 𝒪[F])
        have hz₀_mem : z₀ ∈ 𝓂[F] :=
          Ideal.mul_mem_right _ _ (Submodule.neg_mem _ hb₁_mem)
        have hquad_zero : a₁ * z₀ ^ 2 + 2 * (u₀ : 𝒪[F]) * z₀ + b₁ = 0 := by
          have hden_eq : (den_u : 𝒪[F]) = (u₀ : 𝒪[F]) * (1 + r₀) := by
            simp [den_u]
          have hden_inv : (den_u : 𝒪[F]) * ((den_u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) = 1 := by
            exact_mod_cast den_u.mul_inv
          have hu_inv : (u₀ : 𝒪[F]) * ((u₀⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) = 1 := by
            exact_mod_cast u₀.mul_inv
          have hab_eq : a₁ * b₁ = (u₀ : 𝒪[F]) ^ 2 * (1 - r₀ ^ 2) := by
            calc a₁ * b₁
                = a₁ * b₁ * ((u₀ : 𝒪[F]) * ((u₀⁻¹ : 𝒪[F]ˣ) : 𝒪[F])) ^ 2 := by
                  rw [hu_inv, one_pow, mul_one]
              _ = (u₀ : 𝒪[F]) ^ 2 * (a₁ * b₁ * ((u₀⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) ^ 2) := by ring
              _ = (u₀ : 𝒪[F]) ^ 2 * (1 - r₀ ^ 2) := by
                  congr 1; linear_combination hr₀_sq
          apply IsUnit.mul_left_cancel den_u.isUnit
          apply IsUnit.mul_left_cancel den_u.isUnit
          rw [mul_zero, mul_zero]
          calc (den_u : 𝒪[F]) * ((den_u : 𝒪[F]) * (a₁ * z₀ ^ 2 + 2 * (u₀ : 𝒪[F]) * z₀ + b₁))
              = a₁ * (-b₁) ^ 2 * ((den_u : 𝒪[F]) * ((den_u⁻¹ : 𝒪[F]ˣ) : 𝒪[F])) ^ 2 +
                  2 * (u₀ : 𝒪[F]) * (-b₁) * (den_u : 𝒪[F]) *
                    ((den_u : 𝒪[F]) * ((den_u⁻¹ : 𝒪[F]ˣ) : 𝒪[F])) +
                  b₁ * (den_u : 𝒪[F]) ^ 2 := by dsimp [z₀]; ring
            _ = b₁ * (a₁ * b₁) - 2 * (u₀ : 𝒪[F]) * b₁ * ((u₀ : 𝒪[F]) * (1 + r₀)) +
                  b₁ * ((u₀ : 𝒪[F]) * (1 + r₀)) ^ 2 := by rw [hden_inv, hden_eq]; ring
            _ = 0 := by rw [hab_eq]; ring
        let N₂ : Matrix (Fin n) (Fin n) 𝒪[F] := Matrix.single p q₀ z₀
        have hN₂_sq : N₂ * N₂ = 0 := by
          dsimp [N₂]; rw [Matrix.single_mul_single_of_ne z₀ p q₀ p hq₀_lt_p.ne z₀]
        have hg₂ : unipGL N₂ hN₂_sq ∈ iwahoriSubgroup F n :=
          unipGL_mem_iwahoriSubgroup N₂ hN₂_sq fun i j hji ↦ by
            dsimp [N₂]; rw [Matrix.single_apply]
            split_ifs with h
            · exact hz₀_mem
            · exact Ideal.zero_mem _
        let M₂ : Matrix (Fin n) (Fin n) 𝒪[F] := (1 + N₂) * M₁ * (1 + N₂)ᵀ
        have hM₂_symm : M₂.IsSymm := by
          dsimp [M₂]
          rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hM₁_symm.eq, ← Matrix.mul_assoc]
        have hM₂_pp : M₂ p p = 0 := by
          have hrow : ∀ l : Fin n, ((1 + N₂) * M₁) p l = M₁ p l + z₀ * M₁ q₀ l := fun l ↦ by
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
              Finset.sum_eq_single q₀]
            · simp [N₂]
            · intro x _ hxq; simp [N₂, Ne.symm hxq]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          dsimp [M₂]
          rw [Matrix.mul_apply]
          have hsum : (∑ l : Fin n, ((1 + N₂) * M₁) p l * (1 + N₂)ᵀ l p) =
              ((1 + N₂) * M₁) p p + ((1 + N₂) * M₁) p q₀ * z₀ := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hq₀_lt_p.ne, Finset.mem_univ q₀⟩)]
            have hrest : ∑ l ∈ (Finset.univ.erase p).erase q₀,
                ((1 + N₂) * M₁) p l * (1 + N₂)ᵀ l p = 0 := by
              refine Finset.sum_eq_zero fun l hl ↦ ?_
              have hlp : l ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              have hlq : l ≠ q₀ := (Finset.mem_erase.mp hl).1
              simp [N₂, Ne.symm hlp, Ne.symm hlq]
            have h1p : (1 + N₂)ᵀ p p = 1 := by simp [N₂, hq₀_lt_p.ne]
            have h1q : (1 + N₂)ᵀ q₀ p = z₀ := by simp [N₂, hq₀_lt_p.ne']
            rw [hrest, add_zero, h1p, h1q, mul_one]
          rw [hsum, hrow p, hrow q₀, ← hu₀_m1, ← hM₁_symm.apply p q₀, ← hu₀_m1]
          dsimp [a₁, b₁] at hquad_zero ⊢
          linear_combination hquad_zero
        have hM₂_qp_unit : IsUnit (M₂ q₀ p) := by
          have hqp : M₂ q₀ p = a₁ * z₀ + (u₀ : 𝒪[F]) := by
            have hrow_q : ∀ l : Fin n, ((1 + N₂) * M₁) q₀ l = M₁ q₀ l := fun l ↦ by
              rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
              have h0 : ∑ x : Fin n, N₂ q₀ x * M₁ x l = 0 :=
                Finset.sum_eq_zero fun x _ ↦ by simp [N₂, hq₀_lt_p.ne']
              rw [h0, add_zero]
            dsimp [M₂]
            rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hq₀_lt_p.ne, Finset.mem_univ q₀⟩)]
            have hrest : ∑ l ∈ (Finset.univ.erase p).erase q₀,
                ((1 + N₂) * M₁) q₀ l * (1 + N₂)ᵀ l p = 0 := by
              refine Finset.sum_eq_zero fun l hl ↦ ?_
              have hlp : l ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              have hlq : l ≠ q₀ := (Finset.mem_erase.mp hl).1
              simp [N₂, Ne.symm hlp, Ne.symm hlq]
            have h1p : (1 + N₂)ᵀ p p = 1 := by simp [N₂, hq₀_lt_p.ne]
            have h1q : (1 + N₂)ᵀ q₀ p = z₀ := by simp [N₂, hq₀_lt_p.ne']
            rw [hrest, add_zero, hrow_q p, hrow_q q₀, ← hu₀_m1, h1p, h1q, mul_one]
            dsimp [a₁]; ring
          rw [hqp, ← notMem_maximalIdeal]; intro hm
          have hu_mem : (u₀ : 𝒪[F]) ∈ 𝓂[F] := by
            have : (u₀ : 𝒪[F]) = (a₁ * z₀ + (u₀ : 𝒪[F])) - a₁ * z₀ := by ring
            rw [this]; exact Ideal.sub_mem _ hm (Ideal.mul_mem_left _ _ hz₀_mem)
          exact (notMem_maximalIdeal.mpr u₀.isUnit) hu_mem
        have hM₂_qq : M₂ q₀ q₀ = a₁ := by
          have h1qq : (1 + N₂) q₀ q₀ = 1 := by simp [N₂, hq₀_lt_p.ne']
          dsimp [M₂]
          rw [Matrix.mul_apply, Finset.sum_eq_single q₀]
          · rw [Matrix.mul_apply, Finset.sum_eq_single q₀]
            · rw [Matrix.transpose_apply, h1qq, mul_one, one_mul]
            · intro x _ hxq
              simp [N₂, Ne.symm hxq, hq₀_lt_p.ne']
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro x _ hxq
            simp [N₂, Ne.symm hxq, hq₀_lt_p.ne']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hM₂_kp_mem : ∀ k : Fin n, k ≠ q₀ → k ≠ p → M₂ k p ∈ 𝓂[F] := by
          intro k hkq hkp
          have hrow_k : ∀ l : Fin n, ((1 + N₂) * M₁) k l = M₁ k l := fun l ↦ by
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
            have h0 : ∑ x : Fin n, N₂ k x * M₁ x l = 0 :=
              Finset.sum_eq_zero fun x _ ↦ by simp [N₂, hkp.symm]
            rw [h0, add_zero]
          dsimp [M₂]
          rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hq₀_lt_p.ne, Finset.mem_univ q₀⟩)]
          have hrest : ∑ l ∈ (Finset.univ.erase p).erase q₀,
              ((1 + N₂) * M₁) k l * (1 + N₂)ᵀ l p = 0 := by
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            have hlp : l ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            have hlq : l ≠ q₀ := (Finset.mem_erase.mp hl).1
            simp [N₂, Ne.symm hlp, Ne.symm hlq]
          have h1p : (1 + N₂)ᵀ p p = 1 := by simp [N₂, hq₀_lt_p.ne]
          have h1q : (1 + N₂)ᵀ q₀ p = z₀ := by simp [N₂, hq₀_lt_p.ne']
          rw [hrest, add_zero, hrow_k p, hrow_k q₀, hM₁_kp k hkq hkp, h1p, h1q, zero_mul, zero_add]
          exact Ideal.mul_mem_left _ _ hz₀_mem
        have hM₂_kq_gt : ∀ k : Fin n, p < k → M₂ k q₀ ∈ 𝓂[F] := by
          intro k hpk
          have hkp : k ≠ p := hpk.ne'
          have h1kk : (1 + N₂) k k = 1 := by simp [N₂, hkp.symm]
          have h1qq : (1 + N₂) q₀ q₀ = 1 := by simp [N₂, hq₀_lt_p.ne']
          dsimp [M₂]
          rw [Matrix.mul_apply, Finset.sum_eq_single q₀]
          · rw [Matrix.mul_apply, Finset.sum_eq_single k]
            · rw [Matrix.transpose_apply, h1kk, h1qq, one_mul, mul_one]
              exact hM₁_kq_gt k hpk
            · intro x _ hxk
              simp [N₂, Ne.symm hxk, hkp.symm]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro x _ hxq
            simp [N₂, Ne.symm hxq, hq₀_lt_p.ne']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        -- Step 2.3: normalize 2x2 block on {q₀, p} to [[0, 1], [1, 0]]
        let u' : 𝒪[F]ˣ := hM₂_qp_unit.unit
        have hu' : (u' : 𝒪[F]) = M₂ q₀ p := hM₂_qp_unit.unit_spec
        let d₃ : Fin n → 𝒪[F]ˣ := Function.update 1 q₀ u'⁻¹
        let M₂' : Matrix (Fin n) (Fin n) 𝒪[F] :=
          (diagGL d₃).val * M₂ * (diagGL d₃).valᵀ
        have hM₂'_symm : M₂'.IsSymm := by
          dsimp [M₂']
          rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hM₂_symm.eq, ← Matrix.mul_assoc]
        have hM₂'_entry : ∀ i j : Fin n, M₂' i j = (d₃ i : 𝒪[F]) * M₂ i j * (d₃ j : 𝒪[F]) := by
          intro i j
          change (Matrix.diagonal (fun k ↦ (d₃ k : 𝒪[F])) * M₂ *
            (Matrix.diagonal fun k ↦ (d₃ k : 𝒪[F]))ᵀ) i j = _
          rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
        have hM₂'_qp : M₂' q₀ p = 1 := by
          rw [hM₂'_entry, ← hu']
          simp only [d₃, Function.update_self, Function.update_of_ne hq₀_lt_p.ne', Pi.one_apply,
            Units.val_one, mul_one]
          exact_mod_cast u'.inv_mul
        have hM₂'_pp : M₂' p p = 0 := by rw [hM₂'_entry, hM₂_pp, mul_zero, zero_mul]
        let half : 𝒪[F] := ((h2u.unit⁻¹ : 𝒪[F]ˣ) : 𝒪[F])
        have hhalf : 2 * half = 1 := by
          have hu2 : ((h2u.unit * h2u.unit⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) = 1 := by simp
          rwa [Units.val_mul, h2u.unit_spec] at hu2
        let c₃ : 𝒪[F] := -(half * M₂' q₀ q₀)
        let N₃ : Matrix (Fin n) (Fin n) 𝒪[F] := Matrix.single q₀ p c₃
        have hN₃_sq : N₃ * N₃ = 0 := by
          dsimp [N₃]; rw [Matrix.single_mul_single_of_ne c₃ q₀ p q₀ hq₀_lt_p.ne' c₃]
        have hg₃ : unipGL N₃ hN₃_sq ∈ iwahoriSubgroup F n :=
          unipGL_mem_iwahoriSubgroup N₃ hN₃_sq fun i j hji ↦ by
            dsimp [N₃]; rw [Matrix.single_apply]
            split_ifs with h
            · exact absurd (h.1 ▸ h.2 ▸ hji) (not_lt.mpr hq₀_lt_p.le)
            · exact Ideal.zero_mem _
        let M₃ : Matrix (Fin n) (Fin n) 𝒪[F] := (1 + N₃) * M₂' * (1 + N₃)ᵀ
        have hM₃_symm : M₃.IsSymm := by
          dsimp [M₃]
          rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hM₂'_symm.eq, ← Matrix.mul_assoc]
        have hM₃_row : ∀ i l : Fin n, ((1 + N₃) * M₂') i l =
            M₂' i l + (if i = q₀ then c₃ * M₂' p l else 0) := fun i l ↦ by
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
            Finset.sum_eq_single p]
          · by_cases hiq : i = q₀
            · subst hiq; simp [N₃]
            · simp [N₃, hiq, Ne.symm hiq]
          · intro x _ hxp; simp [N₃, Ne.symm hxp]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hM₃_col : ∀ i j : Fin n, M₃ i j =
            ((1 + N₃) * M₂') i j + (if j = q₀ then ((1 + N₃) * M₂') i p * c₃ else 0) := by
          intro i j
          dsimp [M₃]
          rw [Matrix.mul_apply, Matrix.transpose_add, Matrix.transpose_one]
          simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single j]
            · simp
            · intro x _ hxj; simp [hxj]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · rw [Finset.sum_eq_single p]
            · by_cases hjq : j = q₀
              · subst hjq; simp [N₃, Matrix.transpose_apply]
              · simp [N₃, Matrix.transpose_apply, hjq, Ne.symm hjq]
            · intro x _ hxp; simp [N₃, Matrix.transpose_apply, Ne.symm hxp]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hM₃_qq : M₃ q₀ q₀ = 0 := by
          rw [hM₃_col, hM₃_row, hM₃_row]
          simp only [↓reduceIte, hM₂'_pp, mul_zero, add_zero, hM₂'_symm.apply q₀ p, hM₂'_qp,
            mul_one, one_mul]
          dsimp [c₃]
          calc M₂' q₀ q₀ + -(half * M₂' q₀ q₀) + -(half * M₂' q₀ q₀)
              = M₂' q₀ q₀ * (1 - 2 * half) := by ring
            _ = 0 := by rw [hhalf, sub_self, mul_zero]
        have hM₃_pp : M₃ p p = 0 := by
          rw [hM₃_col, hM₃_row]; simp [hq₀_lt_p.ne', hM₂'_pp]
        have hM₃_qp : M₃ q₀ p = 1 := by
          rw [hM₃_col, hM₃_row]; simp [hq₀_lt_p.ne', hM₂'_pp, hM₂'_qp]
        have hM₃_pq : M₃ p q₀ = 1 := (hM₃_symm.apply q₀ p).trans hM₃_qp
        have hM₃_kp_mem : ∀ k : Fin n, k ≠ q₀ → k ≠ p → M₃ k p ∈ 𝓂[F] := by
          intro k hkq hkp
          rw [hM₃_col, hM₃_row]; simp only [hkq, hq₀_lt_p.ne', ↓reduceIte, add_zero]
          rw [hM₂'_entry]
          exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hM₂_kp_mem k hkq hkp))
        have hM₃_kq_gt : ∀ k : Fin n, p < k → M₃ k q₀ ∈ 𝓂[F] := by
          intro k hpk
          have hkq : k ≠ q₀ := (hq₀_lt_p.trans hpk).ne'
          have hkp : k ≠ p := hpk.ne'
          rw [hM₃_col, hM₃_row, hM₃_row]
          simp only [hkq, ↓reduceIte, add_zero]
          rw [hM₂'_entry k q₀, hM₂'_entry k p]
          exact Ideal.add_mem _
            (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hM₂_kq_gt k hpk)))
            (Ideal.mul_mem_right _ _
              (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hM₂_kp_mem k hkq hkp))))
        -- Step 2.4: clear all remaining {q₀, p} × {q₀, p}ᶜ entries
        let N₄ : Matrix (Fin n) (Fin n) 𝒪[F] :=
          fun i j ↦
            if i ≠ q₀ ∧ i ≠ p then
              if j = p then -M₃ i q₀ else if j = q₀ then -M₃ i p else 0
            else 0
        have hN₄_sq : N₄ * N₄ = 0 := by
          apply Matrix.ext; intro i j
          rw [Matrix.mul_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hkp : k = p
          · subst hkp; simp [N₄]
          · by_cases hkq : k = q₀
            · subst hkq; simp [N₄]
            · simp [N₄, hkp, hkq]
        have hg₄ : unipGL N₄ hN₄_sq ∈ iwahoriSubgroup F n :=
          unipGL_mem_iwahoriSubgroup N₄ hN₄_sq fun i j hji ↦ by
            dsimp [N₄]
            by_cases hip : i ≠ q₀ ∧ i ≠ p
            · rw [ite_eq_left hip]
              by_cases hjp : j = p
              · subst hjp; rw [ite_eq_left rfl]
                exact Submodule.neg_mem _ (hM₃_kq_gt i hji)
              · rw [ite_eq_right hjp]
                by_cases hjq : j = q₀
                · subst hjq; rw [ite_eq_left rfl]
                  exact Submodule.neg_mem _ (hM₃_kp_mem i hip.1 hip.2)
                · rw [ite_eq_right hjq]; exact Ideal.zero_mem _
            · simp [hip]
        let g_tot : GL (Fin n) 𝒪[F] :=
          unipGL N₄ hN₄_sq * unipGL N₃ hN₃_sq * diagGL d₃ * unipGL N₂ hN₂_sq * unipGL N₁ hN₁_sq
        have hg_tot : g_tot ∈ iwahoriSubgroup F n :=
          (iwahoriSubgroup F n).mul_mem
            ((iwahoriSubgroup F n).mul_mem
              ((iwahoriSubgroup F n).mul_mem
                ((iwahoriSubgroup F n).mul_mem hg₄ hg₃)
                (diagGL_mem_iwahoriSubgroup d₃))
              hg₂)
            hg₁
        let Y₂ : symSubmodule F n := symCongr (g_tot.val.map (algebraMap 𝒪[F] F)) Y₀s
        have hY₂_orb : Y₂ ∈ iwahoriOrbitSet F n Y₀s :=
          mem_iwahoriOrbitSet_iff_exists_iwahoriSubgroup.mpr ⟨g_tot, hg_tot, rfl⟩
        have hY₂_nondeg : Y₂ ∈ nondegSymSet F n :=
          iwahoriOrbitSet_subset_nondegSymSet hY₀s_nondeg hY₂_orb
        let U : Finset (Fin n) := (Finset.univ.erase p).erase q₀
        have hU_card : U.card = n - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq₀_lt_p.ne, Finset.mem_univ q₀⟩),
            Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]
          omega
        let e : Fin (n - 2) ≃o U := U.orderIsoOfFin hU_card
        have hout2 : ∀ i j : Fin n, ¬ (i ∈ U ∧ j ∈ U) →
            (Y₂ : Matrix (Fin n) (Fin n) F) i j =
              iwahoriRepMat ϖ (Equiv.swap q₀ p) (fun _ ↦ 0) (fun _ ↦ 1) i j := by
          let M₄ : Matrix (Fin n) (Fin n) 𝒪[F] := (1 + N₄) * M₃ * (1 + N₄)ᵀ
          have hM₄_symm : M₄.IsSymm := by
            dsimp [M₄]
            rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
              Matrix.transpose_transpose, hM₃_symm.eq, ← Matrix.mul_assoc]
          have hM₄_eq_gtot : g_tot.val * M * g_tot.valᵀ = M₄ := by
            dsimp [g_tot, M₄, M₃, M₂', M₂, M₁, unipGL]
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          have hM₄_map : M₄.map (algebraMap 𝒪[F] F) = (Y₂ : Matrix (Fin n) (Fin n) F) := by
            dsimp [Y₂]
            rw [coe_symCongr, ← hM_map, ← hM₄_eq_gtot, ← RingHom.mapMatrix_apply,
              ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply]
            have hT : ((algebraMap 𝒪[F] F).mapMatrix g_tot.val)ᵀ =
                (algebraMap 𝒪[F] F).mapMatrix g_tot.valᵀ := rfl
            rw [hT, ← map_mul, ← map_mul]
          have hN₄_row_qp : ∀ i : Fin n, (i = q₀ ∨ i = p) → ∀ l : Fin n,
              (1 + N₄) i l = (1 : Matrix (Fin n) (Fin n) 𝒪[F]) i l := by
            rintro i (rfl | rfl) l <;>
              · rw [Matrix.add_apply]; dsimp [N₄]; simp
          have hM₄_on_qp : ∀ i j : Fin n, (i = q₀ ∨ i = p) → (j = q₀ ∨ j = p) →
              M₄ i j = M₃ i j := by
            intro i j hi hj
            dsimp [M₄]
            rw [Matrix.mul_apply, Finset.sum_eq_single j]
            · rw [Matrix.transpose_apply, hN₄_row_qp j hj j, Matrix.one_apply_eq, mul_one,
                Matrix.mul_apply, Finset.sum_eq_single i]
              · rw [hN₄_row_qp i hi i, Matrix.one_apply_eq, one_mul]
              · intro k _ hk; rw [hN₄_row_qp i hi k, Matrix.one_apply_ne (Ne.symm hk), zero_mul]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro k _ hk
              rw [Matrix.transpose_apply, hN₄_row_qp j hj k, Matrix.one_apply_ne (Ne.symm hk),
                mul_zero]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          have hM₄_off : ∀ k j : Fin n, k ≠ q₀ → k ≠ p → (j = q₀ ∨ j = p) → M₄ k j = 0 := by
            intro k j hkq hkp hj
            dsimp [M₄]
            rw [Matrix.mul_apply, Finset.sum_eq_single j]
            · rw [Matrix.transpose_apply, hN₄_row_qp j hj j, Matrix.one_apply_eq, mul_one,
                Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
                ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
                ← Finset.add_sum_erase _ _
                  (Finset.mem_erase.mpr ⟨hq₀_lt_p.ne, Finset.mem_univ q₀⟩)]
              have hrest : ∑ x ∈ (Finset.univ.erase p).erase q₀, N₄ k x * M₃ x j = 0 := by
                refine Finset.sum_eq_zero fun x hx ↦ ?_
                have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                have hxq : x ≠ q₀ := (Finset.mem_erase.mp hx).1
                simp [N₄, hkq, hkp, hxp, hxq]
              rw [hrest, add_zero]
              rcases hj with rfl | rfl
              · simp [N₄, hkq, hkp, hq₀_lt_p.ne, hM₃_pq, hM₃_qq]
              · simp [N₄, hkq, hkp, hq₀_lt_p.ne, hM₃_qp, hM₃_pp]
            · intro x _ hxj
              rw [Matrix.transpose_apply, hN₄_row_qp j hj x, Matrix.one_apply_ne (Ne.symm hxj),
                mul_zero]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          intro i j hnotU
          rw [← hM₄_map, Matrix.map_apply]
          have hmemU_iff : ∀ x : Fin n, x ∈ U ↔ x ≠ q₀ ∧ x ≠ p := fun x ↦ by
            simp [U, Finset.mem_erase]
          by_cases hiqp : i = q₀ ∨ i = p
          · by_cases hjqp : j = q₀ ∨ j = p
            · rw [hM₄_on_qp i j hiqp hjqp]
              rcases hiqp with rfl | rfl <;> rcases hjqp with rfl | rfl
              · simp [hM₃_qq, iwahoriRepMat_apply, Equiv.swap_apply_left, hq₀_lt_p.ne]
              · simp [hM₃_qp, iwahoriRepMat_apply, Equiv.swap_apply_right]
              · simp [hM₃_pq, iwahoriRepMat_apply, Equiv.swap_apply_left]
              · simp [hM₃_pp, iwahoriRepMat_apply, Equiv.swap_apply_right, hq₀_lt_p.ne']
            · push Not at hjqp
              rw [hM₄_symm.apply j i, hM₄_off j i hjqp.1 hjqp.2 hiqp, map_zero,
                iwahoriRepMat_apply]
              have hne : i ≠ Equiv.swap q₀ p j := by
                rw [Equiv.swap_apply_of_ne_of_ne hjqp.1 hjqp.2]
                rcases hiqp with rfl | rfl
                · exact Ne.symm hjqp.1
                · exact Ne.symm hjqp.2
              simp [hne]
          · push Not at hiqp
            have hjqp : j = q₀ ∨ j = p := by
              by_contra hnj; push Not at hnj
              exact hnotU ⟨(hmemU_iff i).mpr hiqp, (hmemU_iff j).mpr hnj⟩
            rw [hM₄_off i j hiqp.1 hiqp.2 hjqp, map_zero, iwahoriRepMat_apply]
            have hne : i ≠ Equiv.swap q₀ p j := by
              rcases hjqp with rfl | rfl
              · rw [Equiv.swap_apply_left]; exact hiqp.2
              · rw [Equiv.swap_apply_right]; exact hiqp.1
            simp [hne]
        have hswap_U : ∀ i ∈ U, Equiv.swap q₀ p i = i := fun i hi ↦ by
          have h1 : i ≠ q₀ := (Finset.mem_erase.mp hi).1
          have h2 : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          exact Equiv.swap_apply_of_ne_of_ne h1 h2
        obtain ⟨σ, h, ε, h_idx, hY₂_rep⟩ :=
          iwahori_block_descent e hY₂_nondeg (Equiv.swap_mul_self q₀ p) hswap_U (fun _ _ ↦ rfl)
            (fun _ _ ↦ Or.inl rfl) (fun _ _ _ ↦ rfl) hout2
            (fun Z hZ ↦ ih (n - 2) (by omega) hZ)
        have h_eq : iwahoriOrbitSet F n Y₀s = iwahoriOrbitSet F n (iwahoriRepSym ϖ h_idx) :=
          (iwahoriOrbitSet_eq_of_mem hY₂_orb).symm.trans (iwahoriOrbitSet_eq_of_mem hY₂_rep)
        exact ⟨σ, h, ε, h_idx, h_eq ▸ self_mem_iwahoriOrbitSet Y₀s⟩

/-- **Existence and uniqueness of Iwahori symmetric orbit representatives** (Hironaka–Sato,
Theorem 2.1): on a non-dyadic local field ($2 \in \mathcal{O}_F^\times$), for any non-square unit
$\delta \in \mathcal{O}_F^\times$ and uniformizer $\varpi \in F^\times$, every nondegenerate
symmetric matrix $Y \in S_n(F)$ belongs to the Iwahori congruence orbit of a unique admissible
monomial representative $S(\sigma, h, \varepsilon)$. -/
theorem existsUnique_iwahoriRepIndex (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ}
    {Y : symSubmodule F n} (hY : Y ∈ nondegSymSet F n) :
    ∃! idx : {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
        IsIwahoriRepIndex δ p.1 p.2.1 p.2.2},
      Y ∈ iwahoriOrbitSet F n (iwahoriRepSym ϖ idx.2) := by
  obtain ⟨σ, h, ε, h_idx, horb⟩ := exists_iwahoriRepIndex h2u hδ hϖ hY
  refine ⟨⟨(σ, h, ε), h_idx⟩, horb, ?_⟩
  rintro ⟨⟨σ', h', ε'⟩, h_idx'⟩ horb'
  have horb_eq : iwahoriOrbitSet F n (iwahoriRepSym ϖ h_idx') =
      iwahoriOrbitSet F n (iwahoriRepSym ϖ h_idx) :=
    (iwahoriOrbitSet_eq_of_mem horb').symm.trans (iwahoriOrbitSet_eq_of_mem horb)
  obtain ⟨rfl, rfl, rfl⟩ :=
    iwahoriRepIndex_unique_of_iwahoriOrbitSet_eq h2u hδ hϖ h_idx' h_idx horb_eq
  rfl

/-- Partition of the nondegenerate symmetric locus $S_n(F)$ into Iwahori congruence orbits of
admissible monomial representatives $S(\sigma, h, \varepsilon)$. -/
theorem nondegSymSet_eq_iUnion_iwahoriOrbitSet (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ}
    (hδ : ¬ IsSquare δ) {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (n : ℕ) :
    nondegSymSet F n =
      ⋃ idx : {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
          IsIwahoriRepIndex δ p.1 p.2.1 p.2.2},
        iwahoriOrbitSet F n (iwahoriRepSym ϖ idx.2) := by
  ext Y
  simp only [Set.mem_iUnion]
  refine ⟨fun hY ↦ ?_, fun ⟨idx, hY⟩ ↦
    iwahoriOrbitSet_subset_nondegSymSet (iwahoriRepSym_mem_nondegSymSet ϖ idx.2) hY⟩
  obtain ⟨σ, h, ε, h_idx, horb⟩ := exists_iwahoriRepIndex h2u hδ hϖ hY
  exact ⟨⟨(σ, h, ε), h_idx⟩, horb⟩

end Classification

end

end IsNonarchimedeanLocalField
