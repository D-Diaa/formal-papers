/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.Kronecker
public import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.SplitSpectrum

import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Defs
import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Semisimple.Basic
import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.Semisimplicity
import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.Unipotent

/-!
# Multiplicative Jordan–Chevalley Decomposition and Sharp Kronecker Semisimplicity

This module proves the multiplicative Jordan–Chevalley decomposition and coprime finite-order
semisimplicity criterion over arbitrary fields, and deduces the sharp characteristic-independent
Kronecker tensor, contragredient dual, internal-$\mathrm{Hom}$, and conjugation semisimplicity
converses, all proved under standard Lean axioms:

1. Existence, polynomial subalgebra membership, and uniqueness of the multiplicative
   Jordan–Chevalley decomposition $f_X = S \circ U = U \circ S$ for any bijective split-spectrum
   object $X \in \mathrm{Mod}_K^{\mathrm{end}}$ (`exists_mulJordanChevalley_adjoin`,
   `exists_mulJordanChevalley`, `mulJordanChevalley_unique_semisimple`,
   `mulJordanChevalley_unique_unipotent`, `semisimpleMulPart`, `unipotentMulPart`), together with
   finite-order semisimplicity in coprime characteristic (`isSemisimple_of_pow_eq_id`,
   `isSemisimple_of_pow_eq_id_of_isAlgClosed`).
2. Sharp Kronecker tensor semisimplicity converses in arbitrary characteristic
   (`isSemisimple_left_of_isSemisimple_kroneckerTensorObj`,
   `isSemisimple_right_of_isSemisimple_kroneckerTensorObj`, `isSemisimple_kroneckerTensorObj_iff`,
   `isSemisimple_kroneckerTensorObj_iff_of_isAlgClosed`), paired with boundary sharpness witnesses
   when a factor is trivial or non-bijective
   (`isSemisimple_kroneckerTensorObj_unipotentJordanBlock_zero_two`,
   `isSemisimple_kroneckerTensorObj_zeroEndo_unipotentJordanBlock_two`).
3. Equivalence of split spectrum and semisimplicity between $X$ and its contragredient dual $X^*$
   (`hasSplitSpectrum_dualInvObj_iff`, `isSemisimple_dualInvObj_iff`), and sharp
   internal-$\mathrm{Hom}$ and endomorphism-conjugation semisimplicity equivalences
   (`isSemisimple_internalHomObj_iff`, `isSemisimple_internalHomObj_iff_of_isAlgClosed`,
   `isSemisimple_endConjObj_iff`, `isSemisimple_endConjObj_iff_of_isAlgClosed`).

## Main definitions

- `ModuleWithEndo.semisimpleMulPart`, `ModuleWithEndo.unipotentMulPart`: canonical semisimple
  and unipotent factors in the multiplicative Jordan–Chevalley decomposition of `X.endo`.

## Main results

- `ModuleWithEndo.exists_mulJordanChevalley_adjoin`, `ModuleWithEndo.exists_mulJordanChevalley`,
  `ModuleWithEndo.mulJordanChevalley_unique_semisimple`,
  `ModuleWithEndo.mulJordanChevalley_unique_unipotent`: existence, polynomial subalgebra
  membership, and uniqueness of the multiplicative Jordan–Chevalley decomposition.
- `ModuleWithEndo.isSemisimple_of_pow_eq_id`,
  `ModuleWithEndo.isSemisimple_of_pow_eq_id_of_isAlgClosed`: finite-order semisimplicity when
  $(m : K) \ne 0$.
- `ModuleWithEndo.isSemisimple_left_of_isSemisimple_kroneckerTensorObj`,
  `ModuleWithEndo.isSemisimple_right_of_isSemisimple_kroneckerTensorObj`,
  `ModuleWithEndo.isSemisimple_kroneckerTensorObj_iff`,
  `ModuleWithEndo.isSemisimple_kroneckerTensorObj_iff_of_isAlgClosed`: sharp Kronecker tensor
  semisimplicity theorem in arbitrary characteristic, with boundary witnesses
  `ModuleWithEndo.isSemisimple_kroneckerTensorObj_unipotentJordanBlock_zero_two` and
  `ModuleWithEndo.isSemisimple_kroneckerTensorObj_zeroEndo_unipotentJordanBlock_two`.
- `ModuleWithEndo.hasSplitSpectrum_dualInvObj_iff`, `ModuleWithEndo.isSemisimple_dualInvObj_iff`,
  `ModuleWithEndo.isSemisimple_internalHomObj_iff`,
  `ModuleWithEndo.isSemisimple_internalHomObj_iff_of_isAlgClosed`,
  `ModuleWithEndo.isSemisimple_endConjObj_iff`,
  `ModuleWithEndo.isSemisimple_endConjObj_iff_of_isAlgClosed`: contragredient dual,
  internal-$\mathrm{Hom}$, and conjugation semisimplicity equivalences.

## References

* James E. Humphreys, *Linear Algebraic Groups*, Graduate Texts in Mathematics, vol. 21,
  Springer-Verlag, 1975, `doi:10.1007/978-1-4684-9443-3`.
* James E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics, vol. 9, Springer-Verlag, 1972, `doi:10.1007/978-1-4612-6398-2`.
* Roger A. Horn and Charles R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press,
  1991, `doi:10.1017/cbo9780511840371`.
* Nicolas Bourbaki, *Algebra I. Chapters 1–3*, Elements of Mathematics, Springer-Verlag, 1998,
  ISBN `3-540-64243-9`.
-/

public section

namespace PaperLib

section JordanChevalleyKronecker

universe u

open TensorProduct CategoryTheory

namespace ModuleWithEndo

variable {K : Type u} [Field K]

/-- Over a field $K$, an endomorphism annihilated by a product of distinct linear factors
$\prod_{c \in A} (X - c)$ is `IsSemisimple`. -/
lemma isSemisimple_of_aeval_prod_X_sub_C_eq_zero
    {M : Type u} [AddCommGroup M] [Module K M] {f : M →ₗ[K] M} {A : Finset K}
    (hP : Polynomial.aeval f (∏ c ∈ A, (Polynomial.X - Polynomial.C c)) = 0) :
    IsSemisimple f :=
  (isSemisimple_iff_iSup_eigenspace_eq_top f).mpr
    (PaperLib.Module.End.iSup_eigenspace_eq_top_of_aeval_prod_X_sub_C hP)

private lemma aeval_prod_X_sub_C_pow_eq_zero_of_upperTriangular
    {M : Type u} [AddCommGroup M] [Module K M] {f : M →ₗ[K] M}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K M) (diag : ι → K) (A : Finset K) (hA : ∀ j : ι, diag j ∈ A)
    (h_up : ∀ j i : ι, j < i → b.repr (f (b j)) i = 0)
    (h_diag : ∀ j : ι, b.repr (f (b j)) j = diag j) :
    (Polynomial.aeval f (∏ c ∈ A, (Polynomial.X - Polynomial.C c))) ^ Fintype.card ι = 0 := by
  classical
  let P : Polynomial K := ∏ c ∈ A, (Polynomial.X - Polynomial.C c)
  let rk : ι → ℕ := fun j ↦ (Finset.univ.filter (· ≤ j)).card
  let W : ℕ → Submodule K M := fun m ↦ Submodule.span K (b '' {j : ι | rk j ≤ m})
  have h_repr_mem : ∀ (m : ℕ) (x : M), (∀ i : ι, m < rk i → b.repr x i = 0) → x ∈ W m := by
    intro m x hx
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases him : rk i ≤ m
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, him, rfl⟩)
    · rw [hx i (not_le.mp him), zero_smul]; exact Submodule.zero_mem _
  have hf_inv : ∀ (m : ℕ) {x : M}, x ∈ W m → f x ∈ W m := by
    intro m x hx
    suffices Submodule.map f (W m) ≤ W m from this ⟨x, hx, rfl⟩
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    refine h_repr_mem m (f (b j)) fun i hi ↦ h_up j i ?_
    by_contra hij
    have hsub : Finset.univ.filter (· ≤ i) ⊆ Finset.univ.filter (· ≤ j) := fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact le_trans hk (not_lt.mp hij)
    exact not_le_of_gt hi (le_trans (Finset.card_le_card hsub) hj)
  have haeval_inv : ∀ (Q : Polynomial K) (m : ℕ) {x : M},
      x ∈ W m → (Polynomial.aeval f Q) x ∈ W m := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      intro m x hx
      rw [map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ (hp m hx) (hq m hx)
    | monomial d c =>
      intro m x hx
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        LinearMap.smul_apply]
      refine Submodule.smul_mem _ c ?_
      induction d with
      | zero => simpa using hx
      | succ d ih => rw [pow_succ', mul_apply_eq_comp]; exact hf_inv m ih
  have hP_step : ∀ (m : ℕ) {x : M}, x ∈ W (m + 1) → (Polynomial.aeval f P) x ∈ W m := by
    intro m x hx
    suffices Submodule.map (Polynomial.aeval f P) (W (m + 1)) ≤ W m from this ⟨x, hx, rfl⟩
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    have hP_fac : P = (∏ c ∈ A.erase (diag j), (Polynomial.X - Polynomial.C c)) *
        (Polynomial.X - Polynomial.C (diag j)) := by
      dsimp [P]
      rw [← Finset.mul_prod_erase A _ (hA j), mul_comm]
    rw [hP_fac, map_mul, mul_apply_eq_comp]
    refine haeval_inv _ m (h_repr_mem m _ fun i hi ↦ ?_)
    have hsub_app : (Polynomial.aeval f (Polynomial.X - Polynomial.C (diag j))) (b j) =
        f (b j) - diag j • b j := by simp
    rw [hsub_app, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
      Module.Basis.repr_self, smul_eq_mul]
    rcases lt_trichotomy j i with hji | rfl | hij
    · simp [h_up j i hji, ne_of_lt hji]
    · simp [h_diag j]
    · exfalso
      have hssub : Finset.univ.filter (· ≤ i) ⊂ Finset.univ.filter (· ≤ j) :=
        Finset.ssubset_iff_of_subset (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact le_trans hk (le_of_lt hij)) |>.mpr ⟨j, by simp, by simp [not_le_of_gt hij]⟩
      have hlt_rk : rk i < rk j := Finset.card_lt_card hssub
      have hj_le : rk j ≤ m + 1 := hj
      omega
  have hpow_step : ∀ (k : ℕ) {x : M}, x ∈ W k → ((Polynomial.aeval f P) ^ k) x ∈ W 0 := by
    intro k
    induction k with
    | zero => intro x hx; exact hx
    | succ k ih => intro x hx; rw [pow_succ, mul_apply_eq_comp]; exact ih (hP_step k hx)
  have hW0 : W 0 = ⊥ := by
    have hempty : {j : ι | rk j ≤ 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun j hj ↦
        not_le_of_gt (Finset.card_pos.mpr ⟨j, by simp⟩) hj
    dsimp [W]
    rw [hempty, Set.image_empty, Submodule.span_empty]
  refine LinearMap.ext fun x ↦ ?_
  have hx_top : x ∈ W (Fintype.card ι) := h_repr_mem (Fintype.card ι) x fun i hi ↦
    False.elim (not_le_of_gt hi (Finset.card_le_univ _))
  have hmem0 := hpow_step (Fintype.card ι) hx_top
  rwa [hW0, Submodule.mem_bot] at hmem0

/-- Existence and polynomial membership of the multiplicative Jordan–Chevalley decomposition for
any bijective split-spectrum object $X \in \mathrm{Mod}_K^{\mathrm{end}}$ over a field $K$. -/
theorem exists_mulJordanChevalley_adjoin {X : ModuleWithEndo.{u} K}
    (hsplit : HasSplitSpectrum X) (hbij : Function.Bijective X.endo) :
    ∃ S U : X.M →ₗ[K] X.M,
      S ∈ Algebra.adjoin K ({(X.endo : Module.End K X.M)} : Set (Module.End K X.M)) ∧
      IsSemisimple S ∧ Function.Bijective S ∧ IsUnipotentEndo U ∧
      S ∘ₗ U = X.endo ∧ U ∘ₗ S = X.endo := by
  classical
  rw [hasSplitSpectrum_iff] at hsplit
  rcases hsplit with ⟨ι, hfin, hord, b, diag, h_up, h_diag, _⟩
  let T : Module.End K X.M := X.endo
  let A : Finset K := Finset.univ.image diag
  let P : Polynomial K := ∏ c ∈ A, (Polynomial.X - Polynomial.C c)
  have hP_sep : P.Separable := Polynomial.separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ ↦ id
  have hP_nil : IsNilpotent (Polynomial.aeval T P) :=
    ⟨Fintype.card ι, aeval_prod_X_sub_C_pow_eq_zero_of_upperTriangular b diag A
      (fun j ↦ Finset.mem_image_of_mem diag (Finset.mem_univ j)) h_up h_diag⟩
  obtain ⟨n₀, hn₀_mem, s₀, hs₀_mem, ⟨hn₀_nil, -, hns₀_comm, hT_eq⟩, haeval_s₀_zero⟩ :=
    PaperLib.Module.End.exists_isAdditiveJordanDecomposition_of_separable_of_isNilpotent_aeval
      hP_sep hP_nil
  have hn₀T_comm : Commute n₀ T := (Algebra.commute_of_mem_adjoin_self hn₀_mem).symm
  have hs₀_ss : IsSemisimple s₀ := isSemisimple_of_aeval_prod_X_sub_C_eq_zero haeval_s₀_zero
  let eT := LinearEquiv.ofBijective X.endo hbij
  have huT : IsUnit T :=
    ⟨⟨T, eT.symm.toLinearMap, LinearMap.ext eT.right_inv, LinearMap.ext eT.left_inv⟩, rfl⟩
  have hs₀_unit : IsUnit s₀ := by
    have heq : s₀ = -n₀ + T := by rw [hT_eq]; abel
    exact heq ▸ hn₀_nil.neg.isUnit_add_right_of_commute huT hn₀T_comm.neg_left
  rcases hs₀_unit with ⟨uS, rfl⟩
  let sInv : Module.End K X.M := uS.inv
  have hsInv_n₀_comm : Commute sInv n₀ := Commute.units_inv_left hns₀_comm.symm
  let U : Module.End K X.M := 1 + sInv * n₀
  have hU_sub : U - LinearMap.id = sInv * n₀ := add_sub_cancel_left 1 (sInv * n₀)
  have hU_unip : IsUnipotentEndo U := by
    rw [isUnipotentEndo_iff, hU_sub]
    exact hsInv_n₀_comm.isNilpotent_mul_left hn₀_nil
  have hSU : uS.val * U = T := by
    dsimp [U]; rw [mul_add, mul_one, ← mul_assoc, uS.val_inv, one_mul, hT_eq, add_comm]
  have hUS : U * uS.val = T := by
    dsimp [U]
    rw [add_mul, one_mul, hsInv_n₀_comm.eq, mul_assoc, uS.inv_val, mul_one, hT_eq, add_comm]
  have hS_bij : Function.Bijective uS.val :=
    Equiv.bijective ⟨uS.val, uS.inv,
      fun x ↦ LinearMap.congr_fun uS.inv_val x,
      fun x ↦ LinearMap.congr_fun uS.val_inv x⟩
  exact ⟨uS.val, U, hs₀_mem, hs₀_ss, hS_bij, hU_unip, hSU, hUS⟩

/-- Existence of the multiplicative Jordan–Chevalley decomposition $T = S \circ U = U \circ S$ for
any bijective split-spectrum object $X \in \mathrm{Mod}_K^{\mathrm{end}}$ over a field $K$. -/
theorem exists_mulJordanChevalley {X : ModuleWithEndo.{u} K}
    (hsplit : HasSplitSpectrum X) (hbij : Function.Bijective X.endo) :
    ∃ S U : X.M →ₗ[K] X.M,
      IsSemisimple S ∧ Function.Bijective S ∧ IsUnipotentEndo U ∧
      S ∘ₗ U = X.endo ∧ U ∘ₗ S = X.endo := by
  obtain ⟨S, U, _, hS, hSbij, hU, hSU, hUS⟩ := exists_mulJordanChevalley_adjoin hsplit hbij
  exact ⟨S, U, hS, hSbij, hU, hSU, hUS⟩

/-- Uniqueness of the semisimple factor in the multiplicative Jordan–Chevalley decomposition over
any field $K$. -/
theorem mulJordanChevalley_unique_semisimple {X : ModuleWithEndo.{u} K}
    (hsplit : HasSplitSpectrum X) (hbij : Function.Bijective X.endo)
    {S₁ U₁ S₂ U₂ : X.M →ₗ[K] X.M}
    (hS₁ : IsSemisimple S₁) (hU₁ : IsUnipotentEndo U₁)
    (hSU₁ : S₁ ∘ₗ U₁ = X.endo) (hUS₁ : U₁ ∘ₗ S₁ = X.endo)
    (hS₂ : IsSemisimple S₂) (hU₂ : IsUnipotentEndo U₂)
    (hSU₂ : S₂ ∘ₗ U₂ = X.endo) (hUS₂ : U₂ ∘ₗ S₂ = X.endo) :
    S₁ = S₂ := by
  have : Module.Finite K X.M := hsplit.finite
  obtain ⟨S₀, U₀, hS₀_mem, hS₀_ss, _, hU₀_unip, hSU₀, hUS₀⟩ :=
    exists_mulJordanChevalley_adjoin hsplit hbij
  suffices ∀ (S U : X.M →ₗ[K] X.M), IsSemisimple S → IsUnipotentEndo U →
      S ∘ₗ U = X.endo → U ∘ₗ S = X.endo → S = S₀ by
    rw [this S₁ U₁ hS₁ hU₁ hSU₁ hUS₁, this S₂ U₂ hS₂ hU₂ hSU₂ hUS₂]
  intro S U hS hU hSU hUS
  let T : Module.End K X.M := X.endo
  have hST_comm : Commute (S : Module.End K X.M) T := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    calc S ∘ₗ X.endo = S ∘ₗ (U ∘ₗ S) := by rw [hUS]
      _ = (S ∘ₗ U) ∘ₗ S := (LinearMap.comp_assoc S U S).symm
      _ = X.endo ∘ₗ S := by rw [hSU]
  have hSS₀_comm : Commute S S₀ :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hS₀_mem hST_comm
  have hdiff_ss : IsSemisimple (S - S₀) := IsSemisimple.sub_of_commute hSS₀_comm hS hS₀_ss
  let N : Module.End K X.M := (S : Module.End K X.M) * (U - 1)
  let N₀ : Module.End K X.M := (S₀ : Module.End K X.M) * (U₀ - 1)
  have hN_eq : N = T - S := by dsimp [N]; rw [mul_sub, mul_one]; exact congr_arg (· - S) hSU
  have hN₀_eq : N₀ = T - S₀ := by dsimp [N₀]; rw [mul_sub, mul_one]; exact congr_arg (· - S₀) hSU₀
  have hcSU : Commute (S : Module.End K X.M) U := hSU.trans hUS.symm
  have hcS₀U₀ : Commute (S₀ : Module.End K X.M) U₀ := hSU₀.trans hUS₀.symm
  have hN_nil : IsNilpotent N :=
    (hcSU.sub_right (Commute.one_right _)).isNilpotent_mul_left (isUnipotentEndo_iff.mp hU)
  have hN₀_nil : IsNilpotent N₀ :=
    (hcS₀U₀.sub_right (Commute.one_right _)).isNilpotent_mul_left (isUnipotentEndo_iff.mp hU₀_unip)
  have hTS₀_comm : Commute T (S₀ : Module.End K X.M) := Algebra.commute_of_mem_adjoin_self hS₀_mem
  have hNN₀_comm : Commute N₀ N := by
    rw [hN_eq, hN₀_eq]
    exact ((Commute.refl T).sub_right hST_comm.symm).sub_left
      (hTS₀_comm.symm.sub_right hSS₀_comm.symm)
  have hsub_eq : (S - S₀ : Module.End K X.M) = N₀ - N := by rw [hN_eq, hN₀_eq]; abel
  have hdiff_nil : IsNilpotent (S - S₀) := by
    rw [hsub_eq]
    exact hNN₀_comm.isNilpotent_sub hN₀_nil hN_nil
  exact sub_eq_zero.mp (eq_zero_of_isSemisimple_of_isNilpotent hdiff_ss hdiff_nil)

/-- Uniqueness of the unipotent factor in the multiplicative Jordan–Chevalley decomposition over
any field $K$. -/
theorem mulJordanChevalley_unique_unipotent {X : ModuleWithEndo.{u} K}
    (hsplit : HasSplitSpectrum X) (hbij : Function.Bijective X.endo)
    {S₁ U₁ S₂ U₂ : X.M →ₗ[K] X.M}
    (hS₁ : IsSemisimple S₁) (hS₁_bij : Function.Bijective S₁) (hU₁ : IsUnipotentEndo U₁)
    (hSU₁ : S₁ ∘ₗ U₁ = X.endo) (hUS₁ : U₁ ∘ₗ S₁ = X.endo)
    (hS₂ : IsSemisimple S₂) (hU₂ : IsUnipotentEndo U₂)
    (hSU₂ : S₂ ∘ₗ U₂ = X.endo) (hUS₂ : U₂ ∘ₗ S₂ = X.endo) :
    U₁ = U₂ := by
  have hSeq := mulJordanChevalley_unique_semisimple hsplit hbij
    hS₁ hU₁ hSU₁ hUS₁ hS₂ hU₂ hSU₂ hUS₂
  subst hSeq
  exact LinearMap.ext fun x ↦ hS₁_bij.1 (LinearMap.congr_fun (hSU₁.trans hSU₂.symm) x)

/-- Semisimple factor of the multiplicative Jordan–Chevalley decomposition of $X.\mathrm{endo}$. -/
@[expose] noncomputable def semisimpleMulPart {X : ModuleWithEndo.{u} K}
    (hsplit : HasSplitSpectrum X) (hbij : Function.Bijective X.endo) : X.M →ₗ[K] X.M :=
  (exists_mulJordanChevalley hsplit hbij).choose

/-- Equational unfolding of `semisimpleMulPart`. -/
lemma semisimpleMulPart_def {X : ModuleWithEndo.{u} K}
    (hsplit : HasSplitSpectrum X) (hbij : Function.Bijective X.endo) :
    semisimpleMulPart hsplit hbij = (exists_mulJordanChevalley hsplit hbij).choose :=
  rfl

/-- Unipotent factor of the multiplicative Jordan–Chevalley decomposition of $X.\mathrm{endo}$. -/
@[expose] noncomputable def unipotentMulPart {X : ModuleWithEndo.{u} K}
    (hsplit : HasSplitSpectrum X) (hbij : Function.Bijective X.endo) : X.M →ₗ[K] X.M :=
  (exists_mulJordanChevalley hsplit hbij).choose_spec.choose

/-- Equational unfolding of `unipotentMulPart`. -/
lemma unipotentMulPart_def {X : ModuleWithEndo.{u} K}
    (hsplit : HasSplitSpectrum X) (hbij : Function.Bijective X.endo) :
    unipotentMulPart hsplit hbij =
      (exists_mulJordanChevalley hsplit hbij).choose_spec.choose :=
  rfl

/-- `semisimpleMulPart` satisfies `IsSemisimple`. -/
lemma isSemisimple_semisimpleMulPart {X : ModuleWithEndo.{u} K}
    (hsplit : HasSplitSpectrum X) (hbij : Function.Bijective X.endo) :
    IsSemisimple (semisimpleMulPart hsplit hbij) :=
  (exists_mulJordanChevalley hsplit hbij).choose_spec.choose_spec.1

/-- `semisimpleMulPart` is bijective. -/
lemma bijective_semisimpleMulPart {X : ModuleWithEndo.{u} K}
    (hsplit : HasSplitSpectrum X) (hbij : Function.Bijective X.endo) :
    Function.Bijective (semisimpleMulPart hsplit hbij) :=
  (exists_mulJordanChevalley hsplit hbij).choose_spec.choose_spec.2.1

/-- `unipotentMulPart` satisfies `IsUnipotentEndo`. -/
lemma isUnipotentEndo_unipotentMulPart {X : ModuleWithEndo.{u} K}
    (hsplit : HasSplitSpectrum X) (hbij : Function.Bijective X.endo) :
    IsUnipotentEndo (unipotentMulPart hsplit hbij) :=
  (exists_mulJordanChevalley hsplit hbij).choose_spec.choose_spec.2.2.1

/-- Composition `semisimpleMulPart ∘ₗ unipotentMulPart` recovers `X.endo`. -/
@[simp, grind =]
lemma semisimpleMulPart_comp_unipotentMulPart {X : ModuleWithEndo.{u} K}
    (hsplit : HasSplitSpectrum X) (hbij : Function.Bijective X.endo) :
    semisimpleMulPart hsplit hbij ∘ₗ unipotentMulPart hsplit hbij = X.endo :=
  (exists_mulJordanChevalley hsplit hbij).choose_spec.choose_spec.2.2.2.1

/-- Composition `unipotentMulPart ∘ₗ semisimpleMulPart` recovers `X.endo`. -/
@[simp, grind =]
lemma unipotentMulPart_comp_semisimpleMulPart {X : ModuleWithEndo.{u} K}
    (hsplit : HasSplitSpectrum X) (hbij : Function.Bijective X.endo) :
    unipotentMulPart hsplit hbij ∘ₗ semisimpleMulPart hsplit hbij = X.endo :=
  (exists_mulJordanChevalley hsplit hbij).choose_spec.choose_spec.2.2.2.2

/-- Finite-order semisimplicity in coprime characteristic: if $X$ has split spectrum over $K$,
$f_X^m = \mathrm{id}$ for $m \in \mathbb{N}$ with $(m : K) \ne 0$ (automatic in characteristic $0$
for $m \ge 1$), then $f_X$ satisfies `IsSemisimple`. -/
theorem isSemisimple_of_pow_eq_id {X : ModuleWithEndo.{u} K}
    (hsplit : HasSplitSpectrum X) {m : ℕ} (hm : (m : K) ≠ 0)
    (hpow : (X.endo : Module.End K X.M) ^ m = 1) :
    IsSemisimple X.endo := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hm (by simp [h0])
  let g : Module.End K X.M := (X.endo : Module.End K X.M) ^ (m - 1)
  have hinv : (X.endo : Module.End K X.M) * g = 1 := by
    dsimp [g]; rw [← pow_succ', Nat.sub_add_cancel hm_pos, hpow]
  have hinv' : g * (X.endo : Module.End K X.M) = 1 := by
    dsimp [g]; rw [← pow_succ, Nat.sub_add_cancel hm_pos, hpow]
  have hbij : Function.Bijective X.endo :=
    Equiv.bijective ⟨X.endo, g,
      fun x ↦ LinearMap.congr_fun hinv' x, fun x ↦ LinearMap.congr_fun hinv x⟩
  obtain ⟨S, U, _, hS_ss, hS_bij, hU_unip, hSU, hUS⟩ :=
    exists_mulJordanChevalley_adjoin hsplit hbij
  have hcSU : Commute (S : Module.End K X.M) U := hSU.trans hUS.symm
  have hSm_Um : (S : Module.End K X.M) ^ m * (U : Module.End K X.M) ^ m = 1 := by
    rw [← hcSU.mul_pow, Module.End.mul_eq_comp, hSU, hpow]
  have hS_ss' := hS_ss
  rw [isSemisimple_iff] at hS_ss
  rcases hS_ss with ⟨ι, b, μ, hb⟩
  let eS := LinearEquiv.ofBijective S hS_bij
  have hμ_ne : ∀ i : ι, μ i ≠ 0 := fun i h0 ↦ b.ne_zero i <| eS.injective <| by
    have hbi : eS (b i) = S (b i) := rfl
    rw [hbi, hb i, h0, zero_smul, map_zero]
  have hSm_pow : ∀ (k : ℕ) (i : ι), ((S : Module.End K X.M) ^ k) (b i) = (μ i) ^ k • b i := by
    intro k i
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hb i, smul_smul, pow_succ]
  have hUm_ss : IsSemisimple ((U : Module.End K X.M) ^ m) := by
    refine isSemisimple_of_basis_smul b (fun i ↦ ((μ i) ^ m)⁻¹) fun i ↦ ?_
    have hSm_inv : ((S : Module.End K X.M) ^ m) (((μ i) ^ m)⁻¹ • b i) = b i := by
      rw [map_smul, hSm_pow m i, smul_smul, inv_mul_cancel₀ (pow_ne_zero m (hμ_ne i)), one_smul]
    have hcomm_pow : ((S : Module.End K X.M) * U) ^ m = ((U : Module.End K X.M) * S) ^ m := by
      rw [hcSU.eq]
    have hUm_Sm : (U : Module.End K X.M) ^ m * (S : Module.End K X.M) ^ m = 1 := by
      rw [← hcSU.symm.mul_pow, ← hcomm_pow, hcSU.mul_pow, hSm_Um]
    have h2 := LinearMap.congr_fun hUm_Sm (((μ i) ^ m)⁻¹ • b i)
    rw [mul_apply_eq_comp, hSm_inv, one_apply_eq_self] at h2
    exact h2
  have hUm_unip : IsUnipotentEndo ((U : Module.End K X.M) ^ m) := by
    have hU_nil : IsNilpotent ((U : Module.End K X.M) - 1) := isUnipotentEndo_iff.mp hU_unip
    let N : Module.End K X.M := (U : Module.End K X.M) - 1
    have hU_eq : (U : Module.End K X.M) = 1 + N := (add_sub_cancel 1 (U : Module.End K X.M)).symm
    have hpow_sub : ∀ k : ℕ, IsNilpotent ((1 + N) ^ k - 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : (1 + N) ^ (k + 1) - 1 = ((1 + N) ^ k - 1) * (1 + N) + N := by
          rw [pow_succ, sub_mul, one_mul]; abel
        rw [hstep]
        have hc1 : Commute ((1 + N) ^ k - 1) (1 + N) :=
          ((Commute.refl (1 + N)).pow_left k).sub_left (Commute.one_left _)
        have h1N : Commute (1 + N) N := (Commute.one_left N).add_left (Commute.refl N)
        have hc2 : Commute (((1 + N) ^ k - 1) * (1 + N)) N :=
          ((h1N.pow_left k).sub_left (Commute.one_left N)).mul_left h1N
        exact hc2.isNilpotent_add (hc1.isNilpotent_mul_right ih) hU_nil
    rw [isUnipotentEndo_iff, hU_eq]
    exact hpow_sub m
  have hUm_id : (U : Module.End K X.M) ^ m = 1 :=
    eq_id_of_isSemisimple_of_isUnipotentEndo hUm_ss hUm_unip
  have hU_id : U = LinearMap.id :=
    eq_id_of_isUnipotentEndo_of_pow_eq_one hU_unip hm.isUnit hUm_id
  have hX_eq : X.endo = S := by
    rw [← hSU, hU_id, LinearMap.comp_id]
  exact hX_eq ▸ hS_ss'

/-- Finite-order semisimplicity over an algebraically closed field $K$ when $(m : K) \ne 0$. -/
theorem isSemisimple_of_pow_eq_id_of_isAlgClosed [IsAlgClosed K]
    (X : ModuleWithEndo.{u} K) [Module.Finite K X.M] {m : ℕ} (hm : (m : K) ≠ 0)
    (hpow : (X.endo : Module.End K X.M) ^ m = 1) :
    IsSemisimple X.endo :=
  isSemisimple_of_pow_eq_id (hasSplitSpectrum_of_isAlgClosed X) hm hpow

private lemma exists_ne_zero_smul_id_of_tensorProduct_map_eq_id
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [Nontrivial M₁] [Nontrivial M₂] {U₁ : M₁ →ₗ[K] M₁} {U₂ : M₂ →ₗ[K] M₂}
    (h : TensorProduct.map U₁ U₂ = LinearMap.id) :
    ∃ α : K, α ≠ 0 ∧ U₁ = α • LinearMap.id := by
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : M₁)
  obtain ⟨v₂, hv₂⟩ := exists_ne (0 : M₂)
  let b₂ := Module.Basis.ofVectorSpace K M₂
  obtain ⟨i₂, hi₂⟩ := Finsupp.support_nonempty_iff.mpr (b₂.repr.map_ne_zero_iff.mpr hv₂)
  let φ : M₂ →ₗ[K] K := (Finsupp.lapply i₂) ∘ₗ b₂.repr.toLinearMap
  have hφv₂ : φ v₂ ≠ 0 := Finsupp.mem_support_iff.mp hi₂
  let contract : M₁ ⊗[K] M₂ →ₗ[K] M₁ :=
    TensorProduct.lift
      { toFun := fun x ↦ LinearMap.smulRight φ x
        map_add' := fun x y ↦ LinearMap.ext fun z ↦ smul_add (φ z) x y
        map_smul' := fun c x ↦ LinearMap.ext fun z ↦ smul_comm (φ z) c x }
  have hrel : ∀ x : M₁, φ (U₂ v₂) • U₁ x = φ v₂ • x := fun x ↦ by
    simpa [contract] using congr_arg contract (LinearMap.congr_fun h (x ⊗ₜ[K] v₂))
  have hc₂ : φ (U₂ v₂) ≠ 0 := fun h0 ↦ by
    have hv₁0 := hrel v₁
    rw [h0, zero_smul] at hv₁0
    exact smul_ne_zero hφv₂ hv₁ hv₁0.symm
  refine ⟨(φ (U₂ v₂))⁻¹ * φ v₂, mul_ne_zero (inv_ne_zero hc₂) hφv₂, LinearMap.ext fun x ↦ ?_⟩
  simpa [inv_smul_smul₀ hc₂, smul_smul] using congr_arg ((φ (U₂ v₂))⁻¹ • ·) (hrel x)

/-- If $U_1$ is unipotent on a nontrivial $K$-vector space $M_1$, $M_2$ is nontrivial, and
$U_1 \otimes U_2 = \mathrm{id}$, then $U_1 = \mathrm{id}$. -/
lemma eq_id_left_of_tensorProduct_map_eq_id_of_isUnipotentEndo
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [Nontrivial M₁] [Nontrivial M₂] {U₁ : M₁ →ₗ[K] M₁} {U₂ : M₂ →ₗ[K] M₂}
    (hU₁ : IsUnipotentEndo U₁) (h : TensorProduct.map U₁ U₂ = LinearMap.id) :
    U₁ = LinearMap.id := by
  obtain ⟨α, _, hα⟩ := exists_ne_zero_smul_id_of_tensorProduct_map_eq_id h
  exact eq_id_of_isSemisimple_of_isUnipotentEndo (hα ▸ isSemisimple_smul_id_of_free α) hU₁

/-- Left factor semisimplicity converse for `kroneckerTensorObj` on nontrivial split-spectrum
objects with bijective endomorphisms over any field $K$. -/
theorem isSemisimple_left_of_isSemisimple_kroneckerTensorObj
    {X₁ X₂ : ModuleWithEndo.{u} K} [Nontrivial X₁.M] [Nontrivial X₂.M]
    (hsplit₁ : HasSplitSpectrum X₁) (hsplit₂ : HasSplitSpectrum X₂)
    (hbij₁ : Function.Bijective X₁.endo) (hbij₂ : Function.Bijective X₂.endo)
    (hss : IsSemisimple (X₁.kroneckerTensorObj X₂).endo) :
    IsSemisimple X₁.endo := by
  let S₁ := semisimpleMulPart hsplit₁ hbij₁
  let U₁ := unipotentMulPart hsplit₁ hbij₁
  let S₂ := semisimpleMulPart hsplit₂ hbij₂
  let U₂ := unipotentMulPart hsplit₂ hbij₂
  let XS₁ : ModuleWithEndo.{u} K := { M := X₁.M, endo := S₁ }
  let XS₂ : ModuleWithEndo.{u} K := { M := X₂.M, endo := S₂ }
  let XU₁ : ModuleWithEndo.{u} K := { M := X₁.M, endo := U₁ }
  let XU₂ : ModuleWithEndo.{u} K := { M := X₂.M, endo := U₂ }
  have hS₁_ss := isSemisimple_semisimpleMulPart hsplit₁ hbij₁
  have hU₁_unip := isUnipotentEndo_unipotentMulPart hsplit₁ hbij₁
  have hS_ss : IsSemisimple (TensorProduct.map S₁ S₂) :=
    isSemisimple_kroneckerTensorObj (X := XS₁) (Y := XS₂) hS₁_ss
      (isSemisimple_semisimpleMulPart hsplit₂ hbij₂)
  have hS_bij : Function.Bijective (TensorProduct.map S₁ S₂) :=
    bijective_kroneckerTensorObj_endo (X := XS₁) (Y := XS₂)
      (bijective_semisimpleMulPart hsplit₁ hbij₁) (bijective_semisimpleMulPart hsplit₂ hbij₂)
  have hU_unip : IsUnipotentEndo (TensorProduct.map U₁ U₂) :=
    isUnipotentEndo_kroneckerTensorObj (X₁ := XU₁) (X₂ := XU₂) hU₁_unip
      (isUnipotentEndo_unipotentMulPart hsplit₂ hbij₂)
  have hSU : TensorProduct.map S₁ S₂ ∘ₗ TensorProduct.map U₁ U₂ =
      (X₁.kroneckerTensorObj X₂).endo := by
    rw [kroneckerTensorObj_endo, ← TensorProduct.map_comp, semisimpleMulPart_comp_unipotentMulPart,
      semisimpleMulPart_comp_unipotentMulPart]
  have hUS : TensorProduct.map U₁ U₂ ∘ₗ TensorProduct.map S₁ S₂ =
      (X₁.kroneckerTensorObj X₂).endo := by
    rw [kroneckerTensorObj_endo, ← TensorProduct.map_comp, unipotentMulPart_comp_semisimpleMulPart,
      unipotentMulPart_comp_semisimpleMulPart]
  have hU_eq_id : TensorProduct.map U₁ U₂ = LinearMap.id :=
    mulJordanChevalley_unique_unipotent
      (hasSplitSpectrum_kroneckerTensorObj hsplit₁ hsplit₂)
      (bijective_kroneckerTensorObj_endo hbij₁ hbij₂)
      hS_ss hS_bij hU_unip hSU hUS
      hss isUnipotentEndo_id (LinearMap.comp_id _) (LinearMap.id_comp _)
  have hU₁_id : U₁ = LinearMap.id :=
    eq_id_left_of_tensorProduct_map_eq_id_of_isUnipotentEndo hU₁_unip hU_eq_id
  have hX₁_eq : X₁.endo = S₁ := by
    calc X₁.endo = S₁ ∘ₗ U₁ := (semisimpleMulPart_comp_unipotentMulPart hsplit₁ hbij₁).symm
      _ = S₁ := by rw [hU₁_id, LinearMap.comp_id]
  exact hX₁_eq ▸ hS₁_ss

/-- Right factor semisimplicity converse for `kroneckerTensorObj` on nontrivial split-spectrum
objects with bijective endomorphisms over any field $K$. -/
theorem isSemisimple_right_of_isSemisimple_kroneckerTensorObj
    {X₁ X₂ : ModuleWithEndo.{u} K} [Nontrivial X₁.M] [Nontrivial X₂.M]
    (hsplit₁ : HasSplitSpectrum X₁) (hsplit₂ : HasSplitSpectrum X₂)
    (hbij₁ : Function.Bijective X₁.endo) (hbij₂ : Function.Bijective X₂.endo)
    (hss : IsSemisimple (X₁.kroneckerTensorObj X₂).endo) :
    IsSemisimple X₂.endo := by
  have hss' : IsSemisimple (X₂.kroneckerTensorObj X₁).endo :=
    (isSemisimple_iff_of_iso (kroneckerBraiding X₁ X₂)).mp hss
  exact isSemisimple_left_of_isSemisimple_kroneckerTensorObj hsplit₂ hsplit₁ hbij₂ hbij₁ hss'

/-- **Kronecker Tensor Semisimplicity Theorem**: for nontrivial split-spectrum objects
$X_1, X_2 \in \mathrm{Mod}_K^{\mathrm{end}}$ with bijective endomorphisms over any field $K$ (in
arbitrary characteristic), $X_1 \otimes^{\mathrm{Kr}}_K X_2$ is semisimple if and only if both
$X_1$ and $X_2$ are semisimple. -/
theorem isSemisimple_kroneckerTensorObj_iff
    {X₁ X₂ : ModuleWithEndo.{u} K} [Nontrivial X₁.M] [Nontrivial X₂.M]
    (hsplit₁ : HasSplitSpectrum X₁) (hsplit₂ : HasSplitSpectrum X₂)
    (hbij₁ : Function.Bijective X₁.endo) (hbij₂ : Function.Bijective X₂.endo) :
    IsSemisimple (X₁.kroneckerTensorObj X₂).endo ↔
      IsSemisimple X₁.endo ∧ IsSemisimple X₂.endo :=
  ⟨fun hss ↦ ⟨isSemisimple_left_of_isSemisimple_kroneckerTensorObj hsplit₁ hsplit₂ hbij₁ hbij₂ hss,
    isSemisimple_right_of_isSemisimple_kroneckerTensorObj hsplit₁ hsplit₂ hbij₁ hbij₂ hss⟩,
   fun ⟨h₁, h₂⟩ ↦ isSemisimple_kroneckerTensorObj h₁ h₂⟩

/-- **Kronecker Tensor Semisimplicity Theorem over algebraically closed fields**: for nontrivial
finite-dimensional objects $X_1, X_2 \in \mathrm{Mod}_K^{\mathrm{end}}$ with bijective
endomorphisms over an algebraically closed field $K$ of arbitrary characteristic,
$X_1 \otimes^{\mathrm{Kr}}_K X_2$ is semisimple if and only if both $X_1$ and $X_2$ are
semisimple. -/
theorem isSemisimple_kroneckerTensorObj_iff_of_isAlgClosed [IsAlgClosed K]
    {X₁ X₂ : ModuleWithEndo.{u} K} [Module.Finite K X₁.M] [Module.Finite K X₂.M]
    [Nontrivial X₁.M] [Nontrivial X₂.M]
    (hbij₁ : Function.Bijective X₁.endo) (hbij₂ : Function.Bijective X₂.endo) :
    IsSemisimple (X₁.kroneckerTensorObj X₂).endo ↔
      IsSemisimple X₁.endo ∧ IsSemisimple X₂.endo :=
  isSemisimple_kroneckerTensorObj_iff
    (hasSplitSpectrum_of_isAlgClosed X₁) (hasSplitSpectrum_of_isAlgClosed X₂) hbij₁ hbij₂

/-- Boundary sharpness witness for `[Nontrivial]`: tensoring the subsingleton rank-$0$ Jordan block
`unipotentJordanBlock K 0` with the non-semisimple rank-$2$ Jordan block `unipotentJordanBlock K 2`
yields a semisimple Kronecker tensor product despite `unipotentJordanBlock K 2` not being
semisimple. -/
lemma isSemisimple_kroneckerTensorObj_unipotentJordanBlock_zero_two :
    IsSemisimple
      ((unipotentJordanBlock K 0).kroneckerTensorObj (unipotentJordanBlock K 2)).endo := by
  have : Subsingleton ((unipotentJordanBlock K 0).kroneckerTensorObj
      (unipotentJordanBlock K 2)).M := inferInstance
  exact isSemisimple_of_subsingleton _

/-- Boundary sharpness witness for `Function.Bijective` on nontrivial carriers: tensoring the
non-bijective object `zeroEndo K` with the non-semisimple rank-$2$ Jordan block
`unipotentJordanBlock K 2` yields the zero endomorphism, which is semisimple. -/
lemma isSemisimple_kroneckerTensorObj_zeroEndo_unipotentJordanBlock_two :
    IsSemisimple ((zeroEndo K).kroneckerTensorObj (unipotentJordanBlock K 2)).endo := by
  have hzero : ((zeroEndo K).kroneckerTensorObj (unipotentJordanBlock K 2)).endo = 0 :=
    TensorProduct.ext' fun _ _ ↦ by
      rw [kroneckerTensorObj_endo_tmul, zeroEndo_endo]
      simp
  rw [hzero]
  simpa using isSemisimple_smul_id_of_free (R := K)
    (M := ((zeroEndo K).kroneckerTensorObj (unipotentJordanBlock K 2)).M) 0

/-- If $X \in \mathrm{Mod}_K^{\mathrm{end}}$ has bijective endomorphism and split spectrum over $K$,
then its contragredient dual `X.dualInvObj hbij` also has split spectrum over $K$. -/
lemma hasSplitSpectrum_dualInvObj_of_hasSplitSpectrum {X : ModuleWithEndo.{u} K}
    (hbij : Function.Bijective X.endo) (hsplit : HasSplitSpectrum X) :
    HasSplitSpectrum (X.dualInvObj hbij) := by
  classical
  rw [hasSplitSpectrum_iff] at hsplit ⊢
  rcases hsplit with ⟨ι, hfin, hord, b, diag, h_up, h_diag, _⟩
  let eX := LinearEquiv.ofBijective X.endo hbij
  let W : ι → Submodule K X.M := fun k ↦ Submodule.span K (b '' {j : ι | j ≤ k})
  have hW_repr : ∀ (k i : ι) (x : X.M), x ∈ W k → k < i → b.repr x i = 0 := by
    intro k i x hx hki
    refine Submodule.span_induction (p := fun y _ ↦ b.repr y i = 0) ?_ (by simp)
      (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hx
    rintro _ ⟨j, hj, rfl⟩
    have hne : j ≠ i := ne_of_lt (lt_of_le_of_lt hj hki)
    simp [Module.Basis.repr_self, hne]
  have hW_inv : ∀ (k : ι) {x : X.M}, x ∈ W k → eX x ∈ W k := by
    intro k x hx
    refine Submodule.span_induction (p := fun y _ ↦ eX y ∈ W k) ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hx
    rintro _ ⟨j, hj, rfl⟩
    have hej : eX (b j) = X.endo (b j) := rfl
    rw [hej, ← b.sum_repr (X.endo (b j))]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hik : i ≤ k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hik, rfl⟩)
    · rw [h_up j i (lt_of_le_of_lt hj (not_le.mp hik)), zero_smul]
      exact Submodule.zero_mem _
  have h_symm_mem : ∀ k : ι, eX.symm (b k) ∈ W k := fun k ↦ by
    have : Module.Finite K ↥(W k) := Module.Finite.span_of_finite K (Set.toFinite _)
    let fW : ↥(W k) →ₗ[K] ↥(W k) := eX.toLinearMap.restrict fun _ hx ↦ hW_inv k hx
    have hinj : Function.Injective fW := fun u v huv ↦ by
      have huv' : (fW u : X.M) = (fW v : X.M) := congr_arg Subtype.val huv
      exact Subtype.ext (eX.injective huv')
    obtain ⟨w, hw⟩ :=
      LinearMap.surjective_of_injective hinj ⟨b k, Submodule.subset_span ⟨k, le_rfl, rfl⟩⟩
    have hval : eX w.1 = b k := congr_arg Subtype.val hw
    rw [← hval, eX.symm_apply_apply]
    exact w.2
  have h_symm_up : ∀ j i : ι, j < i → b.repr (eX.symm (b j)) i = 0 :=
    fun j i hji ↦ hW_repr j i (eX.symm (b j)) (h_symm_mem j) hji
  have h_symm_diag : ∀ k : ι, b.repr (eX.symm (b k)) k = (diag k)⁻¹ := fun k ↦ by
    have h1 : b.repr (eX (eX.symm (b k))) k = 1 := by simp [Module.Basis.repr_self]
    have h2 : b.repr (eX (eX.symm (b k))) k = b.repr (eX.symm (b k)) k * diag k := by
      conv_lhs => rw [← b.sum_repr (eX.symm (b k)), map_sum, map_sum]
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
      · have hek : eX (b k) = X.endo (b k) := rfl
        simp [hek, h_diag k]
      · intro j _ hjk
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hej : eX (b j) = X.endo (b j) := rfl
          simp [hej, h_up j k hlt]
        · simp [h_symm_up k j hgt]
      · exact fun hk ↦ False.elim (hk (Finset.mem_univ k))
    have hmul : b.repr (eX.symm (b k)) k * diag k = 1 := h2.symm.trans h1
    exact eq_inv_of_mul_eq_one_left hmul
  let : Fintype ιᵒᵈ := Fintype.ofEquiv ι OrderDual.toDual
  let bD : Module.Basis ιᵒᵈ K (X.dualInvObj hbij).M := b.dualBasis.reindex OrderDual.toDual
  let diagD : ιᵒᵈ → K := fun p ↦ (diag (OrderDual.ofDual p))⁻¹
  have hbD_repr : ∀ (φ : (X.dualInvObj hbij).M) (p : ιᵒᵈ),
      bD.repr φ p = φ (b (OrderDual.ofDual p)) := fun φ p ↦ by
    simp [bD, Module.Basis.dualBasis_repr]
  have hbD_app : ∀ (p : ιᵒᵈ) (x : X.M), bD p x = b.repr x (OrderDual.ofDual p) := fun p x ↦ by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    rw [Finset.sum_eq_single (OrderDual.ofDual p)]
    · simp [bD]
    · intro j _ hjp
      simp [bD, hjp]
    · exact fun hp ↦ False.elim (hp (Finset.mem_univ _))
  have hD_up : ∀ j i : ιᵒᵈ, j < i → bD.repr ((X.dualInvObj hbij).endo (bD j)) i = 0 := by
    intro j i hji
    rw [hbD_repr, dualInvObj_endo_apply, hbD_app]
    exact h_symm_up (OrderDual.ofDual i) (OrderDual.ofDual j) hji
  have hD_diag : ∀ j : ιᵒᵈ, bD.repr ((X.dualInvObj hbij).endo (bD j)) j = diagD j := fun j ↦ by
    rw [hbD_repr, dualInvObj_endo_apply, hbD_app]
    exact h_symm_diag (OrderDual.ofDual j)
  exact ⟨ιᵒᵈ, inferInstance, inferInstance, bD, diagD, hD_up, hD_diag,
    hasEigenvalue_diag_of_upperTriangular bD diagD hD_up hD_diag⟩

/-- For a finite-dimensional object $X \in \mathrm{Mod}_K^{\mathrm{end}}$ with bijective
endomorphism, `X.dualInvObj hbij` has split spectrum if and only if $X$ has split spectrum. -/
theorem hasSplitSpectrum_dualInvObj_iff {X : ModuleWithEndo.{u} K} [Module.Finite K X.M]
    (hbij : Function.Bijective X.endo) :
    HasSplitSpectrum (X.dualInvObj hbij) ↔ HasSplitSpectrum X :=
  ⟨fun hD ↦ (hasSplitSpectrum_iff_of_iso (evalDualInvIso X hbij)).mpr
      (hasSplitSpectrum_dualInvObj_of_hasSplitSpectrum (bijective_dualInvObj_endo hbij) hD),
   hasSplitSpectrum_dualInvObj_of_hasSplitSpectrum hbij⟩

/-- If $X \in \mathrm{Mod}_K^{\mathrm{end}}$ is finite-dimensional over $K$ with bijective
semisimple endomorphism, then its contragredient dual `X.dualInvObj hbij` is semisimple. -/
lemma isSemisimple_dualInvObj_of_isSemisimple {X : ModuleWithEndo.{u} K} [Module.Finite K X.M]
    (hbij : Function.Bijective X.endo) (hss : IsSemisimple X.endo) :
    IsSemisimple (X.dualInvObj hbij).endo := by
  classical
  rw [isSemisimple_iff] at hss
  rcases hss with ⟨ι, b, μ, hb⟩
  have : Finite ι := Module.Finite.finite_basis b
  let eX := LinearEquiv.ofBijective X.endo hbij
  have hμ_ne : ∀ i : ι, μ i ≠ 0 := fun i h0 ↦ b.ne_zero i <| eX.injective <| by
    have he : eX (b i) = 0 := by
      have hbi : eX (b i) = X.endo (b i) := rfl
      rw [hbi, hb i, h0, zero_smul]
    exact he.trans eX.map_zero.symm
  have hsymm_b : ∀ i : ι, eX.symm (b i) = (μ i)⁻¹ • b i := fun i ↦
    eX.injective <| by
      have he : eX (b i) = μ i • b i := hb i
      rw [eX.apply_symm_apply, map_smul, he, smul_smul, inv_mul_cancel₀ (hμ_ne i), one_smul]
  refine isSemisimple_of_basis_smul b.dualBasis (fun j ↦ (μ j)⁻¹) fun j ↦ b.ext fun i ↦ ?_
  rw [dualInvObj_endo_apply, hsymm_b i, map_smul, LinearMap.smul_apply,
    Module.Basis.dualBasis_apply_self]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- For a finite-dimensional object $X \in \mathrm{Mod}_K^{\mathrm{end}}$ with bijective
endomorphism, `X.dualInvObj hbij` is semisimple if and only if $X$ is semisimple. -/
theorem isSemisimple_dualInvObj_iff {X : ModuleWithEndo.{u} K} [Module.Finite K X.M]
    (hbij : Function.Bijective X.endo) :
    IsSemisimple (X.dualInvObj hbij).endo ↔ IsSemisimple X.endo := by
  refine ⟨fun hD ↦ ?_, isSemisimple_dualInvObj_of_isSemisimple hbij⟩
  have : Module.Finite K (X.dualInvObj hbij).M := inferInstance
  have hDD := isSemisimple_dualInvObj_of_isSemisimple (bijective_dualInvObj_endo hbij) hD
  exact (isSemisimple_iff_of_iso (evalDualInvIso X hbij)).mpr hDD

/-- **Internal-$\mathrm{Hom}$ Semisimplicity Theorem**: for nontrivial split-spectrum objects
$X_1, X_2 \in \mathrm{Mod}_K^{\mathrm{end}}$ with bijective endomorphisms over any field $K$ (in
arbitrary characteristic), $T \mapsto f_{X_2} \circ T \circ f_{X_1}^{-1}$ on
$\mathrm{Hom}_K(X_1.M, X_2.M)$ is semisimple if and only if both $X_1$ and $X_2$ are semisimple. -/
theorem isSemisimple_internalHomObj_iff
    {X₁ X₂ : ModuleWithEndo.{u} K} [Nontrivial X₁.M] [Nontrivial X₂.M]
    (hsplit₁ : HasSplitSpectrum X₁) (hsplit₂ : HasSplitSpectrum X₂)
    (hbij₁ : Function.Bijective X₁.endo) (hbij₂ : Function.Bijective X₂.endo) :
    IsSemisimple (internalHomObj X₁ X₂ hbij₁).endo ↔
      IsSemisimple X₁.endo ∧ IsSemisimple X₂.endo := by
  have : Module.Finite K X₁.M := hsplit₁.finite
  have : Nontrivial (X₁.dualInvObj hbij₁).M := inferInstance
  rw [← isSemisimple_iff_of_iso (dualTensorHomIso X₁ X₂ hbij₁),
    isSemisimple_kroneckerTensorObj_iff
      (hasSplitSpectrum_dualInvObj_of_hasSplitSpectrum hbij₁ hsplit₁)
      hsplit₂ (bijective_dualInvObj_endo hbij₁) hbij₂,
    isSemisimple_dualInvObj_iff hbij₁]

/-- **Internal-$\mathrm{Hom}$ Semisimplicity Theorem over algebraically closed fields**: for
nontrivial finite-dimensional objects $X_1, X_2 \in \mathrm{Mod}_K^{\mathrm{end}}$ with bijective
endomorphisms over an algebraically closed field $K$ of arbitrary characteristic,
$T \mapsto f_{X_2} \circ T \circ f_{X_1}^{-1}$ on $\mathrm{Hom}_K(X_1.M, X_2.M)$ is semisimple if
and only if both $X_1$ and $X_2$ are semisimple. -/
theorem isSemisimple_internalHomObj_iff_of_isAlgClosed [IsAlgClosed K]
    {X₁ X₂ : ModuleWithEndo.{u} K} [Module.Finite K X₁.M] [Module.Finite K X₂.M]
    [Nontrivial X₁.M] [Nontrivial X₂.M]
    (hbij₁ : Function.Bijective X₁.endo) (hbij₂ : Function.Bijective X₂.endo) :
    IsSemisimple (internalHomObj X₁ X₂ hbij₁).endo ↔
      IsSemisimple X₁.endo ∧ IsSemisimple X₂.endo :=
  isSemisimple_internalHomObj_iff
    (hasSplitSpectrum_of_isAlgClosed X₁) (hasSplitSpectrum_of_isAlgClosed X₂) hbij₁ hbij₂

/-- **Endomorphism Conjugation Semisimplicity Theorem**: for a nontrivial split-spectrum object
$X \in \mathrm{Mod}_K^{\mathrm{end}}$ with bijective endomorphism over any field $K$, conjugation
$T \mapsto f_X \circ T \circ f_X^{-1}$ on $\mathrm{End}_K(X.M)$ is semisimple if and only if $X$ is
semisimple. -/
theorem isSemisimple_endConjObj_iff
    {X : ModuleWithEndo.{u} K} [Nontrivial X.M]
    (hsplit : HasSplitSpectrum X) (hbij : Function.Bijective X.endo) :
    IsSemisimple (endConjObj X hbij).endo ↔ IsSemisimple X.endo := by
  have heq : (endConjObj X hbij).endo = (internalHomObj X X hbij).endo :=
    LinearMap.ext fun T ↦
      (endConjObj_endo_apply X hbij T).trans (internalHomObj_endo_apply X X hbij T).symm
  rw [heq]
  exact (isSemisimple_internalHomObj_iff hsplit hsplit hbij hbij).trans and_self_iff

/-- **Endomorphism Conjugation Semisimplicity Theorem over algebraically closed fields**: for a
nontrivial finite-dimensional object $X \in \mathrm{Mod}_K^{\mathrm{end}}$ with bijective
endomorphism over an algebraically closed field $K$, conjugation
$T \mapsto f_X \circ T \circ f_X^{-1}$ on $\mathrm{End}_K(X.M)$ is semisimple if and only if $X$ is
semisimple. -/
theorem isSemisimple_endConjObj_iff_of_isAlgClosed [IsAlgClosed K]
    {X : ModuleWithEndo.{u} K} [Module.Finite K X.M] [Nontrivial X.M]
    (hbij : Function.Bijective X.endo) :
    IsSemisimple (endConjObj X hbij).endo ↔ IsSemisimple X.endo :=
  isSemisimple_endConjObj_iff (hasSplitSpectrum_of_isAlgClosed X) hbij

end ModuleWithEndo

end JordanChevalleyKronecker

end PaperLib
