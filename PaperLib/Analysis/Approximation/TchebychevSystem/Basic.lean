/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.ChebyshevSystem
public import PaperLib.Analysis.Approximation.HaarSubspace
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Analysis.Polynomial.ExpPolynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Continuous Tchebychev Systems, Haar Subspaces, and Classical Witnesses

Continuous Tchebychev ($T$-)systems and positively oriented $T$-systems on subsets of $\mathbb{R}$,
bridges to finite-dimensional Haar subspaces of $C([a, b], \mathbb{R})$ and Extended Complete
Chebyshev (ECT) systems, zero-counting bounds, and concrete positive $T$-system witnesses for
monomials, exponentials, and shifted Gaussians.

## Main declarations

* `Real.IsTchebychevSystemOn`, `Real.IsPosTchebychevSystemOn` (`_def`, `_iff`, `.mono`,
  `.isTchebychevSystemOn`, `.isPosTchebychevSystemOn_or_update_neg`): continuous $T$-systems and
  positively oriented $T$-systems on `s : Set ℝ`.
* `Real.IsTchebychevSystemOn.isHaarSubspace`,
  `ContinuousMap.isHaarSubspace_iff_exists_isTchebychevSystemOn`: equivalence between
  $M$-dimensional Haar subspaces of `C(Set.Icc a b, ℝ)` and continuous $T$-systems on
  `Set.Icc a b`.
* `Real.IsTchebychevSystemOn.linearIndependent`, `Real.IsTchebychevSystemOn.card_zeros_lt`,
  `Real.IsTchebychevSystemOn.finite_zeros`: linear independence and strict `< M` zero bound.
* `Real.IsECTSystemOn.isPosTchebychevSystemOn`: every ECT system on a convex set `s : Set ℝ` is a
  positively oriented $T$-system on `s`.
* `Real.isPosTchebychevSystemOn_monomial`, `Real.isPosTchebychevSystemOn_exp`,
  `Real.isPosTchebychevSystemOn_gaussian`: concrete positive $T$-system witnesses.
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators Matrix

namespace Real

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (t : Set ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (t : Set ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma pos_mul_of_continuousOn_ne_zero {q : ℝ → ℝ} {a b x y : ℝ}
    (hq : ContinuousOn q (Set.Icc a b)) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b)
    (hno : ∀ w ∈ Set.Icc x y, q w ≠ 0) : 0 < q x * q y := by
  have hqx_ne : q x ≠ 0 := hno x ⟨le_rfl, hxy⟩
  have hqy_ne : q y ≠ 0 := hno y ⟨hxy, le_rfl⟩
  have hcont : ContinuousOn q (Set.Icc x y) := hq.mono (Set.Icc_subset_Icc hax hyb)
  rcases lt_or_gt_of_ne hqx_ne with hxn | hxp <;> rcases lt_or_gt_of_ne hqy_ne with hyn | hyp
  · exact mul_pos_of_neg_of_neg hxn hyn
  · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hxy hcont ⟨hxn.le, hyp.le⟩
    exact (hno w hw hw0).elim
  · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hxy hcont ⟨hyn.le, hxp.le⟩
    exact (hno w hw hw0).elim
  · exact mul_pos hxp hyp

/-! ### 1. Continuous Tchebychev Systems and Positively Oriented Tchebychev Systems -/

section Defs

/-- A tuple `φ : Fin M → ℝ → ℝ` is a **continuous Tchebychev (`T`-)system** on `s : Set ℝ` if each
`φ m` is continuous on `s` and the collocation matrix `(φ m (t j))_{j, m}` is nonsingular for every
strictly increasing tuple `t : Fin M → ℝ` in `s`. -/
def IsTchebychevSystemOn {M : ℕ} (φ : Fin M → ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∀ m, ContinuousOn (φ m) s) ∧
    ∀ t : Fin M → ℝ, StrictMono t → (∀ k, t k ∈ s) →
      (Matrix.of fun j m ↦ φ m (t j)).det ≠ 0

/-- Definitional characterization of `Real.IsTchebychevSystemOn`. -/
theorem isTchebychevSystemOn_def {M : ℕ} (φ : Fin M → ℝ → ℝ) (s : Set ℝ) :
    IsTchebychevSystemOn φ s ↔
      (∀ m, ContinuousOn (φ m) s) ∧
        ∀ t : Fin M → ℝ, StrictMono t → (∀ k, t k ∈ s) →
          (Matrix.of fun j m ↦ φ m (t j)).det ≠ 0 := Iff.rfl

/-- Characterization of `Real.IsTchebychevSystemOn`. -/
@[grind =]
theorem isTchebychevSystemOn_iff {M : ℕ} {φ : Fin M → ℝ → ℝ} {s : Set ℝ} :
    IsTchebychevSystemOn φ s ↔
      (∀ m, ContinuousOn (φ m) s) ∧
        ∀ t : Fin M → ℝ, StrictMono t → (∀ k, t k ∈ s) →
          (Matrix.of fun j m ↦ φ m (t j)).det ≠ 0 := Iff.rfl

/-- A tuple `φ : Fin M → ℝ → ℝ` is a **positively oriented continuous `T`-system** on `s : Set ℝ`
if each `φ m` is continuous on `s` and `(Matrix.of fun j m ↦ φ m (t j)).det > 0` for every strictly
increasing tuple `t : Fin M → ℝ` in `s`. -/
def IsPosTchebychevSystemOn {M : ℕ} (φ : Fin M → ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∀ m, ContinuousOn (φ m) s) ∧
    ∀ t : Fin M → ℝ, StrictMono t → (∀ k, t k ∈ s) →
      0 < (Matrix.of fun j m ↦ φ m (t j)).det

/-- Definitional characterization of `Real.IsPosTchebychevSystemOn`. -/
theorem isPosTchebychevSystemOn_def {M : ℕ} (φ : Fin M → ℝ → ℝ) (s : Set ℝ) :
    IsPosTchebychevSystemOn φ s ↔
      (∀ m, ContinuousOn (φ m) s) ∧
        ∀ t : Fin M → ℝ, StrictMono t → (∀ k, t k ∈ s) →
          0 < (Matrix.of fun j m ↦ φ m (t j)).det := Iff.rfl

/-- Simplification equivalence for `Real.IsPosTchebychevSystemOn`. -/
@[simp, grind =]
theorem isPosTchebychevSystemOn_iff {M : ℕ} {φ : Fin M → ℝ → ℝ} {s : Set ℝ} :
    IsPosTchebychevSystemOn φ s ↔
      (∀ m, ContinuousOn (φ m) s) ∧
        ∀ t : Fin M → ℝ, StrictMono t → (∀ k, t k ∈ s) →
          0 < (Matrix.of fun j m ↦ φ m (t j)).det := Iff.rfl

/-- Every positively oriented continuous `T`-system on `s` is a continuous `T`-system on `s`. -/
theorem IsPosTchebychevSystemOn.isTchebychevSystemOn {M : ℕ} {φ : Fin M → ℝ → ℝ} {s : Set ℝ}
    (hφ : IsPosTchebychevSystemOn φ s) : IsTchebychevSystemOn φ s :=
  ⟨hφ.1, fun t ht hts ↦ (hφ.2 t ht hts).ne'⟩

/-- Restriction of a continuous `T`-system on `s` to a subset `t ⊆ s`. -/
theorem IsTchebychevSystemOn.mono {M : ℕ} {φ : Fin M → ℝ → ℝ} {s t : Set ℝ}
    (hφ : IsTchebychevSystemOn φ s) (hts : t ⊆ s) : IsTchebychevSystemOn φ t :=
  ⟨fun m ↦ (hφ.1 m).mono hts, fun u hu hut ↦ hφ.2 u hu fun k ↦ hts (hut k)⟩

/-- Restriction of a positively oriented continuous `T`-system on `s` to a subset `t ⊆ s`. -/
theorem IsPosTchebychevSystemOn.mono {M : ℕ} {φ : Fin M → ℝ → ℝ} {s t : Set ℝ}
    (hφ : IsPosTchebychevSystemOn φ s) (hts : t ⊆ s) : IsPosTchebychevSystemOn φ t :=
  ⟨fun m ↦ (hφ.1 m).mono hts, fun u hu hut ↦ hφ.2 u hu fun k ↦ hts (hut k)⟩

private lemma det_update_neg {M : ℕ} [NeZero M] (φ : Fin M → ℝ → ℝ) (t : Fin M → ℝ) :
    (Matrix.of fun j m ↦ Function.update φ 0 (-φ 0) m (t j)).det =
      -(Matrix.of fun j m ↦ φ m (t j)).det := by
  classical
  let c : Fin M → ℝ := fun m ↦ if m = 0 then -1 else 1
  have hmat : (Matrix.of fun j m ↦ Function.update φ 0 (-φ 0) m (t j)) =
      Matrix.of fun j m ↦ c m * (Matrix.of fun i k ↦ φ k (t i)) j m := by
    ext j m; by_cases hm : m = 0 <;> simp [c, hm]
  rw [hmat, Matrix.det_mul_row, Finset.prod_eq_single 0
    (fun m _ hm ↦ by simp [c, hm]) (fun h ↦ (h (Finset.mem_univ 0)).elim)]
  simp [c]

private lemma det_same_sign_of_convex {M : ℕ} {φ : Fin M → ℝ → ℝ} {s : Set ℝ}
    (hφ : IsTchebychevSystemOn φ s) (hs : Convex ℝ s) {t₀ t₁ : Fin M → ℝ}
    (ht₀ : StrictMono t₀) (hs₀ : ∀ k, t₀ k ∈ s)
    (ht₁ : StrictMono t₁) (hs₁ : ∀ k, t₁ k ∈ s) :
    0 < (Matrix.of fun j m ↦ φ m (t₀ j)).det * (Matrix.of fun j m ↦ φ m (t₁ j)).det := by
  let γ : ℝ → Fin M → ℝ := fun τ j ↦ (1 - τ) * t₀ j + τ * t₁ j
  let D : ℝ → ℝ := fun τ ↦ (Matrix.of fun j m ↦ φ m (γ τ j)).det
  have hγ_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ j, γ τ j ∈ s := fun τ hτ j ↦ by
    simpa [γ, smul_eq_mul] using hs (hs₀ j) (hs₁ j) (sub_nonneg.mpr hτ.2) hτ.1 (by linarith)
  have hγ_mono : ∀ τ ∈ Set.Icc (0 : ℝ) 1, StrictMono (γ τ) := fun τ hτ j k hjk ↦ by
    rcases eq_or_lt_of_le hτ.1 with rfl | h2pos
    · simpa [γ] using ht₀ hjk
    · exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (ht₀ hjk).le (sub_nonneg.mpr hτ.2))
        (mul_lt_mul_of_pos_left (ht₁ hjk) h2pos)
  have hD_cont : ContinuousOn D (Set.Icc 0 1) := by
    have hDeq : D = fun τ ↦ ∑ σ : Equiv.Perm (Fin M),
        (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin M, φ j (γ τ (σ j)) := by
      ext τ; simp [D, Matrix.det_apply']
    rw [hDeq]
    refine continuousOn_sum Finset.univ
      (fun σ τ ↦ (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin M, φ j (γ τ (σ j))) (Set.Icc 0 1)
      fun σ _ ↦ continuousOn_const.mul (continuousOn_prod Finset.univ
        (fun j τ ↦ φ j (γ τ (σ j))) (Set.Icc 0 1) fun j _ ↦ ?_)
    exact (hφ.1 j).comp (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).continuousOn (fun τ hτ ↦ hγ_mem τ hτ (σ j))
  have hD0 : D 0 = (Matrix.of fun j m ↦ φ m (t₀ j)).det := by simp [D, γ]
  have hD1 : D 1 = (Matrix.of fun j m ↦ φ m (t₁ j)).det := by simp [D, γ]
  rw [← hD0, ← hD1]
  exact pos_mul_of_continuousOn_ne_zero hD_cont le_rfl zero_le_one le_rfl
    fun τ hτ ↦ hφ.2 (γ τ) (hγ_mono τ hτ) (hγ_mem τ hτ)

/-- Every continuous `T`-system on a convex set `s : Set ℝ` (with `M ≥ 1`) is either positively
oriented or becomes positively oriented upon negating `φ 0`. -/
theorem IsTchebychevSystemOn.isPosTchebychevSystemOn_or_update_neg
    {M : ℕ} [NeZero M] {φ : Fin M → ℝ → ℝ} {s : Set ℝ}
    (hφ : IsTchebychevSystemOn φ s) (hs : Convex ℝ s) :
    IsPosTchebychevSystemOn φ s ∨ IsPosTchebychevSystemOn (Function.update φ 0 (-φ 0)) s := by
  have hcont_neg : ∀ m, ContinuousOn (Function.update φ 0 (-φ 0) m) s := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simpa using (hφ.1 0).neg
    · simpa [hm] using hφ.1 m
  by_cases hex : ∃ t₀ : Fin M → ℝ, StrictMono t₀ ∧ (∀ k, t₀ k ∈ s) ∧
      0 < (Matrix.of fun j m ↦ φ m (t₀ j)).det
  · obtain ⟨t₀, ht₀, hs₀, hpos₀⟩ := hex
    exact Or.inl ⟨hφ.1, fun t₁ ht₁ hs₁ ↦
      pos_of_mul_pos_right (det_same_sign_of_convex hφ hs ht₀ hs₀ ht₁ hs₁) hpos₀.le⟩
  · push Not at hex; refine Or.inr ⟨hcont_neg, fun t ht hts ↦ ?_⟩
    rw [det_update_neg]; exact neg_pos.mpr (lt_of_le_of_ne (hex t ht hts) (hφ.2 t ht hts))

end Defs

/-! ### 2. Bridges to Haar Subspaces and ECT Systems -/

section Bridges

private lemma linearIndependent_of_isTchebychevSystemOn {M : ℕ} {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) (hab : a < b) :
    LinearIndependent ℝ (fun m : Fin M ↦
      (⟨fun x : Set.Icc a b ↦ φ m x,
        continuousOn_iff_continuous_domRestrict.mp (hφ.1 m)⟩ : C(Set.Icc a b, ℝ))) := by
  rw [Fintype.linearIndependent_iff]; intro c hc m
  let t : Fin M → ℝ := fun j ↦ a + ((j.1 : ℝ) + 1) / ((M : ℝ) + 1) * (b - a)
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht_mono : StrictMono t := fun j k hjk ↦ by
    have hlt : ((j.1 : ℝ) + 1) / ((M : ℝ) + 1) < ((k.1 : ℝ) + 1) / ((M : ℝ) + 1) :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hjk) hM
    dsimp [t]; nlinarith
  have ht_mem : ∀ j : Fin M, t j ∈ Set.Icc a b := fun j ↦ by
    have h0 : (0 : ℝ) ≤ ((j.1 : ℝ) + 1) / ((M : ℝ) + 1) := by positivity
    have h1 : ((j.1 : ℝ) + 1) / ((M : ℝ) + 1) ≤ 1 :=
      (div_le_one hM).mpr (by exact_mod_cast Nat.succ_le_succ j.isLt.le)
    dsimp [t]; exact ⟨by nlinarith, by nlinarith⟩
  have hmul : (Matrix.of fun j k ↦ φ k (t j)).mulVec c = 0 := by
    ext j; have hj := DFunLike.congr_fun hc ⟨t j, ht_mem j⟩
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ContinuousMap.zero_apply] at hj
    change (∑ x : Fin M, c x * φ x (t j)) = 0 at hj
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (hφ.2 t ht_mono ht_mem) hmul) m

/-- For `a < b`, the span of the restrictions of a continuous `T`-system `φ` on `Set.Icc a b` is
an `M`-dimensional Haar subspace of `C(Set.Icc a b, ℝ)`. -/
theorem IsTchebychevSystemOn.isHaarSubspace {M : ℕ} {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) (hab : a < b) :
    ContinuousMap.IsHaarSubspace
      (Submodule.span ℝ (Set.range fun m ↦
        (⟨fun x : Set.Icc a b ↦ φ m x,
          continuousOn_iff_continuous_domRestrict.mp (hφ.1 m)⟩ : C(Set.Icc a b, ℝ))))
      M := by
  classical
  set f : Fin M → C(Set.Icc a b, ℝ) := fun m ↦
    ⟨fun x : Set.Icc a b ↦ φ m x, continuousOn_iff_continuous_domRestrict.mp (hφ.1 m)⟩
  set V : Submodule ℝ C(Set.Icc a b, ℝ) := Submodule.span ℝ (Set.range f)
  have hli : LinearIndependent ℝ f := linearIndependent_of_isTchebychevSystemOn hφ hab
  let bas : Module.Basis (Fin M) ℝ V := Module.Basis.span hli
  rw [ContinuousMap.isHaarSubspace_iff_det_haarMatrix_ne_zero bas]; intro x hx
  let S : Finset ℝ := Finset.univ.image (fun j ↦ (x j : ℝ))
  have hS_card : S.card = M := by
    have hinj : Function.Injective (fun j ↦ (x j : ℝ)) := Subtype.val_injective.comp hx
    dsimp [S]; rw [Finset.card_image_iff.mpr fun j₁ _ j₂ _ h ↦ hinj h, Finset.card_fin]
  let t : Fin M ↪o ℝ := S.orderEmbOfFin hS_card
  have ht_mem : ∀ k : Fin M, t k ∈ Set.Icc a b := fun k ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hS_card k)
    exact hj ▸ (x j).2
  let σ_fun : Fin M → Fin M := fun j ↦
    (S.orderIsoOfFin hS_card).symm ⟨(x j : ℝ), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hσ_inj : Function.Injective σ_fun := fun j₁ j₂ heq ↦ by
    have h1 := congrArg (fun k ↦ ((S.orderIsoOfFin hS_card k : S) : ℝ)) heq
    simp only [σ_fun, OrderIso.apply_symm_apply] at h1; exact hx (Subtype.ext h1)
  let σ : Equiv.Perm (Fin M) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  have hx_eq : ∀ j : Fin M, (x j : ℝ) = t (σ j) := fun j ↦ by
    change (x j : ℝ) = ((S.orderIsoOfFin hS_card (σ_fun j) : S) : ℝ); simp [σ_fun]
  have hmat : ContinuousMap.haarMatrix (fun k ↦ (bas k : C(Set.Icc a b, ℝ))) x =
      (Matrix.of fun j k ↦ φ k (t j)).submatrix σ id := by
    ext j k; rw [ContinuousMap.haarMatrix_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
    change (Module.Basis.span hli k : C(Set.Icc a b, ℝ)) (x j) = φ k (t (σ j))
    rw [Module.Basis.span_apply]; change φ k (x j : ℝ) = φ k (t (σ j)); rw [hx_eq j]
  rw [hmat, Matrix.det_permute σ (Matrix.of fun j k ↦ φ k (t j))]
  exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) (hφ.2 t t.strictMono ht_mem)

/-- Any tuple `φ` forming a continuous `T`-system on `Set.Icc a b` (`a < b`) is `ℝ`-linearly
independent on `Set.Icc a b`. -/
theorem IsTchebychevSystemOn.linearIndependent {M : ℕ} {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) (hab : a < b) :
    LinearIndependent ℝ (fun m (x : Set.Icc a b) ↦ φ m x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hmap : ∑ m : Fin M, c m •
      (⟨fun x : Set.Icc a b ↦ φ m x,
        continuousOn_iff_continuous_domRestrict.mp (hφ.1 m)⟩ : C(Set.Icc a b, ℝ)) = 0 := by
    ext x; have hx : (∑ m : Fin M, c m * φ m x.1) = 0 := by simpa [smul_eq_mul] using congrFun hc x
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ContinuousMap.zero_apply]; exact hx
  exact (Fintype.linearIndependent_iff.mp (linearIndependent_of_isTchebychevSystemOn hφ hab))
    c hmap

/-- Every nonzero linear combination of a continuous `T`-system of order `M` on `Set.Icc a b`
(`a < b`) has strictly fewer than `M` zeros in `Set.Icc a b`. -/
theorem IsTchebychevSystemOn.card_zeros_lt {M : ℕ} {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) (hab : a < b)
    {c : Fin M → ℝ} (hc : c ≠ 0) {Z : Finset ℝ} (hZ : ↑Z ⊆ Set.Icc a b)
    (hzero : ∀ x ∈ Z, (∑ m, c m * φ m x) = 0) : Z.card < M := by
  classical
  set f : Fin M → C(Set.Icc a b, ℝ) := fun m ↦
    ⟨fun x : Set.Icc a b ↦ φ m x, continuousOn_iff_continuous_domRestrict.mp (hφ.1 m)⟩
  set V : Submodule ℝ C(Set.Icc a b, ℝ) := Submodule.span ℝ (Set.range f)
  have hV : ContinuousMap.IsHaarSubspace V M := hφ.isHaarSubspace hab
  let v : C(Set.Icc a b, ℝ) := ∑ m : Fin M, c m • f m
  have hv_mem : v ∈ V := V.sum_mem fun m _ ↦ V.smul_mem _ (Submodule.subset_span ⟨m, rfl⟩)
  have hv_ne : v ≠ 0 := fun hv0 ↦ hc <| funext
    ((Fintype.linearIndependent_iff.mp (linearIndependent_of_isTchebychevSystemOn hφ hab)) c hv0)
  by_contra hge; push Not at hge
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hge : Fintype.card (Fin M) ≤ Fintype.card Z)
  have hx_inj : Function.Injective (fun j : Fin M ↦ (⟨(emb j).1, hZ (emb j).2⟩ : Set.Icc a b)) :=
    fun j₁ j₂ h ↦ emb.injective (Subtype.ext (congrArg (fun (w : Set.Icc a b) ↦ (w : ℝ)) h))
  exact hv_ne (hV.eq_zero_of_forall_eval_eq_zero hv_mem hx_inj fun j ↦ by
    have hv_eq : v ⟨(emb j).1, hZ (emb j).2⟩ = ∑ m : Fin M, c m * φ m (emb j).1 := by
      simp only [v, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]; rfl
    rw [hv_eq]; exact hzero (emb j).1 (emb j).2)

/-- Every nonzero linear combination of a continuous `T`-system on `Set.Icc a b` (`a < b`) has
finitely many zeros in `Set.Icc a b`. -/
theorem IsTchebychevSystemOn.finite_zeros {M : ℕ} {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) (hab : a < b)
    {c : Fin M → ℝ} (hc : c ≠ 0) : {x ∈ Set.Icc a b | (∑ m, c m * φ m x) = 0}.Finite := by
  by_contra hinf
  obtain ⟨Z, hZ_sub, _⟩ := (Set.Infinite.exists_subset_card_eq hinf M)
  have hlt := hφ.card_zeros_lt hab hc (fun x hx ↦ (hZ_sub hx).1) (fun x hx ↦ (hZ_sub hx).2)
  omega

private lemma det_updateRow_deriv_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n)
    (g : Fin n → ℝ → ℝ) {x : ℝ} (hg : ∀ m, DifferentiableAt ℝ (g m) x) :
    HasDerivAt (fun t ↦ (A.updateRow r (fun m ↦ g m t)).det)
      ((A.updateRow r (fun m ↦ deriv (g m) x)).det) x := by
  classical
  have hdecomp : ∀ (s : Finset (Fin n)) (u : Fin n → ℝ),
      (A.updateRow r (∑ m ∈ s, u m • Pi.single m (1 : ℝ))).det =
        ∑ m ∈ s, u m * (A.updateRow r (Pi.single m 1)).det := by
    intro s u; induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero r fun m ↦ by simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateRow_add,
        Matrix.det_updateRow_smul, ih]
  have hu_eq : ∀ u : Fin n → ℝ, u = ∑ m : Fin n, u m • Pi.single m (1 : ℝ) := fun u ↦ by
    ext k; simp [Pi.single_apply]
  have hfun : (fun t ↦ (A.updateRow r (fun m ↦ g m t)).det) =
      fun t ↦ ∑ m : Fin n, g m t * (A.updateRow r (Pi.single m 1)).det := funext fun t ↦ by
    conv_lhs => rw [hu_eq (fun m ↦ g m t), hdecomp Finset.univ (fun m ↦ g m t)]
  have hderiv_eq : (A.updateRow r (fun m ↦ deriv (g m) x)).det =
      ∑ m : Fin n, deriv (g m) x * (A.updateRow r (Pi.single m 1)).det := by
    conv_lhs => rw [hu_eq (fun m ↦ deriv (g m) x), hdecomp Finset.univ (fun m ↦ deriv (g m) x)]
  rw [hfun, hderiv_eq]; exact HasDerivAt.fun_sum fun m _ ↦ (hg m).hasDerivAt.mul_const _

private def finPredClamp {n : ℕ} (m : Fin (n + 2)) : Fin (n + 1) :=
  ⟨m.1 - 1, Nat.lt_succ_iff.mpr (Nat.pred_le_pred (Nat.lt_succ_iff.mp m.isLt))⟩

private lemma ect_induction_step {n : ℕ}
    (ih : ∀ {w : Fin (n + 1) → ℝ → ℝ} {s : Set ℝ}, IsECTSystemOn w s → Convex ℝ s →
      ∀ r : Fin (n + 1) → ℝ, StrictMono r → (∀ k, r k ∈ s) →
        0 < (Matrix.of fun i m ↦ w m (r i)).det)
    {u : Fin (n + 2) → ℝ → ℝ} {s : Set ℝ} (hu : IsECTSystemOn u s) (hs : Convex ℝ s)
    (t : Fin (n + 2) → ℝ) (ht : StrictMono t) (hts : ∀ k, t k ∈ s) :
    0 < (Matrix.of fun j m ↦ u m (t j)).det := by
  have hu0_pos : ∀ x ∈ s, 0 < u 0 x := fun x hx ↦ by simpa using hu.2 1 (by omega) x hx
  let v : Fin (n + 2) → ℝ → ℝ := fun m x ↦ u m x / u 0 x
  let w : Fin (n + 1) → ℝ → ℝ := quotientDerivSystem u
  have hv_diff : ∀ m (x : ℝ), x ∈ s → DifferentiableAt ℝ (v m) x := fun m x hx ↦
    ((hu.1 m x hx).div (hu.1 0 x hx) (hu0_pos x hx).ne').differentiableAt
      (by exact_mod_cast (by omega : n + 2 - 1 ≠ 0))
  have hderiv_v0 : ∀ x ∈ s, deriv (v 0) x = 0 := fun x hx ↦ by
    have hev : v 0 =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(hu.1 0 x hx).continuousAt.eventually_ne (hu0_pos x hx).ne'] with y hy
      simp [v, div_self hy]
    rw [hev.deriv_eq, deriv_const]
  let M_step : ℕ → (Fin (n + 1) → ℝ) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := fun k ξ ↦
    Matrix.of fun (j m : Fin (n + 2)) ↦
      if j.1 ≤ n + 1 - k then v m (t j)
      else if m = 0 then 0 else w (finPredClamp m) (ξ (finPredClamp j))
  have hstep : ∀ (d k : ℕ) (hk : k ≤ n + 1), n + 1 - k = d → ∀ ξ : Fin (n + 1) → ℝ,
      StrictMono (fun i : Fin k ↦ ξ ⟨n + 1 - k + i.1, by omega⟩) →
      (∀ hk_pos : 0 < k, t ⟨n + 1 - k, by omega⟩ < ξ ⟨n + 1 - k, by omega⟩) →
      (∀ i : Fin k, ξ ⟨n + 1 - k + i.1, by omega⟩ ∈ s) → 0 < (M_step k ξ).det := by
    intro d; induction d with
    | zero =>
      intro k hk hdk ξ hξ_mono _ hξ_mem
      have hk_eq : k = n + 1 := by omega
      subst hk_eq
      have hsub_eq : (M_step (n + 1) ξ).submatrix Fin.succ Fin.succ =
          Matrix.of fun (i m' : Fin (n + 1)) ↦ w m' (ξ i) := by
        ext i m'; simp [M_step, finPredClamp]
      have hv00 : M_step (n + 1) ξ 0 0 = 1 := by
        simp [M_step, v, div_self (hu0_pos (t 0) (hts 0)).ne']
      have hcol0 : ∀ i : Fin (n + 1), M_step (n + 1) ξ i.succ 0 = 0 := fun i ↦ by simp [M_step]
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ,
        Finset.sum_eq_zero (fun i _ ↦ by simp [hcol0 i]), add_zero, hv00]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]; rw [hsub_eq]
      exact ih hu.quotientDerivSystem hs ξ
        (fun i₁ i₂ hi ↦ by simpa using hξ_mono hi) (fun i ↦ by simpa using hξ_mem i)
    | succ d ih_d =>
      intro k hk hdk ξ hξ_mono hξ_gt hξ_mem
      have hk_lt : k < n + 1 := by omega
      have hr1 : (n - k) + 1 = n + 1 - k := by omega
      let j_row : Fin (n + 2) := ⟨(n - k) + 1, by omega⟩
      let j_prev : Fin (n + 2) := ⟨n - k, by omega⟩
      have ht_lt : t j_prev < t j_row := ht (by simp [j_prev, j_row])
      have hIcc_sub : Set.Icc (t j_prev) (t j_row) ⊆ s :=
        hs.ordConnected.out (hts j_prev) (hts j_row)
      let F : ℝ → ℝ := fun x ↦ ((M_step k ξ).updateRow j_row (fun m ↦ v m x)).det
      have hF_right : F (t j_row) = (M_step k ξ).det := by
        dsimp [F]; congr 1; ext j m
        by_cases hj : j = j_row
        · subst hj; simp [M_step, j_row, hr1]
        · simp [hj]
      have hF_left : F (t j_prev) = 0 := Matrix.det_zero_of_row_eq
        (show j_prev ≠ j_row by simp [Fin.ext_iff, j_prev, j_row]) (funext fun m ↦ by
          have hj_ne : j_prev ≠ j_row := by simp [Fin.ext_iff, j_prev, j_row]
          have hj_le : j_prev.1 ≤ n + 1 - k := by simp [j_prev]; omega
          simp [hj_ne, M_step, hj_le])
      have hF_diff : ∀ x ∈ Set.Icc (t j_prev) (t j_row), DifferentiableAt ℝ F x := fun x hx ↦
        (det_updateRow_deriv_eq (M_step k ξ) j_row v
          fun m ↦ hv_diff m x (hIcc_sub hx)).differentiableAt
      obtain ⟨η, hη_oo, hη_slope⟩ := exists_deriv_eq_slope F ht_lt
        (fun x hx ↦ (hF_diff x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hF_diff x (Set.Ioo_subset_Icc_self hx)).differentiableWithinAt)
      have hη_s : η ∈ s := hIcc_sub (Set.Ioo_subset_Icc_self hη_oo)
      have hderiv_F : deriv F η = ((M_step k ξ).updateRow j_row (fun m ↦ deriv (v m) η)).det :=
        (det_updateRow_deriv_eq (M_step k ξ) j_row v fun m ↦ hv_diff m η hη_s).deriv
      let ξ' : Fin (n + 1) → ℝ := Function.update ξ ⟨n - k, by omega⟩ η
      have hmat_eq : (M_step k ξ).updateRow j_row (fun m ↦ deriv (v m) η) = M_step (k + 1) ξ' := by
        ext j m; have hr_eq : n + 1 - (k + 1) = n - k := by omega
        by_cases hj : j = j_row
        · subst hj; have hnot_le : ¬ (j_row.1 ≤ n - k) := by simp [j_row]
          simp only [Matrix.updateRow_self, M_step, Matrix.of_apply, hr_eq, hnot_le, ↓reduceIte]
          by_cases hm : m = 0
          · subst hm; simp [hderiv_v0 η hη_s]
          · simp only [hm, ↓reduceIte, ξ']
            have hidx : finPredClamp j_row = ⟨n - k, by omega⟩ := by ext; simp [finPredClamp, j_row]
            rw [hidx, Function.update_self]; obtain ⟨m', rfl⟩ := Fin.exists_succ_eq.mpr hm; rfl
        · rw [Matrix.updateRow_ne hj]
          have hj_val : j.1 ≠ (n - k) + 1 := fun h ↦ hj (Fin.ext h)
          by_cases hj_le : j.1 ≤ n - k
          · have hj_le2 : j.1 ≤ n + 1 - k := by omega
            simp [M_step, hr_eq, hj_le, hj_le2]
          · have hj_gt2 : ¬ (j.1 ≤ n + 1 - k) := by omega
            simp only [M_step, Matrix.of_apply, hr_eq, hj_le, hj_gt2, ↓reduceIte]
            by_cases hm : m = 0
            · simp [hm]
            · simp only [hm, ↓reduceIte, ξ']
              have hidx_ne : finPredClamp j ≠ ⟨n - k, by omega⟩ := fun h ↦ by
                have := congrArg Fin.val h; simp [finPredClamp] at this; omega
              rw [Function.update_of_ne hidx_ne]
      have hF_eq : (M_step k ξ).det = (t j_row - t j_prev) * (M_step (k + 1) ξ').det := by
        rw [← hF_right, ← hmat_eq, ← hderiv_F, hη_slope, hF_left, sub_zero,
          mul_div_cancel₀ _ (sub_pos.mpr ht_lt).ne']
      have hidx0 : ∀ (h : n + 1 - (k + 1) + 0 < n + 1),
          (⟨n + 1 - (k + 1) + 0, h⟩ : Fin (n + 1)) = ⟨n - k, by omega⟩ := fun _ ↦ Fin.ext (by simp)
      have hidxS : ∀ (m : ℕ) (hm : m < k) (h : n + 1 - (k + 1) + (m + 1) < n + 1),
          (⟨n + 1 - (k + 1) + (m + 1), h⟩ : Fin (n + 1)) = ⟨n + 1 - k + m, by omega⟩ :=
        fun m hm _ ↦ Fin.ext (by simp; omega)
      have hneS : ∀ (m : ℕ) (hm : m < k),
          (⟨n + 1 - k + m, by omega⟩ : Fin (n + 1)) ≠ ⟨n - k, by omega⟩ :=
        fun m hm h ↦ by have := congrArg Fin.val h; simp at this; omega
      rw [hF_eq]
      refine mul_pos (sub_pos.mpr ht_lt) (ih_d (k + 1) (by omega) (by omega) ξ' ?_ ?_ ?_)
      · intro i₁ i₂ hi
        rcases Fin.eq_zero_or_eq_succ i₁ with rfl | ⟨i₁', rfl⟩
        · obtain ⟨i₂', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hi)
          have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; exact i₂'.elim0
          dsimp only; simp only [Fin.val_zero, Fin.val_succ]; rw [hidx0, hidxS i₂'.1 i₂'.isLt]
          simp only [ξ', Function.update_self, Function.update_of_ne (hneS i₂'.1 i₂'.isLt)]
          have hle_ξ :
              ξ ⟨n + 1 - k, by omega⟩ ≤ ξ ⟨n + 1 - k + i₂'.1, by have := i₂'.isLt; omega⟩ :=
            hξ_mono.monotone
              (show (⟨0, hk_pos⟩ : Fin k) ≤ i₂' from Fin.mk_le_mk.mpr (Nat.zero_le _))
          have hj_eq : j_row = ⟨n + 1 - k, by omega⟩ := Fin.ext hr1
          exact (hj_eq ▸ hη_oo.2).trans ((hξ_gt hk_pos).trans_le hle_ξ)
        · obtain ⟨i₂', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hi)
          dsimp only; simp only [Fin.val_succ]; rw [hidxS i₁'.1 i₁'.isLt, hidxS i₂'.1 i₂'.isLt]
          simp only [ξ', Function.update_of_ne (hneS i₁'.1 i₁'.isLt),
            Function.update_of_ne (hneS i₂'.1 i₂'.isLt)]
          exact hξ_mono (Fin.succ_lt_succ_iff.mp hi)
      · intro _
        have hlt_sub : n + 1 - (k + 1) < n + 1 := Nat.sub_lt (Nat.succ_pos n) (Nat.succ_pos k)
        have hidx : (⟨n + 1 - (k + 1), hlt_sub⟩ : Fin (n + 1)) = ⟨n - k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hj_eq : j_prev = ⟨n + 1 - (k + 1), by have := j_prev.isLt; omega⟩ :=
          Fin.ext (by dsimp [j_prev]; omega)
        rw [hidx]; simp only [ξ', Function.update_self]; exact hj_eq ▸ hη_oo.1
      · intro i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · simp only [Fin.val_zero]; rw [hidx0]; simp [ξ', hη_s]
        · simp only [Fin.val_succ]; rw [hidxS i'.1 i'.isLt]
          simp only [ξ', Function.update_of_ne (hneS i'.1 i'.isLt)]; exact hξ_mem i'
  have hM0 := hstep (n + 1) 0 (Nat.zero_le _) (Nat.sub_zero _) (fun i ↦ t i.succ)
    (fun i _ ↦ i.elim0) (fun h ↦ (lt_irrefl 0 h).elim) (fun i ↦ i.elim0)
  have hA_eq : (Matrix.of fun j m ↦ u m (t j)) =
      Matrix.of fun j m ↦ u 0 (t j) * M_step 0 (fun i ↦ t i.succ) j m := by
    ext j m; have hne := (hu0_pos (t j) (hts j)).ne'
    simp [M_step, show j.1 ≤ n + 1 by omega, v, mul_div_cancel₀ _ hne]
  rw [hA_eq, Matrix.det_mul_column]
  exact mul_pos (Finset.prod_pos fun j _ ↦ hu0_pos (t j) (hts j)) hM0

/-- Every Extended Complete Chebyshev (ECT) system on a convex set `s : Set ℝ` is a positively
oriented continuous `T`-system on `s`. -/
theorem IsECTSystemOn.isPosTchebychevSystemOn {M : ℕ} {u : Fin M → ℝ → ℝ} {s : Set ℝ}
    (hu : IsECTSystemOn u s) (hs : Convex ℝ s) : IsPosTchebychevSystemOn u s := by
  refine ⟨fun m x hx ↦ (hu.1 m x hx).continuousAt.continuousWithinAt, ?_⟩
  induction M generalizing s with
  | zero => intro t _ _; simp [Matrix.det_isEmpty]
  | succ n ih =>
    rcases n with _ | m
    · intro t _ hts; rw [Matrix.det_fin_one]; simpa using hu.2 1 le_rfl (t 0) (hts 0)
    · exact fun t ht hts ↦ ect_induction_step (fun hu' hs' r hr hrs ↦ ih hu' hs' r hr hrs)
        hu hs t ht hts

end Bridges

end Real

namespace ContinuousMap

/-- For `a < b`, a subspace `V : Submodule ℝ C(Set.Icc a b, ℝ)` is an `M`-dimensional Haar
subspace if and only if it is spanned by the restrictions of a continuous `T`-system on
`Set.Icc a b`. -/
theorem isHaarSubspace_iff_exists_isTchebychevSystemOn {a b : ℝ} (hab : a < b)
    (V : Submodule ℝ C(Set.Icc a b, ℝ)) (M : ℕ) :
    IsHaarSubspace V M ↔
      ∃ (φ : Fin M → ℝ → ℝ) (hφ : Real.IsTchebychevSystemOn φ (Set.Icc a b)),
        V = Submodule.span ℝ (Set.range fun m ↦
          (⟨fun x : Set.Icc a b ↦ φ m x,
            continuousOn_iff_continuous_domRestrict.mp (hφ.1 m)⟩ : C(Set.Icc a b, ℝ))) := by
  constructor
  · rintro ⟨⟨e⟩, hHaar⟩
    let bas : Module.Basis (Fin M) ℝ V := Module.Basis.ofEquivFun e
    let clamp : ℝ → Set.Icc a b := fun x ↦
      ⟨max a (min x b), ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩⟩
    have hclamp_cont : Continuous clamp :=
      Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
    have hclamp_eq : ∀ x : Set.Icc a b, clamp x.1 = x := fun x ↦ by
      ext; simp [clamp, min_eq_left x.2.2, max_eq_right x.2.1]
    let φ : Fin M → ℝ → ℝ := fun m x ↦ (bas m : C(Set.Icc a b, ℝ)) (clamp x)
    have hφ_cont : ∀ m, ContinuousOn (φ m) (Set.Icc a b) := fun m ↦
      ((bas m : C(Set.Icc a b, ℝ)).continuous.comp hclamp_cont).continuousOn
    have hφ : Real.IsTchebychevSystemOn φ (Set.Icc a b) := by
      refine ⟨hφ_cont, fun t ht hts ↦ ?_⟩
      let x : Fin M → Set.Icc a b := fun j ↦ ⟨t j, hts j⟩
      have hx : Function.Injective x := fun j k hjk ↦ ht.injective (congrArg Subtype.val hjk)
      have hdet := (isHaarSubspace_iff_det_haarMatrix_ne_zero bas).mp ⟨⟨e⟩, hHaar⟩ x hx
      convert hdet using 2; ext j m; simp [φ, hclamp_eq ⟨t j, hts j⟩, x]
    refine ⟨φ, hφ, ?_⟩
    have hsub_eq : (fun m ↦ (bas m : C(Set.Icc a b, ℝ))) = fun m ↦
        (⟨fun x : Set.Icc a b ↦ φ m x,
          continuousOn_iff_continuous_domRestrict.mp (hφ.1 m)⟩ : C(Set.Icc a b, ℝ)) := by
      ext m x; exact (congrArg (bas m : C(Set.Icc a b, ℝ)) (hclamp_eq x)).symm
    rw [← hsub_eq]
    have hmap := congrArg (Submodule.map V.subtype) bas.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at hmap; exact hmap.symm
  · rintro ⟨φ, hφ, rfl⟩; exact hφ.isHaarSubspace hab

end ContinuousMap

namespace Real

/-! ### 3. Concrete Positive Tchebychev System Witnesses -/

section Witnesses

/-- For every `M : ℕ` and `s : Set ℝ`, the monomial tuple `fun m x ↦ x ^ (m : ℕ)` is a
positively oriented continuous `T`-system on `s`. -/
theorem isPosTchebychevSystemOn_monomial (M : ℕ) (s : Set ℝ) :
    IsPosTchebychevSystemOn (fun (m : Fin M) (x : ℝ) ↦ x ^ (m : ℕ)) s := by
  refine ⟨fun m ↦ (continuous_pow (m : ℕ)).continuousOn, fun t ht _ ↦ ?_⟩
  have hmat : (Matrix.of fun j (m : Fin M) ↦ (t j) ^ (m : ℕ)) = Matrix.vandermonde t := by
    ext j m; simp [Matrix.vandermonde_apply]
  rw [hmat, Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
    sub_pos.mpr (ht (by simpa using (Finset.mem_Ioi.mp hj)))

/-- For every strictly increasing frequency tuple `μ : Fin M → ℝ` and every `s : Set ℝ`, the
exponential tuple `fun m x ↦ Real.exp (μ m * x)` is a positively oriented continuous
`T`-system on `s`. -/
theorem isPosTchebychevSystemOn_exp {M : ℕ} {μ : Fin M → ℝ} (hμ : StrictMono μ) (s : Set ℝ) :
    IsPosTchebychevSystemOn (fun m x ↦ Real.exp (μ m * x)) s := by
  refine ⟨fun m ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn,
    fun t ht _ ↦ ?_⟩
  have hmat : (Matrix.of fun j m ↦ Real.exp (μ m * t j)) =
      (Matrix.of fun m j ↦ Real.exp (μ m * t j))ᵀ := by ext j m; simp
  rw [hmat, Matrix.det_transpose]
  exact PaperLib.Real.det_exp_mul_pos hμ ht

/-- For every width parameter `c > 0`, strictly increasing center tuple `μ : Fin M → ℝ`, and
`s : Set ℝ`, the shifted Gaussian tuple `fun m x ↦ Real.exp (-c * (x - μ m) ^ 2)` is a
positively oriented continuous `T`-system on `s`. -/
theorem isPosTchebychevSystemOn_gaussian {M : ℕ} {c : ℝ} (hc : 0 < c)
    {μ : Fin M → ℝ} (hμ : StrictMono μ) (s : Set ℝ) :
    IsPosTchebychevSystemOn (fun m x ↦ Real.exp (-c * (x - μ m) ^ 2)) s := by
  refine ⟨fun m ↦ (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn,
    fun t ht _ ↦ ?_⟩
  have hmat : (Matrix.of fun j m ↦ Real.exp (-c * (t j - μ m) ^ 2)) =
      Matrix.of fun j m ↦ Real.exp (-c * (t j) ^ 2) *
        (Matrix.of fun i k ↦ Real.exp ((2 * c * μ k) * t i) *
          Real.exp (-c * (μ k) ^ 2)) j m := by
    ext j m; simp only [Matrix.of_apply, ← Real.exp_add]; congr 1; ring
  have hcol : (Matrix.of fun i k ↦ Real.exp ((2 * c * μ k) * t i) *
      Real.exp (-c * (μ k) ^ 2)) =
      Matrix.of fun i k ↦ Real.exp (-c * (μ k) ^ 2) *
        (Matrix.of fun a b ↦ Real.exp ((2 * c * μ b) * t a)) i k := by
    ext i k; simp [mul_comm]
  rw [hmat, Matrix.det_mul_column, hcol, Matrix.det_mul_row]
  have hμ_scaled : StrictMono (fun m ↦ 2 * c * μ m) := fun i j hij ↦
    mul_lt_mul_of_pos_left (hμ hij) (by positivity)
  have hexp_pos : 0 < (Matrix.of fun a b ↦ Real.exp ((2 * c * μ b) * t a)).det :=
    (isPosTchebychevSystemOn_exp hμ_scaled Set.univ).2 t ht (fun _ ↦ Set.mem_univ _)
  exact mul_pos (Finset.prod_pos fun j _ ↦ Real.exp_pos _)
    (mul_pos (Finset.prod_pos fun m _ ↦ Real.exp_pos _) hexp_pos)

end Witnesses

end Real
