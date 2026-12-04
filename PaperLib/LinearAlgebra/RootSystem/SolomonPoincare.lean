/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.RootSystem.ExponentHeightConjugacy
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import TauCeti.GroupTheory.Coxeter.Poincare
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation

import PaperLib.Combinatorics.SignedPermutation.Coxeter
import PaperLib.RepresentationTheory.HeckeAlgebra.PoincarePolynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Coxeter.ChainProperty
import TauCeti.GroupTheory.Coxeter.Parabolic
import TauCeti.GroupTheory.Coxeter.Restriction
import TauCeti.LinearAlgebra.RootSystem.Coxeter.DynkinType
import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient

/-!
# Solomon's Theorem, Poincaré Polynomials of Weyl Groups, and Macdonald's Identity

Proves Solomon's product formula for the Poincaré polynomial of every finite crystallographic Weyl
group in terms of its Coxeter exponents, and deduces both the cleared-denominator and field forms
of the Solomon–Macdonald identity.
-/

public section

open scoped BigOperators Matrix

section Helpers

private noncomputable def quotientPoincarePoly {B W : Type*} [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (J : Set B) : Polynomial ℤ :=
  let _ := Fintype.ofFinite {u : W // cs.IsMinimalCosetRep J u}
  ∑ u : {u : W // cs.IsMinimalCosetRep J u}, Polynomial.X ^ cs.length u.1

private lemma quotientPoincarePoly_eq_sum {B W : Type*} [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (J : Set B)
    [inst : Fintype {u : W // cs.IsMinimalCosetRep J u}] :
    quotientPoincarePoly cs J =
      ∑ u : {u : W // cs.IsMinimalCosetRep J u}, Polynomial.X ^ cs.length u.1 := by
  unfold quotientPoincarePoly; rw [Subsingleton.elim (Fintype.ofFinite _) inst]

private lemma poincarePolynomial_eq_quotient_mul_of_equiv
    {B W B' W' : Type*} [Group W] [Finite W] [Group W'] [Finite W']
    {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (J : Set B) (cs' : CoxeterSystem M' W')
    (e : B' ≃ J) (hM : ∀ a b, M' a b = M (e a).1 (e b).1) :
    TauCeti.poincarePolynomial cs =
      quotientPoincarePoly cs J * TauCeti.poincarePolynomial cs' := by
  classical
  let _ := Fintype.ofFinite W; let _ := Fintype.ofFinite W'
  let _ := Fintype.ofFinite {u : W // cs.IsMinimalCosetRep J u}
  let φ : W' →* W := cs'.parabolicHom cs hM
  have hrange : φ.range = cs.parabolic J := by
    rw [cs'.range_parabolicHom]; congr 1; ext x
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (e a).2,
      fun hx ↦ ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩
  have hmem : ∀ x : cs.parabolic J, ∃ v : W', φ v = x.1 := fun x ↦
    show x.1 ∈ φ.range by rw [hrange]; exact x.2
  let eP : W' ≃ cs.parabolic J :=
    { toFun := fun v ↦ ⟨φ v, by rw [← hrange]; exact ⟨v, rfl⟩⟩
      invFun := fun x ↦ (hmem x).choose
      left_inv := fun v ↦ (cs'.parabolicHom_injective hM) (hmem _).choose_spec
      right_inv := fun x ↦ Subtype.ext (hmem x).choose_spec }
  let equivW : {u : W // cs.IsMinimalCosetRep J u} × W' ≃ W :=
    ((Equiv.refl _).prodCongr eP).trans (cs.minimalCosetRepProdParabolicEquiv J)
  rw [TauCeti.poincarePolynomial_eq_sum, TauCeti.poincarePolynomial_eq_sum,
    quotientPoincarePoly_eq_sum, ← Fintype.sum_equiv equivW
    (fun p ↦ (Polynomial.X : Polynomial ℤ) ^ cs.length p.1.1 *
      (Polynomial.X : Polynomial ℤ) ^ cs'.length p.2)
    (fun w ↦ (Polynomial.X : Polynomial ℤ) ^ cs.length w)]
  · rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  · rintro ⟨u, v⟩
    change Polynomial.X ^ cs.length u.1 * Polynomial.X ^ cs'.length v =
      Polynomial.X ^ cs.length ((cs.minimalCosetRepProdParabolicEquiv J) (u, eP v))
    rw [CoxeterSystem.minimalCosetRepProdParabolicEquiv_apply,
      cs.length_mul_of_isMinimalCosetRep u.2 (eP v).2]
    simp only [eP, Equiv.coe_fn_mk, φ, cs'.length_parabolicHom hM v, pow_add]

private lemma poincarePolynomial_eq_of_matrix_equiv
    {B₁ B₂ W₁ W₂ : Type*} [Group W₁] [Group W₂] [Finite W₁] [Finite W₂]
    {M₁ : CoxeterMatrix B₁} {M₂ : CoxeterMatrix B₂}
    (cs₁ : CoxeterSystem M₁ W₁) (cs₂ : CoxeterSystem M₂ W₂)
    (e : B₁ ≃ B₂) (hM : ∀ i j, M₁ i j = M₂ (e i) (e j)) :
    TauCeti.poincarePolynomial cs₁ = TauCeti.poincarePolynomial cs₂ := by
  classical
  have hM' : ∀ i j, M₂ i j = M₁ (e.symm i) (e.symm j) := fun i j ↦ by
    simpa only [Equiv.apply_symm_apply] using (hM (e.symm i) (e.symm j)).symm
  let φ : W₁ →* W₂ := cs₁.parabolicHom cs₂ hM; let ψ : W₂ →* W₁ := cs₂.parabolicHom cs₁ hM'
  have hinvL : ψ.comp φ = MonoidHom.id W₁ := cs₁.ext_simple fun i ↦ by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, φ, ψ,
      CoxeterSystem.parabolicHom_simple, Equiv.symm_apply_apply]
  have hinvR : φ.comp ψ = MonoidHom.id W₂ := cs₂.ext_simple fun i ↦ by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, φ, ψ,
      CoxeterSystem.parabolicHom_simple, Equiv.apply_symm_apply]
  let equivW : W₁ ≃* W₂ := ⟨⟨φ, ψ, DFunLike.congr_fun hinvL, DFunLike.congr_fun hinvR⟩, φ.map_mul⟩
  have := Fintype.ofFinite W₁; have := Fintype.ofFinite W₂
  rw [TauCeti.poincarePolynomial_eq_sum, TauCeti.poincarePolynomial_eq_sum]
  exact Fintype.sum_equiv equivW.toEquiv (fun w : W₁ ↦ (Polynomial.X : Polynomial ℤ) ^ cs₁.length w)
    (fun w : W₂ ↦ (Polynomial.X : Polynomial ℤ) ^ cs₂.length w) fun w ↦ by
      change Polynomial.X ^ cs₁.length w = Polynomial.X ^ cs₂.length (φ w)
      rw [cs₁.length_parabolicHom hM w]

private lemma poincarePolynomial_weyl_transfer
    {ι₁ R₁ M₁ N₁ ι₂ R₂ M₂ N₂ : Type*} [CommRing R₁] [CharZero R₁] [IsDomain R₁]
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup N₁] [Module R₁ N₁] [Finite ι₁]
    (P₁ : RootPairing ι₁ R₁ M₁ N₁) [P₁.IsCrystallographic] [P₁.IsReduced] (b₁ : P₁.Base)
    [CommRing R₂] [CharZero R₂] [IsDomain R₂] [AddCommGroup M₂] [Module R₂ M₂]
    [AddCommGroup N₂] [Module R₂ N₂] [Finite ι₂]
    (P₂ : RootPairing ι₂ R₂ M₂ N₂) [P₂.IsCrystallographic] [P₂.IsReduced] (b₂ : P₂.Base)
    {t : TauCeti.DynkinType} (h₁ : TauCeti.HasCartanType P₁ b₁ t)
    (h₂ : TauCeti.HasCartanType P₂ b₂ t) [Finite P₁.weylGroup] [Finite P₂.weylGroup] :
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P₁ b₁) =
      TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P₂ b₂) := by
  obtain ⟨e₁, he₁⟩ := (TauCeti.hasCartanType_iff b₁ t).mp h₁
  obtain ⟨e₂, he₂⟩ := (TauCeti.hasCartanType_iff b₂ t).mp h₂
  refine poincarePolynomial_eq_of_matrix_equiv _ _ (e₁.trans e₂.symm) fun i j ↦ ?_
  rw [TauCeti.coxeterMatrixOfBase_eq_coxeterMatrix_reindex e₁ he₁,
    TauCeti.coxeterMatrixOfBase_eq_coxeterMatrix_reindex e₂ he₂]; simp [CoxeterMatrix.reindex_apply]

private lemma coxeterMatrixOfBase_rational (t : TauCeti.DynkinType) (ht : t.Valid) :
    TauCeti.coxeterMatrixOfBase (t.rationalRootSystem ht) (t.rationalBase ht) =
      t.coxeterMatrix.reindex (t.simpleSupportEquiv ht) :=
  TauCeti.coxeterMatrixOfBase_eq_coxeterMatrix_reindex (t.simpleSupportEquiv ht).symm fun u v ↦ by
    simpa only [Equiv.apply_symm_apply] using t.cartanMatrix_rationalBase ht
      ((t.simpleSupportEquiv ht).symm u) ((t.simpleSupportEquiv ht).symm v)

private lemma poincarePolynomial_rational_eq_of_coxeterMatrix
    (t : TauCeti.DynkinType) (ht : t.Valid) [Finite (t.rationalRootSystem ht).weylGroup]
    {B' W : Type*} [Group W] [Finite W] {M' : CoxeterMatrix B'} (cs : CoxeterSystem M' W)
    (e : Fin t.rank ≃ B') (hM : ∀ i j, t.coxeterMatrix i j = M' (e i) (e j)) :
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem
        (t.rationalRootSystem ht) (t.rationalBase ht)) = TauCeti.poincarePolynomial cs := by
  refine poincarePolynomial_eq_of_matrix_equiv _ cs ((t.simpleSupportEquiv ht).symm.trans e)
    fun i j ↦ ?_
  rw [coxeterMatrixOfBase_rational t ht, CoxeterMatrix.reindex_apply, Equiv.trans_apply]
  exact hM _ _

end Helpers

namespace TauCeti.DynkinType

private lemma prod_polyQInt_congr {t : DynkinType} {r : ℕ} (hr : t.rank = r) (f : Fin r → ℕ)
    (hf : ∀ i : Fin r, t.exponent (Fin.cast hr.symm i) + 1 = f i) :
    ∏ i : Fin t.rank, QAnalogue.polyQInt ℤ (t.exponent i + 1) =
      ∏ i : Fin r, QAnalogue.polyQInt ℤ (f i) := by
  subst hr; simp only [Fin.cast_refl, id_eq] at hf
  exact Finset.prod_congr rfl fun i _ ↦ congrArg (QAnalogue.polyQInt ℤ) (hf i)

/-! ## Type A and Type G₂ -/
section TypeAG2
private lemma prod_polyQInt_A :
    ∀ n : ℕ, QAnalogue.polyQFactorial ℤ (n + 1) = ∏ i : Fin n, QAnalogue.polyQInt ℤ (i.1 + 2)
  | 0 => by simp
  | n + 1 => by rw [QAnalogue.polyQFactorial_succ, prod_polyQInt_A n, Fin.prod_univ_castSucc]; simp
private lemma poincare_A (n : ℕ) (ht : (DynkinType.A n).Valid)
    [Finite ((DynkinType.A n).rationalRootSystem ht).weylGroup] :
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem ((DynkinType.A n).rationalRootSystem ht)
        ((DynkinType.A n).rationalBase ht)) =
      ∏ i : Fin (DynkinType.A n).rank, QAnalogue.polyQInt ℤ ((DynkinType.A n).exponent i + 1) := by
  rw [poincarePolynomial_rational_eq_of_coxeterMatrix (DynkinType.A n) ht
    (TauCeti.permCoxeterSystem (n + 1)) (Equiv.refl (Fin n))
    (fun i j ↦ by rw [coxeterMatrix_A]; rfl),
    CoxeterSystem.poincarePolynomial_permCoxeterSystem, prod_polyQInt_A,
    prod_polyQInt_congr (rank_A n) (fun i ↦ i.1 + 2) (fun i ↦ by simp)]
private lemma poincare_G2 (ht : DynkinType.G2.Valid)
    [Finite (DynkinType.G2.rationalRootSystem ht).weylGroup] :
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem (DynkinType.G2.rationalRootSystem ht)
        (DynkinType.G2.rationalBase ht)) =
      ∏ i : Fin DynkinType.G2.rank, QAnalogue.polyQInt ℤ (DynkinType.G2.exponent i + 1) := by
  rw [poincarePolynomial_rational_eq_of_coxeterMatrix DynkinType.G2 ht
    (CoxeterSystem.dihedralCoxeterSystem 4) (Equiv.refl (Fin 2))
    (fun i j ↦ by rw [coxeterMatrix_G2, ← CoxeterSystem.coxeterMatrix_G2_eq_I]; rfl),
    CoxeterSystem.poincarePolynomial_dihedral,
    prod_polyQInt_congr rank_G2 (fun i : Fin 2 ↦ if i = 0 then 2 else 6)
      (fun i ↦ by fin_cases i <;> decide), Fin.prod_univ_two]
  simp [QAnalogue.polyQInt_succ]
end TypeAG2

/-! ## Type B and Type C via Signed Permutations -/
section TypeBC
private lemma coxeterMatrix_B_succ (n : ℕ) (a b : Fin n) :
    CoxeterMatrix.B (n + 1) a.succ b.succ = CoxeterMatrix.B n a b := by
  rcases Nat.lt_trichotomy n 1 with hn | rfl | hn
  · have h0 : n = 0 := by omega
    subst h0; exact a.elim0
  · rw [Fin.eq_zero a, Fin.eq_zero b]; decide
  · have := a.isLt; have := b.isLt
    simp only [CoxeterMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_succ]
    split_ifs <;> first | (exfalso; omega) | rfl
private lemma strictMono_eq_succAbove {n : ℕ} (j : Fin (n + 1)) (f : Fin n → Fin (n + 1))
    (hf : StrictMono f) (hmiss : ∀ k : Fin n, f k ≠ j) : f = j.succAbove := by
  have imgEq : ∀ (g : Fin n → Fin (n + 1)), StrictMono g → (∀ k, g k ≠ j) →
      Finset.univ.image g = Finset.univ.erase j := fun g hg hm ↦ Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ let ⟨k, _, hk⟩ := Finset.mem_image.mp hx
      hk ▸ Finset.mem_erase.mpr ⟨hm k, Finset.mem_univ _⟩)
    (by rw [Finset.card_image_of_injective _ hg.injective, Finset.card_univ,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]; simp)
  have himg := (imgEq f hf hmiss).trans
    (imgEq j.succAbove (Fin.strictMono_succAbove j) j.succAbove_ne).symm
  have hlt : ∀ m : ℕ, ∀ (hm : m < n), f ⟨m, hm⟩ = j.succAbove ⟨m, hm⟩ := fun m ↦ by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm; let k : Fin n := ⟨m, hm⟩; by_contra hne
      have hsub : ∀ g₁ g₂ : Fin n → Fin (n + 1), StrictMono g₁ → StrictMono g₂ →
          Finset.univ.image g₁ = Finset.univ.image g₂ → (∀ k' < k, g₁ k' = g₂ k') →
          g₁ k < g₂ k → False := fun g₁ g₂ hg₁ hg₂ heq hpre hlt_g ↦ by
        obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp
          (heq ▸ Finset.mem_image_of_mem g₁ (Finset.mem_univ k))
        exact hg₁.injective.ne (hg₂.lt_iff_lt.mp (hk'.symm ▸ hlt_g)).ne
          ((hpre k' (hg₂.lt_iff_lt.mp (hk'.symm ▸ hlt_g))).trans hk')
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact hsub f j.succAbove hf (Fin.strictMono_succAbove j) himg
          (fun k' hk' ↦ ih k'.1 (Fin.lt_def.mp hk') k'.isLt) h1
      · exact hsub j.succAbove f (Fin.strictMono_succAbove j) hf himg.symm
          (fun k' hk' ↦ (ih k'.1 (Fin.lt_def.mp hk') k'.isLt).symm) h2
  exact funext fun k ↦ hlt k.1 k.isLt
private noncomputable def signedPermMinimalRep {n : ℕ} (j : Fin (n + 1)) (s : Bool) :
    SignedPerm (n + 1) where
  perm := Equiv.ofBijective
    (fun k : Fin (n + 1) ↦ if h : k.1 < n then j.succAbove ⟨k.1, h⟩ else j)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun k₁ k₂ h ↦ by
      dsimp only at h; split_ifs at h with h1 h2
      · exact Fin.ext ((Fin.mk.injEq _ _ _ _).mp (Fin.succAbove_right_injective (p := j) h))
      · exact absurd h (j.succAbove_ne _)
      · exact absurd h.symm (j.succAbove_ne _)
      · have := k₁.isLt; have := k₂.isLt; exact Fin.ext (by omega), rfl⟩)
  sign := fun k ↦ if k = Fin.last n then s else false
private lemma signedPermMinimalRep_perm_castSucc {n : ℕ} (j : Fin (n + 1)) (s : Bool) (k : Fin n) :
    (signedPermMinimalRep j s).perm k.castSucc = j.succAbove k := by
  simp [signedPermMinimalRep, k.isLt]
private lemma signedPermMinimalRep_perm_last {n : ℕ} (j : Fin (n + 1)) (s : Bool) :
    (signedPermMinimalRep j s).perm (Fin.last n) = j := by simp [signedPermMinimalRep]
private lemma signedPermMinimalRep_sign_castSucc {n : ℕ} (j : Fin (n + 1)) (s : Bool) (k : Fin n) :
    (signedPermMinimalRep j s).sign k.castSucc = false := by
  simp [signedPermMinimalRep, (Fin.castSucc_lt_last k).ne]
private lemma signedPermMinimalRep_sign_last {n : ℕ} (j : Fin (n + 1)) (s : Bool) :
    (signedPermMinimalRep j s).sign (Fin.last n) = s := by simp [signedPermMinimalRep]

private lemma signedPermMinimalRep_invCount {n : ℕ} (j : Fin (n + 1)) (s : Bool) :
    (signedPermMinimalRep j s).invCount = if s then n + 1 + j.1 else n - j.1 := by
  let w := signedPermMinimalRep j s
  have hsv_cast : ∀ k : Fin n, w.signedVal k.castSucc = ((j.succAbove k).1 : ℤ) + 1 := fun k ↦ by
    simp [w, SignedPerm.signedVal_def, signedPermMinimalRep_sign_castSucc,
      signedPermMinimalRep_perm_castSucc]
  have hsv_last : w.signedVal (Fin.last n) = if s then -((j.1 : ℤ) + 1) else (j.1 : ℤ) + 1 := by
    simp [w, SignedPerm.signedVal_def, signedPermMinimalRep_sign_last,
      signedPermMinimalRep_perm_last]
  rw [SignedPerm.invCount_eq_card_inversions_add_sum_natAbs]
  have hsum : ∑ k ∈ Finset.univ.filter w.IsNegative, (w.signedVal k).natAbs =
      if s then j.1 + 1 else 0 := by
    rw [show Finset.univ.filter w.IsNegative = if s then {Fin.last n} else ∅ by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, SignedPerm.isNegative_iff]
      cases k using Fin.lastCases <;> cases s <;> simp [w, signedPermMinimalRep_sign_last,
        signedPermMinimalRep_sign_castSucc, (Fin.castSucc_lt_last _).ne]]
    cases s; · simp
    · simp [w, SignedPerm.natAbs_signedVal, signedPermMinimalRep_perm_last]
  have hlt_cast : ∀ a b : Fin n, w.signedVal a.castSucc < w.signedVal b.castSucc ↔ a < b :=
    fun a b ↦ by
      simp only [hsv_cast]; have := (Fin.strictMono_succAbove j).lt_iff_lt (a := a) (b := b); omega
  let pred : Fin n → Prop := fun k ↦ w.signedVal (Fin.last n) < w.signedVal k.castSucc
  let S := Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
    p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1
  have hS : S = (Finset.univ.filter pred).image (fun k : Fin n ↦ (k.castSucc, Fin.last n)) := by
    ext ⟨a, b⟩; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, pred]
    refine ⟨fun ⟨hab, hsv⟩ ↦ ?_, fun ⟨k, hk, heq⟩ ↦ ?_⟩
    · rcases eq_or_lt_of_le (Fin.le_last b) with rfl | hlt
      · exact ⟨⟨a.1, Fin.lt_def.mp hab⟩, hsv, Prod.ext (Fin.ext rfl) rfl⟩
      · exact absurd hsv ((hlt_cast ⟨a.1, lt_trans (Fin.lt_def.mp hab) (Fin.lt_def.mp hlt)⟩
          ⟨b.1, Fin.lt_def.mp hlt⟩).mpr (Fin.lt_def.mp hab)).not_gt
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq.symm; exact ⟨Fin.castSucc_lt_last k, hk⟩
  have hcard : S.card = if s then n else n - j.1 := by
    rw [hS, Finset.card_image_of_injective _
      fun _ _ h ↦ Fin.castSucc_injective n (congrArg Prod.fst h)]
    cases s
    · simp only [pred, hsv_last, Bool.false_eq_true, ↓reduceIte, hsv_cast]
      have heq : (Finset.univ.filter fun k : Fin n ↦ (j.1 : ℤ) + 1 < ((j.succAbove k).1 : ℤ) + 1) =
          Finset.univ.filter fun k : Fin n ↦ j.1 ≤ k.1 := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hkj : k.castSucc < j
        · rw [Fin.succAbove_of_castSucc_lt _ _ hkj, Fin.val_castSucc]
          have : k.1 < j.1 := hkj; omega
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hkj), Fin.val_succ]
          have : j.1 ≤ k.1 := not_lt.mp hkj; omega
      have himg : (Finset.univ.filter fun k : Fin n ↦ j.1 ≤ k.1).image Fin.val =
          Finset.Ico j.1 n := by
        ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        exact ⟨fun ⟨k, hk, hmk⟩ ↦ hmk ▸ ⟨hk, k.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨m, h2⟩, h1, rfl⟩⟩
      rw [heq, ← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
    · rw [show Finset.univ.filter pred = Finset.univ by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, pred, hsv_last,
          ↓reduceIte, hsv_cast]; omega, Finset.card_fin]; rfl
  change S.card + _ = _; rw [hcard, hsum]; cases s <;> simp; omega

private lemma isMinimalCosetRep_signedPerm_iff {n : ℕ} (w : SignedPerm (n + 1)) :
    (SignedPerm.coxeterSystemRev (n + 1)).IsMinimalCosetRep
        {i : Fin (n + 1) | i.1 < n} w ↔
      (∀ k : Fin n, w.sign k.castSucc = false) ∧
        StrictMono (fun k : Fin n ↦ w.perm k.castSucc) := by
  rw [CoxeterSystem.isMinimalCosetRep_iff]; constructor
  · intro hmin; rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun k ↦ k.elim0, fun a ↦ a.elim0⟩
    · have h0 : ¬ w.IsNegative 0 := fun hneg ↦
        hmin 0 hn ((SignedPerm.isRightDescent_coxeterSystemRev_zero_iff w).mpr hneg)
      have hstep : ∀ i : Fin n, i.1 + 1 < n → w.signedVal i.castSucc < w.signedVal i.succ := by
        intro i hi
        have hnot : ¬ w.signedVal i.succ < w.signedVal i.castSucc := fun hlt ↦
          hmin i.succ hi ((SignedPerm.isRightDescent_coxeterSystemRev_succ_iff w i).mpr hlt)
        have hne : w.signedVal i.castSucc ≠ w.signedVal i.succ := fun heq ↦ by
          have hna := congrArg Int.natAbs heq; simp only [SignedPerm.natAbs_signedVal] at hna
          have := congrArg Fin.val (w.perm.injective (Fin.ext (Nat.succ.inj hna))); simp at this
        omega
      have hval_lt : ∀ b : ℕ, (hb : b < n) → ∀ a : ℕ, (hab : a < b) →
          w.signedVal (⟨a, hab.trans hb⟩ : Fin n).castSucc <
            w.signedVal (⟨b, hb⟩ : Fin n).castSucc := fun b ↦ by
        induction b with
        | zero => intro _ a ha; omega
        | succ b ih =>
          intro hb a hab; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
          · exact (ih (Nat.lt_of_succ_lt hb) a hlt).trans (hstep ⟨b, Nat.lt_of_succ_lt hb⟩ hb)
          · exact hstep ⟨a, Nat.lt_of_succ_lt hb⟩ hb
      have hpos0 : 0 < w.signedVal 0 := by_contra fun hc ↦
        h0 ((w.isNegative_iff_signedVal_lt_zero 0).mpr
          (lt_of_le_of_ne (not_lt.mp hc) (w.signedVal_ne_zero 0)))
      have hsign : ∀ k : Fin n, w.sign k.castSucc = false := fun k ↦ by
        have hp : 0 < w.signedVal k.castSucc := by
          rcases Nat.eq_zero_or_pos k.1 with hk0 | hkp
          · convert hpos0 using 2; exact Fin.ext hk0
          · exact hpos0.trans (hval_lt k.1 k.isLt 0 hkp)
        by_contra hc; exact absurd ((w.isNegative_iff_signedVal_lt_zero k.castSucc).mp
          (by cases hb : w.sign k.castSucc <;> simp_all [SignedPerm.isNegative_iff])) hp.not_gt
      have hsv : ∀ x : Fin n, w.signedVal x.castSucc = ((w.perm x.castSucc).1 : ℤ) + 1 :=
        fun x ↦ by simp [SignedPerm.signedVal_def, hsign x]
      refine ⟨hsign, fun a b hab ↦ ?_⟩; dsimp only
      have hlt := hval_lt b.1 b.isLt a.1 hab
      rw [show (⟨a.1, by omega⟩ : Fin n) = a from rfl,
        show (⟨b.1, b.isLt⟩ : Fin n) = b from rfl, hsv a, hsv b] at hlt
      exact Fin.lt_def.mpr (by omega)
  · rintro ⟨hsign, hmono⟩ s hs; cases s using Fin.cases with
    | zero =>
      rw [SignedPerm.isRightDescent_coxeterSystemRev_zero_iff, SignedPerm.isNegative_iff]
      have := hsign ⟨0, hs⟩; change w.sign 0 = false at this; simp [this]
    | succ i =>
      rw [SignedPerm.isRightDescent_coxeterSystemRev_succ_iff]
      let a : Fin n := ⟨i.1, by omega⟩; let b : Fin n := ⟨i.1 + 1, hs⟩
      have hplt := Fin.lt_def.mp (hmono (show a < b by simp [a, b, Fin.lt_def]))
      have hsv : ∀ x : Fin n, w.signedVal x.castSucc = ((w.perm x.castSucc).1 : ℤ) + 1 :=
        fun x ↦ by simp [SignedPerm.signedVal_def, hsign x]
      rw [show i.castSucc = a.castSucc from Fin.ext rfl,
        show i.succ = b.castSucc from Fin.ext rfl, hsv a, hsv b]; dsimp only at hplt; omega

private lemma poincarePolynomial_signedPerm (n : ℕ) :
    TauCeti.poincarePolynomial (SignedPerm.coxeterSystem n) =
      ∏ i : Fin n, QAnalogue.polyQInt ℤ (2 * (i.1 + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← SignedPerm.poincarePolynomial_coxeterSystemRev]
    let cs := SignedPerm.coxeterSystemRev (n + 1); let J : Set (Fin (n + 1)) := {i | i.1 < n}
    let eJ : Fin n ≃ J := ⟨fun i ↦ ⟨i.castSucc, i.isLt⟩, fun i ↦ ⟨i.1.1, i.2⟩,
      fun _ ↦ Fin.ext rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
    have hM_rev : ∀ a b : Fin n,
        ((CoxeterMatrix.B n).reindex Fin.revPerm) a b =
          ((CoxeterMatrix.B (n + 1)).reindex Fin.revPerm) (eJ a).1 (eJ b).1 := fun a b ↦ by
      simp only [CoxeterMatrix.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
      rw [show (eJ a).1 = a.castSucc from Fin.ext rfl, show (eJ b).1 = b.castSucc from
        Fin.ext rfl, Fin.rev_castSucc, Fin.rev_castSucc]
      exact (coxeterMatrix_B_succ n a.rev b.rev).symm
    rw [poincarePolynomial_eq_quotient_mul_of_equiv cs J (SignedPerm.coxeterSystemRev n) eJ hM_rev,
      SignedPerm.poincarePolynomial_coxeterSystemRev]
    have hquot : quotientPoincarePoly cs J = QAnalogue.polyQInt ℤ (2 * (n + 1)) := by
      let eQ : Fin (n + 1) × Bool ≃ {w : SignedPerm (n + 1) // cs.IsMinimalCosetRep J w} :=
        { toFun := fun p ↦ ⟨signedPermMinimalRep p.1 p.2, (isMinimalCosetRep_signedPerm_iff _).mpr
            ⟨fun k ↦ signedPermMinimalRep_sign_castSucc p.1 p.2 k, fun _ _ hab ↦ by
              simpa only [signedPermMinimalRep_perm_castSucc] using
                Fin.strictMono_succAbove p.1 hab⟩⟩
          invFun := fun w ↦ (w.1.perm (Fin.last n), w.1.sign (Fin.last n))
          left_inv := fun ⟨j, s⟩ ↦ Prod.ext (signedPermMinimalRep_perm_last j s)
            (signedPermMinimalRep_sign_last j s)
          right_inv := fun ⟨w, hw⟩ ↦ by
            obtain ⟨hsign, hmono⟩ := (isMinimalCosetRep_signedPerm_iff w).mp hw
            have hperm := strictMono_eq_succAbove (w.perm (Fin.last n))
              (fun k : Fin n ↦ w.perm k.castSucc) hmono
              (fun k hk ↦ Fin.castSucc_ne_last k (w.perm.injective hk))
            refine Subtype.ext (SignedPerm.ext (Equiv.Perm.ext ?_) (funext ?_))
            · exact Fin.lastCases (signedPermMinimalRep_perm_last _ _) fun m ↦ by
                rw [signedPermMinimalRep_perm_castSucc]; exact (congrFun hperm m).symm
            · exact Fin.lastCases (signedPermMinimalRep_sign_last _ _) fun m ↦ by
                rw [signedPermMinimalRep_sign_castSucc]; exact (hsign m).symm }
      have := Fintype.ofFinite {w : SignedPerm (n + 1) // cs.IsMinimalCosetRep J w}
      rw [quotientPoincarePoly_eq_sum]
      have hsum := Fintype.sum_equiv eQ (fun p : Fin (n + 1) × Bool ↦
          (Polynomial.X : Polynomial ℤ) ^ (if p.2 then n + 1 + p.1.1 else n - p.1.1))
        (fun w : {w : SignedPerm (n + 1) // cs.IsMinimalCosetRep J w} ↦
          (Polynomial.X : Polynomial ℤ) ^ cs.length w.1) fun ⟨j, s⟩ ↦ by
            change _ = Polynomial.X ^ cs.length (signedPermMinimalRep j s)
            rw [SignedPerm.coxeterSystemRev_length_eq_invCount, signedPermMinimalRep_invCount]
      rw [← hsum, Fintype.sum_prod_type_right]; simp only [Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true]
      have h1 : ∑ j : Fin (n + 1), (Polynomial.X : Polynomial ℤ) ^ (n - j.1) =
          ∑ k ∈ Finset.range (n + 1), Polynomial.X ^ k := by
        rw [← Fin.sum_univ_eq_sum_range]; exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ by simp
      have h2 : ∑ j : Fin (n + 1), (Polynomial.X : Polynomial ℤ) ^ (n + 1 + j.1) =
          ∑ k ∈ Finset.Ico (n + 1) (2 * (n + 1)), Polynomial.X ^ k := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Polynomial.X : Polynomial ℤ) ^ (n + 1 + k))]
        simpa [Nat.Ico_zero_eq_range, add_comm, two_mul] using
          Finset.sum_Ico_add' (fun k ↦ (Polynomial.X : Polynomial ℤ) ^ k) 0 (n + 1) (n + 1)
      rw [h1, h2, add_comm, Finset.sum_range_add_sum_Ico _ (by omega : n + 1 ≤ 2 * (n + 1))]
      simp [QAnalogue.polyQInt_def, QAnalogue.qInt_def]
    rw [hquot, ih, Fin.prod_univ_castSucc, mul_comm]; simp

private lemma poincare_BC_of_coxeterMatrix (t : DynkinType) (ht : t.Valid)
    [Finite (t.rationalRootSystem ht).weylGroup] {n : ℕ} (hr : t.rank = n)
    (hmat : ∀ i j : Fin n, t.coxeterMatrix (Fin.cast hr.symm i) (Fin.cast hr.symm j) =
      CoxeterMatrix.B n i j)
    (hexp : ∀ i : Fin n, t.exponent (Fin.cast hr.symm i) + 1 = 2 * (i.1 + 1)) :
    TauCeti.poincarePolynomial
        (TauCeti.weylCoxeterSystem (t.rationalRootSystem ht) (t.rationalBase ht)) =
      ∏ i : Fin t.rank, QAnalogue.polyQInt ℤ (t.exponent i + 1) := by
  subst hr
  rw [poincarePolynomial_rational_eq_of_coxeterMatrix t ht (SignedPerm.coxeterSystem t.rank)
    (Equiv.refl (Fin t.rank)) hmat, poincarePolynomial_signedPerm]
  exact prod_polyQInt_congr rfl (fun i ↦ 2 * (i.1 + 1)) hexp |>.symm

private lemma poincare_B (n : ℕ) (ht : (DynkinType.B n).Valid)
    [Finite ((DynkinType.B n).rationalRootSystem ht).weylGroup] :
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem ((DynkinType.B n).rationalRootSystem ht)
        ((DynkinType.B n).rationalBase ht)) =
      ∏ i : Fin (DynkinType.B n).rank, QAnalogue.polyQInt ℤ ((DynkinType.B n).exponent i + 1) :=
  poincare_BC_of_coxeterMatrix _ ht (rank_B n) (fun _ _ ↦ by rw [coxeterMatrix_B]; rfl)
    (fun _ ↦ by simp; omega)
private lemma poincare_C (n : ℕ) (ht : (DynkinType.C n).Valid)
    [Finite ((DynkinType.C n).rationalRootSystem ht).weylGroup] :
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem ((DynkinType.C n).rationalRootSystem ht)
        ((DynkinType.C n).rationalBase ht)) =
      ∏ i : Fin (DynkinType.C n).rank, QAnalogue.polyQInt ℤ ((DynkinType.C n).exponent i + 1) :=
  poincare_BC_of_coxeterMatrix _ ht (rank_C n) (fun _ _ ↦ by rw [coxeterMatrix_C]; rfl)
    (fun _ ↦ by simp; omega)
end TypeBC

/-! ## Parabolic Orbit Quotient Infrastructure and Type D -/

section OrbitQuotient
private def castVec {r : ℕ} (v : Fin r → ℤ) : Fin r → ℚ := fun m ↦ (v m : ℚ)
private def reflectVec (t : DynkinType) (i : Fin t.rank) (v : Fin t.rank → ℤ) : Fin t.rank → ℤ :=
  fun m ↦ v m - v i * t.cartanMatrix i m
private lemma reflectVec_neg (t : DynkinType) (i : Fin t.rank) (v : Fin t.rank → ℤ) :
    reflectVec t i (-v) = -reflectVec t i v := by ext m; simp [reflectVec]; ring
private lemma coroot'_rational_simpleSupportEquiv (t : DynkinType) (ht : t.Valid)
    (i : Fin t.rank) (x : Fin t.rank → ℚ) :
    (t.rationalRootSystem ht).coroot' (t.simpleSupportEquiv ht i : Fin t.numRoots) x = x i := by
  rw [t.coe_simpleSupportEquiv ht, LinearMap.flip_apply, t.toLinearMap_rationalRootSystem ht]
  have hc : (t.rationalRootSystem ht).coroot (t.simpleIndex ht i) =
      fun m ↦ (((Pi.single i (1 : ℤ) : Fin t.rank → ℤ) m : ℤ) : ℚ) := by
    ext m; rw [t.coroot_rationalRootSystem ht, t.coroot_simpleIndex ht]
  rw [hc]; simp [dotProduct, Pi.single_apply]
private lemma reflection_rational_castVec (t : DynkinType) (ht : t.Valid)
    (i : Fin t.rank) (v : Fin t.rank → ℤ) :
    (t.rationalRootSystem ht).reflection (t.simpleSupportEquiv ht i : Fin t.numRoots)
        (castVec v) = castVec (reflectVec t i v) := by
  ext m
  rw [RootPairing.reflection_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    coroot'_rational_simpleSupportEquiv, t.coe_simpleSupportEquiv ht,
    t.root_rationalRootSystem ht, t.root_simpleIndex ht]
  simp [castVec, reflectVec]
private lemma single_mem_dominantChamber (t : DynkinType) (ht : t.Valid) (k₀ : Fin t.rank) :
    castVec (Pi.single k₀ 1) ∈
      RootPairing.dominantChamber (t.rationalRootSystem ht) (t.rationalBase ht) := by
  rw [RootPairing.mem_dominantChamber]; intro j hj
  let i := (t.simpleSupportEquiv ht).symm ⟨j, hj⟩
  rw [show j = (t.simpleSupportEquiv ht i : Fin t.numRoots) by simp [i],
    coroot'_rational_simpleSupportEquiv]
  simp only [castVec, Pi.single_apply]; split_ifs <;> norm_num
private lemma mem_wallIndices_single_iff (t : DynkinType) (ht : t.Valid) (k₀ : Fin t.rank)
    (j : (t.rationalBase ht).support) :
    j ∈ (t.rationalRootSystem ht).wallIndices (t.rationalBase ht) (castVec (Pi.single k₀ 1)) ↔
      (t.simpleSupportEquiv ht).symm j ≠ k₀ := by
  rw [RootPairing.mem_wallIndices,
    show (j : Fin t.numRoots) =
      (t.simpleSupportEquiv ht ((t.simpleSupportEquiv ht).symm j) : Fin t.numRoots) by simp,
    coroot'_rational_simpleSupportEquiv]
  simp only [castVec, Pi.single_apply]; split_ifs <;> simp_all

private lemma poincarePolynomial_eq_quotient_mul_single
    (t t' : DynkinType) (ht : t.Valid) (ht' : t'.Valid)
    [Finite (t.rationalRootSystem ht).weylGroup] [Finite (t'.rationalRootSystem ht').weylGroup]
    (k₀ : Fin t.rank) (e : Fin t'.rank ≃ {j : Fin t.rank // j ≠ k₀})
    (hcart : ∀ a b : Fin t'.rank, t'.cartanMatrix a b = t.cartanMatrix (e a).1 (e b).1) :
    TauCeti.poincarePolynomial
        (TauCeti.weylCoxeterSystem (t.rationalRootSystem ht) (t.rationalBase ht)) =
      quotientPoincarePoly
          (TauCeti.weylCoxeterSystem (t.rationalRootSystem ht) (t.rationalBase ht))
          ((t.rationalRootSystem ht).wallIndices (t.rationalBase ht)
            (castVec (Pi.single k₀ 1))) *
        TauCeti.poincarePolynomial
          (TauCeti.weylCoxeterSystem (t'.rationalRootSystem ht') (t'.rationalBase ht')) := by
  let P := t.rationalRootSystem ht; let b := t.rationalBase ht
  let J := P.wallIndices b (castVec (Pi.single k₀ 1))
  let eWall : {j : Fin t.rank // j ≠ k₀} ≃ J :=
    { toFun := fun j ↦ ⟨t.simpleSupportEquiv ht j.1,
        (mem_wallIndices_single_iff t ht k₀ _).mpr (by simpa using j.2)⟩
      invFun := fun j ↦ ⟨(t.simpleSupportEquiv ht).symm j.1,
        (mem_wallIndices_single_iff t ht k₀ j.1).mp j.2⟩
      left_inv := fun j ↦ by ext1; simp
      right_inv := fun j ↦ by ext1; simp }
  let e' : (t'.rationalBase ht').support ≃ J :=
    (t'.simpleSupportEquiv ht').symm.trans (e.trans eWall)
  refine poincarePolynomial_eq_quotient_mul_of_equiv (TauCeti.weylCoxeterSystem P b) J
    (TauCeti.weylCoxeterSystem (t'.rationalRootSystem ht') (t'.rationalBase ht')) e' fun a b' ↦ ?_
  rw [coxeterMatrixOfBase_rational t ht, coxeterMatrixOfBase_rational t' ht',
    CoxeterMatrix.reindex_apply, CoxeterMatrix.reindex_apply, coxeterMatrix_apply,
    coxeterMatrix_apply,
    hcart ((t'.simpleSupportEquiv ht').symm a) ((t'.simpleSupportEquiv ht').symm b'),
    hcart ((t'.simpleSupportEquiv ht').symm b') ((t'.simpleSupportEquiv ht').symm a)]
  simp only [e', eWall, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

private lemma quotientPoincarePoly_of_orbitTable
    (t : DynkinType) (ht : t.Valid) [Finite (t.rationalRootSystem ht).weylGroup]
    (k₀ : Fin t.rank) {α : Type*} [Fintype α]
    (vec : α → (Fin t.rank → ℤ)) (depth : α → ℕ) (a₀ : α)
    (ha₀_vec : vec a₀ = Pi.single k₀ 1) (ha₀_depth : depth a₀ = 0)
    (hzero : ∀ a, depth a = 0 → a = a₀) (hinj : Function.Injective vec)
    (hstep : ∀ a, depth a = 0 ∨ ∃ (b : α) (i : Fin t.rank),
      depth a = depth b + 1 ∧ 0 < vec b i ∧ vec a = reflectVec t i (vec b))
    (hclosed : ∀ (a : α) (i : Fin t.rank), ∃ a' : α, vec a' = reflectVec t i (vec a)) :
    quotientPoincarePoly
        (TauCeti.weylCoxeterSystem (t.rationalRootSystem ht) (t.rationalBase ht))
        ((t.rationalRootSystem ht).wallIndices (t.rationalBase ht) (castVec (Pi.single k₀ 1))) =
      ∑ a : α, Polynomial.X ^ depth a := by
  classical
  let P := t.rationalRootSystem ht; let b := t.rationalBase ht
  let cs := TauCeti.weylCoxeterSystem P b; let lam := castVec (Pi.single k₀ 1)
  let J := P.wallIndices b lam
  have hlam : lam ∈ RootPairing.dominantChamber P b := single_mem_dominantChamber t ht k₀
  have hbuild : ∀ d : ℕ, ∀ a : α, depth a = d →
      ∃ u : P.weylGroup, cs.IsMinimalCosetRep J u ∧
        u • lam = castVec (vec a) ∧ cs.length u = depth a := fun d ↦ by
    induction d with
    | zero =>
      intro a ha; obtain rfl := hzero a ha
      exact ⟨1, cs.isMinimalCosetRep_one J, by simp [ha₀_vec, lam], by simp [ha₀_depth]⟩
    | succ d ih =>
      intro a ha; rcases hstep a with h0 | ⟨a', i, hdep, hpos, hvec⟩
      · omega
      · obtain ⟨u, hu, hu_smul, hu_len⟩ := ih a' (by omega)
        have hpos_cor : 0 < P.coroot' (t.simpleSupportEquiv ht i : Fin t.numRoots) (u • lam) := by
          rw [hu_smul, coroot'_rational_simpleSupportEquiv]; exact Int.cast_pos.mpr hpos
        have hcov := cs.minimalCosetRepCovBy_iff.mp
          (TauCeti.minimalCosetRepCovBy_simple_mul_of_coroot'_pos hlam hu hpos_cor)
        exact ⟨cs.simple (t.simpleSupportEquiv ht i) * u, hcov.2.1,
          by rw [TauCeti.simple_mul_smul_eq_reflection, hu_smul, reflection_rational_castVec,
            ← hvec], by rw [← hcov.2.2.2, hu_len, ← hdep]⟩
  have horbit : ∀ w : P.weylGroup, ∃ a : α, w • lam = castVec (vec a) := fun w ↦ by
    induction w using cs.simple_induction_left with
    | one => exact ⟨a₀, by simp [ha₀_vec, lam]⟩
    | mul_simple_left w j ih =>
      obtain ⟨a, ha⟩ := ih; obtain ⟨a', ha'⟩ := hclosed a ((t.simpleSupportEquiv ht).symm j)
      exact ⟨a', by rw [TauCeti.simple_mul_smul_eq_reflection, ha, show (j : Fin t.numRoots) =
        (t.simpleSupportEquiv ht ((t.simpleSupportEquiv ht).symm j) : Fin t.numRoots) by simp,
        reflection_rational_castVec, ← ha']⟩
  have hcast_inj : Function.Injective (castVec (r := t.rank)) := fun _ _ h ↦
    funext fun m ↦ Int.cast_injective (congrFun h m)
  let f : α → {u : P.weylGroup // cs.IsMinimalCosetRep J u} :=
    fun a ↦ ⟨(hbuild (depth a) a rfl).choose, (hbuild (depth a) a rfl).choose_spec.1⟩
  have hinj_e : Function.Injective f := fun a₁ a₂ heq ↦ by
    have hs₁ : (f a₁).1 • lam = castVec (vec a₁) := (hbuild (depth a₁) a₁ rfl).choose_spec.2.1
    rw [heq] at hs₁
    exact hinj (hcast_inj (hs₁.symm.trans (hbuild (depth a₂) a₂ rfl).choose_spec.2.1))
  have hsurj_e : Function.Surjective f := fun ⟨u, hu⟩ ↦ by
    obtain ⟨a, ha⟩ := horbit u; have hspec := (hbuild (depth a) a rfl).choose_spec
    exact ⟨a, Subtype.ext (TauCeti.eq_of_isMinimalCosetRep_of_smul_eq hlam hspec.1 hu
      (hspec.2.1.trans ha.symm))⟩
  let _ := Fintype.ofFinite {u : P.weylGroup // cs.IsMinimalCosetRep J u}
  rw [quotientPoincarePoly_eq_sum]
  exact (Fintype.sum_equiv (Equiv.ofBijective f ⟨hinj_e, hsurj_e⟩)
    (fun a ↦ (Polynomial.X : Polynomial ℤ) ^ depth a)
    (fun w ↦ (Polynomial.X : Polynomial ℤ) ^ cs.length w.1) fun a ↦ by
      change _ = Polynomial.X ^ cs.length (hbuild (depth a) a rfl).choose
      rw [(hbuild (depth a) a rfl).choose_spec.2.2]).symm

private def natListAdd : List ℕ → List ℕ → List ℕ
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x + y) :: natListAdd xs ys
private def natListXPow : ℕ → List ℕ | 0 => [1] | n + 1 => 0 :: natListXPow n
private def natListMul : List ℕ → List ℕ → List ℕ
  | [], _ => [] | x :: xs, ys => natListAdd (ys.map (x * ·)) (0 :: natListMul xs ys)
private noncomputable def natListToPoly : List ℕ → Polynomial ℤ
  | [] => 0 | a :: l => Polynomial.C (a : ℤ) + Polynomial.X * natListToPoly l
private lemma natListToPoly_add :
    ∀ xs ys : List ℕ, natListToPoly (natListAdd xs ys) = natListToPoly xs + natListToPoly ys
  | [], ys => by cases ys <;> simp [natListAdd, natListToPoly]
  | _ :: _, [] => by simp [natListAdd, natListToPoly]
  | _ :: xs, _ :: ys => by simp [natListAdd, natListToPoly, natListToPoly_add xs ys]; ring
private lemma natListToPoly_map_mul (x : ℕ) :
    ∀ ys : List ℕ, natListToPoly (ys.map (x * ·)) = Polynomial.C (x : ℤ) * natListToPoly ys
  | [] => by simp [natListToPoly]
  | _ :: ys => by simp [natListToPoly, natListToPoly_map_mul x ys]; ring
private lemma natListToPoly_mul :
    ∀ xs ys : List ℕ, natListToPoly (natListMul xs ys) = natListToPoly xs * natListToPoly ys
  | [], _ => by simp [natListMul, natListToPoly]
  | _ :: xs, ys => by
    simp [natListMul, natListToPoly_add, natListToPoly_map_mul, natListToPoly,
      natListToPoly_mul xs ys]; ring
private lemma natListToPoly_xPow :
    ∀ n : ℕ, natListToPoly (natListXPow n) = (Polynomial.X : Polynomial ℤ) ^ n
  | 0 => by simp [natListXPow, natListToPoly]
  | n + 1 => by simp [natListXPow, natListToPoly, natListToPoly_xPow n, pow_succ']
private lemma natListToPoly_replicate :
    ∀ n : ℕ, natListToPoly (List.replicate n 1) = QAnalogue.polyQInt ℤ n
  | 0 => by simp [natListToPoly]
  | n + 1 => by rw [List.replicate_succ, natListToPoly, natListToPoly_replicate n,
      QAnalogue.polyQInt_def, QAnalogue.polyQInt_def, QAnalogue.qInt_succ']; simp
private lemma natListToPoly_sum {N : ℕ} (d : Fin N → ℕ) :
    natListToPoly ((List.finRange N).foldr (fun a acc ↦ natListAdd (natListXPow (d a)) acc) []) =
      ∑ a : Fin N, (Polynomial.X : Polynomial ℤ) ^ d a := by
  rw [Fin.sum_univ_def]; generalize List.finRange N = l; induction l with
  | nil => simp [natListToPoly] | cons _ _ ih => simp [natListToPoly_add, natListToPoly_xPow, ih]
private lemma natListToPoly_prodQInt : ∀ es : List ℕ,
    natListToPoly (es.foldr (fun e acc ↦ natListMul (List.replicate e 1) acc) [1]) =
      ∏ i : Fin es.length, QAnalogue.polyQInt ℤ (es.getD i.1 0)
  | [] => by simp [natListToPoly]
  | _ :: es => by rw [List.length_cons, Fin.prod_univ_succ]; simp [natListToPoly_mul,
      natListToPoly_replicate, natListToPoly_prodQInt es]
private lemma prod_polyQInt_list_congr {r : ℕ} (es : List ℕ) (hlen : es.length = r)
    (f : Fin r → ℕ) (hf : ∀ i : Fin r, f i = es.getD i.1 0) :
    ∏ i : Fin r, QAnalogue.polyQInt ℤ (f i) =
      ∏ i : Fin es.length, QAnalogue.polyQInt ℤ (es.getD i.1 0) := by
  subst hlen; exact Finset.prod_congr rfl fun i _ ↦ congrArg (QAnalogue.polyQInt ℤ) (hf i)
private def vecLexFrom {r : ℕ} (u v : Fin r → ℤ) (k : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 => if h : k < r then
      if u ⟨k, h⟩ = v ⟨k, h⟩ then vecLexFrom u v (k + 1) fuel else decide (u ⟨k, h⟩ < v ⟨k, h⟩)
    else false
private lemma vecLexFrom_irrefl {r : ℕ} (u : Fin r → ℤ) (k : ℕ) :
    ∀ fuel : ℕ, vecLexFrom u u k fuel = false
  | 0 => rfl
  | fuel + 1 => by dsimp only [vecLexFrom]; split_ifs <;>
      [exact vecLexFrom_irrefl u (k + 1) fuel; exact absurd rfl ‹_›; rfl]
private lemma vecLexFrom_trans {r : ℕ} {u v w : Fin r → ℤ} {k : ℕ} : ∀ {fuel : ℕ},
    vecLexFrom u v k fuel = true → vecLexFrom v w k fuel = true → vecLexFrom u w k fuel = true
  | 0, h1, _ => by cases h1
  | fuel + 1, h1, h2 => by
    by_cases hk : k < r
    · simp only [vecLexFrom, hk, ↓reduceDIte] at h1 h2 ⊢
      by_cases huv : u ⟨k, hk⟩ = v ⟨k, hk⟩ <;> by_cases hvw : v ⟨k, hk⟩ = w ⟨k, hk⟩ <;>
        simp_all only [↓reduceIte, decide_eq_true_eq]
      · exact vecLexFrom_trans h1 h2
      · simp only [show u ⟨k, hk⟩ ≠ w ⟨k, hk⟩ by omega, ↓reduceIte, decide_eq_true_eq]; omega
    · simp [vecLexFrom, hk] at h1
private lemma eq_of_not_vecLexFrom {r : ℕ} {u v : Fin r → ℤ} {k : ℕ} : ∀ {fuel : ℕ},
    r ≤ k + fuel → vecLexFrom u v k fuel = false → vecLexFrom v u k fuel = false →
    ∀ i : Fin r, k ≤ i.1 → u i = v i
  | 0, hfuel, _, _, i, _ => by have := i.isLt; omega
  | fuel + 1, hfuel, h1, h2, i, _ => by
    by_cases hk : k < r
    · simp only [vecLexFrom, hk, ↓reduceDIte] at h1 h2
      by_cases huv : u ⟨k, hk⟩ = v ⟨k, hk⟩
      · simp only [huv, ↓reduceIte] at h1; simp only [huv.symm, ↓reduceIte] at h2
        if hik : i.1 = k then exact (Fin.ext hik : i = ⟨k, hk⟩) ▸ huv
        else exact eq_of_not_vecLexFrom (by omega) h1 h2 i (by omega)
      · simp only [huv, ↓reduceIte, decide_eq_false_iff_not, not_lt] at h1
        simp only [Ne.symm huv, ↓reduceIte, decide_eq_false_iff_not, not_lt] at h2
        exact absurd (le_antisymm h2 h1) huv
    · have := i.isLt; omega
private lemma inj_of_sorted_vecLex {r N : ℕ} (vec : Fin N → (Fin r → ℤ))
    (hsort : ∀ m : Fin (N - 1),
      vecLexFrom (vec ⟨m.1, by omega⟩) (vec ⟨m.1 + 1, by omega⟩) 0 r = true) :
    Function.Injective vec := by
  have hmono : ∀ d a b : ℕ, (ha : a < N) → (hb : b < N) → a + 1 + d = b →
      vecLexFrom (vec ⟨a, ha⟩) (vec ⟨b, hb⟩) 0 r = true := fun d ↦ by
    induction d with
    | zero => intro _ _ _ _ h; subst h; exact hsort ⟨_, by omega⟩
    | succ d' ih =>
      intro a b ha hb h; exact vecLexFrom_trans (ih a (a + 1 + d') ha (by omega) rfl)
        (by simpa [show a + 1 + d' + 1 = b by omega] using hsort ⟨a + 1 + d', by omega⟩)
  intro a b heq; rcases lt_trichotomy a b with hlt | rfl | hgt
  · have := hmono (b.1 - a.1 - 1) a.1 b.1 a.isLt b.isLt (by omega)
    rw [Fin.eta, Fin.eta, heq, vecLexFrom_irrefl] at this; cases this
  · rfl
  · have := hmono (a.1 - b.1 - 1) b.1 a.1 b.isLt a.isLt (by omega)
    rw [Fin.eta, Fin.eta, heq, vecLexFrom_irrefl] at this; cases this
private def bsearchLoop {r N : ℕ} (vec : Fin N → (Fin r → ℤ)) (x : Fin r → ℤ)
    (lo hi : ℕ) : ℕ → Option (Fin N)
  | 0 => none
  | fuel + 1 => if _ : lo < hi then let mid := (lo + hi) / 2
      if hm : mid < N then let a : Fin N := ⟨mid, hm⟩; let y := vec a
        if vecLexFrom x y 0 r then bsearchLoop vec x lo mid fuel
        else if vecLexFrom y x 0 r then bsearchLoop vec x (mid + 1) hi fuel else some a
      else none else none
private lemma bsearchLoop_sound {r N : ℕ} (vec : Fin N → (Fin r → ℤ)) (x : Fin r → ℤ) :
    ∀ {lo hi fuel : ℕ} {a : Fin N}, bsearchLoop vec x lo hi fuel = some a → vec a = x
  | _, _, 0, _, hs => by simp [bsearchLoop] at hs
  | _, _, fuel + 1, _, hs => by
    dsimp only [bsearchLoop] at hs; split_ifs at hs with hlt hm h1 h2
    · exact bsearchLoop_sound vec x hs
    · exact bsearchLoop_sound vec x hs
    · obtain rfl := Option.some.inj hs
      exact funext fun i ↦ (eq_of_not_vecLexFrom (by simp)
        (Bool.eq_false_iff.mpr h1) (Bool.eq_false_iff.mpr h2) i (Nat.zero_le _)).symm
private lemma poincare_exceptional (t t' : DynkinType) (ht : t.Valid) (ht' : t'.Valid)
    [Finite (t.rationalRootSystem ht).weylGroup] [Finite (t'.rationalRootSystem ht').weylGroup]
    {r r' N : ℕ} (hr : t.rank = r) (hr' : t'.rank = r') (k0 : Fin r) (a0 : Fin N)
    (mat : Fin r → Fin r → ℤ)
    (hmat : ∀ i j, t.cartanMatrix (Fin.cast hr.symm i) (Fin.cast hr.symm j) = mat i j)
    (perm : Fin r' → Fin r) (inv : Fin r → Fin r') (hleft : ∀ i, inv (perm i) = i)
    (hperm_ne : ∀ i, perm i ≠ k0) (hright : ∀ j, j ≠ k0 → perm (inv j) = j)
    (hcart : ∀ a b, t'.cartanMatrix (Fin.cast hr'.symm a) (Fin.cast hr'.symm b) =
      mat (perm a) (perm b))
    (hpar : TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem (t'.rationalRootSystem ht')
        (t'.rationalBase ht')) = ∏ i : Fin t'.rank, QAnalogue.polyQInt ℤ (t'.exponent i + 1))
    (vec : Fin N → (Fin r → ℤ)) (tbl : Fin N → ℕ × Fin N × Fin r)
    (ha0_vec : vec a0 = Pi.single k0 1) (ha0_dep : (tbl a0).1 = 0)
    (hzero : ∀ m, (tbl m).1 = 0 → m = a0) (hsort : ∀ m : Fin (N - 1),
      vecLexFrom (vec ⟨m.1, by omega⟩) (vec ⟨m.1 + 1, by omega⟩) 0 r = true)
    (hstep : ∀ m, (tbl m).1 = 0 ∨ let (d, p, i) := tbl m
      d = (tbl p).1 + 1 ∧ 0 < vec p i ∧ vec m = fun q ↦ vec p q - vec p i * mat i q)
    (hclosed : ∀ m i, (bsearchLoop vec (fun q ↦ vec m q - vec m i * mat i q) 0 N N).isSome = true)
    (es es' : List ℕ) (hes_len : es.length = r) (hes'_len : es'.length = r')
    (hes : ∀ i, t.exponent (Fin.cast hr.symm i) + 1 = es.getD i.1 0)
    (hes' : ∀ i, t'.exponent (Fin.cast hr'.symm i) + 1 = es'.getD i.1 0)
    (hpoly : natListMul ((List.finRange N).foldr (fun a acc ↦ natListAdd (natListXPow (tbl a).1)
        acc) []) (es'.foldr (fun e acc ↦ natListMul (List.replicate e 1) acc) [1]) =
      es.foldr (fun e acc ↦ natListMul (List.replicate e 1) acc) [1]) :
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem (t.rationalRootSystem ht)
        (t.rationalBase ht)) = ∏ i : Fin t.rank, QAnalogue.polyQInt ℤ (t.exponent i + 1) := by
  subst hr; subst hr'; let P := t.rationalRootSystem ht; let b := t.rationalBase ht
  let e : Fin t'.rank ≃ {j : Fin t.rank // j ≠ k0} := ⟨fun i ↦ ⟨perm i, hperm_ne i⟩,
    fun j ↦ inv j.1, hleft, fun j ↦ Subtype.ext (hright j.1 j.2)⟩
  have href : ∀ i v, reflectVec t i v = fun q ↦ v q - v i * mat i q := fun i v ↦ funext fun q ↦
    congrArg (fun x ↦ v q - v i * x) (show t.cartanMatrix i q = mat i q by simpa using hmat i q)
  rw [poincarePolynomial_eq_quotient_mul_single t t' ht ht' k0 e (fun a b' ↦
    (show t'.cartanMatrix a b' = mat (perm a) (perm b') by simpa using hcart a b').trans
      (show t.cartanMatrix (perm a) (perm b') = mat (perm a) (perm b') by
        simpa [e] using hmat (perm a) (perm b')).symm), hpar,
    quotientPoincarePoly_of_orbitTable t ht k0 vec (fun m ↦ (tbl m).1) a0 ha0_vec ha0_dep hzero
      (inj_of_sorted_vecLex vec hsort) (fun m ↦ (hstep m).elim Or.inl fun h ↦
        Or.inr ⟨(tbl m).2.1, (tbl m).2.2, h.1, h.2.1, (href _ _).symm ▸ h.2.2⟩)
      (fun m i ↦ let ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hclosed m i)
        ⟨a, (bsearchLoop_sound vec _ ha).trans (href i (vec m)).symm⟩),
    prod_polyQInt_list_congr es' hes'_len _ (fun i ↦ by simpa using hes' i),
    prod_polyQInt_list_congr es hes_len _ (fun i ↦ by simpa using hes i),
    ← natListToPoly_sum, ← natListToPoly_prodQInt es', ← natListToPoly_prodQInt es,
    ← natListToPoly_mul, hpoly]
end OrbitQuotient
/-! ## Type D -/
section TypeD
private def d4Vec : Fin 8 → (Fin 4 → ℤ) := ![
  ![-1,0,0,0], ![-1,1,0,0], ![0,-1,1,1], ![0,0,-1,1],
  ![0,0,1,-1], ![0,1,-1,-1], ![1,-1,0,0], ![1,0,0,0]]
private def d4Meta : Fin 8 → ℕ × Fin 8 × Fin 4 :=
  ![(6,6,0),(1,7,0),(2,1,1),(3,2,2),(3,2,3),(4,3,3),(5,5,1),(0,7,0)]
private lemma poincare_D4 (ht : (DynkinType.D 4).Valid)
    [Finite ((DynkinType.D 4).rationalRootSystem ht).weylGroup] :
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem ((DynkinType.D 4).rationalRootSystem ht)
        ((DynkinType.D 4).rationalBase ht)) =
      ∏ i : Fin (DynkinType.D 4).rank, QAnalogue.polyQInt ℤ ((DynkinType.D 4).exponent i + 1) := by
  have htA : (DynkinType.A 3).Valid := by decide
  let _ := ((DynkinType.A 3).rationalRootSystem htA).finite_weylGroup_of_base
    ((DynkinType.A 3).rationalBase htA)
  exact poincare_exceptional (DynkinType.D 4) (DynkinType.A 3) ht htA (rank_D 4) (rank_A 3) 0 7
    (CartanMatrix.D 4) (fun _ _ ↦ by simp only [cartanMatrix_D]; rfl) ![2, 1, 3] ![0, 1, 0, 2]
    (by decide) (by decide) (by decide)
    (fun a b ↦ by simp only [cartanMatrix_A]; fin_cases a <;> fin_cases b <;> decide)
    (poincare_A 3 htA) d4Vec d4Meta (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) [2, 4, 6, 4] [2, 3, 4] rfl rfl (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide) (by decide)
private def dOrbitPosVec (n : ℕ) (k i : Fin n) : ℤ :=
  if k.1 = 0 then if i.1 = 0 then 1 else 0
  else if k.1 < n - 2 then if i.1 = k.1 then 1 else if i.1 + 1 = k.1 then -1 else 0
  else if k.1 = n - 2 then
    if i.1 = n - 3 then -1 else if i.1 = n - 2 ∨ i.1 = n - 1 then 1 else 0
  else if i.1 = n - 2 then -1 else if i.1 = n - 1 then 1 else 0
private def dOrbitVec (n : ℕ) : Fin n × Bool → (Fin n → ℤ)
  | (k, false) => dOrbitPosVec n k | (k, true) => -dOrbitPosVec n k
private def dOrbitDepth (n : ℕ) : Fin n × Bool → ℕ
  | (k, false) => k.1 | (k, true) => 2 * n - 2 - k.1
private lemma dOrbitVec_injective (m : ℕ) : Function.Injective (dOrbitVec (m + 4)) := by
  rintro ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ h; have hlast := congrFun h ⟨m + 3, by omega⟩
  have hpos_val : ∀ k : Fin (m + 4), dOrbitPosVec (m + 4) k ⟨m + 3, by omega⟩ =
      if m + 2 ≤ k.1 then 1 else 0 := fun k ↦ by
    have := k.isLt; simp only [dOrbitPosVec]; split_ifs <;> first | (exfalso; omega) | rfl
  have hge : ∀ k : Fin (m + 4), m + 2 ≤ k.1 →
      dOrbitPosVec (m + 4) k ⟨m + 2, by omega⟩ = if k.1 = m + 2 then 1 else -1 := fun k _ ↦ by
    have := k.isLt; simp only [dOrbitPosVec]; split_ifs <;> first | (exfalso; omega) | rfl
  have hself : ∀ (k : Fin (m + 4)), k.1 < m + 2 → ∀ j : Fin (m + 4), dOrbitPosVec (m + 4) k j =
      if j = k then 1 else if j.1 + 1 = k.1 then -1 else 0 := fun _ _ _ ↦ by
    simp only [dOrbitPosVec, Fin.ext_iff]; split_ifs <;> first | (exfalso; omega) | rfl
  by_cases hk1 : m + 2 ≤ k₁.1 <;> by_cases hk2 : m + 2 ≤ k₂.1
  · have hs : s₁ = s₂ := by cases s₁ <;> cases s₂ <;> simp only [dOrbitVec, Pi.neg_apply, hpos_val,
      hk1, hk2, ↓reduceIte] at hlast <;> first | rfl | omega
    subst hs; have hm2 := congrFun h ⟨m + 2, by omega⟩
    by_cases h1' : k₁.1 = m + 2 <;> by_cases h2' : k₂.1 = m + 2 <;> cases s₁ <;>
      simp only [dOrbitVec, Pi.neg_apply, hge _ hk1, hge _ hk2, h1', h2', ↓reduceIte] at hm2 <;>
      first | (exfalso; omega) |
        exact congrArg (·, _) (Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega))
  · cases s₁ <;> cases s₂ <;> simp [dOrbitVec, hpos_val, hk1, hk2] at hlast
  · cases s₁ <;> cases s₂ <;> simp [dOrbitVec, hpos_val, hk1, hk2] at hlast
  · have hklt : ∀ a b : Fin (m + 4), a.1 < m + 2 → b.1 < m + 2 → a < b → ∀ sa sb,
        dOrbitVec (m + 4) (a, sa) b ≠ dOrbitVec (m + 4) (b, sb) b := fun a b ha hb hab sa sb ↦ by
      have he1 := hself a ha b; have he2 := hself b hb b; have : a.1 < b.1 := hab
      simp only [hab.ne', show ¬(b.1 + 1 = a.1) by omega, ↓reduceIte] at he1 he2
      cases sa <;> cases sb <;> simp [dOrbitVec, he1, he2]
    have hkk : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact absurd (congrFun h k₂) (hklt k₁ k₂ (by omega) (by omega) hlt s₁ s₂)
      · rfl
      · exact absurd (congrFun h k₁).symm (hklt k₂ k₁ (by omega) (by omega) hgt s₂ s₁)
    subst hkk; have hk1' := congrFun h k₁; have he1 := hself k₁ (by omega) k₁
    simp only [↓reduceIte] at he1; cases s₁ <;> cases s₂ <;> simp [dOrbitVec, he1] at hk1' ⊢
private lemma reflectVec_D_eq_self (m : ℕ) (i : Fin (m + 4)) (v : Fin (m + 4) → ℤ)
    (hv : v i = 0) : reflectVec (DynkinType.D (m + 4)) i v = v := by ext j; simp [reflectVec, hv]
private lemma cartanMatrix_D_of_lt (m : ℕ) {i : Fin (m + 4)} (hi : i.1 < m + 1) (j : Fin (m + 4)) :
    (DynkinType.D (m + 4)).cartanMatrix i j = if j.1 = i.1 then 2
      else if j.1 = i.1 + 1 ∨ j.1 + 1 = i.1 then -1 else 0 := by
  simp only [cartanMatrix_D, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]; split_ifs <;> omega
private lemma cartanMatrix_D_m1 (m : ℕ) {i : Fin (m + 4)} (hi : i.1 = m + 1) (j : Fin (m + 4)) :
    (DynkinType.D (m + 4)).cartanMatrix i j = if j.1 = m + 1 then 2
      else if j.1 = m ∨ j.1 = m + 2 ∨ j.1 = m + 3 then -1 else 0 := by
  simp only [cartanMatrix_D, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]; split_ifs <;> omega
private lemma cartanMatrix_D_m2 (m : ℕ) {i : Fin (m + 4)} (hi : i.1 = m + 2) (j : Fin (m + 4)) :
    (DynkinType.D (m + 4)).cartanMatrix i j =
      if j.1 = m + 2 then 2 else if j.1 = m + 1 then -1 else 0 := by
  simp only [cartanMatrix_D, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]; split_ifs <;> omega
private lemma cartanMatrix_D_m3 (m : ℕ) {i : Fin (m + 4)} (hi : i.1 = m + 3) (j : Fin (m + 4)) :
    (DynkinType.D (m + 4)).cartanMatrix i j =
      if j.1 = m + 3 then 2 else if j.1 = m + 1 then -1 else 0 := by
  simp only [cartanMatrix_D, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]; split_ifs <;> omega
private lemma cartanMatrix_D_succ (m : ℕ) (a b : Fin (m + 4)) :
    (DynkinType.D (m + 4)).cartanMatrix a b =
      (DynkinType.D (m + 5)).cartanMatrix a.succ b.succ := by
  simp only [cartanMatrix_D, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Fin.val_succ]
  have := a.isLt; have := b.isLt; split_ifs <;> omega
private lemma dOrbitPosVec_lt (m : ℕ) {k : Fin (m + 4)} (hk : k.1 < m + 2) (j : Fin (m + 4)) :
    dOrbitPosVec (m + 4) k j = if j.1 = k.1 then 1 else if j.1 + 1 = k.1 then -1 else 0 := by
  simp only [dOrbitPosVec]; split_ifs <;> omega
private lemma dOrbitPosVec_ge (m : ℕ) {k : Fin (m + 4)} (hk : m + 2 ≤ k.1) (j : Fin (m + 4)) :
    dOrbitPosVec (m + 4) k j = if k.1 = m + 2 then
      if j.1 = m + 1 then -1 else if j.1 = m + 2 ∨ j.1 = m + 3 then 1 else 0
    else if j.1 = m + 2 then -1 else if j.1 = m + 3 then 1 else 0 := by
  have := k.isLt; simp only [dOrbitPosVec]; split_ifs <;> omega
private lemma dOrbitPosVec_self (n : ℕ) (hn : 4 ≤ n) (k : Fin n) : dOrbitPosVec n k k = 1 := by
  have := k.isLt; simp only [dOrbitPosVec]; split_ifs <;> omega
private lemma dOrbitPosVec_pred_self (n : ℕ) (hn : 4 ≤ n) (k : Fin n) (hk : k.1 + 1 < n) :
    dOrbitPosVec n ⟨k.1 + 1, hk⟩ k = -1 := by simp only [dOrbitPosVec]; split_ifs <;> omega
private lemma dOrbitVec_zero_false (n : ℕ) (hn : 4 ≤ n) :
    dOrbitVec n (⟨0, by omega⟩, false) = Pi.single ⟨0, by omega⟩ 1 :=
  funext fun _ ↦ by simp only [dOrbitVec, dOrbitPosVec, Pi.single_apply, Fin.ext_iff, ↓reduceIte]
private def dReflectNext (m : ℕ) (i k : Fin (m + 4)) : Fin (m + 4) × Bool :=
  if k.1 < m + 2 then
    if i.1 + 1 = k.1 then (⟨k.1 - 1, by have := k.isLt; omega⟩, false)
    else if i.1 = k.1 then (⟨min (k.1 + 1) (m + 3), by omega⟩, false) else (k, false)
  else if k.1 = m + 2 then
    if i.1 = m + 1 then (⟨m + 1, by omega⟩, false)
    else if i.1 = m + 2 then (⟨m + 3, by omega⟩, false)
    else if i.1 = m + 3 then (⟨m + 3, by omega⟩, true) else (k, false)
  else if i.1 = m + 2 then (⟨m + 2, by omega⟩, false)
    else if i.1 = m + 3 then (⟨m + 2, by omega⟩, true) else (k, false)
private lemma reflectVec_D_pos_lt (m : ℕ) (i k : Fin (m + 4)) (hk : k.1 < m + 2) :
    reflectVec (DynkinType.D (m + 4)) i (dOrbitPosVec (m + 4) k) =
      dOrbitVec (m + 4) (dReflectNext m i k) := by
  by_cases hi_prev : i.1 + 1 = k.1
  · refine funext fun j ↦ ?_
    have hvi : dOrbitPosVec (m + 4) k i = -1 := by
      rw [dOrbitPosVec_lt m hk]; simp [hi_prev, show i.1 ≠ k.1 by omega]
    rw [show dReflectNext m i k = (⟨k.1 - 1, by omega⟩, false) by simp [dReflectNext, hk, hi_prev]]
    dsimp only [dOrbitVec, reflectVec]; rw [dOrbitPosVec_lt m hk j,
      dOrbitPosVec_lt m (by simp; omega) j, hvi, cartanMatrix_D_of_lt m (by omega) j]
    by_cases h1 : j.1 = i.1 <;> by_cases h2 : j.1 = k.1 <;>
      by_cases h3 : j.1 + 1 = i.1 <;> simp_all <;> omega
  · by_cases hi_cur : i.1 = k.1
    · refine funext fun j ↦ ?_
      have hnext : dReflectNext m i k = (⟨k.1 + 1, by omega⟩, false) := by
        simp only [dReflectNext, hk, hi_cur, ↓reduceIte]
        split_ifs <;> first | (exfalso; omega) | exact Prod.ext (Fin.ext (by simp; omega)) rfl
      have hvi : dOrbitPosVec (m + 4) k i = 1 := by rw [dOrbitPosVec_lt m hk]; simp [hi_cur]
      rw [hnext]; dsimp only [dOrbitVec, reflectVec]
      by_cases hktop : k.1 = m + 1
      · rw [dOrbitPosVec_lt m hk j, dOrbitPosVec_ge m (by simp; omega) j, hvi,
          cartanMatrix_D_m1 m (by omega) j]
        simp only [hktop]; by_cases hm : j.1 = m <;> by_cases hm1 : j.1 = m + 1 <;>
          by_cases hm2 : j.1 = m + 2 <;> by_cases hm3 : j.1 = m + 3 <;> simp_all
      · rw [dOrbitPosVec_lt m hk j, dOrbitPosVec_lt m (by simp; omega) j, hvi,
          cartanMatrix_D_of_lt m (by omega) j]
        simp only [hi_cur]; by_cases h1 : j.1 = k.1 <;> by_cases h2 : j.1 = k.1 + 1 <;>
          by_cases h3 : j.1 + 1 = k.1 <;> simp_all; omega
    · rw [reflectVec_D_eq_self m i _ (by rw [dOrbitPosVec_lt m hk]; simp [hi_cur, hi_prev])]
      simp [dReflectNext, hk, hi_prev, hi_cur, dOrbitVec]
private lemma reflectVec_D_pos_ge (m : ℕ) (i k : Fin (m + 4)) (hk : m + 2 ≤ k.1) :
    reflectVec (DynkinType.D (m + 4)) i (dOrbitPosVec (m + 4) k) =
      dOrbitVec (m + 4) (dReflectNext m i k) := by
  rcases (by have := k.isLt; omega : k.1 = m + 2 ∨ k.1 = m + 3) with hk2 | hk3
  · have hvi : ∀ a, dOrbitPosVec (m + 4) k a = if a.1 = m + 1 then -1
        else if a.1 = m + 2 ∨ a.1 = m + 3 then 1 else 0 := fun a ↦ by
      rw [dOrbitPosVec_ge m hk]; simp [hk2]
    by_cases hi1 : i.1 = m + 1
    · refine funext fun j : Fin (m + 4) ↦ ?_
      rw [show dReflectNext m i k = (⟨m + 1, by omega⟩, false) by simp [dReflectNext, hk2, hi1]]
      dsimp only [dOrbitVec, reflectVec]; rw [hvi i, hvi j, dOrbitPosVec_lt m (by simp) j,
        cartanMatrix_D_m1 m hi1 j]; simp only [hi1]
      by_cases hm : j.1 = m <;> by_cases hm1 : j.1 = m + 1 <;>
        by_cases hm2 : j.1 = m + 2 <;> by_cases hm3 : j.1 = m + 3 <;> simp_all
    · by_cases hi2 : i.1 = m + 2
      · refine funext fun j : Fin (m + 4) ↦ ?_
        rw [show dReflectNext m i k = (⟨m + 3, by omega⟩, false) by simp [dReflectNext, hk2, hi2]]
        dsimp only [dOrbitVec, reflectVec]; rw [hvi i, hvi j, dOrbitPosVec_ge m (by simp) j,
          cartanMatrix_D_m2 m hi2 j]; simp only [hi2]
        by_cases hm1 : j.1 = m + 1 <;> by_cases hm2 : j.1 = m + 2 <;>
          by_cases hm3 : j.1 = m + 3 <;> simp_all
      · by_cases hi3 : i.1 = m + 3
        · refine funext fun j : Fin (m + 4) ↦ ?_
          rw [show dReflectNext m i k = (⟨m + 3, by omega⟩, true) by simp [dReflectNext, hk2, hi3]]
          dsimp only [dOrbitVec, Pi.neg_apply, reflectVec]; rw [hvi i, hvi j,
            dOrbitPosVec_ge m (by simp) j, cartanMatrix_D_m3 m hi3 j]; simp only [hi3]
          by_cases hm1 : j.1 = m + 1 <;> by_cases hm2 : j.1 = m + 2 <;>
            by_cases hm3 : j.1 = m + 3 <;> simp_all
        · rw [reflectVec_D_eq_self m i _ (by simp [hvi i, hi1, hi2, hi3])]
          simp [dReflectNext, hk2, hi1, hi2, hi3, dOrbitVec]
  · have hvi : ∀ a, dOrbitPosVec (m + 4) k a =
        if a.1 = m + 2 then -1 else if a.1 = m + 3 then 1 else 0 := fun a ↦ by
      rw [dOrbitPosVec_ge m hk]; simp [hk3]
    by_cases hi2 : i.1 = m + 2
    · refine funext fun j : Fin (m + 4) ↦ ?_
      rw [show dReflectNext m i k = (⟨m + 2, by omega⟩, false) by simp [dReflectNext, hk3, hi2]]
      dsimp only [dOrbitVec, reflectVec]; rw [hvi i, hvi j, dOrbitPosVec_ge m (by simp) j,
        cartanMatrix_D_m2 m hi2 j]; simp only [hi2]
      by_cases hm1 : j.1 = m + 1 <;> by_cases hm2 : j.1 = m + 2 <;>
        by_cases hm3 : j.1 = m + 3 <;> simp_all
    · by_cases hi3 : i.1 = m + 3
      · refine funext fun j : Fin (m + 4) ↦ ?_
        rw [show dReflectNext m i k = (⟨m + 2, by omega⟩, true) by simp [dReflectNext, hk3, hi3]]
        dsimp only [dOrbitVec, Pi.neg_apply, reflectVec]; rw [hvi i, hvi j,
          dOrbitPosVec_ge m (by simp) j, cartanMatrix_D_m3 m hi3 j]; simp only [hi3]
        by_cases hm1 : j.1 = m + 1 <;> by_cases hm2 : j.1 = m + 2 <;>
          by_cases hm3 : j.1 = m + 3 <;> simp_all
      · rw [reflectVec_D_eq_self m i _ (by simp [hvi i, hi2, hi3])]
        simp [dReflectNext, hk3, hi2, hi3, dOrbitVec]

private lemma reflectVec_D_pos (m : ℕ) (i k : Fin (m + 4)) :
    reflectVec (DynkinType.D (m + 4)) i (dOrbitPosVec (m + 4) k) =
      dOrbitVec (m + 4) (dReflectNext m i k) :=
  if hlt : k.1 < m + 2 then reflectVec_D_pos_lt m i k hlt
  else reflectVec_D_pos_ge m i k (by omega)

private lemma reflectVec_D_step (m : ℕ) (i : Fin (m + 4)) (p : Fin (m + 4) × Bool) :
    reflectVec (DynkinType.D (m + 4)) i (dOrbitVec (m + 4) p) =
      dOrbitVec (m + 4) (if p.2 then ((dReflectNext m i p.1).1, !(dReflectNext m i p.1).2)
        else dReflectNext m i p.1) := by
  rcases p with ⟨k, s⟩; cases s
  · exact reflectVec_D_pos m i k
  · refine (reflectVec_neg (DynkinType.D (m + 4)) i (dOrbitPosVec (m + 4) k)).trans
      ((congrArg Neg.neg (reflectVec_D_pos m i k)).trans ?_)
    cases h : dReflectNext m i k with | mk a b => cases b <;> [exact rfl; exact neg_neg _]

private lemma exponent_D_cast (n : ℕ) (i : Fin n) :
    (DynkinType.D n).exponent (Fin.cast (rank_D n).symm i) =
      if i.1 + 1 < n then 2 * i.1 + 1 else n - 1 := exponent_D n i

private lemma dOrbit_sum (n : ℕ) (hn : 4 ≤ n) :
    ∑ a : Fin n × Bool, (Polynomial.X : Polynomial ℤ) ^ dOrbitDepth n a =
      (1 + Polynomial.X ^ (n - 1)) * QAnalogue.polyQInt ℤ n := by
  rw [Fintype.sum_prod_type_right]; simp only [Fintype.sum_bool, dOrbitDepth]
  have h1 : ∑ k : Fin n, (Polynomial.X : Polynomial ℤ) ^ k.1 = QAnalogue.polyQInt ℤ n := by
    rw [QAnalogue.polyQInt_def, QAnalogue.qInt_def, Fin.sum_univ_eq_sum_range]
  have h2 : ∑ k : Fin n, (Polynomial.X : Polynomial ℤ) ^ (2 * n - 2 - k.1) =
      Polynomial.X ^ (n - 1) * QAnalogue.polyQInt ℤ n := by
    rw [← h1, Finset.mul_sum]; exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ by
      rw [← pow_add]; congr 1; simp; omega
  rw [h1, h2]; ring

private lemma poincare_D_aux (m : ℕ) :
    ∀ (ht : (DynkinType.D (m + 4)).Valid)
      [Finite ((DynkinType.D (m + 4)).rationalRootSystem ht).weylGroup],
      TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem
        ((DynkinType.D (m + 4)).rationalRootSystem ht) ((DynkinType.D (m + 4)).rationalBase ht)) =
        ∏ i : Fin (DynkinType.D (m + 4)).rank,
          QAnalogue.polyQInt ℤ ((DynkinType.D (m + 4)).exponent i + 1) := by
  induction m with
  | zero => intro ht _; exact poincare_D4 ht
  | succ m ih =>
    intro ht _; let n := m + 5; let k0 : Fin (DynkinType.D n).rank := ⟨0, by simp [n]⟩
    let P := (DynkinType.D n).rationalRootSystem ht; let b := (DynkinType.D n).rationalBase ht
    let cs := TauCeti.weylCoxeterSystem P b
    have ht' : (DynkinType.D (m + 4)).Valid := valid_D.mpr (by omega)
    let _ := ((DynkinType.D (m + 4)).rationalRootSystem ht').finite_weylGroup_of_base
      ((DynkinType.D (m + 4)).rationalBase ht')
    let eD : Fin (DynkinType.D (m + 4)).rank ≃ {j : Fin (DynkinType.D n).rank // j ≠ k0} :=
      ⟨fun i ↦ ⟨⟨i.1 + 1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_right (Nat.lt_of_lt_of_eq
          i.isLt (rank_D (m + 4))) 1) (rank_D n).symm⟩, by simp [k0, Fin.ext_iff]⟩,
       fun j ↦ ⟨j.1.1 - 1, by
          have := Nat.lt_of_lt_of_eq j.1.isLt (rank_D n)
          have : j.1.1 ≠ 0 := fun h ↦ j.2 (Fin.ext h)
          exact Nat.lt_of_lt_of_eq (by omega) (rank_D (m + 4)).symm⟩,
       fun _ ↦ Fin.ext (by simp),
       fun j ↦ Subtype.ext (Fin.ext (by have : j.1.1 ≠ 0 := fun h ↦ j.2 (Fin.ext h); dsimp; omega))⟩
    rw [poincarePolynomial_eq_quotient_mul_single (DynkinType.D n) (DynkinType.D (m + 4))
      ht ht' k0 eD (fun a b' ↦ cartanMatrix_D_succ m a b'), ih ht']
    have hpos_self : ∀ (a : Fin n) (i : Fin (DynkinType.D n).rank), a.1 = i.1 →
        0 < dOrbitVec n (a, false) i := fun a i h ↦ by
      change 0 < dOrbitPosVec n a ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (rank_D n)⟩
      rw [show (⟨i.1, _⟩ : Fin n) = a from Fin.ext h.symm, dOrbitPosVec_self n (by omega)]; norm_num
    have hpos_ge2 : ∀ (i : Fin (DynkinType.D n).rank), i.1 = n - 1 →
        0 < dOrbitVec n (⟨n - 2, by omega⟩, false) i := fun i h ↦ by
      change 0 < dOrbitPosVec n ⟨n - 2, by omega⟩ ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (rank_D n)⟩
      rw [dOrbitPosVec_ge (m + 1) (by dsimp [n]; omega)]; simp [n, h]
    have hpos_pred : ∀ (k : Fin n) (hk : k.1 + 1 < n) (i : Fin (DynkinType.D n).rank),
        i.1 = k.1 → 0 < dOrbitVec n (⟨k.1 + 1, hk⟩, true) i := fun k hk i h ↦ by
      change 0 < (-dOrbitPosVec n ⟨k.1 + 1, hk⟩) ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (rank_D n)⟩
      rw [Pi.neg_apply, show (⟨i.1, _⟩ : Fin n) = k from Fin.ext h,
        dOrbitPosVec_pred_self n (by omega) k hk]; norm_num
    have hquot : quotientPoincarePoly cs (P.wallIndices b (castVec (Pi.single k0 1))) =
        ∑ a : Fin n × Bool, Polynomial.X ^ dOrbitDepth n a :=
      quotientPoincarePoly_of_orbitTable (DynkinType.D n) ht k0 (α := Fin n × Bool) (dOrbitVec n)
        (dOrbitDepth n) (⟨0, by omega⟩, false) (dOrbitVec_zero_false n (by omega)) rfl
        (fun ⟨k, s⟩ h ↦ by cases s with
          | false => simp only [dOrbitDepth] at h; exact Prod.ext (Fin.ext h) rfl
          | true => simp only [dOrbitDepth] at h; have := k.isLt; omega)
        (dOrbitVec_injective (m + 1)) (fun ⟨k, s⟩ ↦ by
          have hk_lt : k.1 < m + 5 := k.isLt; cases s
          · by_cases hk0 : k.1 = 0
            · exact Or.inl (by simp [dOrbitDepth, hk0])
            · have hn : dReflectNext (m + 1) ⟨k.1 - 1, by omega⟩ ⟨k.1 - 1, by omega⟩ = (k, false) :=
                by simp only [dReflectNext, ↓reduceIte]; split_ifs <;>
                  first | (exfalso; omega) | exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
              exact Or.inr ⟨(⟨k.1 - 1, by omega⟩, false), ⟨k.1 - 1,
                Nat.lt_of_lt_of_eq (by omega) (rank_D n).symm⟩, by simp [dOrbitDepth]; omega,
                hpos_self _ _ rfl, (congrArg (dOrbitVec n) hn.symm).trans
                  (reflectVec_D_pos (m + 1) _ _).symm⟩
          · by_cases hklast : k.1 = n - 1
            · have hn : dReflectNext (m + 1) ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ = (k, true) := by
                simp only [dReflectNext]; split_ifs <;> first | (exfalso; omega) |
                  exact Prod.ext (Fin.ext (by dsimp [n] at hklast ⊢; omega)) rfl
              exact Or.inr ⟨(⟨n - 2, by omega⟩, false), ⟨n - 1, Nat.lt_of_lt_of_eq (by omega)
                (rank_D n).symm⟩, by simp [dOrbitDepth, hklast]; omega, hpos_ge2 _ rfl,
                (congrArg (dOrbitVec n) hn.symm).trans (reflectVec_D_pos (m + 1) _ _).symm⟩
            · have hklt : k.1 < n - 1 := by omega
              have hn : dReflectNext (m + 1) ⟨k.1, hk_lt⟩ ⟨k.1 + 1, by omega⟩ = (k, false) := by
                dsimp only [dReflectNext, n] at hklt ⊢
                by_cases h1 : k.1 + 1 < m + 1 + 2
                · simp [h1]
                · by_cases h2 : k.1 + 1 = m + 1 + 2 <;>
                    [simp [show k.1 = m + 1 + 1 by omega, Fin.ext_iff];
                    simp [show k.1 = m + 1 + 2 by omega, Fin.ext_iff]]
              exact Or.inr ⟨(⟨k.1 + 1, by omega⟩, true), ⟨k.1, Nat.lt_of_lt_of_eq hk_lt
                (rank_D n).symm⟩, by simp [dOrbitDepth]; omega, hpos_pred k (by omega) _ rfl,
                (congrArg (fun p ↦ dOrbitVec n (p.1, !p.2)) hn.symm).trans
                  (reflectVec_D_step (m + 1) ⟨k.1, hk_lt⟩ (⟨k.1 + 1, by omega⟩, true)).symm⟩)
        (fun p i ↦ ⟨_, (reflectVec_D_step (m + 1) i p).symm⟩)
    have hq_dbl : (1 + Polynomial.X ^ (n - 1)) * QAnalogue.polyQInt ℤ (n - 1) =
        QAnalogue.polyQInt ℤ (2 * (n - 1)) := by
      have ha := QAnalogue.qInt_add (Polynomial.X : Polynomial ℤ) (n - 1) (n - 1)
      rw [← QAnalogue.polyQInt_def, ← QAnalogue.polyQInt_def] at ha
      rw [show 2 * (n - 1) = (n - 1) + (n - 1) by omega, ha]; ring
    have hprod_sub : ∏ i : Fin (DynkinType.D (m + 4)).rank, QAnalogue.polyQInt ℤ
          ((DynkinType.D (m + 4)).exponent i + 1) = (∏ i : Fin (m + 3),
          QAnalogue.polyQInt ℤ (2 * i.1 + 2)) * QAnalogue.polyQInt ℤ (n - 1) := by
      rw [prod_polyQInt_congr (rank_D (m + 4)) (fun i : Fin (m + 4) ↦ if i.1 + 1 < m + 4 then
        2 * i.1 + 2 else n - 1) (fun i ↦ by rw [exponent_D_cast (m + 4)]; split_ifs <;> simp [n]),
        Fin.prod_univ_castSucc]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ by simp [i.isLt]) (by simp)
    have hprod_full : ∏ i : Fin (DynkinType.D n).rank, QAnalogue.polyQInt ℤ
          ((DynkinType.D n).exponent i + 1) = (∏ i : Fin (m + 3),
          QAnalogue.polyQInt ℤ (2 * i.1 + 2)) *
          QAnalogue.polyQInt ℤ (2 * (n - 1)) * QAnalogue.polyQInt ℤ n := by
      rw [prod_polyQInt_congr (rank_D n) (fun i : Fin n ↦ if i.1 + 1 < n then 2 * i.1 + 2 else n)
        (fun i ↦ by rw [exponent_D_cast n]; split_ifs <;> omega),
        Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      rw [show (∏ i : Fin (m + 3), QAnalogue.polyQInt ℤ (if i.castSucc.castSucc.1 + 1 < n
          then 2 * i.castSucc.castSucc.1 + 2 else n)) = ∏ i : Fin (m + 3), QAnalogue.polyQInt ℤ
          (2 * i.1 + 2) from Finset.prod_congr rfl fun i _ ↦ by have := i.isLt; simp [n,
          show i.1 + 1 < m + 5 by omega], show (if (Fin.last (m + 3)).castSucc.1 + 1 < n then
          2 * (Fin.last (m + 3)).castSucc.1 + 2 else n) = 2 * (n - 1) by simp [n]; omega,
        show (if (Fin.last (m + 4)).1 + 1 < n then 2 * (Fin.last (m + 4)).1 + 2 else n) = n by
          simp [n]]
    rw [hquot, dOrbit_sum n (by omega), hprod_sub, hprod_full, ← hq_dbl]; ring
private lemma poincare_D (n : ℕ) (ht : (DynkinType.D n).Valid)
    [Finite ((DynkinType.D n).rationalRootSystem ht).weylGroup] :
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem ((DynkinType.D n).rationalRootSystem ht)
        ((DynkinType.D n).rationalBase ht)) =
      ∏ i : Fin (DynkinType.D n).rank, QAnalogue.polyQInt ℤ ((DynkinType.D n).exponent i + 1) := by
  have hn : 4 ≤ n := valid_D.mp ht; obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  exact poincare_D_aux m ht
end TypeD

/-! ## Exceptional Types F₄, E₆, E₇, E₈ -/

section Exceptional

private def f4Vec : Fin 24 → (Fin 4 → ℤ) := ![
  ![-1,0,0,1], ![-1,0,1,-1], ![-1,0,1,0], ![-1,1,-1,0], ![-1,1,-1,1], ![-1,1,0,-1],
  ![0,-1,1,0], ![0,-1,1,1], ![0,-1,2,-1], ![0,0,-1,1], ![0,0,-1,2], ![0,0,0,-1],
  ![0,0,0,1], ![0,0,1,-2], ![0,0,1,-1], ![0,1,-2,1], ![0,1,-1,-1], ![0,1,-1,0],
  ![1,-1,0,1], ![1,-1,1,-1], ![1,-1,1,0], ![1,0,-1,0], ![1,0,-1,1], ![1,0,0,-1]]
private def f4Meta : Fin 24 → ℕ × Fin 24 × Fin 4 := ![
  (10,18,0),(11,19,0),(4,20,0),(12,1,2),(5,2,2),(6,4,3),(13,3,1),(6,4,1),
  (7,7,3),(14,6,2),(7,7,2),(15,9,3),(0,12,0),(8,10,3),(1,12,3),(8,8,2),
  (9,13,2),(2,14,2),(9,15,1),(10,16,1),(3,17,1),(11,19,2),(4,20,2),(5,22,3)]
private def e6Vec : Fin 27 → (Fin 6 → ℤ) := ![
  ![-1,-1,0,1,0,0], ![-1,0,0,0,0,0], ![-1,0,1,-1,1,0], ![-1,0,1,0,-1,1], ![-1,0,1,0,0,-1],
  ![-1,1,0,0,0,0], ![0,-1,0,0,0,1], ![0,-1,0,0,1,-1], ![0,-1,0,1,-1,0], ![0,-1,1,0,0,0],
  ![0,0,-1,0,1,0], ![0,0,-1,1,-1,1], ![0,0,-1,1,0,-1], ![0,0,0,0,0,1], ![0,0,0,0,1,-1],
  ![0,0,0,1,-1,0], ![0,0,1,-1,0,0], ![0,1,0,-1,0,1], ![0,1,0,-1,1,-1], ![0,1,0,0,-1,0],
  ![0,1,1,-1,0,0], ![1,-1,-1,1,0,0], ![1,0,-1,0,0,0], ![1,0,0,-1,1,0], ![1,0,0,0,-1,1],
  ![1,0,0,0,0,-1], ![1,1,-1,0,0,0]]
private def e6Meta : Fin 27 → ℕ × Fin 27 × Fin 6 := ![
  (6,21,0),(16,22,0),(7,0,3),(8,2,4),(9,3,5),(5,26,0),(11,17,1),(12,6,5),
  (13,7,4),(4,20,1),(8,2,2),(9,10,4),(10,11,5),(0,13,0),(1,13,5),(2,14,4),
  (14,8,3),(10,11,3),(11,17,5),(12,18,4),(3,15,3),(5,9,2),(15,16,2),(6,21,3),
  (7,23,4),(8,24,5),(4,20,2)]
private def e7VecTbl : Fin 7 → Fin 8 → (Fin 7 → ℤ) := ![
  ![![-1,-1,0,1,0,0,0], ![-1,-1,1,0,0,0,0], ![-1,0,0,0,0,0,1], ![-1,0,0,0,0,1,-1],
    ![-1,0,0,0,1,-1,0], ![-1,0,0,1,-1,0,0], ![-1,0,1,-1,1,0,0], ![-1,0,1,0,-1,1,0]],
  ![![-1,0,1,0,0,-1,1], ![-1,0,1,0,0,0,-1], ![-1,1,0,0,0,0,0], ![-1,1,1,-1,0,0,0],
    ![0,-1,-1,1,0,0,0], ![0,-1,0,0,0,1,0], ![0,-1,0,0,1,-1,1], ![0,-1,0,0,1,0,-1]],
  ![![0,-1,0,1,-1,0,1], ![0,-1,0,1,-1,1,-1], ![0,-1,0,1,0,-1,0], ![0,-1,1,0,0,0,0],
    ![0,0,-1,0,1,0,0], ![0,0,-1,1,-1,1,0], ![0,0,-1,1,0,-1,1], ![0,0,-1,1,0,0,-1]],
  ![![0,0,0,-1,1,0,0], ![0,0,0,0,-1,1,0], ![0,0,0,0,0,-1,1], ![0,0,0,0,0,0,-1],
    ![0,0,0,0,0,0,1], ![0,0,0,0,0,1,-1], ![0,0,0,0,1,-1,0], ![0,0,0,1,-1,0,0]],
  ![![0,0,1,-1,0,0,1], ![0,0,1,-1,0,1,-1], ![0,0,1,-1,1,-1,0], ![0,0,1,0,-1,0,0],
    ![0,1,-1,0,0,0,0], ![0,1,0,-1,0,1,0], ![0,1,0,-1,1,-1,1], ![0,1,0,-1,1,0,-1]],
  ![![0,1,0,0,-1,0,1], ![0,1,0,0,-1,1,-1], ![0,1,0,0,0,-1,0], ![0,1,1,-1,0,0,0],
    ![1,-1,-1,1,0,0,0], ![1,-1,0,0,0,0,0], ![1,0,-1,0,0,0,1], ![1,0,-1,0,0,1,-1]],
  ![![1,0,-1,0,1,-1,0], ![1,0,-1,1,-1,0,0], ![1,0,0,-1,1,0,0], ![1,0,0,0,-1,1,0],
    ![1,0,0,0,0,-1,1], ![1,0,0,0,0,0,-1], ![1,1,-1,0,0,0,0], ![1,1,0,-1,0,0,0]]]
private def e7MetaTbl : Fin 7 → Fin 8 → ℕ × Fin 56 × Fin 7 := ![
  ![(7,44,0),(22,11,1),(17,46,0),(18,2,6),(19,3,5),(20,4,4),(8,0,3),(9,6,4)],
  ![(10,7,5),(11,8,6),(6,54,0),(21,5,3),(23,1,2),(12,37,1),(13,13,5),(14,14,6)],
  ![(14,14,4),(15,16,6),(16,17,5),(5,43,1),(9,6,2),(10,20,4),(11,21,5),(12,22,6)],
  ![(24,12,3),(25,24,4),(26,25,5),(27,26,6),(0,28,0),(1,28,6),(2,29,5),(3,30,4)],
  ![(15,16,3),(16,32,6),(17,33,5),(18,34,4),(22,11,2),(11,21,3),(12,37,5),(13,38,6)],
  ![(13,38,4),(14,40,6),(15,41,5),(4,31,3),(6,19,2),(21,55,1),(16,32,2),(17,46,6)],
  ![(18,47,5),(19,48,4),(7,44,3),(8,50,4),(9,51,5),(10,52,6),(5,43,2),(20,49,3)]]
private def e8VecTbl : Fin 30 → Fin 8 → (Fin 8 → ℤ) := ![
  ![![-2,0,1,0,0,0,0,0], ![-1,-1,0,0,1,0,0,0], ![-1,-1,0,1,-1,1,0,0], ![-1,-1,0,1,0,-1,1,0],
    ![-1,-1,0,1,0,0,-1,1], ![-1,-1,0,1,0,0,0,-1], ![-1,-1,0,1,0,0,0,0], ![-1,-1,1,0,0,0,0,0]],
  ![![-1,-1,1,0,0,0,0,1], ![-1,-1,1,0,0,0,1,-1], ![-1,-1,1,0,0,1,-1,0], ![-1,-1,1,0,1,-1,0,0],
    ![-1,-1,1,1,-1,0,0,0], ![-1,0,-1,1,0,0,0,0], ![-1,0,0,0,0,0,0,1], ![-1,0,0,0,0,0,1,-1]],
  ![![-1,0,0,0,0,0,1,0], ![-1,0,0,0,0,1,-1,0], ![-1,0,0,0,0,1,-1,1], ![-1,0,0,0,0,1,0,-1],
    ![-1,0,0,0,1,-1,0,0], ![-1,0,0,0,1,-1,0,1], ![-1,0,0,0,1,-1,1,-1], ![-1,0,0,0,1,0,-1,0]],
  ![![-1,0,0,1,-1,0,0,0], ![-1,0,0,1,-1,0,0,1], ![-1,0,0,1,-1,0,1,-1], ![-1,0,0,1,-1,1,-1,0],
    ![-1,0,0,1,0,-1,0,0], ![-1,0,1,-1,0,1,0,0], ![-1,0,1,-1,1,-1,1,0], ![-1,0,1,-1,1,0,-1,1]],
  ![![-1,0,1,-1,1,0,0,-1], ![-1,0,1,-1,1,0,0,0], ![-1,0,1,0,-1,0,1,0], ![-1,0,1,0,-1,1,-1,1],
    ![-1,0,1,0,-1,1,0,-1], ![-1,0,1,0,-1,1,0,0], ![-1,0,1,0,0,-1,0,1], ![-1,0,1,0,0,-1,1,-1]],
  ![![-1,0,1,0,0,-1,1,0], ![-1,0,1,0,0,0,-1,0], ![-1,0,1,0,0,0,-1,1], ![-1,0,1,0,0,0,0,-1],
    ![-1,0,2,-1,0,0,0,0], ![-1,1,0,-1,1,0,0,0], ![-1,1,0,0,-1,1,0,0], ![-1,1,0,0,0,-1,1,0]],
  ![![-1,1,0,0,0,0,-1,1], ![-1,1,0,0,0,0,0,-1], ![-1,1,0,0,0,0,0,0], ![-1,1,1,-1,0,0,0,0],
    ![-1,1,1,-1,0,0,0,1], ![-1,1,1,-1,0,0,1,-1], ![-1,1,1,-1,0,1,-1,0], ![-1,1,1,-1,1,-1,0,0]],
  ![![-1,1,1,0,-1,0,0,0], ![0,-2,0,1,0,0,0,0], ![0,-1,-1,1,0,0,0,0], ![0,-1,-1,1,0,0,0,1],
    ![0,-1,-1,1,0,0,1,-1], ![0,-1,-1,1,0,1,-1,0], ![0,-1,-1,1,1,-1,0,0], ![0,-1,-1,2,-1,0,0,0]],
  ![![0,-1,0,0,0,0,1,0], ![0,-1,0,0,0,1,-1,1], ![0,-1,0,0,0,1,0,-1], ![0,-1,0,0,0,1,0,0],
    ![0,-1,0,0,1,-1,0,1], ![0,-1,0,0,1,-1,1,-1], ![0,-1,0,0,1,-1,1,0], ![0,-1,0,0,1,0,-1,0]],
  ![![0,-1,0,0,1,0,-1,1], ![0,-1,0,0,1,0,0,-1], ![0,-1,0,1,-1,0,0,1], ![0,-1,0,1,-1,0,1,-1],
    ![0,-1,0,1,-1,0,1,0], ![0,-1,0,1,-1,1,-1,0], ![0,-1,0,1,-1,1,-1,1], ![0,-1,0,1,-1,1,0,-1]],
  ![![0,-1,0,1,0,-1,0,0], ![0,-1,0,1,0,-1,0,1], ![0,-1,0,1,0,-1,1,-1], ![0,-1,0,1,0,0,-1,0],
    ![0,-1,1,-1,1,0,0,0], ![0,-1,1,0,-1,1,0,0], ![0,-1,1,0,0,-1,1,0], ![0,-1,1,0,0,0,-1,1]],
  ![![0,-1,1,0,0,0,0,-1], ![0,-1,1,0,0,0,0,0], ![0,0,-1,0,0,1,0,0], ![0,0,-1,0,1,-1,1,0],
    ![0,0,-1,0,1,0,-1,1], ![0,0,-1,0,1,0,0,-1], ![0,0,-1,0,1,0,0,0], ![0,0,-1,1,-1,0,1,0]],
  ![![0,0,-1,1,-1,1,-1,1], ![0,0,-1,1,-1,1,0,-1], ![0,0,-1,1,-1,1,0,0], ![0,0,-1,1,0,-1,0,1],
    ![0,0,-1,1,0,-1,1,-1], ![0,0,-1,1,0,-1,1,0], ![0,0,-1,1,0,0,-1,0], ![0,0,-1,1,0,0,-1,1]],
  ![![0,0,-1,1,0,0,0,-1], ![0,0,0,-1,1,0,0,0], ![0,0,0,-1,1,0,0,1], ![0,0,0,-1,1,0,1,-1],
    ![0,0,0,-1,1,1,-1,0], ![0,0,0,-1,2,-1,0,0], ![0,0,0,0,-1,1,0,0], ![0,0,0,0,-1,1,0,1]],
  ![![0,0,0,0,-1,1,1,-1], ![0,0,0,0,-1,2,-1,0], ![0,0,0,0,0,-1,1,0], ![0,0,0,0,0,-1,1,1],
    ![0,0,0,0,0,-1,2,-1], ![0,0,0,0,0,0,-1,1], ![0,0,0,0,0,0,-1,2], ![0,0,0,0,0,0,0,-1]],
  ![![0,0,0,0,0,0,0,1], ![0,0,0,0,0,0,1,-2], ![0,0,0,0,0,0,1,-1], ![0,0,0,0,0,1,-2,1],
    ![0,0,0,0,0,1,-1,-1], ![0,0,0,0,0,1,-1,0], ![0,0,0,0,1,-2,1,0], ![0,0,0,0,1,-1,-1,1]],
  ![![0,0,0,0,1,-1,0,-1], ![0,0,0,0,1,-1,0,0], ![0,0,0,1,-2,1,0,0], ![0,0,0,1,-1,-1,1,0],
    ![0,0,0,1,-1,0,-1,1], ![0,0,0,1,-1,0,0,-1], ![0,0,0,1,-1,0,0,0], ![0,0,1,-1,0,0,0,1]],
  ![![0,0,1,-1,0,0,1,-1], ![0,0,1,-1,0,0,1,0], ![0,0,1,-1,0,1,-1,0], ![0,0,1,-1,0,1,-1,1],
    ![0,0,1,-1,0,1,0,-1], ![0,0,1,-1,1,-1,0,0], ![0,0,1,-1,1,-1,0,1], ![0,0,1,-1,1,-1,1,-1]],
  ![![0,0,1,-1,1,0,-1,0], ![0,0,1,0,-1,0,0,0], ![0,0,1,0,-1,0,0,1], ![0,0,1,0,-1,0,1,-1],
    ![0,0,1,0,-1,1,-1,0], ![0,0,1,0,0,-1,0,0], ![0,1,-1,0,0,0,0,0], ![0,1,-1,0,0,0,0,1]],
  ![![0,1,-1,0,0,0,1,-1], ![0,1,-1,0,0,1,-1,0], ![0,1,-1,0,1,-1,0,0], ![0,1,-1,1,-1,0,0,0],
    ![0,1,0,-1,0,0,1,0], ![0,1,0,-1,0,1,-1,1], ![0,1,0,-1,0,1,0,-1], ![0,1,0,-1,0,1,0,0]],
  ![![0,1,0,-1,1,-1,0,1], ![0,1,0,-1,1,-1,1,-1], ![0,1,0,-1,1,-1,1,0], ![0,1,0,-1,1,0,-1,0],
    ![0,1,0,-1,1,0,-1,1], ![0,1,0,-1,1,0,0,-1], ![0,1,0,0,-1,0,0,1], ![0,1,0,0,-1,0,1,-1]],
  ![![0,1,0,0,-1,0,1,0], ![0,1,0,0,-1,1,-1,0], ![0,1,0,0,-1,1,-1,1], ![0,1,0,0,-1,1,0,-1],
    ![0,1,0,0,0,-1,0,0], ![0,1,0,0,0,-1,0,1], ![0,1,0,0,0,-1,1,-1], ![0,1,0,0,0,0,-1,0]],
  ![![0,1,1,-2,1,0,0,0], ![0,1,1,-1,-1,1,0,0], ![0,1,1,-1,0,-1,1,0], ![0,1,1,-1,0,0,-1,1],
    ![0,1,1,-1,0,0,0,-1], ![0,1,1,-1,0,0,0,0], ![0,2,0,-1,0,0,0,0], ![1,-1,-1,0,1,0,0,0]],
  ![![1,-1,-1,1,-1,1,0,0], ![1,-1,-1,1,0,-1,1,0], ![1,-1,-1,1,0,0,-1,1], ![1,-1,-1,1,0,0,0,-1],
    ![1,-1,-1,1,0,0,0,0], ![1,-1,0,0,0,0,0,0], ![1,-1,0,0,0,0,0,1], ![1,-1,0,0,0,0,1,-1]],
  ![![1,-1,0,0,0,1,-1,0], ![1,-1,0,0,1,-1,0,0], ![1,-1,0,1,-1,0,0,0], ![1,0,-2,1,0,0,0,0],
    ![1,0,-1,0,0,0,0,1], ![1,0,-1,0,0,0,1,-1], ![1,0,-1,0,0,0,1,0], ![1,0,-1,0,0,1,-1,0]],
  ![![1,0,-1,0,0,1,-1,1], ![1,0,-1,0,0,1,0,-1], ![1,0,-1,0,1,-1,0,0], ![1,0,-1,0,1,-1,0,1],
    ![1,0,-1,0,1,-1,1,-1], ![1,0,-1,0,1,0,-1,0], ![1,0,-1,1,-1,0,0,0], ![1,0,-1,1,-1,0,0,1]],
  ![![1,0,-1,1,-1,0,1,-1], ![1,0,-1,1,-1,1,-1,0], ![1,0,-1,1,0,-1,0,0], ![1,0,0,-1,0,1,0,0],
    ![1,0,0,-1,1,-1,1,0], ![1,0,0,-1,1,0,-1,1], ![1,0,0,-1,1,0,0,-1], ![1,0,0,-1,1,0,0,0]],
  ![![1,0,0,0,-1,0,1,0], ![1,0,0,0,-1,1,-1,1], ![1,0,0,0,-1,1,0,-1], ![1,0,0,0,-1,1,0,0],
    ![1,0,0,0,0,-1,0,1], ![1,0,0,0,0,-1,1,-1], ![1,0,0,0,0,-1,1,0], ![1,0,0,0,0,0,-1,0]],
  ![![1,0,0,0,0,0,-1,1], ![1,0,0,0,0,0,0,-1], ![1,0,1,-1,0,0,0,0], ![1,1,-1,-1,1,0,0,0],
    ![1,1,-1,0,-1,1,0,0], ![1,1,-1,0,0,-1,1,0], ![1,1,-1,0,0,0,-1,1], ![1,1,-1,0,0,0,0,-1]],
  ![![1,1,-1,0,0,0,0,0], ![1,1,0,-1,0,0,0,0], ![1,1,0,-1,0,0,0,1], ![1,1,0,-1,0,0,1,-1],
    ![1,1,0,-1,0,1,-1,0], ![1,1,0,-1,1,-1,0,0], ![1,1,0,0,-1,0,0,0], ![2,0,-1,0,0,0,0,0]]]
private def e8MetaTbl : Fin 30 → Fin 8 → ℕ × Fin 240 × Fin 8 := ![
  ![(29,239,0),(32,183,0),(33,184,0),(34,185,0),(35,186,0),(36,187,0),(8,188,0),(51,51,1)],
  ![(23,52,1),(24,8,7),(25,9,6),(26,10,5),(27,11,4),(30,195,0),(45,196,0),(46,197,0)],
  ![(18,198,0),(47,15,6),(19,16,6),(20,18,7),(48,17,5),(20,18,5),(21,21,7),(22,22,6)],
  ![(49,20,4),(21,21,4),(22,25,7),(23,26,6),(24,27,5),(34,2,3),(35,3,3),(36,4,3)],
  ![(37,5,3),(9,6,3),(36,30,4),(37,31,4),(38,32,4),(10,33,4),(38,35,5),(39,36,5)],
  ![(11,37,5),(40,39,6),(12,40,6),(13,42,7),(28,12,3),(31,227,0),(32,228,0),(33,229,0)],
  ![(34,230,0),(35,231,0),(7,232,0),(50,24,3),(22,25,3),(23,52,7),(24,53,6),(25,54,5)],
  ![(26,55,4),(29,182,1),(52,7,2),(24,8,2),(25,59,7),(26,60,6),(27,61,5),(28,62,4)],
  ![(39,156,1),(40,157,1),(41,158,1),(13,159,1),(41,65,5),(42,66,5),(14,67,5),(43,69,6)],
  ![(15,70,6),(16,72,7),(42,68,4),(43,69,4),(15,70,4),(44,75,6),(16,76,6),(17,78,7)],
  ![(45,77,5),(17,78,5),(18,81,7),(19,82,6),(30,176,1),(31,177,1),(32,178,1),(33,179,1)],
  ![(34,180,1),(6,181,1),(35,29,2),(36,30,2),(37,31,2),(38,32,2),(10,33,2),(37,91,4)],
  ![(38,92,4),(39,93,4),(11,94,4),(39,96,5),(40,97,5),(12,98,5),(41,100,6),(13,101,6)],
  ![(14,103,7),(53,58,3),(25,59,3),(26,106,7),(27,107,6),(28,108,5),(54,105,4),(26,106,4)],
  ![(27,111,7),(28,112,6),(55,110,5),(27,111,5),(28,115,7),(56,114,6),(28,115,6),(57,117,7)],
  ![(0,120,0),(29,118,7),(1,120,7),(29,116,6),(30,121,6),(2,122,6),(29,113,5),(30,123,5)],
  ![(31,124,5),(3,125,5),(29,109,4),(30,126,4),(31,127,4),(32,128,4),(4,129,4),(43,74,3)],
  ![(44,75,3),(16,76,3),(45,136,6),(17,137,6),(18,139,7),(46,138,5),(18,139,5),(19,142,7)],
  ![(20,143,6),(47,141,4),(19,142,4),(20,146,7),(21,147,6),(22,148,5),(51,51,2),(23,52,2)],
  ![(24,151,7),(25,152,6),(26,153,5),(27,154,4),(38,95,3),(39,96,3),(40,97,3),(12,98,3)],
  ![(40,157,5),(41,158,5),(13,159,5),(42,161,6),(14,162,6),(15,164,7),(41,160,4),(42,161,4)],
  ![(14,162,4),(43,167,6),(15,168,6),(16,170,7),(44,169,5),(16,170,5),(17,173,7),(18,174,6)],
  ![(29,63,3),(30,130,3),(31,131,3),(32,132,3),(33,133,3),(5,134,3),(28,155,3),(31,84,2)],
  ![(32,85,2),(33,86,2),(34,87,2),(35,88,2),(7,89,2),(50,233,1),(22,234,1),(23,190,7)],
  ![(24,191,6),(25,192,5),(26,193,4),(29,44,2),(44,135,2),(45,136,2),(17,137,2),(46,197,6)],
  ![(18,198,6),(19,200,7),(47,199,5),(19,200,5),(20,203,7),(21,204,6),(48,202,4),(20,203,4)],
  ![(21,207,7),(22,208,6),(23,209,5),(33,184,3),(34,185,3),(35,186,3),(36,187,3),(8,188,3)],
  ![(35,212,4),(36,213,4),(37,214,4),(9,215,4),(37,217,5),(38,218,5),(10,219,5),(39,221,6)],
  ![(11,222,6),(12,224,7),(27,194,3),(30,176,2),(31,177,2),(32,178,2),(33,179,2),(34,180,2)],
  ![(6,181,2),(49,206,3),(21,207,3),(22,234,7),(23,235,6),(24,236,5),(25,237,4),(28,226,2)]]

private lemma poincare_F4 (ht : DynkinType.F4.Valid)
    [Finite (DynkinType.F4.rationalRootSystem ht).weylGroup] :
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem (DynkinType.F4.rationalRootSystem ht)
        (DynkinType.F4.rationalBase ht)) =
      ∏ i : Fin DynkinType.F4.rank, QAnalogue.polyQInt ℤ (DynkinType.F4.exponent i + 1) := by
  have htB : (DynkinType.B 3).Valid := by decide
  let _ := ((DynkinType.B 3).rationalRootSystem htB).finite_weylGroup_of_base
    ((DynkinType.B 3).rationalBase htB)
  exact poincare_exceptional DynkinType.F4 (DynkinType.B 3) ht htB rank_F4 (rank_B 3) 3 12
    CartanMatrix.F₄ (fun _ _ ↦ by simp only [cartanMatrix_F4]; rfl) ![0, 1, 2] ![0, 1, 2, 0]
    (by decide) (by decide) (by decide)
    (fun a b ↦ by simp only [cartanMatrix_B]; fin_cases a <;> fin_cases b <;> decide)
    (poincare_B 3 htB) f4Vec f4Meta (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) [2, 6, 8, 12] [2, 4, 6] rfl rfl (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide) (by decide)
private lemma poincare_E6 (ht : DynkinType.E6.Valid)
    [Finite (DynkinType.E6.rationalRootSystem ht).weylGroup] :
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem (DynkinType.E6.rationalRootSystem ht)
        (DynkinType.E6.rationalBase ht)) =
      ∏ i : Fin DynkinType.E6.rank, QAnalogue.polyQInt ℤ (DynkinType.E6.exponent i + 1) := by
  have htD : (DynkinType.D 5).Valid := by decide
  let _ := ((DynkinType.D 5).rationalRootSystem htD).finite_weylGroup_of_base
    ((DynkinType.D 5).rationalBase htD)
  exact poincare_exceptional DynkinType.E6 (DynkinType.D 5) ht htD rank_E6 (rank_D 5) 5 13
    (CartanMatrix.E 6) (fun _ _ ↦ by simp only [cartanMatrix_E6]; rfl) ![0, 2, 3, 1, 4]
    ![0, 3, 1, 2, 4, 0] (by decide) (by decide) (by decide)
    (fun a b ↦ by simp only [cartanMatrix_D]; fin_cases a <;> fin_cases b <;> decide)
    (poincare_D 5 htD) e6Vec e6Meta (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) [2, 5, 6, 8, 9, 12] [2, 4, 6, 8, 5] rfl rfl (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide) (by decide)
private lemma poincare_E7 (ht : DynkinType.E7.Valid)
    [Finite (DynkinType.E7.rationalRootSystem ht).weylGroup] :
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem (DynkinType.E7.rationalRootSystem ht)
        (DynkinType.E7.rationalBase ht)) =
      ∏ i : Fin DynkinType.E7.rank, QAnalogue.polyQInt ℤ (DynkinType.E7.exponent i + 1) := by
  have ht6 : DynkinType.E6.Valid := by decide
  let _ := (DynkinType.E6.rationalRootSystem ht6).finite_weylGroup_of_base
    (DynkinType.E6.rationalBase ht6)
  exact poincare_exceptional DynkinType.E7 DynkinType.E6 ht ht6 rank_E7 rank_E6 6 28
    (CartanMatrix.E 7) (fun _ _ ↦ by simp only [cartanMatrix_E7]; rfl) ![0, 1, 2, 3, 4, 5]
    ![0, 1, 2, 3, 4, 5, 0] (by decide) (by decide) (by decide)
    (fun a b ↦ by simp only [cartanMatrix_E6]; fin_cases a <;> fin_cases b <;> decide)
    (poincare_E6 ht6) (fun k ↦ e7VecTbl ⟨k.1 / 8, by omega⟩ ⟨k.1 % 8, by omega⟩)
    (fun k ↦ e7MetaTbl ⟨k.1 / 8, by omega⟩ ⟨k.1 % 8, by omega⟩) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2, 6, 8, 10, 12, 14, 18] [2, 5, 6, 8, 9, 12] rfl rfl (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide) (by decide +kernel)
private def e8Mat : Fin 8 → Fin 8 → ℤ := ![
  ![2,0,-1,0,0,0,0,0],![0,2,0,-1,0,0,0,0],![-1,0,2,-1,0,0,0,0],![0,-1,-1,2,-1,0,0,0],
  ![0,0,0,-1,2,-1,0,0],![0,0,0,0,-1,2,-1,0],![0,0,0,0,0,-1,2,-1],![0,0,0,0,0,0,-1,2]]
private def e8Vec (k : Fin 240) : Fin 8 → ℤ := e8VecTbl ⟨k.1 / 8, by omega⟩ ⟨k.1 % 8, by omega⟩
private def e8Meta (k : Fin 240) : ℕ × Fin 240 × Fin 8 :=
  e8MetaTbl ⟨k.1 / 8, by omega⟩ ⟨k.1 % 8, by omega⟩
private lemma e8_hsort_chunk (c : Fin 24) : ∀ j : Fin 10, (h : 10 * c.1 + j.1 < 239) →
    vecLexFrom (e8Vec ⟨10 * c.1 + j.1, by omega⟩) (e8Vec ⟨10 * c.1 + j.1 + 1, by omega⟩) 0 8 =
      true := by fin_cases c <;> decide +kernel
private lemma e8_hsort : ∀ m : Fin 239,
    vecLexFrom (e8Vec ⟨m.1, by omega⟩) (e8Vec ⟨m.1 + 1, by omega⟩) 0 8 = true := fun m ↦ by
  have hmod := Nat.div_add_mod m.1 10
  have h := e8_hsort_chunk ⟨m.1 / 10, by omega⟩ ⟨m.1 % 10, by omega⟩ (by dsimp; omega)
  dsimp only at h
  rwa [show (⟨10 * (m.1 / 10) + m.1 % 10, by omega⟩ : Fin 240) = ⟨m.1, by omega⟩ from
    Fin.ext hmod, show (⟨10 * (m.1 / 10) + m.1 % 10 + 1, by omega⟩ : Fin 240) = ⟨m.1 + 1, by omega⟩
      from Fin.ext (congrArg (· + 1) hmod)] at h
private lemma e8_hstep_chunk (c : Fin 30) : ∀ j : Fin 8, (e8Meta ⟨8 * c.1 + j.1, by omega⟩).1 = 0 ∨
    let (d, p, i) := e8Meta ⟨8 * c.1 + j.1, by omega⟩; d = (e8Meta p).1 + 1 ∧ 0 < e8Vec p i ∧
      e8Vec ⟨8 * c.1 + j.1, by omega⟩ = fun q ↦ e8Vec p q - e8Vec p i * e8Mat i q := by
  fin_cases c <;> decide +kernel
private lemma e8_hstep : ∀ m : Fin 240, (e8Meta m).1 = 0 ∨ let (d, p, i) := e8Meta m
    d = (e8Meta p).1 + 1 ∧ 0 < e8Vec p i ∧
      e8Vec m = fun q ↦ e8Vec p q - e8Vec p i * e8Mat i q := fun m ↦ by
  have h := e8_hstep_chunk ⟨m.1 / 8, by omega⟩ ⟨m.1 % 8, by omega⟩; dsimp only at h
  rwa [show (⟨8 * (m.1 / 8) + m.1 % 8, by omega⟩ : Fin 240) = m from
    Fin.ext (Nat.div_add_mod m.1 8)] at h
private def e8ClosedAt (m : Fin 240) : ℕ → Bool
  | 0 => true
  | i + 1 => if h : i < 8 then (bsearchLoop e8Vec (fun q ↦ e8Vec m q -
      e8Vec m ⟨i, h⟩ * e8Mat ⟨i, h⟩ q) 0 240 240).isSome && e8ClosedAt m i else false
private def e8ClosedRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => if h : lo + n < 240 then e8ClosedAt ⟨lo + n, h⟩ 8 && e8ClosedRange lo n else false
private lemma e8ClosedAt_sound (m : Fin 240) : ∀ k : ℕ, k ≤ 8 → e8ClosedAt m k = true →
    ∀ i : Fin 8, i.1 < k → (bsearchLoop e8Vec
      (fun q ↦ e8Vec m q - e8Vec m i * e8Mat i q) 0 240 240).isSome = true
  | 0, _, _, _, _ => by omega
  | k + 1, _, h, i, hi => by
    simp only [e8ClosedAt, show k < 8 by omega, ↓reduceDIte, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · exact e8ClosedAt_sound m k (by omega) h.2 i hlt
    · simpa only [Fin.eta] using h.1
private lemma e8ClosedRange_sound : ∀ n lo : ℕ, lo + n ≤ 240 → e8ClosedRange lo n = true →
    ∀ m : Fin 240, lo ≤ m.1 → m.1 < lo + n → e8ClosedAt m 8 = true
  | 0, _, _, _, _, _, _ => by omega
  | n + 1, lo, _, h, m, hm1, hm2 => by
    simp only [e8ClosedRange, show lo + n < 240 by omega, ↓reduceDIte, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm2) with hlt | heq
    · exact e8ClosedRange_sound n lo (by omega) h.2 m hm1 hlt
    · exact (Fin.ext heq.symm : (⟨lo + n, by omega⟩ : Fin 240) = m) ▸ h.1
private lemma e8_hc0 : e8ClosedRange 0 40 = true := by decide +kernel
private lemma e8_hc1 : e8ClosedRange 40 40 = true := by decide +kernel
private lemma e8_hc2 : e8ClosedRange 80 40 = true := by decide +kernel
private lemma e8_hc3 : e8ClosedRange 120 40 = true := by decide +kernel
private lemma e8_hc4 : e8ClosedRange 160 40 = true := by decide +kernel
private lemma e8_hc5 : e8ClosedRange 200 40 = true := by decide +kernel
private lemma e8_hclosed : ∀ (m : Fin 240) (i : Fin 8),
    (bsearchLoop e8Vec (fun q ↦ e8Vec m q - e8Vec m i * e8Mat i q) 0 240 240).isSome = true := by
  have hstep : ∀ k : Fin 6, e8ClosedRange (40 * k.1) 40 = true := fun k ↦ by fin_cases k <;>
    [exact e8_hc0; exact e8_hc1; exact e8_hc2; exact e8_hc3; exact e8_hc4; exact e8_hc5]
  intro m i; exact e8ClosedAt_sound m 8 le_rfl (e8ClosedRange_sound 40 (40 * (m.1 / 40)) (by omega)
    (hstep ⟨m.1 / 40, by omega⟩) m (Nat.mul_div_le m.1 40) (by omega)) i i.isLt
private lemma e8_hpoly : natListMul ((List.finRange 240).foldr
      (fun a acc ↦ natListAdd (natListXPow (e8Meta a).1) acc) [])
      ([2, 6, 8, 10, 12, 14, 18].foldr (fun e acc ↦ natListMul (List.replicate e 1) acc) [1]) =
    [2, 8, 12, 14, 18, 20, 24, 30].foldr (fun e acc ↦ natListMul (List.replicate e 1) acc) [1] := by
  decide +kernel
private lemma poincare_E8 (ht : DynkinType.E8.Valid)
    [Finite (DynkinType.E8.rationalRootSystem ht).weylGroup] :
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem (DynkinType.E8.rationalRootSystem ht)
        (DynkinType.E8.rationalBase ht)) =
      ∏ i : Fin DynkinType.E8.rank, QAnalogue.polyQInt ℤ (DynkinType.E8.exponent i + 1) := by
  have ht7 : DynkinType.E7.Valid := by decide
  let _ := (DynkinType.E7.rationalRootSystem ht7).finite_weylGroup_of_base
    (DynkinType.E7.rationalBase ht7)
  exact poincare_exceptional DynkinType.E8 DynkinType.E7 ht ht7 rank_E8 rank_E7 7 120 e8Mat
    (fun i j ↦ by rw [cartanMatrix_E8]; revert i j; decide) ![0, 1, 2, 3, 4, 5, 6]
    ![0, 1, 2, 3, 4, 5, 6, 0] (by decide) (by decide) (by decide)
    (fun a b ↦ by simp only [cartanMatrix_E7]; revert a b; decide) (poincare_E7 ht7) e8Vec e8Meta
    (by decide) (by decide) (by decide +kernel) e8_hsort e8_hstep e8_hclosed
    [2, 8, 12, 14, 18, 20, 24, 30] [2, 6, 8, 10, 12, 14, 18] rfl rfl
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide) e8_hpoly
end Exceptional

/-- **Solomon's Theorem** for the canonical rational root system of any valid `DynkinType`:
the Poincaré polynomial of the Weyl Coxeter system equals `∏ i, [eᵢ + 1]_X`. -/
theorem simplyConnected_poincarePolynomial_weylCoxeterSystem (t : DynkinType) (ht : t.Valid) :
    let _ := (t.rationalRootSystem ht).finite_weylGroup_of_base (t.rationalBase ht)
    TauCeti.poincarePolynomial
        (TauCeti.weylCoxeterSystem (t.rationalRootSystem ht) (t.rationalBase ht)) =
      ∏ i : Fin t.rank, QAnalogue.polyQInt ℤ (t.exponent i + 1) := by
  let _ := (t.rationalRootSystem ht).finite_weylGroup_of_base (t.rationalBase ht)
  cases t with
  | A n => exact poincare_A n ht | B n => exact poincare_B n ht | C n => exact poincare_C n ht
  | D n => exact poincare_D n ht | E6 => exact poincare_E6 ht | E7 => exact poincare_E7 ht
  | E8 => exact poincare_E8 ht | F4 => exact poincare_F4 ht | G2 => exact poincare_G2 ht

end TauCeti.DynkinType

namespace RootPairing.Base

/-- **Solomon's Theorem** for any finite reduced crystallographic root system of valid Cartan type:
the Poincaré polynomial of `TauCeti.weylCoxeterSystem P b` equals `∏ i, [eᵢ + 1]_X`. -/
theorem poincarePolynomial_weylCoxeterSystem {ι R M N : Type*} [CommRing R] [CharZero R]
    [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
    (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid) (hcart : TauCeti.HasCartanType P b t) :
    let _ := P.finite_weylGroup_of_base b
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b) =
      ∏ i : Fin t.rank, QAnalogue.polyQInt ℤ (t.exponent i + 1) := by
  intro _; let _ := (t.rationalRootSystem ht).finite_weylGroup_of_base (t.rationalBase ht)
  rw [poincarePolynomial_weyl_transfer P b (t.rationalRootSystem ht) (t.rationalBase ht) hcart
    (t.hasCartanType_rationalRootSystem ht)]
  exact t.simplyConnected_poincarePolynomial_weylCoxeterSystem ht

/-- **Cleared-Denominator Solomon–Macdonald Identity**: for any commutative ring `R'` and `q : R'`,
`(q - 1) ^ r * aeval q (poincarePolynomial (weylCoxeterSystem P b)) = ∏ i, (q ^ (eᵢ + 1) - 1)`. -/
theorem macdonald_eq_aeval_poincarePolynomial_cleared {ι R M N : Type*} [CommRing R] [CharZero R]
    [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
    (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid) (hcart : TauCeti.HasCartanType P b t)
    {R' : Type*} [CommRing R'] (q : R') :
    let _ := P.finite_weylGroup_of_base b
    (q - 1) ^ t.rank *
        Polynomial.aeval q (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b)) =
      ∏ i : Fin t.rank, (q ^ (t.exponent i + 1) - 1) := by
  intro _; rw [poincarePolynomial_weylCoxeterSystem P b ht hcart, map_prod]
  simp only [QAnalogue.aeval_polyQInt]
  rw [show (q - 1) ^ t.rank = ∏ _ : Fin t.rank, (q - 1) by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm, QAnalogue.qInt_mul_sub_one]

/-- **Solomon–Macdonald Identity (Field Form)**: over any field `F` and `q : F` with `q ^ n ≠ 1`
for `n ≥ 1`, equates the evaluated Poincaré polynomial, both exponent `q`-products, and
Macdonald's positive-root height product. -/
theorem aeval_poincarePolynomial_eq_macdonald {ι R M N : Type*} [CommRing R] [CharZero R]
    [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid) (hcart : TauCeti.HasCartanType P b t)
    {F : Type*} [Field F] {q : F} (hq : ∀ n : ℕ, 1 ≤ n → q ^ n ≠ 1) :
    let _ := P.finite_weylGroup_of_base b
    Polynomial.aeval q (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b)) =
        ∏ i : Fin t.rank, (1 - q ^ (t.exponent i + 1)) / (1 - q) ∧
      Polynomial.aeval q (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b)) =
        ∏ i : Fin t.rank, (q ^ (t.exponent i + 1) - 1) / (q - 1) ∧
      Polynomial.aeval q (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b)) =
        ∏ r ∈ TauCeti.posRootsFinset P b,
          (q ^ ((b.height r).toNat + 1) - 1) / (q ^ (b.height r).toNat - 1) := by
  let _ := P.finite_weylGroup_of_base b
  have hq1 : (q - 1) ≠ 0 := sub_ne_zero.mpr (by simpa using hq 1 le_rfl)
  have hpow : Polynomial.aeval q (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b)) =
      ∏ i : Fin t.rank, (q ^ (t.exponent i + 1) - 1) / (q - 1) := by
    rw [poincarePolynomial_weylCoxeterSystem P b ht hcart, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [QAnalogue.aeval_polyQInt, eq_div_iff hq1, QAnalogue.qInt_mul_sub_one]
  have hneg : ∀ a b : F, (1 - a) / (1 - b) = (a - 1) / (b - 1) := fun a b ↦ by
    rw [← neg_sub a 1, ← neg_sub b 1, neg_div_neg_eq]
  have hflip : ∏ i : Fin t.rank, (1 - q ^ (t.exponent i + 1)) / (1 - q) =
      ∏ i : Fin t.rank, (q ^ (t.exponent i + 1) - 1) / (q - 1) :=
        Finset.prod_congr rfl fun _ _ ↦ hneg _ _
  exact ⟨hpow.trans hflip.symm, hpow, hpow.trans (hflip.symm.trans
    ((macdonald_q_prod_eq P b ht hcart hq).trans (Finset.prod_congr rfl fun _ _ ↦ hneg _ _)))⟩
end RootPairing.Base

/-! ## Non-Degenerate Positive Witnesses -/

namespace TauCeti.DynkinType
private lemma witness_eval_one (t : DynkinType) (ht : t.Valid) {r : ℕ} (hr : t.rank = r) (n : ℤ)
    (hn : ∏ i : Fin r, ((t.exponent (Fin.cast hr.symm i) : ℤ) + 1) = n) :
    let _ := (t.rationalRootSystem ht).finite_weylGroup_of_base (t.rationalBase ht)
    (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem
      (t.rationalRootSystem ht) (t.rationalBase ht))).eval 1 = n := by
  intro _; rw [simplyConnected_poincarePolynomial_weylCoxeterSystem t ht, Polynomial.eval_prod]
  simp only [QAnalogue.eval_polyQInt, QAnalogue.qInt_one_left, Nat.cast_add, Nat.cast_one]
  exact (Fintype.prod_equiv (Fin.castOrderIso hr).toEquiv _ _ fun _ ↦ rfl).trans hn
/-- Non-degenerate witness on `A₃` (rank `3`, Weyl group order `24`). -/
theorem witness_solomonPoincare_A3 :
    let ht : (A 3).Valid := by decide
    let _ := ((A 3).rationalRootSystem ht).finite_weylGroup_of_base ((A 3).rationalBase ht)
    (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem ((A 3).rationalRootSystem ht)
      ((A 3).rationalBase ht))).eval 1 = 24 := witness_eval_one _ _ (rank_A 3) 24 (by decide)
/-- Non-degenerate witness on `B₃` (rank `3`, Weyl group order `48`). -/
theorem witness_solomonPoincare_B3 :
    let ht : (B 3).Valid := by decide
    let _ := ((B 3).rationalRootSystem ht).finite_weylGroup_of_base ((B 3).rationalBase ht)
    (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem ((B 3).rationalRootSystem ht)
      ((B 3).rationalBase ht))).eval 1 = 48 := witness_eval_one _ _ (rank_B 3) 48 (by decide)
/-- Non-degenerate witness on `D₄` (rank `4`, Weyl group order `192`). -/
theorem witness_solomonPoincare_D4 :
    let ht : (D 4).Valid := by decide
    let _ := ((D 4).rationalRootSystem ht).finite_weylGroup_of_base ((D 4).rationalBase ht)
    (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem ((D 4).rationalRootSystem ht)
      ((D 4).rationalBase ht))).eval 1 = 192 := witness_eval_one _ _ (rank_D 4) 192 (by decide)
/-- Non-degenerate witness on `G₂` (rank `2`, Weyl group order `12`). -/
theorem witness_solomonPoincare_G2 :
    let _ := (G2.rationalRootSystem valid_G2).finite_weylGroup_of_base (G2.rationalBase valid_G2)
    (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem (G2.rationalRootSystem valid_G2)
      (G2.rationalBase valid_G2))).eval 1 = 12 := witness_eval_one _ _ rank_G2 12 (by decide)
/-- Non-degenerate witness on `F₄` (rank `4`, Weyl group order `1152`). -/
theorem witness_solomonPoincare_F4 :
    let _ := (F4.rationalRootSystem valid_F4).finite_weylGroup_of_base (F4.rationalBase valid_F4)
    (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem (F4.rationalRootSystem valid_F4)
      (F4.rationalBase valid_F4))).eval 1 = 1152 := witness_eval_one _ _ rank_F4 1152 (by decide)
/-- Non-degenerate witness on `E₆` (rank `6`, Weyl group order `51840`). -/
theorem witness_solomonPoincare_E6 :
    let _ := (E6.rationalRootSystem valid_E6).finite_weylGroup_of_base (E6.rationalBase valid_E6)
    (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem (E6.rationalRootSystem valid_E6)
      (E6.rationalBase valid_E6))).eval 1 = 51840 :=
  witness_eval_one _ _ rank_E6 51840 (by decide)
end TauCeti.DynkinType
