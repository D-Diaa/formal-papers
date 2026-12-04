/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SignatureClifford
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm

/-!
# Exterior Hodge Star Identification and Middle-Degree Supertrace

Identifies `signatureChirality k = (-1)^k c_0 ⋯ c_{4k-1}` on `ExteriorSpace (4 * k)` with
`Orientation.formHodgeStar` on middle-degree `2k`-forms, and proves that for every
degree-preserving endomorphism `T` of `ExteriorSpace (4 * k)`,
`tr_{Λ^{2k}}(⋆ ∘ T^{(2k)}) = tr_{Λ•}(τ * T)`.

## Main declarations

- `TauCeti.cliffLProd_univ_extBasis`, `TauCeti.signatureChirality_extBasis_middle`:
  exact action of `signatureChirality k` on basis elements of degree `2k`.
- `TauCeti.formToExt`, `TauCeti.extToForm`: isometric embedding and projection between
  alternating `p`-forms `V [⋀^Fin p]→L[ℝ] ℝ` and `ExteriorSpace n`.
- `TauCeti.formToExt_formHodgeStar`: intertwining of `Orientation.formHodgeStar` with
  `signatureChirality k` on `2k`-forms.
- `TauCeti.trace_formHodgeStar_comp_eq_trace_signatureChirality`: equality of middle-degree
  Hodge trace and full exterior Berezin supertrace.
-/

public section

noncomputable section

open Module Finset
open scoped InnerProductSpace Matrix

namespace TauCeti

/-! ### 1. Action of `signatureChirality` on `extBasis` -/

/-- Exact sign of `cliffLProd Finset.univ` acting on `extBasis S`. -/
theorem cliffLProd_univ_extBasis {n : ℕ} (S : Finset (Fin n)) :
    cliffLProd Finset.univ (extBasis S) =
      ((-1 : ℝ) ^ S.card * ∏ i : Fin n, koszulSign S i) • extBasis Sᶜ := by
  have haux : ∀ (m : ℕ) (hm : m ≤ n) (T : Finset (Fin n)),
      (((Finset.univ.filter fun i : Fin n ↦ i.1 < m).sort (· ≤ ·)).map cliffL).prod (extBasis T) =
        ((-1 : ℝ) ^ (T.filter fun i : Fin n ↦ i.1 < m).card *
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), koszulSign T i) •
          extBasis (symmDiff T (Finset.univ.filter fun i : Fin n ↦ i.1 < m)) := by
    intro m
    induction m with
    | zero =>
      intro _ T
      have hsd : symmDiff T (∅ : Finset (Fin n)) = T := by ext x; simp [mem_symmDiff]
      have hempty : (Finset.univ.filter fun i : Fin n ↦ i.1 < 0) = ∅ := by ext i; simp
      have hemptyT : (T.filter fun i : Fin n ↦ i.1 < 0) = ∅ := by ext i; simp
      rw [hempty, hemptyT, hsd]
      simp
    | succ m ih =>
      intro hm T
      let i₀ : Fin n := ⟨m, hm⟩
      let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < m
      let A' : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < m + 1
      have hA' : A' = insert i₀ A := by
        ext i; simp only [A', A, i₀, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      have hi₀A : i₀ ∉ A := by simp [A, i₀]
      have hsort : A'.sort (· ≤ ·) = A.sort (· ≤ ·) ++ [i₀] := by
        apply sort_eq_of_perm_pairwise
        · refine (List.perm_ext_iff_of_nodup
            (List.nodup_append.mpr ⟨A.sort_nodup (· ≤ ·), List.nodup_singleton i₀,
              fun x hx y hy ↦ by
                rw [List.mem_singleton.mp hy, mem_sort] at *
                intro heq; exact hi₀A (heq ▸ hx)⟩)
            (Finset.nodup_toList _)).mpr fun x ↦ ?_
          simp [hA', mem_sort, or_comm]
        · rw [List.pairwise_append]
          refine ⟨A.pairwise_sort (· ≤ ·), List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
          rw [List.mem_singleton.mp hy]
          have hxA := (mem_sort (· ≤ ·)).mp hx
          simp only [A, mem_filter, mem_univ, true_and] at hxA
          exact Fin.le_def.mpr (le_of_lt hxA)
      let T' : Finset (Fin n) := symmDiff T {i₀}
      have hT'_lt : ∀ i ∈ A, koszulSign T' i = koszulSign T i := by
        intro i hi
        have him : i.1 < m := (mem_filter.mp hi).2
        rw [koszulSign_def, koszulSign_def]
        congr 2
        ext j
        simp only [T', mem_filter, mem_symmDiff, mem_singleton]
        refine ⟨fun ⟨hj, hji⟩ ↦ ⟨?_, hji⟩, fun ⟨hj, hji⟩ ↦ ⟨Or.inl ⟨hj, ?_⟩, hji⟩⟩
        · exact hj.elim And.left fun h ↦ False.elim (by
            have h1 : j.1 = m := congrArg Fin.val h.1
            have h2 : j.1 < i.1 := hji
            omega)
        · intro heq
          have h1 : j.1 = m := congrArg Fin.val heq
          have h2 : j.1 < i.1 := hji
          omega
      have hT'_filt :
          T'.filter (fun i : Fin n ↦ i.1 < m) = T.filter (fun i : Fin n ↦ i.1 < m) := by
        ext j
        simp only [T', mem_filter, mem_symmDiff, mem_singleton]
        refine ⟨fun ⟨hj, hjm⟩ ↦ ⟨?_, hjm⟩, fun ⟨hj, hjm⟩ ↦ ⟨Or.inl ⟨hj, ?_⟩, hjm⟩⟩
        · exact hj.elim And.left fun h ↦ False.elim (by
            have : j.1 = m := congrArg Fin.val h.1; omega)
        · intro heq; have : j.1 = m := congrArg Fin.val heq; omega
      have hT_filt' : (T.filter fun i : Fin n ↦ i.1 < m + 1) =
          if i₀ ∈ T then insert i₀ (T.filter fun i : Fin n ↦ i.1 < m)
          else T.filter fun i : Fin n ↦ i.1 < m := by
        split_ifs with hi₀T
        · ext j; simp only [mem_filter, mem_insert]
          refine ⟨fun ⟨hj, hjm⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | heq
            · exact Or.inr ⟨hj, hlt⟩
            · exact Or.inl (Fin.ext (by simpa [i₀] using heq))
          · rcases h with rfl | ⟨hj, hjm⟩
            · exact ⟨hi₀T, by simp [i₀]⟩
            · exact ⟨hj, by omega⟩
        · ext j; simp only [mem_filter]
          refine ⟨fun ⟨hj, hjm⟩ ↦ ⟨hj, ?_⟩, fun ⟨hj, hjm⟩ ↦ ⟨hj, by omega⟩⟩
          by_contra hge
          have hjeq : j = i₀ := Fin.ext (by simp only [i₀]; omega)
          exact hi₀T (hjeq ▸ hj)
      have hsd : symmDiff T' A = symmDiff T A' := by
        rw [hA', show insert i₀ A = symmDiff {i₀} A by
          ext x; simp only [mem_insert, mem_symmDiff, mem_singleton]
          by_cases hx : x = i₀
          · rw [hx]; simp [hi₀A]
          · simp [hx]]
        exact symmDiff_assoc T {i₀} A
      change (((A'.sort (· ≤ ·)).map cliffL).prod) (extBasis T) = _
      rw [hsort, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        mul_apply_eq_comp, cliffL_extBasis, map_smul]
      change _ • (((A.sort (· ≤ ·)).map cliffL).prod) (extBasis T') = _
      rw [ih (Nat.le_of_succ_le hm) T', smul_smul, hT'_filt, hsd]
      congr 1
      change _ = (-1 : ℝ) ^ (T.filter fun i : Fin n ↦ i.1 < m + 1).card *
        ∏ i ∈ A', koszulSign T i
      rw [prod_congr rfl hT'_lt, hA', prod_insert hi₀A, hT_filt']
      split_ifs with hi₀T
      · have hnot : i₀ ∉ T.filter (fun i : Fin n ↦ i.1 < m) := by simp [i₀]
        rw [card_insert_of_notMem hnot, pow_succ']; ring
      · ring
  have h := haux n le_rfl S
  have huniv : (Finset.univ.filter fun i : Fin n ↦ i.1 < n) = Finset.univ := by
    ext i; simp
  have hS : (S.filter fun i : Fin n ↦ i.1 < n) = S := by
    ext i; simp
  have hcompl : symmDiff S (Finset.univ : Finset (Fin n)) = Sᶜ := by
    ext i; simp [mem_symmDiff]
  rw [huniv, hS, hcompl] at h
  rw [cliffLProd_def]
  exact h

/-- Count of inversions `|{(a, b) ∈ S × T : b < a}|`. -/
def invCount {n : ℕ} (S T : Finset (Fin n)) : ℕ :=
  ((S ×ˢ T).filter fun p ↦ p.2 < p.1).card

theorem invCount_def {n : ℕ} (S T : Finset (Fin n)) :
    invCount S T = ((S ×ˢ T).filter fun p ↦ p.2 < p.1).card := by rfl

theorem prod_koszulSign_eq_neg_one_pow {n : ℕ} (S : Finset (Fin n)) :
    (∏ i : Fin n, koszulSign S i) =
      (-1 : ℝ) ^ (S.card * (S.card - 1) / 2 + ((S ×ˢ Sᶜ).filter fun p ↦ p.1 < p.2).card) := by
  simp only [koszulSign_def, prod_pow_eq_pow_sum]
  congr 1
  have hsplit : ∑ i : Fin n, (S.filter (· < i)).card =
      ∑ i ∈ S, (S.filter (· < i)).card + ∑ i ∈ Sᶜ, (S.filter (· < i)).card := by
    rw [← sum_union disjoint_compl_right, union_compl]
  rw [hsplit]
  congr 1
  · have hdiag : 2 * ∑ i ∈ S, (S.filter (· < i)).card = S.card * (S.card - 1) := by
      have hpair : ∑ i ∈ S, (S.filter (· < i)).card =
          ((S ×ˢ S).filter fun p ↦ p.1 < p.2).card := by
        rw [card_eq_sum_ones, sum_filter, sum_product_right]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [card_eq_sum_ones, sum_filter]
      have hgt : ((S ×ˢ S).filter fun p ↦ p.2 < p.1).card =
          ((S ×ˢ S).filter fun p ↦ p.1 < p.2).card := by
        refine card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
          (fun p hp ↦ ⟨(p.2, p.1), ?_, by simp⟩)
        · simp only [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · simp only [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      have hoff : ((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2).card =
          ((S ×ˢ S).filter fun p ↦ p.1 < p.2).card +
            ((S ×ˢ S).filter fun p ↦ p.2 < p.1).card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext p; simp only [mem_filter, mem_union, mem_product]
          exact ⟨fun ⟨hp, hne⟩ ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inl ⟨hp, h⟩)
            (fun h ↦ Or.inr ⟨hp, h⟩), fun h ↦ h.elim (fun ⟨hp, hlt⟩ ↦ ⟨hp, ne_of_lt hlt⟩)
            (fun ⟨hp, hgt⟩ ↦ ⟨hp, ne_of_gt hgt⟩)⟩
        · rw [disjoint_left]; intro p h1 h2
          exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have htot : ((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2).card + S.card = S.card * S.card := by
        have h1 : ((S ×ˢ S).filter fun p ↦ p.1 = p.2).card = S.card := by
          refine card_bij (fun p _ ↦ p.1) (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1)
            (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h (by
              rw [← (mem_filter.mp hp₁).2, ← (mem_filter.mp hp₂).2, h]))
            (fun a ha ↦ ⟨(a, a), by simp [ha], rfl⟩)
        have hu : ((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2) ∪ ((S ×ˢ S).filter fun p ↦ p.1 = p.2) =
            S ×ˢ S := by
          ext p; simp only [mem_union, mem_filter, mem_product]; tauto
        have hdisj : Disjoint ((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2)
            ((S ×ˢ S).filter fun p ↦ p.1 = p.2) := by
          rw [disjoint_left]; intro p h1 h2; exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
        have hcard := congrArg Finset.card hu
        rw [card_union_of_disjoint hdisj, h1, card_product] at hcard
        exact hcard
      rw [hpair]
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · have hS0 : S = ∅ := card_eq_zero.mp h0; subst hS0; simp
      · have : S.card * (S.card - 1) + S.card = S.card * S.card := by
          cases h : S.card with
          | zero => omega
          | succ m => simp [Nat.mul_succ]
        omega
    omega
  · rw [card_eq_sum_ones, sum_filter, sum_product_right]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [card_eq_sum_ones, sum_filter]

/-- On middle-degree `S` (`|S| = 2k`) in dimension `4k`, `signatureChirality k` acts with the
exact shuffle sign `(-1)^{invCount S Sᶜ}` onto `extBasis Sᶜ`. -/
theorem signatureChirality_extBasis_middle {k : ℕ} (S : Finset (Fin (4 * k)))
    (hS : S.card = 2 * k) :
    signatureChirality k (extBasis S) = (-1 : ℝ) ^ invCount S Sᶜ • extBasis Sᶜ := by
  rw [signatureChirality_def, LinearMap.smul_apply, cliffLProd_univ_extBasis, smul_smul,
    prod_koszulSign_eq_neg_one_pow, hS]
  have hcomp : Sᶜ.card = 2 * k := by
    rw [card_compl, Fintype.card_fin, hS]; omega
  have hlt_gt : ((S ×ˢ Sᶜ).filter fun p ↦ p.1 < p.2).card + invCount S Sᶜ = 4 * k * k := by
    unfold invCount
    rw [← card_union_of_disjoint]
    · have hu : ((S ×ˢ Sᶜ).filter fun p ↦ p.1 < p.2) ∪ ((S ×ˢ Sᶜ).filter fun p ↦ p.2 < p.1) =
          S ×ˢ Sᶜ := by
        ext p; simp only [mem_union, mem_filter, mem_product, mem_compl]
        refine ⟨fun h ↦ h.elim And.left And.left, fun ⟨h1, h2⟩ ↦ ?_⟩
        have hne : p.1 ≠ p.2 := fun heq ↦ h2 (heq ▸ h1)
        exact (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inl ⟨⟨h1, h2⟩, h⟩)
          (fun h ↦ Or.inr ⟨⟨h1, h2⟩, h⟩)
      rw [hu, card_product, hS, hcomp]; ring
    · rw [disjoint_left]; intro p h1 h2
      exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
  congr 1
  rw [← pow_add, ← pow_add]
  refine neg_one_pow_congr ?_
  have htri : 2 * k * (2 * k - 1) / 2 = k * (2 * k - 1) := by
    rw [mul_assoc, Nat.mul_div_right _ (by decide)]
  rw [htri]
  have hpar : Even (k + (2 * k + (k * (2 * k - 1) + 4 * k * k))) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · refine ⟨k * k + 2 * k * k + k, ?_⟩
      have h1 : k * (2 * k - 1) + k = 2 * k * k := by
        cases h : k with
        | zero => omega
        | succ m =>
          have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          rw [this]; ring
      have h2 : 4 * k * k = 4 * (k * k) := by ring
      have h3 : 2 * k * k = 2 * (k * k) := by ring
      omega
  have : k + (2 * k + (k * (2 * k - 1) + ((S ×ˢ Sᶜ).filter fun p ↦ p.1 < p.2).card)) +
      invCount S Sᶜ = k + (2 * k + (k * (2 * k - 1) + 4 * k * k)) := by omega
  exact Nat.even_add.mp (this ▸ hpar)

/-- The permutation sign on `Fin n` equals `Equiv.Perm.signAux`. -/
theorem perm_sign_eq_signAux {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp [Equiv.Perm.signAux_one]
  | swap_mul f x y hxy ih =>
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, Equiv.Perm.signAux_mul,
      Equiv.Perm.signAux_swap hxy, ih]

/-! ### 2. Identification of alternating forms with `ExteriorSpace` and Hodge star -/

section FormIdentification

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Embed alternating `p`-forms on `V` into `ExteriorSpace n` via an orthonormal basis `e`. -/
def formToExt {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ V) (p : ℕ) :
    (V [⋀^Fin p]→L[ℝ] ℝ) →ₗ[ℝ] ExteriorSpace n where
  toFun α := ∑ s : Set.powersetCard (Fin n) p,
    α (e ∘ Set.powersetCard.ofFinEmbEquiv.symm s) • extBasis s.1
  map_add' α β := by simp [add_smul, sum_add_distrib]
  map_smul' c α := by simp [smul_sum, smul_smul]

/-- Project `ExteriorSpace n` onto alternating `p`-forms on `V` via an orthonormal basis `e`. -/
def extToForm {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ V) (p : ℕ) :
    ExteriorSpace n →ₗ[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ) where
  toFun f := ∑ s : Set.powersetCard (Fin n) p,
    f s.1 • alternatingFormEquiv V p (e.exteriorPower p s)
  map_add' f g := by simp [add_smul, sum_add_distrib]
  map_smul' c f := by simp [smul_sum, smul_smul]

omit [FiniteDimensional ℝ V] in
theorem formToExt_apply_coord {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (α : V [⋀^Fin p]→L[ℝ] ℝ) (S : Finset (Fin n)) :
    formToExt e p α S = if hS : S.card = p then
      α (e ∘ Set.powersetCard.ofFinEmbEquiv.symm ⟨S, hS⟩) else 0 := by
  simp only [formToExt, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← inner_extBasis_left, inner_sum]
  simp_rw [real_inner_smul_right, inner_extBasis]
  split_ifs with hS
  · rw [sum_eq_single ⟨S, hS⟩]
    · simp
    · intro s _ hne
      have : S ≠ s.1 := fun h ↦ hne (Subtype.ext h.symm)
      simp [this]
    · intro h; exact False.elim (h (mem_univ _))
  · refine sum_eq_zero fun s _ ↦ ?_
    have : S ≠ s.1 := fun h ↦ hS (h.symm ▸ s.2)
    simp [this]

theorem formToExt_basis {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (s : Set.powersetCard (Fin n) p) :
    formToExt e p (alternatingFormEquiv V p (e.exteriorPower p s)) = extBasis s.1 := by
  ext T
  rw [formToExt_apply_coord, extBasis_apply]
  by_cases hT : T.card = p
  · simp only [hT, ↓reduceDIte]
    have ht : e.exteriorPower p ⟨T, hT⟩ =
        exteriorPower.ιMulti ℝ p (e ∘ Set.powersetCard.ofFinEmbEquiv.symm ⟨T, hT⟩) := by
      rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
        exteriorPower.basis_apply, exteriorPower.ιMulti_family, OrthonormalBasis.coe_toBasis]
    rw [alternatingFormEquiv_apply, ← ht, orthonormal_iff_ite.mp (e.exteriorPower p).orthonormal]
    by_cases hEq : s.1 = T
    · have : s = ⟨T, hT⟩ := Subtype.ext hEq
      simp [this]
    · have : s ≠ ⟨T, hT⟩ := fun h ↦ hEq (congrArg Subtype.val h)
      simp [this, hEq]
  · simp only [hT, ↓reduceDIte]
    have hne : s.1 ≠ T := fun h ↦ hT (h ▸ s.2)
    simp [hne]

theorem extToForm_extBasis {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (S : Finset (Fin n)) :
    extToForm e p (extBasis S) = if hS : S.card = p then
      alternatingFormEquiv V p (e.exteriorPower p ⟨S, hS⟩) else 0 := by
  simp only [extToForm, LinearMap.coe_mk, AddHom.coe_mk, extBasis_apply]
  split_ifs with hS
  · rw [sum_eq_single ⟨S, hS⟩]
    · simp
    · intro s _ hne
      have : S ≠ s.1 := fun h ↦ hne (Subtype.ext h.symm)
      simp [this]
    · intro h; exact False.elim (h (mem_univ _))
  · refine sum_eq_zero fun s _ ↦ ?_
    have : S ≠ s.1 := fun h ↦ hS (h ▸ s.2)
    simp [this]

@[simp]
theorem extToForm_formToExt {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (α : V [⋀^Fin p]→L[ℝ] ℝ) : extToForm e p (formToExt e p α) = α := by
  let b := (e.exteriorPower p).toBasis.map (alternatingFormEquiv V p)
  have hbasis : ∀ s : Set.powersetCard (Fin n) p, extToForm e p (formToExt e p (b s)) = b s := by
    intro s
    simp only [b, Basis.map_apply, OrthonormalBasis.coe_toBasis]
    rw [formToExt_basis, extToForm_extBasis]
    have hs : s.1.card = p := s.2
    simp [hs]
  rw [← b.sum_repr α, map_sum, map_sum]
  exact sum_congr rfl fun s _ ↦ by rw [map_smul, map_smul, hbasis s]

theorem inner_formToExt {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (α β : V [⋀^Fin p]→L[ℝ] ℝ) :
    ⟪formToExt e p α, formToExt e p β⟫_ℝ = alternatingFormInner V p α β := by
  rw [alternatingFormInner_eq_sum e]
  simp only [formToExt, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, inner_extBasis]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_eq_single s]
  · simp [mul_comm]
  · intro t _ hne
    have : t.1 ≠ s.1 := fun h ↦ hne (Subtype.ext h)
    simp [this]
  · intro h; exact False.elim (h (mem_univ _))

/-- On middle-degree `2k`-forms, `formToExt` intertwines `o.formHodgeStar` with
`signatureChirality k` whenever `e` is a positively oriented orthonormal basis. -/
theorem formToExt_formHodgeStar {k : ℕ} [Fact (finrank ℝ V = 4 * k)]
    (o : Orientation ℝ V (Fin (4 * k)))
    (e : OrthonormalBasis (Fin (4 * k)) ℝ V) (he : o.volumeForm e = 1)
    (hkk : 2 * k + 2 * k = finrank ℝ V) (α : V [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    formToExt e (2 * k) (o.formHodgeStar hkk α) =
      signatureChirality k (formToExt e (2 * k) α) := by
  let b := (e.exteriorPower (2 * k)).toBasis.map (alternatingFormEquiv V (2 * k))
  have hbasis : ∀ s : Set.powersetCard (Fin (4 * k)) (2 * k),
      formToExt e (2 * k) (o.formHodgeStar hkk (b s)) =
        signatureChirality k (formToExt e (2 * k) (b s)) := by
    intro s
    simp only [b, Basis.map_apply, OrthonormalBasis.coe_toBasis]
    rw [formToExt_basis, signatureChirality_extBasis_middle s.1 s.2]
    have hs_eq : e.exteriorPower (2 * k) s =
        exteriorPower.ιMulti ℝ (2 * k) (e ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
      rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
        exteriorPower.basis_apply, exteriorPower.ιMulti_family, OrthonormalBasis.coe_toBasis]
    have hcomp_card : s.1ᶜ.card = 2 * k := by
      rw [card_compl, Fintype.card_fin, s.2]; omega
    ext T
    rw [formToExt_apply_coord, PiLp.smul_apply, smul_eq_mul, extBasis_apply]
    by_cases hT : T.card = 2 * k
    · simp only [hT, ↓reduceDIte, hs_eq,
        Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply]
      let u := Set.powersetCard.ofFinEmbEquiv.symm s
      let w := Set.powersetCard.ofFinEmbEquiv.symm ⟨T, hT⟩
      let f : Fin (4 * k) → Fin (4 * k) :=
        Fin.append (fun i ↦ u i) (fun j ↦ w j) ∘ Fin.cast (by omega)
      have hvol_eq : o.volumeForm
          (Fin.append (e ∘ u) (e ∘ w) ∘
            Fin.cast (hkk.trans (Fact.out : finrank ℝ V = 4 * k)).symm) =
          o.volumeForm (e ∘ f) := by
        congr 1; ext i; simp only [Function.comp_def, f]
        refine Fin.addCases (fun a ↦ by simp) (fun b ↦ by rw [Fin.append_right, Fin.append_right])
          (Fin.cast _ i)
      rw [hvol_eq]
      by_cases hTc : s.1ᶜ = T
      · subst hTc
        simp only [↓reduceIte, mul_one]
        have hu_mem : ∀ a, u a ∈ s.1 := fun a ↦
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (u a)).mp
            (Set.mem_range_self a)
        have hw_mem : ∀ b, w b ∈ s.1ᶜ := fun b ↦
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨s.1ᶜ, hT⟩ (w b)).mp
            (Set.mem_range_self b)
        have hbij : Function.Bijective f := by
          refine Finite.injective_iff_bijective.mp ?_
          intro x y hxy
          have hcast : Fin.cast (by omega : 4 * k = 2 * k + 2 * k) x =
              Fin.cast (by omega : 4 * k = 2 * k + 2 * k) y := by
            change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast _ x) =
              Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast _ y) at hxy
            revert hxy
            refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) (Fin.cast (by omega) x)
            · refine Fin.addCases (fun a' h ↦ ?_) (fun b' h ↦ ?_) (Fin.cast (by omega) y)
              · simp only [Fin.append_left] at h
                exact congrArg (Fin.castAdd (2 * k)) (u.injective h)
              · simp only [Fin.append_left, Fin.append_right] at h
                exact False.elim ((mem_compl.mp (hw_mem b')) (h ▸ hu_mem a))
            · refine Fin.addCases (fun a' h ↦ ?_) (fun b' h ↦ ?_) (Fin.cast (by omega) y)
              · simp only [Fin.append_left, Fin.append_right] at h
                exact False.elim ((mem_compl.mp (hw_mem b)) (h.symm ▸ hu_mem a'))
              · simp only [Fin.append_right] at h
                exact congrArg (Fin.natAdd (2 * k)) (w.injective h)
          exact Fin.ext (by simpa [Fin.ext_iff] using hcast)
        let σ : Equiv.Perm (Fin (4 * k)) := Equiv.ofBijective f hbij
        have hperm : o.volumeForm (e ∘ f) = (Equiv.Perm.sign σ : ℝ) * o.volumeForm e := by
          have h := o.volumeForm.map_perm e σ
          simpa [σ, Units.smul_def, zsmul_eq_mul] using h
        rw [hperm, he, mul_one, perm_sign_eq_signAux]
        unfold Equiv.Perm.signAux
        rw [show (((∏ x ∈ Equiv.Perm.finPairsLT (4 * k),
            (if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1)) : ℤˣ) : ℤ) =
            ∏ x ∈ Equiv.Perm.finPairsLT (4 * k),
              (((if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1) : ℤˣ) : ℤ) from
          map_prod (Units.coeHom ℤ) _ _, Int.cast_prod]
        have hprod_ite :
            (∏ x ∈ Equiv.Perm.finPairsLT (4 * k),
              ((if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1 : ℤˣ) : ℝ)) =
            (-1 : ℝ) ^ ((Equiv.Perm.finPairsLT (4 * k)).filter fun x ↦ σ x.1 ≤ σ x.2).card := by
          rw [← prod_filter_mul_prod_filter_not (Equiv.Perm.finPairsLT (4 * k))
            (fun x ↦ σ x.1 ≤ σ x.2)]
          have h1 : (∏ x ∈ (Equiv.Perm.finPairsLT (4 * k)).filter fun x ↦ σ x.1 ≤ σ x.2,
              ((if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1 : ℤˣ) : ℝ)) =
              ∏ _x ∈ (Equiv.Perm.finPairsLT (4 * k)).filter fun x ↦ σ x.1 ≤ σ x.2, (-1 : ℝ) :=
            prod_congr rfl fun x hx ↦ by simp [(mem_filter.mp hx).2]
          have h2 : (∏ x ∈ (Equiv.Perm.finPairsLT (4 * k)).filter fun x ↦ ¬ σ x.1 ≤ σ x.2,
              ((if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1 : ℤˣ) : ℝ)) =
              ∏ _x ∈ (Equiv.Perm.finPairsLT (4 * k)).filter fun x ↦ ¬ σ x.1 ≤ σ x.2, (1 : ℝ) :=
            prod_congr rfl fun x hx ↦ by simp [(mem_filter.mp hx).2]
          rw [h1, h2, prod_const, prod_const_one, mul_one]
        rw [hprod_ite]
        congr 1
        unfold invCount
        refine card_bij
          (fun x _ ↦ (σ x.2, σ x.1))
          (fun x hx ↦ ?_)
          (fun x₁ _ x₂ _ h ↦ ?_)
          (fun p hp ↦ ?_)
        · obtain ⟨hpair, hle⟩ := mem_filter.mp hx
          have hlt : x.2 < x.1 := Equiv.Perm.mem_finPairsLT.mp hpair
          have hσlt : σ x.1 < σ x.2 := lt_of_le_of_ne hle (σ.injective.ne (ne_of_gt hlt))
          have h2 : x.2.1 < 2 * k := by
            by_contra hge; push Not at hge
            have h1 : 2 * k ≤ x.1.1 := le_trans hge (le_of_lt hlt)
            let b₁ : Fin (2 * k) := ⟨x.1.1 - 2 * k, by omega⟩
            let b₂ : Fin (2 * k) := ⟨x.2.1 - 2 * k, by omega⟩
            have hf1 : σ x.1 = w b₁ := by
              change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast _ x.1) = w b₁
              rw [show Fin.cast (by omega : 4 * k = 2 * k + 2 * k) x.1 =
                  Fin.natAdd (2 * k) b₁ from Fin.ext (by simp [b₁]; omega), Fin.append_right]
            have hf2 : σ x.2 = w b₂ := by
              change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast _ x.2) = w b₂
              rw [show Fin.cast (by omega : 4 * k = 2 * k + 2 * k) x.2 =
                  Fin.natAdd (2 * k) b₂ from Fin.ext (by simp [b₂]; omega), Fin.append_right]
            rw [hf1, hf2] at hσlt
            exact lt_asymm hσlt (w.strictMono (Fin.lt_def.mpr (by simp [b₁, b₂]; omega)))
          have h1 : 2 * k ≤ x.1.1 := by
            by_contra hlt1; push Not at hlt1
            let a₁ : Fin (2 * k) := ⟨x.1.1, hlt1⟩
            let a₂ : Fin (2 * k) := ⟨x.2.1, h2⟩
            have hf1 : σ x.1 = u a₁ := by
              change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast _ x.1) = u a₁
              rw [show Fin.cast (by omega : 4 * k = 2 * k + 2 * k) x.1 =
                  Fin.castAdd (2 * k) a₁ from Fin.ext (by simp [a₁]), Fin.append_left]
            have hf2 : σ x.2 = u a₂ := by
              change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast _ x.2) = u a₂
              rw [show Fin.cast (by omega : 4 * k = 2 * k + 2 * k) x.2 =
                  Fin.castAdd (2 * k) a₂ from Fin.ext (by simp [a₂]), Fin.append_left]
            rw [hf1, hf2] at hσlt
            exact lt_asymm hσlt (u.strictMono (Fin.lt_def.mpr hlt))
          have hσ2 : σ x.2 ∈ s.1 := by
            let a₂ : Fin (2 * k) := ⟨x.2.1, h2⟩
            have hf2 : σ x.2 = u a₂ := by
              change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast _ x.2) = u a₂
              rw [show Fin.cast (by omega : 4 * k = 2 * k + 2 * k) x.2 =
                  Fin.castAdd (2 * k) a₂ from Fin.ext (by simp [a₂]), Fin.append_left]
            exact hf2 ▸ hu_mem a₂
          have hσ1 : σ x.1 ∈ s.1ᶜ := by
            let b₁ : Fin (2 * k) := ⟨x.1.1 - 2 * k, by omega⟩
            have hf1 : σ x.1 = w b₁ := by
              change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast _ x.1) = w b₁
              rw [show Fin.cast (by omega : 4 * k = 2 * k + 2 * k) x.1 =
                  Fin.natAdd (2 * k) b₁ from Fin.ext (by simp [b₁]; omega), Fin.append_right]
            exact hf1 ▸ hw_mem b₁
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hσ2, hσ1⟩, hσlt⟩
        · exact Sigma.ext (σ.injective (congrArg Prod.snd h))
            (heq_of_eq (σ.injective (congrArg Prod.fst h)))
        · obtain ⟨hp_prod, hlt⟩ := mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := mem_product.mp hp_prod
          obtain ⟨a, ha⟩ : ∃ a, u a = p.1 :=
            (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s p.1).mpr hp1
          obtain ⟨b, hb⟩ : ∃ b, w b = p.2 :=
            (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨s.1ᶜ, hT⟩ p.2).mpr hp2
          let x₁ : Fin (4 * k) := Fin.cast (by omega) (Fin.natAdd (2 * k) b)
          let x₂ : Fin (4 * k) := Fin.cast (by omega) (Fin.castAdd (2 * k) a)
          have hf1 : σ x₁ = p.2 := by
            change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast _ x₁) = p.2
            rw [show Fin.cast (by omega : 4 * k = 2 * k + 2 * k) x₁ =
                Fin.natAdd (2 * k) b from Fin.ext (by simp [x₁]), Fin.append_right, hb]
          have hf2 : σ x₂ = p.1 := by
            change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast _ x₂) = p.1
            rw [show Fin.cast (by omega : 4 * k = 2 * k + 2 * k) x₂ =
                Fin.castAdd (2 * k) a from Fin.ext (by simp [x₂]), Fin.append_left, ha]
          refine ⟨⟨x₁, x₂⟩, mem_filter.mpr ⟨Equiv.Perm.mem_finPairsLT.mpr ?_, ?_⟩, Prod.ext hf2 hf1⟩
          · exact Fin.lt_def.mpr (by simp [x₁, x₂]; omega)
          · rw [hf1, hf2]; exact le_of_lt hlt
      · simp only [hTc, ↓reduceIte, mul_zero]
        have hnotinj : ¬ Function.Injective f := by
          intro hinj
          have hdisj : Disjoint s.1 T := by
            rw [disjoint_left]
            intro a haS haT
            obtain ⟨i, hi⟩ : ∃ i, u i = a :=
              (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s a).mpr haS
            obtain ⟨j, hj⟩ : ∃ j, w j = a :=
              (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨T, hT⟩ a).mpr haT
            have h1 : f (Fin.cast (by omega) (Fin.castAdd (2 * k) i)) = a := by
              change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast _ _) = a
              rw [show Fin.cast (by omega : 4 * k = 2 * k + 2 * k)
                  (Fin.cast (by omega) (Fin.castAdd (2 * k) i)) =
                  Fin.castAdd (2 * k) i from Fin.ext (by simp), Fin.append_left, hi]
            have h2 : f (Fin.cast (by omega) (Fin.natAdd (2 * k) j)) = a := by
              change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast _ _) = a
              rw [show Fin.cast (by omega : 4 * k = 2 * k + 2 * k)
                  (Fin.cast (by omega) (Fin.natAdd (2 * k) j)) =
                  Fin.natAdd (2 * k) j from Fin.ext (by simp), Fin.append_right, hj]
            have heq := hinj (h1.trans h2.symm)
            have hval := congrArg Fin.val heq
            simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hval
            omega
          have hsub : T ⊆ s.1ᶜ := subset_compl_iff_disjoint_left.mpr hdisj
          exact hTc (eq_of_subset_of_card_le hsub (by rw [hT, hcomp_card])).symm
        obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hnotinj
        exact o.volumeForm.map_eq_zero_of_eq (e ∘ f) (by simp [hxy]) hne
    · simp only [hT, ↓reduceDIte]
      have hne : s.1ᶜ ≠ T := fun h ↦ hT (h ▸ hcomp_card)
      simp [hne]
  rw [← b.sum_repr α, map_sum, map_sum, map_sum, map_sum]
  exact sum_congr rfl fun s _ ↦ by rw [map_smul, map_smul, map_smul, map_smul, hbasis s]

/-- A degree-preserving endomorphism `T` of `ExteriorSpace (4 * k)` has supertrace
`tr_{Λ•}(τ * T)` equal to `tr_{Λ^{2k}}(⋆ ∘ T^{(2k)})`. -/
theorem trace_formHodgeStar_comp_eq_trace_signatureChirality {k : ℕ}
    [Fact (finrank ℝ V = 4 * k)] (o : Orientation ℝ V (Fin (4 * k)))
    (e : OrthonormalBasis (Fin (4 * k)) ℝ V) (he : o.volumeForm e = 1)
    (hkk : 2 * k + 2 * k = finrank ℝ V) (T : Module.End ℝ (ExteriorSpace (4 * k)))
    (hdeg : ∀ (S T' : Finset (Fin (4 * k))), S.card ≠ T'.card →
      ⟪extBasis T', T (extBasis S)⟫_ℝ = 0) :
    LinearMap.trace ℝ (V [⋀^Fin (2 * k)]→L[ℝ] ℝ)
        ((o.formHodgeStar hkk).toLinearMap ∘ₗ
          (extToForm e (2 * k) ∘ₗ T ∘ₗ formToExt e (2 * k))) =
      LinearMap.trace ℝ (ExteriorSpace (4 * k)) (signatureChirality k * T) := by
  let b := (e.exteriorPower (2 * k)).toBasis.map (alternatingFormEquiv V (2 * k))
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, trace_extEnd_eq_sum]
  have hterm : ∀ s : Set.powersetCard (Fin (4 * k)) (2 * k),
      Matrix.diag (LinearMap.toMatrix b b ((o.formHodgeStar hkk).toLinearMap ∘ₗ
        (extToForm e (2 * k) ∘ₗ T ∘ₗ formToExt e (2 * k)))) s =
      ⟪extBasis s.1, (signatureChirality k * T) (extBasis s.1)⟫_ℝ := by
    intro s
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hcoord : ∀ γ : V [⋀^Fin (2 * k)]→L[ℝ] ℝ,
        b.repr γ s = ⟪extBasis s.1, formToExt e (2 * k) γ⟫_ℝ := by
      intro γ
      have h1 : b.repr γ s = alternatingFormInner V (2 * k) (b s) γ := by
        simp only [b, Basis.map_repr, LinearEquiv.trans_apply,
          OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
          alternatingFormInner_apply, LinearEquiv.symm_apply_apply, Basis.map_apply,
          OrthonormalBasis.coe_toBasis]
      rw [h1, ← inner_formToExt e (2 * k)]
      simp only [b, Basis.map_apply, OrthonormalBasis.coe_toBasis, formToExt_basis]
    rw [hcoord, formToExt_formHodgeStar o e he hkk]
    simp only [b, Basis.map_apply, OrthonormalBasis.coe_toBasis, formToExt_basis,
      mul_apply_eq_comp]
    have hmid :
        formToExt e (2 * k) (extToForm e (2 * k) (T (extBasis s.1))) = T (extBasis s.1) := by
      ext U
      by_cases hU : U.card = 2 * k
      · have hexp : extToForm e (2 * k) (T (extBasis s.1)) =
            ∑ t : Set.powersetCard (Fin (4 * k)) (2 * k),
              (T (extBasis s.1) t.1) •
                alternatingFormEquiv V (2 * k) (e.exteriorPower (2 * k) t) := rfl
        rw [hexp, map_sum, ← inner_extBasis_left, inner_sum]
        simp_rw [map_smul, formToExt_basis, real_inner_smul_right, inner_extBasis]
        rw [sum_eq_single ⟨U, hU⟩]
        · simp
        · intro t _ hne
          have : U ≠ t.1 := fun h ↦ hne (Subtype.ext h.symm)
          simp [this]
        · intro h; exact False.elim (h (mem_univ _))
      · rw [formToExt_apply_coord, dite_eq_right hU]
        have hzero := hdeg s.1 U (by rw [s.2]; exact Ne.symm hU)
        rw [inner_extBasis_left] at hzero
        exact hzero.symm
    rw [hmid]
  rw [sum_congr rfl fun s _ ↦ hterm s]
  have hvanish : ∀ S : Finset (Fin (4 * k)), S.card ≠ 2 * k →
      ⟪extBasis S, (signatureChirality k * T) (extBasis S)⟫_ℝ = 0 := by
    intro S hS
    rw [mul_apply_eq_comp, signatureChirality_def, LinearMap.smul_apply, real_inner_smul_right]
    have hinner : ⟪extBasis S, cliffLProd Finset.univ (T (extBasis S))⟫_ℝ = 0 := by
      have hexp :
          T (extBasis S) = ∑ U : Finset (Fin (4 * k)), (T (extBasis S) U) • extBasis U := by
        ext V
        rw [← inner_extBasis_left, ← inner_extBasis_left, inner_sum]
        simp [real_inner_smul_right, inner_extBasis_left]
      rw [hexp, map_sum, inner_sum]
      refine sum_eq_zero fun U _ ↦ ?_
      rw [map_smul, cliffLProd_univ_extBasis, smul_smul, real_inner_smul_right, inner_extBasis]
      by_cases hSU : S = Uᶜ
      · have hcard : S.card ≠ U.card := by
          have hle : U.card ≤ 4 * k := by simpa using card_le_univ U
          have : S.card + U.card = 4 * k := by rw [hSU, card_compl, Fintype.card_fin]; omega
          omega
        have hTU : T (extBasis S) U = 0 := by
          have h0 := hdeg S U hcard
          rwa [inner_extBasis_left] at h0
        simp [hTU]
      · simp [hSU]
    rw [hinner, mul_zero]
  rw [← sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin (4 * k)) ↦ S.card = 2 * k),
    sum_eq_zero (fun S hS ↦ hvanish S (mem_filter.mp hS).2), add_zero]
  refine sum_bij (fun (s : Set.powersetCard (Fin (4 * k)) (2 * k)) _ ↦ s.1)
    (fun s _ ↦ mem_filter.mpr ⟨mem_univ _, s.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun S hS ↦ ⟨⟨S, (mem_filter.mp hS).2⟩, mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

end FormIdentification

end TauCeti
