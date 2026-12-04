module

public import PaperLib.AlgebraicGeometry.Toric.EquivariantBundle.KlyachkoFiltration
public import TauCeti.Geometry.Toric.Algebraic.Fan.ProjectiveSpace.Basic

import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Splitting Criteria, Projective-Space Splitting, and Rank-Two Classification

This module develops the filtration-level splitting theory and classification results for Klyachko
filtrations on a finite toric fan `Φ`:

1. **Direct-sum characterization**: `isGloballySplit_iff_iso_biproduct_lineBundle` proves that
   `E.IsGloballySplit` holds iff `E ≅ ⨁ fun k ↦ lineBundle (D k)` in `KlyachkoFiltration Φ`.
2. **Low-rank and low-ray splitting**: `isGloballySplit_of_finrank_le_one`,
   `isGloballySplit_of_le_two_rays`, `isGloballySplit_projectiveLine`, and
   `isGloballySplit_of_finrank_two_of_three_compat`.
3. **Projective-space rays and Klyachko's `r < n` splitting theorem**: `projectiveSpaceRay`,
   `projectiveSpaceRayEquiv`, `rayGenerator_projectiveSpaceRay`, and
   `isGloballySplit_projectiveSpace_of_finrank_lt` (proof under standard Lean axioms via Helly-type
   induction on `r`).
4. **Rank-2 classification on 3-ray fans and counterexamples**:
   `not_isGloballySplit_iff_three_distinct_lines`, `exists_linearEquiv_map_three_distinct_lines`,
   `nonempty_iso_iff_jumpIndex_eq_of_not_isGloballySplit`,
   `not_isGloballySplit_tangent_projectivePlane`, and
   `projectiveLine_decomposable_not_iso_shift_principalDivisor`.

## Main declarations

- `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.isGloballySplit_iff_iso_biproduct_lineBundle`
- `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.isGloballySplit_of_finrank_le_one`
- `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.isGloballySplit_of_le_two_rays`
- `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.isGloballySplit_projectiveLine`
- `isGloballySplit_iff_card_lines_le_two_of_finrank_two` and
  `isGloballySplit_of_finrank_two_of_three_compat` in
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration`
- `PaperLib.AlgebraicGeometry.Toric.projectiveSpaceRay`,
  `PaperLib.AlgebraicGeometry.Toric.projectiveSpaceRayEquiv`,
  `PaperLib.AlgebraicGeometry.Toric.rayGenerator_projectiveSpaceRay`, and
  `isGloballySplit_projectiveSpace_of_finrank_lt` in
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration`
- `not_isGloballySplit_iff_three_distinct_lines` and
  `nonempty_iso_iff_jumpIndex_eq_of_not_isGloballySplit` in
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration`, together with
  `PaperLib.AlgebraicGeometry.Toric.exists_linearEquiv_map_three_distinct_lines`
- `PaperLib.AlgebraicGeometry.Toric.projectivePlaneFan`,
  `PaperLib.AlgebraicGeometry.Toric.not_isGloballySplit_tangent_projectivePlane`,
  `PaperLib.AlgebraicGeometry.Toric.projectiveLine_decomposable_not_iso_shift_principalDivisor`

## References

- A. A. Klyachko, *Equivariant bundles on toral varieties*, Math. USSR Izv. 35(2), 1990, 337–375.
- S. Payne, *Moduli of toric vector bundles*, Compositio Math. 144(5), 2008, 1199–1213.
- D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, AMS Graduate Studies in
  Mathematics 124, 2011.
-/

public section

namespace PaperLib.AlgebraicGeometry.Toric

open CategoryTheory CategoryTheory.Limits TauCeti.Toric
open scoped TensorProduct

universe u

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-! ### Helper Linear Algebra Lemmas -/

private lemma basis_mem_span_image_iff {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (S : Set ι) (k : ι) :
    b k ∈ Submodule.span ℂ (b '' S) ↔ k ∈ S :=
  ⟨fun hk ↦ (b.mem_span_image.1 hk) (by simp : k ∈ (b.repr (b k)).support),
   fun hk ↦ Submodule.subset_span ⟨k, hk, rfl⟩⟩

private lemma finrank_span_image_finset {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis (Fin n) ℂ M) (A : Finset (Fin n)) :
    Module.finrank ℂ (Submodule.span ℂ (b '' (A : Set (Fin n)))) = A.card := by
  have himg : b '' (A : Set (Fin n)) = Set.range (b ∘ (Subtype.val : A → Fin n)) := by
    ext x; simp
  rw [himg, finrank_span_eq_card (b.linearIndependent.comp Subtype.val Subtype.val_injective),
    Fintype.card_coe]

private lemma exists_basis_two_distinct_lines {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (hM : Module.finrank ℂ M = 2) {L₀ L₁ : Submodule ℂ M}
    (h0 : Module.finrank ℂ L₀ = 1) (h1 : Module.finrank ℂ L₁ = 1) (hne : L₀ ≠ L₁) :
    ∃ b : Module.Basis (Fin 2) ℂ M,
      L₀ = Submodule.span ℂ {b 0} ∧ L₁ = Submodule.span ℂ {b 1} := by
  obtain ⟨v₀, hv₀, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.finrank_eq_zero.2 (by omega : Module.finrank ℂ L₀ ≠ 0))
  obtain ⟨v₁, hv₁, hv₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.finrank_eq_zero.2 (by omega : Module.finrank ℂ L₁ ≠ 0))
  have hL0 : L₀ = Submodule.span ℂ {v₀} :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v₀ L₀).2 hv₀)
      (by rw [finrank_span_singleton hv₀_ne, h0])).symm
  have hL1 : L₁ = Submodule.span ℂ {v₁} :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v₁ L₁).2 hv₁)
      (by rw [finrank_span_singleton hv₁_ne, h1])).symm
  have hli : LinearIndependent ℂ ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc0 : c 0 = 0 := by
      by_contra h0c
      have hv0_in : v₀ ∈ L₁ := by
        rw [hL1, Submodule.mem_span_singleton]; refine ⟨-(c 0)⁻¹ * c 1, ?_⟩
        have h2 := congrArg (fun x ↦ (c 0)⁻¹ • x) (eq_neg_of_add_eq_zero_left hc)
        simp only [inv_smul_smul₀ h0c, smul_neg, smul_smul] at h2; simpa [neg_mul] using h2.symm
      exact hne (Submodule.eq_of_le_of_finrank_eq
        (by rw [hL0, Submodule.span_singleton_le_iff_mem]; exact hv0_in) (by rw [h0, h1]))
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_smul, zero_add] at hc; exact (smul_eq_zero.1 hc).resolve_right hv₁_ne
    intro k; fin_cases k
    · exact hc0
    · exact hc1
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hM])
  exact ⟨b, by simp [b, hL0], by simp [b, hL1]⟩

private lemma exists_le_isCompl_span_singleton {M : Type*} [AddCommGroup M] [Module ℂ M]
    {v : M} (W : Submodule ℂ M) (hv : v ∉ W) :
    ∃ H : Submodule ℂ M, W ≤ H ∧ IsCompl (Submodule.span ℂ {v}) H := by
  have hdisj : Disjoint (Submodule.span ℂ {v}) W := by
    rw [Submodule.disjoint_def]; intro x hxL hxW
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxL
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [inv_smul_smul₀ hc] using Submodule.smul_mem W c⁻¹ hxW) hv
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (Submodule.span ℂ {v} ⊔ W)
  refine ⟨W ⊔ Q, le_sup_left, ?_, by rw [codisjoint_iff, ← sup_assoc, hQ.sup_eq_top]⟩
  rw [Submodule.disjoint_def]; intro x hxL hxWQ
  obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.1 hxWQ
  have hq0 : q = 0 := Submodule.disjoint_def.1 hQ.disjoint q
    (by simpa using sub_mem (Submodule.mem_sup_left hxL) (Submodule.mem_sup_right hw)) hq
  rw [hq0, add_zero] at hxL ⊢; exact Submodule.disjoint_def.1 hdisj w hxL hw

private lemma exists_max_index_of_ne_zero {Φ : Fan i} (E : KlyachkoFiltration.{u} Φ)
    (ρ : Φ.Ray) {v : E.carrier} (hv : v ≠ 0) :
    ∃ c : ℤ, ∀ j : ℤ, v ∈ E.filt ρ j ↔ j ≤ c := by
  have hne : {j : ℤ | v ∈ E.filt ρ j}.Nonempty := by
    obtain ⟨a, ha⟩ := E.exhaustive ρ
    exact ⟨a, by simp only [Set.mem_ofPred_eq]; rw [ha a le_rfl]; trivial⟩
  have hbdd : BddAbove {j : ℤ | v ∈ E.filt ρ j} := by
    obtain ⟨b, hb⟩ := E.separated ρ; refine ⟨b, fun j hj ↦ ?_⟩
    simp only [Set.mem_ofPred_eq] at hj; by_contra hgt
    rw [hb j (not_le.mp hgt), Submodule.mem_bot] at hj; exact hv hj
  let c := sSup {j : ℤ | v ∈ E.filt ρ j}
  have hc : v ∈ E.filt ρ c := Int.csSup_mem hne hbdd
  exact ⟨c, fun j ↦ ⟨fun hj ↦ le_csSup hbdd hj, fun hle ↦ E.antitone_filt ρ hle hc⟩⟩

private lemma exists_basis_of_split_line {M : Type u} [AddCommGroup M] [Module ℂ M]
    {α : Type*} {n : ℕ}
    (F : α → ℤ → Submodule ℂ M) (hanti : ∀ k, Antitone (F k))
    {v : M} (hv0 : v ≠ 0) (j₀ : α → ℤ) {H : Submodule ℂ M}
    (hLH : IsCompl (Submodule.span ℂ {v}) H)
    (hvF : ∀ k, v ∈ F k (j₀ k)) (hFH : ∀ k, F k (j₀ k + 1) ≤ H)
    (bH : Module.Basis (Fin n) ℂ H)
    (hbH : ∀ k j, ∃ S : Set (Fin n), (F k j).comap H.subtype = Submodule.span ℂ (bH '' S)) :
    ∃ b : Module.Basis (Fin (n + 1)) ℂ M,
      ∀ k j, ∃ S : Set (Fin (n + 1)), F k j = Submodule.span ℂ (b '' S) := by
  let L : Submodule ℂ M := Submodule.span ℂ {v}
  let φL : ℂ ≃ₗ[ℂ] L := LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ℂ L ⟨v, Submodule.subset_span rfl⟩)
    ⟨fun c₁ c₂ h ↦ by
      have h' : c₁ • v = c₂ • v := congrArg Subtype.val h
      exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, h', sub_self])).resolve_right hv0),
     fun ⟨_, hx⟩ ↦ by
       obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
       exact ⟨c, Subtype.ext rfl⟩⟩
  let bL : Module.Basis (Fin 1) ℂ L := (Module.Basis.singleton (Fin 1) ℂ).map φL
  have hbL0 : (bL 0 : M) = v := by
    rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
    change (1 : ℂ) • v = v; exact one_smul ℂ v
  let eProd : (L × H) ≃ₗ[ℂ] M := Submodule.prodEquivOfIsCompl L H hLH
  let eIdx : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
  let b : Module.Basis (Fin (n + 1)) ℂ M := ((bL.prod bH).map eProd).reindex eIdx
  have hb_v : b (eIdx (Sum.inl 0)) = v := by simp [b, eProd, hbL0]
  have hb_H : ∀ t : Fin n, b (eIdx (Sum.inr t)) = (bH t : M) := fun t ↦ by simp [b, eProd]
  have hmapH : ∀ (S : Set (Fin n)) (w : H), w ∈ Submodule.span ℂ (bH '' S) →
      (w : M) ∈ Submodule.span ℂ (b '' (eIdx '' (Sum.inr '' S))) := fun S w hw ↦ by
    have hm : (w : M) ∈ (Submodule.span ℂ (bH '' S)).map H.subtype := ⟨w, hw, rfl⟩
    rw [Submodule.map_span] at hm; refine Submodule.span_mono ?_ hm
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨eIdx (Sum.inr t), ⟨Sum.inr t, ⟨t, ht, rfl⟩, rfl⟩, hb_H t⟩
  refine ⟨b, fun k j ↦ ?_⟩
  obtain ⟨S, hS⟩ := hbH k j
  by_cases hj : j ≤ j₀ k
  · refine ⟨insert (eIdx (Sum.inl 0)) (eIdx '' (Sum.inr '' S)), le_antisymm (fun x hx ↦ ?_) ?_⟩
    · obtain ⟨⟨l, w⟩, rfl⟩ := eProd.surjective x
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 l.2
      have hlw : eProd (l, w) = (l : M) + (w : M) := rfl; rw [hlw] at hx ⊢
      have hlF : (l : M) ∈ F k j := hc ▸ Submodule.smul_mem _ c (hanti k hj (hvF k))
      have hwF : (w : M) ∈ F k j := by simpa only [add_sub_cancel_left] using sub_mem hx hlF
      have h1 : (l : M) ∈ Submodule.span ℂ
          (b '' insert (eIdx (Sum.inl 0)) (eIdx '' (Sum.inr '' S))) :=
        hc ▸ Submodule.smul_mem _ c
          (Submodule.subset_span ⟨eIdx (Sum.inl 0), Set.mem_insert _ _, hb_v⟩)
      exact add_mem h1 (Submodule.span_mono (Set.image_mono (Set.subset_insert _ _))
        (hmapH S w (hS ▸ hwF)))
    · rw [Submodule.span_le]; rintro _ ⟨idx, hidx, rfl⟩
      rcases hidx with rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      · rw [hb_v]; exact hanti k hj (hvF k)
      · rw [hb_H]
        exact show bH t ∈ (F k j).comap H.subtype by
          rw [hS]; exact Submodule.subset_span ⟨t, ht, rfl⟩
  · refine ⟨eIdx '' (Sum.inr '' S), le_antisymm (fun x hx ↦ ?_) ?_⟩
    · have hFjH : F k j ≤ H := (hanti k (by omega : j₀ k + 1 ≤ j)).trans (hFH k)
      exact hmapH S ⟨x, hFjH hx⟩ (hS ▸ (show x ∈ F k j from hx))
    · rw [Submodule.span_le]; rintro _ ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩; rw [hb_H]
      exact show bH t ∈ (F k j).comap H.subtype by
        rw [hS]; exact Submodule.subset_span ⟨t, ht, rfl⟩

private lemma exists_basis_adapted_two_filts {M : Type u} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (F₁ F₂ : ℤ → Submodule ℂ M)
    (hanti₁ : Antitone F₁) (hexh₁ : ∃ a, ∀ j ≤ a, F₁ j = ⊤) (hsep₁ : ∃ b, ∀ j > b, F₁ j = ⊥)
    (hanti₂ : Antitone F₂) (hexh₂ : ∃ a, ∀ j ≤ a, F₂ j = ⊤) (hsep₂ : ∃ b, ∀ j > b, F₂ j = ⊥) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ M)) ℂ M,
      (∀ j : ℤ, ∃ S : Set (Fin (Module.finrank ℂ M)), F₁ j = Submodule.span ℂ (b '' S)) ∧
      (∀ j : ℤ, ∃ S : Set (Fin (Module.finrank ℂ M)), F₂ j = Submodule.span ℂ (b '' S)) := by
  classical
  suffices h : ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M],
      Module.finrank ℂ M = n → ∀ (F₁ F₂ : ℤ → Submodule ℂ M),
      Antitone F₁ → (∃ a, ∀ j ≤ a, F₁ j = ⊤) → (∃ b, ∀ j > b, F₁ j = ⊥) →
      Antitone F₂ → (∃ a, ∀ j ≤ a, F₂ j = ⊤) → (∃ b, ∀ j > b, F₂ j = ⊥) →
      ∃ b : Module.Basis (Fin n) ℂ M,
        (∀ j : ℤ, ∃ S : Set (Fin n), F₁ j = Submodule.span ℂ (b '' S)) ∧
        (∀ j : ℤ, ∃ S : Set (Fin n), F₂ j = Submodule.span ℂ (b '' S)) from
    h (Module.finrank ℂ M) M rfl F₁ F₂ hanti₁ hexh₁ hsep₁ hanti₂ hexh₂ hsep₂
  intro n; induction n with
  | zero =>
    intro M _ _ _ hdim F₁ F₂ _ _ _ _ _ _
    have _ : Subsingleton M := Module.finrank_zero_iff.1 hdim
    exact ⟨(Module.finBasis ℂ M).reindex (finCongr hdim),
      fun _ ↦ ⟨∅, Subsingleton.elim _ _⟩, fun _ ↦ ⟨∅, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    intro M _ _ _ hdim F₁ F₂ hanti₁ hexh₁ hsep₁ hanti₂ hexh₂ hsep₂
    obtain ⟨a₁, ha₁⟩ := hexh₁; obtain ⟨b₁, hb₁⟩ := hsep₁
    obtain ⟨a₂, ha₂⟩ := hexh₂; obtain ⟨b₂, hb₂⟩ := hsep₂
    have hneM : (⊤ : Submodule ℂ M) ≠ ⊥ := fun h ↦ by
      have := congrArg (fun p : Submodule ℂ M ↦ Module.finrank ℂ p) h; simp [hdim] at this
    let S : Set ℤ := {s : ℤ | ∃ j₁ j₂ : ℤ, j₁ + j₂ = s ∧ F₁ j₁ ⊓ F₂ j₂ ≠ ⊥}
    have hSne : S.Nonempty := ⟨a₁ + a₂, a₁, a₂, rfl, by
      rw [ha₁ a₁ le_rfl, ha₂ a₂ le_rfl, top_inf_eq]; exact hneM⟩
    have hSbdd : BddAbove S := ⟨b₁ + b₂, by
      rintro s ⟨j₁, j₂, rfl, hne⟩; by_contra hgt
      rcases (by omega : b₁ < j₁ ∨ b₂ < j₂) with h1 | h2
      · exact hne (by rw [hb₁ j₁ h1, bot_inf_eq])
      · exact hne (by rw [hb₂ j₂ h2, inf_bot_eq])⟩
    obtain ⟨j₁, j₂, hj_sum, hne⟩ := Int.csSup_mem hSne hSbdd
    have hmax : ∀ j₁' j₂' : ℤ, j₁ + j₂ < j₁' + j₂' → F₁ j₁' ⊓ F₂ j₂' = ⊥ := fun j₁' j₂' hlt ↦ by
      by_contra hne'; have := le_csSup hSbdd ⟨j₁', j₂', rfl, hne'⟩; omega
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hv_not_mem : v ∉ F₁ (j₁ + 1) ⊔ F₂ (j₂ + 1) := fun hmem ↦ by
      obtain ⟨u₁, hu₁, u₂, hu₂, huv⟩ := Submodule.mem_sup.1 hmem
      have hu₁_2 : u₁ ∈ F₂ j₂ := by
        have : u₁ = v - u₂ := by rw [← huv]; abel
        exact this ▸ sub_mem hv_mem.2 (hanti₂ (by omega : j₂ ≤ j₂ + 1) hu₂)
      have hu₁_zero : u₁ = 0 :=
        (Submodule.mem_bot ℂ).1 ((hmax (j₁ + 1) j₂ (by omega)) ▸ ⟨hu₁, hu₁_2⟩)
      rw [hu₁_zero, zero_add] at huv
      exact hv0 ((Submodule.mem_bot ℂ).1 ((hmax j₁ (j₂ + 1) (by omega)) ▸ ⟨hv_mem.1, huv ▸ hu₂⟩))
    obtain ⟨H, hFH, hLH⟩ := exists_le_isCompl_span_singleton (F₁ (j₁ + 1) ⊔ F₂ (j₂ + 1)) hv_not_mem
    have hL_dim : Module.finrank ℂ (Submodule.span ℂ {v}) = 1 := finrank_span_singleton hv0
    have hH_dim : Module.finrank ℂ H = n := by
      have := Submodule.finrank_add_eq_of_isCompl hLH; omega
    obtain ⟨bH, hbH₁, hbH₂⟩ := ih H hH_dim
      (fun j ↦ (F₁ j).comap H.subtype) (fun j ↦ (F₂ j).comap H.subtype)
      (fun _ _ h ↦ Submodule.comap_mono (hanti₁ h))
      ⟨a₁, fun j hj ↦ by simp [ha₁ j hj]⟩ ⟨b₁, fun j hj ↦ by simp [hb₁ j hj]⟩
      (fun _ _ h ↦ Submodule.comap_mono (hanti₂ h))
      ⟨a₂, fun j hj ↦ by simp [ha₂ j hj]⟩ ⟨b₂, fun j hj ↦ by simp [hb₂ j hj]⟩
    obtain ⟨b, hb⟩ := exists_basis_of_split_line (fun c : Bool ↦ Bool.rec F₂ F₁ c)
      (Bool.rec hanti₂ hanti₁) hv0 (fun c : Bool ↦ Bool.rec j₂ j₁ c) hLH
      (Bool.rec hv_mem.2 hv_mem.1)
      (Bool.rec (le_sup_right.trans hFH) (le_sup_left.trans hFH)) bH (Bool.rec hbH₂ hbH₁)
    exact ⟨b, hb true, hb false⟩

private lemma iInf_inf_iSup_eq_of_basis_adapted {M : Type u} [AddCommGroup M] [Module ℂ M]
    {α : Type*} {r : ℕ} (b : Module.Basis (Fin r) ℂ M)
    (P Q : α → Submodule ℂ M) (S₁ S₂ : Finset α)
    (hP : ∀ k ∈ S₁, ∃ A : Set (Fin r), P k = Submodule.span ℂ (b '' A))
    (hQ : ∀ t ∈ S₂, ∃ B : Set (Fin r), Q t = Submodule.span ℂ (b '' B)) :
    (⨅ k ∈ S₁, P k) ⊓ (⨆ t ∈ S₂, Q t) = ⨆ t ∈ S₂, (⨅ k ∈ S₁, P k) ⊓ Q t := by
  let A : Set (Fin r) := {idx | ∀ k ∈ S₁, b idx ∈ P k}
  let B : α → Set (Fin r) := fun t ↦ {idx | b idx ∈ Q t}
  have hU_span : (⨅ k ∈ S₁, P k) = Submodule.span ℂ (b '' A) := by
    ext x; rw [Submodule.mem_iInf, b.mem_span_image]
    refine ⟨fun hx idx hidx k hk ↦ ?_, fun hx k ↦ (Submodule.mem_iInf _).2 fun hk ↦ ?_⟩
    · obtain ⟨Ak, hAk⟩ := hP k hk
      have hxk : x ∈ P k := (Submodule.mem_iInf _).1 (hx k) hk
      rw [hAk, b.mem_span_image] at hxk; rw [hAk, basis_mem_span_image_iff]; exact hxk hidx
    · obtain ⟨Ak, hAk⟩ := hP k hk; rw [hAk, b.mem_span_image]
      exact fun idx hidx ↦ (basis_mem_span_image_iff b Ak idx).1 (hAk ▸ hx hidx k hk)
  have hBt_span : ∀ t ∈ S₂, Q t = Submodule.span ℂ (b '' B t) := fun t ht ↦ by
    obtain ⟨Bt, hBt⟩ := hQ t ht; rw [hBt]; congr 1; ext x; simp only [Set.mem_image]
    refine exists_congr fun idx ↦ and_congr_left fun _ ↦ ?_
    change idx ∈ Bt ↔ b idx ∈ Q t; rw [hBt, basis_mem_span_image_iff]
  refine le_antisymm (fun x ⟨hxU, hxSup⟩ ↦ ?_)
    (iSup₂_le fun t ht ↦ le_inf inf_le_left
      (inf_le_right.trans (le_iSup₂ (f := fun t (_ : t ∈ S₂) ↦ Q t) t ht)))
  have hle_sup : (⨆ t ∈ S₂, Q t) ≤ Submodule.span ℂ (b '' ⋃ t ∈ S₂, B t) :=
    iSup₂_le fun t ht ↦ by
      rw [hBt_span t ht]
      exact Submodule.span_mono (Set.image_mono (Set.subset_biUnion_of_mem ht))
  have hxSup' : x ∈ Submodule.span ℂ (b '' ⋃ t ∈ S₂, B t) := hle_sup hxSup
  have hxU' : x ∈ Submodule.span ℂ (b '' A) := hU_span ▸ hxU
  rw [b.mem_span_image] at hxU' hxSup'
  rw [← b.sum_repr x]; refine Submodule.sum_mem _ fun idx _ ↦ ?_
  by_cases hsupp : idx ∈ (b.repr x).support
  · obtain ⟨t, ht, hidx_t⟩ := Set.mem_iUnion₂.1 (hxSup' hsupp)
    refine Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem ht ⟨?_, hidx_t⟩))
    rw [hU_span]
    exact Submodule.subset_span ⟨idx, hxU' hsupp, rfl⟩
  · rw [Finsupp.notMem_support_iff.1 hsupp, zero_smul]; exact zero_mem _

private lemma exists_basis_comap_of_split_line {M : Type u} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] {α : Type*} {r : ℕ}
    (F : α → ℤ → Submodule ℂ M) (hanti : ∀ k, Antitone (F k))
    {v : M} {j : α → ℤ} {H : Submodule ℂ M} (hH_dim : Module.finrank ℂ H = r)
    (hvV : ∀ k, v ∈ F k (j k)) (hv_not_sup : v ∉ ⨆ k : α, F k (j k + 1))
    (hFH : ⨆ k : α, F k (j k + 1) ≤ H) (hLH : IsCompl (Submodule.span ℂ {v}) H)
    {k₀ : α} (B : Module.Basis (Fin (r + 1)) ℂ M)
    (hB : ∀ k ≠ k₀, ∀ t : ℤ, ∃ S : Set (Fin (r + 1)), F k t = Submodule.span ℂ (B '' S)) :
    ∃ bH : Module.Basis (Fin r) ℂ H, ∀ k ≠ k₀, ∀ t : ℤ,
      ∃ S : Set (Fin r), (F k t).comap H.subtype = Submodule.span ℂ (bH '' S) := by
  classical
  cases r with
  | zero =>
    have _ : Subsingleton H := Module.finrank_zero_iff.1 hH_dim
    exact ⟨(Module.finBasis ℂ H).reindex (finCongr hH_dim),
      fun _ _ _ ↦ ⟨∅, Subsingleton.elim _ _⟩⟩
  | succ r' =>
    have hex_a0 : ∃ a₀ ∈ (B.repr v).support, ∀ k ≠ k₀, B a₀ ∉ F k (j k + 1) := by
      by_contra hall; push Not at hall
      refine hv_not_sup (by
        rw [← B.sum_repr v]; refine Submodule.sum_mem _ fun a _ ↦ ?_
        by_cases ha : a ∈ (B.repr v).support
        · obtain ⟨k, _, hk⟩ := hall a ha
          exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem k hk)
        · rw [Finsupp.notMem_support_iff.1 ha, zero_smul]; exact zero_mem _)
    obtain ⟨a₀, ha₀_supp, ha₀_not⟩ := hex_a0
    let eProd : (Submodule.span ℂ {v} × H) ≃ₗ[ℂ] M := Submodule.prodEquivOfIsCompl _ H hLH
    let pH : M →ₗ[ℂ] H := (LinearMap.snd ℂ _ H).comp eProd.symm.toLinearMap
    have hpH_v : pH v = 0 := by
      let vl : Submodule.span ℂ {v} := ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩
      have hsym := Submodule.prodEquivOfIsCompl_symm_apply_left (Submodule.span ℂ {v}) H hLH vl
      change ((Submodule.prodEquivOfIsCompl (Submodule.span ℂ {v}) H hLH).symm (vl : M)).2 = 0
      rw [hsym]
    have hpH_H : ∀ w : H, pH (w : M) = w := fun w ↦ by
      have hsym := Submodule.prodEquivOfIsCompl_symm_apply_right (Submodule.span ℂ {v}) H hLH w
      change ((Submodule.prodEquivOfIsCompl (Submodule.span ℂ {v}) H hLH).symm (w : M)).2 = w
      rw [hsym]
    have hpH_mem : ∀ (k : α) (t : ℤ) (x : M), x ∈ F k t → pH x ∈ (F k t).comap H.subtype := by
      intro k t x hx; obtain ⟨⟨l, w⟩, rfl⟩ := eProd.surjective x
      have hpx : pH (eProd (l, w)) = w := by simp [pH]
      rw [hpx]; change (w : M) ∈ F k t
      have hlw : eProd (l, w) = (l : M) + (w : M) := rfl; rw [hlw] at hx
      by_cases ht : t ≤ j k
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 l.2
        have hlF : (l : M) ∈ F k t := hc ▸ Submodule.smul_mem _ c (hanti k ht (hvV k))
        simpa only [add_sub_cancel_left] using sub_mem hx hlF
      · have hFtH : F k t ≤ H :=
          (hanti k (by omega : j k + 1 ≤ t)).trans ((le_iSup (fun l ↦ F l (j l + 1)) k).trans hFH)
        have hlH : (l : M) ∈ H := by simpa only [add_sub_cancel_right] using sub_mem (hFtH hx) w.2
        have hl0 : (l : M) = 0 := Submodule.disjoint_def.1 hLH.disjoint l l.2 hlH
        rwa [hl0, zero_add] at hx
    have hcard_ne : Fintype.card {a : Fin (r' + 1 + 1) // a ≠ a₀} = r' + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
    let eRem : Fin (r' + 1) ≃ {a : Fin (r' + 1 + 1) // a ≠ a₀} :=
      (Fintype.equivFinOfCardEq hcard_ne).symm
    let gH : Fin (r' + 1) → H := fun t ↦ pH (B (eRem t).1)
    have hliH : LinearIndependent ℂ gH := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hmem_L : ∑ t : Fin (r' + 1), c t • B (eRem t).1 ∈ Submodule.span ℂ {v} := by
        have hp0 : ((Submodule.prodEquivOfIsCompl (Submodule.span ℂ {v}) H hLH).symm
            (∑ t : Fin (r' + 1), c t • B (eRem t).1)).2 = 0 := by
          change pH (∑ t : Fin (r' + 1), c t • B (eRem t).1) = 0
          rw [map_sum]; simpa [gH, map_smul] using hc
        exact (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero _ H hLH).1 hp0
      obtain ⟨cv, hcv⟩ := Submodule.mem_span_singleton.1 hmem_L
      have hcoeff_a0 := congrArg (fun x ↦ B.coord a₀ x) hcv
      rw [map_smul, map_sum] at hcoeff_a0
      have hlhs0 : ∑ t : Fin (r' + 1), B.coord a₀ (c t • B (eRem t).1) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by
          rw [map_smul, Module.Basis.coord_apply, B.repr_self,
            Finsupp.single_eq_of_ne (eRem t).2.symm, smul_zero]
      rw [hlhs0] at hcoeff_a0
      have hcv0 : cv = 0 := (smul_eq_zero.1 hcoeff_a0).resolve_right
        (Finsupp.mem_support_iff.1 ha₀_supp)
      rw [hcv0, zero_smul] at hcv
      have hli_sub := B.linearIndependent.comp (fun t : Fin (r' + 1) ↦ (eRem t).1)
        (Subtype.val_injective.comp eRem.injective)
      exact Fintype.linearIndependent_iff.1 hli_sub c hcv.symm
    let bH : Module.Basis (Fin (r' + 1)) ℂ H :=
      basisOfLinearIndependentOfCardEqFinrank hliH (by rw [Fintype.card_fin, hH_dim])
    have hbH_apply : ∀ t : Fin (r' + 1), bH t = pH (B (eRem t).1) := fun t ↦ by simp [bH, gH]
    refine ⟨bH, fun k hk t ↦ ?_⟩
    obtain ⟨S, hS⟩ := hB k hk t
    refine ⟨{u : Fin (r' + 1) | (eRem u).1 ∈ S}, le_antisymm (fun w hw ↦ ?_) ?_⟩
    · have hm : w ∈ (Submodule.span ℂ (B '' S)).map pH := ⟨(w : M), hS ▸ hw, hpH_H w⟩
      rw [Submodule.map_span] at hm; refine (Submodule.span_le.2 ?_) hm
      rintro _ ⟨_, ⟨a, haS, rfl⟩, rfl⟩
      by_cases haa0 : a = a₀
      · subst haa0
        have haS' : B a ∈ F k t := by rw [hS]; exact Submodule.subset_span ⟨a, haS, rfl⟩
        have ht_le : t ≤ j k := by by_contra hgt; exact ha₀_not k hk (hanti k (by omega) haS')
        have hv_in_S : ∀ a' ∈ (B.repr v).support, a' ∈ S :=
          B.mem_span_image.1 (hS ▸ hanti k ht_le (hvV k))
        have hsum_v : pH (B a) = -((B.repr v a)⁻¹ •
            ∑ a' ∈ (B.repr v).support.erase a, (B.repr v a') • pH (B a')) := by
          have h0 : ∑ a' ∈ (B.repr v).support, (B.repr v a') • pH (B a') = 0 := by
            have hsub : ∑ a' ∈ (B.repr v).support, (B.repr v a') • B a' = v := by
              have h1 : ∑ a' ∈ (B.repr v).support, (B.repr v a') • B a' =
                  ∑ a' : Fin (r' + 1 + 1), (B.repr v a') • B a' := by
                apply Finset.sum_subset (Finset.subset_univ _)
                intro x _ hx; rw [Finsupp.notMem_support_iff.1 hx, zero_smul]
              exact h1.trans (B.sum_repr v)
            simpa [map_sum, map_smul, hpH_v] using congrArg pH hsub
          have h1 := Finset.add_sum_erase (B.repr v).support
            (fun a' ↦ (B.repr v a') • pH (B a')) ha₀_supp
          rw [h0] at h1
          have h3 := congrArg (fun x ↦ (B.repr v a)⁻¹ • x) (eq_neg_of_add_eq_zero_left h1)
          simpa [inv_smul_smul₀ (Finsupp.mem_support_iff.1 ha₀_supp), smul_neg] using h3
        rw [hsum_v]
        refine neg_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a' ha' ↦ ?_))
        let u := eRem.symm ⟨a', (Finset.mem_erase.1 ha').1⟩
        have hu_eq : (eRem u).1 = a' := congrArg Subtype.val (eRem.apply_symm_apply _)
        have huS : u ∈ {u : Fin (r' + 1) | (eRem u).1 ∈ S} := by
          change (eRem u).1 ∈ S; rw [hu_eq]; exact hv_in_S a' (Finset.mem_of_mem_erase ha')
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, huS, by rw [hbH_apply, hu_eq]⟩)
      · let u := eRem.symm ⟨a, haa0⟩
        have hu_eq : (eRem u).1 = a := congrArg Subtype.val (eRem.apply_symm_apply _)
        have huS : u ∈ {u : Fin (r' + 1) | (eRem u).1 ∈ S} := by change (eRem u).1 ∈ S; rwa [hu_eq]
        exact Submodule.subset_span ⟨u, huS, by rw [hbH_apply, hu_eq]⟩
    · rw [Submodule.span_le]; rintro _ ⟨u, huS, rfl⟩; rw [hbH_apply u]
      refine hpH_mem k t (B (eRem u).1) ?_
      rw [hS]; exact Submodule.subset_span ⟨(eRem u).1, huS, rfl⟩

private lemma finrank_iInf_add_card_le_of_minimal {M : Type u} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] {α : Type*} (P : α → Submodule ℂ M)
    (J : Finset α) (hJ_min : ∀ J' : Finset α, (⨅ k ∈ J', P k) = (⨅ k ∈ J, P k) → J.card ≤ J'.card)
    (S₁ : Finset α) (hsub : S₁ ⊆ J) :
    Module.finrank ℂ (↥(⨅ k ∈ S₁, P k)) + S₁.card ≤ Module.finrank ℂ M := by
  classical
  induction S₁ using Finset.induction_on with
  | empty =>
    have htop : (⨅ k ∈ (∅ : Finset α), P k) = ⊤ := by simp
    rw [htop, finrank_top, Finset.card_empty, add_zero]
  | @insert a S₁ ha ihS =>
    have hsub' : S₁ ⊆ J := (Finset.subset_insert a S₁).trans hsub
    have hih := ihS hsub'
    have hlt : (⨅ k ∈ insert a S₁, P k) < ⨅ k ∈ S₁, P k := by
      refine lt_of_le_of_ne
        (le_iInf₂ fun k hk ↦ iInf₂_le k (Finset.mem_insert_of_mem hk)) fun heq ↦ ?_
      have haJ : a ∈ J := hsub (Finset.mem_insert_self a S₁)
      have hJ'_eq : (⨅ k ∈ J.erase a, P k) = ⨅ k ∈ J, P k := by
        refine le_antisymm (le_iInf₂ fun k hk ↦ ?_)
          (le_iInf₂ fun k hk ↦ iInf₂_le k (Finset.mem_of_mem_erase hk))
        by_cases hka : k = a
        · subst hka
          have hle1 : (⨅ l ∈ J.erase k, P l) ≤ ⨅ l ∈ S₁, P l :=
            le_iInf₂ fun l hl ↦ iInf₂_le l (Finset.mem_erase.2
              ⟨fun h ↦ ha (by subst h; exact hl), hsub' hl⟩)
          have hle2 : (⨅ l ∈ insert k S₁, P l) ≤ P k := iInf₂_le k (Finset.mem_insert_self k S₁)
          rw [heq] at hle2; exact hle1.trans hle2
        · exact iInf₂_le k (Finset.mem_erase.2 ⟨hka, hk⟩)
      have hcard_le := hJ_min (J.erase a) hJ'_eq
      have hcard_erase := Finset.card_erase_add_one haJ; omega
    have hf_lt := Submodule.finrank_lt_finrank_of_lt hlt
    rw [Finset.card_insert_of_notMem ha]; omega

private lemma card_le_finrank_of_minimal_iSup {M : Type u} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] {α : Type*} (Q : α → Submodule ℂ M)
    {v : M} (K : Finset α) (hK_min : ∀ K' : Finset α, v ∈ (⨆ t ∈ K', Q t) → K.card ≤ K'.card)
    (U : Submodule ℂ M) (hvU : v ∈ ⨆ t ∈ K, U ⊓ Q t) :
    K.card ≤ Module.finrank ℂ U := by
  classical
  obtain ⟨u, hu_sum⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ v).1 hvU
  let g : K → U := fun t ↦ ⟨(u t.1 : M), (u t.1).2.1⟩
  have hli : LinearIndependent ℂ g := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    by_contra hnot; push Not at hnot; obtain ⟨t₀, ht₀⟩ := hnot
    have hsum0 : ∑ t : K, c t • (u t.1 : M) = 0 := by simpa [g] using congrArg Subtype.val hc
    have h1 := Finset.add_sum_erase Finset.univ (fun t : K ↦ c t • (u t.1 : M)) (Finset.mem_univ t₀)
    rw [hsum0] at h1
    have hut0 : (u t₀.1 : M) =
        -((c t₀)⁻¹ • ∑ t ∈ Finset.univ.erase t₀, c t • (u t.1 : M)) := by
      have h2 := congrArg (fun x ↦ (c t₀)⁻¹ • x) (eq_neg_of_add_eq_zero_left h1)
      rw [inv_smul_smul₀ ht₀, smul_neg] at h2; exact h2
    have hv_smaller : v ∈ ⨆ t ∈ K.erase t₀.1, Q t := by
      have hv_eq : v = (u t₀.1 : M) + ∑ t ∈ K.erase t₀.1, (u t : M) := by
        rw [← hu_sum, Finset.add_sum_erase K (fun t ↦ (u t : M)) t₀.2]
      rw [hv_eq, hut0]
      refine add_mem (neg_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht ↦ ?_)))
        (Submodule.sum_mem _ fun t ht ↦ Submodule.mem_iSup_of_mem t
          (Submodule.mem_iSup_of_mem ht (u t).2.2))
      have hne : t.1 ≠ t₀.1 := fun h ↦ (Finset.mem_erase.1 ht).1 (Subtype.ext h)
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem t.1
        (Submodule.mem_iSup_of_mem (Finset.mem_erase.2 ⟨hne, t.2⟩) (u t.1).2.2))
    have hle := hK_min (K.erase t₀.1) hv_smaller
    have her := Finset.card_erase_add_one t₀.2; omega
  simpa [Fintype.card_coe] using hli.fintype_card_le_finrank

private lemma exists_min_card_finset {α : Type*} {P : Finset α → Prop} :
    ∀ (n : ℕ) (S₀ : Finset α), S₀.card = n → P S₀ →
      ∃ S : Finset α, P S ∧ ∀ S' : Finset α, P S' → S.card ≤ S'.card := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S₀ hcard hP₀
    by_cases hex : ∃ S₁ : Finset α, S₁.card < n ∧ P S₁
    · obtain ⟨S₁, hlt, hP₁⟩ := hex
      exact ih S₁.card hlt S₁ rfl hP₁
    · push Not at hex
      exact ⟨S₀, hP₀, fun S' hP' ↦ hcard ▸ by
        by_contra hlt; exact hex S' (not_le.mp hlt) hP'⟩

private lemma not_mem_iSup_of_maximal_iInf {M : Type u} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] {α : Type*} [Fintype α] {r : ℕ}
    (hdim : Module.finrank ℂ M = r + 1) (hcard : r + 1 + 1 < Fintype.card α)
    (F : α → ℤ → Submodule ℂ M) (j : α → ℤ)
    (homit : ∀ k₀ : α, ∃ b : Module.Basis (Fin (r + 1)) ℂ M,
      ∀ k ≠ k₀, ∀ t : ℤ, ∃ S : Set (Fin (r + 1)), F k t = Submodule.span ℂ (b '' S))
    (hV_disj : ∀ k : α, (⨅ l : α, F l (j l)) ⊓ F k (j k + 1) = ⊥)
    {v : M} (hvV : v ∈ ⨅ k : α, F k (j k)) (hv0 : v ≠ 0) :
    v ∉ ⨆ k : α, F k (j k + 1) := by
  classical
  intro hv_sup
  obtain ⟨J, hJ_eq, hJ_min⟩ := exists_min_card_finset
    (P := fun S ↦ (⨅ k ∈ S, F k (j k)) = ⨅ k : α, F k (j k))
    (Fintype.card α) Finset.univ Finset.card_univ (by simp)
  obtain ⟨K, hK_mem, hK_min⟩ := exists_min_card_finset
    (P := fun S ↦ v ∈ ⨆ k ∈ S, F k (j k + 1))
    (Fintype.card α) Finset.univ Finset.card_univ (by simpa using hv_sup)
  have hJK_univ : J ∪ K = Finset.univ := by
    by_contra hne_u
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : α, k₀ ∉ J ∪ K := by
      by_contra hall; push Not at hall; exact hne_u (Finset.eq_univ_iff_forall.2 hall)
    obtain ⟨b, hb⟩ := homit k₀
    have hdist := iInf_inf_iSup_eq_of_basis_adapted b (fun k ↦ F k (j k)) (fun k ↦ F k (j k + 1))
      J K (fun k hk ↦ hb k (fun h ↦ hk₀ (Finset.mem_union_left K (h ▸ hk))) (j k))
      (fun t ht ↦ hb t (fun h ↦ hk₀ (Finset.mem_union_right J (h ▸ ht))) (j t + 1))
    rw [hJ_eq, iSup₂_eq_bot.2 fun t _ ↦ hV_disj t] at hdist
    exact hv0 ((Submodule.mem_bot ℂ).1 (hdist ▸ ⟨hvV, hK_mem⟩))
  have hK_le_r : K.card ≤ r + 1 := by
    have hv_top : v ∈ ⨆ t ∈ K, (⊤ : Submodule ℂ M) ⊓ F t (j t + 1) := by simpa using hK_mem
    simpa [hdim] using card_le_finrank_of_minimal_iSup (fun k ↦ F k (j k + 1)) K hK_min ⊤ hv_top
  have hJ_sdiff_ne : (J \ K).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have hcard_eq : K.card = Fintype.card α := by
      rw [← Finset.union_eq_right.2 hempty, hJK_univ, Finset.card_univ]
    omega
  obtain ⟨a₀, ha₀⟩ := hJ_sdiff_ne
  have ha₀J : a₀ ∈ J := (Finset.mem_sdiff.1 ha₀).1
  have ha₀K : a₀ ∉ K := (Finset.mem_sdiff.1 ha₀).2
  let J₀ := J.erase a₀
  let U : Submodule ℂ M := ⨅ k ∈ J₀, F k (j k)
  have hvU : v ∈ U := by
    have hVU : (⨅ k : α, F k (j k)) ≤ U := by
      rw [← hJ_eq]; exact le_iInf₂ fun k hk ↦ iInf₂_le k (Finset.mem_of_mem_erase hk)
    exact hVU hvV
  obtain ⟨b₀, hb₀⟩ := homit a₀
  have hdist0 := iInf_inf_iSup_eq_of_basis_adapted b₀ (fun k ↦ F k (j k)) (fun k ↦ F k (j k + 1))
    J₀ K (fun k hk ↦ hb₀ k (Finset.ne_of_mem_erase hk) (j k))
    (fun t ht ↦ hb₀ t (fun h ↦ ha₀K (h ▸ ht)) (j t + 1))
  have hv_in_U_sup : v ∈ ⨆ t ∈ K, U ⊓ F t (j t + 1) := by
    rw [← hdist0]; exact ⟨hvU, hK_mem⟩
  have hK_le_U : K.card ≤ Module.finrank ℂ U :=
    card_le_finrank_of_minimal_iSup (fun k ↦ F k (j k + 1)) K hK_min U hv_in_U_sup
  have hU_le : Module.finrank ℂ U + J₀.card ≤ r + 1 := by
    rw [← hdim]
    exact finrank_iInf_add_card_le_of_minimal (fun k ↦ F k (j k)) J
      (fun J' hJ' ↦ hJ_min J' (hJ'.trans hJ_eq)) J₀ (Finset.erase_subset a₀ J)
  have hJ0_card : J₀.card + 1 = J.card := Finset.card_erase_add_one ha₀J
  have hunion_card : Fintype.card α ≤ J.card + K.card := by
    rw [← Finset.card_univ, ← hJK_univ]; exact Finset.card_union_le J K
  omega

private lemma exists_basis_adapted_of_omit_one_compat {α : Type*} [Fintype α] :
    ∀ (r : ℕ) (M : Type u) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M],
      Module.finrank ℂ M = r → r + 1 < Fintype.card α →
      ∀ (F : α → ℤ → Submodule ℂ M),
      (∀ k, Antitone (F k)) → (∀ k, ∃ a, ∀ j ≤ a, F k j = ⊤) → (∀ k, ∃ b, ∀ j > b, F k j = ⊥) →
      (∀ k₀ : α, ∃ b : Module.Basis (Fin r) ℂ M,
        ∀ k ≠ k₀, ∀ j : ℤ, ∃ S : Set (Fin r), F k j = Submodule.span ℂ (b '' S)) →
      ∃ b : Module.Basis (Fin r) ℂ M,
        ∀ k j, ∃ S : Set (Fin r), F k j = Submodule.span ℂ (b '' S) := by
  classical
  intro r; induction r with
  | zero =>
    intro M _ _ _ hdim _ F _ _ _ _
    have _ : Subsingleton M := Module.finrank_zero_iff.1 hdim
    exact ⟨(Module.finBasis ℂ M).reindex (finCongr hdim), fun _ _ ↦ ⟨∅, Subsingleton.elim _ _⟩⟩
  | succ r ih =>
    intro M _ _ _ hdim hcard F hanti hexh hsep homit
    have hneM : (⊤ : Submodule ℂ M) ≠ ⊥ := fun h ↦ by
      have := congrArg (fun p : Submodule ℂ M ↦ Module.finrank ℂ p) h; simp [hdim] at this
    choose a ha using hexh; choose b0 hb0 using hsep
    let Ssum : Set ℤ := {s : ℤ | ∃ j : α → ℤ, ∑ k : α, j k = s ∧ (⨅ k : α, F k (j k)) ≠ ⊥}
    have hSne : Ssum.Nonempty := ⟨∑ k, a k, a, rfl, by
      rw [iInf_eq_top.2 fun k ↦ ha k (a k) le_rfl]; exact hneM⟩
    have hSbdd : BddAbove Ssum := ⟨∑ k, b0 k, by
      rintro s ⟨j, rfl, hne⟩; refine Finset.sum_le_sum fun k _ ↦ ?_; by_contra hgt
      exact hne (le_bot_iff.1 ((iInf_le (fun l ↦ F l (j l)) k).trans
        (hb0 k (j k) (not_le.mp hgt)).le))⟩
    obtain ⟨j, hj_sum, hV_ne⟩ := Int.csSup_mem hSne hSbdd
    have hV_disj : ∀ k : α, (⨅ l : α, F l (j l)) ⊓ F k (j k + 1) = ⊥ := by
      intro k; by_contra hne'
      let j' : α → ℤ := Function.update j k (j k + 1)
      have hj'_eq : (⨅ l : α, F l (j' l)) = (⨅ l : α, F l (j l)) ⊓ F k (j k + 1) := by
        refine le_antisymm
          (le_inf (le_iInf fun l ↦ ?_) ((iInf_le (fun l ↦ F l (j' l)) k).trans (by simp [j'])))
          (le_iInf fun l ↦ ?_)
        · by_cases hlk : l = k
          · subst hlk
            exact (iInf_le (fun l ↦ F l (j' l)) l).trans
              (by simp only [j', Function.update_self]; exact hanti l (by omega))
          · exact (iInf_le (fun l ↦ F l (j' l)) l).trans (by simp [j', hlk])
        · by_cases hlk : l = k
          · subst hlk; simp only [j', Function.update_self]; exact inf_le_right
          · simp only [j', Function.update_of_ne hlk]
            exact inf_le_left.trans (iInf_le (fun l ↦ F l (j l)) l)
      have hsum' : ∑ l : α, j' l = (∑ l : α, j l) + 1 := by
        have h1 := Finset.add_sum_erase Finset.univ j' (Finset.mem_univ k)
        have h2 := Finset.add_sum_erase Finset.univ j (Finset.mem_univ k)
        have h3 : ∑ l ∈ Finset.univ.erase k, j' l = ∑ l ∈ Finset.univ.erase k, j l :=
          Finset.sum_congr rfl fun l hl ↦ Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _
        have h4 : j' k = j k + 1 := Function.update_self k (j k + 1) j
        omega
      have hle : ∑ l : α, j' l ≤ sSup Ssum := le_csSup hSbdd ⟨j', rfl, hj'_eq ▸ hne'⟩
      omega
    obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne
    have hv_not_sup := not_mem_iSup_of_maximal_iInf hdim hcard F j homit hV_disj hvV hv0
    obtain ⟨H, hFH, hLH⟩ := exists_le_isCompl_span_singleton (⨆ k : α, F k (j k + 1)) hv_not_sup
    have hL_dim : Module.finrank ℂ (Submodule.span ℂ {v}) = 1 := finrank_span_singleton hv0
    have hH_dim : Module.finrank ℂ H = r := by
      have := Submodule.finrank_add_eq_of_isCompl hLH; omega
    obtain ⟨bH, hbH⟩ := ih H hH_dim (by omega) (fun k t ↦ (F k t).comap H.subtype)
      (fun k _ _ h ↦ Submodule.comap_mono (hanti k h))
      (fun k ↦ ⟨a k, fun t ht ↦ by simp [ha k t ht]⟩)
      (fun k ↦ ⟨b0 k, fun t ht ↦ by simp [hb0 k t ht]⟩)
      (fun k₀ ↦ by
        obtain ⟨B, hB⟩ := homit k₀
        exact exists_basis_comap_of_split_line F hanti hH_dim
          (fun k ↦ (Submodule.mem_iInf _).1 hvV k) hv_not_sup hFH hLH B hB)
    exact exists_basis_of_split_line F hanti hv0 j hLH
      (fun k ↦ (Submodule.mem_iInf _).1 hvV k)
      (fun k ↦ (le_iSup (fun l ↦ F l (j l + 1)) k).trans hFH) bH hbH

namespace KlyachkoFiltration

variable {Φ : Fan i}

/-! ### Direct-Sum Characterization of Global Splitting -/

/-- A Klyachko filtration `E` is globally split iff it is isomorphic in `KlyachkoFiltration Φ` to a
finite biproduct of rank-one line-bundle filtrations `⨁ fun k ↦ lineBundle (D k)`. -/
theorem isGloballySplit_iff_iso_biproduct_lineBundle (E : KlyachkoFiltration.{u} Φ) :
    E.IsGloballySplit ↔
      ∃ D : Fin (Module.finrank ℂ E.carrier) → (Φ.Ray →₀ ℤ),
        Nonempty (E ≅ ⨁ fun k ↦ lineBundle.{u} (D k)) := by
  classical
  set r := Module.finrank ℂ E.carrier
  rw [isGloballySplit_iff]
  constructor
  · rintro ⟨b, hb⟩
    choose c hc using fun (k : Fin r) (ρ : Φ.Ray) ↦
      exists_max_index_of_ne_zero E ρ (b.ne_zero k)
    let D : Fin r → (Φ.Ray →₀ ℤ) := fun k ↦ Finsupp.equivFunOnFinite.symm (c k)
    have hD_apply : ∀ k ρ, D k ρ = c k ρ := fun k ρ ↦ by simp [D]
    have hfilt_eq : ∀ ρ j, E.filt ρ j = Submodule.span ℂ (b '' {k : Fin r | j ≤ D k ρ}) := by
      intro ρ j; obtain ⟨S, hS⟩ := hb ρ j
      rw [hS]; congr 1; ext v; simp only [Set.mem_image]
      refine exists_congr fun k ↦ and_congr_left fun _ ↦ ?_
      change k ∈ S ↔ j ≤ D k ρ; rw [hD_apply k ρ, ← hc k ρ, hS, basis_mem_span_image_iff]
    let π_lin : ∀ k : Fin r, E.carrier →ₗ[ℂ] (lineBundle.{u} (D k)).carrier := fun k ↦
      (ULift.moduleEquiv (R := ℂ) (M := ℂ)).symm.toLinearMap.comp (b.coord k)
    let ι_lin : ∀ k : Fin r, (lineBundle.{u} (D k)).carrier →ₗ[ℂ] E.carrier := fun k ↦
      (LinearMap.toSpanSingleton ℂ E.carrier (b k)).comp
        (ULift.moduleEquiv (R := ℂ) (M := ℂ)).toLinearMap
    let bc : Bicone (fun k : Fin r ↦ lineBundle.{u} (D k)) :=
      { pt := E
        π := fun k ↦ ⟨π_lin k, fun ρ j x hx ↦ by
          rcases hx with ⟨v, hv, rfl⟩; rw [lineBundle_filt]
          by_cases hj : j ≤ D k ρ
          · rw [ite_eq_left hj]; trivial
          · rw [ite_eq_right hj, Submodule.mem_bot]
            have hv' : v ∈ Submodule.span ℂ (b '' {k : Fin r | j ≤ D k ρ}) := hfilt_eq ρ j ▸ hv
            rw [b.mem_span_image] at hv'
            have hcoord0 : b.coord k v = 0 := by
              by_contra hne; exact hj (hv' (Finsupp.mem_support_iff.2 hne))
            change ULift.up (b.coord k v) = 0; rw [hcoord0]; rfl⟩
        ι := fun k ↦ ⟨ι_lin k, fun ρ j x hx ↦ by
          rcases hx with ⟨z, hz, rfl⟩; rw [lineBundle_filt] at hz
          by_cases hj : j ≤ D k ρ
          · rw [hfilt_eq ρ j]
            exact Submodule.smul_mem _ z.down (Submodule.subset_span ⟨k, hj, rfl⟩)
          · rw [ite_eq_right hj] at hz
            have hz0 : z = 0 := (Submodule.mem_bot ℂ).1 hz
            rw [hz0, map_zero]; exact zero_mem _⟩
        ι_π := fun k l ↦ by
          apply hom_ext; ext z; simp only [comp_toLinearMap, π_lin, ι_lin]
          by_cases hkl : k = l
          · subst hkl
            simp only [↓reduceDIte, eqToHom_refl, id_toLinearMap, LinearMap.id_apply]
            cases z with | up c =>
              change ULift.up (b.coord k (c • b k)) = ULift.up c
              rw [map_smul, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same,
                smul_eq_mul, mul_one]
          · simp only [hkl, ↓reduceDIte, zero_toLinearMap, LinearMap.zero_apply]
            change ULift.up (b.coord l (z.down • b k)) = 0
            simp [map_smul, Module.Basis.coord_apply, hkl]; rfl }
    have htotal : ∑ k : Fin r, bc.π k ≫ bc.ι k = 𝟙 E := by
      apply hom_ext; ext v
      let F : (E ⟶ E) →+ (E.carrier →ₗ[ℂ] E.carrier) :=
        { toFun := Hom.toLinearMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      have hsum_lin : (∑ k : Fin r, bc.π k ≫ bc.ι k).toLinearMap =
          ∑ k : Fin r, (bc.π k ≫ bc.ι k).toLinearMap := map_sum F _ Finset.univ
      rw [hsum_lin, LinearMap.sum_apply, id_toLinearMap, LinearMap.id_apply]
      conv_rhs => rw [← b.sum_repr v]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    exact ⟨D, ⟨biproduct.uniqueUpToIso (fun k ↦ lineBundle.{u} (D k))
      (isBilimitOfTotal bc htotal)⟩⟩
  · rintro ⟨D, ⟨e⟩⟩
    let u1 : ∀ k : Fin r, (lineBundle.{u} (D k)).carrier := fun _ ↦ ULift.up (1 : ℂ)
    let v : Fin r → E.carrier := fun k ↦
      (biproduct.ι (fun l ↦ lineBundle.{u} (D l)) k ≫ e.inv).toLinearMap (u1 k)
    let f : Fin r → (E.carrier →ₗ[ℂ] ℂ) := fun k ↦
      (ULift.moduleEquiv (R := ℂ) (M := ℂ)).toLinearMap.comp
        (e.hom ≫ biproduct.π (fun l ↦ lineBundle.{u} (D l)) k).toLinearMap
    have hfv : ∀ k l : Fin r, f l (v k) = if k = l then 1 else 0 := by
      intro k l
      have hcomp : (biproduct.ι (fun m ↦ lineBundle.{u} (D m)) k ≫ e.inv) ≫
          (e.hom ≫ biproduct.π (fun m ↦ lineBundle.{u} (D m)) l) =
          if h : k = l then eqToHom (by rw [h]) else 0 := by
        rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π]
      have happ := congrArg (fun h : lineBundle.{u} (D k) ⟶ lineBundle.{u} (D l) ↦
        ULift.down (Hom.toLinearMap h (u1 k))) hcomp
      change f l (v k) = _ at happ; rw [happ]
      by_cases hkl : k = l
      · subst hkl
        simp only [↓reduceDIte, ↓reduceIte, eqToHom_refl, id_toLinearMap]
        rfl
      · simp only [hkl, ↓reduceDIte, ↓reduceIte, zero_toLinearMap]
        rfl
    have hsum_id : ∀ x : E.carrier, ∑ k : Fin r, f k x • v k = x := by
      intro x
      have htot : ∑ k : Fin r,
          (e.hom ≫ biproduct.π (fun l ↦ lineBundle.{u} (D l)) k) ≫
            (biproduct.ι (fun l ↦ lineBundle.{u} (D l)) k ≫ e.inv) = 𝟙 E := by
        have h1 : ∀ k : Fin r,
            (e.hom ≫ biproduct.π (fun l ↦ lineBundle.{u} (D l)) k) ≫
              (biproduct.ι (fun l ↦ lineBundle.{u} (D l)) k ≫ e.inv) =
            e.hom ≫ (biproduct.π (fun l ↦ lineBundle.{u} (D l)) k ≫
              biproduct.ι (fun l ↦ lineBundle.{u} (D l)) k) ≫ e.inv := fun _ ↦ by
          simp only [Category.assoc]
        simp_rw [h1, ← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total,
          Category.id_comp, Iso.hom_inv_id]
      let F : (E ⟶ E) →+ (E.carrier →ₗ[ℂ] E.carrier) :=
        { toFun := Hom.toLinearMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      have htot_lin := DFunLike.congr_fun (congrArg F htot) x
      rw [map_sum F _ Finset.univ, LinearMap.sum_apply] at htot_lin
      have hx_eq : x = ∑ k : Fin r, ((e.hom ≫ biproduct.π (fun l ↦ lineBundle.{u} (D l)) k) ≫
          (biproduct.ι (fun l ↦ lineBundle.{u} (D l)) k ≫ e.inv)).toLinearMap x := htot_lin.symm
      conv_rhs => rw [hx_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let g_ι : (lineBundle.{u} (D k)).carrier →ₗ[ℂ] E.carrier :=
        (biproduct.ι (fun l ↦ lineBundle.{u} (D l)) k ≫ e.inv).toLinearMap
      let g_π : E.carrier →ₗ[ℂ] (lineBundle.{u} (D k)).carrier :=
        (e.hom ≫ biproduct.π (fun l ↦ lineBundle.{u} (D l)) k).toLinearMap
      change f k x • g_ι (u1 k) = g_ι (g_π x)
      have hup : g_π x = f k x • u1 k := by
        have hdown : ULift.down (g_π x) = f k x := rfl
        cases hgx : g_π x with | up c =>
          rw [hgx] at hdown; change ULift.up c = ULift.up (f k x * 1); rw [← hdown, mul_one]
      rw [hup, map_smul]
    have hli : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]; intro c hc l
      have hfl := congrArg (f l) hc; rw [map_sum, map_zero] at hfl
      simpa only [map_smul, smul_eq_mul, hfv, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hfl
    let b : Module.Basis (Fin r) ℂ E.carrier :=
      Module.Basis.mk hli fun x _ ↦ by
        rw [← hsum_id x]
        exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hb_apply : ∀ k, b k = v k := fun k ↦ Module.Basis.mk_apply hli _ k
    refine ⟨b, fun ρ j ↦ ⟨{k : Fin r | j ≤ D k ρ}, le_antisymm (fun x hx ↦ ?_) ?_⟩⟩
    · rw [← hsum_id x]; refine Submodule.sum_mem _ fun k _ ↦ ?_
      by_cases hj : j ≤ D k ρ
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hj, hb_apply k⟩)
      · have hfk : f k x = 0 := by
          have hmem := (e.hom ≫ biproduct.π (fun l ↦ lineBundle.{u} (D l)) k).map_mem hx
          rw [lineBundle_filt, ite_eq_right hj] at hmem
          have hz0 : (e.hom ≫ biproduct.π (fun l ↦ lineBundle.{u} (D l)) k).toLinearMap x = 0 :=
            (Submodule.mem_bot ℂ).1 hmem
          change ULift.down
            ((e.hom ≫ biproduct.π (fun l ↦ lineBundle.{u} (D l)) k).toLinearMap x) = 0
          rw [hz0]; rfl
        rw [hfk, zero_smul]; exact zero_mem _
    · rw [Submodule.span_le]; rintro _ ⟨k, hk, rfl⟩; rw [hb_apply k]
      have h1 : u1 k ∈ (lineBundle.{u} (D k)).filt ρ j := by
        rw [lineBundle_filt, ite_eq_left (show j ≤ D k ρ from hk)]; trivial
      exact (biproduct.ι (fun l ↦ lineBundle.{u} (D l)) k ≫ e.inv).map_mem h1

/-! ### Unconditional Low-Rank and Low-Ray Splitting -/

/-- Every Klyachko filtration of rank `≤ 1` on any fan is globally split. -/
theorem isGloballySplit_of_finrank_le_one (E : KlyachkoFiltration.{u} Φ)
    (h : Module.finrank ℂ E.carrier ≤ 1) : E.IsGloballySplit := by
  rw [isGloballySplit_iff]
  let b := Module.finBasis ℂ E.carrier
  refine ⟨b, fun ρ j ↦ ?_⟩
  have hle : Module.finrank ℂ (E.filt ρ j) ≤ Module.finrank ℂ E.carrier :=
    Submodule.finrank_le (E.filt ρ j)
  by_cases h0 : Module.finrank ℂ (E.filt ρ j) = 0
  · exact ⟨∅, by rw [Submodule.finrank_eq_zero.1 h0]; simp⟩
  · have htop : E.filt ρ j = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    exact ⟨Set.univ, by rw [htop, Set.image_univ, b.span_eq]⟩

/-- On any fan with at most two rays (in particular `ℙ¹`), every Klyachko filtration of arbitrary
rank is globally split. -/
theorem isGloballySplit_of_le_two_rays (E : KlyachkoFiltration.{u} Φ)
    (h : Nat.card Φ.Ray ≤ 2) : E.IsGloballySplit := by
  classical
  rw [isGloballySplit_iff]
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  have hcard : Fintype.card Φ.Ray ≤ 2 := by simpa [Nat.card_eq_fintype_card] using h
  by_cases h0 : IsEmpty Φ.Ray
  · exact ⟨Module.finBasis ℂ E.carrier, fun ρ ↦ (h0.false ρ).elim⟩
  · rw [not_isEmpty_iff] at h0; obtain ⟨ρ₁⟩ := h0
    by_cases h1 : ∀ ρ : Φ.Ray, ρ = ρ₁
    · obtain ⟨b, hb, _⟩ := exists_basis_adapted_two_filts (E.filt ρ₁) (E.filt ρ₁)
        (E.antitone_filt ρ₁) (E.exhaustive ρ₁) (E.separated ρ₁)
        (E.antitone_filt ρ₁) (E.exhaustive ρ₁) (E.separated ρ₁)
      exact ⟨b, fun ρ j ↦ (h1 ρ) ▸ hb j⟩
    · push Not at h1; obtain ⟨ρ₂, hρ₂⟩ := h1
      have hall : ∀ ρ : Φ.Ray, ρ = ρ₁ ∨ ρ = ρ₂ := fun ρ ↦ by
        by_contra hne; push Not at hne
        have hsub : ({ρ₁, ρ₂, ρ} : Finset Φ.Ray).card ≤ Fintype.card Φ.Ray := Finset.card_le_univ _
        have h3 : ({ρ₁, ρ₂, ρ} : Finset Φ.Ray).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hne.2.symm]
          simp [hρ₂.symm, hne.1.symm]
        omega
      obtain ⟨b, hb₁, hb₂⟩ := exists_basis_adapted_two_filts (E.filt ρ₁) (E.filt ρ₂)
        (E.antitone_filt ρ₁) (E.exhaustive ρ₁) (E.separated ρ₁)
        (E.antitone_filt ρ₂) (E.exhaustive ρ₂) (E.separated ρ₂)
      refine ⟨b, fun ρ j ↦ ?_⟩
      rcases hall ρ with rfl | rfl
      · exact hb₁ j
      · exact hb₂ j

/-- Every Klyachko filtration on `projectiveLineFan` (`ℙ¹`) is globally split. -/
theorem isGloballySplit_projectiveLine (E : KlyachkoFiltration.{u} projectiveLineFan) :
    E.IsGloballySplit := by
  apply isGloballySplit_of_le_two_rays E
  classical
  let _ : Fintype projectiveLineFan.Ray := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hsub : (Finset.univ : Finset projectiveLineFan.Ray) ⊆
      {projectiveLinePosRay, projectiveLineNegRay} := fun ρ _ ↦ by
    rcases eq_projectiveLinePosRay_or_negRay ρ with rfl | rfl <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-! ### Rank-2 Splitting Criteria and Three-Ray Classification -/

private lemma rankTwo_filt_eq_bot_or_top_or_jump (E : KlyachkoFiltration.{u} Φ)
    (hdim : Module.finrank ℂ E.carrier = 2) (ρ : Φ.Ray) (j : ℤ) :
    E.filt ρ j = ⊥ ∨ E.filt ρ j = ⊤ ∨
      (1 ∈ E.dimJumpSet ρ ∧ E.filt ρ j = E.jumpSubspace ρ 1) := by
  have hle : Module.finrank ℂ (E.filt ρ j) ≤ 2 := hdim ▸ Submodule.finrank_le _
  by_cases h0 : Module.finrank ℂ (E.filt ρ j) = 0
  · exact Or.inl (Submodule.finrank_eq_zero.1 h0)
  · by_cases h2 : Module.finrank ℂ (E.filt ρ j) = 2
    · exact Or.inr (Or.inl (Submodule.eq_top_of_finrank_eq (h2.trans hdim.symm)))
    · have h1 : Module.finrank ℂ (E.filt ρ j) = 1 := by omega
      have hmem : 1 ∈ E.dimJumpSet ρ := (E.mem_dimJumpSet_iff ρ 1).2 ⟨j, h1⟩
      have hsub : E.jumpSubspace ρ 1 ≤ E.filt ρ j := by
        rw [jumpSubspace_def]
        exact E.antitone_filt ρ ((E.le_jumpIndex_iff ρ Nat.one_pos (by omega) j).2 (by omega))
      exact Or.inr (Or.inr ⟨hmem, (Submodule.eq_of_le_of_finrank_eq hsub
        (by rw [E.finrank_jumpSubspace ρ hmem Nat.one_pos, h1])).symm⟩)

private lemma rankTwo_two_of_three_lines_eq_of_basis (E : KlyachkoFiltration.{u} Φ)
    (hdim : Module.finrank ℂ E.carrier = 2)
    (b : Module.Basis (Fin (Module.finrank ℂ E.carrier)) ℂ E.carrier)
    {ρ₀ ρ₁ ρ₂ : Φ.Ray} (h0 : 1 ∈ E.dimJumpSet ρ₀) (h1 : 1 ∈ E.dimJumpSet ρ₁)
    (h2 : 1 ∈ E.dimJumpSet ρ₂)
    (hb0 : ∃ S, E.filt ρ₀ (E.jumpIndex ρ₀ 1) = Submodule.span ℂ (b '' S))
    (hb1 : ∃ S, E.filt ρ₁ (E.jumpIndex ρ₁ 1) = Submodule.span ℂ (b '' S))
    (hb2 : ∃ S, E.filt ρ₂ (E.jumpIndex ρ₂ 1) = Submodule.span ℂ (b '' S)) :
    E.jumpSubspace ρ₀ 1 = E.jumpSubspace ρ₁ 1 ∨
    E.jumpSubspace ρ₀ 1 = E.jumpSubspace ρ₂ 1 ∨
    E.jumpSubspace ρ₁ 1 = E.jumpSubspace ρ₂ 1 := by
  classical
  have hline : ∀ ρ, 1 ∈ E.dimJumpSet ρ →
      (∃ S, E.filt ρ (E.jumpIndex ρ 1) = Submodule.span ℂ (b '' S)) →
      ∃ k : Fin (Module.finrank ℂ E.carrier), E.jumpSubspace ρ 1 = Submodule.span ℂ {b k} := by
    intro ρ hρ ⟨S, hS⟩
    let A : Finset (Fin (Module.finrank ℂ E.carrier)) := Finset.univ.filter (· ∈ S)
    have hA : (A : Set _) = S := by ext k; simp [A]
    have hcard : A.card = 1 := by
      have hf := E.finrank_jumpSubspace ρ hρ Nat.one_pos
      rwa [jumpSubspace_def, hS, ← hA, finrank_span_image_finset] at hf
    obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hcard
    exact ⟨k, by rw [jumpSubspace_def, hS, ← hA, hk]; simp⟩
  obtain ⟨k₀, hk₀⟩ := hline ρ₀ h0 hb0
  obtain ⟨k₁, hk₁⟩ := hline ρ₁ h1 hb1
  obtain ⟨k₂, hk₂⟩ := hline ρ₂ h2 hb2
  have h0lt : k₀.val < 2 := hdim ▸ k₀.isLt
  have h1lt : k₁.val < 2 := hdim ▸ k₁.isLt
  have h2lt : k₂.val < 2 := hdim ▸ k₂.isLt
  have hcases : k₀ = k₁ ∨ k₀ = k₂ ∨ k₁ = k₂ := by
    by_cases h01 : k₀.val = k₁.val
    · exact Or.inl (Fin.ext h01)
    · by_cases h02 : k₀.val = k₂.val
      · exact Or.inr (Or.inl (Fin.ext h02))
      · exact Or.inr (Or.inr (Fin.ext (by omega)))
  rcases hcases with rfl | rfl | rfl
  · exact Or.inl (hk₀.trans hk₁.symm)
  · exact Or.inr (Or.inl (hk₀.trans hk₂.symm))
  · exact Or.inr (Or.inr (hk₁.trans hk₂.symm))

/-- A rank-2 Klyachko filtration is globally split if and only if at most two distinct 1-dimensional
jump subspaces appear across all rays of `Φ`. -/
theorem isGloballySplit_iff_card_lines_le_two_of_finrank_two (E : KlyachkoFiltration.{u} Φ)
    (hdim : Module.finrank ℂ E.carrier = 2) :
    E.IsGloballySplit ↔
      ∀ (ρ₀ ρ₁ ρ₂ : Φ.Ray),
        1 ∈ E.dimJumpSet ρ₀ → 1 ∈ E.dimJumpSet ρ₁ → 1 ∈ E.dimJumpSet ρ₂ →
        E.jumpSubspace ρ₀ 1 = E.jumpSubspace ρ₁ 1 ∨
        E.jumpSubspace ρ₀ 1 = E.jumpSubspace ρ₂ 1 ∨
        E.jumpSubspace ρ₁ 1 = E.jumpSubspace ρ₂ 1 := by
  classical
  rw [isGloballySplit_iff]
  constructor
  · rintro ⟨b, hb⟩ ρ₀ ρ₁ ρ₂ h0 h1 h2
    exact rankTwo_two_of_three_lines_eq_of_basis E hdim b h0 h1 h2
      (hb ρ₀ _) (hb ρ₁ _) (hb ρ₂ _)
  · intro hpair
    by_cases hex : ∃ ρ₀ : Φ.Ray, 1 ∈ E.dimJumpSet ρ₀
    · obtain ⟨ρ₀, hρ₀⟩ := hex
      by_cases hex2 : ∃ ρ₁ : Φ.Ray, 1 ∈ E.dimJumpSet ρ₁ ∧
          E.jumpSubspace ρ₁ 1 ≠ E.jumpSubspace ρ₀ 1
      · obtain ⟨ρ₁, hρ₁, hne⟩ := hex2
        obtain ⟨b2, hL0, hL1⟩ := exists_basis_two_distinct_lines hdim
          (E.finrank_jumpSubspace ρ₀ hρ₀ Nat.one_pos)
          (E.finrank_jumpSubspace ρ₁ hρ₁ Nat.one_pos) hne.symm
        let b : Module.Basis (Fin (Module.finrank ℂ E.carrier)) ℂ E.carrier :=
          b2.reindex (finCongr hdim.symm)
        have hb0 : b (finCongr hdim.symm 0) = b2 0 := by simp [b]
        have hb1 : b (finCongr hdim.symm 1) = b2 1 := by simp [b]
        refine ⟨b, fun ρ j ↦ ?_⟩
        rcases rankTwo_filt_eq_bot_or_top_or_jump E hdim ρ j with hbot | htop | ⟨h1ρ, hjeq⟩
        · exact ⟨∅, by rw [hbot]; simp⟩
        · exact ⟨Set.univ, by rw [htop, Set.image_univ, b.span_eq]⟩
        · rcases hpair ρ₀ ρ₁ ρ hρ₀ hρ₁ h1ρ with h01 | h0ρ | h1ρ'
          · exact absurd h01.symm hne
          · exact ⟨{finCongr hdim.symm 0}, by rw [hjeq, ← h0ρ, Set.image_singleton, hb0, hL0]⟩
          · exact ⟨{finCongr hdim.symm 1}, by rw [hjeq, ← h1ρ', Set.image_singleton, hb1, hL1]⟩
      · push Not at hex2
        obtain ⟨b, hb, _⟩ := exists_basis_adapted_two_filts (E.filt ρ₀) (E.filt ρ₀)
          (E.antitone_filt ρ₀) (E.exhaustive ρ₀) (E.separated ρ₀)
          (E.antitone_filt ρ₀) (E.exhaustive ρ₀) (E.separated ρ₀)
        refine ⟨b, fun ρ j ↦ ?_⟩
        rcases rankTwo_filt_eq_bot_or_top_or_jump E hdim ρ j with hbot | htop | ⟨h1ρ, hjeq⟩
        · exact ⟨∅, by rw [hbot]; simp⟩
        · exact ⟨Set.univ, by rw [htop, Set.image_univ, b.span_eq]⟩
        · rw [hjeq, hex2 ρ h1ρ, jumpSubspace_def]; exact hb (E.jumpIndex ρ₀ 1)
    · push Not at hex
      let b := Module.finBasis ℂ E.carrier
      refine ⟨b, fun ρ j ↦ ?_⟩
      rcases rankTwo_filt_eq_bot_or_top_or_jump E hdim ρ j with hbot | htop | ⟨h1ρ, _⟩
      · exact ⟨∅, by rw [hbot]; simp⟩
      · exact ⟨Set.univ, by rw [htop, Set.image_univ, b.span_eq]⟩
      · exact absurd h1ρ (hex ρ)

/-- Any rank-2 Klyachko filtration on a fan where every triple of rays lies in a common cone (in
particular `ℙ^n` for all `n ≥ 3`) is globally split. -/
theorem isGloballySplit_of_finrank_two_of_three_compat (E : KlyachkoFiltration.{u} Φ)
    (hdim : Module.finrank ℂ E.carrier = 2) (hcompat : E.SatisfiesKlyachkoCompat)
    (htriple : ∀ ρ₀ ρ₁ ρ₂ : Φ.Ray, ∃ σ : Φ.cones,
      ρ₀.toCone ≤ σ ∧ ρ₁.toCone ≤ σ ∧ ρ₂.toCone ≤ σ) :
    E.IsGloballySplit := by
  rw [isGloballySplit_iff_card_lines_le_two_of_finrank_two E hdim]
  intro ρ₀ ρ₁ ρ₂ h0 h1 h2
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := htriple ρ₀ ρ₁ ρ₂
  obtain ⟨b, hb⟩ := (E.isCoordSplitOnCone_iff σ).1 ((E.satisfiesKlyachkoCompat_iff).1 hcompat σ)
  exact rankTwo_two_of_three_lines_eq_of_basis E hdim b h0 h1 h2
    (hb ρ₀ hσ0 _) (hb ρ₁ hσ1 _) (hb ρ₂ hσ2 _)

end KlyachkoFiltration

/-! ### Projective-Space Rays and Klyachko's `r < n` Splitting Theorem -/

private lemma singleton_ne_univ_option {ι : Type*} (hn : Nonempty ι) (k : Option ι) :
    ({k} : Set (Option ι)) ≠ Set.univ := by
  intro h; obtain ⟨j₀⟩ := hn
  cases k with
  | none =>
    have : (some j₀ : Option ι) ∈ ({none} : Set (Option ι)) := h.symm ▸ Set.mem_univ _
    simp at this
  | some j =>
    have : (none : Option ι) ∈ ({some j} : Set (Option ι)) := h.symm ▸ Set.mem_univ _
    simp at this

section ProjectiveSpaceRays

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ N) (hi : IsIntegralLattice i)

/-- The ray of `Fan.projectiveSpace b hi` generated by `projectiveSpaceGenerator b k`. -/
noncomputable def projectiveSpaceRay (hn : Nonempty ι) (k : Option ι) :
    (Fan.projectiveSpace b hi).Ray := by
  have hS := singleton_ne_univ_option hn k
  have hne : i (projectiveSpaceGenerator b k) ≠ 0 :=
    (linearIndepOn_projectiveSpaceGenerator b (hi.linearIndependent_basis b) hS).ne_zero
      (Set.mem_singleton k)
  refine ⟨⟨projectiveSpaceCone b i {k}, (Fan.mem_projectiveSpace_cones b hi).2 ⟨{k}, hS, rfl⟩⟩, ?_⟩
  change Module.finrank ℝ (Submodule.span ℝ (projectiveSpaceCone b i {k} : Set V)) = 1
  rw [projectiveSpaceCone_def, Set.image_singleton, Set.image_singleton]
  exact PointedCone.finrank_span_coe_hull_singleton hne

@[simp]
theorem toCone_projectiveSpaceRay (hn : Nonempty ι) (k : Option ι) :
    (projectiveSpaceRay b hi hn k).toCone.1 = projectiveSpaceCone b i {k} := (rfl)

/-- Every ray of `Fan.projectiveSpace b hi` corresponds bijectively to `k : Option ι`. -/
noncomputable def projectiveSpaceRayEquiv (hn : Nonempty ι) :
    Option ι ≃ (Fan.projectiveSpace b hi).Ray := by
  classical
  refine Equiv.ofBijective (projectiveSpaceRay b hi hn) ⟨fun k₁ k₂ heq ↦ ?_, fun ρ ↦ ?_⟩
  · have hcone : projectiveSpaceCone b i {k₁} = projectiveSpaceCone b i {k₂} :=
      congrArg (fun ρ : (Fan.projectiveSpace b hi).Ray ↦ ρ.toCone.1) heq
    exact Set.singleton_eq_singleton_iff.1 ((projectiveSpaceCone_inj b
      (hi.linearIndependent_basis b) (singleton_ne_univ_option hn k₁)
      (singleton_ne_univ_option hn k₂)).1 hcone)
  · obtain ⟨S, hS, hSeq⟩ := (Fan.mem_projectiveSpace_cones b hi).1 ρ.toCone.2
    have hli := linearIndepOn_projectiveSpaceGenerator b (hi.linearIndependent_basis b) hS
    have hspan : Submodule.span ℝ (projectiveSpaceCone b i S : Set V) =
        Submodule.span ℝ ((fun k ↦ i (projectiveSpaceGenerator b k)) '' S) :=
      le_antisymm (Submodule.span_le.2 fun _ hx ↦ by
        rw [projectiveSpaceCone_def, Set.image_image] at hx; exact PointedCone.hull_le_span ℝ _ hx)
        (Submodule.span_mono fun _ hx ↦ by
          rw [projectiveSpaceCone_def, Set.image_image]; exact PointedCone.subset_hull hx)
    have hcard : S.ncard = 1 := by
      have hf := ρ.2; rw [← hSeq, hspan] at hf
      have himg : (fun k ↦ i (projectiveSpaceGenerator b k)) '' S =
          Set.range (fun x : S ↦ i (projectiveSpaceGenerator b x.1)) := by ext y; simp
      rw [himg, finrank_span_eq_card hli] at hf
      rw [Set.ncard_eq_toFinset_card' S]; simpa [Fintype.card_coe] using hf
    obtain ⟨k, rfl⟩ := Set.ncard_eq_one.1 hcard
    exact ⟨k, Subtype.ext (Subtype.ext hSeq)⟩

@[simp, grind =]
theorem projectiveSpaceRayEquiv_apply (hn : Nonempty ι) (k : Option ι) :
    projectiveSpaceRayEquiv b hi hn k = projectiveSpaceRay b hi hn k := (rfl)

/-- The ray `projectiveSpaceRay b hi hn k` lies in the maximal cone omitting `k₀` iff `k ≠ k₀`. -/
theorem projectiveSpaceRay_le_maximalCone_iff (hn : Nonempty ι) (k k₀ : Option ι) :
    (projectiveSpaceRay b hi hn k).toCone ≤ Fan.projectiveSpaceMaximalCone b hi k₀ ↔ k ≠ k₀ := by
  change projectiveSpaceCone b i {k} ≤ projectiveSpaceCone b i {k₀}ᶜ ↔ k ≠ k₀
  rw [projectiveSpaceCone_le_iff b (hi.linearIndependent_basis b) (singleton_ne_univ_option hn k)]
  simp [ne_comm]

/-- The primitive lattice generator of `projectiveSpaceRay b hi hn k` is
`projectiveSpaceGenerator b k`. -/
@[simp]
theorem rayGenerator_projectiveSpaceRay (hn : Nonempty ι) (k : Option ι) :
    (Fan.projectiveSpace b hi).rayGenerator (projectiveSpaceRay b hi hn k) =
      projectiveSpaceGenerator b k := by
  rw [Fan.rayGenerator_def]; symm
  apply (isPrimitiveGenerator_iff.2 ⟨?_, ?_⟩).eq_primitiveGenerator
  · change i (projectiveSpaceGenerator b k) ∈
      ((projectiveSpaceRay b hi hn k).toToricRay (Fan.projectiveSpace b hi)
        (projectiveSpaceRay b hi hn k).toCone le_rfl).toPointedCone
    rw [Fan.Ray.toPointedCone_toToricRay, toCone_projectiveSpaceRay, projectiveSpaceCone_def]
    exact PointedCone.subset_hull ⟨projectiveSpaceGenerator b k, ⟨k, Set.mem_singleton k, rfl⟩, rfl⟩
  · cases k with
    | some j => rw [projectiveSpaceGenerator_some]; exact b.isPrimitive j
    | none =>
      rw [projectiveSpaceGenerator_none]
      obtain ⟨j₀⟩ := hn
      exact TauCeti.isPrimitive_def.2
        ⟨-(b.coord j₀), by simp [map_neg, map_sum, Module.Basis.coord_apply]⟩

/-- Klyachko's `r < n` splitting theorem on `ℙ^n`: every Klyachko-compatible filtration of rank
`r < Fintype.card ι` on `Fan.projectiveSpace b hi` is globally split. -/
theorem KlyachkoFiltration.isGloballySplit_projectiveSpace_of_finrank_lt
    (E : KlyachkoFiltration.{u} (Fan.projectiveSpace b hi))
    (hcompat : E.SatisfiesKlyachkoCompat)
    (hlt : Module.finrank ℂ E.carrier < Fintype.card ι) :
    E.IsGloballySplit := by
  classical
  have hn : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  let eRay := projectiveSpaceRayEquiv b hi hn
  have hcard_opt : Module.finrank ℂ E.carrier + 1 < Fintype.card (Option ι) := by
    rw [Fintype.card_option]; omega
  obtain ⟨B, hB⟩ := exists_basis_adapted_of_omit_one_compat
    (Module.finrank ℂ E.carrier) E.carrier rfl hcard_opt
    (fun k ↦ E.filt (eRay k)) (fun k ↦ E.antitone_filt (eRay k))
    (fun k ↦ E.exhaustive (eRay k)) (fun k ↦ E.separated (eRay k))
    (fun k₀ ↦ by
      obtain ⟨B₀, hB₀⟩ := (E.isCoordSplitOnCone_iff (Fan.projectiveSpaceMaximalCone b hi k₀)).1
        ((E.satisfiesKlyachkoCompat_iff).1 hcompat (Fan.projectiveSpaceMaximalCone b hi k₀))
      exact ⟨B₀, fun k hk j ↦
        hB₀ (eRay k) ((projectiveSpaceRay_le_maximalCone_iff b hi hn k k₀).2 hk) j⟩)
  rw [KlyachkoFiltration.isGloballySplit_iff]
  exact ⟨B, fun ρ j ↦ by simpa only [Equiv.apply_symm_apply] using hB (eRay.symm ρ) j⟩

end ProjectiveSpaceRays

/-! ### `GL(E)` Transitivity on Three Distinct Lines and Rank-2 Non-Split Classification -/

/-- `GL(E)` transitivity on ordered triples of pairwise distinct 1-dimensional subspaces in
2-dimensional `ℂ`-vector spaces. -/
theorem exists_linearEquiv_map_three_distinct_lines
    {E F : Type u} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (hE : Module.finrank ℂ E = 2) (hF : Module.finrank ℂ F = 2)
    (W : Fin 3 → Submodule ℂ E) (V : Fin 3 → Submodule ℂ F)
    (hWdim : ∀ k : Fin 3, Module.finrank ℂ (W k) = 1)
    (hVdim : ∀ k : Fin 3, Module.finrank ℂ (V k) = 1)
    (hWdist : Pairwise (fun k l ↦ W k ≠ W l))
    (hVdist : Pairwise (fun k l ↦ V k ≠ V l)) :
    ∃ e : E ≃ₗ[ℂ] F, ∀ k : Fin 3, (W k).map (e : E →ₗ[ℂ] F) = V k := by
  have hstd : ∀ {M : Type u} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M],
      Module.finrank ℂ M = 2 → ∀ (L : Fin 3 → Submodule ℂ M),
      (∀ k : Fin 3, Module.finrank ℂ (L k) = 1) → Pairwise (fun k l ↦ L k ≠ L l) →
      ∃ b : Module.Basis (Fin 2) ℂ M,
        L 0 = Submodule.span ℂ {b 0} ∧ L 1 = Submodule.span ℂ {b 1} ∧
        L 2 = Submodule.span ℂ {b 0 + b 1} := by
    intro M _ _ _ hM L hLdim hLdist
    obtain ⟨b0, hL0, hL1⟩ := exists_basis_two_distinct_lines hM (hLdim 0) (hLdim 1)
      (hLdist (by decide))
    obtain ⟨u2, hu2, hu2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt Submodule.finrank_eq_zero.2 (by rw [hLdim 2]; omega))
    have hL2 : L 2 = Submodule.span ℂ {u2} :=
      (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem u2 (L 2)).2 hu2)
        (by rw [finrank_span_singleton hu2_ne, hLdim 2])).symm
    let c0 : ℂ := b0.repr u2 0; let c1 : ℂ := b0.repr u2 1
    have hu2_eq : u2 = c0 • b0 0 + c1 • b0 1 := by
      have := (b0.sum_repr u2).symm; rwa [Fin.sum_univ_two] at this
    have hc0_ne : c0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, zero_add] at hu2_eq
      have hsub : L 2 ≤ L 1 := by
        rw [hL2, Submodule.span_singleton_le_iff_mem, hu2_eq, hL1]
        exact Submodule.smul_mem _ c1 (Submodule.subset_span rfl)
      exact hLdist (by decide : (2 : Fin 3) ≠ 1)
        (Submodule.eq_of_le_of_finrank_eq hsub (by rw [hLdim 2, hLdim 1]))
    have hc1_ne : c1 ≠ 0 := fun h1 ↦ by
      rw [h1, zero_smul, add_zero] at hu2_eq
      have hsub : L 2 ≤ L 0 := by
        rw [hL2, Submodule.span_singleton_le_iff_mem, hu2_eq, hL0]
        exact Submodule.smul_mem _ c0 (Submodule.subset_span rfl)
      exact hLdist (by decide : (2 : Fin 3) ≠ 0)
        (Submodule.eq_of_le_of_finrank_eq hsub (by rw [hLdim 2, hLdim 0]))
    let b : Module.Basis (Fin 2) ℂ M := b0.unitsSMul ![Units.mk0 c0 hc0_ne, Units.mk0 c1 hc1_ne]
    have hb0 : b 0 = c0 • b0 0 := by rw [Module.Basis.unitsSMul_apply]; rfl
    have hb1 : b 1 = c1 • b0 1 := by rw [Module.Basis.unitsSMul_apply]; rfl
    exact ⟨b,
      by
        rw [hL0, hb0]
        exact (Submodule.span_singleton_smul_eq (Units.mk0 c0 hc0_ne).isUnit _).symm,
      by
        rw [hL1, hb1]
        exact (Submodule.span_singleton_smul_eq (Units.mk0 c1 hc1_ne).isUnit _).symm,
      by rw [hL2, hb0, hb1, ← hu2_eq]⟩
  obtain ⟨bE, hW0, hW1, hW2⟩ := hstd hE W hWdim hWdist
  obtain ⟨bF, hV0, hV1, hV2⟩ := hstd hF V hVdim hVdist
  let e : E ≃ₗ[ℂ] F := bE.equiv bF (Equiv.refl (Fin 2))
  have he0 : e (bE 0) = bF 0 := by simp [e]
  have he1 : e (bE 1) = bF 1 := by simp [e]
  refine ⟨e, fun k ↦ ?_⟩
  fin_cases k
  · change (W 0).map (e : E →ₗ[ℂ] F) = V 0
    rw [hW0, hV0, Submodule.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ Submodule.span ℂ {x}) he0
  · change (W 1).map (e : E →ₗ[ℂ] F) = V 1
    rw [hW1, hV1, Submodule.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ Submodule.span ℂ {x}) he1
  · change (W 2).map (e : E →ₗ[ℂ] F) = V 2
    rw [hW2, hV2, Submodule.map_span, Set.image_singleton]
    have he01 : (e : E →ₗ[ℂ] F) (bE 0 + bE 1) = bF 0 + bF 1 := by
      rw [map_add]; exact congrArg₂ (· + ·) he0 he1
    rw [he01]

namespace KlyachkoFiltration

variable {Φ : Fan i}

/-- For a rank-2 Klyachko filtration on a 3-ray fan (in particular `ℙ²`), non-splitting holds if
and only if every ray has a 1-dimensional jump subspace and these three lines are pairwise
distinct. -/
theorem not_isGloballySplit_iff_three_distinct_lines (E : KlyachkoFiltration.{u} Φ)
    (hdim : Module.finrank ℂ E.carrier = 2) (hcard : Nat.card Φ.Ray = 3) :
    ¬ E.IsGloballySplit ↔
      (∀ ρ : Φ.Ray, 1 ∈ E.dimJumpSet ρ) ∧
      Pairwise (fun ρ₁ ρ₂ : Φ.Ray ↦ E.jumpSubspace ρ₁ 1 ≠ E.jumpSubspace ρ₂ 1) := by
  classical
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  have hfcard : Fintype.card Φ.Ray = 3 := by simpa [Nat.card_eq_fintype_card] using hcard
  rw [isGloballySplit_iff_card_lines_le_two_of_finrank_two E hdim]
  push Not
  constructor
  · rintro ⟨ρ₀, ρ₁, ρ₂, h0, h1, h2, h01, h02, h12⟩
    have h01' : ρ₀ ≠ ρ₁ := fun h ↦ h01 (by rw [h])
    have h02' : ρ₀ ≠ ρ₂ := fun h ↦ h02 (by rw [h])
    have h12' : ρ₁ ≠ ρ₂ := fun h ↦ h12 (by rw [h])
    have huniv : ({ρ₀, ρ₁, ρ₂} : Finset Φ.Ray) = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12', hfcard]; simp [h01', h02'])
    have hall : ∀ ρ : Φ.Ray, ρ = ρ₀ ∨ ρ = ρ₁ ∨ ρ = ρ₂ := fun ρ ↦ by
      have : ρ ∈ ({ρ₀, ρ₁, ρ₂} : Finset Φ.Ray) := by rw [huniv]; exact Finset.mem_univ ρ
      simpa using this
    refine ⟨fun ρ ↦ by rcases hall ρ with rfl | rfl | rfl <;> assumption, fun a b hab ↦ ?_⟩
    rcases hall a with rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl
    all_goals first | exact absurd rfl hab | exact h01 | exact h02 | exact h12 |
      exact h01.symm | exact h02.symm | exact h12.symm
  · rintro ⟨h1, hpair⟩
    let e : Fin 3 ≃ Φ.Ray := (Fintype.equivFinOfCardEq hfcard).symm
    exact ⟨e 0, e 1, e 2, h1 (e 0), h1 (e 1), h1 (e 2),
      hpair (e.injective.ne (by decide)), hpair (e.injective.ne (by decide)),
      hpair (e.injective.ne (by decide))⟩

private lemma finrank_filt_eq_of_iso {E F : KlyachkoFiltration.{u} Φ} (e : E ≅ F)
    (ρ : Φ.Ray) (j : ℤ) :
    Module.finrank ℂ (E.filt ρ j) = Module.finrank ℂ (F.filt ρ j) := by
  have hmap := iso_map_filt e ρ j
  let φ : E.filt ρ j ≃ₗ[ℂ] F.filt ρ j :=
    LinearEquiv.ofBijective
      ((e.hom.toLinearMap.domRestrict (E.filt ρ j)).codRestrict (F.filt ρ j)
        (fun x ↦ hmap ▸ ⟨x.1, x.2, rfl⟩))
      ⟨fun _ _ hxy ↦ Subtype.ext ((isoToLinearEquiv e).injective (by
          rw [isoToLinearEquiv_apply, isoToLinearEquiv_apply]; exact congrArg Subtype.val hxy)),
       fun ⟨y, hy⟩ ↦ by
         rw [← hmap] at hy; rcases hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩⟩
  exact φ.finrank_eq

/-- Two non-split rank-2 Klyachko filtrations on a 3-ray fan (in particular `ℙ²`) are isomorphic
in `KlyachkoFiltration Φ` if and only if they have identical shifting indices
`(E.jumpIndex ρ 2, E.jumpIndex ρ 1)` at every ray `ρ`. -/
theorem nonempty_iso_iff_jumpIndex_eq_of_not_isGloballySplit
    (E F : KlyachkoFiltration.{u} Φ)
    (hE : Module.finrank ℂ E.carrier = 2) (hF : Module.finrank ℂ F.carrier = 2)
    (hcard : Nat.card Φ.Ray = 3)
    (hEns : ¬ E.IsGloballySplit) (hFns : ¬ F.IsGloballySplit) :
    Nonempty (E ≅ F) ↔
      ∀ ρ : Φ.Ray, E.jumpIndex ρ 2 = F.jumpIndex ρ 2 ∧ E.jumpIndex ρ 1 = F.jumpIndex ρ 1 := by
  classical
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  have hfcard : Fintype.card Φ.Ray = 3 := by simpa [Nat.card_eq_fintype_card] using hcard
  constructor
  · rintro ⟨e⟩ ρ; constructor <;> simp only [jumpIndex_def, finrank_filt_eq_of_iso e ρ]
  · intro hidx
    obtain ⟨hE1, hEpair⟩ := (not_isGloballySplit_iff_three_distinct_lines E hE hcard).1 hEns
    obtain ⟨hF1, hFpair⟩ := (not_isGloballySplit_iff_three_distinct_lines F hF hcard).1 hFns
    let eRay : Fin 3 ≃ Φ.Ray := (Fintype.equivFinOfCardEq hfcard).symm
    obtain ⟨φ, hφ⟩ := exists_linearEquiv_map_three_distinct_lines hE hF
      (fun k ↦ E.jumpSubspace (eRay k) 1) (fun k ↦ F.jumpSubspace (eRay k) 1)
      (fun k ↦ E.finrank_jumpSubspace (eRay k) (hE1 (eRay k)) Nat.one_pos)
      (fun k ↦ F.finrank_jumpSubspace (eRay k) (hF1 (eRay k)) Nat.one_pos)
      (fun _ _ h ↦ hEpair (eRay.injective.ne h)) (fun _ _ h ↦ hFpair (eRay.injective.ne h))
    have hφ_ray : ∀ ρ : Φ.Ray,
        (E.jumpSubspace ρ 1).map (φ : E.carrier →ₗ[ℂ] F.carrier) = F.jumpSubspace ρ 1 :=
      fun ρ ↦ by simpa only [Equiv.apply_symm_apply] using hφ (eRay.symm ρ)
    have hstep : ∀ (G : KlyachkoFiltration.{u} Φ), Module.finrank ℂ G.carrier = 2 →
        (∀ ρ, 1 ∈ G.dimJumpSet ρ) → ∀ ρ j,
        (j ≤ G.jumpIndex ρ 2 → G.filt ρ j = ⊤) ∧
        (G.jumpIndex ρ 2 < j → j ≤ G.jumpIndex ρ 1 → G.filt ρ j = G.jumpSubspace ρ 1) ∧
        (G.jumpIndex ρ 1 < j → G.filt ρ j = ⊥) := fun G hG hG1 ρ j ↦
      ⟨fun hj ↦ G.filt_eq_top_of_le_minJumpIndex ρ (by omega) (by rwa [hG]),
       fun hlo hhi ↦ G.filt_eq_jumpSubspace ρ (hG1 ρ) (hG ▸ G.finrank_mem_dimJumpSet ρ) Nat.one_pos
         (by omega) (fun _ _ hd ↦ by omega) hlo hhi,
       fun hj ↦ G.filt_eq_bot_of_gt_maxJumpIndex ρ (hG1 ρ) Nat.one_pos
         (fun _ _ hd ↦ by omega) hj⟩
    refine ⟨isoMk φ fun ρ j ↦ ?_⟩
    obtain ⟨hEtop, hEmid, hEbot⟩ := hstep E hE hE1 ρ j
    obtain ⟨hFtop, hFmid, hFbot⟩ := hstep F hF hF1 ρ j
    obtain ⟨h2eq, h1eq⟩ := hidx ρ
    by_cases hle2 : j ≤ E.jumpIndex ρ 2
    · rw [hEtop hle2, hFtop (h2eq ▸ hle2)]
      exact (Submodule.map_top (φ : E.carrier →ₗ[ℂ] F.carrier)).trans (LinearEquiv.range φ)
    · by_cases hle1 : j ≤ E.jumpIndex ρ 1
      · rw [hEmid (not_le.mp hle2) hle1, hFmid (h2eq ▸ not_le.mp hle2) (h1eq ▸ hle1)]
        exact hφ_ray ρ
      · rw [hEbot (not_le.mp hle1), hFbot (h1eq ▸ not_le.mp hle1), Submodule.map_bot]

end KlyachkoFiltration

/-! ### Concrete Witnesses: `T_{ℙ²}` Non-Splitting and `ℙ¹` Decomposable Counterexample -/

/-- The standard toric fan of the complex projective plane `ℙ²` in `ℝ²`. -/
noncomputable abbrev projectivePlaneFan : TauCeti.Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2)) :=
  Fan.projectiveSpace (Pi.basisFun ℤ (Fin 2)) (isIntegralLattice_intCast 2)

/-- Sharpness witness for Klyachko's `r < n` splitting bound: the tangent Klyachko filtration
`T_{ℙ²}` has rank `2 = n` and satisfies Klyachko's compatibility condition (C) on `ℙ²`, yet is NOT
globally split. -/
theorem not_isGloballySplit_tangent_projectivePlane :
    let T := KlyachkoFiltration.tangent projectivePlaneFan
    Module.finrank ℂ T.carrier = 2 ∧
    T.SatisfiesKlyachkoCompat ∧
    ¬ T.IsGloballySplit := by
  dsimp only
  have hn : Nonempty (Fin 2) := ⟨0⟩
  let b₂ := Pi.basisFun ℤ (Fin 2); let hi₂ := isIntegralLattice_intCast 2
  set T := KlyachkoFiltration.tangent projectivePlaneFan
  have hdim : Module.finrank ℂ T.carrier = 2 := by
    rw [KlyachkoFiltration.finrank_tangent, Module.finrank_fin_fun]
  let e : Module.Basis (Fin 2) ℂ (ℂ ⊗[ℤ] (Fin 2 → ℤ)) := b₂.baseChange ℂ
  have he_apply : ∀ j : Fin 2, e j = (1 : ℂ) ⊗ₜ[ℤ] b₂ j := fun j ↦ by simp [e]
  have hgen_none : (1 : ℂ) ⊗ₜ[ℤ] projectiveSpaceGenerator b₂ none = -(e 0 + e 1) := by
    rw [projectiveSpaceGenerator_none, Fin.sum_univ_two, TensorProduct.tmul_neg,
      TensorProduct.tmul_add, ← he_apply 0, ← he_apply 1]
  have hray_filt1 : ∀ k : Option (Fin 2),
      T.filt (projectiveSpaceRay b₂ hi₂ hn k) 1 =
        Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℤ] projectiveSpaceGenerator b₂ k} := fun k ↦ by
    rw [KlyachkoFiltration.tangent_filt_one, rayGenerator_projectiveSpaceRay]
  have hray_card : Nat.card projectivePlaneFan.Ray = 3 := by
    rw [Nat.card_congr (projectiveSpaceRayEquiv b₂ hi₂ hn).symm, Nat.card_eq_fintype_card,
      Fintype.card_option, Fintype.card_fin]
  have hne_gen : ∀ k : Option (Fin 2),
      ((1 : ℂ) ⊗ₜ[ℤ] projectiveSpaceGenerator b₂ k : ℂ ⊗[ℤ] (Fin 2 → ℤ)) ≠ 0 := fun k ↦ by
    cases k with
    | some j => rw [projectiveSpaceGenerator_some, ← he_apply j]; exact e.ne_zero j
    | none =>
      rw [hgen_none, neg_ne_zero]; intro h0
      have hcoord := congrArg (fun x ↦ e.repr x 0) h0; simp at hcoord
  have hdim_filt1 : ∀ k : Option (Fin 2),
      Module.finrank ℂ (T.filt (projectiveSpaceRay b₂ hi₂ hn k) 1) = 1 := fun k ↦ by
    rw [hray_filt1 k]; exact finrank_span_singleton (hne_gen k)
  have h1_mem : ∀ k : Option (Fin 2),
      1 ∈ T.dimJumpSet (projectiveSpaceRay b₂ hi₂ hn k) := fun k ↦
    (T.mem_dimJumpSet_iff _ 1).2 ⟨1, hdim_filt1 k⟩
  have hjump1 : ∀ k : Option (Fin 2),
      T.jumpSubspace (projectiveSpaceRay b₂ hi₂ hn k) 1 =
        Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℤ] projectiveSpaceGenerator b₂ k} := fun k ↦ by
    let ρk : projectivePlaneFan.Ray := projectiveSpaceRay b₂ hi₂ hn k
    have h1le : 1 ≤ Module.finrank ℂ T.carrier := by omega
    have hidx : T.jumpIndex ρk 1 = 1 := by
      apply le_antisymm
      · rw [KlyachkoFiltration.jumpIndex_def]
        refine csSup_le (T.nonempty_setOf_le_finrank ρk h1le) fun j hj ↦ ?_
        simp only [Set.mem_ofPred_eq] at hj; by_contra hgt
        have hlt : 1 < j := not_le.mp hgt
        rw [KlyachkoFiltration.tangent_filt_of_one_lt _ ρk hlt, finrank_bot] at hj; omega
      · exact (T.le_jumpIndex_iff ρk Nat.one_pos h1le 1).2 (by rw [hdim_filt1 k])
    rw [KlyachkoFiltration.jumpSubspace_def, hidx, hray_filt1 k]
  refine ⟨hdim, ?_, ?_⟩
  · rw [KlyachkoFiltration.satisfiesKlyachkoCompat_iff]; intro σ
    obtain ⟨k₀, hk₀⟩ := Fan.exists_le_projectiveSpaceCone_compl b₂ hi₂ σ.2
    let eR := projectiveSpaceRayEquiv b₂ hi₂ hn
    let S : Finset projectivePlaneFan.Ray := (Finset.univ.erase k₀).map eR.toEmbedding
    have hScard : S.card = 2 := by
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
        Fintype.card_option, Fintype.card_fin]
    have hmemS : ∀ ρ : projectivePlaneFan.Ray, ρ.toCone ≤ σ → ρ ∈ S := fun ρ hρ ↦ by
      rw [Finset.mem_map]; refine ⟨eR.symm ρ, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, by simp⟩
      have hk := eR.apply_symm_apply ρ
      refine (projectiveSpaceRay_le_maximalCone_iff b₂ hi₂ hn _ k₀).1 ?_
      rw [← projectiveSpaceRayEquiv_apply, hk]; exact hρ.trans (Subtype.coe_le_coe.1 hk₀)
    obtain ⟨ρ₁, ρ₂, _, hSeq⟩ := Finset.card_eq_two.1 hScard
    obtain ⟨B, hB₁, hB₂⟩ := exists_basis_adapted_two_filts (T.filt ρ₁) (T.filt ρ₂)
      (T.antitone_filt ρ₁) (T.exhaustive ρ₁) (T.separated ρ₁)
      (T.antitone_filt ρ₂) (T.exhaustive ρ₂) (T.separated ρ₂)
    rw [KlyachkoFiltration.isCoordSplitOnCone_iff]
    refine ⟨B, fun ρ hρ j ↦ ?_⟩
    have hρS := hSeq ▸ hmemS ρ hρ; simp only [Finset.mem_insert, Finset.mem_singleton] at hρS
    rcases hρS with rfl | rfl
    · exact hB₁ j
    · exact hB₂ j
  · rw [KlyachkoFiltration.not_isGloballySplit_iff_three_distinct_lines T hdim hray_card]
    refine ⟨fun ρ ↦ by
        have h := h1_mem ((projectiveSpaceRayEquiv b₂ hi₂ hn).symm ρ)
        simpa only [← projectiveSpaceRayEquiv_apply, Equiv.apply_symm_apply] using h,
      fun ρ₁ ρ₂ hne ↦ ?_⟩
    change T.jumpSubspace ρ₁ 1 ≠ T.jumpSubspace ρ₂ 1
    obtain ⟨k₁, rfl⟩ := (projectiveSpaceRayEquiv b₂ hi₂ hn).surjective ρ₁
    obtain ⟨k₂, rfl⟩ := (projectiveSpaceRayEquiv b₂ hi₂ hn).surjective ρ₂
    have hkne : k₁ ≠ k₂ := fun h ↦ hne (congrArg _ h)
    rw [projectiveSpaceRayEquiv_apply, projectiveSpaceRayEquiv_apply,
      hjump1 k₁, hjump1 k₂]; intro hspan_eq
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (hspan_eq ▸ Submodule.subset_span (Set.mem_singleton _))
    change (c • ((1 : ℂ) ⊗ₜ[ℤ] projectiveSpaceGenerator b₂ k₂) : ℂ ⊗[ℤ] (Fin 2 → ℤ)) =
      (1 : ℂ) ⊗ₜ[ℤ] projectiveSpaceGenerator b₂ k₁ at hc
    rcases k₁ with _ | j₁ <;> rcases k₂ with _ | j₂
    · exact hkne rfl
    · rw [hgen_none, projectiveSpaceGenerator_some, ← he_apply j₂] at hc
      fin_cases j₂
      · have h1 := congrArg (fun x ↦ e.repr x 1) hc; simp at h1
      · have h0 := congrArg (fun x ↦ e.repr x 0) hc; simp at h0
    · rw [hgen_none, projectiveSpaceGenerator_some, ← he_apply j₁] at hc
      have hdiff := congrArg (fun x ↦ e.repr x 0 - e.repr x 1) hc
      fin_cases j₁ <;> simp at hdiff
    · rw [projectiveSpaceGenerator_some, projectiveSpaceGenerator_some,
        ← he_apply j₁, ← he_apply j₂] at hc
      have hcoord := congrArg (fun x ↦ e.coord j₁ x) hc
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.coord_apply, e.repr_self, e.repr_self,
        Finsupp.single_eq_of_ne (fun h ↦ hkne (congrArg some h)),
        Finsupp.single_eq_same, smul_zero] at hcoord
      exact zero_ne_one hcoord

/-- Filtration-level `ℙ¹` decomposable counterexample: on `projectiveLineFan`, the two rank-2
decomposable filtrations `lineBundle 0 ⊕ lineBundle 0` and
`lineBundle (D_+ - D_-) ⊕ lineBundle 0` (whose underlying bundles on `ℙ¹` are both isomorphic to
`𝒪 ⊕ 𝒪` since `D_+ - D_- = div(χ^1)` is principal) are NOT isomorphic in `KlyachkoFiltration`
after shifting by ANY single principal character divisor `div(χ^m)`. -/
theorem projectiveLine_decomposable_not_iso_shift_principalDivisor :
    let D₀ : projectiveLineFan.Ray →₀ ℤ := 0
    let D₁ : projectiveLineFan.Ray →₀ ℤ :=
      projectiveLineFan.primeDivisor projectiveLinePosRay -
        projectiveLineFan.primeDivisor projectiveLineNegRay
    let E : KlyachkoFiltration.{0} projectiveLineFan :=
      (KlyachkoFiltration.lineBundle D₀).directSum (KlyachkoFiltration.lineBundle D₀)
    let F : KlyachkoFiltration.{0} projectiveLineFan :=
      (KlyachkoFiltration.lineBundle D₁).directSum (KlyachkoFiltration.lineBundle D₀)
    D₁ ∈ projectiveLineFan.principalDivisorHom.range ∧
    ∀ m : (Fin 1 → ℤ) →+ ℤ,
      IsEmpty (E ≅ F.shift (projectiveLineFan.principalDivisorHom m)) := by
  intro D₀ D₁ E F
  refine ⟨⟨((Pi.basisFun ℤ (Fin 1)).coord 0).toAddMonoidHom, by
    ext ρ; rcases eq_projectiveLinePosRay_or_negRay ρ with rfl | rfl
    · simp [D₁, projectiveLineFan.primeDivisor_apply_of_ne projectiveLinePosRay_ne_negRay,
        Module.Basis.coord_apply]
    · simp [D₁, projectiveLineFan.primeDivisor_apply_of_ne projectiveLinePosRay_ne_negRay.symm,
        Module.Basis.coord_apply]⟩, fun m ↦ ⟨fun e ↦ ?_⟩⟩
  have hD1_pos : D₁ projectiveLinePosRay = 1 := by
    simp [D₁, projectiveLineFan.primeDivisor_apply_of_ne projectiveLinePosRay_ne_negRay]
  have hD0_pos : D₀ projectiveLinePosRay = 0 := rfl
  let c : ℤ := projectiveLineFan.principalDivisorHom m projectiveLinePosRay
  have hULift_dim : Module.finrank ℂ (ULift.{0} ℂ) = 1 :=
    KlyachkoFiltration.finrank_lineBundle D₀
  have hF_dim1 : Module.finrank ℂ ((F.shift (projectiveLineFan.principalDivisorHom m)).filt
      projectiveLinePosRay (1 + c)) = 1 := by
    rw [KlyachkoFiltration.shift_filt,
      show 1 + c - projectiveLineFan.principalDivisorHom m projectiveLinePosRay = 1 by simp [c]]
    change Module.finrank ℂ
      (((KlyachkoFiltration.lineBundle D₁).filt projectiveLinePosRay 1).prod
        ((KlyachkoFiltration.lineBundle D₀).filt projectiveLinePosRay 1)) = 1
    rw [KlyachkoFiltration.lineBundle_filt, KlyachkoFiltration.lineBundle_filt,
      hD1_pos, hD0_pos, ite_eq_left (le_rfl : (1 : ℤ) ≤ 1),
      ite_eq_right (by omega : ¬ (1 : ℤ) ≤ 0)]
    let φ : ((⊤ : Submodule ℂ (ULift.{0} ℂ)) × (⊥ : Submodule ℂ (ULift.{0} ℂ))) ≃ₗ[ℂ]
        ((⊤ : Submodule ℂ (ULift.{0} ℂ)).prod (⊥ : Submodule ℂ (ULift.{0} ℂ))) :=
      { toFun := fun x ↦ ⟨(x.1.1, x.2.1), ⟨x.1.2, x.2.2⟩⟩
        invFun := fun y ↦ (⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩)
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    change Module.finrank ℂ ((⊤ : Submodule ℂ (ULift.{0} ℂ)).prod
      (⊥ : Submodule ℂ (ULift.{0} ℂ))) = 1
    rw [← φ.finrank_eq, Module.finrank_prod, finrank_top, finrank_bot, hULift_dim, add_zero]
  have hE_dim1 : Module.finrank ℂ (E.filt projectiveLinePosRay (1 + c)) = 1 :=
    (KlyachkoFiltration.finrank_filt_eq_of_iso e projectiveLinePosRay (1 + c)).trans hF_dim1
  have hE_step : E.filt projectiveLinePosRay (1 + c) = ⊤ ∨
      E.filt projectiveLinePosRay (1 + c) = ⊥ := by
    change ((KlyachkoFiltration.lineBundle D₀).filt projectiveLinePosRay (1 + c)).prod
        ((KlyachkoFiltration.lineBundle D₀).filt projectiveLinePosRay (1 + c)) = ⊤ ∨
      ((KlyachkoFiltration.lineBundle D₀).filt projectiveLinePosRay (1 + c)).prod
        ((KlyachkoFiltration.lineBundle D₀).filt projectiveLinePosRay (1 + c)) = ⊥
    rw [KlyachkoFiltration.lineBundle_filt, hD0_pos]
    by_cases hle : 1 + c ≤ 0
    · rw [ite_eq_left hle, Submodule.prod_top]; exact Or.inl rfl
    · rw [ite_eq_right hle, Submodule.prod_bot]; exact Or.inr rfl
  rcases hE_step with htop | hbot
  · rw [htop, finrank_top] at hE_dim1
    change Module.finrank ℂ ((ULift.{0} ℂ) × (ULift.{0} ℂ)) = 1 at hE_dim1
    rw [Module.finrank_prod, hULift_dim] at hE_dim1; omega
  · rw [hbot, finrank_bot] at hE_dim1; omega

end PaperLib.AlgebraicGeometry.Toric
