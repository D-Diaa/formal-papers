module

public import PaperLib.Algebra.DifferentialGraded.VoronovDerivedJacobi
public import PaperLib.Algebra.DifferentialGraded.LInfinityFiltration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Voronov's Full Derived $L_\infty[1]$-Algebra on $L'[1] \oplus \mathfrak{a}$

This module formalizes Voronov's second higher derived bracket theorem (Voronov 2005) on a
degree-`0` graded Lie algebra `(L, ℒ, bracket)` equipped with `V : VoronovQuadruple ℒ bracket`
and a graded Lie subalgebra `L' ⊆ L` preserved by `[Δ, -]`. The graded direct sum
`L'[1] ⊕ a` carries a shifted $L_\infty[1]$-algebra extending the abelian derived structure on `a`,
together with a canonical descending filtration giving a weak filtration of index `3` whenever
the filtration pieces stabilize to `⊥` in each degree.

## Main declarations

* `LInfinity.derivedHomOp_jacobi`
* `LInfinity.derivedLInfinity`, `LInfinity.derivedLInfinity_op_zero`,
  `LInfinity.derivedLInfinity_op_of`, `LInfinity.derivedLInfinity_op_one_left`,
  `LInfinity.derivedLInfinity_op_one_right`, `LInfinity.derivedLInfinity_op_two_left`,
  `LInfinity.derivedLInfinity_op_of_left_rest_right`, `LInfinity.derivedLInfinity_op_of_all_right`,
  `LInfinity.derivedLInfinity_op_ge_three_fst`, `LInfinity.derivedLInfinity_op_of_ne`.
* `LInfinity.abelianStrictHom`, `LInfinity.abelianStrictHom_toLinearMap`,
  `LInfinity.abelianSubalgebra`.
* `LInfinity.derivedBracketSpan`, `LInfinity.derivedBracketSpan_zero`,
  `LInfinity.derivedBracketSpan_succ`, `LInfinity.iterBracket_mem_derivedBracketSpan`,
  `LInfinity.derivedBracketSpan_antitone`.
* `LInfinity.derivedFiltration`, `LInfinity.derivedFiltration_one`,
  `LInfinity.derivedFiltration_antitone_succ`,
  `LInfinity.derivedLInfinity_op_mem_derivedFiltration`, `LInfinity.derivedWeakFiltration`.
* `LInfinity.witness_voronov_derived_nontrivial`.
-/

public section

open scoped BigOperators DirectSum

namespace LInfinity

universe u v

/-! ### 1. Higher Jacobi identity for `derivedHomOp` -/

section DerivedJacobi

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
  {ℒ : ℤ → Submodule R L} [DirectSum.Decomposition ℒ] {bracket : L →ₗ[R] L →ₗ[R] L}
  [hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket]
  (V : VoronovQuadruple ℒ bracket)
  (L' : Submodule R L) [hL' : IsGradedLieSubalgebra ℒ bracket L']
  (hΔL' : ∀ ⦃x : L⦄, x ∈ L' → bracket V.delta x ∈ L')

private lemma orderEmb_eq_congr {α : Type*} [LinearOrder α] {S₁ S₂ : Finset α}
    (hS : S₁ = S₂) {k₁ k₂ : ℕ} (h₁ : S₁.card = k₁) (h₂ : S₂.card = k₂) (b : Fin k₁) :
    S₁.orderEmbOfFin h₁ b =
      S₂.orderEmbOfFin h₂ (finCongr (by subst hS; exact h₁.symm.trans h₂) b) := by
  subst hS h₁ h₂; rfl

private lemma derivedHomOp_of_card_zero {k : ℕ} (hk : k = 0) (d : Fin k → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) :
    derivedHomOp V L' hΔL' k d z = 0 := by
  subst hk; exact MultilinearMap.congr_fun (derivedHomOp_zero V L' hΔL' d) z

omit hL' hΔL' in
private lemma iterBracket_of_card_zero {m : ℕ} (hm : m = 0) (w : L) (x : Fin m → L) :
    iterBracket bracket w x = w := by
  subst hm; exact iterBracket_zero bracket w x

private lemma derived_jacobi_partition_ge_three {k m : ℕ} (hk : 3 ≤ k)
    (d : Fin (k + m) → ℤ) (w : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a))
    (hL'_slots : ∀ a : Fin k, (w (Fin.castAdd m a)).2 = 0)
    (ha_slots : ∀ b : Fin m, (w (Fin.natAdd k b)).1 = 0) :
    derivedJacobiSumMultilinear V L' hΔL' (k + m) d w = 0 := by
  classical
  let M : ℤ → Type v := fun i ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)
  rw [derivedJacobiSumMultilinear_apply]
  refine sum_jacobiSummand_ofHomogeneous_eq_zero (M := M) (N := L × L)
    (fun i ↦ ({ toFun := fun p ↦ (p.1.1, p.2.1)
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl } : M i →ₗ[R] L × L))
    (fun _ a b h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
    (derivedHomOp V L' hΔL') (derivedHomOp_zero V L' hΔL') d w ?_
  let Lset : Finset (Fin (k + m)) := Finset.univ.image (Fin.castAdd m)
  have hLset_card : Lset.card = k := by
    simpa [Lset] using Finset.card_image_of_injective Finset.univ (Fin.castAdd_injective k m)
  have hLset_snd : ∀ s ∈ Lset, (w s).2 = 0 := fun s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨a, _, rfl⟩; exact hL'_slots a
  have h_snd_zero : ∀ S : Finset (Fin (k + m)),
      ((derivedHomOp V L' hΔL' (k + m - S.card + 1)
          (Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
            fun c : Fin (k + m - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
          (Fin.cons (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
              (fun b ↦ w (S.orderEmbOfFin rfl b)))
            fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c))).2 : L) = 0 := by
    intro S
    by_cases hcompl : 2 ≤ (Lset \ S).card
    · obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp hcompl
      have hs₁c : s₁ ∈ Sᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp hs₁).2
      have hs₂c : s₂ ∈ Sᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp hs₂).2
      let c₁ : Fin (k + m - S.card) := (Sᶜ.orderIsoOfFin (fin_card_compl S)).symm ⟨s₁, hs₁c⟩
      let c₂ : Fin (k + m - S.card) := (Sᶜ.orderIsoOfFin (fin_card_compl S)).symm ⟨s₂, hs₂c⟩
      have hc1_val : Sᶜ.orderEmbOfFin (fin_card_compl S) c₁ = s₁ :=
        congrArg Subtype.val ((Sᶜ.orderIsoOfFin (fin_card_compl S)).apply_symm_apply ⟨s₁, hs₁c⟩)
      have hc2_val : Sᶜ.orderEmbOfFin (fin_card_compl S) c₂ = s₂ :=
        congrArg Subtype.val ((Sᶜ.orderIsoOfFin (fin_card_compl S)).apply_symm_apply ⟨s₂, hs₂c⟩)
      have hc12 : c₁ ≠ c₂ := fun h ↦ hne (by rw [← hc1_val, ← hc2_val, h])
      let dS : Fin (k + m - S.card + 1) → ℤ :=
        Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
          fun c : Fin (k + m - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c)
      let wS : ∀ r, ↥(L' ⊓ ℒ (dS r + 1)) × ↥(ℒ (dS r) ⊓ V.a) :=
        Fin.cons (α := fun r ↦ ↥(L' ⊓ ℒ (dS r + 1)) × ↥(ℒ (dS r) ⊓ V.a))
          (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
            (fun b ↦ w (S.orderEmbOfFin rfl b)))
          fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c)
      have hsnd := derivedHomOp_snd_eq_zero_of_two_snd_zero V L' hΔL' (Nat.succ_pos _) dS wS
        (Fin.succ_inj.ne.mpr hc12)
        (Subtype.ext (by
          have hEq : (wS c₁.succ).2.1 = (w (Sᶜ.orderEmbOfFin (fin_card_compl S) c₁)).2.1 := rfl
          rw [hEq, hc1_val]
          exact congrArg Subtype.val (hLset_snd s₁ (Finset.mem_sdiff.mp hs₁).1)))
        (Subtype.ext (by
          have hEq : (wS c₂.succ).2.1 = (w (Sᶜ.orderEmbOfFin (fin_card_compl S) c₂)).2.1 := rfl
          rw [hEq, hc2_val]
          exact congrArg Subtype.val (hLset_snd s₂ (Finset.mem_sdiff.mp hs₂).1)))
      change ((derivedHomOp V L' hΔL' (k + m - S.card + 1) dS wS).2 : L) = 0
      rw [hsnd]; rfl
    · have hS_inter : 2 ≤ (Lset ∩ S).card := by
        have hpart := Finset.card_sdiff_add_card_inter Lset S
        omega
      obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp hS_inter
      let b₁ : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨s₁, (Finset.mem_inter.mp hs₁).2⟩
      let b₂ : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨s₂, (Finset.mem_inter.mp hs₂).2⟩
      have hb1_val : S.orderEmbOfFin rfl b₁ = s₁ :=
        congrArg Subtype.val
          ((S.orderIsoOfFin rfl).apply_symm_apply ⟨s₁, (Finset.mem_inter.mp hs₁).2⟩)
      have hb2_val : S.orderEmbOfFin rfl b₂ = s₂ :=
        congrArg Subtype.val
          ((S.orderIsoOfFin rfl).apply_symm_apply ⟨s₂, (Finset.mem_inter.mp hs₂).2⟩)
      have hb12 : b₁ ≠ b₂ := fun h ↦ hne (by rw [← hb1_val, ← hb2_val, h])
      have hin2 := derivedHomOp_snd_eq_zero_of_two_snd_zero V L' hΔL'
        (Nat.le_trans hS_inter (Finset.card_le_card Finset.inter_subset_right) |>.trans'
          (by omega))
        (fun b ↦ d (S.orderEmbOfFin rfl b)) (fun b ↦ w (S.orderEmbOfFin rfl b)) hb12
        (Subtype.ext (by
          rw [hb1_val]
          exact congrArg Subtype.val (hLset_snd s₁ (Finset.mem_inter.mp hs₁).1)))
        (Subtype.ext (by
          rw [hb2_val]
          exact congrArg Subtype.val (hLset_snd s₂ (Finset.mem_inter.mp hs₂).1)))
      by_cases hcompl0 : (Lset \ S).card = 0
      · have hLsub : Lset ⊆ S :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcompl0)
        have hS3 : 3 ≤ S.card := by have := Finset.card_le_card hLsub; omega
        have hin0 := derivedHomOp_eq_zero_of_ge_three_of_two_snd_zero V L' hΔL' hS3
          (fun b ↦ d (S.orderEmbOfFin rfl b)) (fun b ↦ w (S.orderEmbOfFin rfl b)) hb12
          (Subtype.ext (by
            rw [hb1_val]
            exact congrArg Subtype.val (hLset_snd s₁ (Finset.mem_inter.mp hs₁).1)))
          (Subtype.ext (by
            rw [hb2_val]
            exact congrArg Subtype.val (hLset_snd s₂ (Finset.mem_inter.mp hs₂).1)))
        rw [MultilinearMap.map_coord_zero _ (0 : Fin _) hin0]; rfl
      · obtain ⟨s₃, hs₃⟩ := Finset.card_pos.mp (by omega : 0 < (Lset \ S).card)
        have hs₃c : s₃ ∈ Sᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp hs₃).2
        let c₃ : Fin (k + m - S.card) := (Sᶜ.orderIsoOfFin (fin_card_compl S)).symm ⟨s₃, hs₃c⟩
        have hc3_val : Sᶜ.orderEmbOfFin (fin_card_compl S) c₃ = s₃ :=
          congrArg Subtype.val
            ((Sᶜ.orderIsoOfFin (fin_card_compl S)).apply_symm_apply ⟨s₃, hs₃c⟩)
        let dS : Fin (k + m - S.card + 1) → ℤ :=
          Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
            fun c : Fin (k + m - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c)
        let wS : ∀ r, ↥(L' ⊓ ℒ (dS r + 1)) × ↥(ℒ (dS r) ⊓ V.a) :=
          Fin.cons (α := fun r ↦ ↥(L' ⊓ ℒ (dS r + 1)) × ↥(ℒ (dS r) ⊓ V.a))
            (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
              (fun b ↦ w (S.orderEmbOfFin rfl b)))
            fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c)
        have hsnd := derivedHomOp_snd_eq_zero_of_two_snd_zero V L' hΔL' (Nat.succ_pos _) dS wS
          (Fin.succ_ne_zero c₃).symm
          (Subtype.ext (show (wS 0).2.1 = 0 from congrArg Subtype.val hin2))
          (Subtype.ext (by
            have hEq : (wS c₃.succ).2.1 = (w (Sᶜ.orderEmbOfFin (fin_card_compl S) c₃)).2.1 :=
              rfl
            rw [hEq, hc3_val]
            exact congrArg Subtype.val (hLset_snd s₃ (Finset.mem_sdiff.mp hs₃).1)))
        change ((derivedHomOp V L' hΔL' (k + m - S.card + 1) dS wS).2 : L) = 0
        rw [hsnd]; rfl
  have hout_of_hin1 : ∀ S : Finset (Fin (k + m)),
      (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
        (fun b ↦ w (S.orderEmbOfFin rfl b))).1 = 0 →
      (k + m - S.card + 1 = 1 ∨ k + m - S.card + 1 = 2 ∨ 3 ≤ k + m - S.card + 1) →
      koszulPermSign (d ∘ finCongr (fin_card_add_sub S)) (subsetShuffle S) •
        ((derivedHomOp V L' hΔL' (k + m - S.card + 1)
            (Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
              fun c : Fin (k + m - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
            (Fin.cons (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
                (fun b ↦ w (S.orderEmbOfFin rfl b)))
              fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c))).1 : L) = 0 := by
    intro S hin1 hcases
    let d_out : Fin (k + m - S.card + 1) → ℤ :=
      Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
        fun c : Fin (k + m - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c)
    let w_out : ∀ r, ↥(L' ⊓ ℒ (d_out r + 1)) × ↥(ℒ (d_out r) ⊓ V.a) :=
      Fin.cons (α := fun r ↦ ↥(L' ⊓ ℒ (d_out r + 1)) × ↥(ℒ (d_out r) ⊓ V.a))
        (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
          (fun b ↦ w (S.orderEmbOfFin rfl b)))
        fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c)
    have hw0_val : ((w_out 0).1 : L) = 0 :=
      (show ((w_out 0).1 : L) =
        ((derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
          (fun b ↦ w (S.orderEmbOfFin rfl b))).1 : L) from rfl).trans
        (congrArg Subtype.val hin1)
    rcases hcases with h1 | h2 | h3
    · let e1 := finCongr h1.symm
      have he1_id : ∀ a : Fin (k + m - S.card + 1), a = e1 (finCongr h1 a) := fun _ ↦ Fin.ext rfl
      have hcast := derivedHomOp_cast V L' hΔL' h1
        (d₁ := d_out) (d₂ := d_out ∘ e1) (fun a ↦ congrArg d_out (he1_id a))
        (z₁ := w_out) (z₂ := fun b ↦ w_out (e1 b))
        (fun a ↦ congrArg (fun r ↦ (w_out r).1.1) (he1_id a))
        (fun a ↦ congrArg (fun r ↦ (w_out r).2.1) (he1_id a))
      have h0_eq : e1 0 = 0 := Fin.ext rfl
      have h0_val : ((w_out (e1 0)).1 : L) = 0 := by rw [h0_eq, hw0_val]
      change koszulPermSign _ _ • ((derivedHomOp V L' hΔL' _ d_out w_out).1 : L) = 0
      rw [hcast.1, (derivedHomOp_one_apply V L' hΔL' _ _).1, h0_val, map_zero, neg_zero, smul_zero]
    · let e2 := finCongr h2.symm
      have he2_id : ∀ a : Fin (k + m - S.card + 1), a = e2 (finCongr h2 a) := fun _ ↦ Fin.ext rfl
      have hcast := derivedHomOp_cast V L' hΔL' h2
        (d₁ := d_out) (d₂ := d_out ∘ e2) (fun a ↦ congrArg d_out (he2_id a))
        (z₁ := w_out) (z₂ := fun b ↦ w_out (e2 b))
        (fun a ↦ congrArg (fun r ↦ (w_out r).1.1) (he2_id a))
        (fun a ↦ congrArg (fun r ↦ (w_out r).2.1) (he2_id a))
      have h0_eq : e2 0 = 0 := Fin.ext rfl
      have h0_val : ((w_out (e2 0)).1 : L) = 0 := by rw [h0_eq, hw0_val]
      change koszulPermSign _ _ • ((derivedHomOp V L' hΔL' _ d_out w_out).1 : L) = 0
      rw [hcast.1, (derivedHomOp_two_apply V L' hΔL' _ _).1, h0_val,
        map_zero, LinearMap.zero_apply, smul_zero, smul_zero]
    · rw [derivedHomOp_ge_three_fst V L' hΔL' h3, ZeroMemClass.coe_zero, smul_zero]
  have h_fst_zero : (∑ S : Finset (Fin (k + m)),
      koszulPermSign (d ∘ finCongr (fin_card_add_sub S)) (subsetShuffle S) •
        ((derivedHomOp V L' hΔL' (k + m - S.card + 1)
            (Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
              fun c : Fin (k + m - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
            (Fin.cons (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
                (fun b ↦ w (S.orderEmbOfFin rfl b)))
              fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c))).1 : L)) = 0 := by
    by_cases hkm : k = 3 ∧ m = 0
    · rcases hkm with ⟨rfl, rfl⟩
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun S : Finset (Fin (3 + 0)) ↦ S.card = 2)]
      have hrest : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (3 + 0)) ↦ ¬ S.card = 2),
          koszulPermSign (d ∘ finCongr (fin_card_add_sub S)) (subsetShuffle S) •
            ((derivedHomOp V L' hΔL' (3 + 0 - S.card + 1)
                (Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
                  fun c : Fin (3 + 0 - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
                (Fin.cons (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
                    (fun b ↦ w (S.orderEmbOfFin rfl b)))
                  fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c))).1 : L)) = 0 := by
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hne2 : S.card ≠ 2 := (Finset.mem_filter.mp hS).2
        have hle3 : S.card ≤ 3 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 3)
        rcases Nat.lt_or_gt_of_ne hne2 with hlt | hgt
        · by_cases hS0 : S.card = 0
          · obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS0
            have h0' : derivedHomOp V L' hΔL' (∅ : Finset (Fin 3)).card
                (fun b ↦ d ((∅ : Finset (Fin 3)).orderEmbOfFin rfl b))
                (fun b ↦ w ((∅ : Finset (Fin 3)).orderEmbOfFin rfl b)) = 0 :=
              derivedHomOp_of_card_zero V L' hΔL' Finset.card_empty _ _
            rw [MultilinearMap.map_coord_zero _ (0 : Fin _) h0']; simp
          · rw [derivedHomOp_ge_three_fst V L' hΔL' (by omega), ZeroMemClass.coe_zero, smul_zero]
        · have hS3 : S.card = 3 := by omega
          exact hout_of_hin1 S (derivedHomOp_ge_three_fst V L' hΔL' (by omega) _ _)
            (Or.inl (by omega))
      rw [hrest, add_zero]
      have hflt : Finset.univ.filter (fun S : Finset (Fin (3 + 0)) ↦ S.card = 2) =
          ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by decide
      rw [hflt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have hpair : ∀ {S : Finset (Fin 3)} (hS : S.card = 2) {a b : Fin 3},
          a ∈ S → b ∈ S → a < b → S.orderEmbOfFin hS 0 = a ∧ S.orderEmbOfFin hS 1 = b := by
        intro S hS a b ha hb hab
        let f : Fin 2 → Fin 3 := Fin.cases a (fun _ ↦ b)
        have hf : StrictMono f := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp at hij
          exact hab
        have hu := congrFun (Finset.orderEmbOfFin_unique hS
          (fun r ↦ by fin_cases r <;> assumption) hf)
        exact ⟨(hu 0).symm, (hu 1).symm⟩
      have hsing : ∀ {T : Finset (Fin 3)} (hT : T.card = 1) {c : Fin 3},
          T = {c} → T.orderEmbOfFin hT 0 = c := by
        intro T hT c hEq
        have hm : T.orderEmbOfFin hT 0 ∈ ({c} : Finset (Fin 3)) :=
          hEq ▸ Finset.orderEmbOfFin_mem T hT 0
        simpa using hm
      have heval : ∀ (S : Finset (Fin 3)) (hS : S.card = 2) (a b c : Fin 3),
          S.orderEmbOfFin hS 0 = a → S.orderEmbOfFin hS 1 = b →
          Sᶜ.orderEmbOfFin (by rw [fin_card_compl, hS]) 0 = c →
          ((derivedHomOp V L' hΔL' (3 + 0 - S.card + 1)
            (Fin.cons ((∑ b' : Fin S.card, d (S.orderEmbOfFin rfl b')) + 1)
              fun c' : Fin (3 + 0 - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c'))
            (Fin.cons (derivedHomOp V L' hΔL' S.card
                (fun b' ↦ d (S.orderEmbOfFin rfl b'))
                (fun b' ↦ w (S.orderEmbOfFin rfl b')))
              fun c' ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c'))).1 : L) =
            (d a + d b + 1 + 1).negOnePow • (d a + 1).negOnePow •
              bracket (bracket (w a).1.1 (w b).1.1) (w c).1.1 := by
        intro S hS a b c ha hb hc
        have hdS : ∀ r : Fin S.card,
            S.orderEmbOfFin rfl r = ![a, b] (finCongr hS r) := fun r ↦ by
          rw [orderEmb_eq_congr rfl rfl hS r]
          have hfin : finCongr hS r = 0 ∨ finCongr hS r = 1 := by
            rcases (by omega : (finCongr hS r).1 = 0 ∨ (finCongr hS r).1 = 1) with h0 | h1
            · left; exact Fin.ext h0
            · right; exact Fin.ext h1
          rcases hfin with h0 | h1
          · rw [h0, ha]; rfl
          · rw [h1, hb]; rfl
        have hc0 : Sᶜ.orderEmbOfFin (fin_card_compl S) ⟨0, by omega⟩ = c :=
          (orderEmb_eq_congr rfl (fin_card_compl S) (by rw [fin_card_compl, hS])
            ⟨0, by omega⟩).trans hc
        let d2 : Fin 2 → ℤ := fun r ↦ d (![a, b] r)
        let z2 : ∀ r : Fin 2, ↥(L' ⊓ ℒ (d2 r + 1)) × ↥(ℒ (d2 r) ⊓ V.a) :=
          fun r ↦ w (![a, b] r)
        have hin := derivedHomOp_cast V L' hΔL' hS
          (d₁ := fun b' ↦ d (S.orderEmbOfFin rfl b')) (d₂ := d2)
          (fun r ↦ by rw [hdS r])
          (z₁ := fun b' ↦ w (S.orderEmbOfFin rfl b')) (z₂ := z2)
          (fun r ↦ by rw [hdS r])
          (fun r ↦ by rw [hdS r])
        have hsum : (∑ b' : Fin S.card, d (S.orderEmbOfFin rfl b')) + 1 =
            (∑ r : Fin 2, d2 r) + 1 := by
          rw [← (finCongr hS).symm.sum_comp]
          exact congrArg (· + 1) (Finset.sum_congr rfl fun r _ ↦ by
            change d (S.orderEmbOfFin rfl ((finCongr hS).symm r)) = d (![a, b] r)
            have hs := hdS ((finCongr hS).symm r)
            rw [Equiv.apply_symm_apply] at hs; rw [hs])
        let dOut2 : Fin 2 → ℤ := Fin.cons ((∑ r : Fin 2, d2 r) + 1) (fun _ : Fin 1 ↦ d c)
        let wOut2 : ∀ r : Fin 2, ↥(L' ⊓ ℒ (dOut2 r + 1)) × ↥(ℒ (dOut2 r) ⊓ V.a) :=
          Fin.cons (α := fun r ↦ ↥(L' ⊓ ℒ (dOut2 r + 1)) × ↥(ℒ (dOut2 r) ⊓ V.a))
            (derivedHomOp V L' hΔL' 2 d2 z2) (fun _ ↦ w c)
        have har2 : 3 + 0 - S.card + 1 = 2 := by omega
        let d_LHS : Fin (3 + 0 - S.card + 1) → ℤ :=
          Fin.cons ((∑ b' : Fin S.card, d (S.orderEmbOfFin rfl b')) + 1)
            fun c' ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c')
        let z_LHS : ∀ r, ↥(L' ⊓ ℒ (d_LHS r + 1)) × ↥(ℒ (d_LHS r) ⊓ V.a) :=
          Fin.cons (α := fun r ↦ ↥(L' ⊓ ℒ (d_LHS r + 1)) × ↥(ℒ (d_LHS r) ⊓ V.a))
            (derivedHomOp V L' hΔL' S.card (fun b' ↦ d (S.orderEmbOfFin rfl b'))
              (fun b' ↦ w (S.orderEmbOfFin rfl b')))
            fun c' ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c')
        have hout := derivedHomOp_cast V L' hΔL' har2
          (d₁ := d_LHS) (d₂ := dOut2)
          (fun r ↦ by
            rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
            · exact hsum
            · have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega)
              have hr1 : finCongr har2 j.succ = (0 : Fin 1).succ := Fin.ext (by simp [hj0])
              have hL : d_LHS j.succ = d (Sᶜ.orderEmbOfFin (fin_card_compl S) j) := rfl
              have hR : dOut2 (finCongr har2 j.succ) = d c := congrArg dOut2 hr1
              rw [hL, hR, hj0, hc0])
          (z₁ := z_LHS) (z₂ := wOut2)
          (fun r ↦ by
            rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
            · exact hin.1
            · have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega)
              have hr1 : finCongr har2 j.succ = (0 : Fin 1).succ := Fin.ext (by simp [hj0])
              have hL : ((z_LHS j.succ).1 : L) =
                  ((w (Sᶜ.orderEmbOfFin (fin_card_compl S) j)).1 : L) := rfl
              have hR : ((wOut2 (finCongr har2 j.succ)).1 : L) = ((w c).1 : L) :=
                congrArg (fun idx ↦ ((wOut2 idx).1 : L)) hr1
              rw [hL, hR, hj0, hc0])
          (fun r ↦ by
            rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
            · exact hin.2
            · have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega)
              have hr1 : finCongr har2 j.succ = (0 : Fin 1).succ := Fin.ext (by simp [hj0])
              have hL : ((z_LHS j.succ).2 : L) =
                  ((w (Sᶜ.orderEmbOfFin (fin_card_compl S) j)).2 : L) := rfl
              have hR : ((wOut2 (finCongr har2 j.succ)).2 : L) = ((w c).2 : L) :=
                congrArg (fun idx ↦ ((wOut2 idx).2 : L)) hr1
              rw [hL, hR, hj0, hc0])
        change ((derivedHomOp V L' hΔL' _ d_LHS z_LHS).1 : L) = _
        rw [hout.1, (derivedHomOp_two_apply V L' hΔL' dOut2 wOut2).1]
        have hdOut0 : dOut2 0 = d a + d b + 1 := by
          change (∑ r : Fin 2, d (![a, b] r)) + 1 = d a + d b + 1
          rw [Fin.sum_univ_two]; rfl
        have hw0 : ((wOut2 0).1 : L) = (d a + 1).negOnePow • bracket (w a).1.1 (w b).1.1 := by
          change ((derivedHomOp V L' hΔL' 2 d2 z2).1 : L) = _
          rw [(derivedHomOp_two_apply V L' hΔL' d2 z2).1]; rfl
        have hw1 : ((wOut2 1).1 : L) = (w c).1.1 := rfl
        rw [hw0, hw1, hdOut0, LinearMap.map_smul_of_tower, LinearMap.smul_apply, smul_comm]
      have h01 := heval {0, 1} (by decide) 0 1 2
        (hpair (a := 0) (b := 1) (by decide) (by decide) (by decide) (by decide)).1
        (hpair (a := 0) (b := 1) (by decide) (by decide) (by decide) (by decide)).2
        (hsing (c := 2) (by decide) (by decide))
      have h02 := heval {0, 2} (by decide) 0 2 1
        (hpair (a := 0) (b := 2) (by decide) (by decide) (by decide) (by decide)).1
        (hpair (a := 0) (b := 2) (by decide) (by decide) (by decide) (by decide)).2
        (hsing (c := 1) (by decide) (by decide))
      have h12 := heval {1, 2} (by decide) 1 2 0
        (hpair (a := 1) (b := 2) (by decide) (by decide) (by decide) (by decide)).1
        (hpair (a := 1) (b := 2) (by decide) (by decide) (by decide) (by decide)).2
        (hsing (c := 0) (by decide) (by decide))
      have hp01 : (∏ x ∈ ({0, 1} : Finset (Fin 3)),
          if (2 : Fin 3) < x then (d x * d 2).negOnePow else 1) = 1 := by
        rw [Finset.prod_pair (by decide)]; simp [Fin.lt_def]
      have hp02 : (∏ x ∈ ({0, 2} : Finset (Fin 3)),
          if (1 : Fin 3) < x then (d x * d 1).negOnePow else 1) = (d 2 * d 1).negOnePow := by
        rw [Finset.prod_pair (by decide)]; simp [Fin.lt_def]
      have hp12 : (∏ x ∈ ({1, 2} : Finset (Fin 3)),
          if (0 : Fin 3) < x then (d x * d 0).negOnePow else 1) =
          (d 1 * d 0).negOnePow * (d 2 * d 0).negOnePow := by
        rw [Finset.prod_pair (by decide)]; simp [Fin.lt_def]
      rw [h01, h02, h12, koszulPermSign_subsetShuffle _ {0, 1},
        koszulPermSign_subsetShuffle _ {0, 2}, koszulPermSign_subsetShuffle _ {1, 2},
        show ({0, 1} : Finset (Fin 3))ᶜ = {2} by decide,
        show ({0, 2} : Finset (Fin 3))ᶜ = {1} by decide,
        show ({1, 2} : Finset (Fin 3))ᶜ = {0} by decide]
      simp only [Finset.prod_singleton]
      change _ • _ + (_ • _ + _ • _) = 0
      rw [hp01, hp02, hp12]
      simp only [smul_smul, ← Int.negOnePow_add, one_mul]
      have s1 : (d 0 + d 1 + 1 + 1 + (d 0 + 1)).negOnePow = (d 1 + 1).negOnePow := by
        rw [Int.negOnePow_eq_iff]; exact ⟨d 0 + 1, by ring⟩
      have s2 : (d 2 * d 1 + (d 0 + d 2 + 1 + 1 + (d 0 + 1))).negOnePow =
          (d 1 * d 2 + d 2 + 1).negOnePow := by
        rw [Int.negOnePow_eq_iff]; exact ⟨d 0 + 1, by ring⟩
      have s3 : (d 1 * d 0 + d 2 * d 0 + (d 1 + d 2 + 1 + 1 + (d 1 + 1))).negOnePow =
          (d 0 * d 1 + d 0 * d 2 + d 2 + 1).negOnePow := by
        rw [Int.negOnePow_eq_iff]; exact ⟨d 1 + 1, by ring⟩
      rw [s1, s2, s3, ← add_assoc]
      exact shiftedLieJacobiThree (bracket := bracket) d fun r ↦ ⟨(w r).1.1, (w r).1.2.2⟩
    · refine Finset.sum_eq_zero fun S _ ↦ ?_
      by_cases hS0 : S.card = 0
      · obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS0
        have h0' : derivedHomOp V L' hΔL' (∅ : Finset (Fin (k + m))).card
            (fun b ↦ d ((∅ : Finset (Fin (k + m))).orderEmbOfFin rfl b))
            (fun b ↦ w ((∅ : Finset (Fin (k + m))).orderEmbOfFin rfl b)) = 0 :=
          derivedHomOp_of_card_zero V L' hΔL' Finset.card_empty _ _
        rw [MultilinearMap.map_coord_zero _ (0 : Fin _) h0']; simp
      · by_cases hS12 : S.card = 1 ∨ S.card = 2
        · have hge3 : 3 ≤ k + m - S.card + 1 := by
            rcases hS12 with hS1 | hS2
            · omega
            · by_contra hlt
              have hk3 : k = 3 := by omega
              have hm0 : m = 0 := by omega
              exact hkm ⟨hk3, hm0⟩
          rw [derivedHomOp_ge_three_fst V L' hΔL' hge3, ZeroMemClass.coe_zero, smul_zero]
        · have hS3 : 3 ≤ S.card := by omega
          exact hout_of_hin1 S (derivedHomOp_ge_three_fst V L' hΔL' hS3 _ _) (by omega)
  ext
  · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, LinearMap.coe_mk, AddHom.coe_mk,
      Units.smul_def]
    exact h_fst_zero
  · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_eq_zero fun S _ ↦ by rw [h_snd_zero S, smul_zero]

private lemma derived_jacobi_partition_zero [Invertible (2 : R)] {n : ℕ}
    (d : Fin n → ℤ) (w : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a))
    (hw : ∀ r, (w r).1 = 0) :
    derivedJacobiSumMultilinear V L' hΔL' n d w = 0 := by
  classical
  let M : ℤ → Type v := fun i ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)
  rw [derivedJacobiSumMultilinear_apply]
  refine sum_jacobiSummand_ofHomogeneous_eq_zero (M := M) (N := L × L)
    (fun i ↦ ({ toFun := fun p ↦ (p.1.1, p.2.1)
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl } : M i →ₗ[R] L × L))
    (fun _ a b h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
    (derivedHomOp V L' hΔL') (derivedHomOp_zero V L' hΔL') d w ?_
  have h_fst_zero : ∀ S : Finset (Fin n),
      (derivedHomOp V L' hΔL' (n - S.card + 1)
          (Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
            fun c : Fin (n - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
          (Fin.cons (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
              (fun b ↦ w (S.orderEmbOfFin rfl b)))
            fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c))).1 = 0 := by
    intro S
    by_cases hS : S.card = 0
    · obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS
      have h0' : derivedHomOp V L' hΔL' (∅ : Finset (Fin n)).card
          (fun b ↦ d ((∅ : Finset (Fin n)).orderEmbOfFin rfl b))
          (fun b ↦ w ((∅ : Finset (Fin n)).orderEmbOfFin rfl b)) = 0 :=
        derivedHomOp_of_card_zero V L' hΔL' Finset.card_empty _ _
      rw [MultilinearMap.map_coord_zero _ (0 : Fin _) h0']; rfl
    · have hin1 : (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
          (fun b ↦ w (S.orderEmbOfFin rfl b))).1 = 0 :=
        (derivedHomOp_of_all_fst_zero V L' hΔL' (Nat.pos_of_ne_zero hS) _ _
          (fun b ↦ hw _)).1
      refine (derivedHomOp_of_all_fst_zero V L' hΔL' (Nat.succ_pos _) _ _ ?_).1
      intro r; cases r using Fin.cases with
      | zero => exact hin1
      | succ c => exact hw _
  have h_snd_sum : (∑ S : Finset (Fin n),
      koszulPermSign (d ∘ finCongr (fin_card_add_sub S)) (subsetShuffle S) •
        ((derivedHomOp V L' hΔL' (n - S.card + 1)
            (Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
              fun c : Fin (n - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
            (Fin.cons (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
                (fun b ↦ w (S.orderEmbOfFin rfl b)))
              fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c))).2 : L)) = 0 := by
    refine (Finset.sum_congr rfl fun S _ ↦ ?_).trans
      (sum_proj_iterBracket_delta_eq_zero V d fun r ↦ (w r).2)
    congr 1; by_cases hS : S.card = 0
    · obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS
      have h0' : derivedHomOp V L' hΔL' (∅ : Finset (Fin n)).card
          (fun b ↦ d ((∅ : Finset (Fin n)).orderEmbOfFin rfl b))
          (fun b ↦ w ((∅ : Finset (Fin n)).orderEmbOfFin rfl b)) = 0 :=
        derivedHomOp_of_card_zero V L' hΔL' Finset.card_empty _ _
      have hib0 : (iterBracket bracket V.delta fun b : Fin (∅ : Finset (Fin n)).card ↦
            ((w ((∅ : Finset (Fin n)).orderEmbOfFin rfl b)).2 : L)) = V.delta :=
        iterBracket_of_card_zero (bracket := bracket) Finset.card_empty V.delta _
      rw [MultilinearMap.map_coord_zero _ (0 : Fin _) h0', Prod.snd_zero, ZeroMemClass.coe_zero,
        hib0, V.proj_delta, iterBracket_cons, map_zero, iterBracket_zero_left, map_zero]
    · have hin2 : ((derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
          (fun b ↦ w (S.orderEmbOfFin rfl b))).2 : L) =
          V.proj (iterBracket bracket V.delta fun b ↦ (w (S.orderEmbOfFin rfl b)).2.1) :=
        (derivedHomOp_of_all_fst_zero V L' hΔL' (Nat.pos_of_ne_zero hS) _ _
          (fun b ↦ hw _)).2
      rw [(derivedHomOp_of_all_fst_zero V L' hΔL' (Nat.succ_pos _) _ _
        (Fin.cases (derivedHomOp_of_all_fst_zero V L' hΔL' (Nat.pos_of_ne_zero hS) _ _
          (fun b ↦ hw _)).1 fun c ↦ hw _)).2]
      congr 2; funext r; cases r using Fin.cases with
      | zero => exact hin2
      | succ c => rfl
  ext
  · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_eq_zero fun S _ ↦ by rw [h_fst_zero S, ZeroMemClass.coe_zero, smul_zero]
  · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero, LinearMap.coe_mk, AddHom.coe_mk,
      Units.smul_def]
    exact h_snd_sum

/-- Shifted higher Jacobi identity for `derivedHomOp`. -/
theorem derivedHomOp_jacobi [Invertible (2 : R)] :
    ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ (d : Fin n → ℤ)
      (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)),
      ∑ i ∈ (Finset.Icc 1 n).attach,
        jacobiSummand
          (fun k ↦ liftMultilinear fun d' ↦
            (DirectSum.lof R ℤ (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a))
              ((∑ r, d' r) + 1)).compMultilinearMap (derivedHomOp V L' hΔL' k d'))
          i.1 (n - i.1) (d ∘ finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2))
          (fun r ↦ z (finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2) r)) = 0 := by
  classical
  intro n _ d z
  let zL : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a) := fun r ↦ ((z r).1, 0)
  let zR : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a) := fun r ↦ (0, (z r).2)
  have hz_eq : z = zL + zR := funext fun r ↦ by ext <;> simp [zL, zR]
  rw [← derivedJacobiSumMultilinear_apply V L' hΔL' n d z,
    hz_eq, (derivedJacobiSumMultilinear V L' hΔL' n d).map_add_univ zL zR]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  let w : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a) := T.piecewise zL zR
  by_cases hT0 : T.card = 0
  · obtain rfl : T = ∅ := Finset.card_eq_zero.mp hT0
    exact derived_jacobi_partition_zero V L' hΔL' d w (fun r ↦ by simp [w, zR])
  · let e := finCongr (fin_card_add_sub T)
    let τ : Equiv.Perm (Fin n) := e.symm.trans ((subsetShuffle T).trans e)
    have hperm := jacobi_perm (M := fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a))
      (fun k ↦ liftMultilinear fun d' ↦
        (DirectSum.lof R ℤ (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a))
          ((∑ r, d' r) + 1)).compMultilinearMap (derivedHomOp V L' hΔL' k d'))
      (fun k d' x' m hm ↦ by
        rw [liftMultilinear_of, LinearMap.compMultilinearMap_apply, DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne _ _ _ hm])
      (fun k d' x' σ ↦ by
        rw [liftMultilinear_of, LinearMap.compMultilinearMap_apply, DirectSum.lof_eq_of,
          liftMultilinear_of, LinearMap.compMultilinearMap_apply, DirectSum.lof_eq_of]
        exact derivedHomOp_symm V L' hΔL' k d' x' σ)
      n d w τ
    have hperm' : derivedJacobiSumMultilinear V L' hΔL' n (d ∘ τ) (fun r ↦ w (τ r)) =
        koszulPermSign d τ • derivedJacobiSumMultilinear V L' hΔL' n d w :=
      (derivedJacobiSumMultilinear_apply V L' hΔL' n (d ∘ τ) (fun r ↦ w (τ r))).trans
        (hperm.trans (congrArg (koszulPermSign d τ • ·)
          (derivedJacobiSumMultilinear_apply V L' hΔL' n d w).symm))
    suffices hzero : derivedJacobiSumMultilinear V L' hΔL' n (d ∘ τ) (fun r ↦ w (τ r)) = 0 by
      have hsm : koszulPermSign d τ • derivedJacobiSumMultilinear V L' hΔL' n d w = 0 :=
        hperm'.symm.trans hzero
      exact (by simpa [smul_smul] using congrArg (fun u ↦ (koszulPermSign d τ)⁻¹ • u) hsm :
        derivedJacobiSumMultilinear V L' hΔL' n d w = 0)
    have hTle : T.card ≤ n := (Finset.card_le_univ T).trans_eq (Fintype.card_fin n)
    have hτ_cast : ∀ a : Fin T.card,
        τ (e (Fin.castAdd (n - T.card) a)) = T.orderEmbOfFin rfl a := fun a ↦ by
      dsimp [τ]; rw [Equiv.symm_apply_apply]
      exact finCongr_subsetShuffle_castAdd T a
    have hτ_nat : ∀ b : Fin (n - T.card),
        τ (e (Fin.natAdd T.card b)) = Tᶜ.orderEmbOfFin (fin_card_compl T) b := fun b ↦ by
      dsimp [τ]; rw [Equiv.symm_apply_apply]
      exact finCongr_subsetShuffle_natAdd T (fin_card_compl T) b
    have hw_in : ∀ a : Fin T.card,
        (w (τ (e (Fin.castAdd (n - T.card) a)))).2 = 0 := fun a ↦ by
      rw [hτ_cast]
      change (T.piecewise zL zR (T.orderEmbOfFin rfl a)).2 = 0
      rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.orderEmbOfFin_mem T rfl a)]
    have hw_out : ∀ b : Fin (n - T.card),
        (w (τ (e (Fin.natAdd T.card b)))).1 = 0 := fun b ↦ by
      rw [hτ_nat]
      have hnot : Tᶜ.orderEmbOfFin (fin_card_compl T) b ∉ T :=
        Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Tᶜ (fin_card_compl T) b)
      change (T.piecewise zL zR (Tᶜ.orderEmbOfFin (fin_card_compl T) b)).1 = 0
      simp [Finset.piecewise_eq_of_notMem _ _ _ hnot, zR]
    by_cases hT1 : T.card = 1
    · have h1m : n - T.card + 1 = n := by omega
      let idx1 : Fin (n - T.card + 1) → Fin n := fun s ↦
        Fin.cases (e (Fin.castAdd (n - T.card) ⟨0, by omega⟩))
          (fun j ↦ e (Fin.natAdd T.card j)) s
      have hidx1 : ∀ r : Fin n, idx1 (finCongr h1m.symm r) = r := fun r ↦ by
        rcases Fin.eq_zero_or_eq_succ (finCongr h1m.symm r) with h0 | ⟨j, hj⟩
        · rw [h0]
          have hr0 : r.1 = 0 := by simpa using congrArg Fin.val h0
          exact Fin.ext (by simp [idx1, e, hr0])
        · rw [hj]
          have hrj : r.1 = j.1 + 1 := by simpa using congrArg Fin.val hj
          exact Fin.ext (by simp [idx1, e, hT1, hrj, add_comm])
      rw [derivedJacobiSumMultilinear_congr V L' hΔL' h1m.symm
        (d₂ := fun s ↦ (d ∘ τ) (idx1 s)) (z₂ := fun s ↦ w (τ (idx1 s)))
        (fun r ↦ by rw [hidx1 r]) (fun r ↦ by rw [hidx1 r]; exact ⟨rfl, rfl⟩)]
      exact derivedJacobiSum_one_left V L' hΔL' (fun s ↦ (d ∘ τ) (idx1 s))
        (fun s ↦ w (τ (idx1 s))) (hw_in ⟨0, by omega⟩) (fun j ↦ hw_out j)
    · by_cases hT2 : T.card = 2
      · have h2m : 2 + (n - T.card) = n := by omega
        let idx2 : Fin (2 + (n - T.card)) → Fin n := fun s ↦ e (finCongr (by rw [hT2]) s)
        have hidx2 : ∀ r : Fin n, idx2 (finCongr h2m.symm r) = r := fun r ↦
          Fin.ext (by simp [idx2, e])
        have h2_0 : idx2 0 = e (Fin.castAdd (n - T.card) ⟨0, by omega⟩) :=
          congrArg e (Fin.ext (by simp [hT2]))
        have h2_1 : idx2 1 = e (Fin.castAdd (n - T.card) ⟨1, by omega⟩) :=
          congrArg e (Fin.ext (by
            simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]
            change 1 % (2 + (n - T.card)) = 1
            exact Nat.mod_eq_of_lt (by omega)))
        have h2_j : ∀ j : Fin (n - T.card),
            idx2 ⟨j.1 + 2, by omega⟩ = e (Fin.natAdd T.card j) := fun j ↦
          congrArg e (Fin.ext (by simp [hT2, add_comm]))
        rw [derivedJacobiSumMultilinear_congr V L' hΔL' h2m.symm
          (d₂ := fun s ↦ (d ∘ τ) (idx2 s)) (z₂ := fun s ↦ w (τ (idx2 s)))
          (fun r ↦ by rw [hidx2 r]) (fun r ↦ by rw [hidx2 r]; exact ⟨rfl, rfl⟩)]
        exact derivedJacobiSum_two_left V L' hΔL' (fun s ↦ (d ∘ τ) (idx2 s))
          (fun s ↦ w (τ (idx2 s))) (by rw [h2_0]; exact hw_in ⟨0, by omega⟩)
          (by rw [h2_1]; exact hw_in ⟨1, by omega⟩)
          (fun j ↦ by rw [h2_j j]; exact hw_out j)
      · have hT3 : 3 ≤ T.card := by omega
        have hkm : T.card + (n - T.card) = n := fin_card_add_sub T
        rw [derivedJacobiSumMultilinear_congr V L' hΔL' hkm.symm
          (d₂ := fun s ↦ (d ∘ τ) (e s)) (z₂ := fun s ↦ w (τ (e s)))
          (fun r ↦ by simp only [Function.comp_apply, e]; rfl)
          (fun r ↦ by simp only [Function.comp_apply]; exact ⟨rfl, rfl⟩)]
        exact derived_jacobi_partition_ge_three V L' hΔL' hT3 _ _ hw_in hw_out

end DerivedJacobi

/-! ### 2. Full derived $L_\infty[1]$-algebra `derivedLInfinity` and abelian embedding -/

section DerivedAlgebra

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
  {ℒ : ℤ → Submodule R L} [DirectSum.Decomposition ℒ] {bracket : L →ₗ[R] L →ₗ[R] L}
  [hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket]
  (V : VoronovQuadruple ℒ bracket)
  (L' : Submodule R L) [hL' : IsGradedLieSubalgebra ℒ bracket L']
  (hΔL' : ∀ ⦃x : L⦄, x ∈ L' → bracket V.delta x ∈ L')

/-- Voronov's second higher derived bracket theorem (Voronov 2005, Theorem 2.6): under
`Invertible (2 : R)`, `L'[1] ⊕ V.a` carries a canonical $L_\infty[1]$-algebra structure. -/
def derivedLInfinity [Invertible (2 : R)] :
    LInfinity.Algebra R (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) :=
  Algebra.ofHomogeneous (derivedHomOp V L' hΔL') (derivedHomOp_zero V L' hΔL')
    (derivedHomOp_symm V L' hΔL') (derivedHomOp_jacobi V L' hΔL')

/-- Vanishing of the nullary operation of `derivedLInfinity`. -/
theorem derivedLInfinity_op_zero [Invertible (2 : R)]
    (z : Fin 0 → ⨁ i : ℤ, ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) :
    (derivedLInfinity V L' hΔL').op 0 z = 0 := by
  simp [(derivedLInfinity V L' hΔL').op_zero]

/-- Evaluation of `(derivedLInfinity V L' hΔL').op` on homogeneous elements. -/
theorem derivedLInfinity_op_of [Invertible (2 : R)] (k : ℕ) (d : Fin k → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) :
    (derivedLInfinity V L' hΔL').op k (fun r ↦ DirectSum.of _ (d r) (z r)) =
      DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) ((∑ r, d r) + 1)
        (derivedHomOp V L' hΔL' k d z) := by
  rw [derivedLInfinity, Algebra.ofHomogeneous_op_of]

/-- Off-degree vanishing of `(derivedLInfinity V L' hΔL').op` on homogeneous inputs. -/
theorem derivedLInfinity_op_of_ne [Invertible (2 : R)] {k : ℕ} (d : Fin k → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) {m : ℤ} (hm : m ≠ (∑ r, d r) + 1) :
    ((derivedLInfinity V L' hΔL').op k (fun r ↦ DirectSum.of _ (d r) (z r))) m = 0 := by
  rw [derivedLInfinity_op_of]
  exact DirectSum.of_eq_of_ne _ _ _ hm

omit hL' in
private lemma directSum_of_derived_eq {i₁ i₂ : ℤ} (h : i₁ = i₂)
    (y₁ : ↥(L' ⊓ ℒ (i₁ + 1)) × ↥(ℒ i₁ ⊓ V.a))
    (y₂ : ↥(L' ⊓ ℒ (i₂ + 1)) × ↥(ℒ i₂ ⊓ V.a))
    (h₁ : (y₁.1 : L) = (y₂.1 : L)) (h₂ : (y₁.2 : L) = (y₂.2 : L)) :
    DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) i₁ y₁ =
      DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) i₂ y₂ := by
  subst h
  exact congrArg (DirectSum.of _ _) (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))

omit hL' in
private lemma directSum_of_eval {P : ℤ → Submodule R L} {Q : ℤ → Submodule R L}
    {i₁ i₂ : ℤ} (h : i₁ = i₂) (x : ↥(P i₁) × ↥(Q i₁)) :
    (((DirectSum.of (fun i : ℤ ↦ ↥(P i) × ↥(Q i)) i₁ x) i₂).1 : L) = x.1.1 ∧
      (((DirectSum.of (fun i : ℤ ↦ ↥(P i) × ↥(Q i)) i₁ x) i₂).2 : L) = x.2.1 := by
  subst h; simp

/-- Unary operation `l₁(q[1]) = -([Δ, q][1]) + P(q)` on an element `q ∈ L'_{i + 1}`. -/
theorem derivedLInfinity_op_one_left [Invertible (2 : R)] {i : ℤ} (q : ↥(L' ⊓ ℒ (i + 1))) :
    (((derivedLInfinity V L' hΔL').op 1 ![DirectSum.of _ i (q, 0)]) (i + 1)).1.1 =
        -bracket V.delta q.1 ∧
      (((derivedLInfinity V L' hΔL').op 1 ![DirectSum.of _ i (q, 0)]) (i + 1)).2.1 =
        V.proj q.1 := by
  rw [show ![DirectSum.of (fun j : ℤ ↦ ↥(L' ⊓ ℒ (j + 1)) × ↥(ℒ j ⊓ V.a)) i (q, 0)] =
      fun _ : Fin 1 ↦ DirectSum.of _ i (q, 0) from funext fun r ↦ by fin_cases r; rfl,
    derivedLInfinity_op_of]
  have hsum : (∑ _ : Fin 1, i) + 1 = i + 1 := by simp
  obtain ⟨h1, h2⟩ := directSum_of_eval (P := fun j ↦ L' ⊓ ℒ (j + 1)) (Q := fun j ↦ ℒ j ⊓ V.a)
    hsum (derivedHomOp V L' hΔL' 1 (fun _ ↦ i) (fun _ ↦ (q, 0)))
  rw [h1, h2]
  simp

/-- Unary operation `l₁(a) = P[Δ, a]` on an element `a ∈ V.a ∩ ℒ i`. -/
theorem derivedLInfinity_op_one_right [Invertible (2 : R)] {i : ℤ} (a : ↥(ℒ i ⊓ V.a)) :
    (((derivedLInfinity V L' hΔL').op 1 ![DirectSum.of _ i (0, a)]) (i + 1)).1 = 0 ∧
      (((derivedLInfinity V L' hΔL').op 1 ![DirectSum.of _ i (0, a)]) (i + 1)).2.1 =
        V.proj (bracket V.delta a.1) := by
  rw [show ![DirectSum.of (fun j : ℤ ↦ ↥(L' ⊓ ℒ (j + 1)) × ↥(ℒ j ⊓ V.a)) i (0, a)] =
      fun _ : Fin 1 ↦ DirectSum.of _ i (0, a) from funext fun r ↦ by fin_cases r; rfl,
    derivedLInfinity_op_of]
  have hsum : (∑ _ : Fin 1, i) + 1 = i + 1 := by simp
  obtain ⟨h1, h2⟩ := directSum_of_eval (P := fun j ↦ L' ⊓ ℒ (j + 1)) (Q := fun j ↦ ℒ j ⊓ V.a)
    hsum (derivedHomOp V L' hΔL' 1 (fun _ ↦ i) (fun _ ↦ (0, a)))
  exact ⟨Subtype.ext (by simp [h1]), by simp [h2]⟩

/-- Binary operation `l₂(q₁[1], q₂[1]) = (-1)^{|q₁|} [q₁, q₂][1]` for `q₁, q₂ ∈ L'`. -/
theorem derivedLInfinity_op_two_left [Invertible (2 : R)] {i j : ℤ}
    (q₁ : ↥(L' ⊓ ℒ (i + 1))) (q₂ : ↥(L' ⊓ ℒ (j + 1))) :
    (((derivedLInfinity V L' hΔL').op 2
        ![DirectSum.of _ i (q₁, 0), DirectSum.of _ j (q₂, 0)]) (i + j + 1)).1.1 =
        (i + 1).negOnePow • bracket q₁.1 q₂.1 ∧
      (((derivedLInfinity V L' hΔL').op 2
        ![DirectSum.of _ i (q₁, 0), DirectSum.of _ j (q₂, 0)]) (i + j + 1)).2 = 0 := by
  let d : Fin 2 → ℤ := ![i, j]
  let z : ∀ r : Fin 2, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a) := fun r ↦
    match r with
    | 0 => (q₁, 0)
    | 1 => (q₂, 0)
  rw [show ![DirectSum.of (fun k : ℤ ↦ ↥(L' ⊓ ℒ (k + 1)) × ↥(ℒ k ⊓ V.a)) i (q₁, 0),
        DirectSum.of _ j (q₂, 0)] = fun r ↦ DirectSum.of _ (d r) (z r) from
      funext fun r ↦ by fin_cases r <;> rfl,
    derivedLInfinity_op_of]
  have hsum : (∑ r : Fin 2, d r) + 1 = i + j + 1 := by simp [d]
  obtain ⟨h1, h2⟩ := directSum_of_eval (P := fun k ↦ L' ⊓ ℒ (k + 1)) (Q := fun k ↦ ℒ k ⊓ V.a)
    hsum (derivedHomOp V L' hΔL' 2 d z)
  exact ⟨by simpa [d, z] using h1, Subtype.ext (by simpa [z] using h2)⟩

/-- Operation `l_{m+1}(q[1], a₀, …, a_{m-1}) = P[⋯[q, a₀], …, a_{m-1}]` for `1 ≤ m`. -/
theorem derivedLInfinity_op_of_left_rest_right [Invertible (2 : R)] {m : ℕ} (hm : 1 ≤ m)
    (p : ℤ) (q : ↥(L' ⊓ ℒ (p + 1))) (d : Fin m → ℤ) (a : ∀ j, ↥(ℒ (d j) ⊓ V.a)) :
    (derivedLInfinity V L' hΔL').op (m + 1)
        (Fin.cons (DirectSum.of _ p (q, 0)) fun j ↦ DirectSum.of _ (d j) (0, a j)) =
      DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) (p + (∑ j, d j) + 1)
        (0, ⟨V.proj (iterBracket bracket q.1 fun j ↦ (a j).1),
          ⟨by
            have hm' := iterBracket_mem bracket q.2.2 (fun j ↦ (a j).2.1)
            have hexp : p + 1 + ∑ j : Fin m, d j = p + (∑ j : Fin m, d j) + 1 := by ring
            rw [hexp] at hm'
            exact V.proj_homogeneous hm',
          V.proj_mem_a _⟩⟩) := by
  let d' : Fin (m + 1) → ℤ := Fin.cons p d
  let z' : ∀ r : Fin (m + 1), ↥(L' ⊓ ℒ (d' r + 1)) × ↥(ℒ (d' r) ⊓ V.a) :=
    Fin.cases (q, 0) fun j ↦ (0, a j)
  have harg : (Fin.cons (DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) p (q, 0))
        fun j ↦ DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) (d j) (0, a j)) =
      fun r ↦ DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) (d' r) (z' r) :=
    funext fun r ↦ by cases r using Fin.cases with
      | zero => rfl
      | succ j => rfl
  rw [harg, derivedLInfinity_op_of]
  have hres := derivedHomOp_of_one_left_zero V L' hΔL' hm d' z' rfl (fun _ ↦ rfl)
  have hsum : (∑ r : Fin (m + 1), d' r) + 1 = p + (∑ j, d j) + 1 := by
    simp [d', Fin.sum_univ_succ]
  exact directSum_of_derived_eq V L' hsum (derivedHomOp V L' hΔL' (m + 1) d' z') _
    (by simp [hres.1]) (by simpa [z'] using hres.2)

/-- Operation `l_k(a₀, …, a_{k-1}) = P[⋯[Δ, a₀], …, a_{k-1}]` on inputs in `V.a` (`1 ≤ k`). -/
theorem derivedLInfinity_op_of_all_right [Invertible (2 : R)] {k : ℕ} (hk : 1 ≤ k)
    (d : Fin k → ℤ) (a : ∀ r, ↥(ℒ (d r) ⊓ V.a)) :
    (derivedLInfinity V L' hΔL').op k (fun r ↦ DirectSum.of _ (d r) (0, a r)) =
      DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) ((∑ r, d r) + 1)
        (0, abelianHomOp V k d a) := by
  rw [derivedLInfinity_op_of]
  congr 1
  have h := derivedHomOp_of_all_fst_zero V L' hΔL' hk d (fun r ↦ (0, a r)) (fun _ ↦ rfl)
  exact Prod.ext h.1 (Subtype.ext (h.2.trans (abelianHomOp_apply V hk d a).symm))

/-- Vanishing of the `L'[1]`-component of `(derivedLInfinity V L' hΔL').op` in arities `k ≥ 3`. -/
theorem derivedLInfinity_op_ge_three_fst [Invertible (2 : R)] {k : ℕ} (hk : 3 ≤ k)
    (d : Fin k → ℤ) (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) (m : ℤ) :
    (((derivedLInfinity V L' hΔL').op k (fun r ↦ DirectSum.of _ (d r) (z r))) m).1 = 0 := by
  by_cases hm : m = (∑ r, d r) + 1
  · subst hm; rw [derivedLInfinity_op_of, DirectSum.of_eq_same, derivedHomOp_ge_three_fst _ _ _ hk]
  · rw [derivedLInfinity_op_of_ne V L' hΔL' d z hm]; rfl

private def inclA (i : ℤ) : ↥(ℒ i ⊓ V.a) →ₗ[R] ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a) where
  toFun a := (0, a)
  map_add' _ _ := Prod.ext (add_zero _).symm rfl
  map_smul' c _ := Prod.ext (smul_zero c).symm rfl

/-- Canonical strict morphism `abelianLInfinity V →ₗ derivedLInfinity V L' hΔL'` (`a ↦ (0, a)`). -/
def abelianStrictHom [Invertible (2 : R)] :
    StrictHom (abelianLInfinity V) (derivedLInfinity V L' hΔL') where
  toLinearMap := inclA V L'
  map_op k z := by
    induction k with
    | zero =>
      rw [abelianLInfinity_op_zero, map_zero, derivedLInfinity_op_zero]
    | succ m =>
      have hk : 1 ≤ m + 1 := Nat.succ_pos m
      change (DirectSum.lmap (inclA V L')).compMultilinearMap ((abelianLInfinity V).op (m + 1)) z =
        ((derivedLInfinity V L' hΔL').op (m + 1)).compLinearMap
          (fun _ ↦ DirectSum.lmap (inclA V L')) z
      congr 1
      refine multilinearMap_ext_of fun d a ↦ ?_
      simp only [MultilinearMap.compLinearMap_apply, LinearMap.compMultilinearMap_apply]
      have hmap : (fun r ↦ DirectSum.lmap (inclA V L')
            (DirectSum.of (fun i ↦ ↥(ℒ i ⊓ V.a)) (d r) (a r))) =
          fun r ↦ DirectSum.of (fun i ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) (d r) (0, a r) :=
        funext fun r ↦ by
          change DirectSum.lmap (inclA V L')
            (DirectSum.lof R ℤ (fun i ↦ ↥(ℒ i ⊓ V.a)) (d r) (a r)) = _
          rw [DirectSum.lmap_lof]
          rfl
      rw [hmap, abelianLInfinity_op_of V hk d a, derivedLInfinity_op_of_all_right V L' hΔL' hk d a,
        ← DirectSum.lof_eq_of R ℤ (fun i ↦ ↥(ℒ i ⊓ V.a)), DirectSum.lmap_lof,
        DirectSum.lof_eq_of]
      congr 1; ext <;> simp [inclA, abelianHomOp_apply V hk d a]

@[simp]
theorem abelianStrictHom_toLinearMap [Invertible (2 : R)] (i : ℤ) (a : ↥(ℒ i ⊓ V.a)) :
    (abelianStrictHom V L' hΔL').toLinearMap i a = (0, a) := by
  dsimp [abelianStrictHom, inclA]

/-- `V.a` viewed as an $L_\infty[1]$-subalgebra of `derivedLInfinity V L' hΔL'`. -/
def abelianSubalgebra [Invertible (2 : R)] : Subalgebra (derivedLInfinity V L' hΔL') :=
  (abelianStrictHom V L' hΔL').rangeSubalgebra

end DerivedAlgebra

/-! ### 3. Descending filtration and weak filtration of index `3` -/

section DerivedFiltration

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
  {ℒ : ℤ → Submodule R L} [DirectSum.Decomposition ℒ] {bracket : L →ₗ[R] L →ₗ[R] L}
  [hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket]
  (V : VoronovQuadruple ℒ bracket)

/-- Left-nested bracket span `derivedBracketSpan V n ⊆ L` generated by `n`-fold brackets with
elements of `V.a` (`Remark 3.9`, `main.tex:500-504`). -/
@[expose] def derivedBracketSpan : ℕ → Submodule R L
  | 0 => ⊤
  | n + 1 => Submodule.span R
      { z : L | ∃ w ∈ derivedBracketSpan n, ∃ a ∈ V.a, bracket w a = z }

@[simp]
theorem derivedBracketSpan_zero : derivedBracketSpan V 0 = ⊤ := rfl

theorem derivedBracketSpan_succ (n : ℕ) :
    derivedBracketSpan V (n + 1) =
      Submodule.span R { z : L | ∃ w ∈ derivedBracketSpan V n, ∃ a ∈ V.a, bracket w a = z } :=
  rfl

theorem bracket_mem_derivedBracketSpan_succ {n : ℕ} {w a : L}
    (hw : w ∈ derivedBracketSpan V n) (ha : a ∈ V.a) :
    bracket w a ∈ derivedBracketSpan V (n + 1) :=
  Submodule.subset_span ⟨w, hw, a, ha, rfl⟩

theorem iterBracket_mem_derivedBracketSpan {n : ℕ} :
    ∀ {m : ℕ} {w : L} {x : Fin m → L},
      w ∈ derivedBracketSpan V n → (∀ r, x r ∈ V.a) →
        iterBracket bracket w x ∈ derivedBracketSpan V (n + m)
  | 0, w, x, hw, _ => by rw [iterBracket_zero]; exact hw
  | m + 1, w, x, hw, hx => by
    rw [iterBracket_succ, show n + (m + 1) = (n + 1) + m by omega]
    exact iterBracket_mem_derivedBracketSpan
      (bracket_mem_derivedBracketSpan_succ V hw (hx 0)) (fun r ↦ hx r.succ)

theorem derivedBracketSpan_antitone : Antitone (derivedBracketSpan V) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [derivedBracketSpan_succ, derivedBracketSpan_succ, Submodule.span_le]
    rintro z ⟨w, hw, a, ha, rfl⟩
    exact bracket_mem_derivedBracketSpan_succ V (ih hw) ha

variable (L' : Submodule R L)

/-- Canonical descending filtration `ℱ_n` on `L'[1] ⊕ V.a` (`Remark 3.9`, `main.tex:502`):
`ℱ_1 = ⊤` and `ℱ_{n + 2} = 0 ⊕ P(derivedBracketSpan V (n + 1))`. -/
@[expose] def derivedFiltration :
    ℕ → ∀ i : ℤ, Submodule R (↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a))
  | 0, _ => ⊤
  | 1, _ => ⊤
  | n + 2, i => Submodule.prod ⊥
      (Submodule.comap (ℒ i ⊓ V.a).subtype ((derivedBracketSpan V (n + 1)).map V.proj))

@[simp]
theorem derivedFiltration_one (i : ℤ) : derivedFiltration V L' 1 i = ⊤ := rfl

theorem derivedFiltration_antitone_succ (i : ℤ) :
    Antitone (fun n : ℕ ↦ derivedFiltration V L' (n + 1) i) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rcases n with _ | n
  · exact le_top
  · refine Submodule.prod_mono le_rfl (Submodule.comap_mono (Submodule.map_mono ?_))
    exact derivedBracketSpan_antitone V (Nat.le_succ _)

variable [hL' : IsGradedLieSubalgebra ℒ bracket L']
  (hΔL' : ∀ ⦃x : L⦄, x ∈ L' → bracket V.delta x ∈ L')

theorem derivedLInfinity_op_mem_derivedFiltration [Invertible (2 : R)] :
    ∀ ⦃k : ℕ⦄, 3 ≤ k → ∀ (d : Fin k → ℤ)
      (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) (m : ℤ),
      ((derivedLInfinity V L' hΔL').op k (fun r ↦ DirectSum.of _ (d r) (z r))) m ∈
        derivedFiltration V L' k m := by
  intro k hk d z m
  obtain ⟨m', rfl⟩ : ∃ m', k = m' + 3 := ⟨k - 3, by omega⟩
  by_cases hm : m = (∑ r, d r) + 1
  · subst hm
    rw [derivedLInfinity_op_of, DirectSum.of_eq_same]
    change (derivedHomOp V L' hΔL' (m' + 3) d z).1 ∈ (⊥ : Submodule R _) ∧
        ((derivedHomOp V L' hΔL' (m' + 3) d z).2 : L) ∈
          (derivedBracketSpan V (m' + 2)).map V.proj
    refine ⟨derivedHomOp_ge_three_fst V L' hΔL' (by omega) d z, ?_⟩
    rw [derivedHomOp_snd_apply]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun r _ ↦ ?_)
    · refine Submodule.mem_map_of_mem ?_
      have hmem := iterBracket_mem_derivedBracketSpan V (n := 0) (m := m' + 3)
        (w := V.delta) (x := fun r ↦ (z r).2.1) trivial (fun r ↦ (z r).2.2.2)
      rw [zero_add] at hmem
      exact derivedBracketSpan_antitone V (by omega : m' + 2 ≤ m' + 3) hmem
    · rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R]
      refine Submodule.smul_mem ((derivedBracketSpan V (m' + 2)).map V.proj) _
        (Submodule.mem_map_of_mem ?_)
      have hmem := iterBracket_mem_derivedBracketSpan V (n := 0) (m := m' + 2)
        (w := (z r).1.1) (x := fun j ↦ (z (r.succAbove j)).2.1)
        trivial (fun j ↦ (z (r.succAbove j)).2.2.2)
      simpa using hmem
  · rw [derivedLInfinity_op_of_ne V L' hΔL' d z hm]
    exact zero_mem _

/-- Under degreewise stabilization `derivedFiltration V L' (n + 1) i = ⊥`, `derivedFiltration`
equips `derivedLInfinity V L' hΔL'` with a `WeakFiltration` of index `3` (`Remark 3.9`). -/
def derivedWeakFiltration [Invertible (2 : R)]
    (hbot : ∀ i : ℤ, ∃ M : ℕ, ∀ n ≥ M, derivedFiltration V L' (n + 1) i = ⊥) :
    WeakFiltration (derivedLInfinity V L' hΔL') :=
  WeakFiltration.ofEventuallyBot (derivedFiltration V L') (derivedFiltration_one V L')
    (derivedFiltration_antitone_succ V L') hbot 3
    (derivedLInfinity_op_mem_derivedFiltration V L' hΔL')

end DerivedFiltration

/-! ### 4. Nontrivial witness for `derivedLInfinity` and `derivedWeakFiltration` -/

section Witness

private def witnessGrading (R : Type u) [CommRing R] :
    ℤ → Submodule R (R × (R × R × R))
  | 0 => LinearMap.ker (LinearMap.snd R R (R × R × R))
  | 1 => LinearMap.ker (LinearMap.fst R R (R × R × R))
  | _ => ⊥

@[instance_reducible]
private def witnessDecomp (R : Type u) [CommRing R] :
    DirectSum.Decomposition (witnessGrading R) :=
  let p₀ : (R × (R × R × R)) →ₗ[R] ↥(witnessGrading R 0) :=
    { toFun := fun x ↦ ⟨(x.1, 0), rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
  let p₁ : (R × (R × R × R)) →ₗ[R] ↥(witnessGrading R 1) :=
    { toFun := fun x ↦ ⟨(0, x.2), rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
  let dec : (R × (R × R × R)) →ₗ[R] ⨁ i : ℤ, ↥(witnessGrading R i) :=
    (DirectSum.lof R ℤ _ 0).comp p₀ + (DirectSum.lof R ℤ _ 1).comp p₁
  DirectSum.Decomposition.ofLinearMap (witnessGrading R) dec
    (LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, dec, map_add,
        DirectSum.coeLinearMap_lof, p₀, p₁, LinearMap.coe_mk, AddHom.coe_mk]
      ext <;> simp)
    (DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun ⟨y, hy⟩ ↦ by
      have hz (j : ℤ) (a : ↥(witnessGrading R j)) (ha : (a : R × (R × R × R)) = 0) :
          DirectSum.lof R ℤ (fun k ↦ ↥(witnessGrading R k)) j a = 0 := by
        rw [show a = 0 from Subtype.ext ha]; simp
      simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.coeLinearMap_lof, dec,
        p₀, p₁, LinearMap.coe_mk, AddHom.coe_mk]
      rcases i with ⟨_ | _ | k⟩ | k
      · have hy' : y.2 = 0 := hy
        rw [hz 1 _ (by ext <;> simp [hy']), add_zero]
        exact congrArg _ (Subtype.ext (by ext <;> simp [hy']))
      · have hy' : y.1 = 0 := hy
        rw [hz 0 _ (by ext <;> simp [hy']), zero_add]
        exact congrArg _ (Subtype.ext (by ext <;> simp [hy']))
      all_goals obtain rfl : y = 0 := hy; rw [hz 0 _ rfl, hz 1 _ rfl, hz _ _ rfl]; simp)

private def witnessBracket (R : Type u) [CommRing R] :
    (R × (R × R × R)) →ₗ[R] (R × (R × R × R)) →ₗ[R] (R × (R × R × R)) :=
  LinearMap.mk₂ R (fun x y ↦
      (0, (x.2.2.1 * y.1 - x.1 * y.2.2.1, 0, x.2.1 * y.1 - x.1 * y.2.1)))
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)

private lemma witnessGrading_fst_eq_zero {R : Type u} [CommRing R] {x : R × (R × R × R)}
    {p : ℤ} (hp : p ≠ 0) (hx : x ∈ witnessGrading R p) : x.1 = 0 := by
  rcases p with ⟨_ | _ | k⟩ | k <;>
    [exact absurd rfl hp; exact hx; exact congrArg Prod.fst hx; exact congrArg Prod.fst hx]

private lemma witnessGrading_snd_eq_zero {R : Type u} [CommRing R] {x : R × (R × R × R)}
    {p : ℤ} (hp : p ≠ 1) (hx : x ∈ witnessGrading R p) : x.2 = 0 := by
  rcases p with ⟨_ | _ | k⟩ | k <;>
    [exact hx; exact absurd rfl hp; exact congrArg Prod.snd hx; exact congrArg Prod.snd hx]

private lemma witnessGradedLie (R : Type u) [CommRing R] :
    TauCeti.IsGradedLieAlgebra (witnessGrading R) 0 (witnessBracket R) where
  bracket_mem := fun {p q x y} hx hy ↦ by
    rw [add_zero]
    by_cases h01 : p = 0 ∧ q = 1
    · rw [h01.1, h01.2]; rfl
    · by_cases h10 : p = 1 ∧ q = 0
      · rw [h10.1, h10.2]; rfl
      · suffices witnessBracket R x y = 0 by rw [this]; exact zero_mem _
        rcases not_and_or.mp h01 with hp0 | hq1 <;> rcases not_and_or.mp h10 with hp1 | hq0
        · ext <;> simp [witnessBracket, witnessGrading_fst_eq_zero hp0 hx,
            witnessGrading_snd_eq_zero hp1 hx]
        · ext <;> simp [witnessBracket, witnessGrading_fst_eq_zero hp0 hx,
            witnessGrading_fst_eq_zero hq0 hy]
        · ext <;> simp [witnessBracket, witnessGrading_snd_eq_zero hq1 hy,
            witnessGrading_snd_eq_zero hp1 hx]
        · ext <;> simp [witnessBracket, witnessGrading_snd_eq_zero hq1 hy,
            witnessGrading_fst_eq_zero hq0 hy]
  skew := fun {p q x y} hx hy ↦ by
    simp only [add_zero]
    by_cases hpq : p = 0 ∨ q = 0
    · rw [show p * q = 0 from by rcases hpq with rfl | rfl <;> simp, Int.negOnePow_zero, one_smul]
      ext <;> simp [witnessBracket] <;> ring
    · obtain ⟨hp, hq⟩ := not_or.mp hpq
      ext <;> simp [witnessBracket, witnessGrading_fst_eq_zero hp hx,
        witnessGrading_fst_eq_zero hq hy]
  jacobi := fun {p q r x y z} hx hy _ ↦ by
    simp only [add_zero]
    by_cases hpq : p = 0 ∨ q = 0
    · rw [show p * q = 0 from by rcases hpq with rfl | rfl <;> simp, Int.negOnePow_zero, one_smul]
      ext <;> simp [witnessBracket]; ring
    · obtain ⟨hp, hq⟩ := not_or.mp hpq
      ext <;> simp [witnessBracket, witnessGrading_fst_eq_zero hp hx,
        witnessGrading_fst_eq_zero hq hy]

/-- Over every nontrivial commutative ring `R` with `2` invertible, there exists a Voronov
quadruple `(L, ℒ, bracket, V)` and a `[Δ, -]`-stable graded Lie subalgebra `L' = ker V.proj` such
that `derivedLInfinity V L' hΔL'` admits a weak filtration (`derivedWeakFiltration`),
`derivedFiltration` vanishes from index `4`, and `l₃(q[1], v, v) ≠ 0` while `l₁(q[1]) = 0`. -/
theorem witness_voronov_derived_nontrivial (R : Type u) [CommRing R] [Invertible (2 : R)]
    [Nontrivial R] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L)
      (ℒ : ℤ → Submodule R L) (_ : DirectSum.Decomposition ℒ)
      (bracket : L →ₗ[R] L →ₗ[R] L) (_ : TauCeti.IsGradedLieAlgebra ℒ 0 bracket)
      (V : VoronovQuadruple ℒ bracket) (L' : Submodule R L)
      (_ : IsGradedLieSubalgebra ℒ bracket L')
      (hΔL' : ∀ ⦃x : L⦄, x ∈ L' → bracket V.delta x ∈ L')
      (_ : ∀ i : ℤ, ∃ M : ℕ, ∀ n ≥ M, derivedFiltration V L' (n + 1) i = ⊥)
      (q : ↥(L' ⊓ ℒ (0 + 1))) (v : ↥(ℒ 0 ⊓ V.a)),
      Nonempty (WeakFiltration (derivedLInfinity V L' hΔL')) ∧
      (∀ i : ℤ, derivedFiltration V L' 4 i = ⊥) ∧
      (derivedLInfinity V L' hΔL').op 1 ![DirectSum.of _ 0 (q, (0 : ↥(ℒ 0 ⊓ V.a)))] = 0 ∧
      (derivedLInfinity V L' hΔL').op 3
        ![DirectSum.of _ 0 (q, (0 : ↥(ℒ 0 ⊓ V.a))),
          DirectSum.of _ 0 ((0 : ↥(L' ⊓ ℒ (0 + 1))), v),
          DirectSum.of _ 0 ((0 : ↥(L' ⊓ ℒ (0 + 1))), v)] ≠ 0 := by
  let ℒ := witnessGrading R
  let hDec : DirectSum.Decomposition ℒ := witnessDecomp R
  let hLie : TauCeti.IsGradedLieAlgebra ℒ 0 (witnessBracket R) := witnessGradedLie R
  let proj : (R × (R × R × R)) →ₗ[R] (R × (R × R × R)) :=
    { toFun := fun x ↦ (x.1, (0, 0, x.2.2.2))
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let V : VoronovQuadruple ℒ (witnessBracket R) :=
    { a := LinearMap.range proj
      a_abelian := fun _ _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ by subst hx hy; ext <;> simp [witnessBracket, proj]
      proj := proj
      proj_homogeneous := fun {p x} hx ↦ by
        rcases p with ⟨_ | _ | k⟩ | k
        · have hx' : x.2 = 0 := hx
          exact show (proj x).2 = 0 by ext <;> simp [proj, congrArg (fun u ↦ u.2.2) hx']
        · exact show (proj x).1 = 0 by
            simpa [proj] using witnessGrading_fst_eq_zero Int.one_ne_zero hx
        all_goals obtain rfl : x = 0 := hx; rw [map_zero]; exact zero_mem _
      proj_idempotent := fun _ ↦ by ext <;> simp [proj]
      range_proj := rfl
      ker_proj_bracket_mem := fun {x y} hx hy ↦ by
        rw [LinearMap.mem_ker] at hx hy ⊢
        have hx1 : x.1 = 0 := congrArg Prod.fst hx
        have hy1 : y.1 = 0 := congrArg Prod.fst hy
        ext <;> simp [proj, witnessBracket, hx1, hy1]
      delta := (0, (0, 1, 0))
      delta_mem_one := rfl
      delta_mem_ker := by rw [LinearMap.mem_ker]; ext <;> simp [proj]
      bracket_delta_self := by ext <;> simp [witnessBracket] }
  let L' := LinearMap.ker V.proj
  let hL' : IsGradedLieSubalgebra ℒ (witnessBracket R) L' := V.isGradedLieSubalgebra_ker_proj
  let hΔL' : ∀ ⦃x : R × (R × R × R)⦄, x ∈ L' → witnessBracket R V.delta x ∈ L' :=
    fun _ hx ↦ V.ker_proj_bracket_mem V.delta_mem_ker hx
  have hspan1 : ∀ w ∈ derivedBracketSpan V 1, w.1 = 0 ∧ w.2.2.1 = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨u, _, a, ⟨y, rfl⟩, rfl⟩
      exact ⟨rfl, by simp [witnessBracket, proj]⟩
    | zero => exact ⟨rfl, rfl⟩
    | add _ _ _ _ h1 h2 => exact ⟨by simp [h1.1, h2.1], by simp [h1.2, h2.2]⟩
    | smul _ _ _ h1 => exact ⟨by simp [h1.1], by simp [h1.2]⟩
  have hspan2 : ∀ w ∈ derivedBracketSpan V 2, w.1 = 0 ∧ w.2.1 = 0 ∧ w.2.2.1 = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨u, hu, a, ⟨y, rfl⟩, rfl⟩
      obtain ⟨hu1, hu221⟩ := hspan1 u hu
      exact ⟨rfl, by simp [witnessBracket, proj, hu1, hu221], by simp [witnessBracket, proj]⟩
    | zero => exact ⟨rfl, rfl, rfl⟩
    | add _ _ _ _ h1 h2 =>
      exact ⟨by simp [h1.1, h2.1], by simp [h1.2.1, h2.2.1], by simp [h1.2.2, h2.2.2]⟩
    | smul _ _ _ h1 => exact ⟨by simp [h1.1], by simp [h1.2.1], by simp [h1.2.2]⟩
  have hspan3 : derivedBracketSpan V 3 = ⊥ := by
    rw [eq_bot_iff, derivedBracketSpan_succ, Submodule.span_le]
    rintro z ⟨u, hu, a, ⟨y, rfl⟩, rfl⟩
    obtain ⟨hu1, hu21, hu221⟩ := hspan2 u hu
    change witnessBracket R u (proj y) = 0
    ext <;> simp [witnessBracket, proj, hu1, hu21, hu221]
  have hbot : ∀ i : ℤ, ∃ M : ℕ, ∀ n ≥ M, derivedFiltration V L' (n + 1) i = ⊥ := fun i ↦ by
    refine ⟨3, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hm3 : derivedBracketSpan V (m + 3) ≤ derivedBracketSpan V 3 :=
      derivedBracketSpan_antitone V (by omega)
    have hbotm : derivedBracketSpan V (m + 3) = ⊥ := eq_bot_iff.mpr (hm3.trans hspan3.le)
    ext ⟨a, b⟩
    simp [derivedFiltration, hbotm]
  let q : ↥(L' ⊓ ℒ (0 + 1)) := ⟨V.delta, ⟨V.delta_mem_ker, V.delta_mem_one⟩⟩
  let v : ↥(ℒ 0 ⊓ V.a) := ⟨(1, (0, 0, 0)), ⟨rfl, ⟨(1, (0, 0, 0)), rfl⟩⟩⟩
  refine ⟨R × (R × R × R), inferInstance, inferInstance, ℒ, hDec, witnessBracket R, hLie, V, L',
    hL', hΔL', hbot, q, v, ⟨derivedWeakFiltration V L' hΔL' hbot⟩,
    fun i ↦ by ext ⟨a, b⟩; simp [derivedFiltration, hspan3],
    ?_, ?_⟩
  · rw [show ![DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) 0
          (q, (0 : ↥(ℒ 0 ⊓ V.a)))] =
        fun _ : Fin 1 ↦ DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) 0
          (q, (0 : ↥(ℒ 0 ⊓ V.a))) from funext fun r ↦ by fin_cases r; rfl,
      derivedLInfinity_op_of]
    have h0 : derivedHomOp V L' hΔL' 1 (fun _ ↦ 0) (fun _ ↦ (q, 0)) = 0 := by
      have h := derivedHomOp_one_apply V L' hΔL' (fun _ ↦ 0) (fun _ ↦ (q, 0))
      exact Prod.ext (Subtype.ext (by rw [h.1]; simp [V, q, witnessBracket]))
        (Subtype.ext (by rw [h.2]; simp [V, q, proj]))
    rw [h0, map_zero]
  · intro hzero
    have harg : ![DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) 0 (q, 0),
        DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) 0 (0, v),
        DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) 0 (0, v)] =
        Fin.cons (DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) 0 (q, 0))
          fun _ : Fin 2 ↦
            DirectSum.of (fun i : ℤ ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)) 0 (0, v) :=
      funext fun r ↦ by fin_cases r <;> rfl
    rw [harg, derivedLInfinity_op_of_left_rest_right V L' hΔL' (by omega) 0 q (fun _ ↦ 0)
      (fun _ ↦ v)] at hzero
    have heval := congrArg (fun u : ⨁ i : ℤ, ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a) ↦
      (u 1).2.1.2.2.2) hzero
    have hdeg1 : (0 + ∑ _ : Fin 2, (0 : ℤ)) + 1 = (1 : ℤ) := by simp
    have h1 := (directSum_of_eval (P := fun i ↦ L' ⊓ ℒ (i + 1)) (Q := fun i ↦ ℒ i ⊓ V.a) hdeg1
      (0, (⟨V.proj (iterBracket (witnessBracket R) q.1 fun _ : Fin 2 ↦ v.1),
        ⟨by simpa [hdeg1] using
          V.proj_homogeneous (iterBracket_mem (witnessBracket R) q.2.2 fun _ ↦ v.2.1),
        V.proj_mem_a _⟩⟩ : ↥(ℒ (0 + ∑ _ : Fin 2, (0 : ℤ) + 1) ⊓ V.a)))).2
    rw [h1, DirectSum.zero_apply] at heval
    simp [iterBracket_succ, iterBracket_zero, Fin.tail, V, q, v, proj, witnessBracket] at heval

end Witness

end LInfinity
