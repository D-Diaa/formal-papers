module

public import PaperLib.Algebra.DifferentialGraded.Voronov
public import PaperLib.Algebra.DifferentialGraded.LInfinityFiltration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FinCases

/-!
# Shifted $L_\infty[1]$-Algebra Structure on a Graded Lie Algebra

This module constructs the canonical shifted $L_\infty[1]$-algebra `L[1]` on any degree-`0`
graded Lie algebra `(L, ℒ, bracket)` over a commutative ring `R`, equips it with a weak filtration
of index `3`, and characterizes its Maurer--Cartan elements over any commutative `ℚ`-algebra as
elements `θ ∈ ℒ 1` satisfying `[θ, θ] = 0`.

## Main declarations

* `LInfinity.gradedLieHomOp`, `LInfinity.gradedLieLInfinity`,
  `LInfinity.gradedLieLInfinity_op_zero`, `LInfinity.gradedLieLInfinity_op_ne_two`,
  `LInfinity.gradedLieLInfinity_op_two`.
* `LInfinity.gradedLieWeakFiltration`, `LInfinity.isMaurerCartan_gradedLieLInfinity_iff`.
* `LInfinity.witness_isMaurerCartan_shiftedLie_nontrivial`.
-/

public section

open scoped BigOperators DirectSum

namespace LInfinity

universe u v w

/-! ### 1. Shifted $L_\infty[1]$-algebra structure on a degree-`0` graded Lie algebra -/

section ShiftedGradedLie

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
  (ℒ : ℤ → Submodule R L) (bracket : L →ₗ[R] L →ₗ[R] L)
  [hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket]

/-- Homogeneous $k$-ary structure map of the shifted graded Lie algebra $L[1]$, nonzero only at
`k = 2` via `l_2(x[1], y[1]) = (-1)^{|x|} [x, y][1]`. -/
def gradedLieHomOp : ∀ (k : ℕ) (d : Fin k → ℤ),
    MultilinearMap (RingHom.id R) (fun r : Fin k ↦ ↥(ℒ (d r + 1))) (↥(ℒ ((∑ r, d r) + 1 + 1)))
  | 2, d =>
    MultilinearMap.codRestrict
      ({ toFun := fun x ↦ (d 0 + 1).negOnePow • bracket (x 0).1 (x 1).1
         map_update_add' := fun {_} x r y₁ y₂ ↦ by
           fin_cases r <;> simp [Function.update, map_add, smul_add]
         map_update_smul' := fun {_} x r c y ↦ by
           fin_cases r <;> simp [Function.update, map_smul, smul_comm c] } :
        MultilinearMap (RingHom.id R) (fun r : Fin 2 ↦ ↥(ℒ (d r + 1))) L)
      (ℒ ((∑ r, d r) + 1 + 1))
      (fun x ↦ by
        simp only [MultilinearMap.coe_mk, Units.smul_def, ← Int.cast_smul_eq_zsmul R]
        refine Submodule.smul_mem _ _ ?_
        have hmem := hL.bracket_mem (x 0).2 (x 1).2
        rw [Fin.sum_univ_two]
        rwa [add_zero, show d 0 + 1 + (d 1 + 1) = d 0 + d 1 + 1 + 1 from by ring] at hmem)
  | 0, _ => 0
  | 1, _ => 0
  | _ + 3, _ => 0

/-- Vanishing of `gradedLieHomOp` in arities `k ≠ 2`. -/
@[simp] theorem gradedLieHomOp_ne_two {k : ℕ} (hk : k ≠ 2) (d : Fin k → ℤ) :
    gradedLieHomOp ℒ bracket k d = 0 := by
  rcases k with _ | _ | _ | k
  · rfl
  · rfl
  · exact absurd rfl hk
  · rfl

/-- Evaluation of `gradedLieHomOp` in arity `2`. -/
@[simp] theorem gradedLieHomOp_two_apply (d : Fin 2 → ℤ) (x : ∀ r, ↥(ℒ (d r + 1))) :
    ((gradedLieHomOp ℒ bracket 2 d x : ↥(ℒ ((∑ r, d r) + 1 + 1))) : L) =
      (d 0 + 1).negOnePow • bracket (x 0).1 (x 1).1 := by rfl

/-- Koszul graded permutation symmetry of `gradedLieHomOp`. -/
theorem gradedLieHomOp_symm (k : ℕ) (d : Fin k → ℤ) (x : ∀ r, ↥(ℒ (d r + 1)))
    (σ : Equiv.Perm (Fin k)) :
    DirectSum.of (fun i : ℤ ↦ ↥(ℒ (i + 1))) ((∑ r, d (σ r)) + 1)
        (gradedLieHomOp ℒ bracket k (d ∘ σ) fun r ↦ x (σ r)) =
      koszulPermSign d σ •
        DirectSum.of (fun i : ℤ ↦ ↥(ℒ (i + 1))) ((∑ r, d r) + 1)
          (gradedLieHomOp ℒ bracket k d x) := by
  by_cases hk : k = 2
  · subst hk
    refine directSum_of_subtype_eq_smul (by rw [Equiv.sum_comp σ d]) _ _ _ ?_
    simp only [gradedLieHomOp_two_apply, Function.comp_apply, Units.smul_def]
    have h01 : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
      have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      rcases (by omega : (σ 0).1 = 0 ∨ (σ 0).1 = 1) with h0 | h0 <;>
        rcases (by omega : (σ 1).1 = 0 ∨ (σ 1).1 = 1) with h1 | h1
      · exact absurd (Fin.ext (h0.trans h1.symm)) hne
      · exact Or.inl ⟨Fin.ext h0, Fin.ext h1⟩
      · exact Or.inr ⟨Fin.ext h0, Fin.ext h1⟩
      · exact absurd (Fin.ext (h0.trans h1.symm)) hne
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hσ : σ = 1 := Equiv.ext fun r ↦ by fin_cases r <;> assumption
      subst hσ; simp [koszulPermSign_one]
    · have hσ : σ = Equiv.swap (0 : Fin 1).castSucc (0 : Fin 1).succ :=
        Equiv.ext fun r ↦ by fin_cases r <;> simp [h0, h1]
      rw [h0, h1, hσ, koszulPermSign_swap_castSucc_succ,
        Fin.castSucc_zero, Fin.succ_zero_eq_one, hL.skew (x 0).2 (x 1).2, add_zero, smul_neg]
      simp only [← Units.smul_def, smul_smul]
      rw [← Units.neg_smul, ← neg_one_mul, ← Int.negOnePow_one, ← Int.negOnePow_add,
        ← Int.negOnePow_add, ← Int.negOnePow_add]
      congr 1; rw [Int.negOnePow_eq_iff]; exact ⟨d 1 + 1, by ring⟩
  · simp [gradedLieHomOp_ne_two ℒ bracket hk]

private lemma orderEmb_fin3_pair {S : Finset (Fin 3)} (hS : S.card = 2) {a b : Fin 3}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    S.orderEmbOfFin hS 0 = a ∧ S.orderEmbOfFin hS 1 = b := by
  let f : Fin 2 → Fin 3 := Fin.cases a (fun _ ↦ b)
  have hf : StrictMono f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij
    dsimp [f]; exact hab
  have hm : ∀ r, f r ∈ S := fun r ↦ by fin_cases r <;> assumption
  have hu := congrFun (Finset.orderEmbOfFin_unique hS hm hf)
  exact ⟨(hu 0).symm, (hu 1).symm⟩

private lemma orderEmb_fin3_single {T : Finset (Fin 3)} (hT : T.card = 1) {c : Fin 3}
    (hEq : T = {c}) : T.orderEmbOfFin hT 0 = c := by
  have hm : T.orderEmbOfFin hT 0 ∈ ({c} : Finset (Fin 3)) :=
    hEq ▸ Finset.orderEmbOfFin_mem T hT 0
  simpa using hm

private lemma gradedLieHomOp_comp_eq {k m : ℕ} (hk : k = 2) (hm : m = 1)
    (d₀ : Fin k → ℤ) (x₀ : ∀ r, ↥(ℒ (d₀ r + 1)))
    (d₁ : Fin m → ℤ) (x₁ : ∀ s, ↥(ℒ (d₁ s + 1))) :
    ((gradedLieHomOp ℒ bracket (m + 1) (Fin.cons ((∑ b : Fin k, d₀ b) + 1) d₁)
        (Fin.cons (gradedLieHomOp ℒ bracket k d₀ x₀) x₁) : ↥(ℒ _)) : L) =
      (d₀ ⟨0, by omega⟩ + d₀ ⟨1, by omega⟩ + 1 + 1).negOnePow •
        (d₀ ⟨0, by omega⟩ + 1).negOnePow •
        bracket (bracket (x₀ ⟨0, by omega⟩).1 (x₀ ⟨1, by omega⟩).1) (x₁ ⟨0, by omega⟩).1 := by
  subst hk; subst hm
  rw [gradedLieHomOp_two_apply]
  change ((∑ b : Fin 2, d₀ b + 1) + 1).negOnePow •
      bracket ((gradedLieHomOp ℒ bracket 2 d₀ x₀ : ↥(ℒ _)) : L) (x₁ 0).1 = _
  rw [gradedLieHomOp_two_apply, LinearMap.map_smul_of_tower, Fin.sum_univ_two]
  rfl

/-- Shifted higher Jacobi identity for `gradedLieHomOp`. -/
theorem gradedLieHomOp_jacobi :
    ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ (d : Fin n → ℤ) (x : ∀ r, ↥(ℒ (d r + 1))),
      ∑ i ∈ (Finset.Icc 1 n).attach,
        jacobiSummand
          (fun k ↦ liftMultilinear fun d' ↦
            (DirectSum.lof R ℤ (fun i : ℤ ↦ ↥(ℒ (i + 1)))
              ((∑ r, d' r) + 1)).compMultilinearMap (gradedLieHomOp ℒ bracket k d'))
          i.1 (n - i.1)
          (d ∘ finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2))
          (fun r ↦ x (finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2) r)) = 0 := by
  intro n _ d x
  refine sum_jacobiSummand_ofHomogeneous_eq_zero (M := fun i : ℤ ↦ ↥(ℒ (i + 1))) (N := L)
    (fun i ↦ (ℒ (i + 1)).subtype) (fun _ ↦ Subtype.val_injective)
    (gradedLieHomOp ℒ bracket) (fun d' ↦ gradedLieHomOp_ne_two ℒ bracket (by decide) d') d x ?_
  have hzero_left : ∀ (k : ℕ) (hk : k ≠ 2) (d' : Fin k → ℤ) (x' : ∀ r, ↥(ℒ (d' r + 1)))
      (c : ℕ) (dc : Fin c → ℤ) (xc : ∀ s, ↥(ℒ (dc s + 1))),
      gradedLieHomOp ℒ bracket (c + 1) (Fin.cons ((∑ r, d' r) + 1) dc)
        (Fin.cons (gradedLieHomOp ℒ bracket k d' x') xc) = 0 := by
    intro k hk d' x' c dc xc
    refine MultilinearMap.map_coord_zero _ (0 : Fin (c + 1)) ?_
    change gradedLieHomOp ℒ bracket k d' x' = 0
    rw [gradedLieHomOp_ne_two ℒ bracket hk, zero_apply]
  have hterm_zero : ∀ S : Finset (Fin n), n ≠ 3 ∨ S.card ≠ 2 →
      koszulPermSign (d ∘ finCongr (fin_card_add_sub S)) (subsetShuffle S) •
        (ℒ _).subtype (gradedLieHomOp ℒ bracket (n - S.card + 1)
          (Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
            fun c : Fin (n - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
          (Fin.cons (gradedLieHomOp ℒ bracket S.card
              (fun b ↦ d (S.orderEmbOfFin rfl b)) (fun b ↦ x (S.orderEmbOfFin rfl b)))
            fun c ↦ x (Sᶜ.orderEmbOfFin (fin_card_compl S) c))) = 0 := by
    intro S hbad
    by_cases hS : S.card = 2
    · have hout : n - S.card + 1 ≠ 2 := by
        rcases hbad with hn | hs
        · have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega
        · exact absurd hS hs
      rw [gradedLieHomOp_ne_two ℒ bracket hout, zero_apply, map_zero, smul_zero]
    · rw [hzero_left S.card hS, map_zero, smul_zero]
  by_cases hn3 : n = 3
  · subst hn3
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin 3) ↦ S.card = 2)]
    have hrest : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦ ¬ S.card = 2),
        koszulPermSign (d ∘ finCongr (fin_card_add_sub S)) (subsetShuffle S) •
          (ℒ _).subtype (gradedLieHomOp ℒ bracket (3 - S.card + 1) _ _)) = 0 :=
      Finset.sum_eq_zero fun S hS ↦ hterm_zero S (Or.inr (Finset.mem_filter.mp hS).2)
    rw [hrest, add_zero]
    have hflt : Finset.univ.filter (fun S : Finset (Fin 3) ↦ S.card = 2) =
        ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by decide
    rw [hflt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hx_eq : ∀ {i j : Fin 3}, i = j → (x i).1 = (x j).1 := fun h ↦ by subst h; rfl
    have heval : ∀ (S : Finset (Fin 3)) (hS : S.card = 2) (a b c : Fin 3),
        S.orderEmbOfFin hS 0 = a → S.orderEmbOfFin hS 1 = b →
        Sᶜ.orderEmbOfFin (by rw [fin_card_compl, hS]) 0 = c →
        ((gradedLieHomOp ℒ bracket (3 - S.card + 1)
          (Fin.cons ((∑ b' : Fin S.card, d (S.orderEmbOfFin rfl b')) + 1)
            fun c' : Fin (3 - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c'))
          (Fin.cons (gradedLieHomOp ℒ bracket S.card
              (fun b' ↦ d (S.orderEmbOfFin rfl b')) (fun b' ↦ x (S.orderEmbOfFin rfl b')))
            fun c' ↦ x (Sᶜ.orderEmbOfFin (fin_card_compl S) c')) : ↥(ℒ _)) : L) =
          (d a + d b + 1 + 1).negOnePow • (d a + 1).negOnePow •
            bracket (bracket (x a).1 (x b).1) (x c).1 := by
      intro S hS a b c ha hb hc
      rw [gradedLieHomOp_comp_eq ℒ bracket hS (by rw [hS])]
      have h0' : S.orderEmbOfFin rfl ⟨0, by omega⟩ = a := ha
      have h1' : S.orderEmbOfFin rfl ⟨1, by omega⟩ = b := hb
      have hc' : Sᶜ.orderEmbOfFin (fin_card_compl S) ⟨0, by omega⟩ = c := hc
      rw [hx_eq h0', hx_eq h1', hx_eq hc', congrArg d h0', congrArg d h1']
    have h01 := heval {0, 1} (by decide) 0 1 2
      (orderEmb_fin3_pair (a := 0) (b := 1) (by decide) (by decide) (by decide) (by decide)).1
      (orderEmb_fin3_pair (a := 0) (b := 1) (by decide) (by decide) (by decide) (by decide)).2
      (orderEmb_fin3_single (T := ({0, 1} : Finset (Fin 3))ᶜ) (by decide) (by decide))
    have h02 := heval {0, 2} (by decide) 0 2 1
      (orderEmb_fin3_pair (a := 0) (b := 2) (by decide) (by decide) (by decide) (by decide)).1
      (orderEmb_fin3_pair (a := 0) (b := 2) (by decide) (by decide) (by decide) (by decide)).2
      (orderEmb_fin3_single (T := ({0, 2} : Finset (Fin 3))ᶜ) (by decide) (by decide))
    have h12 := heval {1, 2} (by decide) 1 2 0
      (orderEmb_fin3_pair (a := 1) (b := 2) (by decide) (by decide) (by decide) (by decide)).1
      (orderEmb_fin3_pair (a := 1) (b := 2) (by decide) (by decide) (by decide) (by decide)).2
      (orderEmb_fin3_single (T := ({1, 2} : Finset (Fin 3))ᶜ) (by decide) (by decide))
    simp only [Submodule.coe_subtype] at h01 h02 h12 ⊢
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
    rw [h01, h02, h12, koszulPermSign_subsetShuffle d {0, 1},
      koszulPermSign_subsetShuffle d {0, 2}, koszulPermSign_subsetShuffle d {1, 2},
      show ({0, 1} : Finset (Fin 3))ᶜ = {2} by decide,
      show ({0, 2} : Finset (Fin 3))ᶜ = {1} by decide,
      show ({1, 2} : Finset (Fin 3))ᶜ = {0} by decide]
    simp only [Finset.prod_singleton]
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
    exact shiftedLieJacobiThree (bracket := bracket) d x
  · exact Finset.sum_eq_zero fun S _ ↦ hterm_zero S (Or.inl hn3)

/-- Canonical shifted $L_\infty[1]$-algebra structure $L[1]$ on a degree-`0` graded Lie algebra. -/
def gradedLieLInfinity : LInfinity.Algebra R (fun i : ℤ ↦ ↥(ℒ (i + 1))) :=
  Algebra.ofHomogeneous (gradedLieHomOp ℒ bracket)
    (fun d ↦ gradedLieHomOp_ne_two ℒ bracket (by decide) d)
    (gradedLieHomOp_symm ℒ bracket) (gradedLieHomOp_jacobi ℒ bracket)

@[simp] theorem gradedLieLInfinity_op_zero (z : Fin 0 → ⨁ i : ℤ, ↥(ℒ (i + 1))) :
    (gradedLieLInfinity ℒ bracket).op 0 z = 0 := by
  rw [(gradedLieLInfinity ℒ bracket).op_zero]; rfl

@[simp] theorem gradedLieLInfinity_op_ne_two {k : ℕ} (hk : k ≠ 2)
    (d : Fin k → ℤ) (x : ∀ r, ↥(ℒ (d r + 1))) :
    (gradedLieLInfinity ℒ bracket).op k (fun r ↦ DirectSum.of _ (d r) (x r)) = 0 := by
  rw [gradedLieLInfinity, Algebra.ofHomogeneous_op_of, gradedLieHomOp_ne_two ℒ bracket hk,
    zero_apply, map_zero]

theorem gradedLieLInfinity_op_two (d : Fin 2 → ℤ) (x : ∀ r, ↥(ℒ (d r + 1))) :
    (gradedLieLInfinity ℒ bracket).op 2 (fun r ↦ DirectSum.of _ (d r) (x r)) =
      DirectSum.of (fun i : ℤ ↦ ↥(ℒ (i + 1))) ((∑ r, d r) + 1)
        (gradedLieHomOp ℒ bracket 2 d x) := by
  rw [gradedLieLInfinity, Algebra.ofHomogeneous_op_of]

/-- Canonical weak filtration of index `3` on `gradedLieLInfinity ℒ bracket`. -/
def gradedLieWeakFiltration : WeakFiltration (gradedLieLInfinity ℒ bracket) :=
  WeakFiltration.ofEventuallyBot
    (fun n _ ↦ if n ≤ 1 then ⊤ else ⊥)
    (fun _ ↦ by simp)
    (fun _ a b hab ↦ by dsimp only; split_ifs <;> simp_all)
    (fun _ ↦ ⟨1, fun n hn ↦ by simp [show ¬ n + 1 ≤ 1 by omega]⟩)
    3
    (fun k hk d x m ↦ by
      rw [gradedLieLInfinity_op_ne_two ℒ bracket (by omega)]
      simp)

/-- Over any commutative $\mathbb{Q}$-algebra `R`, `θ ∈ ℒ 1` is Maurer--Cartan in the shifted
$L_\infty[1]$-algebra `L[1]` if and only if `[θ, θ] = 0`. -/
theorem isMaurerCartan_gradedLieLInfinity_iff [_root_.Algebra ℚ R] (θ : ↥(ℒ (0 + 1))) :
    (gradedLieWeakFiltration ℒ bracket).IsMaurerCartan θ ↔
      bracket (θ : L) (θ : L) = 0 := by
  let F := gradedLieWeakFiltration ℒ bracket
  change F.IsMaurerCartan θ ↔ _
  have hdeg : ((∑ r : Fin 2, (fun _ : Fin 2 ↦ (0 : ℤ)) r) + 1) = 1 := by simp
  have hop2 : (gradedLieLInfinity ℒ bracket).op 2 (fun _ ↦ DirectSum.of _ 0 θ) =
      DirectSum.of (fun i : ℤ ↦ ↥(ℒ (i + 1))) 1
        ⟨-(bracket (θ : L) (θ : L)), by
          have hmem := hL.bracket_mem θ.2 θ.2
          rw [add_zero] at hmem
          exact (ℒ _).neg_mem hmem⟩ := by
    rw [gradedLieLInfinity_op_two ℒ bracket]
    have hs := directSum_of_subtype_eq_smul (P := fun i : ℤ ↦ ℒ (i + 1)) hdeg 1
      (gradedLieHomOp ℒ bracket 2 (fun _ ↦ 0) (fun _ ↦ θ))
      ⟨-(bracket (θ : L) (θ : L)), (ℒ _).neg_mem (by simpa [add_zero] using hL.bracket_mem θ.2 θ.2)⟩
      (by simp [gradedLieHomOp_two_apply])
    simpa only [one_smul] using hs
  rw [WeakFiltration.isMaurerCartan_iff,
    F.maurerCartanCurvature_eq_sum_of_eventually_zero θ 2 (fun k hk ↦
      gradedLieLInfinity_op_ne_two ℒ bracket (by omega) _ _),
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    gradedLieLInfinity_op_ne_two ℒ bracket (by decide), hop2, DirectSum.of_eq_same]
  simp only [DirectSum.zero_apply, smul_zero, zero_add]
  constructor
  · intro h
    have hL' := congrArg (fun u : ↥(ℒ (1 + 1)) ↦ -(2 : R) • (u : L)) h
    simp only [SetLike.val_smul, ZeroMemClass.coe_zero, smul_neg, smul_zero, neg_eq_zero] at hL'
    have h2 : (-2 : R) * algebraMap ℚ R ((Nat.factorial 2 : ℚ)⁻¹) = -1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_neg, ← map_mul]
      norm_num
    rwa [smul_smul, h2, neg_one_smul, neg_eq_zero] at hL'
  · intro h
    ext
    simp [h]

end ShiftedGradedLie

/-! ### 2. Nontrivial Maurer--Cartan witness for shifted graded Lie algebras -/

section Witnesses

/-- Over any nontrivial commutative `ℚ`-algebra `R`, there exists a degree-`0` graded Lie
algebra `(L, ℒ, bracket)` admitting both a nonzero Maurer--Cartan element and a non-Maurer--Cartan
element in `ℒ 1`. -/
theorem witness_isMaurerCartan_shiftedLie_nontrivial (R : Type u)
    [CommRing R] [_root_.Algebra ℚ R] [Nontrivial R] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L)
      (ℒ : ℤ → Submodule R L) (_ : DirectSum.Decomposition ℒ)
      (bracket : L →ₗ[R] L →ₗ[R] L) (_ : TauCeti.IsGradedLieAlgebra ℒ 0 bracket)
      (θ₁ θ₂ : ↥(ℒ (0 + 1))),
      (θ₁ : L) ≠ 0 ∧ (gradedLieWeakFiltration ℒ bracket).IsMaurerCartan θ₁ ∧
        ¬ (gradedLieWeakFiltration ℒ bracket).IsMaurerCartan θ₂ := by
  let L₁ : Submodule R (R × R × R) :=
    { carrier := {x | x.2.2 = 0}, zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change a.2.2 + b.2.2 = 0; rw [(ha : a.2.2 = 0), (hb : b.2.2 = 0), zero_add]
      smul_mem' := fun c {a} ha ↦ by change c * a.2.2 = 0; rw [(ha : a.2.2 = 0), mul_zero] }
  let L₂ : Submodule R (R × R × R) :=
    { carrier := {x | x.1 = 0 ∧ x.2.1 = 0}, zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {a b} ha hb ↦ by
        exact ⟨by change a.1 + b.1 = 0; rw [ha.1, hb.1, zero_add],
          by change a.2.1 + b.2.1 = 0; rw [ha.2, hb.2, zero_add]⟩
      smul_mem' := fun c {a} ha ↦ by
        exact ⟨by change c * a.1 = 0; rw [ha.1, mul_zero],
          by change c * a.2.1 = 0; rw [ha.2, mul_zero]⟩ }
  let ℒ : ℤ → Submodule R (R × R × R) := fun i ↦ if i = 1 then L₁ else if i = 2 then L₂ else ⊥
  let p₁ : (R × R × R) →ₗ[R] ↥(ℒ 1) :=
    { toFun := fun x ↦ ⟨(x.1, x.2.1, 0), by simp [ℒ, L₁]⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let p₂ : (R × R × R) →ₗ[R] ↥(ℒ 2) :=
    { toFun := fun x ↦ ⟨(0, 0, x.2.2), by simp [ℒ, L₂]⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let dec : (R × R × R) →ₗ[R] ⨁ i : ℤ, ↥(ℒ i) :=
    (DirectSum.lof R ℤ (fun i ↦ ↥(ℒ i)) 1).comp p₁ +
      (DirectSum.lof R ℤ (fun i ↦ ↥(ℒ i)) 2).comp p₂
  have hDec : DirectSum.Decomposition ℒ := DirectSum.Decomposition.ofLinearMap ℒ dec
    (LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, dec, map_add,
        DirectSum.coeLinearMap_lof, p₁, p₂, LinearMap.coe_mk, AddHom.coe_mk]
      ext <;> simp)
    (DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun ⟨y, hy⟩ ↦ by
      have hz (j : ℤ) (a : ↥(ℒ j)) (ha : (a : R × R × R) = 0) :
          DirectSum.lof R ℤ (fun k ↦ ↥(ℒ k)) j a = 0 := by rw [show a = 0 from Subtype.ext ha]; simp
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
        DirectSum.coeLinearMap_lof, dec, p₁, p₂, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h1 : i = 1
      · subst h1
        have hy0 : y.2.2 = 0 := by simpa [ℒ, L₁] using hy
        rw [hz 2 _ (by ext <;> simp [hy0]), add_zero]
        exact congrArg _ (Subtype.ext (by ext <;> simp [hy0]))
      · by_cases h2 : i = 2
        · subst h2
          have hy0 : y.1 = 0 ∧ y.2.1 = 0 := by simpa [ℒ, L₂] using hy
          rw [hz 1 _ (by ext <;> simp [hy0.1, hy0.2]), zero_add]
          exact congrArg _ (Subtype.ext (by ext <;> simp [hy0.1, hy0.2]))
        · have hy0 : y = 0 := by simpa [ℒ, h1, h2] using hy
          subst hy0; rw [hz 1 _ rfl, hz 2 _ rfl, hz i _ rfl, add_zero])
  let bracket : (R × R × R) →ₗ[R] (R × R × R) →ₗ[R] (R × R × R) :=
    LinearMap.mk₂ R (fun x y ↦ (0, 0, x.1 * y.2.1 + x.2.1 * y.1))
      (fun _ _ _ ↦ by ext <;> simp; ring)
      (fun _ _ _ ↦ by ext <;> simp; ring)
      (fun _ _ _ ↦ by ext <;> simp; ring)
      (fun _ _ _ ↦ by ext <;> simp; ring)
  have h12 : ∀ {p : ℤ} {x : R × R × R}, p ≠ 1 → x ∈ ℒ p → x.1 = 0 ∧ x.2.1 = 0 := by
    intro p x hp hx
    by_cases hp2 : p = 2
    · subst hp2; simpa [ℒ, L₂] using hx
    · have : x = 0 := by simpa [ℒ, hp, hp2] using hx
      simp [this]
  have hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket :=
    { bracket_mem := fun {p q x y} hx hy ↦ by
        by_cases hp : p = 1 <;> by_cases hq : q = 1
        · subst hp hq; simp [ℒ, L₂, bracket]
        · have hy0 := h12 hq hy
          rw [show bracket x y = 0 from by ext <;> simp [bracket, hy0.1, hy0.2]]
          exact zero_mem _
        · have hx0 := h12 hp hx
          rw [show bracket x y = 0 from by ext <;> simp [bracket, hx0.1, hx0.2]]
          exact zero_mem _
        · have hx0 := h12 hp hx
          rw [show bracket x y = 0 from by ext <;> simp [bracket, hx0.1, hx0.2]]
          exact zero_mem _
      skew := fun {p q x y} hx hy ↦ by
        by_cases hp : p = 1 <;> by_cases hq : q = 1
        · subst hp hq
          simp only [add_zero, mul_one, Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
          ext <;> simp [bracket, mul_comm, add_comm]
        · have hy0 := h12 hq hy
          rw [show bracket x y = 0 from by ext <;> simp [bracket, hy0.1, hy0.2],
            show bracket y x = 0 from by ext <;> simp [bracket, hy0.1, hy0.2], smul_zero, neg_zero]
        · have hx0 := h12 hp hx
          rw [show bracket x y = 0 from by ext <;> simp [bracket, hx0.1, hx0.2],
            show bracket y x = 0 from by ext <;> simp [bracket, hx0.1, hx0.2], smul_zero, neg_zero]
        · have hx0 := h12 hp hx
          rw [show bracket x y = 0 from by ext <;> simp [bracket, hx0.1, hx0.2],
            show bracket y x = 0 from by ext <;> simp [bracket, hx0.1, hx0.2], smul_zero, neg_zero]
      jacobi := fun {p q r x y z} _ _ _ ↦ by
        rw [show bracket x (bracket y z) = 0 from by ext <;> simp [bracket],
          show bracket (bracket x y) z = 0 from by ext <;> simp [bracket],
          show bracket y (bracket x z) = 0 from by ext <;> simp [bracket],
          smul_zero, add_zero] }
  let θ₁ : ↥(ℒ (0 + 1)) := ⟨((1 : R), 0, 0), by simp [ℒ, L₁]⟩
  let θ₂ : ↥(ℒ (0 + 1)) := ⟨((1 : R), (1 : R), 0), by simp [ℒ, L₁]⟩
  refine ⟨R × R × R, inferInstance, inferInstance, ℒ, hDec, bracket, hL, θ₁, θ₂,
    fun h ↦ one_ne_zero (congrArg Prod.fst h), ?_, ?_⟩
  · rw [isMaurerCartan_gradedLieLInfinity_iff]
    ext <;> simp [θ₁, bracket]
  · rw [isMaurerCartan_gradedLieLInfinity_iff]
    intro h0
    have h2 : (2 : R) = 0 := by
      have := congrArg (fun u : R × R × R ↦ u.2.2) h0
      simpa [θ₂, bracket, one_add_one_eq_two] using this
    have hinv : (2 : R) * algebraMap ℚ R (2⁻¹ : ℚ) = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
    rw [h2, zero_mul] at hinv
    exact zero_ne_one hinv

end Witnesses

end LInfinity
