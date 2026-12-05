module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import PaperLib.Geometry.Contact.GlobalPeaks

import PaperLib.Analysis.Complex.ExpTaylor

/-!
# Separated Nets, Greedy Colorings, Gaussian Tail Bounds, and Complex Polynomials

This module provides the combinatorial and algebraic infrastructure for the Donaldson–Mohsen–Giroux
asymptotically holomorphic section iteration on a closed 3-manifold equipped with a
`UniformContactAtlas`:

* `exists_separated_net`: existence of a maximal `ρ`-separated `ρ`-net `P : Finset Y` using
  compactness of `Y` and `card_finset_le_of_separated_subset_ball`.
* `card_ball_le_of_separated` and `exists_greedy_coloring`: uniform ball-cardinality bound and
  greedy `K`-coloring separating same-color points to distance `L`, with `K` depending only on
  `U.N` and `L / ρ`.
* `gaussian_sum_le_of_separated` and `gaussian_tail_le_of_separated`: uniform scale-invariant
  Gaussian sum bound and exponential Gaussian tail bound over `(ρ / √k)`-separated nets.
* `CpxPoly`: lightweight pair-of-real-polynomials wrapper over `MvPolynomial (Fin 3) ℝ` with
  total-degree bounds and `Complex.exp` Taylor truncation (`norm_exp_sub_eval_expTaylor_le`).

## References
* S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*, J. Differential Geom.
  44 (1996), no. 4, 666–705. DOI: 10.4310/jdg/1214459407.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter TauCeti

public section

namespace PaperLib.Contact

/-! ### 1. Separated Nets, Ball Packing, and Greedy Coloring on `Y` -/

section NetAndColoring

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (U : UniformContactAtlas α)

/-- Number of colors sufficient for greedy `L`-separation of a `ρ`-separated net in `ℝ^N`. -/
@[expose] noncomputable def coloringCount (N : ℕ) (ratio : ℝ) : ℕ :=
  Nat.ceil ((2 * ((N : ℝ) + 1) * ratio + 4) ^ N) + 1

theorem coloringCount_def (N : ℕ) (ratio : ℝ) :
    coloringCount N ratio = Nat.ceil ((2 * ((N : ℝ) + 1) * ratio + 4) ^ N) + 1 := rfl

theorem coloringCount_pos (N : ℕ) (ratio : ℝ) : 0 < coloringCount N ratio :=
  Nat.succ_pos _

/-- Any `r`-separated finite subset of `Y` contained in the closed `R`-ball around `y₀` has
cardinality at most `(2 * (U.N + 1) * R / r + 4) ^ U.N`. -/
theorem card_ball_le_of_separated {S : Finset Y} {y₀ : Y} {R r : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R)
    (hsub : ∀ p ∈ S, U.distY p y₀ ≤ R)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → r ≤ U.distY p q) :
    (S.card : ℝ) ≤ (2 * ((U.N : ℝ) + 1) * R / r + 4) ^ U.N := by
  classical
  let T : Finset (EuclideanSpace ℝ (Fin U.N)) := S.image U.emb
  have hinj : Function.Injective U.emb := U.emb_isClosedEmbedding.injective
  have hcard : T.card = S.card := Finset.card_image_of_injective S hinj
  rw [← hcard]
  refine card_finset_le_of_separated_subset_ball (x₀ := U.emb y₀) hr hR ?_ ?_
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact hsub p hp
  · intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    exact hsep p hp q hq (fun hpq ↦ hne (congrArg U.emb hpq))

/-- Existence of a maximal `ρ`-separated `ρ`-net `P : Finset Y` on compact `Y`. -/
theorem exists_separated_net [CompactSpace Y] {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ P : Finset Y,
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ ≤ U.distY p q) ∧
      (∀ y : Y, ∃ p ∈ P, U.distY y p < ρ) := by
  classical
  have hcomp : IsCompact (U.emb '' (Set.univ : Set Y)) :=
    isCompact_univ.image U.emb_contMDiff.continuous
  obtain ⟨R_Y, hRY⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin U.N))
  set R : ℝ := max R_Y 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hbound : ∀ P : Finset Y,
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ ≤ U.distY p q) →
      P.card ≤ Nat.ceil ((2 * ((U.N : ℝ) + 1) * R / ρ + 4) ^ U.N) := by
    intro P hsep
    let T : Finset (EuclideanSpace ℝ (Fin U.N)) := P.image U.emb
    have hcard : T.card = P.card :=
      Finset.card_image_of_injective P U.emb_isClosedEmbedding.injective
    have hle : (P.card : ℝ) ≤ (2 * ((U.N : ℝ) + 1) * R / ρ + 4) ^ U.N := by
      rw [← hcard]
      refine card_finset_le_of_separated_subset_ball (x₀ := 0) hρ hR_nn ?_ ?_
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        have hmem : U.emb p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin U.N)) R_Y :=
          hRY ⟨p, Set.mem_univ p, rfl⟩
        rw [mem_closedBall_zero_iff] at hmem
        rw [sub_zero]
        exact hmem.trans (le_max_left R_Y 0)
      · intro x hx y hy hne
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
        exact hsep p hp q hq (fun hpq ↦ hne (congrArg U.emb hpq))
    exact Nat.cast_le.mp (hle.trans (Nat.le_ceil _))
  let B : ℕ := Nat.ceil ((2 * ((U.N : ℝ) + 1) * R / ρ + 4) ^ U.N)
  let PropN : ℕ → Prop := fun n ↦
    ∃ P : Finset Y, (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ ≤ U.distY p q) ∧ P.card = n
  have hex0 : PropN 0 := ⟨∅, by simp, rfl⟩
  let m : ℕ := Nat.findGreatest PropN B
  have hm_prop : PropN m := Nat.findGreatest_spec (m := 0) (Nat.zero_le B) hex0
  obtain ⟨P, hP_sep, hP_card⟩ := hm_prop
  refine ⟨P, hP_sep, fun y ↦ ?_⟩
  by_contra hfar
  push Not at hfar
  have hy_not : y ∉ P := by
    intro hyP
    have h0 := hfar y hyP
    have hself : U.distY y y = 0 := by simp
    linarith
  let P' : Finset Y := insert y P
  have hP'_sep : ∀ p ∈ P', ∀ q ∈ P', p ≠ q → ρ ≤ U.distY p q := by
    intro p hp q hq hne
    rcases Finset.mem_insert.mp hp with rfl | hpP
    · rcases Finset.mem_insert.mp hq with rfl | hqP
      · exact (hne rfl).elim
      · exact hfar q hqP
    · rcases Finset.mem_insert.mp hq with rfl | hqP
      · have hsym : U.distY p q = U.distY q p := by
          dsimp only [UniformContactAtlas.distY_def]; exact norm_sub_rev _ _
        rw [hsym]; exact hfar p hpP
      · exact hP_sep p hpP q hqP hne
  have hP'_card : P'.card = m + 1 := by
    rw [Finset.card_insert_of_notMem hy_not, hP_card]
  have hm1_le : m + 1 ≤ B := by
    rw [← hP'_card]; exact hbound P' hP'_sep
  have hm_ge : m + 1 ≤ m := Nat.le_findGreatest hm1_le ⟨P', hP'_sep, hP'_card⟩
  omega

/-- Greedy `K`-coloring of a `ρ`-separated `Finset Y` separating same-color points to distance
at least `L`, using at most `coloringCount U.N (L / ρ)` colors. -/
theorem exists_greedy_coloring {P : Finset Y} {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ ≤ U.distY p q) :
    ∃ col : Y → Fin (coloringCount U.N (L / ρ)),
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → col p = col q → L ≤ U.distY p q := by
  classical
  set K : ℕ := coloringCount U.N (L / ρ)
  have hK_pos : 0 < K := coloringCount_pos U.N (L / ρ)
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ ⟨0, hK_pos⟩, by simp⟩
  | @insert p S hpS ih =>
    have hS_sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ρ ≤ U.distY a b :=
      fun a ha b hb hne ↦ hsep a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hne
    obtain ⟨col', hcol'⟩ := ih hS_sep
    let nbrs : Finset Y := S.filter (fun q ↦ U.distY p q < L)
    have hnbrs_card : nbrs.card < K := by
      have hsub : ∀ q ∈ nbrs, U.distY q p ≤ L := by
        intro q hq
        have hlt := (Finset.mem_filter.mp hq).2
        have hsym : U.distY q p = U.distY p q := by
          dsimp only [UniformContactAtlas.distY_def]; exact norm_sub_rev _ _
        linarith
      have hnbrs_sep : ∀ a ∈ nbrs, ∀ b ∈ nbrs, a ≠ b → ρ ≤ U.distY a b := fun a ha b hb hne ↦
        hS_sep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
      have hle := card_ball_le_of_separated U hρ hL hsub hnbrs_sep
      have heq : 2 * ((U.N : ℝ) + 1) * L / ρ + 4 = 2 * ((U.N : ℝ) + 1) * (L / ρ) + 4 := by ring
      rw [heq] at hle
      have hle_nat : nbrs.card ≤ Nat.ceil ((2 * ((U.N : ℝ) + 1) * (L / ρ) + 4) ^ U.N) :=
        Nat.cast_le.mp (hle.trans (Nat.le_ceil _))
      exact Nat.lt_succ_of_le hle_nat
    let used : Finset (Fin K) := nbrs.image col'
    have hused_lt : used.card < (Finset.univ : Finset (Fin K)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_image_le).trans_lt hnbrs_card
    have hne_sdiff : ((Finset.univ : Finset (Fin K)) \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : (Finset.univ : Finset (Fin K)) ⊆ used :=
        Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact (Finset.card_le_card hsub).not_gt hused_lt
    obtain ⟨c, hc⟩ := hne_sdiff
    have hc_not : c ∉ used := (Finset.mem_sdiff.mp hc).2
    refine ⟨fun x ↦ if x = p then c else col' x, ?_⟩
    intro a ha b hb hne hceq
    rcases Finset.mem_insert.mp ha with rfl | haS
    · rcases Finset.mem_insert.mp hb with rfl | hbS
      · exact (hne rfl).elim
      · simp only [ite_true, Ne.symm hne, ite_false] at hceq
        by_contra hlt
        push Not at hlt
        have hmem : b ∈ nbrs := Finset.mem_filter.mpr ⟨hbS, hlt⟩
        exact hc_not (Finset.mem_image.mpr ⟨b, hmem, hceq.symm⟩)
    · rcases Finset.mem_insert.mp hb with rfl | hbS
      · simp only [hne, ite_false, ite_true] at hceq
        by_contra hlt
        push Not at hlt
        have hsym : U.distY b a = U.distY a b := by
          dsimp only [UniformContactAtlas.distY_def]; exact norm_sub_rev _ _
        have hmem : a ∈ nbrs := Finset.mem_filter.mpr ⟨haS, by linarith⟩
        exact hc_not (Finset.mem_image.mpr ⟨a, hmem, hceq⟩)
      · have hap : a ≠ p := fun h ↦ hpS (h ▸ haS)
        have hbp : b ≠ p := fun h ↦ hpS (h ▸ hbS)
        simp only [hap, hbp, ite_false] at hceq
        exact hcol' a haS b hbS hne hceq

/-! ### 2. Scale-Invariant Gaussian Sum and Exponential Tail Bounds -/

private theorem sum_inv_sq_le_two (M : ℕ) :
    ∑ m ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  have htele : ∀ k : ℕ, 1 ≤ k →
      ∑ m ∈ Finset.Ico 1 (k + 1), (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 - 1 / (k : ℝ) := by
    intro k hk
    induction k with
    | zero => omega
    | succ j ihj =>
      rcases j with _ | j
      · norm_num
      · have hs : Finset.Ico 1 (j + 1 + 1 + 1) =
            insert (j + 2) (Finset.Ico 1 (j + 1 + 1)) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp)]
        have hrec := ihj (by omega)
        have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
        have hstep : (1 : ℝ) / ((j + 2 : ℕ) : ℝ) ^ 2 ≤
            1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ hj1.ne' hj2.ne', div_le_div_iff₀ (sq_pos_of_pos hj2)
            (mul_pos hj1 hj2)]
          nlinarith
        linarith
  rcases M with _ | M
  · simp
  · have h := htele (M + 1) (Nat.succ_pos M)
    have hnn : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- Uniform scale-invariant Gaussian sum bound over any `(ρ / √k)`-separated finite subset
of `Y`. -/
theorem gaussian_sum_le_of_separated {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) :
    ∃ C_sum : ℝ, 0 < C_sum ∧ ∀ {k : ℝ}, 1 ≤ k → ∀ (P : Finset Y),
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ / Real.sqrt k ≤ U.distY p q) →
      ∀ y : Y, ∑ p ∈ P, Real.exp (-γ * k * U.distY y p ^ 2) ≤ C_sum := by
  classical
  set N : ℕ := U.N
  set c₀ : ℝ := (2 * (N : ℝ) + 6) ^ N
  set c₁ : ℝ := c₀ * (2 : ℝ) ^ N * ((N + 1).factorial : ℝ) / (γ * ρ ^ 2) ^ (N + 1)
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c₀ + 2 * c₁, by positivity, fun {k} hk P hsep y ↦ ?_⟩
  have hk_pos : 0 < k := by linarith
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  set r : ℝ := ρ / Real.sqrt k
  have hr_pos : 0 < r := div_pos hρ hsqk_pos
  let shell : Y → ℕ := fun p ↦ Nat.floor (U.distY y p / r)
  let M : ℕ := P.sup shell
  have hmaps : ∀ p ∈ P, shell p ∈ Finset.range (M + 1) := fun p hp ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := shell) hp))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hcard_shell : ∀ m : ℕ,
      (((P.filter (fun p ↦ shell p = m)).card : ℝ)) ≤ c₀ * ((m : ℝ) + 1) ^ N := by
    intro m
    let Am : Finset Y := P.filter (fun p ↦ shell p = m)
    have hsub : ∀ p ∈ Am, U.distY p y ≤ ((m : ℝ) + 1) * r := by
      intro p hp
      have hfm : Nat.floor (U.distY y p / r) = m := (Finset.mem_filter.mp hp).2
      have hlt : U.distY y p / r < (m : ℝ) + 1 := by
        rw [← hfm]; exact Nat.lt_floor_add_one _
      have hmul : U.distY y p ≤ ((m : ℝ) + 1) * r := ((div_lt_iff₀ hr_pos).mp hlt).le
      have hsym : U.distY p y = U.distY y p := by
        dsimp only [UniformContactAtlas.distY_def]; exact norm_sub_rev _ _
      rwa [hsym]
    have hAm_sep : ∀ p ∈ Am, ∀ q ∈ Am, p ≠ q → r ≤ U.distY p q := fun p hp q hq hne ↦
      hsep p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hne
    have hpack := card_ball_le_of_separated U hr_pos (by positivity) hsub hAm_sep
    have hsimp : 2 * ((N : ℝ) + 1) * (((m : ℝ) + 1) * r) / r + 4 =
        2 * ((N : ℝ) + 1) * ((m : ℝ) + 1) + 4 := by
      field_simp [hr_pos.ne']
    rw [hsimp] at hpack
    have hbase : 2 * ((N : ℝ) + 1) * ((m : ℝ) + 1) + 4 ≤ (2 * (N : ℝ) + 6) * ((m : ℝ) + 1) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith
    have hpow : (2 * ((N : ℝ) + 1) * ((m : ℝ) + 1) + 4) ^ N ≤
        ((2 * (N : ℝ) + 6) * ((m : ℝ) + 1)) ^ N :=
      pow_le_pow_left₀ (by positivity) hbase N
    calc (Am.card : ℝ) ≤ ((2 * (N : ℝ) + 6) * ((m : ℝ) + 1)) ^ N := hpack.trans hpow
      _ = c₀ * ((m : ℝ) + 1) ^ N := by rw [mul_pow]
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hterm0 : ∑ p ∈ P.filter (fun p ↦ shell p = 0),
      Real.exp (-γ * k * U.distY y p ^ 2) ≤ c₀ := by
    calc ∑ p ∈ P.filter (fun p ↦ shell p = 0), Real.exp (-γ * k * U.distY y p ^ 2)
        ≤ ∑ _p ∈ P.filter (fun p ↦ shell p = 0), (1 : ℝ) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [Real.exp_le_one_iff]
          have hnn : 0 ≤ γ * k * U.distY y p ^ 2 := by positivity
          linarith
      _ = ((P.filter (fun p ↦ shell p = 0)).card : ℝ) := by simp
      _ ≤ c₀ * ((0 : ℕ) + 1 : ℝ) ^ N := hcard_shell 0
      _ = c₀ := by simp
  have htail : ∑ m ∈ Finset.Ico 1 (M + 1),
      ∑ p ∈ P.filter (fun p ↦ shell p = m), Real.exp (-γ * k * U.distY y p ^ 2) ≤ 2 * c₁ := by
    have hterm : ∀ m ∈ Finset.Ico 1 (M + 1),
        ∑ p ∈ P.filter (fun p ↦ shell p = m), Real.exp (-γ * k * U.distY y p ^ 2) ≤
          c₁ * ((1 : ℝ) / (m : ℝ) ^ 2) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      have hexp_le : ∀ p ∈ P.filter (fun p ↦ shell p = m),
          Real.exp (-γ * k * U.distY y p ^ 2) ≤
            ((N + 1).factorial : ℝ) / ((γ * ρ ^ 2) ^ (N + 1) * (m : ℝ) ^ (2 * N + 2)) := by
        intro p hp
        have hfm : Nat.floor (U.distY y p / r) = m := (Finset.mem_filter.mp hp).2
        have hge : (m : ℝ) ≤ U.distY y p / r := by
          rw [← hfm]; exact Nat.floor_le (div_nonneg (norm_nonneg _) hr_pos.le)
        have hdist : (m : ℝ) * r ≤ U.distY y p := (le_div_iff₀ hr_pos).mp hge
        have hsq : (m : ℝ) ^ 2 * r ^ 2 ≤ U.distY y p ^ 2 := by
          calc (m : ℝ) ^ 2 * r ^ 2 = ((m : ℝ) * r) ^ 2 := (mul_pow _ _ _).symm
            _ ≤ U.distY y p ^ 2 := pow_le_pow_left₀ (by positivity) hdist 2
        have hk_r2 : k * r ^ 2 = ρ ^ 2 := by
          dsimp only [r]; rw [div_pow, Real.sq_sqrt hk_pos.le]; field_simp [hk_pos.ne']
        have hx_le : γ * ρ ^ 2 * (m : ℝ) ^ 2 ≤ γ * k * U.distY y p ^ 2 := by
          calc γ * ρ ^ 2 * (m : ℝ) ^ 2 = γ * k * ((m : ℝ) ^ 2 * r ^ 2) := by
                rw [← hk_r2]; ring
            _ ≤ γ * k * U.distY y p ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (mul_nonneg hγ.le hk_pos.le)
        set x := γ * ρ ^ 2 * (m : ℝ) ^ 2
        have hx_pos : 0 < x := by positivity
        have hfact := Real.pow_div_factorial_le_exp x hx_pos.le (N + 1)
        have h1 : Real.exp (-γ * k * U.distY y p ^ 2) ≤ Real.exp (-x) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-x) ≤ ((N + 1).factorial : ℝ) / x ^ (N + 1) := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity)]
          have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < ((N + 1).factorial : ℝ))).mp hfact
          linarith
        have hxpow : x ^ (N + 1) = (γ * ρ ^ 2) ^ (N + 1) * (m : ℝ) ^ (2 * N + 2) := by
          dsimp only [x]; rw [mul_pow, ← pow_mul]; ring_nf
        exact h1.trans (by rwa [hxpow] at h2)
      calc ∑ p ∈ P.filter (fun p ↦ shell p = m), Real.exp (-γ * k * U.distY y p ^ 2)
          ≤ ∑ _p ∈ P.filter (fun p ↦ shell p = m),
              (((N + 1).factorial : ℝ) / ((γ * ρ ^ 2) ^ (N + 1) * (m : ℝ) ^ (2 * N + 2))) :=
            Finset.sum_le_sum hexp_le
        _ = ((P.filter (fun p ↦ shell p = m)).card : ℝ) *
              (((N + 1).factorial : ℝ) / ((γ * ρ ^ 2) ^ (N + 1) * (m : ℝ) ^ (2 * N + 2))) := by
            simp
        _ ≤ (c₀ * ((m : ℝ) + 1) ^ N) *
              (((N + 1).factorial : ℝ) / ((γ * ρ ^ 2) ^ (N + 1) * (m : ℝ) ^ (2 * N + 2))) :=
            mul_le_mul_of_nonneg_right (hcard_shell m) (by positivity)
        _ ≤ (c₀ * (2 * (m : ℝ)) ^ N) *
              (((N + 1).factorial : ℝ) / ((γ * ρ ^ 2) ^ (N + 1) * (m : ℝ) ^ (2 * N + 2))) := by
            gcongr; linarith
        _ = c₁ * ((m : ℝ) ^ N / (m : ℝ) ^ (2 * N + 2)) := by
            dsimp only [c₁]; rw [mul_pow]; ring
        _ ≤ c₁ * ((1 : ℝ) / (m : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hc₁_pos.le
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            have hpow : (m : ℝ) ^ N * (m : ℝ) ^ 2 = (m : ℝ) ^ (N + 2) := by rw [← pow_add]
            rw [hpow]
            exact pow_le_pow_right₀ hm_ge1 (by omega)
    calc ∑ m ∈ Finset.Ico 1 (M + 1),
          ∑ p ∈ P.filter (fun p ↦ shell p = m), Real.exp (-γ * k * U.distY y p ^ 2)
        ≤ ∑ m ∈ Finset.Ico 1 (M + 1), c₁ * ((1 : ℝ) / (m : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = c₁ * ∑ m ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / (m : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ c₁ * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two M) hc₁_pos.le
      _ = 2 * c₁ := by ring
  linarith

/-- Exponential Gaussian tail bound for any subset `S ⊆ P` whose points lie at distance at least
`R / √k` from `y`. -/
theorem gaussian_tail_le_of_separated {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ {k R : ℝ}, 1 ≤ k → 0 ≤ R → ∀ (P S : Finset Y),
      S ⊆ P →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ / Real.sqrt k ≤ U.distY p q) →
      ∀ y : Y, (∀ p ∈ S, R / Real.sqrt k ≤ U.distY y p) →
      ∑ p ∈ S, Real.exp (-γ * k * U.distY y p ^ 2) ≤
        C_tail * Real.exp (-(γ / 2) * R ^ 2) := by
  obtain ⟨C_sum, hC_pos, hsum⟩ := gaussian_sum_le_of_separated U hρ (half_pos hγ)
  refine ⟨C_sum, hC_pos, fun {k R} hk hR P S hSP hsep y hfar ↦ ?_⟩
  have hk_pos : 0 < k := by linarith
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hterm : ∀ p ∈ S, Real.exp (-γ * k * U.distY y p ^ 2) ≤
      Real.exp (-(γ / 2) * R ^ 2) * Real.exp (-(γ / 2) * k * U.distY y p ^ 2) := by
    intro p hp
    have hsplit : Real.exp (-γ * k * U.distY y p ^ 2) =
        Real.exp (-(γ / 2) * k * U.distY y p ^ 2) * Real.exp (-(γ / 2) * k * U.distY y p ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    have hd : R / Real.sqrt k ≤ U.distY y p := hfar p hp
    have hsq : R ^ 2 / k ≤ U.distY y p ^ 2 := by
      calc R ^ 2 / k = (R / Real.sqrt k) ^ 2 := by rw [div_pow, Real.sq_sqrt hk_pos.le]
        _ ≤ U.distY y p ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
    have hmul : R ^ 2 ≤ U.distY y p ^ 2 * k := (div_le_iff₀ hk_pos).mp hsq
    nlinarith
  have hsub_le : ∑ p ∈ S, Real.exp (-(γ / 2) * k * U.distY y p ^ 2) ≤
      ∑ p ∈ P, Real.exp (-(γ / 2) * k * U.distY y p ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hSP (fun _ _ _ ↦ (Real.exp_pos _).le)
  calc ∑ p ∈ S, Real.exp (-γ * k * U.distY y p ^ 2)
      ≤ ∑ p ∈ S, (Real.exp (-(γ / 2) * R ^ 2) * Real.exp (-(γ / 2) * k * U.distY y p ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = Real.exp (-(γ / 2) * R ^ 2) * ∑ p ∈ S, Real.exp (-(γ / 2) * k * U.distY y p ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.exp (-(γ / 2) * R ^ 2) * C_sum :=
        mul_le_mul_of_nonneg_left (hsub_le.trans (hsum hk P hsep y)) (Real.exp_pos _).le
    _ = C_sum * Real.exp (-(γ / 2) * R ^ 2) := mul_comm _ _

end NetAndColoring

/-! ### 3. Complex-Valued Real Polynomials in Three Variables -/

section ComplexPoly

/-- Pair of real 3-variable polynomials representing a `ℂ`-valued polynomial on `Fin 3 → ℝ`. -/
@[ext] structure CpxPoly where
  /-- Real part polynomial. -/
  re : MvPolynomial (Fin 3) ℝ
  /-- Imaginary part polynomial. -/
  im : MvPolynomial (Fin 3) ℝ

namespace CpxPoly

/-- Evaluation of a `CpxPoly` at `x : Fin 3 → ℝ`. -/
@[expose] noncomputable def eval (P : CpxPoly) (x : Fin 3 → ℝ) : ℂ :=
  ⟨MvPolynomial.eval x P.re, MvPolynomial.eval x P.im⟩

/-- Maximum total degree of the real and imaginary parts. -/
@[expose] noncomputable def deg (P : CpxPoly) : ℕ :=
  max P.re.totalDegree P.im.totalDegree

/-- Zero complex polynomial. -/
@[expose] noncomputable def zero : CpxPoly := ⟨0, 0⟩

/-- Constant complex polynomial. -/
@[expose] noncomputable def const (c : ℂ) : CpxPoly := ⟨MvPolynomial.C c.re, MvPolynomial.C c.im⟩

/-- Embed a real multivariate polynomial as a `CpxPoly`. -/
@[expose] noncomputable def ofReal (p : MvPolynomial (Fin 3) ℝ) : CpxPoly := ⟨p, 0⟩

/-- Coordinate variable `X i` as a `CpxPoly`. -/
@[expose] noncomputable def var (i : Fin 3) : CpxPoly := ⟨MvPolynomial.X i, 0⟩

/-- Sum of two `CpxPoly`s. -/
@[expose] noncomputable def add (P Q : CpxPoly) : CpxPoly :=
  ⟨P.re + Q.re, P.im + Q.im⟩

/-- Negation of a `CpxPoly`. -/
@[expose] noncomputable def neg (P : CpxPoly) : CpxPoly :=
  ⟨-P.re, -P.im⟩

/-- Difference of two `CpxPoly`s. -/
@[expose] noncomputable def sub (P Q : CpxPoly) : CpxPoly :=
  ⟨P.re - Q.re, P.im - Q.im⟩

/-- Product of two `CpxPoly`s. -/
@[expose] noncomputable def mul (P Q : CpxPoly) : CpxPoly :=
  ⟨P.re * Q.re - P.im * Q.im, P.re * Q.im + P.im * Q.re⟩

/-- Complex scalar multiple of a `CpxPoly`. -/
@[expose] noncomputable def smul (c : ℂ) (P : CpxPoly) : CpxPoly :=
  (const c).mul P

theorem eval_def (P : CpxPoly) (x : Fin 3 → ℝ) :
    P.eval x = ⟨MvPolynomial.eval x P.re, MvPolynomial.eval x P.im⟩ := rfl

theorem deg_def (P : CpxPoly) : P.deg = max P.re.totalDegree P.im.totalDegree := rfl

theorem const_def (c : ℂ) : const c = ⟨MvPolynomial.C c.re, MvPolynomial.C c.im⟩ := rfl

theorem sub_def (P Q : CpxPoly) : sub P Q = ⟨P.re - Q.re, P.im - Q.im⟩ := rfl

theorem mul_def (P Q : CpxPoly) :
    mul P Q = ⟨P.re * Q.re - P.im * Q.im, P.re * Q.im + P.im * Q.re⟩ := rfl

theorem smul_def (c : ℂ) (P : CpxPoly) : smul c P = (const c).mul P := rfl

/-- Natural-number power of a `CpxPoly`. -/
@[expose] noncomputable def pow (P : CpxPoly) : ℕ → CpxPoly
  | 0 => const 1
  | n + 1 => mul (pow P n) P

/-- Degree-`< n` Taylor polynomial of `Complex.exp` composed with `P`. -/
@[expose] noncomputable def expTaylor (P : CpxPoly) : ℕ → CpxPoly
  | 0 => zero
  | n + 1 => add (expTaylor P n) (smul (((n.factorial : ℂ))⁻¹) (pow P n))

/-- Finite sum of a family of `CpxPoly`s. -/
@[expose] noncomputable def finsetSum {ι : Type*} (s : Finset ι) (f : ι → CpxPoly) : CpxPoly :=
  ⟨∑ i ∈ s, (f i).re, ∑ i ∈ s, (f i).im⟩

theorem eval_zero (x : Fin 3 → ℝ) : zero.eval x = 0 := by
  apply Complex.ext <;> simp [eval, zero]

theorem eval_const (c : ℂ) (x : Fin 3 → ℝ) : (const c).eval x = c := by
  apply Complex.ext <;> simp [eval, const]

theorem eval_ofReal (p : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    (ofReal p).eval x = (MvPolynomial.eval x p : ℂ) := by
  apply Complex.ext <;> simp [eval, ofReal]

theorem eval_var (i : Fin 3) (x : Fin 3 → ℝ) : (var i).eval x = (x i : ℂ) := by
  apply Complex.ext <;> simp [eval, var]

theorem eval_add (P Q : CpxPoly) (x : Fin 3 → ℝ) :
    (P.add Q).eval x = P.eval x + Q.eval x := by
  apply Complex.ext <;> simp [eval, add]

theorem eval_neg (P : CpxPoly) (x : Fin 3 → ℝ) : (P.neg).eval x = -P.eval x := by
  apply Complex.ext <;> simp [eval, neg]

theorem eval_sub (P Q : CpxPoly) (x : Fin 3 → ℝ) :
    (P.sub Q).eval x = P.eval x - Q.eval x := by
  apply Complex.ext <;> simp [eval, sub]

theorem eval_mul (P Q : CpxPoly) (x : Fin 3 → ℝ) :
    (P.mul Q).eval x = P.eval x * Q.eval x := by
  apply Complex.ext <;> simp [eval, mul]

theorem eval_smul (c : ℂ) (P : CpxPoly) (x : Fin 3 → ℝ) :
    (P.smul c).eval x = c * P.eval x := by
  rw [smul, eval_mul, eval_const]

theorem eval_pow (P : CpxPoly) (n : ℕ) (x : Fin 3 → ℝ) :
    (P.pow n).eval x = (P.eval x) ^ n := by
  induction n with
  | zero => simp [pow, eval_const]
  | succ n ih => rw [pow, eval_mul, ih, pow_succ]

theorem eval_expTaylor (P : CpxPoly) (n : ℕ) (x : Fin 3 → ℝ) :
    (P.expTaylor n).eval x = ∑ m ∈ Finset.range n, (P.eval x) ^ m / (m.factorial : ℂ) := by
  induction n with
  | zero => simp [expTaylor, eval_zero]
  | succ n ih =>
    rw [expTaylor, eval_add, ih, eval_smul, eval_pow, Finset.sum_range_succ, div_eq_inv_mul]

theorem eval_finsetSum {ι : Type*} (s : Finset ι) (f : ι → CpxPoly) (x : Fin 3 → ℝ) :
    (finsetSum s f).eval x = ∑ i ∈ s, (f i).eval x := by
  apply Complex.ext
  · simp [eval, finsetSum, map_sum]
  · simp [eval, finsetSum, map_sum]

theorem deg_zero : zero.deg = 0 := by simp [deg, zero]

theorem deg_const (c : ℂ) : (const c).deg = 0 := by
  simp [deg, const, MvPolynomial.totalDegree_C]

theorem deg_var (i : Fin 3) : (var i).deg ≤ 1 := by
  simp [deg, var, MvPolynomial.totalDegree_X]

theorem deg_add (P Q : CpxPoly) : (P.add Q).deg ≤ max P.deg Q.deg := by
  dsimp only [deg, add]
  refine max_le ?_ ?_
  · exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le_max (le_max_left _ _) (le_max_left _ _))
  · exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le_max (le_max_right _ _) (le_max_right _ _))

theorem deg_sub (P Q : CpxPoly) : (P.sub Q).deg ≤ max P.deg Q.deg := by
  dsimp only [deg, sub]
  refine max_le ?_ ?_
  · exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le_max (le_max_left _ _) (le_max_left _ _))
  · exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le_max (le_max_right _ _) (le_max_right _ _))

theorem deg_mul (P Q : CpxPoly) : (P.mul Q).deg ≤ P.deg + Q.deg := by
  dsimp only [deg, mul]
  refine max_le ?_ ?_
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add (le_max_left _ _) (le_max_right _ _))
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add (le_max_right _ _) (le_max_left _ _))

theorem deg_smul (c : ℂ) (P : CpxPoly) : (P.smul c).deg ≤ P.deg := by
  simpa [smul, deg_const] using deg_mul (const c) P

theorem deg_pow (P : CpxPoly) (n : ℕ) : (P.pow n).deg ≤ n * P.deg := by
  induction n with
  | zero => simp [pow, deg_const]
  | succ n ih =>
    calc (P.pow (n + 1)).deg ≤ (P.pow n).deg + P.deg := deg_mul _ _
      _ ≤ n * P.deg + P.deg := Nat.add_le_add_right ih _
      _ = (n + 1) * P.deg := by ring

theorem deg_expTaylor (P : CpxPoly) (n : ℕ) : (P.expTaylor n).deg ≤ n * P.deg := by
  induction n with
  | zero => simp [expTaylor, deg_zero]
  | succ n ih =>
    refine (deg_add _ _).trans (max_le ?_ ?_)
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.le_succ n))
    · exact (deg_smul _ _).trans ((deg_pow P n).trans (Nat.mul_le_mul_right _ (Nat.le_succ n)))

private theorem totalDegree_finset_sum_le {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 3) ℝ) {d : ℕ} (hd : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hd a (Finset.mem_insert_self a t))
        (ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)))

theorem deg_finsetSum {ι : Type*} (s : Finset ι) (f : ι → CpxPoly) {d : ℕ}
    (hd : ∀ i ∈ s, (f i).deg ≤ d) : (finsetSum s f).deg ≤ d := by
  dsimp only [deg, finsetSum]
  refine max_le ?_ ?_
  · exact totalDegree_finset_sum_le s (fun i ↦ (f i).re) fun i hi ↦
      (le_max_left _ _).trans (hd i hi)
  · exact totalDegree_finset_sum_le s (fun i ↦ (f i).im) fun i hi ↦
      (le_max_right _ _).trans (hd i hi)

theorem norm_exp_sub_eval_expTaylor_le (P : CpxPoly) {R : ℝ} {n : ℕ} {x : Fin 3 → ℝ}
    (hx : ‖P.eval x‖ ≤ R) (hn : 2 * R ≤ n) :
    ‖Complex.exp (P.eval x) - (P.expTaylor n).eval x‖ ≤
      2 * Real.exp (2 * R) / (2 : ℝ) ^ n := by
  rw [eval_expTaylor]
  exact PaperLib.Complex.norm_exp_sub_taylor_le hx hn

end CpxPoly

end ComplexPoly

end PaperLib.Contact
