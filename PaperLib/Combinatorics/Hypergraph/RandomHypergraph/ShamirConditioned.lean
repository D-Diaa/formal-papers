module

public import PaperLib.Combinatorics.RandomHypergraph.Basic
public import PaperLib.Meta.Megatheorem

import Mathlib.Tactic.Positivity

/-!
# Kahn's Conditioned Shamir Counting Theorem and Relabelling Corollaries

States Kahn's degree-conditioned Shamir perfect-matching counting theorem (`r ≥ 3`, `r ∣ n`) on
`TauCeti.UniformHypergraph` together with standard Lean axioms relabelling transport, the `ε > 1`
over-conditioning vanishing obstruction, the unconditional `r = 1` base case, and
`@[megatheorem_corollary]` consequences on arbitrary finite vertex types and vertex slices.

## Main declarations

- `PaperLib.UniformHypergraph.conditioned_shamir_bound_of_equiv`: standard Lean axioms
  transport of positivity, the upper-tail failure bound, and the complementary lower-tail bound
  along `φ : Fin n ≃ V`.
- `PaperLib.UniformHypergraph.uniformProb_minDegreeAtLeast_eq_zero_of_one_lt_eps`: standard
  Lean axioms over-conditioning obstruction showing
  `uniformProb r (Fin n) m (MinDegreeAtLeast δ) = 0` whenever `1 < ε` and `ς < (ε - 1) / (ε + 1)`.
- `PaperLib.UniformHypergraph.shamirTargetBound_one_lt_one_of_log_lt_exp`,
  `uniformCondProb_one_card_shamirTargetBound_eq_zero`,
  `uniformCondProb_one_card_shamirTargetBound_lt_rho`: standard Lean axioms unconditional `r = 1`
  Shamir counting base case.
- `PaperLib.UniformHypergraph.exists_conditioned_shamir_count_bound`: Kahn's conditioned
  Shamir counting pillar (`megatheorem`, J. Kahn, *Trans. Amer. Math. Soc.* **375** (2022),
  627–668).
- `PaperLib.UniformHypergraph.exists_conditioned_shamir_count_bound_fintype`,
  `exists_conditioned_shamir_count_bound_slice`,
  `exists_conditioned_isPerfectMatching_prob_gt`,
  `exists_conditioned_isPerfectMatching_prob_gt_slice`: `@[megatheorem_corollary]` lifts to finite
  vertex types, finite vertex slices, and conditioned perfect-matching existence.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace PaperLib.UniformHypergraph

/-! ### 1. relabelling transport, `ε > 1` obstruction, and `r = 1` base case (under standard Lean
  axioms) -/

section StandardLeanAxioms

/-- **Relabelling and complement transport**: transporting positivity and the conditioned Shamir
failure bound along a vertex bijection `φ : Fin n ≃ V` yields positivity, the conditioned failure
bound, and the complementary lower-tail bound on `V`. -/
theorem conditioned_shamir_bound_of_equiv.{u} {r n m : ℕ} {ϱ : ℝ} {V : Type u} [Fintype V]
    [DecidableEq V] (φ : Fin n ≃ V) {δ : V → ℕ}
    (hprob : 0 < uniformProb r (Fin n) m (MinDegreeAtLeast (δ ∘ φ)))
    (hcond : uniformCondProb r (Fin n) m
      (fun F ↦ (F.perfectMatchingCount : ℝ) ≤ shamirTargetBound r n ϱ)
      (MinDegreeAtLeast (δ ∘ φ)) < ϱ) :
    0 < uniformProb r V m (MinDegreeAtLeast δ) ∧
      uniformCondProb r V m
        (fun H ↦ (H.perfectMatchingCount : ℝ) ≤ shamirTargetBound r (Fintype.card V) ϱ)
        (MinDegreeAtLeast δ) < ϱ ∧
      1 - ϱ < uniformCondProb r V m
        (fun H ↦ shamirTargetBound r (Fintype.card V) ϱ < (H.perfectMatchingCount : ℝ))
        (MinDegreeAtLeast δ) := by
  have hcard : Fintype.card V = n := by rw [← Fintype.card_congr φ, Fintype.card_fin]
  have hprobV : 0 < uniformProb r V m (MinDegreeAtLeast δ) := by
    rwa [uniformProb_congr_equiv φ m (Q := MinDegreeAtLeast δ)
      (fun F _ ↦ (minDegreeAtLeast_mapEquiv_iff φ δ F).symm)] at hprob
  have hcondV : uniformCondProb r V m
      (fun H ↦ (H.perfectMatchingCount : ℝ) ≤ shamirTargetBound r (Fintype.card V) ϱ)
      (MinDegreeAtLeast δ) < ϱ := by
    rw [hcard]
    rwa [uniformCondProb_congr_equiv φ m
      (P₂ := fun H ↦ (H.perfectMatchingCount : ℝ) ≤ shamirTargetBound r n ϱ)
      (Q₂ := MinDegreeAtLeast δ)
      (fun F _ ↦ by simp [perfectMatchingCount_mapEquiv])
      (fun F _ ↦ (minDegreeAtLeast_mapEquiv_iff φ δ F).symm)] at hcond
  have hgtV : 1 - ϱ < uniformCondProb r V m
      (fun H ↦ shamirTargetBound r (Fintype.card V) ϱ < (H.perfectMatchingCount : ℝ))
      (MinDegreeAtLeast δ) := by
    have hcompl := uniformCondProb_compl_of_pos
      (fun H : UniformHypergraph r V ↦
        (H.perfectMatchingCount : ℝ) ≤ shamirTargetBound r (Fintype.card V) ϱ) hprobV
    rw [uniformCondProb_congr (fun _ _ ↦ not_le) (fun _ _ ↦ Iff.rfl)] at hcompl
    linarith
  exact ⟨hprobV, hcondV, hgtV⟩

/-- **Sharpness of `ε < 1` (over-conditioning vanishing obstruction)**: when `1 ≤ r`, `2 ≤ n`,
`1 < ε`, and `ς < (ε - 1) / (ε + 1)`, any edge count `(m : ℝ) ≤ (1 + ς) * (n / r) * log n` and
degree floor `∀ x : Fin n, (1 - ς) * ε * log n ≤ δ x` violate the handshaking bound and force
`uniformProb r (Fin n) m (MinDegreeAtLeast δ) = 0`. -/
theorem uniformProb_minDegreeAtLeast_eq_zero_of_one_lt_eps {r n m : ℕ} {ε ς : ℝ} {δ : Fin n → ℕ}
    (hr : 1 ≤ r) (hn : 2 ≤ n) (hε : 1 < ε) (hς : ς < (ε - 1) / (ε + 1))
    (hm : (m : ℝ) ≤ (1 + ς) * ((n : ℝ) / (r : ℝ)) * Real.log (n : ℝ))
    (hδ : ∀ x : Fin n, (1 - ς) * ε * Real.log (n : ℝ) ≤ (δ x : ℝ)) :
    uniformProb r (Fin n) m (MinDegreeAtLeast δ) = 0 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hgap : 1 + ς < (1 - ς) * ε := by
    have hmul := (lt_div_iff₀ (by linarith : 0 < ε + 1)).mp hς
    nlinarith
  have hrm_le : (r : ℝ) * (m : ℝ) ≤ (1 + ς) * ((n : ℝ) * Real.log (n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hm hr_pos.le
    have hcancel : (r : ℝ) * ((1 + ς) * ((n : ℝ) / (r : ℝ)) * Real.log (n : ℝ)) =
        (1 + ς) * ((n : ℝ) * Real.log (n : ℝ)) := by
      calc (r : ℝ) * ((1 + ς) * ((n : ℝ) / (r : ℝ)) * Real.log (n : ℝ))
          = (1 + ς) * ((r : ℝ) * ((n : ℝ) / (r : ℝ))) * Real.log (n : ℝ) := by ring
        _ = (1 + ς) * ((n : ℝ) * Real.log (n : ℝ)) := by
          rw [mul_div_cancel₀ _ hr_pos.ne']; ring
    rwa [hcancel] at hmul
  have hstrict : (1 + ς) * ((n : ℝ) * Real.log (n : ℝ)) <
      (1 - ς) * ε * ((n : ℝ) * Real.log (n : ℝ)) :=
    mul_lt_mul_of_pos_right hgap (mul_pos hn_pos hlog_pos)
  have hsum_ge : (1 - ς) * ε * ((n : ℝ) * Real.log (n : ℝ)) ≤ (∑ x : Fin n, δ x : ℝ) := by
    have hs := sum_le_sum fun x (_ : x ∈ (univ : Finset (Fin n))) ↦ hδ x
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have hlt_cast : ((r * m : ℕ) : ℝ) < ((∑ x : Fin n, δ x : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sum]; exact (hrm_le.trans_lt hstrict).trans_le hsum_ge
  exact uniformProb_minDegreeAtLeast_eq_zero_of_sum_gt (Nat.cast_lt.mp hlt_cast)

/-- At `r = 1`, for `1 ≤ n` and `Real.log n < Real.exp ϱ`, the Shamir target bound satisfies
`shamirTargetBound 1 n ϱ < 1`. -/
theorem shamirTargetBound_one_lt_one_of_log_lt_exp {n : ℕ} {ϱ : ℝ} (hn : 1 ≤ n)
    (hlog : Real.log (n : ℝ) < Real.exp ϱ) :
    shamirTargetBound 1 n ϱ < 1 := by
  rw [shamirTargetBound_def, Nat.cast_one, sub_self, neg_zero, Real.exp_zero, one_mul, div_one]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hrpow : Real.log (n : ℝ) ^ (n : ℝ) < Real.exp (ϱ * (n : ℝ)) := by
      rw [Real.exp_mul]; exact Real.rpow_lt_rpow hlog_pos.le hlog hn_pos
    calc Real.log (n : ℝ) ^ (n : ℝ) * Real.exp (-ϱ * (n : ℝ))
        < Real.exp (ϱ * (n : ℝ)) * Real.exp (-ϱ * (n : ℝ)) :=
          mul_lt_mul_of_pos_right hrpow (Real.exp_pos _)
      _ = Real.exp (ϱ * (n : ℝ) + -ϱ * (n : ℝ)) := (Real.exp_add _ _).symm
      _ = 1 := by ring_nf; exact Real.exp_zero

/-- **Unconditional `r = 1` Shamir counting base case**: on a nonempty finite vertex type `V` with
`Real.log (Fintype.card V) < Real.exp ϱ`, the conditioned failure probability that
`H.perfectMatchingCount ≤ shamirTargetBound 1 (Fintype.card V) ϱ` in
`mEdgeFinset 1 V (Fintype.card V)` equals `0` for every degree floor `δ : V → ℕ`. -/
theorem uniformCondProb_one_card_shamirTargetBound_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (δ : V → ℕ) {ϱ : ℝ} (hlog : Real.log (Fintype.card V : ℝ) < Real.exp ϱ) :
    uniformCondProb 1 V (Fintype.card V)
      (fun H ↦ (H.perfectMatchingCount : ℝ) ≤ shamirTargetBound 1 (Fintype.card V) ϱ)
      (MinDegreeAtLeast δ) = 0 := by
  classical
  have hlt1 : shamirTargetBound 1 (Fintype.card V) ϱ < 1 :=
    shamirTargetBound_one_lt_one_of_log_lt_exp Fintype.card_pos hlog
  have hnot : ¬ ((1 : ℝ) ≤ shamirTargetBound 1 (Fintype.card V) ϱ) := not_le_of_gt hlt1
  have hnum : uniformProb 1 V (Fintype.card V)
      (fun H ↦ (H.perfectMatchingCount : ℝ) ≤ shamirTargetBound 1 (Fintype.card V) ϱ ∧
        MinDegreeAtLeast δ H) = 0 := by
    simp [uniformProb_eq_div, mEdgeFinset_one_card_eq_singleton_complete, filter_singleton, hnot]
  rw [uniformCondProb_def, hnum, zero_div]

/-- Unconditional `r = 1` corollary: when `0 < ϱ`, `∀ v : V, δ v ≤ 1`, and
`Real.log (Fintype.card V) < Real.exp ϱ` on a nonempty finite vertex type `V`, both positivity of
`MinDegreeAtLeast δ` and the strict Shamir failure bound `< ϱ` hold unconditionally under standard
Lean axioms. -/
theorem uniformCondProb_one_card_shamirTargetBound_lt_rho {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {δ : V → ℕ} {ϱ : ℝ} (hϱ : 0 < ϱ) (hδ : ∀ v : V, δ v ≤ 1)
    (hlog : Real.log (Fintype.card V : ℝ) < Real.exp ϱ) :
    0 < uniformProb 1 V (Fintype.card V) (MinDegreeAtLeast δ) ∧
      uniformCondProb 1 V (Fintype.card V)
        (fun H ↦ (H.perfectMatchingCount : ℝ) ≤ shamirTargetBound 1 (Fintype.card V) ϱ)
        (MinDegreeAtLeast δ) < ϱ := by
  rw [uniformProb_one_card_minDegreeAtLeast_eq_one hδ,
    uniformCondProb_one_card_shamirTargetBound_eq_zero δ hlog]
  exact ⟨zero_lt_one, hϱ⟩

end StandardLeanAxioms

/-! ### 2. Kahn's conditioned Shamir counting `megatheorem` and `@[megatheorem_corollary]` lifts -/

section KahnPillar

/-- **Kahn's Conditioned Shamir Counting Theorem** (J. Kahn, *Hitting times for Shamir's problem*,
*Trans. Amer. Math. Soc.* **375** (2022), no. 1, 627–668): for every uniformity `3 ≤ r`, there
exists `ε₀ > 0` such that for every `ε ∈ (0, ε₀)` and every `ϱ > 0`, there exist `ς > 0` and
`N₀ : ℕ` such that whenever `N₀ ≤ n`, `r ∣ n`, `m ∈ [(1 - ς)(n / r) log n, (1 + ς)(n / r) log n]`,
and `δ x ∈ [(1 - ς) ε log n, (1 + ς) ε log n]` for all `x : Fin n`, the minimum-degree event
`MinDegreeAtLeast δ` has strictly positive probability in `mEdgeFinset r (Fin n) m` and the
conditional probability that `H.perfectMatchingCount ≤ shamirTargetBound r n ϱ` given
`MinDegreeAtLeast δ` is strictly less than `ϱ`. -/
megatheorem exists_conditioned_shamir_count_bound {r : ℕ} (hr : 3 ≤ r) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∀ {ϱ : ℝ}, 0 < ϱ →
        ∃ (ς : ℝ) (N₀ : ℕ), 0 < ς ∧
          ∀ {n m : ℕ} {δ : Fin n → ℕ},
            N₀ ≤ n →
            r ∣ n →
            (1 - ς) * ((n : ℝ) / (r : ℝ)) * Real.log (n : ℝ) ≤ (m : ℝ) →
            (m : ℝ) ≤ (1 + ς) * ((n : ℝ) / (r : ℝ)) * Real.log (n : ℝ) →
            (∀ x : Fin n, (1 - ς) * ε * Real.log (n : ℝ) ≤ (δ x : ℝ) ∧
              (δ x : ℝ) ≤ (1 + ς) * ε * Real.log (n : ℝ)) →
            0 < uniformProb r (Fin n) m (MinDegreeAtLeast δ) ∧
              uniformCondProb r (Fin n) m
                (fun H ↦ (H.perfectMatchingCount : ℝ) ≤ shamirTargetBound r n ϱ)
                (MinDegreeAtLeast δ) < ϱ

/-- **Universe-polymorphic finite vertex-type lift of Kahn's conditioned Shamir theorem**: for
every `3 ≤ r`, the threshold `ε₀ > 0` and window parameters `ς > 0, N₀ : ℕ` apply uniformly to
every finite vertex type `V : Type u` with `N₀ ≤ Fintype.card V` and `r ∣ Fintype.card V`,
yielding positivity of `MinDegreeAtLeast δ`, the conditioned upper-tail failure bound `< ϱ`, and
the complementary lower-tail bound `> 1 - ϱ`. -/
@[megatheorem_corollary]
theorem exists_conditioned_shamir_count_bound_fintype.{u} {r : ℕ} (hr : 3 ≤ r) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∀ {ϱ : ℝ}, 0 < ϱ →
        ∃ (ς : ℝ) (N₀ : ℕ), 0 < ς ∧
          ∀ {V : Type u} [Fintype V] [DecidableEq V] {m : ℕ} {δ : V → ℕ},
            N₀ ≤ Fintype.card V →
            r ∣ Fintype.card V →
            (1 - ς) * ((Fintype.card V : ℝ) / (r : ℝ)) * Real.log (Fintype.card V : ℝ) ≤
              (m : ℝ) →
            (m : ℝ) ≤
              (1 + ς) * ((Fintype.card V : ℝ) / (r : ℝ)) * Real.log (Fintype.card V : ℝ) →
            (∀ v : V, (1 - ς) * ε * Real.log (Fintype.card V : ℝ) ≤ (δ v : ℝ) ∧
              (δ v : ℝ) ≤ (1 + ς) * ε * Real.log (Fintype.card V : ℝ)) →
            0 < uniformProb r V m (MinDegreeAtLeast δ) ∧
              uniformCondProb r V m
                (fun H ↦ (H.perfectMatchingCount : ℝ) ≤ shamirTargetBound r (Fintype.card V) ϱ)
                (MinDegreeAtLeast δ) < ϱ ∧
              1 - ϱ < uniformCondProb r V m
                (fun H ↦ shamirTargetBound r (Fintype.card V) ϱ < (H.perfectMatchingCount : ℝ))
                (MinDegreeAtLeast δ) := by
  obtain ⟨ε₀, hε₀, hKahn⟩ := exists_conditioned_shamir_count_bound hr
  refine ⟨ε₀, hε₀, fun {ε} hε0 hε1 {ϱ} hϱ ↦ ?_⟩
  obtain ⟨ς, N₀, hς, hspec⟩ := hKahn hε0 hε1 hϱ
  refine ⟨ς, N₀, hς, fun {V} _ _ {m δ} hN hdvd hmlo hmhi hδ ↦ ?_⟩
  let φ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  obtain ⟨hprob, hcond⟩ := hspec hN hdvd hmlo hmhi (fun x ↦ hδ (φ x))
  exact conditioned_shamir_bound_of_equiv φ hprob hcond

/-- **Finite vertex-slice specialization of Kahn's conditioned Shamir theorem**: for every `3 ≤ r`,
the parameters `ε₀ > 0` and `ς > 0, N₀ : ℕ` apply uniformly to every finite vertex slice
`W : Finset U` inside any ambient vertex type `U : Type u` with `N₀ ≤ #W` and `r ∣ #W`. -/
@[megatheorem_corollary]
theorem exists_conditioned_shamir_count_bound_slice.{u} {r : ℕ} (hr : 3 ≤ r) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∀ {ϱ : ℝ}, 0 < ϱ →
        ∃ (ς : ℝ) (N₀ : ℕ), 0 < ς ∧
          ∀ {U : Type u} [DecidableEq U] (W : Finset U) {m : ℕ} {δ : ↥W → ℕ},
            N₀ ≤ #W →
            r ∣ #W →
            (1 - ς) * ((#W : ℝ) / (r : ℝ)) * Real.log (#W : ℝ) ≤ (m : ℝ) →
            (m : ℝ) ≤ (1 + ς) * ((#W : ℝ) / (r : ℝ)) * Real.log (#W : ℝ) →
            (∀ w : ↥W, (1 - ς) * ε * Real.log (#W : ℝ) ≤ (δ w : ℝ) ∧
              (δ w : ℝ) ≤ (1 + ς) * ε * Real.log (#W : ℝ)) →
            0 < uniformProb r ↥W m (MinDegreeAtLeast δ) ∧
              uniformCondProb r ↥W m
                (fun H ↦ (H.perfectMatchingCount : ℝ) ≤ shamirTargetBound r #W ϱ)
                (MinDegreeAtLeast δ) < ϱ ∧
              1 - ϱ < uniformCondProb r ↥W m
                (fun H ↦ shamirTargetBound r #W ϱ < (H.perfectMatchingCount : ℝ))
                (MinDegreeAtLeast δ) := by
  obtain ⟨ε₀, hε₀, hfintype⟩ := exists_conditioned_shamir_count_bound_fintype.{u} hr
  refine ⟨ε₀, hε₀, fun {ε} hε0 hε1 {ϱ} hϱ ↦ ?_⟩
  obtain ⟨ς, N₀, hς, hspec⟩ := hfintype hε0 hε1 hϱ
  refine ⟨ς, N₀, hς, fun {U} _ W {m δ} hN hdvd hmlo hmhi hδ ↦ ?_⟩
  simpa only [Fintype.card_coe] using hspec (V := ↥W)
    (by simpa only [Fintype.card_coe] using hN)
    (by simpa only [Fintype.card_coe] using hdvd)
    (by simpa only [Fintype.card_coe] using hmlo)
    (by simpa only [Fintype.card_coe] using hmhi)
    (fun w ↦ by simpa only [Fintype.card_coe] using hδ w)

/-- **Conditioned existence of perfect matchings on finite vertex types**: under the hypotheses of
`exists_conditioned_shamir_count_bound_fintype`, a random `H ∈ mEdgeFinset r V m` conditioned on
`MinDegreeAtLeast δ` admits a perfect matching with conditional probability strictly exceeding
`1 - ϱ`. -/
@[megatheorem_corollary]
theorem exists_conditioned_isPerfectMatching_prob_gt.{u} {r : ℕ} (hr : 3 ≤ r) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∀ {ϱ : ℝ}, 0 < ϱ →
        ∃ (ς : ℝ) (N₀ : ℕ), 0 < ς ∧
          ∀ {V : Type u} [Fintype V] [DecidableEq V] {m : ℕ} {δ : V → ℕ},
            N₀ ≤ Fintype.card V →
            r ∣ Fintype.card V →
            (1 - ς) * ((Fintype.card V : ℝ) / (r : ℝ)) * Real.log (Fintype.card V : ℝ) ≤
              (m : ℝ) →
            (m : ℝ) ≤
              (1 + ς) * ((Fintype.card V : ℝ) / (r : ℝ)) * Real.log (Fintype.card V : ℝ) →
            (∀ v : V, (1 - ς) * ε * Real.log (Fintype.card V : ℝ) ≤ (δ v : ℝ) ∧
              (δ v : ℝ) ≤ (1 + ς) * ε * Real.log (Fintype.card V : ℝ)) →
            0 < uniformProb r V m (MinDegreeAtLeast δ) ∧
              1 - ϱ < uniformCondProb r V m (fun H ↦ ∃ M, H.IsPerfectMatching M)
                (MinDegreeAtLeast δ) := by
  obtain ⟨ε₀, hε₀, hfintype⟩ := exists_conditioned_shamir_count_bound_fintype.{u} hr
  refine ⟨ε₀, hε₀, fun {ε} hε0 hε1 {ϱ} hϱ ↦ ?_⟩
  obtain ⟨ς, N₀, hς, hspec⟩ := hfintype hε0 hε1 hϱ
  refine ⟨ς, N₀, hς, fun {V} _ _ {m δ} hN hdvd hmlo hmhi hδ ↦ ?_⟩
  obtain ⟨hprob, _, hgt⟩ := hspec hN hdvd hmlo hmhi hδ
  refine ⟨hprob, hgt.trans_le (uniformCondProb_mono_left fun H _ hB ↦ ?_)⟩
  have hpos_cast : (0 : ℝ) < (H.perfectMatchingCount : ℝ) :=
    (shamirTargetBound_nonneg r (Fintype.card V) ϱ).trans_lt hB
  exact perfectMatchingCount_pos_iff.mp (Nat.cast_pos.mp hpos_cast)

/-- **Conditioned existence of perfect matchings on finite vertex slices**: specialization of
`exists_conditioned_isPerfectMatching_prob_gt` to any finite vertex slice `W : Finset U` inside an
ambient vertex type `U : Type u`. -/
@[megatheorem_corollary]
theorem exists_conditioned_isPerfectMatching_prob_gt_slice.{u} {r : ℕ} (hr : 3 ≤ r) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∀ {ϱ : ℝ}, 0 < ϱ →
        ∃ (ς : ℝ) (N₀ : ℕ), 0 < ς ∧
          ∀ {U : Type u} [DecidableEq U] (W : Finset U) {m : ℕ} {δ : ↥W → ℕ},
            N₀ ≤ #W →
            r ∣ #W →
            (1 - ς) * ((#W : ℝ) / (r : ℝ)) * Real.log (#W : ℝ) ≤ (m : ℝ) →
            (m : ℝ) ≤ (1 + ς) * ((#W : ℝ) / (r : ℝ)) * Real.log (#W : ℝ) →
            (∀ w : ↥W, (1 - ς) * ε * Real.log (#W : ℝ) ≤ (δ w : ℝ) ∧
              (δ w : ℝ) ≤ (1 + ς) * ε * Real.log (#W : ℝ)) →
            0 < uniformProb r ↥W m (MinDegreeAtLeast δ) ∧
              1 - ϱ < uniformCondProb r ↥W m (fun H ↦ ∃ M, H.IsPerfectMatching M)
                (MinDegreeAtLeast δ) := by
  obtain ⟨ε₀, hε₀, hfintype⟩ := exists_conditioned_isPerfectMatching_prob_gt.{u} hr
  refine ⟨ε₀, hε₀, fun {ε} hε0 hε1 {ϱ} hϱ ↦ ?_⟩
  obtain ⟨ς, N₀, hς, hspec⟩ := hfintype hε0 hε1 hϱ
  refine ⟨ς, N₀, hς, fun {U} _ W {m δ} hN hdvd hmlo hmhi hδ ↦ ?_⟩
  exact hspec (V := ↥W)
    (by simpa only [Fintype.card_coe] using hN)
    (by simpa only [Fintype.card_coe] using hdvd)
    (by simpa only [Fintype.card_coe] using hmlo)
    (by simpa only [Fintype.card_coe] using hmhi)
    (fun w ↦ by simpa only [Fintype.card_coe] using hδ w)

end KahnPillar

end PaperLib.UniformHypergraph
