module

public import PaperLib.InformationTheory.ListDecodableDeletionCode.RookMatrices
public import PaperLib.InformationTheory.ListDecodableDeletionCode.SquarePercolation

/-!
# Bernoulli-to-Rook Coupling and Permutation LIS `2 √t` Asymptotics

This module evaluates the asymptotic mean `(2 + o(1)) * √t` of longest increasing subsequences of
uniform random permutations (`TauCeti.rookLcsMean`) by coupling sparse planar Bernoulli grids
`Ber(p)^⊗(N × N)` at `p = λ / N ^ 2` with the rook slices `rookFinset N N s`:

1. **Subset marginals, count variance, and non-rook collision bounds**: proves exact `p ^ S.card`
   subset-occupation marginals for `bernoulliGridWeight p`, bounds `Var(boolGridCount) ≤ R * C * p`,
   and bounds both `ℙ(¬ IsRookGrid η)` and `𝔼[boolGridCount η · 1_{¬ IsRookGrid η}]`.
2. **Universal `6 * √t` bound (`TauCeti.rookLcsMean_le_six_sqrt`)**: establishes
   `rookLcsMean t ≤ 6 * √t` for every `t : ℕ`.
3. **Sharp `(2 ± ε) * √t` asymptotic sandwich (`TauCeti.rookLcsMean_sandwich`)**: combines
   `bernoulliGrid_expected_le`, `bernoulliGrid_expected_square_ge`, and `rookLcsMean_mono` to prove
   `(2 - ε) * √t ≤ rookLcsMean t ≤ (2 + ε) * √t` for all sufficiently large `t`.

## Main declarations

- `TauCeti.rookLcsMean_le_six_sqrt`
- `TauCeti.rookLcsMean_sandwich`
-/

@[expose] public section

open Finset Function Set

namespace TauCeti

section BernoulliRookEvaluation

private lemma bernoulliGridWeight_perm_invariant {R C : ℕ} (p : ℝ)
    (σ : Equiv.Perm (Fin R)) (τ : Equiv.Perm (Fin C)) (η : Fin R → Fin C → Bool) :
    bernoulliGridWeight p (fun r c ↦ η (σ r) (τ c)) = bernoulliGridWeight p η := by
  rw [bernoulliGridWeight_def, bernoulliGridWeight_def]
  have hrow : ∀ r : Fin R,
      bernoulliVecWeight p (fun c ↦ η (σ r) (τ c)) = bernoulliVecWeight p (η (σ r)) := by
    intro r; rw [bernoulliVecWeight_def, bernoulliVecWeight_def]
    exact Equiv.prod_comp τ (fun c ↦ if η (σ r) c then p else 1 - p)
  simp_rw [hrow]
  exact Equiv.prod_comp σ (fun r ↦ bernoulliVecWeight p (η r))

private lemma sum_bernoulliGridWeight_subset_true {R C : ℕ} (p : ℝ)
    (S : Finset (Fin R × Fin C)) :
    (∑ η : Fin R → Fin C → Bool,
      bernoulliGridWeight p η * ∏ q ∈ S, (if η q.1 q.2 then (1 : ℝ) else 0)) = p ^ S.card := by
  let e : (Fin R × Fin C → Bool) ≃ (Fin R → Fin C → Bool) := Equiv.curry (Fin R) (Fin C) Bool
  rw [← Equiv.sum_comp e]
  have hterm : ∀ g : Fin R × Fin C → Bool,
      bernoulliGridWeight p (e g) * (∏ q ∈ S, if (e g) q.1 q.2 then (1 : ℝ) else 0) =
        ∏ q : Fin R × Fin C,
          if q ∈ S then (if g q then p else 0) else (if g q then p else 1 - p) := by
    intro g
    have hbg : bernoulliGridWeight p (e g) =
        ∏ q : Fin R × Fin C, if g q then p else 1 - p := by
      rw [bernoulliGridWeight_def]
      simp_rw [bernoulliVecWeight_def]
      rw [Fintype.prod_prod_type]
      rfl
    rw [hbg]
    have hS : (∏ q ∈ S, if (e g) q.1 q.2 then (1 : ℝ) else 0) =
        ∏ q : Fin R × Fin C, if q ∈ S then (if g q then (1 : ℝ) else 0) else 1 := by
      rw [← Finset.prod_filter]
      have hsub : Finset.univ.filter (· ∈ S) = S := by ext q; simp
      rw [hsub]; rfl
    rw [hS, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    cases g q <;> by_cases hq : q ∈ S <;> simp [hq]
  simp_rw [hterm]
  let f (q : Fin R × Fin C) (b : Bool) : ℝ :=
    if q ∈ S then (if b then p else 0) else (if b then p else 1 - p)
  change (∑ g : Fin R × Fin C → Bool, ∏ q : Fin R × Fin C, f q (g q)) = p ^ S.card
  rw [← Fintype.prod_sum]
  have hfac : ∀ q : Fin R × Fin C, (∑ b : Bool, f q b) = if q ∈ S then p else 1 := by
    intro q
    rw [Fintype.sum_bool]
    dsimp [f]
    by_cases hq : q ∈ S <;> simp [hq]
  simp_rw [hfac]
  rw [← Finset.prod_filter]
  have hsub : Finset.univ.filter (· ∈ S) = S := by ext q; simp
  rw [hsub, Finset.prod_const]

private lemma bernoulliGrid_pair_prob {N : ℕ} (p : ℝ) {q₁ q₂ : Fin N × Fin N} (hne : q₁ ≠ q₂) :
    (∑ η : Fin N → Fin N → Bool,
      bernoulliGridWeight p η *
        if η q₁.1 q₁.2 = true ∧ η q₂.1 q₂.2 = true then (1 : ℝ) else 0) = p ^ 2 := by
  have h := sum_bernoulliGridWeight_subset_true p ({q₁, q₂} : Finset (Fin N × Fin N))
  rw [Finset.card_pair hne] at h
  simp_rw [Finset.prod_pair hne] at h
  rw [← h]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  cases η q₁.1 q₁.2 <;> cases η q₂.1 q₂.2 <;> simp

private lemma bernoulliGrid_triple_prob {N : ℕ} (p : ℝ) {q₁ q₂ q₃ : Fin N × Fin N}
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    (∑ η : Fin N → Fin N → Bool,
      bernoulliGridWeight p η *
        if η q₁.1 q₁.2 = true ∧ η q₂.1 q₂.2 = true ∧ η q₃.1 q₃.2 = true
          then (1 : ℝ) else 0) = p ^ 3 := by
  have hnot1 : q₁ ∉ ({q₂, q₃} : Finset (Fin N × Fin N)) := by simp [h12, h13]
  have h := sum_bernoulliGridWeight_subset_true p ({q₁, q₂, q₃} : Finset (Fin N × Fin N))
  rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair h23] at h
  simp_rw [Finset.prod_insert hnot1, Finset.prod_pair h23] at h
  rw [← h]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  cases η q₁.1 q₁.2 <;> cases η q₂.1 q₂.2 <;> cases η q₃.1 q₃.2 <;> simp

private lemma bernoulliGrid_count_mean_var (R C : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η * (boolGridCount η : ℝ)) =
        (R : ℝ) * (C : ℝ) * p ∧
      (∑ η : Fin R → Fin C → Bool,
        bernoulliGridWeight p η * ((boolGridCount η : ℝ) - (R : ℝ) * (C : ℝ) * p) ^ 2) ≤
        (R : ℝ) * (C : ℝ) * p := by
  have hcnt : ∀ η : Fin R → Fin C → Bool,
      (boolGridCount η : ℝ) =
        ∑ q : Fin R × Fin C, if η q.1 q.2 then (1 : ℝ) else 0 := by
    intro η
    rw [boolGridCount_def, Fintype.sum_prod_type]
    simp_rw [boolVecCount_def]
    push_cast; rfl
  have hmean : (∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η * (boolGridCount η : ℝ)) =
      (R : ℝ) * (C : ℝ) * p := by
    simp_rw [hcnt, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ q : Fin R × Fin C,
        (∑ η : Fin R → Fin C → Bool,
          bernoulliGridWeight p η * if η q.1 q.2 then (1 : ℝ) else 0) = p := by
      intro q
      simpa using sum_bernoulliGridWeight_subset_true p {q}
    simp_rw [h1]
    simp [mul_assoc]
  refine ⟨hmean, ?_⟩
  set μ : ℝ := (R : ℝ) * (C : ℝ) * p
  have hsq : (∑ η : Fin R → Fin C → Bool,
        bernoulliGridWeight p η * (boolGridCount η : ℝ) ^ 2) =
      μ + ∑ q₁ : Fin R × Fin C, ∑ q₂ ∈ Finset.univ.erase q₁, p ^ 2 := by
    have hexp : ∀ η : Fin R → Fin C → Bool,
        bernoulliGridWeight p η * (boolGridCount η : ℝ) ^ 2 =
          ∑ q₁ : Fin R × Fin C, ∑ q₂ : Fin R × Fin C,
            bernoulliGridWeight p η *
              ((if η q₁.1 q₁.2 then (1 : ℝ) else 0) * (if η q₂.1 q₂.2 then 1 else 0)) := by
      intro η
      rw [sq, hcnt η, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hdiag_split : ∀ q₁ : Fin R × Fin C,
        (∑ η : Fin R → Fin C → Bool, ∑ q₂ : Fin R × Fin C,
          bernoulliGridWeight p η *
            ((if η q₁.1 q₁.2 then (1 : ℝ) else 0) * (if η q₂.1 q₂.2 then 1 else 0))) =
        p + ∑ q₂ ∈ Finset.univ.erase q₁, p ^ 2 := by
      intro q₁
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₁)]
      congr 1
      · have hq1 : ∀ η : Fin R → Fin C → Bool,
            ((if η q₁.1 q₁.2 then (1 : ℝ) else 0) * (if η q₁.1 q₁.2 then 1 else 0)) =
              if η q₁.1 q₁.2 then 1 else 0 := fun η ↦ by cases η q₁.1 q₁.2 <;> simp
        simp_rw [hq1]
        simpa using sum_bernoulliGridWeight_subset_true p {q₁}
      · refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
        have hne : q₁ ≠ q₂ := (Finset.mem_erase.mp hq₂).1.symm
        have hpair := sum_bernoulliGridWeight_subset_true p ({q₁, q₂} : Finset (Fin R × Fin C))
        rw [Finset.card_pair hne] at hpair
        simp_rw [Finset.prod_pair hne] at hpair
        exact hpair
    simp_rw [hdiag_split, Finset.sum_add_distrib]
    congr 1
    simp [μ, mul_assoc]
  have hoff_le : (∑ q₁ : Fin R × Fin C, ∑ q₂ ∈ Finset.univ.erase q₁, p ^ 2) ≤ μ ^ 2 := by
    have hinner : ∀ q₁ : Fin R × Fin C,
        (∑ q₂ ∈ Finset.univ.erase q₁, p ^ 2) ≤ ∑ q₂ : Fin R × Fin C, p ^ 2 :=
      fun q₁ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ ↦ sq_nonneg p)
    refine (Finset.sum_le_sum fun q₁ _ ↦ hinner q₁).trans_eq ?_
    simp [μ]; ring
  have hvar_eq : (∑ η : Fin R → Fin C → Bool,
        bernoulliGridWeight p η * ((boolGridCount η : ℝ) - μ) ^ 2) =
      (∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η * (boolGridCount η : ℝ) ^ 2) -
        2 * μ * (∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η * (boolGridCount η : ℝ)) +
        μ ^ 2 * ∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun η _ ↦ by ring
  have _ := hp0; have _ := hp1
  rw [hvar_eq, hsq, hmean, sum_bernoulliGridWeight]
  linarith

private lemma bernoulliGrid_nonRook_prob_le (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ η : Fin N → Fin N → Bool,
      bernoulliGridWeight p η * if ¬ IsRookGrid η then (1 : ℝ) else 0) ≤
      2 * (N : ℝ) ^ 3 * p ^ 2 := by
  have hpt : ∀ η : Fin N → Fin N → Bool,
      (if ¬ IsRookGrid η then (1 : ℝ) else 0) ≤
        (∑ r : Fin N, ∑ c₁ : Fin N, ∑ c₂ ∈ Finset.univ.erase c₁,
          if η r c₁ = true ∧ η r c₂ = true then (1 : ℝ) else 0) +
        (∑ c : Fin N, ∑ r₁ : Fin N, ∑ r₂ ∈ Finset.univ.erase r₁,
          if η r₁ c = true ∧ η r₂ c = true then (1 : ℝ) else 0) := by
    intro η
    have hnn1 : (0 : ℝ) ≤ ∑ r : Fin N, ∑ c₁ : Fin N, ∑ c₂ ∈ Finset.univ.erase c₁,
        if η r c₁ = true ∧ η r c₂ = true then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hnn2 : (0 : ℝ) ≤ ∑ c : Fin N, ∑ r₁ : Fin N, ∑ r₂ ∈ Finset.univ.erase r₁,
        if η r₁ c = true ∧ η r₂ c = true then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    by_cases hR : IsRookGrid η
    · simp only [hR, not_true_eq_false, ↓reduceIte]; linarith
    · simp only [hR, not_false_eq_true, ↓reduceIte]
      rw [isRookGrid_def, not_and_or] at hR
      rcases hR with hrow | hcol
      · push Not at hrow
        rcases hrow with ⟨r, c₁, c₂, h1, h2, hne⟩
        have hge1 : (1 : ℝ) ≤ ∑ r' : Fin N, ∑ c₁' : Fin N, ∑ c₂' ∈ Finset.univ.erase c₁',
            if η r' c₁' = true ∧ η r' c₂' = true then (1 : ℝ) else 0 := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ r))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            by split_ifs <;> norm_num) (Finset.mem_univ c₁))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₂⟩))
          simp [h1, h2]
        linarith
      · push Not at hcol
        rcases hcol with ⟨r₁, r₂, c, h1, h2, hne⟩
        have hge2 : (1 : ℝ) ≤ ∑ c' : Fin N, ∑ r₁' : Fin N, ∑ r₂' ∈ Finset.univ.erase r₁',
            if η r₁' c' = true ∧ η r₂' c' = true then (1 : ℝ) else 0 := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ c))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            by split_ifs <;> norm_num) (Finset.mem_univ r₁))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩))
          simp [h1, h2]
        linarith
  refine (Finset.sum_le_sum fun η _ ↦ mul_le_mul_of_nonneg_left (hpt η)
    (bernoulliGridWeight_nonneg hp0 hp1 η)).trans ?_
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hs1 : (∑ η : Fin N → Fin N → Bool, bernoulliGridWeight p η *
        ∑ r : Fin N, ∑ c₁ : Fin N, ∑ c₂ ∈ Finset.univ.erase c₁,
          if η r c₁ = true ∧ η r c₂ = true then (1 : ℝ) else 0) ≤ (N : ℝ) ^ 3 * p ^ 2 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul Finset.univ _ ((N : ℝ) ^ 2 * p ^ 2) fun r _ ↦ ?_).trans_eq
      (by simp; ring)
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul Finset.univ _ ((N : ℝ) * p ^ 2) fun c₁ _ ↦ ?_).trans_eq
      (by simp; ring)
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (p ^ 2) fun c₂ hc₂ ↦ ?_).trans ?_
    · exact (bernoulliGrid_pair_prob p
        (fun h ↦ (Finset.mem_erase.mp hc₂).1 (Prod.mk.inj h).2.symm)).le
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)) (sq_nonneg p)
  have hs2 : (∑ η : Fin N → Fin N → Bool, bernoulliGridWeight p η *
        ∑ c : Fin N, ∑ r₁ : Fin N, ∑ r₂ ∈ Finset.univ.erase r₁,
          if η r₁ c = true ∧ η r₂ c = true then (1 : ℝ) else 0) ≤ (N : ℝ) ^ 3 * p ^ 2 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul Finset.univ _ ((N : ℝ) ^ 2 * p ^ 2) fun c _ ↦ ?_).trans_eq
      (by simp; ring)
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul Finset.univ _ ((N : ℝ) * p ^ 2) fun r₁ _ ↦ ?_).trans_eq
      (by simp; ring)
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (p ^ 2) fun r₂ hr₂ ↦ ?_).trans ?_
    · exact (bernoulliGrid_pair_prob p
        (fun h ↦ (Finset.mem_erase.mp hr₂).1 (Prod.mk.inj h).1.symm)).le
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)) (sq_nonneg p)
  linarith

private lemma nonRook_cell_pointwise {N : ℕ} (i j : Fin N) (η : Fin N → Fin N → Bool) :
    (if η i j = true ∧ ¬ IsRookGrid η then (1 : ℝ) else 0) ≤
      (∑ c' ∈ Finset.univ.erase j, if η i j = true ∧ η i c' = true then (1 : ℝ) else 0) +
      (∑ r' ∈ Finset.univ.erase i, if η i j = true ∧ η r' j = true then (1 : ℝ) else 0) +
      (∑ r ∈ Finset.univ.erase i, ∑ c₁ : Fin N, ∑ c₂ ∈ Finset.univ.erase c₁,
        if η i j = true ∧ η r c₁ = true ∧ η r c₂ = true then (1 : ℝ) else 0) +
      (∑ c ∈ Finset.univ.erase j, ∑ r₁ : Fin N, ∑ r₂ ∈ Finset.univ.erase r₁,
        if η i j = true ∧ η r₁ c = true ∧ η r₂ c = true then (1 : ℝ) else 0) := by
  have hnn_a : (0 : ℝ) ≤ ∑ c' ∈ Finset.univ.erase j,
      if η i j = true ∧ η i c' = true then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hnn_b : (0 : ℝ) ≤ ∑ r' ∈ Finset.univ.erase i,
      if η i j = true ∧ η r' j = true then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hnn_c : (0 : ℝ) ≤ ∑ r ∈ Finset.univ.erase i, ∑ c₁ : Fin N,
      ∑ c₂ ∈ Finset.univ.erase c₁,
        if η i j = true ∧ η r c₁ = true ∧ η r c₂ = true then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hnn_d : (0 : ℝ) ≤ ∑ c ∈ Finset.univ.erase j, ∑ r₁ : Fin N,
      ∑ r₂ ∈ Finset.univ.erase r₁,
        if η i j = true ∧ η r₁ c = true ∧ η r₂ c = true then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  by_cases hij : η i j = true ∧ ¬ IsRookGrid η
  · have hite : (if η i j = true ∧ ¬ IsRookGrid η then (1 : ℝ) else 0) = 1 := by simp [hij]
    rw [hite]
    rcases hij with ⟨hij_t, hR⟩
    rw [isRookGrid_def, not_and_or] at hR
    rcases hR with hrow | hcol
    · push Not at hrow
      rcases hrow with ⟨r, c₁, c₂, h1, h2, hne⟩
      by_cases hri : r = i
      · subst hri
        have hex_c : ∃ c' ≠ j, η r c' = true := by
          by_cases hcj : c₁ = j
          · exact ⟨c₂, fun h ↦ hne (hcj.trans h.symm), h2⟩
          · exact ⟨c₁, hcj, h1⟩
        rcases hex_c with ⟨c', hc', hrc'⟩
        have hge : (1 : ℝ) ≤ ∑ x ∈ Finset.univ.erase j,
            if η r j = true ∧ η r x = true then (1 : ℝ) else 0 :=
          le_trans (by simp [hij_t, hrc'])
            (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> norm_num)
              (Finset.mem_erase.mpr ⟨hc', Finset.mem_univ c'⟩))
        linarith
      · have hge : (1 : ℝ) ≤ ∑ r' ∈ Finset.univ.erase i, ∑ c₁' : Fin N,
            ∑ c₂' ∈ Finset.univ.erase c₁',
              if η i j = true ∧ η r' c₁' = true ∧ η r' c₂' = true then (1 : ℝ) else 0 := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            by split_ifs <;> norm_num) (Finset.mem_univ c₁))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₂⟩))
          simp [hij_t, h1, h2]
        linarith
    · push Not at hcol
      rcases hcol with ⟨r₁, r₂, c, h1, h2, hne⟩
      by_cases hcj : c = j
      · subst hcj
        have hex_r : ∃ r' ≠ i, η r' c = true := by
          by_cases hri : r₁ = i
          · exact ⟨r₂, fun h ↦ hne (hri.trans h.symm), h2⟩
          · exact ⟨r₁, hri, h1⟩
        rcases hex_r with ⟨r', hr', hr'c⟩
        have hge : (1 : ℝ) ≤ ∑ x ∈ Finset.univ.erase i,
            if η i c = true ∧ η x c = true then (1 : ℝ) else 0 :=
          le_trans (by simp [hij_t, hr'c])
            (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> norm_num)
              (Finset.mem_erase.mpr ⟨hr', Finset.mem_univ r'⟩))
        linarith
      · have hge : (1 : ℝ) ≤ ∑ c' ∈ Finset.univ.erase j, ∑ r₁' : Fin N,
            ∑ r₂' ∈ Finset.univ.erase r₁',
              if η i j = true ∧ η r₁' c' = true ∧ η r₂' c' = true then (1 : ℝ) else 0 := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hcj, Finset.mem_univ c⟩))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            by split_ifs <;> norm_num) (Finset.mem_univ r₁))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩))
          simp [hij_t, h1, h2]
        linarith
  · simp only [hij, ↓reduceIte]; linarith

private lemma bernoulliGrid_nonRook_count_le (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ η : Fin N → Fin N → Bool,
      bernoulliGridWeight p η *
        if ¬ IsRookGrid η then (boolGridCount η : ℝ) else 0) ≤
      2 * (N : ℝ) ^ 3 * p ^ 2 + 2 * (N : ℝ) ^ 5 * p ^ 3 := by
  have hcell : ∀ (i j : Fin N),
      (∑ η : Fin N → Fin N → Bool, bernoulliGridWeight p η *
        if η i j = true ∧ ¬ IsRookGrid η then (1 : ℝ) else 0) ≤
        2 * (N : ℝ) * p ^ 2 + 2 * (N : ℝ) ^ 3 * p ^ 3 := by
    intro i j
    refine (Finset.sum_le_sum fun η _ ↦ mul_le_mul_of_nonneg_left (nonRook_cell_pointwise i j η)
      (bernoulliGridWeight_nonneg hp0 hp1 η)).trans ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    have ha : (∑ η : Fin N → Fin N → Bool, bernoulliGridWeight p η *
          ∑ c' ∈ Finset.univ.erase j, if η i j = true ∧ η i c' = true then (1 : ℝ) else 0) ≤
        (N : ℝ) * p ^ 2 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul _ _ (p ^ 2) fun c' hc' ↦ ?_).trans ?_
      · exact (bernoulliGrid_pair_prob p
          (fun h ↦ (Finset.mem_erase.mp hc').1 (Prod.mk.inj h).2.symm)).le
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)) (sq_nonneg p)
    have hb : (∑ η : Fin N → Fin N → Bool, bernoulliGridWeight p η *
          ∑ r' ∈ Finset.univ.erase i, if η i j = true ∧ η r' j = true then (1 : ℝ) else 0) ≤
        (N : ℝ) * p ^ 2 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul _ _ (p ^ 2) fun r' hr' ↦ ?_).trans ?_
      · exact (bernoulliGrid_pair_prob p
          (fun h ↦ (Finset.mem_erase.mp hr').1 (Prod.mk.inj h).1.symm)).le
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)) (sq_nonneg p)
    have hc : (∑ η : Fin N → Fin N → Bool, bernoulliGridWeight p η *
          ∑ r ∈ Finset.univ.erase i, ∑ c₁ : Fin N, ∑ c₂ ∈ Finset.univ.erase c₁,
            if η i j = true ∧ η r c₁ = true ∧ η r c₂ = true then (1 : ℝ) else 0) ≤
        (N : ℝ) ^ 3 * p ^ 3 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul _ _ ((N : ℝ) ^ 2 * p ^ 3) fun r hr ↦ ?_).trans ?_
      · rw [Finset.sum_comm]
        refine (Finset.sum_le_card_nsmul Finset.univ _ ((N : ℝ) * p ^ 3) fun c₁ _ ↦ ?_).trans_eq
          (by simp; ring)
        rw [Finset.sum_comm]
        refine (Finset.sum_le_card_nsmul _ _ (p ^ 3) fun c₂ hc₂ ↦ ?_).trans ?_
        · exact (bernoulliGrid_triple_prob p
            (fun h ↦ (Finset.mem_erase.mp hr).1 (Prod.mk.inj h).1.symm)
            (fun h ↦ (Finset.mem_erase.mp hr).1 (Prod.mk.inj h).1.symm)
            (fun h ↦ (Finset.mem_erase.mp hc₂).1 (Prod.mk.inj h).2.symm)).le
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
            (by positivity)
      · rw [nsmul_eq_mul]
        have hcN : (((Finset.univ.erase i).card : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
        exact (mul_le_mul_of_nonneg_right hcN (by positivity)).trans_eq (by ring)
    have hd : (∑ η : Fin N → Fin N → Bool, bernoulliGridWeight p η *
          ∑ c ∈ Finset.univ.erase j, ∑ r₁ : Fin N, ∑ r₂ ∈ Finset.univ.erase r₁,
            if η i j = true ∧ η r₁ c = true ∧ η r₂ c = true then (1 : ℝ) else 0) ≤
        (N : ℝ) ^ 3 * p ^ 3 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul _ _ ((N : ℝ) ^ 2 * p ^ 3) fun c hc' ↦ ?_).trans ?_
      · rw [Finset.sum_comm]
        refine (Finset.sum_le_card_nsmul Finset.univ _ ((N : ℝ) * p ^ 3) fun r₁ _ ↦ ?_).trans_eq
          (by simp; ring)
        rw [Finset.sum_comm]
        refine (Finset.sum_le_card_nsmul _ _ (p ^ 3) fun r₂ hr₂ ↦ ?_).trans ?_
        · exact (bernoulliGrid_triple_prob p
            (fun h ↦ (Finset.mem_erase.mp hc').1 (Prod.mk.inj h).2.symm)
            (fun h ↦ (Finset.mem_erase.mp hc').1 (Prod.mk.inj h).2.symm)
            (fun h ↦ (Finset.mem_erase.mp hr₂).1 (Prod.mk.inj h).1.symm)).le
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
            (by positivity)
      · rw [nsmul_eq_mul]
        have hcN : (((Finset.univ.erase j).card : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
        exact (mul_le_mul_of_nonneg_right hcN (by positivity)).trans_eq (by ring)
    linarith
  have hdecomp : (∑ η : Fin N → Fin N → Bool, bernoulliGridWeight p η *
        if ¬ IsRookGrid η then (boolGridCount η : ℝ) else 0) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ η : Fin N → Fin N → Bool,
        bernoulliGridWeight p η * if η i j = true ∧ ¬ IsRookGrid η then (1 : ℝ) else 0 := by
    have h1 : ∀ η : Fin N → Fin N → Bool,
        bernoulliGridWeight p η * (if ¬ IsRookGrid η then (boolGridCount η : ℝ) else 0) =
          ∑ i : Fin N, ∑ j : Fin N,
            bernoulliGridWeight p η * if η i j = true ∧ ¬ IsRookGrid η then (1 : ℝ) else 0 := by
      intro η
      rw [boolGridCount_def]
      simp_rw [boolVecCount_def, Nat.cast_sum, ← Finset.mul_sum]
      by_cases hR : IsRookGrid η
      · simp [hR]
      · simp only [hR, not_false_eq_true, ↓reduceIte, and_true]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        cases η i j <;> simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hdecomp]
  refine (Finset.sum_le_card_nsmul Finset.univ _
    ((N : ℝ) * (2 * (N : ℝ) * p ^ 2 + 2 * (N : ℝ) ^ 3 * p ^ 3)) fun i _ ↦ ?_).trans_eq
    (by simp; ring)
  exact (Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ ↦ hcell i j).trans_eq (by simp; ring)

private lemma rookLcsMean_upper_via_bernoulli {t N : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht_lt : (t : ℝ) < (N : ℝ) ^ 2 * p) :
    (1 - 2 * (N : ℝ) ^ 3 * p ^ 2 -
        ((N : ℝ) ^ 2 * p) / (((N : ℝ) ^ 2 * p - (t : ℝ)) ^ 2)) * rookLcsMean t ≤
      2 * Real.sqrt ((N : ℝ) ^ 2 * p) := by
  set lam : ℝ := (N : ℝ) ^ 2 * p
  let E_ge : Finset (Fin N → Fin N → Bool) :=
    Finset.univ.filter (fun η ↦ IsRookGrid η ∧ t ≤ boolGridCount η)
  have hexp_le : (∑ η ∈ E_ge, bernoulliGridWeight p η * (gridLcsLen η : ℝ)) ≤
      2 * Real.sqrt lam := by
    refine (Finset.sum_le_univ_sum_of_nonneg fun η ↦
      mul_nonneg (bernoulliGridWeight_nonneg hp0 hp1 η) (Nat.cast_nonneg _)).trans ?_
    simpa [lam, sq, mul_assoc] using bernoulliGrid_expected_le N N hp0 hp1
  have hslice : (∑ η ∈ E_ge, bernoulliGridWeight p η) * rookLcsMean t ≤
      ∑ η ∈ E_ge, bernoulliGridWeight p η * (gridLcsLen η : ℝ) := by
    have hpart : E_ge = (Finset.Icc t (N * N)).biUnion (fun s ↦ rookFinset N N s) := by
      ext η
      simp only [E_ge, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc, mem_rookFinset]
      constructor
      · rintro ⟨hR, hge⟩
        have hle : boolGridCount η ≤ N * N := by
          rw [boolGridCount_def]
          refine (Finset.sum_le_card_nsmul Finset.univ _ N fun i _ ↦ ?_).trans_eq (by simp)
          rw [boolVecCount_def]
          exact (Finset.sum_le_card_nsmul Finset.univ _ 1 fun j _ ↦ by split_ifs <;> omega).trans_eq
            (by simp)
        exact ⟨boolGridCount η, ⟨hge, hle⟩, hR, rfl⟩
      · rintro ⟨s, ⟨hge, _⟩, hR, rfl⟩; exact ⟨hR, hge⟩
    have hdisj : (Finset.Icc t (N * N) : Set ℕ).PairwiseDisjoint (fun s ↦ rookFinset N N s) := by
      intro s₁ _ s₂ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro η h₁ h₂
      exact hne ((mem_rookFinset.mp h₁).2.symm.trans (mem_rookFinset.mp h₂).2)
    rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_biUnion hdisj, Finset.sum_mul]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [sum_rookFinset_mul_gridLcsLen s (bernoulliGridWeight p)
      (bernoulliGridWeight_perm_invariant p)]
    exact mul_le_mul_of_nonneg_left (rookLcsMean_mono (Finset.mem_Icc.mp hs).1)
      (Finset.sum_nonneg fun η _ ↦ bernoulliGridWeight_nonneg hp0 hp1 η)
  have hprob_ge : 1 - 2 * (N : ℝ) ^ 3 * p ^ 2 - lam / ((lam - (t : ℝ)) ^ 2) ≤
      ∑ η ∈ E_ge, bernoulliGridWeight p η := by
    have hgap_pos : 0 < lam - (t : ℝ) := sub_pos.mpr ht_lt
    have hsq_pos : 0 < (lam - (t : ℝ)) ^ 2 := sq_pos_of_pos hgap_pos
    have hpt : ∀ η : Fin N → Fin N → Bool,
        1 - (if η ∈ E_ge then (1 : ℝ) else 0) ≤
          (if ¬ IsRookGrid η then (1 : ℝ) else 0) +
            ((boolGridCount η : ℝ) - lam) ^ 2 / ((lam - (t : ℝ)) ^ 2) := by
      intro η
      have hsq_nn : 0 ≤ ((boolGridCount η : ℝ) - lam) ^ 2 / ((lam - (t : ℝ)) ^ 2) := by positivity
      by_cases hR : IsRookGrid η
      · by_cases hge : t ≤ boolGridCount η
        · have hm : η ∈ E_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ η, hR, hge⟩
          simp only [hm, hR, not_true_eq_false, ↓reduceIte, sub_self, zero_add]; exact hsq_nn
        · have hm : η ∉ E_ge := fun h ↦ hge (Finset.mem_filter.mp h).2.2
          simp only [hm, hR, not_true_eq_false, ↓reduceIte, sub_zero, zero_add]
          rw [one_le_div hsq_pos]
          have hlt_r : (boolGridCount η : ℝ) < (t : ℝ) := by exact_mod_cast not_le.mp hge
          nlinarith
      · have hm : η ∉ E_ge := fun h ↦ hR (Finset.mem_filter.mp h).2.1
        simp only [hm, hR, not_false_eq_true, ↓reduceIte, sub_zero]; linarith
    have hsum_compl : 1 - (∑ η ∈ E_ge, bernoulliGridWeight p η) ≤
        2 * (N : ℝ) ^ 3 * p ^ 2 + lam / ((lam - (t : ℝ)) ^ 2) := by
      have hlhs : 1 - (∑ η ∈ E_ge, bernoulliGridWeight p η) =
          ∑ η : Fin N → Fin N → Bool,
            bernoulliGridWeight p η * (1 - if η ∈ E_ge then (1 : ℝ) else 0) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_bernoulliGridWeight]
        congr 1; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        by_cases hm : η ∈ E_ge
        · have hm' := (Finset.mem_filter.mp hm).2
          simp [hm, hm']
        · have hm' : ¬ (IsRookGrid η ∧ t ≤ boolGridCount η) :=
            fun h ↦ hm (Finset.mem_filter.mpr ⟨Finset.mem_univ η, h⟩)
          simp [hm, hm']
      rw [hlhs]
      refine (Finset.sum_le_sum fun η _ ↦ mul_le_mul_of_nonneg_left (hpt η)
        (bernoulliGridWeight_nonneg hp0 hp1 η)).trans ?_
      simp_rw [mul_add, Finset.sum_add_distrib, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      have hnr := bernoulliGrid_nonRook_prob_le N hp0 hp1
      have hvar : (∑ η : Fin N → Fin N → Bool,
          bernoulliGridWeight p η * ((boolGridCount η : ℝ) - lam) ^ 2) ≤ lam := by
        simpa [lam, sq, mul_assoc] using (bernoulliGrid_count_mean_var N N hp0 hp1).2
      have hv_div := mul_le_mul_of_nonneg_right hvar (inv_nonneg.mpr hsq_pos.le)
      linarith
    linarith
  exact (mul_le_mul_of_nonneg_right hprob_ge (rookLcsMean_nonneg t)).trans
    (hslice.trans hexp_le)

/-- **Universal `6 √t` Bound on Permutation LIS Mean**: for every `t : ℕ`,
`rookLcsMean t ≤ 6 * √t`. -/
theorem rookLcsMean_le_six_sqrt (t : ℕ) :
    rookLcsMean t ≤ 6 * Real.sqrt (t : ℝ) := by
  by_cases ht_small : t ≤ 36
  · have hmean_le_t : rookLcsMean t ≤ (t : ℝ) := by
      rw [rookLcsMean_def, div_le_iff₀ (by exact_mod_cast Nat.factorial_pos t)]
      have hpt : ∀ π : Equiv.Perm (Fin t), (permLisLen π : ℝ) ≤ (t : ℝ) := by
        intro π
        rw [permLisLen_def]
        have h1 := gridLcsLen_le_boolGridCount (permRookGrid π)
        have h2 : boolGridCount (permRookGrid π) = t := by
          rw [boolGridCount_def]
          have hr : ∀ i : Fin t, boolVecCount (permRookGrid π i) = 1 := by
            intro i; rw [boolVecCount_def, Finset.sum_eq_single (π i)]
            · rw [permRookGrid_def]; simp
            · intro j _ hj; rw [permRookGrid_def]; simp [Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp [hr]
        exact_mod_cast h1.trans_eq h2
      refine (Finset.sum_le_card_nsmul Finset.univ _ (t : ℝ) fun π _ ↦ hpt π).trans_eq ?_
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    refine hmean_le_t.trans ?_
    have ht_r : (t : ℝ) ≤ 36 := by exact_mod_cast ht_small
    have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hsq : (t : ℝ) ^ 2 ≤ (6 * Real.sqrt (t : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ht_nn]; nlinarith
    nlinarith [Real.sqrt_nonneg (t : ℝ)]
  · push Not at ht_small
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    set N : ℕ := 32 * (t + 1) ^ 2
    have hN_pos : (0 : ℝ) < N := by dsimp [N]; positivity
    set p : ℝ := 2 * (t : ℝ) / (N : ℝ) ^ 2
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      dsimp [p]; rw [div_le_one (by positivity)]
      have hN_ge : 32 * ((t : ℝ) + 1) ^ 2 ≤ (N : ℝ) := by dsimp [N]; push_cast; linarith
      have hN_gt : 2 * (t : ℝ) + 2 ≤ (N : ℝ) := by nlinarith [sq_nonneg (t : ℝ)]
      have hN1 : 2 ≤ (N : ℝ) := by linarith
      nlinarith
    have hlam : (N : ℝ) ^ 2 * p = 2 * (t : ℝ) := by dsimp [p]; field_simp [hN_pos.ne']
    have ht_lt : (t : ℝ) < (N : ℝ) ^ 2 * p := by linarith
    have hup := rookLcsMean_upper_via_bernoulli hp0 hp1 ht_lt
    rw [hlam] at hup
    have h1 : 2 * (N : ℝ) ^ 3 * p ^ 2 ≤ 1 / 4 := by
      have hp_eq : 2 * (N : ℝ) ^ 3 * p ^ 2 = 8 * (t : ℝ) ^ 2 / (N : ℝ) := by
        dsimp [p]; field_simp [hN_pos.ne']; ring
      rw [hp_eq, div_le_iff₀ hN_pos]
      have hN_eq : (N : ℝ) = 32 * ((t : ℝ) + 1) ^ 2 := by dsimp [N]; push_cast; ring
      rw [hN_eq]; nlinarith [sq_nonneg (t : ℝ)]
    have h2 : 2 * (t : ℝ) / ((2 * (t : ℝ) - (t : ℝ)) ^ 2) ≤ 1 / 18 := by
      rw [show 2 * (t : ℝ) - (t : ℝ) = (t : ℝ) by ring, div_le_iff₀ (sq_pos_of_pos ht_pos)]
      have ht36 : (36 : ℝ) ≤ t := by exact_mod_cast ht_small.le
      nlinarith
    have hhalf : (1 / 2 : ℝ) * rookLcsMean t ≤ 2 * Real.sqrt (2 * (t : ℝ)) :=
      (mul_le_mul_of_nonneg_right (by linarith) (rookLcsMean_nonneg t)).trans hup
    have hsqrt2 : 2 * Real.sqrt (2 * (t : ℝ)) ≤ 3 * Real.sqrt (t : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg (t : ℝ)]
    linarith

private lemma sum_rookFinset_le_t_ub {N t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ η : Fin N → Fin N → Bool, bernoulliGridWeight p η *
      if IsRookGrid η ∧ boolGridCount η ≤ t then (gridLcsLen η : ℝ) else 0) ≤ rookLcsMean t := by
  let E_le := Finset.univ.filter
    (fun η : Fin N → Fin N → Bool ↦ IsRookGrid η ∧ boolGridCount η ≤ t)
  have hrw : (∑ η : Fin N → Fin N → Bool, bernoulliGridWeight p η *
        if IsRookGrid η ∧ boolGridCount η ≤ t then (gridLcsLen η : ℝ) else 0) =
      ∑ η ∈ E_le, bernoulliGridWeight p η * (gridLcsLen η : ℝ) := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun η _ ↦ by split_ifs <;> ring
  rw [hrw]
  have hpart : E_le = (Finset.Icc 0 t).biUnion (fun s ↦ rookFinset N N s) := by
    ext η
    simp only [E_le, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc, Nat.zero_le, true_and, mem_rookFinset]
    exact ⟨fun ⟨hR, hle⟩ ↦ ⟨boolGridCount η, hle, hR, rfl⟩,
      fun ⟨_, hle, hR, rfl⟩ ↦ ⟨hR, hle⟩⟩
  have hdisj : (Finset.Icc 0 t : Set ℕ).PairwiseDisjoint (fun s ↦ rookFinset N N s) := by
    intro s₁ _ s₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    exact fun η h₁ h₂ ↦ hne ((mem_rookFinset.mp h₁).2.symm.trans (mem_rookFinset.mp h₂).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hstep : (∑ x ∈ Finset.Icc 0 t,
        ∑ η ∈ rookFinset N N x, bernoulliGridWeight p η * (gridLcsLen η : ℝ)) ≤
      (∑ x ∈ Finset.Icc 0 t, ∑ η ∈ rookFinset N N x, bernoulliGridWeight p η) *
        rookLcsMean t := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [sum_rookFinset_mul_gridLcsLen s (bernoulliGridWeight p)
      (bernoulliGridWeight_perm_invariant p)]
    exact mul_le_mul_of_nonneg_left (rookLcsMean_mono (Finset.mem_Icc.mp hs).2)
      (Finset.sum_nonneg fun η _ ↦ bernoulliGridWeight_nonneg hp0 hp1 η)
  refine hstep.trans ?_
  rw [← Finset.sum_biUnion hdisj, ← hpart]
  have hprob1 : (∑ η ∈ E_le, bernoulliGridWeight p η) ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun η ↦
      bernoulliGridWeight_nonneg hp0 hp1 η).trans_eq (sum_bernoulliGridWeight N N p)
  exact (mul_le_mul_of_nonneg_right hprob1 (rookLcsMean_nonneg t)).trans_eq (one_mul _)

private lemma rookLcsMean_lower_pt_split {N t : ℕ} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le_q : δ ≤ 1 / 4)
    (ht_pos : 1 ≤ (t : ℝ)) (η : Fin N → Fin N → Bool) :
    (gridLcsLen η : ℝ) ≤
      (if IsRookGrid η ∧ boolGridCount η ≤ t then (gridLcsLen η : ℝ) else 0) +
      (2 / (δ ^ 2 * (t : ℝ))) * ((boolGridCount η : ℝ) - (1 - δ) * (t : ℝ)) ^ 2 +
      (if ¬ IsRookGrid η then (boolGridCount η : ℝ) else 0) := by
  have hcnt_ge : (gridLcsLen η : ℝ) ≤ (boolGridCount η : ℝ) := by
    exact_mod_cast gridLcsLen_le_boolGridCount η
  have hsq_nn : 0 ≤ (2 / (δ ^ 2 * (t : ℝ))) *
      ((boolGridCount η : ℝ) - (1 - δ) * (t : ℝ)) ^ 2 := by positivity
  by_cases hR : IsRookGrid η
  · by_cases hle : boolGridCount η ≤ t
    · simp only [hR, hle, and_self, not_true_eq_false, ↓reduceIte, add_zero]; linarith
    · simp only [hR, hle, and_false, not_true_eq_false, ↓reduceIte, zero_add, add_zero]
      have hgt : (t : ℝ) ≤ (boolGridCount η : ℝ) := by exact_mod_cast (not_le.mp hle).le
      refine hcnt_ge.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      set X : ℝ := (boolGridCount η : ℝ)
      have hQ : 0 ≤ 2 * ((X - (t : ℝ)) + δ * (t : ℝ)) ^ 2 - δ ^ 2 * (t : ℝ) * X := by
        set u : ℝ := X - (t : ℝ)
        have hu : 0 ≤ u := by linarith
        have hid : 2 * (u + δ * (t : ℝ)) ^ 2 - δ ^ 2 * (t : ℝ) * X =
            2 * u ^ 2 + (4 - δ) * δ * (t : ℝ) * u + δ ^ 2 * (t : ℝ) ^ 2 := by dsimp [u]; ring
        rw [hid]
        have h4δ : 0 ≤ (4 - δ) * δ * (t : ℝ) * u :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hδ_pos.le) (by linarith)) hu
        positivity
      have heq_X : X - (1 - δ) * (t : ℝ) = (X - (t : ℝ)) + δ * (t : ℝ) := by ring
      rw [heq_X]; linarith
  · simp only [hR, false_and, not_false_eq_true, ↓reduceIte, zero_add]; linarith

private lemma rookLcsMean_lower_via_bernoulli {t K₀ : ℕ} {δ p₀ Λ₀ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_q : δ ≤ 1 / 4) (hp₀_pos : 0 < p₀) (hΛ₀_pos : 0 < Λ₀)
    (hK₀_pos : 0 < K₀) (hK₀_ge : 1 / p₀ ≤ (K₀ : ℝ))
    (hsq_ge : ∀ (L : ℕ) {p : ℝ}, 0 < p → p ≤ p₀ → Λ₀ ≤ (L : ℝ) * Real.sqrt p →
      (2 - δ) * (L : ℝ) * Real.sqrt p ≤
        ∑ η : Fin L → Fin L → Bool, bernoulliGridWeight p η * (gridLcsLen η : ℝ))
    (ht_ge2 : 2 * Λ₀ ^ 2 + 2 ≤ (t : ℝ)) (hst_ge : 8 / δ ^ 3 + 12 ≤ Real.sqrt (t : ℝ)) :
    (2 - 4 * δ) * Real.sqrt (t : ℝ) ≤ rookLcsMean t := by
  have ht_pos : 1 ≤ (t : ℝ) := by nlinarith [sq_nonneg Λ₀]
  have hpow4 : (t : ℝ) + 1 ≤ ((t : ℝ) + 1) ^ 4 := by
    have h2 : (t : ℝ) + 1 ≤ ((t : ℝ) + 1) ^ 2 := by nlinarith
    have h4 : ((t : ℝ) + 1) ^ 2 ≤ ((t : ℝ) + 1) ^ 4 := by nlinarith
    linarith
  set N : ℕ := (t + 1) ^ 4 * K₀
  have hN_pos : 0 < N := by positivity
  have hN_rpos : (0 : ℝ) < N := by exact_mod_cast hN_pos
  set lam : ℝ := (1 - δ) * (t : ℝ)
  have hlam_pos : 0 < lam := by dsimp [lam]; nlinarith
  set p : ℝ := lam / (N : ℝ) ^ 2
  have hp_pos : 0 < p := by positivity
  have hp_le_p₀ : p ≤ p₀ := by
    dsimp [p]; rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ p₀ * (K₀ : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hp₀_pos).mp hK₀_ge
    have hN_ge : ((t : ℝ) + 1) * (K₀ : ℝ) ≤ (N : ℝ) := by
      have hNeq : (N : ℝ) = ((t : ℝ) + 1) ^ 4 * (K₀ : ℝ) := by dsimp [N]; push_cast; ring
      rw [hNeq]; exact mul_le_mul_of_nonneg_right hpow4 (by positivity)
    have hsqN : ((t : ℝ) + 1) ^ 2 * (K₀ : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      nlinarith [hN_ge, show 0 ≤ ((t : ℝ) + 1) * (K₀ : ℝ) by positivity]
    have hK1 : (1 : ℝ) ≤ K₀ := by exact_mod_cast hK₀_pos
    have hpK : 1 ≤ p₀ * (K₀ : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsqN hp₀_pos.le]
  have hp1 : p ≤ 1 := by
    dsimp [p]; rw [div_le_one (by positivity)]
    have hN_ge : (t : ℝ) + 1 ≤ (N : ℝ) := by
      have hK1 : (1 : ℝ) ≤ K₀ := by exact_mod_cast hK₀_pos
      have hNeq : (N : ℝ) = ((t : ℝ) + 1) ^ 4 * (K₀ : ℝ) := by dsimp [N]; push_cast; ring
      rw [hNeq]; nlinarith [hpow4]
    dsimp [lam]; nlinarith
  have hNs : (N : ℝ) * Real.sqrt p = Real.sqrt lam := by
    dsimp [p]; rw [Real.sqrt_div hlam_pos.le, Real.sqrt_sq hN_rpos.le]; field_simp [hN_rpos.ne']
  have hΛ_ge : Λ₀ ≤ (N : ℝ) * Real.sqrt p := by
    rw [hNs, ← Real.sqrt_sq hΛ₀_pos.le]; exact Real.sqrt_le_sqrt (by dsimp [lam]; nlinarith)
  have hlo_grid := hsq_ge N hp_pos hp_le_p₀ hΛ_ge
  rw [mul_assoc, hNs] at hlo_grid
  have hsum_le_t := sum_rookFinset_le_t_ub (N := N) (t := t) hp_pos.le hp1
  have hgrid_ub : (∑ η : Fin N → Fin N → Bool, bernoulliGridWeight p η * (gridLcsLen η : ℝ)) ≤
      rookLcsMean t + 2 / δ ^ 2 + 4 := by
    refine (Finset.sum_le_sum fun η _ ↦ mul_le_mul_of_nonneg_left
      (rookLcsMean_lower_pt_split hδ_pos hδ_le_q ht_pos η)
      (bernoulliGridWeight_nonneg hp_pos.le hp1 η)).trans ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hvar_term : (∑ η : Fin N → Fin N → Bool, bernoulliGridWeight p η *
          ((2 / (δ ^ 2 * (t : ℝ))) * ((boolGridCount η : ℝ) - lam) ^ 2)) ≤ 2 / δ ^ 2 := by
      have h1 : (∑ η : Fin N → Fin N → Bool, bernoulliGridWeight p η *
            ((2 / (δ ^ 2 * (t : ℝ))) * ((boolGridCount η : ℝ) - lam) ^ 2)) =
          (2 / (δ ^ 2 * (t : ℝ))) * ∑ η : Fin N → Fin N → Bool,
            bernoulliGridWeight p η * ((boolGridCount η : ℝ) - lam) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1]
      have hv := (bernoulliGrid_count_mean_var N N hp_pos.le hp1).2
      have hNp : (N : ℝ) * (N : ℝ) * p = lam := by dsimp [p]; field_simp [hN_rpos.ne']
      rw [hNp] at hv
      have hlam_le_t : lam ≤ (t : ℝ) := by dsimp [lam]; nlinarith only [hδ_pos, ht_pos]
      calc
        (2 / (δ ^ 2 * (t : ℝ))) * _ ≤ (2 / (δ ^ 2 * (t : ℝ))) * (t : ℝ) :=
          mul_le_mul_of_nonneg_left (hv.trans hlam_le_t) (by positivity)
        _ = 2 / δ ^ 2 := by field_simp [(show (0 : ℝ) < t by linarith only [ht_pos]).ne']
    have hnr_term : (∑ η : Fin N → Fin N → Bool, bernoulliGridWeight p η *
          if ¬ IsRookGrid η then (boolGridCount η : ℝ) else 0) ≤ 4 := by
      refine (bernoulliGrid_nonRook_count_le N hp_pos.le hp1).trans ?_
      have hN_ge : ((t : ℝ) + 1) ^ 4 ≤ (N : ℝ) := by
        have hK1 : (1 : ℝ) ≤ K₀ := by exact_mod_cast hK₀_pos
        have hNeq : (N : ℝ) = ((t : ℝ) + 1) ^ 4 * (K₀ : ℝ) := by dsimp [N]; push_cast; ring
        rw [hNeq]
        exact le_mul_of_one_le_right (by positivity) hK1
      have hp2 : 2 * (N : ℝ) ^ 3 * p ^ 2 = 2 * lam ^ 2 / (N : ℝ) := by
        dsimp [p]; field_simp [hN_rpos.ne']
      have hp3 : 2 * (N : ℝ) ^ 5 * p ^ 3 = 2 * lam ^ 3 / (N : ℝ) := by
        dsimp [p]; field_simp [hN_rpos.ne']
      rw [hp2, hp3]
      have hlam_le : lam ≤ (t : ℝ) + 1 := by dsimp [lam]; nlinarith only [hδ_pos, ht_pos]
      have h1 : lam ^ 2 ≤ ((t : ℝ) + 1) ^ 2 := by nlinarith only [hlam_pos, hlam_le]
      have h2a : 2 * lam ^ 2 / (N : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hN_rpos]
        have hsq4 : ((t : ℝ) + 1) ^ 2 ≤ ((t : ℝ) + 1) ^ 4 := by
          have h4 : ((t : ℝ) + 1) ^ 4 = ((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 1) ^ 2 := by ring
          have hge1 : 1 ≤ ((t : ℝ) + 1) ^ 2 := by nlinarith only [ht_pos]
          rw [h4]; exact le_mul_of_one_le_right (sq_nonneg _) hge1
        linarith only [h1, hsq4, hN_ge]
      have h2b : 2 * lam ^ 3 / (N : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hN_rpos]
        have h2 : lam ^ 3 ≤ ((t : ℝ) + 1) ^ 3 := by
          have hm := mul_le_mul h1 hlam_le hlam_pos.le (by positivity)
          linarith only [hm]
        have hc4 : ((t : ℝ) + 1) ^ 3 ≤ ((t : ℝ) + 1) ^ 4 := by
          have h4 : ((t : ℝ) + 1) ^ 4 = ((t : ℝ) + 1) ^ 3 * ((t : ℝ) + 1) := by ring
          rw [h4]; exact le_mul_of_one_le_right (by positivity) (by linarith only [ht_pos])
        linarith only [h2, hc4, hN_ge]
      linarith only [h2a, h2b]
    linarith only [hsum_le_t, hvar_term, hnr_term]
  have hsqrt_lam : (1 - δ) * Real.sqrt (t : ℝ) ≤ Real.sqrt lam := by
    dsimp [lam]; rw [Real.sqrt_mul (by linarith only [hδ_le_q])]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact (Real.le_sqrt (by linarith only [hδ_le_q]) (by linarith only [hδ_le_q])).mpr
      (by nlinarith only [hδ_pos, hδ_le_q])
  have herr_le : 2 / δ ^ 2 + 4 ≤ δ * Real.sqrt (t : ℝ) := by
    have hδ1 : 1 / δ ≤ 1 / δ ^ 3 := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      nlinarith only [hδ_pos, hδ_le_q, sq_nonneg δ]
    have hst1 : 2 / δ ^ 3 + 4 / δ ≤ Real.sqrt (t : ℝ) := by
      have h4d : 4 / δ ≤ 4 * (1 / δ ^ 3) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hδ1 (by norm_num)
      have h6 : 2 / δ ^ 3 + 4 * (1 / δ ^ 3) = 6 / δ ^ 3 := by ring
      have h8 : 6 / δ ^ 3 ≤ 8 / δ ^ 3 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [h4d, h6, h8, hst_ge]
    have hmul := mul_le_mul_of_nonneg_left hst1 hδ_pos.le
    have heq : δ * (2 / δ ^ 3 + 4 / δ) = 2 / δ ^ 2 + 4 := by field_simp [hδ_pos.ne']
    linarith only [hmul, heq]
  have hprod : (2 - 4 * δ) * Real.sqrt (t : ℝ) ≤
      (2 - δ) * ((1 - δ) * Real.sqrt (t : ℝ)) - δ * Real.sqrt (t : ℝ) := by
    have hfac : 2 - 4 * δ ≤ (2 - δ) * (1 - δ) - δ := by nlinarith only [hδ_pos, sq_nonneg δ]
    exact (mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hmid : (2 - δ) * ((1 - δ) * Real.sqrt (t : ℝ)) ≤ (2 - δ) * Real.sqrt lam :=
    mul_le_mul_of_nonneg_left hsqrt_lam (by linarith only [hδ_le_q])
  linarith only [hprod, hmid, herr_le, hlo_grid, hgrid_ub]

private lemma rookLcsMean_upper_asymptotic {t : ℕ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_q : δ ≤ 1 / 4) (ht_ge1 : 16 / δ ^ 3 + 1 ≤ (t : ℝ)) :
    rookLcsMean t ≤ (2 + 4 * δ) * Real.sqrt (t : ℝ) := by
  have ht_pos : 1 ≤ (t : ℝ) := by linarith [show 0 < 16 / δ ^ 3 by positivity]
  have hpow3 : 2 * ((t : ℝ) + 1) ≤ ((t : ℝ) + 1) ^ 3 := by
    have h2 : 2 * ((t : ℝ) + 1) ≤ ((t : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((t : ℝ) + 1)]
  set N : ℕ := (t + 1) ^ 3
  have hN_rpos : (0 : ℝ) < N := by dsimp [N]; positivity
  set lam : ℝ := (1 + δ) * (t : ℝ)
  set p : ℝ := lam / (N : ℝ) ^ 2
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]; rw [div_le_one (by positivity)]
    have hNeq : (N : ℝ) = ((t : ℝ) + 1) ^ 3 := by dsimp [N]; push_cast; ring
    have hN2 : 2 * ((t : ℝ) + 1) ≤ (N : ℝ) ^ 2 := by rw [hNeq]; nlinarith [hpow3]
    dsimp [lam]; nlinarith
  have hlam_eq : (N : ℝ) ^ 2 * p = lam := by dsimp [p]; field_simp [hN_rpos.ne']
  have ht_lt : (t : ℝ) < (N : ℝ) ^ 2 * p := by rw [hlam_eq]; dsimp [lam]; nlinarith
  have hup := rookLcsMean_upper_via_bernoulli hp0 hp1 ht_lt
  rw [hlam_eq] at hup
  have h1 : 2 * (N : ℝ) ^ 3 * p ^ 2 ≤ δ / 4 := by
    have hp_eq : 2 * (N : ℝ) ^ 3 * p ^ 2 = 2 * lam ^ 2 / (N : ℝ) := by
      dsimp [p]; field_simp [hN_rpos.ne']
    rw [hp_eq, div_le_iff₀ hN_rpos]
    have hNeq : (N : ℝ) = ((t : ℝ) + 1) ^ 3 := by dsimp [N]; push_cast; ring
    rw [hNeq]
    have hlam_le : lam ≤ 2 * ((t : ℝ) + 1) := by dsimp [lam]; nlinarith
    have hlam2 : 2 * lam ^ 2 ≤ 8 * ((t : ℝ) + 1) ^ 2 := by nlinarith [show 0 ≤ lam by positivity]
    have ht_δ : 32 ≤ δ * ((t : ℝ) + 1) := by
      have h16 := (div_le_iff₀ (by positivity : 0 < δ ^ 3)).mp (by linarith : 16 / δ ^ 3 ≤ (t : ℝ))
      have hδ2 : δ ^ 3 ≤ δ / 16 := by nlinarith [sq_nonneg δ]
      nlinarith
    nlinarith [sq_nonneg ((t : ℝ) + 1)]
  have h2 : lam / ((lam - (t : ℝ)) ^ 2) ≤ δ / 4 := by
    have hsub : lam - (t : ℝ) = δ * (t : ℝ) := by dsimp [lam]; ring
    have ht0 : 0 < (t : ℝ) := by linarith
    rw [hsub, div_le_iff₀ (by positivity)]
    have h16 := (div_le_iff₀ (by positivity : 0 < δ ^ 3)).mp (by linarith : 16 / δ ^ 3 ≤ (t : ℝ))
    dsimp [lam]; nlinarith
  have hprob_ge : (1 - δ / 2) * rookLcsMean t ≤ 2 * Real.sqrt lam :=
    (mul_le_mul_of_nonneg_right (by linarith) (rookLcsMean_nonneg t)).trans hup
  have hsqrt_ub : 2 * Real.sqrt lam ≤ 2 * (1 + δ / 2) * Real.sqrt (t : ℝ) := by
    dsimp [lam]; rw [Real.sqrt_mul (by linarith), mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      (by norm_num)
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + δ / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hfac : 2 * (1 + δ / 2) ≤ (1 - δ / 2) * (2 + 4 * δ) := by nlinarith
  have hprod_le : (1 - δ / 2) * rookLcsMean t ≤
      (1 - δ / 2) * ((2 + 4 * δ) * Real.sqrt (t : ℝ)) :=
    hprob_ge.trans (hsqrt_ub.trans
      ((mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg _)).trans_eq (by ring)))
  exact le_of_mul_le_mul_left hprod_le (by linarith)

/-- **Asymptotic `2 √t` Sandwich for Expected Permutation LIS**: for every `ε > 0`, there exists
`T₀ : ℕ` such that for all `t ≥ T₀`, `(2 - ε) * √t ≤ rookLcsMean t ≤ (2 + ε) * √t`. -/
theorem rookLcsMean_sandwich {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀,
      (2 - ε) * Real.sqrt (t : ℝ) ≤ rookLcsMean t ∧
        rookLcsMean t ≤ (2 + ε) * Real.sqrt (t : ℝ) := by
  set δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
  have h4δ_le : 4 * δ ≤ ε := by have := min_le_left (ε / 4) (1 / 4); linarith
  rcases bernoulliGrid_expected_square_ge hδ_pos with ⟨p₀, hp₀_pos, Λ₀, hΛ₀_pos, hsq_ge⟩
  set K₀ : ℕ := Nat.ceil (1 / p₀) + 1
  have hK₀_pos : 0 < K₀ := Nat.succ_pos _
  have hK₀_ge : 1 / p₀ ≤ (K₀ : ℝ) := by dsimp [K₀]; push_cast; linarith [Nat.le_ceil (1 / p₀)]
  set B : ℝ := max (max (16 / δ ^ 3 + 1) (2 * Λ₀ ^ 2 + 2)) ((8 / δ ^ 3 + 12) ^ 2 + 1)
  set T₀ : ℕ := Nat.ceil B + 1
  refine ⟨T₀, fun t ht ↦ ?_⟩
  have ht_ge_r : B ≤ (t : ℝ) := by
    have h1 : (T₀ : ℝ) ≤ t := by exact_mod_cast ht
    have h2 : B ≤ (T₀ : ℝ) := by dsimp [T₀]; push_cast; linarith [Nat.le_ceil B]
    linarith only [h1, h2]
  have ht_ge1 : 16 / δ ^ 3 + 1 ≤ (t : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans ht_ge_r
  have ht_ge2 : 2 * Λ₀ ^ 2 + 2 ≤ (t : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans ht_ge_r
  have ht_ge3 : (8 / δ ^ 3 + 12) ^ 2 + 1 ≤ (t : ℝ) := (le_max_right _ _).trans ht_ge_r
  have hst_ge : 8 / δ ^ 3 + 12 ≤ Real.sqrt (t : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 / δ ^ 3 + 12)]
    exact Real.sqrt_le_sqrt (by linarith only [ht_ge3])
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith only [h4δ_le]) (Real.sqrt_nonneg _)).trans
      (rookLcsMean_lower_via_bernoulli hδ_pos hδ_le_q hp₀_pos hΛ₀_pos hK₀_pos hK₀_ge hsq_ge
        ht_ge2 hst_ge)
  · exact (rookLcsMean_upper_asymptotic hδ_pos hδ_le_q ht_ge1).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h4δ_le]) (Real.sqrt_nonneg _))

end BernoulliRookEvaluation

end TauCeti
