module

public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.HarmonicSpace

/-!
# Kleiner's Finite-Dimensionality Theorem for Lipschitz Harmonic Functions

Pure-proof under standard Lean axioms of Kleiner's theorem showing that on a connected, locally
finite, vertex-transitive
graph with weakly polynomial volume growth, the space `SimpleGraph.LipschitzHarmonic G` of
Lipschitz harmonic functions is finite-dimensional over `ℝ`.

## Main declarations

* `SimpleGraph.finite_lipschitzHarmonic_of_weaklyPolynomial`: Kleiner's theorem showing
  `Module.Finite ℝ (LipschitzHarmonic G)` under weakly polynomial volume growth.
-/

@[expose] public section

open Set Finset BigOperators Matrix

namespace SimpleGraph

/-! ### 4. Kleiner's Finite-Dimensionality Theorem -/

section KleinerFiniteDim

variable {V : Type*} {G : SimpleGraph V}

/-- Dyadic telescoping bound: for any monotone positive function `g : ℕ → ℝ`, step `s ≥ 1`,
interval `J₀ ≤ J`, and threshold `K ≥ 1`, the bad dyadic indices `j ∈ [J₀, J)` where
`g (2^(j + s)) > K * g (2^j)` satisfy `K ^ |bad| ≤ (g (2^(J + s)) / g (2^J₀)) ^ s`. -/
private lemma pow_card_bad_dyadic_le {g : ℕ → ℝ} (hg_mono : ∀ {a b}, a ≤ b → g a ≤ g b)
    {J₀ J s : ℕ} (hJ₀J : J₀ ≤ J) (hs : 1 ≤ s) (hg0 : 0 < g (2 ^ J₀)) {K : ℝ} (hK : 1 ≤ K) :
    K ^ ((Finset.Ico J₀ J).filter fun j ↦ K * g (2 ^ j) < g (2 ^ (j + s))).card ≤
      (g (2 ^ (J + s)) / g (2 ^ J₀)) ^ s := by
  classical
  let B := (Finset.Ico J₀ J).filter fun j ↦ K * g (2 ^ j) < g (2 ^ (j + s))
  have hres : ∀ r ∈ Finset.range s,
      K ^ (B.filter fun j ↦ j % s = r).card ≤ g (2 ^ (J + s)) / g (2 ^ J₀) := by
    intro r hr
    have hr_lt : r < s := Finset.mem_range.mp hr
    by_cases hJ : J ≤ J₀
    · have hempty : B.filter (fun j ↦ j % s = r) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
        rw [Finset.mem_Ico] at hmem; omega
      rw [hempty, Finset.card_empty, pow_zero, one_le_div hg0]
      exact hg_mono (Nat.pow_le_pow_right (by omega) (by omega))
    · let a : ℕ := J₀ + (r + s - J₀ % s) % s
      have ha_ge : J₀ ≤ a := Nat.le_add_right _ _
      have hJ0_mod_lt : J₀ % s < s := Nat.mod_lt J₀ (by omega)
      have ha_mod : a % s = r := by
        dsimp only [a]
        rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod]
        have hsub : J₀ % s ≤ r + s := by omega
        rw [Nat.add_sub_cancel' hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
      let T : ℕ := (J - a + s - 1) / s + 1
      have hsub : B.filter (fun j ↦ j % s = r) ⊆
          (Finset.range T).image (fun t ↦ a + t * s) := by
        intro j hj
        have hjB := Finset.mem_filter.mp hj
        have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp hjB.1).1
        have hja : a ≤ j := by
          dsimp only [a]
          have hdiv_eq : j = (j / s) * s + r := by
            have := Nat.div_add_mod j s; rw [hjB.2] at this; linarith
          have hdiv0 : J₀ = (J₀ / s) * s + J₀ % s := by
            have := Nat.div_add_mod J₀ s; linarith
          by_cases hcr : J₀ % s ≤ r
          · have hsub_eq : (r + s - J₀ % s) % s = r - J₀ % s := by
              have : r + s - J₀ % s = (r - J₀ % s) + s := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub_eq]
            have hq : J₀ / s ≤ j / s := Nat.div_le_div_right hjI.1
            have hmul : (J₀ / s) * s ≤ (j / s) * s := Nat.mul_le_mul_right s hq
            omega
          · have hsub_eq : (r + s - J₀ % s) % s = r + s - J₀ % s :=
              Nat.mod_eq_of_lt (by omega)
            rw [hsub_eq]
            have hq : J₀ / s + 1 ≤ j / s := by
              by_contra hlt
              have hle : j / s ≤ J₀ / s := by omega
              have hmul : (j / s) * s ≤ (J₀ / s) * s := Nat.mul_le_mul_right s hle
              omega
            have hmul : (J₀ / s + 1) * s ≤ (j / s) * s := Nat.mul_le_mul_right s hq
            have hadd : (J₀ / s + 1) * s = (J₀ / s) * s + s := by ring
            omega
        refine Finset.mem_image.mpr ⟨(j - a) / s, Finset.mem_range.mpr ?_, ?_⟩
        · have hdiv : (j - a) / s ≤ (J - a + s - 1) / s := Nat.div_le_div_right (by omega)
          omega
        · have hmod0 : (j - a) % s = 0 := by
            have h1 : j % s = a % s := hjB.2.trans ha_mod.symm
            have h2 := Nat.div_add_mod j s
            have h3 := Nat.div_add_mod a s
            have h4 : j - a = s * (j / s - a / s) := by
              have hq : a / s ≤ j / s := Nat.div_le_div_right hja
              zify [hja, hq]; linarith
            rw [h4, Nat.mul_mod_right]
          have hdm := Nat.div_add_mod (j - a) s
          rw [hmod0, add_zero, Nat.mul_comm] at hdm
          omega
      let S_idx : Finset ℕ := (Finset.range T).filter fun t ↦ a + t * s ∈ B
      have hcard_le : (B.filter fun j ↦ j % s = r).card ≤ S_idx.card := by
        have hbij : (B.filter fun j ↦ j % s = r).card ≤
            (S_idx.image fun t ↦ a + t * s).card := by
          refine Finset.card_le_card fun j hj ↦ ?_
          rcases Finset.mem_image.mp (hsub hj) with ⟨t, ht, rfl⟩
          exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, (Finset.mem_filter.mp hj).1⟩,
            rfl⟩
        exact hbij.trans Finset.card_image_le
      by_cases hSne : S_idx.Nonempty
      · let tMax := S_idx.max' hSne
        have htMax_mem : tMax ∈ S_idx := Finset.max'_mem S_idx hSne
        have htMax_lt : a + tMax * s < J :=
          (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp htMax_mem).2).1).2
        have hS_sub : S_idx ⊆ Finset.range (tMax + 1) := fun t ht ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S_idx t ht))
        have hpos_all : ∀ t, 0 < g (2 ^ (a + t * s)) := fun t ↦
          hg0.trans_le (hg_mono (Nat.pow_le_pow_right (by omega) (by omega)))
        have hterm : ∀ t ∈ Finset.range (tMax + 1),
            (if t ∈ S_idx then K else 1) ≤
              g (2 ^ (a + (t + 1) * s)) / g (2 ^ (a + t * s)) := by
          intro t _
          by_cases ht : t ∈ S_idx
          · simp only [ht, ↓reduceIte]
            rw [le_div_iff₀ (hpos_all t)]
            have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).2
            have heq : a + (t + 1) * s = a + t * s + s := by ring
            rw [heq]; exact hlt.le
          · simp only [ht, ↓reduceIte, one_le_div (hpos_all t)]
            exact hg_mono (Nat.pow_le_pow_right (by omega) (by nlinarith))
        have hprod_le : K ^ S_idx.card ≤
            ∏ t ∈ Finset.range (tMax + 1),
              g (2 ^ (a + (t + 1) * s)) / g (2 ^ (a + t * s)) := by
          calc K ^ S_idx.card
              = ∏ _ ∈ S_idx, K := by rw [Finset.prod_const]
            _ = ∏ t ∈ Finset.range (tMax + 1), if t ∈ S_idx then K else 1 := by
                rw [← Finset.prod_filter]
                have hf : (Finset.range (tMax + 1)).filter (· ∈ S_idx) = S_idx := by
                  ext t; simp only [Finset.mem_filter, and_iff_right_iff_imp]
                  exact fun h ↦ hS_sub h
                rw [hf]
            _ ≤ ∏ t ∈ Finset.range (tMax + 1),
                  g (2 ^ (a + (t + 1) * s)) / g (2 ^ (a + t * s)) :=
                Finset.prod_le_prod₀ (fun t _ ↦ by split_ifs <;> linarith) hterm
        have htele : ∀ n : ℕ,
            ∏ t ∈ Finset.range n, g (2 ^ (a + (t + 1) * s)) / g (2 ^ (a + t * s)) =
              g (2 ^ (a + n * s)) / g (2 ^ a) := by
          intro n
          induction n with
          | zero =>
            simp only [Finset.range_zero, Finset.prod_empty, zero_mul, add_zero]
            have h0 : g (2 ^ a) ≠ 0 := by simpa using (hpos_all 0).ne'
            exact (div_self h0).symm
          | succ n ih =>
            rw [Finset.prod_range_succ, ih]
            have hne : g (2 ^ (a + n * s)) ≠ 0 := (hpos_all n).ne'
            field_simp [hne]
        rw [htele (tMax + 1)] at hprod_le
        have hpow_mono : K ^ (B.filter fun j ↦ j % s = r).card ≤ K ^ S_idx.card :=
          pow_le_pow_right₀ hK hcard_le
        have hnum : g (2 ^ (a + (tMax + 1) * s)) ≤ g (2 ^ (J + s)) := by
          refine hg_mono (Nat.pow_le_pow_right (by omega) ?_)
          have : a + (tMax + 1) * s = (a + tMax * s) + s := by ring
          omega
        have hden : g (2 ^ J₀) ≤ g (2 ^ a) := hg_mono (Nat.pow_le_pow_right (by omega) ha_ge)
        calc K ^ (B.filter fun j ↦ j % s = r).card
            ≤ g (2 ^ (a + (tMax + 1) * s)) / g (2 ^ a) := hpow_mono.trans hprod_le
          _ ≤ g (2 ^ (J + s)) / g (2 ^ J₀) :=
              div_le_div₀ (hg0.le.trans (hg_mono (Nat.pow_le_pow_right (by omega) (by omega))))
                hnum hg0 hden
      · have hS0 : S_idx.card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hSne)
        have hB0 : (B.filter fun j ↦ j % s = r).card = 0 :=
          Nat.eq_zero_of_le_zero (hS0 ▸ hcard_le)
        rw [hB0, pow_zero, one_le_div hg0]
        exact hg_mono (Nat.pow_le_pow_right (by omega) (by omega))
  have hsum_card : ∑ r ∈ Finset.range s, (B.filter fun j ↦ j % s = r).card = B.card := by
    rw [← Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2))]
    congr 1; ext j
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hj, _⟩ ↦ hj, fun hj ↦ ⟨j % s, Nat.mod_lt j (by omega), hj, rfl⟩⟩
  calc K ^ B.card = K ^ (∑ r ∈ Finset.range s, (B.filter fun j ↦ j % s = r).card) := by
        rw [hsum_card]
    _ = ∏ r ∈ Finset.range s, K ^ (B.filter fun j ↦ j % s = r).card :=
        (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ _ ∈ Finset.range s, (g (2 ^ (J + s)) / g (2 ^ J₀)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (zero_le_one.trans hK) _) hres
    _ = (g (2 ^ (J + s)) / g (2 ^ J₀)) ^ s := by rw [Finset.prod_const, Finset.card_range]

/-- Greedy maximal `r`-separated net inside a finite vertex subset `A`. -/
private lemma exists_maximal_separated_net (_hconn : G.Connected) (A : Finset V) (r : ℕ) :
    ∃ Y : Finset V, Y ⊆ A ∧
      (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → r < G.dist y₁ y₂) ∧
      (∀ x ∈ A, ∃ y ∈ Y, G.dist x y ≤ r) := by
  classical
  let P : Finset V → Prop := fun Y ↦ Y ⊆ A ∧ ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → r < G.dist y₁ y₂
  have hne : (A.powerset.filter P).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset A,
      ⟨Finset.empty_subset A, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩⟩⟩
  obtain ⟨Y, hYmem, hYmax⟩ := Finset.exists_max_image (A.powerset.filter P) Finset.card hne
  have hYP : P Y := (Finset.mem_filter.mp hYmem).2
  refine ⟨Y, hYP.1, hYP.2, fun x hx ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hxY : x ∉ Y := fun hxmem ↦ by
    have := hno x hxmem; simp at this
  let Y' := insert x Y
  have hY'P : P Y' := by
    refine ⟨Finset.insert_subset hx hYP.1, fun y₁ hy₁ y₂ hy₂ hne12 ↦ ?_⟩
    rcases Finset.mem_insert.mp hy₁ with hy₁eq | hy₁
    · subst hy₁eq
      rcases Finset.mem_insert.mp hy₂ with hy₂eq | hy₂
      · exact absurd hy₂eq.symm hne12
      · exact hno y₂ hy₂
    · rcases Finset.mem_insert.mp hy₂ with hy₂eq | hy₂
      · rw [hy₂eq, G.dist_comm (u := y₁) (v := x)]; exact hno y₁ hy₁
      · exact hYP.2 y₁ hy₁ y₂ hy₂ hne12
  have hY'mem : Y' ∈ A.powerset.filter P :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hY'P.1, hY'P⟩
  have hle := hYmax Y' hY'mem
  rw [Finset.card_insert_of_notMem hxY] at hle
  omega

/-- Helper extracting a simultaneous triple-good dyadic scale `j ≥ J₀` where two ball-volume
doubling bounds and a Gram-determinant doubling bound all hold simultaneously. -/
private lemma exists_triple_good_dyadic_scale {ballVol detFn : ℕ → ℝ}
    (hbv_mono : ∀ {a b}, a ≤ b → ballVol a ≤ ballVol b) (hbv_ge1 : ∀ r, 1 ≤ ballVol r)
    (hdetFn_mono : ∀ {a b}, a ≤ b → detFn a ≤ detFn b)
    {C C_det : ℝ} (hC : 0 < C) (hC_det : 0 < C_det) {d k₀ s_cov N J₀ : ℕ}
    (hk₀_pos : 1 ≤ k₀) (hs_cov : s_cov = k₀ + 2) (hN_pos : 1 ≤ N) (hJ₀_k₀ : k₀ + 2 ≤ J₀)
    (hdet0_pos : 0 < detFn (2 ^ J₀))
    {u : ℕ → ℕ} (hu : StrictMono u)
    (hbv_u : ∀ k, ballVol (u k) ≤ C * (u k : ℝ) ^ d)
    (hdet_u : ∀ k, 2 ^ J₀ ≤ u k → detFn (u k) ≤ C_det * (u k : ℝ) ^ (N * (d + 2))) :
    ∃ j : ℕ, J₀ ≤ j ∧
      ballVol (2 ^ (j - k₀ - 1 + 3)) ≤ (2 : ℝ) ^ (12 * (d + 1)) * ballVol (2 ^ (j - k₀ - 1)) ∧
      ballVol (2 ^ (j - k₀ - 1 + s_cov)) ≤
        (2 : ℝ) ^ (4 * s_cov * (d + 1)) * ballVol (2 ^ (j - k₀ - 1)) ∧
      detFn (2 ^ (j + 2)) ≤ ((2 : ℝ) ^ (7 * (d + 2))) ^ N * detFn (2 ^ j) := by
  classical
  let K₀ : ℝ := (2 : ℝ) ^ (12 * (d + 1))
  let K₁ : ℝ := (2 : ℝ) ^ (7 * (d + 2))
  let K₂ : ℝ := (2 : ℝ) ^ (4 * s_cov * (d + 1))
  let B_a : ℝ := (C * (8 : ℝ) ^ d) ^ 9 * (2 : ℝ) ^ (12 * (d + 1) * J₀)
  let B_b : ℝ := (C * (8 : ℝ) ^ d) ^ (3 * s_cov) * (2 : ℝ) ^ (4 * s_cov * (d + 1) * J₀)
  let B_c : ℝ := (C_det / detFn (2 ^ J₀) * (8 : ℝ) ^ (N * (d + 2))) ^ 6 *
    (2 : ℝ) ^ (7 * N * (d + 2) * J₀)
  obtain ⟨J_min_raw, hJ_min_raw⟩ := exists_nat_gt (max (max B_a B_b) B_c)
  let J_min : ℕ := max (max J_min_raw (J₀ + 1)) 4
  let k : ℕ := 2 ^ (J_min + 3)
  have huk_ge : 2 ^ (J_min + 3) ≤ u k := by
    have hle : ∀ m, m ≤ u m := fun m ↦ by
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hu (Nat.lt_succ_self m)))
    exact hle k
  let J : ℕ := Nat.log 2 (u k) - 2
  have hlog_ge : J_min + 3 ≤ Nat.log 2 (u k) := by
    have h1 : Nat.log 2 (2 ^ (J_min + 3)) ≤ Nat.log 2 (u k) := Nat.log_mono_right huk_ge
    rwa [Nat.log_pow (by omega)] at h1
  have hJ_ge : J_min ≤ J := by omega
  have hJ_gt_J₀ : J₀ < J := by
    have : J₀ + 1 ≤ J_min := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  have h2J2_le : 2 ^ (J + 2) ≤ u k := by
    have hlog : J + 2 = Nat.log 2 (u k) := by omega
    have huk_ne : u k ≠ 0 := by
      have h1 : 1 ≤ 2 ^ (J_min + 3) := Nat.one_le_pow _ _ (by omega)
      omega
    rw [hlog]
    exact Nat.pow_log_le_self 2 huk_ne
  have huk_lt : (u k : ℝ) ≤ 8 * (2 : ℝ) ^ J := by
    have h1 : u k < 2 ^ (Nat.log 2 (u k) + 1) := Nat.lt_pow_succ_log_self (by omega) (u k)
    have h2 : Nat.log 2 (u k) + 1 = J + 3 := by omega
    rw [h2] at h1
    have h3 : (u k : ℝ) ≤ ((2 ^ (J + 3) : ℕ) : ℝ) := Nat.cast_le.mpr h1.le
    push_cast at h3
    have h4 : (2 : ℝ) ^ (J + 3) = 8 * (2 : ℝ) ^ J := by rw [pow_add]; norm_num; ring
    linarith
  have hbv_uk : ballVol (u k) ≤ C * (8 : ℝ) ^ d * (2 : ℝ) ^ (d * J) := by
    have h1 : ballVol (u k) ≤ C * (u k : ℝ) ^ d := hbv_u k
    have h2 : (u k : ℝ) ^ d ≤ (8 * (2 : ℝ) ^ J) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) huk_lt d
    rw [mul_pow, ← pow_mul, mul_comm J d] at h2
    nlinarith
  have hdet_uk : detFn (2 ^ (J + 2)) ≤ C_det * (8 : ℝ) ^ (N * (d + 2)) *
      (2 : ℝ) ^ (N * (d + 2) * J) := by
    have hgeJ₀ : 2 ^ J₀ ≤ u k :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans h2J2_le
    have h1 : detFn (2 ^ (J + 2)) ≤ detFn (u k) := hdetFn_mono h2J2_le
    have h2 : detFn (u k) ≤ C_det * (u k : ℝ) ^ (N * (d + 2)) := hdet_u k hgeJ₀
    have hpow2 : (u k : ℝ) ^ (N * (d + 2)) ≤
        (8 : ℝ) ^ (N * (d + 2)) * (2 : ℝ) ^ (N * (d + 2) * J) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) huk_lt (N * (d + 2))
      rwa [mul_pow, ← pow_mul, mul_comm J (N * (d + 2))] at this
    have hcomb := h1.trans (h2.trans (mul_le_mul_of_nonneg_left hpow2 hC_det.le))
    linarith
  have h2J_gt : ∀ B : ℝ, B ≤ max (max B_a B_b) B_c → B < (2 : ℝ) ^ J := by
    intro B hB
    have hnat : J < 2 ^ J := Nat.lt_two_pow_self
    have h1 : (J_min_raw : ℝ) ≤ (J : ℝ) := by
      exact_mod_cast (le_trans (le_max_left _ _) (le_max_left _ _)).trans hJ_ge
    have h2 : (J : ℝ) < (2 : ℝ) ^ J := by exact_mod_cast hnat
    linarith
  let I_sc := Finset.Ico J₀ J
  let S_a := I_sc.filter fun j ↦ K₀ * ballVol (2 ^ (j - k₀ - 1)) < ballVol (2 ^ (j - k₀ - 1 + 3))
  let S_b := I_sc.filter fun j ↦
    K₂ * ballVol (2 ^ (j - k₀ - 1)) < ballVol (2 ^ (j - k₀ - 1 + s_cov))
  let S_c := I_sc.filter fun j ↦ K₁ ^ N * detFn (2 ^ j) < detFn (2 ^ (j + 2))
  have hshift_card : ∀ (K : ℝ) (step : ℕ),
      (I_sc.filter fun j ↦ K * ballVol (2 ^ (j - k₀ - 1)) <
        ballVol (2 ^ (j - k₀ - 1 + step))).card =
      ((Finset.Ico (J₀ - k₀ - 1) (J - k₀ - 1)).filter fun m ↦
        K * ballVol (2 ^ m) < ballVol (2 ^ (m + step))).card := by
    intro K step
    refine Finset.card_bij (fun j _ ↦ j - k₀ - 1) ?_ ?_ ?_
    · intro j hj
      have hj1 := Finset.mem_filter.mp hj
      have hjI := Finset.mem_Ico.mp hj1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), hj1.2⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hj₁).1
      have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hj₂).1
      omega
    · intro m hm
      have hm1 := Finset.mem_filter.mp hm
      have hmI := Finset.mem_Ico.mp hm1.1
      refine ⟨m + k₀ + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), ?_⟩, by omega⟩
      have hsub : m + k₀ + 1 - k₀ - 1 = m := by omega
      simpa [hsub] using hm1.2
  have hSa_lt : 3 * S_a.card < J - J₀ := by
    by_contra hge
    push Not at hge
    have hK₀_ge1 : 1 ≤ K₀ := one_le_pow₀ (by norm_num)
    have htele := pow_card_bad_dyadic_le hbv_mono (J₀ := J₀ - k₀ - 1) (J := J - k₀ - 1) (s := 3)
      (by omega) (by omega) (by linarith [hbv_ge1 (2 ^ (J₀ - k₀ - 1))]) hK₀_ge1
    rw [← hshift_card K₀ 3] at htele
    have hden1 : 1 ≤ ballVol (2 ^ (J₀ - k₀ - 1)) := hbv_ge1 _
    have hnum_le : ballVol (2 ^ (J - k₀ - 1 + 3)) ≤ C * (8 : ℝ) ^ d * (2 : ℝ) ^ (d * J) :=
      (hbv_mono ((Nat.pow_le_pow_right (by omega) (by omega)).trans h2J2_le)).trans hbv_uk
    have hdiv_le : ballVol (2 ^ (J - k₀ - 1 + 3)) / ballVol (2 ^ (J₀ - k₀ - 1)) ≤
        C * (8 : ℝ) ^ d * (2 : ℝ) ^ (d * J) :=
      (div_le_self (by linarith [hbv_ge1 (2 ^ (J - k₀ - 1 + 3))]) hden1).trans hnum_le
    have hpow3 : K₀ ^ (J - J₀) ≤ (C * (8 : ℝ) ^ d * (2 : ℝ) ^ (d * J)) ^ 9 := by
      calc K₀ ^ (J - J₀) ≤ K₀ ^ (3 * S_a.card) := pow_le_pow_right₀ hK₀_ge1 hge
        _ = (K₀ ^ S_a.card) ^ 3 := by rw [mul_comm, pow_mul]
        _ ≤ ((ballVol (2 ^ (J - k₀ - 1 + 3)) / ballVol (2 ^ (J₀ - k₀ - 1))) ^ 3) ^ 3 :=
            pow_le_pow_left₀ (by positivity) htele 3
        _ = (ballVol (2 ^ (J - k₀ - 1 + 3)) / ballVol (2 ^ (J₀ - k₀ - 1))) ^ 9 := by ring
        _ ≤ (C * (8 : ℝ) ^ d * (2 : ℝ) ^ (d * J)) ^ 9 :=
            pow_le_pow_left₀ (div_nonneg (by linarith [hbv_ge1 (2 ^ (J - k₀ - 1 + 3))])
              (by linarith [hbv_ge1 (2 ^ (J₀ - k₀ - 1))])) hdiv_le 9
    have hLHS_eq : K₀ ^ (J - J₀) * (2 : ℝ) ^ (12 * (d + 1) * J₀) =
        (2 : ℝ) ^ (12 * (d + 1) * J) := by
      dsimp only [K₀]
      rw [← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hJ_gt_J₀.le]
    have hRHS_eq : (C * (8 : ℝ) ^ d * (2 : ℝ) ^ (d * J)) ^ 9 * (2 : ℝ) ^ (12 * (d + 1) * J₀) =
        B_a * (2 : ℝ) ^ (9 * d * J) := by
      dsimp only [B_a]; rw [mul_pow, ← pow_mul]; ring
    have hineq : (2 : ℝ) ^ (12 * (d + 1) * J) ≤ B_a * (2 : ℝ) ^ (9 * d * J) := by
      rw [← hLHS_eq, ← hRHS_eq]
      exact mul_le_mul_of_nonneg_right hpow3 (by positivity)
    have hBa_lt : B_a < (2 : ℝ) ^ J := h2J_gt B_a (le_trans (le_max_left _ _) (le_max_left _ _))
    have hpow_ge : (2 : ℝ) ^ J * (2 : ℝ) ^ (9 * d * J) ≤ (2 : ℝ) ^ (12 * (d + 1) * J) := by
      rw [← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have h1 : 12 * (d + 1) * J = 12 * (d * J) + 12 * J := by ring
      have h2 : 9 * d * J = 9 * (d * J) := by ring
      omega
    have hstrict : B_a * (2 : ℝ) ^ (9 * d * J) < (2 : ℝ) ^ J * (2 : ℝ) ^ (9 * d * J) :=
      mul_lt_mul_of_pos_right hBa_lt (by positivity)
    linarith
  have hSb_lt : 3 * S_b.card < J - J₀ := by
    by_contra hge
    push Not at hge
    have hK₂_ge1 : 1 ≤ K₂ := one_le_pow₀ (by norm_num)
    have htele := pow_card_bad_dyadic_le hbv_mono (J₀ := J₀ - k₀ - 1) (J := J - k₀ - 1)
      (s := s_cov) (by omega) (by omega) (by linarith [hbv_ge1 (2 ^ (J₀ - k₀ - 1))]) hK₂_ge1
    rw [← hshift_card K₂ s_cov] at htele
    have hden1 : 1 ≤ ballVol (2 ^ (J₀ - k₀ - 1)) := hbv_ge1 _
    have hnum_le : ballVol (2 ^ (J - k₀ - 1 + s_cov)) ≤ C * (8 : ℝ) ^ d * (2 : ℝ) ^ (d * J) :=
      (hbv_mono ((Nat.pow_le_pow_right (by omega) (by omega)).trans h2J2_le)).trans hbv_uk
    have hdiv_le : ballVol (2 ^ (J - k₀ - 1 + s_cov)) / ballVol (2 ^ (J₀ - k₀ - 1)) ≤
        C * (8 : ℝ) ^ d * (2 : ℝ) ^ (d * J) :=
      (div_le_self (by linarith [hbv_ge1 (2 ^ (J - k₀ - 1 + s_cov))]) hden1).trans hnum_le
    have hpow3 : K₂ ^ (J - J₀) ≤ (C * (8 : ℝ) ^ d * (2 : ℝ) ^ (d * J)) ^ (3 * s_cov) := by
      calc K₂ ^ (J - J₀) ≤ K₂ ^ (3 * S_b.card) := pow_le_pow_right₀ hK₂_ge1 hge
        _ = (K₂ ^ S_b.card) ^ 3 := by rw [mul_comm, pow_mul]
        _ ≤ ((ballVol (2 ^ (J - k₀ - 1 + s_cov)) /
              ballVol (2 ^ (J₀ - k₀ - 1))) ^ s_cov) ^ 3 :=
            pow_le_pow_left₀ (by positivity) htele 3
        _ = (ballVol (2 ^ (J - k₀ - 1 + s_cov)) /
              ballVol (2 ^ (J₀ - k₀ - 1))) ^ (3 * s_cov) := by rw [← pow_mul, mul_comm]
        _ ≤ (C * (8 : ℝ) ^ d * (2 : ℝ) ^ (d * J)) ^ (3 * s_cov) :=
            pow_le_pow_left₀ (div_nonneg (by linarith [hbv_ge1 (2 ^ (J - k₀ - 1 + s_cov))])
              (by linarith [hbv_ge1 (2 ^ (J₀ - k₀ - 1))])) hdiv_le (3 * s_cov)
    have hLHS_eq : K₂ ^ (J - J₀) * (2 : ℝ) ^ (4 * s_cov * (d + 1) * J₀) =
        (2 : ℝ) ^ (4 * s_cov * (d + 1) * J) := by
      dsimp only [K₂]
      rw [← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hJ_gt_J₀.le]
    have hRHS_eq : (C * (8 : ℝ) ^ d * (2 : ℝ) ^ (d * J)) ^ (3 * s_cov) *
        (2 : ℝ) ^ (4 * s_cov * (d + 1) * J₀) = B_b * (2 : ℝ) ^ (3 * s_cov * d * J) := by
      dsimp only [B_b]; rw [mul_pow, ← pow_mul]; ring
    have hineq : (2 : ℝ) ^ (4 * s_cov * (d + 1) * J) ≤
        B_b * (2 : ℝ) ^ (3 * s_cov * d * J) := by
      rw [← hLHS_eq, ← hRHS_eq]
      exact mul_le_mul_of_nonneg_right hpow3 (by positivity)
    have hBb_lt : B_b < (2 : ℝ) ^ J := h2J_gt B_b (le_trans (le_max_right _ _) (le_max_left _ _))
    have hpow_ge : (2 : ℝ) ^ J * (2 : ℝ) ^ (3 * s_cov * d * J) ≤
        (2 : ℝ) ^ (4 * s_cov * (d + 1) * J) := by
      rw [← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have h1 : 4 * s_cov * (d + 1) * J = 4 * (s_cov * d * J) + 4 * s_cov * J := by ring
      have h2 : 3 * s_cov * d * J = 3 * (s_cov * d * J) := by ring
      have h3 : J ≤ 4 * s_cov * J := by
        calc J = 1 * J := (one_mul J).symm
          _ ≤ (4 * s_cov) * J := Nat.mul_le_mul_right J (by omega)
      omega
    have hstrict : B_b * (2 : ℝ) ^ (3 * s_cov * d * J) <
        (2 : ℝ) ^ J * (2 : ℝ) ^ (3 * s_cov * d * J) :=
      mul_lt_mul_of_pos_right hBb_lt (by positivity)
    linarith
  have hSc_lt : 3 * S_c.card < J - J₀ := by
    by_contra hge
    push Not at hge
    have hK₁N_ge1 : 1 ≤ K₁ ^ N := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have htele := pow_card_bad_dyadic_le hdetFn_mono (J₀ := J₀) (J := J) (s := 2)
      hJ_gt_J₀.le (by omega) hdet0_pos hK₁N_ge1
    have hdiv_le : detFn (2 ^ (J + 2)) / detFn (2 ^ J₀) ≤
        C_det / detFn (2 ^ J₀) * (8 : ℝ) ^ (N * (d + 2)) * (2 : ℝ) ^ (N * (d + 2) * J) := by
      rw [div_le_iff₀ hdet0_pos]
      have heq : C_det / detFn (2 ^ J₀) * (8 : ℝ) ^ (N * (d + 2)) *
          (2 : ℝ) ^ (N * (d + 2) * J) * detFn (2 ^ J₀) =
          C_det * (8 : ℝ) ^ (N * (d + 2)) * (2 : ℝ) ^ (N * (d + 2) * J) := by
        field_simp [hdet0_pos.ne']
      rw [heq]; exact hdet_uk
    have hpow3 : (K₁ ^ N) ^ (J - J₀) ≤
        (C_det / detFn (2 ^ J₀) * (8 : ℝ) ^ (N * (d + 2)) *
          (2 : ℝ) ^ (N * (d + 2) * J)) ^ 6 := by
      have hdetJ2_nonneg : 0 ≤ detFn (2 ^ (J + 2)) :=
        hdet0_pos.le.trans (hdetFn_mono (Nat.pow_le_pow_right (by omega) (by omega)))
      calc (K₁ ^ N) ^ (J - J₀) ≤ (K₁ ^ N) ^ (3 * S_c.card) := pow_le_pow_right₀ hK₁N_ge1 hge
        _ = ((K₁ ^ N) ^ S_c.card) ^ 3 := by rw [mul_comm, pow_mul]
        _ ≤ ((detFn (2 ^ (J + 2)) / detFn (2 ^ J₀)) ^ 2) ^ 3 :=
            pow_le_pow_left₀ (by positivity) htele 3
        _ = (detFn (2 ^ (J + 2)) / detFn (2 ^ J₀)) ^ 6 := by ring
        _ ≤ (C_det / detFn (2 ^ J₀) * (8 : ℝ) ^ (N * (d + 2)) *
              (2 : ℝ) ^ (N * (d + 2) * J)) ^ 6 :=
            pow_le_pow_left₀ (div_nonneg hdetJ2_nonneg hdet0_pos.le) hdiv_le 6
    have hLHS_eq : (K₁ ^ N) ^ (J - J₀) * (2 : ℝ) ^ (7 * N * (d + 2) * J₀) =
        (2 : ℝ) ^ (7 * N * (d + 2) * J) := by
      dsimp only [K₁]
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      have h1 : 7 * (d + 2) * (N * (J - J₀)) = 7 * N * (d + 2) * (J - J₀) := by ring
      rw [h1, ← mul_add, Nat.sub_add_cancel hJ_gt_J₀.le]
    have hRHS_eq : (C_det / detFn (2 ^ J₀) * (8 : ℝ) ^ (N * (d + 2)) *
        (2 : ℝ) ^ (N * (d + 2) * J)) ^ 6 * (2 : ℝ) ^ (7 * N * (d + 2) * J₀) =
        B_c * (2 : ℝ) ^ (6 * N * (d + 2) * J) := by
      dsimp only [B_c]; rw [mul_pow, ← pow_mul]; ring
    have hineq : (2 : ℝ) ^ (7 * N * (d + 2) * J) ≤
        B_c * (2 : ℝ) ^ (6 * N * (d + 2) * J) := by
      rw [← hLHS_eq, ← hRHS_eq]
      exact mul_le_mul_of_nonneg_right hpow3 (by positivity)
    have hBc_lt : B_c < (2 : ℝ) ^ J := h2J_gt B_c (le_max_right _ _)
    have hpow_ge : (2 : ℝ) ^ J * (2 : ℝ) ^ (6 * N * (d + 2) * J) ≤
        (2 : ℝ) ^ (7 * N * (d + 2) * J) := by
      rw [← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have h1 : 7 * N * (d + 2) * J = 6 * N * (d + 2) * J + N * (d + 2) * J := by ring
      have h2 : J ≤ N * (d + 2) * J := by
        calc J = 1 * J := (one_mul J).symm
          _ ≤ (N * (d + 2)) * J := Nat.mul_le_mul_right J (by nlinarith)
      omega
    have hstrict : B_c * (2 : ℝ) ^ (6 * N * (d + 2) * J) <
        (2 : ℝ) ^ J * (2 : ℝ) ^ (6 * N * (d + 2) * J) :=
      mul_lt_mul_of_pos_right hBc_lt (by positivity)
    linarith
  have hunion_lt : (S_a ∪ S_b ∪ S_c).card < I_sc.card := by
    have h1 : (S_a ∪ S_b ∪ S_c).card ≤ S_a.card + S_b.card + S_c.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h2 : I_sc.card = J - J₀ := Nat.card_Ico J₀ J
    omega
  obtain ⟨j, hjI, hjnot⟩ : ∃ j ∈ I_sc, j ∉ S_a ∪ S_b ∪ S_c := by
    by_contra hall
    push Not at hall
    have hsub : I_sc ⊆ S_a ∪ S_b ∪ S_c := fun j hj ↦ hall j hj
    exact Nat.not_lt.mpr (Finset.card_le_card hsub) hunion_lt
  refine ⟨j, (Finset.mem_Ico.mp hjI).1, ?_, ?_, ?_⟩
  · by_contra hlt; push Not at hlt
    exact hjnot (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hjI, hlt⟩)))
  · by_contra hlt; push Not at hlt
    exact hjnot (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hjI, hlt⟩)))
  · by_contra hlt; push Not at hlt
    exact hjnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjI, hlt⟩))

/-- First half of Kleiner's contradiction step: extract the maximal `r`-separated net `Y` and a
nonzero harmonic `f` with zero mean on each `r`-ball around `Y` and `L²(4R) ≤ K₁² L²(R)`. -/
private lemma exists_zero_mean_harmonic_of_good_scale [DecidableEq V] [G.LocallyFinite] {Δ : ℕ}
    (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected) {H : Subgroup (G ≃g G)}
    (hpre : MulAction.IsPretransitive H V) (x₀ : V)
    {k₀ s_cov N j : ℕ} (hk₀_pos : 1 ≤ k₀) (hs_cov : s_cov = k₀ + 2)
    (hj_k₀ : k₀ + 2 ≤ j) (hN_pos : 1 ≤ N)
    {K₀ K₁ K₂ : ℝ} (hK₁_gt1 : 1 < K₁) (hN_gt_2K₂ : 2 * K₂ < (N : ℝ))
    (v : Fin N → LipschitzHarmonic G)
    (M : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hM_quad : ∀ (r : ℕ) (c : Fin N → ℝ),
      dotProduct c (M r *ᵥ c) =
        ∑ x ∈ ballFinset hΔ r x₀, (∑ i : Fin N, c i * (v i).1 x) ^ 2)
    (hM_mono : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ c : Fin N → ℝ,
      dotProduct c (M r₁ *ᵥ c) ≤ dotProduct c (M r₂ *ᵥ c))
    (hMR_pd : (M (2 ^ j)).PosDef) (hM4R_pd : (M (4 * 2 ^ j)).PosDef)
    (hdet_good : (M (4 * 2 ^ j)).det ≤ K₁ ^ N * (M (2 ^ j)).det)
    (hvol_a : ((ballFinset hΔ (2 ^ (j - k₀ - 1 + 3)) x₀).card : ℝ) ≤
      K₀ * ((ballFinset hΔ (2 ^ (j - k₀ - 1)) x₀).card : ℝ))
    (hvol_b : ((ballFinset hΔ (2 ^ (j - k₀ - 1 + s_cov)) x₀).card : ℝ) ≤
      K₂ * ((ballFinset hΔ (2 ^ (j - k₀ - 1)) x₀).card : ℝ)) :
    ∃ (Y : Finset V) (f : V → ℝ),
      Y ⊆ ballFinset hΔ (2 ^ j) x₀ ∧
      (∀ x ∈ ballFinset hΔ (2 ^ j) x₀, ∃ y ∈ Y, G.dist x y ≤ 2 ^ (j - k₀)) ∧
      (∀ u : V, ((Y.filter fun y ↦ u ∈ ballFinset hΔ (2 * 2 ^ (j - k₀)) y).card : ℝ) ≤ K₀) ∧
      IsHarmonic G f ∧
      (∀ y ∈ Y, ∑ x ∈ ballFinset hΔ (2 ^ (j - k₀)) y, f x = 0) ∧
      0 < ∑ x ∈ ballFinset hΔ (2 ^ j) x₀, f x ^ 2 ∧
      ∑ x ∈ ballFinset hΔ (4 * 2 ^ j) x₀, f x ^ 2 ≤
        K₁ ^ 2 * ∑ x ∈ ballFinset hΔ (2 ^ j) x₀, f x ^ 2 := by
  classical
  let ballVol : ℕ → ℝ := fun r ↦ ((ballFinset hΔ r x₀).card : ℝ)
  have hbv_ge1 : ∀ r, 1 ≤ ballVol r := by
    intro r
    have hx0 : x₀ ∈ ballFinset hΔ r x₀ := by
      rw [mem_ballFinset, mem_vertexMetricBall]; simp
    exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨x₀, hx0⟩)
  let R : ℕ := 2 ^ j
  let r : ℕ := 2 ^ (j - k₀)
  let r_half : ℕ := 2 ^ (j - k₀ - 1)
  have hr_eq_2half : r = 2 * r_half := by
    dsimp only [r, r_half]
    have hexp : j - k₀ = (j - k₀ - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ, mul_comm]
  have h4r_eq : 4 * r = 2 ^ (j - k₀ - 1 + 3) := by
    dsimp only [r]
    have h4 : (4 : ℕ) = 2 ^ 2 := rfl
    rw [h4, ← pow_add]
    congr 1; omega
  have h2R_eq : 2 * R = 2 ^ (j - k₀ - 1 + s_cov) := by
    dsimp only [R]
    have hexp : j - k₀ - 1 + s_cov = j + 1 := by omega
    rw [hexp, pow_succ, mul_comm]
  have hball_same : ∀ (rad : ℕ) (z : V),
      (ballFinset hΔ rad z).card = (ballFinset hΔ rad x₀).card := by
    intro rad z
    obtain ⟨h, hh⟩ := hpre.exists_smul_eq x₀ z
    rw [← hh, ← image_smul_ballFinset hΔ H h rad x₀,
      Finset.card_image_of_injective _ (MulAction.injective h)]
  obtain ⟨Y, hY_sub, hY_sep, hY_cov⟩ :=
    exists_maximal_separated_net hconn (ballFinset hΔ R x₀) r
  have hY_disj : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ →
      Disjoint (ballFinset hΔ r_half y₁) (ballFinset hΔ r_half y₂) := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
      ← (hconn y₁ z).coe_dist_eq_edist] at hz₁
    rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
      ← (hconn y₂ z).coe_dist_eq_edist] at hz₂
    have hd1 : G.dist y₁ z ≤ r_half := by exact_mod_cast hz₁
    have hd2 : G.dist y₂ z ≤ r_half := by exact_mod_cast hz₂
    have htri : G.dist y₁ y₂ ≤ G.dist y₁ z + G.dist z y₂ := hconn.dist_triangle
    rw [G.dist_comm (u := z) (v := y₂)] at htri
    have hgt := hY_sep y₁ hy₁ y₂ hy₂ hne
    omega
  have hY_card_le : (Y.card : ℝ) ≤ K₂ := by
    have hbi : Y.biUnion (fun y ↦ ballFinset hΔ r_half y) ⊆ ballFinset hΔ (2 * R) x₀ := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨y, hy, hzy⟩
      have hyB := hY_sub hy
      rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
        ← (hconn x₀ y).coe_dist_eq_edist] at hyB
      rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
        ← (hconn y z).coe_dist_eq_edist] at hzy
      have h1 : G.dist x₀ y ≤ R := by exact_mod_cast hyB
      have h2 : G.dist y z ≤ r_half := by exact_mod_cast hzy
      have hr_le_R : r_half ≤ R := Nat.pow_le_pow_right (by omega) (by omega)
      rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
        ← (hconn x₀ z).coe_dist_eq_edist]
      exact Nat.cast_le.mpr ((hconn.dist_triangle (v := y)).trans (by omega))
    have hcard_disj : Y.card * (ballFinset hΔ r_half x₀).card ≤
        (ballFinset hΔ (2 * R) x₀).card := by
      calc Y.card * (ballFinset hΔ r_half x₀).card
          = ∑ _ ∈ Y, (ballFinset hΔ r_half x₀).card := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ y ∈ Y, (ballFinset hΔ r_half y).card :=
            Finset.sum_congr rfl fun y _ ↦ (hball_same r_half y).symm
        _ = (Y.biUnion fun y ↦ ballFinset hΔ r_half y).card :=
            (Finset.card_biUnion hY_disj).symm
        _ ≤ (ballFinset hΔ (2 * R) x₀).card := Finset.card_le_card hbi
    have hR_ineq : (Y.card : ℝ) * ballVol r_half ≤ K₂ * ballVol r_half := by
      have h1 : (Y.card : ℝ) * ballVol r_half ≤ ballVol (2 * R) := by
        dsimp only [ballVol]; exact_mod_cast hcard_disj
      rw [h2R_eq] at h1
      exact h1.trans hvol_b
    exact le_of_mul_le_mul_right hR_ineq (by linarith [hbv_ge1 r_half])
  have hoverlap : ∀ u : V, ((Y.filter fun y ↦ u ∈ ballFinset hΔ (2 * r) y).card : ℝ) ≤ K₀ := by
    intro u
    let Yu := Y.filter fun y ↦ u ∈ ballFinset hΔ (2 * r) y
    have hbi : Yu.biUnion (fun y ↦ ballFinset hΔ r_half y) ⊆ ballFinset hΔ (4 * r) u := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨y, hy, hzy⟩
      have huy := (Finset.mem_filter.mp hy).2
      rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
        ← (hconn y u).coe_dist_eq_edist] at huy
      rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
        ← (hconn y z).coe_dist_eq_edist] at hzy
      have h1 : G.dist y u ≤ 2 * r := by exact_mod_cast huy
      have h2 : G.dist y z ≤ r_half := by exact_mod_cast hzy
      rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
        ← (hconn u z).coe_dist_eq_edist]
      refine Nat.cast_le.mpr ?_
      have htri : G.dist u z ≤ G.dist u y + G.dist y z := hconn.dist_triangle
      rw [G.dist_comm (u := u) (v := y)] at htri
      omega
    have hcard_disj : Yu.card * (ballFinset hΔ r_half x₀).card ≤
        (ballFinset hΔ (4 * r) x₀).card := by
      calc Yu.card * (ballFinset hΔ r_half x₀).card
          = ∑ _ ∈ Yu, (ballFinset hΔ r_half x₀).card := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ y ∈ Yu, (ballFinset hΔ r_half y).card :=
            Finset.sum_congr rfl fun y _ ↦ (hball_same r_half y).symm
        _ = (Yu.biUnion fun y ↦ ballFinset hΔ r_half y).card :=
            (Finset.card_biUnion fun y₁ hy₁ y₂ hy₂ hne ↦
              hY_disj y₁ (Finset.mem_filter.mp hy₁).1 y₂ (Finset.mem_filter.mp hy₂).1 hne).symm
        _ ≤ (ballFinset hΔ (4 * r) u).card := Finset.card_le_card hbi
        _ = (ballFinset hΔ (4 * r) x₀).card := hball_same (4 * r) u
    have hR_ineq : (Yu.card : ℝ) * ballVol r_half ≤ K₀ * ballVol r_half := by
      have h1 : (Yu.card : ℝ) * ballVol r_half ≤ ballVol (4 * r) := by
        dsimp only [ballVol]; exact_mod_cast hcard_disj
      rw [h4r_eq] at h1
      exact h1.trans hvol_a
    exact le_of_mul_le_mul_right hR_ineq (by linarith [hbv_ge1 r_half])
  have h4R_ge : R ≤ 4 * R := by omega
  obtain ⟨P, μ, hPM₁, hPM₂, hμ_ge1, hdet_eq⟩ := exists_simultaneous_diag_posDef
    hMR_pd hM4R_pd (hM_mono R (4 * R) h4R_ge)
  have hprod_μ : ∏ i : Fin N, μ i ≤ K₁ ^ N := by
    have hpos : 0 < (M R).det := (posDef_det_pos_and_le_trace_pow hMR_pd).1
    have hle := hdet_good
    rw [hdet_eq] at hle
    exact le_of_mul_le_mul_right hle hpos
  let I_good : Finset (Fin N) := Finset.univ.filter fun i ↦ μ i ≤ K₁ ^ 2
  have hI_card : N < 2 * I_good.card := by
    by_contra hle
    push Not at hle
    let Ic := Finset.univ \ I_good
    have hcompl_card : N - I_good.card = Ic.card := by
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I_good)
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      dsimp only [Ic]; omega
    have hcompl_ne : Ic.Nonempty := Finset.card_pos.mp (by omega)
    have hprod_gt : (K₁ ^ 2) ^ (N - I_good.card) < ∏ i : Fin N, μ i := by
      have h1 : (K₁ ^ 2) ^ Ic.card < ∏ i ∈ Ic, μ i := by
        rw [← Finset.prod_const]
        refine Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ by positivity) (fun i hi ↦ ?_) hcompl_ne
        have hnot : i ∉ I_good := (Finset.mem_sdiff.mp hi).2
        have : ¬ μ i ≤ K₁ ^ 2 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        exact not_le.mp this
      have h2 : ∏ i ∈ Ic, μ i ≤ ∏ i : Fin N, μ i := by
        have hsub : Ic ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.prod_sdiff hsub]
        have hge1 : 1 ≤ ∏ i ∈ Finset.univ \ Ic, μ i := by
          rw [← Finset.prod_const_one]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ hμ_ge1 i
        have hpos : 0 ≤ ∏ i ∈ Ic, μ i := Finset.prod_nonneg fun i _ ↦ by linarith [hμ_ge1 i]
        nlinarith
      rw [hcompl_card]
      exact h1.trans_le h2
    have hpow_ge : K₁ ^ N ≤ (K₁ ^ 2) ^ (N - I_good.card) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hK₁_gt1.le (by omega)
    linarith
  have hY_lt_I : Y.card < I_good.card := by
    have h1 : 2 * (Y.card : ℝ) < (N : ℝ) := by linarith
    have h2 : (N : ℝ) < 2 * (I_good.card : ℝ) := by exact_mod_cast hI_card
    have h3 : (Y.card : ℝ) < (I_good.card : ℝ) := by linarith
    exact_mod_cast h3
  let T : (I_good → ℝ) →ₗ[ℝ] (Y → ℝ) :=
    { toFun := fun c y ↦ ∑ x ∈ ballFinset hΔ r y.1,
        ∑ i : I_good, c i * ∑ l : Fin N, P l i.1 * (v l).1 x
      map_add' := fun c₁ c₂ ↦ by
        ext y; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext y
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hbot
    have hrank := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_coe] at hrank
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let cExt : Fin N → ℝ := fun i ↦ if hi : i ∈ I_good then c ⟨i, hi⟩ else 0
  let a : Fin N → ℝ := P *ᵥ cExt
  let f : V → ℝ := fun x ↦ ∑ l : Fin N, a l * (v l).1 x
  have hf_harm : IsHarmonic G f := by
    have hsum : ∀ s : Finset (Fin N), IsHarmonic G (fun x ↦ ∑ l ∈ s, a l * (v l).1 x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using isHarmonic_const (G := G) 0
      | insert l s hl ih =>
        have heq : (fun x ↦ ∑ k ∈ insert l s, a k * (v k).1 x) =
            (a l • (v l).1) + (fun x ↦ ∑ k ∈ s, a k * (v k).1 x) := by
          ext x; simp [Finset.sum_insert hl, smul_eq_mul]
        rw [heq]
        exact isHarmonic_add (isHarmonic_smul (a l) (v l).2.1) ih
    exact hsum Finset.univ
  have hf_alt : ∀ x : V, f x = ∑ i : I_good, c i * ∑ l : Fin N, P l i.1 * (v l).1 x := by
    intro x
    dsimp only [f, a, Matrix.mulVec, dotProduct]
    calc ∑ l : Fin N, (∑ i : Fin N, P l i * cExt i) * (v l).1 x
        = ∑ l : Fin N, ∑ i : Fin N, cExt i * (P l i * (v l).1 x) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin N, ∑ l : Fin N, cExt i * (P l i * (v l).1 x) := Finset.sum_comm
      _ = ∑ i : Fin N, cExt i * ∑ l : Fin N, P l i * (v l).1 x :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i ∈ I_good, cExt i * ∑ l : Fin N, P l i * (v l).1 x := by
          rw [← Finset.sum_subset (Finset.subset_univ I_good)]
          intro i _ hi; simp [cExt, hi]
      _ = ∑ i : I_good, c i * ∑ l : Fin N, P l i.1 * (v l).1 x := by
          rw [← Finset.sum_coe_sort I_good]
          refine Finset.sum_congr rfl fun i _ ↦ by simp [cExt, i.2]
  have hf_zero_mean : ∀ y ∈ Y, ∑ x ∈ ballFinset hΔ r y, f x = 0 := by
    intro y hy
    have h0 : T c ⟨y, hy⟩ = 0 := congrFun (LinearMap.mem_ker.mp hc_mem) ⟨y, hy⟩
    dsimp only [T] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun x _ ↦ hf_alt x
  have hE_R_eq : ∑ x ∈ ballFinset hΔ R x₀, f x ^ 2 = ∑ i : I_good, c i ^ 2 := by
    have h1 : ∑ x ∈ ballFinset hΔ R x₀, f x ^ 2 = dotProduct a (M R *ᵥ a) := (hM_quad R a).symm
    rw [h1]
    calc dotProduct (P *ᵥ cExt) (M R *ᵥ (P *ᵥ cExt))
        = dotProduct (cExt ᵥ* Pᵀ) (M R *ᵥ (P *ᵥ cExt)) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct cExt (Pᵀ *ᵥ (M R *ᵥ (P *ᵥ cExt))) := (Matrix.dotProduct_mulVec cExt Pᵀ _).symm
      _ = dotProduct cExt ((Pᵀ * M R * P) *ᵥ cExt) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct cExt cExt := by rw [hPM₁, Matrix.one_mulVec]
      _ = ∑ i : Fin N, cExt i ^ 2 := by
          simp only [dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
      _ = ∑ i ∈ I_good, cExt i ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ I_good)]
          intro i _ hi; simp [cExt, hi]
      _ = ∑ i : I_good, c i ^ 2 := by
          rw [← Finset.sum_coe_sort I_good]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [cExt, i.2]
  have hE_R_pos : 0 < ∑ x ∈ ballFinset hΔ R x₀, f x ^ 2 := by
    rw [hE_R_eq]
    have hnonneg : 0 ≤ ∑ i : I_good, c i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnonneg (fun h0 ↦ hc_ne ?_)
    ext i
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      h0.symm i (Finset.mem_univ i))
  have hE_4R_le : ∑ x ∈ ballFinset hΔ (4 * R) x₀, f x ^ 2 ≤
      K₁ ^ 2 * ∑ x ∈ ballFinset hΔ R x₀, f x ^ 2 := by
    have h1 : ∑ x ∈ ballFinset hΔ (4 * R) x₀, f x ^ 2 = dotProduct a (M (4 * R) *ᵥ a) :=
      (hM_quad (4 * R) a).symm
    rw [h1, hE_R_eq]
    calc dotProduct (P *ᵥ cExt) (M (4 * R) *ᵥ (P *ᵥ cExt))
        = dotProduct (cExt ᵥ* Pᵀ) (M (4 * R) *ᵥ (P *ᵥ cExt)) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct cExt (Pᵀ *ᵥ (M (4 * R) *ᵥ (P *ᵥ cExt))) :=
          (Matrix.dotProduct_mulVec cExt Pᵀ _).symm
      _ = dotProduct cExt ((Pᵀ * M (4 * R) * P) *ᵥ cExt) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct cExt (Matrix.diagonal μ *ᵥ cExt) := by rw [hPM₂]
      _ = ∑ i : Fin N, μ i * cExt i ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i ∈ I_good, μ i * cExt i ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ I_good)]
          intro i _ hi; simp [cExt, hi]
      _ = ∑ i : I_good, μ i.1 * c i ^ 2 := by
          rw [← Finset.sum_coe_sort I_good]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [cExt, i.2]
      _ ≤ ∑ i : I_good, K₁ ^ 2 * c i ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact (Finset.mem_filter.mp i.2).2
      _ = K₁ ^ 2 * ∑ i : I_good, c i ^ 2 := (Finset.mul_sum _ _ _).symm
  exact ⟨Y, f, hY_sub, hY_cov, hoverlap, hf_harm, hf_zero_mean, hE_R_pos, hE_4R_le⟩

/-- Second half of Kleiner's contradiction step: combine the discrete Poincaré inequality on each
`B(y, r)` (`y ∈ Y`), overlap multiplicity `≤ K₀`, and Caccioppoli on `B(x₀, 2R) ⊆ B(x₀, 4R)`. -/
private lemma false_of_zero_mean_harmonic [DecidableEq V] [G.LocallyFinite] {Δ : ℕ}
    (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected) {H : Subgroup (G ≃g G)}
    (hpre : MulAction.IsPretransitive H V) (hunim : IsUnimodularAction H) (x₀ : V)
    {k₀ j : ℕ} (hk₀_pos : 1 ≤ k₀) (hj_k₀ : k₀ + 2 ≤ j)
    {K₀ K₁ : ℝ} (hK₀_pos : 0 ≤ K₀) (hk₀_ineq : 3 * K₀ ^ 2 * (Δ : ℝ) * K₁ ^ 2 < (4 : ℝ) ^ k₀)
    (hvol_a : ((ballFinset hΔ (2 ^ (j - k₀ - 1 + 3)) x₀).card : ℝ) ≤
      K₀ * ((ballFinset hΔ (2 ^ (j - k₀ - 1)) x₀).card : ℝ))
    (Y : Finset V) (f : V → ℝ)
    (hY_sub : Y ⊆ ballFinset hΔ (2 ^ j) x₀)
    (hY_cov : ∀ x ∈ ballFinset hΔ (2 ^ j) x₀, ∃ y ∈ Y, G.dist x y ≤ 2 ^ (j - k₀))
    (hoverlap : ∀ u : V, ((Y.filter fun y ↦ u ∈ ballFinset hΔ (2 * 2 ^ (j - k₀)) y).card : ℝ) ≤ K₀)
    (hf_harm : IsHarmonic G f)
    (hf_zero_mean : ∀ y ∈ Y, ∑ x ∈ ballFinset hΔ (2 ^ (j - k₀)) y, f x = 0)
    (hE_R_pos : 0 < ∑ x ∈ ballFinset hΔ (2 ^ j) x₀, f x ^ 2)
    (hE_4R_le : ∑ x ∈ ballFinset hΔ (4 * 2 ^ j) x₀, f x ^ 2 ≤
      K₁ ^ 2 * ∑ x ∈ ballFinset hΔ (2 ^ j) x₀, f x ^ 2) : False := by
  classical
  let R : ℕ := 2 ^ j
  let r : ℕ := 2 ^ (j - k₀)
  let r_half : ℕ := 2 ^ (j - k₀ - 1)
  have hr_pos : 1 ≤ r := Nat.one_le_pow _ _ (by omega)
  have hR_pos : 1 ≤ R := Nat.one_le_pow _ _ (by omega)
  have h4r_eq : 4 * r = 2 ^ (j - k₀ - 1 + 3) := by
    dsimp only [r]; have h4 : (4 : ℕ) = 2 ^ 2 := rfl; rw [h4, ← pow_add]; congr 1; omega
  have hR_eq_k0r : (R : ℝ) = (2 : ℝ) ^ k₀ * (r : ℝ) := by
    have hnat : R = 2 ^ k₀ * r := by
      dsimp only [R, r]; rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    exact_mod_cast hnat
  have hball_same : ∀ (rad : ℕ) (z : V),
      (ballFinset hΔ rad z).card = (ballFinset hΔ rad x₀).card := by
    intro rad z
    obtain ⟨h, hh⟩ := hpre.exists_smul_eq x₀ z
    rw [← hh, ← image_smul_ballFinset hΔ H h rad x₀,
      Finset.card_image_of_injective _ (MulAction.injective h)]
  have hball_mono : ∀ {a b : ℕ}, a ≤ b →
      ((ballFinset hΔ a x₀).card : ℝ) ≤ ((ballFinset hΔ b x₀).card : ℝ) := by
    intro a b hab
    refine Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_)
    rw [mem_ballFinset, mem_vertexMetricBall] at hx ⊢
    exact hx.trans (Nat.cast_le.mpr hab)
  let E_R : ℝ := ∑ x ∈ ballFinset hΔ R x₀, f x ^ 2
  let E_4R : ℝ := ∑ x ∈ ballFinset hΔ (4 * R) x₀, f x ^ 2
  let Eedge : V → ℝ := fun u ↦
    ∑ v ∈ (ballFinset hΔ (2 * R) x₀).filter (G.Adj u), (f u - f v) ^ 2
  have hsub_all : ∀ y ∈ Y, ballFinset hΔ (2 * r) y ⊆ ballFinset hΔ (2 * R) x₀ := by
    intro y hy u hu
    have hyB := hY_sub hy
    rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
      ← (hconn x₀ y).coe_dist_eq_edist] at hyB
    rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
      ← (hconn y u).coe_dist_eq_edist] at hu
    have h1 : G.dist x₀ y ≤ R := by exact_mod_cast hyB
    have h2 : G.dist y u ≤ 2 * r := by exact_mod_cast hu
    have h2r_le : 2 * r ≤ R := by
      dsimp only [R, r]
      have : 2 * 2 ^ (j - k₀) = 2 ^ (j - k₀ + 1) := by rw [pow_succ, mul_comm]
      rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
      ← (hconn x₀ u).coe_dist_eq_edist]
    exact Nat.cast_le.mpr ((hconn.dist_triangle (v := y)).trans (by omega))
  have hPoinc_y : ∀ y ∈ Y, ∑ x ∈ ballFinset hΔ r y, f x ^ 2 ≤
      3 * (r : ℝ) ^ 2 * K₀ * ∑ u ∈ ballFinset hΔ (2 * r) y, Eedge u := by
    intro y hy
    let By := ballFinset hΔ r y
    have hmean : ∑ x ∈ By, f x = 0 := hf_zero_mean y hy
    have hident : 2 * (By.card : ℝ) * ∑ x ∈ By, f x ^ 2 =
        ∑ x ∈ By, ∑ z ∈ By, (f x - f z) ^ 2 := by
      have hexp : ∑ x ∈ By, ∑ z ∈ By, (f x - f z) ^ 2 =
          (By.card : ℝ) * (∑ x ∈ By, f x ^ 2) - 2 * (∑ x ∈ By, f x) * (∑ z ∈ By, f z) +
            (By.card : ℝ) * (∑ z ∈ By, f z ^ 2) := by
        have h1 : ∀ x, ∑ z ∈ By, (f x - f z) ^ 2 =
            (By.card : ℝ) * f x ^ 2 - 2 * f x * (∑ z ∈ By, f z) + ∑ z ∈ By, f z ^ 2 := by
          intro x
          calc ∑ z ∈ By, (f x - f z) ^ 2
              = ∑ z ∈ By, (f x ^ 2 - 2 * f x * f z + f z ^ 2) :=
                Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = (∑ _ ∈ By, f x ^ 2) - (∑ z ∈ By, 2 * f x * f z) + ∑ z ∈ By, f z ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            _ = (By.card : ℝ) * f x ^ 2 - 2 * f x * (∑ z ∈ By, f z) + ∑ z ∈ By, f z ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.mul_sum]
      rw [hexp, hmean]; ring
    have hP := poincare_vertexMetricBall_of_isUnimodular hΔ hconn hpre hunim y r f
    rw [← hident] at hP
    have hBy_pos : (0 : ℝ) < (By.card : ℝ) := by
      have hy0 : y ∈ By := by dsimp only [By]; rw [mem_ballFinset, mem_vertexMetricBall]; simp
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨y, hy0⟩)
    have hE_le : ∑ u ∈ ballFinset hΔ (2 * r) y,
        ∑ v ∈ (ballFinset hΔ (2 * r) y).filter (G.Adj u), (f u - f v) ^ 2 ≤
        ∑ u ∈ ballFinset hΔ (2 * r) y, Eedge u :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (hsub_all y hy)) (fun _ _ _ ↦ sq_nonneg _)
    have hratio : ((ballFinset hΔ (2 * r) y).card : ℝ) / (By.card : ℝ) ≤ K₀ := by
      rw [div_le_iff₀ hBy_pos]
      have hnum : ((ballFinset hΔ (2 * r) y).card : ℝ) ≤ ((ballFinset hΔ (4 * r) x₀).card : ℝ) := by
        rw [hball_same (2 * r) y]; exact hball_mono (by omega)
      have hden : ((ballFinset hΔ r_half x₀).card : ℝ) ≤ (By.card : ℝ) := by
        dsimp only [By]; rw [hball_same r y]
        exact hball_mono (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h4r_eq] at hnum
      exact hnum.trans (hvol_a.trans (mul_le_mul_of_nonneg_left hden hK₀_pos))
    have h2r1 : (2 * (r : ℝ) + 1) ≤ 3 * (r : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      linarith
    have hdiv := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * (By.card : ℝ))).mpr hP
    have hcoeff_le : (2 * (r : ℝ) * (2 * (r : ℝ) + 1) *
        ((ballFinset hΔ (2 * r) y).card : ℝ)) / (2 * (By.card : ℝ)) ≤
        3 * (r : ℝ) ^ 2 * K₀ := by
      have heq : (2 * (r : ℝ) * (2 * (r : ℝ) + 1) * ((ballFinset hΔ (2 * r) y).card : ℝ)) /
          (2 * (By.card : ℝ)) =
          (r : ℝ) * (2 * (r : ℝ) + 1) * (((ballFinset hΔ (2 * r) y).card : ℝ) / (By.card : ℝ)) := by
        field_simp [hBy_pos.ne']
      rw [heq]
      calc (r : ℝ) * (2 * (r : ℝ) + 1) * (((ballFinset hΔ (2 * r) y).card : ℝ) / (By.card : ℝ))
          ≤ (r : ℝ) * (3 * (r : ℝ)) * K₀ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h2r1 (Nat.cast_nonneg r))
              hratio (by positivity) (by positivity)
        _ = 3 * (r : ℝ) ^ 2 * K₀ := by ring
    have hsum_nonneg : 0 ≤ ∑ u ∈ ballFinset hΔ (2 * r) y,
        ∑ v ∈ (ballFinset hΔ (2 * r) y).filter (G.Adj u), (f u - f v) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hstep1 : ∑ x ∈ By, f x ^ 2 ≤ 3 * (r : ℝ) ^ 2 * K₀ *
        ∑ u ∈ ballFinset hΔ (2 * r) y,
          ∑ v ∈ (ballFinset hΔ (2 * r) y).filter (G.Adj u), (f u - f v) ^ 2 := by
      refine hdiv.trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hcoeff_le hsum_nonneg
    exact hstep1.trans (mul_le_mul_of_nonneg_left hE_le (by positivity))
  have hcov_sum : E_R ≤ ∑ y ∈ Y, ∑ x ∈ ballFinset hΔ r y, f x ^ 2 := by
    calc E_R = ∑ x ∈ ballFinset hΔ R x₀, f x ^ 2 := rfl
      _ ≤ ∑ x ∈ ballFinset hΔ R x₀, ∑ y ∈ Y, if x ∈ ballFinset hΔ r y then f x ^ 2 else 0 := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          obtain ⟨y, hy, hxy⟩ := hY_cov x hx
          have hmem : x ∈ ballFinset hΔ r y := by
            rw [mem_ballFinset, mem_vertexMetricBall, ← (hconn x y).coe_dist_eq_edist]
            exact Nat.cast_le.mpr hxy
          have h1 := Finset.single_le_sum
            (f := fun y ↦ if x ∈ ballFinset hΔ r y then f x ^ 2 else 0)
            (fun y _ ↦ by split_ifs <;> positivity) hy
          simpa [hmem] using h1
      _ = ∑ y ∈ Y, ∑ x ∈ ballFinset hΔ R x₀, if x ∈ ballFinset hΔ r y then f x ^ 2 else 0 :=
          Finset.sum_comm
      _ ≤ ∑ y ∈ Y, ∑ x ∈ ballFinset hΔ r y, f x ^ 2 := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ (Finset.mem_filter.mp hx).2)
            fun _ _ _ ↦ sq_nonneg _
  have hoverlap_sum : ∑ y ∈ Y, ∑ u ∈ ballFinset hΔ (2 * r) y, Eedge u ≤
      K₀ * ∑ u ∈ ballFinset hΔ (2 * R) x₀, Eedge u := by
    calc ∑ y ∈ Y, ∑ u ∈ ballFinset hΔ (2 * r) y, Eedge u
        = ∑ y ∈ Y, ∑ u ∈ ballFinset hΔ (2 * R) x₀,
            if u ∈ ballFinset hΔ (2 * r) y then Eedge u else 0 := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [← Finset.sum_filter]
          have hf : (ballFinset hΔ (2 * R) x₀).filter (· ∈ ballFinset hΔ (2 * r) y) =
              ballFinset hΔ (2 * r) y := by
            ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun h ↦ hsub_all y hy h
          rw [hf]
      _ = ∑ u ∈ ballFinset hΔ (2 * R) x₀, ∑ y ∈ Y,
            if u ∈ ballFinset hΔ (2 * r) y then Eedge u else 0 := Finset.sum_comm
      _ = ∑ u ∈ ballFinset hΔ (2 * R) x₀,
            ((Y.filter fun y ↦ u ∈ ballFinset hΔ (2 * r) y).card : ℝ) * Eedge u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ ballFinset hΔ (2 * R) x₀, K₀ * Eedge u :=
          Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hoverlap u)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = K₀ * ∑ u ∈ ballFinset hΔ (2 * R) x₀, Eedge u := (Finset.mul_sum _ _ _).symm
  have hCacc := caccioppoli_harmonic hΔ hconn x₀ hR_pos hf_harm
  have hfinal : E_R ≤ 3 * (r : ℝ) ^ 2 * K₀ ^ 2 * ((Δ : ℝ) / (R : ℝ) ^ 2 * (K₁ ^ 2 * E_R)) := by
    calc E_R ≤ ∑ y ∈ Y, ∑ x ∈ ballFinset hΔ r y, f x ^ 2 := hcov_sum
      _ ≤ ∑ y ∈ Y, 3 * (r : ℝ) ^ 2 * K₀ * ∑ u ∈ ballFinset hΔ (2 * r) y, Eedge u :=
          Finset.sum_le_sum hPoinc_y
      _ = 3 * (r : ℝ) ^ 2 * K₀ * ∑ y ∈ Y, ∑ u ∈ ballFinset hΔ (2 * r) y, Eedge u :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * (r : ℝ) ^ 2 * K₀ * (K₀ * ∑ u ∈ ballFinset hΔ (2 * R) x₀, Eedge u) :=
          mul_le_mul_of_nonneg_left hoverlap_sum (by positivity)
      _ = 3 * (r : ℝ) ^ 2 * K₀ ^ 2 * ∑ u ∈ ballFinset hΔ (2 * R) x₀, Eedge u := by ring
      _ ≤ 3 * (r : ℝ) ^ 2 * K₀ ^ 2 * ((Δ : ℝ) / (R : ℝ) ^ 2 * E_4R) :=
          mul_le_mul_of_nonneg_left hCacc (by positivity)
      _ ≤ 3 * (r : ℝ) ^ 2 * K₀ ^ 2 * ((Δ : ℝ) / (R : ℝ) ^ 2 * (K₁ ^ 2 * E_R)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hE_4R_le (by positivity)) (by positivity)
  have h4k_eq : (R : ℝ) ^ 2 = (4 : ℝ) ^ k₀ * (r : ℝ) ^ 2 := by
    rw [hR_eq_k0r, mul_pow, ← pow_mul, mul_comm k₀ 2, pow_mul]; norm_num
  have hsimp : 3 * (r : ℝ) ^ 2 * K₀ ^ 2 * ((Δ : ℝ) / (R : ℝ) ^ 2 * (K₁ ^ 2 * E_R)) =
      (3 * K₀ ^ 2 * (Δ : ℝ) * K₁ ^ 2 / (4 : ℝ) ^ k₀) * E_R := by
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h4_ne : (4 : ℝ) ^ k₀ ≠ 0 := by positivity
    rw [h4k_eq]; field_simp [hr_ne, h4_ne]
  rw [hsimp] at hfinal
  have hlt1 : 3 * K₀ ^ 2 * (Δ : ℝ) * K₁ ^ 2 / (4 : ℝ) ^ k₀ < 1 :=
    (div_lt_one (by positivity)).mpr hk₀_ineq
  have hltE : (3 * K₀ ^ 2 * (Δ : ℝ) * K₁ ^ 2 / (4 : ℝ) ^ k₀) * E_R < E_R := by nlinarith
  linarith

/-- **Kleiner's Finite-Dimensionality Theorem**: for any connected locally finite graph `G` with a
vertex-transitive automorphism subgroup `H ≤ (G ≃g G)` and weakly polynomial volume growth, the
real vector space `LipschitzHarmonic G` of Lipschitz harmonic functions is finite-dimensional. -/
theorem finite_lipschitzHarmonic_of_weaklyPolynomial [Nonempty V] [G.LocallyFinite]
    (hconn : G.Connected) {H : Subgroup (G ≃g G)} (hpre : MulAction.IsPretransitive H V)
    (hweak : G.HasWeaklyPolynomialVolumeGrowth) :
    Module.Finite ℝ (LipschitzHarmonic G) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hvt : G.IsVertexTransitive := fun u v ↦ by
    obtain ⟨h, hh⟩ := hpre.exists_smul_eq u v; exact ⟨h.1, hh⟩
  obtain ⟨Δ, hΔ⟩ := hvt.exists_hasBoundedDegree
  have hunim : IsUnimodularAction H :=
    isUnimodular_of_hasWeaklyPolynomialVolumeGrowth hconn hpre hweak
  obtain ⟨C, hC, d, u, hu, _, hbound⟩ := hweak
  let K₀ : ℝ := (2 : ℝ) ^ (12 * (d + 1))
  let K₁ : ℝ := (2 : ℝ) ^ (7 * (d + 2))
  obtain ⟨k₀_raw, hk₀_raw⟩ := exists_nat_gt (3 * K₀ ^ 2 * (Δ : ℝ) * K₁ ^ 2)
  let k₀ : ℕ := max k₀_raw 1
  have hk₀_pos : 1 ≤ k₀ := le_max_right _ _
  have hk₀_ineq : 3 * K₀ ^ 2 * (Δ : ℝ) * K₁ ^ 2 < (4 : ℝ) ^ k₀ := by
    have h1 : (k₀ : ℝ) ≤ (4 : ℝ) ^ k₀ := by
      have hnat : k₀ < 2 ^ k₀ := Nat.lt_two_pow_self
      have h24 : 2 ^ k₀ ≤ 4 ^ k₀ := Nat.pow_le_pow_left (by omega) k₀
      exact_mod_cast (hnat.le.trans h24)
    have h2 : (k₀_raw : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast le_max_left k₀_raw 1
    linarith
  let s_cov : ℕ := k₀ + 2
  let K₂ : ℝ := (2 : ℝ) ^ (4 * s_cov * (d + 1))
  obtain ⟨Nmax, hNmax⟩ := exists_nat_gt (2 * K₂)
  have hlin_bound : ∀ (N : ℕ) (v : Fin N → LipschitzHarmonic G),
      LinearIndependent ℝ v → N ≤ Nmax := by
    intro N v hv
    by_contra hNgt
    push Not at hNgt
    have hN_pos : 1 ≤ N := by omega
    have hN_gt_2K₂ : 2 * K₂ < (N : ℝ) := by
      have : (Nmax : ℝ) < (N : ℝ) := by exact_mod_cast hNgt
      linarith
    let kerSub : ℕ → Submodule ℝ (Fin N → ℝ) := fun r ↦
      { carrier := {c | ∀ x ∈ ballFinset hΔ r x₀, ∑ i : Fin N, c i * (v i).1 x = 0}
        add_mem' := fun {a b} ha hb x hx ↦ by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha x hx, hb x hx, add_zero]
        zero_mem' := fun x _ ↦ by simp
        smul_mem' := fun a {b} hb x hx ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hb x hx, mul_zero] }
    have hker_anti : ∀ r₁ r₂, r₁ ≤ r₂ → kerSub r₂ ≤ kerSub r₁ := fun r₁ r₂ hle c hc x hx ↦ by
      refine hc x ?_
      rw [mem_ballFinset, mem_vertexMetricBall] at hx ⊢
      exact hx.trans (Nat.cast_le.mpr hle)
    let minRank : ℕ := sInf {m : ℕ | ∃ r : ℕ, Module.finrank ℝ (kerSub r) = m}
    have hmin_mem : minRank ∈ {m : ℕ | ∃ r : ℕ, Module.finrank ℝ (kerSub r) = m} :=
      Nat.sInf_mem ⟨Module.finrank ℝ (kerSub 0), 0, rfl⟩
    obtain ⟨R₀_raw, hR₀_rank⟩ := hmin_mem
    let R₀ : ℕ := max R₀_raw 1
    have hR₀_pos : 1 ≤ R₀ := le_max_right _ _
    have hker_bot : kerSub R₀ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      have hzero_all : ∀ x : V, ∑ i : Fin N, c i * (v i).1 x = 0 := by
        intro x
        let r : ℕ := max R₀ (G.dist x₀ x)
        have hle_sub : kerSub r ≤ kerSub R₀ := hker_anti R₀ r (le_max_left _ _)
        have hrank_eq : Module.finrank ℝ (kerSub r) = Module.finrank ℝ (kerSub R₀) := by
          have h1 : Module.finrank ℝ (kerSub r) ≤ Module.finrank ℝ (kerSub R₀) :=
            Submodule.finrank_mono hle_sub
          have h2 : minRank ≤ Module.finrank ℝ (kerSub r) := Nat.sInf_le ⟨r, rfl⟩
          have h3 : Module.finrank ℝ (kerSub R₀) ≤ minRank := by
            rw [← hR₀_rank]; exact Submodule.finrank_mono (hker_anti _ _ (le_max_left _ _))
          omega
        have heq_sub : kerSub r = kerSub R₀ :=
          Submodule.eq_of_le_of_finrank_eq hle_sub hrank_eq
        have hcr : c ∈ kerSub r := heq_sub ▸ hc
        refine hcr x ?_
        rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
          ← (hconn x₀ x).coe_dist_eq_edist]
        exact Nat.cast_le.mpr (le_max_right _ _)
      have hlin_zero : ∑ i : Fin N, c i • v i = 0 := by
        apply Subtype.ext; ext x
        have hval : (∑ i : Fin N, c i • v i).1 x = ∑ i : Fin N, c i * (v i).1 x := by
          have hsum : ∀ s : Finset (Fin N),
              (∑ i ∈ s, c i • v i).1 x = ∑ i ∈ s, c i * (v i).1 x := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              change (c a • v a).1 x + (∑ i ∈ s, c i • v i).1 x = _
              rw [ih]; rfl
          exact hsum Finset.univ
        rw [hval, hzero_all x]; rfl
      exact funext fun i ↦ Fintype.linearIndependent_iff.mp hv c hlin_zero i
    let M : ℕ → Matrix (Fin N) (Fin N) ℝ := fun r i j ↦
      ∑ x ∈ ballFinset hΔ r x₀, (v i).1 x * (v j).1 x
    have hM_quad : ∀ (r : ℕ) (c : Fin N → ℝ),
        dotProduct c (M r *ᵥ c) =
          ∑ x ∈ ballFinset hΔ r x₀, (∑ i : Fin N, c i * (v i).1 x) ^ 2 := by
      intro r c
      simp only [dotProduct, Matrix.mulVec, M]
      calc ∑ i : Fin N, c i *
              ∑ j : Fin N, (∑ x ∈ ballFinset hΔ r x₀, (v i).1 x * (v j).1 x) * c j
          = ∑ i : Fin N, ∑ j : Fin N, ∑ x ∈ ballFinset hΔ r x₀,
              (c i * (v i).1 x) * (c j * (v j).1 x) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = ∑ i : Fin N, ∑ x ∈ ballFinset hΔ r x₀, ∑ j : Fin N,
              (c i * (v i).1 x) * (c j * (v j).1 x) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ x ∈ ballFinset hΔ r x₀, ∑ i : Fin N, ∑ j : Fin N,
              (c i * (v i).1 x) * (c j * (v j).1 x) := Finset.sum_comm
        _ = ∑ x ∈ ballFinset hΔ r x₀, (∑ i : Fin N, c i * (v i).1 x) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    have hM_mono : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ c : Fin N → ℝ,
        dotProduct c (M r₁ *ᵥ c) ≤ dotProduct c (M r₂ *ᵥ c) := by
      intro r₁ r₂ hle c
      rw [hM_quad, hM_quad]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
      rw [mem_ballFinset, mem_vertexMetricBall] at hx ⊢
      exact hx.trans (Nat.cast_le.mpr hle)
    have hM_posDef : ∀ r, R₀ ≤ r → (M r).PosDef := by
      intro r hr
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun c hc ↦ ?_⟩
      · ext i j
        change star (M r j i) = M r i j
        rw [star_trivial]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      · rw [star_trivial, hM_quad]
        have hnonneg : 0 ≤ ∑ x ∈ ballFinset hΔ r x₀, (∑ i : Fin N, c i * (v i).1 x) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        refine lt_of_le_of_ne hnonneg (fun heq ↦ hc ?_)
        have hzero : ∀ x ∈ ballFinset hΔ r x₀, ∑ i : Fin N, c i * (v i).1 x = 0 := fun x hx ↦
          sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
            heq.symm x hx)
        have hmem : c ∈ kerSub R₀ := hker_anti R₀ r hr hzero
        rwa [hker_bot, Submodule.mem_bot] at hmem
    have hdet_mono : ∀ r₁ r₂, R₀ ≤ r₁ → r₁ ≤ r₂ → (M r₁).det ≤ (M r₂).det := by
      intro r₁ r₂ h1 h12
      obtain ⟨_, μ, _, _, hμ, hdet⟩ := exists_simultaneous_diag_posDef
        (hM_posDef r₁ h1) (hM_posDef r₂ (h1.trans h12)) (hM_mono r₁ r₂ h12)
      rw [hdet]
      have hprod : 1 ≤ ∏ i : Fin N, μ i := by
        rw [← Finset.prod_const_one]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ hμ i
      have hpos : 0 < (M r₁).det := (posDef_det_pos_and_le_trace_pow (hM_posDef r₁ h1)).1
      nlinarith
    let A : ℝ := 1 + ∑ i : Fin N, (|(v i).1 x₀| + lipSeminorm G (v i).1)
    have hA_pos : 0 < A := by
      have hsum : 0 ≤ ∑ i : Fin N, (|(v i).1 x₀| + lipSeminorm G (v i).1) :=
        Finset.sum_nonneg fun i _ ↦ add_nonneg (abs_nonneg _) (lipSeminorm_nonneg (v i).2.2)
      linarith
    have hval_bound : ∀ r, 1 ≤ r → ∀ (i : Fin N), ∀ x ∈ ballFinset hΔ r x₀,
        |(v i).1 x| ≤ A * (r : ℝ) := by
      intro r hr i x hx
      rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
        ← (hconn x₀ x).coe_dist_eq_edist] at hx
      have hdx : (G.dist x₀ x : ℝ) ≤ (r : ℝ) := by exact_mod_cast hx
      have hlip := abs_sub_le_mul_dist hconn (L := lipSeminorm G (v i).1)
        (fun a b hadj ↦ abs_sub_le_lipSeminorm (v i).2.2 hadj) x x₀
      rw [G.dist_comm (u := x) (v := x₀)] at hlip
      have htri : |(v i).1 x| ≤ |(v i).1 x₀| + |(v i).1 x - (v i).1 x₀| := by
        have : (v i).1 x = (v i).1 x₀ + ((v i).1 x - (v i).1 x₀) := by ring
        conv_lhs => rw [this]
        exact abs_add_le _ _
      have hterm : |(v i).1 x₀| + lipSeminorm G (v i).1 ≤ A := by
        have h1 : |(v i).1 x₀| + lipSeminorm G (v i).1 ≤
            ∑ j : Fin N, (|(v j).1 x₀| + lipSeminorm G (v j).1) :=
          Finset.single_le_sum (f := fun j ↦ |(v j).1 x₀| + lipSeminorm G (v j).1)
            (fun j _ ↦ add_nonneg (abs_nonneg _) (lipSeminorm_nonneg (v j).2.2))
            (Finset.mem_univ i)
        linarith
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hlip_nonneg : 0 ≤ lipSeminorm G (v i).1 := lipSeminorm_nonneg (v i).2.2
      nlinarith [abs_nonneg ((v i).1 x₀)]
    have hdet_bound : ∀ r, R₀ ≤ r →
        (M r).det ≤ ((N : ℝ) * ((ballFinset hΔ r x₀).card : ℝ) * A ^ 2 * (r : ℝ) ^ 2) ^ N := by
      intro r hr
      have hpd := posDef_det_pos_and_le_trace_pow (hM_posDef r hr)
      have htr_le : (M r).trace ≤
          (N : ℝ) * ((ballFinset hΔ r x₀).card : ℝ) * A ^ 2 * (r : ℝ) ^ 2 := by
        rw [Matrix.trace]
        have hdiag : ∀ i : Fin N, M r i i ≤
            ((ballFinset hΔ r x₀).card : ℝ) * (A * (r : ℝ)) ^ 2 := by
          intro i
          dsimp only [M]
          calc ∑ x ∈ ballFinset hΔ r x₀, (v i).1 x * (v i).1 x
              ≤ ∑ _ ∈ ballFinset hΔ r x₀, (A * (r : ℝ)) ^ 2 := by
                refine Finset.sum_le_sum fun x hx ↦ ?_
                have h1 := hval_bound r (hR₀_pos.trans hr) i x hx
                rw [← sq, ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = ((ballFinset hΔ r x₀).card : ℝ) * (A * (r : ℝ)) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
        calc ∑ i : Fin N, M r i i
            ≤ ∑ _ : Fin N, ((ballFinset hΔ r x₀).card : ℝ) * (A * (r : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hdiag i
          _ = (N : ℝ) * ((ballFinset hΔ r x₀).card : ℝ) * A ^ 2 * (r : ℝ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have htr_nonneg : 0 ≤ (M r).trace := by
        rw [Matrix.trace]
        exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun x _ ↦ mul_self_nonneg _
      exact hpd.2.trans (pow_le_pow_left₀ htr_nonneg htr_le N)
    let ballVol : ℕ → ℝ := fun r ↦ ((ballFinset hΔ r x₀).card : ℝ)
    have hbv_mono : ∀ {a b}, a ≤ b → ballVol a ≤ ballVol b := by
      intro a b hab
      refine Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_)
      rw [mem_ballFinset, mem_vertexMetricBall] at hx ⊢
      exact hx.trans (Nat.cast_le.mpr hab)
    have hbv_ge1 : ∀ r, 1 ≤ ballVol r := by
      intro r
      have hx0 : x₀ ∈ ballFinset hΔ r x₀ := by
        rw [mem_ballFinset, mem_vertexMetricBall]; simp
      exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨x₀, hx0⟩)
    let detFn : ℕ → ℝ := fun r ↦ if R₀ ≤ r then (M r).det else (M R₀).det
    have hdetFn_mono : ∀ {a b}, a ≤ b → detFn a ≤ detFn b := by
      intro a b hab
      dsimp only [detFn]
      split_ifs with ha hb hb
      · exact hdet_mono a b ha hab
      · omega
      · exact hdet_mono R₀ b le_rfl hb
      · exact le_rfl
    let J₀ : ℕ := max (Nat.log 2 R₀ + 1) (k₀ + 2)
    have hJ₀_R₀ : R₀ ≤ 2 ^ J₀ := by
      have h1 : R₀ < 2 ^ (Nat.log 2 R₀ + 1) := Nat.lt_pow_succ_log_self (by omega) R₀
      exact le_of_lt (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    have hJ₀_k₀ : k₀ + 2 ≤ J₀ := le_max_right _ _
    have hdet0_pos : 0 < detFn (2 ^ J₀) := by
      dsimp only [detFn]
      simp only [hJ₀_R₀, ↓reduceIte]
      exact (posDef_det_pos_and_le_trace_pow (hM_posDef (2 ^ J₀) hJ₀_R₀)).1
    let C_det : ℝ := ((N : ℝ) * C * A ^ 2) ^ N
    have hC_det_pos : 0 < C_det := by positivity
    have hbv_u : ∀ k, ballVol (u k) ≤ C * (u k : ℝ) ^ d := fun k ↦ by
      dsimp only [ballVol]; rw [card_ballFinset]; exact (hbound x₀ k).2
    have hdet_u : ∀ k, 2 ^ J₀ ≤ u k → detFn (u k) ≤ C_det * (u k : ℝ) ^ (N * (d + 2)) := by
      intro k hk
      have hgeR : R₀ ≤ u k := hJ₀_R₀.trans hk
      have h2 : detFn (u k) = (M (u k)).det := by dsimp only [detFn]; simp [hgeR]
      rw [h2]
      have h3 := hdet_bound (u k) hgeR
      have hbv_uk' : ((ballFinset hΔ (u k) x₀).card : ℝ) ≤ C * (u k : ℝ) ^ d := by
        rw [card_ballFinset]; exact (hbound x₀ k).2
      have hbase : (N : ℝ) * ((ballFinset hΔ (u k) x₀).card : ℝ) * A ^ 2 * (u k : ℝ) ^ 2 ≤
          (N : ℝ) * C * A ^ 2 * (u k : ℝ) ^ (d + 2) := by
        have : (N : ℝ) * C * A ^ 2 * (u k : ℝ) ^ (d + 2) =
            (N : ℝ) * (C * (u k : ℝ) ^ d) * A ^ 2 * (u k : ℝ) ^ 2 := by rw [pow_add]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbv_uk' (Nat.cast_nonneg N)) (sq_nonneg A)) (sq_nonneg _)
      have hpow1 : ((N : ℝ) * ((ballFinset hΔ (u k) x₀).card : ℝ) * A ^ 2 * (u k : ℝ) ^ 2) ^ N ≤
          C_det * (u k : ℝ) ^ (N * (d + 2)) := by
        have hstep := pow_le_pow_left₀ (by positivity) hbase N
        conv_rhs at hstep => rw [mul_pow, ← pow_mul, mul_comm (d + 2) N]
        exact hstep
      exact h3.trans hpow1
    obtain ⟨j, hj_ge, hj_a, hj_b, hj_c⟩ := exists_triple_good_dyadic_scale
      hbv_mono hbv_ge1 hdetFn_mono hC hC_det_pos hk₀_pos rfl hN_pos hJ₀_k₀ hdet0_pos
      hu hbv_u hdet_u
    have hR_ge_R₀ : R₀ ≤ 2 ^ j := hJ₀_R₀.trans (Nat.pow_le_pow_right (by omega) hj_ge)
    have h4R_eq : 4 * 2 ^ j = 2 ^ (j + 2) := by rw [pow_add]; norm_num; ring
    have hdet_good : (M (4 * 2 ^ j)).det ≤ K₁ ^ N * (M (2 ^ j)).det := by
      have h1 : detFn (4 * 2 ^ j) = (M (4 * 2 ^ j)).det := by
        dsimp only [detFn]; simp [hR_ge_R₀.trans (by omega : 2 ^ j ≤ 4 * 2 ^ j)]
      have h2 : detFn (2 ^ j) = (M (2 ^ j)).det := by dsimp only [detFn]; simp [hR_ge_R₀]
      rw [← h1, ← h2, h4R_eq]
      exact hj_c
    obtain ⟨Y, f, hY_sub, hY_cov, hoverlap, hf_harm, hf_zm, hE_pos, hE_4R⟩ :=
      exists_zero_mean_harmonic_of_good_scale hΔ hconn hpre x₀ hk₀_pos rfl
        (hJ₀_k₀.trans hj_ge) hN_pos (one_lt_pow₀ (by norm_num) (by omega))
        hN_gt_2K₂ v M hM_quad hM_mono (hM_posDef (2 ^ j) hR_ge_R₀)
        (hM_posDef (4 * 2 ^ j) (hR_ge_R₀.trans (by omega))) hdet_good hj_a hj_b
    exact false_of_zero_mean_harmonic hΔ hconn hpre hunim x₀ hk₀_pos (hJ₀_k₀.trans hj_ge)
      (by positivity) hk₀_ineq hj_a Y f hY_sub hY_cov hoverlap hf_harm hf_zm hE_pos hE_4R
  by_contra hnotfin
  let b := Module.Free.chooseBasis ℝ (LipschitzHarmonic G)
  have hinf : Infinite (Module.Free.ChooseBasisIndex ℝ (LipschitzHarmonic G)) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hnotfin (Module.Finite.of_basis b)
  let emb : Fin (Nmax + 1) ↪ Module.Free.ChooseBasisIndex ℝ (LipschitzHarmonic G) :=
    Fin.valEmbedding.trans (Infinite.natEmbedding _)
  have hli : LinearIndependent ℝ (b ∘ emb) := b.linearIndependent.comp emb emb.injective
  have hle := hlin_bound (Nmax + 1) (b ∘ emb) hli
  omega

end KleinerFiniteDim

end SimpleGraph
