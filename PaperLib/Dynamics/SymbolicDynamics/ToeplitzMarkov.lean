module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovShift
public import PaperLib.Dynamics.SymbolicDynamics.RegularToeplitz

/-!
# Density of Universal Regular Toeplitz Subshifts in Infinite Irreducible Markov Shifts

This module constructs universal regular Toeplitz sequences inside any infinite irreducible
two-sided topological Markov shift `twoSidedMarkovSubshift T` whose orbit closure matches all
admissible words of any prescribed finite length `n₀`.

## Main declarations

- `Dynamics.exists_universalRegularToeplitz_in_markov`: given a finite discrete alphabet `A`, an
  irreducible transition relation `T : A → A → Prop` with infinite `TwoSidedMarkovSpace T`, and
  `n₀ : ℕ`, produces a `T`-admissible universal regular Toeplitz sequence `z : ℤ → A` whose hull
  satisfies `(Subshift.hull {z}).biLanguageOfLength n₀ =`
  `(twoSidedMarkovSubshift T).biLanguageOfLength n₀`.
-/

@[expose] public section

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

namespace Dynamics

/-! ### 1. Canonical Universal Regular Toeplitz Sequence on `Bool` -/

section CanonicalUnivToeplitz

private def univToeplitzPeriod : ℕ → ℕ
  | 0 => 7
  | m + 1 => (m + 3) * univToeplitzPeriod m

private lemma isPeriodStructure_univToeplitzPeriod : IsPeriodStructure univToeplitzPeriod := by
  refine ⟨fun m ↦ ?_, fun m ↦ ⟨m + 3, by rw [univToeplitzPeriod, mul_comm]⟩⟩
  induction m with
  | zero => decide
  | succ m ih => exact Nat.mul_pos (by omega) ih

private lemma dvd_univToeplitzPeriod {d : ℕ} (hd : 0 < d) :
    ∃ m : ℕ, d ∣ univToeplitzPeriod m := by
  by_cases h1 : d = 1
  · subst h1; exact ⟨0, one_dvd _⟩
  · by_cases h2 : d = 2
    · subst h2
      refine ⟨2, ?_⟩
      change 2 ∣ 4 * (3 * 7)
      decide
    · refine ⟨d - 2, ?_⟩
      have hge : 3 ≤ d := by omega
      have heq : d - 2 = (d - 3) + 1 := by omega
      rw [heq, univToeplitzPeriod, show d - 3 + 3 = d by omega]
      exact dvd_mul_right d _

private lemma univToeplitzPeriod_ge (m : ℕ) : m + 7 ≤ univToeplitzPeriod m := by
  induction m with
  | zero => simp [univToeplitzPeriod]
  | succ m ih =>
    rw [univToeplitzPeriod]
    nlinarith

private def univToeplitzHole : ℕ → ℕ
  | 0 => 1
  | m + 1 => univToeplitzHole m + univToeplitzPeriod m

private lemma univToeplitzHole_lt (m : ℕ) : univToeplitzHole m < univToeplitzPeriod m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [univToeplitzHole, univToeplitzPeriod]
    have hpos := isPeriodStructure_univToeplitzPeriod.pos m
    nlinarith

private lemma univToeplitzHole_mod_of_le {k m : ℕ} (hkm : k ≤ m) :
    univToeplitzHole m % univToeplitzPeriod k = univToeplitzHole k := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkm
    exact Nat.mod_eq_of_lt (univToeplitzHole_lt 0)
  | succ m ih =>
    rcases Nat.le_succ_iff.mp hkm with hle | rfl
    · rw [univToeplitzHole, Nat.add_mod]
      have hdvd : univToeplitzPeriod k ∣ univToeplitzPeriod m :=
        isPeriodStructure_univToeplitzPeriod.dvd_of_le hle
      rw [Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod, ih hle]
    · exact Nat.mod_eq_of_lt (univToeplitzHole_lt (m + 1))

private lemma exists_nonhole_stage (n : ℤ) :
    ∃ m : ℕ, (n % (univToeplitzPeriod m : ℤ)).toNat ≠ univToeplitzHole m := by
  let m : ℕ := n.natAbs
  refine ⟨m + 1, fun hEq ↦ ?_⟩
  have hpos : (0 : ℤ) < univToeplitzPeriod (m + 1) :=
    Nat.cast_pos.mpr (isPeriodStructure_univToeplitzPeriod.pos (m + 1))
  have hnn : 0 ≤ n % (univToeplitzPeriod (m + 1) : ℤ) := Int.emod_nonneg n hpos.ne'
  have hmod_eq : n % (univToeplitzPeriod (m + 1) : ℤ) = (univToeplitzHole (m + 1) : ℤ) := by
    rw [← Int.toNat_of_nonneg hnn, hEq]
  have hdiv := Int.emod_add_mul_ediv n (univToeplitzPeriod (m + 1) : ℤ)
  rw [hmod_eq] at hdiv
  set k : ℤ := n / (univToeplitzPeriod (m + 1) : ℤ)
  have hqm_ge : (m + 7 : ℤ) ≤ univToeplitzPeriod m := by exact_mod_cast univToeplitzPeriod_ge m
  have hhm_lt : (univToeplitzHole m : ℤ) < univToeplitzPeriod m := by
    exact_mod_cast univToeplitzHole_lt m
  have hqsucc : (univToeplitzPeriod (m + 1) : ℤ) = ((m + 3 : ℤ)) * (univToeplitzPeriod m : ℤ) := by
    rw [univToeplitzPeriod]; push_cast; ring
  have hhsucc : (univToeplitzHole (m + 1) : ℤ) =
      (univToeplitzHole m : ℤ) + (univToeplitzPeriod m : ℤ) := by
    rw [univToeplitzHole]; push_cast; ring
  have hn_abs : -(m : ℤ) ≤ n ∧ n ≤ (m : ℤ) := by
    dsimp [m]; exact abs_le.mp (by rw [Int.abs_eq_natAbs])
  rcases le_or_gt 0 k with hk | hk
  · have : (univToeplitzPeriod m : ℤ) ≤ n := by nlinarith
    omega
  · have hk1 : k ≤ -1 := by omega
    have : n ≤ -(univToeplitzPeriod m : ℤ) := by nlinarith
    omega

private noncomputable def univToeplitzStage (n : ℤ) : ℕ :=
  Nat.find (exists_nonhole_stage n)

private noncomputable def univToeplitzBool (n : ℤ) : Bool :=
  match univToeplitzStage n with
  | 0 => decide ((n % 7).toNat = 0)
  | m + 1 => decide ((n % (univToeplitzPeriod (m + 1) : ℤ)).toNat = univToeplitzHole m)

private lemma univToeplitzStage_congr {n₁ n₂ : ℤ} {m : ℕ}
    (hmod : n₁ % (univToeplitzPeriod m : ℤ) = n₂ % (univToeplitzPeriod m : ℤ))
    (hnonhole : (n₁ % (univToeplitzPeriod m : ℤ)).toNat ≠ univToeplitzHole m) :
    univToeplitzStage n₁ = univToeplitzStage n₂ ∧ univToeplitzStage n₁ ≤ m := by
  have hle₁ : univToeplitzStage n₁ ≤ m := Nat.find_min' (exists_nonhole_stage n₁) hnonhole
  have hnonhole₂ : (n₂ % (univToeplitzPeriod m : ℤ)).toNat ≠ univToeplitzHole m := by
    rw [← hmod]; exact hnonhole
  have hle₂ : univToeplitzStage n₂ ≤ m := Nat.find_min' (exists_nonhole_stage n₂) hnonhole₂
  have hmod_le : ∀ k ≤ m, n₁ % (univToeplitzPeriod k : ℤ) = n₂ % (univToeplitzPeriod k : ℤ) := by
    intro k hkm
    have hdvd : (univToeplitzPeriod k : ℤ) ∣ (univToeplitzPeriod m : ℤ) :=
      Int.natCast_dvd_natCast.mpr (isPeriodStructure_univToeplitzPeriod.dvd_of_le hkm)
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at hmod ⊢
    exact Int.emod_eq_zero_of_dvd (dvd_trans hdvd (Int.dvd_of_emod_eq_zero hmod))
  have hEq : univToeplitzStage n₁ = univToeplitzStage n₂ := by
    apply le_antisymm
    · refine Nat.find_min' (exists_nonhole_stage n₁) ?_
      rw [hmod_le _ hle₂]
      exact Nat.find_spec (exists_nonhole_stage n₂)
    · refine Nat.find_min' (exists_nonhole_stage n₂) ?_
      rw [← hmod_le _ hle₁]
      exact Nat.find_spec (exists_nonhole_stage n₁)
  exact ⟨hEq, hle₁⟩

private lemma nonhole_mem_periodicPart_univToeplitzBool {n : ℤ} {m : ℕ}
    (hnonhole : (n % (univToeplitzPeriod m : ℤ)).toNat ≠ univToeplitzHole m) :
    n ∈ periodicPart univToeplitzBool (univToeplitzPeriod m) := by
  intro k
  have hmod : (n + k * (univToeplitzPeriod m : ℤ)) % (univToeplitzPeriod m : ℤ) =
      n % (univToeplitzPeriod m : ℤ) := Int.add_mul_emod_self_right n k _
  obtain ⟨hstage, hle⟩ := univToeplitzStage_congr hmod.symm hnonhole
  have hmod_le : ∀ j ≤ m, (n + k * (univToeplitzPeriod m : ℤ)) % (univToeplitzPeriod j : ℤ) =
      n % (univToeplitzPeriod j : ℤ) := fun j hjm ↦ by
    have hdvd : (univToeplitzPeriod j : ℤ) ∣ (univToeplitzPeriod m : ℤ) :=
      Int.natCast_dvd_natCast.mpr (isPeriodStructure_univToeplitzPeriod.dvd_of_le hjm)
    rcases hdvd with ⟨c, hc⟩
    rw [hc, show n + k * ((univToeplitzPeriod j : ℤ) * c) =
      n + (k * c) * (univToeplitzPeriod j : ℤ) by ring]
    exact Int.add_mul_emod_self_right n (k * c) _
  unfold univToeplitzBool
  rw [← hstage]
  cases hs : univToeplitzStage n with
  | zero =>
    have h0 := hmod_le 0 (Nat.zero_le m)
    change decide (((n + k * ↑(univToeplitzPeriod m)) % 7).toNat = 0) = decide ((n % 7).toNat = 0)
    rw [show (7 : ℤ) = (univToeplitzPeriod 0 : ℤ) by rfl, h0]
  | succ j =>
    have hj : j + 1 ≤ m := hs ▸ hle
    have hj_mod := hmod_le (j + 1) hj
    change decide (((n + k * ↑(univToeplitzPeriod m)) % ↑(univToeplitzPeriod (j + 1))).toNat =
        univToeplitzHole j) =
      decide ((n % ↑(univToeplitzPeriod (j + 1))).toNat = univToeplitzHole j)
    rw [hj_mod]

private lemma univToeplitzBool_stage_zero {n : ℤ} (hn : (n % 7).toNat ≠ 1) :
    univToeplitzBool n = decide ((n % 7).toNat = 0) := by
  have h0 : univToeplitzStage n = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' (exists_nonhole_stage n) hn)
  unfold univToeplitzBool
  rw [h0]

private lemma univToeplitzBool_stage_succ {n : ℤ} {m : ℕ}
    (hprev : (n % (univToeplitzPeriod m : ℤ)).toNat = univToeplitzHole m)
    (hcurr : (n % (univToeplitzPeriod (m + 1) : ℤ)).toNat ≠ univToeplitzHole (m + 1)) :
    univToeplitzBool n =
      decide ((n % (univToeplitzPeriod (m + 1) : ℤ)).toNat = univToeplitzHole m) := by
  have hle : univToeplitzStage n ≤ m + 1 := Nat.find_min' (exists_nonhole_stage n) hcurr
  have hgt : ¬ univToeplitzStage n ≤ m := by
    intro hle_m
    have hspec := Nat.find_spec (exists_nonhole_stage n)
    set k := univToeplitzStage n
    have hdvd : (univToeplitzPeriod k : ℤ) ∣ (univToeplitzPeriod m : ℤ) :=
      Int.natCast_dvd_natCast.mpr (isPeriodStructure_univToeplitzPeriod.dvd_of_le hle_m)
    have hpos_m : (0 : ℤ) < univToeplitzPeriod m :=
      Nat.cast_pos.mpr (isPeriodStructure_univToeplitzPeriod.pos m)
    have hmod_k : n % (univToeplitzPeriod k : ℤ) = (univToeplitzHole k : ℤ) := by
      have h1 : n % (univToeplitzPeriod k : ℤ) =
          (n % (univToeplitzPeriod m : ℤ)) % (univToeplitzPeriod k : ℤ) := by
        rw [Int.emod_emod_of_dvd n hdvd]
      rw [h1, ← Int.toNat_of_nonneg (Int.emod_nonneg n hpos_m.ne'), hprev]
      exact_mod_cast univToeplitzHole_mod_of_le hle_m
    have hEq : (n % (univToeplitzPeriod k : ℤ)).toNat = univToeplitzHole k := by
      rw [hmod_k, Int.toNat_natCast]
    exact hspec hEq
  have hstage : univToeplitzStage n = m + 1 := by omega
  unfold univToeplitzBool
  rw [hstage]

private lemma isEssentialPeriod_univToeplitzBool (m : ℕ) :
    IsEssentialPeriod univToeplitzBool (univToeplitzPeriod m) := by
  induction m with
  | zero =>
    refine ⟨by decide, fun r hr ↦ ?_⟩
    have h7 : (0 : ℤ) < 7 := by omega
    let c : ℕ := (r % 7).toNat
    have hc_nn : 0 ≤ r % 7 := Int.emod_nonneg r h7.ne'
    have hc_lt : c < 7 := by have := Int.emod_lt_of_pos r h7; dsimp [c]; omega
    have hc_pos : 0 < c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      have hmod0 : r % 7 = 0 := by dsimp [c] at hc0; omega
      exact hr (Int.dvd_of_emod_eq_zero hmod0)
    by_cases hc1 : c = 1
    · refine ⟨6, nonhole_mem_periodicPart_univToeplitzBool (m := 0) (by decide), ?_⟩
      have h6 : univToeplitzBool 6 = false := by
        rw [univToeplitzBool_stage_zero (by decide)]; decide
      have h6r_mod : (6 + r) % 7 = 0 := by
        rw [Int.add_emod, show r % 7 = 1 by dsimp [c] at hc1; omega]; decide
      have h6r : univToeplitzBool (6 + r) = true := by
        rw [univToeplitzBool_stage_zero (by rw [h6r_mod]; decide), h6r_mod]; decide
      rw [h6, h6r]; decide
    · refine ⟨0, nonhole_mem_periodicPart_univToeplitzBool (m := 0) (by decide), ?_⟩
      have h0 : univToeplitzBool 0 = true := by
        rw [univToeplitzBool_stage_zero (by decide)]; decide
      have h0r_mod : ((0 + r) % 7).toNat = c := by simp [c]
      have h0r : univToeplitzBool (0 + r) = false := by
        rw [univToeplitzBool_stage_zero (by rw [h0r_mod]; exact hc1), h0r_mod]
        simp [hc_pos.ne']
      rw [h0, h0r]; decide
  | succ m ih =>
    refine ⟨isPeriodStructure_univToeplitzPeriod.pos (m + 1), fun r hr ↦ ?_⟩
    by_cases hdvd_m : (univToeplitzPeriod m : ℤ) ∣ r
    · rcases hdvd_m with ⟨t, rfl⟩
      have hm3_pos : (0 : ℤ) < (m + 3 : ℕ) := by omega
      let c : ℕ := (t % ((m + 3 : ℕ) : ℤ)).toNat
      have hc_nn : 0 ≤ t % ((m + 3 : ℕ) : ℤ) := Int.emod_nonneg t hm3_pos.ne'
      have hc_lt : c < m + 3 := by
        have hlt := Int.emod_lt_of_pos t hm3_pos
        have hm3_eq : ((m + 3 : ℕ) : ℤ) = (m : ℤ) + 3 := by push_cast; ring
        rw [hm3_eq] at hlt
        dsimp [c]; omega
      have hc_pos : 0 < c := by
        by_contra h0
        have hc0 : c = 0 := by omega
        have hmod0 : t % ((m + 3 : ℕ) : ℤ) = 0 := by dsimp [c] at hc0; omega
        rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨s, hs⟩
        refine hr ⟨s, ?_⟩
        rw [univToeplitzPeriod, hs]; push_cast; ring
      set qm : ℕ := univToeplitzPeriod m
      set hm : ℕ := univToeplitzHole m
      have hqm_pos : 0 < qm := isPeriodStructure_univToeplitzPeriod.pos m
      have hhm_lt : hm < qm := univToeplitzHole_lt m
      have hmod_lift : ∀ j : ℕ, j < m + 3 →
          ((hm + j * qm : ℕ) : ℤ) % (univToeplitzPeriod (m + 1) : ℤ) =
            ((hm + j * qm : ℕ) : ℤ) := fun j hj ↦ by
        rw [Int.emod_eq_of_lt (Nat.cast_nonneg _)]
        rw [univToeplitzPeriod]; exact_mod_cast (by nlinarith : hm + j * qm < (m + 3) * qm)
      have hmod_base : ∀ j : ℕ,
          (((hm + j * qm : ℕ) : ℤ) % (qm : ℤ)).toNat = hm := fun j ↦ by
        rw [Nat.cast_add, Nat.cast_mul, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hhm_lt), Int.toNat_natCast]
      have hshift_mod : ∀ j : ℕ,
          ((((hm + j * qm : ℕ) : ℤ) + (qm : ℤ) * t) % (univToeplitzPeriod (m + 1) : ℤ)).toNat =
            hm + ((j + c) % (m + 3)) * qm := by
        intro j
        have hlt : hm + ((j + c) % (m + 3)) * qm < univToeplitzPeriod (m + 1) := by
          rw [univToeplitzPeriod]
          have := Nat.mod_lt (j + c) (by omega : 0 < m + 3)
          nlinarith
        have hEq_mod : (((hm + j * qm : ℕ) : ℤ) + (qm : ℤ) * t) %
            (univToeplitzPeriod (m + 1) : ℤ) =
            ((hm + ((j + c) % (m + 3)) * qm : ℕ) : ℤ) := by
          have h1 : (((hm + j * qm : ℕ) : ℤ) + (qm : ℤ) * t) %
              (univToeplitzPeriod (m + 1) : ℤ) =
              ((hm + ((j + c) % (m + 3)) * qm : ℕ) : ℤ) %
              (univToeplitzPeriod (m + 1) : ℤ) := by
            rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
            have hdiv_t := Int.emod_add_mul_ediv t ((m + 3 : ℕ) : ℤ)
            have hc_cast : (c : ℤ) = t % ((m + 3 : ℕ) : ℤ) := Int.toNat_of_nonneg hc_nn
            have hdiv_jc := Nat.mod_add_div (j + c) (m + 3)
            refine Int.emod_eq_zero_of_dvd ⟨t / ((m + 3 : ℕ) : ℤ) + ((j + c) / (m + 3) : ℕ), ?_⟩
            rw [univToeplitzPeriod]
            have hjc_z : (((j + c) % (m + 3) : ℕ) : ℤ) + ((m + 3 : ℕ) : ℤ) *
                (((j + c) / (m + 3) : ℕ) : ℤ) = (j : ℤ) + (c : ℤ) := by exact_mod_cast hdiv_jc
            have hqm_eq : (qm : ℤ) = (univToeplitzPeriod m : ℤ) := rfl
            have ht_sub : t - (c : ℤ) = ((m + 3 : ℕ) : ℤ) * (t / ((m + 3 : ℕ) : ℤ)) := by
              linarith
            have hj_sub : (j : ℤ) - (((j + c) % (m + 3) : ℕ) : ℤ) =
                ((m + 3 : ℕ) : ℤ) * (((j + c) / (m + 3) : ℕ) : ℤ) - (c : ℤ) := by linarith
            push_cast
            calc
              (hm : ℤ) + (j : ℤ) * (qm : ℤ) + (qm : ℤ) * t -
                  ((hm : ℤ) + (((j + c) % (m + 3) : ℕ) : ℤ) * (qm : ℤ))
                  = (qm : ℤ) * ((t - (c : ℤ)) + ((j : ℤ) - (((j + c) % (m + 3) : ℕ) : ℤ) +
                      (c : ℤ))) := by ring
              _ = (univToeplitzPeriod m : ℤ) *
                    (((m + 3 : ℕ) : ℤ) * (t / ((m + 3 : ℕ) : ℤ)) +
                      ((m + 3 : ℕ) : ℤ) * (((j + c) / (m + 3) : ℕ) : ℤ)) := by
                    rw [ht_sub, hj_sub, ← hqm_eq]; ring
              _ = ((m : ℤ) + 3) * (univToeplitzPeriod m : ℤ) *
                    (t / ((m : ℤ) + 3) + (((j + c) / (m + 3) : ℕ) : ℤ)) := by
                    push_cast; ring
          rw [h1, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt)]
        rw [hEq_mod, Int.toNat_natCast]
      by_cases hc1 : c = 1
      · let n : ℤ := ((hm + (m + 2) * qm : ℕ) : ℤ)
        have hn_mod_lift : n % (univToeplitzPeriod (m + 1) : ℤ) = n :=
          hmod_lift (m + 2) (by omega)
        have hn_tonat : (n % (univToeplitzPeriod (m + 1) : ℤ)).toNat = hm + (m + 2) * qm := by
          rw [hn_mod_lift]; dsimp [n]; exact Int.toNat_natCast _
        have hn_nonhole : (n % (univToeplitzPeriod (m + 1) : ℤ)).toNat ≠
            univToeplitzHole (m + 1) := by
          rw [hn_tonat, univToeplitzHole]
          change hm + (m + 2) * qm ≠ hm + qm; nlinarith
        refine ⟨n, nonhole_mem_periodicPart_univToeplitzBool hn_nonhole, ?_⟩
        have hn_val : univToeplitzBool n = false := by
          rw [univToeplitzBool_stage_succ (hmod_base (m + 2)) hn_nonhole, hn_tonat]
          have hne : hm + (m + 2) * qm ≠ univToeplitzHole m := by
            change hm + (m + 2) * qm ≠ hm; nlinarith
          exact decide_eq_false hne
        have hnr_mod : ((n + (qm : ℤ) * t) % (univToeplitzPeriod (m + 1) : ℤ)).toNat = hm := by
          have h1 := hshift_mod (m + 2)
          rw [hc1, show m + 2 + 1 = m + 3 by omega, Nat.mod_self, zero_mul, add_zero] at h1
          exact h1
        have hnr_prev : ((n + (qm : ℤ) * t) % (qm : ℤ)).toNat = hm := by
          have h1 : n + (qm : ℤ) * t = (hm : ℤ) + ((m + 2 : ℤ) + t) * (qm : ℤ) := by
            dsimp [n]; ring
          rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg _)
              (by exact_mod_cast hhm_lt), Int.toNat_natCast]
        have hnr_nonhole : ((n + (qm : ℤ) * t) % (univToeplitzPeriod (m + 1) : ℤ)).toNat ≠
            univToeplitzHole (m + 1) := by
          rw [hnr_mod, univToeplitzHole]; change hm ≠ hm + qm; omega
        have hnr_val : univToeplitzBool (n + (qm : ℤ) * t) = true := by
          rw [univToeplitzBool_stage_succ hnr_prev hnr_nonhole, hnr_mod]
          exact decide_eq_true rfl
        rw [hn_val, hnr_val]; decide
      · let n : ℤ := (hm : ℤ)
        have hn_eq : n = ((hm + 0 * qm : ℕ) : ℤ) := by simp [n]
        have hn_mod_lift : n % (univToeplitzPeriod (m + 1) : ℤ) = n := by
          rw [hn_eq]; exact hmod_lift 0 (by omega)
        have hn_tonat : (n % (univToeplitzPeriod (m + 1) : ℤ)).toNat = hm := by
          rw [hn_mod_lift]; exact Int.toNat_natCast hm
        have hn_nonhole : (n % (univToeplitzPeriod (m + 1) : ℤ)).toNat ≠
            univToeplitzHole (m + 1) := by
          rw [hn_tonat, univToeplitzHole]
          change hm ≠ hm + qm; omega
        refine ⟨n, nonhole_mem_periodicPart_univToeplitzBool hn_nonhole, ?_⟩
        have hn_val : univToeplitzBool n = true := by
          rw [univToeplitzBool_stage_succ (hn_eq ▸ hmod_base 0) hn_nonhole, hn_tonat]
          exact decide_eq_true rfl
        have hnr_mod : ((n + (qm : ℤ) * t) % (univToeplitzPeriod (m + 1) : ℤ)).toNat =
            hm + c * qm := by
          have h1 := hshift_mod 0
          rw [zero_add, Nat.mod_eq_of_lt hc_lt] at h1
          exact (congrArg (fun a : ℤ ↦ ((a + (qm : ℤ) * t) %
            (univToeplitzPeriod (m + 1) : ℤ)).toNat) hn_eq).trans h1
        have hnr_prev : ((n + (qm : ℤ) * t) % (qm : ℤ)).toNat = hm := by
          dsimp [n]
          rw [mul_comm (qm : ℤ) t, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hhm_lt), Int.toNat_natCast]
        have hnr_nonhole : ((n + (qm : ℤ) * t) % (univToeplitzPeriod (m + 1) : ℤ)).toNat ≠
            univToeplitzHole (m + 1) := by
          rw [hnr_mod, univToeplitzHole]
          change hm + c * qm ≠ hm + qm
          intro h; have : c * qm = 1 * qm := by omega
          exact hc1 (Nat.eq_of_mul_eq_mul_right hqm_pos this)
        have hnr_val : univToeplitzBool (n + (qm : ℤ) * t) = false := by
          rw [univToeplitzBool_stage_succ hnr_prev hnr_nonhole, hnr_mod]
          have hne : hm + c * qm ≠ univToeplitzHole m := by change hm + c * qm ≠ hm; nlinarith
          exact decide_eq_false hne
        rw [hn_val, hnr_val]; decide
    · obtain ⟨n, hn, hne⟩ := ih.2 r hdvd_m
      exact ⟨n, periodicPart_mono_dvd (isPeriodStructure_univToeplitzPeriod.dvd_succ m) hn, hne⟩

end CanonicalUnivToeplitz

/-! ### 2. Markov Walk Helpers and Density Theorem -/

section MarkovDensity

private lemma exists_walk_of_isIrreducible {A : Type*} [Finite A]
    {T : A → A → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (a b : A) :
    ∃ (r : ℕ) (w : Fin (r + 1) → A), 0 < r ∧ IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last r) = b := by
  classical
  cases nonempty_fintype A
  obtain ⟨r, hr, hpos⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos (Matrix.transitionMatrix_nonneg ℝ T)).mp hirr a b
  have hcast : (((Matrix.transitionMatrix ℕ T ^ r) a b : ℕ) : ℝ) =
      (Matrix.transitionMatrix ℝ T ^ r) a b := by
    rw [← Matrix.transitionMatrix_map (Nat.castRingHom ℝ) T]
    change ((Nat.castRingHom ℝ : ℕ →+* ℝ) ((Matrix.transitionMatrix ℕ T ^ r) a b)) = _
    rw [← Matrix.map_pow (Matrix.transitionMatrix ℕ T) (Nat.castRingHom ℝ) r]
    simp [Matrix.map_apply]
  rw [← hcast, pow_transitionMatrix_nat_apply_eq_card] at hpos
  have hcard_pos : 0 < Nat.card
      {v : Fin (r + 1) → A | IsMarkovWord T v ∧ v 0 = a ∧ v (Fin.last r) = b} :=
    Nat.cast_pos.mp hpos
  have hne : Nonempty {v : Fin (r + 1) → A | IsMarkovWord T v ∧ v 0 = a ∧ v (Fin.last r) = b} := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    rw [@Nat.card_of_isEmpty _ hemp] at hcard_pos
    exact lt_irrefl 0 hcard_pos
  rcases hne with ⟨⟨w, hw, hw0, hwr⟩⟩
  exact ⟨r, w, hr, hw, hw0, hwr⟩

private lemma exists_branching_vertex_of_infinite {A : Type*} [Finite A]
    {T : A → A → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible)
    (hinf : Infinite (TwoSidedMarkovSpace T)) :
    ∃ a b₁ b₂ : A, T a b₁ ∧ T a b₂ ∧ b₁ ≠ b₂ := by
  classical
  by_contra hno
  push Not at hno
  have hfun : ∀ a : A, ∃ b : A, T a b := fun a ↦ by
    obtain ⟨r, w, hr, hw, hw0, _⟩ := exists_walk_of_isIrreducible hirr a a
    exact ⟨w ⟨1, by omega⟩, by simpa [hw0] using hw ⟨0, hr⟩⟩
  choose nxt hnxt using hfun
  have hstep : ∀ (ω : TwoSidedMarkovSpace T) (k : ℤ), ω.1 (k + 1) = nxt (ω.1 k) := fun ω k ↦
    hno (ω.1 k) (ω.1 (k + 1)) (nxt (ω.1 k)) (ω.2 k) (hnxt (ω.1 k))
  have hiter : ∀ (ω : TwoSidedMarkovSpace T) (n : ℕ) (k : ℤ),
      ω.1 (k + (n : ℤ)) = nxt^[n] (ω.1 k) := by
    intro ω n
    induction n with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hstep, ih, Function.iterate_succ_apply']
  have hsurj : Surjective nxt := fun b ↦ by
    obtain ⟨r, w, hr, hw, _, hwr⟩ := exists_walk_of_isIrreducible hirr b b
    refine ⟨w ⟨r - 1, by omega⟩, ?_⟩
    have hstep_w := hw ⟨r - 1, by omega⟩
    have hlast : (⟨r - 1, by omega⟩ : Fin r).succ = Fin.last r := by ext; dsimp; omega
    rw [hlast, hwr] at hstep_w
    exact (hno _ b (nxt _) hstep_w (hnxt _)).symm
  have hinj : Injective nxt := Finite.injective_iff_surjective.mpr hsurj
  have hval_inj : Injective (fun ω : TwoSidedMarkovSpace T ↦ ω.1 0) := by
    intro ω₁ ω₂ h0
    dsimp only at h0
    apply Subtype.ext; funext k
    rcases le_or_gt 0 k with hk | hk
    · lift k to ℕ using hk
      have h1 := hiter ω₁ k 0
      have h2 := hiter ω₂ k 0
      rw [zero_add] at h1 h2
      rw [h1, h2, h0]
    · lift -k to ℕ using (by omega) with m hm
      have hk_eq : k = -(m : ℤ) := by omega
      apply hinj.iterate m
      have h1 := hiter ω₁ m k
      have h2 := hiter ω₂ m k
      rw [hk_eq, neg_add_cancel] at h1 h2
      rw [hk_eq, ← h1, ← h2, h0]
  have hfin : Finite (TwoSidedMarkovSpace T) := Finite.of_injective _ hval_inj
  exact not_finite (TwoSidedMarkovSpace T)

private lemma concat_closed_walk {A : Type*} {T : A → A → Prop} {v₀ : A} {L₁ L₂ : ℕ}
    {w₁ : Fin (L₁ + 1) → A} {w₂ : Fin (L₂ + 1) → A}
    (hw₁ : IsMarkovWord T w₁) (hw₂ : IsMarkovWord T w₂)
    (h1_0 : w₁ 0 = v₀) (h1_end : w₁ (Fin.last L₁) = v₀)
    (h2_0 : w₂ 0 = v₀) (h2_end : w₂ (Fin.last L₂) = v₀) :
    let w : Fin (L₁ + L₂ + 1) → A := fun j ↦
      if h : j.1 < L₁ then w₁ ⟨j.1, Nat.lt_succ_of_lt h⟩ else w₂ ⟨j.1 - L₁, by omega⟩
    IsMarkovWord T w ∧ w 0 = v₀ ∧ w (Fin.last (L₁ + L₂)) = v₀ := by
  intro w
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · dsimp only [w]
    by_cases h1 : j.1 + 1 < L₁
    · have h0 : j.1 < L₁ := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_left h0, dite_eq_left h1]
      exact hw₁ ⟨j.1, h0⟩
    · by_cases h0 : j.1 < L₁
      · simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_left h0, dite_eq_right h1]
        have heq1 : (⟨j.1, Nat.lt_succ_of_lt h0⟩ : Fin (L₁ + 1)) =
            (⟨j.1, h0⟩ : Fin L₁).castSucc := rfl
        have heq2 : (⟨j.1 + 1 - L₁, by omega⟩ : Fin (L₂ + 1)) = 0 := by ext; dsimp; omega
        rw [heq2, h2_0, ← h1_end]
        have heq3 : Fin.last L₁ = (⟨j.1, h0⟩ : Fin L₁).succ := by ext; dsimp; omega
        rw [heq1, heq3]
        exact hw₁ ⟨j.1, h0⟩
      · simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_right h0, dite_eq_right h1]
        have heq : (⟨j.1 + 1 - L₁, by omega⟩ : Fin (L₂ + 1)) =
            (⟨j.1 - L₁, by omega⟩ : Fin L₂).succ := by
          ext; dsimp; omega
        rw [heq]
        exact hw₂ ⟨j.1 - L₁, by omega⟩
  · dsimp only [w]
    split_ifs with h
    · exact h1_0
    · exact (congrArg w₂ (Fin.ext (by simp))).trans h2_0
  · dsimp only [w]
    simp only [Fin.val_last, dite_eq_right (by omega : ¬ L₁ + L₂ < L₁)]
    exact (congrArg w₂ (Fin.ext (by dsimp; omega))).trans h2_end

private lemma repeat_closed_walk {A : Type*} {T : A → A → Prop} {v₀ : A} {L : ℕ} (hL : 0 < L)
    {w : Fin (L + 1) → A} (hw : IsMarkovWord T w) (h0 : w 0 = v₀) (hend : w (Fin.last L) = v₀)
    (k : ℕ) :
    let u : Fin (k * L + 1) → A := fun j ↦
      if j.1 = k * L then v₀ else w ⟨j.1 % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩
    IsMarkovWord T u ∧ u 0 = v₀ ∧ u (Fin.last (k * L)) = v₀ := by
  intro u
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · dsimp only [u]
    simp only [Fin.val_castSucc, Fin.val_succ, ite_eq_right (by omega : j.1 ≠ k * L)]
    by_cases hmod : j.1 % L + 1 = L
    · by_cases hlast : j.1 + 1 = k * L
      · rw [ite_eq_left hlast, ← hend]
        have hstep := hw ⟨j.1 % L, Nat.mod_lt _ hL⟩
        have hsucc : (⟨j.1 % L, Nat.mod_lt _ hL⟩ : Fin L).succ = Fin.last L := by
          ext; dsimp; omega
        rwa [hsucc] at hstep
      · rw [ite_eq_right hlast]
        have hmod0 : (j.1 + 1) % L = 0 := by
          have hdiv : j.1 + 1 = (j.1 / L + 1) * L := by
            have h1 := Nat.div_add_mod j.1 L
            calc j.1 + 1 = L * (j.1 / L) + (j.1 % L + 1) := by omega
              _ = L * (j.1 / L) + L := by rw [hmod]
              _ = (j.1 / L + 1) * L := by ring
          rw [hdiv, Nat.mul_mod_left]
        have h0_eq : (⟨(j.1 + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩ : Fin (L + 1)) = 0 := by
          ext; exact hmod0
        rw [h0_eq, h0, ← hend]
        have hstep := hw ⟨j.1 % L, Nat.mod_lt _ hL⟩
        have hsucc : (⟨j.1 % L, Nat.mod_lt _ hL⟩ : Fin L).succ = Fin.last L := by
          ext; dsimp; omega
        rwa [hsucc] at hstep
    · have hnotlast : j.1 + 1 ≠ k * L := by
        intro h
        have h0' : (j.1 + 1) % L = 0 := by rw [h, Nat.mul_mod_left]
        have hlt : j.1 % L + 1 < L := by have := Nat.mod_lt j.1 hL; omega
        have : (j.1 + 1) % L = j.1 % L + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hlt]
        omega
      rw [ite_eq_right hnotlast]
      have hlt : j.1 % L + 1 < L := by have := Nat.mod_lt j.1 hL; omega
      have hmod_succ : (j.1 + 1) % L = j.1 % L + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hlt]
      have hsucc : (⟨(j.1 + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩ : Fin (L + 1)) =
          (⟨j.1 % L, Nat.mod_lt _ hL⟩ : Fin L).succ := by ext; exact hmod_succ
      rw [hsucc]
      exact hw ⟨j.1 % L, Nat.mod_lt _ hL⟩
  · dsimp only [u]
    split_ifs with h
    · rfl
    · simpa using h0
  · dsimp only [u]; simp

private lemma exists_aperiodic_pair_closed_walks {A : Type*} [Finite A]
    {T : A → A → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible)
    (hinf : Infinite (TwoSidedMarkovSpace T)) (v₀ : A) {L₀ : ℕ} {W₀ : Fin (L₀ + 1) → A}
    (hW₀ : IsMarkovWord T W₀) (hW₀0 : W₀ 0 = v₀) (hW₀e : W₀ (Fin.last L₀) = v₀) :
    ∃ (L : ℕ) (E₀ E₁ : Fin (L + 1) → A) (hL : 0 < L) (hL0 : L₀ ≤ L),
      IsMarkovWord T E₀ ∧ E₀ 0 = v₀ ∧ E₀ (Fin.last L) = v₀ ∧
      IsMarkovWord T E₁ ∧ E₁ 0 = v₀ ∧ E₁ (Fin.last L) = v₀ ∧
      (∃ j : Fin L, E₀ j.castSucc ≠ E₁ j.castSucc) ∧
      (∀ t : ℕ, 0 < t → t < L →
        ∃ i : Fin L, E₀ ⟨(i.1 + t) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩ ≠ E₀ i.castSucc) ∧
      (∀ k : Fin L₀, E₀ ⟨k.1, by omega⟩ = W₀ k.castSucc) := by
  obtain ⟨a, b₁, b₂, hTab₁, hTab₂, hbne⟩ := exists_branching_vertex_of_infinite hirr hinf
  obtain ⟨r₁, p₁, hr₁, hp₁, hp₁0, hp₁e⟩ := exists_walk_of_isIrreducible hirr v₀ a
  obtain ⟨r₂, p₂, hr₂, hp₂, hp₂0, hp₂e⟩ := exists_walk_of_isIrreducible hirr b₁ v₀
  obtain ⟨r₃, p₃, hr₃, hp₃, hp₃0, hp₃e⟩ := exists_walk_of_isIrreducible hirr b₂ v₀
  let mkLoop : ∀ {b : A} {r : ℕ} (p : Fin (r + 1) → A), T a b → IsMarkovWord T p →
      p 0 = b → p (Fin.last r) = v₀ →
      {c : Fin (r₁ + 1 + r + 1) → A // IsMarkovWord T c ∧ c 0 = v₀ ∧ c (Fin.last _) = v₀ ∧
        c ⟨r₁ + 1, by omega⟩ = b} := fun {b r} p hTab hp hp0 hpe ↦
    ⟨fun j ↦ if h : j.1 ≤ r₁ then p₁ ⟨j.1, by omega⟩ else p ⟨j.1 - (r₁ + 1), by omega⟩, by
      refine ⟨fun j ↦ ?_, ?_, ?_, ?_⟩
      · by_cases h1 : j.1 + 1 ≤ r₁
        · have h0 : j.1 ≤ r₁ := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_left h0, dite_eq_left h1]
          exact hp₁ ⟨j.1, by omega⟩
        · by_cases h0 : j.1 ≤ r₁
          · simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_left h0, dite_eq_right h1]
            have heq1 : (⟨j.1, by omega⟩ : Fin (r₁ + 1)) = Fin.last r₁ := by ext; dsimp; omega
            have heq2 : (⟨j.1 + 1 - (r₁ + 1), by omega⟩ : Fin (r + 1)) = 0 := by ext; dsimp; omega
            rw [heq1, hp₁e, heq2, hp0]; exact hTab
          · simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_right h0, dite_eq_right h1]
            have heq : (⟨j.1 + 1 - (r₁ + 1), by omega⟩ : Fin (r + 1)) =
                (⟨j.1 - (r₁ + 1), by omega⟩ : Fin r).succ := by ext; dsimp; omega
            rw [heq]; exact hp ⟨j.1 - (r₁ + 1), by omega⟩
      · dsimp only
        split_ifs with h
        · exact hp₁0
        · exact absurd (Nat.zero_le r₁) h
      · simp only [Fin.val_last, dite_eq_right (by omega : ¬ r₁ + 1 + r ≤ r₁)]
        exact (congrArg p (Fin.ext (by dsimp; omega))).trans hpe
      · simp only [dite_eq_right (by omega : ¬ r₁ + 1 ≤ r₁)]
        exact (congrArg p (Fin.ext (by dsimp; omega))).trans hp0⟩
  let A₁ := mkLoop p₂ hTab₁ hp₂ hp₂0 hp₂e
  let A₂ := mkLoop p₃ hTab₂ hp₃ hp₃0 hp₃e
  set L₁ : ℕ := r₁ + 1 + r₂
  set L₂ : ℕ := r₁ + 1 + r₃
  have hL₁ : 0 < L₁ := by omega
  have hL₂ : 0 < L₂ := by omega
  let R₁ := repeat_closed_walk hL₁ A₁.2.1 A₁.2.2.1 A₁.2.2.2.1 L₂
  let R₂ := repeat_closed_walk hL₂ A₂.2.1 A₂.2.2.1 A₂.2.2.2.1 L₁
  set Lc : ℕ := L₂ * L₁
  have hLc : 0 < Lc := Nat.mul_pos hL₂ hL₁
  have hLc_ge : r₁ + 1 < Lc := by
    have hL₁_ge : r₁ + 2 ≤ L₁ := by omega
    have hL₂_ge : r₁ + 2 ≤ L₂ := by omega
    calc
      r₁ + 1 < (r₁ + 2) * 1 := by omega
      _ ≤ L₂ * L₁ := Nat.mul_le_mul hL₂_ge (by omega : 1 ≤ L₁)
  let C₀ : Fin (Lc + 1) → A := fun j ↦
    if j.1 = Lc then v₀ else A₁.1 ⟨j.1 % L₁, Nat.lt_succ_of_lt (Nat.mod_lt _ hL₁)⟩
  let C₁ : Fin (Lc + 1) → A := fun j ↦
    if j.1 = Lc then v₀ else A₂.1 ⟨j.1 % L₂, Nat.lt_succ_of_lt (Nat.mod_lt _ hL₂)⟩
  have hC₀ : IsMarkovWord T C₀ ∧ C₀ 0 = v₀ ∧ C₀ (Fin.last Lc) = v₀ := R₁
  have hC₁ : IsMarkovWord T C₁ ∧ C₁ 0 = v₀ ∧ C₁ (Fin.last Lc) = v₀ := by
    have hEq : L₁ * L₂ = Lc := mul_comm L₁ L₂
    have hR2 : ∀ j : Fin Lc, T (C₁ j.castSucc) (C₁ j.succ) := fun j ↦ by
      have h := R₂.1 ⟨j.1, hEq.symm ▸ j.2⟩
      simpa only [C₁, Fin.val_castSucc, Fin.val_succ, hEq] using h
    have h0 : C₁ 0 = v₀ := by
      dsimp only [C₁]
      rw [Fin.val_zero, ite_eq_right (Nat.ne_of_lt hLc)]
      exact (congrArg A₂.1 (Fin.ext (Nat.zero_mod L₂))).trans A₂.2.2.1
    exact ⟨hR2, h0, by dsimp [C₁]; simp⟩
  have hC_ne : C₀ ⟨r₁ + 1, by omega⟩ ≠ C₁ ⟨r₁ + 1, by omega⟩ := by
    dsimp [C₀, C₁]
    have hneL : r₁ + 1 ≠ Lc := by omega
    rw [ite_eq_right hneL, ite_eq_right hneL]
    have hm1 : (r₁ + 1) % L₁ = r₁ + 1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (r₁ + 1) % L₂ = r₁ + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : A₁.1 ⟨(r₁ + 1) % L₁, Nat.lt_succ_of_lt (Nat.mod_lt _ hL₁)⟩ = b₁ := by
      have hidx : (⟨(r₁ + 1) % L₁, Nat.lt_succ_of_lt (Nat.mod_lt _ hL₁)⟩ : Fin (L₁ + 1)) =
          ⟨r₁ + 1, by omega⟩ := Fin.ext hm1
      rw [hidx]; exact A₁.2.2.2.2
    have h2 : A₂.1 ⟨(r₁ + 1) % L₂, Nat.lt_succ_of_lt (Nat.mod_lt _ hL₂)⟩ = b₂ := by
      have hidx : (⟨(r₁ + 1) % L₂, Nat.lt_succ_of_lt (Nat.mod_lt _ hL₂)⟩ : Fin (L₂ + 1)) =
          ⟨r₁ + 1, by omega⟩ := Fin.ext hm2
      rw [hidx]; exact A₂.2.2.2.2
    rw [h1, h2]; exact hbne
  set L' : ℕ := L₀ + Lc
  have hL' : 0 < L' := by omega
  let C₀' : Fin (L' + 1) → A := fun j ↦
    if h : j.1 < L₀ then W₀ ⟨j.1, Nat.lt_succ_of_lt h⟩ else C₀ ⟨j.1 - L₀, by omega⟩
  let C₁' : Fin (L' + 1) → A := fun j ↦
    if h : j.1 < L₀ then W₀ ⟨j.1, Nat.lt_succ_of_lt h⟩ else C₁ ⟨j.1 - L₀, by omega⟩
  have hC₀' := concat_closed_walk hW₀ hC₀.1 hW₀0 hW₀e hC₀.2.1 hC₀.2.2
  have hC₁' := concat_closed_walk hW₀ hC₁.1 hW₀0 hW₀e hC₁.2.1 hC₁.2.2
  have hC'_ne : ∃ j : Fin L', C₀' j.castSucc ≠ C₁' j.castSucc := by
    refine ⟨⟨L₀ + (r₁ + 1), by omega⟩, ?_⟩
    dsimp [C₀', C₁']
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    have hidx : (⟨L₀ + (r₁ + 1) - L₀, by omega⟩ : Fin (Lc + 1)) = ⟨r₁ + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]; exact hC_ne
  set L : ℕ := 4 * L'
  have hL : 0 < L := by omega
  let P3 : Fin (3 * L' + 1) → A := fun j ↦
    if j.1 = 3 * L' then v₀ else C₀' ⟨j.1 % L', Nat.lt_succ_of_lt (Nat.mod_lt _ hL')⟩
  have hP3 := repeat_closed_walk hL' hC₀'.1 hC₀'.2.1 hC₀'.2.2 3
  let E₀ : Fin (L + 1) → A := fun j ↦
    if h : j.1 < 3 * L' then P3 ⟨j.1, Nat.lt_succ_of_lt h⟩ else C₁' ⟨j.1 - 3 * L', by omega⟩
  let E₁ : Fin (L + 1) → A := fun j ↦
    if h : j.1 < 3 * L' then P3 ⟨j.1, Nat.lt_succ_of_lt h⟩ else C₀' ⟨j.1 - 3 * L', by omega⟩
  have hE₀ := concat_closed_walk hP3.1 hC₁'.1 hP3.2.1 hP3.2.2 hC₁'.2.1 hC₁'.2.2
  have hE₁ := concat_closed_walk hP3.1 hC₀'.1 hP3.2.1 hP3.2.2 hC₀'.2.1 hC₀'.2.2
  have hL0_le : L₀ ≤ L := by dsimp [L, L']; omega
  refine ⟨L, E₀, E₁, hL, hL0_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; exact hE₀.1 ⟨j.1, by dsimp [L, L'] at j ⊢; omega⟩
  · exact hE₀.2.1
  · dsimp only [E₀]
    simp only [Fin.val_last, dite_eq_right (by omega : ¬ L < 3 * L')]
    exact (congrArg C₁' (Fin.ext (by dsimp [L]; omega))).trans hC₁'.2.2
  · intro j; exact hE₁.1 ⟨j.1, by dsimp [L, L'] at j ⊢; omega⟩
  · exact hE₁.2.1
  · dsimp only [E₁]
    simp only [Fin.val_last, dite_eq_right (by omega : ¬ L < 3 * L')]
    exact (congrArg C₀' (Fin.ext (by dsimp [L]; omega))).trans hC₀'.2.2
  · rcases hC'_ne with ⟨j, hj⟩
    refine ⟨⟨3 * L' + j.1, by omega⟩, ?_⟩
    dsimp [E₀, E₁]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    have hidx : (⟨3 * L' + j.1 - 3 * L', by omega⟩ : Fin (L' + 1)) = j.castSucc :=
      Fin.ext (by dsimp; omega)
    rw [hidx]; exact hj.symm
  · intro t ht0 htL
    by_contra hper
    push Not at hper
    set d : ℕ := Nat.gcd t L
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left L ht0
    have hd_dvd : d ∣ L := Nat.gcd_dvd_right t L
    have hd_lt : d < L := lt_of_le_of_lt (Nat.gcd_le_left L ht0) htL
    have hd_le_2L' : d ≤ 2 * L' := by
      rcases hd_dvd with ⟨q, hq⟩
      have hL_eq : L = 4 * L' := rfl
      have hq2 : 2 ≤ q := by nlinarith
      nlinarith
    have hE₀_per_d : ∀ (i : ℕ) (hi : i < L),
        E₀ ⟨(i + d) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩ = E₀ ⟨i, Nat.lt_succ_of_lt hi⟩ := by
      have hper_mul : ∀ (k : ℕ) (i : ℕ) (hi : i < L),
          E₀ ⟨(i + k * t) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩ =
            E₀ ⟨i, Nat.lt_succ_of_lt hi⟩ := by
        intro k
        induction k with
        | zero =>
          intro i hi
          have hfin : (⟨(i + 0 * t) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩ : Fin (L + 1)) =
              ⟨i, Nat.lt_succ_of_lt hi⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hi])
          rw [hfin]
        | succ k ih =>
          intro i hi
          have hmod_eq : (i + (k + 1) * t) % L = ((i + k * t) % L + t) % L := by
            rw [Nat.add_mul, one_mul, ← add_assoc, Nat.add_mod (i + k * t) t L,
              Nat.add_mod ((i + k * t) % L) t L, Nat.mod_mod]
          have hfin : (⟨(i + (k + 1) * t) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩ : Fin (L + 1)) =
              ⟨((i + k * t) % L + t) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩ :=
            Fin.ext hmod_eq
          rw [hfin]
          exact (hper ⟨(i + k * t) % L, Nat.mod_lt _ hL⟩).trans (ih i hi)
      have hbez : ∃ a : ℕ, (a * t) % L = d := by
        have hg := Nat.gcd_eq_gcd_ab t L
        let aZ : ℤ := Nat.gcdA t L % (L : ℤ)
        have ha_nn : 0 ≤ aZ := Int.emod_nonneg _ (Nat.cast_pos.mpr hL).ne'
        refine ⟨aZ.toNat, ?_⟩
        have ha_cast : (aZ.toNat : ℤ) = aZ := Int.toNat_of_nonneg ha_nn
        have hmod : ((aZ.toNat * t : ℕ) : ℤ) % (L : ℤ) = (d : ℤ) := by
          have h1 : ((aZ.toNat * t : ℕ) : ℤ) % (L : ℤ) = (d : ℤ) % (L : ℤ) := by
            rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
            have hdiv := Int.emod_add_mul_ediv (Nat.gcdA t L) (L : ℤ)
            refine Int.emod_eq_zero_of_dvd
              ⟨-((Nat.gcdA t L / (L : ℤ)) * (t : ℤ) + Nat.gcdB t L), ?_⟩
            dsimp [d, aZ] at hg ha_cast ⊢
            nlinarith
          rw [h1, Int.emod_eq_of_lt (Nat.cast_nonneg d) (by exact_mod_cast hd_lt)]
        exact_mod_cast hmod
      rcases hbez with ⟨a, ha⟩
      intro i hi
      have hmod_eq : (i + d) % L = (i + a * t) % L := by
        rw [Nat.add_mod ((i : ℕ)) d L, ← ha]
        calc
          (i % L + (a * t % L) % L) % L = (i % L + (a * t) % L) % L := by rw [Nat.mod_mod]
          _ = (i + a * t) % L := (Nat.add_mod i (a * t) L).symm
      have hfin : (⟨(i + d) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩ : Fin (L + 1)) =
          ⟨(i + a * t) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩ := Fin.ext hmod_eq
      rw [hfin]
      exact hper_mul a i hi
    have hE₀_first3 : ∀ (m : ℕ) (hm : m < 3 * L'),
        E₀ ⟨m, Nat.lt_succ_of_lt (by omega)⟩ =
          C₀' ⟨m % L', Nat.lt_succ_of_lt (Nat.mod_lt _ hL')⟩ := fun m hm ↦ by
      dsimp [E₀, P3]; rw [dite_eq_left hm, ite_eq_right (by omega)]
    have hC₀'_per : ∀ (i : ℕ) (hi : i < L'),
        C₀' ⟨(i + d) % L', Nat.lt_succ_of_lt (Nat.mod_lt _ hL')⟩ =
          C₀' ⟨i, Nat.lt_succ_of_lt hi⟩ := by
      intro i hi
      have hiL : i < L := by omega
      have h1 := hE₀_per_d i hiL
      have hlt_L : i + d < L := by omega
      have hfin : (⟨(i + d) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩ : Fin (L + 1)) =
          ⟨i + d, Nat.lt_succ_of_lt hlt_L⟩ := Fin.ext (Nat.mod_eq_of_lt hlt_L)
      rw [hfin, hE₀_first3 (i + d) (by omega), hE₀_first3 i (by omega)] at h1
      have hfin_i : (⟨i % L', Nat.lt_succ_of_lt (Nat.mod_lt _ hL')⟩ : Fin (L' + 1)) =
          ⟨i, Nat.lt_succ_of_lt hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
      rwa [hfin_i] at h1
    rcases hC'_ne with ⟨j, hj⟩
    have hstep1 := hE₀_per_d (3 * L' + j.1 - d) (by omega)
    have hadd_eq : (3 * L' + j.1 - d + d) % L = 3 * L' + j.1 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
    have hLHS : E₀ ⟨(3 * L' + j.1 - d + d) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩ =
        C₁' j.castSucc := by
      have hfin : (⟨(3 * L' + j.1 - d + d) % L,
          Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩ : Fin (L + 1)) =
          ⟨3 * L' + j.1, by omega⟩ := Fin.ext hadd_eq
      rw [hfin]; dsimp [E₀]; rw [dite_eq_right (by omega)]
      congr 1; ext; dsimp; omega
    have hRHS : E₀ ⟨3 * L' + j.1 - d, by omega⟩ = C₀' j.castSucc := by
      have hsub_back : ∀ m : ℕ, 3 * L' + j.1 - m * d < 3 * L' →
          E₀ ⟨3 * L' + j.1 - d, by omega⟩ = C₀' j.castSucc := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ m ih =>
          intro hlt
          by_cases hprev : 3 * L' + j.1 - m * d < 3 * L'
          · exact ih hprev
          · have hge_md : 3 * L' ≤ 3 * L' + j.1 - m * d := by omega
            have hmd_le_j : m * d ≤ j.1 := by omega
            have hm1_le : (m + 1) * d ≤ 3 * L' + j.1 := by
              have : (m + 1) * d = m * d + d := by ring
              omega
            have hwalk : ∀ (r : ℕ), 1 ≤ r → (hrm : r ≤ m + 1) →
                E₀ ⟨3 * L' + j.1 - d, by omega⟩ =
                  E₀ ⟨3 * L' + j.1 - r * d, by
                    have : r * d ≤ (m + 1) * d := Nat.mul_le_mul_right d hrm
                    omega⟩ := by
              intro r hr1 hrm
              induction r with
              | zero => omega
              | succ r ihr =>
                rcases Nat.eq_zero_or_pos r with rfl | hr_pos
                · simp
                · have hprev_eq := ihr hr_pos (by omega)
                  have hle_rd : (r + 1) * d ≤ 3 * L' + j.1 := by
                    have : (r + 1) * d ≤ (m + 1) * d := Nat.mul_le_mul_right d hrm
                    omega
                  have hstep := hE₀_per_d (3 * L' + j.1 - (r + 1) * d) (by omega)
                  have hadd : (3 * L' + j.1 - (r + 1) * d + d) % L = 3 * L' + j.1 - r * d := by
                    have h1 : (r + 1) * d = r * d + d := by ring
                    rw [show 3 * L' + j.1 - (r + 1) * d + d = 3 * L' + j.1 - r * d by omega,
                      Nat.mod_eq_of_lt (by omega)]
                  have hfin : (⟨(3 * L' + j.1 - (r + 1) * d + d) % L,
                      Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩ : Fin (L + 1)) =
                      ⟨3 * L' + j.1 - r * d, by omega⟩ := Fin.ext hadd
                  rw [hfin] at hstep
                  exact hprev_eq.trans hstep
            have hC₀'_per_mul : ∀ (r : ℕ) (i : ℕ) (hi : i < L'),
                C₀' ⟨(i + r * d) % L', Nat.lt_succ_of_lt (Nat.mod_lt _ hL')⟩ =
                  C₀' ⟨i, Nat.lt_succ_of_lt hi⟩ := by
              intro r
              induction r with
              | zero =>
                intro i hi
                have hfin : (⟨(i + 0 * d) % L', Nat.lt_succ_of_lt (Nat.mod_lt _ hL')⟩ :
                    Fin (L' + 1)) = ⟨i, Nat.lt_succ_of_lt hi⟩ :=
                  Fin.ext (by simp [Nat.mod_eq_of_lt hi])
                rw [hfin]
              | succ r ihr =>
                intro i hi
                have hmod : (i + (r + 1) * d) % L' = ((i + r * d) % L' + d) % L' := by
                  rw [Nat.add_mul, one_mul, ← add_assoc, Nat.add_mod (i + r * d) d L',
                    Nat.add_mod ((i + r * d) % L') d L', Nat.mod_mod]
                have hfin : (⟨(i + (r + 1) * d) % L', Nat.lt_succ_of_lt (Nat.mod_lt _ hL')⟩ :
                    Fin (L' + 1)) = ⟨((i + r * d) % L' + d) % L',
                    Nat.lt_succ_of_lt (Nat.mod_lt _ hL')⟩ := Fin.ext hmod
                rw [hfin]
                exact (hC₀'_per ((i + r * d) % L') (Nat.mod_lt _ hL')).trans (ihr i hi)
            rw [hwalk (m + 1) (by omega) le_rfl, hE₀_first3 (3 * L' + j.1 - (m + 1) * d) hlt]
            set x0 : ℕ := 3 * L' + j.1 - (m + 1) * d
            have hstep_c := hC₀'_per_mul (m + 1) (x0 % L') (Nat.mod_lt _ hL')
            have h2 : (x0 % L' + (m + 1) * d) % L' = j.1 := by
              calc (x0 % L' + (m + 1) * d) % L'
                  = (x0 % L' % L' + ((m + 1) * d) % L') % L' := Nat.add_mod _ _ _
                _ = (x0 % L' + ((m + 1) * d) % L') % L' := by rw [Nat.mod_mod]
                _ = (x0 + (m + 1) * d) % L' := (Nat.add_mod _ _ _).symm
                _ = (3 * L' + j.1) % L' := by rw [Nat.sub_add_cancel hm1_le]
                _ = j.1 := by
                    rw [show 3 * L' + j.1 = j.1 + L' * 3 by ring, Nat.add_mul_mod_self_left,
                      Nat.mod_eq_of_lt j.2]
            rw [← hstep_c]
            congr 1; ext; exact h2
      refine hsub_back (j.1 + 1) ?_
      have hge1 : j.1 + 1 ≤ (j.1 + 1) * d := Nat.le_mul_of_pos_right _ hd_pos
      omega
    exact hj (hRHS.symm.trans (hstep1.symm.trans hLHS))
  · intro k
    have hk3 : k.1 < 3 * L' := by dsimp [L']; omega
    dsimp [E₀, P3]
    rw [dite_eq_left hk3, ite_eq_right (by omega)]
    have hidx : (⟨k.1 % L', Nat.lt_succ_of_lt (Nat.mod_lt _ hL')⟩ : Fin (L' + 1)) =
        ⟨k.1, by dsimp [L']; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by dsimp [L']; omega))
    rw [hidx]
    dsimp [C₀']
    rw [dite_eq_left k.2]
    rfl

private lemma exists_cover_closed_walk {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {T : A → A → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible)
    (v₀ : A) (n₀ : ℕ) :
    ∃ (L₀ : ℕ) (W₀ : Fin (L₀ + 1) → A),
      IsMarkovWord T W₀ ∧ W₀ 0 = v₀ ∧ W₀ (Fin.last L₀) = v₀ ∧
      ∀ (u : List A) (hu : u ∈ (twoSidedMarkovSubshift T).biLanguageOfLength n₀),
        ∃ (pos : ℕ) (hpos : pos + n₀ ≤ L₀),
          ∀ k : Fin n₀, W₀ ⟨pos + k.1, by omega⟩ = u[k.1]'(by
            have := Subshift.length_eq_of_mem_biLanguageOfLength hu; omega) := by
  classical
  have hfin : ((twoSidedMarkovSubshift T).biLanguageOfLength n₀).Finite :=
    Subshift.biLanguageOfLength_finite (twoSidedMarkovSubshift T) n₀
  let words : List (List A) := hfin.toFinset.toList
  suffices hgen : ∀ (ws : List (List A)),
      (∀ u ∈ ws, u ∈ (twoSidedMarkovSubshift T).biLanguageOfLength n₀) →
      ∃ (L₀ : ℕ) (W₀ : Fin (L₀ + 1) → A),
        IsMarkovWord T W₀ ∧ W₀ 0 = v₀ ∧ W₀ (Fin.last L₀) = v₀ ∧
        ∀ u ∈ ws, ∃ (pos : ℕ) (hpos : pos + n₀ ≤ L₀),
          ∀ (k : Fin n₀) (hk : k.1 < u.length), W₀ ⟨pos + k.1, by omega⟩ = u[k.1]'hk by
    obtain ⟨L₀, W₀, hW₀, h0, he, hcov⟩ := hgen words fun u hu ↦
      hfin.mem_toFinset.mp (Finset.mem_toList.mp hu)
    refine ⟨L₀, W₀, hW₀, h0, he, fun u hu ↦ ?_⟩
    obtain ⟨pos, hpos, hmatch⟩ := hcov u (Finset.mem_toList.mpr (hfin.mem_toFinset.mpr hu))
    exact ⟨pos, hpos, fun k ↦ hmatch k (by
      have := Subshift.length_eq_of_mem_biLanguageOfLength hu
      omega)⟩
  intro ws
  induction ws with
  | nil =>
    intro _
    exact ⟨0, fun _ ↦ v₀, fun j ↦ j.elim0, rfl, rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons u ws ih =>
    intro hmem
    obtain ⟨L₁, W₁, hW₁, h10, h1e, hcov₁⟩ := ih fun w hw ↦ hmem w (List.mem_cons_of_mem u hw)
    have hu := hmem u List.mem_cons_self
    have hu_len : u.length = n₀ := Subshift.length_eq_of_mem_biLanguageOfLength hu
    rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
    · refine ⟨L₁, W₁, hW₁, h10, h1e, fun w hw ↦ ?_⟩
      rcases List.mem_cons.mp hw with rfl | hws
      · exact ⟨0, Nat.zero_le _, fun k ↦ k.elim0⟩
      · exact hcov₁ w hws
    · obtain ⟨ω, hω_mem, a, ha⟩ := hu
      have hω_adm : IsTwoSidedMarkovAdmissible T ω := hω_mem
      have hu_get : ∀ k : Fin n₀, u[k.1]'(by omega) = ω (a + (k.1 : ℤ)) := fun k ↦ by
        have hk := congrArg (·[k.1]?) ha
        have hk_lt_bi : k.1 < (InfiniteWord.biSlice ω a n₀).length := by
          rw [InfiniteWord.length_biSlice]; exact k.2
        rw [List.getElem?_eq_getElem hk_lt_bi, List.getElem?_eq_getElem (by omega : k.1 < u.length),
          InfiniteWord.getElem_biSlice] at hk
        exact (Option.some.inj hk).symm
      obtain ⟨r₁, p₁, hr₁, hp₁, hp₁0, hp₁e⟩ := exists_walk_of_isIrreducible hirr v₀ (ω a)
      obtain ⟨r₂, p₂, hr₂, hp₂, hp₂0, hp₂e⟩ :=
        exists_walk_of_isIrreducible hirr (ω (a + (n₀ : ℤ))) v₀
      let Lu : ℕ := r₁ + n₀ + r₂
      let Wu : Fin (Lu + 1) → A := fun j ↦
        if h1 : j.1 < r₁ then p₁ ⟨j.1, Nat.lt_succ_of_lt h1⟩
        else if h2 : j.1 < r₁ + n₀ then ω (a + ((j.1 - r₁ : ℕ) : ℤ))
        else p₂ ⟨j.1 - (r₁ + n₀), by omega⟩
      have hWu : IsMarkovWord T Wu ∧ Wu 0 = v₀ ∧ Wu (Fin.last Lu) = v₀ := by
        refine ⟨fun j ↦ ?_, ?_, ?_⟩
        · dsimp only [Wu]
          by_cases h1 : j.1 + 1 < r₁
          · have h0 : j.1 < r₁ := by omega
            simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_left h0, dite_eq_left h1]
            exact hp₁ ⟨j.1, h0⟩
          · by_cases h0 : j.1 < r₁
            · simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_left h0, dite_eq_right h1,
                dite_eq_left (by omega : j.1 + 1 < r₁ + n₀)]
              have heq2 : (⟨j.1, h0⟩ : Fin r₁).succ = Fin.last r₁ := by ext; dsimp; omega
              have hstep := hp₁ ⟨j.1, h0⟩
              rw [heq2, hp₁e] at hstep
              have hfin1 : (⟨j.1, Nat.lt_succ_of_lt h0⟩ : Fin (r₁ + 1)) =
                  (⟨j.1, h0⟩ : Fin r₁).castSucc := rfl
              rw [hfin1]
              simpa only [show j.1 + 1 - r₁ = 0 by omega, Nat.cast_zero, add_zero] using hstep
            · by_cases h3 : j.1 + 1 < r₁ + n₀
              · simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_right h0,
                  dite_eq_left (by omega : j.1 < r₁ + n₀), dite_eq_right h1, dite_eq_left h3]
                rw [show a + ((j.1 + 1 - r₁ : ℕ) : ℤ) = (a + ((j.1 - r₁ : ℕ) : ℤ)) + 1 by omega]
                exact hω_adm _
              · by_cases h2 : j.1 < r₁ + n₀
                · simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_right h0, dite_eq_left h2,
                    dite_eq_right h1, dite_eq_right h3]
                  have heq : (⟨j.1 + 1 - (r₁ + n₀), by omega⟩ : Fin (r₂ + 1)) = 0 := by
                    ext; dsimp; omega
                  rw [heq, hp₂0, show a + (n₀ : ℤ) = (a + ((j.1 - r₁ : ℕ) : ℤ)) + 1 by omega]
                  exact hω_adm _
                · simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_right h0, dite_eq_right h2,
                    dite_eq_right h1, dite_eq_right h3]
                  have heq : (⟨j.1 + 1 - (r₁ + n₀), by omega⟩ : Fin (r₂ + 1)) =
                      (⟨j.1 - (r₁ + n₀), by omega⟩ : Fin r₂).succ := by ext; dsimp; omega
                  rw [heq]
                  exact hp₂ ⟨j.1 - (r₁ + n₀), by omega⟩
        · dsimp only [Wu]
          split_ifs with h1 h2
          · exact hp₁0
          · exact absurd hr₁ h1
          · exact absurd hr₁ h1
        · dsimp only [Wu]
          simp only [Fin.val_last, dite_eq_right (by dsimp [Lu]; omega : ¬ Lu < r₁),
            dite_eq_right (by dsimp [Lu]; omega : ¬ Lu < r₁ + n₀)]
          exact (congrArg p₂ (Fin.ext (by dsimp [Lu]; omega))).trans hp₂e
      let W : Fin (L₁ + Lu + 1) → A := fun j ↦
        if h : j.1 < L₁ then W₁ ⟨j.1, Nat.lt_succ_of_lt h⟩ else Wu ⟨j.1 - L₁, by omega⟩
      have hW := concat_closed_walk hW₁ hWu.1 h10 h1e hWu.2.1 hWu.2.2
      refine ⟨L₁ + Lu, W, hW.1, hW.2.1, hW.2.2, fun w hw ↦ ?_⟩
      rcases List.mem_cons.mp hw with rfl | hws
      · refine ⟨L₁ + r₁, by dsimp [Lu]; omega, fun k hk ↦ ?_⟩
        dsimp only [W, Wu]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega),
          show L₁ + r₁ + k.1 - L₁ - r₁ = k.1 by omega, hu_get k]
      · obtain ⟨pos, hpos, hmatch⟩ := hcov₁ w hws
        refine ⟨pos, by omega, fun k hk ↦ ?_⟩
        dsimp only [W]
        rw [dite_eq_left (by omega)]
        exact hmatch k hk

/-- **Density of universal regular Toeplitz subshifts in infinite irreducible SFTs**:
for every finite discrete alphabet `A`, irreducible transition relation `T` with infinite
`TwoSidedMarkovSpace T`, and word length `n₀`, there exists a `T`-admissible universal regular
Toeplitz sequence `z` whose orbit closure contains every length-`n₀` admissible word of
`twoSidedMarkovSubshift T`. -/
theorem exists_universalRegularToeplitz_in_markov {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {T : A → A → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible)
    (hinf : Infinite (TwoSidedMarkovSpace T)) (n₀ : ℕ) :
    ∃ z : ℤ → A, IsTwoSidedMarkovAdmissible T z ∧ IsUniversalRegularToeplitzSeq z ∧
      (Subshift.hull ({z} : Set (ℤ → A))).biLanguageOfLength n₀ =
        (twoSidedMarkovSubshift T).biLanguageOfLength n₀ := by
  classical
  cases nonempty_fintype A
  obtain ⟨ω₀⟩ := hinf.nonempty
  set v₀ : A := ω₀.1 0
  obtain ⟨L₀, W₀, hW₀, hW₀0, hW₀e, hW₀_cov⟩ := exists_cover_closed_walk hirr v₀ n₀
  obtain ⟨L, E₀, E₁, hL, hL₀L, hE₀, hE₀0, hE₀e, hE₁, hE₁0, hE₁e, ⟨j₀, hj₀⟩, hE₀_aper, hE₀_W₀⟩ :=
    exists_aperiodic_pair_closed_walks hirr hinf v₀ hW₀ hW₀0 hW₀e
  have hLz : (0 : ℤ) < L := Nat.cast_pos.mpr hL
  let z : ℤ → A := fun n ↦
    let idx : Fin (L + 1) :=
      ⟨(n % (L : ℤ)).toNat, Nat.lt_succ_of_lt (by
        have := Int.emod_lt_of_pos n hLz; have := Int.emod_nonneg n hLz.ne'; omega)⟩
    if univToeplitzBool (n / (L : ℤ)) then E₁ idx else E₀ idx
  have hz_block : ∀ (k : ℤ) (i : ℕ) (hi : i < L),
      z (k * (L : ℤ) + (i : ℤ)) =
        if univToeplitzBool k then E₁ ⟨i, by omega⟩ else E₀ ⟨i, by omega⟩ := by
    intro k i hi
    have hdiv : (k * (L : ℤ) + (i : ℤ)) / (L : ℤ) = k := by
      rw [mul_comm k (L : ℤ), Int.mul_add_ediv_left _ _ hLz.ne',
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg i) (by exact_mod_cast hi), add_zero]
    have hmod : ((k * (L : ℤ) + (i : ℤ)) % (L : ℤ)).toNat = i := by
      rw [Int.mul_add_emod_self_right,
        Int.emod_eq_of_lt (Nat.cast_nonneg i) (by exact_mod_cast hi), Int.toNat_natCast]
    dsimp only [z]
    rw [hdiv]
    split_ifs <;> (congr 1; ext; exact hmod)
  have hz_adm : IsTwoSidedMarkovAdmissible T z := by
    intro n
    set k : ℤ := n / (L : ℤ)
    set i : ℕ := (n % (L : ℤ)).toNat
    have hi_lt : i < L := by
      have := Int.emod_lt_of_pos n hLz; have := Int.emod_nonneg n hLz.ne'; omega
    have hn_eq : n = k * (L : ℤ) + (i : ℤ) := by
      have h1 := Int.emod_add_mul_ediv n (L : ℤ)
      have h2 : (i : ℤ) = n % (L : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg n hLz.ne')
      linarith
    rw [hn_eq, hz_block k i hi_lt]
    by_cases hlast : i + 1 < L
    · rw [show k * (L : ℤ) + (i : ℤ) + 1 = k * (L : ℤ) + ((i + 1 : ℕ) : ℤ) by push_cast; ring,
        hz_block k (i + 1) hlast]
      split_ifs
      · exact hE₁ ⟨i, hi_lt⟩
      · exact hE₀ ⟨i, hi_lt⟩
    · have hi_eq : i + 1 = L := by omega
      rw [show k * (L : ℤ) + (i : ℤ) + 1 = (k + 1) * (L : ℤ) + ((0 : ℕ) : ℤ) by
        push_cast; linarith [show (i : ℤ) + 1 = (L : ℤ) by exact_mod_cast hi_eq],
        hz_block (k + 1) 0 hL]
      have h0_eq :
          (if univToeplitzBool (k + 1) then E₁ ⟨0, by omega⟩ else E₀ ⟨0, by omega⟩) = v₀ := by
        split_ifs <;> [exact hE₁0; exact hE₀0]
      rw [h0_eq]
      have hsucc : (⟨i, hi_lt⟩ : Fin L).succ = Fin.last L := by ext; dsimp; omega
      split_ifs
      · have hstep := hE₁ ⟨i, hi_lt⟩; rwa [hsucc, hE₁e] at hstep
      · have hstep := hE₀ ⟨i, hi_lt⟩; rwa [hsucc, hE₀e] at hstep
  let p : ℕ → ℕ := fun m ↦ L * univToeplitzPeriod m
  have hp_struct : IsPeriodStructure p :=
    ⟨fun m ↦ Nat.mul_pos hL (isPeriodStructure_univToeplitzPeriod.pos m),
     fun m ↦ mul_dvd_mul_left L (isPeriodStructure_univToeplitzPeriod.dvd_succ m)⟩
  have hz_per_of_b : ∀ {m : ℕ} {n : ℤ},
      n / (L : ℤ) ∈ periodicPart univToeplitzBool (univToeplitzPeriod m) →
      n ∈ periodicPart z (p m) := by
    intro m n hn k
    have hdiv : (n + k * (p m : ℤ)) / (L : ℤ) =
        n / (L : ℤ) + k * (univToeplitzPeriod m : ℤ) := by
      rw [show n + k * (p m : ℤ) = n + (k * (univToeplitzPeriod m : ℤ)) * (L : ℤ) by
        dsimp [p]; ring, Int.add_mul_ediv_right _ _ hLz.ne']
    have hmod : (n + k * (p m : ℤ)) % (L : ℤ) = n % (L : ℤ) := by
      rw [show n + k * (p m : ℤ) = n + (k * (univToeplitzPeriod m : ℤ)) * (L : ℤ) by
        dsimp [p]; ring, Int.add_mul_emod_self_right]
    dsimp only [z]
    rw [hdiv, hn k]
    have hidx :
        (⟨((n + k * (p m : ℤ)) % (L : ℤ)).toNat, Nat.lt_succ_of_lt (by
          have := Int.emod_lt_of_pos (n + k * (p m : ℤ)) hLz
          have := Int.emod_nonneg (n + k * (p m : ℤ)) hLz.ne'; omega)⟩ : Fin (L + 1)) =
        ⟨(n % (L : ℤ)).toNat, Nat.lt_succ_of_lt (by
          have := Int.emod_lt_of_pos n hLz; have := Int.emod_nonneg n hLz.ne'; omega)⟩ :=
      Fin.ext (by dsimp; rw [hmod])
    rw [hidx]
  have hz_union : ⋃ m : ℕ, periodicPart z (p m) = Set.univ := by
    refine eq_univ_of_forall fun n ↦ ?_
    obtain ⟨m, hm⟩ := exists_nonhole_stage (n / (L : ℤ))
    exact mem_iUnion.mpr ⟨m, hz_per_of_b (nonhole_mem_periodicPart_univToeplitzBool hm)⟩
  have hz_dens : Tendsto (fun m : ℕ ↦ periodicDensity z (p m)) atTop (𝓝 1) := by
    have hlo : ∀ m : ℕ, 1 - 1 / (univToeplitzPeriod m : ℝ) ≤ periodicDensity z (p m) := by
      intro m
      set qm : ℕ := univToeplitzPeriod m
      have hqm_pos : 0 < qm := isPeriodStructure_univToeplitzPeriod.pos m
      have hqm_r : (0 : ℝ) < qm := Nat.cast_pos.mpr hqm_pos
      have hpm_r : (0 : ℝ) < p m := Nat.cast_pos.mpr (hp_struct.pos m)
      set Bad : Finset ℕ := (Finset.range (p m)).filter (fun i : ℕ ↦ (i : ℤ) ∉ periodicPart z (p m))
      have hBad_sub : Bad ⊆ (Finset.range L).image (fun r : ℕ ↦ univToeplitzHole m * L + r) := by
        intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        have hlt_q : i / L < qm := by
          have : p m = L * qm := rfl
          exact Nat.div_lt_of_lt_mul (by linarith)
        have hhole : i / L = univToeplitzHole m := by
          by_contra hne
          refine hi.2 (hz_per_of_b (nonhole_mem_periodicPart_univToeplitzBool ?_))
          have hdiv : ((i : ℤ) / (L : ℤ)) = ((i / L : ℕ) : ℤ) := by norm_cast
          rw [hdiv, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt_q),
            Int.toNat_natCast]
          exact hne
        exact Finset.mem_image.mpr ⟨i % L, Finset.mem_range.mpr (Nat.mod_lt i hL), by
          rw [← hhole, mul_comm, Nat.div_add_mod]⟩
      have hBad_card : Bad.card ≤ L :=
        (Finset.card_le_card hBad_sub).trans (Finset.card_image_le.trans_eq (Finset.card_range L))
      have hcomp := Finset.card_filter_add_card_filter_not (s := Finset.range (p m))
        (p := fun i : ℕ ↦ (i : ℤ) ∈ periodicPart z (p m))
      rw [Finset.card_range] at hcomp
      rw [periodicDensity_def]
      set Good : Finset ℕ :=
        (Finset.range (p m)).filter (fun i : ℕ ↦ (i : ℤ) ∈ periodicPart z (p m))
      have h1 : (Good.card : ℝ) = (p m : ℝ) - (Bad.card : ℝ) := by
        have : (Good.card : ℝ) + (Bad.card : ℝ) = (p m : ℝ) := by exact_mod_cast hcomp
        linarith
      rw [h1, sub_div, div_self hpm_r.ne']
      have h2 : (Bad.card : ℝ) / (p m : ℝ) ≤ 1 / (qm : ℝ) := by
        have hp_eq : (p m : ℝ) = (L : ℝ) * (qm : ℝ) := by dsimp [p]; push_cast; rfl
        rw [hp_eq, div_le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hL) hqm_r) hqm_r, one_mul]
        have : (Bad.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hBad_card
        nlinarith
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlo
      (fun m ↦ periodicDensity_le_one z (p m))
    have hq_top : Tendsto (fun m : ℕ ↦ (univToeplitzPeriod m : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ by exact_mod_cast univToeplitzPeriod_ge m)
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (7 : ℝ))))
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hq_top)
  have hz_ess : ∀ m : ℕ, IsEssentialPeriod z (p m) := by
    intro m
    refine ⟨hp_struct.pos m, fun r hr ↦ ?_⟩
    by_cases hLr : (L : ℤ) ∣ r
    · rcases hLr with ⟨s, rfl⟩
      have hndvd : ¬ ((univToeplitzPeriod m : ℤ) ∣ s) := fun hs ↦
        hr (mul_dvd_mul_left (L : ℤ) hs)
      obtain ⟨k, hk_per, hk_ne⟩ := (isEssentialPeriod_univToeplitzBool m).2 s hndvd
      let n : ℤ := k * (L : ℤ) + (j₀.1 : ℤ)
      have hn_div : n / (L : ℤ) = k := by
        dsimp [n]
        rw [mul_comm k (L : ℤ), Int.mul_add_ediv_left _ _ hLz.ne',
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast j₀.2), add_zero]
      refine ⟨n, hz_per_of_b (hn_div.symm ▸ hk_per), ?_⟩
      rw [show n + (L : ℤ) * s = (k + s) * (L : ℤ) + (j₀.1 : ℤ) by dsimp [n]; ring,
        hz_block (k + s) j₀.1 j₀.2, show n = k * (L : ℤ) + (j₀.1 : ℤ) from rfl,
        hz_block k j₀.1 j₀.2]
      have hidx_j₀ : (⟨j₀.1, by omega⟩ : Fin (L + 1)) = j₀.castSucc := rfl
      rw [hidx_j₀]
      cases hb1 : univToeplitzBool (k + s) <;> cases hb2 : univToeplitzBool k
      · exact (hk_ne (hb1.trans hb2.symm)).elim
      · simpa using hj₀
      · simpa using hj₀.symm
      · exact (hk_ne (hb1.trans hb2.symm)).elim
    · set s : ℤ := r / (L : ℤ)
      set t : ℕ := (r % (L : ℤ)).toNat
      have ht_nn : 0 ≤ r % (L : ℤ) := Int.emod_nonneg r hLz.ne'
      have ht_lt : t < L := by have := Int.emod_lt_of_pos r hLz; omega
      have ht_pos : 0 < t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        have hmod0 : r % (L : ℤ) = 0 := by dsimp [t] at ht0; omega
        exact hLr (Int.dvd_of_emod_eq_zero hmod0)
      have hr_eq : r = s * (L : ℤ) + (t : ℤ) := by
        have h1 := Int.emod_add_mul_ediv r (L : ℤ)
        have h2 : (t : ℤ) = r % (L : ℤ) := Int.toNat_of_nonneg ht_nn
        linarith
      have hk_exists : ∃ k : ℕ, k < 7 ∧
          ((k : ℤ) % 7).toNat ∉ ({0, 1} : Finset ℕ) ∧
          (((k : ℤ) + s) % 7).toNat ∉ ({0, 1} : Finset ℕ) ∧
          (((k : ℤ) + s + 1) % 7).toNat ∉ ({0, 1} : Finset ℕ) := by
        let badOf : ℤ → Finset ℕ := fun a ↦
          (Finset.range 7).filter fun k : ℕ ↦ (((k : ℤ) + a) % 7).toNat ∈ ({0, 1} : Finset ℕ)
        let bad0 : Finset ℕ := (Finset.range 7).filter
          fun k : ℕ ↦ ((k : ℤ) % 7).toNat ∈ ({0, 1} : Finset ℕ)
        let bad1 : Finset ℕ := badOf s
        let bad2 : Finset ℕ := (Finset.range 7).filter
          fun k : ℕ ↦ (((k : ℤ) + s + 1) % 7).toNat ∈ ({0, 1} : Finset ℕ)
        have hcard_shift : ∀ a : ℤ, (badOf a).card ≤ 2 := by
          intro a
          have hinj : Set.InjOn (fun k : ℕ ↦ (((k : ℤ) + a) % 7).toNat) (badOf a : Set ℕ) := by
            intro k₁ hk₁ k₂ hk₂ hEq
            have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1
            have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1
            have hm1 := Int.emod_nonneg ((k₁ : ℤ) + a) (by omega : (7 : ℤ) ≠ 0)
            have hm2 := Int.emod_nonneg ((k₂ : ℤ) + a) (by omega : (7 : ℤ) ≠ 0)
            have hl1 := Int.emod_lt_of_pos ((k₁ : ℤ) + a) (by omega : (0 : ℤ) < 7)
            have hl2 := Int.emod_lt_of_pos ((k₂ : ℤ) + a) (by omega : (0 : ℤ) < 7)
            have hmod : ((k₁ : ℤ) + a) % 7 = ((k₂ : ℤ) + a) % 7 := by
              have hl1' : ((k₁ : ℤ) + a) % 7 < 7 := hl1
              have hl2' : ((k₂ : ℤ) + a) % 7 < 7 := hl2
              dsimp only at hEq
              omega
            have hdvd : (7 : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) := by
              have := Int.ModEq.dvd hmod.symm; convert this using 1; ring
            rcases hdvd with ⟨c, hc⟩
            rcases lt_trichotomy c 0 with hlt | rfl | hgt
            · have : c ≤ -1 := by omega
              have : (k₁ : ℤ) - (k₂ : ℤ) ≤ -7 := by nlinarith
              omega
            · omega
            · have : 1 ≤ c := by omega
              have : (7 : ℤ) ≤ (k₁ : ℤ) - (k₂ : ℤ) := by nlinarith
              omega
          calc _ = (((Finset.range 7).filter fun k : ℕ ↦
                (((k : ℤ) + a) % 7).toNat ∈ ({0, 1} : Finset ℕ)).image
                (fun k : ℕ ↦ (((k : ℤ) + a) % 7).toNat)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ ({0, 1} : Finset ℕ).card := Finset.card_le_card fun x hx ↦ by
                rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
                exact (Finset.mem_filter.mp hk).2
            _ = 2 := by decide
        have hU_lt : (bad0 ∪ bad1 ∪ bad2).card < (Finset.range 7).card := by
          have hb0_eq : bad0 = badOf 0 := by ext k; simp [bad0, badOf]
          have hb2_eq : bad2 = badOf (s + 1) := by ext k; simp [bad2, badOf, add_assoc]
          have hb0 : bad0.card ≤ 2 := hb0_eq ▸ hcard_shift 0
          have hb1 : bad1.card ≤ 2 := hcard_shift s
          have hb2 : bad2.card ≤ 2 := hb2_eq ▸ hcard_shift (s + 1)
          have hle1 := Finset.card_union_le (bad0 ∪ bad1) bad2
          have hle2 := Finset.card_union_le bad0 bad1
          rw [Finset.card_range]; omega
        obtain ⟨k, hk_range, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_lt
        refine ⟨k, Finset.mem_range.mp hk_range, ?_, ?_, ?_⟩
        · intro h; exact hk_not (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hk_range, h⟩)))
        · intro h; exact hk_not (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hk_range, h⟩)))
        · intro h; exact hk_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk_range, h⟩))
      rcases hk_exists with ⟨k, _, hk0, hk1, hk2⟩
      have hfalse : ∀ a : ℤ, (a % 7).toNat ∉ ({0, 1} : Finset ℕ) → univToeplitzBool a = false := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        rw [univToeplitzBool_stage_zero ha.2]; simp [ha.1]
      have hper_k : (k : ℤ) ∈ periodicPart univToeplitzBool (univToeplitzPeriod m) :=
        periodicPart_mono_dvd (isPeriodStructure_univToeplitzPeriod.dvd_of_le (Nat.zero_le m))
          (nonhole_mem_periodicPart_univToeplitzBool (m := 0) (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk0; exact hk0.2))
      obtain ⟨i, hi_ne⟩ := hE₀_aper t ht_pos ht_lt
      let n : ℤ := (k : ℤ) * (L : ℤ) + (i.1 : ℤ)
      have hn_div : n / (L : ℤ) = (k : ℤ) := by
        dsimp [n]
        rw [mul_comm (k : ℤ) (L : ℤ), Int.mul_add_ediv_left _ _ hLz.ne',
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast i.2), add_zero]
      refine ⟨n, hz_per_of_b (hn_div.symm ▸ hper_k), ?_⟩
      have hzn : z n = E₀ i.castSucc := by
        dsimp [n]; rw [hz_block k i.1 i.2, hfalse k hk0]; rfl
      have hznr : z (n + r) = E₀ ⟨(i.1 + t) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩ := by
        by_cases hsum : i.1 + t < L
        · rw [show n + r = ((k : ℤ) + s) * (L : ℤ) + ((i.1 + t : ℕ) : ℤ) by
            dsimp [n]; rw [hr_eq]; ring,
            hz_block ((k : ℤ) + s) (i.1 + t) hsum, hfalse _ hk1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          congr 1; ext; exact (Nat.mod_eq_of_lt hsum).symm
        · have hsub_lt : i.1 + t - L < L := by omega
          rw [show n + r = ((k : ℤ) + s + 1) * (L : ℤ) + ((i.1 + t - L : ℕ) : ℤ) by
            dsimp [n]; rw [hr_eq, Nat.cast_sub (by omega), Nat.cast_add]; ring,
            hz_block ((k : ℤ) + s + 1) (i.1 + t - L) hsub_lt, hfalse _ hk2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          congr 1; ext
          exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt hsub_lt) |>.symm
      rw [hzn, hznr]; exact hi_ne
  have hz_univ : IsUniversalRegularToeplitzSeq z := by
    refine ⟨p, hp_struct, hz_ess, fun d hd ↦ ?_, hz_union, hz_dens⟩
    obtain ⟨m, hm⟩ := dvd_univToeplitzPeriod hd
    exact ⟨m, dvd_mul_of_dvd_right hm L⟩
  refine ⟨z, hz_adm, hz_univ, ?_⟩
  apply Set.Subset.antisymm
  · intro u hu
    have hle : Subshift.hull ({z} : Set (ℤ → A)) ≤ twoSidedMarkovSubshift T :=
      Subshift.hull_le_iff.mpr (singleton_subset_iff.mpr hz_adm)
    rcases hu with ⟨y, hy, a, rfl⟩
    exact ⟨y, hle hy, a, rfl⟩
  · intro u hu
    obtain ⟨pos, hpos, hmatch⟩ := hW₀_cov u hu
    have hu_len : u.length = n₀ := Subshift.length_eq_of_mem_biLanguageOfLength hu
    have hb2 : univToeplitzBool 2 = false := by
      rw [univToeplitzBool_stage_zero (by decide)]; decide
    refine ⟨z, Subshift.subset_hull _ rfl, 2 * (L : ℤ) + (pos : ℤ), ?_⟩
    apply List.ext_getElem (by rw [InfiniteWord.length_biSlice, hu_len])
    intro k hk _
    rw [InfiniteWord.length_biSlice] at hk
    rw [InfiniteWord.getElem_biSlice,
      show 2 * (L : ℤ) + (pos : ℤ) + (k : ℤ) = 2 * (L : ℤ) + ((pos + k : ℕ) : ℤ) by
        push_cast; ring]
    have hlt_L0 : pos + k < L₀ := by omega
    have hlt_L : pos + k < L := by omega
    rw [hz_block 2 (pos + k) hlt_L, hb2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (hE₀_W₀ ⟨pos + k, hlt_L0⟩).trans (hmatch ⟨k, by omega⟩)

end MarkovDensity

end Dynamics
