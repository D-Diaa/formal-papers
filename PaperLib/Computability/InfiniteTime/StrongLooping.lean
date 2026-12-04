module

public import PaperLib.Computability.InfiniteTime.Basic
public import Mathlib.SetTheory.Cardinal.Aleph

import PaperLib.Computability.InfiniteTime.Separation
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# The Hamkins–Lewis Strong Looping Theorem and Clockable Ordinals

This module establishes the unconditional Hamkins–Lewis countable stabilization and strong looping
theorem for deterministic $1$-tape (`ITTM1`) and $3$-tape (`ITTM3`) Infinite-Time Turing Machines
over one-way infinite binary tapes $\mathbb{N} \to \mathrm{Bool}$, together with the countable
halting bound, the strong looping dichotomy, and the foundational theory of $1$-tape and $3$-tape
clockable ordinals:

- Unconditional countable limit periodicity (`ITTM1.exists_countable_limit_strong_looping`,
  `ITTM3.exists_countable_limit_strong_looping_tapes`,
  `ITTM3.exists_countable_limit_strong_looping`): for every machine $M$ and input tape $x$, there
  exist countable limit ordinals $\delta_0 < \delta_1 < \omega_1$ such that the transfinite
  $\limsup$ trajectory satisfies
  $c_{\delta_0 + (\delta_1 - \delta_0) \cdot \xi + \eta}(M, x) = c_{\delta_0 + \eta}(M, x)$ for all
  ordinals $\xi$ and $\eta$.
- Countable halting bounds and the strong looping dichotomy (`ITTM1.FirstHaltsAt.lt_omega_one`,
  `ITTM1.halts_iff_exists_lt_omega_one`, `ITTM1.strong_looping_dichotomy`,
  `ITTM3.FirstHaltsAt.lt_omega_one`, `ITTM3.halts_iff_exists_lt_omega_one`,
  `ITTM3.strong_looping_dichotomy`): every halting computation halts strictly before $\omega_1$, and
  every computation either first halts at a unique countable ordinal $\alpha < \omega_1$ or never
  halts and repeats a countable limit cycle transfinitely forever.
- $1$-tape and $3$-tape clockable ordinals (`IsOneTapeClockableOrdinal`, `IsClockableOrdinal`),
  model inclusion (`IsOneTapeClockableOrdinal.isClockableOrdinal`), exclusion of limit ordinals
  (`not_isOneTapeClockableOrdinal_of_isSuccLimit`, `not_isClockableOrdinal_of_isSuccLimit`,
  `not_isOneTapeClockableOrdinal_omega0`, `not_isClockableOrdinal_omega0`), clockability of all
  finite ordinals and transfinite benchmarks (`isOneTapeClockableOrdinal_natCast`,
  `isClockableOrdinal_natCast`, `isOneTapeClockableOrdinal_omega0_add_one`,
  `isClockableOrdinal_omega0_add_one`, `isClockableOrdinal_omega0_add_omega0_add_one`), countability
  (`countable_setOf_isOneTapeClockableOrdinal`, `countable_setOf_isClockableOrdinal`), strict
  boundedness below $\omega_1$ (`exists_lt_omega_one_forall_isClockableOrdinal_lt`), and existence
  of countable non-clockable successor ordinals
  (`exists_lt_omega_one_add_one_not_isClockableOrdinal`).

## Main declarations

- `ITTM1.exists_countable_limit_strong_looping`, `ITTM1.FirstHaltsAt.lt_omega_one`,
  `ITTM1.halts_iff_exists_lt_omega_one`, `ITTM1.strong_looping_dichotomy`: countable limit
  periodicity, $\omega_1$ halting bound, and strong looping dichotomy for $1$-tape ITTMs.
- `ITTM3.exists_countable_limit_strong_looping_tapes`,
  `ITTM3.exists_countable_limit_strong_looping`, `ITTM3.FirstHaltsAt.lt_omega_one`,
  `ITTM3.halts_iff_exists_lt_omega_one`, `ITTM3.strong_looping_dichotomy`: countable limit
  periodicity, $\omega_1$ halting bound, and strong looping dichotomy for $3$-tape ITTMs.
- `IsOneTapeClockableOrdinal`, `IsClockableOrdinal`,
  `IsOneTapeClockableOrdinal.isClockableOrdinal`: $1$-tape and $3$-tape clockable ordinals and
  canonical inclusion.
- `not_isOneTapeClockableOrdinal_of_isSuccLimit`, `not_isClockableOrdinal_of_isSuccLimit`,
  `isOneTapeClockableOrdinal_natCast`, `isClockableOrdinal_natCast`,
  `isOneTapeClockableOrdinal_omega0_add_one`, `isClockableOrdinal_omega0_add_one`,
  `isClockableOrdinal_omega0_add_omega0_add_one`: non-limit obstruction and explicit finite and
  transfinite clockable ordinals.
- `IsOneTapeClockableOrdinal.lt_omega_one`, `IsClockableOrdinal.lt_omega_one`,
  `countable_setOf_isOneTapeClockableOrdinal`, `countable_setOf_isClockableOrdinal`,
  `exists_lt_omega_one_forall_isClockableOrdinal_lt`,
  `exists_lt_omega_one_add_one_not_isClockableOrdinal`: countable bounds, countability, strict
  supremum horizon below $\omega_1$, and countable non-clockable successor ordinals.
-/

@[expose] public section

open Ordinal Order

section AbstractCountableLooping

section ShiftDetermination

variable {C Q κ : Type*}
  (state : C → Q) (head : C → ℕ) (cell : C → κ → Bool)
  (hext : ∀ c₁ c₂, state c₁ = state c₂ → head c₁ = head c₂ → cell c₁ = cell c₂ → c₁ = c₂)
  (init : C) (stepFn : C → C) (q_lim : Q)
  (limFn : ∀ {I : Type 1}, Filter I → (I → C) → C)
  (hlim_state : ∀ {I : Type 1} (F : Filter I) (X : I → C), state (limFn F X) = q_lim)
  (hlim_head : ∀ {I : Type 1} (F : Filter I) (X : I → C), head (limFn F X) = 0)
  (hlim_cell : ∀ {I : Type 1} (F : Filter I) (X : I → C) (i : κ),
    cell (limFn F X) i = Filter.limsup (fun b ↦ cell (X b) i) F)

include hext hlim_state hlim_head hlim_cell in
private theorem trajectory_add_eq_of_eq {γ₁ γ₂ : Ordinal.{0}}
    (hγ : transfiniteTrajectory init stepFn limFn γ₁ =
      transfiniteTrajectory init stepFn limFn γ₂)
    (η : Ordinal.{0}) :
    transfiniteTrajectory init stepFn limFn (γ₁ + η) =
      transfiniteTrajectory init stepFn limFn (γ₂ + η) := by
  induction η using Ordinal.limitRecOn with
  | zero => simpa using hγ
  | add_one η ih =>
    rw [← add_assoc, ← add_assoc, transfiniteTrajectory_add_one, transfiniteTrajectory_add_one, ih]
  | limit lam hlam ih =>
    have h₁ : IsSuccLimit (γ₁ + lam) := isSuccLimit_add γ₁ hlam
    have h₂ : IsSuccLimit (γ₂ + lam) := isSuccLimit_add γ₂ hlam
    rw [transfiniteTrajectory_of_isSuccLimit _ _ _ h₁,
      transfiniteTrajectory_of_isSuccLimit _ _ _ h₂]
    refine hext _ _ (by rw [hlim_state, hlim_state]) (by rw [hlim_head, hlim_head]) ?_
    funext i
    rw [hlim_cell, hlim_cell,
      bool_limsup_atTop_ordinal_add γ₁ hlam
        (fun α ↦ cell (transfiniteTrajectory init stepFn limFn α) i),
      bool_limsup_atTop_ordinal_add γ₂ hlam
        (fun α ↦ cell (transfiniteTrajectory init stepFn limFn α) i)]
    congr 1
    ext β
    rw [ih β.1 β.2]

end ShiftDetermination

section CountableCells

variable {C Q κ : Type*} [Countable κ]
  (state : C → Q) (head : C → ℕ) (cell : C → κ → Bool)
  (hext : ∀ c₁ c₂, state c₁ = state c₂ → head c₁ = head c₂ → cell c₁ = cell c₂ → c₁ = c₂)
  (init : C) (stepFn : C → C) (q_lim : Q)
  (limFn : ∀ {I : Type 1}, Filter I → (I → C) → C)
  (hlim_state : ∀ {I : Type 1} (F : Filter I) (X : I → C), state (limFn F X) = q_lim)
  (hlim_head : ∀ {I : Type 1} (F : Filter I) (X : I → C), head (limFn F X) = 0)
  (hlim_cell : ∀ {I : Type 1} (F : Filter I) (X : I → C) (i : κ),
    cell (limFn F X) i = Filter.limsup (fun b ↦ cell (X b) i) F)

include hext hlim_state hlim_head hlim_cell in
private theorem exists_countable_limit_periodicity :
    ∃ δ₀ < (ω₁ : Ordinal.{0}), ∃ δ₁ < (ω₁ : Ordinal.{0}),
      δ₀ < δ₁ ∧ IsSuccLimit δ₀ ∧ IsSuccLimit δ₁ ∧
      ∀ ξ η : Ordinal.{0},
        transfiniteTrajectory init stepFn limFn (δ₀ + (δ₁ - δ₀) * ξ + η) =
          transfiniteTrajectory init stepFn limFn (δ₀ + η) := by
  classical
  let traj := transfiniteTrajectory init stepFn limFn
  have homega1 : IsSuccLimit (ω₁ : Ordinal.{0}) := Cardinal.isSuccLimit_omega 1
  let E₁ : Set κ :=
    {i : κ | ∀ γ < (ω₁ : Ordinal.{0}), ∃ α, γ ≤ α ∧ α < ω₁ ∧ cell (traj α) i = true}
  have hnotE₁ :
      ∀ i ∉ E₁, ∃ β < (ω₁ : Ordinal.{0}), ∀ α, β ≤ α → α < ω₁ → cell (traj α) i = false := by
    intro i hi
    simp only [E₁, Set.mem_ofPred_eq] at hi
    push Not at hi
    obtain ⟨β, hβ, hcell⟩ := hi
    exact ⟨β, hβ, fun α hβα hα ↦ Bool.eq_false_iff.mpr (hcell α hβα hα)⟩
  let β₀ : κ → Ordinal.{0} := fun i ↦ if hi : i ∈ E₁ then 0 else (hnotE₁ i hi).choose
  have hβ₀_lt : ∀ i : κ, β₀ i < ω₁ := by
    intro i
    dsimp only [β₀]
    split_ifs with hi
    · exact homega1.bot_lt
    · exact (hnotE₁ i hi).choose_spec.1
  let β_star : Ordinal.{0} := ⨆ i : κ, β₀ i
  have hβ_star_lt : β_star < ω₁ := Ordinal.iSup_lt_omega_one hβ₀_lt
  have hβ_star_false : ∀ i ∉ E₁, ∀ α, β_star ≤ α → α < ω₁ → cell (traj α) i = false := by
    intro i hi α hle hlt
    have hle_i : (hnotE₁ i hi).choose ≤ α := by
      have hbi : β₀ i = (hnotE₁ i hi).choose := by simp [β₀, hi]
      exact (hbi ▸ Ordinal.le_iSup β₀ i).trans hle
    exact (hnotE₁ i hi).choose_spec.2 α hle_i hlt
  let θ_cell : Ordinal.{0} → κ → Ordinal.{0} := fun γ i ↦
    if h : γ < ω₁ ∧ i ∈ E₁ then (h.2 γ h.1).choose else 0
  have hθ_lt : ∀ {γ : Ordinal.{0}}, γ < ω₁ → ∀ i : κ, θ_cell γ i + 1 < ω₁ := by
    intro γ hγ i
    dsimp only [θ_cell]
    split_ifs with h
    · exact homega1.add_one_lt (h.2 γ h.1).choose_spec.2.1
    · simpa using homega1.add_one_lt homega1.bot_lt
  let Θ : Ordinal.{0} → Ordinal.{0} := fun γ ↦ max (γ + 1) (⨆ i : κ, (θ_cell γ i + 1))
  have hlt_Θ : ∀ γ : Ordinal.{0}, γ < Θ γ := fun γ ↦
    (Order.lt_add_one_iff.mpr le_rfl).trans_le (le_max_left _ _)
  have hΘ_lt : ∀ {γ : Ordinal.{0}}, γ < ω₁ → Θ γ < ω₁ := fun {γ} hγ ↦
    max_lt (homega1.add_one_lt hγ) (Ordinal.iSup_lt_omega_one (hθ_lt hγ))
  have hΘ_true : ∀ {γ : Ordinal.{0}}, γ < ω₁ → ∀ i ∈ E₁,
      ∃ α, γ ≤ α ∧ α < Θ γ ∧ cell (traj α) i = true := by
    intro γ hγ i hi
    let α := (hi γ hγ).choose
    have hspec := (hi γ hγ).choose_spec
    have hθ_eq : θ_cell γ i = α := by simp [θ_cell, hγ, hi, α]
    refine ⟨α, hspec.1, ?_, hspec.2.2⟩
    calc
      α < α + 1 := Order.lt_add_one_iff.mpr le_rfl
      _ = θ_cell γ i + 1 := by rw [hθ_eq]
      _ ≤ ⨆ j : κ, (θ_cell γ j + 1) := Ordinal.le_iSup (fun j ↦ θ_cell γ j + 1) i
      _ ≤ Θ γ := le_max_right _ _
  let seq : Ordinal.{0} → ℕ → Ordinal.{0} := fun σ k ↦ Nat.rec σ (fun _ acc ↦ Θ acc) k
  let limPt : Ordinal.{0} → Ordinal.{0} := fun σ ↦ ⨆ k : ℕ, seq σ k
  have hseq_lt_succ : ∀ σ k, seq σ k < seq σ (k + 1) := fun σ k ↦ hlt_Θ (seq σ k)
  have hseq_lt_omega1 : ∀ {σ : Ordinal.{0}}, σ < ω₁ → ∀ k : ℕ, seq σ k < ω₁ := by
    intro σ hσ k
    induction k with
    | zero => exact hσ
    | succ k ih => exact hΘ_lt ih
  have hlt_limPt : ∀ σ, σ < limPt σ := fun σ ↦
    (hseq_lt_succ σ 0).trans_le (Ordinal.le_iSup (seq σ) 1)
  have hlimPt_lt : ∀ {σ : Ordinal.{0}}, σ < ω₁ → limPt σ < ω₁ := fun {σ} hσ ↦
    Ordinal.iSup_lt_omega_one (hseq_lt_omega1 hσ)
  have hlimPt_isLimit : ∀ σ, IsSuccLimit (limPt σ) := by
    intro σ
    rw [Ordinal.isSuccLimit_iff]
    refine ⟨(zero_le.trans_lt (hlt_limPt σ)).ne', isSuccPrelimit_of_succ_lt fun a ha ↦ ?_⟩
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp ha
    calc
      Order.succ a = a + 1 := Order.succ_eq_add_one a
      _ ≤ seq σ k := Order.add_one_le_of_lt hk
      _ < seq σ (k + 1) := hseq_lt_succ σ k
      _ ≤ limPt σ := Ordinal.le_iSup (seq σ) (k + 1)
  have hlimPt_eval : ∀ {σ : Ordinal.{0}}, β_star ≤ σ → σ < ω₁ →
      ∀ i : κ, cell (traj (limPt σ)) i = decide (i ∈ E₁) := by
    intro σ hβσ hσ i
    have hlim := hlimPt_isLimit σ
    have hlt1 := hlimPt_lt hσ
    have : Nonempty (Set.Iio (limPt σ)) := ⟨⟨0, hlim.bot_lt⟩⟩
    rw [show traj (limPt σ) = _ from transfiniteTrajectory_of_isSuccLimit _ _ _ hlim, hlim_cell]
    by_cases hi : i ∈ E₁
    · rw [decide_eq_true hi, bool_limsup_atTop_eq_true_iff]
      rintro ⟨b, hb⟩
      obtain ⟨k, hbk⟩ := Ordinal.lt_iSup_iff.mp hb
      obtain ⟨α, hle, hlt, htrue⟩ := hΘ_true (hseq_lt_omega1 hσ k) i hi
      exact ⟨⟨α, hlt.trans_le (Ordinal.le_iSup (seq σ) (k + 1))⟩, hbk.le.trans hle, htrue⟩
    · rw [decide_eq_false hi, bool_limsup_atTop_eq_false_iff]
      refine ⟨⟨σ, hlt_limPt σ⟩, ?_⟩
      rintro ⟨a, ha⟩ hσa
      exact hβ_star_false i hi a (hβσ.trans hσa) (ha.trans hlt1)
  let δ₀ := limPt β_star
  have hβ_lt_δ₀ : β_star < δ₀ := hlt_limPt β_star
  have hδ₀_lt : δ₀ < ω₁ := hlimPt_lt hβ_star_lt
  have hδ₀_lim : IsSuccLimit δ₀ := hlimPt_isLimit β_star
  let δ₁ := limPt δ₀
  have hδ₀_lt_δ₁ : δ₀ < δ₁ := hlt_limPt δ₀
  have hδ₁_lt : δ₁ < ω₁ := hlimPt_lt hδ₀_lt
  have hδ₁_lim : IsSuccLimit δ₁ := hlimPt_isLimit δ₀
  have htraj_eq : traj δ₀ = traj δ₁ := by
    refine hext _ _ ?_ ?_ ?_
    · rw [show traj δ₀ = _ from transfiniteTrajectory_of_isSuccLimit _ _ _ hδ₀_lim,
        show traj δ₁ = _ from transfiniteTrajectory_of_isSuccLimit _ _ _ hδ₁_lim,
        hlim_state, hlim_state]
    · rw [show traj δ₀ = _ from transfiniteTrajectory_of_isSuccLimit _ _ _ hδ₀_lim,
        show traj δ₁ = _ from transfiniteTrajectory_of_isSuccLimit _ _ _ hδ₁_lim,
        hlim_head, hlim_head]
    · funext i
      rw [hlimPt_eval le_rfl hβ_star_lt i, hlimPt_eval hβ_lt_δ₀.le hδ₀_lt i]
  let Δ := δ₁ - δ₀
  have hδ₀_add_Δ : δ₀ + Δ = δ₁ := Ordinal.add_sub_cancel_of_le hδ₀_lt_δ₁.le
  have hΔ_pos : 0 < Δ := by
    rw [Ordinal.lt_sub, add_zero]
    exact hδ₀_lt_δ₁
  have hshift : ∀ {γ₁ γ₂ : Ordinal.{0}}, traj γ₁ = traj γ₂ → ∀ η : Ordinal.{0},
      traj (γ₁ + η) = traj (γ₂ + η) :=
    fun hγ η ↦ trajectory_add_eq_of_eq state head cell hext init stepFn q_lim limFn
      hlim_state hlim_head hlim_cell hγ η
  have hmul : ∀ ξ : Ordinal.{0}, traj (δ₀ + Δ * ξ) = traj δ₀ := by
    intro ξ
    induction ξ using Ordinal.limitRecOn with
    | zero => simp [traj]
    | add_one ξ ih =>
      rw [mul_add_one, ← add_assoc, hshift ih Δ, hδ₀_add_Δ, ← htraj_eq]
    | limit μ hμ ih =>
      have hΔμ : IsSuccLimit (Δ * μ) := isSuccLimit_mul_right hΔ_pos hμ
      have hδΔμ : IsSuccLimit (δ₀ + Δ * μ) := isSuccLimit_add δ₀ hΔμ
      have : Nonempty (Set.Iio (Δ * μ)) := ⟨⟨0, hΔμ.bot_lt⟩⟩
      refine hext _ _ ?_ ?_ ?_
      · rw [show traj (δ₀ + Δ * μ) = _ from transfiniteTrajectory_of_isSuccLimit _ _ _ hδΔμ,
          show traj δ₀ = _ from transfiniteTrajectory_of_isSuccLimit _ _ _ hδ₀_lim,
          hlim_state, hlim_state]
      · rw [show traj (δ₀ + Δ * μ) = _ from transfiniteTrajectory_of_isSuccLimit _ _ _ hδΔμ,
          show traj δ₀ = _ from transfiniteTrajectory_of_isSuccLimit _ _ _ hδ₀_lim,
          hlim_head, hlim_head]
      · funext i
        rw [hlimPt_eval le_rfl hβ_star_lt i,
          show traj (δ₀ + Δ * μ) = _ from transfiniteTrajectory_of_isSuccLimit _ _ _ hδΔμ,
          hlim_cell, bool_limsup_atTop_ordinal_add δ₀ hΔμ (fun α ↦ cell (traj α) i)]
        by_cases hi : i ∈ E₁
        · rw [decide_eq_true hi, bool_limsup_atTop_eq_true_iff]
          rintro ⟨α, hα⟩
          obtain ⟨ζ, hζ, r, hr, rfl⟩ := Ordinal.lt_mul_iff.mp hα
          have hζ1 : ζ + 1 < μ := hμ.add_one_lt hζ
          have hlt1 : Δ * ζ + r < Δ * (ζ + 1) := by
            rw [mul_add_one]
            exact (add_lt_add_iff_left (Δ * ζ)).mpr hr
          have hlt2 : Δ * (ζ + 1) < Δ * μ := mul_lt_mul_of_pos_left hζ1 hΔ_pos
          refine ⟨⟨Δ * (ζ + 1), hlt2⟩, hlt1.le, ?_⟩
          dsimp only
          rw [ih (ζ + 1) hζ1, hlimPt_eval le_rfl hβ_star_lt i, decide_eq_true hi]
        · rw [decide_eq_false hi, bool_limsup_atTop_eq_false_iff]
          refine ⟨⟨0, hΔμ.bot_lt⟩, ?_⟩
          rintro ⟨α, hα⟩ _
          dsimp only
          obtain ⟨ζ, hζ, r, hr, rfl⟩ := Ordinal.lt_mul_iff.mp hα
          rw [← add_assoc, hshift (ih ζ hζ) r]
          have hr_lt : δ₀ + r < δ₁ := by
            rw [← hδ₀_add_Δ]
            exact (add_lt_add_iff_left δ₀).mpr hr
          exact hβ_star_false i hi (δ₀ + r) (hβ_lt_δ₀.le.trans le_self_add) (hr_lt.trans hδ₁_lt)
  exact ⟨δ₀, hδ₀_lt, δ₁, hδ₁_lt, hδ₀_lt_δ₁, hδ₀_lim, hδ₁_lim,
    fun ξ η ↦ hshift (hmul ξ) η⟩

end CountableCells

private theorem countable_stage_reflection {C : Type*} (f : Ordinal.{0} → C)
    {δ₀ δ₁ : Ordinal.{0}} (hδ₁ : δ₁ < ω₁) (hlt : δ₀ < δ₁)
    (hper : ∀ ξ η : Ordinal.{0}, f (δ₀ + (δ₁ - δ₀) * ξ + η) = f (δ₀ + η))
    {P : C → Prop} {α : Ordinal.{0}} (hα : P (f α)) :
    ∃ α' < (ω₁ : Ordinal.{0}), P (f α') := by
  by_cases hlt₀ : α < δ₀
  · exact ⟨α, hlt₀.trans (hlt.trans hδ₁), hα⟩
  · have hle₀ : δ₀ ≤ α := not_lt.mp hlt₀
    let Δ := δ₁ - δ₀
    have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hlt.not_ge (Ordinal.sub_eq_zero_iff_le.mp h0)
    have hdiv : α = δ₀ + Δ * ((α - δ₀) / Δ) + (α - δ₀) % Δ := by
      rw [add_assoc, Ordinal.div_add_mod, Ordinal.add_sub_cancel_of_le hle₀]
    have hmod_lt : δ₀ + (α - δ₀) % Δ < δ₁ := by
      calc
        δ₀ + (α - δ₀) % Δ < δ₀ + Δ :=
          (add_lt_add_iff_left δ₀).mpr (Ordinal.mod_lt (α - δ₀) hΔ_ne)
        _ = δ₁ := Ordinal.add_sub_cancel_of_le hlt.le
    refine ⟨δ₀ + (α - δ₀) % Δ, hmod_lt.trans hδ₁, ?_⟩
    rw [← hper ((α - δ₀) / Δ) ((α - δ₀) % Δ), ← hdiv]
    exact hα

end AbstractCountableLooping

section OneTapeStrongLooping

namespace ITTM1

variable {n : ℕ}

/-- **Hamkins–Lewis countable limit periodicity for $1$-tape ITTMs**: for every $1$-tape ITTM $M$
and every input tape `input`, there exist countable limit ordinals $\delta_0 < \delta_1 < \omega_1$
such that `M.evalConfig input (δ₀ + (δ₁ - δ₀) * ξ + η) = M.evalConfig input (δ₀ + η)` for all
ordinals $\xi$ and $\eta$. -/
theorem exists_countable_limit_strong_looping (M : ITTM1 n) (input : ℕ → Bool) :
    ∃ δ₀ < (ω₁ : Ordinal.{0}), ∃ δ₁ < (ω₁ : Ordinal.{0}),
      δ₀ < δ₁ ∧ IsSuccLimit δ₀ ∧ IsSuccLimit δ₁ ∧
      ∀ ξ η : Ordinal.{0},
        M.evalConfig input (δ₀ + (δ₁ - δ₀) * ξ + η) = M.evalConfig input (δ₀ + η) := by
  simpa only [← M.evalConfig_def input] using
    exists_countable_limit_periodicity OneTapeTMConfig.state OneTapeTMConfig.head
      OneTapeTMConfig.tape (fun _ _ hs hh hc ↦ OneTapeTMConfig.ext hs hh hc)
      (M.initConfig input) M.step (ITTMState.limit : ITTMState n)
      (fun F X ↦ OneTapeTMConfig.limSupConfig ITTMState.limit F X)
      (fun F X ↦ OneTapeTMConfig.limSupConfig_state ITTMState.limit F X)
      (fun F X ↦ OneTapeTMConfig.limSupConfig_head ITTMState.limit F X)
      (fun F X i ↦ OneTapeTMConfig.limSupConfig_tape_apply ITTMState.limit F X i)

/-- A $1$-tape ITTM $M$ halts on `input` across `Ordinal.{0}` if and only if $M$ reaches
`ITTMState.halt` at some countable ordinal stage $\alpha < \omega_1$. -/
theorem halts_iff_exists_lt_omega_one (M : ITTM1 n) (input : ℕ → Bool) :
    M.Halts input ↔ ∃ α < (ω₁ : Ordinal.{0}), (M.evalConfig input α).state = .halt := by
  rw [halts_iff]
  refine ⟨fun ⟨α, hα⟩ ↦ ?_, fun ⟨α, _, hα⟩ ↦ ⟨α, hα⟩⟩
  obtain ⟨δ₀, _, δ₁, hδ₁, hlt, _, _, hper⟩ := M.exists_countable_limit_strong_looping input
  exact countable_stage_reflection (M.evalConfig input) hδ₁ hlt hper
    (P := fun c ↦ c.state = .halt) hα

/-- Every first halting ordinal stage of a $1$-tape ITTM $M$ on `input` is strictly bounded by the
first uncountable ordinal $\omega_1$. -/
theorem FirstHaltsAt.lt_omega_one {M : ITTM1 n} {input : ℕ → Bool} {α : Ordinal.{0}}
    (h : M.FirstHaltsAt input α) : α < ω₁ := by
  have hhalts : M.Halts input := (M.halts_iff input).mpr ⟨α, h.1⟩
  obtain ⟨α', hα'lt, hα'halt⟩ := (M.halts_iff_exists_lt_omega_one input).mp hhalts
  have hle : α ≤ α' := not_lt.mp fun hlt ↦ h.2 α' hlt hα'halt
  exact hle.trans_lt hα'lt

/-- **Hamkins–Lewis countable halting and strong looping dichotomy for $1$-tape ITTMs**: on any
input tape `input`, either $M$ first halts at a unique countable ordinal stage $\alpha < \omega_1$,
or $M$ never halts and repeats a countable limit cycle transfinitely forever. -/
theorem strong_looping_dichotomy (M : ITTM1 n) (input : ℕ → Bool) :
    (∃! α : Ordinal.{0}, α < ω₁ ∧ M.FirstHaltsAt input α) ∨
      (¬ M.Halts input ∧
        ∃ δ₀ < (ω₁ : Ordinal.{0}), ∃ δ₁ < (ω₁ : Ordinal.{0}),
          δ₀ < δ₁ ∧ IsSuccLimit δ₀ ∧ IsSuccLimit δ₁ ∧
          ∀ ξ η : Ordinal.{0},
            M.evalConfig input (δ₀ + (δ₁ - δ₀) * ξ + η) = M.evalConfig input (δ₀ + η)) := by
  by_cases hH : M.Halts input
  · obtain ⟨α, hα⟩ := (M.exists_firstHaltsAt_iff_halts input).mpr hH
    exact Or.inl ⟨α, ⟨hα.lt_omega_one, hα⟩, fun β ⟨_, hβ⟩ ↦ hβ.unique hα⟩
  · exact Or.inr ⟨hH, M.exists_countable_limit_strong_looping input⟩

end ITTM1

end OneTapeStrongLooping

section ThreeTapeStrongLooping

private def ittm3Cell {Q : Type*} (c : ITTM3Config Q) (u : Fin 3 × ℕ) : Bool :=
  match u.1 with
  | ⟨0, _⟩ => c.inputTape u.2
  | ⟨1, _⟩ => c.scratchTape u.2
  | ⟨2, _⟩ => c.outputTape u.2

private lemma ittm3Config_ext_cell {Q : Type*} (c₁ c₂ : ITTM3Config Q)
    (hs : c₁.state = c₂.state) (hh : c₁.head = c₂.head)
    (hc : ittm3Cell c₁ = ittm3Cell c₂) : c₁ = c₂ := by
  ext i
  · exact hs
  · exact hh
  · exact congrFun hc (0, i)
  · exact congrFun hc (1, i)
  · exact congrFun hc (2, i)

private lemma ittm3Cell_limSupConfig {Q I : Type*} (q_lim : Q) (F : Filter I)
    (X : I → ITTM3Config Q) (u : Fin 3 × ℕ) :
    ittm3Cell (ITTM3Config.limSupConfig q_lim F X) u =
      Filter.limsup (fun b ↦ ittm3Cell (X b) u) F := by
  rcases u with ⟨⟨_ | _ | _ | r, hr⟩, i⟩
  · exact ITTM3Config.limSupConfig_inputTape_apply q_lim F X i
  · exact ITTM3Config.limSupConfig_scratchTape_apply q_lim F X i
  · exact ITTM3Config.limSupConfig_outputTape_apply q_lim F X i
  · omega

namespace ITTM3

variable {n : ℕ}

/-- **Hamkins–Lewis countable limit periodicity for $3$-tape ITTMs from arbitrary initial tapes**:
for every $3$-tape ITTM $M$ and any initial input, scratch, and output tapes `inT`, `scrT`, `outT`,
there exist countable limit ordinals $\delta_0 < \delta_1 < \omega_1$ such that
`M.evalConfigTapes inT scrT outT (δ₀ + (δ₁ - δ₀) * ξ + η)` equals
`M.evalConfigTapes inT scrT outT (δ₀ + η)` for all ordinals $\xi$ and $\eta$. -/
theorem exists_countable_limit_strong_looping_tapes (M : ITTM3 n) (inT scrT outT : ℕ → Bool) :
    ∃ δ₀ < (ω₁ : Ordinal.{0}), ∃ δ₁ < (ω₁ : Ordinal.{0}),
      δ₀ < δ₁ ∧ IsSuccLimit δ₀ ∧ IsSuccLimit δ₁ ∧
      ∀ ξ η : Ordinal.{0},
        M.evalConfigTapes inT scrT outT (δ₀ + (δ₁ - δ₀) * ξ + η) =
          M.evalConfigTapes inT scrT outT (δ₀ + η) := by
  simpa only [← M.evalConfigTapes_def inT scrT outT] using
    exists_countable_limit_periodicity ITTM3Config.state ITTM3Config.head ittm3Cell
      ittm3Config_ext_cell (M.initConfigTapes inT scrT outT) M.step
      (ITTMState.limit : ITTMState n)
      (fun F X ↦ ITTM3Config.limSupConfig ITTMState.limit F X)
      (fun F X ↦ ITTM3Config.limSupConfig_state ITTMState.limit F X)
      (fun F X ↦ ITTM3Config.limSupConfig_head ITTMState.limit F X)
      (fun F X u ↦ ittm3Cell_limSupConfig ITTMState.limit F X u)

/-- **Hamkins–Lewis countable limit periodicity for $3$-tape ITTMs**: for every $3$-tape ITTM $M$
and every input tape `input`, there exist countable limit ordinals $\delta_0 < \delta_1 < \omega_1$
such that `M.evalConfig input (δ₀ + (δ₁ - δ₀) * ξ + η) = M.evalConfig input (δ₀ + η)` for all
ordinals $\xi$ and $\eta$. -/
theorem exists_countable_limit_strong_looping (M : ITTM3 n) (input : ℕ → Bool) :
    ∃ δ₀ < (ω₁ : Ordinal.{0}), ∃ δ₁ < (ω₁ : Ordinal.{0}),
      δ₀ < δ₁ ∧ IsSuccLimit δ₀ ∧ IsSuccLimit δ₁ ∧
      ∀ ξ η : Ordinal.{0},
        M.evalConfig input (δ₀ + (δ₁ - δ₀) * ξ + η) = M.evalConfig input (δ₀ + η) := by
  simpa only [← M.evalConfig_def input] using
    M.exists_countable_limit_strong_looping_tapes input (unaryTape 0) (unaryTape 0)

/-- A $3$-tape ITTM $M$ halts on `input` across `Ordinal.{0}` if and only if $M$ reaches
`ITTMState.halt` at some countable ordinal stage $\alpha < \omega_1$. -/
theorem halts_iff_exists_lt_omega_one (M : ITTM3 n) (input : ℕ → Bool) :
    M.Halts input ↔ ∃ α < (ω₁ : Ordinal.{0}), (M.evalConfig input α).state = .halt := by
  rw [halts_iff]
  refine ⟨fun ⟨α, hα⟩ ↦ ?_, fun ⟨α, _, hα⟩ ↦ ⟨α, hα⟩⟩
  obtain ⟨δ₀, _, δ₁, hδ₁, hlt, _, _, hper⟩ := M.exists_countable_limit_strong_looping input
  exact countable_stage_reflection (M.evalConfig input) hδ₁ hlt hper
    (P := fun c ↦ c.state = .halt) hα

/-- Every first halting ordinal stage of a $3$-tape ITTM $M$ on `input` is strictly bounded by the
first uncountable ordinal $\omega_1$. -/
theorem FirstHaltsAt.lt_omega_one {M : ITTM3 n} {input : ℕ → Bool} {α : Ordinal.{0}}
    (h : M.FirstHaltsAt input α) : α < ω₁ := by
  have hhalts : M.Halts input := (M.halts_iff input).mpr ⟨α, h.1⟩
  obtain ⟨α', hα'lt, hα'halt⟩ := (M.halts_iff_exists_lt_omega_one input).mp hhalts
  have hle : α ≤ α' := not_lt.mp fun hlt ↦ h.2 α' hlt hα'halt
  exact hle.trans_lt hα'lt

/-- **Hamkins–Lewis countable halting and strong looping dichotomy for $3$-tape ITTMs**: on any
input tape `input`, either $M$ first halts at a unique countable ordinal stage $\alpha < \omega_1$,
or $M$ never halts and repeats a countable limit cycle transfinitely forever. -/
theorem strong_looping_dichotomy (M : ITTM3 n) (input : ℕ → Bool) :
    (∃! α : Ordinal.{0}, α < ω₁ ∧ M.FirstHaltsAt input α) ∨
      (¬ M.Halts input ∧
        ∃ δ₀ < (ω₁ : Ordinal.{0}), ∃ δ₁ < (ω₁ : Ordinal.{0}),
          δ₀ < δ₁ ∧ IsSuccLimit δ₀ ∧ IsSuccLimit δ₁ ∧
          ∀ ξ η : Ordinal.{0},
            M.evalConfig input (δ₀ + (δ₁ - δ₀) * ξ + η) = M.evalConfig input (δ₀ + η)) := by
  by_cases hH : M.Halts input
  · obtain ⟨α, hα⟩ := (M.exists_firstHaltsAt_iff_halts input).mpr hH
    exact Or.inl ⟨α, ⟨hα.lt_omega_one, hα⟩, fun β ⟨_, hβ⟩ ↦ hβ.unique hα⟩
  · exact Or.inr ⟨hH, M.exists_countable_limit_strong_looping input⟩

end ITTM3

end ThreeTapeStrongLooping

section ClockableOrdinals

/-- Predicate asserting that an ordinal $\alpha$ is *$1$-tape clockable*: there exist $n \in
\mathbb{N}$ and a $1$-tape ITTM $M \in \mathcal{M}^{(1)}_n$ that first halts on the blank tape
`unaryTape 0` at ordinal stage $\alpha$. -/
def IsOneTapeClockableOrdinal (α : Ordinal.{0}) : Prop :=
  ∃ n : ℕ, ∃ M : ITTM1 n, M.FirstHaltsAt (unaryTape 0) α

/-- Definitional equality for `IsOneTapeClockableOrdinal`. -/
lemma isOneTapeClockableOrdinal_def (α : Ordinal.{0}) :
    IsOneTapeClockableOrdinal α = (∃ n : ℕ, ∃ M : ITTM1 n, M.FirstHaltsAt (unaryTape 0) α) := rfl

/-- Characterization of `IsOneTapeClockableOrdinal`: $\alpha$ is the first halting stage on
`unaryTape 0` of some $1$-tape ITTM with finitely many working states. -/
@[simp, grind =]
lemma isOneTapeClockableOrdinal_iff (α : Ordinal.{0}) :
    IsOneTapeClockableOrdinal α ↔ ∃ n : ℕ, ∃ M : ITTM1 n, M.FirstHaltsAt (unaryTape 0) α :=
  Iff.rfl

/-- Predicate asserting that an ordinal $\alpha$ is *$3$-tape clockable* (or simply *clockable*):
there exist $n \in \mathbb{N}$ and a $3$-tape ITTM $M \in \mathcal{M}^{(3)}_n$ that first halts on
the blank tape `unaryTape 0` at ordinal stage $\alpha$. -/
def IsClockableOrdinal (α : Ordinal.{0}) : Prop :=
  ∃ n : ℕ, ∃ M : ITTM3 n, M.FirstHaltsAt (unaryTape 0) α

/-- Definitional equality for `IsClockableOrdinal`. -/
lemma isClockableOrdinal_def (α : Ordinal.{0}) :
    IsClockableOrdinal α = (∃ n : ℕ, ∃ M : ITTM3 n, M.FirstHaltsAt (unaryTape 0) α) := rfl

/-- Characterization of `IsClockableOrdinal`: $\alpha$ is the first halting stage on `unaryTape 0`
of some $3$-tape ITTM with finitely many working states. -/
@[simp, grind =]
lemma isClockableOrdinal_iff (α : Ordinal.{0}) :
    IsClockableOrdinal α ↔ ∃ n : ℕ, ∃ M : ITTM3 n, M.FirstHaltsAt (unaryTape 0) α := Iff.rfl

/-- Every $1$-tape clockable ordinal is $3$-tape clockable via the canonical machine embedding
`ITTM1.toITTM3`. -/
theorem IsOneTapeClockableOrdinal.isClockableOrdinal {α : Ordinal.{0}}
    (h : IsOneTapeClockableOrdinal α) : IsClockableOrdinal α := by
  rcases h with ⟨n, M, hM⟩
  exact ⟨n, M.toITTM3, (M.firstHaltsAt_toITTM3_iff (unaryTape 0) α).mpr hM⟩

/-- No successor-limit ordinal `lam` is $1$-tape clockable, because every $1$-tape ITTM enters
control state `ITTMState.limit` ($\ne$ `ITTMState.halt`) at limit stages. -/
theorem not_isOneTapeClockableOrdinal_of_isSuccLimit {lam : Ordinal.{0}}
    (hlam : IsSuccLimit lam) : ¬ IsOneTapeClockableOrdinal lam := by
  rintro ⟨n, M, hM⟩
  have hst := hM.1
  rw [M.evalConfig_state_of_isSuccLimit (unaryTape 0) hlam] at hst
  nomatch hst

/-- No successor-limit ordinal `lam` is $3$-tape clockable, because every $3$-tape ITTM enters
control state `ITTMState.limit` ($\ne$ `ITTMState.halt`) at limit stages. -/
theorem not_isClockableOrdinal_of_isSuccLimit {lam : Ordinal.{0}}
    (hlam : IsSuccLimit lam) : ¬ IsClockableOrdinal lam := by
  rintro ⟨n, M, hM⟩
  have hst := hM.1
  rw [M.evalConfig_state_of_isSuccLimit (unaryTape 0) hlam] at hst
  nomatch hst

/-- The first infinite ordinal $\omega$ (`Ordinal.omega0`) is not $1$-tape clockable. -/
theorem not_isOneTapeClockableOrdinal_omega0 : ¬ IsOneTapeClockableOrdinal ω :=
  not_isOneTapeClockableOrdinal_of_isSuccLimit isSuccLimit_omega0

/-- The first infinite ordinal $\omega$ (`Ordinal.omega0`) is not $3$-tape clockable. -/
theorem not_isClockableOrdinal_omega0 : ¬ IsClockableOrdinal ω :=
  not_isClockableOrdinal_of_isSuccLimit isSuccLimit_omega0

/-- Every finite ordinal $k \in \mathbb{N}$ is $1$-tape clockable, witnessed by the $k$-work-state
unary writer `finitaryWriteUnaryTM k` embedded via `FinitaryTM.toITTM1`. -/
theorem isOneTapeClockableOrdinal_natCast (k : ℕ) :
    IsOneTapeClockableOrdinal (k : Ordinal.{0}) := by
  refine ⟨k, (finitaryWriteUnaryTM k).toITTM1, ?_⟩
  rw [FinitaryTM.firstHaltsAt_toITTM1_natCast_iff]
  refine ⟨((finitaryWriteUnaryTM k).haltsInStepsOnBlank_iff_haltsInSteps k).mp
    (finitaryWriteUnaryTM_haltsInStepsOnBlank k), fun j hjk ↦ ?_⟩
  exact mt ((finitaryWriteUnaryTM k).haltsInStepsOnBlank_iff_haltsInSteps j).mpr
    (finitaryWriteUnaryTM_not_haltsInStepsOnBlank_of_lt hjk)

/-- Every finite ordinal $k \in \mathbb{N}$ is $3$-tape clockable. -/
theorem isClockableOrdinal_natCast (k : ℕ) : IsClockableOrdinal (k : Ordinal.{0}) :=
  (isOneTapeClockableOrdinal_natCast k).isClockableOrdinal

/-- Every $3$-tape clockable ordinal is strictly less than the first uncountable ordinal
$\omega_1$. -/
theorem IsClockableOrdinal.lt_omega_one {α : Ordinal.{0}} (h : IsClockableOrdinal α) :
    α < ω₁ := by
  rcases h with ⟨_, _, hM⟩
  exact hM.lt_omega_one

/-- Every $1$-tape clockable ordinal is strictly less than the first uncountable ordinal
$\omega_1$. -/
theorem IsOneTapeClockableOrdinal.lt_omega_one {α : Ordinal.{0}}
    (h : IsOneTapeClockableOrdinal α) : α < ω₁ :=
  h.isClockableOrdinal.lt_omega_one

/-- The set of all $3$-tape clockable ordinals in `Ordinal.{0}` is countable. -/
theorem countable_setOf_isClockableOrdinal :
    {α : Ordinal.{0} | IsClockableOrdinal α}.Countable := by
  classical
  let τ : (Σ n : ℕ, ITTM3 n) → Ordinal.{0} := fun p ↦
    if h : ∃ α : Ordinal.{0}, p.2.FirstHaltsAt (unaryTape 0) α then h.choose else 0
  refine (Set.countable_range τ).mono fun α hα ↦ ?_
  rw [Set.mem_ofPred_eq] at hα
  rcases hα with ⟨n, M, hM⟩
  have hex : ∃ β : Ordinal.{0}, M.FirstHaltsAt (unaryTape 0) β := ⟨α, hM⟩
  refine ⟨⟨n, M⟩, ?_⟩
  dsimp only [τ]
  split_ifs
  exact hex.choose_spec.unique hM

/-- The set of all $1$-tape clockable ordinals in `Ordinal.{0}` is countable. -/
theorem countable_setOf_isOneTapeClockableOrdinal :
    {α : Ordinal.{0} | IsOneTapeClockableOrdinal α}.Countable :=
  countable_setOf_isClockableOrdinal.mono fun _ h ↦ h.isClockableOrdinal

/-- **Strict countable supremum bound for clockable ordinals**: there exists a countable ordinal
$\gamma < \omega_1$ strictly bounding every $3$-tape clockable ordinal $\alpha$. -/
theorem exists_lt_omega_one_forall_isClockableOrdinal_lt :
    ∃ γ < (ω₁ : Ordinal.{0}), ∀ α : Ordinal.{0}, IsClockableOrdinal α → α < γ :=
  countable_setOf_isClockableOrdinal.exists_lt_omega_one_forall_lt fun _ hα ↦ hα.lt_omega_one

/-- There exists a countable ordinal $\gamma < \omega_1$ strictly bounding every $1$-tape clockable
ordinal $\alpha$. -/
theorem exists_lt_omega_one_forall_isOneTapeClockableOrdinal_lt :
    ∃ γ < (ω₁ : Ordinal.{0}), ∀ α : Ordinal.{0}, IsOneTapeClockableOrdinal α → α < γ := by
  obtain ⟨γ, hγ, hbound⟩ := exists_lt_omega_one_forall_isClockableOrdinal_lt
  exact ⟨γ, hγ, fun α hα ↦ hbound α hα.isClockableOrdinal⟩

/-- **Existence of countable non-clockable successor ordinals**: there exists a countable ordinal
$\gamma < \omega_1$ such that $\gamma + 1 < \omega_1$ and $\gamma + 1$ is not $3$-tape clockable. -/
theorem exists_lt_omega_one_add_one_not_isClockableOrdinal :
    ∃ γ < (ω₁ : Ordinal.{0}), γ + 1 < ω₁ ∧ ¬ IsClockableOrdinal (γ + 1) := by
  obtain ⟨γ, hγ, hbound⟩ := exists_lt_omega_one_forall_isClockableOrdinal_lt
  refine ⟨γ, hγ, (Cardinal.isSuccLimit_omega 1).add_one_lt hγ, fun hclock ↦ ?_⟩
  exact (Order.lt_add_one_iff.mpr le_rfl).not_gt (hbound (γ + 1) hclock)

/-- There exists a countable ordinal $\gamma < \omega_1$ such that $\gamma + 1 < \omega_1$ and
$\gamma + 1$ is not $1$-tape clockable. -/
theorem exists_lt_omega_one_add_one_not_isOneTapeClockableOrdinal :
    ∃ γ < (ω₁ : Ordinal.{0}), γ + 1 < ω₁ ∧ ¬ IsOneTapeClockableOrdinal (γ + 1) := by
  obtain ⟨γ, hγ, hγ1, hnot⟩ := exists_lt_omega_one_add_one_not_isClockableOrdinal
  exact ⟨γ, hγ, hγ1, fun h ↦ hnot h.isClockableOrdinal⟩

/-- Positive witness for `IsOneTapeClockableOrdinal` on `Ordinal.{0}`. -/
theorem exists_isOneTapeClockableOrdinal : ∃ α : Ordinal.{0}, IsOneTapeClockableOrdinal α :=
  ⟨1, by simpa using isOneTapeClockableOrdinal_natCast 1⟩

/-- Negative witness for `IsOneTapeClockableOrdinal` on `Ordinal.{0}`. -/
theorem exists_not_isOneTapeClockableOrdinal : ∃ α : Ordinal.{0}, ¬ IsOneTapeClockableOrdinal α :=
  ⟨ω, not_isOneTapeClockableOrdinal_omega0⟩

/-- Positive witness for `IsClockableOrdinal` on `Ordinal.{0}`. -/
theorem exists_isClockableOrdinal : ∃ α : Ordinal.{0}, IsClockableOrdinal α :=
  ⟨1, by simpa using isClockableOrdinal_natCast 1⟩

/-- Negative witness for `IsClockableOrdinal` on `Ordinal.{0}`. -/
theorem exists_not_isClockableOrdinal : ∃ α : Ordinal.{0}, ¬ IsClockableOrdinal α :=
  ⟨ω, not_isClockableOrdinal_omega0⟩

/-- The transfinite ordinal $\omega + 1$ is $1$-tape clockable, witnessed by `zeroCleanerITTM1`. -/
theorem isOneTapeClockableOrdinal_omega0_add_one :
    IsOneTapeClockableOrdinal (ω + 1) :=
  ⟨1, zeroCleanerITTM1, zeroCleanerITTM1_firstHaltsAt (unaryTape 0)⟩

/-- The transfinite ordinal $\omega + 1$ is $3$-tape clockable. -/
theorem isClockableOrdinal_omega0_add_one :
    IsClockableOrdinal (ω + 1) :=
  isOneTapeClockableOrdinal_omega0_add_one.isClockableOrdinal

/-- The transfinite ordinal $\omega + \omega + 1$ is $3$-tape clockable, witnessed by
`allZeroDetectorITTM3`. -/
theorem isClockableOrdinal_omega0_add_omega0_add_one :
    IsClockableOrdinal (ω + ω + 1) :=
  ⟨2, allZeroDetectorITTM3, allZeroDetectorITTM3_firstHaltsAt_blank⟩

end ClockableOrdinals
