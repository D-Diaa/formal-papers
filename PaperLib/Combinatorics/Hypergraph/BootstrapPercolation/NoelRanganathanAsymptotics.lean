module

public import PaperLib.Combinatorics.Hypergraph.BootstrapPercolation.NoelRanganathanLift
public import Mathlib.Analysis.Asymptotics.Theta

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Noel–Ranganathan Asymptotic Reduction from `r = 3` to All `r ≥ 3`

This module formalizes the Noel–Ranganathan asymptotic reduction across uniformities: if there
exists a family of forward `K_4^{(3)}`-civilised (in particular, `K_4^{(3)}`-civilised) `3`-uniform
hypergraphs on `Θ(N)` vertices with `K_4^{(3)}`-bootstrap running time `Ω(N^3)`, then for every
fixed integer `r ≥ 3`, the extremal `K_{r+1}^{(r)}`-bootstrap running time satisfies
`M_{r+1}^r(n) = Θ(n^r)` as `n → ∞`.

## Main declarations

- `TauCeti.UniformHypergraph.isTheta_maxBootstrapTime_complete_succ_of_base`: asymptotic reduction
  `maxBootstrapTime (complete r (Fin (r + 1))) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ r)` for all
  `r ≥ 3`.
-/

public section

open Filter

namespace TauCeti.UniformHypergraph

open HypergraphBootstrapPercolation

section NoelRanganathanAsymptotics

private lemma exists_forwardCivilised_family_of_base
    {C₁ C₂ c₀ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hc₀ : 0 < c₀) (N₀ : ℕ)
    (hbase : ∀ N : ℕ, N₀ ≤ N →
      ∃ (v : ℕ) (G₀ : UniformHypergraph 3 (Fin v)),
        G₀.IsForwardCivilised ∧
        C₁ * (N : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ C₂ * (N : ℝ) ∧
        c₀ * (N : ℝ) ^ 3 ≤ (G₀.bootstrapTime (complete 3 (Fin 4)) : ℝ)) :
    ∀ d : ℕ, ∃ (A B γ : ℝ) (M₀ : ℕ), 0 < A ∧ 0 < B ∧ 0 < γ ∧ 1 ≤ M₀ ∧
      ∀ N : ℕ, M₀ ≤ N →
        ∃ (V : Type) (_ : Fintype V) (G₀ : UniformHypergraph (3 + d) V),
          G₀.IsForwardCivilised ∧
          A * (N : ℝ) ≤ (Fintype.card V : ℝ) ∧ (Fintype.card V : ℝ) ≤ B * (N : ℝ) ∧
          γ * (N : ℝ) ^ (3 + d) ≤
            (G₀.bootstrapTime (complete (3 + d) (Fin (3 + d + 1))) : ℝ) := by
  intro d
  induction d with
  | zero =>
    refine ⟨C₁, C₂, c₀, max N₀ 1, hC₁, hC₂, hc₀, le_max_right _ _, fun N hN ↦ ?_⟩
    obtain ⟨v, G₀, hciv, hv1, hv2, htime⟩ := hbase N ((le_max_left _ _).trans hN)
    exact ⟨Fin v, inferInstance, G₀, hciv, by simpa using hv1, by simpa using hv2, htime⟩
  | succ d ih =>
    obtain ⟨A, B, γ, M₀, hA, hB, hγ, hM₀, hstep⟩ := ih
    let r := 3 + d
    have hr : 3 ≤ r := by omega
    refine ⟨A + 1, B + 2 * (r : ℝ) + 3, γ, M₀, by positivity, by positivity, hγ, hM₀,
      fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := hM₀.trans hN
    obtain ⟨V, instV, G₀, hciv, hv1, hv2, htime⟩ := hstep N hN
    let V' := NoelRanganathanLiftVertex r V N
    let G' := noelRanganathanLift G₀ N
    obtain ⟨htime', hciv'⟩ := noelRanganathanLift_isForwardCivilised hr hN1 hciv
    refine ⟨V', inferInstance, G', hciv', ?_, ?_, ?_⟩
    · have hcard : (Fintype.card V' : ℝ) =
          (Fintype.card V : ℝ) + (N : ℝ) + 2 * ((r : ℝ) + 1) * ((N : ℝ) - 1) := by
        rw [card_noelRanganathanLiftVertex, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
          Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_sub hN1,
          Nat.cast_one]
      have hrem_nonneg : 0 ≤ 2 * ((r : ℝ) + 1) * ((N : ℝ) - 1) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        positivity
      nlinarith
    · have hcard : (Fintype.card V' : ℝ) =
          (Fintype.card V : ℝ) + (N : ℝ) + 2 * ((r : ℝ) + 1) * ((N : ℝ) - 1) := by
        rw [card_noelRanganathanLiftVertex, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
          Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_sub hN1,
          Nat.cast_one]
      have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith
    · have htime_ge : (N : ℝ) * (G₀.bootstrapTime (complete r (Fin (r + 1))) : ℝ) ≤
          (G'.bootstrapTime (complete (r + 1) (Fin (r + 2))) : ℝ) := by
        rw [htime']
        exact_mod_cast Nat.le_add_right (N * G₀.bootstrapTime (complete r (Fin (r + 1)))) _
      have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      calc γ * (N : ℝ) ^ (3 + (d + 1))
          = (N : ℝ) * (γ * (N : ℝ) ^ r) := by dsimp [r]; ring
        _ ≤ (N : ℝ) * (G₀.bootstrapTime (complete r (Fin (r + 1))) : ℝ) :=
            mul_le_mul_of_nonneg_left htime hN_nonneg
        _ ≤ (G'.bootstrapTime (complete (r + 1) (Fin (r + 2))) : ℝ) := htime_ge

/-- **Noel–Ranganathan asymptotic reduction**: if there exist constants
`C₁, C₂, c₀ > 0` and `N₀ : ℕ` such that for every `N ≥ N₀` there exists a forward
`K_4^{(3)}`-civilised `3`-uniform hypergraph `G₀` on `v` vertices with `C₁ * N ≤ v ≤ C₂ * N`
and `c₀ * N ^ 3 ≤ G₀.bootstrapTime (complete 3 (Fin 4))`, then for every integer `r ≥ 3`,
`(fun n ↦ (maxBootstrapTime (complete r (Fin (r + 1))) n : ℝ)) =Θ[atTop] (fun n ↦ (n : ℝ) ^ r)`. -/
theorem isTheta_maxBootstrapTime_complete_succ_of_base
    {C₁ C₂ c₀ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hc₀ : 0 < c₀) (N₀ : ℕ)
    (hbase : ∀ N : ℕ, N₀ ≤ N →
      ∃ (v : ℕ) (G₀ : UniformHypergraph 3 (Fin v)),
        G₀.IsForwardCivilised ∧
        C₁ * (N : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ C₂ * (N : ℝ) ∧
        c₀ * (N : ℝ) ^ 3 ≤ (G₀.bootstrapTime (complete 3 (Fin 4)) : ℝ))
    {r : ℕ} (hr : 3 ≤ r) :
    (fun n : ℕ ↦ (maxBootstrapTime (complete r (Fin (r + 1))) n : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ r) := by
  refine ⟨isBigO_maxBootstrapTime_pow (complete r (Fin (r + 1))), ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, r = 3 + d := ⟨r - 3, by omega⟩
  obtain ⟨A, B, γ, M₀, _, hB, hγ, hM₀, hfam⟩ :=
    exists_forwardCivilised_family_of_base hC₁ hC₂ hc₀ N₀ hbase d
  let K : ℕ := Nat.ceil B
  have hK_pos : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hle : B ≤ (K : ℝ) := Nat.le_ceil B
    rw [h0, Nat.cast_zero] at hle
    linarith
  have hBK : B ≤ (K : ℝ) := Nat.le_ceil B
  let n₀ : ℕ := K * M₀
  let c : ℝ := (2 * (K : ℝ)) ^ (3 + d) / γ
  have hc_pos : 0 < c := by positivity
  refine Asymptotics.IsBigO.of_bound c (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
  let N : ℕ := n / K
  have hN_ge : M₀ ≤ N := (Nat.le_div_iff_mul_le hK_pos).mpr (by simpa [n₀, Nat.mul_comm] using hn)
  obtain ⟨V, instV, G₀, _, _, hvB, htime⟩ := hfam N hN_ge
  have hv_le_n : Fintype.card V ≤ n := by
    have hv_real : (Fintype.card V : ℝ) ≤ (n : ℝ) := by
      calc (Fintype.card V : ℝ) ≤ B * (N : ℝ) := hvB
        _ ≤ (K : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hBK (Nat.cast_nonneg N)
        _ = ((K * N : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n K
    exact_mod_cast hv_real
  have hM_ge : (G₀.bootstrapTime (complete (3 + d) (Fin (3 + d + 1))) : ℝ) ≤
      (maxBootstrapTime (complete (3 + d) (Fin (3 + d + 1))) n : ℝ) := by
    exact_mod_cast (bootstrapTime_le_maxBootstrapTime_of_card rfl G₀
      (complete (3 + d) (Fin (3 + d + 1)))).trans
      (maxBootstrapTime_complete_mono (by omega : 2 ≤ 3 + d) le_rfl hv_le_n)
  have hn_le_2KN : (n : ℝ) ≤ 2 * (K : ℝ) * (N : ℝ) := by
    have hdiv : n < K * (N + 1) := Nat.lt_mul_div_succ n hK_pos
    have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hM₀.trans hN_ge
    have hreal : (n : ℝ) ≤ (K : ℝ) * ((N : ℝ) + 1) := by exact_mod_cast le_of_lt hdiv
    nlinarith
  have hpow_le : (n : ℝ) ^ (3 + d) ≤ (2 * (K : ℝ)) ^ (3 + d) * (N : ℝ) ^ (3 + d) := by
    calc (n : ℝ) ^ (3 + d) ≤ (2 * (K : ℝ) * (N : ℝ)) ^ (3 + d) :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_2KN _
      _ = (2 * (K : ℝ)) ^ (3 + d) * (N : ℝ) ^ (3 + d) := mul_pow _ _ _
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc (n : ℝ) ^ (3 + d)
      ≤ (2 * (K : ℝ)) ^ (3 + d) * (N : ℝ) ^ (3 + d) := hpow_le
    _ = c * (γ * (N : ℝ) ^ (3 + d)) := by
        dsimp [c]
        have hγ0 : γ ≠ 0 := ne_of_gt hγ
        field_simp [hγ0]
    _ ≤ c * (G₀.bootstrapTime (complete (3 + d) (Fin (3 + d + 1))) : ℝ) :=
        mul_le_mul_of_nonneg_left htime (le_of_lt hc_pos)
    _ ≤ c * (maxBootstrapTime (complete (3 + d) (Fin (3 + d + 1))) n : ℝ) :=
        mul_le_mul_of_nonneg_left hM_ge (le_of_lt hc_pos)

end NoelRanganathanAsymptotics

end TauCeti.UniformHypergraph
