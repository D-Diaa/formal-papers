module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import PaperLib.Combinatorics.SpectralGraph.GarlandLocalization
public import PaperLib.Combinatorics.SpectralGraph.OppenheimTrickleDown

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

public section

namespace PaperLib.Combinatorics.SpectralGraph.AlevLauExpansion

open scoped BigOperators

/-!
# Alev--Lau Local-to-Global Spectral Expansion on Weighted Pure Simplicial Complexes

This module establishes the Alev--Lau inductive local-to-global spectral expansion bound and
spectral gap lower bound for the higher-order down-up random walk `P_k^∨` on finite weighted pure
`d`-dimensional simplicial complexes, together with its Oppenheim trickle-down corollary.

Faces are indexed by cardinality `r` (`0 ≤ r ≤ d + 1`), so a `k`-dimensional face corresponds to
cardinality `r = k + 1`, the empty face `∅` has cardinality `0` (dimension `-1`), and facets have
cardinality `d + 1` (dimension `d`).

## Main results

* `WeightedPureComplex.hasSpectralBound_downUp_of_upDown`: spectral transfer from `P_r^∧` to
  `P_{r + 1}^∨`.
* `WeightedPureComplex.hasSpectralBound_upDown_step`: one-step Alev--Lau inductive recursion.
* `alev_lau_downUp_bound`: the Alev--Lau local-to-global spectral bound for `P_{k + 1}^∨`.
* `alev_lau_spectral_gap`: the Alev--Lau Poincaré spectral gap lower bound for `P_{k + 1}^∨`.
* `alev_lau_trickle_down_cor`: combined Alev--Lau and Oppenheim trickle-down spectral bound.

## References

* V. L. Alev and L. C. Lau, *Improved analysis of higher order random walks and applications*,
  STOC 2020, 1198–1211.
* I. Oppenheim, *Local spectral expansion approach to high dimensional expanders Part I: Descent
  of spectral gaps*, Discrete Comput. Geom. 59 (2018), no. 2, 293–330.
-/

section AlevLauTheorem

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- Every spectral bound `μ` for the positive-semidefinite up-down walk `P_r^∧` (`1 ≤ r ≤ d`)
is automatically nonnegative. -/
lemma WeightedPureComplex.hasSpectralBound_upDown_nonneg (X : WeightedPureComplex V d)
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) {μ : ℝ}
    (h : X.HasSpectralBound r (X.upDownOp r) μ) : 0 ≤ μ := by
  have hcard : 1 < (X.faces r).card := by
    have := X.card_faces_ge_two hr1 hrd
    omega
  obtain ⟨τ₁, hτ₁, τ₂, hτ₂, hne⟩ := Finset.one_lt_card.mp hcard
  let f : Finset V → ℝ := fun τ =>
    if τ = τ₁ then X.prob r τ₂ else if τ = τ₂ then -X.prob r τ₁ else 0
  have h1 : 0 < X.prob r τ₁ := X.prob_pos (by omega) hτ₁
  have h2 : 0 < X.prob r τ₂ := X.prob_pos (by omega) hτ₂
  have hτ₂' : τ₂ ∈ (X.faces r).erase τ₁ := Finset.mem_erase.mpr ⟨hne.symm, hτ₂⟩
  have hf_exp : X.expect r f = 0 := by
    simp only [WeightedPureComplex.expect_eq_sum, f]
    rw [← Finset.add_sum_erase _ _ hτ₁, ← Finset.add_sum_erase _ _ hτ₂']
    have hrest : ∑ x ∈ ((X.faces r).erase τ₁).erase τ₂,
        X.prob r x * (if x = τ₁ then X.prob r τ₂ else if x = τ₂ then -X.prob r τ₁ else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_erase] at hx
      simp [hx.1, hx.2.1]
    rw [hrest, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl]
    ring
  have hf_norm : 0 < X.normSq r f := by
    simp only [WeightedPureComplex.normSq_eq_inner, WeightedPureComplex.inner_eq_sum, f]
    rw [← Finset.add_sum_erase _ _ hτ₁, ← Finset.add_sum_erase _ _ hτ₂']
    have hrest : ∑ x ∈ ((X.faces r).erase τ₁).erase τ₂,
        X.prob r x * (if x = τ₁ then X.prob r τ₂ else if x = τ₂ then -X.prob r τ₁ else 0) *
          (if x = τ₁ then X.prob r τ₂ else if x = τ₂ then -X.prob r τ₁ else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_erase] at hx
      simp [hx.1, hx.2.1]
    rw [hrest, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl]
    nlinarith [mul_pos h1 h2]
  have hspec : X.inner r f (X.upDownOp r f) ≤ μ * X.normSq r f := h f hf_exp
  have hnonneg : 0 ≤ X.inner r f (X.upDownOp r f) := by
    rw [X.inner_upDownOp hrd, ← WeightedPureComplex.normSq_eq_inner]
    exact X.normSq_nonneg (r + 1) (X.downOp (r + 1) f)
  nlinarith

/-- Spectral transfer from the up-down walk `P_r^∧` on `r`-faces to the down-up walk `P_{r + 1}^∨`
on `(r + 1)`-faces. -/
lemma WeightedPureComplex.hasSpectralBound_downUp_of_upDown (X : WeightedPureComplex V d)
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) {μ : ℝ}
    (h : X.HasSpectralBound r (X.upDownOp r) μ) :
    X.HasSpectralBound (r + 1) (X.downUpOp (r + 1)) μ := by
  intro g hg
  set f : Finset V → ℝ := X.upOp r g
  have hf_exp : X.expect r f = 0 := by
    rw [X.expect_upOp hrd g, hg]
  have hf_bound : X.inner r f (X.upDownOp r f) ≤ μ * X.normSq r f :=
    h f hf_exp
  have hdu : X.inner (r + 1) g (X.downUpOp (r + 1) g) = X.normSq r f := by
    rw [X.inner_downUpOp (r := r + 1) (by omega) (by omega) g g, Nat.add_sub_cancel,
      WeightedPureComplex.normSq_eq_inner]
  have hud : X.inner r f (X.upDownOp r f) = X.normSq (r + 1) (X.downOp (r + 1) f) := by
    rw [X.inner_upDownOp hrd f f, WeightedPureComplex.normSq_eq_inner]
  have hadj : X.inner (r + 1) (X.downOp (r + 1) f) g = X.normSq r f := by
    rw [X.inner_downOp (by omega) (by omega) f g, Nat.add_sub_cancel,
      WeightedPureComplex.normSq_eq_inner]
  have hcs : (X.normSq r f) ^ 2 ≤
      X.normSq (r + 1) (X.downOp (r + 1) f) * X.normSq (r + 1) g := by
    rw [← hadj]
    exact X.inner_sq_le (r + 1) (X.downOp (r + 1) f) g
  have hgnn : 0 ≤ X.normSq (r + 1) g := X.normSq_nonneg (r + 1) g
  have hfnn : 0 ≤ X.normSq r f := X.normSq_nonneg r f
  have hμ : 0 ≤ μ := X.hasSpectralBound_upDown_nonneg hr1 hrd h
  rw [hdu]
  by_cases h0 : X.normSq r f = 0
  · rw [h0]
    exact mul_nonneg hμ hgnn
  · have hpos : 0 < X.normSq r f := lt_of_le_of_ne hfnn (Ne.symm h0)
    have hsq : (X.normSq r f) ^ 2 ≤ μ * X.normSq r f * X.normSq (r + 1) g := by
      calc (X.normSq r f) ^ 2
          ≤ X.normSq (r + 1) (X.downOp (r + 1) f) * X.normSq (r + 1) g := hcs
        _ = X.inner r f (X.upDownOp r f) * X.normSq (r + 1) g := by rw [hud]
        _ ≤ (μ * X.normSq r f) * X.normSq (r + 1) g :=
            mul_le_mul_of_nonneg_right hf_bound hgnn
    nlinarith

/-- One-step Alev-Lau inductive recursion from `P_r^∨` to `P_r^∧`: if `P_r^∨` has spectral gap at
least `δ` and every `(r - 1)`-face link has `λ₂(P_α) ≤ γ ≤ 1`, then `P_r^∧` has spectral gap at
least `(r / (r + 1)) * (1 - γ) * δ`. -/
lemma WeightedPureComplex.hasSpectralBound_upDown_step (X : WeightedPureComplex V d)
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) {γ δ : ℝ} (hγ : γ ≤ 1)
    (hprev : X.HasSpectralBound r (X.downUpOp r) (1 - δ))
    (hlinks : ∀ α : X.faces (r - 1),
      (X.link (r - 1) (by omega) α.1 α.2).HasSpectralBound 1
        (X.linkWalkOp (r - 1) (by omega) α.1 α.2) γ) :
    X.HasSpectralBound r (X.upDownOp r)
      (1 - ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) * (1 - γ) * δ) := by
  intro f hf
  rw [X.inner_upDownOp_eq_lazy hr1 hrd f]
  have h1 := X.garland_upperWalk_bound hr1 hrd hlinks f
  have h2 := hprev f hf
  have hγ' : 0 ≤ 1 - γ := sub_nonneg.mpr hγ
  have h3 : X.inner r f (X.upperWalkOp r f) ≤
      (γ + (1 - γ) * (1 - δ)) * X.normSq r f := by
    nlinarith [hγ']
  grw [h3]
  apply le_of_eq
  rw [← WeightedPureComplex.normSq_eq_inner]
  push_cast
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Base case (`k = 0`, vertices): `P_1^∨` projects onto constants, so `λ₂(P_1^∨) ≤ 0`. -/
lemma WeightedPureComplex.hasSpectralBound_downUp_one (X : WeightedPureComplex V d) :
    X.HasSpectralBound 1 (X.downUpOp 1) 0 := by
  intro f hf
  rw [X.inner_downUpOp_one, hf, mul_zero, zero_mul]

/-- **Alev-Lau Local-to-Global Spectral Expansion Theorem**:
if every `s`-element face link (`0 ≤ s < k`, corresponding to face dimensions `-1 ≤ j ≤ k - 2`)
satisfies `λ₂(P_α) ≤ γ s ≤ 1`, then the down-up random walk `P_{k + 1}^∨` on `k`-dimensional faces
`X(k) = X.faces (k + 1)` satisfies
`λ₂(P_{k + 1}^∨) ≤ 1 - (1 / (k + 1)) * ∏_{s = 0}^{k - 1} (1 - γ s)`. -/
theorem alev_lau_downUp_bound (X : WeightedPureComplex V d) {k : ℕ} (hk : k ≤ d)
    (γ : ℕ → ℝ) (hγ_le : ∀ s < k, γ s ≤ 1)
    (hlinks : ∀ (s : ℕ) (hs : s < k) (α : X.faces s),
      (X.link s (by omega) α.1 α.2).HasSpectralBound 1
        (X.linkWalkOp s (by omega) α.1 α.2) (γ s)) :
    X.HasSpectralBound (k + 1) (X.downUpOp (k + 1))
      (1 - (1 / ((k + 1 : ℕ) : ℝ)) * ∏ s ∈ Finset.range k, (1 - γ s)) := by
  induction k with
  | zero =>
    simpa using X.hasSpectralBound_downUp_one
  | succ k ih =>
    have hprev : X.HasSpectralBound (k + 1) (X.downUpOp (k + 1))
        (1 - (1 / ((k + 1 : ℕ) : ℝ)) * ∏ s ∈ Finset.range k, (1 - γ s)) :=
      ih (by omega) (fun s hs => hγ_le s (by omega))
        (fun s hs α => hlinks s (by omega) α)
    have hup := X.hasSpectralBound_upDown_step (r := k + 1) (by omega) hk
      (hγ_le k (Nat.lt_succ_self k)) hprev (fun α => hlinks k (Nat.lt_succ_self k) α)
    have hdown := X.hasSpectralBound_downUp_of_upDown (r := k + 1) (by omega) hk hup
    have heq :
        1 - (((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ)) * (1 - γ k) *
            ((1 / ((k + 1 : ℕ) : ℝ)) * ∏ s ∈ Finset.range k, (1 - γ s)) =
          1 - (1 / ((k + 1 + 1 : ℕ) : ℝ)) * ∏ s ∈ Finset.range (k + 1), (1 - γ s) := by
      rw [Finset.prod_range_succ]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hk1]
    rwa [heq] at hdown

/-- **Alev-Lau Spectral Gap Lower Bound**:
under the local spectral expansion hypotheses of `alev_lau_downUp_bound`, the Dirichlet form of
the down-up walk `P_{k + 1}^∨` satisfies the Poincaré inequality with spectral gap lower bound
`(1 / (k + 1)) * ∏_{s = 0}^{k - 1} (1 - γ s)`. -/
theorem alev_lau_spectral_gap (X : WeightedPureComplex V d) {k : ℕ} (hk : k ≤ d)
    (γ : ℕ → ℝ) (hγ_le : ∀ s < k, γ s ≤ 1)
    (hlinks : ∀ (s : ℕ) (hs : s < k) (α : X.faces s),
      (X.link s (by omega) α.1 α.2).HasSpectralBound 1
        (X.linkWalkOp s (by omega) α.1 α.2) (γ s))
    (f : Finset V → ℝ) :
    ((1 / ((k + 1 : ℕ) : ℝ)) * ∏ s ∈ Finset.range k, (1 - γ s)) * X.variance (k + 1) f ≤
      X.dirichlet (k + 1) (X.downUpOp (k + 1)) f := by
  have hbound := alev_lau_downUp_bound X hk γ hγ_le hlinks
  have hup_sub : ∀ (g : Finset V → ℝ) (c : ℝ) {α : Finset V}, α ∈ X.faces k →
      X.upOp k (fun σ => g σ - c) α = X.upOp k g α - c := by
    intro g c α hα
    have h1 : X.upOp k (fun σ => g σ - c) α = X.upOp k g α - X.upOp k (fun _ => c) α := by
      simp only [WeightedPureComplex.upOp_apply, mul_sub, Finset.sum_sub_distrib]
    rw [h1, X.upOp_const hk hα c]
  have hdown_sub : ∀ (g : Finset V → ℝ) (c : ℝ) {τ : Finset V}, τ ∈ X.faces (k + 1) →
      X.downOp (k + 1) (fun α => g α - c) τ = X.downOp (k + 1) g τ - c := by
    intro g c τ hτ
    have h1 : X.downOp (k + 1) (fun α => g α - c) τ =
        X.downOp (k + 1) g τ - X.downOp (k + 1) (fun _ => c) τ := by
      simp only [WeightedPureComplex.downOp_apply, Finset.sum_sub_distrib, mul_sub]
    rw [h1, X.downOp_const (r := k + 1) (by omega) (by omega) hτ c]
  have hdir := (X.hasSpectralBound_iff_dirichlet (r := k + 1) (by omega)
    (M := X.downUpOp (k + 1))
    (γ := 1 - (1 / ((k + 1 : ℕ) : ℝ)) * ∏ s ∈ Finset.range k, (1 - γ s))
    ?_ ?_ ?_).mp hbound f
  · simpa only [sub_sub_cancel] using hdir
  · intro g c τ hτ
    simp only [WeightedPureComplex.downUpOp_apply, Nat.add_sub_cancel]
    have hcongr : X.downOp (k + 1) (X.upOp k (fun σ => g σ - c)) τ =
        X.downOp (k + 1) (fun α => X.upOp k g α - c) τ := by
      simp only [WeightedPureComplex.downOp_apply, Nat.add_sub_cancel]
      congr 1
      refine Finset.sum_congr rfl fun α hα => ?_
      exact hup_sub g c (Finset.mem_filter.mp hα).1
    rw [hcongr, hdown_sub _ c hτ]
  · intro g h
    simp only [WeightedPureComplex.downUpOp_eq]
    rw [X.inner_symm (k + 1) g,
      X.inner_downOp (by omega) (by omega),
      X.inner_symm (k + 1 - 1),
      ← X.inner_downOp (by omega) (by omega)]
  · intro τ hτ
    simp only [WeightedPureComplex.downUpOp_apply, Nat.add_sub_cancel]
    have hcongr : X.downOp (k + 1) (X.upOp k (fun _ => 1)) τ =
        X.downOp (k + 1) (fun _ => 1) τ := by
      simp only [WeightedPureComplex.downOp_apply, Nat.add_sub_cancel]
      congr 1
      refine Finset.sum_congr rfl fun α hα => ?_
      exact X.upOp_const hk (Finset.mem_filter.mp hα).1 1
    rw [hcongr, X.downOp_const (r := k + 1) (by omega) (by omega) hτ 1]

/-- **Combined Alev-Lau + Oppenheim Trickle-Down Corollary**:
if all top `(d - 1)`-element face links have `λ₂(P_α) ≤ γ` with `d * γ ≤ 1` and `γ < 1`
(and all lower links are connected), then the down-up walk on `k`-faces (`k ≤ d`) satisfies
`λ₂(P_{k + 1}^∨) ≤ 1 - (1 / (k + 1)) * (1 - d * γ) / (1 - (d - k) * γ)`. -/
theorem alev_lau_trickle_down_cor (X : WeightedPureComplex V d) (hd : 1 ≤ d)
    {k : ℕ} (hk : k ≤ d) {γ : ℝ} (hγ : γ < 1) (hγd : (d : ℝ) * γ ≤ 1)
    (hconn : ∀ (t : ℕ) (ht : t + 2 ≤ d) (α : X.faces t),
      ∃ μ < 1, (X.link t (by omega) α.1 α.2).HasSpectralBound 1
        (X.linkWalkOp t (by omega) α.1 α.2) μ)
    (htop : ∀ α : X.faces (d - 1),
      (X.link (d - 1) (by omega) α.1 α.2).HasSpectralBound 1
        (X.linkWalkOp (d - 1) (by omega) α.1 α.2) γ) :
    X.HasSpectralBound (k + 1) (X.downUpOp (k + 1))
      (1 - (1 / ((k + 1 : ℕ) : ℝ)) *
        ((1 - (d : ℝ) * γ) / (1 - ((d - k : ℕ) : ℝ) * γ))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.zero_add, Nat.sub_zero, Nat.cast_one, div_one, one_mul]
    by_cases h0 : 1 - (d : ℝ) * γ = 0
    · rw [h0, zero_div, sub_zero]
      intro f hf
      have h1 := X.hasSpectralBound_downUp_one f hf
      have hnn : 0 ≤ X.normSq 1 f := X.normSq_nonneg 1 f
      linarith
    · rw [div_self h0, sub_self]
      exact X.hasSpectralBound_downUp_one
  · let a : ℕ → ℝ := fun m => 1 - ((d - m : ℕ) : ℝ) * γ
    have ha_pos : ∀ m, 1 ≤ m → m ≤ d → 0 < a m := by
      intro m hm1 hmd
      change 0 < 1 - ((d - m : ℕ) : ℝ) * γ
      have hlt : ((d - m : ℕ) : ℝ) < (d : ℝ) := by
        exact_mod_cast (show d - m < d by omega)
      by_cases hγ0 : 0 ≤ γ
      · have : ((d - m : ℕ) : ℝ) * γ ≤ (d : ℝ) * γ := by
          exact mul_le_mul_of_nonneg_right hlt.le hγ0
        rcases eq_or_lt_of_le hγ0 with rfl | hγp
        · simp
        · nlinarith [hγp]
      · push Not at hγ0
        have : ((d - m : ℕ) : ℝ) * γ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hγ0.le
        linarith
    let γs : ℕ → ℝ := fun s => γ / (1 - ((d - 1 - s : ℕ) : ℝ) * γ)
    have hγs_le : ∀ s < k, γs s ≤ 1 := by
      intro s hs
      have hden : 0 < 1 - ((d - 1 - s : ℕ) : ℝ) * γ := by
        have h := ha_pos (s + 1) (by omega) (by omega)
        simpa [a, Nat.sub_sub, add_comm] using h
      rw [div_le_one hden]
      have hds_le : ((d - s : ℕ) : ℝ) * γ ≤ 1 := by
        by_cases hγ0 : 0 ≤ γ
        · have hle : ((d - s : ℕ) : ℝ) ≤ (d : ℝ) := by
            exact_mod_cast Nat.sub_le d s
          nlinarith
        · push Not at hγ0
          have : ((d - s : ℕ) : ℝ) * γ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hγ0.le
          linarith
      have hcast : ((d - s : ℕ) : ℝ) = ((d - 1 - s : ℕ) : ℝ) + 1 := by
        have : d - s = d - 1 - s + 1 := by omega
        exact_mod_cast this
      rw [hcast] at hds_le
      linarith
    have hlinks : ∀ (s : ℕ) (hs : s < k) (α : X.faces s),
        (X.link s (by omega) α.1 α.2).HasSpectralBound 1
          (X.linkWalkOp s (by omega) α.1 α.2) (γs s) := by
      intro s hs
      have hsmall : ((d - 1 - s : ℕ) : ℝ) * γ < 1 := by
        have h := ha_pos (s + 1) (by omega) (by omega)
        have h' : 0 < 1 - ((d - 1 - s : ℕ) : ℝ) * γ := by
          simpa [a, Nat.sub_sub, add_comm] using h
        linarith
      exact oppenheim_trickle_down_iterated X (by omega) hγ hsmall
        (fun t _ ht2 α => hconn t ht2 α) htop
    have hbound := alev_lau_downUp_bound X hk γs hγs_le hlinks
    have hprod_mul : ∀ m ≤ k, (∏ s ∈ Finset.range m, (1 - γs s)) * a m = a 0 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, mul_assoc]
        have hden_pos : 0 < a (m + 1) := ha_pos (m + 1) (by omega) (by omega)
        have hden_eq : 1 - ((d - 1 - m : ℕ) : ℝ) * γ = a (m + 1) := by
          simp only [a]
          have : d - 1 - m = d - (m + 1) := by omega
          rw [this]
        have hstep : (1 - γs m) * a (m + 1) = a m := by
          simp only [γs, hden_eq]
          have hne : a (m + 1) ≠ 0 := hden_pos.ne'
          have hcast : ((d - m : ℕ) : ℝ) = ((d - (m + 1) : ℕ) : ℝ) + 1 := by
            have : d - m = d - (m + 1) + 1 := by omega
            exact_mod_cast this
          calc (1 - γ / a (m + 1)) * a (m + 1)
              = a (m + 1) - γ := by field_simp
            _ = a m := by simp only [a, hcast]; ring
        rw [hstep]
        exact ih (by omega)
    have hprod : ∏ s ∈ Finset.range k, (1 - γs s) =
        (1 - (d : ℝ) * γ) / (1 - ((d - k : ℕ) : ℝ) * γ) := by
      have hpos : 0 < a k := ha_pos k hk_pos hk
      have hmul := hprod_mul k le_rfl
      have hdiv : ∏ s ∈ Finset.range k, (1 - γs s) = a 0 / a k := by
        rw [eq_div_iff hpos.ne']
        exact hmul
      simpa [a] using hdiv
    rwa [hprod] at hbound

end AlevLauTheorem

end PaperLib.Combinatorics.SpectralGraph.AlevLauExpansion
