module

public import PaperLib.InformationTheory.ListDecodableDeletionCode.PlanarPercolation

/-!
# Square Asymptotic Lower Expectation for Planar Bernoulli Percolation

This module establishes Seppäläinen's asymptotic lower expectation bound
`𝔼[gridLcsLen] ≥ (2 - ε) * L * √p` on square `Ber(p)^⊗(L × L)` grids when `p` is small and the
macro-scale `L * √p` is large:

1. **Two-scale checkpoint gap (`checkpoint_gap_bound`)**: proves the algebraic concavity gap
   `x + 2 * √(1 - x) = 2 - (1 - √(1 - x)) ^ 2 ≤ 2 - δ ^ 2 / 64` uniformly for `x ∈ [δ / 4, 1]`.
2. **Stationary-to-zero-boundary event coupling (`TauCeti.bernoulliGrid_expected_square_ge`)**:
   couples `Ber(p)^⊗(L × L)` with balanced `Ber(α)^⊗L` top and left boundaries at
   `α = √p / (1 + √p)`, concentrates `G_stat = boolVecCount top + boolVecCount right` from below
   via `TauCeti.bernoulliVec_lower_tail_le_exp`, rules out boundary exits past `⌊δ / 2 * L⌋` via
   `TauCeti.gridPassage_le_boundary_exit_sup` and `M` checkpoints, and concludes
   `𝔼[gridLcsLen] ≥ (2 - ε) * L * √p`.

## Main declarations

- `TauCeti.bernoulliGrid_expected_square_ge`
-/

@[expose] public section

open Finset Function Set

namespace TauCeti

section SquareBounds

private lemma sum4_rot {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    (∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, f a b c d) =
      ∑ d : D, ∑ a : A, ∑ b : B, ∑ c : C, f a b c d := by
  let e : (A × B × C × D) ≃ (D × A × B × C) :=
    { toFun := fun q ↦ (q.2.2.2, q.1, q.2.1, q.2.2.1)
      invFun := fun q ↦ (q.2.1, q.2.2.1, q.2.2.2, q.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let g : D × A × B × C → ℝ := fun q ↦ f q.2.1 q.2.2.1 q.2.2.2 q.1
  have h1 : (∑ q : A × B × C × D, g (e q)) = ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, f a b c d := by
    simp only [Fintype.sum_prod_type, g, e]; rfl
  have h2 : (∑ q : D × A × B × C, g q) = ∑ d : D, ∑ a : A, ∑ b : B, ∑ c : C, f a b c d := by
    simp only [Fintype.sum_prod_type, g]
  rw [← h1, ← h2]
  exact Equiv.sum_comp e g

private def prefixBoolCount {N : ℕ} (d : ℕ) (x : Fin N → Bool) : ℕ :=
  ∑ j : Fin N, if j.1 < d then (if x j then 1 else 0) else 0

private lemma prefix_bool_sum_eq {N d : ℕ} (hd : d ≤ N) (x : Fin N → Bool) :
    prefixBoolCount d x = boolVecCount (fun j : Fin d ↦ x ⟨j.1, by omega⟩) := by
  unfold prefixBoolCount
  rw [boolVecCount_def]
  have hsplit : (∑ j : Fin N, if j.1 < d then (if x j then 1 else 0) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < d), (if x j then 1 else 0) := by
    rw [Finset.sum_filter]
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun (j : Fin d) _ ↦ (⟨j.1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact ⟨⟨k.1, hk.2⟩, Finset.mem_univ _, rfl⟩
  · intro j _; rfl

private lemma subGridFrom_anti {R C r₁ r₂ c₁ c₂ : ℕ} (η : Fin R → Fin C → Bool)
    (hr₁ : r₁ ≤ r₂) (hr₂ : r₂ ≤ R) (hc₁ : c₁ ≤ c₂) (hc₂ : c₂ ≤ C) :
    gridLcsLen (subGridFrom η r₂ c₂ hr₂ hc₂) ≤
      gridLcsLen (subGridFrom η r₁ c₁ (hr₁.trans hr₂) (hc₁.trans hc₂)) := by
  have hk : gridLcsLen (subGridFrom η r₂ c₂ hr₂ hc₂) ≤
      gridLcsLen (subGridFrom η r₂ c₂ hr₂ hc₂) := le_rfl
  rw [le_gridLcsLen_iff] at hk ⊢
  rcases hk with ⟨f, g, hf, hg, hη⟩
  refine ⟨fun t ↦ ⟨r₂ - r₁ + (f t).1, by omega⟩, fun t ↦ ⟨c₂ - c₁ + (g t).1, by omega⟩,
    fun a b hab ↦ Fin.lt_def.mpr (Nat.add_lt_add_left (hf hab) _),
    fun a b hab ↦ Fin.lt_def.mpr (Nat.add_lt_add_left (hg hab) _), fun t ↦ ?_⟩
  simpa only [subGridFrom_def, show r₁ + (r₂ - r₁ + (f t).1) = r₂ + (f t).1 by omega,
    show c₁ + (c₂ - c₁ + (g t).1) = c₂ + (g t).1 by omega] using hη t

private lemma checkpoint_gap_bound {x δ : ℝ} (hδ : 0 < δ) (hx_lo : δ / 4 ≤ x) (hx_hi : x ≤ 1) :
    x + 2 * Real.sqrt (1 - x) ≤ 2 - δ ^ 2 / 64 := by
  set u : ℝ := Real.sqrt (1 - x)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hu_le : u ≤ 1 - x / 2 := by
    have h1 : 0 ≤ 1 - x / 2 := by linarith
    have h2 : u ^ 2 ≤ (1 - x / 2) ^ 2 := by nlinarith [hu_sq]
    nlinarith
  have h1u : δ / 8 ≤ 1 - u := by linarith
  have hsq : (δ / 8) ^ 2 ≤ (1 - u) ^ 2 := by nlinarith
  nlinarith [hu_sq, hsq]

private lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hx ((lt_add_one x).le.trans (by simpa [add_comm] using Real.add_one_le_exp x))

private lemma prefix_vec_tail_le {L d : ℕ} (hd : d ≤ L) {q μ t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hμ_ge : (d : ℝ) * q ≤ μ) (hμ_pos : 0 < μ) (ht : 0 < t) :
    (∑ x : Fin L → Bool, bernoulliVecWeight q x *
        if μ + t ≤ (prefixBoolCount d x : ℝ) then 1 else 0) ≤
      Real.exp (-(t ^ 2) / (8 * μ + 4 * t)) := by
  simp_rw [prefix_bool_sum_eq hd]
  rw [sum_bernoulliVecWeight_prefix q hd
    (fun y ↦ if μ + t ≤ (boolVecCount y : ℝ) then (1 : ℝ) else 0)]
  have hfilt : (∑ y : Fin d → Bool, bernoulliVecWeight q y *
        if μ + t ≤ (boolVecCount y : ℝ) then (1 : ℝ) else 0) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool ↦ μ + t ≤ (boolVecCount y : ℝ)),
        bernoulliVecWeight q y := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
  rw [hfilt]
  exact bernoulliVec_tail_le_exp hq0 hq1 hμ_ge hμ_pos ht

private lemma subgrid_tail_le {L r₀ c₀ : ℕ} (hr : r₀ ≤ L) (hc : c₀ ≤ L) {p μ t : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hμ_ge : Real.sqrt (((L - r₀ : ℕ) : ℝ) * ((L - c₀ : ℕ) : ℝ) * p) ≤ μ)
    (hμ_pos : 0 < μ) (ht : 0 < t) :
    (∑ η : Fin L → Fin L → Bool, bernoulliGridWeight p η *
        if 2 * μ + 2 * t ≤ (gridLcsLen (subGridFrom η r₀ c₀ hr hc) : ℝ) then 1 else 0) ≤
      2 * Real.exp (-(t ^ 2) / (8 * μ + 4 * t)) := by
  rw [sum_bernoulliGridWeight_subGridFrom p r₀ c₀ hr hc
    (fun η' ↦ if 2 * μ + 2 * t ≤ (gridLcsLen η' : ℝ) then (1 : ℝ) else 0)]
  have hfilt : (∑ η' : Fin (L - r₀) → Fin (L - c₀) → Bool, bernoulliGridWeight p η' *
        if 2 * μ + 2 * t ≤ (gridLcsLen η' : ℝ) then (1 : ℝ) else 0) =
      ∑ η' ∈ Finset.univ.filter
        (fun η' : Fin (L - r₀) → Fin (L - c₀) → Bool ↦ 2 * μ + 2 * t ≤ (gridLcsLen η' : ℝ)),
        bernoulliGridWeight p η' := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun η' _ ↦ by split_ifs <;> ring
  rw [hfilt]
  exact bernoulliGrid_upper_tail_le (L - r₀) (L - c₀) hp0 hp1 hμ_ge hμ_pos ht

private lemma square_good_pointwise {L M d₀ step : ℕ} {δ γ Λ : ℝ}
    (hδ_pos : 0 < δ) (hγ_def : γ = δ ^ 2 / 64) (hM_pos : 0 < M)
    (hstep_def : step = L / M + 1) (hd₀_le : d₀ ≤ L)
    (hd₀_ge : δ / 4 * (L : ℝ) ≤ (d₀ : ℝ))
    {top left : Fin L → Bool} {η : Fin L → Fin L → Bool}
    (htop_lo : ¬ (boolVecCount top : ℝ) ≤ (1 - γ / 16) * Λ)
    (hright_lo : ¬ (boolVecCount (burkeGridRightBoundary top left η) : ℝ) ≤ (1 - γ / 16) * Λ)
    (htop_0 : ¬ δ * Λ ≤ (prefixBoolCount d₀ top : ℝ))
    (hleft_0 : ¬ δ * Λ ≤ (prefixBoolCount d₀ left : ℝ))
    (hchk : ∀ m : Fin M,
      let cm := min L (max d₀ (m.1 * step))
      let dm := min L ((m.1 + 1) * step)
      let xm : ℝ := (cm : ℝ) / (L : ℝ)
      ¬ ((xm + γ / 4) * Λ + γ / 4 * Λ ≤ (prefixBoolCount dm top : ℝ)) ∧
      ¬ ((2 * Real.sqrt (1 - xm) + γ / 4) * Λ ≤
          (gridLcsLen (subGridFrom η 0 cm (Nat.zero_le L) (Nat.min_le_left _ _)) : ℝ)) ∧
      ¬ ((xm + γ / 4) * Λ + γ / 4 * Λ ≤ (prefixBoolCount dm left : ℝ)) ∧
      ¬ ((2 * Real.sqrt (1 - xm) + γ / 4) * Λ ≤
          (gridLcsLen (subGridFrom η cm 0 (Nat.min_le_left _ _) (Nat.zero_le L)) : ℝ)))
    (hL_pos : 0 < L) :
    (2 - γ / 8 - δ) * Λ ≤ (gridLcsLen η : ℝ) := by
  have hγ_pos : 0 < γ := by rw [hγ_def]; positivity
  have hG_gt : (2 - γ / 8) * Λ <
      (gridPassage (fun j ↦ if top j then 1 else 0) (fun i ↦ if left i then 1 else 0) η
        (Fin.last L) (Fin.last L) : ℝ) := by
    rw [gridPassage_bool_eq_top_add_right, Nat.cast_add]
    push Not at htop_lo hright_lo
    linarith
  have hstep_gt : 0 < step := by rw [hstep_def]; exact Nat.succ_pos _
  have hdiv_lt : ∀ idx ≤ L, idx / step < M := fun idx hidx ↦ by
    rw [Nat.div_lt_iff_lt_mul hstep_gt, hstep_def]
    nlinarith [Nat.div_add_mod L M, Nat.mod_lt L hM_pos]
  rcases gridPassage_le_boundary_exit_sup
      (fun j ↦ if top j then 1 else 0) (fun i ↦ if left i then 1 else 0) η with
    ⟨exitTop, idx, hExitT, hExitL⟩
  cases exitTop
  · rcases hExitL rfl with ⟨hidxL, hG_le⟩
    by_cases hcase : idx ≤ d₀
    · have hpref_le : (∑ i : Fin L, if i.1 < idx then (if left i then 1 else 0) else 0) ≤
          prefixBoolCount d₀ left := by
        unfold prefixBoolCount; exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
      have hsub_le := gridLcsLen_subGridFrom_le η idx 0 hidxL (Nat.zero_le L)
      have htot : (gridPassage (fun j ↦ if top j then 1 else 0)
            (fun i ↦ if left i then 1 else 0) η (Fin.last L) (Fin.last L) : ℝ) ≤
          (prefixBoolCount d₀ left : ℝ) + (gridLcsLen η : ℝ) := by
        exact_mod_cast hG_le.trans (Nat.add_le_add hpref_le hsub_le)
      push Not at hleft_0
      linarith
    · exfalso
      let m : Fin M := ⟨idx / step, hdiv_lt idx hidxL⟩
      rcases hchk m with ⟨_, _, hlp, hlg⟩
      set cm := min L (max d₀ (m.1 * step))
      set dm := min L ((m.1 + 1) * step)
      set xm : ℝ := (cm : ℝ) / (L : ℝ)
      have hcm_le : cm ≤ idx := by
        dsimp [cm, m]
        exact min_le_of_right_le (max_le (by omega) (Nat.div_mul_le_self idx step))
      have hidx_dm : idx ≤ dm := by
        dsimp [dm, m]
        exact le_min hidxL (by rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ idx hstep_gt).le)
      have hd₀_cm : d₀ ≤ cm := le_min hd₀_le (le_max_left _ _)
      have hxm_lo : δ / 4 ≤ xm := by
        dsimp [xm]
        rw [le_div_iff₀ (by exact_mod_cast hL_pos)]
        exact hd₀_ge.trans (by exact_mod_cast hd₀_cm)
      have hxm_hi : xm ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast Nat.min_le_left L _) (by positivity)
      have hpref_le : (∑ i : Fin L, if i.1 < idx then (if left i then 1 else 0) else 0) ≤
          prefixBoolCount dm left := by
        unfold prefixBoolCount; exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
      have hsub_le : gridLcsLen (subGridFrom η idx 0 hidxL (Nat.zero_le L)) ≤
          gridLcsLen (subGridFrom η cm 0 (Nat.min_le_left _ _) (Nat.zero_le L)) :=
        subGridFrom_anti η hcm_le hidxL le_rfl (Nat.zero_le L)
      have htot : (gridPassage (fun j ↦ if top j then 1 else 0)
            (fun i ↦ if left i then 1 else 0) η (Fin.last L) (Fin.last L) : ℝ) ≤
          (prefixBoolCount dm left : ℝ) +
            (gridLcsLen (subGridFrom η cm 0 (Nat.min_le_left _ _) (Nat.zero_le L)) : ℝ) := by
        exact_mod_cast hG_le.trans (Nat.add_le_add hpref_le hsub_le)
      have hgap := checkpoint_gap_bound hδ_pos hxm_lo hxm_hi
      rw [← hγ_def] at hgap
      push Not at hlp hlg
      nlinarith
  · rcases hExitT rfl with ⟨hidxL, hG_le⟩
    by_cases hcase : idx ≤ d₀
    · have hpref_le : (∑ j : Fin L, if j.1 < idx then (if top j then 1 else 0) else 0) ≤
          prefixBoolCount d₀ top := by
        unfold prefixBoolCount; exact Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
      have hsub_le := gridLcsLen_subGridFrom_le η 0 idx (Nat.zero_le L) hidxL
      have htot : (gridPassage (fun j ↦ if top j then 1 else 0)
            (fun i ↦ if left i then 1 else 0) η (Fin.last L) (Fin.last L) : ℝ) ≤
          (prefixBoolCount d₀ top : ℝ) + (gridLcsLen η : ℝ) := by
        exact_mod_cast hG_le.trans (Nat.add_le_add hpref_le hsub_le)
      push Not at htop_0
      linarith
    · exfalso
      let m : Fin M := ⟨idx / step, hdiv_lt idx hidxL⟩
      rcases hchk m with ⟨htp, htg, _, _⟩
      set cm := min L (max d₀ (m.1 * step))
      set dm := min L ((m.1 + 1) * step)
      set xm : ℝ := (cm : ℝ) / (L : ℝ)
      have hcm_le : cm ≤ idx := by
        dsimp [cm, m]
        exact min_le_of_right_le (max_le (by omega) (Nat.div_mul_le_self idx step))
      have hidx_dm : idx ≤ dm := by
        dsimp [dm, m]
        exact le_min hidxL (by rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ idx hstep_gt).le)
      have hd₀_cm : d₀ ≤ cm := le_min hd₀_le (le_max_left _ _)
      have hxm_lo : δ / 4 ≤ xm := by
        dsimp [xm]
        rw [le_div_iff₀ (by exact_mod_cast hL_pos)]
        exact hd₀_ge.trans (by exact_mod_cast hd₀_cm)
      have hxm_hi : xm ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast Nat.min_le_left L _) (by positivity)
      have hpref_le : (∑ j : Fin L, if j.1 < idx then (if top j then 1 else 0) else 0) ≤
          prefixBoolCount dm top := by
        unfold prefixBoolCount; exact Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
      have hsub_le : gridLcsLen (subGridFrom η 0 idx (Nat.zero_le L) hidxL) ≤
          gridLcsLen (subGridFrom η 0 cm (Nat.zero_le L) (Nat.min_le_left _ _)) :=
        subGridFrom_anti η le_rfl (Nat.zero_le L) hcm_le hidxL
      have htot : (gridPassage (fun j ↦ if top j then 1 else 0)
            (fun i ↦ if left i then 1 else 0) η (Fin.last L) (Fin.last L) : ℝ) ≤
          (prefixBoolCount dm top : ℝ) +
            (gridLcsLen (subGridFrom η 0 cm (Nat.zero_le L) (Nat.min_le_left _ _)) : ℝ) := by
        exact_mod_cast hG_le.trans (Nat.add_le_add hpref_le hsub_le)
      have hgap := checkpoint_gap_bound hδ_pos hxm_lo hxm_hi
      rw [← hγ_def] at hgap
      push Not at htp htg
      nlinarith

private lemma square_checkpoint_single_tail {L M d₀ step : ℕ} {α p γ Λ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1) (hΛ_ge1 : 1 ≤ Λ)
    (hs_eq : (L : ℝ) * Real.sqrt p = Λ) (hα_le : α ≤ Real.sqrt p)
    (hs_small : Real.sqrt p ≤ γ / 8) (hM_ge : 8 / γ ≤ (M : ℝ))
    (hstep_def : step = L / M + 1) (hL_pos : 0 < L) (m : Fin M) :
    let cm := min L (max d₀ (m.1 * step))
    let dm := min L ((m.1 + 1) * step)
    let xm : ℝ := (cm : ℝ) / (L : ℝ)
    (∑ x : Fin L → Bool, bernoulliVecWeight α x *
        if (xm + γ / 4) * Λ + γ / 4 * Λ ≤ (prefixBoolCount dm x : ℝ) then 1 else 0) ≤
      Real.exp (-(γ ^ 2 / 8192) * Λ) ∧
    (∑ η : Fin L → Fin L → Bool, bernoulliGridWeight p η *
        if (2 * Real.sqrt (1 - xm) + γ / 4) * Λ ≤
          (gridLcsLen (subGridFrom η 0 cm (Nat.zero_le L) (Nat.min_le_left _ _)) : ℝ)
          then 1 else 0) ≤
      2 * Real.exp (-(γ ^ 2 / 8192) * Λ) ∧
    (∑ η : Fin L → Fin L → Bool, bernoulliGridWeight p η *
        if (2 * Real.sqrt (1 - xm) + γ / 4) * Λ ≤
          (gridLcsLen (subGridFrom η cm 0 (Nat.min_le_left _ _) (Nat.zero_le L)) : ℝ)
          then 1 else 0) ≤
      2 * Real.exp (-(γ ^ 2 / 8192) * Λ) := by
  intro cm dm xm
  have hΛ_pos : 0 < Λ := by linarith
  have hL_rpos : (0 : ℝ) < L := by exact_mod_cast hL_pos
  have hxm_nn : 0 ≤ xm := by positivity
  have hxm_le1 : xm ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.min_le_left L _) hL_rpos.le
  have hdm_le_cm : dm ≤ cm + step := by
    dsimp [dm, cm]
    by_cases h : max d₀ (m.1 * step) ≤ L
    · rw [min_eq_right h]
      exact (Nat.min_le_right _ _).trans (by
        rw [Nat.succ_mul]; exact Nat.add_le_add_right (le_max_right _ _) step)
    · rw [min_eq_left (Nat.le_of_not_le h)]
      exact (Nat.min_le_left _ _).trans (Nat.le_add_right L step)
  have hdm_mean : (dm : ℝ) * α ≤ (xm + γ / 4) * Λ := by
    have hs_nn : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
    have hstep_r : (step : ℝ) * Real.sqrt p ≤ γ / 4 * Λ := by
      have hdiv_le : ((L / M : ℕ) : ℝ) ≤ (L : ℝ) / (M : ℝ) := by
        have hM_pos : (0 : ℝ) < M := by linarith [show 0 < 8 / γ by positivity]
        rw [le_div_iff₀ hM_pos]
        exact_mod_cast Nat.div_mul_le_self L M
      have hLM : (L : ℝ) / (M : ℝ) * Real.sqrt p ≤ γ / 8 * Λ := by
        have hM_pos : (0 : ℝ) < M := by linarith [show 0 < 8 / γ by positivity]
        have h1 : (1 : ℝ) / (M : ℝ) ≤ γ / 8 := by
          rw [div_le_iff₀ hM_pos]
          have := (div_le_iff₀ hγ_pos).mp hM_ge
          linarith
        calc
          (L : ℝ) / (M : ℝ) * Real.sqrt p =
              ((1 : ℝ) / (M : ℝ)) * ((L : ℝ) * Real.sqrt p) := by ring
          _ ≤ (γ / 8) * Λ := by rw [hs_eq]; exact mul_le_mul_of_nonneg_right h1 hΛ_pos.le
      have hsΛ : Real.sqrt p ≤ γ / 8 * Λ := by nlinarith
      calc
        (step : ℝ) * Real.sqrt p = (((L / M : ℕ) : ℝ) + 1) * Real.sqrt p := by
          rw [hstep_def]; push_cast; ring
        _ ≤ ((L : ℝ) / (M : ℝ) + 1) * Real.sqrt p :=
          mul_le_mul_of_nonneg_right (by linarith) hs_nn
        _ = (L : ℝ) / (M : ℝ) * Real.sqrt p + Real.sqrt p := by ring
        _ ≤ γ / 8 * Λ + γ / 8 * Λ := add_le_add hLM hsΛ
        _ = γ / 4 * Λ := by ring
    have hcm_s : (cm : ℝ) * Real.sqrt p = xm * Λ := by
      dsimp [xm]; rw [← hs_eq]; field_simp [hL_rpos.ne']
    calc
      (dm : ℝ) * α ≤ (dm : ℝ) * Real.sqrt p := mul_le_mul_of_nonneg_left hα_le (by positivity)
      _ ≤ ((cm : ℝ) + (step : ℝ)) * Real.sqrt p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdm_le_cm) hs_nn
      _ = (cm : ℝ) * Real.sqrt p + (step : ℝ) * Real.sqrt p := by ring
      _ ≤ xm * Λ + γ / 4 * Λ := by linarith
      _ = (xm + γ / 4) * Λ := by ring
  have hp1_tail :
      (∑ x : Fin L → Bool, bernoulliVecWeight α x *
          if (xm + γ / 4) * Λ + γ / 4 * Λ ≤ (prefixBoolCount dm x : ℝ) then 1 else 0) ≤
        Real.exp (-(γ ^ 2 / 8192) * Λ) := by
    refine (prefix_vec_tail_le (Nat.min_le_left L _) hα0 hα1 hdm_mean
      (by positivity) (by positivity)).trans (Real.exp_le_exp.mpr ?_)
    have hden_pos : 0 < 8 * ((xm + γ / 4) * Λ) + 4 * (γ / 4 * Λ) := by positivity
    have hden_le : 8 * ((xm + γ / 4) * Λ) + 4 * (γ / 4 * Λ) ≤ 16 * Λ := by nlinarith
    rw [div_le_iff₀ hden_pos]
    nlinarith [sq_nonneg γ]
  have hsub_sqrt : Real.sqrt ((L : ℝ) * ((L - cm : ℕ) : ℝ) * p) = Real.sqrt (1 - xm) * Λ := by
    have hcmL : cm ≤ L := Nat.min_le_left _ _
    have hsub_r : ((L - cm : ℕ) : ℝ) = (1 - xm) * (L : ℝ) := by
      rw [Nat.cast_sub hcmL]; dsimp [xm]; field_simp [hL_rpos.ne']
    rw [hsub_r, show (L : ℝ) * ((1 - xm) * (L : ℝ)) * p =
        (1 - xm) * (((L : ℝ) * Real.sqrt p) ^ 2) by
      rw [mul_pow, Real.sq_sqrt hp0]; ring,
      Real.sqrt_mul (by linarith), hs_eq, Real.sqrt_sq hΛ_pos.le]
  set μg : ℝ := (Real.sqrt (1 - xm) + γ / 16) * Λ
  set tg : ℝ := γ / 16 * Λ
  have h2μt : 2 * μg + 2 * tg = (2 * Real.sqrt (1 - xm) + γ / 4) * Λ := by dsimp [μg, tg]; ring
  have hμg_ge1 : Real.sqrt (((L - 0 : ℕ) : ℝ) * ((L - cm : ℕ) : ℝ) * p) ≤ μg := by
    rw [Nat.sub_zero, hsub_sqrt]; dsimp [μg]; nlinarith
  have hμg_ge2 : Real.sqrt (((L - cm : ℕ) : ℝ) * ((L - 0 : ℕ) : ℝ) * p) ≤ μg := by
    rw [Nat.sub_zero, show ((L - cm : ℕ) : ℝ) * (L : ℝ) * p = (L : ℝ) * ((L - cm : ℕ) : ℝ) * p
      by ring, hsub_sqrt]
    dsimp [μg]; nlinarith
  have hexp_g : Real.exp (-(tg ^ 2) / (8 * μg + 4 * tg)) ≤ Real.exp (-(γ ^ 2 / 8192) * Λ) := by
    apply Real.exp_le_exp.mpr
    have hu1 : Real.sqrt (1 - xm) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have hden_pos : 0 < 8 * μg + 4 * tg := by dsimp [μg, tg]; positivity
    have hden_le : 8 * μg + 4 * tg ≤ 16 * Λ := by dsimp [μg, tg]; nlinarith
    rw [div_le_iff₀ hden_pos]
    dsimp [tg]
    nlinarith [sq_nonneg γ]
  refine ⟨hp1_tail, ?_, ?_⟩
  · rw [← h2μt]
    exact (subgrid_tail_le (Nat.zero_le L) (Nat.min_le_left _ _) hp0 hp1
      hμg_ge1 (by dsimp [μg]; positivity) (by dsimp [tg]; positivity)).trans
      (mul_le_mul_of_nonneg_left hexp_g (by norm_num))
  · rw [← h2μt]
    exact (subgrid_tail_le (Nat.min_le_left _ _) (Nat.zero_le L) hp0 hp1
      hμg_ge2 (by dsimp [μg]; positivity) (by dsimp [tg]; positivity)).trans
      (mul_le_mul_of_nonneg_left hexp_g (by norm_num))

private lemma sum_joint_top {L : ℕ} (α p : ℝ) (f : (Fin L → Bool) → ℝ) :
    (∑ top : Fin L → Bool, ∑ left : Fin L → Bool, ∑ η : Fin L → Fin L → Bool,
      bernoulliVecWeight α top * bernoulliVecWeight α left * bernoulliGridWeight p η * f top) =
      ∑ top : Fin L → Bool, bernoulliVecWeight α top * f top := by
  refine Finset.sum_congr rfl fun top _ ↦ ?_
  have h1 : ∀ left : Fin L → Bool,
      (∑ η : Fin L → Fin L → Bool,
        bernoulliVecWeight α top * bernoulliVecWeight α left * bernoulliGridWeight p η * f top) =
      bernoulliVecWeight α top * f top * bernoulliVecWeight α left *
        ∑ η : Fin L → Fin L → Bool, bernoulliGridWeight p η := by
    intro left; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1, sum_bernoulliGridWeight]
  have hleft1 : (∑ left : Fin L → Bool,
      bernoulliVecWeight α top * f top * bernoulliVecWeight α left * 1) =
      bernoulliVecWeight α top * f top * ∑ left : Fin L → Bool, bernoulliVecWeight α left := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hleft1, sum_bernoulliVecWeight, mul_one]

private lemma sum_joint_left {L : ℕ} (α p : ℝ) (f : (Fin L → Bool) → ℝ) :
    (∑ top : Fin L → Bool, ∑ left : Fin L → Bool, ∑ η : Fin L → Fin L → Bool,
      bernoulliVecWeight α top * bernoulliVecWeight α left * bernoulliGridWeight p η * f left) =
      ∑ left : Fin L → Bool, bernoulliVecWeight α left * f left := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun left _ ↦ ?_
  have h1 : ∀ top : Fin L → Bool,
      (∑ η : Fin L → Fin L → Bool,
        bernoulliVecWeight α top * bernoulliVecWeight α left * bernoulliGridWeight p η * f left) =
      bernoulliVecWeight α left * f left * bernoulliVecWeight α top *
        ∑ η : Fin L → Fin L → Bool, bernoulliGridWeight p η := by
    intro top; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1, sum_bernoulliGridWeight]
  have htop1 : (∑ top : Fin L → Bool,
      bernoulliVecWeight α left * f left * bernoulliVecWeight α top * 1) =
      bernoulliVecWeight α left * f left * ∑ top : Fin L → Bool, bernoulliVecWeight α top := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htop1, sum_bernoulliVecWeight, mul_one]

private lemma sum_joint_grid {L : ℕ} (α p : ℝ) (f : (Fin L → Fin L → Bool) → ℝ) :
    (∑ top : Fin L → Bool, ∑ left : Fin L → Bool, ∑ η : Fin L → Fin L → Bool,
      bernoulliVecWeight α top * bernoulliVecWeight α left * bernoulliGridWeight p η * f η) =
      ∑ η : Fin L → Fin L → Bool, bernoulliGridWeight p η * f η := by
  have h1 : ∀ (top left : Fin L → Bool),
      (∑ η : Fin L → Fin L → Bool,
        bernoulliVecWeight α top * bernoulliVecWeight α left * bernoulliGridWeight p η * f η) =
      bernoulliVecWeight α top * bernoulliVecWeight α left *
        ∑ η : Fin L → Fin L → Bool, bernoulliGridWeight p η * f η := by
    intro top left; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1]
  have h2 : ∀ top : Fin L → Bool,
      (∑ left : Fin L → Bool, bernoulliVecWeight α top * bernoulliVecWeight α left *
        ∑ η : Fin L → Fin L → Bool, bernoulliGridWeight p η * f η) =
      bernoulliVecWeight α top * ∑ η : Fin L → Fin L → Bool, bernoulliGridWeight p η * f η := by
    intro top
    have : (∑ left : Fin L → Bool, bernoulliVecWeight α top * bernoulliVecWeight α left *
          ∑ η : Fin L → Fin L → Bool, bernoulliGridWeight p η * f η) =
        bernoulliVecWeight α top * (∑ left : Fin L → Bool, bernoulliVecWeight α left) *
          ∑ η : Fin L → Fin L → Bool, bernoulliGridWeight p η * f η := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [this, sum_bernoulliVecWeight, mul_one]
  simp_rw [h2, ← Finset.sum_mul, sum_bernoulliVecWeight, one_mul]

private lemma sum_joint_right {L : ℕ} {α p : ℝ} (hbal : α * α = p * (1 - α) * (1 - α))
    (f : (Fin L → Bool) → ℝ) :
    (∑ top : Fin L → Bool, ∑ left : Fin L → Bool, ∑ η : Fin L → Fin L → Bool,
      bernoulliVecWeight α top * bernoulliVecWeight α left * bernoulliGridWeight p η *
        f (burkeGridRightBoundary top left η)) =
      ∑ out : Fin L → Bool, bernoulliVecWeight α out * f out := by
  have hpart : ∀ (top left : Fin L → Bool) (η : Fin L → Fin L → Bool),
      f (burkeGridRightBoundary top left η) =
        ∑ out : Fin L → Bool,
          (if burkeGridRightBoundary top left η = out then 1 else 0) * f out := by
    intro top left η
    rw [Finset.sum_eq_single (burkeGridRightBoundary top left η)]
    · simp
    · intro out _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hpart, Finset.mul_sum]
  rw [sum4_rot]
  refine Finset.sum_congr rfl fun out _ ↦ ?_
  have hfac : (∑ top : Fin L → Bool, ∑ left : Fin L → Bool, ∑ η : Fin L → Fin L → Bool,
        bernoulliVecWeight α top * bernoulliVecWeight α left * bernoulliGridWeight p η *
          ((if burkeGridRightBoundary top left η = out then 1 else 0) * f out)) =
      (∑ top : Fin L → Bool, ∑ left : Fin L → Bool, ∑ η : Fin L → Fin L → Bool,
        bernoulliVecWeight α top * bernoulliVecWeight α left * bernoulliGridWeight p η *
          if burkeGridRightBoundary top left η = out then 1 else 0) * f out := by
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfac, sum_burkeGridRightBoundary_weight_eq hbal]

private noncomputable def squareCheckpointTerm {L : ℕ} (M d₀ step : ℕ) (γ Λ : ℝ)
    (top left : Fin L → Bool) (η : Fin L → Fin L → Bool) (m : Fin M) : ℕ :=
  let cm := min L (max d₀ (m.1 * step))
  let dm := min L ((m.1 + 1) * step)
  let xm : ℝ := (cm : ℝ) / (L : ℝ)
  (if (xm + γ / 4) * Λ + γ / 4 * Λ ≤ (prefixBoolCount dm top : ℝ) then 1 else 0) +
  (if (2 * Real.sqrt (1 - xm) + γ / 4) * Λ ≤
      (gridLcsLen (subGridFrom η 0 cm (Nat.zero_le L) (Nat.min_le_left _ _)) : ℝ)
    then 1 else 0) +
  (if (xm + γ / 4) * Λ + γ / 4 * Λ ≤ (prefixBoolCount dm left : ℝ) then 1 else 0) +
  (if (2 * Real.sqrt (1 - xm) + γ / 4) * Λ ≤
      (gridLcsLen (subGridFrom η cm 0 (Nat.min_le_left _ _) (Nat.zero_le L)) : ℝ)
    then 1 else 0)

private noncomputable def squareBadCount {L : ℕ} (M d₀ step : ℕ) (δ γ Λ : ℝ)
    (top left : Fin L → Bool) (η : Fin L → Fin L → Bool) : ℕ :=
  (if (boolVecCount top : ℝ) ≤ (1 - γ / 16) * Λ then 1 else 0) +
  (if (boolVecCount (burkeGridRightBoundary top left η) : ℝ) ≤ (1 - γ / 16) * Λ then 1 else 0) +
  (if δ * Λ ≤ (prefixBoolCount d₀ top : ℝ) then 1 else 0) +
  (if δ * Λ ≤ (prefixBoolCount d₀ left : ℝ) then 1 else 0) +
  ∑ m : Fin M, squareCheckpointTerm M d₀ step γ Λ top left η m

private lemma nat_ite_eq_zero {P : Prop} [Decidable P] (h : (if P then 1 else 0) = 0) : ¬ P := by
  intro hp; simp [hp] at h

private lemma square_bad_expected_le {L M d₀ step : ℕ} {α p δ γ Λ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hbal : α * α = p * (1 - α) * (1 - α))
    (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hγ_def : γ = δ ^ 2 / 64)
    (hΛ_ge1 : 1 ≤ Λ) (hs_eq : (L : ℝ) * Real.sqrt p = Λ)
    (hα_le_s : α ≤ Real.sqrt p) (hα_ge : (1 - γ / 32) * Λ ≤ (L : ℝ) * α)
    (hs_small : Real.sqrt p ≤ γ / 8) (hM_ge : 8 / γ ≤ (M : ℝ))
    (hd₀_le : d₀ ≤ L) (hd₀_mean : (d₀ : ℝ) * α ≤ δ / 2 * Λ)
    (hstep_def : step = L / M + 1) (hL_pos : 0 < L) :
    (∑ top : Fin L → Bool, ∑ left : Fin L → Bool, ∑ η : Fin L → Fin L → Bool,
      bernoulliVecWeight α top * bernoulliVecWeight α left * bernoulliGridWeight p η *
        (squareBadCount M d₀ step δ γ Λ top left η : ℝ)) ≤
      (4 + 6 * (M : ℝ)) * Real.exp (-(γ ^ 2 / 8192) * Λ) := by
  have hγ_pos : 0 < γ := by rw [hγ_def]; positivity
  have hγ_le1 : γ ≤ 1 := by rw [hγ_def]; nlinarith
  have hΛ_pos : 0 < Λ := by linarith
  unfold squareBadCount
  simp_rw [Nat.cast_add, Nat.cast_sum, mul_add, Finset.sum_add_distrib]
  have hLα_le : (L : ℝ) * α ≤ Λ := by
    rw [← hs_eq]; exact mul_le_mul_of_nonneg_left hα_le_s (by positivity)
  have hlow_vec :
      (∑ x : Fin L → Bool, bernoulliVecWeight α x *
          ((if (boolVecCount x : ℝ) ≤ (1 - γ / 16) * Λ then 1 else 0 : ℕ) : ℝ)) ≤
        Real.exp (-(γ ^ 2 / 8192) * Λ) := by
    have hfilt : (∑ x : Fin L → Bool, bernoulliVecWeight α x *
          ((if (boolVecCount x : ℝ) ≤ (1 - γ / 16) * Λ then 1 else 0 : ℕ) : ℝ)) =
        ∑ x ∈ Finset.univ.filter
          (fun x : Fin L → Bool ↦ (boolVecCount x : ℝ) ≤ (1 - γ / 32) * Λ - γ / 32 * Λ),
          bernoulliVecWeight α x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [show (1 - γ / 32) * Λ - γ / 32 * Λ = (1 - γ / 16) * Λ by ring]
      split_ifs <;> simp
    rw [hfilt]
    refine (bernoulliVec_lower_tail_le_exp hα0 hα1 hα_ge hLα_le hΛ_pos (by positivity)).trans
      (Real.exp_le_exp.mpr ?_)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg γ]
  have hd₀_vec :
      (∑ x : Fin L → Bool, bernoulliVecWeight α x *
          ((if δ * Λ ≤ (prefixBoolCount d₀ x : ℝ) then 1 else 0 : ℕ) : ℝ)) ≤
        Real.exp (-(γ ^ 2 / 8192) * Λ) := by
    have heq : ∀ x : Fin L → Bool,
        ((if δ * Λ ≤ (prefixBoolCount d₀ x : ℝ) then 1 else 0 : ℕ) : ℝ) =
        if δ / 2 * Λ + δ / 2 * Λ ≤ (prefixBoolCount d₀ x : ℝ) then 1 else 0 := by
      intro x; rw [show δ / 2 * Λ + δ / 2 * Λ = δ * Λ by ring]; split_ifs <;> simp
    simp_rw [heq]
    refine (prefix_vec_tail_le hd₀_le hα0 hα1 hd₀_mean (by positivity) (by positivity)).trans
      (Real.exp_le_exp.mpr ?_)
    have hden_pos : 0 < 8 * (δ / 2 * Λ) + 4 * (δ / 2 * Λ) := by positivity
    rw [div_le_iff₀ hden_pos]
    have hγδ : γ ^ 2 * δ ≤ δ ^ 2 := by
      have h1 : γ * δ ≤ 1 := by nlinarith
      have h2 : γ * (γ * δ) ≤ γ * 1 := mul_le_mul_of_nonneg_left h1 hγ_pos.le
      have h3 : γ ≤ δ ^ 2 := by rw [hγ_def]; linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_right hγδ (sq_nonneg Λ)
    calc
      -((δ / 2 * Λ) ^ 2) = -(1 / 4) * (δ ^ 2 * Λ ^ 2) := by ring
      _ ≤ -(6 / 8192) * (δ ^ 2 * Λ ^ 2) := by nlinarith [sq_nonneg (δ * Λ)]
      _ ≤ -(6 / 8192) * (γ ^ 2 * δ * Λ ^ 2) := by linarith [hmul]
      _ = -(γ ^ 2 / 8192) * Λ * (8 * (δ / 2 * Λ) + 4 * (δ / 2 * Λ)) := by ring
  have ht1 := sum_joint_top (L := L) α p
    (fun top ↦ ((if (boolVecCount top : ℝ) ≤ (1 - γ / 16) * Λ then 1 else 0 : ℕ) : ℝ))
  have ht2 := sum_joint_right (L := L) hbal
    (fun out ↦ ((if (boolVecCount out : ℝ) ≤ (1 - γ / 16) * Λ then 1 else 0 : ℕ) : ℝ))
  have ht3 := sum_joint_top (L := L) α p
    (fun top ↦ ((if δ * Λ ≤ (prefixBoolCount d₀ top : ℝ) then 1 else 0 : ℕ) : ℝ))
  have ht4 := sum_joint_left (L := L) α p
    (fun left ↦ ((if δ * Λ ≤ (prefixBoolCount d₀ left : ℝ) then 1 else 0 : ℕ) : ℝ))
  have ht5 : (∑ top : Fin L → Bool, ∑ left : Fin L → Bool, ∑ η : Fin L → Fin L → Bool,
        bernoulliVecWeight α top * bernoulliVecWeight α left * bernoulliGridWeight p η *
          ∑ m : Fin M, (squareCheckpointTerm M d₀ step γ Λ top left η m : ℝ)) ≤
      6 * (M : ℝ) * Real.exp (-(γ ^ 2 / 8192) * Λ) := by
    simp_rw [Finset.mul_sum]
    rw [sum4_rot]
    refine (Finset.sum_le_card_nsmul Finset.univ _ (6 * Real.exp (-(γ ^ 2 / 8192) * Λ))
      fun m _ ↦ ?_).trans (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith)
    rcases square_checkpoint_single_tail (d₀ := d₀) hα0 hα1 hp0 hp1 hγ_pos hγ_le1 hΛ_ge1 hs_eq
      hα_le_s hs_small hM_ge hstep_def hL_pos m with ⟨hm_vec, hm_g1, hm_g2⟩
    unfold squareCheckpointTerm
    dsimp only
    have hcast_ite : ∀ P : Prop, [Decidable P] → (((if P then 1 else 0 : ℕ) : ℝ)) =
        if P then (1 : ℝ) else 0 := fun P _ ↦ by split_ifs <;> simp
    simp_rw [Nat.cast_add, hcast_ite, mul_add, Finset.sum_add_distrib]
    rw [sum_joint_top, sum_joint_grid, sum_joint_left, sum_joint_grid]
    linarith
  rw [ht1, ht2, ht3, ht4]
  linarith

private lemma expected_one_sub_le {L : ℕ} {α p C : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (B : (Fin L → Bool) → (Fin L → Bool) → (Fin L → Fin L → Bool) → ℝ)
    (F : (Fin L → Fin L → Bool) → ℝ)
    (hpt : ∀ top left η, C * (1 - B top left η) ≤ F η) :
    C * (1 - ∑ top : Fin L → Bool, ∑ left : Fin L → Bool, ∑ η : Fin L → Fin L → Bool,
      bernoulliVecWeight α top * bernoulliVecWeight α left * bernoulliGridWeight p η *
        B top left η) ≤
      ∑ η : Fin L → Fin L → Bool, bernoulliGridWeight p η * F η := by
  rw [← sum_joint_grid α p F]
  have h1 : (∑ top : Fin L → Bool, ∑ left : Fin L → Bool, ∑ η : Fin L → Fin L → Bool,
      bernoulliVecWeight α top * bernoulliVecWeight α left * bernoulliGridWeight p η *
        (C * (1 - B top left η))) =
      C * ((∑ top : Fin L → Bool, ∑ left : Fin L → Bool, ∑ η : Fin L → Fin L → Bool,
        bernoulliVecWeight α top * bernoulliVecWeight α left * bernoulliGridWeight p η * 1) -
        ∑ top : Fin L → Bool, ∑ left : Fin L → Bool, ∑ η : Fin L → Fin L → Bool,
          bernoulliVecWeight α top * bernoulliVecWeight α left * bernoulliGridWeight p η *
            B top left η) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun top _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun left _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun η _ ↦ by ring
  rw [sum_joint_grid α p (fun _ ↦ (1 : ℝ))] at h1
  simp only [mul_one, sum_bernoulliGridWeight] at h1
  rw [← h1]
  exact Finset.sum_le_sum fun top _ ↦ Finset.sum_le_sum fun left _ ↦
    Finset.sum_le_sum fun η _ ↦ mul_le_mul_of_nonneg_left (hpt top left η)
      (mul_nonneg (mul_nonneg (bernoulliVecWeight_nonneg hα0 hα1 top)
        (bernoulliVecWeight_nonneg hα0 hα1 left)) (bernoulliGridWeight_nonneg hp0 hp1 η))

/-- **Square Asymptotic Lower Expectation Bound**: for every `ε > 0`, there exist `p₀ > 0` and
`Λ₀ > 0` such that for every `L : ℕ` and `p ∈ (0, p₀]` satisfying `Λ₀ ≤ L * √p`, the expected
`gridLcsLen` on `Ber(p)^⊗(L × L)` is at least `(2 - ε) * L * √p`. -/
theorem bernoulliGrid_expected_square_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ > 0, ∃ Λ₀ > 0, ∀ (L : ℕ) {p : ℝ}, 0 < p → p ≤ p₀ →
      Λ₀ ≤ (L : ℝ) * Real.sqrt p →
      (2 - ε) * (L : ℝ) * Real.sqrt p ≤
        ∑ η : Fin L → Fin L → Bool, bernoulliGridWeight p η * (gridLcsLen η : ℝ) := by
  set δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have h4δ_le : 4 * δ ≤ ε := by have := min_le_left (ε / 4) (1 / 2); linarith
  set γ : ℝ := δ ^ 2 / 64
  have hγ_pos : 0 < γ := by positivity
  have hγ_le_δ : γ ≤ δ := by dsimp [γ]; nlinarith
  set M : ℕ := Nat.ceil (8 / γ) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_ge : 8 / γ ≤ (M : ℝ) := by dsimp [M]; push_cast; linarith [Nat.le_ceil (8 / γ)]
  set c₀ : ℝ := γ ^ 2 / 8192
  have hc₀_pos : 0 < c₀ := by positivity
  set s₀ : ℝ := min (γ / 32) (1 / 2)
  have hs₀_pos : 0 < s₀ := by positivity
  refine ⟨s₀ ^ 2, by positivity,
    max (4 / δ + 1) ((4 + 6 * (M : ℝ)) / (c₀ * δ) + 1), by positivity, ?_⟩
  intro L p hp_pos hp_le hΛ_ge
  set s : ℝ := Real.sqrt p
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hp_pos
  have hs_le_s₀ : s ≤ s₀ := by rw [← Real.sqrt_sq hs₀_pos.le]; exact Real.sqrt_le_sqrt hp_le
  have hs_le_γ32 : s ≤ γ / 32 := hs_le_s₀.trans (min_le_left _ _)
  have hs_le_half : s ≤ 1 / 2 := hs_le_s₀.trans (min_le_right _ _)
  have hp0 : 0 ≤ p := hp_pos.le
  have hp1 : p ≤ 1 := by have : p = s ^ 2 := (Real.sq_sqrt hp0).symm; nlinarith
  set Λ : ℝ := (L : ℝ) * s
  have hΛ_ge1 : 4 / δ + 1 ≤ Λ := (le_max_left _ _).trans hΛ_ge
  have hΛ_ge2 : (4 + 6 * (M : ℝ)) / (c₀ * δ) + 1 ≤ Λ := (le_max_right _ _).trans hΛ_ge
  have hΛ_pos : 0 < Λ := by linarith [show 0 < 4 / δ by positivity]
  have hL_ge : 4 / δ + 1 ≤ (L : ℝ) := by nlinarith
  have hL_pos : 0 < L := by
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hL_ge
    linarith [show 0 < 4 / δ by positivity]
  set d₀ : ℕ := Nat.floor (δ / 2 * (L : ℝ))
  have hd₀_le : d₀ ≤ L := by
    have hL_nn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hd₀_r : (d₀ : ℝ) ≤ L := (Nat.floor_le (by positivity)).trans (by nlinarith)
    exact_mod_cast hd₀_r
  have hd₀_ge : δ / 4 * (L : ℝ) ≤ (d₀ : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (δ / 2 * (L : ℝ))
    have h1 : 1 ≤ δ / 4 * (L : ℝ) := by
      have := mul_le_mul_of_nonneg_left hL_ge (show 0 ≤ δ / 4 by positivity)
      have hinv : δ / 4 * (4 / δ) = 1 := by field_simp [hδ_pos.ne']
      linarith
    linarith
  set step : ℕ := L / M + 1
  set α : ℝ := s / (1 + s)
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hα_le_s : α ≤ s := div_le_self hs_pos.le (by linarith)
  have hbal : α * α = p * (1 - α) * (1 - α) := by
    have hd : 1 + s ≠ 0 := by positivity
    have hsq : s ^ 2 = p := Real.sq_sqrt hp0
    dsimp [α]; field_simp [hd]; nlinarith [hsq]
  have hα_ge : (1 - γ / 32) * Λ ≤ (L : ℝ) * α := by
    have h1 : 1 - s ≤ 1 / (1 + s) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg s]
    calc
      (1 - γ / 32) * Λ ≤ (1 - s) * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ_pos.le
      _ ≤ (1 / (1 + s)) * ((L : ℝ) * s) := mul_le_mul_of_nonneg_right h1 hΛ_pos.le
      _ = (L : ℝ) * α := by dsimp [α]; ring
  have hd₀_mean : (d₀ : ℝ) * α ≤ δ / 2 * Λ := by
    calc
      (d₀ : ℝ) * α ≤ (δ / 2 * (L : ℝ)) * s :=
        mul_le_mul (Nat.floor_le (by positivity)) hα_le_s hα0 (by positivity)
      _ = δ / 2 * Λ := by dsimp [Λ]; ring
  have hpt : ∀ (top left : Fin L → Bool) (η : Fin L → Fin L → Bool),
      (2 - γ / 8 - δ) * Λ *
          (1 - (squareBadCount M d₀ step δ γ Λ top left η : ℝ)) ≤ (gridLcsLen η : ℝ) := by
    intro top left η
    by_cases hB0 : squareBadCount M d₀ step δ γ Λ top left η = 0
    · rw [hB0, Nat.cast_zero, sub_zero, mul_one]
      unfold squareBadCount at hB0
      set S := ∑ m : Fin M, squareCheckpointTerm M d₀ step γ Λ top left η m
      have h1 : ¬ (boolVecCount top : ℝ) ≤ (1 - γ / 16) * Λ :=
        nat_ite_eq_zero (by omega)
      have h2 : ¬ (boolVecCount (burkeGridRightBoundary top left η) : ℝ) ≤ (1 - γ / 16) * Λ :=
        nat_ite_eq_zero (by omega)
      have h3 : ¬ δ * Λ ≤ (prefixBoolCount d₀ top : ℝ) := nat_ite_eq_zero (by omega)
      have h4 : ¬ δ * Λ ≤ (prefixBoolCount d₀ left : ℝ) := nat_ite_eq_zero (by omega)
      have hS0 : S = 0 := by omega
      have h5 : ∀ m : Fin M,
          let cm := min L (max d₀ (m.1 * step))
          let dm := min L ((m.1 + 1) * step)
          let xm : ℝ := (cm : ℝ) / (L : ℝ)
          ¬ ((xm + γ / 4) * Λ + γ / 4 * Λ ≤ (prefixBoolCount dm top : ℝ)) ∧
          ¬ ((2 * Real.sqrt (1 - xm) + γ / 4) * Λ ≤
              (gridLcsLen (subGridFrom η 0 cm (Nat.zero_le L) (Nat.min_le_left _ _)) : ℝ)) ∧
          ¬ ((xm + γ / 4) * Λ + γ / 4 * Λ ≤ (prefixBoolCount dm left : ℝ)) ∧
          ¬ ((2 * Real.sqrt (1 - xm) + γ / 4) * Λ ≤
              (gridLcsLen (subGridFrom η cm 0 (Nat.min_le_left _ _) (Nat.zero_le L)) : ℝ)) := by
        intro m
        have hm0 := Finset.sum_eq_zero_iff.mp hS0 m (Finset.mem_univ m)
        unfold squareCheckpointTerm at hm0
        dsimp only at hm0 ⊢
        exact ⟨nat_ite_eq_zero (by omega), nat_ite_eq_zero (by omega),
          nat_ite_eq_zero (by omega), nat_ite_eq_zero (by omega)⟩
      exact square_good_pointwise hδ_pos rfl hM_pos rfl hd₀_le hd₀_ge h1 h2 h3 h4 h5 hL_pos
    · have h1 : (1 : ℝ) ≤ (squareBadCount M d₀ step δ γ Λ top left η : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hB0
      have hcoeff : 0 ≤ (2 - γ / 8 - δ) * Λ :=
        mul_nonneg (by linarith only [hγ_le_δ, hδ_half]) hΛ_pos.le
      have hle0 : (2 - γ / 8 - δ) * Λ *
          (1 - (squareBadCount M d₀ step δ γ Λ top left η : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcoeff (by linarith only [h1])
      exact hle0.trans (Nat.cast_nonneg _)
  have hint := expected_one_sub_le hα0 hα1 hp0 hp1
    (fun top left η ↦ (squareBadCount M d₀ step δ γ Λ top left η : ℝ))
    (fun η ↦ (gridLcsLen η : ℝ)) hpt
  have hs_small : Real.sqrt p ≤ γ / 8 := by change s ≤ γ / 8; linarith only [hs_le_γ32, hγ_pos]
  have hB_exp := square_bad_expected_le hα0 hα1 hp0 hp1 hbal hδ_pos hδ_half rfl
    (by linarith only [hΛ_ge1, show 0 < 4 / δ by positivity]) rfl hα_le_s hα_ge
    hs_small hM_ge hd₀_le hd₀_mean rfl hL_pos
  have hB_le_δ : (4 + 6 * (M : ℝ)) * Real.exp (-(γ ^ 2 / 8192) * Λ) ≤ δ := by
    have hexp := exp_neg_le_inv (show 0 < c₀ * Λ by positivity)
    have hc₀_eq : -(γ ^ 2 / 8192) * Λ = -(c₀ * Λ) := by dsimp [c₀]; ring
    rw [hc₀_eq]
    calc
      (4 + 6 * (M : ℝ)) * Real.exp (-(c₀ * Λ))
          ≤ (4 + 6 * (M : ℝ)) * (1 / (c₀ * Λ)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ δ := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        have h2 := (div_le_iff₀ (show 0 < c₀ * δ by positivity)).mp
          (by linarith only [hΛ_ge2] : (4 + 6 * (M : ℝ)) / (c₀ * δ) ≤ Λ)
        linarith only [h2]
  have hmain_ge : (2 - ε) * Λ ≤ (2 - γ / 8 - δ) * Λ * (1 - δ) := by
    have hfac : 2 - ε ≤ (2 - γ / 8 - δ) * (1 - δ) := by
      nlinarith only [h4δ_le, hγ_le_δ, hδ_pos, hδ_half]
    exact (mul_le_mul_of_nonneg_right hfac hΛ_pos.le).trans_eq (by ring)
  have hcoeff_nn : 0 ≤ (2 - γ / 8 - δ) * Λ :=
    mul_nonneg (by linarith only [hγ_le_δ, hδ_half]) hΛ_pos.le
  rw [mul_assoc]
  exact hmain_ge.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_left (hB_exp.trans hB_le_δ) 1)
    hcoeff_nn).trans hint)

end SquareBounds

end TauCeti
