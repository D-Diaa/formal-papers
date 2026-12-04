/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.LaplacianSubgraphSpectrum
public import TauCeti.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds

/-!
# Rayleigh Secant Bound and Graph-Partition Isomorphisms

This module provides reusable Rayleigh quotient and vertex-partition infrastructure for
degree-constrained combinatorial Laplacian eigenvalue bounds on finite simple graphs:

1. **Quadratic-form bound for `maxLapEigenvalue`**
   (`SimpleGraph.maxLapEigenvalue_le_of_forall_dotProduct_le`): if `y ⬝ᵥ L(G) y ≤ M (y ⬝ᵥ y)`
   everywhere with `0 ≤ M`, then `λ_max(G) ≤ M`.
2. **Kernel vanishing on complements of isolated subsets**
   (`SimpleGraph.ascLapEigenvalue_le_zero_of_isolated_subset`): if `L ⊆ V` consists of isolated
   vertices of `H` with `|L| < |V|`, then `H.ascLapEigenvalue ⟨|L|, _⟩ ≤ 0`.
3. **Partition isomorphisms to `K_k ⊕_g H`** and **`K_k ⊕_g m K_1`**
   (`SimpleGraph.exists_iso_top_sum_graph_of_partition`,
   `SimpleGraph.exists_iso_top_sum_bot_of_partition`).
4. **Farber–Kaminer secant Cauchy–Schwarz Rayleigh bound**
   (`SimpleGraph.ascLapEigenvalue_le_of_nonuniv_compl`): for `2 ≤ |L|`, `2 ≤ |Lᶜ|`,
   `1 ≤ d' ≤ |Lᶜ|`, if every `u ∈ L` has `H.degree u ≤ d'` and every `s ∈ Lᶜ` has at most
   `|L| - 1` neighbors in `L`, then `H.ascLapEigenvalue ⟨|L|, _⟩ ≤ d' + |L| - 1`.
-/

public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

section RayleighAndPartition

/-- If `y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) ≤ M * (y ⬝ᵥ y)` for every `y : V → ℝ` and `0 ≤ M`, then
`G.maxLapEigenvalue ≤ M`. -/
theorem maxLapEigenvalue_le_of_forall_dotProduct_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : ℝ} (hM0 : 0 ≤ M)
    (h : ∀ y : V → ℝ, y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) ≤ M * (y ⬝ᵥ y)) :
    G.maxLapEigenvalue ≤ M := by
  classical
  by_cases hne : Nonempty V
  · have hpos : 0 < Fintype.card V := Fintype.card_pos
    let hH := G.isHermitian_lapMatrix ℝ
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let i₀ : V := e ⟨0, hpos⟩
    let y : V → ℝ := ⇑(hH.eigenvectorBasis i₀)
    have hy1 : y ⬝ᵥ y = 1 := by
      have hnorm : ‖hH.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 i₀, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, y, Real.norm_eq_abs, sq_abs] using hnorm
    have hymax : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) = G.maxLapEigenvalue := by
      rw [hH.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hy1, mul_one,
        maxLapEigenvalue_def]
      simp [hpos, Matrix.IsHermitian.eigenvalues, i₀, e]
    have hle := h y
    rw [hymax, hy1, mul_one] at hle
    exact hle
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [maxLapEigenvalue_isEmpty]
    exact hM0

/-- If every vertex in `L` is isolated in `H` (`∀ u ∈ L, ∀ w, ¬ H.Adj u w`) and
`|L| < |V|`, then `H.ascLapEigenvalue ⟨L.card, hk⟩ ≤ 0`. -/
theorem ascLapEigenvalue_le_zero_of_isolated_subset {V : Type*} [Fintype V]
    (H : SimpleGraph V) (L : Finset V) (hk : L.card < Fintype.card V)
    (hisol : ∀ u ∈ L, ∀ w : V, ¬ H.Adj u w) :
    H.ascLapEigenvalue ⟨L.card, hk⟩ ≤ 0 := by
  classical
  let S : Finset V := Lᶜ
  have hcompl : L.card + S.card = Fintype.card V := Finset.card_add_card_compl L
  have hS_pos : 0 < S.card := by omega
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp hS_pos
  let F : Submodule ℝ (V → ℝ) :=
    { carrier := {x | ∃ c : ℝ, ∀ s ∈ S, x s = c}
      zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
      add_mem' := by
        rintro x y ⟨cx, hx⟩ ⟨cy, hy⟩
        exact ⟨cx + cy, fun s hs ↦ by simp [hx s hs, hy s hs]⟩
      smul_mem' := by
        rintro r x ⟨cx, hx⟩
        exact ⟨r * cx, fun s hs ↦ by simp [hx s hs]⟩ }
  let e : F ≃ₗ[ℝ] (L → ℝ) × ℝ :=
    { toFun := fun x ↦ (fun u ↦ x.1 u.1, x.1 s₀)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨y, c⟩ ↦
        ⟨fun v ↦ if hv : v ∈ L then y ⟨v, hv⟩ else c, c, fun s hs ↦ by
          have : s ∉ L := Finset.mem_compl.mp hs
          simp [this]⟩
      left_inv := fun ⟨x, c, hc⟩ ↦ Subtype.ext <| funext fun v ↦ by
        by_cases hv : v ∈ L
        · simp [hv]
        · have hvS : v ∈ S := Finset.mem_compl.mpr hv
          simp [hv, hc s₀ hs₀, hc v hvS]
      right_inv := fun ⟨y, c⟩ ↦ by
        have hs₀L : s₀ ∉ L := Finset.mem_compl.mp hs₀
        ext v
        · simp [v.2]
        · simp [hs₀L] }
  have hF_dim : Module.finrank ℝ F = L.card + 1 := by
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Module.finrank_self]
  rw [ascLapEigenvalue_apply, ← (H.isHermitian_lapMatrix ℝ).eigenvaluesInc_def,
    (H.isHermitian_lapMatrix ℝ).eigenvaluesInc_eq_minMaxFunctional]
  have hbddB : BddBelow {r : ℝ | ∃ F' : Submodule ℝ (V → ℝ),
      Module.finrank ℝ F' = L.card + 1 ∧
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (H.lapMatrix ℝ)) F' = r} := by
    have : Nonempty V := ⟨s₀⟩
    refine ⟨(H.isHermitian_lapMatrix ℝ).eigenvaluesInc ⟨0, Fintype.card_pos⟩, ?_⟩
    rintro r ⟨F', hF', rfl⟩
    obtain ⟨x, hxF', hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (h : F' = ⊥) ↦ by
      rw [h, finrank_bot] at hF'; omega
    exact ((H.isHermitian_lapMatrix ℝ).eigenvaluesInc_zero_le_rayleighQuotient hx0).trans
      (le_csSup ((H.isHermitian_lapMatrix ℝ).bddAbove_rayleighQuotient F') ⟨x, hxF', hx0, rfl⟩)
  refine (csInf_le hbddB ⟨F, hF_dim, rfl⟩).trans ?_
  obtain ⟨x₀, hx₀F, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (h : F = ⊥) ↦ by
    rw [h, finrank_bot] at hF_dim; omega
  refine csSup_le ⟨_, x₀, hx₀F, hx₀0, rfl⟩ ?_
  rintro r ⟨x, ⟨c, hc⟩, hxne, rfl⟩
  rw [Matrix.rayleighQuotient_le_iff hxne, zero_mul, ← Matrix.toLinearMap₂'_apply',
    H.lapMatrix_toLinearMap₂' ℝ x]
  have hsum : ∑ w₁ : V, ∑ w₂ : V, (if H.Adj w₁ w₂ then (x w₁ - x w₂) ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun w₁ _ ↦ Finset.sum_eq_zero fun w₂ _ ↦ ?_
    split_ifs with hadj
    · have hw₁S : w₁ ∈ S := Finset.mem_compl.mpr fun hL ↦ hisol w₁ hL w₂ hadj
      have hw₂S : w₂ ∈ S := Finset.mem_compl.mpr fun hL ↦ hisol w₂ hL w₁ hadj.symm
      rw [hc w₁ hw₁S, hc w₂ hw₂S, sub_self, sq, mul_zero]
    · rfl
  rw [hsum, zero_div]

/-- Partition isomorphism to `K_k ⊕_g G[Lᶜ]` when `L` induces a clique of size `k` and has no
edges to `Lᶜ`. -/
theorem exists_iso_top_sum_graph_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : Finset V) {k : ℕ} (hk : L.card = k)
    (hL : ∀ u₁ ∈ L, ∀ u₂ ∈ L, u₁ ≠ u₂ → G.Adj u₁ u₂)
    (hLS : ∀ u ∈ L, ∀ s ∈ Lᶜ, ¬ G.Adj u s) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)) ⊕g (G.induce (Lᶜ : Finset V))) := by
  classical
  let S : Finset V := Lᶜ
  let eL : L ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hk])
  let φ : V ≃ Fin k ⊕ S :=
    { toFun := fun v ↦
        if hv : v ∈ L then .inl (eL ⟨v, hv⟩) else .inr ⟨v, Finset.mem_compl.mpr hv⟩
      invFun := fun s ↦ match s with
        | .inl a => (eL.symm a).1
        | .inr b => b.1
      left_inv := fun v ↦ by
        by_cases hv : v ∈ L
        · simp [hv]
        · simp [hv]
      right_inv := fun s ↦ by
        cases s with
        | inl a =>
          have ha : (eL.symm a).1 ∈ L := (eL.symm a).2
          simp [ha]
        | inr b =>
          have hb : b.1 ∉ L := Finset.mem_compl.mp b.2
          simp [hb] }
  refine ⟨⟨φ, ?_⟩⟩
  intro v₁ v₂
  by_cases hv₁ : v₁ ∈ L <;> by_cases hv₂ : v₂ ∈ L
  · simp only [φ, Equiv.coe_fn_mk, hv₁, hv₂, ↓reduceDIte, sum_adj_inl, top_adj, ne_eq]
    constructor
    · intro hne
      exact hL v₁ hv₁ v₂ hv₂ fun hveq ↦ hne (congrArg eL (Subtype.ext hveq))
    · intro hadj heq
      have hsub : (⟨v₁, hv₁⟩ : L) = ⟨v₂, hv₂⟩ := eL.injective heq
      exact hadj.ne (congrArg Subtype.val hsub)
  · simp only [φ, Equiv.coe_fn_mk, hv₁, hv₂, ↓reduceDIte, sum_adj]
    simpa using hLS v₁ hv₁ v₂ (Finset.mem_compl.mpr hv₂)
  · simp only [φ, Equiv.coe_fn_mk, hv₁, hv₂, ↓reduceDIte, sum_adj]
    simpa using fun h ↦ hLS v₂ hv₂ v₁ (Finset.mem_compl.mpr hv₁) h.symm
  · simp only [φ, Equiv.coe_fn_mk, hv₁, hv₂, ↓reduceDIte, sum_adj_inr, induce_adj]

/-- Partition isomorphism to `K_k ⊕_g m K_1` when `L` induces a clique of size `k`, `Lᶜ` is
independent of size `m`, and no edges cross between `L` and `Lᶜ`. -/
theorem exists_iso_top_sum_bot_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : Finset V) {k m : ℕ} (hk : L.card = k) (hm : Lᶜ.card = m)
    (hL : ∀ u₁ ∈ L, ∀ u₂ ∈ L, u₁ ≠ u₂ → G.Adj u₁ u₂)
    (hLS : ∀ u ∈ L, ∀ s ∈ Lᶜ, ¬ G.Adj u s)
    (hS : ∀ s₁ ∈ Lᶜ, ∀ s₂ ∈ Lᶜ, ¬ G.Adj s₁ s₂) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)) ⊕g (⊥ : SimpleGraph (Fin m))) := by
  classical
  obtain ⟨e₁⟩ := exists_iso_top_sum_graph_of_partition G L hk hL hLS
  have hS_bot : G.induce (Lᶜ : Finset V) = ⊥ := by
    ext ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    simp only [induce_adj, bot_adj, iff_false]
    exact hS s₁ hs₁ s₂ hs₂
  let eS : (Lᶜ : Finset V) ≃ Fin m :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_coe, hm])
  let e₂ : (⊤ : SimpleGraph (Fin k)) ⊕g (G.induce (Lᶜ : Finset V)) ≃g
      (⊤ : SimpleGraph (Fin k)) ⊕g (⊥ : SimpleGraph (Fin m)) :=
    { toEquiv := Equiv.sumCongr (Equiv.refl (Fin k)) eS
      map_rel_iff' := fun {a b} ↦ by
        cases a with
        | inl a₁ => cases b with
          | inl b₁ => simp
          | inr b₂ => simp [sum_adj]
        | inr a₂ => cases b with
          | inl b₁ => simp [sum_adj]
          | inr b₂ =>
            simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.coe_refl, sum_adj_inr, bot_adj]
            rw [hS_bot]
            simp }
  exact ⟨e₁.trans e₂⟩

end RayleighAndPartition

section SecantRayleigh

private lemma secant_inv_bound {M A t : ℝ} (hM : 0 < M) (hAM : A < M)
    (ht0 : 0 ≤ t) (htA : t ≤ A) :
    (M - t)⁻¹ ≤ M⁻¹ + t / (M * (M - A)) := by
  have hMt : 0 < M - t := by linarith
  have hMA : 0 < M - A := by linarith
  rw [← sub_nonneg]
  have hid : M⁻¹ + t / (M * (M - A)) - (M - t)⁻¹ =
      t * (A - t) / (M * (M - A) * (M - t)) := by
    field_simp [hM.ne', hMA.ne', hMt.ne']; ring
  rw [hid]
  exact div_nonneg (mul_nonneg ht0 (sub_nonneg.mpr htA))
    (mul_nonneg (mul_nonneg hM.le hMA.le) hMt.le)

private lemma div_add_one_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / (x + 1) ≤ y / (y + 1) := by
  have hx1 : 0 < x + 1 := by linarith
  have hy1 : 0 < y + 1 := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  linarith

private lemma weighted_cauchy_schwarz {V : Type*} (T : Finset V) (w z : V → ℝ)
    (hw : ∀ i ∈ T, 0 < w i) :
    (∑ i ∈ T, z i) ^ 2 ≤ (∑ i ∈ T, (w i)⁻¹) * (∑ i ∈ T, w i * z i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun i ↦ (Real.sqrt (w i))⁻¹)
    (fun i ↦ Real.sqrt (w i) * z i)
  have h1 : (∑ i ∈ T, (Real.sqrt (w i))⁻¹ * (Real.sqrt (w i) * z i)) = ∑ i ∈ T, z i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpos := (Real.sqrt_pos.mpr (hw i hi)).ne'
    field_simp [hpos]
  have h2 : ∑ i ∈ T, ((Real.sqrt (w i))⁻¹) ^ 2 = ∑ i ∈ T, (w i)⁻¹ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inv_pow, Real.sq_sqrt (hw i hi).le]
  have h3 : ∑ i ∈ T, (Real.sqrt (w i) * z i) ^ 2 = ∑ i ∈ T, w i * z i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi).le]
  rw [h1, h2, h3] at h
  exact h

private lemma secant_two_var_cs {C₀ B A₀ A₁ S₀ S₁ : ℝ} (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (h1 : S₀ ^ 2 ≤ C₀ * A₀) (h2 : S₁ ^ 2 ≤ B * A₁) :
    (S₀ + S₁) ^ 2 ≤ (C₀ + B / (B + 1)) * (A₀ + A₁ + S₁ ^ 2) := by
  have hB1_pos : 0 < B + 1 := by linarith
  by_cases hC0_zero : C₀ = 0
  · have hS0_zero : S₀ = 0 := by
      have : S₀ ^ 2 ≤ 0 := by simpa [hC0_zero] using h1
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    rw [hC0_zero, hS0_zero, zero_add, zero_add]
    have hdiff : (B / (B + 1)) * (A₀ + A₁ + S₁ ^ 2) - S₁ ^ 2 =
        (B * A₀ + (B * A₁ - S₁ ^ 2)) / (B + 1) := by
      field_simp [hB1_pos.ne']; ring
    rw [← sub_nonneg, hdiff]
    exact div_nonneg (by linarith [mul_nonneg hB hA₀]) hB1_pos.le
  · by_cases hB_zero : B = 0
    · have hS1_zero : S₁ = 0 := by
        have : S₁ ^ 2 ≤ 0 := by simpa [hB_zero] using h2
        exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
      rw [hB_zero, zero_div, add_zero, hS1_zero, zero_pow two_ne_zero, add_zero, add_zero]
      exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hA₁) hC₀)
    · have hC₀_pos : 0 < C₀ := lt_of_le_of_ne hC₀ (Ne.symm hC0_zero)
      have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB_zero)
      let u := B / (B + 1)
      have hu_pos : 0 < u := div_pos hB_pos hB1_pos
      have h_cs2 : (S₀ + S₁) ^ 2 ≤ (C₀ + u) * (S₀ ^ 2 / C₀ + S₁ ^ 2 / u) := by
        rw [← sub_nonneg]
        have hid : (C₀ + u) * (S₀ ^ 2 / C₀ + S₁ ^ 2 / u) - (S₀ + S₁) ^ 2 =
            (u * S₀ - C₀ * S₁) ^ 2 / (C₀ * u) := by
          field_simp [hC₀_pos.ne', hu_pos.ne']; ring
        rw [hid]; positivity
      have hA0_lb : S₀ ^ 2 / C₀ ≤ A₀ := (div_le_iff₀ hC₀_pos).mpr (by linarith)
      have hA1_lb : S₁ ^ 2 / u ≤ A₁ + S₁ ^ 2 := by
        have hu_eq : S₁ ^ 2 / u = S₁ ^ 2 / B + S₁ ^ 2 := by
          dsimp [u]; field_simp [hB_pos.ne', hB1_pos.ne']; ring
        have hB_lb : S₁ ^ 2 / B ≤ A₁ := (div_le_iff₀ hB_pos).mpr (by linarith)
        linarith
      exact h_cs2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private lemma secant_cb_combine {k r d' n S_c E₀ E₁ : ℕ} {M C₀ B : ℝ}
    (hM_def : M = (d' : ℝ) + (k : ℝ) - 1) (hk2 : 2 ≤ k) (hrk : r < k) (hd1 : 1 ≤ d')
    (hdn : d' + k ≤ n) (hkn : k + S_c = n)
    (hE₀₁ : E₀ + E₁ ≤ S_c * (k - 1)) (hE₀_ub_d : E₀ ≤ (k - r) * d')
    (hC₀ : C₀ ≤ ((k : ℝ) - (r : ℝ)) / M + (E₀ : ℝ) / (M * ((k : ℝ) - 1)))
    (hB : B / (B + 1) ≤ ((r : ℝ) * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ)) /
      (M * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ))) :
    C₀ + B / (B + 1) ≤ (n : ℝ) / M := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hd_real : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd1
  have hr_lt_k : (r : ℝ) < (k : ℝ) := by exact_mod_cast hrk
  have hMpos : 0 < M := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  by_cases hsign : ((k : ℝ) - 1) - (d' : ℝ) * ((r : ℝ) - 1) + (E₁ : ℝ) ≥ 0
  · have hE₀_ub : (E₀ : ℝ) ≤ (S_c : ℝ) * ((k : ℝ) - 1) - (E₁ : ℝ) := by
      have hkn' : ((E₀ + E₁ : ℕ) : ℝ) ≤ ((S_c * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hE₀₁
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hkn'
      linarith
    have hC₀_ub : C₀ ≤ ((n : ℝ) - (r : ℝ)) / M - (E₁ : ℝ) / (M * ((k : ℝ) - 1)) := by
      have hn_cast : (k : ℝ) + (S_c : ℝ) = (n : ℝ) := by exact_mod_cast hkn
      have h2 : (E₀ : ℝ) / (M * ((k : ℝ) - 1)) ≤
          ((S_c : ℝ) * ((k : ℝ) - 1) - (E₁ : ℝ)) / (M * ((k : ℝ) - 1)) :=
        div_le_div_of_nonneg_right hE₀_ub (by positivity)
      have hid : ((k : ℝ) - (r : ℝ)) / M +
          ((S_c : ℝ) * ((k : ℝ) - 1) - (E₁ : ℝ)) / (M * ((k : ℝ) - 1)) =
            ((n : ℝ) - (r : ℝ)) / M - (E₁ : ℝ) / (M * ((k : ℝ) - 1)) := by
        field_simp [hMpos.ne', hk1_pos.ne']
        rw [← hn_cast]; ring
      linarith
    have hden_pos : 0 < M * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ) :=
      add_pos_of_pos_of_nonneg (mul_pos hMpos (sub_pos.mpr hr_lt_k)) (Nat.cast_nonneg _)
    have hdiff : ((r : ℝ) / M + (E₁ : ℝ) / (M * ((k : ℝ) - 1))) -
        ((r : ℝ) * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ)) /
          (M * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ)) =
        (E₁ : ℝ) * (((k : ℝ) - 1) - (d' : ℝ) * ((r : ℝ) - 1) + (E₁ : ℝ)) /
          (M * ((k : ℝ) - 1) * (M * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ))) := by
      field_simp [hMpos.ne', hk1_pos.ne', hden_pos.ne']
      rw [hM_def]; ring
    have hdiff_nn : 0 ≤ (E₁ : ℝ) * (((k : ℝ) - 1) - (d' : ℝ) * ((r : ℝ) - 1) + (E₁ : ℝ)) /
        (M * ((k : ℝ) - 1) * (M * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ))) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) hsign)
        (mul_nonneg (mul_nonneg hMpos.le hk1_pos.le) hden_pos.le)
    have hnr_div : ((n : ℝ) - (r : ℝ)) / M + (r : ℝ) / M = (n : ℝ) / M := by
      rw [← add_div, sub_add_cancel]
    linarith
  · push Not at hsign
    have hE₀_ub : (E₀ : ℝ) ≤ ((k : ℝ) - (r : ℝ)) * (d' : ℝ) := by
      have hcast : (E₀ : ℝ) ≤ (((k - r) * d' : ℕ) : ℝ) := by exact_mod_cast hE₀_ub_d
      rw [Nat.cast_mul, Nat.cast_sub hrk.le] at hcast
      exact hcast
    have hC₀_ub : C₀ ≤ ((k : ℝ) - (r : ℝ)) / ((k : ℝ) - 1) := by
      have h2 : (E₀ : ℝ) / (M * ((k : ℝ) - 1)) ≤
          (((k : ℝ) - (r : ℝ)) * (d' : ℝ)) / (M * ((k : ℝ) - 1)) :=
        div_le_div_of_nonneg_right hE₀_ub (by positivity)
      have hid : ((k : ℝ) - (r : ℝ)) / M +
          (((k : ℝ) - (r : ℝ)) * (d' : ℝ)) / (M * ((k : ℝ) - 1)) =
            ((k : ℝ) - (r : ℝ)) / ((k : ℝ) - 1) := by
        field_simp [hMpos.ne', hk1_pos.ne']
        rw [hM_def]; ring
      linarith
    have hE₁_ub : (E₁ : ℝ) ≤ (d' : ℝ) * ((r : ℝ) - 1) - ((k : ℝ) - 1) := by linarith
    have ht_pos : (0 : ℝ) < (k : ℝ) - (r : ℝ) := by linarith
    have hden1 : 0 < M * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ) :=
      add_pos_of_pos_of_nonneg (mul_pos hMpos ht_pos) (Nat.cast_nonneg _)
    have hdt_pos : 0 < (d' : ℝ) + ((k : ℝ) - (r : ℝ)) - 1 := by linarith
    have hB_mon2 : ((r : ℝ) * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ)) /
        (M * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ)) ≤
        ((r : ℝ) * ((k : ℝ) - (r : ℝ)) + ((d' : ℝ) * ((r : ℝ) - 1) - ((k : ℝ) - 1))) /
          (M * ((k : ℝ) - (r : ℝ)) + ((d' : ℝ) * ((r : ℝ) - 1) - ((k : ℝ) - 1))) := by
      have hden2 : 0 < M * ((k : ℝ) - (r : ℝ)) +
          ((d' : ℝ) * ((r : ℝ) - 1) - ((k : ℝ) - 1)) := by
        have : M * ((k : ℝ) - (r : ℝ)) + ((d' : ℝ) * ((r : ℝ) - 1) - ((k : ℝ) - 1)) =
            ((k : ℝ) - 1) * ((d' : ℝ) + ((k : ℝ) - (r : ℝ)) - 1) := by
          rw [hM_def]; ring
        rw [this]
        exact mul_pos hk1_pos hdt_pos
      rw [div_le_div_iff₀ hden1 hden2]
      have hMr : (r : ℝ) ≤ M := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hE₁_ub (sub_nonneg.mpr hMr)]
    have hn_lb : ((k : ℝ) + (d' : ℝ)) / M ≤ (n : ℝ) / M := by
      have hle : ((d' + k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
      rw [Nat.cast_add] at hle
      exact div_le_div_of_nonneg_right (by linarith) hMpos.le
    have h_alg : ((k : ℝ) - (r : ℝ)) / ((k : ℝ) - 1) +
        ((r : ℝ) * ((k : ℝ) - (r : ℝ)) + ((d' : ℝ) * ((r : ℝ) - 1) - ((k : ℝ) - 1))) /
          (M * ((k : ℝ) - (r : ℝ)) + ((d' : ℝ) * ((r : ℝ) - 1) - ((k : ℝ) - 1))) ≤
        ((k : ℝ) + (d' : ℝ)) / M := by
      let den2 := M * ((k : ℝ) - (r : ℝ)) + ((d' : ℝ) * ((r : ℝ) - 1) - ((k : ℝ) - 1))
      let num2 := (r : ℝ) * ((k : ℝ) - (r : ℝ)) + ((d' : ℝ) * ((r : ℝ) - 1) - ((k : ℝ) - 1))
      have hden2_eq : den2 = ((k : ℝ) - 1) * ((d' : ℝ) + ((k : ℝ) - (r : ℝ)) - 1) := by
        dsimp [den2]; rw [hM_def]; ring
      have hden2_pos : 0 < den2 := by rw [hden2_eq]; exact mul_pos hk1_pos hdt_pos
      have hsum_one : ((k : ℝ) - (r : ℝ)) / ((k : ℝ) - 1) + num2 / den2 = 1 := by
        field_simp [hk1_pos.ne', hden2_pos.ne']
        dsimp [num2, den2]
        rw [hM_def]; ring
      have hone_le : 1 ≤ ((k : ℝ) + (d' : ℝ)) / M :=
        (one_le_div hMpos).mpr (by linarith)
      exact hsum_one.trans_le hone_le
    linarith

/-- **Farber–Kaminer secant Cauchy–Schwarz Rayleigh bound**: for a subset `L` with `2 ≤ |L|`,
`2 ≤ |Lᶜ|`, `1 ≤ d' ≤ |Lᶜ|`, `∀ u ∈ L, H.degree u ≤ d'`, and no vertex of `Lᶜ` adjacent to all of
`L`, `H.ascLapEigenvalue ⟨|L|, hk⟩ ≤ d' + |L| - 1`. -/
theorem ascLapEigenvalue_le_of_nonuniv_compl {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Finset V)
    (hk : L.card < Fintype.card V)
    (hk2 : 2 ≤ L.card) (hS2 : 2 ≤ (Lᶜ).card) {d' : ℕ} (hd1 : 1 ≤ d')
    (hdS : d' ≤ (Lᶜ).card)
    (hdegL : ∀ u ∈ L, H.degree u ≤ d')
    (hnonuniv : ∀ s ∈ Lᶜ, (L.filter fun u ↦ H.Adj u s).card ≤ L.card - 1) :
    H.ascLapEigenvalue ⟨L.card, hk⟩ ≤ (d' : ℝ) + (L.card : ℝ) - 1 := by
  classical
  let k : ℕ := L.card
  let n : ℕ := Fintype.card V
  let S : Finset V := Lᶜ
  have hkn : k + S.card = n := Finset.card_add_card_compl L
  have hdS' : d' ≤ S.card := hdS
  have hdn_nat : d' + k ≤ n := by omega
  let M : ℝ := (d' : ℝ) + (k : ℝ) - 1
  have hMn : M ≤ (n : ℝ) - 1 := by
    have h1 : (d' : ℝ) + (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn_nat
    dsimp [M]; linarith
  have hMpos : 0 < M := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd1
    dsimp [M]; linarith
  let F₁ : Submodule ℝ (V → ℝ) :=
    { carrier := {x | ∃ c : ℝ, ∀ s ∈ S, x s = c}
      zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
      add_mem' := by
        rintro x y ⟨cx, hx⟩ ⟨cy, hy⟩
        exact ⟨cx + cy, fun s hs ↦ by simp [hx s hs, hy s hs]⟩
      smul_mem' := by
        rintro r x ⟨cx, hx⟩
        exact ⟨r * cx, fun s hs ↦ by simp [hx s hs]⟩ }
  obtain ⟨s₀, hs₀⟩ : S.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by decide) hS2)
  let e : F₁ ≃ₗ[ℝ] (L → ℝ) × ℝ :=
    { toFun := fun x ↦ (fun u ↦ x.1 u.1, x.1 s₀)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨y, c⟩ ↦
        ⟨fun v ↦ if hv : v ∈ L then y ⟨v, hv⟩ else c, c, fun s hs ↦ by
          have : s ∉ L := Finset.mem_compl.mp hs
          simp [this]⟩
      left_inv := fun ⟨x, c, hc⟩ ↦ Subtype.ext <| funext fun v ↦ by
        by_cases hv : v ∈ L
        · simp [hv]
        · have hvS : v ∈ S := Finset.mem_compl.mpr hv
          simp [hv, hc s₀ hs₀, hc v hvS]
      right_inv := fun ⟨y, c⟩ ↦ by
        have hs₀L : s₀ ∉ L := Finset.mem_compl.mp hs₀
        ext v
        · simp [v.2]
        · simp [hs₀L] }
  have hF₁_dim : Module.finrank ℝ F₁ = k + 1 := by
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Module.finrank_self]
  rw [ascLapEigenvalue_apply, ← (H.isHermitian_lapMatrix ℝ).eigenvaluesInc_def,
    (H.isHermitian_lapMatrix ℝ).eigenvaluesInc_eq_minMaxFunctional]
  have hbddB : BddBelow {r : ℝ | ∃ F' : Submodule ℝ (V → ℝ),
      Module.finrank ℝ F' = k + 1 ∧
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (H.lapMatrix ℝ)) F' = r} := by
    have : Nonempty V := ⟨s₀⟩
    refine ⟨(H.isHermitian_lapMatrix ℝ).eigenvaluesInc ⟨0, Fintype.card_pos⟩, ?_⟩
    rintro r ⟨F', hF', rfl⟩
    obtain ⟨x, hxF', hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (h : F' = ⊥) ↦ by
      rw [h, finrank_bot] at hF'; omega
    exact ((H.isHermitian_lapMatrix ℝ).eigenvaluesInc_zero_le_rayleighQuotient hx0).trans
      (le_csSup ((H.isHermitian_lapMatrix ℝ).bddAbove_rayleighQuotient F') ⟨x, hxF', hx0, rfl⟩)
  refine (csInf_le hbddB ⟨F₁, hF₁_dim, rfl⟩).trans ?_
  obtain ⟨x₀, hx₀F₁, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (h : F₁ = ⊥) ↦ by
    rw [h, finrank_bot] at hF₁_dim; omega
  refine csSup_le ⟨_, x₀, hx₀F₁, hx₀0, rfl⟩ ?_
  rintro r ⟨x, ⟨c, hc⟩, hxne, rfl⟩
  rw [Matrix.rayleighQuotient_le_iff hxne]
  let y : V → ℝ := fun v ↦ x v - c
  have hyS : ∀ s ∈ S, y s = 0 := fun s hs ↦ sub_eq_zero.mpr (hc s hs)
  let eS : V → ℕ := fun u ↦ (S.filter fun s ↦ H.Adj u s).card
  let eL : V → ℕ := fun u ↦ (L.filter fun v ↦ H.Adj u v).card
  have hdeg_split : ∀ u : V, H.degree u = eS u + eL u := fun u ↦ by
    rw [← H.card_neighborFinset_eq_degree]
    have hd : Disjoint (S.filter fun s ↦ H.Adj u s) (L.filter fun v ↦ H.Adj u v) := by
      rw [Finset.disjoint_left]
      intro w hwS hwL
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hwS).1) (Finset.mem_filter.mp hwL).1
    have hu_eq : H.neighborFinset u =
        (S.filter fun s ↦ H.Adj u s) ∪ (L.filter fun v ↦ H.Adj u v) := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_filter, S, Finset.mem_compl]
      tauto
    rw [hu_eq, Finset.card_union_of_disjoint hd]
  have hquad_y : x ⬝ᵥ (H.lapMatrix ℝ *ᵥ x) =
      ∑ u ∈ L, (eS u : ℝ) * y u ^ 2 +
        (∑ u ∈ L, ∑ v ∈ L, if H.Adj u v then (y u - y v) ^ 2 else 0) / 2 := by
    rw [← Matrix.toLinearMap₂'_apply', H.lapMatrix_toLinearMap₂' ℝ x]
    have hdiff : ∀ w₁ w₂ : V, x w₁ - x w₂ = y w₁ - y w₂ := fun w₁ w₂ ↦ by dsimp [y]; ring
    simp_rw [hdiff]
    have hpart : ∀ f : V → V → ℝ,
        (∑ w₁ : V, ∑ w₂ : V, f w₁ w₂) =
          (∑ u ∈ L, ∑ v ∈ L, f u v) + (∑ u ∈ L, ∑ s ∈ S, f u s) +
            (∑ s ∈ S, ∑ v ∈ L, f s v) + (∑ s₁ ∈ S, ∑ s₂ ∈ S, f s₁ s₂) := fun f ↦ by
      have h1 : ∀ g : V → ℝ, (∑ w : V, g w) = (∑ u ∈ L, g u) + (∑ s ∈ S, g s) := fun g ↦
        (Finset.sum_add_sum_compl L g).symm
      rw [h1]
      simp_rw [h1, Finset.sum_add_distrib]
      ring
    rw [hpart]
    have hSS : ∑ s₁ ∈ S, ∑ s₂ ∈ S, (if H.Adj s₁ s₂ then (y s₁ - y s₂) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun s₁ hs₁ ↦ Finset.sum_eq_zero fun s₂ hs₂ ↦ by
        simp [hyS s₁ hs₁, hyS s₂ hs₂]
    have hLS : ∑ u ∈ L, ∑ s ∈ S, (if H.Adj u s then (y u - y s) ^ 2 else 0) =
        ∑ u ∈ L, (eS u : ℝ) * y u ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hs : ∑ s ∈ S, (if H.Adj u s then (y u - y s) ^ 2 else 0) =
          ∑ s ∈ S, (if H.Adj u s then y u ^ 2 else 0) :=
        Finset.sum_congr rfl fun s hs ↦ by simp [hyS s hs]
      rw [hs, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hSL : ∑ s ∈ S, ∑ u ∈ L, (if H.Adj s u then (y s - y u) ^ 2 else 0) =
        ∑ u ∈ L, (eS u : ℝ) * y u ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hs : ∑ s ∈ S, (if H.Adj s u then (y s - y u) ^ 2 else 0) =
          ∑ s ∈ S, (if H.Adj u s then y u ^ 2 else 0) :=
        Finset.sum_congr rfl fun s hs ↦ by
          by_cases hadj : H.Adj u s
          · simp [hadj, H.adj_comm s u, hyS s hs]
          · have : ¬ H.Adj s u := fun h ↦ hadj h.symm
            simp [hadj, this]
      rw [hs, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hSS, hLS, hSL, add_zero]
    ring
  have hdot_y : (∑ u ∈ L, y u ^ 2) - (∑ u ∈ L, y u) ^ 2 / (n : ℝ) ≤ x ⬝ᵥ x := by
    have hsum : x ⬝ᵥ x = (∑ u ∈ L, (y u + c) ^ 2) + (S.card : ℝ) * c ^ 2 := by
      rw [dotProduct, ← Finset.sum_add_sum_compl L]
      congr 1
      · refine Finset.sum_congr rfl fun u _ ↦ ?_; dsimp [y]; ring
      · have hs : ∑ s ∈ S, x s * x s = ∑ _s ∈ S, c ^ 2 :=
          Finset.sum_congr rfl fun s hs ↦ by rw [hc s hs, sq]
        rw [hs, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hexp : (∑ u ∈ L, (y u + c) ^ 2) + (S.card : ℝ) * c ^ 2 =
        (∑ u ∈ L, y u ^ 2) + 2 * c * (∑ u ∈ L, y u) + (n : ℝ) * c ^ 2 := by
      have hk_eq : ∑ u ∈ L, (y u + c) ^ 2 =
          (∑ u ∈ L, y u ^ 2) + 2 * c * (∑ u ∈ L, y u) + (k : ℝ) * c ^ 2 := by
        simp_rw [add_sq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ u ∈ L, 2 * y u * c = 2 * c * ∑ u ∈ L, y u := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
        rw [h2]
      have hn_cast : (k : ℝ) + (S.card : ℝ) = (n : ℝ) := by exact_mod_cast hkn
      rw [hk_eq, ← hn_cast]; ring
    rw [hexp]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsq : 0 ≤ (n : ℝ) * (c + (∑ u ∈ L, y u) / (n : ℝ)) ^ 2 := by positivity
    have hid : (n : ℝ) * (c + (∑ u ∈ L, y u) / (n : ℝ)) ^ 2 =
        2 * c * (∑ u ∈ L, y u) + (n : ℝ) * c ^ 2 + (∑ u ∈ L, y u) ^ 2 / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    linarith
  have hE_tot : ∑ u ∈ L, eS u ≤ S.card * (k - 1) := by
    have hcomm : ∑ u ∈ L, eS u = ∑ s ∈ S, (L.filter fun u ↦ H.Adj u s).card := by
      simp only [eS, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hcomm]
    calc ∑ s ∈ S, (L.filter fun u ↦ H.Adj u s).card
        ≤ ∑ _s ∈ S, (k - 1) := Finset.sum_le_sum fun s hs ↦ hnonuniv s hs
      _ = S.card * (k - 1) := by simp
  let L₁ : Finset V := L.filter (fun u ↦ 1 ≤ eL u)
  let L₀ : Finset V := L.filter (fun u ↦ eL u = 0)
  have hL_part : ∀ f : V → ℝ, ∑ u ∈ L, f u = (∑ u ∈ L₀, f u) + ∑ u ∈ L₁, f u := fun f ↦ by
    have hd : Disjoint L₀ L₁ := by
      rw [Finset.disjoint_left]
      intro u h0 h1
      have h0' := (Finset.mem_filter.mp h0).2
      have h1' := (Finset.mem_filter.mp h1).2
      omega
    have hu : L = L₀ ∪ L₁ := by
      ext u
      by_cases hu : u ∈ L <;> simp [L₀, L₁, hu]
      omega
    rw [hu, Finset.sum_union hd]
  have hL1_sub : L₁ ⊆ L := Finset.filter_subset _ _
  have hL0_sub : L₀ ⊆ L := Finset.filter_subset _ _
  have hE_L1 : ∑ u ∈ L, ∑ v ∈ L, (if H.Adj u v then (y u - y v) ^ 2 else 0) ≤
      2 * ((L₁.card : ℝ) * ∑ u ∈ L₁, y u ^ 2 - (∑ u ∈ L₁, y u) ^ 2) := by
    have hL1_diag : ∀ u ∈ L, ∀ v ∈ L, H.Adj u v → u ∈ L₁ ∧ v ∈ L₁ := fun u hu v hv hadj ↦ by
      have hu1 : 1 ≤ eL u := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hadj⟩⟩
      have hv1 : 1 ≤ eL v := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hadj.symm⟩⟩
      exact ⟨Finset.mem_filter.mpr ⟨hu, hu1⟩, Finset.mem_filter.mpr ⟨hv, hv1⟩⟩
    have hsub1 : ∑ u ∈ L, ∑ v ∈ L, (if H.Adj u v then (y u - y v) ^ 2 else 0) ≤
        ∑ u ∈ L₁, ∑ v ∈ L₁, (y u - y v) ^ 2 := by
      have h2 : ∑ u ∈ L, ∑ v ∈ L, (if H.Adj u v then (y u - y v) ^ 2 else 0) =
          ∑ u ∈ L₁, ∑ v ∈ L₁, (if H.Adj u v then (y u - y v) ^ 2 else 0) := by
        rw [← Finset.sum_subset hL1_sub]
        · refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [← Finset.sum_subset hL1_sub]
          intro v hv hvn
          split_ifs with hadj
          · exact absurd (hL1_diag u (hL1_sub hu) v hv hadj).2 hvn
          · rfl
        · intro u hu hun
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          split_ifs with hadj
          · exact absurd (hL1_diag u hu v hv hadj).1 hun
          · rfl
      rw [h2]
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    have hid : ∑ u ∈ L₁, ∑ v ∈ L₁, (y u - y v) ^ 2 =
        2 * ((L₁.card : ℝ) * ∑ u ∈ L₁, y u ^ 2 - (∑ u ∈ L₁, y u) ^ 2) := by
      have hsq : ∀ u v : V, (y u - y v) ^ 2 = y u ^ 2 + y v ^ 2 - 2 * (y u * y v) := fun _ _ ↦ by
        ring
      simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    exact hsub1.trans_eq hid
  have h_final : x ⬝ᵥ (H.lapMatrix ℝ *ᵥ x) ≤
      M * ((∑ u ∈ L, y u ^ 2) - (∑ u ∈ L, y u) ^ 2 / (n : ℝ)) := by
    let r : ℕ := L₁.card
    have hr_add : L₀.card + r = k := by
      have := hL_part (fun _ ↦ (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
      exact_mod_cast this.symm
    by_cases hrk : r = k
    · have hL₁_eq : L₁ = L := Finset.eq_of_subset_of_card_le hL1_sub (by omega)
      have hE_L1' := hE_L1
      rw [hL₁_eq] at hE_L1'
      have hL_quad : x ⬝ᵥ (H.lapMatrix ℝ *ᵥ x) ≤
          (∑ u ∈ L, (eS u : ℝ) * y u ^ 2) + (k : ℝ) * ∑ u ∈ L, y u ^ 2 -
            (∑ u ∈ L, y u) ^ 2 := by
        linarith [hquad_y, hE_L1']
      have hcoeff : ∀ u ∈ L, (eS u : ℝ) + (k : ℝ) ≤ M := fun u hu ↦ by
        have h1 : 1 ≤ eL u := by
          have : u ∈ L₁ := hL₁_eq ▸ hu
          exact (Finset.mem_filter.mp this).2
        have h2 : eS u + 1 ≤ d' := by have := hdegL u hu; have := hdeg_split u; omega
        have h3 : (eS u : ℝ) + 1 ≤ (d' : ℝ) := by exact_mod_cast h2
        dsimp [M]; linarith
      have hsum_le : ∑ u ∈ L, ((eS u : ℝ) + (k : ℝ)) * y u ^ 2 ≤
          M * ∑ u ∈ L, y u ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_right (hcoeff u hu) (sq_nonneg _)
      have hterm_eq : (∑ u ∈ L, (eS u : ℝ) * y u ^ 2) + (k : ℝ) * ∑ u ∈ L, y u ^ 2 =
          ∑ u ∈ L, ((eS u : ℝ) + (k : ℝ)) * y u ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ by ring
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hMn_div : M / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
      have hS_sq : M * ((∑ u ∈ L, y u) ^ 2 / (n : ℝ)) ≤ (∑ u ∈ L, y u) ^ 2 := by
        calc M * ((∑ u ∈ L, y u) ^ 2 / (n : ℝ))
            = (M / (n : ℝ)) * (∑ u ∈ L, y u) ^ 2 := by ring
          _ ≤ 1 * (∑ u ∈ L, y u) ^ 2 := mul_le_mul_of_nonneg_right hMn_div (sq_nonneg _)
          _ = (∑ u ∈ L, y u) ^ 2 := one_mul _
      linarith
    · have hr_lt_k : r < k := lt_of_le_of_ne (Finset.card_le_card hL1_sub) hrk
      have heSL₀ : ∀ u ∈ L₀, eS u ≤ d' := fun u hu ↦ by
        have := hdegL u (hL0_sub hu); have := hdeg_split u; omega
      have heSL₁ : ∀ u ∈ L₁, eS u + 1 ≤ d' := fun u hu ↦ by
        have h1 := (Finset.mem_filter.mp hu).2
        have := hdegL u (hL1_sub hu); have := hdeg_split u; omega
      have hw₀_pos : ∀ u ∈ L₀, 0 < M - (eS u : ℝ) := fun u hu ↦ by
        have h1 : (eS u : ℝ) ≤ (d' : ℝ) := by exact_mod_cast heSL₀ u hu
        have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        dsimp [M]; linarith
      have hw₁_pos : ∀ u ∈ L₁, 0 < M - (eS u : ℝ) - (r : ℝ) := fun u hu ↦ by
        have h1 : (eS u : ℝ) + 1 ≤ (d' : ℝ) := by exact_mod_cast heSL₁ u hu
        have h2 : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hr_lt_k
        dsimp [M]; linarith
      let S₀ := ∑ u ∈ L₀, y u
      let S₁ := ∑ u ∈ L₁, y u
      let C₀ := ∑ u ∈ L₀, (M - (eS u : ℝ))⁻¹
      let B := ∑ u ∈ L₁, (M - (eS u : ℝ) - (r : ℝ))⁻¹
      have hCS₀ := weighted_cauchy_schwarz L₀ (fun u ↦ M - (eS u : ℝ)) y hw₀_pos
      have hCS₁ := weighted_cauchy_schwarz L₁ (fun u ↦ M - (eS u : ℝ) - (r : ℝ)) y hw₁_pos
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun u hu ↦ inv_nonneg.mpr (hw₁_pos u hu).le
      have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun u hu ↦ inv_nonneg.mpr (hw₀_pos u hu).le
      have hlower_L₀ : ∀ (u : V), u ∈ L₀ → 0 ≤ (M - (eS u : ℝ)) * y u ^ 2 := fun u hu ↦
        mul_nonneg (hw₀_pos u hu).le (sq_nonneg _)
      have hquad_rearr :
          M * (∑ u ∈ L, y u ^ 2) - x ⬝ᵥ (H.lapMatrix ℝ *ᵥ x) ≥
            (∑ u ∈ L₀, (M - (eS u : ℝ)) * y u ^ 2) +
              (∑ u ∈ L₁, (M - (eS u : ℝ) - (r : ℝ)) * y u ^ 2) + S₁ ^ 2 := by
        have hy_split := hL_part (fun u ↦ y u ^ 2)
        have heSy_split := hL_part (fun u ↦ (eS u : ℝ) * y u ^ 2)
        have hMy : M * (∑ u ∈ L, y u ^ 2) =
            M * (∑ u ∈ L₀, y u ^ 2) + M * (∑ u ∈ L₁, y u ^ 2) := by rw [hy_split, mul_add]
        have hrhs0 : (∑ u ∈ L₀, (M - (eS u : ℝ)) * y u ^ 2) =
            M * (∑ u ∈ L₀, y u ^ 2) - ∑ u ∈ L₀, (eS u : ℝ) * y u ^ 2 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hrhs1 : (∑ u ∈ L₁, (M - (eS u : ℝ) - (r : ℝ)) * y u ^ 2) =
            M * (∑ u ∈ L₁, y u ^ 2) - (∑ u ∈ L₁, (eS u : ℝ) * y u ^ 2) -
              (r : ℝ) * ∑ u ∈ L₁, y u ^ 2 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hE_L1' : (∑ u ∈ L, ∑ v ∈ L, if H.Adj u v then (y u - y v) ^ 2 else 0) / 2 ≤
            (r : ℝ) * ∑ u ∈ L₁, y u ^ 2 - S₁ ^ 2 := by
          change _ ≤ (L₁.card : ℝ) * ∑ u ∈ L₁, y u ^ 2 - (∑ u ∈ L₁, y u) ^ 2
          linarith [hE_L1]
        linarith [hquad_y, hE_L1', hMy, heSy_split, hrhs0, hrhs1]
      let E₀ : ℕ := ∑ u ∈ L₀, eS u
      let E₁ : ℕ := ∑ u ∈ L₁, eS u
      have hL₀_eq : (L₀.card : ℝ) = (k : ℝ) - (r : ℝ) := by
        have : (L₀.card : ℝ) + (r : ℝ) = (k : ℝ) := by exact_mod_cast hr_add
        linarith
      have hC₀_bound : C₀ ≤ ((k : ℝ) - (r : ℝ)) / M +
          (E₀ : ℝ) / (M * ((k : ℝ) - 1)) := by
        have hdM : (d' : ℝ) < M := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          dsimp [M]; linarith
        have hMA : M - (d' : ℝ) = (k : ℝ) - 1 := by dsimp [M]; ring
        calc C₀ = ∑ u ∈ L₀, (M - (eS u : ℝ))⁻¹ := rfl
          _ ≤ ∑ u ∈ L₀, (M⁻¹ + (eS u : ℝ) / (M * (M - (d' : ℝ)))) :=
              Finset.sum_le_sum fun u hu ↦
                secant_inv_bound hMpos hdM (Nat.cast_nonneg _)
                  (by exact_mod_cast heSL₀ u hu)
          _ = ((k : ℝ) - (r : ℝ)) / M + (E₀ : ℝ) / (M * ((k : ℝ) - 1)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, inv_eq_one_div,
                mul_one_div, hL₀_eq, hMA, ← Finset.sum_div, show (E₀ : ℝ) = ∑ u ∈ L₀, (eS u : ℝ)
                  from Nat.cast_sum _ _]
      have hE₀₁ : E₀ + E₁ ≤ S.card * (k - 1) := by
        have hsplitE := hL_part (fun u ↦ (eS u : ℝ))
        have hnat : E₀ + E₁ = ∑ u ∈ L, eS u := by exact_mod_cast hsplitE.symm
        exact hnat.trans_le hE_tot
      have hE₀_ub_d : E₀ ≤ (k - r) * d' := by
        calc E₀ = ∑ u ∈ L₀, eS u := rfl
          _ ≤ ∑ _u ∈ L₀, d' := Finset.sum_le_sum fun u hu ↦ heSL₀ u hu
          _ = L₀.card * d' := by simp
          _ = (k - r) * d' := by rw [Nat.eq_sub_of_add_eq hr_add]
      have hB_bound : B / (B + 1) ≤ ((r : ℝ) * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ)) /
          (M * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ)) := by
        by_cases hL₁_empty : L₁ = ∅
        · have hB0 : B = 0 := by simp [B, hL₁_empty]
          have hr0 : r = 0 := by simp [r, hL₁_empty]
          have hE₁0 : E₁ = 0 := by simp [E₁, hL₁_empty]
          simp [hB0, hr0, hE₁0]
        · have hkr_pos : (0 : ℝ) < (k : ℝ) - (r : ℝ) := by
            have : (r : ℝ) < (k : ℝ) := by exact_mod_cast hr_lt_k
            linarith
          have hMr_pos : (0 : ℝ) < M - (r : ℝ) := by
            have : (r : ℝ) < (k : ℝ) := by exact_mod_cast hr_lt_k
            have : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd1
            dsimp [M]; linarith
          have hB_le : B ≤ ((r : ℝ) * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ)) /
              ((M - (r : ℝ)) * ((k : ℝ) - (r : ℝ))) := by
            by_cases hd1_eq : d' = 1
            · have heS0 : ∀ u ∈ L₁, eS u = 0 := fun u hu ↦ by have := heSL₁ u hu; omega
              have hE₁0 : E₁ = 0 := Finset.sum_eq_zero fun u hu ↦ heS0 u hu
              have hB_eq : B = (r : ℝ) / ((k : ℝ) - (r : ℝ)) := by
                have hterm : ∀ u ∈ L₁,
                    (M - (eS u : ℝ) - (r : ℝ))⁻¹ = ((k : ℝ) - (r : ℝ))⁻¹ := fun u hu ↦ by
                  rw [heS0 u hu]; dsimp [M]; rw [hd1_eq]; ring_nf
                rw [show B = ∑ u ∈ L₁, (M - (eS u : ℝ) - (r : ℝ))⁻¹ from rfl,
                  Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, inv_eq_one_div,
                  mul_one_div]
              have hMr : M - (r : ℝ) = (k : ℝ) - (r : ℝ) := by dsimp [M]; rw [hd1_eq]; ring
              rw [hB_eq, hE₁0, hMr, Nat.cast_zero, add_zero, mul_div_mul_right _ _ hkr_pos.ne']
            · have hd_gt1 : (1 : ℝ) < (d' : ℝ) := by exact_mod_cast (by omega : 1 < d')
              have hA_lt : (d' : ℝ) - 1 < M - (r : ℝ) := by
                have : (r : ℝ) < (k : ℝ) := by exact_mod_cast hr_lt_k
                dsimp [M]; linarith
              have hM_sub : (M - (r : ℝ)) - ((d' : ℝ) - 1) = (k : ℝ) - (r : ℝ) := by
                dsimp [M]; ring
              calc B = ∑ u ∈ L₁, ((M - (r : ℝ)) - (eS u : ℝ))⁻¹ :=
                  Finset.sum_congr rfl fun u _ ↦ by ring_nf
                _ ≤ ∑ u ∈ L₁, ((M - (r : ℝ))⁻¹ +
                    (eS u : ℝ) / ((M - (r : ℝ)) * ((M - (r : ℝ)) - ((d' : ℝ) - 1)))) := by
                    refine Finset.sum_le_sum fun u hu ↦ ?_
                    exact secant_inv_bound hMr_pos hA_lt
                      (Nat.cast_nonneg _) (by
                        have := heSL₁ u hu
                        exact_mod_cast (by omega : eS u ≤ d' - 1))
                _ = ((r : ℝ) * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ)) /
                    ((M - (r : ℝ)) * ((k : ℝ) - (r : ℝ))) := by
                    have hE1_sum : (∑ u ∈ L₁, (eS u : ℝ)) = (E₁ : ℝ) := (Nat.cast_sum _ _).symm
                    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hM_sub,
                      ← Finset.sum_div, hE1_sum]
                    field_simp [hMr_pos.ne', hkr_pos.ne']; ring
          have hB_mon := div_add_one_mono hB_nn hB_le
          have hBmax_eq :
              (((r : ℝ) * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ)) /
                ((M - (r : ℝ)) * ((k : ℝ) - (r : ℝ)))) /
              ((((r : ℝ) * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ)) /
                ((M - (r : ℝ)) * ((k : ℝ) - (r : ℝ)))) + 1) =
              ((r : ℝ) * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ)) /
                (M * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ)) := by
            have hden1 : (M - (r : ℝ)) * ((k : ℝ) - (r : ℝ)) ≠ 0 :=
              mul_ne_zero hMr_pos.ne' hkr_pos.ne'
            have hden2 : M * ((k : ℝ) - (r : ℝ)) + (E₁ : ℝ) ≠ 0 :=
              (add_pos_of_pos_of_nonneg (mul_pos hMpos hkr_pos) (Nat.cast_nonneg _)).ne'
            field_simp [hden1, hden2]; ring
          exact hB_mon.trans_eq hBmax_eq
      have hCB_le : C₀ + B / (B + 1) ≤ (n : ℝ) / M :=
        secant_cb_combine rfl hk2 hr_lt_k hd1 hdn_nat hkn hE₀₁ hE₀_ub_d hC₀_bound hB_bound
      have hterm0 : (M / (n : ℝ)) * (S₀ + S₁) ^ 2 ≤
          ∑ u ∈ L₀, (M - (eS u : ℝ)) * y u ^ 2 +
            (∑ u ∈ L₁, (M - (eS u : ℝ) - (r : ℝ)) * y u ^ 2 + S₁ ^ 2) := by
        let A₀ := ∑ u ∈ L₀, (M - (eS u : ℝ)) * y u ^ 2
        let A₁ := ∑ u ∈ L₁, (M - (eS u : ℝ) - (r : ℝ)) * y u ^ 2
        have hA₀_nn : 0 ≤ A₀ := Finset.sum_nonneg fun u hu ↦ hlower_L₀ u hu
        have hA₁_nn : 0 ≤ A₁ := Finset.sum_nonneg fun u hu ↦
          mul_nonneg (hw₁_pos u hu).le (sq_nonneg _)
        have h_main := secant_two_var_cs hC₀_nn hB_nn hA₀_nn hA₁_nn hCS₀ hCS₁
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have h_sum_nn : 0 ≤ A₀ + A₁ + S₁ ^ 2 :=
          add_nonneg (add_nonneg hA₀_nn hA₁_nn) (sq_nonneg S₁)
        have h_prod : (S₀ + S₁) ^ 2 ≤ ((n : ℝ) / M) * (A₀ + A₁ + S₁ ^ 2) :=
          h_main.trans (mul_le_mul_of_nonneg_right hCB_le h_sum_nn)
        have h_div_M : (M / (n : ℝ)) * (S₀ + S₁) ^ 2 ≤
            (M / (n : ℝ)) * (((n : ℝ) / M) * (A₀ + A₁ + S₁ ^ 2)) :=
          mul_le_mul_of_nonneg_left h_prod (div_nonneg hMpos.le hn_pos.le)
        have h_cancel :
            (M / (n : ℝ)) * (((n : ℝ) / M) * (A₀ + A₁ + S₁ ^ 2)) = A₀ + A₁ + S₁ ^ 2 := by
          field_simp [hMpos.ne', hn_pos.ne']
        rw [h_cancel] at h_div_M
        exact h_div_M.trans_eq (add_assoc _ _ _)
      have h_final0 : (∑ u ∈ L, y u) ^ 2 = (S₀ + S₁) ^ 2 := by
        rw [hL_part y]
      rw [h_final0]
      have h_div : M * ((S₀ + S₁) ^ 2 / (n : ℝ)) = (M / (n : ℝ)) * (S₀ + S₁) ^ 2 := by ring
      linarith [hquad_rearr, h_div, hterm0]
  exact h_final.trans (mul_le_mul_of_nonneg_left hdot_y hMpos.le)

end SecantRayleigh

end SimpleGraph
