module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import PaperLib.Probability.Combinatorics.ConfigurationModel.BalancedColoring
import PaperLib.Probability.Combinatorics.ConfigurationModel.BalancedColoringAnalytic
import PaperLib.Probability.Combinatorics.ConfigurationModel.Concentration
import PaperLib.Probability.Combinatorics.ConfigurationModel.SmallSubgraphDegeneracy
import PaperLib.Probability.Combinatorics.ConfigurationModel.SparseIndep
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Switching Concentration, Chromatic Upper Bound, and Frieze--Łuczak--CFRR Assembly

This module completes the standard-Lean-axioms proof of the Frieze--Łuczak (1992) and
Cooper--Frieze--Reed--Riordan (2002) asymptotic theorem for the chromatic number and independence
number of uniformly random `r(n)`-regular simple graphs on `Fin n` with `r n → ∞`,
`r n ≤ C * log n`, and `Even (r n * n)`:

1. **Switching concentration for `maxColorableCard`**: the maximum cardinality of a vertex subset
   inducing a `q₀`-colorable subgraph is `2`-Lipschitz under `SimpleGraph.AreSwitchAdjacent`, so
   Wormald's switching concentration inequality anchors it near `n' = q₀ * k₀` via the balanced
   second-moment lower bound (`configPairingMeasure_real_induce_colorable_lower`).
2. **Asymptotic chromatic upper bound**: combining the `q₀`-coloring on a large subset `U` with the
   `(2 * r')`-coloring of the small complement `Uᶜ` from small-subgraph degeneracy yields
   `χ(G) ≤ (1 + δ) * (r n / (2 * log (r n)))` with probability tending to `1`.
3. **Final Frieze--Łuczak--CFRR assembly**: pairing the two upper bounds with `n ≤ χ(G) * α(G)`
   and `n * (-Real.log (1 - r n / n)) / r n → 1` establishes both two-sided `(1 ± ε)`
   concentrations simultaneously.

## Main declarations

- `PaperLib.SimpleGraph.tendsto_uniformPrescribedDegreeMeasure_chromaticNumber_le`
- `PaperLib.SimpleGraph.friezeLuczak_cfrr_regular_chromaticNumber_aux`
-/

public section

namespace PaperLib.SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Maximum `q₀`-colorable subset size and 2-Lipschitz switching bound -/

section SwitchingLipschitz

/-- Maximum cardinality of a vertex subset `U ⊆ Fin n` whose induced subgraph `G.induce U` is
`q₀`-colorable. -/
private noncomputable def maxColorableCard {n : ℕ} (q₀ : ℕ)
    (G : _root_.SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter fun U : Finset (Fin n) ↦
    (G.induce (U : Set (Fin n))).Colorable q₀).sup Finset.card

private lemma le_maxColorableCard {n q₀ : ℕ} {G : _root_.SimpleGraph (Fin n)}
    {U : Finset (Fin n)} (hcol : (G.induce (U : Set (Fin n))).Colorable q₀) :
    #U ≤ maxColorableCard q₀ G := by
  classical
  unfold maxColorableCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hcol⟩)

private lemma exists_colorable_card_eq_maxColorableCard {n q₀ : ℕ}
    (G : _root_.SimpleGraph (Fin n)) :
    ∃ U : Finset (Fin n),
      (G.induce (U : Set (Fin n))).Colorable q₀ ∧ #U = maxColorableCard q₀ G := by
  classical
  let F : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun U : Finset (Fin n) ↦ (G.induce (U : Set (Fin n))).Colorable q₀
  have hFne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, ⟨_root_.SimpleGraph.Coloring.mk
      (fun v ↦ (Finset.notMem_empty v.1 v.2).elim)
      (fun {v} _ ↦ (Finset.notMem_empty v.1 v.2).elim)⟩⟩⟩
  obtain ⟨U, hUF, hUeq⟩ := Finset.exists_mem_eq_sup F hFne Finset.card
  refine ⟨U, (Finset.mem_filter.mp hUF).2, ?_⟩
  unfold maxColorableCard
  exact hUeq.symm

private lemma maxColorableCard_le_of_switch_step {n r q₀ : ℕ}
    {σ σ' : Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r))}
    (hσP : _root_.SimpleGraph.IsPairing σ) (hσ'P : _root_.SimpleGraph.IsPairing σ')
    {u₁ u₂ v₁ v₂ : _root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r)}
    (h1 : σ' v₁ = u₁) (h2 : σ' v₂ = u₂)
    (hrest : ∀ z, z ≠ u₁ → z ≠ u₂ → z ≠ v₁ → z ≠ v₂ → σ' z = σ z) :
    maxColorableCard q₀ (_root_.SimpleGraph.pairingToSimpleGraph σ) ≤
      maxColorableCard q₀ (_root_.SimpleGraph.pairingToSimpleGraph σ') + 2 := by
  classical
  obtain ⟨U, ⟨C⟩, hUcard⟩ :=
    exists_colorable_card_eq_maxColorableCard (q₀ := q₀)
      (_root_.SimpleGraph.pairingToSimpleGraph σ)
  let U' : Finset (Fin n) := U \ {u₁.1, u₂.1}
  have hcol' : ((_root_.SimpleGraph.pairingToSimpleGraph σ').induce (U' : Set (Fin n))).Colorable
      q₀ := by
    refine ⟨_root_.SimpleGraph.Coloring.mk
      (fun w ↦ C ⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩) (fun {w₁ w₂} hadj ↦ ?_)⟩
    have hadj' : (_root_.SimpleGraph.pairingToSimpleGraph σ').Adj w₁.1 w₂.1 := hadj
    obtain ⟨hne, j, hstep⟩ := hσ'P.pairingToSimpleGraph_adj.mp hadj'
    let x : _root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r) := ⟨w₁.1, j⟩
    have hw₁_not : w₁.1 ∉ ({u₁.1, u₂.1} : Finset (Fin n)) := (Finset.mem_sdiff.mp w₁.2).2
    have hw₂_not : w₂.1 ∉ ({u₁.1, u₂.1} : Finset (Fin n)) := (Finset.mem_sdiff.mp w₂.2).2
    have hx_ne_u₁ : x ≠ u₁ := fun h ↦ hw₁_not (by
      have : w₁.1 = u₁.1 := congrArg Sigma.fst h
      simp [this])
    have hx_ne_u₂ : x ≠ u₂ := fun h ↦ hw₁_not (by
      have : w₁.1 = u₂.1 := congrArg Sigma.fst h
      simp [this])
    have hx_ne_v₁ : x ≠ v₁ := fun h ↦ hw₂_not (by
      have : w₂.1 = u₁.1 := by rw [← hstep, show σ' x = u₁ by rw [h, h1]]
      simp [this])
    have hx_ne_v₂ : x ≠ v₂ := fun h ↦ hw₂_not (by
      have : w₂.1 = u₂.1 := by rw [← hstep, show σ' x = u₂ by rw [h, h2]]
      simp [this])
    have hσx : σ x = σ' x := (hrest x hx_ne_u₁ hx_ne_u₂ hx_ne_v₁ hx_ne_v₂).symm
    have hadj_σ : (_root_.SimpleGraph.pairingToSimpleGraph σ).Adj w₁.1 w₂.1 :=
      hσP.pairingToSimpleGraph_adj.mpr ⟨hne, j, by rw [show σ ⟨w₁.1, j⟩ = σ' x from hσx, hstep]⟩
    exact C.valid hadj_σ
  have hle' : #U' ≤ maxColorableCard q₀ (_root_.SimpleGraph.pairingToSimpleGraph σ') :=
    le_maxColorableCard hcol'
  have hcard_U : #U ≤ #U' + 2 := by
    have hsub : U ⊆ U' ∪ {u₁.1, u₂.1} := by
      intro w hw
      by_cases h : w ∈ ({u₁.1, u₂.1} : Finset (Fin n))
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, h⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : #({u₁.1, u₂.1} : Finset (Fin n)) ≤ 2 := Finset.card_le_two
    omega
  omega

/-- `maxColorableCard q₀ (pairingToSimpleGraph σ)` is `2`-Lipschitz with respect to
`SimpleGraph.AreSwitchAdjacent`. -/
private lemma maxColorableCard_two_lipschitz {n r q₀ : ℕ}
    {σ σ' : Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r))}
    (hσP : _root_.SimpleGraph.IsPairing σ) (hσ'P : _root_.SimpleGraph.IsPairing σ')
    (hadj : _root_.SimpleGraph.AreSwitchAdjacent σ σ') :
    |(maxColorableCard q₀ (_root_.SimpleGraph.pairingToSimpleGraph σ) : ℝ) -
      (maxColorableCard q₀ (_root_.SimpleGraph.pairingToSimpleGraph σ') : ℝ)| ≤ 2 := by
  obtain ⟨u₁, u₂, v₁, v₂, _, _, hσu, hσv, _, hσ'v₁, _, hσ'v₂, hrest⟩ := hadj
  have hle1 : maxColorableCard q₀ (_root_.SimpleGraph.pairingToSimpleGraph σ) ≤
      maxColorableCard q₀ (_root_.SimpleGraph.pairingToSimpleGraph σ') + 2 :=
    maxColorableCard_le_of_switch_step hσP hσ'P hσ'v₁ hσ'v₂ hrest
  have hle2 : maxColorableCard q₀ (_root_.SimpleGraph.pairingToSimpleGraph σ') ≤
      maxColorableCard q₀ (_root_.SimpleGraph.pairingToSimpleGraph σ) + 2 := by
    have hσu₂ : σ u₂ = u₁ := hσP.apply_eq_iff.mp hσu
    have hσv₂ : σ v₂ = v₁ := hσP.apply_eq_iff.mp hσv
    refine maxColorableCard_le_of_switch_step hσ'P hσP (u₁ := u₁) (u₂ := v₁) (v₁ := u₂)
      (v₂ := v₂) hσu₂ hσv₂ (fun z h1 h2 h3 h4 ↦ (hrest z h1 h3 h2 h4).symm)
  have h1R : (maxColorableCard q₀ (_root_.SimpleGraph.pairingToSimpleGraph σ) : ℝ) ≤
      (maxColorableCard q₀ (_root_.SimpleGraph.pairingToSimpleGraph σ') : ℝ) + 2 := by
    exact_mod_cast hle1
  have h2R : (maxColorableCard q₀ (_root_.SimpleGraph.pairingToSimpleGraph σ') : ℝ) ≤
      (maxColorableCard q₀ (_root_.SimpleGraph.pairingToSimpleGraph σ) : ℝ) + 2 := by
    exact_mod_cast hle2
  rw [abs_le]; constructor <;> linarith

/-- Combining a `q₀`-coloring on `U` and a `q₁`-coloring on `Uᶜ` yields a `(q₀ + q₁)`-coloring
of `G`. -/
private lemma colorable_add_of_induce_compl {n q₀ q₁ : ℕ} {G : _root_.SimpleGraph (Fin n)}
    {U : Finset (Fin n)}
    (h1 : (G.induce (U : Set (Fin n))).Colorable q₀)
    (h2 : (G.induce ((Uᶜ : Finset (Fin n)) : Set (Fin n))).Colorable q₁) :
    G.Colorable (q₀ + q₁) := by
  classical
  obtain ⟨C₁⟩ := h1
  obtain ⟨C₂⟩ := h2
  refine ⟨_root_.SimpleGraph.Coloring.mk
    (fun v ↦ if hv : v ∈ U then Fin.castAdd q₁ (C₁ ⟨v, hv⟩)
      else Fin.natAdd q₀ (C₂ ⟨v, Finset.mem_compl.mpr hv⟩))
    (fun {u v} huv ↦ ?_)⟩
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
  · simp only [hu, hv, ↓reduceDIte]
    intro hEq
    have hC := Fin.castAdd_injective q₀ q₁ hEq
    exact C₁.valid (show (G.induce (U : Set (Fin n))).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) hC
  · simp only [hu, hv, ↓reduceDIte]
    intro hEq
    have hval := congrArg Fin.val hEq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    have hlt := (C₁ ⟨u, hu⟩).isLt
    omega
  · simp only [hu, hv, ↓reduceDIte]
    intro hEq
    have hval := congrArg Fin.val hEq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    have hlt := (C₁ ⟨v, hv⟩).isLt
    omega
  · simp only [hu, hv, ↓reduceDIte]
    intro hEq
    have hC := Fin.natAdd_injective q₁ q₀ hEq
    exact C₂.valid
      (show (G.induce ((Uᶜ : Finset (Fin n)) : Set (Fin n))).Adj
        ⟨u, Finset.mem_compl.mpr hu⟩ ⟨v, Finset.mem_compl.mpr hv⟩ from huv) hC

end SwitchingLipschitz

/-! ### 2. Asymptotic chromatic number upper bound -/

section ChromaticUpper

/-- Analytic verification of the `BalancedColoring` threshold hypotheses `hA1`, `hA2` at fixed
`(n, rn, q₀)`. -/
private lemma balanced_coloring_A_bounds
    {rn q₀ : ℕ} {δ₁ : ℝ}
    (hδ₁_pos : 0 < δ₁) (hδ₁_le_eighth : δ₁ ≤ 1 / 8)
    (hr_pos : (0 : ℝ) < (rn : ℝ)) (hq₀_pos : (0 : ℝ) < (q₀ : ℝ))
    (hlogr_ge : 16 / δ₁ ≤ Real.log (rn : ℝ)) (hlogr_pos : 0 < Real.log (rn : ℝ))
    (hl2r : (Real.log (rn : ℝ)) ^ 2 ≤ (δ₁ / 32) * (rn : ℝ))
    (hllr : Real.log (2 * Real.log (rn : ℝ)) ≤ (δ₁ / 4) * Real.log (rn : ℝ))
    (hq₀_ge : (1 + 2 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) ≤ (q₀ : ℝ))
    (hq₀_ge_4δ : 4 / δ₁ ≤ (q₀ : ℝ)) :
    (rn : ℝ) / ((q₀ : ℝ) * (1 - 1 / (q₀ : ℝ)) ^ 2) < (q₀ : ℝ) ∧
    (rn : ℝ) / (2 * (q₀ : ℝ) * (1 - 1 / (q₀ : ℝ)) ^ 2) + 1 ≤ Real.log (q₀ : ℝ) := by
  have h1q_ge : (1 + δ₁) / (1 + 2 * δ₁) ≤ (1 - 1 / (q₀ : ℝ)) ^ 2 := by
    have hsq : 1 - 2 / (q₀ : ℝ) ≤ (1 - 1 / (q₀ : ℝ)) ^ 2 := by
      have hexp : (1 - 1 / (q₀ : ℝ)) ^ 2 = 1 - 2 / (q₀ : ℝ) + (1 / (q₀ : ℝ)) ^ 2 := by ring
      nlinarith
    have h2q : 2 / (q₀ : ℝ) ≤ δ₁ / (1 + 2 * δ₁) := by
      calc 2 / (q₀ : ℝ) ≤ 2 / (4 / δ₁) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hq₀_ge_4δ
        _ = δ₁ / 2 := by field_simp [hδ₁_pos.ne']; ring
        _ ≤ δ₁ / (1 + 2 * δ₁) :=
            div_le_div_of_nonneg_left hδ₁_pos.le (by positivity) (by linarith)
    have hdiff : (1 + δ₁) / (1 + 2 * δ₁) = 1 - δ₁ / (1 + 2 * δ₁) := by
      field_simp [(by linarith : (0 : ℝ) < 1 + 2 * δ₁).ne']; ring
    linarith
  have h1q_pos : 0 < (1 - 1 / (q₀ : ℝ)) ^ 2 := lt_of_lt_of_le (by positivity) h1q_ge
  have hq_lb : (rn : ℝ) / (2 * Real.log (rn : ℝ)) ≤ (q₀ : ℝ) := by
    have hpos_t : 0 ≤ (2 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) := by positivity
    linarith [show (1 + 2 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) =
      (rn : ℝ) / (2 * Real.log (rn : ℝ)) +
      (2 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) by ring]
  refine ⟨?_, ?_⟩
  · rw [div_lt_iff₀ (mul_pos hq₀_pos h1q_pos)]
    have h1q_half : (1 / 2 : ℝ) ≤ (1 - 1 / (q₀ : ℝ)) ^ 2 := by
      have : (1 / 2 : ℝ) ≤ (1 + δ₁) / (1 + 2 * δ₁) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    have hq_sq : 2 * (rn : ℝ) < (q₀ : ℝ) ^ 2 * (1 / 2 : ℝ) := by
      have hsq := pow_le_pow_left₀ (by positivity) hq_lb 2
      have hgt : 4 * (rn : ℝ) < ((rn : ℝ) / (2 * Real.log (rn : ℝ))) ^ 2 := by
        rw [div_pow, lt_div_iff₀ (by positivity)]
        have h1 : 4 * (rn : ℝ) * (2 * Real.log (rn : ℝ)) ^ 2 =
            16 * (rn : ℝ) * (Real.log (rn : ℝ)) ^ 2 := by ring
        rw [h1]
        have h2 : 16 * (Real.log (rn : ℝ)) ^ 2 ≤ (δ₁ / 2) * (rn : ℝ) := by linarith
        have h3 : (δ₁ / 2) * (rn : ℝ) < (rn : ℝ) := by nlinarith
        have h4 : (rn : ℝ) * (16 * (Real.log (rn : ℝ)) ^ 2) ≤
            (rn : ℝ) * ((δ₁ / 2) * (rn : ℝ)) := mul_le_mul_of_nonneg_left h2 hr_pos.le
        have h5 : (rn : ℝ) * ((δ₁ / 2) * (rn : ℝ)) < (rn : ℝ) * (rn : ℝ) :=
          mul_lt_mul_of_pos_left h3 hr_pos
        nlinarith
      linarith
    nlinarith [sq_nonneg (q₀ : ℝ)]
  · have hA_ub : (rn : ℝ) / (2 * (q₀ : ℝ) * (1 - 1 / (q₀ : ℝ)) ^ 2) ≤
        (1 + δ₁)⁻¹ * Real.log (rn : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : (1 + δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) ≤
          (q₀ : ℝ) * (1 - 1 / (q₀ : ℝ)) ^ 2 := by
        calc (1 + δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ))
            = ((1 + 2 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ))) *
                ((1 + δ₁) / (1 + 2 * δ₁)) := by
                  field_simp [(by linarith : (0 : ℝ) < 1 + 2 * δ₁).ne', hlogr_pos.ne']
          _ ≤ (q₀ : ℝ) * (1 - 1 / (q₀ : ℝ)) ^ 2 :=
                mul_le_mul hq₀_ge h1q_ge (by positivity) hq₀_pos.le
      have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤
        2 * (1 + δ₁)⁻¹ * Real.log (rn : ℝ))
      have hLHS : 2 * (1 + δ₁)⁻¹ * Real.log (rn : ℝ) *
          ((1 + δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ))) = (rn : ℝ) := by
        field_simp [(by linarith : (0 : ℝ) < 1 + δ₁).ne', hlogr_pos.ne']
      linarith [hLHS]
    have hlogq_lb : Real.log (rn : ℝ) - Real.log (2 * Real.log (rn : ℝ)) ≤
        Real.log (q₀ : ℝ) := by
      rw [← Real.log_div hr_pos.ne' (by positivity)]
      exact Real.log_le_log (by positivity) hq_lb
    have h1_le : 1 ≤ (δ₁ / 4) * Real.log (rn : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogr_ge (by positivity : (0 : ℝ) ≤ δ₁ / 4)
      rw [show (δ₁ / 4) * (16 / δ₁) = 4 by field_simp [hδ₁_pos.ne']; ring] at this
      linarith
    have hfrac : (1 + δ₁)⁻¹ + δ₁ / 2 ≤ 1 := by
      have hpos1 : 0 < 1 + δ₁ := by linarith
      have hiff : (1 + δ₁)⁻¹ + δ₁ / 2 ≤ 1 ↔ (1 + δ₁)⁻¹ ≤ 1 - δ₁ / 2 := by
        constructor <;> intro h <;> linarith
      rw [hiff, inv_le_iff_one_le_mul₀ hpos1]
      nlinarith
    have hcomb : (1 + δ₁)⁻¹ * Real.log (rn : ℝ) + (δ₁ / 2) * Real.log (rn : ℝ) ≤
        Real.log (rn : ℝ) := by nlinarith
    linarith

/-- Analytic exponent comparisons for Wormald switching concentration vs. the balanced coloring
lower bound and simplicity penalty `exp(r^2 / 4)`. -/
private lemma chromatic_upper_exponent_bounds
    {n rn q₀ n' s_max : ℕ} {C δ₁ t : ℝ}
    (hC : 0 < C) (hδ₁_pos : 0 < δ₁) (hδ₁_le_eighth : δ₁ ≤ 1 / 8)
    (hn1000 : 1000 ≤ n) (hr_ge100 : 100 ≤ rn) (hL : 10000 * rn ^ 3 ≤ n)
    (hrl : (rn : ℝ) ≤ C * Real.log (n : ℝ))
    (hl8 : (Real.log (n : ℝ)) ^ 8 ≤ (δ₁ ^ 2 / (2 ^ 29 * (C ^ 5 + 1))) * (n : ℝ) ^ (1 : ℝ))
    (hl5 : (Real.log (n : ℝ)) ^ 5 ≤
      (δ₁ ^ 2 / (2 ^ 26 * (C ^ 3 + 1))) * (n : ℝ) ^ (1 / 2 : ℝ))
    (hq₀_le_r : (q₀ : ℝ) ≤ (rn : ℝ)) (hn_sub_n' : n - n' ≤ rn ^ 2)
    (hs_max_lb : δ₁ * (n : ℝ) / (256 * Real.log (n : ℝ)) ≤ (s_max : ℝ))
    (ht_eq : t = (s_max : ℝ) / 4) :
    2 * Real.exp (-t ^ 2 / (8 * (n : ℝ) * (rn : ℝ))) <
      ((4 * ((n * rn + 1 : ℕ) : ℝ)) ^ (2 * q₀ ^ 4 + (n - n') * rn))⁻¹ ∧
    Real.exp ((rn : ℝ) ^ 2 / 4) * (2 * Real.exp (-t ^ 2 / (8 * (n : ℝ) * (rn : ℝ)))) ≤
      2 * Real.exp (-(n : ℝ) ^ (1 / 4 : ℝ)) ∧
    ((n - n' : ℕ) : ℝ) ≤ (s_max : ℝ) / 2 := by
  have hr_pos : (0 : ℝ) < (rn : ℝ) := by exact_mod_cast (by omega : 0 < rn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := config_exp_one_le_four.trans
      (by exact_mod_cast (by omega : 4 ≤ n))
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) this
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have ht_lb : δ₁ * (n : ℝ) / (1024 * Real.log (n : ℝ)) ≤ t := by
    rw [ht_eq]
    linarith [show δ₁ * (n : ℝ) / (1024 * Real.log (n : ℝ)) =
      (δ₁ * (n : ℝ) / (256 * Real.log (n : ℝ))) / 4 by ring]
  have ht2_lb : (δ₁ ^ 2 / (2 ^ 23 * C)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) ≤
      t ^ 2 / (8 * (n : ℝ) * (rn : ℝ)) := by
    have ht2 := pow_le_pow_left₀ (by positivity) ht_lb 2
    have h8nr : 8 * (n : ℝ) * (rn : ℝ) ≤ 8 * C * (n : ℝ) * Real.log (n : ℝ) := by
      calc 8 * (n : ℝ) * (rn : ℝ)
          ≤ 8 * (n : ℝ) * (C * Real.log (n : ℝ)) := by gcongr
        _ = 8 * C * (n : ℝ) * Real.log (n : ℝ) := by ring
    calc (δ₁ ^ 2 / (2 ^ 23 * C)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3)
        = (δ₁ * (n : ℝ) / (1024 * Real.log (n : ℝ))) ^ 2 /
            (8 * C * (n : ℝ) * Real.log (n : ℝ)) := by
              field_simp [hC.ne', hn_pos.ne', hlogn_pos.ne']; ring
      _ ≤ t ^ 2 / (8 * (n : ℝ) * (rn : ℝ)) :=
            div_le_div₀ (by positivity) ht2 (by positivity) h8nr
  have hlog4nr : Real.log (4 * ((n * rn + 1 : ℕ) : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    have hle : 4 * ((n * rn + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : 4 * (n * rn + 1) ≤ n * n := by
        have : 4 * rn + 4 ≤ n := by
          have : rn ≤ rn ^ 3 := le_self_pow₀ (by omega) (by norm_num)
          omega
        nlinarith
      exact_mod_cast (by simpa [sq] using h1 : 4 * (n * rn + 1) ≤ n ^ 2)
    calc Real.log (4 * ((n * rn + 1 : ℕ) : ℝ))
        ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hexp_bal_lt :
      Real.log 2 + ((2 * q₀ ^ 4 + (n - n') * rn : ℕ) : ℝ) *
        Real.log (4 * ((n * rn + 1 : ℕ) : ℝ)) <
      t ^ 2 / (8 * (n : ℝ) * (rn : ℝ)) := by
    have hq4_le :
        ((2 * q₀ ^ 4 + (n - n') * rn : ℕ) : ℝ) ≤ 3 * C ^ 4 * (Real.log (n : ℝ)) ^ 4 := by
      have hq_le_r : (q₀ : ℝ) ≤ C * Real.log (n : ℝ) := hq₀_le_r.trans hrl
      have hnn'_le : ((n - n' : ℕ) : ℝ) ≤ (rn : ℝ) ^ 2 := by exact_mod_cast hn_sub_n'
      have hr3_le_r4 : (rn : ℝ) ^ 3 ≤ (rn : ℝ) ^ 4 :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ rn)) (by norm_num)
      push_cast
      calc 2 * (q₀ : ℝ) ^ 4 + ((n - n' : ℕ) : ℝ) * (rn : ℝ)
          ≤ 2 * (C * Real.log (n : ℝ)) ^ 4 + (rn : ℝ) ^ 2 * (rn : ℝ) := by gcongr
        _ = 2 * C ^ 4 * (Real.log (n : ℝ)) ^ 4 + (rn : ℝ) ^ 3 := by ring
        _ ≤ 2 * C ^ 4 * (Real.log (n : ℝ)) ^ 4 + (rn : ℝ) ^ 4 := by linarith
        _ ≤ 2 * C ^ 4 * (Real.log (n : ℝ)) ^ 4 + (C * Real.log (n : ℝ)) ^ 4 := by gcongr
        _ = 3 * C ^ 4 * (Real.log (n : ℝ)) ^ 4 := by ring
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hLHS_ub :
        Real.log 2 + ((2 * q₀ ^ 4 + (n - n') * rn : ℕ) : ℝ) *
          Real.log (4 * ((n * rn + 1 : ℕ) : ℝ)) ≤
        7 * (C ^ 4 + 1) * (Real.log (n : ℝ)) ^ 5 := by
      have h1_le : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 5 := one_le_pow₀ hlogn_ge1
      have hpos_log4 : 0 ≤ Real.log (4 * ((n * rn + 1 : ℕ) : ℝ)) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * (n * rn + 1)))
      calc Real.log 2 + ((2 * q₀ ^ 4 + (n - n') * rn : ℕ) : ℝ) *
              Real.log (4 * ((n * rn + 1 : ℕ) : ℝ))
          ≤ 1 + (3 * C ^ 4 * (Real.log (n : ℝ)) ^ 4) * (2 * Real.log (n : ℝ)) :=
            add_le_add hlog2_le (mul_le_mul hq4_le hlog4nr hpos_log4 (by positivity))
        _ = 1 + 6 * C ^ 4 * (Real.log (n : ℝ)) ^ 5 := by ring
        _ ≤ 7 * (Real.log (n : ℝ)) ^ 5 + 7 * C ^ 4 * (Real.log (n : ℝ)) ^ 5 := by
            have h1 : 6 * C ^ 4 * (Real.log (n : ℝ)) ^ 5 ≤ 7 * C ^ 4 * (Real.log (n : ℝ)) ^ 5 := by
              have : 0 ≤ C ^ 4 * (Real.log (n : ℝ)) ^ 5 := by positivity
              linarith
            linarith
        _ = 7 * (C ^ 4 + 1) * (Real.log (n : ℝ)) ^ 5 := by ring
    have hlt_RHS :
        7 * (C ^ 4 + 1) * (Real.log (n : ℝ)) ^ 5 <
          (δ₁ ^ 2 / (2 ^ 23 * C)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) := by
      rw [show (δ₁ ^ 2 / (2 ^ 23 * C)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) =
        (δ₁ ^ 2 * (n : ℝ)) / (2 ^ 23 * C * (Real.log (n : ℝ)) ^ 3) by ring,
        lt_div_iff₀ (by positivity)]
      have hl8' : (Real.log (n : ℝ)) ^ 8 ≤
          (δ₁ ^ 2 / (2 ^ 29 * (C ^ 5 + 1))) * (n : ℝ) := by simpa [Real.rpow_one] using hl8
      have hC_bound : C * (C ^ 4 + 1) ≤ 2 * (C ^ 5 + 1) := by
        have h1 : C * (C ^ 4 + 1) = C ^ 5 + C := by ring
        rw [h1]
        by_cases hC1 : C ≤ 1
        · linarith [pow_nonneg hC.le 5]
        · push Not at hC1
          have : C ≤ C ^ 5 := le_self_pow₀ hC1.le (by norm_num)
          linarith
      have hLHS_eq : 7 * (C ^ 4 + 1) * (Real.log (n : ℝ)) ^ 5 *
          (2 ^ 23 * C * (Real.log (n : ℝ)) ^ 3) =
          (7 * 2 ^ 23 * (C * (C ^ 4 + 1))) * (Real.log (n : ℝ)) ^ 8 := by ring
      rw [hLHS_eq]
      calc (7 * 2 ^ 23 * (C * (C ^ 4 + 1))) * (Real.log (n : ℝ)) ^ 8
          ≤ (7 * 2 ^ 23 * (2 * (C ^ 5 + 1))) *
              ((δ₁ ^ 2 / (2 ^ 29 * (C ^ 5 + 1))) * (n : ℝ)) := by gcongr
        _ = (14 / 64) * (δ₁ ^ 2 * (n : ℝ)) := by
            field_simp [(by positivity : (0 : ℝ) < C ^ 5 + 1).ne']; ring
        _ < δ₁ ^ 2 * (n : ℝ) := by linarith [mul_pos (pow_pos hδ₁_pos 2) hn_pos]
    exact lt_of_le_of_lt hLHS_ub (lt_of_lt_of_le hlt_RHS ht2_lb)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn12_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  refine ⟨?_, ?_, ?_⟩
  · have hpos_b : 0 < 4 * ((n * rn + 1 : ℕ) : ℝ) := by positivity
    have h2e : (2 : ℝ) = Real.exp (Real.log 2) :=
      (Real.exp_log (show (0 : ℝ) < 2 by norm_num)).symm
    have hbe : 4 * ((n * rn + 1 : ℕ) : ℝ) = Real.exp (Real.log (4 * ((n * rn + 1 : ℕ) : ℝ))) :=
      (Real.exp_log hpos_b).symm
    conv_lhs => rw [h2e]
    conv_rhs => rw [hbe]
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_neg]
    apply Real.exp_lt_exp.mpr
    rw [neg_div]
    linarith
  · have hrew : Real.exp ((rn : ℝ) ^ 2 / 4) *
        (2 * Real.exp (-t ^ 2 / (8 * (n : ℝ) * (rn : ℝ)))) =
        2 * Real.exp ((rn : ℝ) ^ 2 / 4 - t ^ 2 / (8 * (n : ℝ) * (rn : ℝ))) := by
      rw [sub_eq_add_neg, Real.exp_add]; ring_nf
    rw [hrew]
    gcongr
    have h1 : (rn : ℝ) ^ 2 / 4 ≤ C ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
      have hsq : (rn : ℝ) ^ 2 ≤ (C * Real.log (n : ℝ)) ^ 2 := by gcongr
      rw [mul_pow] at hsq
      linarith only [hsq, pow_nonneg hr_pos.le 2]
    have h2 : (rn : ℝ) ^ 2 / 4 ≤
        (δ₁ ^ 2 / (2 ^ 24 * C)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) := by
      rw [show (δ₁ ^ 2 / (2 ^ 24 * C)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) =
        (δ₁ ^ 2 * (n : ℝ)) / (2 ^ 24 * C * (Real.log (n : ℝ)) ^ 3) by ring,
        le_div_iff₀ (by positivity)]
      have hC3 : C ^ 3 ≤ C ^ 3 + 1 := by linarith
      calc (rn : ℝ) ^ 2 / 4 * (2 ^ 24 * C * (Real.log (n : ℝ)) ^ 3)
          ≤ (C ^ 2 * (Real.log (n : ℝ)) ^ 2) * (2 ^ 24 * C * (Real.log (n : ℝ)) ^ 3) := by
            gcongr
        _ = 2 ^ 24 * C ^ 3 * (Real.log (n : ℝ)) ^ 5 := by ring
        _ ≤ 2 ^ 24 * (C ^ 3 + 1) * ((δ₁ ^ 2 / (2 ^ 26 * (C ^ 3 + 1))) * (n : ℝ)) := by
            gcongr; exact hl5.trans (mul_le_mul_of_nonneg_left hn12_le (by positivity))
        _ = (1 / 4) * (δ₁ ^ 2 * (n : ℝ)) := by
            field_simp [(by positivity : (0 : ℝ) < C ^ 3 + 1).ne']; ring
        _ ≤ δ₁ ^ 2 * (n : ℝ) := by linarith [mul_pos (pow_pos hδ₁_pos 2) hn_pos]
    have h3 : (n : ℝ) ^ (1 / 4 : ℝ) ≤
        (δ₁ ^ 2 / (2 ^ 24 * C)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) := by
      rw [show (δ₁ ^ 2 / (2 ^ 24 * C)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) =
        (δ₁ ^ 2 * (n : ℝ)) / (2 ^ 24 * C * (Real.log (n : ℝ)) ^ 3) by ring,
        le_div_iff₀ (by positivity)]
      have hln3 : (Real.log (n : ℝ)) ^ 3 ≤ (Real.log (n : ℝ)) ^ 5 :=
        pow_le_pow_right₀ hlogn_ge1 (by norm_num)
      have hC_le : C ≤ C ^ 3 + 1 := by
        by_cases hC1 : C ≤ 1
        · linarith [pow_nonneg hC.le 3]
        · push Not at hC1
          have : C ≤ C ^ 3 := le_self_pow₀ hC1.le (by norm_num)
          linarith
      have hn34 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        have := Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (1 / 4 : ℝ) + 1 / 2 ≤ 1 by norm_num)
        rwa [Real.rpow_one] at this
      calc (n : ℝ) ^ (1 / 4 : ℝ) * (2 ^ 24 * C * (Real.log (n : ℝ)) ^ 3)
          ≤ (n : ℝ) ^ (1 / 4 : ℝ) *
              (2 ^ 24 * (C ^ 3 + 1) * (Real.log (n : ℝ)) ^ 5) := by gcongr
        _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (2 ^ 24 * (C ^ 3 + 1) *
              ((δ₁ ^ 2 / (2 ^ 26 * (C ^ 3 + 1))) * (n : ℝ) ^ (1 / 2 : ℝ))) := by gcongr
        _ = (1 / 4) * δ₁ ^ 2 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
            field_simp [(by positivity : (0 : ℝ) < C ^ 3 + 1).ne']; ring
        _ ≤ (1 / 4) * δ₁ ^ 2 * (n : ℝ) := by gcongr
        _ = (1 / 4) * (δ₁ ^ 2 * (n : ℝ)) := by ring
        _ ≤ δ₁ ^ 2 * (n : ℝ) := by linarith [mul_pos (pow_pos hδ₁_pos 2) hn_pos]
    have hsplit : (δ₁ ^ 2 / (2 ^ 23 * C)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) =
        (δ₁ ^ 2 / (2 ^ 24 * C)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) +
        (δ₁ ^ 2 / (2 ^ 24 * C)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) := by ring
    linarith only [h2, h3, ht2_lb, hsplit]
  · have h1 : ((n - n' : ℕ) : ℝ) ≤ C ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
      have ha : ((n - n' : ℕ) : ℝ) ≤ (rn : ℝ) ^ 2 := by exact_mod_cast hn_sub_n'
      have hb : (rn : ℝ) ^ 2 ≤ (C * Real.log (n : ℝ)) ^ 2 := by gcongr
      rw [mul_pow] at hb
      exact ha.trans hb
    have h2 :
        C ^ 2 * (Real.log (n : ℝ)) ^ 2 ≤ δ₁ * (n : ℝ) / (512 * Real.log (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hln3 : (Real.log (n : ℝ)) ^ 3 ≤ (Real.log (n : ℝ)) ^ 5 :=
        pow_le_pow_right₀ hlogn_ge1 (by norm_num)
      have hC2 : C ^ 2 ≤ C ^ 3 + 1 := by
        by_cases hC1 : C ≤ 1
        · have : C ^ 2 ≤ 1 := by
            calc C ^ 2 ≤ 1 ^ 2 := by gcongr
              _ = 1 := one_pow 2
          linarith [pow_nonneg hC.le 3]
        · push Not at hC1
          have : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC1.le (by norm_num)
          linarith
      have hδ1_sq : δ₁ ^ 2 ≤ δ₁ := by
        calc δ₁ ^ 2 = δ₁ * δ₁ := sq δ₁
          _ ≤ δ₁ * 1 := by gcongr; linarith
          _ = δ₁ := mul_one δ₁
      calc C ^ 2 * (Real.log (n : ℝ)) ^ 2 * (512 * Real.log (n : ℝ))
          = 512 * C ^ 2 * (Real.log (n : ℝ)) ^ 3 := by ring
        _ ≤ 512 * (C ^ 3 + 1) * (Real.log (n : ℝ)) ^ 5 := by gcongr
        _ ≤ 512 * (C ^ 3 + 1) * ((δ₁ ^ 2 / (2 ^ 26 * (C ^ 3 + 1))) * (n : ℝ)) := by
            gcongr; exact hl5.trans (mul_le_mul_of_nonneg_left hn12_le (by positivity))
        _ = (512 / 2 ^ 26) * (δ₁ ^ 2 * (n : ℝ)) := by
            field_simp [(by positivity : (0 : ℝ) < C ^ 3 + 1).ne']
        _ ≤ 1 * (δ₁ * (n : ℝ)) := by gcongr; norm_num
        _ = δ₁ * (n : ℝ) := one_mul _
    linarith only [h1, h2, hs_max_lb,
      show δ₁ * (n : ℝ) / (512 * Real.log (n : ℝ)) =
        (δ₁ * (n : ℝ) / (256 * Real.log (n : ℝ))) / 2 by ring]

/-- From `rn ≤ C * log n` and `(log n)^3 ≤ (10000 * C^3)⁻¹ * n`, deduce `10000 * rn^3 ≤ n`. -/
private lemma sparse_deg_cube_le {n rn : ℕ} {C : ℝ} (hC : 0 < C) (hn1 : 1 ≤ n)
    (hrl : (rn : ℝ) ≤ C * Real.log (n : ℝ))
    (hl3 : (Real.log (n : ℝ)) ^ 3 ≤ (10000 * C ^ 3)⁻¹ * (n : ℝ) ^ (1 : ℝ)) :
    10000 * rn ^ 3 ≤ n := by
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hR : 10000 * (rn : ℝ) ^ 3 ≤ (n : ℝ) := by
    calc 10000 * (rn : ℝ) ^ 3
        ≤ 10000 * (C * Real.log (n : ℝ)) ^ 3 := by gcongr
      _ = (10000 * C ^ 3) * (Real.log (n : ℝ)) ^ 3 := by ring
      _ ≤ (10000 * C ^ 3) * ((10000 * C ^ 3)⁻¹ * (n : ℝ) ^ (1 : ℝ)) := by gcongr
      _ = (n : ℝ) := by rw [Real.rpow_one]; field_simp [hC.ne']
  exact_mod_cast hR

/-- Pointwise switching + balanced-coloring failure bound at fixed `(n, rn)`. -/
private lemma chromatic_upper_pointwise_bound
    {n rn : ℕ} {C δ δ₁ : ℝ}
    [instMS : MeasurableSpace (Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ rn)))]
    [instMSC : MeasurableSingletonClass
      (Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ rn)))]
    (hC : 0 < C) (hδ₁_pos : 0 < δ₁) (hδ₁_le_eighth : δ₁ ≤ 1 / 8) (h8δ₁_le : 8 * δ₁ ≤ δ)
    (hev_n : Even (rn * n)) (hn1000 : 1000 ≤ n)
    (hrlarge : max 100 (Nat.ceil (Real.exp (16 / δ₁))) ≤ rn)
    (hrl : (rn : ℝ) ≤ C * Real.log (n : ℝ))
    (hl3 : (Real.log (n : ℝ)) ^ 3 ≤ (10000 * C ^ 3)⁻¹ * (n : ℝ) ^ (1 : ℝ))
    (hl8 : (Real.log (n : ℝ)) ^ 8 ≤ (δ₁ ^ 2 / (2 ^ 29 * (C ^ 5 + 1))) * (n : ℝ) ^ (1 : ℝ))
    (hl5 : (Real.log (n : ℝ)) ^ 5 ≤
      (δ₁ ^ 2 / (2 ^ 26 * (C ^ 3 + 1))) * (n : ℝ) ^ (1 / 2 : ℝ))
    (hl2r : (Real.log (rn : ℝ)) ^ 2 ≤ (δ₁ / 32) * (rn : ℝ))
    (hl1r : Real.log (rn : ℝ) ≤ (δ₁ / 64) * (rn : ℝ))
    (hllr : Real.log (2 * Real.log (rn : ℝ)) ≤ (δ₁ / 4) * Real.log (rn : ℝ)) :
    (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ rn)).real
      {G : _root_.SimpleGraph (Fin n) |
        (1 + δ) * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) < (G.chromaticNumber.toNat : ℝ)} ≤
    2 * Real.exp (-(n : ℝ) ^ (1 / 4 : ℝ)) +
      Real.exp ((rn : ℝ) ^ 2 / 4) *
        (_root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ rn)).real
          {σ | ∃ U : Finset (Fin n),
            #U ≤ Nat.floor (δ₁ * (n : ℝ) / (128 * Real.log (rn : ℝ))) ∧
            ¬ ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
              (U : Set (Fin n))).Colorable
              (2 * Nat.ceil (δ₁ * (rn : ℝ) / (8 * Real.log (rn : ℝ))))} := by
  classical
  let H := _root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ rn)
  have hev_nr : Even (n * rn) := by rwa [mul_comm]
  have hr_ge100 : 100 ≤ rn := le_trans (le_max_left _ _) hrlarge
  have hr_pos : (0 : ℝ) < (rn : ℝ) := by exact_mod_cast (by omega : 0 < rn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogr_ge : 16 / δ₁ ≤ Real.log (rn : ℝ) := by
    have h1 : Real.exp (16 / δ₁) ≤ (rn : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hrlarge))
    calc 16 / δ₁ = Real.log (Real.exp (16 / δ₁)) := (Real.log_exp _).symm
      _ ≤ Real.log (rn : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hlogr_ge16 : 16 ≤ Real.log (rn : ℝ) := by
    have : (16 : ℝ) ≤ 16 / δ₁ := by rw [le_div_iff₀ hδ₁_pos]; linarith
    linarith
  have hlogr_pos : 0 < Real.log (rn : ℝ) := by linarith
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := config_exp_one_le_four.trans
      (by exact_mod_cast (by omega : 4 ≤ n))
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) this
  have hL : 10000 * rn ^ 3 ≤ n := sparse_deg_cube_le hC (by omega) hrl hl3
  have hr_le_n : (rn : ℝ) ≤ (n : ℝ) := by
    have : rn ≤ rn ^ 3 := le_self_pow₀ (by omega) (by norm_num)
    exact_mod_cast (show rn ≤ n by omega)
  have hlogr_le_logn : Real.log (rn : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hr_pos hr_le_n
  set q₀ : ℕ := 2 * Nat.ceil ((1 + 2 * δ₁) * (rn : ℝ) / (4 * Real.log (rn : ℝ)))
  set k₀ : ℕ := (q₀ - 1) * (n / (q₀ * (q₀ - 1)))
  set n' : ℕ := q₀ * k₀
  set s_max : ℕ := Nat.floor (δ₁ * (n : ℝ) / (128 * Real.log (rn : ℝ)))
  set r' : ℕ := Nat.ceil (δ₁ * (rn : ℝ) / (8 * Real.log (rn : ℝ)))
  set t : ℝ := (s_max : ℝ) / 4
  have hq₀_even : Even q₀ := ⟨_, by dsimp only [q₀]; ring⟩
  have h24 : 2 * ((1 + 2 * δ₁) * (rn : ℝ) / (4 * Real.log (rn : ℝ))) =
      (1 + 2 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) := by ring
  have hq₀_ge : (1 + 2 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) ≤ (q₀ : ℝ) := by
    have hc : (1 + 2 * δ₁) * (rn : ℝ) / (4 * Real.log (rn : ℝ)) ≤
        (Nat.ceil ((1 + 2 * δ₁) * (rn : ℝ) / (4 * Real.log (rn : ℝ))) : ℝ) := Nat.le_ceil _
    dsimp only [q₀]; push_cast; linarith
  have hq₀_le : (q₀ : ℝ) ≤ (1 + 3 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) := by
    have hc : (Nat.ceil ((1 + 2 * δ₁) * (rn : ℝ) / (4 * Real.log (rn : ℝ))) : ℝ) ≤
        (1 + 2 * δ₁) * (rn : ℝ) / (4 * Real.log (rn : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2_le : 2 ≤ δ₁ * (rn : ℝ) / (2 * Real.log (rn : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    dsimp only [q₀]; push_cast
    linarith [show (1 + 3 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) =
      (1 + 2 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) +
      δ₁ * (rn : ℝ) / (2 * Real.log (rn : ℝ)) by ring]
  have hq₀_le_r : (q₀ : ℝ) ≤ (rn : ℝ) := by
    have h1 : (1 + 3 * δ₁) / (2 * Real.log (rn : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc (q₀ : ℝ) ≤ (1 + 3 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) := hq₀_le
      _ = ((1 + 3 * δ₁) / (2 * Real.log (rn : ℝ))) * (rn : ℝ) := by ring
      _ ≤ 1 * (rn : ℝ) := mul_le_mul_of_nonneg_right h1 hr_pos.le
      _ = (rn : ℝ) := one_mul _
  have hq₀_ge_4δ : 4 / δ₁ ≤ (q₀ : ℝ) := by
    have h1 : 4 / δ₁ ≤ (rn : ℝ) / (2 * Real.log (rn : ℝ)) := by
      rw [div_le_div_iff₀ hδ₁_pos (by positivity)]; linarith
    have h2 : (rn : ℝ) / (2 * Real.log (rn : ℝ)) ≤
        (1 + 2 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) := by
      have : 0 ≤ (2 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) := by positivity
      linarith [show (1 + 2 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) =
        (rn : ℝ) / (2 * Real.log (rn : ℝ)) +
        (2 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) by ring]
    linarith
  have hq₀_ge4 : 4 ≤ q₀ := by
    have : (4 : ℝ) ≤ 4 / δ₁ := by rw [le_div_iff₀ hδ₁_pos]; linarith
    exact_mod_cast (this.trans hq₀_ge_4δ)
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 0 < q₀)
  have hn'_le : n' ≤ n := by
    dsimp only [n', k₀]; rw [← mul_assoc]; exact Nat.mul_div_le n (q₀ * (q₀ - 1))
  have hq₀_sq_le_n : q₀ * (q₀ - 1) ≤ n := by
    have h1 : q₀ ≤ rn := by exact_mod_cast hq₀_le_r
    have h2 : q₀ * (q₀ - 1) ≤ rn ^ 3 := by
      calc q₀ * (q₀ - 1) ≤ rn * rn := Nat.mul_le_mul h1 (by omega)
        _ = rn ^ 2 := (sq _).symm
        _ ≤ rn ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hk₀_pos : 1 ≤ k₀ := by
    have hdiv_pos : 1 ≤ n / (q₀ * (q₀ - 1)) :=
      Nat.div_pos hq₀_sq_le_n (Nat.mul_pos (by omega) (by omega))
    dsimp only [k₀]; exact Nat.mul_pos (by omega) hdiv_pos
  have hdvd : (q₀ - 1) ∣ k₀ := dvd_mul_right _ _
  have hn_sub_n' : n - n' ≤ rn ^ 2 := by
    have hmod : n - n' = n % (q₀ * (q₀ - 1)) := by
      dsimp only [n', k₀]; rw [← mul_assoc]
      have := Nat.div_add_mod n (q₀ * (q₀ - 1)); omega
    have hlt : n % (q₀ * (q₀ - 1)) < q₀ * (q₀ - 1) :=
      Nat.mod_lt n (Nat.mul_pos (by omega) (by omega))
    have h1 : q₀ ≤ rn := by exact_mod_cast hq₀_le_r
    have h2 : q₀ * (q₀ - 1) ≤ rn ^ 2 := by
      calc q₀ * (q₀ - 1) ≤ rn * rn := Nat.mul_le_mul h1 (by omega)
        _ = rn ^ 2 := (sq _).symm
    omega
  obtain ⟨hA1, hA2⟩ := balanced_coloring_A_bounds hδ₁_pos hδ₁_le_eighth hr_pos hq₀_pos
    hlogr_ge hlogr_pos hl2r hllr hq₀_ge hq₀_ge_4δ
  have hs_max_lb : δ₁ * (n : ℝ) / (256 * Real.log (n : ℝ)) ≤ (s_max : ℝ) := by
    have hfl : δ₁ * (n : ℝ) / (128 * Real.log (rn : ℝ)) - 1 < (s_max : ℝ) :=
      Nat.sub_one_lt_floor _
    have h1 : δ₁ * (n : ℝ) / (128 * Real.log (n : ℝ)) ≤
        δ₁ * (n : ℝ) / (128 * Real.log (rn : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    have h2 : 1 ≤ δ₁ * (n : ℝ) / (256 * Real.log (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hln1 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 8 := by
        simpa [pow_one] using pow_le_pow_right₀ hlogn_ge1 (show 1 ≤ 8 by norm_num)
      have hl8' : (Real.log (n : ℝ)) ^ 8 ≤
          (δ₁ ^ 2 / (2 ^ 29 * (C ^ 5 + 1))) * (n : ℝ) := by simpa [Real.rpow_one] using hl8
      have hC5 : (1 : ℝ) ≤ C ^ 5 + 1 := by linarith [pow_nonneg hC.le 5]
      have hδ1_sq : δ₁ ^ 2 ≤ δ₁ := by
        calc δ₁ ^ 2 = δ₁ * δ₁ := sq δ₁
          _ ≤ δ₁ * 1 := by gcongr; linarith
          _ = δ₁ := mul_one δ₁
      have hcoeff : 256 * (δ₁ ^ 2 / (2 ^ 29 * (C ^ 5 + 1))) ≤ δ₁ := by
        rw [show 256 * (δ₁ ^ 2 / (2 ^ 29 * (C ^ 5 + 1))) =
          256 * δ₁ ^ 2 / (2 ^ 29 * (C ^ 5 + 1)) by ring, div_le_iff₀ (by positivity)]
        calc 256 * δ₁ ^ 2 ≤ 256 * δ₁ := by gcongr
          _ = 256 * 1 * δ₁ := by ring
          _ ≤ 2 ^ 29 * (C ^ 5 + 1) * δ₁ := by gcongr; norm_num
          _ = δ₁ * (2 ^ 29 * (C ^ 5 + 1)) := by ring
      calc 1 * (256 * Real.log (n : ℝ)) = 256 * Real.log (n : ℝ) := one_mul _
        _ ≤ 256 * (Real.log (n : ℝ)) ^ 8 := by gcongr
        _ ≤ 256 * ((δ₁ ^ 2 / (2 ^ 29 * (C ^ 5 + 1))) * (n : ℝ)) := by gcongr
        _ = (256 * (δ₁ ^ 2 / (2 ^ 29 * (C ^ 5 + 1)))) * (n : ℝ) := by ring
        _ ≤ δ₁ * (n : ℝ) := by gcongr
    linarith only [hfl, h1, h2, show δ₁ * (n : ℝ) / (128 * Real.log (n : ℝ)) =
      2 * (δ₁ * (n : ℝ) / (256 * Real.log (n : ℝ))) by ring]
  obtain ⟨htwo_exp_lt, hconc_tail, hnn'_le_smax⟩ :=
    chromatic_upper_exponent_bounds hC hδ₁_pos hδ₁_le_eighth hn1000 hr_ge100 hL hrl hl8 hl5
      hq₀_le_r hn_sub_n' hs_max_lb rfl
  let μ := _root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ rn)
  have : IsProbabilityMeasure μ :=
    _root_.SimpleGraph.isProbabilityMeasure_configPairingMeasure (by simpa using hev_nr)
  let U₀ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.1 < n'
  have hU₀_card : #U₀ = n' := by
    have hbij : #U₀ = #(Finset.range n') := by
      refine Finset.card_bij (fun v _ ↦ v.1)
        (fun v hv ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hn'_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hbal := configPairingMeasure_real_induce_colorable_lower
    (n := n) (r := rn) (q₀ := q₀) (k₀ := k₀)
    (by omega) hev_nr hq₀_ge4 hq₀_even hk₀_pos hdvd hn'_le hA1 hA2
  let X : Equiv.Perm H → ℝ :=
    fun σ ↦ (maxColorableCard q₀ (_root_.SimpleGraph.pairingToSimpleGraph σ) : ℝ)
  have hX_lb :
      ((4 * ((n * rn + 1 : ℕ) : ℝ)) ^ (2 * q₀ ^ 4 + (n - n') * rn))⁻¹ ≤
        μ.real {σ : Equiv.Perm H | (n' : ℝ) ≤ X σ} := by
    refine hbal.trans (measureReal_mono ?_ (measure_ne_top μ _))
    intro σ hcol
    change (n' : ℝ) ≤ (maxColorableCard q₀ (_root_.SimpleGraph.pairingToSimpleGraph σ) : ℝ)
    exact_mod_cast (hU₀_card ▸ le_maxColorableCard hcol)
  have hconc : ∀ s : ℝ, 0 ≤ s →
      μ.real {σ : Equiv.Perm H | s ≤ |X σ - ∫ τ, X τ ∂μ|} ≤
        2 * Real.exp (-s ^ 2 / (8 * (n : ℝ) * (rn : ℝ))) := by
    intro s hs
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have h := _root_.SimpleGraph.configPairingMeasure_real_abs_sub_integral_ge_le_const (Fin n)
      (d := rn) (by omega : 1 ≤ rn) (X := X) (c := 2) (t := s)
      (by norm_num) hs (fun σ σ' h1 h2 hadj ↦ maxColorableCard_two_lipschitz h1 h2 hadj)
    simpa only [Fintype.card_fin, show (2 : ℝ) * (n : ℝ) * (rn : ℝ) * 2 ^ 2 =
      8 * (n : ℝ) * (rn : ℝ) by ring] using h
  have ht_nn : 0 ≤ t := by positivity
  have hmean_gt : (n' : ℝ) - t < ∫ τ, X τ ∂μ := by
    by_contra hle
    push Not at hle
    have hsub : {σ : Equiv.Perm H | (n' : ℝ) ≤ X σ} ⊆
        {σ : Equiv.Perm H | t ≤ |X σ - ∫ τ, X τ ∂μ|} := by
      intro σ hσ
      change t ≤ |X σ - ∫ τ, X τ ∂μ|
      have : t ≤ X σ - ∫ τ, X τ ∂μ := by linarith only [hle, show (n' : ℝ) ≤ X σ from hσ]
      exact this.trans (le_abs_self _)
    have h1 : μ.real {σ : Equiv.Perm H | (n' : ℝ) ≤ X σ} ≤
        2 * Real.exp (-t ^ 2 / (8 * (n : ℝ) * (rn : ℝ))) :=
      (measureReal_mono hsub (measure_ne_top μ _)).trans (hconc t ht_nn)
    linarith only [hX_lb, h1, htwo_exp_lt]
  have hX_low_prob :
      μ.real {σ : Equiv.Perm H | X σ ≤ (n' : ℝ) - 2 * t} ≤
        2 * Real.exp (-t ^ 2 / (8 * (n : ℝ) * (rn : ℝ))) := by
    have hsub : {σ : Equiv.Perm H | X σ ≤ (n' : ℝ) - 2 * t} ⊆
        {σ : Equiv.Perm H | t ≤ |X σ - ∫ τ, X τ ∂μ|} := by
      intro σ hσ
      change t ≤ |X σ - ∫ τ, X τ ∂μ|
      have : t ≤ -(X σ - ∫ τ, X τ ∂μ) := by
        linarith only [hmean_gt, show X σ ≤ (n' : ℝ) - 2 * t from hσ]
      exact this.trans (neg_le_abs _)
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans (hconc t ht_nn)
  have hq_add_2r' : ((q₀ + 2 * r' : ℕ) : ℝ) ≤
      (1 + δ) * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) := by
    have hr'_ub : (r' : ℝ) ≤ δ₁ * (rn : ℝ) / (8 * Real.log (rn : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2_le : 2 ≤ δ₁ * (rn : ℝ) / (2 * Real.log (rn : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hl1r, hlogr_pos]
    push_cast
    have hsum : (1 + 3 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) +
        2 * (δ₁ * (rn : ℝ) / (8 * Real.log (rn : ℝ)) + 1) ≤
        (1 + 5 * δ₁) * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) := by
      have hhalf : (δ₁ / 2) * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) ≤
          δ₁ * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ₁_pos]) (by positivity)
      linarith only [h2_le, hhalf,
        show 2 * (δ₁ * (rn : ℝ) / (8 * Real.log (rn : ℝ))) =
          (δ₁ / 2) * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) by ring,
        show (1 + 3 * δ₁) * (rn : ℝ) / (2 * Real.log (rn : ℝ)) =
          (1 + 3 * δ₁) * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) by ring,
        show (1 + 5 * δ₁) * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) =
          (1 + 3 * δ₁) * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) +
          δ₁ * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) +
          δ₁ * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) by ring,
        show δ₁ * (rn : ℝ) / (2 * Real.log (rn : ℝ)) =
          δ₁ * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) by ring]
    have h58 : (1 + 5 * δ₁) * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) ≤
        (1 + δ) * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) :=
      mul_le_mul_of_nonneg_right (by linarith only [hδ₁_pos, h8δ₁_le]) (by positivity)
    linarith only [hq₀_le, hr'_ub, hsum, h58]
  have hbad_sub :
      {σ : Equiv.Perm H | _root_.SimpleGraph.IsSimplePairing σ ∧
        (1 + δ) * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) <
          ((_root_.SimpleGraph.pairingToSimpleGraph σ).chromaticNumber.toNat : ℝ)} ⊆
      {σ : Equiv.Perm H | X σ ≤ (n' : ℝ) - 2 * t} ∪
      {σ : Equiv.Perm H | ∃ U : Finset (Fin n), #U ≤ s_max ∧
        ¬ ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
          (U : Set (Fin n))).Colorable (2 * r')} := by
    rintro σ ⟨_, hχ⟩
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hX_gt, hdeg_ok⟩
    simp only [Set.mem_ofPred_eq, not_le, not_exists, not_and, not_not] at hX_gt hdeg_ok
    obtain ⟨U, hUcol, hUcard⟩ :=
      exists_colorable_card_eq_maxColorableCard (q₀ := q₀)
        (_root_.SimpleGraph.pairingToSimpleGraph σ)
    have hUc_le : #Uᶜ ≤ s_max := by
      have hUc_eq : #Uᶜ = n - #U := by rw [Finset.card_compl, Fintype.card_fin]
      have hU_le_n : #U ≤ n := (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
      have hUc_R : (#Uᶜ : ℝ) ≤ (s_max : ℝ) := by
        rw [hUc_eq, Nat.cast_sub hU_le_n]
        have h1 : (n' : ℝ) - 2 * t < (#U : ℝ) := by simpa [X, hUcard] using hX_gt
        have h2 : (n : ℝ) - (n' : ℝ) = ((n - n' : ℕ) : ℝ) := (Nat.cast_sub hn'_le).symm
        dsimp only [t] at h1
        linarith
      exact_mod_cast hUc_R
    have hUc_col := hdeg_ok Uᶜ hUc_le
    have hGcol := colorable_add_of_induce_compl hUcol hUc_col
    have hχ_le : (_root_.SimpleGraph.pairingToSimpleGraph σ).chromaticNumber.toNat ≤
        q₀ + 2 * r' := ENat.toNat_le_of_le_natCast hGcol.chromaticNumber_le
    have hχ_R : ((_root_.SimpleGraph.pairingToSimpleGraph σ).chromaticNumber.toNat : ℝ) ≤
        ((q₀ + 2 * r' : ℕ) : ℝ) := by exact_mod_cast hχ_le
    linarith
  have htrans := uniformPrescribedDegreeMeasure_real_le_mul_exp_of_const hev_nr hL
    {G : _root_.SimpleGraph (Fin n) |
      (1 + δ) * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) < (G.chromaticNumber.toNat : ℝ)}
  have hunion_bad :
      μ.real {σ : Equiv.Perm H | _root_.SimpleGraph.IsSimplePairing σ ∧
        (1 + δ) * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) <
          ((_root_.SimpleGraph.pairingToSimpleGraph σ).chromaticNumber.toNat : ℝ)} ≤
      μ.real {σ : Equiv.Perm H | X σ ≤ (n' : ℝ) - 2 * t} +
      μ.real {σ : Equiv.Perm H | ∃ U : Finset (Fin n), #U ≤ s_max ∧
        ¬ ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
          (U : Set (Fin n))).Colorable (2 * r')} :=
    (measureReal_mono hbad_sub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  calc (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ rn)).real
          {G : _root_.SimpleGraph (Fin n) |
            (1 + δ) * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) <
              (G.chromaticNumber.toNat : ℝ)}
      ≤ Real.exp ((rn : ℝ) ^ 2 / 4) *
          μ.real {σ : Equiv.Perm H | _root_.SimpleGraph.IsSimplePairing σ ∧
            (1 + δ) * ((rn : ℝ) / (2 * Real.log (rn : ℝ))) <
              ((_root_.SimpleGraph.pairingToSimpleGraph σ).chromaticNumber.toNat : ℝ)} :=
        htrans
    _ ≤ Real.exp ((rn : ℝ) ^ 2 / 4) *
          (μ.real {σ : Equiv.Perm H | X σ ≤ (n' : ℝ) - 2 * t} +
           μ.real {σ : Equiv.Perm H | ∃ U : Finset (Fin n), #U ≤ s_max ∧
             ¬ ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
               (U : Set (Fin n))).Colorable (2 * r')}) :=
        mul_le_mul_of_nonneg_left hunion_bad (Real.exp_pos _).le
    _ = Real.exp ((rn : ℝ) ^ 2 / 4) *
          μ.real {σ : Equiv.Perm H | X σ ≤ (n' : ℝ) - 2 * t} +
        Real.exp ((rn : ℝ) ^ 2 / 4) *
          μ.real {σ : Equiv.Perm H | ∃ U : Finset (Fin n), #U ≤ s_max ∧
            ¬ ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
              (U : Set (Fin n))).Colorable (2 * r')} := mul_add _ _ _
    _ ≤ Real.exp ((rn : ℝ) ^ 2 / 4) *
          (2 * Real.exp (-t ^ 2 / (8 * (n : ℝ) * (rn : ℝ)))) +
        Real.exp ((rn : ℝ) ^ 2 / 4) *
          μ.real {σ : Equiv.Perm H | ∃ U : Finset (Fin n), #U ≤ s_max ∧
            ¬ ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
              (U : Set (Fin n))).Colorable (2 * r')} :=
        add_le_add (mul_le_mul_of_nonneg_left hX_low_prob (Real.exp_pos _).le) le_rfl
    _ ≤ 2 * Real.exp (-(n : ℝ) ^ (1 / 4 : ℝ)) +
        Real.exp ((rn : ℝ) ^ 2 / 4) *
          μ.real {σ : Equiv.Perm H | ∃ U : Finset (Fin n), #U ≤ s_max ∧
            ¬ ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
              (U : Set (Fin n))).Colorable (2 * r')} :=
        add_le_add hconc_tail le_rfl

/-- **Asymptotic chromatic number upper bound**: for any `C > 0`, degree sequence
`r : ℕ → ℕ` with `Even (r n * n)` eventually, `r n → ∞`, and `r n ≤ C * log n` eventually,
and every `δ > 0`, `P_{unif,r(n)}(χ(G) ≤ (1 + δ) * (r n / (2 * log (r n)))) → 1`. -/
theorem tendsto_uniformPrescribedDegreeMeasure_chromaticNumber_le
    {C : ℝ} (hC : 0 < C) (r : ℕ → ℕ)
    (heven : ∀ᶠ n in Filter.atTop, Even (r n * n))
    (hr_inf : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hr_log : ∀ᶠ n in Filter.atTop, (r n : ℝ) ≤ C * Real.log (n : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n ↦
        (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)).real
          {G : _root_.SimpleGraph (Fin n) |
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + δ) * ((r n : ℝ) / (2 * Real.log (r n : ℝ)))})
      Filter.atTop (nhds 1) := by
  set δ₁ : ℝ := min (δ / 8) (1 / 8)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by norm_num)
  have hδ₁_le_eighth : δ₁ ≤ 1 / 8 := min_le_right _ _
  have h8δ₁_le : 8 * δ₁ ≤ δ := by linarith [min_le_left (δ / 8) (1 / 8)]
  let instMS : ∀ n, MeasurableSpace
      (Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r n))) := fun _ ↦ ⊤
  let instMSC : ∀ n, @MeasurableSingletonClass
      (Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r n))) (instMS n) :=
    fun _ ↦ ⟨fun _ ↦ trivial⟩
  have hdeg0 := @tendsto_configPairingMeasure_small_subgraph_not_colorable
    C hC r heven hr_inf hr_log δ₁ hδ₁_pos (by linarith) instMS instMSC
  have hlog3 := eventually_log_pow_le_rpow (k := 3) (by omega) (p := 1)
    (c := (10000 * C ^ 3)⁻¹) zero_lt_one (by positivity)
  have hlog8 := eventually_log_pow_le_rpow (k := 8) (by omega) (p := 1)
    (c := δ₁ ^ 2 / (2 ^ 29 * (C ^ 5 + 1))) zero_lt_one (by positivity)
  have hlog5 := eventually_log_pow_le_rpow (k := 5) (by omega) (p := 1 / 2)
    (c := δ₁ ^ 2 / (2 ^ 26 * (C ^ 3 + 1))) (by norm_num) (by positivity)
  have hlog2_r : ∀ᶠ n in Filter.atTop,
      (Real.log (r n : ℝ)) ^ 2 ≤ (δ₁ / 32) * (r n : ℝ) := by
    have hlo := eventually_log_pow_le_rpow (k := 2) (by omega) (p := 1)
      (c := δ₁ / 32) zero_lt_one (by positivity)
    filter_upwards [hr_inf.eventually hlo] with n hn; simpa using hn
  have hlog1_r : ∀ᶠ n in Filter.atTop,
      Real.log (r n : ℝ) ≤ (δ₁ / 64) * (r n : ℝ) := by
    have hlo := eventually_log_pow_le_rpow (k := 1) (by omega) (p := 1)
      (c := δ₁ / 64) zero_lt_one (by positivity)
    filter_upwards [hr_inf.eventually hlo] with n hn; simpa using hn
  have hlog_log_r : ∀ᶠ n in Filter.atTop,
      Real.log (2 * Real.log (r n : ℝ)) ≤ (δ₁ / 4) * Real.log (r n : ℝ) := by
    have hlo := (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).bound
      (show (0 : ℝ) < δ₁ / 8 by positivity)
    have htend : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.log (r n : ℝ))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop zero_lt_two
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hr_inf))
    filter_upwards [htend.eventually hlo, htend.eventually (Filter.eventually_ge_atTop 2)] with
      n hn1 hn2
    have hpos : 0 < 2 * Real.log (r n : ℝ) := by linarith
    have hll_nn : 0 ≤ Real.log (2 * Real.log (r n : ℝ)) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hll_nn, Real.rpow_one, Real.norm_of_nonneg hpos.le] at hn1
    linarith
  have hr_large : ∀ᶠ n in Filter.atTop,
      max 100 (Nat.ceil (Real.exp (16 / δ₁))) ≤ r n :=
    hr_inf.eventually_ge_atTop _
  have hfail_bound : ∀ᶠ n in Filter.atTop,
      (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)).real
        {G : _root_.SimpleGraph (Fin n) |
          (1 + δ) * ((r n : ℝ) / (2 * Real.log (r n : ℝ))) <
            (G.chromaticNumber.toNat : ℝ)} ≤
      2 * Real.exp (-(n : ℝ) ^ (1 / 4 : ℝ)) +
        Real.exp ((r n : ℝ) ^ 2 / 4) *
          (@_root_.SimpleGraph.configPairingMeasure (Fin n) _ _ (fun _ : Fin n ↦ r n)
            (instMS n)).real
            {σ | ∃ U : Finset (Fin n),
              #U ≤ Nat.floor (δ₁ * (n : ℝ) / (128 * Real.log (r n : ℝ))) ∧
              ¬ ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
                (U : Set (Fin n))).Colorable
                (2 * Nat.ceil (δ₁ * (r n : ℝ) / (8 * Real.log (r n : ℝ))))} := by
    filter_upwards [heven, hr_log, hlog3, hlog8, hlog5, hlog2_r, hlog1_r, hlog_log_r,
      hr_large, Filter.eventually_ge_atTop 1000] with
      n hev_n hrl hl3 hl8 hl5 hl2r hl1r hllr hrlarge hn1000
    exact @chromatic_upper_pointwise_bound n (r n) C δ δ₁ (instMS n) (instMSC n)
      hC hδ₁_pos hδ₁_le_eighth h8δ₁_le hev_n hn1000 hrlarge hrl hl3 hl8 hl5 hl2r hl1r hllr
  have hexp0 : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(n : ℝ) ^ (1 / 4 : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) ^ (1 / 4 : ℝ)))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp <|
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    simpa using h1.const_mul 2
  have hfail : Filter.Tendsto
      (fun n ↦
        (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)).real
          {G : _root_.SimpleGraph (Fin n) |
            (1 + δ) * ((r n : ℝ) / (2 * Real.log (r n : ℝ))) <
              (G.chromaticNumber.toNat : ℝ)})
      Filter.atTop (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hfail_bound
      (by simpa using hexp0.add hdeg0)
  have hprob_inst : ∀ᶠ n in Filter.atTop,
      IsProbabilityMeasure
        (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)) := by
    filter_upwards [heven, hr_log, hlog3, hr_inf.eventually_ge_atTop 1,
      Filter.eventually_ge_atTop 2] with n hev_n hrl hl3 hr1 hn2
    have hL : 10000 * (r n) ^ 3 ≤ n := sparse_deg_cube_le hC (by omega) hrl hl3
    let H := _root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r n)
    let _ : MeasurableSpace (Equiv.Perm H) := instMS n
    have : MeasurableSingletonClass (Equiv.Perm H) := instMSC n
    have hsimp := _root_.SimpleGraph.configPairingMeasure_real_isSimplePairing_const_ge (Fin n)
      (by simpa [mul_comm] using hev_n) (by simpa using hL)
    have hpos : 0 < (_root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r n)).real
        {σ | _root_.SimpleGraph.IsSimplePairing σ} :=
      lt_of_lt_of_le (Real.exp_pos _) hsimp
    have hne_simp : {σ : Equiv.Perm H | _root_.SimpleGraph.IsSimplePairing σ}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, measureReal_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨σ, hσ⟩ := hne_simp
    exact _root_.SimpleGraph.isProbabilityMeasure_uniformPrescribedDegreeMeasure
      ⟨_root_.SimpleGraph.pairingToSimpleGraph σ,
        hσ.pairingToSimpleGraph_mem_prescribedDegreeSet⟩
  have h1sub : Filter.Tendsto
      (fun n ↦ 1 -
        (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)).real
          {G : _root_.SimpleGraph (Fin n) |
            (1 + δ) * ((r n : ℝ) / (2 * Real.log (r n : ℝ))) <
              (G.chromaticNumber.toNat : ℝ)})
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hfail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1sub tendsto_const_nhds ?_ ?_
  · filter_upwards [hprob_inst] with n hprob
    set μ := _root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)
    have : IsProbabilityMeasure μ := hprob
    set B : Set (_root_.SimpleGraph (Fin n)) := {G |
      (1 + δ) * ((r n : ℝ) / (2 * Real.log (r n : ℝ))) < (G.chromaticNumber.toNat : ℝ)}
    set A : Set (_root_.SimpleGraph (Fin n)) := {G |
      (G.chromaticNumber.toNat : ℝ) ≤ (1 + δ) * ((r n : ℝ) / (2 * Real.log (r n : ℝ)))}
    have hcompl_eq : Bᶜ = A := by ext G; simp [A, B]
    have hdisj : Disjoint B Bᶜ := disjoint_compl_right
    have hunion_eq : μ.real B + μ.real Bᶜ = 1 := by
      rw [← measureReal_union hdisj (Set.toFinite _).measurableSet, Set.union_compl_self,
        probReal_univ]
    rw [hcompl_eq] at hunion_eq
    linarith
  · filter_upwards [hprob_inst] with n hprob
    have : IsProbabilityMeasure
        (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)) := hprob
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

end ChromaticUpper

/-! ### 3. Final assembly of the Frieze--Łuczak--CFRR theorem -/

section FinalAssembly

/-- Every finite simple graph `G` on `Fin n` satisfies
`n ≤ G.chromaticNumber.toNat * G.indepNum`. -/
private lemma card_le_chromaticNumber_toNat_mul_indepNum {n : ℕ}
    (G : _root_.SimpleGraph (Fin n)) :
    n ≤ G.chromaticNumber.toNat * G.indepNum := by
  classical
  set q : ℕ := G.chromaticNumber.toNat
  have hle_n : G.chromaticNumber ≤ (n : ℕ∞) := by
    have hcol : G.Colorable n := by
      simpa [Fintype.card_fin] using G.colorable_of_fintype
    exact hcol.chromaticNumber_le
  have hne_top : G.chromaticNumber ≠ ⊤ := (lt_of_le_of_lt hle_n (ENat.natCast_lt_top n)).ne
  have hq_eq : (q : ℕ∞) = G.chromaticNumber := ENat.natCast_toNat hne_top
  have hcol_q : G.Colorable q := _root_.SimpleGraph.chromaticNumber_le_iff_colorable.mp hq_eq.ge
  obtain ⟨C⟩ := hcol_q
  have hpart : n = ∑ i : Fin q, #(Finset.univ.filter fun v : Fin n ↦ C v = i) := by
    have := Finset.card_eq_sum_card_fiberwise (f := C) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hfiber_le :
      ∀ i : Fin q, #(Finset.univ.filter fun v : Fin n ↦ C v = i) ≤ G.indepNum := by
    intro i
    have hind : G.IsIndepSet ((Finset.univ.filter fun v : Fin n ↦ C v = i : Finset (Fin n)) :
        Set (Fin n)) := by
      intro u hu v hv _ hadj
      have hu' : C u = i := (Finset.mem_filter.mp hu).2
      have hv' : C v = i := (Finset.mem_filter.mp hv).2
      exact C.valid hadj (hu'.trans hv'.symm)
    exact hind.card_le_indepNum
  calc n = ∑ i : Fin q, #(Finset.univ.filter fun v : Fin n ↦ C v = i) := hpart
    _ ≤ ∑ _i : Fin q, G.indepNum := Finset.sum_le_sum fun i _ ↦ hfiber_le i
    _ = q * G.indepNum := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Complete proof of the Frieze--Łuczak (1992) and Cooper--Frieze--Reed--Riordan (2002)
asymptotic chromatic and independence number theorem** under standard Lean axioms. -/
theorem friezeLuczak_cfrr_regular_chromaticNumber_aux :
    ∀ {C : ℝ}, 0 < C →
    ∀ (r : ℕ → ℕ),
      (∀ᶠ n in Filter.atTop, Even (r n * n)) →
      Filter.Tendsto r Filter.atTop Filter.atTop →
      (∀ᶠ n in Filter.atTop, (r n : ℝ) ≤ C * Real.log (n : ℝ)) →
      ∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun n ↦
          (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)).real
            {G : _root_.SimpleGraph (Fin n) |
              (1 - ε) * ((n : ℝ) * (-Real.log (1 - (r n : ℝ) / (n : ℝ))) /
                (2 * Real.log (r n : ℝ))) ≤ (G.chromaticNumber.toNat : ℝ) ∧
              (G.chromaticNumber.toNat : ℝ) ≤
                (1 + ε) * ((n : ℝ) * (-Real.log (1 - (r n : ℝ) / (n : ℝ))) /
                (2 * Real.log (r n : ℝ))) ∧
              (1 - ε) * (2 * Real.log (r n : ℝ) /
                (-Real.log (1 - (r n : ℝ) / (n : ℝ)))) ≤ (G.indepNum : ℝ) ∧
              (G.indepNum : ℝ) ≤
                (1 + ε) * (2 * Real.log (r n : ℝ) /
                (-Real.log (1 - (r n : ℝ) / (n : ℝ))))})
        Filter.atTop (nhds 1) := by
  intro C hC r heven hr_inf hr_log ε hε
  set δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  have h4δ_le : 4 * δ ≤ ε := by linarith [min_le_left (ε / 4) (1 / 4)]
  have hα_up := tendsto_uniformPrescribedDegreeMeasure_indepNum_le hC r heven hr_inf hr_log hδ_pos
  have hχ_up :=
    tendsto_uniformPrescribedDegreeMeasure_chromaticNumber_le hC r heven hr_inf hr_log hδ_pos
  have hlog3 := eventually_log_pow_le_rpow (k := 3) (by omega) (p := 1)
    (c := (10000 * C ^ 3)⁻¹) zero_lt_one (by positivity)
  have hlog1 := eventually_log_pow_le_rpow (k := 1) (by omega) (p := 1)
    (c := δ / C) zero_lt_one (by positivity)
  have hprob_inst : ∀ᶠ n in Filter.atTop,
      IsProbabilityMeasure
        (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)) := by
    filter_upwards [heven, hr_log, hlog3, hr_inf.eventually_ge_atTop 1,
      Filter.eventually_ge_atTop 2] with n hev_n hrl hl3 hr1 hn2
    have hL : 10000 * (r n) ^ 3 ≤ n := sparse_deg_cube_le hC (by omega) hrl hl3
    let H := _root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r n)
    let _ : MeasurableSpace (Equiv.Perm H) := ⊤
    have : MeasurableSingletonClass (Equiv.Perm H) := ⟨fun _ ↦ trivial⟩
    have hsimp := _root_.SimpleGraph.configPairingMeasure_real_isSimplePairing_const_ge (Fin n)
      (by simpa [mul_comm] using hev_n) (by simpa using hL)
    have hpos : 0 < (_root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r n)).real
        {σ | _root_.SimpleGraph.IsSimplePairing σ} :=
      lt_of_lt_of_le (Real.exp_pos _) hsimp
    have hne_simp : {σ : Equiv.Perm H | _root_.SimpleGraph.IsSimplePairing σ}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, measureReal_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨σ, hσ⟩ := hne_simp
    exact _root_.SimpleGraph.isProbabilityMeasure_uniformPrescribedDegreeMeasure
      ⟨_root_.SimpleGraph.pairingToSimpleGraph σ,
        hσ.pairingToSimpleGraph_mem_prescribedDegreeSet⟩
  have hsum_tend : Filter.Tendsto
      (fun n ↦
        (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)).real
          {G : _root_.SimpleGraph (Fin n) |
            (G.indepNum : ℝ) ≤
              (1 + δ) * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ))} +
        (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)).real
          {G : _root_.SimpleGraph (Fin n) |
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + δ) * ((r n : ℝ) / (2 * Real.log (r n : ℝ)))} - 1)
      Filter.atTop (nhds 1) := by
    have h1 := (hα_up.add hχ_up).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [add_sub_cancel_right] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [hprob_inst, hr_log, hlog1, hr_inf.eventually_ge_atTop 4,
      Filter.eventually_ge_atTop 4] with n hprob hrl hl1 hr4 hn4
    set μ := _root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)
    have : IsProbabilityMeasure μ := hprob
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hr_pos : (0 : ℝ) < (r n : ℝ) := by exact_mod_cast (by omega : 0 < r n)
    have hlogr_pos : 0 < Real.log (r n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < r n))
    have hx_le : (r n : ℝ) / (n : ℝ) ≤ δ := by
      rw [div_le_iff₀ hn_pos]
      calc (r n : ℝ) ≤ C * Real.log (n : ℝ) := hrl
        _ = C * (Real.log (n : ℝ)) ^ 1 := by rw [pow_one]
        _ ≤ C * ((δ / C) * (n : ℝ) ^ (1 : ℝ)) := by gcongr
        _ = δ * (n : ℝ) := by rw [Real.rpow_one]; field_simp [hC.ne']
    set x : ℝ := (r n : ℝ) / (n : ℝ)
    have hx_pos : 0 < x := div_pos hr_pos hn_pos
    have h1mx_pos : 0 < 1 - x := by linarith
    have hlog_lo : x ≤ -Real.log (1 - x) := by
      have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have h2 := Real.log_le_log h1mx_pos h1
      rw [Real.log_exp] at h2
      linarith
    have hlog_hi : -Real.log (1 - x) ≤ (1 + 2 * δ) * x := by
      have h1 : -Real.log (1 - x) = Real.log ((1 - x)⁻¹) := (Real.log_inv (1 - x)).symm
      have h2 : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx_pos)
      have h3 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1mx_pos.ne']; ring
      have h4 : x / (1 - x) ≤ (1 + 2 * δ) * x := by
        rw [div_le_iff₀ h1mx_pos]
        have : 1 ≤ (1 + 2 * δ) * (1 - x) := by nlinarith
        nlinarith
      linarith
    have hlog_pos : 0 < -Real.log (1 - x) := lt_of_lt_of_le hx_pos hlog_lo
    have hnx_lo : (r n : ℝ) ≤ (n : ℝ) * (-Real.log (1 - x)) := by
      have := mul_le_mul_of_nonneg_left hlog_lo hn_pos.le
      rwa [show (n : ℝ) * x = (r n : ℝ) by dsimp only [x]; field_simp [hn_pos.ne']] at this
    have hnx_hi : (n : ℝ) * (-Real.log (1 - x)) ≤ (1 + 2 * δ) * (r n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_hi hn_pos.le
      rwa [show (n : ℝ) * ((1 + 2 * δ) * x) = (1 + 2 * δ) * (r n : ℝ) by
        dsimp only [x]; field_simp [hn_pos.ne']] at this
    set A_α : Set (_root_.SimpleGraph (Fin n)) := {G |
      (G.indepNum : ℝ) ≤ (1 + δ) * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ))}
    set A_χ : Set (_root_.SimpleGraph (Fin n)) := {G |
      (G.chromaticNumber.toNat : ℝ) ≤ (1 + δ) * ((r n : ℝ) / (2 * Real.log (r n : ℝ)))}
    set T : Set (_root_.SimpleGraph (Fin n)) := {G |
      (1 - ε) * ((n : ℝ) * (-Real.log (1 - x)) / (2 * Real.log (r n : ℝ))) ≤
        (G.chromaticNumber.toNat : ℝ) ∧
      (G.chromaticNumber.toNat : ℝ) ≤
        (1 + ε) * ((n : ℝ) * (-Real.log (1 - x)) / (2 * Real.log (r n : ℝ))) ∧
      (1 - ε) * (2 * Real.log (r n : ℝ) / (-Real.log (1 - x))) ≤ (G.indepNum : ℝ) ∧
      (G.indepNum : ℝ) ≤ (1 + ε) * (2 * Real.log (r n : ℝ) / (-Real.log (1 - x)))}
    have hinter_sub : A_α ∩ A_χ ⊆ T := by
      rintro G ⟨hα, hχ⟩
      have hprod : (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * (G.indepNum : ℝ) := by
        exact_mod_cast card_le_chromaticNumber_toNat_mul_indepNum G
      have hα_pos : (0 : ℝ) < (G.indepNum : ℝ) := by
        by_contra h0
        have h0' : (G.indepNum : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
        rw [h0', mul_zero] at hprod; linarith
      have hχ_pos : (0 : ℝ) < (G.chromaticNumber.toNat : ℝ) := by
        by_contra h0
        have h0' : (G.chromaticNumber.toNat : ℝ) = 0 :=
          le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
        rw [h0', zero_mul] at hprod; linarith
      have hprod_4δ : (1 + δ) * (1 + 2 * δ) ≤ 1 + 4 * δ := by nlinarith
      have hprod_1ε : (1 - ε) * ((1 + δ) * (1 + 2 * δ)) ≤ 1 := by
        have hpos_p : 0 ≤ (1 + δ) * (1 + 2 * δ) := by positivity
        nlinarith
      have hprod_1pε : (1 + δ) * (1 + 2 * δ) ≤ 1 + ε := by linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hχ_lb1 : (1 + δ)⁻¹ * ((r n : ℝ) / (2 * Real.log (r n : ℝ))) ≤
            (G.chromaticNumber.toNat : ℝ) := by
          have h1 :
              (n : ℝ) / ((1 + δ) * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ))) ≤
                (G.chromaticNumber.toNat : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            exact hprod.trans (mul_le_mul_of_nonneg_left hα hχ_pos.le)
          refine le_trans (le_of_eq ?_) h1
          field_simp [hn_pos.ne', hr_pos.ne', hlogr_pos.ne',
            (by linarith : (0 : ℝ) < 1 + δ).ne']
        calc (1 - ε) * ((n : ℝ) * (-Real.log (1 - x)) / (2 * Real.log (r n : ℝ)))
            ≤ (1 + δ)⁻¹ * ((r n : ℝ) / (2 * Real.log (r n : ℝ))) := by
              by_cases h1ε : 1 - ε ≤ 0
              · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h1ε (by positivity))
                  (by positivity)
              · push Not at h1ε
                calc (1 - ε) * ((n : ℝ) * (-Real.log (1 - x)) / (2 * Real.log (r n : ℝ)))
                    ≤ (1 - ε) * ((1 + 2 * δ) * (r n : ℝ) / (2 * Real.log (r n : ℝ))) := by
                      gcongr
                  _ = ((1 - ε) * (1 + 2 * δ)) *
                        ((r n : ℝ) / (2 * Real.log (r n : ℝ))) := by ring
                  _ ≤ (1 + δ)⁻¹ * ((r n : ℝ) / (2 * Real.log (r n : ℝ))) := by
                      apply mul_le_mul_of_nonneg_right _ (by positivity)
                      rw [← one_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + δ)]
                      linarith [show ((1 - ε) * (1 + 2 * δ)) * (1 + δ) =
                        (1 - ε) * ((1 + δ) * (1 + 2 * δ)) by ring]
          _ ≤ (G.chromaticNumber.toNat : ℝ) := hχ_lb1
      · calc (G.chromaticNumber.toNat : ℝ)
            ≤ (1 + δ) * ((r n : ℝ) / (2 * Real.log (r n : ℝ))) := hχ
          _ ≤ (1 + ε) * ((n : ℝ) * (-Real.log (1 - x)) / (2 * Real.log (r n : ℝ))) := by
              gcongr; linarith
      · have hα_lb1 : (1 + δ)⁻¹ * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) ≤
            (G.indepNum : ℝ) := by
          have h1 : (n : ℝ) / ((1 + δ) * ((r n : ℝ) / (2 * Real.log (r n : ℝ)))) ≤
              (G.indepNum : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            rw [mul_comm]
            exact hprod.trans (mul_le_mul_of_nonneg_right hχ hα_pos.le)
          refine le_trans (le_of_eq ?_) h1
          field_simp [hn_pos.ne', hr_pos.ne', hlogr_pos.ne',
            (by linarith : (0 : ℝ) < 1 + δ).ne']
        have hdiv_le : 2 * Real.log (r n : ℝ) / (-Real.log (1 - x)) ≤
            2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ) := by
          rw [div_le_div_iff₀ hlog_pos hr_pos]
          have := mul_le_mul_of_nonneg_left hnx_lo
            (by positivity : (0 : ℝ) ≤ 2 * Real.log (r n : ℝ))
          linarith
        calc (1 - ε) * (2 * Real.log (r n : ℝ) / (-Real.log (1 - x)))
            ≤ (1 + δ)⁻¹ * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) := by
              by_cases h1ε : 1 - ε ≤ 0
              · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h1ε (by positivity))
                  (by positivity)
              · push Not at h1ε
                have hle_inv : 1 - ε ≤ (1 + δ)⁻¹ := by
                  rw [← one_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + δ)]; nlinarith
                exact mul_le_mul hle_inv hdiv_le (by positivity) (by positivity)
          _ ≤ (G.indepNum : ℝ) := hα_lb1
      · have hdiv_ub : 2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ) ≤
            (1 + 2 * δ) * (2 * Real.log (r n : ℝ) / (-Real.log (1 - x))) := by
          rw [show (1 + 2 * δ) * (2 * Real.log (r n : ℝ) / (-Real.log (1 - x))) =
            (1 + 2 * δ) * (2 * Real.log (r n : ℝ)) / (-Real.log (1 - x)) by ring,
            div_le_div_iff₀ hr_pos hlog_pos]
          have := mul_le_mul_of_nonneg_left hnx_hi
            (by positivity : (0 : ℝ) ≤ 2 * Real.log (r n : ℝ))
          linarith
        calc (G.indepNum : ℝ)
            ≤ (1 + δ) * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) := hα
          _ ≤ (1 + δ) * ((1 + 2 * δ) * (2 * Real.log (r n : ℝ) / (-Real.log (1 - x)))) :=
              mul_le_mul_of_nonneg_left hdiv_ub (by positivity)
          _ = ((1 + δ) * (1 + 2 * δ)) *
                (2 * Real.log (r n : ℝ) / (-Real.log (1 - x))) := by ring
          _ ≤ (1 + ε) * (2 * Real.log (r n : ℝ) / (-Real.log (1 - x))) :=
              mul_le_mul_of_nonneg_right hprod_1pε (by positivity)
    have hadd_inter : μ.real A_α + μ.real A_χ - 1 ≤ μ.real (A_α ∩ A_χ) := by
      have hunion_eq := measureReal_union_add_inter (μ := μ) (s := A_α)
        (Set.toFinite A_χ).measurableSet
      have hunion_le : μ.real (A_α ∪ A_χ) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      linarith
    exact hadd_inter.trans (measureReal_mono hinter_sub)
  · filter_upwards [hprob_inst] with n hprob
    have : IsProbabilityMeasure
        (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)) := hprob
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

end FinalAssembly

end PaperLib.SimpleGraph
