/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.CoulsonIntegral
public import PaperLib.Combinatorics.MatchingEnumeration.DegreeBound
public import PaperLib.Combinatorics.MatchingEnumeration.HeilmannLieb

/-!
# Matching Energy and the Matching Quasi-Order

This module defines the **matching energy**
$$ME(G) = \frac{2}{\pi} \int_0^\infty \frac{1}{x^2} \log\Bigl(\sum_{t=0}^{\lfloor |V|/2 \rfloor}
m_t(G) x^{2t}\Bigr)\,dx$$
of a finite simple graph `G` (`SimpleGraph.matchingEnergy`), proves its Coulson integral
integrability (`SimpleGraph.integrableOn_matchingEnergy`) and equivalence with the sum of
absolute values of the roots of the matching polynomial
(`SimpleGraph.matchingEnergy_eq_sum_abs_roots`), and develops the coefficientwise **matching
quasi-order** (`SimpleGraph.MatchingLe`, `SimpleGraph.MatchingLt`) together with monotonicity and
strict monotonicity into `SimpleGraph.matchingEnergy` and `SimpleGraph.hosoyaIndex`.

## Main declarations

* `SimpleGraph.matchingEnergy`, `SimpleGraph.matchingEnergy_def`,
  `SimpleGraph.integrableOn_matchingEnergy`, `SimpleGraph.matchingEnergy_eq_sum_abs_roots`,
  `SimpleGraph.matchingEnergy_nonneg`, `SimpleGraph.matchingEnergy_bot`,
  `SimpleGraph.Iso.matchingEnergy_eq`:
  Coulson integral definition, integrability, root-sum identity, nonnegativity, edgeless
  vanishing, and isomorphism invariance of matching energy.
* `SimpleGraph.MatchingLe`, `SimpleGraph.matchingLe_def`, `SimpleGraph.matchingLe_iff`,
  `SimpleGraph.matchingLe_iff_forall_le_half`, `SimpleGraph.MatchingLt`,
  `SimpleGraph.matchingLt_def`, `SimpleGraph.matchingLt_iff`:
  coefficientwise matching quasi-order and strict matching quasi-order.
* `SimpleGraph.MatchingLe.refl`, `SimpleGraph.MatchingLe.trans`,
  `SimpleGraph.MatchingLe.trans_matchingLt`, `SimpleGraph.MatchingLt.trans_matchingLe`,
  `SimpleGraph.MatchingLt.trans`, `SimpleGraph.Iso.matchingLe`, `SimpleGraph.MatchingLe.of_le`,
  `SimpleGraph.matchingLt_of_lt`, `SimpleGraph.matchingLt_deleteEdges_singleton`:
  preorder structure, isomorphism invariance, and subgraph/edge-deletion monotonicity.
* `SimpleGraph.MatchingLe.matchingEnergy_le`, `SimpleGraph.MatchingLt.matchingEnergy_lt`,
  `SimpleGraph.MatchingLe.hosoyaIndex_le`, `SimpleGraph.MatchingLt.hosoyaIndex_lt`,
  `SimpleGraph.matchingEnergy_lt_of_lt`, `SimpleGraph.matchingEnergy_deleteEdges_singleton_lt`,
  `SimpleGraph.hosoyaIndex_lt_of_lt`, `SimpleGraph.hosoyaIndex_deleteEdges_singleton_lt`:
  monotonicity and strict monotonicity of `matchingEnergy` and `hosoyaIndex`.
* `SimpleGraph.matchingEnergy_bot_fin_two`, `SimpleGraph.matchingEnergy_top_fin_two`,
  `SimpleGraph.matchingLt_bot_top_fin_two`, `SimpleGraph.matchingEnergy_bot_lt_top_fin_two`,
  `SimpleGraph.not_matchingLe_top_bot_fin_two`:
  concrete nontrivial witnesses on `Fin 2`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

section MatchingEnergy

variable {V W : Type*}

/-- The **matching energy** of a finite simple graph `G`, defined via the Coulson-type
logarithmic integral
`(2 / π) * ∫ x in Ioi 0, log (∑ t ∈ range (|V| / 2 + 1), m_t(G) * x ^ (2 * t)) / x ^ 2`. -/
noncomputable def matchingEnergy [Fintype V] (G : SimpleGraph V) : ℝ :=
  (2 / Real.pi) *
    ∫ x in Set.Ioi (0 : ℝ),
      Real.log (∑ t ∈ Finset.range (Fintype.card V / 2 + 1),
        (G.edgeMatchingCount t : ℝ) * x ^ (2 * t)) / x ^ 2

/-- Definitional unfolding of `SimpleGraph.matchingEnergy`. -/
theorem matchingEnergy_def [Fintype V] (G : SimpleGraph V) :
    G.matchingEnergy =
      (2 / Real.pi) *
        ∫ x in Set.Ioi (0 : ℝ),
          Real.log (∑ t ∈ Finset.range (Fintype.card V / 2 + 1),
            (G.edgeMatchingCount t : ℝ) * x ^ (2 * t)) / x ^ 2 := rfl

private lemma one_le_sum_edgeMatchingCount [Fintype V] (G : SimpleGraph V) (x : ℝ) :
    (1 : ℝ) ≤ ∑ t ∈ Finset.range (Fintype.card V / 2 + 1),
      (G.edgeMatchingCount t : ℝ) * x ^ (2 * t) := by
  have h0 : (0 : ℕ) ∈ Finset.range (Fintype.card V / 2 + 1) :=
    Finset.mem_range.mpr (Nat.succ_pos _)
  have hterm := Finset.single_le_sum (f := fun t ↦ (G.edgeMatchingCount t : ℝ) * x ^ (2 * t))
    (fun t _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) t))
    h0
  simpa using hterm

private lemma sum_edgeMatchingCount_eq_of_le [Fintype V] (G : SimpleGraph V) {N : ℕ}
    (hN : Fintype.card V / 2 ≤ N) (x : ℝ) :
    ∑ t ∈ Finset.range (Fintype.card V / 2 + 1), (G.edgeMatchingCount t : ℝ) * x ^ (2 * t) =
      ∑ t ∈ Finset.range (N + 1), (G.edgeMatchingCount t : ℝ) * x ^ (2 * t) := by
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun t _ ht ↦ ?_
  rw [Finset.mem_range, not_lt] at ht
  rw [G.edgeMatchingCount_eq_zero_of_gt (by omega), Nat.cast_zero, zero_mul]

private lemma edgeMatchingCount_bot_of_pos [Fintype V] {t : ℕ} (ht : 0 < t) :
    (⊥ : SimpleGraph V).edgeMatchingCount t = 0 := by
  classical
  rw [edgeMatchingCount_eq_card_edgeMatchings, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro M hM
  have hM' := isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp hM)
  obtain ⟨e, he⟩ := Finset.card_pos.mp (hM'.2.2.symm ▸ ht)
  simpa using hM'.1 e he

/-- Integrability on `(0, ∞)` of the Coulson-type integrand defining `G.matchingEnergy`. -/
theorem integrableOn_matchingEnergy [Fintype V] (G : SimpleGraph V) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦
        Real.log (∑ t ∈ Finset.range (Fintype.card V / 2 + 1),
          (G.edgeMatchingCount t : ℝ) * x ^ (2 * t)) / x ^ 2)
      (Set.Ioi (0 : ℝ)) := by
  classical
  refine Real.integrableOn_log_div_sq_of_sq_eq_prod (s := G.matchingPoly.roots)
    (fun x _ ↦ lt_of_lt_of_le zero_lt_one (one_le_sum_edgeMatchingCount G x))
    (fun x _ ↦ G.sq_sum_edgeMatchingCount_eq_prod_roots x)

/-- **Coulson-type root-sum formula for matching energy**: for every finite simple graph `G`,
`G.matchingEnergy` equals the sum of absolute values of the roots of `G.matchingPoly`. -/
theorem matchingEnergy_eq_sum_abs_roots [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.matchingEnergy = (G.matchingPoly.roots.map abs).sum := by
  rw [matchingEnergy_def]
  exact Real.two_div_pi_mul_integral_Ioi_log_div_sq_eq_sum_abs
    (fun x _ ↦ lt_of_lt_of_le zero_lt_one (one_le_sum_edgeMatchingCount G x))
    (fun x _ ↦ G.sq_sum_edgeMatchingCount_eq_prod_roots x)

/-- The matching energy of any finite simple graph is nonnegative. -/
theorem matchingEnergy_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ G.matchingEnergy := by
  classical
  rw [G.matchingEnergy_eq_sum_abs_roots]
  exact Multiset.sum_nonneg fun y hy ↦ by
    obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hy
    exact abs_nonneg μ

/-- An edgeless finite simple graph has matching energy `0`. -/
@[simp]
theorem matchingEnergy_bot [Fintype V] : (⊥ : SimpleGraph V).matchingEnergy = 0 := by
  rw [matchingEnergy_def]
  have hsum : ∀ x : ℝ,
      ∑ t ∈ Finset.range (Fintype.card V / 2 + 1),
        ((⊥ : SimpleGraph V).edgeMatchingCount t : ℝ) * x ^ (2 * t) = 1 := fun x ↦ by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro t _ ht
      rw [edgeMatchingCount_bot_of_pos (Nat.pos_of_ne_zero ht), Nat.cast_zero, zero_mul]
    · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim
  simp [hsum]

/-- Isomorphic finite simple graphs have equal matching energy. -/
theorem Iso.matchingEnergy_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.matchingEnergy = H.matchingEnergy := by
  rw [matchingEnergy_def, matchingEnergy_def, Fintype.card_congr e.toEquiv]
  simp_rw [e.edgeMatchingCount_eq]

end MatchingEnergy

section MatchingQuasiOrder

variable {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]

/-- The **matching quasi-order** `G₁ ≼ G₂`: `G₁` has at most as many `t`-edge matchings as
`G₂` for every `t : ℕ`. -/
def MatchingLe (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) : Prop :=
  ∀ t : ℕ, G₁.edgeMatchingCount t ≤ G₂.edgeMatchingCount t

/-- Definitional unfolding of `SimpleGraph.MatchingLe`. -/
theorem matchingLe_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    G₁.MatchingLe G₂ = (∀ t : ℕ, G₁.edgeMatchingCount t ≤ G₂.edgeMatchingCount t) := rfl

/-- Characterization of `SimpleGraph.MatchingLe`. -/
@[grind =]
theorem matchingLe_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} :
    G₁.MatchingLe G₂ ↔ ∀ t : ℕ, G₁.edgeMatchingCount t ≤ G₂.edgeMatchingCount t := Iff.rfl

/-- Since `G₁.edgeMatchingCount t = 0` for `t > Fintype.card V / 2`, `G₁.MatchingLe G₂` holds if
and only if `G₁.edgeMatchingCount t ≤ G₂.edgeMatchingCount t` for all `t ≤ Fintype.card V / 2`. -/
theorem matchingLe_iff_forall_le_half {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} :
    G₁.MatchingLe G₂ ↔
      ∀ t ≤ Fintype.card V / 2, G₁.edgeMatchingCount t ≤ G₂.edgeMatchingCount t := by
  refine ⟨fun h t _ ↦ h t, fun h t ↦ ?_⟩
  by_cases ht : t ≤ Fintype.card V / 2
  · exact h t ht
  · rw [G₁.edgeMatchingCount_eq_zero_of_gt (by omega)]
    exact Nat.zero_le _

/-- The **strict matching quasi-order** `G₁ ≺ G₂`: `G₁.MatchingLe G₂` together with strict
inequality `G₁.edgeMatchingCount t < G₂.edgeMatchingCount t` for at least one `t : ℕ`. -/
def MatchingLt (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) : Prop :=
  G₁.MatchingLe G₂ ∧ ∃ t : ℕ, G₁.edgeMatchingCount t < G₂.edgeMatchingCount t

/-- Definitional unfolding of `SimpleGraph.MatchingLt`. -/
theorem matchingLt_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    G₁.MatchingLt G₂ =
      (G₁.MatchingLe G₂ ∧ ∃ t : ℕ, G₁.edgeMatchingCount t < G₂.edgeMatchingCount t) := rfl

/-- Characterization of `SimpleGraph.MatchingLt`. -/
@[grind =]
theorem matchingLt_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} :
    G₁.MatchingLt G₂ ↔
      G₁.MatchingLe G₂ ∧ ∃ t : ℕ, G₁.edgeMatchingCount t < G₂.edgeMatchingCount t := Iff.rfl

/-- Reflexivity of `SimpleGraph.MatchingLe`. -/
@[refl]
theorem MatchingLe.refl (G : SimpleGraph V) : G.MatchingLe G := fun _ ↦ le_rfl

/-- Transitivity of `SimpleGraph.MatchingLe`. -/
theorem MatchingLe.trans {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {G₃ : SimpleGraph U}
    (h₁₂ : G₁.MatchingLe G₂) (h₂₃ : G₂.MatchingLe G₃) : G₁.MatchingLe G₃ :=
  fun t ↦ (h₁₂ t).trans (h₂₃ t)

/-- Mixed transitivity: `G₁ ≼ G₂` and `G₂ ≺ G₃` imply `G₁ ≺ G₃`. -/
theorem MatchingLe.trans_matchingLt {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {G₃ : SimpleGraph U}
    (h₁₂ : G₁.MatchingLe G₂) (h₂₃ : G₂.MatchingLt G₃) : G₁.MatchingLt G₃ :=
  ⟨h₁₂.trans h₂₃.1, let ⟨t, ht⟩ := h₂₃.2; ⟨t, (h₁₂ t).trans_lt ht⟩⟩

/-- Mixed transitivity: `G₁ ≺ G₂` and `G₂ ≼ G₃` imply `G₁ ≺ G₃`. -/
theorem MatchingLt.trans_matchingLe {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {G₃ : SimpleGraph U}
    (h₁₂ : G₁.MatchingLt G₂) (h₂₃ : G₂.MatchingLe G₃) : G₁.MatchingLt G₃ :=
  ⟨h₁₂.1.trans h₂₃, let ⟨t, ht⟩ := h₁₂.2; ⟨t, ht.trans_le (h₂₃ t)⟩⟩

/-- Transitivity of `SimpleGraph.MatchingLt`. -/
theorem MatchingLt.trans {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {G₃ : SimpleGraph U}
    (h₁₂ : G₁.MatchingLt G₂) (h₂₃ : G₂.MatchingLt G₃) : G₁.MatchingLt G₃ :=
  h₁₂.trans_matchingLe h₂₃.1

/-- Isomorphic finite simple graphs satisfy `G₁.MatchingLe G₂`. -/
theorem Iso.matchingLe {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    G₁.MatchingLe G₂ := fun t ↦ (e.edgeMatchingCount_eq t).le

/-- Subgraph inclusion `G ≤ H` implies `G.MatchingLe H`. -/
theorem MatchingLe.of_le {G H : SimpleGraph V} (h : G ≤ H) : G.MatchingLe H :=
  fun t ↦ edgeMatchingCount_mono h t

/-- Proper subgraph inclusion `G < H` implies `G.MatchingLt H` (strict at `t = 1`). -/
theorem matchingLt_of_lt {G H : SimpleGraph V} (h : G < H) : G.MatchingLt H := by
  classical
  refine ⟨MatchingLe.of_le h.le, 1, ?_⟩
  rw [edgeMatchingCount_one, edgeMatchingCount_one]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun e he ↦ H.mem_edgeFinset.mpr (edgeSet_mono h.le (G.mem_edgeFinset.mp he)),
      fun heq ↦ h.not_ge ?_⟩)
  intro u v huv
  have hm : s(u, v) ∈ G.edgeFinset := heq.symm ▸ H.mem_edgeFinset.mpr huv
  exact G.mem_edgeFinset.mp hm

/-- Deleting an existing edge `e ∈ G.edgeSet` yields a strictly smaller graph in the matching
quasi-order. -/
theorem matchingLt_deleteEdges_singleton (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).MatchingLt G := by
  refine matchingLt_of_lt (lt_of_le_of_ne (deleteEdges_le _) fun heq ↦ ?_)
  induction e using Sym2.ind with | _ u v =>
  have hmem : s(u, v) ∈ (G.deleteEdges {s(u, v)}).edgeSet := heq.symm ▸ he
  rw [edgeSet_deleteEdges] at hmem
  exact hmem.2 rfl

private lemma hosoyaIndex_eq_sum_edgeMatchingCount_of_le (G : SimpleGraph V) {N : ℕ}
    (hN : Fintype.card V / 2 ≤ N) :
    G.hosoyaIndex = ∑ t ∈ Finset.range (N + 1), G.edgeMatchingCount t := by
  rw [G.hosoyaIndex_eq_sum_edgeMatchingCount]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun t _ ht ↦ ?_
  rw [Finset.mem_range, not_lt] at ht
  exact G.edgeMatchingCount_eq_zero_of_gt (by omega)

/-- Strict monotonicity of `matchingEnergy` with respect to `SimpleGraph.MatchingLt`. -/
theorem MatchingLt.matchingEnergy_lt {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (h : G₁.MatchingLt G₂) : G₁.matchingEnergy < G₂.matchingEnergy := by
  obtain ⟨hle, t₀, ht₀⟩ := h
  set N := max (Fintype.card V / 2) (Fintype.card W / 2)
  have hN₁ : Fintype.card V / 2 ≤ N := le_max_left _ _
  have hN₂ : Fintype.card W / 2 ≤ N := le_max_right _ _
  have ht₀_ge1 : 1 ≤ t₀ := by
    by_contra h0
    have htz : t₀ = 0 := by omega
    subst htz
    simp at ht₀
  have ht₀_leN : t₀ ≤ N := by
    by_contra hgt
    have hw : Fintype.card W < 2 * t₀ := by omega
    rw [G₂.edgeMatchingCount_eq_zero_of_gt hw] at ht₀
    exact Nat.not_lt_zero _ ht₀
  have hint₁ : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦
        Real.log (∑ t ∈ Finset.range (N + 1), (G₁.edgeMatchingCount t : ℝ) * x ^ (2 * t)) / x ^ 2)
      (Set.Ioi (0 : ℝ)) := by
    simpa only [sum_edgeMatchingCount_eq_of_le G₁ hN₁] using G₁.integrableOn_matchingEnergy
  have hint₂ : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦
        Real.log (∑ t ∈ Finset.range (N + 1), (G₂.edgeMatchingCount t : ℝ) * x ^ (2 * t)) / x ^ 2)
      (Set.Ioi (0 : ℝ)) := by
    simpa only [sum_edgeMatchingCount_eq_of_le G₂ hN₂] using G₂.integrableOn_matchingEnergy
  rw [matchingEnergy_def, matchingEnergy_def]
  simp_rw [sum_edgeMatchingCount_eq_of_le G₁ hN₁, sum_edgeMatchingCount_eq_of_le G₂ hN₂]
  exact Real.two_div_pi_mul_integral_Ioi_log_sum_div_sq_lt
    (by simp)
    (fun t _ ↦ Nat.cast_nonneg _)
    (fun t _ ↦ Nat.cast_le.mpr (hle t))
    ⟨t₀, Finset.mem_Icc.mpr ⟨ht₀_ge1, ht₀_leN⟩, Nat.cast_lt.mpr ht₀⟩
    hint₁ hint₂

/-- Monotonicity of `matchingEnergy` with respect to `SimpleGraph.MatchingLe`. -/
theorem MatchingLe.matchingEnergy_le {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (h : G₁.MatchingLe G₂) : G₁.matchingEnergy ≤ G₂.matchingEnergy := by
  by_cases hlt : ∃ t : ℕ, G₁.edgeMatchingCount t < G₂.edgeMatchingCount t
  · exact MatchingLt.matchingEnergy_lt ⟨h, hlt⟩ |>.le
  · push Not at hlt
    have heq : ∀ t : ℕ, G₁.edgeMatchingCount t = G₂.edgeMatchingCount t :=
      fun t ↦ le_antisymm (h t) (hlt t)
    set N := max (Fintype.card V / 2) (Fintype.card W / 2)
    have hN₁ : Fintype.card V / 2 ≤ N := le_max_left _ _
    have hN₂ : Fintype.card W / 2 ≤ N := le_max_right _ _
    rw [matchingEnergy_def, matchingEnergy_def]
    simp_rw [sum_edgeMatchingCount_eq_of_le G₁ hN₁, sum_edgeMatchingCount_eq_of_le G₂ hN₂, heq]
    exact le_rfl

/-- Monotonicity of `hosoyaIndex` with respect to `SimpleGraph.MatchingLe`. -/
theorem MatchingLe.hosoyaIndex_le {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (h : G₁.MatchingLe G₂) : G₁.hosoyaIndex ≤ G₂.hosoyaIndex := by
  set N := max (Fintype.card V / 2) (Fintype.card W / 2)
  rw [hosoyaIndex_eq_sum_edgeMatchingCount_of_le G₁ (le_max_left _ _),
    hosoyaIndex_eq_sum_edgeMatchingCount_of_le G₂ (le_max_right _ _)]
  exact Finset.sum_le_sum fun t _ ↦ h t

/-- Strict monotonicity of `hosoyaIndex` with respect to `SimpleGraph.MatchingLt`. -/
theorem MatchingLt.hosoyaIndex_lt {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (h : G₁.MatchingLt G₂) : G₁.hosoyaIndex < G₂.hosoyaIndex := by
  obtain ⟨hle, t₀, ht₀⟩ := h
  set N := max (Fintype.card V / 2) (Fintype.card W / 2)
  have ht₀_mem : t₀ ∈ Finset.range (N + 1) := by
    rw [Finset.mem_range]
    by_contra hgt
    have hw : Fintype.card W < 2 * t₀ := by omega
    rw [G₂.edgeMatchingCount_eq_zero_of_gt hw] at ht₀
    exact Nat.not_lt_zero _ ht₀
  rw [hosoyaIndex_eq_sum_edgeMatchingCount_of_le G₁ (le_max_left _ _),
    hosoyaIndex_eq_sum_edgeMatchingCount_of_le G₂ (le_max_right _ _)]
  exact Finset.sum_lt_sum (fun t _ ↦ hle t) ⟨t₀, ht₀_mem, ht₀⟩

/-- Strict subgraph inclusion `G < H` implies `G.matchingEnergy < H.matchingEnergy`. -/
theorem matchingEnergy_lt_of_lt {G H : SimpleGraph V} (h : G < H) :
    G.matchingEnergy < H.matchingEnergy :=
  (matchingLt_of_lt h).matchingEnergy_lt

/-- Deleting an existing edge strictly decreases `matchingEnergy`. -/
theorem matchingEnergy_deleteEdges_singleton_lt (G : SimpleGraph V) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : (G.deleteEdges {e}).matchingEnergy < G.matchingEnergy :=
  (matchingLt_deleteEdges_singleton G he).matchingEnergy_lt

/-- Strict subgraph inclusion `G < H` implies `G.hosoyaIndex < H.hosoyaIndex`. -/
theorem hosoyaIndex_lt_of_lt {G H : SimpleGraph V} (h : G < H) :
    G.hosoyaIndex < H.hosoyaIndex :=
  (matchingLt_of_lt h).hosoyaIndex_lt

/-- Deleting an existing edge strictly decreases `hosoyaIndex`. -/
theorem hosoyaIndex_deleteEdges_singleton_lt (G : SimpleGraph V) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : (G.deleteEdges {e}).hosoyaIndex < G.hosoyaIndex :=
  (matchingLt_deleteEdges_singleton G he).hosoyaIndex_lt

end MatchingQuasiOrder

section Witnesses

/-- Concrete matching energy witness: the edgeless graph on `Fin 2` has matching energy `0`. -/
theorem matchingEnergy_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).matchingEnergy = 0 :=
  matchingEnergy_bot

/-- Concrete matching energy witness: `K_2` (`⊤ : SimpleGraph (Fin 2)`) has matching energy `2`. -/
theorem matchingEnergy_top_fin_two : (⊤ : SimpleGraph (Fin 2)).matchingEnergy = 2 := by
  rw [matchingEnergy_eq_sum_abs_roots, roots_top_fin_two]
  norm_num

/-- Positive nontrivial witness for `SimpleGraph.MatchingLt` on `Fin 2`: `⊥ ≺ ⊤`. -/
theorem matchingLt_bot_top_fin_two :
    (⊥ : SimpleGraph (Fin 2)).MatchingLt (⊤ : SimpleGraph (Fin 2)) := by
  refine matchingLt_of_lt (lt_of_le_of_ne bot_le fun h ↦ ?_)
  have hadj : (⊥ : SimpleGraph (Fin 2)).Adj 0 1 :=
    h ▸ (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
  simp at hadj

/-- Negative nontrivial witness for `SimpleGraph.MatchingLe` on `Fin 2`: `¬ (⊤ ≼ ⊥)`. -/
theorem not_matchingLe_top_bot_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).MatchingLe (⊥ : SimpleGraph (Fin 2)) := by
  intro h
  have h1 := h 1
  have htop : (⊤ : SimpleGraph (Fin 2)).edgeMatchingCount 1 = 1 := by
    rw [edgeMatchingCount_one, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  have hbot : (⊥ : SimpleGraph (Fin 2)).edgeMatchingCount 1 = 0 :=
    edgeMatchingCount_bot_of_pos one_pos
  omega

/-- Strict matching energy comparison witness on `Fin 2`: `ME(⊥) < ME(⊤)`. -/
theorem matchingEnergy_bot_lt_top_fin_two :
    (⊥ : SimpleGraph (Fin 2)).matchingEnergy < (⊤ : SimpleGraph (Fin 2)).matchingEnergy :=
  matchingLt_bot_top_fin_two.matchingEnergy_lt

end Witnesses

end SimpleGraph
