module

public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Greedy Independent-Set Peeling, Subpolynomial Chromatic Bounds, and Biclique Degeneracy

Foundational results connecting independent-set lower bounds, subpolynomial chromatic
bounds, biclique-bounded degeneracy, and the open Du–McCarty Conjecture for `SimpleGraph`:

1. **Greedy independent-set peeling ($\alpha \to \chi$)**:
   - `SimpleGraph.colorable_induce_of_forall_indepNum_div_le`,
     `SimpleGraph.colorable_of_forall_indepNum_div_le`: if every induced subgraph on $m \ge 2$
     vertices has independence number at least $m / C$ ($C > 0$), then the graph is
     $(\lfloor C \log |V| \rfloor + 2)$-colorable.
   - `SimpleGraph.colorable_of_forall_polylog_indepNum`,
     `SimpleGraph.chromaticNumber_toNat_le_of_forall_polylog_indepNum`: polylogarithmic
     independence-number bounds $\alpha(G[T]) \ge |T| / (c (\log_2 |T|)^e)$ yield
     $O_c((\log_2 |V|)^{e + 1})$ chromatic bounds.
2. **Subpolynomial chromatic classes**:
   - `SimpleGraph.HasSubpolyChromatic`, `SimpleGraph.HasSubpolyTriangleFreeChromatic` and APIs
     (`_def`, `_iff`, `_iff_toNat_le`, `.colorable`, `.chromaticNumber_le`, `.mono`).
   - `SimpleGraph.hasSubpolyChromatic_of_polylog_indepNum`,
     `SimpleGraph.hasSubpolyTriangleFreeChromatic_of_polylog_indepNum`: unconditional
     polylog-independence to subpolynomial-chromatic transfer via `isLittleO_log_rpow_rpow_atTop`.
3. **Biclique number, degeneracy-boundedness, and the Du–McCarty Conjecture**:
   - `SimpleGraph.bicliqueNum`: largest $t \in \mathbb{N}$ such that $K_{t, t} \sqsubseteq G$,
     with full containment, monotonicity, isomorphism, empty/edgeless/complete graph APIs.
   - `SimpleGraph.HasDegeneracyBoundWith`, `SimpleGraph.HasDegeneracyBound`: hereditary
     degeneracy bounded as a function of $\tau(G)$.
   - `SimpleGraph.DuMcCartyConjecture`: canonical pure-`Prop` statement asserting that every
     degeneracy-bounded hereditary graph class has subpolynomial triangle-free chromatic number.
4. **Nontrivial positive and negative witnesses**:
   - `SimpleGraph.bicliqueNum_top_fin_four`, `SimpleGraph.bicliqueNum_bot_fin_two`,
     `SimpleGraph.hasSubpolyChromatic_botClass`,
     `SimpleGraph.hasSubpolyTriangleFreeChromatic_botClass`,
     `SimpleGraph.not_hasSubpolyChromatic_univ`, `SimpleGraph.hasDegeneracyBoundWith_isAcyclic`,
     `SimpleGraph.hasDegeneracyBound_isAcyclic`, `SimpleGraph.not_hasDegeneracyBoundWith_zero_univ`.
-/

public section

namespace SimpleGraph

/-! ### 1. Greedy Independent-Set Peeling -/

section IndependentSetPeeling

variable {V : Type*}

private lemma colorable_induce_of_isIndepSet {G : SimpleGraph V} {s : Set V}
    (hs : G.IsIndepSet s) : (G.induce s).Colorable 1 :=
  ⟨Coloring.mk (fun _ ↦ 0) fun {u v} hadj ↦
    False.elim (hs u.2 v.2 (G.ne_of_adj hadj) hadj)⟩

private lemma colorable_induce_finset_of_forall_indepNum_div_le {G : SimpleGraph V} {C : ℝ}
    (hC : 0 < C) :
    ∀ (m : ℕ) (S : Finset V), S.card = m →
      (∀ T : Finset V, T ⊆ S → 2 ≤ T.card →
        (T.card : ℝ) / C ≤ ((G.induce (T : Set V)).indepNum : ℝ)) →
      (G.induce (S : Set V)).Colorable (Nat.floor (C * Real.log m) + 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hm hα
    classical
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 2 < m) with rfl | rfl | rfl | hm2
    · obtain rfl : S = ∅ := Finset.card_eq_zero.mp hm
      have : IsEmpty ((∅ : Finset V) : Set V) := by rw [Finset.coe_empty]; infer_instance
      exact Colorable.of_isEmpty _
    · have hcard : Nat.card (S : Set V) ≤ 1 := by simp [hm]
      exact (colorable_induce_of_natCard_le hcard).mono (by omega)
    · have hcard : Nat.card (S : Set V) ≤ 2 := by simp [hm]
      exact (colorable_induce_of_natCard_le hcard).mono (by omega)
    · obtain ⟨I, hI⟩ := (G.induce (S : Set V)).exists_isNIndepSet_indepNum
      let I₀ : Finset V := I.map ⟨Subtype.val, Subtype.val_injective⟩
      have hI₀_sub : I₀ ⊆ S := fun v hv ↦ by
        rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩; exact u.2
      have hI₀_card : I₀.card = (G.induce (S : Set V)).indepNum := by
        simpa [I₀] using hI.card_eq
      have hI₀_indep : G.IsIndepSet (I₀ : Set V) := by
        intro a ha b hb hab hadj
        simp only [I₀, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
          Finset.mem_coe] at ha hb
        obtain ⟨u, hu, rfl⟩ := ha; obtain ⟨v, hv, rfl⟩ := hb
        exact hI.isIndepSet hu hv (fun huv ↦ hab (congrArg Subtype.val huv)) hadj
      have hI₀_pos : 1 ≤ I₀.card := by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hsing : (G.induce (S : Set V)).IsIndepSet ({⟨v, hv⟩} : Finset (S : Set V)) := by
          intro a ha b hb hab
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
          exact absurd (ha.trans hb.symm) hab
        simpa [hI₀_card] using hsing.card_le_indepNum
      let S' : Finset V := S \ I₀
      have hS'_sub : S' ⊆ S := Finset.sdiff_subset
      have hS_cov : (S : Set V) ⊆ (I₀ : Set V) ∪ (S' : Set V) := by
        intro v hv
        by_cases hvI : v ∈ I₀
        · exact Or.inl hvI
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hv, hvI⟩)
      have hS'_card : S'.card = m - I₀.card := by
        rw [Finset.card_sdiff_of_subset hI₀_sub, hm]
      have hcol_I₀ : (G.induce (I₀ : Set V)).Colorable 1 :=
        colorable_induce_of_isIndepSet hI₀_indep
      rcases lt_or_ge S'.card 2 with hS'2 | hS'2
      · have hS'1 : S'.card ≤ 1 := by omega
        have hcol_S' : (G.induce (S' : Set V)).Colorable 1 :=
          colorable_induce_of_natCard_le (by simpa using hS'1)
        exact (colorable_induce_of_subset_union hS_cov hcol_I₀ hcol_S').mono (by omega)
      · have hm' : S'.card < m := by
          have : I₀.card ≤ m := hm ▸ Finset.card_le_card hI₀_sub
          rw [hS'_card]; omega
        have h_ih := ih S'.card hm' S' rfl fun T hTS' hT2 ↦ hα T (hTS'.trans hS'_sub) hT2
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm'_pos : (0 : ℝ) < (S'.card : ℝ) := by positivity
        have hm'_nn : 0 ≤ C * Real.log (S'.card : ℝ) :=
          mul_nonneg hC.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ S'.card)))
        have hstep := hα S Finset.Subset.rfl (by omega : 2 ≤ S.card)
        rw [hm, ← hI₀_card] at hstep
        have hm'_le : (S'.card : ℝ) ≤ (m : ℝ) * (1 - 1 / C) := by
          have hle_m : I₀.card ≤ m := hm ▸ Finset.card_le_card hI₀_sub
          have : (S'.card : ℝ) = (m : ℝ) - (I₀.card : ℝ) := by
            rw [hS'_card, Nat.cast_sub hle_m]
          linarith [show (m : ℝ) * (1 - 1 / C) = (m : ℝ) - (m : ℝ) / C by ring]
        have hlog_step : C * Real.log (S'.card : ℝ) + 1 ≤ C * Real.log (m : ℝ) := by
          have hdiv_pos : 0 < (S'.card : ℝ) / (m : ℝ) := div_pos hm'_pos hm_pos
          have hdiv_le : (S'.card : ℝ) / (m : ℝ) ≤ 1 - 1 / C := (div_le_iff₀ hm_pos).mpr (by
            linarith [hm'_le])
          have hlog_div : Real.log ((S'.card : ℝ) / (m : ℝ)) ≤ - (1 / C) :=
            (Real.log_le_sub_one_of_pos hdiv_pos).trans (by linarith)
          rw [Real.log_div hm'_pos.ne' hm_pos.ne'] at hlog_div
          have hmul := mul_le_mul_of_nonneg_left hlog_div hC.le
          have hCne : C ≠ 0 := hC.ne'
          calc C * Real.log (S'.card : ℝ) + 1
              = C * (Real.log (S'.card : ℝ) - Real.log (m : ℝ)) + C * Real.log (m : ℝ) + 1 := by
                ring
            _ ≤ C * (-(1 / C)) + C * Real.log (m : ℝ) + 1 := by linarith
            _ = C * Real.log (m : ℝ) := by field_simp [hCne]; ring
        have hfloor_le : Nat.floor (C * Real.log (S'.card : ℝ)) + 1 ≤
            Nat.floor (C * Real.log (m : ℝ)) := by
          rw [Nat.le_floor_iff (by linarith [hm'_nn])]
          push_cast
          linarith [Nat.floor_le hm'_nn]
        exact (colorable_induce_of_subset_union hS_cov hcol_I₀ h_ih).mono (by omega)

/-- **Greedy independent-set peeling on induced subgraphs.** If $C > 0$ and every subset
$T \subseteq S$ with $|T| \ge 2$ satisfies $|T| / C \le \alpha(G[T])$, then $G[S]$ is
$(\lfloor C \log |S| \rfloor + 2)$-colorable. -/
theorem colorable_induce_of_forall_indepNum_div_le [Finite V] {G : SimpleGraph V} {C : ℝ}
    (hC : 0 < C) {S : Set V}
    (hα : ∀ T : Set V, T ⊆ S → 2 ≤ Nat.card T →
      (Nat.card T : ℝ) / C ≤ ((G.induce T).indepNum : ℝ)) :
    (G.induce S).Colorable (Nat.floor (C * Real.log (Nat.card S)) + 2) := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let Sf : Finset V := S.toFinset
  have hSf_coe : (Sf : Set V) = S := Set.coe_toFinset S
  have hcard : Nat.card S = Sf.card := by rw [← hSf_coe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hcol := colorable_induce_finset_of_forall_indepNum_div_le hC Sf.card Sf rfl
    fun T hTS hT2 ↦ by
      have hT_sub : (T : Set V) ⊆ S := hSf_coe ▸ Finset.coe_subset.mpr hTS
      have hT_card : Nat.card (T : Set V) = T.card := by
        rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      simpa [hT_card] using hα (T : Set V) hT_sub (by omega)
  rw [hSf_coe, ← hcard] at hcol
  exact hcol

/-- **Greedy independent-set peeling.** If $C > 0$ and every subset $T \subseteq V$ with
$|T| \ge 2$ satisfies $|T| / C \le \alpha(G[T])$, then $G$ is
$(\lfloor C \log |V| \rfloor + 2)$-colorable. -/
theorem colorable_of_forall_indepNum_div_le [Finite V] {G : SimpleGraph V} {C : ℝ}
    (hC : 0 < C)
    (hα : ∀ T : Set V, 2 ≤ Nat.card T → (Nat.card T : ℝ) / C ≤ ((G.induce T).indepNum : ℝ)) :
    G.Colorable (Nat.floor (C * Real.log (Nat.card V)) + 2) := by
  have hcol := colorable_induce_of_forall_indepNum_div_le hC (S := Set.univ) fun T _ hT ↦ hα T hT
  rw [Nat.card_coe_set_eq, Set.ncard_univ] at hcol
  exact hcol.of_hom G.induceUnivIso.symm.toHom

private lemma one_le_logb_two_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simpa [Real.logb_self_eq_one h12] using Real.logb_le_logb_of_le h12 (by norm_num) hn_ge

/-- **Polylogarithmic independent-set peeling (colorability).** If $c > 0$, $|V| \ge 2$, and every
subset $T \subseteq V$ with $|T| \ge 2$ satisfies $|T| / (c (\log_2 |T|)^e) \le \alpha(G[T])$,
then $G$ is $(\lfloor c (\log 2) (\log_2 |V|)^{e + 1} \rfloor + 2)$-colorable. -/
theorem colorable_of_forall_polylog_indepNum [Finite V] {G : SimpleGraph V}
    (hV : 2 ≤ Nat.card V) {c : ℝ} (hc : 0 < c) (e : ℕ)
    (hα : ∀ T : Set V, 2 ≤ Nat.card T →
      (Nat.card T : ℝ) / (c * (Real.logb 2 (Nat.card T)) ^ e) ≤ ((G.induce T).indepNum : ℝ)) :
    G.Colorable (Nat.floor (c * Real.log 2 * (Real.logb 2 (Nat.card V)) ^ (e + 1)) + 2) := by
  have hlogV_ge : 1 ≤ Real.logb 2 (Nat.card V : ℝ) := one_le_logb_two_of_two_le hV
  let C : ℝ := c * (Real.logb 2 (Nat.card V : ℝ)) ^ e
  have hC : 0 < C := mul_pos hc (pow_pos (lt_of_lt_of_le zero_lt_one hlogV_ge) e)
  have hdiv : ∀ T : Set V, 2 ≤ Nat.card T →
      (Nat.card T : ℝ) / C ≤ ((G.induce T).indepNum : ℝ) := by
    intro T hT
    have hTV : Nat.card T ≤ Nat.card V := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_univ (α := V)]
      exact Set.ncard_le_ncard (Set.subset_univ T) (Set.toFinite _)
    have hlogT_ge : 1 ≤ Real.logb 2 (Nat.card T : ℝ) := one_le_logb_two_of_two_le hT
    have hlogT_le : Real.logb 2 (Nat.card T : ℝ) ≤ Real.logb 2 (Nat.card V : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hTV)
    have hden_pos : 0 < c * (Real.logb 2 (Nat.card T : ℝ)) ^ e :=
      mul_pos hc (pow_pos (lt_of_lt_of_le zero_lt_one hlogT_ge) e)
    have hden_le : c * (Real.logb 2 (Nat.card T : ℝ)) ^ e ≤ C :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlogT_le e) hc.le
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le).trans (hα T hT)
  have hcol := colorable_of_forall_indepNum_div_le hC hdiv
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hEq : C * Real.log (Nat.card V : ℝ) =
      c * Real.log 2 * (Real.logb 2 (Nat.card V : ℝ)) ^ (e + 1) := by
    have hlog_eq : Real.log (Nat.card V : ℝ) = Real.log 2 * Real.logb 2 (Nat.card V : ℝ) := by
      rw [← Real.log_div_log]; field_simp [hlog2_ne]
    rw [hlog_eq]; dsimp [C]; rw [pow_succ]; ring
  rwa [hEq] at hcol

/-- **Polylogarithmic independent-set peeling (chromatic number bound).** Under the hypotheses of
`colorable_of_forall_polylog_indepNum`, $\chi(G) \le (c \log 2 + 2) (\log_2 |V|)^{e + 1}$. -/
theorem chromaticNumber_toNat_le_of_forall_polylog_indepNum [Finite V] {G : SimpleGraph V}
    (hV : 2 ≤ Nat.card V) {c : ℝ} (hc : 0 < c) (e : ℕ)
    (hα : ∀ T : Set V, 2 ≤ Nat.card T →
      (Nat.card T : ℝ) / (c * (Real.logb 2 (Nat.card T)) ^ e) ≤ ((G.induce T).indepNum : ℝ)) :
    (G.chromaticNumber.toNat : ℝ) ≤
      (c * Real.log 2 + 2) * (Real.logb 2 (Nat.card V)) ^ (e + 1) := by
  have hcol := colorable_of_forall_polylog_indepNum hV hc e hα
  have hle_nat : G.chromaticNumber.toNat ≤
      Nat.floor (c * Real.log 2 * (Real.logb 2 (Nat.card V : ℝ)) ^ (e + 1)) + 2 :=
    ENat.toNat_le_of_le_natCast hcol.chromaticNumber_le
  have hlogV_ge : 1 ≤ Real.logb 2 (Nat.card V : ℝ) := one_le_logb_two_of_two_le hV
  have hpow_ge : 1 ≤ (Real.logb 2 (Nat.card V : ℝ)) ^ (e + 1) := one_le_pow₀ hlogV_ge
  have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hterm_nn : 0 ≤ c * Real.log 2 * (Real.logb 2 (Nat.card V : ℝ)) ^ (e + 1) := by positivity
  have hfloor_le : (Nat.floor (c * Real.log 2 * (Real.logb 2 (Nat.card V : ℝ)) ^ (e + 1)) : ℝ) ≤
      c * Real.log 2 * (Real.logb 2 (Nat.card V : ℝ)) ^ (e + 1) := Nat.floor_le hterm_nn
  calc (G.chromaticNumber.toNat : ℝ)
      ≤ ((Nat.floor (c * Real.log 2 * (Real.logb 2 (Nat.card V : ℝ)) ^ (e + 1)) + 2 : ℕ) : ℝ) :=
        by exact_mod_cast hle_nat
    _ = (Nat.floor (c * Real.log 2 * (Real.logb 2 (Nat.card V : ℝ)) ^ (e + 1)) : ℝ) + 2 := by
        push_cast; rfl
    _ ≤ c * Real.log 2 * (Real.logb 2 (Nat.card V : ℝ)) ^ (e + 1) + 2 := by linarith
    _ ≤ c * Real.log 2 * (Real.logb 2 (Nat.card V : ℝ)) ^ (e + 1) +
          2 * (Real.logb 2 (Nat.card V : ℝ)) ^ (e + 1) := by linarith
    _ = (c * Real.log 2 + 2) * (Real.logb 2 (Nat.card V : ℝ)) ^ (e + 1) := by ring

end IndependentSetPeeling

/-! ### 2. Subpolynomial Chromatic Classes -/

section SubpolynomialChromatic

/-- A graph class `X` has **subpolynomial chromatic number** if for every $\varepsilon > 0$ there
exists $N \ge 1$ such that every finite graph $G \in \mathcal{X}$ on at least $N$ vertices is
$\lfloor |V(G)|^\varepsilon \rfloor$-colorable. -/
@[expose]
def HasSubpolyChromatic (X : GraphClass) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    N ≤ Nat.card V → X G → G.Colorable (Nat.floor ((Nat.card V : ℝ) ^ ε))

lemma hasSubpolyChromatic_def (X : GraphClass) :
    HasSubpolyChromatic X ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        N ≤ Nat.card V → X G → G.Colorable (Nat.floor ((Nat.card V : ℝ) ^ ε)) := Iff.rfl

/-- Characterization of `HasSubpolyChromatic X` in terms of real chromatic-number bounds
$\chi(G) \le |V(G)|^\varepsilon$. -/
theorem hasSubpolyChromatic_iff_toNat_le (X : GraphClass) :
    HasSubpolyChromatic X ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        N ≤ Nat.card V → X G → (G.chromaticNumber.toNat : ℝ) ≤ (Nat.card V : ℝ) ^ ε := by
  refine forall₂_congr fun ε _ ↦ exists_congr fun N ↦ and_congr_right fun _ ↦
    forall₃_congr fun V _ G ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have : Fintype V := Fintype.ofFinite V
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩
  have hpow_nn : 0 ≤ (Nat.card V : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg _) ε
  rw [← chromaticNumber_le_iff_colorable, ← ENat.natCast_toNat hne_top, Nat.cast_le,
    ENat.natCast_toNat hne_top, Nat.le_floor_iff hpow_nn]

/-- For an isomorphism-closed graph class `X`, `HasSubpolyChromatic X` reduces to graphs on
`Fin n`. -/
theorem hasSubpolyChromatic_iff_forall_fin {X : GraphClass} (hX : IsGraphClass X) :
    HasSubpolyChromatic X ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        N ≤ n → X G → G.Colorable (Nat.floor ((n : ℝ) ^ ε)) := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN, hb⟩ := h ε hε
    exact ⟨N, hN, fun n G hn hG ↦ by simpa [Nat.card_fin] using hb (Fin n) G (by simpa) hG⟩
  · obtain ⟨N, hN, hb⟩ := h ε hε
    refine ⟨N, hN, fun V _ G hcard hG ↦ ?_⟩
    let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
    let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
    have hcol := hb (Nat.card V) (G.comap e.symm) hcard (hX iso.symm hG)
    exact (colorable_congr iso).mp hcol

lemma HasSubpolyChromatic.colorable {X : GraphClass} (hsub : HasSubpolyChromatic X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → X G → G.Colorable (Nat.floor ((Nat.card V : ℝ) ^ ε)) :=
  hsub ε hε

/-- Universe-polymorphic colorability transfer from `HasSubpolyChromatic` across a graph
isomorphism to a `Type`-level witness graph. -/
theorem HasSubpolyChromatic.colorable_of_iso {X : GraphClass} (hsub : HasSubpolyChromatic X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {V : Type*} {V₀ : Type} [Finite V₀]
      {G : SimpleGraph V} {G₀ : SimpleGraph V₀} (_ : G ≃g G₀),
      N ≤ Nat.card V → X G₀ → G.Colorable (Nat.floor ((Nat.card V : ℝ) ^ ε)) := by
  obtain ⟨N, hN, hb⟩ := hsub ε hε
  exact ⟨N, hN, fun e hcard hG₀ ↦ by
    simpa [Nat.card_congr e.toEquiv] using
      (colorable_congr e).mpr (hb _ _ (Nat.card_congr e.toEquiv ▸ hcard) hG₀)⟩

/-- Extended-natural chromatic-number bound from `HasSubpolyChromatic`. -/
theorem HasSubpolyChromatic.chromaticNumber_le {X : GraphClass} (hsub : HasSubpolyChromatic X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → X G → G.chromaticNumber ≤ (Nat.floor ((Nat.card V : ℝ) ^ ε) : ℕ∞) := by
  obtain ⟨N, hN, hb⟩ := hsub ε hε
  exact ⟨N, hN, fun G hcard hG ↦ (hb _ G hcard hG).chromaticNumber_le⟩

/-- Real-valued chromatic-number bound from `HasSubpolyChromatic`. -/
theorem HasSubpolyChromatic.chromaticNumber_toNat_le {X : GraphClass}
    (hsub : HasSubpolyChromatic X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → X G → (G.chromaticNumber.toNat : ℝ) ≤ (Nat.card V : ℝ) ^ ε :=
  (hasSubpolyChromatic_iff_toNat_le X).mp hsub ε hε

/-- Universe-polymorphic real chromatic-number bound from `HasSubpolyChromatic` across a graph
isomorphism to a `Type`-level witness graph. -/
theorem HasSubpolyChromatic.chromaticNumber_toNat_le_of_iso {X : GraphClass}
    (hsub : HasSubpolyChromatic X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {V : Type*} {V₀ : Type} [Finite V₀]
      {G : SimpleGraph V} {G₀ : SimpleGraph V₀} (_ : G ≃g G₀),
      N ≤ Nat.card V → X G₀ → (G.chromaticNumber.toNat : ℝ) ≤ (Nat.card V : ℝ) ^ ε := by
  obtain ⟨N, hN, hb⟩ := (hasSubpolyChromatic_iff_toNat_le X).mp hsub ε hε
  exact ⟨N, hN, fun e hcard hG₀ ↦ by
    simpa [chromaticNumber_congr e, Nat.card_congr e.toEquiv] using
      hb _ _ (Nat.card_congr e.toEquiv ▸ hcard) hG₀⟩

lemma HasSubpolyChromatic.mono {X Y : GraphClass} (hY : HasSubpolyChromatic Y)
    (hXY : X.Subset Y) : HasSubpolyChromatic X := fun ε hε ↦
  let ⟨N, hN, h⟩ := hY ε hε
  ⟨N, hN, fun V _ G hV hG ↦ h V G hV (hXY G hG)⟩

/-- A graph class `X` has **subpolynomial triangle-free chromatic number** if its subclass of
triangle-free (`CliqueFree 3`) graphs has subpolynomial chromatic number. -/
@[expose]
def HasSubpolyTriangleFreeChromatic (X : GraphClass) : Prop :=
  HasSubpolyChromatic (X.inter fun ⦃_⦄ G ↦ G.CliqueFree 3)

lemma hasSubpolyTriangleFreeChromatic_def (X : GraphClass) :
    HasSubpolyTriangleFreeChromatic X ↔
      HasSubpolyChromatic (X.inter fun ⦃_⦄ G ↦ G.CliqueFree 3) := Iff.rfl

lemma hasSubpolyTriangleFreeChromatic_iff (X : GraphClass) :
    HasSubpolyTriangleFreeChromatic X ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        N ≤ Nat.card V → X G → G.CliqueFree 3 →
        G.Colorable (Nat.floor ((Nat.card V : ℝ) ^ ε)) := by
  rw [hasSubpolyTriangleFreeChromatic_def, hasSubpolyChromatic_def]
  simp only [GraphClass.inter_apply, and_imp]

/-- Real chromatic-number characterization of `HasSubpolyTriangleFreeChromatic X`. -/
theorem hasSubpolyTriangleFreeChromatic_iff_toNat_le (X : GraphClass) :
    HasSubpolyTriangleFreeChromatic X ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        N ≤ Nat.card V → X G → G.CliqueFree 3 →
        (G.chromaticNumber.toNat : ℝ) ≤ (Nat.card V : ℝ) ^ ε := by
  rw [hasSubpolyTriangleFreeChromatic_def, hasSubpolyChromatic_iff_toNat_le]
  simp only [GraphClass.inter_apply, and_imp]

/-- For an isomorphism-closed graph class `X`, `HasSubpolyTriangleFreeChromatic X` reduces to
graphs on `Fin n`. -/
theorem hasSubpolyTriangleFreeChromatic_iff_forall_fin {X : GraphClass} (hX : IsGraphClass X) :
    HasSubpolyTriangleFreeChromatic X ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        N ≤ n → X G → G.CliqueFree 3 → G.Colorable (Nat.floor ((n : ℝ) ^ ε)) := by
  have hcf : IsGraphClass (fun ⦃_⦄ G ↦ G.CliqueFree 3) :=
    fun _ _ _ _ e hG ↦ hG.comap e.isContained'
  rw [hasSubpolyTriangleFreeChromatic_def, hasSubpolyChromatic_iff_forall_fin (hX.inter hcf)]
  simp only [GraphClass.inter_apply, and_imp]

lemma HasSubpolyTriangleFreeChromatic.colorable {X : GraphClass}
    (hsub : HasSubpolyTriangleFreeChromatic X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → X G → G.CliqueFree 3 →
      G.Colorable (Nat.floor ((Nat.card V : ℝ) ^ ε)) := by
  obtain ⟨N, hN, hb⟩ := HasSubpolyChromatic.colorable hsub hε
  exact ⟨N, hN, fun G hcard hG hcf ↦ hb G hcard ⟨hG, hcf⟩⟩

/-- Universe-polymorphic triangle-free colorability transfer from
`HasSubpolyTriangleFreeChromatic` across a graph isomorphism. -/
theorem HasSubpolyTriangleFreeChromatic.colorable_of_iso {X : GraphClass}
    (hsub : HasSubpolyTriangleFreeChromatic X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {V : Type*} {V₀ : Type} [Finite V₀]
      {G : SimpleGraph V} {G₀ : SimpleGraph V₀} (_ : G ≃g G₀),
      N ≤ Nat.card V → X G₀ → G.CliqueFree 3 →
      G.Colorable (Nat.floor ((Nat.card V : ℝ) ^ ε)) := by
  obtain ⟨N, hN, hb⟩ := HasSubpolyChromatic.colorable_of_iso hsub hε
  exact ⟨N, hN, fun e hcard hG₀ hcf ↦ hb e hcard ⟨hG₀, hcf.comap e.isContained'⟩⟩

/-- Extended-natural chromatic-number bound from `HasSubpolyTriangleFreeChromatic`. -/
theorem HasSubpolyTriangleFreeChromatic.chromaticNumber_le {X : GraphClass}
    (hsub : HasSubpolyTriangleFreeChromatic X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → X G → G.CliqueFree 3 →
      G.chromaticNumber ≤ (Nat.floor ((Nat.card V : ℝ) ^ ε) : ℕ∞) := by
  obtain ⟨N, hN, hb⟩ := HasSubpolyChromatic.colorable hsub hε
  exact ⟨N, hN, fun G hcard hG hcf ↦ (hb G hcard ⟨hG, hcf⟩).chromaticNumber_le⟩

/-- Real-valued chromatic-number bound from `HasSubpolyTriangleFreeChromatic`. -/
theorem HasSubpolyTriangleFreeChromatic.chromaticNumber_toNat_le {X : GraphClass}
    (hsub : HasSubpolyTriangleFreeChromatic X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → X G → G.CliqueFree 3 →
      (G.chromaticNumber.toNat : ℝ) ≤ (Nat.card V : ℝ) ^ ε :=
  (hasSubpolyTriangleFreeChromatic_iff_toNat_le X).mp hsub ε hε

lemma HasSubpolyTriangleFreeChromatic.mono {X Y : GraphClass}
    (hY : HasSubpolyTriangleFreeChromatic Y) (hXY : X.Subset Y) :
    HasSubpolyTriangleFreeChromatic X :=
  HasSubpolyChromatic.mono hY fun _ G hG ↦ ⟨hXY G hG.1, hG.2⟩

lemma HasSubpolyChromatic.hasSubpolyTriangleFreeChromatic {X : GraphClass}
    (hX : HasSubpolyChromatic X) : HasSubpolyTriangleFreeChromatic X :=
  hX.mono (GraphClass.inter_subset_left X _)

private lemma isHereditaryGraphClass_cliqueFree (k : ℕ) :
    IsHereditaryGraphClass (fun ⦃_⦄ G ↦ G.CliqueFree k) :=
  ⟨fun _ _ _ _ e hG ↦ hG.comap e.isContained',
    fun _ _ s hG ↦ hG.comap (Embedding.induce s).isContained⟩

/-- **Unconditional polylogarithmic-IS to subpolynomial-chromatic transfer.** If a hereditary
graph class `X` satisfies a uniform polylogarithmic independence-number lower bound
$\alpha(G) \ge |V(G)| / (c (\log_2 |V(G)|)^e)$ for some $c > 0$ and $e \in \mathbb{N}$ on all
finite graphs in `X` with $|V(G)| \ge 2$, then `X` has subpolynomial chromatic number. -/
theorem hasSubpolyChromatic_of_polylog_indepNum {X : GraphClass} (hX : IsHereditaryGraphClass X)
    {c : ℝ} (hc : 0 < c) (e : ℕ)
    (hα : ∀ (V : Type) [Finite V] (G : SimpleGraph V), 2 ≤ Nat.card V → X G →
      (Nat.card V : ℝ) / (c * (Real.logb 2 (Nat.card V)) ^ e) ≤ (G.indepNum : ℝ)) :
    HasSubpolyChromatic X := by
  intro ε hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℝ := c / (Real.log 2) ^ e
  have hM_pos : 0 < M := div_pos hc (pow_pos hlog2_pos e)
  have ho := (Asymptotics.isLittleO_iff.mp
    (isLittleO_log_rpow_rpow_atTop ((e + 1 : ℕ) : ℝ) hε)) (show 0 < 1 / (2 * M) by positivity)
  have hrpow := (_root_.tendsto_rpow_atTop hε).eventually (Filter.eventually_ge_atTop (4 : ℝ))
  have hge2 := Filter.eventually_ge_atTop (2 : ℝ)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (ho.and (hrpow.and hge2))
  let N : ℕ := max 2 (Nat.ceil X₀)
  refine ⟨N, by omega, fun V _ G hcard hG ↦ ?_⟩
  have hn_ge2 : 2 ≤ Nat.card V := (le_max_left 2 _).trans hcard
  have hcol := colorable_of_forall_polylog_indepNum hn_ge2 hc e fun T hT ↦
    hα ↥T (G.induce T) hT (hX.induce G T hG)
  have hx_ge : X₀ ≤ (Nat.card V : ℝ) :=
    (Nat.le_ceil X₀).trans (by exact_mod_cast (le_max_right 2 (Nat.ceil X₀)).trans hcard)
  obtain ⟨ho_x, hrpow_x, hx2⟩ := hX₀ (Nat.card V : ℝ) hx_ge
  have hlogx_pos : 0 < Real.log (Nat.card V : ℝ) := Real.log_pos (by linarith)
  have hx_pos : (0 : ℝ) < (Nat.card V : ℝ) := by linarith
  have hrpow_pos : 0 < (Nat.card V : ℝ) ^ ε := Real.rpow_pos_of_pos hx_pos ε
  have ho_real : (Real.log (Nat.card V : ℝ)) ^ (e + 1) ≤
      (1 / (2 * M)) * (Nat.card V : ℝ) ^ ε := by
    rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlogx_pos.le _),
      Real.norm_of_nonneg hrpow_pos.le] at ho_x
    exact ho_x
  have hterm_eq : c * Real.log 2 * (Real.logb 2 (Nat.card V : ℝ)) ^ (e + 1) =
      M * (Real.log (Nat.card V : ℝ)) ^ (e + 1) := by
    simp only [Real.logb, div_pow]
    have hne : Real.log 2 ≠ 0 := hlog2_pos.ne'
    dsimp [M]; rw [pow_succ (Real.log 2) e]; field_simp [hne]
  have hterm_nn : 0 ≤ c * Real.log 2 * (Real.logb 2 (Nat.card V : ℝ)) ^ (e + 1) := by
    rw [hterm_eq]; exact mul_nonneg hM_pos.le (pow_nonneg hlogx_pos.le _)
  have hbound : c * Real.log 2 * (Real.logb 2 (Nat.card V : ℝ)) ^ (e + 1) + 2 ≤
      (Nat.card V : ℝ) ^ ε := by
    have hmul : M * (Real.log (Nat.card V : ℝ)) ^ (e + 1) ≤ (1 / 2) * (Nat.card V : ℝ) ^ ε := by
      calc M * (Real.log (Nat.card V : ℝ)) ^ (e + 1)
          ≤ M * ((1 / (2 * M)) * (Nat.card V : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left ho_real hM_pos.le
        _ = (1 / 2) * (Nat.card V : ℝ) ^ ε := by field_simp [hM_pos.ne']
    linarith [hterm_eq, hrpow_x]
  have hfloor_le : Nat.floor (c * Real.log 2 * (Real.logb 2 (Nat.card V : ℝ)) ^ (e + 1)) + 2 ≤
      Nat.floor ((Nat.card V : ℝ) ^ ε) := by
    rw [Nat.le_floor_iff hrpow_pos.le]
    push_cast
    linarith [Nat.floor_le hterm_nn]
  exact hcol.mono hfloor_le

/-- **Triangle-free polylogarithmic-IS to subpolynomial-chromatic transfer.** If a hereditary
graph class `X` satisfies a uniform polylogarithmic independence-number lower bound
$\alpha(G) \ge |V(G)| / (c (\log_2 |V(G)|)^e)$ ($c > 0$) on all finite triangle-free graphs in `X`
with $|V(G)| \ge 2$, then `X` has subpolynomial triangle-free chromatic number. -/
theorem hasSubpolyTriangleFreeChromatic_of_polylog_indepNum {X : GraphClass}
    (hX : IsHereditaryGraphClass X) {c : ℝ} (hc : 0 < c) (e : ℕ)
    (hα : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      2 ≤ Nat.card V → X G → G.CliqueFree 3 →
      (Nat.card V : ℝ) / (c * (Real.logb 2 (Nat.card V)) ^ e) ≤ (G.indepNum : ℝ)) :
    HasSubpolyTriangleFreeChromatic X :=
  hasSubpolyChromatic_of_polylog_indepNum (hX.inter (isHereditaryGraphClass_cliqueFree 3)) hc e
    fun V _ G hcard hG ↦ hα V G hcard hG.1 hG.2

end SubpolynomialChromatic

/-! ### 3. Biclique Number, Degeneracy-Boundedness, and the Du–McCarty Conjecture -/

section BicliqueAndDuMcCarty

variable {V W : Type*}

/-- The **biclique number** $\tau(G)$ of a simple graph `G`: the largest $t \in \mathbb{N}$ such
that the balanced complete bipartite graph $K_{t, t}$ is a subgraph of `G`. -/
@[expose]
noncomputable def bicliqueNum (G : SimpleGraph V) : ℕ :=
  sSup {t : ℕ | completeBipartiteGraph (Fin t) (Fin t) ⊑ G}

lemma bicliqueNum_def (G : SimpleGraph V) :
    G.bicliqueNum = sSup {t : ℕ | completeBipartiteGraph (Fin t) (Fin t) ⊑ G} := rfl

private lemma copy_completeBipartiteGraph_zero (G : SimpleGraph V) :
    completeBipartiteGraph (Fin 0) (Fin 0) ⊑ G :=
  ⟨⟨⟨isEmptyElim, fun {a} ↦ isEmptyElim a⟩, fun {a} ↦ isEmptyElim a⟩⟩

/-- On a finite graph, containing $K_{t, t}$ implies $2t \le |V(G)|$. -/
lemma mul_two_le_natCard_of_completeBipartiteGraph_isContained [Finite V] {G : SimpleGraph V}
    {t : ℕ} (h : completeBipartiteGraph (Fin t) (Fin t) ⊑ G) : t * 2 ≤ Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨left, right, hleft, hright, hcomp⟩ := completeBipartiteGraph_isContained_iff.mp h
  have hdisj : Disjoint left right := Finset.disjoint_left.mpr fun v hvl hvr ↦
    G.loopless.irrefl v (hcomp hvl hvr)
  calc t * 2 = t + t := Nat.mul_two t
    _ = Fintype.card (Fin t) + Fintype.card (Fin t) := by rw [Fintype.card_fin]
    _ = left.card + right.card := by rw [hleft, hright]
    _ = (left ∪ right).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _
    _ = Nat.card V := Nat.card_eq_fintype_card.symm

lemma bddAbove_completeBipartiteGraph_isContained [Finite V] (G : SimpleGraph V) :
    BddAbove {t : ℕ | completeBipartiteGraph (Fin t) (Fin t) ⊑ G} :=
  ⟨Nat.card V, fun _ ht ↦
    (Nat.le_mul_of_pos_right _ (by omega : 0 < 2)).trans
      (mul_two_le_natCard_of_completeBipartiteGraph_isContained ht)⟩

/-- Every finite graph contains a copy of $K_{\tau(G), \tau(G)}$. -/
theorem isContained_completeBipartiteGraph_bicliqueNum [Finite V] (G : SimpleGraph V) :
    completeBipartiteGraph (Fin G.bicliqueNum) (Fin G.bicliqueNum) ⊑ G :=
  Nat.sSup_mem ⟨0, copy_completeBipartiteGraph_zero G⟩
    (bddAbove_completeBipartiteGraph_isContained G)

/-- For every finite graph $G$, $2\tau(G) \le |V(G)|$. -/
theorem two_mul_bicliqueNum_le_natCard [Finite V] (G : SimpleGraph V) :
    2 * G.bicliqueNum ≤ Nat.card V := by
  rw [Nat.mul_comm]
  exact mul_two_le_natCard_of_completeBipartiteGraph_isContained
    (isContained_completeBipartiteGraph_bicliqueNum G)

/-- A finite graph $G$ contains $K_{t, t}$ if and only if $t \le \tau(G)$. -/
theorem completeBipartiteGraph_isContained_iff_le_bicliqueNum [Finite V] {G : SimpleGraph V}
    {t : ℕ} : completeBipartiteGraph (Fin t) (Fin t) ⊑ G ↔ t ≤ G.bicliqueNum := by
  refine ⟨fun h ↦ le_csSup (bddAbove_completeBipartiteGraph_isContained G) h, fun h ↦ ?_⟩
  let f : Fin t ⊕ Fin t ↪ Fin G.bicliqueNum ⊕ Fin G.bicliqueNum :=
    ⟨Sum.map (Fin.castLE h) (Fin.castLE h),
      Sum.map_injective.mpr ⟨Fin.castLE_injective h, Fin.castLE_injective h⟩⟩
  let φ : completeBipartiteGraph (Fin t) (Fin t) ⊑
      completeBipartiteGraph (Fin G.bicliqueNum) (Fin G.bicliqueNum) :=
    ⟨⟨f.toFun, fun {u v} hadj ↦ by
        rcases u with i | i <;> rcases v with j | j <;> simp_all [f]⟩,
      f.injective⟩
  exact φ.trans (isContained_completeBipartiteGraph_bicliqueNum G)

lemma bicliqueNum_le_of_isContained [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G ⊑ H) : G.bicliqueNum ≤ H.bicliqueNum :=
  csSup_le ⟨0, copy_completeBipartiteGraph_zero G⟩ fun _ ht ↦
    le_csSup (bddAbove_completeBipartiteGraph_isContained H) (ht.trans h)

lemma bicliqueNum_le_of_embedding [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) : G.bicliqueNum ≤ H.bicliqueNum :=
  bicliqueNum_le_of_isContained f.isContained

lemma bicliqueNum_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).bicliqueNum ≤ G.bicliqueNum :=
  bicliqueNum_le_of_embedding (Embedding.induce s)

lemma bicliqueNum_mono [Finite V] {G H : SimpleGraph V} (h : G ≤ H) :
    G.bicliqueNum ≤ H.bicliqueNum :=
  bicliqueNum_le_of_isContained ⟨Hom.ofLE h, Function.injective_id⟩

/-- Graph isomorphisms preserve the biclique number on arbitrary vertex types. -/
theorem Iso.bicliqueNum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.bicliqueNum = H.bicliqueNum := by
  simp only [bicliqueNum]
  congr 1; ext t
  exact ⟨fun h ↦ h.trans e.isContained, fun h ↦ h.trans e.isContained'⟩

/-- Every graph on an empty vertex type has biclique number `0`. -/
@[simp]
theorem bicliqueNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.bicliqueNum = 0 := by
  have h := two_mul_bicliqueNum_le_natCard G
  simp only [Nat.card_of_isEmpty] at h
  omega

/-- Every edgeless graph has biclique number `0`. -/
@[simp]
theorem bicliqueNum_bot : (⊥ : SimpleGraph V).bicliqueNum = 0 := by
  refine Nat.eq_zero_of_le_zero (csSup_le ⟨0, copy_completeBipartiteGraph_zero ⊥⟩ fun t ht ↦ ?_)
  by_contra! ht_pos
  obtain ⟨f⟩ := ht
  have hadj : (completeBipartiteGraph (Fin t) (Fin t)).Adj
      (Sum.inl ⟨0, ht_pos⟩) (Sum.inr ⟨0, ht_pos⟩) := by simp
  exact f.toHom.map_adj hadj

/-- The complete graph on a finite vertex type $V$ has biclique number $\lfloor |V| / 2 \rfloor$. -/
theorem bicliqueNum_top_of_finite [Finite V] :
    (⊤ : SimpleGraph V).bicliqueNum = Nat.card V / 2 := by
  refine le_antisymm ?_ ?_
  · have h := two_mul_bicliqueNum_le_natCard (⊤ : SimpleGraph V)
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by omega)
  · rw [← completeBipartiteGraph_isContained_iff_le_bicliqueNum]
    have : Fintype V := Fintype.ofFinite V
    have hcard : Fintype.card (Fin (Nat.card V / 2) ⊕ Fin (Nat.card V / 2)) ≤ Fintype.card V := by
      simp [Fintype.card_sum, Nat.card_eq_fintype_card]; omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
    exact ⟨⟨f.toFun, fun {u v} hadj ↦ f.injective.ne ((completeBipartiteGraph _ _).ne_of_adj hadj)⟩,
      f.injective⟩

/-- A graph class `X` is **degeneracy-bounded with function `f`** if every finite graph $G \in X$
has degeneracy at most $f(\tau(G))$. -/
@[expose]
def HasDegeneracyBoundWith (X : GraphClass) (f : ℕ → ℕ) : Prop :=
  ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.degeneracy ≤ f G.bicliqueNum

lemma hasDegeneracyBoundWith_def (X : GraphClass) (f : ℕ → ℕ) :
    HasDegeneracyBoundWith X f ↔
      ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.degeneracy ≤ f G.bicliqueNum := Iff.rfl

/-- For an isomorphism-closed graph class `X`, `HasDegeneracyBoundWith X f` reduces to graphs on
`Fin n`. -/
theorem hasDegeneracyBoundWith_iff_forall_fin {X : GraphClass} (hX : IsGraphClass X)
    (f : ℕ → ℕ) :
    HasDegeneracyBoundWith X f ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), X G → G.degeneracy ≤ f G.bicliqueNum := by
  refine ⟨fun h n G hG ↦ h G hG, fun h V _ G hG ↦ ?_⟩
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
  have hb := h (Nat.card V) (G.comap e.symm) (hX iso.symm hG)
  rwa [iso.degeneracy_eq, iso.bicliqueNum_eq] at hb

lemma HasDegeneracyBoundWith.degeneracy_le {X : GraphClass} {f : ℕ → ℕ}
    (hf : HasDegeneracyBoundWith X f) {V : Type} [Finite V] {G : SimpleGraph V} (hG : X G) :
    G.degeneracy ≤ f G.bicliqueNum :=
  hf G hG

lemma HasDegeneracyBoundWith.degeneracy_le_of_iso {X : GraphClass} {f : ℕ → ℕ}
    (hf : HasDegeneracyBoundWith X f) {V : Type*} {V₀ : Type} [Finite V₀]
    {G : SimpleGraph V} {G₀ : SimpleGraph V₀} (e : G ≃g G₀) (hG₀ : X G₀) :
    G.degeneracy ≤ f G.bicliqueNum := by
  rw [e.degeneracy_eq, e.bicliqueNum_eq]
  exact hf G₀ hG₀

lemma HasDegeneracyBoundWith.mono {X Y : GraphClass} {f : ℕ → ℕ}
    (hY : HasDegeneracyBoundWith Y f) (hXY : X.Subset Y) : HasDegeneracyBoundWith X f :=
  fun _ _ G hG ↦ hY G (hXY G hG)

lemma HasDegeneracyBoundWith.mono_right {X : GraphClass} {f g : ℕ → ℕ}
    (hf : HasDegeneracyBoundWith X f) (hfg : ∀ t, f t ≤ g t) : HasDegeneracyBoundWith X g :=
  fun _ _ G hG ↦ (hf G hG).trans (hfg G.bicliqueNum)

/-- A graph class `X` is **degeneracy-bounded** if there exists $f : \mathbb{N} \to \mathbb{N}$
such that every finite graph $G \in X$ has degeneracy at most $f(\tau(G))$. -/
@[expose]
def HasDegeneracyBound (X : GraphClass) : Prop :=
  ∃ f : ℕ → ℕ, HasDegeneracyBoundWith X f

lemma hasDegeneracyBound_def (X : GraphClass) :
    HasDegeneracyBound X ↔ ∃ f : ℕ → ℕ, HasDegeneracyBoundWith X f := Iff.rfl

/-- For an isomorphism-closed graph class `X`, `HasDegeneracyBound X` reduces to graphs on
`Fin n`. -/
theorem hasDegeneracyBound_iff_forall_fin {X : GraphClass} (hX : IsGraphClass X) :
    HasDegeneracyBound X ↔
      ∃ f : ℕ → ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), X G → G.degeneracy ≤ f G.bicliqueNum :=
  exists_congr fun f ↦ hasDegeneracyBoundWith_iff_forall_fin hX f

lemma HasDegeneracyBound.mono {X Y : GraphClass} (hY : HasDegeneracyBound Y) (hXY : X.Subset Y) :
    HasDegeneracyBound X :=
  let ⟨f, hf⟩ := hY; ⟨f, hf.mono hXY⟩

/-- The **Du–McCarty Conjecture** asserts that every degeneracy-bounded hereditary graph class has
subpolynomial triangle-free chromatic number. -/
@[expose]
def DuMcCartyConjecture : Prop :=
  ∀ X : GraphClass, IsHereditaryGraphClass X → HasDegeneracyBound X →
    HasSubpolyTriangleFreeChromatic X

lemma duMcCartyConjecture_def :
    DuMcCartyConjecture ↔
      ∀ X : GraphClass, IsHereditaryGraphClass X → HasDegeneracyBound X →
        HasSubpolyTriangleFreeChromatic X := Iff.rfl

/-- Expanded equivalence for `DuMcCartyConjecture`. -/
theorem duMcCartyConjecture_iff :
    DuMcCartyConjecture ↔
      ∀ X : GraphClass, IsHereditaryGraphClass X →
        (∃ f : ℕ → ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
          X G → G.degeneracy ≤ f G.bicliqueNum) →
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type) [Finite V] (G : SimpleGraph V),
          N ≤ Nat.card V → X G → G.CliqueFree 3 →
          G.Colorable (Nat.floor ((Nat.card V : ℝ) ^ ε)) := by
  simp only [duMcCartyConjecture_def, hasDegeneracyBound_def, hasDegeneracyBoundWith_def,
    hasSubpolyTriangleFreeChromatic_iff]

lemma DuMcCartyConjecture.hasSubpolyTriangleFreeChromatic (hDM : DuMcCartyConjecture)
    {X : GraphClass} (hX : IsHereditaryGraphClass X) (hdeg : HasDegeneracyBound X) :
    HasSubpolyTriangleFreeChromatic X :=
  hDM X hX hdeg

/-- Conditional subpolynomial colorability of triangle-free graphs in a degeneracy-bounded
hereditary class assuming `DuMcCartyConjecture`. -/
theorem DuMcCartyConjecture.colorable (hDM : DuMcCartyConjecture) {X : GraphClass}
    (hX : IsHereditaryGraphClass X) (hdeg : HasDegeneracyBound X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → X G → G.CliqueFree 3 → G.Colorable (Nat.floor ((Nat.card V : ℝ) ^ ε)) :=
  (hDM X hX hdeg).colorable hε

/-- Conditional extended-natural chromatic-number bound assuming `DuMcCartyConjecture`. -/
theorem DuMcCartyConjecture.chromaticNumber_le (hDM : DuMcCartyConjecture) {X : GraphClass}
    (hX : IsHereditaryGraphClass X) (hdeg : HasDegeneracyBound X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → X G → G.CliqueFree 3 →
      G.chromaticNumber ≤ (Nat.floor ((Nat.card V : ℝ) ^ ε) : ℕ∞) :=
  (hDM X hX hdeg).chromaticNumber_le hε

/-- Conditional real chromatic-number bound assuming `DuMcCartyConjecture`. -/
theorem DuMcCartyConjecture.chromaticNumber_toNat_le (hDM : DuMcCartyConjecture) {X : GraphClass}
    (hX : IsHereditaryGraphClass X) (hdeg : HasDegeneracyBound X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → X G → G.CliqueFree 3 →
      (G.chromaticNumber.toNat : ℝ) ≤ (Nat.card V : ℝ) ^ ε :=
  (hDM X hX hdeg).chromaticNumber_toNat_le hε

end BicliqueAndDuMcCarty

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive biclique-number witness on `Fin 4`: $\tau(K_4) = 2$. -/
theorem bicliqueNum_top_fin_four : (⊤ : SimpleGraph (Fin 4)).bicliqueNum = 2 := by
  rw [bicliqueNum_top_of_finite, Nat.card_fin]

/-- Zero biclique-number witness on nontrivial `Fin 2`: $\tau(\overline{K_2}) = 0$. -/
theorem bicliqueNum_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).bicliqueNum = 0 :=
  bicliqueNum_bot

/-- Positive witness for `HasSubpolyChromatic`: the class of edgeless graphs has subpolynomial
chromatic number. -/
theorem hasSubpolyChromatic_botClass : HasSubpolyChromatic (fun ⦃_⦄ G ↦ G = ⊥) := by
  intro ε hε
  refine ⟨1, le_rfl, fun V _ G hcard hG ↦ ?_⟩
  subst hG
  have h1 : 1 ≤ Nat.floor ((Nat.card V : ℝ) ^ ε) := by
    rw [Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _), Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hcard) hε.le
  exact (by simp : (⊥ : SimpleGraph V).Colorable 1).mono h1

/-- Positive witness for `HasSubpolyTriangleFreeChromatic`: the class of edgeless graphs has
subpolynomial triangle-free chromatic number. -/
theorem hasSubpolyTriangleFreeChromatic_botClass :
    HasSubpolyTriangleFreeChromatic (fun ⦃_⦄ G ↦ G = ⊥) :=
  hasSubpolyChromatic_botClass.hasSubpolyTriangleFreeChromatic

/-- Negative witness for `HasSubpolyChromatic`: the universal class of all graphs does not have
subpolynomial chromatic number, witnessed by complete graphs $K_n$. -/
theorem not_hasSubpolyChromatic_univ : ¬ HasSubpolyChromatic (fun ⦃_⦄ _ ↦ True) := by
  intro h
  obtain ⟨N, _, hb⟩ := h (1 / 2) (by norm_num)
  let n : ℕ := max N 2
  have hcol := hb (Fin n) (⊤ : SimpleGraph (Fin n)) (by rw [Nat.card_fin]; exact le_max_left N 2)
    trivial
  have hle : n ≤ Nat.floor ((n : ℝ) ^ (1 / 2 : ℝ)) := by
    have hχ := hcol.chromaticNumber_le
    rw [chromaticNumber_top, Fintype.card_fin, Nat.cast_le] at hχ
    simpa [Nat.card_fin] using hχ
  have hreal : (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc (n : ℝ) ≤ (Nat.floor ((n : ℝ) ^ (1 / 2 : ℝ)) : ℝ) := by exact_mod_cast hle
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlt : (n : ℝ) ^ (1 / 2 : ℝ) < (n : ℝ) := by
    calc (n : ℝ) ^ (1 / 2 : ℝ) < (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hn1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  linarith

/-- Positive witness for `HasDegeneracyBoundWith`: the nontrivial class of acyclic graphs is
uniformly $1$-degenerate. -/
theorem hasDegeneracyBoundWith_isAcyclic :
    HasDegeneracyBoundWith (fun ⦃_⦄ G ↦ G.IsAcyclic) (fun _ ↦ 1) :=
  fun _ _ _ hG ↦ hG.degeneracy_le_one

/-- Positive witness for `HasDegeneracyBound`: the class of acyclic graphs is degeneracy-bounded. -/
theorem hasDegeneracyBound_isAcyclic :
    HasDegeneracyBound (fun ⦃_⦄ G ↦ G.IsAcyclic) :=
  ⟨fun _ ↦ 1, hasDegeneracyBoundWith_isAcyclic⟩

/-- Negative witness for `HasDegeneracyBoundWith`: the universal class is not $0$-degeneracy
bounded, witnessed by $K_2$ on `Fin 2`. -/
theorem not_hasDegeneracyBoundWith_zero_univ :
    ¬ HasDegeneracyBoundWith (fun ⦃_⦄ _ ↦ True) (fun _ ↦ 0) := by
  intro h
  have hle := h (⊤ : SimpleGraph (Fin 2)) trivial
  rw [degeneracy_top_of_finite, Nat.card_fin] at hle
  dsimp only at hle
  omega

end Witnesses

end SimpleGraph
