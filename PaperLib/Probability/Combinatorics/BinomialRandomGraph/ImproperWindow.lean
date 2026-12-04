module

public import PaperLib.Combinatorics.SimpleGraph.GlobalImproperColoring
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.ImproperTilt
public import PaperLib.Probability.Concentration.BernoulliRate

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeConcentration
import PaperLib.Probability.Concentration.Martingale.McDiarmid
import Mathlib.Data.Nat.Choose.Cast

/-!
# Tilted Edge-Disjoint Alteration on Vertex Windows for Improper Coloring

Establishes the finite-window concentration inequality
(`PaperLib.SimpleGraph.improper_window_localStable_bound`) underlying Kang and McDiarmid's upper
bound on `(G.improperChromaticNumber (t n)).toNat` when `t n / log n → τ > 0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph Topology

namespace PaperLib.SimpleGraph

/-! ### 1. Combinatorial Overlap Ratios and Pair Correlation Regimes -/

section OverlapCorrelation

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s₁ ∪ s₂, f x) ≤ (∑ x ∈ s₁, f x) + (∑ x ∈ s₂, f x) := by
  have hun : s₁ ∪ s₂ = s₁ ∪ (s₂ \ s₁) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; by_cases h : x ∈ s₁ <;> simp [h]
  rw [hun, Finset.sum_union disjoint_sdiff_self_right]
  have hsub : (∑ x ∈ s₂ \ s₁, f x) ≤ ∑ x ∈ s₂, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ ↦ hf x
  linarith

private lemma choose_sub_mul_pow_le_aux {m k ℓ : ℕ} (hℓk : ℓ ≤ k) (hkm : k ≤ m) :
    (m - k).choose (k - ℓ) * (m - k) ^ ℓ ≤ m.choose k * k ^ ℓ := by
  have hsucc_df : ∀ a b : ℕ, (a + 1).descFactorial (b + 1) = (a + 1) * a.descFactorial b := by
    intro a b; induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.descFactorial_succ, ih, Nat.descFactorial_succ,
        show a + 1 - (b + 1) = a - b by omega]; ring
  have hdf_mono : ∀ {a b : ℕ}, a ≤ b → ∀ r, a.descFactorial r ≤ b.descFactorial r := by
    intro a b hab r; induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      exact Nat.mul_le_mul (Nat.sub_le_sub_right hab r) ih
  have hfac_pow : ∀ {a b : ℕ}, b ≤ a → a.factorial ≤ a ^ b * (a - b).factorial := by
    intro a b hba; induction b generalizing a with
    | zero => simp
    | succ j ih =>
      cases a with
      | zero => omega
      | succ r =>
        rw [show r + 1 - (j + 1) = r - j by omega, Nat.factorial_succ, pow_succ']
        calc (r + 1) * r.factorial ≤ (r + 1) * (r ^ j * (r - j).factorial) :=
              Nat.mul_le_mul_left _ (ih (by omega))
          _ ≤ (r + 1) * ((r + 1) ^ j * (r - j).factorial) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
                (Nat.pow_le_pow_left (Nat.le_succ r) j))
          _ = (r + 1) * (r + 1) ^ j * (r - j).factorial := by ring
  have hsub_df : ∀ {M K L : ℕ}, L ≤ K → K ≤ M →
      (M - K) ^ L * (M - K).descFactorial (K - L) ≤ M.descFactorial K := by
    intro M K L hLK hKM; induction L generalizing M K with
    | zero => simp only [pow_zero, one_mul, Nat.sub_zero]; exact hdf_mono (Nat.sub_le M K) K
    | succ j ih =>
      rcases Nat.eq_zero_or_pos (M - K) with h0 | _
      · rw [h0, zero_pow (Nat.succ_ne_zero j), zero_mul]; exact Nat.zero_le _
      · cases K with
        | zero => omega
        | succ r =>
          cases M with
          | zero => omega
          | succ m' =>
            rw [show m' + 1 - (r + 1) = m' - r by omega,
              show r + 1 - (j + 1) = r - j by omega, pow_succ', hsucc_df]
            calc (m' - r) * (m' - r) ^ j * (m' - r).descFactorial (r - j)
                = (m' - r) * ((m' - r) ^ j * (m' - r).descFactorial (r - j)) := by ring
              _ ≤ (m' + 1) * m'.descFactorial r :=
                  Nat.mul_le_mul (by omega) (ih (by omega) (by omega))
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos (k - ℓ))
  calc (m - k).choose (k - ℓ) * (m - k) ^ ℓ * (k - ℓ).factorial
      = (m - k) ^ ℓ * ((k - ℓ).factorial * (m - k).choose (k - ℓ)) := by ring
    _ = (m - k) ^ ℓ * (m - k).descFactorial (k - ℓ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ m.descFactorial k := hsub_df hℓk hkm
    _ = m.choose k * k.factorial := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    _ ≤ m.choose k * (k ^ ℓ * (k - ℓ).factorial) :=
        Nat.mul_le_mul_left _ (hfac_pow hℓk)
    _ = m.choose k * k ^ ℓ * (k - ℓ).factorial := by ring

private lemma choose_le_pow_aux (a b : ℕ) : a.choose b ≤ a ^ b := by
  calc a.choose b ≤ b.factorial * a.choose b :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)
    _ = a.descFactorial b := (Nat.descFactorial_eq_factorial_mul_choose a b).symm
    _ ≤ a ^ b := Nat.descFactorial_le_pow a b

private lemma card_inter_powersetCard_eq_aux {V : Type*} [DecidableEq V] {W K₁ : Finset V}
    {k' ℓ : ℕ} (hK₁ : K₁ ∈ W.powersetCard k') (hℓ : ℓ ≤ k') :
    #((W.powersetCard k').filter fun K₂ ↦ #(K₁ ∩ K₂) = ℓ) =
      k'.choose ℓ * (#W - k').choose (k' - ℓ) := by
  obtain ⟨hK₁W, hK₁c⟩ := Finset.mem_powersetCard.mp hK₁
  let P₁ := K₁.powersetCard ℓ
  let P₂ := (W \ K₁).powersetCard (k' - ℓ)
  have hcard1 : #P₁ = k'.choose ℓ := by rw [Finset.card_powersetCard, hK₁c]
  have hcard2 : #P₂ = (#W - k').choose (k' - ℓ) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hK₁W, hK₁c]
  rw [← hcard1, ← hcard2, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ ↦ p.1 ∪ p.2)
    (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun K₂ hK₂ ↦ ?_)
  · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨h1sub, h1c⟩ := Finset.mem_powersetCard.mp hp1
    obtain ⟨h2sub, h2c⟩ := Finset.mem_powersetCard.mp hp2
    have hdisj : Disjoint p.1 p.2 := Disjoint.mono h1sub h2sub disjoint_sdiff_self_right
    have hun_sub : p.1 ∪ p.2 ⊆ W :=
      Finset.union_subset (h1sub.trans hK₁W) (h2sub.trans Finset.sdiff_subset)
    have hun_c : #(p.1 ∪ p.2) = k' := by
      rw [Finset.card_union_of_disjoint hdisj, h1c, h2c]; omega
    have hinter : K₁ ∩ (p.1 ∪ p.2) = p.1 := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      refine ⟨fun ⟨hxK, hxU⟩ ↦ hxU.elim id fun hx2 ↦
        False.elim ((Finset.mem_sdiff.mp (h2sub hx2)).2 hxK),
        fun hx1 ↦ ⟨h1sub hx1, Or.inl hx1⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hun_sub, hun_c⟩,
      by rw [hinter, h1c]⟩
  · obtain ⟨hp1_1, hp1_2⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hp2_1, hp2_2⟩ := Finset.mem_product.mp hp₂
    have h1sub1 := (Finset.mem_powersetCard.mp hp1_1).1
    have h1sub2 := (Finset.mem_powersetCard.mp hp1_2).1
    have h2sub1 := (Finset.mem_powersetCard.mp hp2_1).1
    have h2sub2 := (Finset.mem_powersetCard.mp hp2_2).1
    have hf1 : p₁.1 = K₁ ∩ (p₁.1 ∪ p₁.2) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun hx ↦ ⟨h1sub1 hx, Or.inl hx⟩,
        fun ⟨hxK, h⟩ ↦ h.elim id fun hx2 ↦ False.elim ((Finset.mem_sdiff.mp (h1sub2 hx2)).2 hxK)⟩
    have hf2 : p₂.1 = K₁ ∩ (p₂.1 ∪ p₂.2) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun hx ↦ ⟨h2sub1 hx, Or.inl hx⟩,
        fun ⟨hxK, h⟩ ↦ h.elim id fun hx2 ↦ False.elim ((Finset.mem_sdiff.mp (h2sub2 hx2)).2 hxK)⟩
    have hs1 : p₁.2 = (p₁.1 ∪ p₁.2) \ K₁ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun hx ↦ ⟨Or.inr hx, (Finset.mem_sdiff.mp (h1sub2 hx)).2⟩,
        fun ⟨h, hnot⟩ ↦ h.elim (fun hx1 ↦ False.elim (hnot (h1sub1 hx1))) id⟩
    have hs2 : p₂.2 = (p₂.1 ∪ p₂.2) \ K₁ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun hx ↦ ⟨Or.inr hx, (Finset.mem_sdiff.mp (h2sub2 hx)).2⟩,
        fun ⟨h, hnot⟩ ↦ h.elim (fun hx1 ↦ False.elim (hnot (h2sub1 hx1))) id⟩
    exact Prod.ext (by rw [hf1, hf2, heq]) (by rw [hs1, hs2, heq])
  · obtain ⟨hK₂p, hK₂i⟩ := Finset.mem_filter.mp hK₂
    obtain ⟨hK₂W, hK₂c⟩ := Finset.mem_powersetCard.mp hK₂p
    refine ⟨(K₁ ∩ K₂, K₂ \ K₁), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.inter_subset_left, hK₂i⟩, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · exact Finset.sdiff_subset_sdiff hK₂W (Finset.Subset.refl K₁)
    · dsimp only
      have hc := Finset.card_inter_add_card_sdiff K₂ K₁
      rw [Finset.inter_comm, hK₂i, hK₂c] at hc; omega
    · dsimp only
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim And.right And.left,
        fun hx ↦ by by_cases hxK : x ∈ K₁; exacts [Or.inl ⟨hxK, hx⟩, Or.inr ⟨hx, hxK⟩]⟩

private lemma prob_goodSubgraph_inter_le_regime1 {n k' t_val : ℕ}
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {q α₀ η₂ : ℝ} {A B : Finset (Fin n)} (hAc : #A = k') (hBc : #B = k') :
    let π_star := (G(Fin k', p)).real {H | isGoodModel k' t_val q α₀ η₂ H}
    (G(Fin n, p)).real {G : _root_.SimpleGraph (Fin n) |
      goodSubgraph t_val q α₀ η₂ A G ∧ goodSubgraph t_val q α₀ η₂ B G} ≤
      (min (p : ℝ) (1 - (p : ℝ)))⁻¹ ^ ((#(A ∩ B)).choose 2) * π_star ^ 2 := by
  classical
  dsimp only
  set π_star := (G(Fin k', p)).real {H | isGoodModel k' t_val q α₀ η₂ H}
  let p_min := min (p : ℝ) (1 - (p : ℝ))
  have hp_min_pos : 0 < p_min := lt_min hp0 (sub_pos.mpr hp1)
  let E_I := cliqueSym2 (A ∩ B)
  let E_2 := cliqueSym2 B \ E_I
  have hsubB : E_I ⊆ cliqueSym2 B := cliqueSym2_mono Finset.inter_subset_right
  have hd_I2 : Disjoint E_I E_2 := disjoint_sdiff_self_right
  have hd_A2 : Disjoint (cliqueSym2 A) E_2 := by
    rw [Finset.disjoint_left]
    intro e heA he2
    obtain ⟨heB, hnI⟩ := Finset.mem_sdiff.mp he2
    exact hnI (by dsimp [E_I]; rw [← cliqueSym2_inter]; exact Finset.mem_inter.mpr ⟨heA, heB⟩)
  let F := cliqueSym2 A ∪ E_2
  have hF_eq : F = cliqueSym2 A ∪ cliqueSym2 B := by
    dsimp [F, E_2, E_I]
    ext e; simp only [Finset.mem_union, Finset.mem_sdiff, ← cliqueSym2_inter, Finset.mem_inter]
    tauto
  have hF_nd : ∀ e ∈ F, ¬ e.IsDiag := by
    rw [hF_eq]
    intro e he
    rcases Finset.mem_union.mp he with h | h <;> exact not_isDiag_of_mem_cliqueSym2 e h
  let P_AB : Finset (Sym2 (Fin n)) → Prop := fun S ↦
    goodEdgePred t_val q α₀ η₂ A (S.filter (· ∈ cliqueSym2 A)) ∧
      goodEdgePred t_val q α₀ η₂ B (S.filter (· ∈ cliqueSym2 B))
  have hset_eq : {G : _root_.SimpleGraph (Fin n) |
      goodSubgraph t_val q α₀ η₂ A G ∧ goodSubgraph t_val q α₀ η₂ B G} =
      {G | P_AB (graphEdgesIn F G)} := by
    ext G
    simp only [Set.mem_ofPred_eq, goodSubgraph_def, P_AB]
    have hA_filt : (graphEdgesIn F G).filter (· ∈ cliqueSym2 A) =
        graphEdgesIn (cliqueSym2 A) G := by
      ext e; simp only [Finset.mem_filter, mem_graphEdgesIn]
      exact ⟨fun ⟨⟨_, heG⟩, heA⟩ ↦ ⟨heA, heG⟩,
        fun ⟨heA, heG⟩ ↦ ⟨⟨Finset.mem_union_left _ heA, heG⟩, heA⟩⟩
    have hB_filt : (graphEdgesIn F G).filter (· ∈ cliqueSym2 B) =
        graphEdgesIn (cliqueSym2 B) G := by
      ext e; simp only [Finset.mem_filter, mem_graphEdgesIn, hF_eq]
      exact ⟨fun ⟨⟨_, heG⟩, heB⟩ ↦ ⟨heB, heG⟩,
        fun ⟨heB, heG⟩ ↦ ⟨⟨Finset.mem_union_right _ heB, heG⟩, heB⟩⟩
    rw [hA_filt, hB_filt]
  rw [hset_eq, binomialRandom_real_local_sum p hF_nd P_AB]
  have hπA : (∑ S₁ ∈ (cliqueSym2 A).powerset.filter (goodEdgePred t_val q α₀ η₂ A),
      cylWeight (p : ℝ) (cliqueSym2 A) S₁) = π_star := by
    rw [← binomialRandom_real_local_sum p (fun e he ↦ not_isDiag_of_mem_cliqueSym2 e he)]
    simp_rw [← goodSubgraph_def]
    exact prob_goodSubgraph_eq p hAc
  have hπB : (∑ S₂ ∈ (cliqueSym2 B).powerset.filter (goodEdgePred t_val q α₀ η₂ B),
      cylWeight (p : ℝ) (cliqueSym2 B) S₂) = π_star := by
    rw [← binomialRandom_real_local_sum p (fun e he ↦ not_isDiag_of_mem_cliqueSym2 e he)]
    simp_rw [← goodSubgraph_def]
    exact prob_goodSubgraph_eq p hBc
  let GA := (cliqueSym2 A).powerset.filter (goodEdgePred t_val q α₀ η₂ A)
  let GB := (cliqueSym2 B).powerset.filter (goodEdgePred t_val q α₀ η₂ B)
  have hcyl_I_ge : ∀ S_I ⊆ E_I, p_min ^ (#(A ∩ B)).choose 2 ≤ cylWeight (p : ℝ) E_I S_I := by
    intro S_I hSI
    rw [cylWeight_def]
    have hcard : #S_I + #(E_I \ S_I) = (#(A ∩ B)).choose 2 := by
      rw [Finset.card_sdiff_of_subset hSI, Nat.add_sub_of_le (Finset.card_le_card hSI),
        card_cliqueSym2]
    rw [← hcard, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hp_min_pos.le (min_le_left _ _) _)
      (pow_le_pow_left₀ hp_min_pos.le (min_le_right _ _) _)
      (by positivity) (pow_nonneg hp0.le _)
  have hpt_S : ∀ S ∈ F.powerset.filter P_AB,
      cylWeight (p : ℝ) F S ≤ p_min⁻¹ ^ (#(A ∩ B)).choose 2 *
        (cylWeight (p : ℝ) (cliqueSym2 A) (S.filter (· ∈ cliqueSym2 A)) *
          cylWeight (p : ℝ) (cliqueSym2 B) (S.filter (· ∈ cliqueSym2 B))) := by
    intro S hS
    have hSF : S ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    let SA := S.filter (· ∈ cliqueSym2 A)
    let SB := S.filter (· ∈ cliqueSym2 B)
    let SI := S.filter (· ∈ E_I)
    let S2 := S.filter (· ∈ E_2)
    have hS_eq : S = SA ∪ S2 := by
      ext e; simp only [SA, S2, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun heS ↦ (Finset.mem_union.mp (hSF heS)).elim
        (fun h ↦ Or.inl ⟨heS, h⟩) (fun h ↦ Or.inr ⟨heS, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hSB_eq : SB = SI ∪ S2 := by
      ext e; simp only [SB, SI, S2, E_2, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨heS, heB⟩ ↦ by
        by_cases heI : e ∈ E_I
        · exact Or.inl ⟨heS, heI⟩
        · exact Or.inr ⟨heS, heB, heI⟩,
        fun h ↦ h.elim (fun ⟨heS, heI⟩ ↦ ⟨heS, hsubB heI⟩)
          (fun ⟨heS, heB, _⟩ ↦ ⟨heS, heB⟩)⟩
    have hB_un : cliqueSym2 B = E_I ∪ E_2 := (Finset.union_sdiff_of_subset hsubB).symm
    have hfacF : cylWeight (p : ℝ) F S = cylWeight (p : ℝ) (cliqueSym2 A) SA *
        cylWeight (p : ℝ) E_2 S2 := by
      dsimp [F]; rw [hS_eq]
      exact cylWeight_union_disjoint (p : ℝ) hd_A2
        (fun _ h ↦ (Finset.mem_filter.mp h).2) (fun _ h ↦ (Finset.mem_filter.mp h).2)
    have hfacB : cylWeight (p : ℝ) (cliqueSym2 B) SB =
        cylWeight (p : ℝ) E_I SI * cylWeight (p : ℝ) E_2 S2 := by
      conv_lhs => rw [hB_un, hSB_eq]
      exact cylWeight_union_disjoint (p : ℝ) hd_I2
        (fun _ h ↦ (Finset.mem_filter.mp h).2) (fun _ h ↦ (Finset.mem_filter.mp h).2)
    have h1_le : 1 ≤ p_min⁻¹ ^ (#(A ∩ B)).choose 2 * cylWeight (p : ℝ) E_I SI := by
      have hge := hcyl_I_ge SI (fun _ h ↦ (Finset.mem_filter.mp h).2)
      have hm := mul_le_mul_of_nonneg_left hge
        (pow_nonneg (inv_nonneg.mpr hp_min_pos.le) ((#(A ∩ B)).choose 2))
      rwa [← mul_pow, inv_mul_cancel₀ hp_min_pos.ne', one_pow] at hm
    rw [hfacF, hfacB]
    have hnn : 0 ≤ cylWeight (p : ℝ) (cliqueSym2 A) SA * cylWeight (p : ℝ) E_2 S2 :=
      mul_nonneg (cylWeight_nonneg p _ _) (cylWeight_nonneg p _ _)
    calc cylWeight (p : ℝ) (cliqueSym2 A) SA * cylWeight (p : ℝ) E_2 S2
        = 1 * (cylWeight (p : ℝ) (cliqueSym2 A) SA * cylWeight (p : ℝ) E_2 S2) :=
          (one_mul _).symm
      _ ≤ (p_min⁻¹ ^ (#(A ∩ B)).choose 2 * cylWeight (p : ℝ) E_I SI) *
            (cylWeight (p : ℝ) (cliqueSym2 A) SA * cylWeight (p : ℝ) E_2 S2) :=
          mul_le_mul_of_nonneg_right h1_le hnn
      _ = p_min⁻¹ ^ (#(A ∩ B)).choose 2 *
            (cylWeight (p : ℝ) (cliqueSym2 A) SA *
              (cylWeight (p : ℝ) E_I SI * cylWeight (p : ℝ) E_2 S2)) := by ring
  let pairMap : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n)) :=
    fun S ↦ (S.filter (· ∈ cliqueSym2 A), S.filter (· ∈ cliqueSym2 B))
  have hinj : Set.InjOn pairMap (F.powerset.filter P_AB) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have h1F : S₁ ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
    have h2F : S₂ ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
    have hA_eq : S₁.filter (· ∈ cliqueSym2 A) = S₂.filter (· ∈ cliqueSym2 A) :=
      congrArg Prod.fst heq
    have hB_eq : S₁.filter (· ∈ cliqueSym2 B) = S₂.filter (· ∈ cliqueSym2 B) :=
      congrArg Prod.snd heq
    ext e
    constructor
    · intro he1
      rcases Finset.mem_union.mp (hF_eq ▸ h1F he1) with heA | heB
      · exact (Finset.mem_filter.mp (hA_eq ▸ Finset.mem_filter.mpr ⟨he1, heA⟩)).1
      · exact (Finset.mem_filter.mp (hB_eq ▸ Finset.mem_filter.mpr ⟨he1, heB⟩)).1
    · intro he2
      rcases Finset.mem_union.mp (hF_eq ▸ h2F he2) with heA | heB
      · exact (Finset.mem_filter.mp (hA_eq.symm ▸ Finset.mem_filter.mpr ⟨he2, heA⟩)).1
      · exact (Finset.mem_filter.mp (hB_eq.symm ▸ Finset.mem_filter.mpr ⟨he2, heB⟩)).1
  have hmaps : ∀ S ∈ F.powerset.filter P_AB, pairMap S ∈ GA ×ˢ GB := by
    intro S hS
    obtain ⟨_, hPA, hPB⟩ := Finset.mem_filter.mp hS
    dsimp only [pairMap, GA, GB]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (fun _ h ↦ (Finset.mem_filter.mp h).2), hPA⟩,
       Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (fun _ h ↦ (Finset.mem_filter.mp h).2), hPB⟩⟩
  calc (∑ S ∈ F.powerset.filter P_AB, cylWeight (p : ℝ) F S)
      ≤ ∑ S ∈ F.powerset.filter P_AB,
          p_min⁻¹ ^ (#(A ∩ B)).choose 2 *
            (cylWeight (p : ℝ) (cliqueSym2 A) (pairMap S).1 *
              cylWeight (p : ℝ) (cliqueSym2 B) (pairMap S).2) :=
        Finset.sum_le_sum hpt_S
    _ = p_min⁻¹ ^ (#(A ∩ B)).choose 2 *
          ∑ S ∈ F.powerset.filter P_AB,
            cylWeight (p : ℝ) (cliqueSym2 A) (pairMap S).1 *
              cylWeight (p : ℝ) (cliqueSym2 B) (pairMap S).2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ p_min⁻¹ ^ (#(A ∩ B)).choose 2 *
          ∑ P ∈ GA ×ˢ GB,
            cylWeight (p : ℝ) (cliqueSym2 A) P.1 *
              cylWeight (p : ℝ) (cliqueSym2 B) P.2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have himg_sub : (F.powerset.filter P_AB).image pairMap ⊆ GA ×ˢ GB := by
          intro P hP; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hP; exact hmaps S hS
        have hsum_img : (∑ P ∈ (F.powerset.filter P_AB).image pairMap,
            cylWeight (p : ℝ) (cliqueSym2 A) P.1 *
              cylWeight (p : ℝ) (cliqueSym2 B) P.2) =
            ∑ S ∈ F.powerset.filter P_AB,
              cylWeight (p : ℝ) (cliqueSym2 A) (pairMap S).1 *
                cylWeight (p : ℝ) (cliqueSym2 B) (pairMap S).2 :=
          Finset.sum_image hinj
        rw [← hsum_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun P _ _ ↦
          mul_nonneg (cylWeight_nonneg p _ _) (cylWeight_nonneg p _ _)
    _ = p_min⁻¹ ^ (#(A ∩ B)).choose 2 * π_star ^ 2 := by
        rw [Finset.sum_product]
        dsimp only [GA, GB]
        simp_rw [← Finset.mul_sum, hπB]
        rw [← Finset.sum_mul, hπA, sq]

private lemma prob_goodSubgraph_inter_le_regime2 {n k' t_val ℓ : ℕ}
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {q α₀ γ₀ η₂ : ℝ} (hγ₀_pos : 0 < γ₀) (hq0 : 0 < q) (hη₂_nn : 0 ≤ η₂)
    (hq'_lt_p : q + 2 * η₂ / γ₀ < (p : ℝ))
    {A B : Finset (Fin n)} (hAc : #A = k') (hBc : #B = k') (hAB : #(A ∩ B) = ℓ)
    (hℓ_ge2 : 2 ≤ ℓ) (hℓ_lt : ℓ ≤ k' - 1)
    (hℓ_lo : α₀ * (k' : ℝ) ≤ (ℓ : ℝ)) (hℓ_hi : (ℓ : ℝ) ≤ (1 - γ₀) * (k' : ℝ)) :
    let π_star := (G(Fin k', p)).real {H | isGoodModel k' t_val q α₀ η₂ H}
    (G(Fin n, p)).real {G : _root_.SimpleGraph (Fin n) |
      goodSubgraph t_val q α₀ η₂ A G ∧ goodSubgraph t_val q α₀ η₂ B G} ≤
      π_star * Real.exp (-(((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) *
        bernoulliKL (p : ℝ) (q + 2 * η₂ / γ₀))) := by
  classical
  dsimp only
  set π_star := (G(Fin k', p)).real {H | isGoodModel k' t_val q α₀ η₂ H}
  let q' := q + 2 * η₂ / γ₀
  let E_I := cliqueSym2 (A ∩ B)
  let E_2 := cliqueSym2 B \ E_I
  have hsubB : E_I ⊆ cliqueSym2 B := cliqueSym2_mono Finset.inter_subset_right
  have hd_A2 : Disjoint (cliqueSym2 A) E_2 := by
    rw [Finset.disjoint_left]
    intro e heA he2
    obtain ⟨heB, hnI⟩ := Finset.mem_sdiff.mp he2
    exact hnI (by dsimp [E_I]; rw [← cliqueSym2_inter]; exact Finset.mem_inter.mpr ⟨heA, heB⟩)
  have hℓ_lt_k : ℓ < k' := by omega
  have hch_lt : ℓ.choose 2 < k'.choose 2 := by
    have h1 : 2 * ℓ.choose 2 = ℓ * (ℓ - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd]
    have h2 : 2 * k'.choose 2 = k' * (k' - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k').two_dvd]
    have hlt : ℓ * (ℓ - 1) < k' * (k' - 1) :=
      Nat.mul_lt_mul_of_lt_of_le hℓ_lt_k (by omega) (by omega)
    omega
  have hcard_E2 : #E_2 = k'.choose 2 - ℓ.choose 2 := by
    rw [Finset.card_sdiff_of_subset hsubB, card_cliqueSym2, hBc, card_cliqueSym2, hAB]
  have hE2_pos : 0 < #E_2 := by rw [hcard_E2]; omega
  have hE2_ge_γ : γ₀ * (k'.choose 2 : ℝ) ≤ (#E_2 : ℝ) := by
    rw [hcard_E2, Nat.cast_sub hch_lt.le]
    have h2E : 2 * ((k'.choose 2 : ℝ) - (ℓ.choose 2 : ℝ)) =
        ((k' : ℝ) - (ℓ : ℝ)) * ((k' : ℝ) + (ℓ : ℝ) - 1) := by
      rw [Nat.cast_choose_two, Nat.cast_choose_two]; ring
    have hsub_ge : γ₀ * (k' : ℝ) ≤ (k' : ℝ) - (ℓ : ℝ) := by linarith
    have hadd_ge : (k' : ℝ) - 1 ≤ (k' : ℝ) + (ℓ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge2
      linarith
    have hk_ge1 : (1 : ℝ) ≤ (k' : ℝ) := by
      have : 1 ≤ k' := by omega
      exact_mod_cast this
    have hm : (γ₀ * (k' : ℝ)) * ((k' : ℝ) - 1) ≤
        ((k' : ℝ) - (ℓ : ℝ)) * ((k' : ℝ) + (ℓ : ℝ) - 1) :=
      mul_le_mul hsub_ge hadd_ge (by linarith)
        (sub_nonneg.mpr (by exact_mod_cast hℓ_lt_k.le))
    have h2ch : 2 * (k'.choose 2 : ℝ) = (k' : ℝ) * ((k' : ℝ) - 1) := by
      rw [Nat.cast_choose_two]; ring
    linarith [show (γ₀ * (k' : ℝ)) * ((k' : ℝ) - 1) = γ₀ * (2 * (k'.choose 2 : ℝ)) by
      rw [h2ch]; ring]
  let r_2 : ℕ := ⌊q' * (#E_2 : ℝ)⌋₊
  have hgood_imp_r2 : ∀ G : _root_.SimpleGraph (Fin n),
      goodSubgraph t_val q α₀ η₂ A G ∧ goodSubgraph t_val q α₀ η₂ B G →
      #(graphEdgesIn E_2 G) ≤ r_2 := by
    intro G ⟨_, hGB⟩
    have hGB' := (goodEdgePred_def t_val q α₀ η₂ B _).mp
      ((goodSubgraph_def t_val q α₀ η₂ B G).mp hGB)
    have hB_ub : (#(graphEdgesIn (cliqueSym2 B) G) : ℝ) ≤
        (q + η₂) * (k'.choose 2 : ℝ) := by
      have hb := hGB'.2 B (Finset.Subset.refl B) (by
        have h1 : α₀ * (#B : ℝ) ≤ (ℓ : ℝ) := by rwa [hBc]
        have h2 : (ℓ : ℝ) ≤ (#B : ℝ) := by rw [hBc]; exact_mod_cast hℓ_lt_k.le
        exact h1.trans h2)
      have hfilt : (graphEdgesIn (cliqueSym2 B) G).filter (· ∈ cliqueSym2 B) =
          graphEdgesIn (cliqueSym2 B) G := Finset.filter_true_of_mem fun _ h ↦
        (mem_graphEdgesIn.mp h).1
      rw [hfilt, hBc] at hb
      linarith [(abs_le.mp hb).2]
    have hI_lb : (q - η₂) * (ℓ.choose 2 : ℝ) ≤
        (#(graphEdgesIn E_I G) : ℝ) := by
      have hb := hGB'.2 (A ∩ B) Finset.inter_subset_right (by rwa [hBc, hAB])
      have hfilt : (graphEdgesIn (cliqueSym2 B) G).filter (· ∈ E_I) =
          graphEdgesIn E_I G := by
        ext e; simp only [Finset.mem_filter, mem_graphEdgesIn]
        exact ⟨fun ⟨⟨_, heG⟩, heI⟩ ↦ ⟨heI, heG⟩,
          fun ⟨heI, heG⟩ ↦ ⟨⟨hsubB heI, heG⟩, heI⟩⟩
      rw [hfilt, hAB] at hb
      linarith [(abs_le.mp hb).1]
    have hsplit_card : #(graphEdgesIn (cliqueSym2 B) G) =
        #(graphEdgesIn E_I G) + #(graphEdgesIn E_2 G) := by
      have hun : graphEdgesIn (cliqueSym2 B) G =
          graphEdgesIn E_I G ∪ graphEdgesIn E_2 G := by
        ext e; simp only [E_2, mem_graphEdgesIn, Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun ⟨heB, heG⟩ ↦ by
          by_cases heI : e ∈ E_I
          · exact Or.inl ⟨heI, heG⟩
          · exact Or.inr ⟨⟨heB, heI⟩, heG⟩,
          fun h ↦ h.elim (fun ⟨heI, heG⟩ ↦ ⟨hsubB heI, heG⟩)
            (fun ⟨⟨heB, _⟩, heG⟩ ↦ ⟨heB, heG⟩)⟩
      have hdj : Disjoint (graphEdgesIn E_I G) (graphEdgesIn E_2 G) :=
        Disjoint.mono (graphEdgesIn_subset E_I G) (graphEdgesIn_subset E_2 G)
          disjoint_sdiff_self_right
      rw [hun, Finset.card_union_of_disjoint hdj]
    have hsplit_r : (#(graphEdgesIn E_2 G) : ℝ) =
        (#(graphEdgesIn (cliqueSym2 B) G) : ℝ) - (#(graphEdgesIn E_I G) : ℝ) := by
      have hr : (#(graphEdgesIn (cliqueSym2 B) G) : ℝ) =
          (#(graphEdgesIn E_I G) : ℝ) + (#(graphEdgesIn E_2 G) : ℝ) := by
        exact_mod_cast hsplit_card
      linarith
    have h2η_le : η₂ * ((k'.choose 2 : ℝ) + (ℓ.choose 2 : ℝ)) ≤
        (2 * η₂ / γ₀) * (#E_2 : ℝ) := by
      have h1 : (ℓ.choose 2 : ℝ) ≤ (k'.choose 2 : ℝ) := by exact_mod_cast hch_lt.le
      calc η₂ * ((k'.choose 2 : ℝ) + (ℓ.choose 2 : ℝ))
          ≤ 2 * η₂ * (k'.choose 2 : ℝ) := by
            linarith [mul_le_mul_of_nonneg_left h1 hη₂_nn]
        _ = (2 * η₂ / γ₀) * (γ₀ * (k'.choose 2 : ℝ)) := by
            symm; rw [← mul_assoc, div_mul_cancel₀ _ hγ₀_pos.ne']
        _ ≤ (2 * η₂ / γ₀) * (#E_2 : ℝ) :=
            mul_le_mul_of_nonneg_left hE2_ge_γ (div_nonneg (by linarith) hγ₀_pos.le)
    have hE2_sub : ((k'.choose 2 : ℝ) - (ℓ.choose 2 : ℝ)) = (#E_2 : ℝ) := by
      rw [hcard_E2, Nat.cast_sub hch_lt.le]
    have hle_q' : (#(graphEdgesIn E_2 G) : ℝ) ≤ q' * (#E_2 : ℝ) := by
      dsimp [q']
      linarith [show (q + η₂) * (k'.choose 2 : ℝ) - (q - η₂) * (ℓ.choose 2 : ℝ) =
        q * ((k'.choose 2 : ℝ) - (ℓ.choose 2 : ℝ)) +
          η₂ * ((k'.choose 2 : ℝ) + (ℓ.choose 2 : ℝ)) by ring,
        congrArg (q * ·) hE2_sub]
    exact Nat.le_floor hle_q'
  let F := cliqueSym2 A ∪ E_2
  have hF_nd : ∀ e ∈ F, ¬ e.IsDiag := fun e he ↦ by
    rcases Finset.mem_union.mp he with h | h
    · exact not_isDiag_of_mem_cliqueSym2 e h
    · exact not_isDiag_of_mem_cliqueSym2 e (Finset.sdiff_subset h)
  let P_up : Finset (Sym2 (Fin n)) → Prop := fun S ↦
    goodEdgePred t_val q α₀ η₂ A (S.filter (· ∈ cliqueSym2 A)) ∧
      #(S.filter (· ∈ E_2)) ≤ r_2
  have hsub_up : {G : _root_.SimpleGraph (Fin n) |
      goodSubgraph t_val q α₀ η₂ A G ∧ goodSubgraph t_val q α₀ η₂ B G} ⊆
      {G | P_up (graphEdgesIn F G)} := by
    intro G hG
    have hA_f : (graphEdgesIn F G).filter (· ∈ cliqueSym2 A) =
        graphEdgesIn (cliqueSym2 A) G := by
      ext e; simp only [Finset.mem_filter, mem_graphEdgesIn]
      exact ⟨fun ⟨⟨_, heG⟩, heA⟩ ↦ ⟨heA, heG⟩,
        fun ⟨heA, heG⟩ ↦ ⟨⟨Finset.mem_union_left _ heA, heG⟩, heA⟩⟩
    have h2_f : (graphEdgesIn F G).filter (· ∈ E_2) =
        graphEdgesIn E_2 G := by
      ext e; simp only [Finset.mem_filter, mem_graphEdgesIn]
      exact ⟨fun ⟨⟨_, heG⟩, he2⟩ ↦ ⟨he2, heG⟩,
        fun ⟨he2, heG⟩ ↦ ⟨⟨Finset.mem_union_right _ he2, heG⟩, he2⟩⟩
    exact ⟨by rw [hA_f]; exact (goodSubgraph_def t_val q α₀ η₂ A G).mp hG.1,
      by rw [h2_f]; exact hgood_imp_r2 G hG⟩
  have hfac_prob : (G(Fin n, p)).real {G | P_up (graphEdgesIn F G)} =
      π_star * (G(Fin n, p)).real {G : _root_.SimpleGraph (Fin n) |
        #(graphEdgesIn E_2 G) ≤ r_2} := by
    rw [binomialRandom_real_local_sum p hF_nd P_up,
      binomialRandom_real_local_sum p
        (fun e he ↦ not_isDiag_of_mem_cliqueSym2 e (Finset.sdiff_subset he))
        (fun S₂ ↦ #S₂ ≤ r_2)]
    let GA := (cliqueSym2 A).powerset.filter (goodEdgePred t_val q α₀ η₂ A)
    have hπA : (∑ S₁ ∈ GA, cylWeight (p : ℝ) (cliqueSym2 A) S₁) = π_star := by
      rw [← binomialRandom_real_local_sum p (fun e he ↦ not_isDiag_of_mem_cliqueSym2 e he)]
      simp_rw [← goodSubgraph_def]
      exact prob_goodSubgraph_eq p hAc
    rw [← hπA, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun P _ ↦ P.1 ∪ P.2)
      (fun P hP ↦ ?_)
      (fun P₁ hP₁ P₂ hP₂ heq ↦ ?_)
      (fun S hS ↦ ?_)
      (fun P hP ↦ ?_)
    · obtain ⟨hP1, hP2⟩ := Finset.mem_product.mp hP
      have h1sub : P.1 ⊆ cliqueSym2 A := Finset.mem_powerset.mp (Finset.mem_filter.mp hP1).1
      have h2sub : P.2 ⊆ E_2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hP2).1
      have hf1 : (P.1 ∪ P.2).filter (· ∈ cliqueSym2 A) = P.1 := by
        ext e; simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hu, heA⟩ ↦ hu.elim id fun h2 ↦
          False.elim (Finset.disjoint_left.mp hd_A2 heA (h2sub h2)),
          fun h1 ↦ ⟨Or.inl h1, h1sub h1⟩⟩
      have hf2 : (P.1 ∪ P.2).filter (· ∈ E_2) = P.2 := by
        ext e; simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hu, he2⟩ ↦ hu.elim (fun h1 ↦
          False.elim (Finset.disjoint_left.mp hd_A2 (h1sub h1) he2)) id,
          fun h2 ↦ ⟨Or.inr h2, h2sub h2⟩⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset_union h1sub h2sub),
         by rw [hf1]; exact (Finset.mem_filter.mp hP1).2,
         by rw [hf2]; exact (Finset.mem_filter.mp hP2).2⟩
    · obtain ⟨h1_1, h1_2⟩ := Finset.mem_product.mp hP₁
      obtain ⟨h2_1, h2_2⟩ := Finset.mem_product.mp hP₂
      have hs1_1 := Finset.mem_powerset.mp (Finset.mem_filter.mp h1_1).1
      have hs1_2 := Finset.mem_powerset.mp (Finset.mem_filter.mp h1_2).1
      have hs2_1 := Finset.mem_powerset.mp (Finset.mem_filter.mp h2_1).1
      have hs2_2 := Finset.mem_powerset.mp (Finset.mem_filter.mp h2_2).1
      have hfst : ∀ (X Y : Finset (Sym2 (Fin n))), X ⊆ cliqueSym2 A → Y ⊆ E_2 →
          (X ∪ Y).filter (· ∈ cliqueSym2 A) = X := fun X Y hX hY ↦ by
        ext e; simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hu, heA⟩ ↦ hu.elim id fun hy ↦
          False.elim (Finset.disjoint_left.mp hd_A2 heA (hY hy)),
          fun hx ↦ ⟨Or.inl hx, hX hx⟩⟩
      have hsnd : ∀ (X Y : Finset (Sym2 (Fin n))), X ⊆ cliqueSym2 A → Y ⊆ E_2 →
          (X ∪ Y).filter (· ∈ E_2) = Y := fun X Y hX hY ↦ by
        ext e; simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hu, he2⟩ ↦ hu.elim (fun hx ↦
          False.elim (Finset.disjoint_left.mp hd_A2 (hX hx) he2)) id,
          fun hy ↦ ⟨Or.inr hy, hY hy⟩⟩
      exact Prod.ext
        (by rw [← hfst P₁.1 P₁.2 hs1_1 hs1_2, ← hfst P₂.1 P₂.2 hs2_1 hs2_2, heq])
        (by rw [← hsnd P₁.1 P₁.2 hs1_1 hs1_2, ← hsnd P₂.1 P₂.2 hs2_1 hs2_2, heq])
    · obtain ⟨hSF, hSA, hS2⟩ := Finset.mem_filter.mp hS
      refine ⟨(S.filter (· ∈ cliqueSym2 A), S.filter (· ∈ E_2)),
        Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (fun _ h ↦ (Finset.mem_filter.mp h).2), hSA⟩,
           Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (fun _ h ↦ (Finset.mem_filter.mp h).2), hS2⟩⟩, ?_⟩
      dsimp only
      ext e; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun heS ↦
        (Finset.mem_union.mp (Finset.mem_powerset.mp hSF heS)).elim
          (fun h ↦ Or.inl ⟨heS, h⟩) (fun h ↦ Or.inr ⟨heS, h⟩)⟩
    · obtain ⟨hP1, hP2⟩ := Finset.mem_product.mp hP
      exact (cylWeight_union_disjoint (p : ℝ) hd_A2
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hP1).1)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hP2).1)).symm
  have htail_E2 : (G(Fin n, p)).real {G : _root_.SimpleGraph (Fin n) |
      #(graphEdgesIn E_2 G) ≤ r_2} ≤
      Real.exp (-(((#E_2 : ℝ) * bernoulliKL (p : ℝ) q'))) := by
    have hlaw := _root_.SimpleGraph.hasLaw_card_edgeFinset_filter_binomialRandom p E_2
      (fun e he ↦ not_isDiag_of_mem_cliqueSym2 e (Finset.sdiff_subset he))
    have hfn_eq : {G : _root_.SimpleGraph (Fin n) | #(graphEdgesIn E_2 G) ≤ r_2} =
        (fun G : _root_.SimpleGraph (Fin n) ↦ #(G.edgeFinset.filter (· ∈ E_2))) ⁻¹'
          {m : ℕ | m ≤ r_2} := by
      ext G
      have hc : graphEdgesIn E_2 G = G.edgeFinset.filter (· ∈ E_2) := by
        ext e; simp [mem_graphEdgesIn, _root_.SimpleGraph.mem_edgeFinset, and_comm]
      simp [hc]
    have hmeas_bin : (G(Fin n, p)).real {G : _root_.SimpleGraph (Fin n) |
        #(graphEdgesIn E_2 G) ≤ r_2} =
        Bin(#E_2, p).real {m : ℕ | m ≤ r_2} := by
      rw [hfn_eq, measureReal_def,
        ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        hlaw.map_eq, ← measureReal_def]
    rw [hmeas_bin]
    have hq'_nn : 0 ≤ q' := add_nonneg hq0.le (div_nonneg (by linarith) hγ₀_pos.le)
    have hE2_pos_r : (0 : ℝ) < #E_2 := Nat.cast_pos.mpr hE2_pos
    have hr2_le_q' : (r_2 : ℝ) ≤ q' * (#E_2 : ℝ) :=
      Nat.floor_le (mul_nonneg hq'_nn hE2_pos_r.le)
    have hr2_le_p : (r_2 : ℝ) ≤ (p : ℝ) * (#E_2 : ℝ) :=
      hr2_le_q'.trans (mul_le_mul_of_nonneg_right hq'_lt_p.le hE2_pos_r.le)
    have hbin_kl := ProbabilityTheory.binomial_real_le_le_exp_bernoulliKL hp0 hp1 hE2_pos hr2_le_p
    refine hbin_kl.trans (Real.exp_le_exp.mpr ?_)
    have hdiv_le_q' : (r_2 : ℝ) / (#E_2 : ℝ) ≤ q' := (div_le_iff₀ hE2_pos_r).mpr hr2_le_q'
    have hkl_ge : bernoulliKL (p : ℝ) q' ≤ bernoulliKL (p : ℝ) ((r_2 : ℝ) / (#E_2 : ℝ)) :=
      (ProbabilityTheory.strictAntiOn_bernoulliKL hp0 hp1).antitoneOn
        ⟨by positivity, hdiv_le_q'.trans hq'_lt_p.le⟩ ⟨hq'_nn, hq'_lt_p.le⟩ hdiv_le_q'
    have hm := mul_le_mul_of_nonneg_left hkl_ge hE2_pos_r.le
    linarith [show -(#E_2 : ℝ) * bernoulliKL (p : ℝ) ((r_2 : ℝ) / (#E_2 : ℝ)) =
      -((#E_2 : ℝ) * bernoulliKL (p : ℝ) ((r_2 : ℝ) / (#E_2 : ℝ))) by ring]
  calc (G(Fin n, p)).real {G | goodSubgraph t_val q α₀ η₂ A G ∧ goodSubgraph t_val q α₀ η₂ B G}
      ≤ (G(Fin n, p)).real {G | P_up (graphEdgesIn F G)} :=
        measureReal_mono (μ := G(Fin n, p)) hsub_up (measure_ne_top _ _)
    _ = π_star * (G(Fin n, p)).real {G | #(graphEdgesIn E_2 G) ≤ r_2} := hfac_prob
    _ ≤ π_star * Real.exp (-(((#E_2 : ℝ) * bernoulliKL (p : ℝ) q'))) :=
        mul_le_mul_of_nonneg_left htail_E2 measureReal_nonneg
    _ = π_star * Real.exp (-(((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) *
          bernoulliKL (p : ℝ) (q + 2 * η₂ / γ₀))) := by
        rw [hcard_E2]

private lemma measurable_of_pi_bool {ι : Type*} [Finite ι] {β : Type*} [MeasurableSpace β]
    (f : (ι → Bool) → β) : Measurable f := by
  intro s _
  let fs := (f ⁻¹' s).toFinite.toFinset
  have heq : f ⁻¹' s = ⋃ z ∈ fs, ({z} : Set (ι → Bool)) := by ext z; simp [fs]
  rw [heq]
  refine Finset.measurableSet_biUnion fs fun z _ ↦ ?_
  have hsing : ({z} : Set (ι → Bool)) = Set.univ.pi fun i ↦ {z i} := by
    ext w; simp [funext_iff]
  rw [hsing]
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (z i)

/-- **Kang–McDiarmid tilted edge-disjoint alteration and McDiarmid window bound**: for an
`m₀`-subset `W ⊆ Fin n` (`#W = m₀`), if the Cramér-tilted degree tail, hereditary balance tail,
three overlap regimes, and McDiarmid exponent inequalities hold, then the `G(Fin n, p)`-probability
that `W` contains no locally `t_val`-stable `k'`-subset is at most `Real.exp (-2 * (n : ℝ))`. -/
theorem improper_window_localStable_bound {n m₀ k' t_val : ℕ}
    (hn1 : 1 ≤ n) (hk'_ge : 4 ≤ k') (h2k_le_m₀ : 2 * k' ≤ m₀) (hm₀_le_n : m₀ ≤ n)
    (p q_ui : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q_ui : ℝ)) (hqp : (q_ui : ℝ) < (p : ℝ))
    {W : Finset (Fin n)} (hW_card : #W = m₀)
    {η α₀ γ₀ η₂ : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1 / 4)
    (hγ₀_pos : 0 < γ₀) (_hγ₀_le : γ₀ ≤ 1 / 8)
    (hη₂_pos : 0 < η₂) (hη₂_le : η₂ ≤ (q_ui : ℝ))
    (hq'_lt_p : (q_ui : ℝ) + 2 * η₂ / γ₀ < (p : ℝ))
    (hdeg_mean : (1 + η / 2) * ((q_ui : ℝ) * ((k' - 1 : ℕ) : ℝ)) ≤ (t_val : ℝ))
    (hdeg_tail : (k' : ℝ) *
      Real.exp (-((q_ui : ℝ) * ((k' - 1 : ℕ) : ℝ)) * (η / 2) ^ 2 / 3) ≤ 1 / 4)
    (hbal_tail : (2 : ℝ) ^ k' *
      (2 * Real.exp (-((⌈α₀ * (k' : ℝ)⌉₊).choose 2 : ℝ) * η₂ ^ 2 / (3 * (q_ui : ℝ)))) ≤ 1 / 4)
    (hR1 : (k' : ℝ) *
      (((2 * (k' : ℝ) ^ 2 / (m₀ : ℝ)) *
        (min (p : ℝ) (1 - (p : ℝ)))⁻¹ ^ ⌊α₀ * (k' : ℝ)⌋₊) ^ 3) ≤ 1 / (n : ℝ) ^ 2)
    (hR2 : ∀ ℓ ∈ Finset.Icc (⌊α₀ * (k' : ℝ)⌋₊ + 1) ⌊(1 - γ₀) * (k' : ℝ)⌋₊,
      (2 : ℝ) ^ k' * (n : ℝ) ^ (k' - ℓ) *
        Real.exp (-(((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) *
          bernoulliKL (p : ℝ) ((q_ui : ℝ) + 2 * η₂ / γ₀))) ≤
      (1 / ((k' : ℝ) * (n : ℝ) ^ 2)) *
        ((m₀.choose k' : ℝ) * ((1 / 2 : ℝ) *
          Real.exp (-(k'.choose 2 : ℝ) *
            (bernoulliKL (p : ℝ) (q_ui : ℝ) + tiltLogLip (p : ℝ) (q_ui : ℝ) * η₂)))))
    (hR3 : (k' : ℝ) * ((2 : ℝ) ^ k' * (n : ℝ) ^ ⌈γ₀ * (k' : ℝ)⌉₊) ≤
      (1 / (n : ℝ) ^ 2) *
        ((m₀.choose k' : ℝ) * ((1 / 2 : ℝ) *
          Real.exp (-(k'.choose 2 : ℝ) *
            (bernoulliKL (p : ℝ) (q_ui : ℝ) + tiltLogLip (p : ℝ) (q_ui : ℝ) * η₂)))))
    (hμ_big : (m₀ : ℝ) ^ 2 / (k' : ℝ) ^ 4 ≤
      (m₀.choose k' : ℝ) * ((1 / 2 : ℝ) *
        Real.exp (-(k'.choose 2 : ℝ) *
          (bernoulliKL (p : ℝ) (q_ui : ℝ) + tiltLogLip (p : ℝ) (q_ui : ℝ) * η₂))))
    (hMcd_rate : 2 * (n : ℝ) ≤
      (m₀ : ℝ) ^ 2 /
        (16 * (4 / min (p : ℝ) (1 - (p : ℝ)) + 3) ^ 2 * (k' : ℝ) ^ 8)) :
    (G(Fin n, p)).real {G : _root_.SimpleGraph (Fin n) |
      ∀ K ∈ W.powersetCard k', ¬ G.IsLocalStableSet t_val (K : Set (Fin n))} ≤
      Real.exp (-2 * (n : ℝ)) := by
  have hk'1 : 1 ≤ k' := by omega
  have hm₀_ge8 : 8 ≤ m₀ := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hk'_pos : (0 : ℝ) < k' := Nat.cast_pos.mpr hk'1
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr (by omega)
  have hkm₀ : k' ≤ m₀ := by omega
  have hπ_rn := radon_nikodym_good_prob_lower p q_ui hp0 hp1 hq0 hqp (by linarith)
    (tilted_good_prob_ge_half hk'1 q_ui hq0 hη0 hη1 hα₀_pos hη₂_pos hη₂_le
      hdeg_mean hdeg_tail hbal_tail)
  obtain ⟨π_lo, hπ_lo_def⟩ : ∃ x : ℝ, x = (1 / 2 : ℝ) *
      Real.exp (-(k'.choose 2 : ℝ) *
        (bernoulliKL (p : ℝ) (q_ui : ℝ) + tiltLogLip (p : ℝ) (q_ui : ℝ) * η₂)) := ⟨_, rfl⟩
  rw [← hπ_lo_def] at hπ_rn hR2 hR3 hμ_big
  obtain ⟨π_star, hπ_star_def⟩ : ∃ x : ℝ,
      x = (G(Fin k', p)).real {H | isGoodModel k' t_val (q_ui : ℝ) α₀ η₂ H} := ⟨_, rfl⟩
  rw [← hπ_star_def] at hπ_rn
  have hπ_lo_pos : 0 < π_lo := by rw [hπ_lo_def]; positivity
  have hπ_star_pos : 0 < π_star := hπ_lo_pos.trans_le hπ_rn
  obtain ⟨μ_lo, hμ_lo_def⟩ : ∃ x : ℝ, x = (m₀.choose k' : ℝ) * π_lo := ⟨_, rfl⟩
  obtain ⟨μ, hμ_def⟩ : ∃ x : ℝ, x = (m₀.choose k' : ℝ) * π_star := ⟨_, rfl⟩
  rw [← hμ_lo_def] at hR2 hR3 hμ_big
  have hμ_lo_le_μ : μ_lo ≤ μ := by
    rw [hμ_lo_def, hμ_def]
    exact mul_le_mul_of_nonneg_left hπ_rn (Nat.cast_nonneg _)
  have hch_pos : (0 : ℝ) < m₀.choose k' := Nat.cast_pos.mpr (Nat.choose_pos hkm₀)
  have hμ_pos : 0 < μ := by rw [hμ_def]; exact mul_pos hch_pos hπ_star_pos
  obtain ⟨p_min, hp_min_def⟩ : ∃ x : ℝ, x = min (p : ℝ) (1 - (p : ℝ)) := ⟨_, rfl⟩
  rw [← hp_min_def] at hR1 hMcd_rate
  have hp_min_pos : 0 < p_min := by rw [hp_min_def]; exact lt_min hp0 (sub_pos.mpr hp1)
  have hp_min_le_half : p_min ≤ 1 / 2 := by
    rw [hp_min_def]
    rcases le_total (p : ℝ) (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hinv_ge1 : 1 ≤ p_min⁻¹ := (one_le_inv₀ hp_min_pos).mpr (hp_min_le_half.trans (by norm_num))
  obtain ⟨C_corr, hC_corr_def⟩ : ∃ x : ℝ, x = 4 / p_min + 3 := ⟨_, rfl⟩
  rw [← hC_corr_def] at hMcd_rate
  have hC_corr_ge3 : 3 ≤ C_corr := by rw [hC_corr_def]; linarith [div_pos zero_lt_four hp_min_pos]
  have h1_div_n2_le : 1 / (n : ℝ) ^ 2 ≤ (k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2 := by
    have hk4_ge1 : (1 : ℝ) ≤ (k' : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hk'1)
    have hm_le_n : (m₀ : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ hm₀_pos.le (by exact_mod_cast hm₀_le_n) 2
    exact (div_le_div_of_nonneg_left zero_le_one (pow_pos hm₀_pos 2) hm_le_n).trans
      (div_le_div_of_nonneg_right hk4_ge1 (sq_nonneg _))
  have hNℓ_rat : ∀ ℓ : ℕ, ℓ ≤ k' →
      ((k'.choose ℓ * (m₀ - k').choose (k' - ℓ) : ℕ) : ℝ) ≤
        (m₀.choose k' : ℝ) * (2 * (k' : ℝ) ^ 2 / (m₀ : ℝ)) ^ ℓ := by
    intro ℓ hℓk
    have hm_half : (m₀ : ℝ) / 2 ≤ ((m₀ - k' : ℕ) : ℝ) := by
      have hnat : m₀ ≤ 2 * (m₀ - k') := by omega
      have hr : (m₀ : ℝ) ≤ 2 * ((m₀ - k' : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hm_sub_pos : (0 : ℝ) < ((m₀ - k' : ℕ) : ℝ) := by linarith
    have hch1 : ((m₀ - k').choose (k' - ℓ) : ℝ) * ((m₀ - k' : ℕ) : ℝ) ^ ℓ ≤
        (m₀.choose k' : ℝ) * (k' : ℝ) ^ ℓ := by
      exact_mod_cast choose_sub_mul_pow_le_aux hℓk hkm₀
    have hch2 : ((m₀ - k').choose (k' - ℓ) : ℝ) ≤
        (m₀.choose k' : ℝ) * (2 * (k' : ℝ) / (m₀ : ℝ)) ^ ℓ := by
      have hdiv := (le_div_iff₀ (pow_pos hm_sub_pos ℓ)).mpr hch1
      refine hdiv.trans ?_
      calc (m₀.choose k' : ℝ) * (k' : ℝ) ^ ℓ / ((m₀ - k' : ℕ) : ℝ) ^ ℓ
          ≤ (m₀.choose k' : ℝ) * (k' : ℝ) ^ ℓ / ((m₀ : ℝ) / 2) ^ ℓ :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos (half_pos hm₀_pos) ℓ)
              (pow_le_pow_left₀ (half_pos hm₀_pos).le hm_half ℓ)
        _ = (m₀.choose k' : ℝ) * (2 * (k' : ℝ) / (m₀ : ℝ)) ^ ℓ := by
            rw [mul_div_assoc, ← div_pow, div_div_eq_mul_div, mul_comm (k' : ℝ) 2]
    have hk_ch : (k'.choose ℓ : ℝ) ≤ (k' : ℝ) ^ ℓ := by exact_mod_cast choose_le_pow_aux k' ℓ
    push_cast
    calc (k'.choose ℓ : ℝ) * ((m₀ - k').choose (k' - ℓ) : ℝ)
        ≤ (k' : ℝ) ^ ℓ * ((m₀.choose k' : ℝ) * (2 * (k' : ℝ) / (m₀ : ℝ)) ^ ℓ) :=
          mul_le_mul hk_ch hch2 (Nat.cast_nonneg _) (by positivity)
      _ = (m₀.choose k' : ℝ) * ((k' : ℝ) * (2 * (k' : ℝ) / (m₀ : ℝ))) ^ ℓ := by
          rw [mul_pow]; ring
      _ = (m₀.choose k' : ℝ) * (2 * (k' : ℝ) ^ 2 / (m₀ : ℝ)) ^ ℓ := by
          congr 2; ring
  have hrow_Z : ∀ A ∈ W.powersetCard k',
      (∑ B ∈ (W.powersetCard k').filter (fun B ↦ B ≠ A ∧ 2 ≤ #(A ∩ B)),
        (G(Fin n, p)).real {G | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A G ∧
          goodSubgraph t_val (q_ui : ℝ) α₀ η₂ B G}) ≤
      C_corr * ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ * π_star := by
    intro A hA
    have hAc : #A = k' := (Finset.mem_powersetCard.mp hA).2
    have hmaps_ℓ : ∀ B ∈ (W.powersetCard k').filter (fun B ↦ B ≠ A ∧ 2 ≤ #(A ∩ B)),
        #(A ∩ B) ∈ Finset.Icc 2 (k' - 1) := by
      intro B hB
      obtain ⟨hBp, hne, h2⟩ := Finset.mem_filter.mp hB
      have hBc : #B = k' := (Finset.mem_powersetCard.mp hBp).2
      have hle : #(A ∩ B) ≤ k' := (Finset.card_le_card Finset.inter_subset_left).trans_eq hAc
      have hlt : #(A ∩ B) ≠ k' := fun heq ↦ by
        have hAB_eq : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [heq, hAc])
        have hsub : A ⊆ B := hAB_eq ▸ Finset.inter_subset_right
        exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hAc, hBc])).symm
      exact Finset.mem_Icc.mpr ⟨h2, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_ℓ]
    let fibSum : ℕ → ℝ := fun ℓ ↦
      ∑ B ∈ ((W.powersetCard k').filter (fun B ↦ B ≠ A ∧ 2 ≤ #(A ∩ B))).filter
        (fun B ↦ #(A ∩ B) = ℓ),
        (G(Fin n, p)).real {G | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A G ∧
          goodSubgraph t_val (q_ui : ℝ) α₀ η₂ B G}
    change (∑ ℓ ∈ Finset.Icc 2 (k' - 1), fibSum ℓ) ≤ _
    have hfib_simp : ∀ ℓ ∈ Finset.Icc 2 (k' - 1),
        ((W.powersetCard k').filter (fun B ↦ B ≠ A ∧ 2 ≤ #(A ∩ B))).filter
          (fun B ↦ #(A ∩ B) = ℓ) =
        (W.powersetCard k').filter (fun B ↦ #(A ∩ B) = ℓ) := by
      intro ℓ hℓ
      obtain ⟨hℓ2, _⟩ := Finset.mem_Icc.mp hℓ
      ext B
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨⟨hBp, _⟩, heq⟩ ↦ ⟨hBp, heq⟩, fun ⟨hBp, heq⟩ ↦ ⟨⟨hBp, ?_, heq ▸ hℓ2⟩, heq⟩⟩
      rintro rfl
      rw [Finset.inter_self, hAc] at heq
      omega
    have hfib_nn : ∀ ℓ, 0 ≤ fibSum ℓ := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    have hcard_Icc_le : ∀ P : ℕ → Prop, [DecidablePred P] →
        (#((Finset.Icc 2 (k' - 1)).filter P) : ℝ) ≤ (k' : ℝ) := fun P _ ↦ by
      have hsub : (Finset.Icc 2 (k' - 1)).filter P ⊆ Finset.range k' := fun x hx ↦
        Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2; omega)
      have hc : #((Finset.Icc 2 (k' - 1)).filter P) ≤ k' :=
        (Finset.card_le_card hsub).trans_eq (Finset.card_range k')
      exact_mod_cast hc
    have hℓ2_bound : fibSum 2 ≤ (4 / p_min) * ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ * π_star := by
      have h2_mem : 2 ∈ Finset.Icc 2 (k' - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      dsimp [fibSum]
      rw [hfib_simp 2 h2_mem]
      have hpt : ∀ B ∈ (W.powersetCard k').filter (fun B ↦ #(A ∩ B) = 2),
          (G(Fin n, p)).real {G | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A G ∧
            goodSubgraph t_val (q_ui : ℝ) α₀ η₂ B G} ≤ p_min⁻¹ * π_star ^ 2 := by
        intro B hB
        obtain ⟨hBp, hAB2⟩ := Finset.mem_filter.mp hB
        have h1 := prob_goodSubgraph_inter_le_regime1 (t_val := t_val) (q := (q_ui : ℝ))
          (α₀ := α₀) (η₂ := η₂) p hp0 hp1 hAc (Finset.mem_powersetCard.mp hBp).2
        dsimp only at h1
        rwa [← hπ_star_def, ← hp_min_def, hAB2, show (2 : ℕ).choose 2 = 1 by decide, pow_one] at h1
      calc (∑ B ∈ (W.powersetCard k').filter (fun B ↦ #(A ∩ B) = 2),
            (G(Fin n, p)).real {G | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A G ∧
              goodSubgraph t_val (q_ui : ℝ) α₀ η₂ B G})
          ≤ (#((W.powersetCard k').filter (fun B ↦ #(A ∩ B) = 2)) : ℝ) *
              (p_min⁻¹ * π_star ^ 2) :=
            (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ ((m₀.choose k' : ℝ) * (2 * (k' : ℝ) ^ 2 / (m₀ : ℝ)) ^ 2) *
              (p_min⁻¹ * π_star ^ 2) := by
            rw [card_inter_powersetCard_eq_aux hA (by omega), hW_card]
            exact mul_le_mul_of_nonneg_right (hNℓ_rat 2 (by omega)) (by positivity)
        _ = (4 / p_min) * ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ * π_star := by
            rw [hμ_def]; ring
    let S1 := (Finset.Icc 2 (k' - 1)).filter (fun ℓ ↦ 3 ≤ ℓ ∧ ℓ ≤ ⌊α₀ * (k' : ℝ)⌋₊)
    have hS1_bound : (∑ ℓ ∈ S1, fibSum ℓ) ≤ ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ * π_star := by
      let r_I := (2 * (k' : ℝ) ^ 2 / (m₀ : ℝ)) * p_min⁻¹ ^ ⌊α₀ * (k' : ℝ)⌋₊
      have hr_I_nn : 0 ≤ r_I := by dsimp [r_I]; positivity
      have hr_I_le1 : r_I ≤ 1 := by
        by_contra! hgt
        have hr3 : 1 < r_I ^ 3 := one_lt_pow₀ hgt (by decide)
        have hk_ge1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'1
        have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn1)
        have h1_ge : 1 / (n : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ hn2_ge1 (sq_nonneg _)
        have hm : 1 * 1 < (k' : ℝ) * r_I ^ 3 :=
          mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hk_ge1 hr3 zero_le_one hk'_pos
        linarith
      have hpt_ℓ : ∀ ℓ ∈ S1, fibSum ℓ ≤ r_I ^ 3 * μ * π_star := by
        intro ℓ hℓS
        obtain ⟨hℓI, hℓ3, hℓα⟩ := Finset.mem_filter.mp hℓS
        have hℓk : ℓ ≤ k' := by have := (Finset.mem_Icc.mp hℓI).2; omega
        dsimp [fibSum]
        rw [hfib_simp ℓ hℓI]
        have hpt_B : ∀ B ∈ (W.powersetCard k').filter (fun B ↦ #(A ∩ B) = ℓ),
            (G(Fin n, p)).real {G | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A G ∧
              goodSubgraph t_val (q_ui : ℝ) α₀ η₂ B G} ≤ p_min⁻¹ ^ (ℓ.choose 2) * π_star ^ 2 := by
          intro B hB
          obtain ⟨hBp, hABℓ⟩ := Finset.mem_filter.mp hB
          have h1 := prob_goodSubgraph_inter_le_regime1 (t_val := t_val) (q := (q_ui : ℝ))
            (α₀ := α₀) (η₂ := η₂) p hp0 hp1 hAc (Finset.mem_powersetCard.mp hBp).2
          dsimp only at h1
          rwa [← hπ_star_def, ← hp_min_def, hABℓ] at h1
        have hch_exp : ℓ.choose 2 ≤ ℓ * ⌊α₀ * (k' : ℝ)⌋₊ := by
          have h2c : 2 * ℓ.choose 2 = ℓ * (ℓ - 1) := by
            rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd]
          have hle : ℓ * (ℓ - 1) ≤ ℓ * ⌊α₀ * (k' : ℝ)⌋₊ :=
            Nat.mul_le_mul_left ℓ (by omega)
          omega
        have hpow_inv : p_min⁻¹ ^ (ℓ.choose 2) ≤ (p_min⁻¹ ^ ⌊α₀ * (k' : ℝ)⌋₊) ^ ℓ := by
          rw [← pow_mul, mul_comm ⌊α₀ * (k' : ℝ)⌋₊ ℓ]
          exact pow_le_pow_right₀ hinv_ge1 hch_exp
        calc (∑ B ∈ (W.powersetCard k').filter (fun B ↦ #(A ∩ B) = ℓ),
              (G(Fin n, p)).real {G | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A G ∧
                goodSubgraph t_val (q_ui : ℝ) α₀ η₂ B G})
            ≤ ((m₀.choose k' : ℝ) * (2 * (k' : ℝ) ^ 2 / (m₀ : ℝ)) ^ ℓ) *
                ((p_min⁻¹ ^ ⌊α₀ * (k' : ℝ)⌋₊) ^ ℓ * π_star ^ 2) := by
              refine ((Finset.sum_le_sum hpt_B).trans_eq
                (by rw [Finset.sum_const, nsmul_eq_mul])).trans ?_
              rw [card_inter_powersetCard_eq_aux hA hℓk, hW_card]
              exact mul_le_mul (hNℓ_rat ℓ hℓk)
                (mul_le_mul_of_nonneg_right hpow_inv (sq_nonneg π_star))
                (by positivity) (by positivity)
          _ = r_I ^ ℓ * μ * π_star := by
              dsimp [r_I]; rw [mul_pow, hμ_def]; ring
          _ ≤ r_I ^ 3 * μ * π_star :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr_I_nn hr_I_le1 hℓ3) hμ_pos.le)
                hπ_star_pos.le
      calc (∑ ℓ ∈ S1, fibSum ℓ)
          ≤ (#S1 : ℝ) * (r_I ^ 3 * μ * π_star) :=
            (Finset.sum_le_sum hpt_ℓ).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (k' : ℝ) * (r_I ^ 3 * μ * π_star) :=
            mul_le_mul_of_nonneg_right (hcard_Icc_le _) (by positivity)
        _ = ((k' : ℝ) * r_I ^ 3) * μ * π_star := by ring
        _ ≤ (1 / (n : ℝ) ^ 2) * μ * π_star :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR1 hμ_pos.le) hπ_star_pos.le
        _ ≤ ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ * π_star :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1_div_n2_le hμ_pos.le) hπ_star_pos.le
    let S2 := (Finset.Icc 2 (k' - 1)).filter
      (fun ℓ ↦ ⌊α₀ * (k' : ℝ)⌋₊ + 1 ≤ ℓ ∧ ℓ ≤ ⌊(1 - γ₀) * (k' : ℝ)⌋₊)
    have hS2_bound : (∑ ℓ ∈ S2, fibSum ℓ) ≤ ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ * π_star := by
      have hpt_ℓ : ∀ ℓ ∈ S2, fibSum ℓ ≤ (1 / ((k' : ℝ) * (n : ℝ) ^ 2)) * μ * π_star := by
        intro ℓ hℓS
        obtain ⟨hℓI, hℓ_lo_nat, hℓ_hi_nat⟩ := Finset.mem_filter.mp hℓS
        obtain ⟨hℓ2, hℓ_lt⟩ := Finset.mem_Icc.mp hℓI
        have hℓk : ℓ ≤ k' := by omega
        have hℓ_lo : α₀ * (k' : ℝ) ≤ (ℓ : ℝ) :=
          (Nat.lt_floor_add_one (α₀ * (k' : ℝ))).le.trans (by exact_mod_cast hℓ_lo_nat)
        have hℓ_hi : (ℓ : ℝ) ≤ (1 - γ₀) * (k' : ℝ) :=
          (show (ℓ : ℝ) ≤ (⌊(1 - γ₀) * (k' : ℝ)⌋₊ : ℝ) by exact_mod_cast hℓ_hi_nat).trans
            (Nat.floor_le (mul_nonneg (by linarith) hk'_pos.le))
        dsimp [fibSum]
        rw [hfib_simp ℓ hℓI]
        have hpt_B : ∀ B ∈ (W.powersetCard k').filter (fun B ↦ #(A ∩ B) = ℓ),
            (G(Fin n, p)).real {G | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A G ∧
              goodSubgraph t_val (q_ui : ℝ) α₀ η₂ B G} ≤
              π_star * Real.exp (-(((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) *
                bernoulliKL (p : ℝ) ((q_ui : ℝ) + 2 * η₂ / γ₀))) := by
          intro B hB
          obtain ⟨hBp, hABℓ⟩ := Finset.mem_filter.mp hB
          have h2 := prob_goodSubgraph_inter_le_regime2 (t_val := t_val) p hp0 hp1 hγ₀_pos hq0
            hη₂_pos.le hq'_lt_p hAc (Finset.mem_powersetCard.mp hBp).2 hABℓ hℓ2 hℓ_lt hℓ_lo hℓ_hi
          dsimp only at h2
          rwa [← hπ_star_def] at h2
        have hNℓ_ub : ((k'.choose ℓ * (m₀ - k').choose (k' - ℓ) : ℕ) : ℝ) ≤
            (2 : ℝ) ^ k' * (n : ℝ) ^ (k' - ℓ) := by
          have hc1 : k'.choose ℓ ≤ 2 ^ k' := Nat.choose_le_two_pow k' ℓ
          have hc2 : (m₀ - k').choose (k' - ℓ) ≤ n ^ (k' - ℓ) :=
            (choose_le_pow_aux _ _).trans (Nat.pow_le_pow_left (by omega) _)
          exact_mod_cast Nat.mul_le_mul hc1 hc2
        have hr2_ℓ := (hR2 ℓ (Finset.mem_Icc.mpr ⟨hℓ_lo_nat, hℓ_hi_nat⟩)).trans
          (mul_le_mul_of_nonneg_left hμ_lo_le_μ (by positivity))
        calc (∑ B ∈ (W.powersetCard k').filter (fun B ↦ #(A ∩ B) = ℓ),
              (G(Fin n, p)).real {G | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A G ∧
                goodSubgraph t_val (q_ui : ℝ) α₀ η₂ B G})
            ≤ (#((W.powersetCard k').filter (fun B ↦ #(A ∩ B) = ℓ)) : ℝ) *
                (π_star * Real.exp (-(((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) *
                  bernoulliKL (p : ℝ) ((q_ui : ℝ) + 2 * η₂ / γ₀)))) :=
              (Finset.sum_le_sum hpt_B).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ ((2 : ℝ) ^ k' * (n : ℝ) ^ (k' - ℓ)) *
                (π_star * Real.exp (-(((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) *
                  bernoulliKL (p : ℝ) ((q_ui : ℝ) + 2 * η₂ / γ₀)))) := by
              rw [card_inter_powersetCard_eq_aux hA hℓk, hW_card]
              exact mul_le_mul_of_nonneg_right hNℓ_ub (by positivity)
          _ = ((2 : ℝ) ^ k' * (n : ℝ) ^ (k' - ℓ) *
                Real.exp (-(((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) *
                  bernoulliKL (p : ℝ) ((q_ui : ℝ) + 2 * η₂ / γ₀)))) * π_star := by ring
          _ ≤ ((1 / ((k' : ℝ) * (n : ℝ) ^ 2)) * μ) * π_star :=
              mul_le_mul_of_nonneg_right hr2_ℓ hπ_star_pos.le
          _ = (1 / ((k' : ℝ) * (n : ℝ) ^ 2)) * μ * π_star := by ring
      calc (∑ ℓ ∈ S2, fibSum ℓ)
          ≤ (#S2 : ℝ) * ((1 / ((k' : ℝ) * (n : ℝ) ^ 2)) * μ * π_star) :=
            (Finset.sum_le_sum hpt_ℓ).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (k' : ℝ) * ((1 / ((k' : ℝ) * (n : ℝ) ^ 2)) * μ * π_star) :=
            mul_le_mul_of_nonneg_right (hcard_Icc_le _) (by positivity)
        _ = (1 / (n : ℝ) ^ 2) * μ * π_star := by
            calc (k' : ℝ) * ((1 / ((k' : ℝ) * (n : ℝ) ^ 2)) * μ * π_star)
                = ((1 / (n : ℝ) ^ 2) * μ * π_star) * ((k' : ℝ) / (k' : ℝ)) := by ring
              _ = (1 / (n : ℝ) ^ 2) * μ * π_star := by rw [div_self hk'_pos.ne', mul_one]
        _ ≤ ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ * π_star :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1_div_n2_le hμ_pos.le) hπ_star_pos.le
    let S3 := (Finset.Icc 2 (k' - 1)).filter (fun ℓ ↦ ⌊(1 - γ₀) * (k' : ℝ)⌋₊ + 1 ≤ ℓ)
    have hS3_bound : (∑ ℓ ∈ S3, fibSum ℓ) ≤ ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ * π_star := by
      have hpt_ℓ : ∀ ℓ ∈ S3, fibSum ℓ ≤ ((2 : ℝ) ^ k' * (n : ℝ) ^ ⌈γ₀ * (k' : ℝ)⌉₊) * π_star := by
        intro ℓ hℓS
        obtain ⟨hℓI, hℓ_gt⟩ := Finset.mem_filter.mp hℓS
        have hℓk : ℓ ≤ k' := by have := (Finset.mem_Icc.mp hℓI).2; omega
        have hsub_le_ceil : k' - ℓ ≤ ⌈γ₀ * (k' : ℝ)⌉₊ := by
          have hgt : (1 - γ₀) * (k' : ℝ) < (ℓ : ℝ) :=
            (Nat.lt_floor_add_one ((1 - γ₀) * (k' : ℝ))).trans_le (by exact_mod_cast hℓ_gt)
          have hsub_r : ((k' - ℓ : ℕ) : ℝ) < γ₀ * (k' : ℝ) := by
            rw [Nat.cast_sub hℓk]; linarith
          have hc : ((k' - ℓ : ℕ) : ℝ) < (⌈γ₀ * (k' : ℝ)⌉₊ : ℝ) :=
            hsub_r.trans_le (Nat.le_ceil _)
          exact (Nat.cast_lt.mp hc).le
        dsimp [fibSum]
        rw [hfib_simp ℓ hℓI]
        have hpt_B : ∀ B ∈ (W.powersetCard k').filter (fun B ↦ #(A ∩ B) = ℓ),
            (G(Fin n, p)).real {G | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A G ∧
              goodSubgraph t_val (q_ui : ℝ) α₀ η₂ B G} ≤ π_star := by
          intro B _
          have hmono : (G(Fin n, p)).real {G | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A G ∧
              goodSubgraph t_val (q_ui : ℝ) α₀ η₂ B G} ≤
              (G(Fin n, p)).real {G | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A G} :=
            measureReal_mono (μ := G(Fin n, p)) (fun _ h ↦ h.1) (measure_ne_top _ _)
          exact hmono.trans_eq ((prob_goodSubgraph_eq p hAc).trans hπ_star_def.symm)
        have hNℓ_ub : ((k'.choose ℓ * (m₀ - k').choose (k' - ℓ) : ℕ) : ℝ) ≤
            (2 : ℝ) ^ k' * (n : ℝ) ^ ⌈γ₀ * (k' : ℝ)⌉₊ := by
          have hc1 : k'.choose ℓ ≤ 2 ^ k' := Nat.choose_le_two_pow k' ℓ
          have hc2 : (m₀ - k').choose (k' - ℓ) ≤ n ^ ⌈γ₀ * (k' : ℝ)⌉₊ :=
            ((choose_le_pow_aux _ _).trans (Nat.pow_le_pow_left (by omega) _)).trans
              (Nat.pow_le_pow_right hn1 hsub_le_ceil)
          exact_mod_cast Nat.mul_le_mul hc1 hc2
        calc (∑ B ∈ (W.powersetCard k').filter (fun B ↦ #(A ∩ B) = ℓ),
              (G(Fin n, p)).real {G | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A G ∧
                goodSubgraph t_val (q_ui : ℝ) α₀ η₂ B G})
            ≤ (#((W.powersetCard k').filter (fun B ↦ #(A ∩ B) = ℓ)) : ℝ) * π_star :=
              (Finset.sum_le_sum hpt_B).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ ((2 : ℝ) ^ k' * (n : ℝ) ^ ⌈γ₀ * (k' : ℝ)⌉₊) * π_star := by
              rw [card_inter_powersetCard_eq_aux hA hℓk, hW_card]
              exact mul_le_mul_of_nonneg_right hNℓ_ub hπ_star_pos.le
      have hr3_μ := hR3.trans (mul_le_mul_of_nonneg_left hμ_lo_le_μ (by positivity))
      calc (∑ ℓ ∈ S3, fibSum ℓ)
          ≤ (#S3 : ℝ) * (((2 : ℝ) ^ k' * (n : ℝ) ^ ⌈γ₀ * (k' : ℝ)⌉₊) * π_star) :=
            (Finset.sum_le_sum hpt_ℓ).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (k' : ℝ) * (((2 : ℝ) ^ k' * (n : ℝ) ^ ⌈γ₀ * (k' : ℝ)⌉₊) * π_star) :=
            mul_le_mul_of_nonneg_right (hcard_Icc_le _) (by positivity)
        _ = ((k' : ℝ) * ((2 : ℝ) ^ k' * (n : ℝ) ^ ⌈γ₀ * (k' : ℝ)⌉₊)) * π_star := by ring
        _ ≤ ((1 / (n : ℝ) ^ 2) * μ) * π_star :=
            mul_le_mul_of_nonneg_right hr3_μ hπ_star_pos.le
        _ ≤ ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ * π_star := by
            rw [mul_assoc ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2), mul_assoc (1 / (n : ℝ) ^ 2)]
            exact mul_le_mul_of_nonneg_right h1_div_n2_le (by positivity)
    have hcov_Icc : Finset.Icc 2 (k' - 1) ⊆ ({2} : Finset ℕ) ∪ S1 ∪ S2 ∪ S3 := by
      intro ℓ hℓ
      obtain ⟨h2, _⟩ := Finset.mem_Icc.mp hℓ
      rcases eq_or_lt_of_le h2 with rfl | hgt2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_singleton_self 2)))
      · by_cases hα : ℓ ≤ ⌊α₀ * (k' : ℝ)⌋₊
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hℓ, by omega, hα⟩)))
        · by_cases hγ : ℓ ≤ ⌊(1 - γ₀) * (k' : ℝ)⌋₊
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hℓ, by omega, hγ⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hℓ, by omega⟩)
    calc (∑ ℓ ∈ Finset.Icc 2 (k' - 1), fibSum ℓ)
        ≤ ∑ ℓ ∈ ({2} : Finset ℕ) ∪ S1 ∪ S2 ∪ S3, fibSum ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov_Icc fun ℓ _ _ ↦ hfib_nn ℓ
      _ ≤ (∑ ℓ ∈ ({2} : Finset ℕ), fibSum ℓ) + (∑ ℓ ∈ S1, fibSum ℓ) +
            (∑ ℓ ∈ S2, fibSum ℓ) + (∑ ℓ ∈ S3, fibSum ℓ) := by
          have u1 := sum_union_le_of_nonneg (({2} : Finset ℕ) ∪ S1 ∪ S2) S3 hfib_nn
          have u2 := sum_union_le_of_nonneg (({2} : Finset ℕ) ∪ S1) S2 hfib_nn
          have u3 := sum_union_le_of_nonneg ({2} : Finset ℕ) S1 hfib_nn
          linarith
      _ ≤ (4 / p_min) * ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ * π_star +
            ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ * π_star +
            ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ * π_star +
            ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ * π_star := by
          rw [Finset.sum_singleton]
          linarith
      _ = C_corr * ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ * π_star := by
          rw [hC_corr_def]; ring
  let ιW := {e : Sym2 (Fin n) // e ∈ cliqueSym2 W}
  let edgeSlice : ∀ _ : ιW, _root_.SimpleGraph (Fin n) → Bool :=
    fun e G ↦ decide (_root_.SimpleGraph.graphEdgeIndicator e.1 G = 1)
  have hX_meas : ∀ e : ιW, Measurable (edgeSlice e) := fun e ↦ by
    have hdec : Measurable (fun r : ℝ ↦ decide (r = 1)) := by
      have hfn : (fun r : ℝ ↦ decide (r = 1)) = fun r ↦ if r = 1 then true else false := by
        funext r; by_cases hr : r = 1 <;> simp [hr]
      rw [hfn]
      exact Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
    exact hdec.comp (_root_.SimpleGraph.measurable_graphEdgeIndicator e.1)
  have hX_indep : iIndepFun edgeSlice G(Fin n, p) := by
    let toB : ℝ → Bool := fun r ↦ decide (r = 1)
    have htoB : Measurable toB := by
      have hfn : toB = fun r : ℝ ↦ if r = 1 then true else false := by
        funext r; by_cases hr : r = 1 <;> simp [toB, hr]
      rw [hfn]
      exact Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
    let embI : ιW → {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
      fun e ↦ ⟨e.1, not_isDiag_of_mem_cliqueSym2 e.1 e.2⟩
    have hinj : Function.Injective embI :=
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    exact ((_root_.SimpleGraph.iIndepFun_graphEdgeIndicator_binomialRandom p).precomp hinj).comp
      (fun _ ↦ toB) (fun _ ↦ htoB)
  classical
  let edgesOf : (ιW → Bool) → Finset (Sym2 (Fin n)) := fun z ↦
    (cliqueSym2 W).filter (fun e ↦ ∃ he : e ∈ cliqueSym2 W, z ⟨e, he⟩ = true)
  let goodFromSlice : (ιW → Bool) → Finset (Finset (Fin n)) := fun z ↦
    (W.powersetCard k').filter (fun A ↦
      goodEdgePred t_val (q_ui : ℝ) α₀ η₂ A ((cliqueSym2 A).filter (· ∈ edgesOf z)))
  let isConflictFree : Finset (Finset (Fin n)) → Prop := fun C ↦
    ∀ A ∈ C, ∀ B ∈ C, ¬ (A ≠ B ∧ 2 ≤ #(A ∩ B))
  let maxDisjointCard : (ιW → Bool) → ℕ := fun z ↦
    ((goodFromSlice z).powerset.filter isConflictFree).sup Finset.card
  let f_Y : (ιW → Bool) → ℝ := fun z ↦ (maxDisjointCard z : ℝ)
  have hf_meas : Measurable f_Y := measurable_of_pi_bool f_Y
  have hf_bd : ProbabilityTheory.MartingaleConc.HasBoundedDifferences
      (fun _ : ιW ↦ (1 : ℝ)) f_Y := by
    rw [ProbabilityTheory.MartingaleConc.hasBoundedDifferences_iff_update]
    intro e₀ x y
    have hstep : ∀ z₁ z₂ : ιW → Bool, (∀ e, e ≠ e₀ → z₁ e = z₂ e) →
        maxDisjointCard z₁ ≤ maxDisjointCard z₂ + 1 := by
      intro z₁ z₂ hagree
      let fam₁ := (goodFromSlice z₁).powerset.filter isConflictFree
      have hne₁ : fam₁.Nonempty := ⟨∅, Finset.mem_filter.mpr
        ⟨Finset.empty_mem_powerset _, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩⟩
      obtain ⟨C, hC_mem, hC_sup⟩ := Finset.exists_mem_eq_sup fam₁ hne₁ Finset.card
      obtain ⟨hC_sub, hC_cf⟩ := Finset.mem_filter.mp hC_mem
      have hC_good₁ : C ⊆ goodFromSlice z₁ := Finset.mem_powerset.mp hC_sub
      let C_keep := C.filter (fun A ↦ e₀.1 ∉ cliqueSym2 A)
      let C_drop := C.filter (fun A ↦ e₀.1 ∈ cliqueSym2 A)
      have hsplit : #C = #C_keep + #C_drop := by
        have hc := (Finset.card_filter_add_card_filter_not (s := C)
          (p := fun A ↦ e₀.1 ∉ cliqueSym2 A)).symm
        dsimp [C_keep, C_drop]
        simpa using hc
      have hkeep_mem : C_keep ∈ (goodFromSlice z₂).powerset.filter isConflictFree := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun A hA ↦ ?_,
          fun A hA B hB ↦ hC_cf A (Finset.filter_subset _ _ hA) B (Finset.filter_subset _ _ hB)⟩
        obtain ⟨hAC, hnot_e₀⟩ := Finset.mem_filter.mp hA
        obtain ⟨hAW, hgoodA⟩ := Finset.mem_filter.mp (hC_good₁ hAC)
        refine Finset.mem_filter.mpr ⟨hAW, ?_⟩
        have heq_f : (cliqueSym2 A).filter (· ∈ edgesOf z₁) =
            (cliqueSym2 A).filter (· ∈ edgesOf z₂) := by
          ext e
          simp only [Finset.mem_filter, edgesOf]
          refine and_congr_right fun heA ↦ and_congr_right fun _ ↦ ?_
          have hne_e : ∀ heW : e ∈ cliqueSym2 W, (⟨e, heW⟩ : ιW) ≠ e₀ :=
            fun _ h ↦ hnot_e₀ ((congrArg Subtype.val h) ▸ heA)
          exact exists_congr fun heW ↦ by rw [hagree ⟨e, heW⟩ (hne_e heW)]
        rwa [← heq_f]
      have hkeep_le : #C_keep ≤ maxDisjointCard z₂ :=
        Finset.le_sup (f := Finset.card) hkeep_mem
      have hdrop_le1 : #C_drop ≤ 1 := by
        refine Finset.card_le_one.mpr fun A₁ hA₁ A₂ hA₂ ↦ ?_
        obtain ⟨hA₁C, he₁⟩ := Finset.mem_filter.mp hA₁
        obtain ⟨hA₂C, he₂⟩ := Finset.mem_filter.mp hA₂
        by_contra hne
        have h2 : 2 ≤ #(A₁ ∩ A₂) := by
          rcases e₀ with ⟨e, _⟩
          induction e using Sym2.ind with | _ u v =>
          obtain ⟨hu1, hv1, huv⟩ := mem_cliqueSym2_iff.mp he₁
          obtain ⟨hu2, hv2, _⟩ := mem_cliqueSym2_iff.mp he₂
          have hsub_pair : ({u, v} : Finset (Fin n)) ⊆ A₁ ∩ A₂ := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_inter.mpr ⟨hu1, hu2⟩
            · rw [Finset.mem_singleton.mp hw']
              exact Finset.mem_inter.mpr ⟨hv1, hv2⟩
          exact (Finset.card_pair huv).symm.trans_le (Finset.card_le_card hsub_pair)
        exact hC_cf A₁ hA₁C A₂ hA₂C ⟨hne, h2⟩
      have hsup₁ : maxDisjointCard z₁ = #C := hC_sup
      omega
    have h1 := hstep (Function.update x e₀ y) x fun e he ↦ Function.update_of_ne he y x
    have h2 := hstep x (Function.update x e₀ y) fun e he ↦ (Function.update_of_ne he y x).symm
    dsimp [f_Y]
    rw [abs_le]
    constructor
    · have hr : (maxDisjointCard x : ℝ) ≤
          (maxDisjointCard (Function.update x e₀ y) : ℝ) + 1 := by exact_mod_cast h2
      linarith
    · have hr : (maxDisjointCard (Function.update x e₀ y) : ℝ) ≤
          (maxDisjointCard x : ℝ) + 1 := by exact_mod_cast h1
      linarith
  have hgood_slice_eq : ∀ (G : _root_.SimpleGraph (Fin n)) (A : Finset (Fin n)),
      A ∈ W.powersetCard k' →
      (A ∈ goodFromSlice (fun e ↦ edgeSlice e G) ↔
        goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A G) := by
    intro G A hAW
    have hsubW : cliqueSym2 A ⊆ cliqueSym2 W :=
      cliqueSym2_mono (Finset.mem_powersetCard.mp hAW).1
    have hfilt_eq : (cliqueSym2 A).filter (· ∈ edgesOf (fun e ↦ edgeSlice e G)) =
        graphEdgesIn (cliqueSym2 A) G := by
      ext e
      simp only [Finset.mem_filter, mem_graphEdgesIn, edgesOf, edgeSlice, decide_eq_true_iff,
        _root_.SimpleGraph.graphEdgeIndicator_eq_one_iff]
      exact ⟨fun ⟨heA, _, _, heG⟩ ↦ ⟨heA, heG⟩,
        fun ⟨heA, heG⟩ ↦ ⟨heA, hsubW heA, hsubW heA, heG⟩⟩
    simp only [goodFromSlice, Finset.mem_filter, hAW, true_and, goodSubgraph_def, hfilt_eq]
  obtain ⟨B_Z, hB_Z_def⟩ : ∃ x : ℝ, x = C_corr * ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ ^ 2 := ⟨_, rfl⟩
  have hB_Z_pos : 0 < B_Z := by
    rw [hB_Z_def]
    have : 0 < C_corr := by linarith
    positivity
  have hμ_le_BZ : μ ≤ B_Z := by
    rw [hB_Z_def]
    have hμ_ge_m : (m₀ : ℝ) ^ 2 / (k' : ℝ) ^ 4 ≤ μ := hμ_big.trans hμ_lo_le_μ
    have h1_le_prod : 1 ≤ ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ := by
      have hm := mul_le_mul_of_nonneg_left hμ_ge_m
        (show 0 ≤ (k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2 by positivity)
      have hcan : ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * ((m₀ : ℝ) ^ 2 / (k' : ℝ) ^ 4) = 1 := by
        field_simp [hk'_pos.ne', hm₀_pos.ne']
      rwa [hcan] at hm
    calc μ = 1 * μ := (one_mul μ).symm
      _ ≤ C_corr * (((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ * μ) :=
          mul_le_mul (by linarith)
            (by linarith [mul_le_mul_of_nonneg_right h1_le_prod hμ_pos.le])
            hμ_pos.le (by linarith)
      _ = C_corr * ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ ^ 2 := by ring
  let θ : ℝ := μ / (2 * (μ + B_Z))
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_half : θ ≤ 1 / 2 := by
    dsimp [θ]
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith
  have hθ1 : θ ≤ 1 := hθ_half.trans (by norm_num)
  let X_rv : _root_.SimpleGraph (Fin n) → ℝ :=
    fun G ↦ (#(goodFromSlice (fun e ↦ edgeSlice e G)) : ℝ)
  let Z_rv : _root_.SimpleGraph (Fin n) → ℝ := fun G ↦
    (#(((goodFromSlice (fun e ↦ edgeSlice e G)) ×ˢ
      (goodFromSlice (fun e ↦ edgeSlice e G))).filter
        (fun P ↦ P.1 ≠ P.2 ∧ 2 ≤ #(P.1 ∩ P.2))) : ℝ)
  have hpt_alt : ∀ G : _root_.SimpleGraph (Fin n),
      θ * X_rv G - θ ^ 2 * Z_rv G ≤ f_Y (fun e ↦ edgeSlice e G) := by
    intro G
    refine alteration_independent_bound (goodFromSlice (fun e ↦ edgeSlice e G))
      (fun A B ↦ A ≠ B ∧ 2 ≤ #(A ∩ B)) (fun _ ⟨hne, _⟩ ↦ hne rfl) (fun C hC hcf ↦ ?_) hθ0 hθ1
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC, hcf⟩)
  have hint_bdd : ∀ g : _root_.SimpleGraph (Fin n) → ℝ,
      Integrable g G(Fin n, p) := fun g ↦ by
    let M_g := (Finset.univ : Finset (_root_.SimpleGraph (Fin n))).sup'
      ⟨⊥, Finset.mem_univ ⊥⟩ (fun G ↦ |g G|)
    exact Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable M_g
      (Filter.Eventually.of_forall fun G ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.le_sup' (fun H ↦ |g H|) (Finset.mem_univ G))
  have hint_ind : ∀ (E : Set (_root_.SimpleGraph (Fin n))) {inst : ∀ G, Decidable (G ∈ E)},
      (∫ G, @ite ℝ (G ∈ E) (inst G) 1 0 ∂G(Fin n, p)) = (G(Fin n, p)).real E := by
    intro E inst
    have hfn : (fun G : _root_.SimpleGraph (Fin n) ↦ @ite ℝ (G ∈ E) (inst G) 1 0) =
        E.indicator 1 := by
      funext G; by_cases hG : G ∈ E <;> simp [hG]
    rw [hfn, integral_indicator_one (Set.toFinite E).measurableSet]
  have hint_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → _root_.SimpleGraph (Fin n) → ℝ),
      (∫ G, (∑ i ∈ s, g i G) ∂G(Fin n, p)) = ∑ i ∈ s, ∫ G, g i G ∂G(Fin n, p) := by
    intro ι s g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [integral_add (hint_bdd _) (hint_bdd _), ih]
  have hEX : (∫ G, X_rv G ∂G(Fin n, p)) = μ := by
    have hX_sum : ∀ G, X_rv G = ∑ A ∈ W.powersetCard k',
        (if G ∈ {H | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A H} then (1 : ℝ) else 0) := by
      intro G
      dsimp [X_rv]
      have hfilt : goodFromSlice (fun e ↦ edgeSlice e G) =
          (W.powersetCard k').filter (fun A ↦ goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A G) :=
        Finset.filter_congr fun A hA ↦ by
          have := hgood_slice_eq G A hA
          simp only [goodFromSlice, Finset.mem_filter, hA, true_and] at this
          exact this
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun A _ ↦ by
        let cond := goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A G
        change ((if cond then 1 else 0 : ℕ) : ℝ) = if cond then 1 else 0
        by_cases h : cond <;> simp [h]
    simp_rw [hX_sum]
    rw [hint_sum (W.powersetCard k') (fun A G ↦
      if G ∈ {H | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A H} then (1 : ℝ) else 0)]
    have hterm : ∀ A ∈ W.powersetCard k',
        (∫ G, (if G ∈ {H | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A H} then (1 : ℝ) else 0)
          ∂G(Fin n, p)) = π_star := by
      intro A hA
      rw [hint_ind, prob_goodSubgraph_eq p (Finset.mem_powersetCard.mp hA).2, hπ_star_def]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, hW_card,
      nsmul_eq_mul, ← hμ_def]
  obtain ⟨I_Z, hI_Z_def⟩ : ∃ x : ℝ, x = ∫ G, Z_rv G ∂G(Fin n, p) := ⟨_, rfl⟩
  have hEZ : I_Z ≤ B_Z := by
    rw [hI_Z_def]
    let pairsW := ((W.powersetCard k') ×ˢ (W.powersetCard k')).filter
      (fun P ↦ P.1 ≠ P.2 ∧ 2 ≤ #(P.1 ∩ P.2))
    have hZ_sum : ∀ G, Z_rv G = ∑ P ∈ pairsW,
        (if G ∈ {H | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ P.1 H ∧
          goodSubgraph t_val (q_ui : ℝ) α₀ η₂ P.2 H} then (1 : ℝ) else 0) := by
      intro G
      dsimp [Z_rv]
      have hset_eq : ((goodFromSlice (fun e ↦ edgeSlice e G)) ×ˢ
          (goodFromSlice (fun e ↦ edgeSlice e G))).filter
            (fun P ↦ P.1 ≠ P.2 ∧ 2 ≤ #(P.1 ∩ P.2)) =
          pairsW.filter (fun P ↦ goodSubgraph t_val (q_ui : ℝ) α₀ η₂ P.1 G ∧
            goodSubgraph t_val (q_ui : ℝ) α₀ η₂ P.2 G) := by
        ext ⟨A, B⟩
        simp only [pairsW, Finset.mem_filter, Finset.mem_product]
        by_cases hA : A ∈ W.powersetCard k' <;> by_cases hB : B ∈ W.powersetCard k'
        · rw [hgood_slice_eq G A hA, hgood_slice_eq G B hB]
          tauto
        · have hnB : B ∉ goodFromSlice (fun e ↦ edgeSlice e G) :=
            fun h ↦ hB (Finset.mem_filter.mp h).1
          simp [hB, hnB]
        · have hnA : A ∉ goodFromSlice (fun e ↦ edgeSlice e G) :=
            fun h ↦ hA (Finset.mem_filter.mp h).1
          simp [hA, hnA]
        · have hnA : A ∉ goodFromSlice (fun e ↦ edgeSlice e G) :=
            fun h ↦ hA (Finset.mem_filter.mp h).1
          simp [hA, hnA]
      rw [hset_eq, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun P _ ↦ by
        change ((if goodSubgraph t_val (q_ui : ℝ) α₀ η₂ P.1 G ∧
            goodSubgraph t_val (q_ui : ℝ) α₀ η₂ P.2 G then 1 else 0 : ℕ) : ℝ) =
          if goodSubgraph t_val (q_ui : ℝ) α₀ η₂ P.1 G ∧
            goodSubgraph t_val (q_ui : ℝ) α₀ η₂ P.2 G then 1 else 0
        split_ifs
        exacts [Nat.cast_one, Nat.cast_zero]
    have hZ_int : (∫ G, Z_rv G ∂G(Fin n, p)) =
        ∑ P ∈ pairsW, (G(Fin n, p)).real {H | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ P.1 H ∧
          goodSubgraph t_val (q_ui : ℝ) α₀ η₂ P.2 H} := by
      simp_rw [hZ_sum]
      exact (hint_sum pairsW (fun P G ↦
        if G ∈ {H | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ P.1 H ∧
          goodSubgraph t_val (q_ui : ℝ) α₀ η₂ P.2 H} then (1 : ℝ) else 0)).trans
        (Finset.sum_congr rfl fun P _ ↦
          hint_ind {H | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ P.1 H ∧
            goodSubgraph t_val (q_ui : ℝ) α₀ η₂ P.2 H})
    rw [hZ_int]
    have hprod_sum : (∑ P ∈ pairsW,
        (G(Fin n, p)).real {H | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ P.1 H ∧
          goodSubgraph t_val (q_ui : ℝ) α₀ η₂ P.2 H}) =
        ∑ A ∈ W.powersetCard k', ∑ B ∈ (W.powersetCard k').filter (fun B ↦ B ≠ A ∧ 2 ≤ #(A ∩ B)),
          (G(Fin n, p)).real {H | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A H ∧
            goodSubgraph t_val (q_ui : ℝ) α₀ η₂ B H} := by
      dsimp [pairsW]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun B _ ↦ by
        dsimp only
        by_cases hAB : A = B
        · subst hAB; simp
        · have hBA : B ≠ A := Ne.symm hAB
          simp [hAB, hBA]
    rw [hprod_sum]
    calc (∑ A ∈ W.powersetCard k',
          ∑ B ∈ (W.powersetCard k').filter (fun B ↦ B ≠ A ∧ 2 ≤ #(A ∩ B)),
            (G(Fin n, p)).real {H | goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A H ∧
              goodSubgraph t_val (q_ui : ℝ) α₀ η₂ B H})
        ≤ ∑ _A ∈ W.powersetCard k', C_corr * ((k' : ℝ) ^ 4 / (m₀ : ℝ) ^ 2) * μ * π_star :=
          Finset.sum_le_sum hrow_Z
      _ = B_Z := by
          rw [Finset.sum_const, Finset.card_powersetCard, hW_card, nsmul_eq_mul, hB_Z_def, hμ_def]
          ring
  obtain ⟨t_mcd, ht_mcd_def⟩ : ∃ x : ℝ,
      x = (m₀ : ℝ) ^ 2 / (8 * C_corr * (k' : ℝ) ^ 4) := ⟨_, rfl⟩
  have ht_mcd_nn : 0 ≤ t_mcd := by
    rw [ht_mcd_def]; have : 0 < C_corr := by linarith
    positivity
  obtain ⟨I_Y, hI_Y_def⟩ : ∃ x : ℝ,
      x = ∫ G, f_Y (fun e ↦ edgeSlice e G) ∂G(Fin n, p) := ⟨_, rfl⟩
  have hint_alt : θ * μ - θ ^ 2 * I_Z ≤ I_Y := by
    have h := integral_mono (hint_bdd _) (hint_bdd _) hpt_alt
    rwa [integral_sub (hint_bdd _) (hint_bdd _), integral_const_mul, integral_const_mul,
      hEX, ← hI_Z_def, ← hI_Y_def] at h
  clear hEX hI_Z_def
  have hEY_ge : t_mcd ≤ I_Y := by
    have hEZ_mul : θ ^ 2 * I_Z ≤ θ ^ 2 * B_Z :=
      mul_le_mul_of_nonneg_left hEZ (sq_nonneg θ)
    have hθ_BZ : θ * B_Z ≤ μ / 2 := by
      dsimp [θ]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith [sq_nonneg μ, show μ * (2 * (μ + B_Z)) = μ * B_Z * 2 + 2 * μ ^ 2 by ring]
    have hquad : μ ^ 2 / (4 * (μ + B_Z)) ≤ θ * μ - θ ^ 2 * B_Z := by
      have h1 : θ * (μ / 2) ≤ θ * (μ - θ * B_Z) :=
        mul_le_mul_of_nonneg_left (by linarith) hθ0
      have h2 : θ * (μ / 2) = μ ^ 2 / (4 * (μ + B_Z)) := by
        dsimp [θ]; rw [div_mul_div_comm]; congr 1 <;> ring
      linarith [show θ * (μ - θ * B_Z) = θ * μ - θ ^ 2 * B_Z by ring]
    have ht_le_quad : t_mcd ≤ μ ^ 2 / (4 * (μ + B_Z)) := by
      have hden : 4 * (μ + B_Z) ≤ 8 * B_Z := by linarith
      calc t_mcd = μ ^ 2 / (8 * B_Z) := by
            rw [ht_mcd_def, hB_Z_def]
            have hC_ne : C_corr ≠ 0 := by linarith
            field_simp [hC_ne, hk'_pos.ne', hm₀_pos.ne', hμ_pos.ne']
        _ ≤ μ ^ 2 / (4 * (μ + B_Z)) :=
            div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity) hden
    linarith
  have hsub_mcd : {G : _root_.SimpleGraph (Fin n) |
      ∀ K ∈ W.powersetCard k', ¬ G.IsLocalStableSet t_val (K : Set (Fin n))} ⊆
      {G | f_Y (fun e ↦ edgeSlice e G) - I_Y ≤ -t_mcd} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    have hemp_good : goodFromSlice (fun e ↦ edgeSlice e G) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      have hAW : A ∈ W.powersetCard k' := (Finset.mem_filter.mp hA).1
      have hgood : goodSubgraph t_val (q_ui : ℝ) α₀ η₂ A G :=
        (hgood_slice_eq G A hAW).mp hA
      exact hG A hAW (isLocalStableSet_of_goodSubgraph hgood)
    have hf0 : f_Y (fun e ↦ edgeSlice e G) = 0 := by
      dsimp [f_Y, maxDisjointCard]
      rw [hemp_good]
      have hp_emp : ((∅ : Finset (Finset (Fin n))).powerset.filter isConflictFree) = {∅} := by
        ext C
        simp only [Finset.powerset_empty, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨And.left, fun h ↦ ⟨h, h ▸ fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩⟩
      rw [hp_emp, Finset.sup_singleton, Finset.card_empty, Nat.cast_zero]
    rw [hf0]
    linarith
  have hmcd := ProbabilityTheory.MartingaleConc.mcdiarmid_le_neg
    hX_meas hX_indep hf_meas hf_bd ht_mcd_nn
  have hsum_c : (∑ _e : ιW, (1 : ℝ) ^ 2) = (m₀.choose 2 : ℝ) := by
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [Fintype.card_coe, card_cliqueSym2, hW_card]
  rw [← hI_Y_def, hsum_c] at hmcd
  clear hI_Y_def
  refine (measureReal_mono (μ := G(Fin n, p)) hsub_mcd (measure_ne_top _ _)).trans (hmcd.trans ?_)
  have hm₀_ch_pos : (0 : ℝ) < (m₀.choose 2 : ℝ) := by
    have hch : 0 < m₀.choose 2 := Nat.choose_pos (by omega)
    exact Nat.cast_pos.mpr hch
  have hm₀_ch_le : (m₀.choose 2 : ℝ) ≤ (m₀ : ℝ) ^ 2 / 2 := by
    have h1 : 2 * m₀.choose 2 ≤ m₀ * m₀ := by
      have hc : 2 * m₀.choose 2 = m₀ * (m₀ - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m₀).two_dvd]
      exact hc.trans_le (Nat.mul_le_mul_left m₀ (Nat.sub_le m₀ 1))
    have hr : 2 * (m₀.choose 2 : ℝ) ≤ (m₀ : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h1
    linarith
  have hrate_ge : 2 * (n : ℝ) ≤ 2 * t_mcd ^ 2 / (m₀.choose 2 : ℝ) := by
    calc 2 * (n : ℝ)
        ≤ (m₀ : ℝ) ^ 2 / (16 * C_corr ^ 2 * (k' : ℝ) ^ 8) := hMcd_rate
      _ = 2 * t_mcd ^ 2 / ((m₀ : ℝ) ^ 2 / 2) := by
          rw [ht_mcd_def]
          have hC_ne : C_corr ≠ 0 := by linarith
          field_simp [hC_ne, hk'_pos.ne', hm₀_pos.ne']; ring
      _ ≤ 2 * t_mcd ^ 2 / (m₀.choose 2 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hm₀_ch_pos hm₀_ch_le
  rw [show -2 * t_mcd ^ 2 / (m₀.choose 2 : ℝ) = -(2 * t_mcd ^ 2 / (m₀.choose 2 : ℝ)) by ring]
  exact Real.exp_le_exp.mpr (by linarith)

end OverlapCorrelation

end PaperLib.SimpleGraph
