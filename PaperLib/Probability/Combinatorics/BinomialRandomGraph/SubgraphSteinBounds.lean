module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SubgraphWalshModel

/-!
# Rademacher Malliavin–Stein `L²` Bounds for Subgraph Counts

Direct connected-quadruple `O(((1 - p) Ψ)^{-1/2})` `L²` bounds on both the Stein-weight error
`1 - rademacherSteinWeight p F` and the Malliavin–Stein divergence remainder `rademacherDiv p u_F`
for standardized non-induced subgraph copy counts `F = subgraphWalshNormalized φ p G₀` on
`G(V, p)`, proved under standard Lean axioms without appealing to second-order Poincaré sums
`B₁..B₅`.

## Main results

* `PaperLib.SimpleGraph.exists_rademacherStein_subgraphWalshNormalized_le`: uniform
  `O(((1 - p) Ψ)^{-1/2})` `L²` bounds on both `1 - rademacherSteinWeight` and `rademacherDiv` for
  `subgraphWalshNormalized` across all `|W| ≤ |V|`, `φ`, and `p ∈ (0, 1)`.

## References

* A. Röllin (2022), "Kolmogorov bounds for the normal approximation of the number of triangles in
  the Erdős–Rényi random graph", *Probab. Theory Related Fields* 184, 561–593,
  doi:10.1007/s00440-022-01134-1.
* N. Privault and G. Serafin (2020), "Normal approximation for sums of discrete U-statistics —
  application to Kolmogorov bounds in random subgraph counting", *Bernoulli* 26(1), 587–615,
  doi:10.3150/19-BEJ1139.
-/

universe u v

public section

noncomputable section

open Finset Function MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal ProbabilityTheory

namespace PaperLib.SimpleGraph

open PaperLib.Probability

section SteinAndDivHelpers

private lemma subgraphScalingPsi_pos_local (V : Type*) {W : Type*} [Fintype V] [Fintype W]
    {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥) (hcard : Fintype.card W ≤ Fintype.card V)
    {p : ℝ} (hp0 : 0 < p) :
    0 < sInf ((fun H : G₀.Subgraph ↦
      (Fintype.card V : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard) ''
      {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard}) := by
  have hv₀_pos : 1 ≤ Fintype.card W := by
    obtain ⟨e, _⟩ := SimpleGraph.edgeSet_nonempty.mpr hG₀
    induction e using Sym2.ind with | _ w _ => exact Fintype.card_pos_iff.mpr ⟨w⟩
  have hn_pos : 1 ≤ Fintype.card V := hv₀_pos.trans hcard
  have hne : {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard}.Nonempty := ⟨⊤, by
    change 1 ≤ (⊤ : G₀.Subgraph).edgeSet.ncard; rw [Subgraph.edgeSet_top]
    exact (Set.ncard_pos (Set.toFinite _)).mpr (SimpleGraph.edgeSet_nonempty.mpr hG₀)⟩
  have hfin := (Set.toFinite {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard}).image
    (fun H : G₀.Subgraph ↦ (Fintype.card V : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard)
  rw [hfin.lt_csInf_iff (hne.image _)]
  rintro _ ⟨H, _, rfl⟩; have hn_r : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hn_pos; positivity

private lemma sum_pair_pair_eq_fin_four {α M : Type*} [Fintype α] [AddCommMonoid M]
    (g : (Fin 4 → α) → M) :
    ∑ fg₁ : α × α, ∑ fg₂ : α × α, g ![fg₁.1, fg₁.2, fg₂.1, fg₂.2] = ∑ q : Fin 4 → α, g q := by
  let e : ((α × α) × (α × α)) ≃ (Fin 4 → α) :=
    ⟨fun p ↦ ![p.1.1, p.1.2, p.2.1, p.2.2], fun q ↦ ((q 0, q 1), (q 2, q 3)),
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun q ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← Fintype.sum_prod_type' (fun x y : α × α ↦ g ![x.1, x.2, y.1, y.2])]
  exact Fintype.sum_equiv e _ g fun _ ↦ rfl

private lemma sum_swap_kl_fg {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (S : Finset ℕ) [DecidableEq ℕ] (F : ℕ → ℕ → ι₁ → ι₂ → ℝ) :
    ∑ k ∈ S, ∑ l ∈ S.erase k, ∑ x : ι₁, ∑ y : ι₂, F k l x y =
      ∑ x : ι₁, ∑ y : ι₂, ∑ k ∈ S, ∑ l ∈ S.erase k, F k l x y := by
  have h1 : ∑ k ∈ S, ∑ l ∈ S.erase k, ∑ x : ι₁, ∑ y : ι₂, F k l x y =
      ∑ k ∈ S, ∑ x : ι₁, ∑ l ∈ S.erase k, ∑ y : ι₂, F k l x y :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h2 : ∑ k ∈ S, ∑ l ∈ S.erase k, ∑ y : ι₂, F k l x y =
      ∑ k ∈ S, ∑ y : ι₂, ∑ l ∈ S.erase k, F k l x y :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h2, Finset.sum_comm]

private lemma sum_filter_pair_eq {α : Type*} [Fintype α] (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (f : α → α → ℝ) :
    ∑ a ∈ Finset.univ.filter P, ∑ b ∈ Finset.univ.filter Q, f a b =
      ∑ ab : α × α, if P ab.1 ∧ Q ab.2 then f ab.1 ab.2 else 0 := by
  rw [Fintype.sum_prod_type' (fun a b ↦ if P a ∧ Q b then f a b else 0)]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : P a
  · simp only [ha, ↓reduceIte, true_and]
  · simp only [ha, ↓reduceIte, false_and, Finset.sum_const_zero]

private lemma card_erase_union_erase_le {V W : Type*} [Finite W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (G₀ : SimpleGraph W) (f g : W ↪ V) (k : ℕ) :
    ((edgeCoords φ G₀ f).erase k ∪ (edgeCoords φ G₀ g).erase k).card ≤ 2 * G₀.edgeSet.ncard :=
  (Finset.card_union_le _ _).trans (by
    have ha := (Finset.card_erase_le (s := edgeCoords φ G₀ f) (a := k)).trans_eq
      (card_edgeCoords φ G₀ f)
    have hb := (Finset.card_erase_le (s := edgeCoords φ G₀ g) (a := k)).trans_eq
      (card_edgeCoords φ G₀ g)
    omega)

private lemma hasRademacherDiv_congr_ae {p : ℕ → ℝ}
    {S : Finset ℕ} {u₁ u₂ : ℕ → (ℕ → ℝ) → ℝ} (hs1 : ∀ k ∉ S, u₁ k = 0)
    (hs2 : ∀ k ∉ S, u₂ k = 0) (hae : ∀ k ∈ S, u₁ k =ᵐ[rademacherSeqLaw p] u₂ k)
    {K : (ℕ → ℝ) → ℝ} (hdiv : HasRademacherDiv p u₂ K) :
    HasRademacherDiv p u₁ K := by
  let μ := rademacherSeqLaw p
  have hae_all (k : ℕ) : u₁ k =ᵐ[μ] u₂ k :=
    if hk : k ∈ S then hae k hk else by rw [hs1 k hk, hs2 k hk]
  rw [hasRademacherDiv_iff] at hdiv ⊢
  refine ⟨fun k ↦ (hdiv.1 k).ae_eq (hae_all k).symm,
    hdiv.2.1.congr fun k ↦ integral_congr_ae ((hae_all k).symm.mono fun x hx ↦ by dsimp; rw [hx]),
    hdiv.2.2.1, fun G hG ↦ ?_⟩
  rw [← hdiv.2.2.2 G hG]
  refine integral_congr_ae ?_
  filter_upwards [(ae_ball_iff S.countable_toSet).mpr fun k hk ↦ hae k hk] with x hx
  rw [tsum_eq_sum (s := S) fun k hk ↦ by simp [hs1 k hk],
    tsum_eq_sum (s := S) fun k hk ↦ by simp [hs2 k hk]]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [hx k hk]

private def uStein {V W : Type*} [Fintype V] [Fintype W] (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ)
    (p : unitInterval) (G₀ : SimpleGraph W) (c_norm : ℝ) (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  c_norm ^ 2 * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) *
    ∑ f ∈ Finset.univ.filter (fun f : W ↪ V ↦ k ∈ edgeCoords φ G₀ f),
      ∑ g ∈ Finset.univ.filter (fun g : W ↪ V ↦ k ∈ edgeCoords φ G₀ g),
        subgraphPairTerm φ p G₀ f g k x

private lemma uStein_supp {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (p : unitInterval) (G₀ : SimpleGraph W)
    (c_norm : ℝ) {k : ℕ} (hk : k ∉ subgraphAllEdgeCoords φ) :
    uStein φ p G₀ c_norm k = 0 := by
  classical
  ext x; simp only [uStein, Pi.zero_apply]
  rw [show Finset.univ.filter (fun f : W ↪ V ↦ k ∈ edgeCoords φ G₀ f) = ∅ from by
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun h ↦ hk (edgeCoords_subset_subgraphAllEdgeCoords φ G₀ f h), Finset.sum_empty,
    mul_zero]

private lemma uStein_adapt {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (p : unitInterval) (G₀ : SimpleGraph W)
    (c_norm : ℝ) (k : ℕ) (x : ℕ → ℝ) (c : ℝ) :
    uStein φ p G₀ c_norm k (Function.update x k c) = uStein φ p G₀ c_norm k x := by
  classical
  dsimp only [uStein]; congr 1
  exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦
    subgraphPairTerm_update_self φ p G₀ f g k x c

private lemma memLp_uStein {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (c_norm : ℝ) (k : ℕ) :
    MemLp (uStein φ p G₀ c_norm k) 2 (rademacherSeqLaw (fun _ ↦ (p : ℝ))) := by
  classical
  exact (MeasureTheory.memLp_finsetSum _ fun f _ ↦
    MeasureTheory.memLp_finsetSum _ fun g _ ↦ memLp_subgraphPairTerm φ hp0 hp1 G₀ f g k).const_mul _

private lemma sum_sq_uStein_le {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (c_norm : ℝ) :
    ∑ k ∈ subgraphAllEdgeCoords φ, ∫ x, (uStein φ p G₀ c_norm k x) ^ 2
        ∂(rademacherSeqLaw (fun _ ↦ (p : ℝ))) ≤
      c_norm ^ 4 * (1 - (p : ℝ)) * (G₀.edgeSet.ncard : ℝ) * (2 : ℝ) ^ (4 * G₀.edgeSet.ncard) *
        ∑ q : Fin 4 → (W ↪ V), if IsConnectedQuadruple φ G₀ q then
          (p : ℝ) ^ (Finset.univ.biUnion fun i ↦ edgeCoords φ G₀ (q i)).card else 0 := by
  classical
  let μ := rademacherSeqLaw (fun _ ↦ (p : ℝ))
  have hpIcc : ∀ _ : ℕ, (p : ℝ) ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0.le, hp1.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have hall := ae_all_iff.mpr fun j ↦ ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc j
  let e₀ := G₀.edgeSet.ncard
  have hdiag_term (k : ℕ) (f₁ g₁ f₂ g₂ : W ↪ V) (_ : k ∈ edgeCoords φ G₀ f₁) :
      (p : ℝ) * ∫ x, subgraphPairTerm φ p G₀ f₁ g₁ k x *
          subgraphPairTerm φ p G₀ f₂ g₂ k x ∂μ ≤
        (2 : ℝ) ^ (4 * e₀) * (p : ℝ) ^ (Finset.univ.biUnion fun i : Fin 4 ↦
          edgeCoords φ G₀ (![f₁, g₁, f₂, g₂] i)).card := by
    let U₁ := (edgeCoords φ G₀ f₁).erase k ∪ (edgeCoords φ G₀ g₁).erase k
    let U₂ := (edgeCoords φ G₀ f₂).erase k ∪ (edgeCoords φ G₀ g₂).erase k
    have hU1 : U₁.card ≤ 2 * e₀ := card_erase_union_erase_le φ G₀ f₁ g₁ k
    have hU2 : U₂.card ≤ 2 * e₀ := card_erase_union_erase_le φ G₀ f₂ g₂ k
    have hunion_sub : (Finset.univ.biUnion fun i : Fin 4 ↦ edgeCoords φ G₀ (![f₁, g₁, f₂, g₂] i)) ⊆
        insert k (U₁ ∪ U₂) := by
      intro j hj; rw [Finset.mem_biUnion] at hj; obtain ⟨i, _, hij⟩ := hj
      by_cases hjk : j = k
      · subst hjk; exact Finset.mem_insert_self j _
      · refine Finset.mem_insert_of_mem ?_; fin_cases i
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hjk, hij⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hjk, hij⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hjk, hij⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hjk, hij⟩))
    have hint_le : ∫ x, subgraphPairTerm φ p G₀ f₁ g₁ k x *
          subgraphPairTerm φ p G₀ f₂ g₂ k x ∂μ ≤
        (2 * (p : ℝ)) ^ (U₁ ∪ U₂).card :=
      integral_mul_le_two_mul_pow_of_le_plusIndProd hp0 hp1
        (memLp_subgraphPairTerm φ hp0 hp1 G₀ f₁ g₁ k)
        (memLp_subgraphPairTerm φ hp0 hp1 G₀ f₂ g₂ k)
        (hall.mono fun x hx ↦ subgraphPairTerm_nonneg_and_le_plusIndProd φ hp0 hp1 G₀ f₁ g₁ k
          fun j _ ↦ hx j)
        (hall.mono fun x hx ↦ subgraphPairTerm_nonneg_and_le_plusIndProd φ hp0 hp1 G₀ f₂ g₂ k
          fun j _ ↦ hx j)
    refine (mul_le_mul_of_nonneg_left hint_le hp0.le).trans ?_
    rw [show (p : ℝ) * (2 * (p : ℝ)) ^ (U₁ ∪ U₂).card =
        (p : ℝ) ^ 1 * (2 * (p : ℝ)) ^ (U₁ ∪ U₂).card from by rw [pow_one]]
    exact pow_mul_two_mul_pow_le_quad hp0 hp1 (e₀ := e₀)
      ((Finset.card_union_le U₁ U₂).trans (by omega))
      ((Finset.card_le_card hunion_sub).trans (Finset.card_insert_le _ _))
  have hsq_k (k : ℕ) : ∫ x, (uStein φ p G₀ c_norm k x) ^ 2 ∂μ =
      c_norm ^ 4 * (1 - (p : ℝ)) * ∑ fg₁ : (W ↪ V) × (W ↪ V), ∑ fg₂ : (W ↪ V) × (W ↪ V),
        if k ∈ edgeCoords φ G₀ fg₁.1 ∧ k ∈ edgeCoords φ G₀ fg₁.2 ∧
            k ∈ edgeCoords φ G₀ fg₂.1 ∧ k ∈ edgeCoords φ G₀ fg₂.2 then
          (p : ℝ) * ∫ x, subgraphPairTerm φ p G₀ fg₁.1 fg₁.2 k x *
            subgraphPairTerm φ p G₀ fg₂.1 fg₂.2 k x ∂μ
        else 0 := by
    have hpt (x : ℕ → ℝ) : (uStein φ p G₀ c_norm k x) ^ 2 =
        c_norm ^ 4 * ((p : ℝ) * (1 - (p : ℝ))) *
          ∑ fg₁ : (W ↪ V) × (W ↪ V), ∑ fg₂ : (W ↪ V) × (W ↪ V),
            if k ∈ edgeCoords φ G₀ fg₁.1 ∧ k ∈ edgeCoords φ G₀ fg₁.2 ∧
                k ∈ edgeCoords φ G₀ fg₂.1 ∧ k ∈ edgeCoords φ G₀ fg₂.2 then
              subgraphPairTerm φ p G₀ fg₁.1 fg₁.2 k x *
                subgraphPairTerm φ p G₀ fg₂.1 fg₂.2 k x else 0 := by
      dsimp only [uStein]
      rw [mul_pow, mul_pow, show (c_norm ^ 2) ^ 2 = c_norm ^ 4 by ring,
        Real.sq_sqrt (mul_pos hp0 (sub_pos.mpr hp1)).le,
        sum_filter_pair_eq (fun f ↦ k ∈ edgeCoords φ G₀ f) (fun g ↦ k ∈ edgeCoords φ G₀ g),
        sq, Finset.sum_mul_sum]
      congr 1; refine Finset.sum_congr rfl fun fg₁ _ ↦ Finset.sum_congr rfl fun fg₂ _ ↦ ?_
      by_cases h12 : k ∈ edgeCoords φ G₀ fg₁.1 ∧ k ∈ edgeCoords φ G₀ fg₁.2 <;>
        by_cases h34 : k ∈ edgeCoords φ G₀ fg₂.1 ∧ k ∈ edgeCoords φ G₀ fg₂.2 <;>
        simp [h12, h34]
    have hint_f (fg₁ fg₂ : (W ↪ V) × (W ↪ V)) : Integrable (fun x ↦
        if k ∈ edgeCoords φ G₀ fg₁.1 ∧ k ∈ edgeCoords φ G₀ fg₁.2 ∧
            k ∈ edgeCoords φ G₀ fg₂.1 ∧ k ∈ edgeCoords φ G₀ fg₂.2 then
          subgraphPairTerm φ p G₀ fg₁.1 fg₁.2 k x *
            subgraphPairTerm φ p G₀ fg₂.1 fg₂.2 k x else 0) μ := by
      split_ifs
      · exact (memLp_subgraphPairTerm φ hp0 hp1 G₀ fg₁.1 fg₁.2 k).integrable_mul
          (memLp_subgraphPairTerm φ hp0 hp1 G₀ fg₂.1 fg₂.2 k)
      · exact integrable_zero _ _ _
    simp_rw [hpt, integral_const_mul]
    rw [integral_finsetSum (f := fun fg₁ x ↦ ∑ fg₂ : (W ↪ V) × (W ↪ V),
        if k ∈ edgeCoords φ G₀ fg₁.1 ∧ k ∈ edgeCoords φ G₀ fg₁.2 ∧
            k ∈ edgeCoords φ G₀ fg₂.1 ∧ k ∈ edgeCoords φ G₀ fg₂.2 then
          subgraphPairTerm φ p G₀ fg₁.1 fg₁.2 k x *
            subgraphPairTerm φ p G₀ fg₂.1 fg₂.2 k x else 0)
        _ fun fg₁ _ ↦ integrable_finsetSum _ fun fg₂ _ ↦ hint_f fg₁ fg₂,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun fg₁ _ ↦ ?_
    rw [integral_finsetSum (f := fun fg₂ x ↦
        if k ∈ edgeCoords φ G₀ fg₁.1 ∧ k ∈ edgeCoords φ G₀ fg₁.2 ∧
            k ∈ edgeCoords φ G₀ fg₂.1 ∧ k ∈ edgeCoords φ G₀ fg₂.2 then
          subgraphPairTerm φ p G₀ fg₁.1 fg₁.2 k x *
            subgraphPairTerm φ p G₀ fg₂.1 fg₂.2 k x else 0)
        _ fun fg₂ _ ↦ hint_f fg₁ fg₂, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun fg₂ _ ↦ ?_
    split_ifs
    · ring
    · simp only [integral_zero, mul_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ hsq_k k, ← Finset.mul_sum]
  suffices hinner :
      ∑ k ∈ subgraphAllEdgeCoords φ, ∑ fg₁ : (W ↪ V) × (W ↪ V), ∑ fg₂ : (W ↪ V) × (W ↪ V),
        (if k ∈ edgeCoords φ G₀ fg₁.1 ∧ k ∈ edgeCoords φ G₀ fg₁.2 ∧
            k ∈ edgeCoords φ G₀ fg₂.1 ∧ k ∈ edgeCoords φ G₀ fg₂.2 then
          (p : ℝ) * ∫ x, subgraphPairTerm φ p G₀ fg₁.1 fg₁.2 k x *
            subgraphPairTerm φ p G₀ fg₂.1 fg₂.2 k x ∂μ else 0) ≤
      (e₀ : ℝ) * (2 : ℝ) ^ (4 * e₀) *
        ∑ q : Fin 4 → (W ↪ V), if IsConnectedQuadruple φ G₀ q then
          (p : ℝ) ^ (Finset.univ.biUnion fun i ↦ edgeCoords φ G₀ (q i)).card else 0 from
    (mul_le_mul_of_nonneg_left hinner
      (mul_nonneg (by positivity) (sub_nonneg.mpr hp1.le))).trans_eq (by ring)
  rw [Finset.sum_comm]
  calc ∑ fg₁ : (W ↪ V) × (W ↪ V), ∑ k ∈ subgraphAllEdgeCoords φ, ∑ fg₂ : (W ↪ V) × (W ↪ V), _
      = ∑ fg₁ : (W ↪ V) × (W ↪ V), ∑ fg₂ : (W ↪ V) × (W ↪ V),
          ∑ k ∈ subgraphAllEdgeCoords φ, _ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ ∑ fg₁ : (W ↪ V) × (W ↪ V), ∑ fg₂ : (W ↪ V) × (W ↪ V),
          (e₀ : ℝ) * (2 : ℝ) ^ (4 * e₀) *
            (if IsConnectedQuadruple φ G₀ ![fg₁.1, fg₁.2, fg₂.1, fg₂.2] then
              (p : ℝ) ^ (Finset.univ.biUnion fun i : Fin 4 ↦
                edgeCoords φ G₀ (![fg₁.1, fg₁.2, fg₂.1, fg₂.2] i)).card else 0) := by
        refine Finset.sum_le_sum fun fg₁ _ ↦ Finset.sum_le_sum fun fg₂ _ ↦ ?_
        by_cases hconn : IsConnectedQuadruple φ G₀ ![fg₁.1, fg₁.2, fg₂.1, fg₂.2]
        · simp only [hconn, ↓reduceIte]
          calc ∑ k ∈ subgraphAllEdgeCoords φ,
                (if k ∈ edgeCoords φ G₀ fg₁.1 ∧ k ∈ edgeCoords φ G₀ fg₁.2 ∧
                    k ∈ edgeCoords φ G₀ fg₂.1 ∧ k ∈ edgeCoords φ G₀ fg₂.2 then
                  (p : ℝ) * ∫ x, subgraphPairTerm φ p G₀ fg₁.1 fg₁.2 k x *
                    subgraphPairTerm φ p G₀ fg₂.1 fg₂.2 k x ∂μ else 0)
              ≤ ∑ k ∈ edgeCoords φ G₀ fg₁.1,
                  (2 : ℝ) ^ (4 * e₀) * (p : ℝ) ^ (Finset.univ.biUnion fun i : Fin 4 ↦
                    edgeCoords φ G₀ (![fg₁.1, fg₁.2, fg₂.1, fg₂.2] i)).card := by
                rw [← Finset.sum_filter]
                exact (Finset.sum_le_sum fun k hk ↦ hdiag_term k fg₁.1 fg₁.2 fg₂.1 fg₂.2
                  (Finset.mem_filter.mp hk).2.1).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg
                    (fun k hk ↦ (Finset.mem_filter.mp hk).2.1) fun _ _ _ ↦ by positivity)
            _ = (e₀ : ℝ) * (2 : ℝ) ^ (4 * e₀) * (p : ℝ) ^ (Finset.univ.biUnion fun i : Fin 4 ↦
                    edgeCoords φ G₀ (![fg₁.1, fg₁.2, fg₂.1, fg₂.2] i)).card := by
                rw [Finset.sum_const, card_edgeCoords, nsmul_eq_mul, mul_assoc]
        · simp only [hconn, ↓reduceIte, mul_zero]
          exact Finset.sum_nonpos fun k _ ↦ by
            split_ifs with hk
            · exact absurd (isConnectedQuadruple_of_pair_bridge φ G₀
                (Finset.not_disjoint_iff.mpr ⟨k, hk.1, hk.2.1⟩)
                (Finset.not_disjoint_iff.mpr ⟨k, hk.2.2.1, hk.2.2.2⟩)
                (Finset.not_disjoint_iff.mpr ⟨k, Finset.mem_union_left _ hk.1,
                  Finset.mem_union_left _ hk.2.2.1⟩)) hconn
            · exact le_rfl
    _ = (e₀ : ℝ) * (2 : ℝ) ^ (4 * e₀) *
          ∑ q : Fin 4 → (W ↪ V), if IsConnectedQuadruple φ G₀ q then
            (p : ℝ) ^ (Finset.univ.biUnion fun i ↦ edgeCoords φ G₀ (q i)).card else 0 := by
        simp_rw [← Finset.mul_sum]
        congr 1
        exact sum_pair_pair_eq_fin_four fun q ↦
          if IsConnectedQuadruple φ G₀ q then
            (p : ℝ) ^ (Finset.univ.biUnion fun i ↦ edgeCoords φ G₀ (q i)).card else 0

private def pairDiff {V W : Type*} [Fintype W] (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ)
    (p : unitInterval) (G₀ : SimpleGraph W) (f g : W ↪ V) (k l : ℕ) (x : ℕ → ℝ) : ℝ := by
  classical
  exact if k ∈ edgeCoords φ G₀ f ∧ k ∈ edgeCoords φ G₀ g ∧
      l ∈ edgeCoords φ G₀ f ∪ edgeCoords φ G₀ g then
    subgraphPairTerm φ p G₀ f g k (Function.update x l 1) -
      subgraphPairTerm φ p G₀ f g k (Function.update x l (-1))
  else 0

private lemma memLp_pairDiff {V W : Type*} [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (f g : W ↪ V) (k l : ℕ) :
    MemLp (pairDiff φ p G₀ f g k l) 2 (rademacherSeqLaw (fun _ ↦ (p : ℝ))) := by
  classical
  let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
  have _ := isProbabilityMeasure_rademacherSeqMeasure fun _ ↦ ⟨hp0.le, hp1.le⟩
  have hp : ∀ _ : ℕ, (p : ℝ) ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have hpos : 0 < Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) :=
    Real.sqrt_pos.mpr (mul_pos hp0 (sub_pos.mpr hp1))
  by_cases h : k ∈ edgeCoords φ G₀ f ∧ k ∈ edgeCoords φ G₀ g ∧
      l ∈ edgeCoords φ G₀ f ∪ edgeCoords φ G₀ g
  · have heq : pairDiff φ p G₀ f g k l =
        fun x ↦ (Real.sqrt ((p : ℝ) * (1 - (p : ℝ))))⁻¹ *
          rademacherGrad p_seq l (subgraphPairTerm φ p G₀ f g k) x := by
      ext x; simp only [pairDiff, h, and_self, ↓reduceIte, rademacherGrad_apply,
        rademacherFlipPos_apply, rademacherFlipNeg_apply]
      dsimp only [p_seq]; field_simp [hpos.ne']
    rw [heq]
    exact (memLp_rademacherGrad hp l (memLp_subgraphPairTerm φ hp0 hp1 G₀ f g k)).const_mul _
  · rw [show pairDiff φ p G₀ f g k l = 0 from by
      ext x; dsimp only [pairDiff]; rw [ite_eq_right h]; rfl]; exact memLp_const 0

private lemma rademacherGrad_uStein_eq_sum_pairDiff {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (c_norm : ℝ) (k l : ℕ) (x : ℕ → ℝ) :
    rademacherGrad (fun _ ↦ (p : ℝ)) l (uStein φ p G₀ c_norm k) x =
      c_norm ^ 2 * ((p : ℝ) * (1 - (p : ℝ))) *
        ∑ fg : (W ↪ V) × (W ↪ V), pairDiff φ p G₀ fg.1 fg.2 k l x := by
  classical
  have hsq := Real.mul_self_sqrt (mul_pos hp0 (sub_pos.mpr hp1)).le
  have hfn : uStein φ p G₀ c_norm k =
      fun y ↦ c_norm ^ 2 * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) *
        ∑ f ∈ Finset.univ.filter (fun f : W ↪ V ↦ k ∈ edgeCoords φ G₀ f),
          ∑ g ∈ Finset.univ.filter (fun g : W ↪ V ↦ k ∈ edgeCoords φ G₀ g),
            subgraphPairTerm φ p G₀ f g k y := rfl
  rw [hfn, rademacherGrad_const_mul, rademacherGrad_finset_sum]
  simp_rw [rademacherGrad_finset_sum, rademacherGrad_apply, rademacherFlipPos_apply,
    rademacherFlipNeg_apply, ← Finset.mul_sum]
  have hsum : (∑ f ∈ Finset.univ.filter (fun f : W ↪ V ↦ k ∈ edgeCoords φ G₀ f),
        ∑ g ∈ Finset.univ.filter (fun g : W ↪ V ↦ k ∈ edgeCoords φ G₀ g),
          (subgraphPairTerm φ p G₀ f g k (Function.update x l 1) -
            subgraphPairTerm φ p G₀ f g k (Function.update x l (-1)))) =
      ∑ fg : (W ↪ V) × (W ↪ V), pairDiff φ p G₀ fg.1 fg.2 k l x := by
    rw [sum_filter_pair_eq (fun f ↦ k ∈ edgeCoords φ G₀ f) (fun g ↦ k ∈ edgeCoords φ G₀ g)]
    refine Finset.sum_congr rfl fun fg _ ↦ ?_
    dsimp only [pairDiff]
    by_cases hkf : k ∈ edgeCoords φ G₀ fg.1 <;> by_cases hkg : k ∈ edgeCoords φ G₀ fg.2
    · by_cases hlu : l ∈ edgeCoords φ G₀ fg.1 ∪ edgeCoords φ G₀ fg.2
      · simp [hkf, hkg, hlu]
      · have h0 : subgraphPairTerm φ p G₀ fg.1 fg.2 k (Function.update x l 1) =
            subgraphPairTerm φ p G₀ fg.1 fg.2 k (Function.update x l (-1)) :=
          subgraphPairTerm_dependsOn φ p G₀ fg.1 fg.2 k fun j hj ↦ by
            have hjl : j ≠ l := fun h ↦ by subst h; exact hlu hj
            rw [Function.update_of_ne hjl, Function.update_of_ne hjl]
        simp [hkf, hkg, hlu, h0]
    · simp [hkf, hkg]
    · simp [hkf, hkg]
    · simp [hkf, hkg]
  change c_norm ^ 2 * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) *
      (Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * _) = _
  rw [hsum, ← mul_assoc, mul_assoc (c_norm ^ 2), hsq]

private lemma sum_offdiag_grad_uStein_le {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (c_norm : ℝ) :
    ∑ k ∈ subgraphAllEdgeCoords φ, ∑ l ∈ (subgraphAllEdgeCoords φ).erase k,
        ∫ x, rademacherGrad (fun _ ↦ (p : ℝ)) l (uStein φ p G₀ c_norm k) x *
          rademacherGrad (fun _ ↦ (p : ℝ)) k (uStein φ p G₀ c_norm l) x
          ∂(rademacherSeqLaw (fun _ ↦ (p : ℝ))) ≤
      c_norm ^ 4 * (1 - (p : ℝ)) ^ 2 * (G₀.edgeSet.ncard : ℝ) ^ 2 *
        (2 : ℝ) ^ (4 * G₀.edgeSet.ncard) *
        ∑ q : Fin 4 → (W ↪ V), if IsConnectedQuadruple φ G₀ q then
          (p : ℝ) ^ (Finset.univ.biUnion fun i ↦ edgeCoords φ G₀ (q i)).card else 0 := by
  classical
  let μ := rademacherSeqLaw (fun _ ↦ (p : ℝ))
  have hpIcc : ∀ _ : ℕ, (p : ℝ) ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0.le, hp1.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have hall := ae_all_iff.mpr fun j ↦ ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc j
  let e₀ := G₀.edgeSet.ncard
  have hterm_le (k l : ℕ) (f₁ g₁ f₂ g₂ : W ↪ V) :
      (p : ℝ) ^ 2 * ∫ x, pairDiff φ p G₀ f₁ g₁ k l x * pairDiff φ p G₀ f₂ g₂ l k x ∂μ ≤
        if k ∈ edgeCoords φ G₀ f₁ ∩ edgeCoords φ G₀ g₁ ∧
            l ∈ edgeCoords φ G₀ f₂ ∩ edgeCoords φ G₀ g₂ ∧
            l ∈ edgeCoords φ G₀ f₁ ∪ edgeCoords φ G₀ g₁ then
          (2 : ℝ) ^ (4 * e₀) * (p : ℝ) ^ (Finset.univ.biUnion fun i : Fin 4 ↦
            edgeCoords φ G₀ (![f₁, g₁, f₂, g₂] i)).card else 0 := by
    by_cases hcond : k ∈ edgeCoords φ G₀ f₁ ∩ edgeCoords φ G₀ g₁ ∧
        l ∈ edgeCoords φ G₀ f₂ ∩ edgeCoords φ G₀ g₂ ∧
        l ∈ edgeCoords φ G₀ f₁ ∪ edgeCoords φ G₀ g₁
    · rw [ite_eq_left hcond]
      by_cases hk2 : k ∈ edgeCoords φ G₀ f₂ ∪ edgeCoords φ G₀ g₂
      · let U₁ := ((edgeCoords φ G₀ f₁).erase k ∪ (edgeCoords φ G₀ g₁).erase k).erase l
        let U₂ := ((edgeCoords φ G₀ f₂).erase l ∪ (edgeCoords φ G₀ g₂).erase l).erase k
        have hU1 : U₁.card ≤ 2 * e₀ := (Finset.card_erase_le (s := (edgeCoords φ G₀ f₁).erase k ∪
          (edgeCoords φ G₀ g₁).erase k) (a := l)).trans (card_erase_union_erase_le φ G₀ f₁ g₁ k)
        have hU2 : U₂.card ≤ 2 * e₀ := (Finset.card_erase_le (s := (edgeCoords φ G₀ f₂).erase l ∪
          (edgeCoords φ G₀ g₂).erase l) (a := k)).trans (card_erase_union_erase_le φ G₀ f₂ g₂ l)
        have hunion_sub :
            (Finset.univ.biUnion fun i : Fin 4 ↦ edgeCoords φ G₀ (![f₁, g₁, f₂, g₂] i)) ⊆
              (U₁ ∪ U₂) ∪ {k, l} := by
          intro j hj; rw [Finset.mem_biUnion] at hj; obtain ⟨i, _, hij⟩ := hj
          by_cases hjk : j = k
          · exact Finset.mem_union_right _ (by simp [hjk])
          · by_cases hjl : j = l
            · exact Finset.mem_union_right _ (by simp [hjl])
            · refine Finset.mem_union_left _ ?_; fin_cases i
              · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
                  ⟨hjl, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hjk, hij⟩)⟩)
              · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
                  ⟨hjl, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hjk, hij⟩)⟩)
              · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
                  ⟨hjk, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hjl, hij⟩)⟩)
              · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
                  ⟨hjk, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hjl, hij⟩)⟩)
        have hbi_le : (Finset.univ.biUnion fun i : Fin 4 ↦
            edgeCoords φ G₀ (![f₁, g₁, f₂, g₂] i)).card ≤ (U₁ ∪ U₂).card + 2 :=
          (Finset.card_le_card hunion_sub).trans ((Finset.card_union_le _ _).trans
            (by have := Finset.card_le_two (a := k) (b := l); omega))
        have hcA : k ∈ edgeCoords φ G₀ f₁ ∧ k ∈ edgeCoords φ G₀ g₁ ∧
            l ∈ edgeCoords φ G₀ f₁ ∪ edgeCoords φ G₀ g₁ :=
          ⟨(Finset.mem_inter.mp hcond.1).1, (Finset.mem_inter.mp hcond.1).2, hcond.2.2⟩
        have hcB : l ∈ edgeCoords φ G₀ f₂ ∧ l ∈ edgeCoords φ G₀ g₂ ∧
            k ∈ edgeCoords φ G₀ f₂ ∪ edgeCoords φ G₀ g₂ :=
          ⟨(Finset.mem_inter.mp hcond.2.1).1, (Finset.mem_inter.mp hcond.2.1).2, hk2⟩
        have hint_le : ∫ x, pairDiff φ p G₀ f₁ g₁ k l x * pairDiff φ p G₀ f₂ g₂ l k x ∂μ ≤
            (2 * (p : ℝ)) ^ (U₁ ∪ U₂).card :=
          integral_mul_le_two_mul_pow_of_le_plusIndProd hp0 hp1
            (memLp_pairDiff φ hp0 hp1 G₀ f₁ g₁ k l) (memLp_pairDiff φ hp0 hp1 G₀ f₂ g₂ l k)
            (hall.mono fun x hx ↦ by
              simpa only [pairDiff, hcA, and_self, ↓reduceIte] using
                subgraphPairTerm_update_diff_nonneg_and_le φ hp0 hp1 G₀ f₁ g₁ (k := k) (l := l)
                  fun j _ ↦ hx j)
            (hall.mono fun x hx ↦ by
              simpa only [pairDiff, hcB, and_self, ↓reduceIte] using
                subgraphPairTerm_update_diff_nonneg_and_le φ hp0 hp1 G₀ f₂ g₂ (k := l) (l := k)
                  fun j _ ↦ hx j)
        exact (mul_le_mul_of_nonneg_left hint_le (sq_nonneg _)).trans
          (pow_mul_two_mul_pow_le_quad hp0 hp1 (e₀ := e₀)
            ((Finset.card_union_le U₁ U₂).trans (by omega)) hbi_le)
      · have h0 : pairDiff φ p G₀ f₂ g₂ l k = 0 := by
          ext x; dsimp only [pairDiff]; rw [ite_eq_right fun h ↦ hk2 h.2.2]; rfl
        rw [h0]; simp only [Pi.zero_apply, mul_zero, integral_zero]; positivity
    · rw [ite_eq_right hcond]
      have h0 : ∀ x, pairDiff φ p G₀ f₁ g₁ k l x * pairDiff φ p G₀ f₂ g₂ l k x = 0 := fun x ↦ by
        dsimp only [pairDiff]; split_ifs with h1 h2
        · exact absurd ⟨Finset.mem_inter.mpr ⟨h1.1, h1.2.1⟩,
            Finset.mem_inter.mpr ⟨h2.1, h2.2.1⟩, h1.2.2⟩ hcond
        · rw [mul_zero]
        · rw [zero_mul]
        · rw [zero_mul]
      simp [h0]
  have hint_kl (k l : ℕ) :
      ∫ x, rademacherGrad (fun _ ↦ (p : ℝ)) l (uStein φ p G₀ c_norm k) x *
          rademacherGrad (fun _ ↦ (p : ℝ)) k (uStein φ p G₀ c_norm l) x ∂μ =
        c_norm ^ 4 * (1 - (p : ℝ)) ^ 2 * ∑ fg₁ : (W ↪ V) × (W ↪ V), ∑ fg₂ : (W ↪ V) × (W ↪ V),
          (p : ℝ) ^ 2 * ∫ x, pairDiff φ p G₀ fg₁.1 fg₁.2 k l x *
            pairDiff φ p G₀ fg₂.1 fg₂.2 l k x ∂μ := by
    have hpt (x : ℕ → ℝ) :
        rademacherGrad (fun _ ↦ (p : ℝ)) l (uStein φ p G₀ c_norm k) x *
            rademacherGrad (fun _ ↦ (p : ℝ)) k (uStein φ p G₀ c_norm l) x =
          c_norm ^ 4 * ((p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2) *
            ∑ fg₁ : (W ↪ V) × (W ↪ V), ∑ fg₂ : (W ↪ V) × (W ↪ V),
              pairDiff φ p G₀ fg₁.1 fg₁.2 k l x * pairDiff φ p G₀ fg₂.1 fg₂.2 l k x := by
      rw [rademacherGrad_uStein_eq_sum_pairDiff φ hp0 hp1 G₀ c_norm k l x,
        rademacherGrad_uStein_eq_sum_pairDiff φ hp0 hp1 G₀ c_norm l k x,
        mul_mul_mul_comm, Finset.sum_mul_sum]; ring
    simp_rw [hpt, integral_const_mul]
    rw [integral_finsetSum (f := fun (fg₁ : (W ↪ V) × (W ↪ V)) x ↦
          ∑ fg₂ : (W ↪ V) × (W ↪ V),
            pairDiff φ p G₀ fg₁.1 fg₁.2 k l x * pairDiff φ p G₀ fg₂.1 fg₂.2 l k x)
        _ fun fg₁ _ ↦ integrable_finsetSum _ fun fg₂ _ ↦
          (memLp_pairDiff φ hp0 hp1 G₀ fg₁.1 fg₁.2 k l).integrable_mul
            (memLp_pairDiff φ hp0 hp1 G₀ fg₂.1 fg₂.2 l k),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun fg₁ _ ↦ ?_
    rw [integral_finsetSum (f := fun (fg₂ : (W ↪ V) × (W ↪ V)) x ↦
          pairDiff φ p G₀ fg₁.1 fg₁.2 k l x * pairDiff φ p G₀ fg₂.1 fg₂.2 l k x)
        _ fun fg₂ _ ↦ (memLp_pairDiff φ hp0 hp1 G₀ fg₁.1 fg₁.2 k l).integrable_mul
          (memLp_pairDiff φ hp0 hp1 G₀ fg₂.1 fg₂.2 l k), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun fg₂ _ ↦ ?_
    ring
  calc ∑ k ∈ subgraphAllEdgeCoords φ, ∑ l ∈ (subgraphAllEdgeCoords φ).erase k,
        ∫ x, rademacherGrad (fun _ ↦ (p : ℝ)) l (uStein φ p G₀ c_norm k) x *
          rademacherGrad (fun _ ↦ (p : ℝ)) k (uStein φ p G₀ c_norm l) x ∂μ
      ≤ ∑ k ∈ subgraphAllEdgeCoords φ, ∑ l ∈ (subgraphAllEdgeCoords φ).erase k,
          c_norm ^ 4 * (1 - (p : ℝ)) ^ 2 *
            ∑ fg₁ : (W ↪ V) × (W ↪ V), ∑ fg₂ : (W ↪ V) × (W ↪ V),
              if k ∈ edgeCoords φ G₀ fg₁.1 ∩ edgeCoords φ G₀ fg₁.2 ∧
                  l ∈ edgeCoords φ G₀ fg₂.1 ∩ edgeCoords φ G₀ fg₂.2 ∧
                  l ∈ edgeCoords φ G₀ fg₁.1 ∪ edgeCoords φ G₀ fg₁.2 then
                (2 : ℝ) ^ (4 * e₀) * (p : ℝ) ^ (Finset.univ.biUnion fun i : Fin 4 ↦
                  edgeCoords φ G₀ (![fg₁.1, fg₁.2, fg₂.1, fg₂.2] i)).card else 0 := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
        rw [hint_kl k l]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun fg₁ _ ↦ Finset.sum_le_sum fun fg₂ _ ↦
          hterm_le k l fg₁.1 fg₁.2 fg₂.1 fg₂.2) (by positivity)
    _ = c_norm ^ 4 * (1 - (p : ℝ)) ^ 2 *
          ∑ fg₁ : (W ↪ V) × (W ↪ V), ∑ fg₂ : (W ↪ V) × (W ↪ V),
            ∑ k ∈ subgraphAllEdgeCoords φ, ∑ l ∈ (subgraphAllEdgeCoords φ).erase k,
              if k ∈ edgeCoords φ G₀ fg₁.1 ∩ edgeCoords φ G₀ fg₁.2 ∧
                  l ∈ edgeCoords φ G₀ fg₂.1 ∩ edgeCoords φ G₀ fg₂.2 ∧
                  l ∈ edgeCoords φ G₀ fg₁.1 ∪ edgeCoords φ G₀ fg₁.2 then
                (2 : ℝ) ^ (4 * e₀) * (p : ℝ) ^ (Finset.univ.biUnion fun i : Fin 4 ↦
                  edgeCoords φ G₀ (![fg₁.1, fg₁.2, fg₂.1, fg₂.2] i)).card else 0 := by
        simp_rw [← Finset.mul_sum]; congr 1; exact sum_swap_kl_fg (subgraphAllEdgeCoords φ) _
    _ ≤ c_norm ^ 4 * (1 - (p : ℝ)) ^ 2 * ((e₀ : ℝ) ^ 2 * (2 : ℝ) ^ (4 * e₀) *
          ∑ q : Fin 4 → (W ↪ V), if IsConnectedQuadruple φ G₀ q then
            (p : ℝ) ^ (Finset.univ.biUnion fun i ↦ edgeCoords φ G₀ (q i)).card else 0) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← sum_pair_pair_eq_fin_four]; simp_rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun fg₁ _ ↦ Finset.sum_le_sum fun fg₂ _ ↦ ?_
        by_cases hconn : IsConnectedQuadruple φ G₀ ![fg₁.1, fg₁.2, fg₂.1, fg₂.2]
        · simp only [hconn, ↓reduceIte]
          have hinner (k : ℕ) :
              (∑ l ∈ (subgraphAllEdgeCoords φ).erase k,
                if k ∈ edgeCoords φ G₀ fg₁.1 ∩ edgeCoords φ G₀ fg₁.2 ∧
                    l ∈ edgeCoords φ G₀ fg₂.1 ∩ edgeCoords φ G₀ fg₂.2 ∧
                    l ∈ edgeCoords φ G₀ fg₁.1 ∪ edgeCoords φ G₀ fg₁.2 then
                  (2 : ℝ) ^ (4 * e₀) * (p : ℝ) ^ (Finset.univ.biUnion fun i : Fin 4 ↦
                    edgeCoords φ G₀ (![fg₁.1, fg₁.2, fg₂.1, fg₂.2] i)).card else 0) ≤
              if k ∈ edgeCoords φ G₀ fg₁.1 then
                ∑ _ ∈ edgeCoords φ G₀ fg₂.1, (2 : ℝ) ^ (4 * e₀) * (p : ℝ) ^
                  (Finset.univ.biUnion fun i : Fin 4 ↦
                    edgeCoords φ G₀ (![fg₁.1, fg₁.2, fg₂.1, fg₂.2] i)).card else 0 := by
            by_cases hk1 : k ∈ edgeCoords φ G₀ fg₁.1
            · rw [ite_eq_left hk1, ← Finset.sum_filter]
              exact Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦
                (Finset.mem_inter.mp (Finset.mem_filter.mp hl).2.2.1).1) fun _ _ _ ↦ by positivity
            · rw [ite_eq_right hk1]
              exact Finset.sum_nonpos fun l _ ↦ by
                split_ifs with h
                · exact absurd (Finset.mem_inter.mp h.1).1 hk1
                · exact le_rfl
          calc ∑ k ∈ subgraphAllEdgeCoords φ, ∑ l ∈ (subgraphAllEdgeCoords φ).erase k, _
              ≤ ∑ k ∈ subgraphAllEdgeCoords φ, if k ∈ edgeCoords φ G₀ fg₁.1 then
                  ∑ _ ∈ edgeCoords φ G₀ fg₂.1, _ else 0 := Finset.sum_le_sum fun k _ ↦ hinner k
            _ = ∑ _ ∈ edgeCoords φ G₀ fg₁.1, ∑ _ ∈ edgeCoords φ G₀ fg₂.1, _ := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (edgeCoords_subset_subgraphAllEdgeCoords φ G₀ fg₁.1)]
            _ = (e₀ : ℝ) ^ 2 * (2 : ℝ) ^ (4 * e₀) * (p : ℝ) ^ (Finset.univ.biUnion fun i : Fin 4 ↦
                  edgeCoords φ G₀ (![fg₁.1, fg₁.2, fg₂.1, fg₂.2] i)).card := by
                simp only [Finset.sum_const, card_edgeCoords, nsmul_eq_mul]; ring
        · simp only [hconn, ↓reduceIte, mul_zero]
          exact Finset.sum_nonpos fun k _ ↦ Finset.sum_nonpos fun l _ ↦ by
            split_ifs with h
            · obtain ⟨hk1, hk2⟩ := Finset.mem_inter.mp h.1
              obtain ⟨hl1, hl2⟩ := Finset.mem_inter.mp h.2.1
              exact absurd (isConnectedQuadruple_of_pair_bridge φ G₀
                (Finset.not_disjoint_iff.mpr ⟨k, hk1, hk2⟩)
                (Finset.not_disjoint_iff.mpr ⟨l, hl1, hl2⟩)
                (Finset.not_disjoint_iff.mpr ⟨l, h.2.2, Finset.mem_union_left _ hl1⟩)) hconn
            · exact le_rfl
    _ = _ := by ring

private lemma rademacherDiv_uStein_l2_le {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (c_norm Q : ℝ)
    (hc_eq : c_norm = ((Nat.card (G₀ ≃g G₀) : ℝ) *
      Real.sqrt (Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)]))⁻¹)
    (hquad_le : (∑ q : Fin 4 → (W ↪ V), if IsConnectedQuadruple φ G₀ q then
        (p : ℝ) ^ (Finset.univ.biUnion fun i ↦ edgeCoords φ G₀ (q i)).card else 0) ≤ Q) :
    let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
    let F := subgraphWalshNormalized φ p G₀
    let u : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
      (Real.sqrt (p_seq k * (1 - p_seq k)))⁻¹ * rademacherGrad p_seq k F x *
        |rademacherGrad p_seq k (rademacherPseudoInvOU p_seq F) x|
    InRademacherDivDomain p_seq u ∧
      ∫ x, (rademacherDiv p_seq u x) ^ 2 ∂(rademacherSeqLaw p_seq) ≤
        c_norm ^ 4 * (1 - (p : ℝ)) * ((G₀.edgeSet.ncard : ℝ) + (G₀.edgeSet.ncard : ℝ) ^ 2) *
          (2 : ℝ) ^ (4 * G₀.edgeSet.ncard) * Q := by
  classical
  dsimp only
  let μ := rademacherSeqLaw (fun _ ↦ (p : ℝ))
  have hpIcc : ∀ _ : ℕ, (p : ℝ) ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0.le, hp1.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have hp : ∀ _ : ℕ, (p : ℝ) ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have hall := ae_all_iff.mpr fun k ↦ ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc k
  let e₀ := G₀.edgeSet.ncard
  let F := subgraphWalshNormalized φ p G₀
  let u : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
    (Real.sqrt ((p : ℝ) * (1 - (p : ℝ))))⁻¹ * rademacherGrad (fun _ ↦ (p : ℝ)) k F x *
      |rademacherGrad (fun _ ↦ (p : ℝ)) k (rademacherPseudoInvOU (fun _ ↦ (p : ℝ)) F) x|
  let u_std := uStein φ p G₀ c_norm
  have hu_supp : ∀ k ∉ subgraphAllEdgeCoords φ, u k = 0 := fun k hk ↦ by
    ext x; dsimp only [u, F]
    rw [rademacherGrad_subgraphWalshNormalized_eq φ hp0 hp1 G₀ c_norm hc_eq k x,
      Finset.sum_eq_zero fun f _ ↦ ite_eq_right fun h ↦
        hk (edgeCoords_subset_subgraphAllEdgeCoords φ G₀ f h), mul_zero, mul_zero, zero_mul]; rfl
  have hgradL_ae := ae_all_iff.mpr fun k ↦ rademacherGrad_ae_eq hp k
    (rademacherPseudoInvOU_subgraphWalshNormalized_ae_eq φ hp0 hp1 G₀ c_norm hc_eq)
  have hu_ae : ∀ k ∈ subgraphAllEdgeCoords φ, u k =ᵐ[μ] u_std k := fun k _ ↦ by
    filter_upwards [hall, hgradL_ae] with x hx hkx
    dsimp only [u, F]
    rw [hkx k, rademacherGrad_subgraphWalshNormalized_eq φ hp0 hp1 G₀ c_norm hc_eq k x,
      rademacherGrad_subgraphWalshH_eq φ hp0 hp1 G₀ c_norm k x]
    let S₁ := ∑ f : W ↪ V, if k ∈ edgeCoords φ G₀ f then
      rademacherZeroOneProd (fun _ ↦ (p : ℝ)) ((edgeCoords φ G₀ f).erase k) x else 0
    let S₂ := ∑ g : W ↪ V, if k ∈ edgeCoords φ G₀ g then
      rademacherWalshBetaTerm (p : ℝ) ((edgeCoords φ G₀ g).erase k) x else 0
    have hnonneg : 0 ≤ c_norm * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * S₂ := by
      have hc_nn : 0 ≤ c_norm := by rw [hc_eq]; positivity
      exact mul_nonneg (mul_nonneg hc_nn (Real.sqrt_nonneg _)) (Finset.sum_nonneg fun g _ ↦ by
        split_ifs
        · exact rademacherWalshBetaTerm_nonneg_of hp0 hp1 _ fun j _ ↦ hx j
        · exact le_rfl)
    rw [show |-c_norm * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * S₂| =
        c_norm * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * S₂ from by
      rw [show -c_norm * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * S₂ =
        -(c_norm * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * S₂) by ring, abs_neg,
        abs_of_nonneg hnonneg]]
    have hsq_ne := (Real.sqrt_pos.mpr (mul_pos hp0 (sub_pos.mpr hp1))).ne'
    have hps : S₁ * S₂ = ∑ f ∈ Finset.univ.filter (fun f : W ↪ V ↦ k ∈ edgeCoords φ G₀ f),
        ∑ g ∈ Finset.univ.filter (fun g : W ↪ V ↦ k ∈ edgeCoords φ G₀ g),
          subgraphPairTerm φ p G₀ f g k x := by
      dsimp only [S₁, S₂]; simp_rw [← Finset.sum_filter (s := Finset.univ)]
      rw [Finset.sum_mul_sum]; simp_rw [subgraphPairTerm_apply]
    calc (Real.sqrt ((p : ℝ) * (1 - (p : ℝ))))⁻¹ *
          (c_norm * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * S₁) *
          (c_norm * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * S₂)
        = c_norm ^ 2 * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * (S₁ * S₂) := by
          field_simp [hsq_ne]
      _ = u_std k x := by rw [hps]; rfl
  have hdiv_std := (inRademacherDivDomain_of_support_subset_finset hp (S := subgraphAllEdgeCoords φ)
    (fun _ hk ↦ uStein_supp φ p G₀ c_norm hk)
    fun k _ ↦ memLp_uStein φ hp0 hp1 G₀ c_norm k).hasRademacherDiv
  have hdiv_u : HasRademacherDiv (fun _ ↦ (p : ℝ)) u (rademacherDiv (fun _ ↦ (p : ℝ)) u_std) :=
    hasRademacherDiv_congr_ae hu_supp (fun _ hk ↦ uStein_supp φ p G₀ c_norm hk) hu_ae hdiv_std
  refine ⟨(inRademacherDivDomain_iff (fun _ ↦ (p : ℝ)) u).mpr ⟨_, hdiv_u⟩, ?_⟩
  change ∫ x, (rademacherDiv (fun _ ↦ (p : ℝ)) u x) ^ 2 ∂μ ≤ _
  have hsq_eq : (fun x ↦ (rademacherDiv (fun _ ↦ (p : ℝ)) u x) ^ 2) =ᵐ[μ]
      fun x ↦ (rademacherDiv (fun _ ↦ (p : ℝ)) u_std x) ^ 2 :=
    (hdiv_u.rademacherDiv_ae_eq hpIcc).mono fun x hx ↦ by dsimp only; rw [hx]
  rw [integral_congr_ae hsq_eq,
    integral_rademacherDiv_sq_eq hp (fun _ hk ↦ uStein_supp φ p G₀ c_norm hk)
      (fun k _ ↦ memLp_uStein φ hp0 hp1 G₀ c_norm k) fun k _ ↦ uStein_adapt φ p G₀ c_norm k]
  have h1 := (sum_sq_uStein_le φ hp0 hp1 G₀ c_norm).trans
    (mul_le_mul_of_nonneg_left hquad_le (by positivity))
  have h2 := (sum_offdiag_grad_uStein_le φ hp0 hp1 G₀ c_norm).trans
    (mul_le_mul_of_nonneg_left hquad_le (by positivity))
  have hq_nn : 0 ≤ Q := hquad_le.trans' (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have h1mp_le : (1 - (p : ℝ)) ^ 2 ≤ 1 - (p : ℝ) := by nlinarith [hp0, hp1]
  have h2_le : c_norm ^ 4 * (1 - (p : ℝ)) ^ 2 * (e₀ : ℝ) ^ 2 * (2 : ℝ) ^ (4 * e₀) * Q ≤
      c_norm ^ 4 * (1 - (p : ℝ)) * (e₀ : ℝ) ^ 2 * (2 : ℝ) ^ (4 * e₀) * Q := by gcongr
  calc _ ≤ c_norm ^ 4 * (1 - (p : ℝ)) * (e₀ : ℝ) * (2 : ℝ) ^ (4 * e₀) * Q +
          c_norm ^ 4 * (1 - (p : ℝ)) * (e₀ : ℝ) ^ 2 * (2 : ℝ) ^ (4 * e₀) * Q :=
        add_le_add h1 (h2.trans h2_le)
    _ = c_norm ^ 4 * (1 - (p : ℝ)) * ((e₀ : ℝ) + (e₀ : ℝ) ^ 2) * (2 : ℝ) ^ (4 * e₀) * Q := by ring

end SteinAndDivHelpers

/-- **Direct Rademacher Malliavin–Stein `L²` Bounds for Subgraph Counts**:
for every finite pattern graph `G₀ : SimpleGraph W` with at least one edge (`G₀ ≠ ⊥`), there exists
`C > 0` depending only on `G₀` such that for all `V` with `Fintype.card W ≤ Fintype.card V`,
all edge-coordinate injections `φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ`, and all `p ∈ (0, 1)`,
the standardized Walsh subgraph count `F = subgraphWalshNormalized φ p G₀` satisfies
`1 - W_p(F) ∈ L²(μ_p)`, `u_F ∈ Dom(δ)`, and both `‖1 - W_p(F)‖_{L²}` and `‖δ(u_F)‖_{L²}` are
at most `C / √((1 - p) * Ψ)`. -/
theorem exists_rademacherStein_subgraphWalshNormalized_le {W : Type v} [Fintype W]
    {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥) :
    ∃ C > 0, ∀ (V : Type u) [Fintype V], Fintype.card W ≤ Fintype.card V →
      ∀ (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (p : unitInterval),
        0 < (p : ℝ) → (p : ℝ) < 1 →
        let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
        let F : (ℕ → ℝ) → ℝ := subgraphWalshNormalized φ p G₀
        let u : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
          (Real.sqrt (p_seq k * (1 - p_seq k)))⁻¹ * rademacherGrad p_seq k F x *
            |rademacherGrad p_seq k (rademacherPseudoInvOU p_seq F) x|
        let Ψ : ℝ := sInf ((fun H : G₀.Subgraph ↦
          (Fintype.card V : ℝ) ^ H.verts.ncard * (p : ℝ) ^ H.edgeSet.ncard) ''
          {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard})
        MemLp (fun x ↦ 1 - rademacherSteinWeight p_seq F x) 2 (rademacherSeqLaw p_seq) ∧
          InRademacherDivDomain p_seq u ∧
          Real.sqrt (∫ x, (1 - rademacherSteinWeight p_seq F x) ^ 2 ∂(rademacherSeqLaw p_seq)) ≤
            C / Real.sqrt ((1 - (p : ℝ)) * Ψ) ∧
          Real.sqrt (∫ x, (rademacherDiv p_seq u x) ^ 2 ∂(rademacherSeqLaw p_seq)) ≤
            C / Real.sqrt ((1 - (p : ℝ)) * Ψ) := by
  classical
  obtain ⟨c_v, hc_v_pos, hc_v⟩ := exists_variance_copyCount_ge.{u, v} hG₀
  obtain ⟨C_q, hC_q_pos, hC_q⟩ := exists_connected_quadruple_sum_le.{u, v} hG₀
  let e₀ : ℕ := G₀.edgeSet.ncard
  let C_sq : ℝ := 2 * ((e₀ : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (4 * e₀) * C_q / c_v ^ 2
  have hC_sq_pos : 0 < C_sq := by positivity
  refine ⟨Real.sqrt C_sq + 1, by positivity, ?_⟩
  intro V _ hcard φ p hp0 hp1
  dsimp only
  let Ψ : ℝ := sInf ((fun H : G₀.Subgraph ↦
    (Fintype.card V : ℝ) ^ H.verts.ncard * (p : ℝ) ^ H.edgeSet.ncard) ''
    {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard})
  have hΨ_pos : 0 < Ψ := subgraphScalingPsi_pos_local V hG₀ hcard hp0
  have hv₀_pos : 1 ≤ Fintype.card W := by
    obtain ⟨e, _⟩ := SimpleGraph.edgeSet_nonempty.mpr hG₀
    induction e using Sym2.ind with | _ w _ => exact Fintype.card_pos_iff.mpr ⟨w⟩
  have hn_r : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (hv₀_pos.trans hcard)
  let a : ℝ := (Nat.card (G₀ ≃g G₀) : ℝ)
  have ha_ge : 1 ≤ a := by
    change (1 : ℝ) ≤ (Nat.card (G₀ ≃g G₀) : ℝ)
    exact_mod_cast Nat.card_pos_iff.mpr ⟨⟨Iso.refl⟩, Finite.of_injective _ DFunLike.coe_injective⟩
  let σ : ℝ := Real.sqrt (Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)])
  have hvar_ge : c_v * (1 - (p : ℝ)) *
      (((Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ e₀) ^ 2 / Ψ) ≤ σ ^ 2 := by
    have hge := hc_v V hcard p hp0 hp1
    have h1mp : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    have hv_pos : 0 < Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)] :=
      lt_of_lt_of_le (by positivity) hge
    dsimp only [σ]; rwa [Real.sq_sqrt hv_pos.le]
  have hσ_pos : 0 < σ := by
    have h1mp : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    have hv_pos : 0 < σ ^ 2 := lt_of_lt_of_le (by positivity) hvar_ge
    nlinarith [sq_nonneg σ, Real.sqrt_nonneg (Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ);
      G(V, p)])]
  let c_norm : ℝ := (a * σ)⁻¹
  have hc_eq : c_norm = ((Nat.card (G₀ ≃g G₀) : ℝ) *
      Real.sqrt (Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)]))⁻¹ := rfl
  have hc_prod : c_norm ^ 4 * (1 - (p : ℝ)) ^ 2 ≤
      Ψ ^ 2 / (c_v ^ 2 * ((Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ e₀) ^ 4) := by
    have hσ4 : c_v ^ 2 * (1 - (p : ℝ)) ^ 2 *
        (((Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ e₀) ^ 4 / Ψ ^ 2) ≤ (a * σ) ^ 4 :=
      calc _ = (c_v * (1 - (p : ℝ)) *
              (((Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ e₀) ^ 2 / Ψ)) ^ 2 := by ring
        _ ≤ (σ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hvar_ge 2
        _ ≤ a ^ 4 * σ ^ 4 := by
            rw [show (σ ^ 2) ^ 2 = 1 * σ ^ 4 by ring]
            exact mul_le_mul_of_nonneg_right (one_le_pow₀ ha_ge) (by positivity)
        _ = (a * σ) ^ 4 := by ring
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge
    rw [show c_norm ^ 4 = ((a * σ) ^ 4)⁻¹ from by dsimp only [c_norm]; ring, inv_mul_eq_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc (1 - (p : ℝ)) ^ 2 *
          (c_v ^ 2 * ((Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ e₀) ^ 4)
        = (c_v ^ 2 * (1 - (p : ℝ)) ^ 2 *
            (((Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ e₀) ^ 4 / Ψ ^ 2)) * Ψ ^ 2 := by
          field_simp [hΨ_pos.ne']
      _ ≤ (a * σ) ^ 4 * Ψ ^ 2 := mul_le_mul_of_nonneg_right hσ4 (by positivity)
      _ = Ψ ^ 2 * (a * σ) ^ 4 := mul_comm _ _
  let Q : ℝ := C_q * ((Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ e₀) ^ 4 / Ψ ^ 3
  have hquad_le := hC_q V hcard φ (p : ℝ) hp0 hp1
  obtain ⟨h1W_mem, h1W_raw⟩ :=
    subgraphSteinWeight_sub_l2_le φ hp0 hp1 hG₀ hcard c_norm Q hc_eq hquad_le
  obtain ⟨hdiv_dom, hdiv_raw⟩ :=
    rademacherDiv_uStein_l2_le φ hp0 hp1 G₀ c_norm Q hc_eq hquad_le
  dsimp only at h1W_mem h1W_raw hdiv_dom hdiv_raw
  have h1mp : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have h1mp_le : (1 : ℝ) ≤ (1 - (p : ℝ))⁻¹ := (one_le_inv₀ h1mp).mpr (by linarith [hp0])
  have hc_prod1 : c_norm ^ 4 * (1 - (p : ℝ)) ≤
      Ψ ^ 2 / (c_v ^ 2 * (1 - (p : ℝ)) *
        ((Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ e₀) ^ 4) := by
    rw [le_div_iff₀ (by positivity)]
    calc c_norm ^ 4 * (1 - (p : ℝ)) *
          (c_v ^ 2 * (1 - (p : ℝ)) *
            ((Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ e₀) ^ 4)
        = (c_norm ^ 4 * (1 - (p : ℝ)) ^ 2) *
            (c_v ^ 2 * ((Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ e₀) ^ 4) := by ring
      _ ≤ (Ψ ^ 2 / (c_v ^ 2 * ((Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ e₀) ^ 4)) *
            (c_v ^ 2 * ((Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ e₀) ^ 4) :=
          mul_le_mul_of_nonneg_right hc_prod (by positivity)
      _ = Ψ ^ 2 := by field_simp [hc_v_pos.ne', hn_r.ne', hp0.ne']
  have h1W_sq_le : ∫ x, (1 - rademacherSteinWeight (fun _ ↦ (p : ℝ))
        (subgraphWalshNormalized φ p G₀) x) ^ 2 ∂(rademacherSeqLaw (fun _ ↦ (p : ℝ))) ≤
      C_sq / ((1 - (p : ℝ)) * Ψ) := by
    refine h1W_raw.trans ?_
    calc c_norm ^ 4 * (1 - (p : ℝ)) ^ 2 * (G₀.edgeSet.ncard : ℝ) ^ 2 *
          (2 : ℝ) ^ (4 * G₀.edgeSet.ncard) * Q
        = (c_norm ^ 4 * (1 - (p : ℝ)) ^ 2) * ((e₀ : ℝ) ^ 2 * (2 : ℝ) ^ (4 * e₀) * Q) := by
          dsimp only [e₀]; ring
      _ ≤ (Ψ ^ 2 / (c_v ^ 2 * ((Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ e₀) ^ 4)) *
            ((e₀ : ℝ) ^ 2 * (2 : ℝ) ^ (4 * e₀) * Q) :=
          mul_le_mul_of_nonneg_right hc_prod (by positivity)
      _ = ((e₀ : ℝ) ^ 2 * (2 : ℝ) ^ (4 * e₀) * C_q / c_v ^ 2) / Ψ := by
          dsimp only [Q]; field_simp [hΨ_pos.ne', hc_v_pos.ne', hn_r.ne', hp0.ne']
      _ ≤ (C_sq / Ψ) * (1 - (p : ℝ))⁻¹ := by
          have hnum : (e₀ : ℝ) ^ 2 * (2 : ℝ) ^ (4 * e₀) * C_q / c_v ^ 2 ≤ C_sq := by
            dsimp only [C_sq]; have h1 : (e₀ : ℝ) ^ 2 ≤ 2 * ((e₀ : ℝ) ^ 2 + 1) := by
              linarith [sq_nonneg (e₀ : ℝ)]
            gcongr
          exact (div_le_div_of_nonneg_right hnum hΨ_pos.le).trans
            ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left h1mp_le (by positivity)))
      _ = C_sq / ((1 - (p : ℝ)) * Ψ) := by field_simp [hΨ_pos.ne', h1mp.ne']
  have hdiv_sq_le : ∫ x, (rademacherDiv (fun _ ↦ (p : ℝ)) (fun k x ↦
        (Real.sqrt ((p : ℝ) * (1 - (p : ℝ))))⁻¹ *
          rademacherGrad (fun _ ↦ (p : ℝ)) k (subgraphWalshNormalized φ p G₀) x *
          |rademacherGrad (fun _ ↦ (p : ℝ)) k (rademacherPseudoInvOU (fun _ ↦ (p : ℝ))
            (subgraphWalshNormalized φ p G₀)) x|) x) ^ 2
        ∂(rademacherSeqLaw (fun _ ↦ (p : ℝ))) ≤
      C_sq / ((1 - (p : ℝ)) * Ψ) := by
    refine hdiv_raw.trans ?_
    calc c_norm ^ 4 * (1 - (p : ℝ)) * ((G₀.edgeSet.ncard : ℝ) + (G₀.edgeSet.ncard : ℝ) ^ 2) *
          (2 : ℝ) ^ (4 * G₀.edgeSet.ncard) * Q
        = (c_norm ^ 4 * (1 - (p : ℝ))) * (((e₀ : ℝ) + (e₀ : ℝ) ^ 2) * (2 : ℝ) ^ (4 * e₀) * Q) := by
          dsimp only [e₀]; ring
      _ ≤ (Ψ ^ 2 / (c_v ^ 2 * (1 - (p : ℝ)) *
            ((Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ e₀) ^ 4)) *
            (((e₀ : ℝ) + (e₀ : ℝ) ^ 2) * (2 : ℝ) ^ (4 * e₀) * Q) :=
          mul_le_mul_of_nonneg_right hc_prod1 (by positivity)
      _ = (((e₀ : ℝ) + (e₀ : ℝ) ^ 2) * (2 : ℝ) ^ (4 * e₀) * C_q / c_v ^ 2) /
            ((1 - (p : ℝ)) * Ψ) := by
          dsimp only [Q]; field_simp [hΨ_pos.ne', hc_v_pos.ne', hn_r.ne', hp0.ne', h1mp.ne']
      _ ≤ C_sq / ((1 - (p : ℝ)) * Ψ) := by
          have he_le : (e₀ : ℝ) + (e₀ : ℝ) ^ 2 ≤ 2 * ((e₀ : ℝ) ^ 2 + 1) := by
            nlinarith [sq_nonneg ((e₀ : ℝ) - 1)]
          dsimp only [C_sq]; gcongr
  have hC_bound : C_sq ≤ (Real.sqrt C_sq + 1) ^ 2 := by
    have h0 : C_sq = Real.sqrt C_sq ^ 2 := (Real.sq_sqrt hC_sq_pos.le).symm
    nlinarith [Real.sqrt_nonneg C_sq]
  refine ⟨h1W_mem, hdiv_dom, ?_, ?_⟩
  · exact (Real.sqrt_le_sqrt (h1W_sq_le.trans
      (div_le_div_of_nonneg_right hC_bound (by positivity)))).trans_eq
      (by rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)])
  · exact (Real.sqrt_le_sqrt (hdiv_sq_le.trans
      (div_le_div_of_nonneg_right hC_bound (by positivity)))).trans_eq
      (by rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)])

end PaperLib.SimpleGraph

end
