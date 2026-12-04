module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SubgraphVarianceBounds
public import PaperLib.Probability.Malliavin.Rademacher.WalshBeta

import PaperLib.Probability.Malliavin.Rademacher.SteinDecomposition
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Walsh-Chaos Model and Stein-Weight `L²` Bound for Random Subgraph Counts

Rademacher Walsh-chaos standardization `PaperLib.SimpleGraph.subgraphWalshNormalized` for
non-induced subgraph counts `G.copyCount G₀` on `G(V, p)`, its Sobolev membership, centering, unit
variance, discrete Ornstein–Uhlenbeck pseudo-inverse `L⁻¹`, Beta-smoothed pair kernel
`subgraphPairTerm`, and direct `L²` variance bound on the Stein weight
`1 - rademacherSteinWeight p F`.

## Main definitions

* `PaperLib.SimpleGraph.subgraphWalshNormalized`: Rademacher Walsh-model standardization of the
  non-induced subgraph copy count of `G₀` in `G(V, p)` along an edge embedding `φ`.
* `PaperLib.SimpleGraph.subgraphAllEdgeCoords`: finite coordinate support of edge indicators in
  `G(V, p)`.
* `PaperLib.SimpleGraph.subgraphPairTerm`, `PaperLib.SimpleGraph.subgraphZPair`: Beta-smoothed
  single-edge and summed pair kernels decomposing `rademacherSteinWeight` and the Malliavin–Stein
  process `u_F`.

## Main results

* `PaperLib.SimpleGraph.inRademacherSobolev_subgraphWalshNormalized`,
  `PaperLib.SimpleGraph.integral_subgraphWalshNormalized_eq_zero`,
  `PaperLib.SimpleGraph.variance_subgraphWalshNormalized_eq_one`: Sobolev membership, zero mean,
  and unit variance of `subgraphWalshNormalized`.
* `PaperLib.SimpleGraph.subgraphSteinWeight_sub_l2_le`: connected-quadruple `L²` variance bound on
  `1 - rademacherSteinWeight` for `subgraphWalshNormalized`.

## References

* A. Röllin (2022), "Kolmogorov bounds for the normal approximation of the number of triangles in
  the Erdős–Rényi random graph", *Probab. Theory Related Fields* 184, 561–593,
  doi:10.1007/s00440-022-01134-1.
* N. Privault and G. Serafin (2020), "Normal approximation for sums of discrete U-statistics —
  application to Kolmogorov bounds in random subgraph counting", *Bernoulli* 26(1), 587–615,
  doi:10.3150/19-BEJ1139.
-/

public section

noncomputable section

open Finset Function MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal ProbabilityTheory

namespace PaperLib.SimpleGraph

open PaperLib.Probability

/-! ### 1. Subgraph Walsh Model, Sobolev Membership, Centering, and Unit Variance -/

/-- Rademacher Walsh-model standardization of the non-induced subgraph copy count of `G₀` in
`G(V, p)` encoded via an edge-coordinate injection `φ`. -/
def subgraphWalshNormalized {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (p : unitInterval) (G₀ : SimpleGraph W)
    (x : ℕ → ℝ) : ℝ :=
  ((Nat.card (G₀ ≃g G₀) : ℝ) *
    Real.sqrt (Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)]))⁻¹ *
    ∑ f : W ↪ V, ((∏ k ∈ edgeCoords φ G₀ f, radZeroOne (fun _ ↦ (p : ℝ)) k x) -
      (p : ℝ) ^ G₀.edgeSet.ncard)

/-- Pointwise evaluation of `PaperLib.SimpleGraph.subgraphWalshNormalized`. -/
theorem subgraphWalshNormalized_apply {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (p : unitInterval) (G₀ : SimpleGraph W)
    (x : ℕ → ℝ) :
    subgraphWalshNormalized φ p G₀ x =
      ((Nat.card (G₀ ≃g G₀) : ℝ) *
        Real.sqrt (Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)]))⁻¹ *
        ∑ f : W ↪ V, ((∏ k ∈ edgeCoords φ G₀ f, radZeroOne (fun _ ↦ (p : ℝ)) k x) -
          (p : ℝ) ^ G₀.edgeSet.ncard) := by
  rfl

private lemma subgraphWalshNormalized_eq_walsh {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (p : unitInterval) (G₀ : SimpleGraph W)
    (x : ℕ → ℝ) :
    subgraphWalshNormalized φ p G₀ x =
      ((Nat.card (G₀ ≃g G₀) : ℝ) *
        Real.sqrt (Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)]))⁻¹ *
        ∑ f : W ↪ V, rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ f) x := by
  rw [subgraphWalshNormalized_apply]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun f _ ↦ by
    rw [rademacherCenteredZeroOneProd_eq_sub, rademacherZeroOneProd_apply, card_edgeCoords])

/-- Whenever `0 < (p : ℝ) < 1`, `subgraphWalshNormalized φ p G₀` lies in `InRademacherSobolev`. -/
theorem inRademacherSobolev_subgraphWalshNormalized {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) :
    InRademacherSobolev (fun _ ↦ (p : ℝ)) (subgraphWalshNormalized φ p G₀) := by
  have hp : ∀ _ : ℕ, (p : ℝ) ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  rw [show subgraphWalshNormalized φ p G₀ =
      fun x ↦ ((Nat.card (G₀ ≃g G₀) : ℝ) *
        Real.sqrt (Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)]))⁻¹ *
        ∑ f : W ↪ V, rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ f) x from
      funext (subgraphWalshNormalized_eq_walsh φ p G₀)]
  refine InRademacherSobolev.const_mul (inRademacherSobolev_finset_sum hp _ _ fun f _ ↦ ?_) _
  rw [show rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ f) = fun x ↦
      ∑ U ∈ (edgeCoords φ G₀ f).powerset.erase ∅,
        (p : ℝ) ^ ((edgeCoords φ G₀ f).card - U.card) * radWalshProd (fun _ ↦ (p : ℝ)) U x from
    funext (rademacherCenteredZeroOneProd_apply _ _)]
  exact inRademacherSobolev_finset_sum hp _ _ fun U _ ↦
    (inRademacherSobolev_radWalshProd hp U).const_mul _

/-- Whenever `0 < (p : ℝ) < 1`, `subgraphWalshNormalized φ p G₀` has zero mean under
`rademacherSeqLaw (fun _ ↦ (p : ℝ))`. -/
theorem integral_subgraphWalshNormalized_eq_zero {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) :
    ∫ x, subgraphWalshNormalized φ p G₀ x ∂(rademacherSeqLaw (fun _ ↦ (p : ℝ))) = 0 := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure fun _ ↦ ⟨hp0.le, hp1.le⟩
  simp_rw [subgraphWalshNormalized_eq_walsh]
  rw [integral_const_mul,
    integral_finsetSum (f := fun f x ↦ rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ f) x)
      _ fun f _ ↦ (memLp_rademacherCenteredZeroOneProd hp0 hp1 (edgeCoords φ G₀ f)).integrable
        one_le_two,
    Finset.sum_congr rfl fun f _ ↦ integral_rademacherCenteredZeroOneProd hp0 hp1 _]
  simp

private lemma card_inter_edgeCoords_eq {V W : Type*} [Finite W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (G₀ : SimpleGraph W) (f g : W ↪ V) :
    (edgeCoords φ G₀ f ∩ edgeCoords φ G₀ g).card =
      ((G₀.map f).edgeSet ∩ (G₀.map g).edgeSet).ncard := by
  classical
  have hmem_iff (h : W ↪ V) (k : ℕ) :
      k ∈ edgeCoords φ G₀ h ↔
        ∃ e ∈ (G₀.map h).edgeSet, ∃ hn : ¬ e.IsDiag, φ ⟨e, hn⟩ = k := by
    rw [mem_edgeCoords]
    constructor
    · rintro ⟨e₀, he₀, hn, hk⟩
      exact ⟨Sym2.map h e₀, by rw [SimpleGraph.edgeSet_map]; exact ⟨e₀, he₀, rfl⟩, hn, hk⟩
    · rintro ⟨e, he, hn, hk⟩
      rw [SimpleGraph.edgeSet_map] at he
      obtain ⟨e₀, he₀, heq⟩ := he
      rw [Function.Embedding.sym2Map_apply] at heq
      subst heq; exact ⟨e₀, he₀, hn, hk⟩
  have hfin : ((G₀.map f).edgeSet ∩ (G₀.map g).edgeSet).Finite := by
    have hf : (G₀.map f).edgeSet.Finite := by
      rw [SimpleGraph.edgeSet_map]; exact (Set.toFinite G₀.edgeSet).image _
    exact hf.inter_of_left _
  let S_edge : Finset (Sym2 V) := hfin.toFinset
  have hS_nd : ∀ e ∈ S_edge, ¬ e.IsDiag := fun e he ↦
    (G₀.map f).not_isDiag_of_mem_edgeSet ((hfin.mem_toFinset).mp he).1
  have himg : edgeCoords φ G₀ f ∩ edgeCoords φ G₀ g =
      S_edge.attach.image fun ⟨e, he⟩ ↦ φ ⟨e, hS_nd e he⟩ := by
    ext k; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_attach, Subtype.exists,
      true_and, S_edge, hfin.mem_toFinset]
    constructor
    · rintro ⟨hkf, hkg⟩
      obtain ⟨e₁, he₁, hn₁, hk₁⟩ := (hmem_iff f k).mp hkf
      obtain ⟨e₂, he₂, hn₂, heq⟩ := (hmem_iff g _).mp hkg
      have hval : e₂ = e₁ := congrArg Subtype.val (φ.injective (heq.trans hk₁.symm))
      exact ⟨e₁, ⟨he₁, hval ▸ he₂⟩, hk₁⟩
    · rintro ⟨e, ⟨he₁, he₂⟩, hk⟩; subst hk
      exact ⟨(hmem_iff f _).mpr ⟨e, he₁, (G₀.map f).not_isDiag_of_mem_edgeSet he₁,
          congrArg φ (Subtype.ext rfl)⟩,
        (hmem_iff g _).mpr ⟨e, he₂, (G₀.map g).not_isDiag_of_mem_edgeSet he₂,
          congrArg φ (Subtype.ext rfl)⟩⟩
  rw [himg, Finset.card_image_of_injOn, Finset.card_attach, ← Set.ncard_eq_toFinset_card _ hfin]
  intro x _ y _ h
  exact Subtype.ext (congrArg (Subtype.val : {e : Sym2 V // ¬ e.IsDiag} → Sym2 V) (φ.injective h))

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

/-- Whenever `G₀ ≠ ⊥`, `Fintype.card W ≤ Fintype.card V`, and `0 < (p : ℝ) < 1`,
`subgraphWalshNormalized φ p G₀` has unit variance under `rademacherSeqLaw (fun _ ↦ (p : ℝ))`. -/
theorem variance_subgraphWalshNormalized_eq_one {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥)
    (hcard : Fintype.card W ≤ Fintype.card V) :
    Var[subgraphWalshNormalized φ p G₀; rademacherSeqLaw (fun _ ↦ (p : ℝ))] = 1 := by
  classical
  let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
  let μ := rademacherSeqLaw p_seq
  have hp : ∀ _ : ℕ, (p : ℝ) ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have hpIcc : ∀ _ : ℕ, (p : ℝ) ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0.le, hp1.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ, x k = 1 ∨ x k = -1 :=
    ae_all_iff.mpr fun k ↦ ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc k
  obtain ⟨c_v, hc_v_pos, hc_v⟩ := exists_variance_copyCount_ge hG₀
  have hΨ_pos := subgraphScalingPsi_pos_local V hG₀ hcard hp0
  have hv₀_pos : 1 ≤ Fintype.card W := by
    obtain ⟨e, _⟩ := SimpleGraph.edgeSet_nonempty.mpr hG₀
    induction e using Sym2.ind with | _ w _ => exact Fintype.card_pos_iff.mpr ⟨w⟩
  have hvar_pos : 0 < Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)] := by
    have hge := hc_v V hcard p hp0 hp1
    have h1mp : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    have hn_r : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (hv₀_pos.trans hcard)
    exact lt_of_lt_of_le (by positivity) hge
  let a : ℝ := (Nat.card (G₀ ≃g G₀) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr
    (Nat.card_pos_iff.mpr ⟨⟨Iso.refl⟩, Finite.of_injective _ DFunLike.coe_injective⟩)
  let σ : ℝ := Real.sqrt (Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)])
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
  have hcov_eq (f g : W ↪ V) :
      cov[rademacherZeroOneProd p_seq (edgeCoords φ G₀ f),
          rademacherZeroOneProd p_seq (edgeCoords φ G₀ g); μ] =
        cov[fun G : SimpleGraph V ↦ if G₀.map f ≤ G then (1 : ℝ) else 0,
          fun G : SimpleGraph V ↦ if G₀.map g ≤ G then (1 : ℝ) else 0; G(V, p)] := by
    rw [cov_indicator_map_le_binomialRandom, ProbabilityTheory.covariance_eq_sub
      (memLp_rademacherZeroOneProd hp _ 2) (memLp_rademacherZeroOneProd hp _ 2)]
    have hprod_ae :
        (rademacherZeroOneProd p_seq (edgeCoords φ G₀ f) *
            rademacherZeroOneProd p_seq (edgeCoords φ G₀ g)) =ᵐ[μ]
          rademacherZeroOneProd p_seq (edgeCoords φ G₀ f ∪ edgeCoords φ G₀ g) := by
      filter_upwards [hall] with x hx
      change rademacherZeroOneProd p_seq (edgeCoords φ G₀ f) x *
          rademacherZeroOneProd p_seq (edgeCoords φ G₀ g) x = _
      rw [rademacherZeroOneProd_eq_prodInd hp _ fun k _ ↦ hx k,
        rademacherZeroOneProd_eq_prodInd hp _ fun k _ ↦ hx k,
        rademacherZeroOneProd_eq_prodInd hp _ fun k _ ↦ hx k, rademacherProdInd_mul]
    have hfg_int : ∫ x, (rademacherZeroOneProd p_seq (edgeCoords φ G₀ f) *
          rademacherZeroOneProd p_seq (edgeCoords φ G₀ g)) x ∂μ =
        (p : ℝ) ^ (2 * G₀.edgeSet.ncard - ((G₀.map f).edgeSet ∩ (G₀.map g).edgeSet).ncard) := by
      rw [integral_congr_ae hprod_ae, integral_rademacherZeroOneProd hp, Finset.prod_const]
      have hcu := Finset.card_union_add_card_inter (edgeCoords φ G₀ f) (edgeCoords φ G₀ g)
      rw [card_edgeCoords, card_edgeCoords, card_inter_edgeCoords_eq] at hcu
      congr 1; omega
    have hs_int (h : W ↪ V) : ∫ x, rademacherZeroOneProd p_seq (edgeCoords φ G₀ h) x ∂μ =
        (p : ℝ) ^ G₀.edgeSet.ncard := by
      rw [integral_rademacherZeroOneProd hp, Finset.prod_const, card_edgeCoords]
    rw [hfg_int, hs_int f, hs_int g]
    let m := ((G₀.map f).edgeSet ∩ (G₀.map g).edgeSet).ncard
    have hm_le : m ≤ G₀.edgeSet.ncard := by
      dsimp only [m]; rw [← card_inter_edgeCoords_eq φ G₀ f g, ← card_edgeCoords φ G₀ f]
      exact Finset.card_le_card Finset.inter_subset_left
    change (p : ℝ) ^ (2 * G₀.edgeSet.ncard - m) -
        (p : ℝ) ^ G₀.edgeSet.ncard * (p : ℝ) ^ G₀.edgeSet.ncard =
      (p : ℝ) ^ (2 * G₀.edgeSet.ncard - m) * (1 - (p : ℝ) ^ m)
    rw [← pow_add, show G₀.edgeSet.ncard + G₀.edgeSet.ncard = (2 * G₀.edgeSet.ncard - m) + m by
      omega, pow_add]; ring
  have hmem_ind (f : W ↪ V) :
      MemLp (fun G : SimpleGraph V ↦ if G₀.map f ≤ G then (1 : ℝ) else 0) 2 G(V, p) := by
    refine MemLp.of_bound ?_ 1 (Filter.Eventually.of_forall fun G ↦ by split_ifs <;> simp)
    have hmeas_set : MeasurableSet {G : SimpleGraph V | G₀.map f ≤ G} := by
      rw [show {G : SimpleGraph V | G₀.map f ≤ G} =
          ⋂ w₁ : W, ⋂ w₂ : W, ⋂ (_ : G₀.Adj w₁ w₂),
            {G : SimpleGraph V | G.Adj (f w₁) (f w₂)} from by
        ext G; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        rw [SimpleGraph.map_le_iff_le_comap, SimpleGraph.le_iff_adj]
        simp only [SimpleGraph.comap_adj]]
      exact MeasurableSet.iInter fun w₁ ↦ MeasurableSet.iInter fun w₂ ↦
        MeasurableSet.iInter fun _ ↦ (measurable_iff_adj.mp measurable_id (f w₁) (f w₂))
          (t := {q : Prop | q}) trivial
    rw [show (fun G : SimpleGraph V ↦ if G₀.map f ≤ G then (1 : ℝ) else 0) =
        {G : SimpleGraph V | G₀.map f ≤ G}.indicator 1 from by ext G; simp [Set.indicator_apply]]
    exact aestronglyMeasurable_const.indicator hmeas_set
  have hvar_sum : Var[fun x ↦ ∑ f : W ↪ V, rademacherZeroOneProd p_seq (edgeCoords φ G₀ f) x; μ] =
      a ^ 2 * Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)] := by
    rw [ProbabilityTheory.variance_fun_sum (fun f ↦ memLp_rademacherZeroOneProd hp _ 2),
      ← ProbabilityTheory.variance_const_mul a _ G(V, p),
      show (fun G : SimpleGraph V ↦ a * (G.copyCount G₀ : ℝ)) =
          fun G : SimpleGraph V ↦ ∑ f : W ↪ V, if G₀.map f ≤ G then (1 : ℝ) else 0 from
        funext fun G ↦ by rw [mul_comm, copyCount_mul_card_aut_eq_sum_ite],
      ProbabilityTheory.variance_fun_sum hmem_ind]
    exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ hcov_eq f g
  have hfn : subgraphWalshNormalized φ p G₀ =
      fun x ↦ (a * σ)⁻¹ * ((∑ f : W ↪ V, rademacherZeroOneProd p_seq (edgeCoords φ G₀ f) x) -
        (Fintype.card (W ↪ V) : ℝ) * (p : ℝ) ^ G₀.edgeSet.ncard) := by
    ext x; dsimp only [a, σ]; rw [subgraphWalshNormalized_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [← rademacherZeroOneProd_apply]; rfl
  have hmem_sum : MemLp
      (fun x ↦ ∑ f : W ↪ V, rademacherZeroOneProd p_seq (edgeCoords φ G₀ f) x) 2 μ :=
    MeasureTheory.memLp_finsetSum Finset.univ fun f _ ↦ memLp_rademacherZeroOneProd hp _ 2
  rw [hfn, variance_const_mul, variance_sub_const hmem_sum.aestronglyMeasurable, hvar_sum,
    show Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)] = σ ^ 2 from
      (Real.sq_sqrt hvar_pos.le).symm,
    show (a * σ)⁻¹ ^ 2 * (a ^ 2 * σ ^ 2) = ((a * σ)⁻¹ * (a * σ)) ^ 2 by ring,
    inv_mul_cancel₀ (mul_pos ha_pos hσ_pos).ne', one_pow]

/-! ### 2. Subgraph Pair Kernels and Connected-Quadruple Stein-Weight Bound -/

/-- Finite set of all edge-indicator coordinates `φ ⟨e, _⟩` for `V`. -/
def subgraphAllEdgeCoords {V : Type*} [Fintype V]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) : Finset ℕ := by
  classical exact (Finset.univ : Finset {e : Sym2 V // ¬ e.IsDiag}).map φ

/-- Definitional expansion of `subgraphAllEdgeCoords`. -/
theorem subgraphAllEdgeCoords_apply {V : Type*} [Fintype V] [DecidableEq V]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) :
    subgraphAllEdgeCoords φ = (Finset.univ : Finset {e : Sym2 V // ¬ e.IsDiag}).map φ := by
  ext k
  simp only [subgraphAllEdgeCoords, Finset.mem_map, Finset.mem_univ, true_and]

/-- Every `edgeCoords φ G₀ f` is contained in `subgraphAllEdgeCoords φ`. -/
theorem edgeCoords_subset_subgraphAllEdgeCoords {V W : Type*} [Fintype V] [Finite W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (G₀ : SimpleGraph W) (f : W ↪ V) :
    edgeCoords φ G₀ f ⊆ subgraphAllEdgeCoords φ := fun _ hk ↦ by
  classical
  obtain ⟨e, _, hn, rfl⟩ := mem_edgeCoords.mp hk
  exact Finset.mem_map.mpr ⟨⟨Sym2.map f e, hn⟩, Finset.mem_univ _, rfl⟩

/-- Single-edge Beta-smoothed pair kernel for embeddings `f, g : W ↪ V` at coordinate `k`. -/
def subgraphPairTerm {V W : Type*} [Fintype W] (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ)
    (p : unitInterval) (G₀ : SimpleGraph W) (f g : W ↪ V) (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  rademacherZeroOneProd (fun _ ↦ (p : ℝ)) ((edgeCoords φ G₀ f).erase k) x *
    rademacherWalshBetaTerm (p : ℝ) ((edgeCoords φ G₀ g).erase k) x

/-- Pointwise evaluation of `subgraphPairTerm`. -/
theorem subgraphPairTerm_apply {V W : Type*} [Fintype W] (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ)
    (p : unitInterval) (G₀ : SimpleGraph W) (f g : W ↪ V) (k : ℕ) (x : ℕ → ℝ) :
    subgraphPairTerm φ p G₀ f g k x =
      rademacherZeroOneProd (fun _ ↦ (p : ℝ)) ((edgeCoords φ G₀ f).erase k) x *
        rademacherWalshBetaTerm (p : ℝ) ((edgeCoords φ G₀ g).erase k) x := by rfl

/-- Measurability of `subgraphPairTerm`. -/
@[fun_prop]
theorem measurable_subgraphPairTerm {V W : Type*} [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (p : unitInterval) (G₀ : SimpleGraph W)
    (f g : W ↪ V) (k : ℕ) : Measurable (subgraphPairTerm φ p G₀ f g k) :=
  (measurable_rademacherZeroOneProd _ _).mul (measurable_rademacherWalshBetaTerm _ _)

/-- Updating coordinate `k` leaves `subgraphPairTerm φ p G₀ f g k` unchanged. -/
theorem subgraphPairTerm_update_self {V W : Type*} [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (p : unitInterval) (G₀ : SimpleGraph W)
    (f g : W ↪ V) (k : ℕ) (x : ℕ → ℝ) (c : ℝ) :
    subgraphPairTerm φ p G₀ f g k (Function.update x k c) = subgraphPairTerm φ p G₀ f g k x := by
  rw [subgraphPairTerm, subgraphPairTerm,
    rademacherZeroOneProd_update_of_notMem _ (Finset.notMem_erase k _),
    rademacherWalshBetaTerm_update_of_notMem _ (Finset.notMem_erase k _)]

/-- `subgraphPairTerm φ p G₀ f g k` depends only on coordinates in
`edgeCoords φ G₀ f ∪ edgeCoords φ G₀ g`. -/
theorem subgraphPairTerm_dependsOn {V W : Type*} [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (p : unitInterval) (G₀ : SimpleGraph W)
    (f g : W ↪ V) (k : ℕ) {x y : ℕ → ℝ}
    (hxy : ∀ j ∈ edgeCoords φ G₀ f ∪ edgeCoords φ G₀ g, x j = y j) :
    subgraphPairTerm φ p G₀ f g k x = subgraphPairTerm φ p G₀ f g k y := by
  have hz : rademacherZeroOneProd (fun _ ↦ (p : ℝ)) ((edgeCoords φ G₀ f).erase k) x =
      rademacherZeroOneProd (fun _ ↦ (p : ℝ)) ((edgeCoords φ G₀ f).erase k) y := by
    simp only [rademacherZeroOneProd_apply]
    exact Finset.prod_congr rfl fun j hj ↦ by
      have hj' := hxy j (Finset.mem_union_left _ (Finset.erase_subset _ _ hj))
      simp [radZeroOne_apply, radCentered_apply, rademacherStdCoord_apply, hj']
  have hb : rademacherWalshBetaTerm (p : ℝ) ((edgeCoords φ G₀ g).erase k) x =
      rademacherWalshBetaTerm (p : ℝ) ((edgeCoords φ G₀ g).erase k) y := by
    simp only [rademacherWalshBetaTerm_apply]
    exact Finset.sum_congr rfl fun U hU ↦ congrArg _ <| by
      rw [radWalshProd_apply, radWalshProd_apply]
      exact Finset.prod_congr rfl fun j hj ↦ by
        have hj' := hxy j (Finset.mem_union_right _
          (Finset.erase_subset _ _ (Finset.mem_powerset.mp hU hj)))
        simp [radCentered_apply, rademacherStdCoord_apply, hj']
  rw [subgraphPairTerm, subgraphPairTerm, hz, hb]

/-- Nonnegativity and `(1, p)` envelope domination for `subgraphPairTerm`. -/
theorem subgraphPairTerm_nonneg_and_le_plusIndProd {V W : Type*} [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (f g : W ↪ V) (k : ℕ) {x : ℕ → ℝ}
    (hx : ∀ j ∈ (edgeCoords φ G₀ f).erase k ∪ (edgeCoords φ G₀ g).erase k,
      x j = 1 ∨ x j = -1) :
    0 ≤ subgraphPairTerm φ p G₀ f g k x ∧
      subgraphPairTerm φ p G₀ f g k x ≤
        rademacherPlusIndProd (p : ℝ)
          ((edgeCoords φ G₀ f).erase k ∪ (edgeCoords φ G₀ g).erase k) x := by
  have hp_mem : ∀ _ : ℕ, (p : ℝ) ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have h1 : 0 ≤ rademacherZeroOneProd (fun _ ↦ (p : ℝ)) ((edgeCoords φ G₀ f).erase k) x := by
    rw [rademacherZeroOneProd_eq_prodInd hp_mem _ fun j hj ↦ hx j (Finset.mem_union_left _ hj)]
    exact rademacherProdInd_nonneg _ x
  have h1_le : rademacherZeroOneProd (fun _ ↦ (p : ℝ)) ((edgeCoords φ G₀ f).erase k) x ≤
      rademacherPlusIndProd (p : ℝ) ((edgeCoords φ G₀ f).erase k) x := by
    rw [rademacherZeroOneProd_eq_prodInd hp_mem _ fun j hj ↦ hx j (Finset.mem_union_left _ hj)]
    exact rademacherProdInd_le_plusIndProd hp0.le _ x
  have h2 :=
    rademacherWalshBetaTerm_nonneg_of hp0 hp1 _ fun j hj ↦ hx j (Finset.mem_union_right _ hj)
  have h2_le := rademacherWalshBetaTerm_le_plusIndProd_of hp0 hp1 _ fun j hj ↦
    hx j (Finset.mem_union_right _ hj)
  refine ⟨mul_nonneg h1 h2, (mul_le_mul h1_le h2_le h2
    (rademacherPlusIndProd_nonneg hp0.le _ x)).trans
    (rademacherPlusIndProd_mul_le_union hp0.le hp1.le _ _ x)⟩

/-- `MemLp` membership of `subgraphPairTerm`. -/
theorem memLp_subgraphPairTerm {V W : Type*} [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (f g : W ↪ V) (k : ℕ) :
    MemLp (subgraphPairTerm φ p G₀ f g k) 2 (rademacherSeqLaw (fun _ ↦ (p : ℝ))) := by
  have hpIcc : ∀ _ : ℕ, (p : ℝ) ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0.le, hp1.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  refine MemLp.of_bound (measurable_subgraphPairTerm φ p G₀ f g k).aestronglyMeasurable 1 ?_
  filter_upwards [ae_all_iff.mpr fun j ↦
    ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc j] with x hx
  obtain ⟨h0, hle⟩ :=
    subgraphPairTerm_nonneg_and_le_plusIndProd φ hp0 hp1 G₀ f g k fun j _ ↦ hx j
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact hle.trans (rademacherPlusIndProd_le_one hp0.le hp1.le _ x)

/-- Positivity and `(1, p)` envelope domination for the discrete flip difference of
`subgraphPairTerm`. -/
theorem subgraphPairTerm_update_diff_nonneg_and_le {V W : Type*} [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (f g : W ↪ V) {k l : ℕ} {x : ℕ → ℝ}
    (hx : ∀ j ∈ ((edgeCoords φ G₀ f).erase k ∪ (edgeCoords φ G₀ g).erase k).erase l,
      x j = 1 ∨ x j = -1) :
    0 ≤ subgraphPairTerm φ p G₀ f g k (Function.update x l 1) -
        subgraphPairTerm φ p G₀ f g k (Function.update x l (-1)) ∧
      subgraphPairTerm φ p G₀ f g k (Function.update x l 1) -
          subgraphPairTerm φ p G₀ f g k (Function.update x l (-1)) ≤
        rademacherPlusIndProd (p : ℝ)
          (((edgeCoords φ G₀ f).erase k ∪ (edgeCoords φ G₀ g).erase k).erase l) x := by
  have hp_mem : ∀ _ : ℕ, (p : ℝ) ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  let T := (edgeCoords φ G₀ f).erase k
  let S := (edgeCoords φ G₀ g).erase k
  have hx_S : ∀ j ∈ S.erase l, x j = 1 ∨ x j = -1 := fun j hj ↦
    hx j (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,
      Finset.mem_union_right _ (Finset.erase_subset _ _ hj)⟩)
  by_cases hlT : l ∈ T
  · have hm1 : subgraphPairTerm φ p G₀ f g k (Function.update x l (-1)) = 0 := by
      dsimp only [subgraphPairTerm]
      rw [rademacherZeroOneProd_update_neg_one_of_mem (p := fun _ ↦ (p : ℝ)) (hp_mem l) hlT,
        zero_mul]
    have h1 : subgraphPairTerm φ p G₀ f g k (Function.update x l 1) =
        rademacherZeroOneProd (fun _ ↦ (p : ℝ)) (T.erase l) x *
          rademacherWalshBetaTerm (p : ℝ) S (Function.update x l 1) := by
      dsimp only [subgraphPairTerm]
      rw [rademacherZeroOneProd_update_one_of_mem (p := fun _ ↦ (p : ℝ)) (hp_mem l) hlT]
    rw [hm1, sub_zero, h1]
    have hxT : ∀ j ∈ T.erase l, x j = 1 ∨ x j = -1 := fun j hj ↦
      hx j (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,
        Finset.mem_union_left _ (Finset.erase_subset _ _ hj)⟩)
    have h0_1 : 0 ≤ rademacherZeroOneProd (fun _ ↦ (p : ℝ)) (T.erase l) x := by
      rw [rademacherZeroOneProd_eq_prodInd hp_mem _ hxT]; exact rademacherProdInd_nonneg _ x
    have hle_1 : rademacherZeroOneProd (fun _ ↦ (p : ℝ)) (T.erase l) x ≤
        rademacherPlusIndProd (p : ℝ) (T.erase l) x := by
      rw [rademacherZeroOneProd_eq_prodInd hp_mem _ hxT]
      exact rademacherProdInd_le_plusIndProd hp0.le _ x
    have h0_2 : 0 ≤ rademacherWalshBetaTerm (p : ℝ) S (Function.update x l 1) :=
      rademacherWalshBetaTerm_nonneg_of hp0 hp1 S fun j hj ↦ by
        by_cases hjl : j = l
        · subst hjl; simp [Function.update_self]
        · rw [Function.update_of_ne hjl]
          exact hx j (Finset.mem_erase.mpr ⟨hjl, Finset.mem_union_right _ hj⟩)
    have hle_2 := rademacherWalshBetaTerm_update_one_le_plusIndProd hp0 hp1 S l hx_S
    refine ⟨mul_nonneg h0_1 h0_2, (mul_le_mul hle_1 hle_2 h0_2
      (rademacherPlusIndProd_nonneg hp0.le _ x)).trans
      ((rademacherPlusIndProd_mul_le_union hp0.le hp1.le _ _ x).trans
        (by rw [Finset.erase_union_distrib]))⟩
  · have hT_eq (c : ℝ) := rademacherZeroOneProd_update_of_notMem (fun _ ↦ (p : ℝ)) hlT x c
    have hxT : ∀ j ∈ T, x j = 1 ∨ x j = -1 := fun j hj ↦
      hx j (Finset.mem_erase.mpr ⟨fun h ↦ by subst h; exact hlT hj, Finset.mem_union_left _ hj⟩)
    have h0_1 : 0 ≤ rademacherZeroOneProd (fun _ ↦ (p : ℝ)) T x := by
      rw [rademacherZeroOneProd_eq_prodInd hp_mem _ hxT]; exact rademacherProdInd_nonneg _ x
    have hle_1 : rademacherZeroOneProd (fun _ ↦ (p : ℝ)) T x ≤
        rademacherPlusIndProd (p : ℝ) (T.erase l) x := by
      rw [Finset.erase_eq_of_notMem hlT, rademacherZeroOneProd_eq_prodInd hp_mem _ hxT]
      exact rademacherProdInd_le_plusIndProd hp0.le _ x
    rw [subgraphPairTerm, subgraphPairTerm, hT_eq 1, hT_eq (-1), ← mul_sub]
    by_cases hlS : l ∈ S
    · obtain ⟨h0_2, hle_2⟩ := rademacherWalshBetaTerm_update_diff_nonneg_and_le hp0 hp1 hlS hx_S
      refine ⟨mul_nonneg h0_1 h0_2, (mul_le_mul hle_1 hle_2 h0_2
        (rademacherPlusIndProd_nonneg hp0.le _ x)).trans
        ((rademacherPlusIndProd_mul_le_union hp0.le hp1.le _ _ x).trans
          (by rw [Finset.erase_union_distrib]))⟩
    · rw [rademacherWalshBetaTerm_update_of_notMem _ hlS,
        rademacherWalshBetaTerm_update_of_notMem _ hlS, sub_self, mul_zero]
      exact ⟨le_rfl, rademacherPlusIndProd_nonneg hp0.le _ x⟩

/-- Pair-bridge criterion implying `IsConnectedQuadruple φ G₀ ![f₁, g₁, f₂, g₂]`. -/
theorem isConnectedQuadruple_of_pair_bridge {V W : Type*} [Finite W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (G₀ : SimpleGraph W) {f₁ g₁ f₂ g₂ : W ↪ V}
    (h1 : ¬ Disjoint (edgeCoords φ G₀ f₁) (edgeCoords φ G₀ g₁))
    (h2 : ¬ Disjoint (edgeCoords φ G₀ f₂) (edgeCoords φ G₀ g₂))
    (h12 : ¬ Disjoint (edgeCoords φ G₀ f₁ ∪ edgeCoords φ G₀ g₁)
      (edgeCoords φ G₀ f₂ ∪ edgeCoords φ G₀ g₂)) :
    IsConnectedQuadruple φ G₀ ![f₁, g₁, f₂, g₂] := by
  rw [isConnectedQuadruple_iff]; intro T hTne hTun
  have go (a b : Fin 4) (hab : ¬ Disjoint (edgeCoords φ G₀ (![f₁, g₁, f₂, g₂] a))
      (edgeCoords φ G₀ (![f₁, g₁, f₂, g₂] b))) (ha : a ∈ T) (hb : b ∉ T) :
      ∃ i ∈ T, ∃ j ∉ T, ¬ Disjoint (edgeCoords φ G₀ (![f₁, g₁, f₂, g₂] i))
        (edgeCoords φ G₀ (![f₁, g₁, f₂, g₂] j)) := ⟨a, ha, b, hb, hab⟩
  by_cases h0 : (0 : Fin 4) ∈ T <;> by_cases h1T : (1 : Fin 4) ∈ T
  · by_cases h2T : (2 : Fin 4) ∈ T <;> by_cases h3T : (3 : Fin 4) ∈ T
    · exfalso; apply hTun; ext i; fin_cases i <;> simp [*]
    · exact go 2 3 h2 h2T h3T
    · exact go 3 2 (fun d ↦ h2 d.symm) h3T h2T
    · obtain ⟨k, hk1, hk2⟩ := Finset.not_disjoint_iff.mp h12
      rcases Finset.mem_union.mp hk1 with hf | hg <;> rcases Finset.mem_union.mp hk2 with hf' | hg'
      · exact go 0 2 (Finset.not_disjoint_iff.mpr ⟨k, hf, hf'⟩) h0 h2T
      · exact go 0 3 (Finset.not_disjoint_iff.mpr ⟨k, hf, hg'⟩) h0 h3T
      · exact go 1 2 (Finset.not_disjoint_iff.mpr ⟨k, hg, hf'⟩) h1T h2T
      · exact go 1 3 (Finset.not_disjoint_iff.mpr ⟨k, hg, hg'⟩) h1T h3T
  · exact go 0 1 h1 h0 h1T
  · exact go 1 0 (fun d ↦ h1 d.symm) h1T h0
  · by_cases h2T : (2 : Fin 4) ∈ T <;> by_cases h3T : (3 : Fin 4) ∈ T
    · obtain ⟨k, hk1, hk2⟩ := Finset.not_disjoint_iff.mp h12
      rcases Finset.mem_union.mp hk1 with hf | hg <;> rcases Finset.mem_union.mp hk2 with hf' | hg'
      · exact go 2 0 (Finset.not_disjoint_iff.mpr ⟨k, hf', hf⟩) h2T h0
      · exact go 3 0 (Finset.not_disjoint_iff.mpr ⟨k, hg', hf⟩) h3T h0
      · exact go 2 1 (Finset.not_disjoint_iff.mpr ⟨k, hf', hg⟩) h2T h1T
      · exact go 3 1 (Finset.not_disjoint_iff.mpr ⟨k, hg', hg⟩) h3T h1T
    · exact go 2 3 h2 h2T h3T
    · exact go 3 2 (fun d ↦ h2 d.symm) h3T h2T
    · exfalso; obtain ⟨i, hi⟩ := hTne; fin_cases i <;> contradiction

/-- Sum of `subgraphPairTerm φ p G₀ f g k` over shared edges `k ∈ E(f) ∩ E(g)`. -/
def subgraphZPair {V W : Type*} [Fintype W] (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ)
    (p : unitInterval) (G₀ : SimpleGraph W) (f g : W ↪ V) (x : ℕ → ℝ) : ℝ :=
  ∑ k ∈ edgeCoords φ G₀ f ∩ edgeCoords φ G₀ g, subgraphPairTerm φ p G₀ f g k x

/-- Pointwise evaluation of `subgraphZPair`. -/
theorem subgraphZPair_apply {V W : Type*} [Fintype W] (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ)
    (p : unitInterval) (G₀ : SimpleGraph W) (f g : W ↪ V) (x : ℕ → ℝ) :
    subgraphZPair φ p G₀ f g x =
      ∑ k ∈ edgeCoords φ G₀ f ∩ edgeCoords φ G₀ g, subgraphPairTerm φ p G₀ f g k x := by rfl

/-- Exact discrete Ornstein–Uhlenbeck pseudo-inverse of `subgraphWalshNormalized φ p G₀`. -/
theorem rademacherPseudoInvOU_subgraphWalshNormalized_ae_eq {V W : Type*} [Fintype V]
    [Fintype W] (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (c_norm : ℝ)
    (hc_eq : c_norm = ((Nat.card (G₀ ≃g G₀) : ℝ) *
      Real.sqrt (Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)]))⁻¹) :
    rademacherPseudoInvOU (fun _ ↦ (p : ℝ)) (subgraphWalshNormalized φ p G₀) =ᵐ[
        rademacherSeqLaw (fun _ ↦ (p : ℝ))]
      fun x ↦ -c_norm * ∑ f : W ↪ V,
        rademacherPseudoInvZeroOneProd (p : ℝ) (edgeCoords φ G₀ f) x := by
  let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
  let μ := rademacherSeqLaw p_seq
  have _ := isProbabilityMeasure_rademacherSeqMeasure fun _ ↦ ⟨hp0.le, hp1.le⟩
  have hp : ∀ _ : ℕ, (p : ℝ) ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have hF_eq : subgraphWalshNormalized φ p G₀ =
      fun x ↦ ∑ f : W ↪ V, c_norm *
        rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ f) x := by
    ext x; rw [subgraphWalshNormalized_eq_walsh, ← hc_eq, Finset.mul_sum]
  have hsum_L := rademacherPseudoInvOU_sum_ae_eq_of_integral_eq_zero hp Finset.univ
    (fun f x ↦ c_norm * rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ f) x)
    (fun f _ ↦ (memLp_rademacherCenteredZeroOneProd hp0 hp1 (edgeCoords φ G₀ f)).const_mul c_norm)
    fun f _ ↦ by rw [integral_const_mul, integral_rademacherCenteredZeroOneProd hp0 hp1, mul_zero]
  have hterm_L (f : W ↪ V) :
      rademacherPseudoInvOU p_seq
          (fun x ↦ c_norm * rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ f) x) =ᵐ[μ]
        fun x ↦ -c_norm * rademacherPseudoInvZeroOneProd (p : ℝ) (edgeCoords φ G₀ f) x := by
    have hc := rademacherPseudoInvOU_const_mul_ae_eq_of_integral_eq_zero hp c_norm
      (memLp_rademacherCenteredZeroOneProd hp0 hp1 (edgeCoords φ G₀ f))
      (integral_rademacherCenteredZeroOneProd hp0 hp1 _)
    filter_upwards [hc,
      rademacherPseudoInvOU_centeredZeroOneProd_ae_eq hp0 hp1 (edgeCoords φ G₀ f)] with x hxc hxh
    rw [hxc, hxh]; ring
  rw [hF_eq]
  filter_upwards [hsum_L, ae_all_iff.mpr hterm_L] with x hxsum hxf
  rw [hxsum, Finset.sum_congr rfl fun f _ ↦ hxf f, ← Finset.mul_sum]

/-- Discrete gradient of `subgraphWalshNormalized φ p G₀`. -/
theorem rademacherGrad_subgraphWalshNormalized_eq {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (c_norm : ℝ)
    (hc_eq : c_norm = ((Nat.card (G₀ ≃g G₀) : ℝ) *
      Real.sqrt (Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)]))⁻¹)
    (k : ℕ) (x : ℕ → ℝ) :
    rademacherGrad (fun _ ↦ (p : ℝ)) k (subgraphWalshNormalized φ p G₀) x =
      c_norm * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) *
        ∑ f : W ↪ V, if k ∈ edgeCoords φ G₀ f then
          rademacherZeroOneProd (fun _ ↦ (p : ℝ)) ((edgeCoords φ G₀ f).erase k) x else 0 := by
  have hp : ∀ _ : ℕ, (p : ℝ) ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  rw [show subgraphWalshNormalized φ p G₀ = fun y ↦ c_norm * ∑ f : W ↪ V,
      (rademacherZeroOneProd (fun _ ↦ (p : ℝ)) (edgeCoords φ G₀ f) y -
        (p : ℝ) ^ G₀.edgeSet.ncard) from funext fun y ↦ by
      rw [subgraphWalshNormalized_apply, ← hc_eq]; simp_rw [rademacherZeroOneProd_apply],
    rademacherGrad_const_mul, rademacherGrad_finset_sum]
  have hsum : (∑ f : W ↪ V, rademacherGrad (fun _ ↦ (p : ℝ)) k
        (fun y ↦ rademacherZeroOneProd (fun _ ↦ (p : ℝ)) (edgeCoords φ G₀ f) y -
          (p : ℝ) ^ G₀.edgeSet.ncard) x) =
      Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) *
        ∑ f : W ↪ V, if k ∈ edgeCoords φ G₀ f then
          rademacherZeroOneProd (fun _ ↦ (p : ℝ)) ((edgeCoords φ G₀ f).erase k) x else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [rademacherGrad_zeroOneProd_sub_const hp k]; split_ifs <;> simp
  rw [hsum]; ring

/-- Discrete gradient of the negative Ornstein–Uhlenbeck pseudo-inverse of
`subgraphWalshNormalized`. -/
theorem rademacherGrad_subgraphWalshH_eq {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (c_norm : ℝ) (k : ℕ) (x : ℕ → ℝ) :
    rademacherGrad (fun _ ↦ (p : ℝ)) k
        (fun y ↦ -c_norm * ∑ g : W ↪ V,
          rademacherPseudoInvZeroOneProd (p : ℝ) (edgeCoords φ G₀ g) y) x =
      -c_norm * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) *
        ∑ g : W ↪ V, if k ∈ edgeCoords φ G₀ g then
          rademacherWalshBetaTerm (p : ℝ) ((edgeCoords φ G₀ g).erase k) x else 0 := by
  rw [rademacherGrad_const_mul, rademacherGrad_finset_sum]
  have hsum : (∑ g : W ↪ V, rademacherGrad (fun _ ↦ (p : ℝ)) k
        (rademacherPseudoInvZeroOneProd (p : ℝ) (edgeCoords φ G₀ g)) x) =
      Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) *
        ∑ g : W ↪ V, if k ∈ edgeCoords φ G₀ g then
          rademacherWalshBetaTerm (p : ℝ) ((edgeCoords φ G₀ g).erase k) x else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [rademacherGrad_pseudoInvZeroOneProd hp0 hp1 k]; split_ifs <;> simp
  rw [hsum]; ring

section SteinWeightHelpers

private lemma covariance_finset_sum_left {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : Finset ι) (X : ι → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hY : MemLp Y 2 μ) :
    cov[fun ω ↦ ∑ i ∈ s, X i ω, Y; μ] = ∑ i ∈ s, cov[X i, Y; μ] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change cov[(0 : Ω → ℝ), Y; μ] = 0
    rw [covariance_zero_left]
  | insert i t hi ih =>
    have hfun : (fun ω ↦ ∑ j ∈ insert i t, X j ω) = X i + fun ω ↦ ∑ j ∈ t, X j ω := by
      ext ω; simp [Finset.sum_insert hi]
    rw [hfun, ProbabilityTheory.covariance_add_left (hX i (Finset.mem_insert_self i t))
      (MeasureTheory.memLp_finsetSum t fun j hj ↦ hX j (Finset.mem_insert_of_mem hj)) hY,
      Finset.sum_insert hi, ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj)]

private lemma covariance_finset_sum_right {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : Finset ι) (X : Ω → ℝ) (Y : ι → Ω → ℝ)
    (hX : MemLp X 2 μ) (hY : ∀ i ∈ s, MemLp (Y i) 2 μ) :
    cov[X, fun ω ↦ ∑ i ∈ s, Y i ω; μ] = ∑ i ∈ s, cov[X, Y i; μ] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change cov[X, (0 : Ω → ℝ); μ] = 0
    rw [covariance_zero_right]
  | insert i t hi ih =>
    have hfun : (fun ω ↦ ∑ j ∈ insert i t, Y j ω) = Y i + fun ω ↦ ∑ j ∈ t, Y j ω := by
      ext ω; simp [Finset.sum_insert hi]
    rw [hfun, ProbabilityTheory.covariance_add_right hX (hY i (Finset.mem_insert_self i t))
      (MeasureTheory.memLp_finsetSum t fun j hj ↦ hY j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj ↦ hY j (Finset.mem_insert_of_mem hj)]

private lemma sum_pair_pair_eq_fin_four {α M : Type*} [Fintype α] [AddCommMonoid M]
    (g : (Fin 4 → α) → M) :
    ∑ fg₁ : α × α, ∑ fg₂ : α × α, g ![fg₁.1, fg₁.2, fg₂.1, fg₂.2] = ∑ q : Fin 4 → α, g q := by
  let e : ((α × α) × (α × α)) ≃ (Fin 4 → α) :=
    ⟨fun p ↦ ![p.1.1, p.1.2, p.2.1, p.2.2], fun q ↦ ((q 0, q 1), (q 2, q 3)),
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun q ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← Fintype.sum_prod_type' (fun x y : α × α ↦ g ![x.1, x.2, y.1, y.2])]
  exact Fintype.sum_equiv e _ g fun _ ↦ rfl

private lemma measurable_subgraphZPair {V W : Type*} [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (p : unitInterval) (G₀ : SimpleGraph W)
    (f g : W ↪ V) : Measurable (subgraphZPair φ p G₀ f g) :=
  Finset.measurable_sum _ fun k _ ↦ measurable_subgraphPairTerm φ p G₀ f g k

private lemma memLp_subgraphZPair {V W : Type*} [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (f g : W ↪ V) :
    MemLp (subgraphZPair φ p G₀ f g) 2 (rademacherSeqLaw (fun _ ↦ (p : ℝ))) := by
  have hpIcc : ∀ _ : ℕ, (p : ℝ) ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0.le, hp1.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  refine MemLp.of_bound (measurable_subgraphZPair φ p G₀ f g).aestronglyMeasurable
    (G₀.edgeSet.ncard : ℝ) ?_
  filter_upwards [ae_all_iff.mpr fun j ↦
    ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc j] with x hx
  rw [Real.norm_eq_abs]
  calc |∑ k ∈ edgeCoords φ G₀ f ∩ edgeCoords φ G₀ g, subgraphPairTerm φ p G₀ f g k x|
      ≤ ∑ k ∈ edgeCoords φ G₀ f ∩ edgeCoords φ G₀ g, |subgraphPairTerm φ p G₀ f g k x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ edgeCoords φ G₀ f ∩ edgeCoords φ G₀ g, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ by
          obtain ⟨h0, hle⟩ := subgraphPairTerm_nonneg_and_le_plusIndProd φ hp0 hp1 G₀ f g k
            fun j _ ↦ hx j
          rw [abs_of_nonneg h0]; exact hle.trans (rademacherPlusIndProd_le_one hp0.le hp1.le _ x)
    _ ≤ (G₀.edgeSet.ncard : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans_eq
          (card_edgeCoords φ G₀ f)

private lemma rademacherSteinWeight_subgraphWalshNormalized_ae_eq {V W : Type*} [Fintype V]
    [Fintype W] (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (c_norm : ℝ)
    (hc_eq : c_norm = ((Nat.card (G₀ ≃g G₀) : ℝ) *
      Real.sqrt (Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)]))⁻¹) :
    rademacherSteinWeight (fun _ ↦ (p : ℝ)) (subgraphWalshNormalized φ p G₀) =ᵐ[
        rademacherSeqLaw (fun _ ↦ (p : ℝ))]
      fun x ↦ c_norm ^ 2 * ((p : ℝ) * (1 - (p : ℝ))) *
        ∑ f : W ↪ V, ∑ g : W ↪ V, subgraphZPair φ p G₀ f g x := by
  classical
  let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
  have hp : ∀ _ : ℕ, (p : ℝ) ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have hL_ae := rademacherPseudoInvOU_subgraphWalshNormalized_ae_eq φ hp0 hp1 G₀ c_norm hc_eq
  have hgradL_ae := ae_all_iff.mpr fun k ↦ rademacherGrad_ae_eq hp k hL_ae
  filter_upwards [hgradL_ae] with x hkx
  rw [rademacherSteinWeight_apply, tsum_eq_sum (s := subgraphAllEdgeCoords φ) fun k hk ↦ by
    rw [rademacherGrad_subgraphWalshNormalized_eq φ hp0 hp1 G₀ c_norm hc_eq k x,
      Finset.sum_eq_zero fun f _ ↦ ite_eq_right fun h ↦
        hk (edgeCoords_subset_subgraphAllEdgeCoords φ G₀ f h), mul_zero, zero_mul]]
  have hterm (k : ℕ) (_ : k ∈ subgraphAllEdgeCoords φ) :
      rademacherGrad p_seq k (subgraphWalshNormalized φ p G₀) x *
          (-rademacherGrad p_seq k (rademacherPseudoInvOU p_seq
            (subgraphWalshNormalized φ p G₀)) x) =
        c_norm ^ 2 * ((p : ℝ) * (1 - (p : ℝ))) * ∑ f : W ↪ V, ∑ g : W ↪ V,
          if k ∈ edgeCoords φ G₀ f ∩ edgeCoords φ G₀ g then
            subgraphPairTerm φ p G₀ f g k x else 0 := by
    rw [hkx k, rademacherGrad_subgraphWalshNormalized_eq φ hp0 hp1 G₀ c_norm hc_eq k x,
      rademacherGrad_subgraphWalshH_eq φ hp0 hp1 G₀ c_norm k x]
    let S₁ := ∑ f : W ↪ V, if k ∈ edgeCoords φ G₀ f then
      rademacherZeroOneProd p_seq ((edgeCoords φ G₀ f).erase k) x else 0
    let S₂ := ∑ g : W ↪ V, if k ∈ edgeCoords φ G₀ g then
      rademacherWalshBetaTerm (p : ℝ) ((edgeCoords φ G₀ g).erase k) x else 0
    have hsq := Real.mul_self_sqrt (mul_pos hp0 (sub_pos.mpr hp1)).le
    have hps : S₁ * S₂ = ∑ f : W ↪ V, ∑ g : W ↪ V,
        if k ∈ edgeCoords φ G₀ f ∩ edgeCoords φ G₀ g then
          subgraphPairTerm φ p G₀ f g k x else 0 := by
      dsimp only [S₁, S₂]; rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases hf : k ∈ edgeCoords φ G₀ f <;> by_cases hg : k ∈ edgeCoords φ G₀ g
      · have hfg : k ∈ edgeCoords φ G₀ f ∩ edgeCoords φ G₀ g := Finset.mem_inter.mpr ⟨hf, hg⟩
        rw [ite_eq_left hf, ite_eq_left hg, ite_eq_left hfg]; rfl
      · have hfg : k ∉ edgeCoords φ G₀ f ∩ edgeCoords φ G₀ g :=
          fun h ↦ hg (Finset.mem_inter.mp h).2
        rw [ite_eq_right hg, mul_zero, ite_eq_right hfg]
      · have hfg : k ∉ edgeCoords φ G₀ f ∩ edgeCoords φ G₀ g :=
          fun h ↦ hf (Finset.mem_inter.mp h).1
        rw [ite_eq_right hf, zero_mul, ite_eq_right hfg]
      · have hfg : k ∉ edgeCoords φ G₀ f ∩ edgeCoords φ G₀ g :=
          fun h ↦ hf (Finset.mem_inter.mp h).1
        rw [ite_eq_right hf, zero_mul, ite_eq_right hfg]
    calc (c_norm * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * S₁) *
          (-(-c_norm * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * S₂))
        = c_norm ^ 2 * (Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) *
            Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))) * (S₁ * S₂) := by ring
      _ = c_norm ^ 2 * ((p : ℝ) * (1 - (p : ℝ))) * _ := by rw [hsq, hps]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (Finset.inter_subset_left.trans
      (edgeCoords_subset_subgraphAllEdgeCoords φ G₀ f))]
  rfl

private lemma card_erase_union_erase_le {V W : Type*} [Finite W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (G₀ : SimpleGraph W) (f g : W ↪ V) (k : ℕ) :
    ((edgeCoords φ G₀ f).erase k ∪ (edgeCoords φ G₀ g).erase k).card ≤ 2 * G₀.edgeSet.ncard :=
  (Finset.card_union_le _ _).trans (by
    have ha := (Finset.card_erase_le (s := edgeCoords φ G₀ f) (a := k)).trans_eq
      (card_edgeCoords φ G₀ f)
    have hb := (Finset.card_erase_le (s := edgeCoords φ G₀ g) (a := k)).trans_eq
      (card_edgeCoords φ G₀ g)
    omega)

private lemma nat_pow_mul_two_mul_pow_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {e₀ u s : ℕ} (hu : u ≤ 4 * e₀) (hs : s ≤ u + 2) :
    p ^ 2 * (2 * p) ^ u ≤ (2 : ℝ) ^ (4 * e₀) * p ^ s := by
  calc p ^ 2 * (2 * p) ^ u = (2 : ℝ) ^ u * p ^ (u + 2) := by rw [mul_pow, pow_add]; ring
    _ ≤ (2 : ℝ) ^ (4 * e₀) * p ^ s :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hu)
          (pow_le_pow_of_le_one hp0.le hp1.le hs) (by positivity) (by positivity)

private lemma subgraphPairTerm_cov_mul_sq_le {V W : Type*} [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (f₁ g₁ f₂ g₂ : W ↪ V) (k₁ k₂ : ℕ) :
    |cov[subgraphPairTerm φ p G₀ f₁ g₁ k₁, subgraphPairTerm φ p G₀ f₂ g₂ k₂;
          rademacherSeqLaw (fun _ ↦ (p : ℝ))]| * (p : ℝ) ^ 2 ≤
      (2 : ℝ) ^ (4 * G₀.edgeSet.ncard) *
        (p : ℝ) ^ (Finset.univ.biUnion fun i : Fin 4 ↦
          edgeCoords φ G₀ (![f₁, g₁, f₂, g₂] i)).card := by
  let μ := rademacherSeqLaw (fun _ ↦ (p : ℝ))
  have hpIcc : ∀ _ : ℕ, (p : ℝ) ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0.le, hp1.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have hall := ae_all_iff.mpr fun j ↦ ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc j
  let e₀ := G₀.edgeSet.ncard
  let U₁ := (edgeCoords φ G₀ f₁).erase k₁ ∪ (edgeCoords φ G₀ g₁).erase k₁
  let U₂ := (edgeCoords φ G₀ f₂).erase k₂ ∪ (edgeCoords φ G₀ g₂).erase k₂
  let A := subgraphPairTerm φ p G₀ f₁ g₁ k₁
  let B := subgraphPairTerm φ p G₀ f₂ g₂ k₂
  have hA_mem := memLp_subgraphPairTerm φ hp0 hp1 G₀ f₁ g₁ k₁
  have hB_mem := memLp_subgraphPairTerm φ hp0 hp1 G₀ f₂ g₂ k₂
  have hA_pt : ∀ᵐ x ∂μ, 0 ≤ A x ∧ A x ≤ rademacherPlusIndProd (p : ℝ) U₁ x :=
    hall.mono fun x hx ↦
      subgraphPairTerm_nonneg_and_le_plusIndProd φ hp0 hp1 G₀ f₁ g₁ k₁ fun j _ ↦ hx j
  have hB_pt : ∀ᵐ x ∂μ, 0 ≤ B x ∧ B x ≤ rademacherPlusIndProd (p : ℝ) U₂ x :=
    hall.mono fun x hx ↦
      subgraphPairTerm_nonneg_and_le_plusIndProd φ hp0 hp1 G₀ f₂ g₂ k₂ fun j _ ↦ hx j
  have hA_0 : 0 ≤ ∫ x, A x ∂μ := integral_nonneg_of_ae (hA_pt.mono fun _ h ↦ h.1)
  have hB_0 : 0 ≤ ∫ x, B x ∂μ := integral_nonneg_of_ae (hB_pt.mono fun _ h ↦ h.1)
  have hAB_0 : 0 ≤ ∫ x, (A * B) x ∂μ := integral_nonneg_of_ae <| by
    filter_upwards [hA_pt, hB_pt] with x h1 h2; exact mul_nonneg h1.1 h2.1
  have hA_le : ∫ x, A x ∂μ ≤ (2 * (p : ℝ)) ^ U₁.card :=
    (integral_mono_ae (hA_mem.integrable one_le_two)
      (integrable_rademacherPlusIndProd hp0.le hp1.le U₁) (hA_pt.mono fun _ h ↦ h.2)).trans
      (integral_rademacherPlusIndProd_le hp0.le hp1.le U₁)
  have hB_le : ∫ x, B x ∂μ ≤ (2 * (p : ℝ)) ^ U₂.card :=
    (integral_mono_ae (hB_mem.integrable one_le_two)
      (integrable_rademacherPlusIndProd hp0.le hp1.le U₂) (hB_pt.mono fun _ h ↦ h.2)).trans
      (integral_rademacherPlusIndProd_le hp0.le hp1.le U₂)
  have hAB_le : ∫ x, (A * B) x ∂μ ≤ (2 * (p : ℝ)) ^ (U₁ ∪ U₂).card :=
    integral_mul_le_two_mul_pow_of_le_plusIndProd hp0 hp1 hA_mem hB_mem hA_pt hB_pt
  have hcov_abs : |cov[A, B; μ]| ≤
      max ((2 * (p : ℝ)) ^ (U₁ ∪ U₂).card) ((2 * (p : ℝ)) ^ (U₁.card + U₂.card)) := by
    rw [ProbabilityTheory.covariance_eq_sub hA_mem hB_mem, abs_le]
    have hmul_le : (∫ x, A x ∂μ) * (∫ x, B x ∂μ) ≤ (2 * (p : ℝ)) ^ (U₁.card + U₂.card) := by
      rw [pow_add]; exact mul_le_mul hA_le hB_le hB_0 (by positivity)
    exact ⟨by linarith [hmul_le.trans (le_max_right ((2 * (p : ℝ)) ^ (U₁ ∪ U₂).card) _), hAB_0],
      (sub_le_self _ (mul_nonneg hA_0 hB_0)).trans (hAB_le.trans (le_max_left _ _))⟩
  have hU1 : U₁.card ≤ 2 * e₀ := card_erase_union_erase_le φ G₀ f₁ g₁ k₁
  have hU2 : U₂.card ≤ 2 * e₀ := card_erase_union_erase_le φ G₀ f₂ g₂ k₂
  have hunion_sub : (Finset.univ.biUnion fun i : Fin 4 ↦ edgeCoords φ G₀ (![f₁, g₁, f₂, g₂] i)) ⊆
      (U₁ ∪ U₂) ∪ {k₁, k₂} := by
    intro k hk; rw [Finset.mem_biUnion] at hk; obtain ⟨i, _, hki⟩ := hk
    fin_cases i
    · by_cases hkk : k = k₁
      · exact Finset.mem_union_right _ (by simp [hkk])
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hkk, hki⟩)))
    · by_cases hkk : k = k₁
      · exact Finset.mem_union_right _ (by simp [hkk])
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hkk, hki⟩)))
    · by_cases hkk : k = k₂
      · exact Finset.mem_union_right _ (by simp [hkk])
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hkk, hki⟩)))
    · by_cases hkk : k = k₂
      · exact Finset.mem_union_right _ (by simp [hkk])
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hkk, hki⟩)))
  have hbi_le : (Finset.univ.biUnion fun i : Fin 4 ↦
      edgeCoords φ G₀ (![f₁, g₁, f₂, g₂] i)).card ≤ (U₁ ∪ U₂).card + 2 :=
    (Finset.card_le_card hunion_sub).trans
      ((Finset.card_union_le _ _).trans (by have := Finset.card_le_two (a := k₁) (b := k₂); omega))
  refine (mul_le_mul_of_nonneg_right hcov_abs (sq_nonneg _)).trans ?_
  rw [mul_comm _ ((p : ℝ) ^ 2), mul_max_of_nonneg _ _ (sq_nonneg _)]
  have hcu : (U₁ ∪ U₂).card ≤ 4 * e₀ := (Finset.card_union_le U₁ U₂).trans (by omega)
  have hc12 : U₁.card + U₂.card ≤ 4 * e₀ := by omega
  have hbi12 : (Finset.univ.biUnion fun i : Fin 4 ↦
      edgeCoords φ G₀ (![f₁, g₁, f₂, g₂] i)).card ≤ U₁.card + U₂.card + 2 :=
    hbi_le.trans (by have := Finset.card_union_le U₁ U₂; omega)
  exact max_le (nat_pow_mul_two_mul_pow_le hp0 hp1 hcu hbi_le)
    (nat_pow_mul_two_mul_pow_le hp0 hp1 hc12 hbi12)

private lemma subgraphZPair_cov_mul_sq_le {V W : Type*} [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (f₁ g₁ f₂ g₂ : W ↪ V) :
    cov[subgraphZPair φ p G₀ f₁ g₁, subgraphZPair φ p G₀ f₂ g₂;
          rademacherSeqLaw (fun _ ↦ (p : ℝ))] * (p : ℝ) ^ 2 ≤
      if IsConnectedQuadruple φ G₀ ![f₁, g₁, f₂, g₂] then
        (G₀.edgeSet.ncard : ℝ) ^ 2 * (2 : ℝ) ^ (4 * G₀.edgeSet.ncard) *
          (p : ℝ) ^ (Finset.univ.biUnion fun i : Fin 4 ↦
            edgeCoords φ G₀ (![f₁, g₁, f₂, g₂] i)).card
      else 0 := by
  classical
  let μ := rademacherSeqLaw (fun _ ↦ (p : ℝ))
  have hpIcc : ∀ _ : ℕ, (p : ℝ) ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0.le, hp1.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  let e₀ := G₀.edgeSet.ncard
  by_cases hd1 : Disjoint (edgeCoords φ G₀ f₁) (edgeCoords φ G₀ g₁)
  · have hz : subgraphZPair φ p G₀ f₁ g₁ = 0 := funext fun x ↦ by
      dsimp only [subgraphZPair]
      exact Finset.sum_eq_zero fun k hk ↦
        (Finset.disjoint_left.mp hd1 (Finset.mem_inter.mp hk).1
          (Finset.mem_inter.mp hk).2).elim
    rw [hz, covariance_zero_left, zero_mul]; split_ifs <;> positivity
  · by_cases hd2 : Disjoint (edgeCoords φ G₀ f₂) (edgeCoords φ G₀ g₂)
    · have hz : subgraphZPair φ p G₀ f₂ g₂ = 0 := funext fun x ↦ by
        dsimp only [subgraphZPair]
        exact Finset.sum_eq_zero fun k hk ↦
          (Finset.disjoint_left.mp hd2 (Finset.mem_inter.mp hk).1
            (Finset.mem_inter.mp hk).2).elim
      rw [hz, covariance_zero_right, zero_mul]; split_ifs <;> positivity
    · by_cases hd12 : Disjoint (edgeCoords φ G₀ f₁ ∪ edgeCoords φ G₀ g₁)
          (edgeCoords φ G₀ f₂ ∪ edgeCoords φ G₀ g₂)
      · have hcov0 : cov[subgraphZPair φ p G₀ f₁ g₁, subgraphZPair φ p G₀ f₂ g₂; μ] = 0 := by
          rw [ProbabilityTheory.covariance_eq_sub (memLp_subgraphZPair φ hp0 hp1 G₀ f₁ g₁)
            (memLp_subgraphZPair φ hp0 hp1 G₀ f₂ g₂)]
          change (∫ x, subgraphZPair φ p G₀ f₁ g₁ x * subgraphZPair φ p G₀ f₂ g₂ x ∂μ) -
              (∫ x, subgraphZPair φ p G₀ f₁ g₁ x ∂μ) * (∫ x, subgraphZPair φ p G₀ f₂ g₂ x ∂μ) = 0
          rw [integral_mul_eq_mul_integral_of_disjoint_dependsOn hpIcc hd12
            (measurable_subgraphZPair φ p G₀ f₁ g₁) (measurable_subgraphZPair φ p G₀ f₂ g₂)
            (fun x y hxy ↦ Finset.sum_congr rfl fun k _ ↦
              subgraphPairTerm_dependsOn φ p G₀ f₁ g₁ k hxy)
            (fun x y hxy ↦ Finset.sum_congr rfl fun k _ ↦
              subgraphPairTerm_dependsOn φ p G₀ f₂ g₂ k hxy),
            sub_self]
        rw [hcov0, zero_mul]; split_ifs <;> positivity
      · have hconn := isConnectedQuadruple_of_pair_bridge φ G₀ hd1 hd2 hd12
        simp only [hconn, ↓reduceIte]
        have hlin : cov[subgraphZPair φ p G₀ f₁ g₁, subgraphZPair φ p G₀ f₂ g₂; μ] =
            ∑ k₁ ∈ edgeCoords φ G₀ f₁ ∩ edgeCoords φ G₀ g₁,
              ∑ k₂ ∈ edgeCoords φ G₀ f₂ ∩ edgeCoords φ G₀ g₂,
                cov[subgraphPairTerm φ p G₀ f₁ g₁ k₁, subgraphPairTerm φ p G₀ f₂ g₂ k₂; μ] := by
          change cov[fun x ↦ ∑ k₁ ∈ edgeCoords φ G₀ f₁ ∩ edgeCoords φ G₀ g₁,
              subgraphPairTerm φ p G₀ f₁ g₁ k₁ x,
            fun x ↦ ∑ k₂ ∈ edgeCoords φ G₀ f₂ ∩ edgeCoords φ G₀ g₂,
              subgraphPairTerm φ p G₀ f₂ g₂ k₂ x; μ] = _
          rw [covariance_finset_sum_left _ _ _
            (fun k₁ _ ↦ memLp_subgraphPairTerm φ hp0 hp1 G₀ f₁ g₁ k₁)
            (MeasureTheory.memLp_finsetSum _ fun k₂ _ ↦
              memLp_subgraphPairTerm φ hp0 hp1 G₀ f₂ g₂ k₂)]
          exact Finset.sum_congr rfl fun k₁ _ ↦ covariance_finset_sum_right _ _ _
            (memLp_subgraphPairTerm φ hp0 hp1 G₀ f₁ g₁ k₁) fun k₂ _ ↦
              memLp_subgraphPairTerm φ hp0 hp1 G₀ f₂ g₂ k₂
        calc cov[subgraphZPair φ p G₀ f₁ g₁, subgraphZPair φ p G₀ f₂ g₂; μ] * (p : ℝ) ^ 2
            ≤ ∑ k₁ ∈ edgeCoords φ G₀ f₁ ∩ edgeCoords φ G₀ g₁,
                ∑ k₂ ∈ edgeCoords φ G₀ f₂ ∩ edgeCoords φ G₀ g₂,
                  |cov[subgraphPairTerm φ p G₀ f₁ g₁ k₁,
                    subgraphPairTerm φ p G₀ f₂ g₂ k₂; μ]| * (p : ℝ) ^ 2 := by
              rw [hlin, Finset.sum_mul]
              exact Finset.sum_le_sum fun k₁ _ ↦ by
                rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k₂ _ ↦
                  mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
          _ ≤ ∑ _ ∈ edgeCoords φ G₀ f₁ ∩ edgeCoords φ G₀ g₁,
                ∑ _ ∈ edgeCoords φ G₀ f₂ ∩ edgeCoords φ G₀ g₂,
                  (2 : ℝ) ^ (4 * e₀) * (p : ℝ) ^ (Finset.univ.biUnion fun i : Fin 4 ↦
                    edgeCoords φ G₀ (![f₁, g₁, f₂, g₂] i)).card :=
              Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦
                subgraphPairTerm_cov_mul_sq_le φ hp0 hp1 G₀ f₁ g₁ f₂ g₂ k₁ k₂
          _ ≤ (e₀ : ℝ) ^ 2 * (2 : ℝ) ^ (4 * e₀) * (p : ℝ) ^ (Finset.univ.biUnion fun i : Fin 4 ↦
                edgeCoords φ G₀ (![f₁, g₁, f₂, g₂] i)).card := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              have hc1 : ((edgeCoords φ G₀ f₁ ∩ edgeCoords φ G₀ g₁).card : ℝ) ≤ e₀ := by
                exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans_eq
                  (card_edgeCoords φ G₀ f₁)
              have hc2 : ((edgeCoords φ G₀ f₂ ∩ edgeCoords φ G₀ g₂).card : ℝ) ≤ e₀ := by
                exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans_eq
                  (card_edgeCoords φ G₀ f₂)
              calc ((edgeCoords φ G₀ f₁ ∩ edgeCoords φ G₀ g₁).card : ℝ) *
                    (((edgeCoords φ G₀ f₂ ∩ edgeCoords φ G₀ g₂).card : ℝ) * _)
                  ≤ (e₀ : ℝ) * ((e₀ : ℝ) * _) := by gcongr
                _ = _ := by ring

private lemma var_sum_subgraphZPair_le {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G₀ : SimpleGraph W) (Q : ℝ)
    (hquad_le : (∑ q : Fin 4 → (W ↪ V), if IsConnectedQuadruple φ G₀ q then
        (p : ℝ) ^ (Finset.univ.biUnion fun i ↦ edgeCoords φ G₀ (q i)).card else 0) ≤ Q) :
    (p : ℝ) ^ 2 * Var[fun x ↦ ∑ fg : (W ↪ V) × (W ↪ V), subgraphZPair φ p G₀ fg.1 fg.2 x;
        rademacherSeqLaw (fun _ ↦ (p : ℝ))] ≤
      (G₀.edgeSet.ncard : ℝ) ^ 2 * (2 : ℝ) ^ (4 * G₀.edgeSet.ncard) * Q := by
  classical
  let μ := rademacherSeqLaw (fun _ ↦ (p : ℝ))
  have _ := isProbabilityMeasure_rademacherSeqMeasure fun _ ↦ ⟨hp0.le, hp1.le⟩
  let e₀ := G₀.edgeSet.ncard
  have hvar_sum : Var[fun x ↦ ∑ fg : (W ↪ V) × (W ↪ V), subgraphZPair φ p G₀ fg.1 fg.2 x; μ] =
      ∑ fg₁ : (W ↪ V) × (W ↪ V), ∑ fg₂ : (W ↪ V) × (W ↪ V),
        cov[subgraphZPair φ p G₀ fg₁.1 fg₁.2, subgraphZPair φ p G₀ fg₂.1 fg₂.2; μ] :=
    ProbabilityTheory.variance_fun_sum fun fg ↦ memLp_subgraphZPair φ hp0 hp1 G₀ fg.1 fg.2
  have h1 : (p : ℝ) ^ 2 *
        Var[fun x ↦ ∑ fg : (W ↪ V) × (W ↪ V), subgraphZPair φ p G₀ fg.1 fg.2 x; μ] =
      ∑ fg₁ : (W ↪ V) × (W ↪ V), ∑ fg₂ : (W ↪ V) × (W ↪ V),
        cov[subgraphZPair φ p G₀ fg₁.1 fg₁.2, subgraphZPair φ p G₀ fg₂.1 fg₂.2; μ] *
          (p : ℝ) ^ 2 := by
    rw [hvar_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : ∑ fg₁ : (W ↪ V) × (W ↪ V), ∑ fg₂ : (W ↪ V) × (W ↪ V),
        cov[subgraphZPair φ p G₀ fg₁.1 fg₁.2, subgraphZPair φ p G₀ fg₂.1 fg₂.2; μ] *
          (p : ℝ) ^ 2 ≤
      ((e₀ : ℝ) ^ 2 * (2 : ℝ) ^ (4 * e₀)) *
        ∑ q : Fin 4 → (W ↪ V), if IsConnectedQuadruple φ G₀ q then
          (p : ℝ) ^ (Finset.univ.biUnion fun i ↦ edgeCoords φ G₀ (q i)).card else 0 := by
    rw [← sum_pair_pair_eq_fin_four (fun q : Fin 4 → (W ↪ V) ↦
        if IsConnectedQuadruple φ G₀ q then
          (p : ℝ) ^ (Finset.univ.biUnion fun i ↦ edgeCoords φ G₀ (q i)).card else 0),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun fg₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun fg₂ _ ↦
      (subgraphZPair_cov_mul_sq_le φ hp0 hp1 G₀ fg₁.1 fg₁.2 fg₂.1 fg₂.2).trans_eq
        (by split_ifs <;> ring)
  rw [h1]
  exact h2.trans (mul_le_mul_of_nonneg_left hquad_le (by positivity))

end SteinWeightHelpers

/-- Connected-quadruple `L²` bound on `1 - rademacherSteinWeight` for
`subgraphWalshNormalized`. -/
theorem subgraphSteinWeight_sub_l2_le {V W : Type*} [Fintype V] [Fintype W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥)
    (hcard : Fintype.card W ≤ Fintype.card V) (c_norm Q : ℝ)
    (hc_eq : c_norm = ((Nat.card (G₀ ≃g G₀) : ℝ) *
      Real.sqrt (Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)]))⁻¹)
    (hquad_le : (∑ q : Fin 4 → (W ↪ V), if IsConnectedQuadruple φ G₀ q then
        (p : ℝ) ^ (Finset.univ.biUnion fun i ↦ edgeCoords φ G₀ (q i)).card else 0) ≤ Q) :
    let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
    MemLp (fun x ↦ 1 - rademacherSteinWeight p_seq (subgraphWalshNormalized φ p G₀) x) 2
        (rademacherSeqLaw p_seq) ∧
      ∫ x, (1 - rademacherSteinWeight p_seq (subgraphWalshNormalized φ p G₀) x) ^ 2
          ∂(rademacherSeqLaw p_seq) ≤
        c_norm ^ 4 * (1 - (p : ℝ)) ^ 2 * (G₀.edgeSet.ncard : ℝ) ^ 2 *
          (2 : ℝ) ^ (4 * G₀.edgeSet.ncard) * Q := by
  classical
  dsimp only
  let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
  let μ := rademacherSeqLaw p_seq
  have _ := isProbabilityMeasure_rademacherSeqMeasure fun _ ↦ ⟨hp0.le, hp1.le⟩
  have hp : ∀ _ : ℕ, (p : ℝ) ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  let e₀ := G₀.edgeSet.ncard
  let W_rhs : (ℕ → ℝ) → ℝ := fun x ↦ c_norm ^ 2 * ((p : ℝ) * (1 - (p : ℝ))) *
    ∑ fg : (W ↪ V) × (W ↪ V), subgraphZPair φ p G₀ fg.1 fg.2 x
  have hW_ae : rademacherSteinWeight p_seq (subgraphWalshNormalized φ p G₀) =ᵐ[μ] W_rhs := by
    filter_upwards [rademacherSteinWeight_subgraphWalshNormalized_ae_eq φ hp0 hp1 G₀ c_norm hc_eq]
      with x hx
    rw [hx]; dsimp only [W_rhs]; congr 1; exact (Fintype.sum_prod_type' _).symm
  have hZ_mem : MemLp (fun x ↦ ∑ fg : (W ↪ V) × (W ↪ V), subgraphZPair φ p G₀ fg.1 fg.2 x) 2 μ :=
    MeasureTheory.memLp_finsetSum (f := fun fg : (W ↪ V) × (W ↪ V) ↦ subgraphZPair φ p G₀ fg.1 fg.2)
      Finset.univ fun fg _ ↦ memLp_subgraphZPair φ hp0 hp1 G₀ fg.1 fg.2
  have hW_mem : MemLp W_rhs 2 μ :=
    hZ_mem.const_mul (c_norm ^ 2 * ((p : ℝ) * (1 - (p : ℝ))))
  refine ⟨(memLp_const (1 : ℝ)).sub (hW_mem.ae_eq hW_ae.symm), ?_⟩
  have hW_mean : ∫ x, rademacherSteinWeight p_seq (subgraphWalshNormalized φ p G₀) x ∂μ = 1 := by
    rw [integral_rademacherSteinWeight_of_integral_eq_zero hp
      (inRademacherSobolev_subgraphWalshNormalized φ hp0 hp1 G₀)
      (integral_subgraphWalshNormalized_eq_zero φ hp0 hp1 G₀),
      variance_subgraphWalshNormalized_eq_one φ hp0 hp1 hG₀ hcard]
  have h1W_eq : ∫ x, (1 - rademacherSteinWeight p_seq (subgraphWalshNormalized φ p G₀) x) ^ 2 ∂μ =
      Var[W_rhs; μ] := by
    rw [← variance_congr hW_ae, variance_eq_integral (hW_mem.ae_eq hW_ae.symm).aemeasurable,
      hW_mean]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hvar_W : Var[W_rhs; μ] = (c_norm ^ 2 * ((p : ℝ) * (1 - (p : ℝ)))) ^ 2 *
      Var[fun x ↦ ∑ fg : (W ↪ V) × (W ↪ V), subgraphZPair φ p G₀ fg.1 fg.2 x; μ] :=
    variance_const_mul (c_norm ^ 2 * ((p : ℝ) * (1 - (p : ℝ))))
      (fun x ↦ ∑ fg : (W ↪ V) × (W ↪ V), subgraphZPair φ p G₀ fg.1 fg.2 x) μ
  have hvar_le := var_sum_subgraphZPair_le φ hp0 hp1 G₀ Q hquad_le
  rw [h1W_eq, hvar_W]
  calc (c_norm ^ 2 * ((p : ℝ) * (1 - (p : ℝ)))) ^ 2 *
        Var[fun x ↦ ∑ fg : (W ↪ V) × (W ↪ V), subgraphZPair φ p G₀ fg.1 fg.2 x; μ]
      = (c_norm ^ 4 * (1 - (p : ℝ)) ^ 2) * ((p : ℝ) ^ 2 *
          Var[fun x ↦ ∑ fg : (W ↪ V) × (W ↪ V), subgraphZPair φ p G₀ fg.1 fg.2 x; μ]) := by
          ring
    _ ≤ (c_norm ^ 4 * (1 - (p : ℝ)) ^ 2) * ((e₀ : ℝ) ^ 2 * (2 : ℝ) ^ (4 * e₀) * Q) :=
        mul_le_mul_of_nonneg_left hvar_le (by positivity)
    _ = c_norm ^ 4 * (1 - (p : ℝ)) ^ 2 * (e₀ : ℝ) ^ 2 * (2 : ℝ) ^ (4 * e₀) * Q := by ring

end PaperLib.SimpleGraph

end
