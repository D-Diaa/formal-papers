module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SubgraphWalshModel

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Uniform Even-Moment Bounds for Standardized Subgraph Counts

Ruciński's uniform even-moment bound for the Rademacher Walsh-model standardization
`PaperLib.SimpleGraph.subgraphWalshNormalized` of non-induced subgraph counts `G.copyCount G₀`
in the binomial random graph `G(V, p)` whenever `(1 - p) * Ψ(G₀, n, p)` is bounded away from `0`.

## Main results

* `PaperLib.SimpleGraph.exists_integral_subgraphWalshNormalized_pow_even_le`: for every nonempty
  finite graph `G₀`, integer `k`, and threshold `c₀ > 0`, there is a constant `M > 0` (depending
  only on `G₀`, `k`, `c₀`) such that `∫ x, (subgraphWalshNormalized φ p G₀ x) ^ (2 * k) ≤ M`
  whenever `|W| ≤ |V|`, `p ∈ (0, 1)`, and `c₀ ≤ (1 - p) * Ψ(G₀, |V|, p)`.

## References

* A. Ruciński (1988), "When are small subgraphs of a random graph normally distributed?",
  *Probab. Theory Related Fields* 78, 1–10, doi:10.1007/BF00718031.
-/

public section

noncomputable section

universe u v

open Finset Function MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal ProbabilityTheory

namespace PaperLib.SimpleGraph

open PaperLib.Probability

/-! ### 1. Elementary inequalities and Rademacher component-product bounds -/

private lemma one_sub_pow_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    1 - p ^ d ≤ (d : ℝ) * (1 - p) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have _h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have h2 : 0 ≤ 1 - p ^ d := sub_nonneg.mpr (pow_le_one₀ hp0 hp1)
    push_cast
    calc 1 - p ^ (d + 1) = (1 - p) + p * (1 - p ^ d) := by rw [pow_succ']; ring
      _ ≤ (1 - p) + 1 * ((d : ℝ) * (1 - p)) := by gcongr
      _ = ((d : ℝ) + 1) * (1 - p) := by ring

private lemma exists_min_subgraph_weight_local {W : Type v} [Finite W]
    {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥) (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) :
    let S := {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard}
    let f : G₀.Subgraph → ℝ := fun H ↦ (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard
    ∃ H₀ ∈ S, sInf (f '' S) = f H₀ ∧ 0 < sInf (f '' S) ∧ ∀ H ∈ S, sInf (f '' S) ≤ f H := by
  intro S f
  have hne : S.Nonempty := ⟨⊤, by
    change 1 ≤ (⊤ : G₀.Subgraph).edgeSet.ncard; rw [Subgraph.edgeSet_top]
    exact (Set.ncard_pos (Set.toFinite _)).mpr (SimpleGraph.edgeSet_nonempty.mpr hG₀)⟩
  have hfin : S.Finite := Set.toFinite S
  obtain ⟨H₀, hH₀_mem, hH₀_min⟩ := Finset.exists_min_image hfin.toFinset f
    (let ⟨H, hH⟩ := hne; ⟨H, hfin.mem_toFinset.mpr hH⟩)
  have hH₀ : H₀ ∈ S := hfin.mem_toFinset.mp hH₀_mem
  have hle : ∀ H ∈ S, f H₀ ≤ f H := fun H hH ↦ hH₀_min H (hfin.mem_toFinset.mpr hH)
  have hsInf : sInf (f '' S) = f H₀ :=
    le_antisymm (csInf_le (hfin.image f).bddBelow (Set.mem_image_of_mem f hH₀))
      (le_csInf (hne.image f) (by rintro y ⟨H, hH, rfl⟩; exact hle H hH))
  have hpos : 0 < sInf (f '' S) := by
    rw [hsInf]; have _hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
  exact ⟨H₀, hH₀, hsInf, hpos, fun H hH ↦ hsInf ▸ hle H hH⟩

private lemma measurable_rademacherCenteredZeroOneProd (p : ℝ) (T : Finset ℕ) :
    Measurable (rademacherCenteredZeroOneProd p T) := by
  have heq : rademacherCenteredZeroOneProd p T =
      fun x ↦ rademacherZeroOneProd (fun _ ↦ p) T x - p ^ T.card :=
    funext (rademacherCenteredZeroOneProd_eq_sub p T)
  rw [heq]
  exact (measurable_rademacherZeroOneProd (fun _ ↦ p) T).sub measurable_const

private lemma rademacherCenteredZeroOneProd_dependsOn (p : ℝ) (T : Finset ℕ) {x y : ℕ → ℝ}
    (hxy : ∀ j ∈ T, x j = y j) :
    rademacherCenteredZeroOneProd p T x = rademacherCenteredZeroOneProd p T y := by
  rw [rademacherCenteredZeroOneProd_eq_sub, rademacherCenteredZeroOneProd_eq_sub]
  congr 1
  simp only [rademacherZeroOneProd_apply]
  exact Finset.prod_congr rfl fun j hj ↦ by
    simp [radZeroOne_apply, radCentered_apply, rademacherStdCoord_apply, hxy j hj]

private lemma abs_rademacherCenteredZeroOneProd_le_one_of {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (T : Finset ℕ) {x : ℕ → ℝ} (hx : ∀ j ∈ T, x j = 1 ∨ x j = -1) :
    |rademacherCenteredZeroOneProd p T x| ≤ 1 := by
  have hp : ∀ _ : ℕ, p ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  rw [rademacherCenteredZeroOneProd_eq_sub, rademacherZeroOneProd_eq_prodInd hp T hx]
  have h0 : 0 ≤ rademacherProdInd T x := rademacherProdInd_nonneg T x
  have h1 : rademacherProdInd T x ≤ 1 := rademacherProdInd_le_one T x
  have hp0' : 0 ≤ p ^ T.card := pow_nonneg hp0.le _
  have hp1' : p ^ T.card ≤ 1 := pow_le_one₀ hp0.le hp1.le
  rw [abs_le]; constructor <;> linarith

private lemma prod_rademacherZeroOneProd_eq_biUnion {ι : Type*}
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (T : Finset ι) (E : ι → Finset ℕ) {x : ℕ → ℝ}
    (hx : ∀ j, x j = 1 ∨ x j = -1) :
    ∏ i ∈ T, rademacherZeroOneProd (fun _ ↦ p) (E i) x =
      rademacherZeroOneProd (fun _ ↦ p) (T.biUnion E) x := by
  classical
  have hp : ∀ _ : ℕ, p ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  induction T using Finset.induction_on with
  | empty =>
    simp [rademacherZeroOneProd_apply]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.biUnion_insert,
      rademacherZeroOneProd_eq_prodInd hp (E a) fun k _ ↦ hx k,
      rademacherZeroOneProd_eq_prodInd hp (s.biUnion E) fun k _ ↦ hx k,
      rademacherZeroOneProd_eq_prodInd hp (E a ∪ s.biUnion E) fun k _ ↦ hx k,
      rademacherProdInd_mul]

private lemma integral_finset_prod_of_pairwise_disjoint_dependsOn {ι : Type*}
    {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (s : Finset ι) (S : ι → Finset ℕ)
    (F : ι → (ℕ → ℝ) → ℝ)
    (hdisj : (s : Set ι).PairwiseDisjoint S)
    (hmeas : ∀ c ∈ s, Measurable (F c))
    (hdep : ∀ c ∈ s, ∀ x y, (∀ k ∈ S c, x k = y k) → F c x = F c y) :
    ∫ x, (∏ c ∈ s, F c x) ∂(rademacherSeqLaw p) =
      ∏ c ∈ s, ∫ x, F c x ∂(rademacherSeqLaw p) := by
  classical
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a t ha ih =>
    have hdisj_t : (t : Set ι).PairwiseDisjoint S :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t))
    have hdisj_at : Disjoint (S a) (t.biUnion S) := by
      rw [Finset.disjoint_right]
      intro k hk hka
      obtain ⟨b, hb, hkb⟩ := Finset.mem_biUnion.mp hk
      exact Finset.disjoint_left.mp
        (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))) hka hkb
    have hmeas_a : Measurable (F a) := hmeas a (Finset.mem_insert_self a t)
    have hmeas_t : Measurable (fun x ↦ ∏ c ∈ t, F c x) :=
      Finset.measurable_prod t fun c hc ↦ hmeas c (Finset.mem_insert_of_mem hc)
    have hdep_a : ∀ x y, (∀ k ∈ S a, x k = y k) → F a x = F a y :=
      hdep a (Finset.mem_insert_self a t)
    have hdep_t : ∀ x y, (∀ k ∈ t.biUnion S, x k = y k) →
        (∏ c ∈ t, F c x) = ∏ c ∈ t, F c y := fun x y hxy ↦
      Finset.prod_congr rfl fun c hc ↦
        hdep c (Finset.mem_insert_of_mem hc) x y fun k hk ↦
          hxy k (Finset.mem_biUnion.mpr ⟨c, hc, hk⟩)
    simp_rw [Finset.prod_insert ha]
    rw [integral_mul_eq_mul_integral_of_disjoint_dependsOn hp hdisj_at hmeas_a hmeas_t
      hdep_a hdep_t, ih hdisj_t (fun c hc ↦ hmeas c (Finset.mem_insert_of_mem hc))
      (fun c hc ↦ hdep c (Finset.mem_insert_of_mem hc))]

private lemma integrable_prod_rademacherCenteredZeroOneProd {ι : Type*}
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S : Finset ι) (E : ι → Finset ℕ) :
    Integrable (fun x ↦ ∏ i ∈ S, rademacherCenteredZeroOneProd p (E i) x)
      (rademacherSeqLaw (fun _ ↦ p)) := by
  have hpIcc : ∀ _ : ℕ, p ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0.le, hp1.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have hmeas : Measurable (fun x ↦ ∏ i ∈ S, rademacherCenteredZeroOneProd p (E i) x) :=
    Finset.measurable_prod S fun i _ ↦ measurable_rademacherCenteredZeroOneProd p (E i)
  refine (MemLp.of_bound hmeas.aestronglyMeasurable 1 ?_).integrable le_top
  filter_upwards [ae_all_iff.mpr fun k ↦
    ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc k] with x hx
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦
    abs_rademacherCenteredZeroOneProd_le_one_of hp0 hp1 (E i) fun j _ ↦ hx j

private lemma abs_integral_prod_centered_le_pow {ι : Type*}
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S : Finset ι) (E : ι → Finset ℕ) {e₀ : ℕ}
    (hE : ∀ i ∈ S, (E i).card = e₀) :
    |∫ x, (∏ i ∈ S, rademacherCenteredZeroOneProd p (E i) x) ∂(rademacherSeqLaw (fun _ ↦ p))| ≤
      (2 : ℝ) ^ S.card * p ^ (S.biUnion E).card := by
  classical
  let p_seq : ℕ → ℝ := fun _ ↦ p
  let μ := rademacherSeqLaw p_seq
  have hp : ∀ _ : ℕ, p ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have hpIcc : ∀ _ : ℕ, p ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0.le, hp1.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ, x k = 1 ∨ x k = -1 :=
    ae_all_iff.mpr fun k ↦ ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc k
  have hexp (x : ℕ → ℝ) :
      ∏ i ∈ S, rademacherCenteredZeroOneProd p (E i) x =
        ∑ T ∈ S.powerset,
          (∏ _ ∈ S \ T, -(p ^ e₀)) * ∏ i ∈ T, rademacherZeroOneProd p_seq (E i) x := by
    have h1 : ∏ i ∈ S, rademacherCenteredZeroOneProd p (E i) x =
        ∏ i ∈ S, (rademacherZeroOneProd p_seq (E i) x + (-(p ^ e₀))) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [rademacherCenteredZeroOneProd_eq_sub, hE i hi, sub_eq_add_neg]
    rw [h1, Finset.prod_add]
    exact Finset.sum_congr rfl fun T _ ↦ mul_comm _ _
  have hint (T : Finset ι) :
      Integrable (fun x ↦ (∏ _ ∈ S \ T, -(p ^ e₀)) *
        ∏ i ∈ T, rademacherZeroOneProd p_seq (E i) x) μ := by
    refine Integrable.const_mul ?_ _
    have hmeas : Measurable (fun x ↦ ∏ i ∈ T, rademacherZeroOneProd p_seq (E i) x) :=
      Finset.measurable_prod T fun i _ ↦ measurable_rademacherZeroOneProd p_seq (E i)
    refine (MemLp.of_bound hmeas.aestronglyMeasurable 1 ?_).integrable le_top
    filter_upwards [hall] with x hx
    rw [prod_rademacherZeroOneProd_eq_biUnion hp0 hp1 T E hx,
      rademacherZeroOneProd_eq_prodInd hp _ fun k _ ↦ hx k, Real.norm_eq_abs,
      abs_of_nonneg (rademacherProdInd_nonneg _ x)]
    exact rademacherProdInd_le_one _ x
  have hterm (T : Finset ι) (_ : T ∈ S.powerset) :
      |∫ x, ((∏ _ ∈ S \ T, -(p ^ e₀)) * ∏ i ∈ T, rademacherZeroOneProd p_seq (E i) x) ∂μ| ≤
        p ^ (S.biUnion E).card := by
    have hae : (fun x ↦ ∏ i ∈ T, rademacherZeroOneProd p_seq (E i) x) =ᵐ[μ]
        rademacherZeroOneProd p_seq (T.biUnion E) := by
      filter_upwards [hall] with x hx
      exact prod_rademacherZeroOneProd_eq_biUnion hp0 hp1 T E hx
    rw [integral_const_mul, integral_congr_ae hae, integral_rademacherZeroOneProd hp,
      Finset.prod_const, Finset.prod_const, abs_mul, abs_pow, abs_neg,
      abs_of_nonneg (pow_nonneg hp0.le e₀), abs_of_nonneg (pow_nonneg hp0.le _),
      ← pow_mul, ← pow_add]
    have hcard : (S.biUnion E).card ≤ e₀ * (S \ T).card + (T.biUnion E).card := by
      have hsub : S.biUnion E ⊆ T.biUnion E ∪ (S \ T).biUnion E := by
        intro k hk
        obtain ⟨i, hiS, hki⟩ := Finset.mem_biUnion.mp hk
        by_cases hiT : i ∈ T
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hiT, hki⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hiS, hiT⟩, hki⟩)
      have h1 : (S.biUnion E).card ≤ (T.biUnion E).card + ((S \ T).biUnion E).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : ((S \ T).biUnion E).card ≤ e₀ * (S \ T).card := by
        calc ((S \ T).biUnion E).card ≤ ∑ i ∈ S \ T, (E i).card := Finset.card_biUnion_le
          _ = ∑ _ ∈ S \ T, e₀ :=
              Finset.sum_congr rfl fun i hi ↦ hE i (Finset.mem_sdiff.mp hi).1
          _ = e₀ * (S \ T).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    exact pow_le_pow_of_le_one hp0.le hp1.le hcard
  simp_rw [hexp]
  rw [integral_finsetSum _ fun T _ ↦ hint T]
  calc |∑ T ∈ S.powerset, ∫ x, ((∏ _ ∈ S \ T, -(p ^ e₀)) *
          ∏ i ∈ T, rademacherZeroOneProd p_seq (E i) x) ∂μ|
      ≤ ∑ T ∈ S.powerset, |∫ x, ((∏ _ ∈ S \ T, -(p ^ e₀)) *
          ∏ i ∈ T, rademacherZeroOneProd p_seq (E i) x) ∂μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S.powerset, p ^ (S.biUnion E).card := Finset.sum_le_sum fun T hT ↦ hterm T hT
    _ = (2 : ℝ) ^ S.card * p ^ (S.biUnion E).card := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private lemma abs_integral_prod_centered_le_one_sub {ι : Type*}
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {S : Finset ι} (hS : 1 ≤ S.card)
    (E : ι → Finset ℕ) {e₀ : ℕ} (hE : ∀ i ∈ S, (E i).card = e₀) :
    |∫ x, (∏ i ∈ S, rademacherCenteredZeroOneProd p (E i) x) ∂(rademacherSeqLaw (fun _ ↦ p))| ≤
      (((S.card + 1) * e₀ : ℕ) : ℝ) * (1 - p) := by
  classical
  let p_seq : ℕ → ℝ := fun _ ↦ p
  let μ := rademacherSeqLaw p_seq
  have hp : ∀ _ : ℕ, p ∈ Set.Ioo 0 1 := fun _ ↦ ⟨hp0, hp1⟩
  have hpIcc : ∀ _ : ℕ, p ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0.le, hp1.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ, x k = 1 ∨ x k = -1 :=
    ae_all_iff.mpr fun k ↦ ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc k
  let E_S : Finset ℕ := S.biUnion E
  let Ω : Set (ℕ → ℝ) := {x | ∀ j ∈ E_S, x j = 1}
  have hΩ_meas : MeasurableSet Ω := by
    have heq : Ω = ⋂ j ∈ (E_S : Set ℕ), {x : ℕ → ℝ | x j = 1} := by
      ext x; simp [Ω]
    rw [heq]
    exact MeasurableSet.biInter E_S.countable_toSet fun j _ ↦
      (measurable_pi_apply j) (measurableSet_singleton 1)
  let F : (ℕ → ℝ) → ℝ := fun x ↦ ∏ i ∈ S, rademacherCenteredZeroOneProd p (E i) x
  have hF_int : Integrable F μ := integrable_prod_rademacherCenteredZeroOneProd hp0 hp1 S E
  have h1mp_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hμ_Ω : μ.real Ω = p ^ E_S.card := by
    have hind : Ω.indicator (1 : (ℕ → ℝ) → ℝ) = rademacherProdInd E_S := by
      ext x; simp only [Set.indicator_apply, Pi.one_apply, rademacherProdInd_apply]; rfl
    have hae : rademacherProdInd E_S =ᵐ[μ] rademacherZeroOneProd p_seq E_S := by
      filter_upwards [hall] with x hx
      exact (rademacherZeroOneProd_eq_prodInd hp E_S fun k _ ↦ hx k).symm
    calc μ.real Ω = ∫ x, Ω.indicator (1 : (ℕ → ℝ) → ℝ) x ∂μ :=
            (integral_indicator_one hΩ_meas).symm
      _ = ∫ x, rademacherProdInd E_S x ∂μ := by rw [hind]
      _ = ∫ x, rademacherZeroOneProd p_seq E_S x ∂μ := integral_congr_ae hae
      _ = p ^ E_S.card := by rw [integral_rademacherZeroOneProd hp, Finset.prod_const]
  have hμ_compl : μ.real Ωᶜ = 1 - p ^ E_S.card := by
    rw [probReal_compl_eq_one_sub hΩ_meas, hμ_Ω]
  have hΩ_bound : ∫ x in Ω, |F x| ∂μ ≤ (e₀ : ℝ) * (1 - p) := by
    have hpt : ∀ x ∈ Ω, |F x| ≤ (e₀ : ℝ) * (1 - p) := fun x hx ↦ by
      have hpt_i : ∀ i ∈ S, rademacherCenteredZeroOneProd p (E i) x = 1 - p ^ e₀ := fun i hi ↦ by
        have hxi : ∀ j ∈ E i, x j = 1 := fun j hj ↦ hx j (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩)
        rw [rademacherCenteredZeroOneProd_eq_sub, hE i hi,
          rademacherZeroOneProd_eq_prodInd hp (E i) fun j hj ↦ Or.inl (hxi j hj),
          rademacherProdInd_apply, ite_eq_left_iff.mpr fun h ↦ (h hxi).elim]
      have hprod : F x = (1 - p ^ e₀) ^ S.card := by
        dsimp only [F]; rw [Finset.prod_congr rfl hpt_i, Finset.prod_const]
      have h0 : 0 ≤ 1 - p ^ e₀ := sub_nonneg.mpr (pow_le_one₀ hp0.le hp1.le)
      have h1 : 1 - p ^ e₀ ≤ 1 := by linarith [pow_nonneg hp0.le e₀]
      rw [hprod, abs_of_nonneg (pow_nonneg h0 _)]
      exact ((pow_le_pow_of_le_one h0 h1 hS).trans_eq (pow_one _)).trans
        (one_sub_pow_le_mul hp0.le hp1.le e₀)
    have hle : ∫ x in Ω, |F x| ∂μ ≤ ∫ _ in Ω, ((e₀ : ℝ) * (1 - p)) ∂μ :=
      setIntegral_mono_on hF_int.abs.integrableOn integrableOn_const hΩ_meas hpt
    have hΩ_le_one : μ.real Ω ≤ 1 := by
      calc μ.real Ω ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ Ω)
        _ = 1 := probReal_univ
    refine hle.trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) h1mp_nn) hΩ_le_one
  have hcompl_bound : ∫ x in Ωᶜ, |F x| ∂μ ≤ ((S.card * e₀ : ℕ) : ℝ) * (1 - p) := by
    have hae_le : ∀ᵐ x ∂(μ.restrict Ωᶜ), |F x| ≤ (1 : ℝ) := by
      filter_upwards [ae_restrict_of_ae hall] with x hx
      dsimp only [F]; rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦
        abs_rademacherCenteredZeroOneProd_le_one_of hp0 hp1 (E i) fun j _ ↦ hx j
    have hle : ∫ x in Ωᶜ, |F x| ∂μ ≤ ∫ _ in Ωᶜ, (1 : ℝ) ∂μ :=
      integral_mono_ae hF_int.abs.integrableOn integrableOn_const hae_le
    have hE_card : E_S.card ≤ S.card * e₀ := by
      calc E_S.card ≤ ∑ i ∈ S, (E i).card := Finset.card_biUnion_le
        _ = ∑ _ ∈ S, e₀ := Finset.sum_congr rfl fun i hi ↦ hE i hi
        _ = S.card * e₀ := by rw [Finset.sum_const, smul_eq_mul]
    calc ∫ x in Ωᶜ, |F x| ∂μ ≤ μ.real Ωᶜ := by simpa [setIntegral_const] using hle
      _ = 1 - p ^ E_S.card := hμ_compl
      _ ≤ (E_S.card : ℝ) * (1 - p) := one_sub_pow_le_mul hp0.le hp1.le E_S.card
      _ ≤ ((S.card * e₀ : ℕ) : ℝ) * (1 - p) := by gcongr
  calc |∫ x, F x ∂μ| ≤ ∫ x, |F x| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F
    _ = (∫ x in Ω, |F x| ∂μ) + (∫ x in Ωᶜ, |F x| ∂μ) :=
        (integral_add_compl hΩ_meas hF_int.abs).symm
    _ ≤ (e₀ : ℝ) * (1 - p) + ((S.card * e₀ : ℕ) : ℝ) * (1 - p) := add_le_add hΩ_bound hcompl_bound
    _ = (((S.card + 1) * e₀ : ℕ) : ℝ) * (1 - p) := by push_cast; ring

private lemma abs_integral_prod_centered_le {ι : Type*}
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {S : Finset ι} (hS : 1 ≤ S.card) {m e₀ : ℕ}
    (hSm : S.card ≤ m) (E : ι → Finset ℕ) (hE : ∀ i ∈ S, (E i).card = e₀) :
    |∫ x, (∏ i ∈ S, rademacherCenteredZeroOneProd p (E i) x) ∂(rademacherSeqLaw (fun _ ↦ p))| ≤
      ((2 : ℝ) ^ (m * e₀ + m + 1) * ((((m + 1) * e₀ : ℕ) : ℝ) + 1)) *
        (1 - p) * p ^ (S.biUnion E).card := by
  have h1mp : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have _hpe_nn : 0 ≤ p ^ (S.biUnion E).card := pow_nonneg hp0.le _
  have hE_card : (S.biUnion E).card ≤ m * e₀ := by
    calc (S.biUnion E).card ≤ ∑ i ∈ S, (E i).card := Finset.card_biUnion_le
      _ = ∑ _ ∈ S, e₀ := Finset.sum_congr rfl fun i hi ↦ hE i hi
      _ = S.card * e₀ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m * e₀ := Nat.mul_le_mul_right e₀ hSm
  by_cases hp_half : p ≤ 1 / 2
  · have hA := abs_integral_prod_centered_le_pow hp0 hp1 S E hE
    have h1_le : (1 : ℝ) ≤ 2 * (1 - p) := by linarith
    have h2_le : (2 : ℝ) ^ S.card * 2 ≤ (2 : ℝ) ^ (m * e₀ + m + 1) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hfac : (1 : ℝ) ≤ (((m + 1) * e₀ : ℕ) : ℝ) + 1 :=
      le_add_of_nonneg_left (Nat.cast_nonneg _)
    calc |∫ x, (∏ i ∈ S, rademacherCenteredZeroOneProd p (E i) x)
            ∂(rademacherSeqLaw (fun _ ↦ p))|
        ≤ (2 : ℝ) ^ S.card * p ^ (S.biUnion E).card := hA
      _ ≤ (2 : ℝ) ^ S.card * (2 * (1 - p)) * p ^ (S.biUnion E).card := by
          have : (2 : ℝ) ^ S.card * p ^ (S.biUnion E).card =
              (2 : ℝ) ^ S.card * 1 * p ^ (S.biUnion E).card := by ring
          rw [this]; gcongr
      _ = ((2 : ℝ) ^ S.card * 2) * 1 * (1 - p) * p ^ (S.biUnion E).card := by ring
      _ ≤ (2 : ℝ) ^ (m * e₀ + m + 1) * ((((m + 1) * e₀ : ℕ) : ℝ) + 1) *
            (1 - p) * p ^ (S.biUnion E).card := by gcongr
  · push Not at hp_half
    have hB := abs_integral_prod_centered_le_one_sub hp0 hp1 hS E hE
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (m * e₀) * p ^ (S.biUnion E).card := by
      have h1 : (1 / 2 : ℝ) ^ (m * e₀) ≤ (1 / 2 : ℝ) ^ (S.biUnion E).card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hE_card
      have h2 : (1 / 2 : ℝ) ^ (S.biUnion E).card ≤ p ^ (S.biUnion E).card :=
        pow_le_pow_left₀ (by norm_num) hp_half.le _
      have h3 := h1.trans h2
      have h4 : (2 : ℝ) ^ (m * e₀) * (1 / 2 : ℝ) ^ (m * e₀) = 1 := by
        rw [← mul_pow]; norm_num
      calc (1 : ℝ) = (2 : ℝ) ^ (m * e₀) * (1 / 2 : ℝ) ^ (m * e₀) := h4.symm
        _ ≤ (2 : ℝ) ^ (m * e₀) * p ^ (S.biUnion E).card := by gcongr
    have h2_le : (2 : ℝ) ^ (m * e₀) ≤ (2 : ℝ) ^ (m * e₀ + m + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hS_le : (((S.card + 1) * e₀ : ℕ) : ℝ) ≤ (((m + 1) * e₀ : ℕ) : ℝ) + 1 := by
      have : (S.card + 1) * e₀ ≤ (m + 1) * e₀ := Nat.mul_le_mul_right e₀ (by omega)
      have : (((S.card + 1) * e₀ : ℕ) : ℝ) ≤ (((m + 1) * e₀ : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    calc |∫ x, (∏ i ∈ S, rademacherCenteredZeroOneProd p (E i) x)
            ∂(rademacherSeqLaw (fun _ ↦ p))|
        ≤ (((S.card + 1) * e₀ : ℕ) : ℝ) * (1 - p) := hB
      _ ≤ (((S.card + 1) * e₀ : ℕ) : ℝ) * (1 - p) *
            ((2 : ℝ) ^ (m * e₀) * p ^ (S.biUnion E).card) := by
          exact le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) h1mp) hpow_ge
      _ = (2 : ℝ) ^ (m * e₀) * (((S.card + 1) * e₀ : ℕ) : ℝ) *
            (1 - p) * p ^ (S.biUnion E).card := by ring
      _ ≤ (2 : ℝ) ^ (m * e₀ + m + 1) * ((((m + 1) * e₀ : ℕ) : ℝ) + 1) *
            (1 - p) * p ^ (S.biUnion E).card := by gcongr

/-! ### 2. Embedding patterns, edge-intersection components, and component weight bounds -/

private def IsEmbPattern (m : ℕ) {W : Type v} (r : (Fin m × W) → (Fin m × W) → Bool) : Prop :=
  Equivalence (fun a b ↦ r a b = true) ∧
    ∀ (i : Fin m) (w₁ w₂ : W), r (i, w₁) (i, w₂) = true → w₁ = w₂

private abbrev Pattern (m : ℕ) (W : Type v) :=
  {r : (Fin m × W) → (Fin m × W) → Bool // IsEmbPattern m r}

private def patternOf {m : ℕ} {V : Type u} {W : Type v} (q : Fin m → (W ↪ V)) : Pattern m W where
  val a b := by classical exact decide (q a.1 a.2 = q b.1 b.2)
  property := by
    classical
    refine ⟨⟨fun _ ↦ by simp, fun hab ↦ ?_, fun hab hbc ↦ ?_⟩, fun i w₁ w₂ h ↦ ?_⟩
    · simp only [decide_eq_true_eq] at hab ⊢; exact hab.symm
    · simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc
    · simp only [decide_eq_true_eq] at h; exact (q i).injective h

private def patternSetoid {m : ℕ} {W : Type v} (r : Pattern m W) : Setoid (Fin m × W) where
  r a b := r.1 a b = true
  iseqv := r.2.1

private abbrev PatternQuot {m : ℕ} {W : Type v} (r : Pattern m W) : Type v :=
  Quotient (patternSetoid r)

private def quotEmb {m : ℕ} {W : Type v} (r : Pattern m W) (i : Fin m) : W ↪ PatternQuot r where
  toFun w := Quotient.mk (patternSetoid r) (i, w)
  inj' w₁ w₂ h := r.2.2 i w₁ w₂ (Quotient.exact h)

private def liftFromPattern {m : ℕ} {V : Type u} {W : Type v} {r : Pattern m W}
    (q : Fin m → (W ↪ V)) (hq : patternOf q = r) : PatternQuot r ↪ V where
  toFun := Quotient.lift (fun a : Fin m × W ↦ q a.1 a.2) fun a b hab ↦ by
    classical have hab' : (patternOf q).1 a b = true := hq ▸ hab; simpa [patternOf] using hab'
  inj' := Quotient.ind₂ fun a b h ↦ by
    classical apply Quotient.sound
    exact hq ▸ (by simpa [patternOf] using h : (patternOf q).1 a b = true)

private lemma liftFromPattern_apply {m : ℕ} {V : Type u} {W : Type v} {r : Pattern m W}
    (q : Fin m → (W ↪ V)) (hq : patternOf q = r) (i : Fin m) (w : W) :
    liftFromPattern q hq (quotEmb r i w) = q i w := rfl

private lemma liftFromPattern_injective {m : ℕ} {V : Type u} {W : Type v} (r : Pattern m W) :
    Function.Injective (fun x : {q : Fin m → (W ↪ V) // patternOf q = r} ↦
      liftFromPattern x.1 x.2) := by
  rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ h; ext i w
  simpa [liftFromPattern_apply] using congrArg (fun ι : PatternQuot r ↪ V ↦ ι (quotEmb r i w)) h

private lemma card_patternFiber_le {m : ℕ} {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (r : Pattern m W) [Fintype (PatternQuot r)]
    [DecidablePred fun q : Fin m → (W ↪ V) ↦ patternOf q = r] :
    ((Finset.univ.filter fun q : Fin m → (W ↪ V) ↦ patternOf q = r).card : ℝ) ≤
      (Fintype.card V : ℝ) ^ Fintype.card (PatternQuot r) := by
  classical
  exact_mod_cast (show (Finset.univ.filter fun q : Fin m → (W ↪ V) ↦ patternOf q = r).card ≤
      (Fintype.card V) ^ Fintype.card (PatternQuot r) from by
    calc (Finset.univ.filter fun q : Fin m → (W ↪ V) ↦ patternOf q = r).card
        ≤ Fintype.card (PatternQuot r ↪ V) := by
          rw [← Fintype.card_subtype]
          exact Fintype.card_le_of_injective _ (liftFromPattern_injective r)
      _ = (Fintype.card V).descFactorial (Fintype.card (PatternQuot r)) := Fintype.card_embedding_eq
      _ ≤ (Fintype.card V) ^ Fintype.card (PatternQuot r) := Nat.descFactorial_le_pow _ _)

private def patternComponentEdges {m : ℕ} {W : Type v} [Finite W]
    (G₀ : SimpleGraph W) (r : Pattern m W) [DecidableEq (PatternQuot r)] (i : Fin m) :
    Finset (Sym2 (PatternQuot r)) := by
  classical exact (Set.toFinite G₀.edgeSet).toFinset.image (Sym2.map (quotEmb r i))

private lemma card_patternComponentEdges {m : ℕ} {W : Type v} [Finite W]
    (G₀ : SimpleGraph W) (r : Pattern m W) [DecidableEq (PatternQuot r)] (i : Fin m) :
    (patternComponentEdges G₀ r i).card = G₀.edgeSet.ncard := by
  classical
  rw [patternComponentEdges, Finset.card_image_of_injective _
    (Sym2.map.injective (quotEmb r i).injective), ← Set.ncard_eq_toFinset_card]

private lemma not_isDiag_lift_of_mem_component {m : ℕ} {V : Type u} {W : Type v} [Finite W]
    {G₀ : SimpleGraph W} {r : Pattern m W} [DecidableEq (PatternQuot r)]
    {q : Fin m → (W ↪ V)} (hq : patternOf q = r) {i : Fin m} {e : Sym2 (PatternQuot r)}
    (he : e ∈ patternComponentEdges G₀ r i) :
    ¬ (Sym2.map (liftFromPattern q hq) e).IsDiag := by
  classical
  rw [patternComponentEdges, Finset.mem_image] at he; obtain ⟨e₀, he₀, rfl⟩ := he
  induction e₀ using Sym2.ind with | _ a b =>
  simpa [Sym2.mk_isDiag_iff, liftFromPattern_apply] using
    (q i).injective.ne (G₀.ne_of_adj ((Set.Finite.mem_toFinset _).mp he₀))

private lemma mem_edgeCoords_iff_mem_patternComponentEdges {m : ℕ} {V : Type u} {W : Type v}
    [Finite W] (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (G₀ : SimpleGraph W) {r : Pattern m W}
    [DecidableEq (PatternQuot r)] {q : Fin m → (W ↪ V)} (hq : patternOf q = r)
    (i : Fin m) (k : ℕ) :
    k ∈ edgeCoords φ G₀ (q i) ↔
      ∃ e ∈ patternComponentEdges G₀ r i,
        ∃ h : ¬ (Sym2.map (liftFromPattern q hq) e).IsDiag,
          φ ⟨Sym2.map (liftFromPattern q hq) e, h⟩ = k := by
  classical
  have hcomp : ((liftFromPattern q hq : PatternQuot r ↪ V) : PatternQuot r → V) ∘
      quotEmb r i = q i := by ext w; exact liftFromPattern_apply q hq i w
  rw [mem_edgeCoords]
  constructor
  · rintro ⟨e₀, he₀, hnd, rfl⟩
    refine ⟨Sym2.map (quotEmb r i) e₀,
      Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr he₀), ?_, ?_⟩
    · rwa [Sym2.map_map, hcomp]
    · congr 1; apply Subtype.ext; dsimp only; rw [Sym2.map_map, hcomp]
  · rintro ⟨e, he, hnd, rfl⟩; obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    refine ⟨e₀, (Set.Finite.mem_toFinset _).mp he₀, ?_, ?_⟩
    · rwa [Sym2.map_map, hcomp] at hnd
    · congr 1; apply Subtype.ext; dsimp only; rw [Sym2.map_map, hcomp]

private lemma disjoint_edgeCoords_iff_patternComponentEdges {m : ℕ} {V : Type u} {W : Type v}
    [Finite W] (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (G₀ : SimpleGraph W) {r : Pattern m W}
    [DecidableEq (PatternQuot r)] {q : Fin m → (W ↪ V)} (hq : patternOf q = r) (i j : Fin m) :
    Disjoint (edgeCoords φ G₀ (q i)) (edgeCoords φ G₀ (q j)) ↔
      Disjoint (patternComponentEdges G₀ r i) (patternComponentEdges G₀ r j) := by
  classical
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h e hei hej; have hnd := not_isDiag_lift_of_mem_component hq hei
    exact h ((mem_edgeCoords_iff_mem_patternComponentEdges φ G₀ hq i _).mpr ⟨e, hei, hnd, rfl⟩)
      ((mem_edgeCoords_iff_mem_patternComponentEdges φ G₀ hq j _).mpr ⟨e, hej, hnd, rfl⟩)
  · intro h k hki hkj
    obtain ⟨e₁, he₁, _, rfl⟩ := (mem_edgeCoords_iff_mem_patternComponentEdges φ G₀ hq i k).mp hki
    obtain ⟨e₂, he₂, _, heq⟩ := (mem_edgeCoords_iff_mem_patternComponentEdges φ G₀ hq j _).mp hkj
    exact h he₁ ((Sym2.map.injective (liftFromPattern q hq).injective
      (congrArg Subtype.val (φ.injective heq))) ▸ he₂)

private lemma card_biUnion_edgeCoords_subset_eq {m : ℕ} {V : Type u} {W : Type v} [Finite W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (G₀ : SimpleGraph W) {r : Pattern m W}
    [DecidableEq (PatternQuot r)] {q : Fin m → (W ↪ V)} (hq : patternOf q = r)
    (S : Finset (Fin m)) :
    (S.biUnion fun i ↦ edgeCoords φ G₀ (q i)).card =
      (S.biUnion fun i ↦ patternComponentEdges G₀ r i).card := by
  classical
  let E_pat := S.biUnion fun i ↦ patternComponentEdges G₀ r i
  have hnd_union : ∀ e ∈ E_pat, ¬ (Sym2.map (liftFromPattern q hq) e).IsDiag := fun e he ↦ by
    obtain ⟨_, _, hei⟩ := Finset.mem_biUnion.mp he; exact not_isDiag_lift_of_mem_component hq hei
  have himg :
      S.biUnion (fun i ↦ edgeCoords φ G₀ (q i)) =
        E_pat.attach.image fun ⟨e, he⟩ ↦
          φ ⟨Sym2.map (liftFromPattern q hq) e, hnd_union e he⟩ := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and]
    constructor
    · rintro ⟨i, hiS, hki⟩
      obtain ⟨e, hei, _, rfl⟩ := (mem_edgeCoords_iff_mem_patternComponentEdges φ G₀ hq i k).mp hki
      exact ⟨e, Finset.mem_biUnion.mpr ⟨i, hiS, hei⟩, rfl⟩
    · rintro ⟨e, heu, rfl⟩; obtain ⟨i, hiS, hei⟩ := Finset.mem_biUnion.mp heu
      exact ⟨i, hiS, (mem_edgeCoords_iff_mem_patternComponentEdges φ G₀ hq i _).mpr
        ⟨e, hei, hnd_union e heu, rfl⟩⟩
  rw [himg, Finset.card_image_of_injOn, Finset.card_attach]
  rintro ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ h
  exact Subtype.ext (Sym2.map.injective (liftFromPattern q hq).injective
    (congrArg Subtype.val (φ.injective h)))

private def compGraph {m : ℕ} {W : Type v} [Finite W] (G₀ : SimpleGraph W) (r : Pattern m W)
    [DecidableEq (PatternQuot r)] : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ ¬ Disjoint (patternComponentEdges G₀ r i) (patternComponentEdges G₀ r j)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def compVerts {m : ℕ} {W : Type v} [Finite W] (G₀ : SimpleGraph W) (r : Pattern m W)
    [DecidableEq (PatternQuot r)] (c : (compGraph G₀ r).ConnectedComponent) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i ↦ (compGraph G₀ r).connectedComponentMk i = c

private lemma compVerts_nonempty {m : ℕ} {W : Type v} [Finite W] (G₀ : SimpleGraph W)
    (r : Pattern m W) [DecidableEq (PatternQuot r)]
    (c : (compGraph G₀ r).ConnectedComponent) : (compVerts G₀ r c).Nonempty := by
  classical
  obtain ⟨i, hi⟩ := c.exists_rep
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private def compPatternVerts {m : ℕ} {W : Type v} [Fintype W] (r : Pattern m W)
    [DecidableEq (PatternQuot r)] (S : Finset (Fin m)) : Finset (PatternQuot r) :=
  S.biUnion fun i ↦ Finset.univ.image (quotEmb r i)

private def compPatternEdges {m : ℕ} {W : Type v} [Finite W] (G₀ : SimpleGraph W)
    (r : Pattern m W) [DecidableEq (PatternQuot r)] (S : Finset (Fin m)) :
    Finset (Sym2 (PatternQuot r)) :=
  S.biUnion fun i ↦ patternComponentEdges G₀ r i

private lemma exists_adj_of_walk_mem_notMem {α : Type*} {G : SimpleGraph α}
    {T : Finset α} {a b : α} (w : G.Walk a b) (ha : a ∈ T) (hb : b ∉ T) :
    ∃ x ∈ T, ∃ y ∉ T, G.Adj x y := by
  induction w with
  | nil => exact (hb ha).elim
  | @cons x y z hxy _ ih =>
    by_cases hy : y ∈ T
    · exact ih hy hb
    · exact ⟨x, ha, y, hy, hxy⟩

private lemma step_pattern_bound {m : ℕ} {W : Type v} [Fintype W] {G₀ : SimpleGraph W}
    (hG₀ : G₀ ≠ ⊥) (r : Pattern m W) [DecidableEq (PatternQuot r)]
    (V_prev : Finset (PatternQuot r)) (E_prev : Finset (Sym2 (PatternQuot r)))
    (hinv : ∀ e ∈ E_prev, ∀ z ∈ e, z ∈ V_prev)
    (i : Fin m) (hne : ¬ Disjoint (patternComponentEdges G₀ r i) E_prev)
    (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) :
    let V_next := V_prev ∪ Finset.univ.image (quotEmb r i)
    let E_next := E_prev ∪ patternComponentEdges G₀ r i
    let Ψ : ℝ := sInf ((fun H : G₀.Subgraph ↦
      (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard) ''
      {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard})
    (∀ e ∈ E_next, ∀ z ∈ e, z ∈ V_next) ∧
      (n : ℝ) ^ V_next.card * p ^ E_next.card ≤
        ((n : ℝ) ^ V_prev.card * p ^ E_prev.card) *
          ((n : ℝ) ^ Fintype.card W * p ^ G₀.edgeSet.ncard) / Ψ := by
  classical
  intro V_next E_next Ψ
  refine ⟨fun e he z hz ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp he with heP | heI
    · exact Finset.mem_union_left _ (hinv e heP z hz)
    · obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp heI
      induction e₀ using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;>
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · let H : G₀.Subgraph :=
      { verts := {w : W | quotEmb r i w ∈ V_prev}
        Adj := fun a b ↦ G₀.Adj a b ∧ Sym2.map (quotEmb r i) s(a, b) ∈ E_prev
        adj_sub := fun h ↦ h.1
        edge_vert := fun {a b} h ↦
          hinv (Sym2.map (quotEmb r i) s(a, b)) h.2 (quotEmb r i a) (by simp)
        symm := ⟨fun {a b} h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩ }
    have hH_edge : 1 ≤ H.edgeSet.ncard := by
      obtain ⟨_, heI, heP⟩ := Finset.not_disjoint_iff.mp hne
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp heI
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨e₀, by
        induction e₀ using Sym2.ind with | _ a b => exact ⟨(Set.Finite.mem_toFinset _).mp he₀, heP⟩⟩
    have hV_inter : (V_prev ∩ Finset.univ.image (quotEmb r i)).card = H.verts.ncard := by
      rw [show V_prev ∩ Finset.univ.image (quotEmb r i) =
          (Finset.univ.filter fun w : W ↦ quotEmb r i w ∈ V_prev).image (quotEmb r i) from by
          ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_inter]
          exact ⟨fun ⟨hz, w, heq⟩ ↦ ⟨w, heq ▸ hz, heq⟩, fun ⟨w, hw, heq⟩ ↦ heq ▸ ⟨hw, w, rfl⟩⟩,
        Finset.card_image_of_injective _ (quotEmb r i).injective, ← Set.ncard_coe_finset]
      congr; ext w; simp [H]
    have hE_inter : (E_prev ∩ patternComponentEdges G₀ r i).card = H.edgeSet.ncard := by
      have himg : Sym2.map (quotEmb r i) '' H.edgeSet =
          (E_prev ∩ patternComponentEdges G₀ r i : Finset _) := by
        ext e; simp only [Finset.mem_coe, Finset.mem_inter, Set.mem_image]
        constructor
        · rintro ⟨e₀, he₀, rfl⟩; induction e₀ using Sym2.ind with | _ a b =>
          rw [Subgraph.mem_edgeSet] at he₀
          exact ⟨he₀.2, Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr he₀.1)⟩
        · rintro ⟨heP, heI⟩; obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp heI
          exact ⟨e₀, by induction e₀ using Sym2.ind with | _ a b =>
            exact ⟨(Set.Finite.mem_toFinset _).mp he₀, heP⟩, rfl⟩
      rw [← Set.ncard_coe_finset, ← himg,
        Set.ncard_image_of_injective _ (Sym2.map.injective (quotEmb r i).injective)]
    have hV_sum : V_next.card + H.verts.ncard = V_prev.card + Fintype.card W := by
      have h := Finset.card_union_add_card_inter V_prev (Finset.univ.image (quotEmb r i))
      rwa [Finset.card_image_of_injective _ (quotEmb r i).injective, Finset.card_univ,
        hV_inter] at h
    have hE_sum : E_next.card + H.edgeSet.ncard = E_prev.card + G₀.edgeSet.ncard := by
      have h := Finset.card_union_add_card_inter E_prev (patternComponentEdges G₀ r i)
      rwa [card_patternComponentEdges, hE_inter] at h
    obtain ⟨_, _, _, hΨ_pos, hΨ_le⟩ := exists_min_subgraph_weight_local hG₀ n hn hp0
    have hΨ_H := hΨ_le H hH_edge
    refine (le_div_iff₀ hΨ_pos).mpr ?_
    calc (n : ℝ) ^ V_next.card * p ^ E_next.card * Ψ
        ≤ (n : ℝ) ^ V_next.card * p ^ E_next.card *
            ((n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard) := by gcongr
      _ = (n : ℝ) ^ (V_next.card + H.verts.ncard) * p ^ (E_next.card + H.edgeSet.ncard) := by
          rw [pow_add, pow_add]; ring
      _ = (n : ℝ) ^ (V_prev.card + Fintype.card W) * p ^ (E_prev.card + G₀.edgeSet.ncard) := by
          rw [hV_sum, hE_sum]
      _ = (n : ℝ) ^ V_prev.card * p ^ E_prev.card *
            ((n : ℝ) ^ Fintype.card W * p ^ G₀.edgeSet.ncard) := by
          rw [pow_add, pow_add]; ring

private lemma comp_pattern_bound {m : ℕ} {W : Type v} [Fintype W] {G₀ : SimpleGraph W}
    (hG₀ : G₀ ≠ ⊥) (r : Pattern m W) [DecidableEq (PatternQuot r)]
    (c : (compGraph G₀ r).ConnectedComponent) (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) :
    let S := compVerts G₀ r c
    let Ψ : ℝ := sInf ((fun H : G₀.Subgraph ↦
      (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard) ''
      {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard})
    (n : ℝ) ^ (compPatternVerts r S).card * p ^ (compPatternEdges G₀ r S).card ≤
      ((n : ℝ) ^ Fintype.card W * p ^ G₀.edgeSet.ncard) ^ S.card / Ψ ^ (S.card - 1) := by
  classical
  intro S Ψ
  obtain ⟨_, _, _, hΨ_pos, _⟩ := exists_min_subgraph_weight_local hG₀ n hn hp0
  set B : ℝ := (n : ℝ) ^ Fintype.card W * p ^ G₀.edgeSet.ncard
  have _hB_nn : 0 ≤ B := by positivity
  have hclaim : ∀ t : ℕ, 1 ≤ t → t ≤ S.card →
      ∃ T : Finset (Fin m), T ⊆ S ∧ T.card = t ∧
        (∀ e ∈ compPatternEdges G₀ r T, ∀ z ∈ e, z ∈ compPatternVerts r T) ∧
        (n : ℝ) ^ (compPatternVerts r T).card * p ^ (compPatternEdges G₀ r T).card ≤
          B ^ t / Ψ ^ (t - 1) := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro _ htS
      by_cases ht0 : t = 0
      · subst ht0
        obtain ⟨i₀, hi₀⟩ := compVerts_nonempty G₀ r c
        refine ⟨{i₀}, Finset.singleton_subset_iff.mpr hi₀, Finset.card_singleton i₀, ?_, ?_⟩
        · intro e he z hz
          rw [compPatternEdges, Finset.singleton_biUnion, patternComponentEdges,
            Finset.mem_image] at he
          obtain ⟨e₀, _, rfl⟩ := he
          induction e₀ using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk, Sym2.mem_iff] at hz
          rw [compPatternVerts, Finset.singleton_biUnion]
          rcases hz with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · rw [compPatternVerts, compPatternEdges, Finset.singleton_biUnion,
            Finset.singleton_biUnion, Finset.card_image_of_injective _ (quotEmb r i₀).injective,
            Finset.card_univ, card_patternComponentEdges]
          simp [B]
      · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
        obtain ⟨T, hTS, hTcard, hinv, hbound⟩ := ih ht1 (by omega)
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        have hSdiff_ne : (S \ T).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          have hST : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp h
          have := Finset.card_le_card hST
          omega
        obtain ⟨i₀, hi₀T⟩ := hTne
        obtain ⟨j₀, hj₀⟩ := hSdiff_ne
        have hi₀S : i₀ ∈ S := hTS hi₀T
        have hj₀S : j₀ ∈ S := (Finset.mem_sdiff.mp hj₀).1
        have hj₀nT : j₀ ∉ T := (Finset.mem_sdiff.mp hj₀).2
        have hreach : (compGraph G₀ r).Reachable i₀ j₀ := by
          have h1 : (compGraph G₀ r).connectedComponentMk i₀ = c := (Finset.mem_filter.mp hi₀S).2
          have h2 : (compGraph G₀ r).connectedComponentMk j₀ = c := (Finset.mem_filter.mp hj₀S).2
          exact SimpleGraph.ConnectedComponent.exact (h1.trans h2.symm)
        obtain ⟨a, haT, b, hbnT, hab⟩ :=
          exists_adj_of_walk_mem_notMem hreach.some hi₀T hj₀nT
        have hbS : b ∈ S := by
          have haS : a ∈ S := hTS haT
          have ha_c : (compGraph G₀ r).connectedComponentMk a = c := (Finset.mem_filter.mp haS).2
          have hmk : (compGraph G₀ r).connectedComponentMk b = c :=
            (SimpleGraph.ConnectedComponent.sound hab.symm.reachable).trans ha_c
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hmk⟩
        have hnd : ¬ Disjoint (patternComponentEdges G₀ r b) (compPatternEdges G₀ r T) := by
          intro hd
          have hsub : patternComponentEdges G₀ r a ⊆ compPatternEdges G₀ r T :=
            Finset.subset_biUnion_of_mem _ haT
          exact hab.2 (hd.mono_right hsub).symm
        obtain ⟨hinv', hstep⟩ := step_pattern_bound hG₀ r (compPatternVerts r T)
          (compPatternEdges G₀ r T) hinv b hnd n hn hp0
        refine ⟨insert b T, Finset.insert_subset_iff.mpr ⟨hbS, hTS⟩, by
          rw [Finset.card_insert_of_notMem hbnT, hTcard], ?_, ?_⟩
        · have hVeq : compPatternVerts r (insert b T) =
              compPatternVerts r T ∪ Finset.univ.image (quotEmb r b) := by
            simp only [compPatternVerts, Finset.biUnion_insert, Finset.union_comm]
          have hEeq : compPatternEdges G₀ r (insert b T) =
              compPatternEdges G₀ r T ∪ patternComponentEdges G₀ r b := by
            simp only [compPatternEdges, Finset.biUnion_insert, Finset.union_comm]
          rw [hVeq, hEeq]; exact hinv'
        · have hVeq : compPatternVerts r (insert b T) =
              compPatternVerts r T ∪ Finset.univ.image (quotEmb r b) := by
            simp only [compPatternVerts, Finset.biUnion_insert, Finset.union_comm]
          have hEeq : compPatternEdges G₀ r (insert b T) =
              compPatternEdges G₀ r T ∪ patternComponentEdges G₀ r b := by
            simp only [compPatternEdges, Finset.biUnion_insert, Finset.union_comm]
          rw [hVeq, hEeq]
          calc (n : ℝ) ^ (compPatternVerts r T ∪ Finset.univ.image (quotEmb r b)).card *
                p ^ (compPatternEdges G₀ r T ∪ patternComponentEdges G₀ r b).card
              ≤ ((n : ℝ) ^ (compPatternVerts r T).card * p ^ (compPatternEdges G₀ r T).card) *
                  B / Ψ := hstep
            _ ≤ (B ^ t / Ψ ^ (t - 1)) * B / Ψ := by gcongr
            _ = B ^ (t + 1) / Ψ ^ t := by
                have hΨpow : Ψ ^ t = Ψ ^ (t - 1) * Ψ := by
                  rw [← pow_succ, Nat.sub_add_cancel ht1]
                rw [pow_succ, hΨpow]
                field_simp [hΨ_pos.ne', (pow_pos hΨ_pos (t - 1)).ne']
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr (compVerts_nonempty G₀ r c)
  obtain ⟨T, hTS, hTcard, _, hbound⟩ := hclaim S.card hS_pos le_rfl
  have hTeq : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
  rwa [hTeq] at hbound

/-! ### 3. Per-pattern fiber bound and Ruciński's uniform even-moment bound -/

private lemma comp_factor_rew {omp Ψ B : ℝ} (homp : omp ≠ 0) (hΨ : Ψ ≠ 0)
    {k M : ℕ} (hM : M ≤ k) :
    omp ^ M * (B ^ (2 * k) / Ψ ^ (2 * k - M)) =
      (omp * Ψ)⁻¹ ^ (k - M) * (omp ^ k * B ^ (2 * k) / Ψ ^ k) := by
  have h1 : omp ^ k = omp ^ M * omp ^ (k - M) := by rw [← pow_add, Nat.add_sub_of_le hM]
  have h2 : Ψ ^ (2 * k - M) = Ψ ^ k * Ψ ^ (k - M) := by
    rw [← pow_add]; congr 1; omega
  rw [inv_pow, mul_pow, h1, h2]
  have hp1 : omp ^ M ≠ 0 := pow_ne_zero M homp
  have hp2 : omp ^ (k - M) ≠ 0 := pow_ne_zero (k - M) homp
  have hq1 : Ψ ^ k ≠ 0 := pow_ne_zero k hΨ
  have hq2 : Ψ ^ (k - M) ≠ 0 := pow_ne_zero (k - M) hΨ
  field_simp [hp1, hp2, hq1, hq2]

private lemma integral_prod_centered_eq_prod_comp {m : ℕ} {V : Type u} {W : Type v}
    [Finite W] (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (G₀ : SimpleGraph W)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {r : Pattern m W} [DecidableEq (PatternQuot r)]
    (q : Fin m → (W ↪ V)) (hq : patternOf q = r) :
    ∫ x, (∏ i : Fin m, rademacherCenteredZeroOneProd p (edgeCoords φ G₀ (q i)) x)
        ∂(rademacherSeqLaw (fun _ ↦ p)) =
      ∏ c : (compGraph G₀ r).ConnectedComponent,
        ∫ x, (∏ i ∈ compVerts G₀ r c,
          rademacherCenteredZeroOneProd p (edgeCoords φ G₀ (q i)) x)
          ∂(rademacherSeqLaw (fun _ ↦ p)) := by
  classical
  have hpIcc : ∀ _ : ℕ, p ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0.le, hp1.le⟩
  have hpw : ((Finset.univ : Finset (compGraph G₀ r).ConnectedComponent) :
      Set (compGraph G₀ r).ConnectedComponent).PairwiseDisjoint (compVerts G₀ r) := by
    intro c₁ _ c₂ _ hne
    change Disjoint (compVerts G₀ r c₁) (compVerts G₀ r c₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  have hpart : ∀ x, (∏ i : Fin m,
      rademacherCenteredZeroOneProd p (edgeCoords φ G₀ (q i)) x) =
      ∏ c : (compGraph G₀ r).ConnectedComponent,
        ∏ i ∈ compVerts G₀ r c,
          rademacherCenteredZeroOneProd p (edgeCoords φ G₀ (q i)) x := fun x ↦ by
    have huniv : Finset.univ.biUnion (compVerts G₀ r) = (Finset.univ : Finset (Fin m)) := by
      ext i; simp [compVerts]
    conv_lhs => rw [← huniv, Finset.prod_biUnion hpw]
  simp_rw [hpart]
  refine integral_finset_prod_of_pairwise_disjoint_dependsOn hpIcc Finset.univ
    (fun c ↦ (compVerts G₀ r c).biUnion fun i ↦ edgeCoords φ G₀ (q i))
    (fun c x ↦ ∏ i ∈ compVerts G₀ r c,
      rademacherCenteredZeroOneProd p (edgeCoords φ G₀ (q i)) x) ?_ ?_ ?_
  · intro c₁ _ c₂ _ hne
    change Disjoint ((compVerts G₀ r c₁).biUnion fun i ↦ edgeCoords φ G₀ (q i))
      ((compVerts G₀ r c₂).biUnion fun i ↦ edgeCoords φ G₀ (q i))
    rw [Finset.disjoint_left]
    intro coord h1 h2
    obtain ⟨i, hi₁, hci⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨j, hj₂, hcj⟩ := Finset.mem_biUnion.mp h2
    have hdisj_ij : Disjoint (edgeCoords φ G₀ (q i)) (edgeCoords φ G₀ (q j)) := by
      rw [disjoint_edgeCoords_iff_patternComponentEdges φ G₀ hq]
      have hi_c : (compGraph G₀ r).connectedComponentMk i = c₁ := (Finset.mem_filter.mp hi₁).2
      have hj_c : (compGraph G₀ r).connectedComponentMk j = c₂ := (Finset.mem_filter.mp hj₂).2
      have hij : i ≠ j := fun h ↦ hne (hi_c.symm.trans (h ▸ hj_c))
      by_contra hnd
      have hadj : (compGraph G₀ r).Adj i j := ⟨hij, hnd⟩
      exact hne
        (hi_c.symm.trans ((SimpleGraph.ConnectedComponent.sound hadj.reachable).trans hj_c))
    exact Finset.disjoint_left.mp hdisj_ij hci hcj
  · intro c _
    exact Finset.measurable_prod _ fun i _ ↦
      measurable_rademacherCenteredZeroOneProd p (edgeCoords φ G₀ (q i))
  · intro c _ x y hxy
    exact Finset.prod_congr rfl fun i hi ↦
      rademacherCenteredZeroOneProd_dependsOn p (edgeCoords φ G₀ (q i)) fun j hj ↦
        hxy j (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩)

private lemma prod_comp_weight_bound {k : ℕ} {W : Type v} [Fintype W] {G₀ : SimpleGraph W}
    (hG₀ : G₀ ≠ ⊥) (r : Pattern (2 * k) W) [DecidableEq (PatternQuot r)]
    [Fintype (PatternQuot r)] (n : ℕ) (hn_pos : 1 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hsum_card : ∑ c : (compGraph G₀ r).ConnectedComponent, (compVerts G₀ r c).card = 2 * k)
    (hsum_sub : ∑ c : (compGraph G₀ r).ConnectedComponent, ((compVerts G₀ r c).card - 1) =
      2 * k - Fintype.card (compGraph G₀ r).ConnectedComponent) :
    let Ψ : ℝ := sInf ((fun H : G₀.Subgraph ↦
      (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard) ''
      {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard})
    let B : ℝ := (n : ℝ) ^ Fintype.card W * p ^ G₀.edgeSet.ncard
    (n : ℝ) ^ Fintype.card (PatternQuot r) *
        (∏ c : (compGraph G₀ r).ConnectedComponent,
          p ^ (compPatternEdges G₀ r (compVerts G₀ r c)).card) ≤
      B ^ (2 * k) / Ψ ^ (2 * k - Fintype.card (compGraph G₀ r).ConnectedComponent) := by
  classical
  intro Ψ B
  have hV_cover : Fintype.card (PatternQuot r) ≤
      ∑ c : (compGraph G₀ r).ConnectedComponent, (compPatternVerts r (compVerts G₀ r c)).card := by
    have hsub : (Finset.univ : Finset (PatternQuot r)) ⊆
        Finset.univ.biUnion (fun c ↦ compPatternVerts r (compVerts G₀ r c)) := by
      intro z _
      induction z using Quotient.ind with | _ a =>
      rcases a with ⟨i, w⟩
      refine Finset.mem_biUnion.mpr
        ⟨(compGraph G₀ r).connectedComponentMk i, Finset.mem_univ _, ?_⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩
    calc Fintype.card (PatternQuot r) = (Finset.univ : Finset (PatternQuot r)).card :=
          Finset.card_univ.symm
      _ ≤ (Finset.univ.biUnion fun c ↦ compPatternVerts r (compVerts G₀ r c)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ c : (compGraph G₀ r).ConnectedComponent,
            (compPatternVerts r (compVerts G₀ r c)).card := Finset.card_biUnion_le
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hn_pow : (n : ℝ) ^ Fintype.card (PatternQuot r) ≤
      ∏ c : (compGraph G₀ r).ConnectedComponent,
        (n : ℝ) ^ (compPatternVerts r (compVerts G₀ r c)).card := by
    rw [Finset.prod_pow_eq_pow_sum Finset.univ
      (fun c ↦ (compPatternVerts r (compVerts G₀ r c)).card) (n : ℝ)]
    exact pow_le_pow_right₀ hn_ge1 hV_cover
  have hprod_le :
      ∏ c : (compGraph G₀ r).ConnectedComponent,
          ((n : ℝ) ^ (compPatternVerts r (compVerts G₀ r c)).card *
            p ^ (compPatternEdges G₀ r (compVerts G₀ r c)).card) ≤
        ∏ c : (compGraph G₀ r).ConnectedComponent,
          (B ^ (compVerts G₀ r c).card / Ψ ^ ((compVerts G₀ r c).card - 1)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun c _ ↦
      comp_pattern_bound hG₀ r c n hn_pos hp0
  have hprod_div :
      ∏ c : (compGraph G₀ r).ConnectedComponent,
          (B ^ (compVerts G₀ r c).card / Ψ ^ ((compVerts G₀ r c).card - 1)) =
        B ^ (2 * k) / Ψ ^ (2 * k - Fintype.card (compGraph G₀ r).ConnectedComponent) := by
    rw [Finset.prod_div_distrib _ _,
      Finset.prod_pow_eq_pow_sum Finset.univ (fun c ↦ (compVerts G₀ r c).card) B,
      Finset.prod_pow_eq_pow_sum Finset.univ (fun c ↦ (compVerts G₀ r c).card - 1) Ψ,
      hsum_card, hsum_sub]
  calc (n : ℝ) ^ Fintype.card (PatternQuot r) *
          (∏ c : (compGraph G₀ r).ConnectedComponent,
            p ^ (compPatternEdges G₀ r (compVerts G₀ r c)).card)
      ≤ (∏ c : (compGraph G₀ r).ConnectedComponent,
          (n : ℝ) ^ (compPatternVerts r (compVerts G₀ r c)).card) *
          (∏ c : (compGraph G₀ r).ConnectedComponent,
            p ^ (compPatternEdges G₀ r (compVerts G₀ r c)).card) := by
        gcongr
    _ = ∏ c : (compGraph G₀ r).ConnectedComponent,
          ((n : ℝ) ^ (compPatternVerts r (compVerts G₀ r c)).card *
            p ^ (compPatternEdges G₀ r (compVerts G₀ r c)).card) := by
        rw [Finset.prod_mul_distrib]
    _ ≤ ∏ c : (compGraph G₀ r).ConnectedComponent,
          (B ^ (compVerts G₀ r c).card / Ψ ^ ((compVerts G₀ r c).card - 1)) := hprod_le
    _ = B ^ (2 * k) / Ψ ^ (2 * k - Fintype.card (compGraph G₀ r).ConnectedComponent) := hprod_div

private lemma abs_sum_fiber_le_of_pattern {W : Type v} [Fintype W] {G₀ : SimpleGraph W}
    (hG₀ : G₀ ≠ ⊥) (k : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (V : Type u) [Fintype V] (hcard : Fintype.card W ≤ Fintype.card V)
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1)
    (hΨ_ge : c₀ ≤ (1 - (p : ℝ)) * sInf ((fun H : G₀.Subgraph ↦
      (Fintype.card V : ℝ) ^ H.verts.ncard * (p : ℝ) ^ H.edgeSet.ncard) ''
      {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard}))
    (r : Pattern (2 * k) W)
    [DecidablePred fun q : Fin (2 * k) → (W ↪ V) ↦ patternOf q = r] :
    let e₀ := G₀.edgeSet.ncard
    let K_comp : ℝ :=
      (2 : ℝ) ^ (2 * k * e₀ + 2 * k + 1) * ((((2 * k + 1) * e₀ : ℕ) : ℝ) + 1)
    let n := Fintype.card V
    let Ψ : ℝ := sInf ((fun H : G₀.Subgraph ↦
      (n : ℝ) ^ H.verts.ncard * (p : ℝ) ^ H.edgeSet.ncard) ''
      {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard})
    let B : ℝ := (n : ℝ) ^ Fintype.card W * (p : ℝ) ^ e₀
    |∑ q ∈ (Finset.univ : Finset (Fin (2 * k) → (W ↪ V))) with patternOf q = r,
        ∫ x, (∏ i : Fin (2 * k),
          rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ (q i)) x)
          ∂(rademacherSeqLaw (fun _ ↦ (p : ℝ)))| ≤
      K_comp ^ k * (max 1 c₀⁻¹) ^ k * ((1 - (p : ℝ)) ^ k * B ^ (2 * k) / Ψ ^ k) := by
  classical
  intro e₀ K_comp n Ψ B
  let μ := rademacherSeqLaw (fun _ : ℕ ↦ (p : ℝ))
  have hv₀_pos : 1 ≤ Fintype.card W := by
    obtain ⟨e, _⟩ := SimpleGraph.edgeSet_nonempty.mpr hG₀
    induction e using Sym2.ind with | _ w _ => exact Fintype.card_pos_iff.mpr ⟨w⟩
  have hn_pos : 1 ≤ n := hv₀_pos.trans hcard
  obtain ⟨_, _, _, hΨ_pos, _⟩ := exists_min_subgraph_weight_local hG₀ n hn_pos hp0
  have h1mp_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hK_ge1 : 1 ≤ K_comp := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k * e₀ + 2 * k + 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (((2 * k + 1) * e₀ : ℕ) : ℝ) + 1 :=
      le_add_of_nonneg_left (Nat.cast_nonneg _)
    simpa [K_comp] using mul_le_mul h1 h2 zero_le_one (by positivity)
  by_cases hsing : ∃ c : (compGraph G₀ r).ConnectedComponent, (compVerts G₀ r c).card = 1
  · obtain ⟨c₀', hc₀'⟩ := hsing
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc₀'
    have hzero : ∑ q ∈ (Finset.univ : Finset (Fin (2 * k) → (W ↪ V))) with patternOf q = r,
        ∫ x, (∏ i : Fin (2 * k),
          rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ (q i)) x) ∂μ = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [integral_prod_centered_eq_prod_comp φ G₀ hp0 hp1 q (Finset.mem_filter.mp hq).2]
      refine Finset.prod_eq_zero (Finset.mem_univ c₀') ?_
      simp only [hi₀, Finset.prod_singleton]
      exact integral_rademacherCenteredZeroOneProd hp0 hp1 _
    rw [hzero, abs_zero]
    positivity
  · push Not at hsing
    have hge2 : ∀ c : (compGraph G₀ r).ConnectedComponent, 2 ≤ (compVerts G₀ r c).card := by
      intro c
      have hpos : 1 ≤ (compVerts G₀ r c).card := Finset.card_pos.mpr (compVerts_nonempty G₀ r c)
      have hne1 := hsing c
      omega
    have hpw : ((Finset.univ : Finset (compGraph G₀ r).ConnectedComponent) :
        Set (compGraph G₀ r).ConnectedComponent).PairwiseDisjoint (compVerts G₀ r) := by
      intro c₁ _ c₂ _ hne
      change Disjoint (compVerts G₀ r c₁) (compVerts G₀ r c₂)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    have hsum_card : ∑ c : (compGraph G₀ r).ConnectedComponent, (compVerts G₀ r c).card =
      2 * k := by
      have huniv : Finset.univ.biUnion (compVerts G₀ r) = (Finset.univ : Finset (Fin (2 * k))) := by
        ext i; simp [compVerts]
      rw [← Finset.card_biUnion hpw, huniv, Finset.card_univ, Fintype.card_fin]
    set M_comp := Fintype.card (compGraph G₀ r).ConnectedComponent
    have hM_le : M_comp ≤ k := by
      have h1 : 2 * M_comp ≤
        ∑ c : (compGraph G₀ r).ConnectedComponent, (compVerts G₀ r c).card := by
        calc 2 * M_comp = ∑ _ : (compGraph G₀ r).ConnectedComponent, 2 := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
          _ ≤ ∑ c : (compGraph G₀ r).ConnectedComponent, (compVerts G₀ r c).card :=
              Finset.sum_le_sum fun c _ ↦ hge2 c
      omega
    have hsum_sub :
        ∑ c : (compGraph G₀ r).ConnectedComponent, ((compVerts G₀ r c).card - 1) =
          2 * k - M_comp := by
      have hadd : (∑ c : (compGraph G₀ r).ConnectedComponent, ((compVerts G₀ r c).card - 1)) +
          M_comp = 2 * k := by
        calc (∑ c : (compGraph G₀ r).ConnectedComponent, ((compVerts G₀ r c).card - 1)) + M_comp
            = ∑ c : (compGraph G₀ r).ConnectedComponent, ((compVerts G₀ r c).card - 1 + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
          _ = ∑ c : (compGraph G₀ r).ConnectedComponent, (compVerts G₀ r c).card :=
              Finset.sum_congr rfl fun c _ ↦ Nat.sub_add_cancel (by have := hge2 c; omega)
          _ = 2 * k := hsum_card
      omega
    have hq_bound (q : Fin (2 * k) → (W ↪ V)) (hq : patternOf q = r) :
        |∫ x, (∏ i : Fin (2 * k),
            rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ (q i)) x) ∂μ| ≤
          K_comp ^ M_comp * (1 - (p : ℝ)) ^ M_comp *
            ∏ c : (compGraph G₀ r).ConnectedComponent,
              (p : ℝ) ^ (compPatternEdges G₀ r (compVerts G₀ r c)).card := by
      rw [integral_prod_centered_eq_prod_comp φ G₀ hp0 hp1 q hq, Finset.abs_prod]
      have hprod_le :
          ∏ c : (compGraph G₀ r).ConnectedComponent,
              |∫ x, (∏ i ∈ compVerts G₀ r c,
                rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ (q i)) x) ∂μ| ≤
            ∏ c : (compGraph G₀ r).ConnectedComponent,
              (K_comp * (1 - (p : ℝ)) *
                (p : ℝ) ^ (compPatternEdges G₀ r (compVerts G₀ r c)).card) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun c _ ↦ by
          have hSc : (compVerts G₀ r c).card ≤ 2 * k := by
            simpa [Fintype.card_fin] using Finset.card_le_univ (compVerts G₀ r c)
          have h1 := abs_integral_prod_centered_le hp0 hp1 (by have := hge2 c; omega) hSc
            (fun i ↦ edgeCoords φ G₀ (q i)) (fun i _ ↦ card_edgeCoords φ G₀ (q i))
          rwa [card_biUnion_edgeCoords_subset_eq φ G₀ hq] at h1
      refine hprod_le.trans_eq ?_
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, M_comp]
    have hprod_bound := prod_comp_weight_bound hG₀ r n hn_pos hp0 hsum_card hsum_sub
    have hinv_le : ((1 - (p : ℝ)) * Ψ)⁻¹ ^ (k - M_comp) ≤ (max 1 c₀⁻¹) ^ k := by
      have h1 : ((1 - (p : ℝ)) * Ψ)⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ hΨ_ge
      have h2 : ((1 - (p : ℝ)) * Ψ)⁻¹ ≤ max 1 c₀⁻¹ := h1.trans (le_max_right _ _)
      have h3 : 0 ≤ ((1 - (p : ℝ)) * Ψ)⁻¹ := by positivity
      calc ((1 - (p : ℝ)) * Ψ)⁻¹ ^ (k - M_comp)
          ≤ (max 1 c₀⁻¹) ^ (k - M_comp) := pow_le_pow_left₀ h3 h2 _
        _ ≤ (max 1 c₀⁻¹) ^ k := pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le k M_comp)
    have hK_pow : K_comp ^ M_comp ≤ K_comp ^ k := pow_le_pow_right₀ hK_ge1 hM_le
    have hrew : (1 - (p : ℝ)) ^ M_comp * (B ^ (2 * k) / Ψ ^ (2 * k - M_comp)) =
        ((1 - (p : ℝ)) * Ψ)⁻¹ ^ (k - M_comp) * ((1 - (p : ℝ)) ^ k * B ^ (2 * k) / Ψ ^ k) :=
      comp_factor_rew h1mp_pos.ne' hΨ_pos.ne' hM_le
    set E_prod : ℝ := ∏ c : (compGraph G₀ r).ConnectedComponent,
      (p : ℝ) ^ (compPatternEdges G₀ r (compVerts G₀ r c)).card
    have _hE_prod_nn : 0 ≤ E_prod := Finset.prod_nonneg fun _ _ ↦ pow_nonneg hp0.le _
    calc |∑ q ∈ (Finset.univ : Finset (Fin (2 * k) → (W ↪ V))) with patternOf q = r,
            ∫ x, (∏ i : Fin (2 * k),
              rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ (q i)) x) ∂μ|
        ≤ ∑ q ∈ (Finset.univ : Finset (Fin (2 * k) → (W ↪ V))) with patternOf q = r,
            |∫ x, (∏ i : Fin (2 * k),
              rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ (q i)) x) ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin (2 * k) → (W ↪ V))) with patternOf q = r,
            (K_comp ^ M_comp * (1 - (p : ℝ)) ^ M_comp * E_prod) :=
          Finset.sum_le_sum fun q hq ↦ hq_bound q (Finset.mem_filter.mp hq).2
      _ = ((Finset.univ.filter fun q : Fin (2 * k) → (W ↪ V) ↦ patternOf q = r).card : ℝ) *
            (K_comp ^ M_comp * (1 - (p : ℝ)) ^ M_comp * E_prod) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ Fintype.card (PatternQuot r) *
            (K_comp ^ M_comp * (1 - (p : ℝ)) ^ M_comp * E_prod) := by
          gcongr; exact card_patternFiber_le r
      _ = K_comp ^ M_comp * (1 - (p : ℝ)) ^ M_comp *
            ((n : ℝ) ^ Fintype.card (PatternQuot r) * E_prod) := by ring
      _ ≤ K_comp ^ M_comp * (1 - (p : ℝ)) ^ M_comp * (B ^ (2 * k) / Ψ ^ (2 * k - M_comp)) := by
          gcongr
      _ = K_comp ^ M_comp * ((1 - (p : ℝ)) * Ψ)⁻¹ ^ (k - M_comp) *
            ((1 - (p : ℝ)) ^ k * B ^ (2 * k) / Ψ ^ k) := by
          rw [mul_assoc, hrew, ← mul_assoc]
      _ ≤ K_comp ^ k * (max 1 c₀⁻¹) ^ k * ((1 - (p : ℝ)) ^ k * B ^ (2 * k) / Ψ ^ k) := by
          have _hD_nn : 0 ≤ (1 - (p : ℝ)) ^ k * B ^ (2 * k) / Ψ ^ k := by positivity
          gcongr

/-- **Ruciński's uniform even-moment bound**: for any nonempty finite graph `G₀`, integer `k`,
and threshold `c₀ > 0`, there is `M > 0` (depending only on `G₀`, `k`, and `c₀`) such that the
`(2 * k)`-th moment of `subgraphWalshNormalized φ p G₀` under `rademacherSeqLaw (fun _ ↦ (p : ℝ))`
is at most `M` whenever `|W| ≤ |V|`, `p ∈ (0, 1)`, and `c₀ ≤ (1 - p) * Ψ(G₀, |V|, p)`. -/
theorem exists_integral_subgraphWalshNormalized_pow_even_le {W : Type v} [Fintype W]
    {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥) (k : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ M > 0, ∀ (V : Type u) [Fintype V], Fintype.card W ≤ Fintype.card V →
      ∀ (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (p : unitInterval),
        0 < (p : ℝ) → (p : ℝ) < 1 →
        c₀ ≤ (1 - (p : ℝ)) * sInf ((fun H : G₀.Subgraph ↦
          (Fintype.card V : ℝ) ^ H.verts.ncard * (p : ℝ) ^ H.edgeSet.ncard) ''
          {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard}) →
        ∫ x, (subgraphWalshNormalized φ p G₀ x) ^ (2 * k)
          ∂(rademacherSeqLaw (fun _ ↦ (p : ℝ))) ≤ M := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | _
  · refine ⟨1, zero_lt_one, fun V _ _ φ p hp0 hp1 _ ↦ ?_⟩
    have _ := isProbabilityMeasure_rademacherSeqMeasure fun _ : ℕ ↦ ⟨hp0.le, hp1.le⟩
    simp
  · obtain ⟨c_v, hc_v_pos, hc_v⟩ := exists_variance_copyCount_ge.{u, v} hG₀
    have hv₀_pos : 1 ≤ Fintype.card W := by
      obtain ⟨e, _⟩ := SimpleGraph.edgeSet_nonempty.mpr hG₀
      induction e using Sym2.ind with | _ w _ => exact Fintype.card_pos_iff.mpr ⟨w⟩
    let e₀ := G₀.edgeSet.ncard
    let a : ℝ := (Nat.card (G₀ ≃g G₀) : ℝ)
    have ha_pos : 0 < a := Nat.cast_pos.mpr
      (Nat.card_pos_iff.mpr ⟨⟨Iso.refl⟩, Finite.of_injective _ DFunLike.coe_injective⟩)
    let K_comp : ℝ :=
      (2 : ℝ) ^ (2 * k * e₀ + 2 * k + 1) * ((((2 * k + 1) * e₀ : ℕ) : ℝ) + 1)
    let M : ℝ := ((Fintype.card (Pattern (2 * k) W) : ℝ) + 1) *
      (K_comp ^ k * (max 1 c₀⁻¹) ^ k / (a ^ 2 * c_v) ^ k)
    refine ⟨M, by positivity, ?_⟩
    intro V _ hcard φ p hp0 hp1 hΨ_ge
    let p_seq : ℕ → ℝ := fun _ ↦ (p : ℝ)
    let μ := rademacherSeqLaw p_seq
    have hpIcc : ∀ _ : ℕ, (p : ℝ) ∈ Set.Icc 0 1 := fun _ ↦ ⟨hp0.le, hp1.le⟩
    have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
    set n := Fintype.card V
    have hn_pos : 1 ≤ n := hv₀_pos.trans hcard
    set Ψ : ℝ := sInf ((fun H : G₀.Subgraph ↦
      (n : ℝ) ^ H.verts.ncard * (p : ℝ) ^ H.edgeSet.ncard) ''
      {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard})
    obtain ⟨_, _, _, hΨ_pos, _⟩ := exists_min_subgraph_weight_local hG₀ n hn_pos hp0
    set B : ℝ := (n : ℝ) ^ Fintype.card W * (p : ℝ) ^ e₀
    have _h1mp_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    have _hB_pos : 0 < B := by
      have _hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos; positivity
    set var_G := Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)]
    have hvar_ge : c_v * (1 - (p : ℝ)) * (B ^ 2 / Ψ) ≤ var_G := hc_v V hcard p hp0 hp1
    have hvar_pos : 0 < var_G := lt_of_lt_of_le (by positivity) hvar_ge
    set σ := Real.sqrt var_G
    have hσ_sq : σ ^ 2 = var_G := Real.sq_sqrt hvar_pos.le
    have haσ_sq_ge : (a ^ 2 * c_v) * ((1 - (p : ℝ)) * B ^ 2 / Ψ) ≤ (a * σ) ^ 2 := by
      rw [show (a * σ) ^ 2 = a ^ 2 * var_G by rw [mul_pow, hσ_sq]]
      calc (a ^ 2 * c_v) * ((1 - (p : ℝ)) * B ^ 2 / Ψ)
          = a ^ 2 * (c_v * (1 - (p : ℝ)) * (B ^ 2 / Ψ)) := by ring
        _ ≤ a ^ 2 * var_G := by gcongr
    have hdenom_ge : (a ^ 2 * c_v) ^ k * ((1 - (p : ℝ)) ^ k * B ^ (2 * k) / Ψ ^ k) ≤
        ((a * σ) ^ 2) ^ k := by
      have hpow := pow_le_pow_left₀ (by positivity) haσ_sq_ge k
      refine le_trans (le_of_eq ?_) hpow
      symm
      rw [mul_pow]
      congr 1
      rw [div_pow, mul_pow, ← pow_mul]
    have hdenom_pos : 0 < (a ^ 2 * c_v) ^ k * ((1 - (p : ℝ)) ^ k * B ^ (2 * k) / Ψ ^ k) := by
      positivity
    have hwalsh (x : ℕ → ℝ) :
        (subgraphWalshNormalized φ p G₀ x) ^ (2 * k) =
          (((a * σ) ^ 2) ^ k)⁻¹ *
            ∑ q : Fin (2 * k) → (W ↪ V),
              ∏ i : Fin (2 * k),
                rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ (q i)) x := by
      have hbase : subgraphWalshNormalized φ p G₀ x =
          (a * σ)⁻¹ * ∑ f : W ↪ V,
            rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ f) x := by
        rw [subgraphWalshNormalized_apply]
        exact congrArg (_ * ·) (Finset.sum_congr rfl fun f _ ↦ by
          rw [rademacherCenteredZeroOneProd_eq_sub, rademacherZeroOneProd_apply, card_edgeCoords])
      rw [hbase, mul_pow, inv_pow, pow_mul, Fintype.sum_pow]
    simp_rw [hwalsh]
    rw [integral_const_mul,
      integral_finsetSum _ fun q _ ↦
        integrable_prod_rademacherCenteredZeroOneProd hp0 hp1 Finset.univ
          (fun i ↦ edgeCoords φ G₀ (q i))]
    have hsum_le :
        ∑ q : Fin (2 * k) → (W ↪ V),
            ∫ x, (∏ i : Fin (2 * k),
              rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ (q i)) x) ∂μ ≤
          ((Fintype.card (Pattern (2 * k) W) : ℝ) + 1) *
            (K_comp ^ k * (max 1 c₀⁻¹) ^ k * ((1 - (p : ℝ)) ^ k * B ^ (2 * k) / Ψ ^ k)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Pattern (2 * k) W)))
        (g := patternOf (V := V)) (fun _ _ ↦ Finset.mem_univ _)]
      calc ∑ r : Pattern (2 * k) W,
              ∑ q ∈ (Finset.univ : Finset (Fin (2 * k) → (W ↪ V))) with patternOf q = r,
                ∫ x, (∏ i : Fin (2 * k),
                  rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ (q i)) x) ∂μ
          ≤ ∑ r : Pattern (2 * k) W,
              |∑ q ∈ (Finset.univ : Finset (Fin (2 * k) → (W ↪ V))) with patternOf q = r,
                ∫ x, (∏ i : Fin (2 * k),
                  rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ (q i)) x) ∂μ| :=
            Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ ≤ ∑ _ : Pattern (2 * k) W,
              (K_comp ^ k * (max 1 c₀⁻¹) ^ k * ((1 - (p : ℝ)) ^ k * B ^ (2 * k) / Ψ ^ k)) :=
            Finset.sum_le_sum fun r _ ↦
              abs_sum_fiber_le_of_pattern hG₀ k hc₀ V hcard φ p hp0 hp1 hΨ_ge r
        _ = (Fintype.card (Pattern (2 * k) W) : ℝ) *
              (K_comp ^ k * (max 1 c₀⁻¹) ^ k * ((1 - (p : ℝ)) ^ k * B ^ (2 * k) / Ψ ^ k)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ((Fintype.card (Pattern (2 * k) W) : ℝ) + 1) *
              (K_comp ^ k * (max 1 c₀⁻¹) ^ k * ((1 - (p : ℝ)) ^ k * B ^ (2 * k) / Ψ ^ k)) := by
            gcongr; linarith
    have hinv_le : (((a * σ) ^ 2) ^ k)⁻¹ ≤
        ((a ^ 2 * c_v) ^ k * ((1 - (p : ℝ)) ^ k * B ^ (2 * k) / Ψ ^ k))⁻¹ :=
      inv_anti₀ hdenom_pos hdenom_ge
    calc (((a * σ) ^ 2) ^ k)⁻¹ *
            ∑ q : Fin (2 * k) → (W ↪ V),
              ∫ x, (∏ i : Fin (2 * k),
                rademacherCenteredZeroOneProd (p : ℝ) (edgeCoords φ G₀ (q i)) x) ∂μ
        ≤ (((a * σ) ^ 2) ^ k)⁻¹ *
            (((Fintype.card (Pattern (2 * k) W) : ℝ) + 1) *
              (K_comp ^ k * (max 1 c₀⁻¹) ^ k * ((1 - (p : ℝ)) ^ k * B ^ (2 * k) / Ψ ^ k))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ ((a ^ 2 * c_v) ^ k * ((1 - (p : ℝ)) ^ k * B ^ (2 * k) / Ψ ^ k))⁻¹ *
            (((Fintype.card (Pattern (2 * k) W) : ℝ) + 1) *
              (K_comp ^ k * (max 1 c₀⁻¹) ^ k * ((1 - (p : ℝ)) ^ k * B ^ (2 * k) / Ψ ^ k))) :=
          mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = M := by
          set D := (1 - (p : ℝ)) ^ k * B ^ (2 * k) / Ψ ^ k
          have h1 : (a ^ 2 * c_v) ^ k ≠ 0 := by positivity
          have h2 : D ≠ 0 := by positivity
          dsimp only [M]
          field_simp [h1, h2]

end PaperLib.SimpleGraph

end
