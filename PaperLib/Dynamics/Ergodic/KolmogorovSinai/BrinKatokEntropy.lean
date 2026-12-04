module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ErgodicDisintegration
public import PaperLib.Dynamics.TopologicalEntropy.Metric
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ErgodicEntropyDisintegration
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.SmallBoundaryPartition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Discrete-Time Brin–Katok Local Entropy Theorem

This module establishes the discrete-time Brin–Katok local entropy theorem on compact metric
Borel probability spaces: for a $\mu$-preserving transformation $T : X \to X$, the exponential
decay rate of Bowen ball measures $\mu(B_n^T(\omega, \varepsilon))$ converges $\mu$-almost
everywhere as $\varepsilon \to 0^+$ to the ergodic-component Kolmogorov–Sinai entropy
$h_{\kappa_{\mu, T}(\omega)}(T)$.

## Main results

- `MeasureTheory.MeasurePreserving.ae_limsup_bowenBall_brinKatok_le`:
  upper bound $\limsup_{n \to \infty} n^{-1}(-\log \mu(B_n^T(\omega, \varepsilon))) \le
  h_{\kappa_{\mu, T}(\omega)}(T, P)$ when all atoms of $P$ have diameter $< \varepsilon$.
- `MeasureTheory.MeasurePreserving.ae_le_liminf_bowenBall_brinKatok_of_finpartition`:
  lower bound $c - \eta \le \liminf_{n \to \infty} n^{-1}(-\log \mu(B_n^T(\omega, \varepsilon)))$
  for small $\varepsilon > 0$ whenever $c \le h_{\kappa_{\mu, T}(\omega)}(T, P)$.
- `MeasureTheory.MeasurePreserving.ae_tendsto_liminf_bowenBall_kolmogorovSinaiEntropy` and
  `MeasureTheory.MeasurePreserving.ae_tendsto_limsup_bowenBall_kolmogorovSinaiEntropy`:
  $\lim_{\varepsilon \to 0^+} \liminf_{n \to \infty} =
  \lim_{\varepsilon \to 0^+} \limsup_{n \to \infty} = h_{\kappa_{\mu, T}(\omega)}(T)$
  for $\mu$-a.e. $\omega$.
-/

public section

open Filter Finset Function Set
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

section GeneralHelpers

private lemma measureReal_biUnion_finset_le' {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) :=
  measureReal_biUnion_finset_le s f

private lemma ae_notMem_of_summable_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : ℕ → Set Ω}
    (hsum : Summable fun n : ℕ ↦ μ.real (E n)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ω ∉ E n := by
  refine ae_eventually_notMem <| ne_top_of_le_ne_top
    (b := ENNReal.ofReal (∑' n : ℕ, μ.real (E n))) ENNReal.ofReal_ne_top ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
  exact _root_.tsum_le_tsum fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top μ _)).ge

private lemma tendsto_nhdsWithin_Ioi_of_antitone_EReal {f : ℝ → EReal} (hf : Antitone f) :
    Tendsto f (𝓝[>] 0) (𝓝 (⨆ (ε : ℝ) (_ : 0 < ε), f ε)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨ε₀, hlt1⟩ := lt_iSup_iff.mp ha; obtain ⟨hε₀, ha_lt⟩ := lt_iSup_iff.mp hlt1
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε; exact ha_lt.trans_le (hf hε.2.le)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ f r) ε hε).trans_lt hb

private lemma tendsto_limsup_nhdsGT_of_tendsto_liminf {f g : ℝ → EReal} {L : EReal}
    (hf_lim : Tendsto f (𝓝[>] 0) (𝓝 L)) (hfg : ∀ ε : ℝ, 0 < ε → f ε ≤ g ε)
    (hg_anti : Antitone g) (hg_sup : (⨆ (ε : ℝ) (_ : 0 < ε), g ε) ≤ L) :
    Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have hle : L ≤ ⨆ (ε : ℝ) (_ : 0 < ε), g ε := by
    refine le_of_tendsto_of_tendsto hf_lim (tendsto_nhdsWithin_Ioi_of_antitone_EReal hg_anti) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε; exact hfg ε hε
  simpa only [le_antisymm hg_sup hle] using tendsto_nhdsWithin_Ioi_of_antitone_EReal hg_anti

private lemma exists_mem_part {X : Type*} (P : Finpartition (Set.univ : Set X)) (x : X) :
    ∃ A ∈ P.parts, x ∈ A := by
  have huniv : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (huniv.symm ▸ Set.mem_univ x); exact ⟨A, hA, hxA⟩

private lemma antitone_bowenBall_rate {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (T : X → X) (μ : Measure X) (ω : X) (n : ℕ) :
    Antitone fun ε : ℝ ↦ ENNReal.log (μ (Dynamics.bowenBall T n ω ε))⁻¹ / (n : EReal) :=
  fun _ _ hε ↦ EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg n))
    (ENNReal.log_monotone (ENNReal.inv_le_inv.mpr (measure_mono fun _ hy k hk ↦
      (Dynamics.mem_bowenBall_iff.mp hy k hk).trans_le hε)))

private lemma ennreal_log_inv_eq_coe_neg_log {x : ℝ≥0∞} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ENNReal.log x⁻¹ = ((-Real.log x.toReal : ℝ) : EReal) := by
  rw [ENNReal.log_inv, ENNReal.log_pos_real hx0.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hx1),
    ← EReal.coe_neg]

private lemma sum_range_choose_mul_pow_le_exp {γ M : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM : 1 ≤ M) (n : ℕ) :
    (∑ m ∈ Finset.range (⌊γ * (n : ℝ)⌋₊ + 1), (n.choose m : ℝ) * M ^ m) ≤
      Real.exp ((n : ℝ) * (Real.log (1 + γ) + γ * Real.log M + Real.negMulLog γ)) := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM; let r : ℝ := γ / M
  have hr_pos : 0 < r := div_pos hγ0 hM_pos
  have hr_le1 : r ≤ 1 := (div_le_one hM_pos).mpr (hγ1.trans hM)
  have hsub_range : Finset.range (⌊γ * (n : ℝ)⌋₊ + 1) ⊆ Finset.range (n + 1) := fun m hm ↦ by
    rw [Finset.mem_range] at hm ⊢
    have hfl : ⌊γ * (n : ℝ)⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
    omega
  have hsum_le : r ^ (γ * (n : ℝ)) *
      (∑ m ∈ Finset.range (⌊γ * (n : ℝ)⌋₊ + 1), (n.choose m : ℝ) * M ^ m) ≤ (1 + γ) ^ n := by
    rw [Finset.mul_sum]
    calc ∑ m ∈ Finset.range (⌊γ * (n : ℝ)⌋₊ + 1), r ^ (γ * (n : ℝ)) * ((n.choose m : ℝ) * M ^ m)
        ≤ ∑ m ∈ Finset.range (⌊γ * (n : ℝ)⌋₊ + 1), (r * M) ^ m * (n.choose m : ℝ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_le : (m : ℝ) ≤ γ * (n : ℝ) :=
            (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans
              (Nat.floor_le (by positivity))
          have hrpow : r ^ (γ * (n : ℝ)) ≤ r ^ m := by
            rw [← Real.rpow_natCast r m]; exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 hm_le
          exact (mul_le_mul_of_nonneg_right hrpow (by positivity)).trans_eq (by rw [mul_pow]; ring)
      _ ≤ ∑ m ∈ Finset.range (n + 1), (r * M) ^ m * (n.choose m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ by positivity
      _ = (1 + γ) ^ n := by
          have hrM : r * M = γ := div_mul_cancel₀ γ hM_pos.ne'
          simpa only [hrM, one_pow, mul_one, add_comm] using (add_pow γ (1 : ℝ) n).symm
  refine ((le_div_iff₀' (Real.rpow_pos_of_pos hr_pos _)).mpr hsum_le).trans_eq ?_
  rw [Real.rpow_def_of_pos hr_pos, Real.log_div hγ0.ne' hM_pos.ne',
    ← Real.rpow_natCast (1 + γ) n, Real.rpow_def_of_pos (by linarith), ← Real.exp_sub]
  congr 1; simp only [Real.negMulLog]; ring

end GeneralHelpers

section DiscreteBrinKatok

private lemma exists_finset_isMetricSeparated_and_isMetricSpanning
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X → X) (F : Set X) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset X, (S : Set X) ⊆ F ∧
      Dynamics.IsMetricSeparated T F n ε S ∧ Dynamics.IsMetricSpanning T F n ε S := by
  classical
  obtain ⟨U, hU_fin, hU_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ (X := X)).totallyBounded (ε / 2) (half_pos hε)
  have : Fintype U := hU_fin.fintype; have hex_u (y : X) : ∃ u : U, dist y u.1 < ε / 2 := by
    obtain ⟨u, huU, hyu⟩ := Set.mem_iUnion₂.mp (hU_cov (Set.mem_univ y))
    exact ⟨⟨u, huU⟩, Metric.mem_ball.mp hyu⟩
  let pickU : X → U := fun y ↦ (hex_u y).choose
  let code : X → (Fin n → U) := fun x j ↦ pickU (T^[j.1] x)
  have hcode_inj {s : Finset X} (hs : Dynamics.IsMetricSeparated T F n ε s) :
      Set.InjOn code (s : Set X) := by
    intro x hx y hy hxy; by_contra hne
    obtain ⟨j, hj, hge⟩ := (Dynamics.isMetricSeparated_iff.mp hs).2 hx hy hne
    have hsame : pickU (T^[j] x) = pickU (T^[j] y) := congrFun hxy ⟨j, hj⟩
    have hd1 := (hex_u (T^[j] x)).choose_spec
    have hd2 : dist (T^[j] y) (pickU (T^[j] x)).1 < ε / 2 := hsame ▸ (hex_u (T^[j] y)).choose_spec
    linarith [dist_triangle_right (T^[j] x) (T^[j] y) (pickU (T^[j] x)).1]
  let cards : Set ℕ := Finset.card '' {s : Finset X | Dynamics.IsMetricSeparated T F n ε s}
  have hcards_ne : cards.Nonempty :=
    ⟨0, ∅, Dynamics.isMetricSeparated_iff.mpr ⟨by simp, by simp⟩, Finset.card_empty⟩
  have hcards_bdd : BddAbove cards := ⟨Fintype.card (Fin n → U), by
    rintro _ ⟨s, hs, rfl⟩
    exact Finset.card_le_card_of_injOn code (fun _ _ ↦ Finset.mem_univ _) (hcode_inj hs)⟩
  obtain ⟨S, hS_sep, hS_max⟩ := Nat.sSup_mem hcards_ne hcards_bdd
  have hS_sub : (S : Set X) ⊆ F := (Dynamics.isMetricSeparated_iff.mp hS_sep).1
  refine ⟨S, hS_sub, hS_sep, fun y hy ↦ ?_⟩; by_contra hfar; push Not at hfar
  have hfar' : ∀ x ∈ S, ∃ j < n, ε ≤ dist (T^[j] y) (T^[j] x) := fun x hxS ↦ by
    have h := hfar x hxS; rw [Dynamics.mem_bowenBall_iff] at h; push Not at h; exact h
  have hy_notMem : y ∉ S := fun hyS ↦ by
    obtain ⟨j, _, hge⟩ := hfar' y hyS; rw [dist_self] at hge; linarith
  have hins_sep : Dynamics.IsMetricSeparated T F n ε ((insert y S : Finset X) : Set X) := by
    rw [Dynamics.isMetricSeparated_iff, Finset.coe_insert]
    refine ⟨Set.insert_subset hy hS_sub, fun a ha b hb hab ↦ ?_⟩
    rcases Set.mem_insert_iff.mp ha with rfl | haS <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbS
    · exact absurd rfl hab
    · exact hfar' b hbS
    · obtain ⟨j, hj, hge⟩ := hfar' a haS; exact ⟨j, hj, by rwa [dist_comm]⟩
    · exact (Dynamics.isMetricSeparated_iff.mp hS_sep).2 haS hbS hab
  have hle_sup : (insert y S).card ≤ sSup cards := le_csSup hcards_bdd ⟨insert y S, hins_sep, rfl⟩
  rw [← hS_max, Finset.card_insert_of_notMem hy_notMem] at hle_sup; omega

private lemma mem_part_dynamicalRefinement_of_forall_mem_same_part
    {X : Type*} (T : X → X) (P : Finpartition (Set.univ : Set X)) :
    ∀ (n : ℕ) {A B : Set X}, A ∈ (P.dynamicalRefinement T n).parts →
      B ∈ (P.dynamicalRefinement T n).parts →
      ∀ {x y : X}, x ∈ A → y ∈ B →
      (∀ j < n, ∃ C ∈ P.parts, T^[j] x ∈ C ∧ T^[j] y ∈ C) → A = B
  | 0, _, _, hA, hB, _, _, _, _, _ =>
      Finpartition.parts_top_subsingleton (Set.univ : Set X) hA hB
  | n + 1, A, B, hA, hB, x, y, hxA, hyB, hsame => by
      rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf] at hA hB
      obtain ⟨_, hA'⟩ := Finset.mem_erase.mp hA
      obtain ⟨⟨C₁, D₁⟩, hCD₁, rfl⟩ := Finset.mem_image.mp hA'
      obtain ⟨hC₁, hD₁⟩ := Finset.mem_product.mp hCD₁; obtain ⟨_, hB'⟩ := Finset.mem_erase.mp hB
      obtain ⟨⟨C₂, D₂⟩, hCD₂, rfl⟩ := Finset.mem_image.mp hB'
      obtain ⟨hC₂, hD₂⟩ := Finset.mem_product.mp hCD₂
      obtain ⟨C₀, hC₀, hxC₀, hyC₀⟩ := hsame 0 (Nat.zero_lt_succ n)
      simp only [Function.iterate_zero, id_eq] at hxC₀ hyC₀; have hC₁_eq : C₁ = C₀ :=
        by_contra fun hne ↦ Set.disjoint_left.mp (P.disjoint hC₁ hC₀ hne) hxA.1 hxC₀
      have hC₂_eq : C₂ = C₀ :=
        by_contra fun hne ↦ Set.disjoint_left.mp (P.disjoint hC₂ hC₀ hne) hyB.1 hyC₀
      obtain ⟨_, E₁, hE₁, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD₁
      obtain ⟨_, E₂, hE₂, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD₂
      have hE_eq := mem_part_dynamicalRefinement_of_forall_mem_same_part T P n hE₁ hE₂
        hxA.2 hyB.2 fun j hj ↦ by
          obtain ⟨C, hC, hxC, hyC⟩ := hsame (j + 1) (Nat.succ_lt_succ hj)
          rw [Function.iterate_succ_apply] at hxC hyC; exact ⟨C, hC, hxC, hyC⟩
      rw [hC₁_eq, hC₂_eq, hE_eq]

private noncomputable def visitCount {X : Type*} (T : X → X) (E : Set X) (n : ℕ)
    (x : X) : ℕ := by
  classical exact ((Finset.range n).filter fun j ↦ T^[j] x ∈ E).card

private noncomputable def hitAtomCard {X : Type*} (T : X → X)
    (P : Finpartition (Set.univ : Set X)) (n : ℕ) (S : Set X) : ℕ := by
  classical exact ((P.dynamicalRefinement T n).parts.filter fun A ↦ (A ∩ S).Nonempty).card

private lemma measurable_visitCount {X : Type*} [MeasurableSpace X]
    {T : X → X} (hT : Measurable T) {E : Set X} (hE : MeasurableSet E) (n : ℕ) :
    Measurable (visitCount T E n) := by
  classical
  have heq : visitCount T E n =
      fun ω : X ↦ ∑ j ∈ Finset.range n, if T^[j] ω ∈ E then 1 else 0 := by
    ext ω; dsimp only [visitCount]; rw [Finset.card_filter]
  rw [heq]; exact Finset.measurable_sum (Finset.range n) fun j _ ↦
    Measurable.ite (hT.iterate j hE) measurable_const measurable_const

private lemma birkhoffAverage_indicator_eq_visitCount {X : Type*}
    (T : X → X) (E : Set X) (n : ℕ) (ω : X) :
    birkhoffAverage ℝ T (E.indicator fun _ ↦ (1 : ℝ)) n ω =
      (visitCount T E n ω : ℝ) / (n : ℝ) := by
  classical
  rw [birkhoffAverage, birkhoffSum, visitCount, Finset.card_filter, Nat.cast_sum, smul_eq_mul,
    div_eq_inv_mul]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjE : T^[j] ω ∈ E <;> simp [hjE]

private lemma card_atoms_inter_bowenBall_le_hamming
    {X : Type*} [MetricSpace X] (T : X → X) {P : Finpartition (Set.univ : Set X)}
    {K : Set X → Set X} {r₀ : ℝ} (hK_sub : ∀ C ∈ P.parts, K C ⊆ C)
    (hK_sep : ∀ C₁ ∈ P.parts, ∀ C₂ ∈ P.parts, C₁ ≠ C₂ → ∀ z ∈ K C₁, ∀ w ∈ K C₂, r₀ ≤ dist z w)
    {ε γ : ℝ} (hε_lt : ε < r₀) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {n : ℕ} {x : X}
    (hvisit_x : visitCount T (⋃ C ∈ P.parts, K C)ᶜ n x ≤ ⌊(γ / 2) * (n : ℝ)⌋₊) :
    (hitAtomCard T P n (Dynamics.bowenBall T n x ε ∩
      {y : X | visitCount T (⋃ C ∈ P.parts, K C)ᶜ n y ≤ ⌊(γ / 2) * (n : ℝ)⌋₊}) : ℝ) ≤
      Real.exp ((n : ℝ) * (Real.log (1 + γ) + γ * Real.log (max 2 P.parts.card : ℝ) +
        Real.negMulLog γ)) := by
  classical
  let E : Set X := (⋃ C ∈ P.parts, K C)ᶜ; let M : ℕ := max 2 P.parts.card
  let ePart : P.parts ↪ Fin M :=
    P.parts.equivFin.toEmbedding.trans (Fin.castLEEmb (le_max_right 2 P.parts.card))
  let atomOf : X → P.parts := fun z ↦
    ⟨(exists_mem_part P z).choose, (exists_mem_part P z).choose_spec.1⟩
  have hatomOf_mem (z : X) : z ∈ (atomOf z).1 := (exists_mem_part P z).choose_spec.2
  let sym : X → Fin M := fun z ↦ ePart (atomOf z)
  let w₀ : Fin n → Fin M := fun j ↦ sym (T^[j.1] x)
  let goodY : Set X := Dynamics.bowenBall T n x ε ∩
    {y : X | visitCount T E n y ≤ ⌊(γ / 2) * (n : ℝ)⌋₊}
  let 𝒜 := (P.dynamicalRefinement T n).parts.filter fun A ↦ (A ∩ goodY).Nonempty
  have hhit_eq : hitAtomCard T P n goodY = 𝒜.card :=
    congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl)
  let wit : 𝒜 → X := fun A ↦ (Finset.mem_filter.mp A.2).2.choose
  have hwit_spec (A : 𝒜) := (Finset.mem_filter.mp A.2).2.choose_spec
  let code : 𝒜 → (Fin n → Fin M) := fun A j ↦ sym (T^[j.1] (wit A))
  have hcode_inj : Function.Injective code := fun A B hAB ↦ Subtype.ext <|
    mem_part_dynamicalRefinement_of_forall_mem_same_part T P n
      (Finset.mem_filter.mp A.2).1 (Finset.mem_filter.mp B.2).1
      (hwit_spec A).1 (hwit_spec B).1 fun j hj ↦ by
        have ha : atomOf (T^[j] (wit A)) = atomOf (T^[j] (wit B)) :=
          ePart.injective (congrFun hAB ⟨j, hj⟩)
        exact ⟨(atomOf _).1, (atomOf _).2, hatomOf_mem _, ha ▸ hatomOf_mem _⟩
  let supp : (Fin n → Fin M) → Finset (Fin n) := fun w ↦
    (Finset.univ : Finset (Fin n)).filter fun j ↦ w j ≠ w₀ j
  let H : Finset (Fin n → Fin M) :=
    (Finset.univ : Finset (Fin n → Fin M)).filter fun w ↦ (supp w).card ≤ ⌊γ * (n : ℝ)⌋₊
  have hcode_mem_H (A : 𝒜) : code A ∈ H := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hD_sub : (supp (code A)).image (fun j : Fin n ↦ j.1) ⊆
        ((Finset.range n).filter fun i ↦ T^[i] x ∈ E) ∪
          ((Finset.range n).filter fun i ↦ T^[i] (wit A) ∈ E) := by
      intro i hi; obtain ⟨j, hjD, rfl⟩ := Finset.mem_image.mp hi
      rw [Finset.mem_filter] at hjD; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hxE : T^[j.1] x ∈ E
      · exact Or.inl ⟨Finset.mem_range.mpr j.2, hxE⟩
      · refine Or.inr ⟨Finset.mem_range.mpr j.2, ?_⟩; by_contra hy_notE
        obtain ⟨Cx, hCx, hxKC⟩ := Set.mem_iUnion₂.mp (Set.notMem_compl_iff.mp hxE)
        obtain ⟨Cy, hCy, hyKC⟩ := Set.mem_iUnion₂.mp (Set.notMem_compl_iff.mp hy_notE)
        have hC_eq : Cy = Cx := by
          by_contra hne
          have hsep := hK_sep Cy hCy Cx hCx hne (T^[j.1] (wit A)) hyKC (T^[j.1] x) hxKC
          have hlt := ((Dynamics.mem_bowenBall_iff.mp (hwit_spec A).2.1) j.1 j.2).trans hε_lt
          linarith
        subst hC_eq
        have hat_y : atomOf (T^[j.1] (wit A)) = ⟨Cy, hCy⟩ := Subtype.ext <| by_contra fun hne ↦
          Set.disjoint_left.mp (P.disjoint (atomOf _).2 hCy hne)
            (hatomOf_mem _) (hK_sub Cy hCy hyKC)
        have hat_x : atomOf (T^[j.1] x) = ⟨Cy, hCy⟩ := Subtype.ext <| by_contra fun hne ↦
          Set.disjoint_left.mp (P.disjoint (atomOf _).2 hCy hne)
            (hatomOf_mem _) (hK_sub Cy hCy hxKC)
        exact hjD.2 (by simp only [code, w₀, sym, hat_y, hat_x])
    have hfl_sum : ⌊(γ / 2) * (n : ℝ)⌋₊ + ⌊(γ / 2) * (n : ℝ)⌋₊ ≤ ⌊γ * (n : ℝ)⌋₊ :=
      Nat.le_floor <| by
        rw [Nat.cast_add]; linarith [Nat.floor_le (by positivity : 0 ≤ (γ / 2) * (n : ℝ))]
    have hvisit_x' : ((Finset.range n).filter fun i ↦ T^[i] x ∈ E).card ≤ ⌊(γ / 2) * (n : ℝ)⌋₊ := by
      have hx := hvisit_x; dsimp only [visitCount] at hx
      exact (congrArg Finset.card (by ext i; simp only [Finset.mem_filter, E])).trans_le hx
    have hvisit_y' :
        ((Finset.range n).filter fun i ↦ T^[i] (wit A) ∈ E).card ≤ ⌊(γ / 2) * (n : ℝ)⌋₊ := by
      have hy := (hwit_spec A).2.2; dsimp only [visitCount] at hy
      exact (congrArg Finset.card (by ext i; simp only [Finset.mem_filter, E, wit])).trans_le hy
    calc (supp (code A)).card = ((supp (code A)).image (fun j : Fin n ↦ j.1)).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (((Finset.range n).filter fun i ↦ T^[i] x ∈ E) ∪
            ((Finset.range n).filter fun i ↦ T^[i] (wit A) ∈ E)).card := Finset.card_le_card hD_sub
      _ ≤ ((Finset.range n).filter fun i ↦ T^[i] x ∈ E).card +
            ((Finset.range n).filter fun i ↦ T^[i] (wit A) ∈ E).card := Finset.card_union_le _ _
      _ ≤ ⌊(γ / 2) * (n : ℝ)⌋₊ + ⌊(γ / 2) * (n : ℝ)⌋₊ := Nat.add_le_add hvisit_x' hvisit_y'
      _ ≤ ⌊γ * (n : ℝ)⌋₊ := hfl_sum
  have hcard_A_le_H : 𝒜.card ≤ H.card := by
    rw [← Finset.card_attach]
    exact Finset.card_le_card_of_injOn code (fun A _ ↦ hcode_mem_H A) fun _ _ _ _ h ↦ hcode_inj h
  let ℐ : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powerset.filter fun I ↦ I.card ≤ ⌊γ * (n : ℝ)⌋₊
  have hH_sub_biUnion : H ⊆ ℐ.biUnion fun I ↦
      (Finset.univ : Finset (Fin n → Fin M)).filter fun w ↦ supp w = I := by
    intro w hw; rw [Finset.mem_biUnion]
    exact ⟨supp w, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (Finset.mem_filter.mp hw).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hfiber_card (I : Finset (Fin n)) :
      ((Finset.univ : Finset (Fin n → Fin M)).filter fun w ↦ supp w = I).card ≤ M ^ I.card := by
    let restrictI : (Fin n → Fin M) → (I → Fin M) := fun w j ↦ w j.1
    have hinjI : Set.InjOn restrictI
        ↑((Finset.univ : Finset (Fin n → Fin M)).filter fun w ↦ supp w = I) := by
      intro w₁ hw₁ w₂ hw₂ hres; funext j; by_cases hjI : j ∈ I
      · exact congrFun hres ⟨j, hjI⟩
      · have hj1 : j ∉ supp w₁ := (Finset.mem_filter.mp hw₁).2.symm ▸ hjI
        have hj2 : j ∉ supp w₂ := (Finset.mem_filter.mp hw₂).2.symm ▸ hjI
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj1 hj2
        rw [hj1, hj2]
    calc ((Finset.univ : Finset (Fin n → Fin M)).filter fun w ↦ supp w = I).card
        ≤ (Finset.univ : Finset (I → Fin M)).card :=
          Finset.card_le_card_of_injOn restrictI (fun _ _ ↦ Finset.mem_univ _) hinjI
      _ = M ^ I.card := by simp
  have hH_card_nat : H.card ≤ ∑ m ∈ Finset.range (⌊γ * (n : ℝ)⌋₊ + 1), n.choose m * M ^ m := by
    have hpart : ℐ = (Finset.range (⌊γ * (n : ℝ)⌋₊ + 1)).biUnion
        fun m ↦ (Finset.univ : Finset (Fin n)).powersetCard m := by
      ext I; simp only [ℐ, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
      exact ⟨fun h ↦ ⟨I.card, h, rfl⟩, fun ⟨m, hm, hcard⟩ ↦ hcard ▸ hm⟩
    calc H.card ≤ (ℐ.biUnion fun I ↦
          (Finset.univ : Finset (Fin n → Fin M)).filter fun w ↦ supp w = I).card :=
          Finset.card_le_card hH_sub_biUnion
      _ ≤ ∑ I ∈ ℐ, ((Finset.univ : Finset (Fin n → Fin M)).filter fun w ↦ supp w = I).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ I ∈ ℐ, M ^ I.card := Finset.sum_le_sum fun I _ ↦ hfiber_card I
      _ = ∑ m ∈ Finset.range (⌊γ * (n : ℝ)⌋₊ + 1),
            ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m, M ^ I.card := by
          rw [hpart, Finset.sum_biUnion]
          intro m₁ _ m₂ _ hne; refine Finset.disjoint_left.mpr fun I hI₁ hI₂ ↦ ?_
          rw [Finset.mem_powersetCard] at hI₁ hI₂; exact hne (hI₁.2.symm.trans hI₂.2)
      _ = ∑ m ∈ Finset.range (⌊γ * (n : ℝ)⌋₊ + 1), n.choose m * M ^ m := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_powersetCard.mp hI).2],
            Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast le_trans (by decide : 1 ≤ 2) (le_max_left 2 _)
  have hM_cast : (M : ℝ) = max 2 (P.parts.card : ℝ) := by simp [M]
  rw [hhit_eq, ← hM_cast]
  calc (𝒜.card : ℝ) ≤ (H.card : ℝ) := Nat.cast_le.mpr hcard_A_le_H
    _ ≤ ∑ m ∈ Finset.range (⌊γ * (n : ℝ)⌋₊ + 1), (n.choose m : ℝ) * (M : ℝ) ^ m := by
        exact_mod_cast hH_card_nat
    _ ≤ Real.exp ((n : ℝ) * (Real.log (1 + γ) + γ * Real.log (M : ℝ) + Real.negMulLog γ)) :=
        sum_range_choose_mul_pow_le_exp hγ0 hγ1 hM_ge1 n

/-- **Discrete Brin–Katok upper bound**: for a partition $P$ of atom diameters $< \varepsilon$,
$\limsup_{n \to \infty} n^{-1}(-\log \mu(B_n^T(\omega, \varepsilon))) \le h_{\kappa_{\mu,
T}(\omega)}(T, P)$ for $\mu$-a.e. $\omega$. -/
theorem MeasurePreserving.ae_limsup_bowenBall_brinKatok_le
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {ε : ℝ} (hP_diam : ∀ A ∈ P.parts, ∀ x ∈ A, ∀ y ∈ A, dist x y < ε) :
    ∀ᵐ ω ∂μ, Filter.limsup (fun n : ℕ ↦
        ENNReal.log (μ (Dynamics.bowenBall T n ω ε))⁻¹ / (n : EReal)) atTop ≤
        ((dynamicalPartitionEntropy T (ProbabilityTheory.ergodicComponentKernel μ T ω) P : ℝ) :
          EReal) := by
  let Z : Set X := ⋃ n : ℕ, ⋃ A ∈ (P.dynamicalRefinement T n).parts.filter (fun A ↦ μ A = 0), A
  have hZ_null : μ Z = 0 := measure_iUnion_null fun n ↦ le_antisymm
    ((measure_biUnion_finset_le ((P.dynamicalRefinement T n).parts.filter fun A ↦ μ A = 0)
      (fun A ↦ A)).trans_eq (Finset.sum_eq_zero fun A hA ↦ (Finset.mem_filter.mp hA).2)) bot_le
  filter_upwards [hT.ae_tendsto_infoFun_dynamicalRefinement_eq_ergodicComponent hP,
    compl_mem_ae_iff.mpr hZ_null] with ω hlim hnotZ
  have hpt_le : ∀ᶠ n : ℕ in atTop, ENNReal.log (μ (Dynamics.bowenBall T n ω ε))⁻¹ / (n : EReal) ≤
        (((1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω : ℝ) : EReal) := by
    refine (eventually_ge_atTop 1).mono fun n hn1 ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    obtain ⟨A, hA, hωA⟩ := exists_mem_part (P.dynamicalRefinement T n) ω
    have hA_pos : 0 < μ A := pos_iff_ne_zero.mpr fun hA0 ↦ hnotZ <|
      Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hA0⟩, hωA⟩⟩
    have hA_sub_ball : A ⊆ Dynamics.bowenBall T n ω ε := by
      intro y hyA; rw [Dynamics.mem_bowenBall_iff]; intro j hj
      have hsame_j : ∀ {m : ℕ} {y ω : X} {B : Set X}, B ∈ (P.dynamicalRefinement T m).parts →
          y ∈ B → ω ∈ B → ∀ {i : ℕ}, i < m → ∃ C ∈ P.parts, T^[i] y ∈ C ∧ T^[i] ω ∈ C := by
        intro m; induction m with
        | zero => intro _ _ _ _ _ _ _ hi; omega
        | succ m ih =>
          intro y' ω' B hB hyB hωB i hi
          rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf] at hB
          obtain ⟨_, hB'⟩ := Finset.mem_erase.mp hB
          obtain ⟨⟨C₀, D⟩, hCD, rfl⟩ := Finset.mem_image.mp hB'
          obtain ⟨hC₀, hD⟩ := Finset.mem_product.mp hCD
          rcases Nat.eq_zero_or_pos i with rfl | hi_pos
          · exact ⟨C₀, hC₀, hyB.1, hωB.1⟩
          · obtain ⟨_, E, hE, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi_pos
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
            exact ih hE hyB.2 hωB.2 (Nat.lt_of_succ_lt_succ hi)
      obtain ⟨C, hC, hyC, hωC⟩ := hsame_j hA hyA hωA hj
      exact hP_diam C hC (T^[j] y) hyC (T^[j] ω) hωC
    have hball_pos : 0 < μ (Dynamics.bowenBall T n ω ε) :=
      hA_pos.trans_le (measure_mono hA_sub_ball)
    have hball_le1 : μ (Dynamics.bowenBall T n ω ε) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hreal_pos : 0 < μ.real A := ENNReal.toReal_pos hA_pos.ne' (measure_ne_top μ A)
    have hlog_le : -Real.log (μ.real (Dynamics.bowenBall T n ω ε)) ≤ -Real.log (μ.real A) :=
      neg_le_neg (Real.log_le_log hreal_pos
        (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hA_sub_ball)))
    have hnum_le : ENNReal.log (μ (Dynamics.bowenBall T n ω ε))⁻¹ ≤
        ((infoFun μ (P.dynamicalRefinement T n) ω : ℝ) : EReal) := by
      rw [ennreal_log_inv_eq_coe_neg_log hball_pos hball_le1, infoFun_apply_of_mem μ hA hωA]
      exact EReal.coe_le_coe_iff.mpr hlog_le
    have hn_coe : ((n : ℕ) : EReal) = ((n : ℝ) : EReal) := by norm_cast
    calc ENNReal.log (μ (Dynamics.bowenBall T n ω ε))⁻¹ / (n : EReal)
        ≤ ((infoFun μ (P.dynamicalRefinement T n) ω : ℝ) : EReal) / ((n : ℝ) : EReal) := by
          rw [hn_coe]
          exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hn_pos.le) hnum_le
      _ = (((1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω : ℝ) : EReal) := by
          rw [← EReal.coe_div, one_div, div_eq_inv_mul]
  calc Filter.limsup (fun n : ℕ ↦
        ENNReal.log (μ (Dynamics.bowenBall T n ω ε))⁻¹ / (n : EReal)) atTop
      ≤ Filter.limsup (fun n : ℕ ↦
          (((1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω : ℝ) : EReal)) atTop :=
        limsup_le_limsup hpt_le
    _ = ((dynamicalPartitionEntropy T (ProbabilityTheory.ergodicComponentKernel μ T ω) P : ℝ) :
          EReal) := (EReal.tendsto_coe.mpr hlim).limsup_eq

private lemma ae_le_liminf_bowenBall_brinKatok_of_tail
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {c η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) :
    ∃ (ε₀ : ℝ) (G : Set X), 0 < ε₀ ∧ MeasurableSet G ∧ μ.real G ≤ θ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ᵐ ω ∂μ, ω ∉ G →
        c ≤ dynamicalPartitionEntropy T (ProbabilityTheory.ergodicComponentKernel μ T ω) P →
          ((c - η : ℝ) : EReal) ≤ Filter.liminf (fun n : ℕ ↦
              ENNReal.log (μ (Dynamics.bowenBall T n ω ε))⁻¹ / (n : EReal)) atTop := by
  classical
  have huniv_ne : (Set.univ : Set X) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hP_ne : P.parts.Nonempty := P.parts_nonempty huniv_ne; let M : ℕ := max 2 P.parts.card
  let errRate : ℝ → ℝ := fun γ ↦ Real.log (1 + γ) + γ * Real.log (M : ℝ) + Real.negMulLog γ
  have herr_cont : ContinuousAt errRate 0 := by
    have h1 : Continuous fun γ : ℝ ↦ (1 : ℝ) + γ := continuous_const.add continuous_id
    have h2 : Continuous fun γ : ℝ ↦ γ * Real.log (M : ℝ) := continuous_id.mul continuous_const
    exact (((Real.continuousAt_log one_ne_zero).comp_of_eq h1.continuousAt (add_zero 1)).add
      h2.continuousAt).add Real.continuous_negMulLog.continuousAt
  have herr_zero : errRate 0 = 0 := by simp [errRate]
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
    (herr_cont.eventually (by rw [herr_zero]; exact gt_mem_nhds (by positivity : 0 < η / 3)))
  let γ : ℝ := min (r₁ / 2) (1 / 2); have hγ_pos : 0 < γ := lt_min (half_pos hr₁_pos) (by norm_num)
  have hγ_le1 : γ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have herr_lt : errRate γ < η / 3 := by
    refine hr₁ ?_; rw [Real.dist_eq, sub_zero, abs_of_pos hγ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
  let mCard : ℝ := (P.parts.card : ℝ)
  have hmCard_pos : 0 < mCard := Nat.cast_pos.mpr hP_ne.card_pos
  let ηEach : ℝ≥0∞ := ENNReal.ofReal (((γ / 4) * θ) / mCard)
  have hηEach_pos : 0 < ηEach := ENNReal.ofReal_pos.mpr (by positivity)
  choose Ksub hK_sub hK_comp hK_lt using fun A : P.parts ↦
    (hP A.1 A.2).exists_isCompact_sdiff_lt (measure_ne_top μ A.1) hηEach_pos.ne'
  let K : Set X → Set X := fun A ↦ if hA : A ∈ P.parts then Ksub ⟨A, hA⟩ else ∅
  have hK_sub' : ∀ A ∈ P.parts, K A ⊆ A := fun A hA ↦ by
    simp only [K, hA, ↓reduceDIte]; exact hK_sub ⟨A, hA⟩
  have hK_comp' : ∀ A ∈ P.parts, IsCompact (K A) := fun A hA ↦ by
    simp only [K, hA, ↓reduceDIte]; exact hK_comp ⟨A, hA⟩
  have hsep_pair (A₁ A₂ : P.parts) (hne : A₁ ≠ A₂) :
      ∃ dA : ℝ, 0 < dA ∧ ∀ z ∈ K A₁.1, ∀ w ∈ K A₂.1, dA ≤ dist z w := by
    have hdisj : Disjoint (K A₁.1) (K A₂.1) :=
      (P.disjoint A₁.2 A₂.2 (fun h ↦ hne (Subtype.ext h))).mono (hK_sub' _ A₁.2) (hK_sub' _ A₂.2)
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      (hK_comp' _ A₁.2).exists_thickening_subset_open (hK_comp' _ A₂.2).isClosed.isOpen_compl
        hdisj.subset_compl_right
    refine ⟨r, hr_pos, fun z hz w hw ↦ ?_⟩; by_contra hlt; push Not at hlt
    exact hr_sub (Metric.mem_thickening_iff.mpr ⟨z, hz, by rwa [dist_comm]⟩) hw
  let pairs := (Finset.univ : Finset (P.parts × P.parts)).filter fun p ↦ p.1 ≠ p.2
  choose dPair hdPair_pos hdPair_le using fun (p : {p // p ∈ pairs}) ↦
    hsep_pair p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2
  let dMin : ℝ := if hne : pairs.Nonempty then
      (pairs.attach.image dPair).min' (Finset.Nonempty.image (Finset.attach_nonempty_iff.mpr
        hne) _)
    else 1
  have hdMin_pos : 0 < dMin := by
    dsimp only [dMin]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; rintro _ hp
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hp; exact hdPair_pos p
    · exact zero_lt_one
  have hdMin_le : ∀ A₁ ∈ P.parts, ∀ A₂ ∈ P.parts, A₁ ≠ A₂ →
      ∀ z ∈ K A₁, ∀ w ∈ K A₂, dMin ≤ dist z w := by
    intro A₁ hA₁ A₂ hA₂ hne z hz w hw
    have hp : ((⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩) : P.parts × P.parts) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hne (congrArg Subtype.val h)⟩
    have hle1 : dMin ≤ dPair ⟨(_, _), hp⟩ := by
      dsimp only [dMin]; split_ifs with hneP
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem dPair (Finset.mem_attach _ _))
      · exact absurd ⟨(_, _), hp⟩ hneP
    exact hle1.trans (hdPair_le ⟨(_, _), hp⟩ z hz w hw)
  let E : Set X := (⋃ A ∈ P.parts, K A)ᶜ
  have hE_meas : MeasurableSet E := (MeasurableSet.biUnion P.parts.countable_toSet fun A hA ↦
      (hK_comp' A hA).isClosed.measurableSet).compl
  have hE_sub : E ⊆ ⋃ A ∈ P.parts, (A \ K A) := fun x hx ↦ by
    obtain ⟨A, hA, hxA⟩ := exists_mem_part P x
    exact Set.mem_iUnion₂.mpr ⟨A, hA, hxA, fun hxK ↦ hx (Set.mem_iUnion₂.mpr ⟨A, hA, hxK⟩)⟩
  have hE_lt : μ.real E < (γ / 4) * θ := by
    calc μ.real E ≤ μ.real (⋃ A ∈ P.parts, (A \ K A)) :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hE_sub)
      _ ≤ ∑ A ∈ P.parts, μ.real (A \ K A) :=
          measureReal_biUnion_finset_le' μ P.parts fun A ↦ A \ K A
      _ < ∑ _A ∈ P.parts, (((γ / 4) * θ) / mCard) :=
          Finset.sum_lt_sum_of_nonempty hP_ne fun A hA ↦ by
            have hlt_a : μ (A \ K A) < ηEach := by
              simpa only [K, hA, ↓reduceDIte] using hK_lt ⟨A, hA⟩
            exact ((ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr
              hlt_a).trans_eq (ENNReal.toReal_ofReal (by positivity))
      _ = (γ / 4) * θ := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hmCard_pos.ne']
  let indE : X → ℝ := E.indicator (fun _ ↦ 1)
  have hindE_int : Integrable indE μ := (integrable_const (1 : ℝ)).indicator hE_meas
  let gE : X → ℝ := μ[indE | MeasurableSpace.invariants T]; let G : Set X := {ω : X | γ / 4 ≤ gE ω}
  have hG_meas : MeasurableSet G := measurableSet_le measurable_const
    (stronglyMeasurable_condExp.mono (MeasurableSpace.invariants_le T)).measurable
  have hgE_nonneg : 0 ≤ᵐ[μ] gE :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hG_le : μ.real G ≤ θ := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hgE_nonneg integrable_condExp (γ / 4)
    rw [integral_condExp (MeasurableSpace.invariants_le T),
      integral_indicator_const _ hE_meas, smul_eq_mul, mul_one] at hmarkov
    exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < γ / 4)).mp (hmarkov.trans hE_lt.le)
  refine ⟨dMin / 3, G, by positivity, hG_meas, hG_le, fun ε hε_pos hε_le ↦ ?_⟩
  have h2ε_lt : 2 * ε < dMin := by linarith
  let badN (n : ℕ) : Set X := {ω : X |
    visitCount T E n ω ≤ ⌊(γ / 2) * (n : ℝ)⌋₊ ∧
    c - η / 3 < (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω ∧
    ENNReal.ofReal (Real.exp (-(n : ℝ) * (c - η))) < μ (Dynamics.bowenBall T n ω ε)}
  have hbadN_meas (n : ℕ) : MeasurableSet (badN n) := by
    have hm1 := measurable_visitCount hT.measurable hE_meas n
    have hm2 : Measurable fun ω : X ↦ (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω :=
      measurable_const.mul (measurable_infoFun μ fun _ hA ↦
        P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n hA)
    have hm3 : Measurable fun ω : X ↦ μ (Dynamics.bowenBall T n ω ε) := by
      let S_prod : Set (X × X) :=
        ⋂ k ∈ Finset.range n, {p : X × X | dist (T^[k] p.2) (T^[k] p.1) < ε}
      have hS_meas : MeasurableSet S_prod :=
        Finset.measurableSet_biInter (Finset.range n) fun k _ ↦
          measurableSet_lt (continuous_dist.measurable.comp
            (((hT.iterate k).measurable.comp measurable_snd).prodMk
              ((hT.iterate k).measurable.comp measurable_fst))) measurable_const
      have heq : (fun ω : X ↦ μ (Dynamics.bowenBall T n ω ε)) =
          fun ω : X ↦ μ (Prod.mk ω ⁻¹' S_prod) := by
        ext ω; congr 1; ext y; simp [S_prod, Dynamics.mem_bowenBall_iff]
      rw [heq]; exact measurable_measure_prodMk_left hS_meas
    exact (hm1 measurableSet_Iic).inter ((hm2 measurableSet_Ioi).inter (hm3 measurableSet_Ioi))
  have hbadN_le (n : ℕ) (hn1 : 1 ≤ n) : μ.real (badN n) ≤ (Real.exp (-(η / 3))) ^ n := by
    obtain ⟨S, hS_sub, hS_sep, hS_span⟩ := exists_finset_isMetricSeparated_and_isMetricSpanning
      T (badN n) n (by positivity : 0 < 2 * ε)
    have hS_disj : (S : Set X).PairwiseDisjoint fun x ↦ Dynamics.bowenBall T n x ε := by
      intro x hx y hy hne; refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
      obtain ⟨k, hk, hge⟩ := (Dynamics.isMetricSeparated_iff.mp hS_sep).2 hx hy hne
      linarith [dist_triangle_left (T^[k] x) (T^[k] y) (T^[k] z),
        (Dynamics.mem_bowenBall_iff.mp hzx) k hk, (Dynamics.mem_bowenBall_iff.mp hzy) k hk]
    have hball_meas (x : X) : MeasurableSet (Dynamics.bowenBall T n x ε) := by
      have heq : Dynamics.bowenBall T n x ε =
          ⋂ k ∈ Finset.range n, {y : X | dist (T^[k] y) (T^[k] x) < ε} := by
        ext y; simp [Dynamics.mem_bowenBall_iff]
      rw [heq]; exact Finset.measurableSet_biInter (Finset.range n) fun k _ ↦
        measurableSet_lt (continuous_dist.measurable.comp
          ((hT.iterate k).measurable.prodMk measurable_const)) measurable_const
    have hsum_balls : (S.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * (c - η))) ≤ 1 := by
      calc (S.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * (c - η)))
          = ∑ _x ∈ S, ENNReal.ofReal (Real.exp (-(n : ℝ) * (c - η))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S, μ (Dynamics.bowenBall T n x ε) :=
              Finset.sum_le_sum fun x hx ↦ (hS_sub hx).2.2.le
        _ = μ (⋃ x ∈ S, Dynamics.bowenBall T n x ε) :=
              (measure_biUnion_finset hS_disj fun x _ ↦ hball_meas x).symm
        _ ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hS_card_le : (S.card : ℝ) ≤ Real.exp ((n : ℝ) * (c - η)) := by
      have h1 : (S.card : ℝ) * Real.exp (-(n : ℝ) * (c - η)) ≤ 1 := by
        have h2 := ENNReal.toReal_mono ENNReal.one_ne_top hsum_balls
        rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
          ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_one] at h2
      rwa [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul] at h1
    have hpiece_le (x : X) (hxS : x ∈ S) : μ.real (badN n ∩ Dynamics.bowenBall T n x (2 * ε)) ≤
          Real.exp ((n : ℝ) * errRate γ) * Real.exp (-(n : ℝ) * (c - η / 3)) := by
      let goodY : Set X := {y : X | visitCount T E n y ≤ ⌊(γ / 2) * (n : ℝ)⌋₊}
      let 𝒜_bad := (P.dynamicalRefinement T n).parts.filter fun A ↦
        (A ∩ (badN n ∩ Dynamics.bowenBall T n x (2 * ε))).Nonempty
      have hsub_union : badN n ∩ Dynamics.bowenBall T n x (2 * ε) ⊆ ⋃ A ∈ 𝒜_bad, A := by
        intro y hy; obtain ⟨A, hA, hyA⟩ := exists_mem_part (P.dynamicalRefinement T n) y
        exact Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, ⟨y, hyA, hy⟩⟩, hyA⟩
      have hcard_bad_le :
          𝒜_bad.card ≤ hitAtomCard T P n (Dynamics.bowenBall T n x (2 * ε) ∩ goodY) := by
        dsimp only [hitAtomCard]
        refine Finset.card_le_card fun A hA ↦ ?_
        obtain ⟨hA_mem, y, hyA, hy_bad, hy_ball⟩ := Finset.mem_filter.mp hA
        exact Finset.mem_filter.mpr ⟨hA_mem, ⟨y, hyA, hy_ball, hy_bad.1⟩⟩
      have hatom_le (A : Set X) (hA : A ∈ 𝒜_bad) :
          μ.real A ≤ Real.exp (-(n : ℝ) * (c - η / 3)) := by
        by_cases hA0 : μ.real A = 0
        · rw [hA0]; exact Real.exp_nonneg _
        · obtain ⟨hA_mem, y, hyA, hy_bad, _⟩ := Finset.mem_filter.mp hA
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          have hinfo : c - η / 3 < (1 / (n : ℝ)) * (-Real.log (μ.real A)) := by
            simpa only [infoFun_apply_of_mem μ hA_mem hyA] using hy_bad.2.1
          have hlog : Real.log (μ.real A) < -(n : ℝ) * (c - η / 3) := by
            rw [one_div, inv_mul_eq_div, lt_div_iff₀' hn_pos] at hinfo; linarith
          calc μ.real A = Real.exp (Real.log (μ.real A)) :=
                (Real.exp_log (lt_of_le_of_ne measureReal_nonneg (Ne.symm hA0))).symm
            _ ≤ Real.exp (-(n : ℝ) * (c - η / 3)) := Real.exp_le_exp.mpr hlog.le
      have hcard_hit : (hitAtomCard T P n (Dynamics.bowenBall T n x (2 * ε) ∩ goodY) : ℝ) ≤
          Real.exp ((n : ℝ) * errRate γ) := by
        dsimp only [errRate, M]; rw [Nat.cast_max, Nat.cast_ofNat]
        exact card_atoms_inter_bowenBall_le_hamming T hK_sub' hdMin_le h2ε_lt hγ_pos hγ_le1
          (hS_sub hxS).1
      calc μ.real (badN n ∩ Dynamics.bowenBall T n x (2 * ε))
          ≤ μ.real (⋃ A ∈ 𝒜_bad, A) :=
            ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_union)
        _ ≤ ∑ A ∈ 𝒜_bad, μ.real A := measureReal_biUnion_finset_le' μ 𝒜_bad fun A ↦ A
        _ ≤ ∑ _A ∈ 𝒜_bad, Real.exp (-(n : ℝ) * (c - η / 3)) := Finset.sum_le_sum hatom_le
        _ = (𝒜_bad.card : ℝ) * Real.exp (-(n : ℝ) * (c - η / 3)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (hitAtomCard T P n (Dynamics.bowenBall T n x (2 * ε) ∩ goodY) : ℝ) *
              Real.exp (-(n : ℝ) * (c - η / 3)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_bad_le) (Real.exp_nonneg _)
        _ ≤ Real.exp ((n : ℝ) * errRate γ) * Real.exp (-(n : ℝ) * (c - η / 3)) :=
            mul_le_mul_of_nonneg_right hcard_hit (Real.exp_nonneg _)
    have hcov : badN n ⊆ ⋃ x ∈ S, (badN n ∩ Dynamics.bowenBall T n x (2 * ε)) := fun y hy ↦ by
      obtain ⟨x, hxS, hyx⟩ := (Dynamics.isMetricSpanning_iff.mp hS_span) y hy
      exact Set.mem_iUnion₂.mpr ⟨x, hxS, hy, hyx⟩
    calc μ.real (badN n)
        ≤ μ.real (⋃ x ∈ S, (badN n ∩ Dynamics.bowenBall T n x (2 * ε))) :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hcov)
      _ ≤ ∑ x ∈ S, μ.real (badN n ∩ Dynamics.bowenBall T n x (2 * ε)) :=
          measureReal_biUnion_finset_le' μ S fun x ↦ badN n ∩ Dynamics.bowenBall T n x (2 * ε)
      _ ≤ ∑ _x ∈ S, (Real.exp ((n : ℝ) * errRate γ) * Real.exp (-(n : ℝ) * (c - η / 3))) :=
          Finset.sum_le_sum hpiece_le
      _ = (S.card : ℝ) * (Real.exp ((n : ℝ) * errRate γ) * Real.exp (-(n : ℝ) * (c - η / 3))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp ((n : ℝ) * (c - η)) *
            (Real.exp ((n : ℝ) * errRate γ) * Real.exp (-(n : ℝ) * (c - η / 3))) :=
          mul_le_mul_of_nonneg_right hS_card_le (by positivity)
      _ = Real.exp ((n : ℝ) * (c - η) + ((n : ℝ) * errRate γ + -(n : ℝ) * (c - η / 3))) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(n : ℝ) * (η / 3)) := by
          have := Nat.cast_nonneg (α := ℝ) n; exact Real.exp_le_exp.mpr (by nlinarith)
      _ = (Real.exp (-(η / 3))) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hsum_badN : Summable fun n : ℕ ↦ μ.real (badN n) := by
    have hgeom := summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith : -(η / 3) < 0))
    exact (summable_nat_add_iff 1).mp <| Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun n ↦ hbadN_le (n + 1) (by omega)) ((summable_nat_add_iff 1).mpr hgeom)
  filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hindE_int,
    hT.ae_tendsto_infoFun_dynamicalRefinement_eq_ergodicComponent hP,
    ae_notMem_of_summable_measureReal hsum_badN] with ω hb_lim hs_lim hnot_bad hωG hc
  have hgE_lt : gE ω < γ / 4 := by by_contra hge; push Not at hge; exact hωG hge
  have hb_ev : ∀ᶠ n : ℕ in atTop, birkhoffAverage ℝ T indE n ω < γ / 2 :=
    hb_lim.eventually (gt_mem_nhds (by linarith : gE ω < γ / 2))
  have hs_ev : ∀ᶠ n : ℕ in atTop,
      c - η / 3 < (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω :=
    hs_lim.eventually (lt_mem_nhds (by linarith))
  have hev_visit : ∀ᶠ n : ℕ in atTop,
      visitCount T E n ω ≤ ⌊(γ / 2) * (n : ℝ)⌋₊ := by
    filter_upwards [hb_ev, eventually_ge_atTop 1] with n hn hn1
    rw [birkhoffAverage_indicator_eq_visitCount, div_lt_iff₀ (Nat.cast_pos.mpr hn1)] at hn
    exact Nat.le_floor hn.le
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hev_visit, hs_ev, hnot_bad, eventually_ge_atTop 1] with n hv hi hnb hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hball_le : μ (Dynamics.bowenBall T n ω ε) ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * (c - η))) := by
    by_contra hgt; push Not at hgt; exact hnb ⟨hv, hi, hgt⟩
  have hlog_le : (((n : ℝ) * (c - η) : ℝ) : EReal) ≤
      ENNReal.log (μ (Dynamics.bowenBall T n ω ε))⁻¹ := by
    have hlog1 := ENNReal.log_monotone (ENNReal.inv_le_inv.mpr hball_le)
    rwa [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_mul, neg_neg,
      ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog1
  have hn_coe : ((n : ℕ) : EReal) = ((n : ℝ) : EReal) := by norm_cast
  calc ((c - η : ℝ) : EReal)
      = (((n : ℝ) * (c - η) / (n : ℝ) : ℝ) : EReal) := by rw [mul_div_cancel_left₀ _ hn_pos.ne']
    _ = (((n : ℝ) * (c - η) : ℝ) : EReal) / ((n : ℝ) : EReal) := EReal.coe_div _ _
    _ ≤ ENNReal.log (μ (Dynamics.bowenBall T n ω ε))⁻¹ / (n : EReal) := by
        rw [hn_coe]; exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hn_pos.le) hlog_le

/-- **Discrete Brin–Katok lower bound for a finite partition**: when $c \le h_{\kappa_{\mu,
T}(\omega)}(T, P)$,
$c - \eta \le \liminf_{n \to \infty} \frac{-\log \mu(B_n^T(\omega, \varepsilon))}{n}$ for small
$\varepsilon > 0$. -/
theorem MeasurePreserving.ae_le_liminf_bowenBall_brinKatok_of_finpartition
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {c η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂μ, c ≤ dynamicalPartitionEntropy T (ProbabilityTheory.ergodicComponentKernel μ T ω) P →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ((c - η : ℝ) : EReal) ≤
          Filter.liminf (fun n : ℕ ↦
            ENNReal.log (μ (Dynamics.bowenBall T n ω ε))⁻¹ / (n : EReal)) atTop := by
  choose ε₀ G hε₀_pos _ hG_le htail using fun k : ℕ ↦
    ae_le_liminf_bowenBall_brinKatok_of_tail hT hP hη (by positivity : 0 < (1 / 2 : ℝ) ^ (k + 1))
  have hsum_G : Summable fun k : ℕ ↦ μ.real (G k) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hG_le
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
  filter_upwards [ae_notMem_of_summable_measureReal hsum_G,
    ae_all_iff.mpr fun k : ℕ ↦ htail k (ε₀ k) (hε₀_pos k) le_rfl] with ω hnotG hall hc
  obtain ⟨k, hk⟩ := hnotG.exists; refine ⟨ε₀ k, hε₀_pos k, fun ε hε_pos hε_le ↦
    (hall k hk hc).trans (liminf_le_liminf (Eventually.of_forall fun n ↦
      antitone_bowenBall_rate T μ ω n hε_le))⟩

private lemma ae_iSup_limsup_bowenBall_le
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) :
    ∀ᵐ ω ∂μ, (⨆ (ε : ℝ) (_ : 0 < ε), Filter.limsup (fun n : ℕ ↦
          ENNReal.log (μ (Dynamics.bowenBall T n ω ε))⁻¹ / (n : EReal)) atTop) ≤
        ((kolmogorovSinaiEntropy T (ProbabilityTheory.ergodicComponentKernel μ T ω) : ℝ≥0∞) :
          EReal) := by
  choose P hP_meas _ hP_diam using fun m : ℕ ↦
    exists_smallBoundary_finpartition μ (by positivity : 0 < 1 / (m + 1 : ℝ))
  filter_upwards [ae_all_iff.mpr fun m : ℕ ↦
    hT.ae_limsup_bowenBall_brinKatok_le (hP_meas m) (hP_diam m)] with ω hup
  refine iSup₂_le fun ε hε ↦ ?_; obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hm' : 1 / (m + 1 : ℝ) ≤ ε := by simpa only [Nat.cast_add, Nat.cast_one] using hm.le
  refine (limsup_le_limsup <| Eventually.of_forall fun n ↦
    antitone_bowenBall_rate T μ ω n hm').trans ((hup m).trans ?_)
  rw [← max_eq_left (dynamicalPartitionEntropy_nonneg T (P := P m)), ← EReal.coe_ennreal_ofReal,
    kolmogorovSinaiEntropy_def]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (le_iSup₂ (f := fun (Q : Finpartition (Set.univ : Set X))
      (_ : ∀ A ∈ Q.parts, MeasurableSet A) ↦ ENNReal.ofReal
        (dynamicalPartitionEntropy T (ProbabilityTheory.ergodicComponentKernel μ T ω) Q))
      (P m) (hP_meas m))

/-- **Discrete Brin–Katok local entropy theorem (lower growth rate)**:
$\lim_{\varepsilon \to 0^+} \liminf_{n \to \infty} \frac{-\log \mu(B_n^T(\omega,
\varepsilon))}{n} = h_{\kappa_{\mu, T}(\omega)}(T)$ for $\mu$-a.e. $\omega$. -/
theorem MeasurePreserving.ae_tendsto_liminf_bowenBall_kolmogorovSinaiEntropy
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun ε : ℝ ↦ Filter.liminf (fun n : ℕ ↦
          ENNReal.log (μ (Dynamics.bowenBall T n ω ε))⁻¹ / (n : EReal)) atTop)
        (𝓝[>] 0)
        (𝓝 ((kolmogorovSinaiEntropy T (ProbabilityTheory.ergodicComponentKernel μ T ω) : ℝ≥0∞) :
          EReal)) := by
  have hlow_all := ae_all_iff.mpr fun p : ℕ × ℚ × ℕ ↦
    hT.ae_le_liminf_bowenBall_brinKatok_of_finpartition
      (fun _ hC ↦ measurableSet_smallDiameterRefinementSeq p.1 hC)
      (c := (p.2.1 : ℝ)) (by positivity : 0 < 1 / (p.2.2 + 1 : ℝ))
  filter_upwards [ae_iSup_limsup_bowenBall_le hT, hlow_all,
    hT.ae_kolmogorovSinaiEntropy_ergodicComponent_eq_iSup] with ω hsup_le hlow hks
  let L_inf : ℝ → EReal := fun ε ↦ Filter.liminf (fun n : ℕ ↦
    ENNReal.log (μ (Dynamics.bowenBall T n ω ε))⁻¹ / (n : EReal)) atTop
  have hanti_inf : Antitone L_inf := fun _ _ hε ↦
    liminf_le_liminf <| Eventually.of_forall fun n ↦ antitone_bowenBall_rate T μ ω n hε
  have hle_inf :
      ((kolmogorovSinaiEntropy T (ProbabilityTheory.ergodicComponentKernel μ T ω) : ℝ≥0∞) :
        EReal) ≤ ⨆ (ε : ℝ) (_ : 0 < ε), L_inf ε := by
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    obtain ⟨r, har, hra⟩ := EReal.exists_between_coe_real ha; rw [hks] at hra
    have hex_k : ∃ k : ℕ, r < dynamicalPartitionEntropy T
        (ProbabilityTheory.ergodicComponentKernel μ T ω) (smallDiameterRefinementSeq X k) := by
      by_cases hr0 : r < 0
      · exact ⟨0, hr0.trans_le (dynamicalPartitionEntropy_nonneg T _)⟩
      · push Not at hr0
        have hr_coe : (r : EReal) = ((ENNReal.ofReal r : ℝ≥0∞) : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hr0]
        rw [hr_coe, EReal.coe_ennreal_lt_coe_ennreal_iff] at hra
        obtain ⟨k, hk_lt⟩ := lt_iSup_iff.mp hra
        refine ⟨k, by_contra fun hle ↦ ?_⟩; push Not at hle
        exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hk_lt
    obtain ⟨k, hk_lt⟩ := hex_k; obtain ⟨q, hrq, hqk⟩ := exists_rat_btwn hk_lt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hrq)
    obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hlow (k, q, m) hqk.le
    have hm' : 1 / ((m : ℝ) + 1) < (q : ℝ) - r := by
      simpa only [Nat.cast_add, Nat.cast_one] using hm
    calc a ≤ (r : EReal) := har.le
      _ ≤ (((q : ℝ) - 1 / ((m : ℝ) + 1) : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
      _ ≤ L_inf ε₀ := hε₀ ε₀ hε₀_pos le_rfl
      _ ≤ ⨆ (ε : ℝ) (_ : 0 < ε), L_inf ε :=
          le_iSup₂ (f := fun (ε : ℝ) (_ : 0 < ε) ↦ L_inf ε) ε₀ hε₀_pos
  have heq : (⨆ (ε : ℝ) (_ : 0 < ε), L_inf ε) =
      ((kolmogorovSinaiEntropy T (ProbabilityTheory.ergodicComponentKernel μ T ω) : ℝ≥0∞) :
        EReal) :=
    le_antisymm ((iSup₂_mono fun _ _ ↦ liminf_le_limsup).trans hsup_le) hle_inf
  simpa only [heq] using tendsto_nhdsWithin_Ioi_of_antitone_EReal hanti_inf

/-- **Discrete Brin–Katok local entropy theorem (upper growth rate)**:
$\lim_{\varepsilon \to 0^+} \limsup_{n \to \infty} \frac{-\log \mu(B_n^T(\omega,
\varepsilon))}{n} = h_{\kappa_{\mu, T}(\omega)}(T)$ for $\mu$-a.e. $\omega$. -/
theorem MeasurePreserving.ae_tendsto_limsup_bowenBall_kolmogorovSinaiEntropy
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun ε : ℝ ↦ Filter.limsup (fun n : ℕ ↦
          ENNReal.log (μ (Dynamics.bowenBall T n ω ε))⁻¹ / (n : EReal)) atTop)
        (𝓝[>] 0)
        (𝓝 ((kolmogorovSinaiEntropy T (ProbabilityTheory.ergodicComponentKernel μ T ω) : ℝ≥0∞) :
          EReal)) := by
  filter_upwards [hT.ae_tendsto_liminf_bowenBall_kolmogorovSinaiEntropy,
    ae_iSup_limsup_bowenBall_le hT] with ω hlim_inf hsup_le
  exact tendsto_limsup_nhdsGT_of_tendsto_liminf hlim_inf (fun _ _ ↦ liminf_le_limsup)
    (fun _ _ hε ↦ limsup_le_limsup <| Eventually.of_forall fun n ↦
      antitone_bowenBall_rate T μ ω n hε) hsup_le

end DiscreteBrinKatok

end MeasureTheory
