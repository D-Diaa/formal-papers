module

public import PaperLib.Analysis.QuantitativeRectifiability.Basic
public import PaperLib.Analysis.QuantitativeRectifiability.LipschitzExtension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Probability.ProductMeasure

/-!
# Big Pieces of Bi-Lipschitz Images and Global Bi-Lipschitz Extensions

This module proves the David–Semmes geometric extraction from uniform rectifiability
(`IsUniformlyRectifiableSetWith`) to compact big pieces of bi-Lipschitz images
(`MeasureTheory.exists_compact_bilipschitz_piece_of_ur`) via dyadic Dorronsoro packing and
`Measure.infinitePi` probabilistic coloring, and extends each compact bi-Lipschitz piece into a
global bi-Lipschitz embedding $g_{\mathrm{ext}} : \mathbb{R}^d \to \mathbb{R}^{m + d}$
(`MeasureTheory.exists_global_bilipschitz_of_ur`).

## Main declarations

* `MeasureTheory.exists_compact_bilipschitz_piece_of_ur`: BPLI $\implies$ compact BPBI.
* `MeasureTheory.exists_global_bilipschitz_of_ur`: global bi-Lipschitz extension into
  $\mathbb{R}^{m + d}$ agreeing with `euclidEmbedLeft ∘ g` on a compact large piece, with
  uniform unbounded $d$-ADR image.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology Pointwise

namespace MeasureTheory

section BiLipschitzHelpers

/-- Dyadic grid color modulo `M₀` at scale `k - s₀`. -/
private noncomputable def dyadicColor {d : ℕ} (s₀ M₀ : ℕ) (hM₀ : 0 < M₀) (k : ℤ)
    (u : EuclideanSpace ℝ (Fin d)) : Fin d → Fin M₀ := fun j ↦
  ⟨(⌊u j / (2 : ℝ) ^ (k - (s₀ : ℤ))⌋ % (M₀ : ℤ)).toNat, by
    have hnn : 0 ≤ ⌊u j / (2 : ℝ) ^ (k - (s₀ : ℤ))⌋ % (M₀ : ℤ) :=
      Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hM₀.ne')
    have hlt : ⌊u j / (2 : ℝ) ^ (k - (s₀ : ℤ))⌋ % (M₀ : ℤ) < (M₀ : ℤ) :=
      Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hM₀)
    omega⟩

/-- Probabilistic coloring selection via `Measure.infinitePi` and inner regularity:
from a bounded-multiplicity wiggly family `𝒲` on a measurable set `A'' ⊆ B(0, r)` of positive
Lebesgue volume, extract a color sequence `h₀ : ℕ → (Fin d → Fin M₀)` and a compact subset
`F ⊆ A''` of positive volume on which every wiggly scale matches `h₀`. -/
private theorem probabilistic_coloring_selection {d : ℕ} (s₀ M₀ K₀ : ℕ) (hM₀ : 0 < M₀)
    (k₀ : ℤ) {r v_lo : ℝ} (hv_pos : 0 < v_lo)
    (𝒲 : Set (ℤ × (Fin d → ℤ)))
    (A'' : Set (EuclideanSpace ℝ (Fin d)))
    (hA''_meas : MeasurableSet A'')
    (hA''_ball : A'' ⊆ Metric.ball 0 r)
    (hA''_count : ∀ u ∈ A'',
      (∑' p : 𝒲, (euclidDyadicCube d p.1.1 p.1.2).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) u) ≤ (K₀ : ℝ≥0∞))
    (hA''_vol : ENNReal.ofReal v_lo ≤ volume A'') :
    ∃ (h₀ : ℕ → Fin d → Fin M₀) (F : Set (EuclideanSpace ℝ (Fin d))),
      IsCompact F ∧ F ⊆ A'' ∧
      (∀ u ∈ F, ∀ n : ℕ,
        (k₀ - (n : ℤ), euclidDyadicIdx (k₀ - (n : ℤ)) u) ∈ 𝒲 →
          h₀ n = dyadicColor s₀ M₀ hM₀ (k₀ - (n : ℤ)) u) ∧
      ENNReal.ofReal ((1 / 4) * ((Fintype.card (Fin d → Fin M₀) : ℝ)⁻¹ ^ K₀) * v_lo) <
        volume F := by
  let Color := Fin d → Fin M₀
  let cardC : ℕ := Fintype.card Color
  have hcardC_pos : 0 < cardC := by
    dsimp [cardC, Color]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact pow_pos hM₀ d
  let μ_c : Measure Color := ((cardC : ℝ≥0∞)⁻¹) • Measure.count
  have hμc_prob : IsProbabilityMeasure μ_c := by
    constructor
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcardC_pos.ne') (ENNReal.natCast_ne_top _)
  let ℙ : Measure (ℕ → Color) := Measure.infinitePi (fun _ : ℕ ↦ μ_c)
  have hℙ_prob : IsProbabilityMeasure ℙ := inferInstance
  let colorOf : ℤ → EuclideanSpace ℝ (Fin d) → Color := dyadicColor s₀ M₀ hM₀
  have hcolor_meas : ∀ k : ℤ, Measurable (colorOf k) := by
    intro k
    refine measurable_to_countable' fun c ↦ ?_
    have heq : colorOf k ⁻¹' ({c} : Set Color) =
        ⋃ (m' : Fin d → ℤ) (_ : ∀ j : Fin d,
          ((m' j % (M₀ : ℤ)).toNat : ℕ) = (c j).1),
          euclidDyadicCube d (k - (s₀ : ℤ)) m' := by
      ext u
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hcu
        refine ⟨euclidDyadicIdx (k - (s₀ : ℤ)) u, fun j ↦ ?_,
          mem_euclidDyadicCube_idx _ u⟩
        have hj := congr_arg (fun f : Color ↦ (f j).1) (Set.mem_singleton_iff.mp hcu)
        dsimp [colorOf, dyadicColor] at hj
        exact hj
      · rintro ⟨m', hm', hu⟩
        have hidx := euclidDyadicIdx_eq_of_mem hu
        refine Set.mem_singleton_iff.mpr ?_
        ext j
        have hj := hm' j
        rw [← hidx] at hj
        exact hj
    rw [heq]
    exact MeasurableSet.iUnion fun m' ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_euclidDyadicCube d (k - (s₀ : ℤ)) m'
  let isWiggly : ℕ → EuclideanSpace ℝ (Fin d) → Prop := fun n u ↦
    (k₀ - (n : ℤ), euclidDyadicIdx (k₀ - (n : ℤ)) u) ∈ 𝒲
  have hisWiggly_meas : ∀ n : ℕ, MeasurableSet {u | isWiggly n u} := by
    intro n
    have heq : {u | isWiggly n u} =
        ⋃ (m' : Fin d → ℤ) (_ : (k₀ - (n : ℤ), m') ∈ 𝒲),
          euclidDyadicCube d (k₀ - (n : ℤ)) m' := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, isWiggly]
      constructor
      · intro h; exact ⟨euclidDyadicIdx (k₀ - (n : ℤ)) u, h, mem_euclidDyadicCube_idx _ u⟩
      · rintro ⟨m', hm', hu⟩; rwa [euclidDyadicIdx_eq_of_mem hu]
    rw [heq]
    exact MeasurableSet.iUnion fun m' ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_euclidDyadicCube d (k₀ - (n : ℤ)) m'
  let E_good : Set ((ℕ → Color) × EuclideanSpace ℝ (Fin d)) :=
    {p | p.2 ∈ A'' ∧ ∀ n : ℕ, isWiggly n p.2 → p.1 n = colorOf (k₀ - (n : ℤ)) p.2}
  have hEgood_meas : MeasurableSet E_good := by
    have heq : E_good = (Set.univ ×ˢ A'') ∩
        ⋂ n : ℕ, (({u | isWiggly n u}ᶜ).preimage Prod.snd ∪
          ⋃ c : Color, ((fun h : ℕ → Color ↦ h n) ⁻¹' {c}) ×ˢ
            (colorOf (k₀ - (n : ℤ)) ⁻¹' {c})) := by
      ext ⟨h, u⟩
      simp only [E_good, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
        true_and, Set.mem_iInter, Set.mem_union, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_iUnion, Set.mem_singleton_iff]
      refine and_congr_right fun _ ↦ forall_congr' fun n ↦ ?_
      constructor
      · intro hn
        by_cases hw : isWiggly n u
        · exact Or.inr ⟨colorOf (k₀ - (n : ℤ)) u, hn hw, rfl⟩
        · exact Or.inl hw
      · rintro (hnw | ⟨c, h1, h2⟩) hw
        · exact (hnw hw).elim
        · exact h1.trans h2.symm
    rw [heq]
    refine (MeasurableSet.univ.prod hA''_meas).inter (MeasurableSet.iInter fun n ↦ ?_)
    refine ((hisWiggly_meas n).compl.preimage measurable_snd).union
      (MeasurableSet.iUnion fun c ↦ ?_)
    exact ((measurableSet_singleton c).preimage (measurable_pi_apply n)).prod
      ((measurableSet_singleton c).preimage (hcolor_meas (k₀ - (n : ℤ))))
  have hslice_ge : ∀ u ∈ A'',
      ((cardC : ℝ≥0∞)⁻¹) ^ K₀ ≤ ℙ {h | (h, u) ∈ E_good} := by
    intro u huA''
    let I_u : Set ℕ := {n : ℕ | isWiggly n u}
    have hI_fin : I_u.Finite := by
      by_contra hinf
      rw [Set.not_finite] at hinf
      obtain ⟨J, hJI, hJcard⟩ := hinf.exists_subset_card_eq (K₀ + 1)
      have hsum_le : ((K₀ + 1 : ℕ) : ℝ≥0∞) ≤
          ∑' p : 𝒲,
            (euclidDyadicCube d p.1.1 p.1.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
        let φ : J → 𝒲 := fun n ↦
          ⟨(k₀ - (n.1 : ℤ), euclidDyadicIdx (k₀ - (n.1 : ℤ)) u), hJI n.2⟩
        have hφ_inj : Function.Injective φ := fun a b hab ↦ by
          have h1 := congr_arg (fun p : 𝒲 ↦ p.1.1) hab
          dsimp [φ] at h1
          exact Subtype.ext (by omega)
        calc ((K₀ + 1 : ℕ) : ℝ≥0∞)
            = ∑ _n : J, (1 : ℝ≥0∞) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hJcard, nsmul_eq_mul,
                mul_one]
          _ = ∑' n : J, (euclidDyadicCube d (φ n).1.1 (φ n).1.2).indicator
                (fun _ ↦ (1 : ℝ≥0∞)) u := by
              rw [tsum_fintype]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [Set.indicator_of_mem (mem_euclidDyadicCube_idx _ u)]
          _ ≤ ∑' p : 𝒲,
                (euclidDyadicCube d p.1.1 p.1.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) u :=
              tsum_comp_le_tsum_of_injective hφ_inj (fun p : 𝒲 ↦
                (euclidDyadicCube d p.1.1 p.1.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) u)
      have hle_K₀ : ((K₀ + 1 : ℕ) : ℝ≥0∞) ≤ (K₀ : ℝ≥0∞) :=
        hsum_le.trans (hA''_count u huA'')
      have hlt : (K₀ : ℝ≥0∞) < ((K₀ + 1 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast Nat.lt_succ_self K₀
      exact not_lt_of_ge hle_K₀ hlt
    let J_u : Finset ℕ := hI_fin.toFinset
    have hJu_card : J_u.card ≤ K₀ := by
      have hsum_le : (J_u.card : ℝ≥0∞) ≤
          ∑' p : 𝒲,
            (euclidDyadicCube d p.1.1 p.1.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
        let φ : J_u → 𝒲 := fun n ↦
          ⟨(k₀ - (n.1 : ℤ), euclidDyadicIdx (k₀ - (n.1 : ℤ)) u),
            (hI_fin.mem_toFinset).mp n.2⟩
        have hφ_inj : Function.Injective φ := fun a b hab ↦ by
          have h1 := congr_arg (fun p : 𝒲 ↦ p.1.1) hab
          dsimp [φ] at h1
          exact Subtype.ext (by omega)
        calc (J_u.card : ℝ≥0∞)
            = ∑ _n : J_u, (1 : ℝ≥0∞) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
          _ = ∑' n : J_u, (euclidDyadicCube d (φ n).1.1 (φ n).1.2).indicator
                (fun _ ↦ (1 : ℝ≥0∞)) u := by
              rw [tsum_fintype]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [Set.indicator_of_mem (mem_euclidDyadicCube_idx _ u)]
          _ ≤ ∑' p : 𝒲,
                (euclidDyadicCube d p.1.1 p.1.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) u :=
              tsum_comp_le_tsum_of_injective hφ_inj (fun p : 𝒲 ↦
                (euclidDyadicCube d p.1.1 p.1.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) u)
      exact_mod_cast hsum_le.trans (hA''_count u huA'')
    have hcyl : {h : ℕ → Color | (h, u) ∈ E_good} =
        Set.pi (J_u : Set ℕ) (fun n ↦ {colorOf (k₀ - (n : ℤ)) u}) := by
      ext h
      simp only [E_good, Set.mem_ofPred_eq, huA'', true_and, Set.mem_pi, Finset.mem_coe,
        Set.mem_singleton_iff, J_u, Set.Finite.mem_toFinset, I_u]
    rw [hcyl, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
    have hsing : ∀ n : ℕ,
        μ_c {colorOf (k₀ - (n : ℤ)) u} = (cardC : ℝ≥0∞)⁻¹ := fun n ↦ by
      simp [μ_c]
    simp_rw [hsing, Finset.prod_const]
    have hle1 : (cardC : ℝ≥0∞)⁻¹ ≤ 1 := by
      rw [ENNReal.inv_le_one]
      exact_mod_cast hcardC_pos
    exact pow_le_pow_right_of_le_one' hle1 hJu_card
  have htonelli : ((cardC : ℝ≥0∞)⁻¹) ^ K₀ * volume A'' ≤
      ∫⁻ h, volume {u | (h, u) ∈ E_good} ∂ℙ := by
    have hswap : ∫⁻ h, volume {u | (h, u) ∈ E_good} ∂ℙ =
        ∫⁻ u, ℙ {h | (h, u) ∈ E_good} ∂volume := by
      have h1 := Measure.prod_apply hEgood_meas (μ := ℙ) (ν := volume)
      have h2 := Measure.prod_apply_symm hEgood_meas (μ := ℙ) (ν := volume)
      have hl : (fun h ↦ volume (Prod.mk h ⁻¹' E_good)) =
          fun h ↦ volume {u | (h, u) ∈ E_good} := rfl
      have hr : (fun u ↦ ℙ ((fun h ↦ (h, u)) ⁻¹' E_good)) =
          fun u ↦ ℙ {h | (h, u) ∈ E_good} := rfl
      rw [← hl, ← hr, ← h1, ← h2]
    rw [hswap]
    calc ((cardC : ℝ≥0∞)⁻¹) ^ K₀ * volume A''
        = ∫⁻ _u in A'', ((cardC : ℝ≥0∞)⁻¹) ^ K₀ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ u in A'', ℙ {h | (h, u) ∈ E_good} :=
          setLIntegral_mono' hA''_meas fun u hu ↦ hslice_ge u hu
      _ ≤ ∫⁻ u, ℙ {h | (h, u) ∈ E_good} := setLIntegral_le_lintegral _ _
  let targetVol : ℝ≥0∞ :=
    ENNReal.ofReal ((1 / 2) * ((cardC : ℝ)⁻¹ ^ K₀) * v_lo)
  have htarget_lt : targetVol < ((cardC : ℝ≥0∞)⁻¹) ^ K₀ * volume A'' := by
    have hpos_rhs : 0 < ((cardC : ℝ)⁻¹ ^ K₀) * v_lo := by positivity
    calc targetVol
        < ENNReal.ofReal (((cardC : ℝ)⁻¹ ^ K₀) * v_lo) :=
          ENNReal.ofReal_lt_ofReal_iff hpos_rhs |>.mpr (by linarith)
      _ = ((cardC : ℝ≥0∞)⁻¹) ^ K₀ * ENNReal.ofReal v_lo := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hcardC_pos), ENNReal.ofReal_natCast]
      _ ≤ ((cardC : ℝ≥0∞)⁻¹) ^ K₀ * volume A'' := mul_le_mul_right hA''_vol _
  have hex_h : ∃ h : ℕ → Color, targetVol < volume {u | (h, u) ∈ E_good} := by
    by_contra hnone
    push Not at hnone
    have hle : ∫⁻ h, volume {u | (h, u) ∈ E_good} ∂ℙ ≤ targetVol := by
      calc ∫⁻ h, volume {u | (h, u) ∈ E_good} ∂ℙ
          ≤ ∫⁻ _h, targetVol ∂ℙ := lintegral_mono hnone
        _ = targetVol := by rw [lintegral_const, measure_univ, mul_one]
    exact not_lt_of_ge (htonelli.trans hle) htarget_lt
  obtain ⟨h₀, hh₀_vol⟩ := hex_h
  let F_h : Set (EuclideanSpace ℝ (Fin d)) := {u | (h₀, u) ∈ E_good}
  have hFh_meas : MeasurableSet F_h :=
    hEgood_meas.preimage (measurable_const.prodMk measurable_id)
  have hFh_sub_A'' : F_h ⊆ A'' := fun _ hu ↦ hu.1
  have hFh_ne_top : volume F_h ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (hFh_sub_A''.trans hA''_ball))
  let halfTarget : ℝ≥0∞ :=
    ENNReal.ofReal ((1 / 4) * ((cardC : ℝ)⁻¹ ^ K₀) * v_lo)
  have hhalf_lt : halfTarget < volume F_h := by
    refine lt_trans ?_ hh₀_vol
    refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_
    have hpos : 0 < ((cardC : ℝ)⁻¹ ^ K₀) * v_lo := by positivity
    linarith
  obtain ⟨F, hFFh, hF_cpt, hF_vol⟩ :=
    hFh_meas.exists_lt_isCompact_of_ne_top hFh_ne_top hhalf_lt
  exact ⟨h₀, F, hF_cpt, hFFh.trans hFh_sub_A'', fun u hu ↦ (hFFh hu).2, hF_vol⟩

/-- Anti-Lipschitz estimate on a colored, non-degenerate subset `F ⊆ B(0, r)`. -/
private theorem antilipschitz_of_colored_nondegenerate {m d : ℕ} (hd : 1 ≤ d)
    (s₀ M₀ : ℕ) (h2s₀_ge : (4 * d + 1 : ℝ) ≤ (2 : ℝ) ^ s₀)
    (hM₀_eq : M₀ = 2 ^ s₀ + 2) (hM₀_pos : 0 < M₀)
    (k₀ : ℤ) {r δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hk₀_lo : 2 * r ≤ (2 : ℝ) ^ k₀)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (𝒲 : Set (ℤ × (Fin d → ℤ)))
    (F : Set (EuclideanSpace ℝ (Fin d)))
    (hF_ball : F ⊆ Metric.ball 0 r)
    (h₀ : ℕ → Fin d → Fin M₀)
    (hF_col : ∀ u ∈ F, ∀ n : ℕ,
      (k₀ - (n : ℤ), euclidDyadicIdx (k₀ - (n : ℤ)) u) ∈ 𝒲 →
        h₀ n = dyadicColor s₀ M₀ hM₀_pos (k₀ - (n : ℤ)) u)
    (hF_nondeg : ∀ u ∈ F, ∀ {k : ℤ}, k ≤ k₀ →
      (k, euclidDyadicIdx k u) ∉ 𝒲 →
      ∃ (b : EuclideanSpace ℝ (Fin m))
        (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)),
        (∀ v ∈ euclidDyadicCube3 d k (euclidDyadicIdx k u),
          ‖g v - (b + L v)‖ ≤ (δ₀ / 16) * (2 : ℝ) ^ k) ∧
        (∀ w₀ : EuclideanSpace ℝ (Fin d), ‖w₀‖ = 1 → δ₀ < ‖L w₀‖)) :
    ∀ u ∈ F, ∀ v ∈ F, dist u v ≤ (4 / (3 * δ₀)) * dist (g u) (g v) := by
  intro u hu v hv
  rw [dist_eq_norm, dist_eq_norm]
  by_cases huv : u = v
  · subst huv; simp
  have hnorm_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  have hnorm_lt : ‖u - v‖ < (2 : ℝ) ^ k₀ := by
    have huB : ‖u‖ < r := by
      simpa [dist_zero_right] using Metric.mem_ball.mp (hF_ball hu)
    have hvB : ‖v‖ < r := by
      simpa [dist_zero_right] using Metric.mem_ball.mp (hF_ball hv)
    calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
      _ < 2 * r := by linarith
      _ ≤ (2 : ℝ) ^ k₀ := hk₀_lo
  let k : ℤ := ⌊Real.logb 2 ‖u - v‖⌋ + 1
  have hk_le : k ≤ k₀ := by
    have hlog_lt : Real.logb 2 ‖u - v‖ < (k₀ : ℝ) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hnorm_pos, Real.rpow_intCast]
      exact hnorm_lt
    have hfl_lt : ⌊Real.logb 2 ‖u - v‖⌋ < k₀ := Int.floor_lt.mpr hlog_lt
    omega
  have h2k_lo : (2 : ℝ) ^ (k - 1) ≤ ‖u - v‖ := by
    have h1 : ((k - 1 : ℤ) : ℝ) ≤ Real.logb 2 ‖u - v‖ := by
      dsimp [k]; push_cast; simp [Int.floor_le]
    calc (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ ((k - 1 : ℤ) : ℝ) := (Real.rpow_intCast 2 _).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 ‖u - v‖) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = ‖u - v‖ := Real.rpow_logb (by norm_num) (by norm_num) hnorm_pos
  have h2k_hi : ‖u - v‖ < (2 : ℝ) ^ k := by
    have h1 : Real.logb 2 ‖u - v‖ < (k : ℝ) := by
      dsimp [k]; push_cast; exact Int.lt_floor_add_one _
    calc ‖u - v‖ = (2 : ℝ) ^ (Real.logb 2 ‖u - v‖) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hnorm_pos).symm
      _ < (2 : ℝ) ^ (k : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
      _ = (2 : ℝ) ^ k := Real.rpow_intCast 2 k
  let n : ℕ := (k₀ - k).toNat
  have hn_eq : k₀ - (n : ℤ) = k := by omega
  have hv_in_3u : v ∈ euclidDyadicCube3 d k (euclidDyadicIdx k u) := by
    intro j
    have huj := mem_euclidDyadicCube_idx k u j
    have hdiff_j : |v j - u j| < (2 : ℝ) ^ k := by
      have h1 := PiLp.norm_apply_le (v - u) j
      rw [PiLp.sub_apply, Real.norm_eq_abs, norm_sub_rev] at h1
      exact h1.trans_lt h2k_hi
    have habs := abs_lt.mp hdiff_j
    constructor <;> linarith
  have hu_in_3v : u ∈ euclidDyadicCube3 d k (euclidDyadicIdx k v) := by
    intro j
    have hvj := mem_euclidDyadicCube_idx k v j
    have hdiff_j : |u j - v j| < (2 : ℝ) ^ k := by
      have h1 := PiLp.norm_apply_le (u - v) j
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
      exact h1.trans_lt h2k_hi
    have habs := abs_lt.mp hdiff_j
    constructor <;> linarith
  have hnot_both :
      ¬ ((k, euclidDyadicIdx k u) ∈ 𝒲 ∧ (k, euclidDyadicIdx k v) ∈ 𝒲) := by
    rintro ⟨hwu, hwv⟩
    have hcol_eq : dyadicColor s₀ M₀ hM₀_pos k u = dyadicColor s₀ M₀ hM₀_pos k v := by
      have h1 := hF_col u hu n (by rwa [hn_eq])
      have h2 := hF_col v hv n (by rwa [hn_eq])
      rw [hn_eq] at h1 h2
      exact h1.symm.trans h2
    have hex_j : ∃ j : Fin d, (2 : ℝ) ^ (k - 1) / Real.sqrt d ≤ |u j - v j| := by
      by_contra hnone
      push Not at hnone
      have hsq : ‖u - v‖ ^ 2 < ((2 : ℝ) ^ (k - 1)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ j : Fin d, ‖(u - v) j‖ ^ 2
            < ∑ _j : Fin d, ((2 : ℝ) ^ (k - 1) / Real.sqrt d) ^ 2 := by
              refine Finset.sum_lt_sum_of_nonempty
                (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun j _ ↦ ?_
              rw [PiLp.sub_apply, Real.norm_eq_abs]
              exact pow_lt_pow_left₀ (hnone j) (abs_nonneg _) (by norm_num)
          _ = (d : ℝ) * ((2 : ℝ) ^ (k - 1) / Real.sqrt d) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ((2 : ℝ) ^ (k - 1)) ^ 2 := by
              rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
              have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hd_ne]
      exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) h2k_lo 2) hsq
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hstep_pos : (0 : ℝ) < (2 : ℝ) ^ (k - (s₀ : ℤ)) := by positivity
    have hgap_lo : (2 : ℝ) ≤ |u j₀ / (2 : ℝ) ^ (k - (s₀ : ℤ)) -
        v j₀ / (2 : ℝ) ^ (k - (s₀ : ℤ))| := by
      rw [← sub_div, abs_div, abs_of_pos hstep_pos, le_div_iff₀ hstep_pos]
      have h1 : (2 : ℝ) ^ (k - 1) =
          (2 : ℝ) ^ (s₀ - 1 : ℤ) * (2 : ℝ) ^ (k - (s₀ : ℤ)) := by
        rw [← zpow_add₀ two_ne_zero]; congr 1; omega
      have h2 : 2 * Real.sqrt d ≤ (2 : ℝ) ^ (s₀ - 1 : ℤ) := by
        have h2s : (2 : ℝ) ^ (s₀ - 1 : ℤ) * 2 = (2 : ℝ) ^ s₀ := by
          have h := (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) ((s₀ : ℤ) - 1) 1).symm
          rw [sub_add_cancel, zpow_one, zpow_natCast] at h
          exact h
        have hsqrt_le : Real.sqrt d ≤ (d : ℝ) := by
          have h1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have h2' : Real.sqrt d ≤ Real.sqrt ((d : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
          rwa [Real.sqrt_sq (Nat.cast_nonneg d)] at h2'
        linarith
      calc 2 * (2 : ℝ) ^ (k - (s₀ : ℤ))
          ≤ ((2 : ℝ) ^ (s₀ - 1 : ℤ) / Real.sqrt d) * (2 : ℝ) ^ (k - (s₀ : ℤ)) := by
            refine mul_le_mul_of_nonneg_right ?_ hstep_pos.le
            rw [le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))]
            exact h2
        _ = (2 : ℝ) ^ (k - 1) / Real.sqrt d := by rw [h1]; ring
        _ ≤ |u j₀ - v j₀| := hj₀
    have hgap_hi : |u j₀ / (2 : ℝ) ^ (k - (s₀ : ℤ)) -
        v j₀ / (2 : ℝ) ^ (k - (s₀ : ℤ))| < (2 : ℝ) ^ s₀ := by
      rw [← sub_div, abs_div, abs_of_pos hstep_pos, div_lt_iff₀ hstep_pos]
      have hcoord : |u j₀ - v j₀| ≤ ‖u - v‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) j₀
      have h1 : |u j₀ - v j₀| < (2 : ℝ) ^ k := hcoord.trans_lt h2k_hi
      have h2 : (2 : ℝ) ^ s₀ * (2 : ℝ) ^ (k - (s₀ : ℤ)) = (2 : ℝ) ^ k := by
        rw [← zpow_natCast (2 : ℝ) s₀, ← zpow_add₀ two_ne_zero]; congr 1; omega
      linarith
    let a₁ : ℤ := ⌊u j₀ / (2 : ℝ) ^ (k - (s₀ : ℤ))⌋
    let a₂ : ℤ := ⌊v j₀ / (2 : ℝ) ^ (k - (s₀ : ℤ))⌋
    have ha_ne : a₁ ≠ a₂ := by
      intro heq
      have h1 := Int.floor_le (u j₀ / (2 : ℝ) ^ (k - (s₀ : ℤ)))
      have h2 := Int.lt_floor_add_one (u j₀ / (2 : ℝ) ^ (k - (s₀ : ℤ)))
      have h3 := Int.floor_le (v j₀ / (2 : ℝ) ^ (k - (s₀ : ℤ)))
      have h4 := Int.lt_floor_add_one (v j₀ / (2 : ℝ) ^ (k - (s₀ : ℤ)))
      have hdiff_lt1 : |u j₀ / (2 : ℝ) ^ (k - (s₀ : ℤ)) -
          v j₀ / (2 : ℝ) ^ (k - (s₀ : ℤ))| < 1 := by
        dsimp [a₁, a₂] at heq
        rw [heq] at h1 h2
        rw [abs_lt]; constructor <;> linarith
      linarith
    have ha_diff_lt : |a₁ - a₂| < (M₀ : ℤ) := by
      have h1 := Int.floor_le (u j₀ / (2 : ℝ) ^ (k - (s₀ : ℤ)))
      have h2 := Int.lt_floor_add_one (u j₀ / (2 : ℝ) ^ (k - (s₀ : ℤ)))
      have h3 := Int.floor_le (v j₀ / (2 : ℝ) ^ (k - (s₀ : ℤ)))
      have h4 := Int.lt_floor_add_one (v j₀ / (2 : ℝ) ^ (k - (s₀ : ℤ)))
      have habs_r : |((a₁ - a₂ : ℤ) : ℝ)| < ((M₀ : ℕ) : ℝ) := by
        have hbound_r := abs_lt.mp hgap_hi
        have hM₀_r : ((M₀ : ℕ) : ℝ) = (2 : ℝ) ^ s₀ + 2 := by
          rw [hM₀_eq]; push_cast; rfl
        rw [hM₀_r, abs_lt]; push_cast
        constructor <;> linarith
      exact_mod_cast habs_r
    have hmod_eq : a₁ % (M₀ : ℤ) = a₂ % (M₀ : ℤ) := by
      have hj_eq := congr_arg (fun c : Fin d → Fin M₀ ↦ (c j₀).1) hcol_eq
      change (a₁ % (M₀ : ℤ)).toNat = (a₂ % (M₀ : ℤ)).toNat at hj_eq
      have hnn1 : 0 ≤ a₁ % (M₀ : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hM₀_pos.ne')
      have hnn2 : 0 ≤ a₂ % (M₀ : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hM₀_pos.ne')
      omega
    have hdvd : (M₀ : ℤ) ∣ (a₁ - a₂) :=
      Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_eq)
    have hdvd_abs : (M₀ : ℤ) ∣ |a₁ - a₂| := by
      rcases le_or_gt 0 (a₁ - a₂) with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact hdvd.neg_right
    have hle_abs : (M₀ : ℤ) ≤ |a₁ - a₂| :=
      Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ha_ne)) hdvd_abs
    omega
  have hcase : ∀ (a b' : EuclideanSpace ℝ (Fin d)), a ∈ F → b' ∈ F →
      (k, euclidDyadicIdx k a) ∉ 𝒲 →
      b' ∈ euclidDyadicCube3 d k (euclidDyadicIdx k a) →
      ‖a - b'‖ = ‖u - v‖ →
      ‖a - b'‖ ≤ 4 / (3 * δ₀) * ‖g a - g b'‖ := by
    intro a b' ha _ ha𝒲 hb3 hnorm_eq
    obtain ⟨c, L, happ, hnondeg⟩ := hF_nondeg a ha hk_le ha𝒲
    have hab_pos : 0 < ‖a - b'‖ := by rwa [hnorm_eq]
    let w₀ : EuclideanSpace ℝ (Fin d) := ‖a - b'‖⁻¹ • (a - b')
    have hw₀ : ‖w₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hab_pos.le),
        inv_mul_cancel₀ hab_pos.ne']
    have hLab : δ₀ * ‖a - b'‖ ≤ ‖L (a - b')‖ := by
      have h1 := (hnondeg w₀ hw₀).le
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hab_pos.le),
        inv_mul_eq_div, le_div_iff₀ hab_pos] at h1
      exact h1
    have ha3 : a ∈ euclidDyadicCube3 d k (euclidDyadicIdx k a) := fun j ↦ by
      have := mem_euclidDyadicCube_idx k a j
      constructor <;> linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
    have herr_a := happ a ha3
    have herr_b := happ b' hb3
    have htri : ‖L (a - b')‖ ≤
        ‖g a - g b'‖ + ‖g a - (c + L a)‖ + ‖g b' - (c + L b')‖ := by
      have hsplit : L (a - b') =
          (g a - g b') - (g a - (c + L a)) + (g b' - (c + L b')) := by
        rw [map_sub]; abel
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    have h2k_le : (2 : ℝ) ^ k ≤ 2 * ‖a - b'‖ := by
      have h1 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = 1 + (k - 1) by omega, zpow_add₀ two_ne_zero, zpow_one]
      linarith
    have hlower : (3 * δ₀ / 4) * ‖a - b'‖ ≤ ‖g a - g b'‖ := by nlinarith
    have h3δ_pos : 0 < 3 * δ₀ := by positivity
    calc ‖a - b'‖ = (4 / (3 * δ₀)) * ((3 * δ₀ / 4) * ‖a - b'‖) := by
          field_simp [h3δ_pos.ne']
      _ ≤ 4 / (3 * δ₀) * ‖g a - g b'‖ :=
          mul_le_mul_of_nonneg_left hlower (by positivity)
  by_cases hwu : (k, euclidDyadicIdx k u) ∈ 𝒲
  · have hwv : (k, euclidDyadicIdx k v) ∉ 𝒲 := fun h ↦ hnot_both ⟨hwu, h⟩
    have h1 := hcase v u hv hu hwv hu_in_3v (norm_sub_rev v u)
    rwa [norm_sub_rev v u, norm_sub_rev (g v) (g u)] at h1
  · exact hcase u v hu hv hwu hv_in_3u rfl

/-- Chebyshev $L^1$ bound for the wiggly-cube counting function from the Dorronsoro cube Carleson
bound on a compactly supported Lipschitz cutoff `G₀`. -/
private theorem wiggly_counting_lintegral_le {m d : ℕ} {M₂ : ℝ≥0}
    {ε₀ C_cube r C_supp : ℝ}
    (hε₀ : 0 < ε₀) (hCcube : 0 < C_cube) (hr : 0 < r) (hCsupp : 0 < C_supp)
    {G₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hG₀_carleson :
      (∑' (k : ℤ) (m' : Fin d → ℤ),
        volume (euclidDyadicCube d k m') * dorronsoroCubeGamma (M₂ : ℝ) G₀ k m') ≤
        ENNReal.ofReal (C_cube * (M₂ : ℝ) ^ 2) * volume (tsupport G₀))
    (hvol_tsupp : volume (tsupport G₀) ≤ ENNReal.ofReal (C_supp * r ^ d))
    (𝒲 : Set (ℤ × (Fin d → ℤ)))
    (h𝒲_gt : ∀ p ∈ 𝒲,
      ENNReal.ofReal ε₀ < dorronsoroCubeGamma (M₂ : ℝ) G₀ p.1 p.2) :
    ∫⁻ u, (∑' p : 𝒲,
      (euclidDyadicCube d p.1.1 p.1.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) u) ≤
      ENNReal.ofReal (C_cube * (M₂ : ℝ) ^ 2 * C_supp / ε₀ * r ^ d) := by
  have h1 : ENNReal.ofReal ε₀ *
      ∫⁻ u, (∑' p : 𝒲,
        (euclidDyadicCube d p.1.1 p.1.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) u) ≤
      ENNReal.ofReal (C_cube * (M₂ : ℝ) ^ 2) * volume (tsupport G₀) := by
    have htsum :
        ∫⁻ u, (∑' p : 𝒲,
          (euclidDyadicCube d p.1.1 p.1.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) u) =
        ∑' p : 𝒲,
          ∫⁻ u, (euclidDyadicCube d p.1.1 p.1.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) u :=
      lintegral_tsum fun p ↦
        (measurable_const.indicator (measurableSet_euclidDyadicCube d p.1.1 p.1.2)).aemeasurable
    rw [htsum, ← ENNReal.tsum_mul_left]
    calc ∑' p : 𝒲, ENNReal.ofReal ε₀ *
            ∫⁻ u, (euclidDyadicCube d p.1.1 p.1.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) u
        = ∑' p : 𝒲, ENNReal.ofReal ε₀ * volume (euclidDyadicCube d p.1.1 p.1.2) := by
          refine tsum_congr fun p ↦ ?_
          rw [lintegral_indicator_const (measurableSet_euclidDyadicCube d p.1.1 p.1.2), one_mul]
      _ ≤ ∑' p : 𝒲, volume (euclidDyadicCube d p.1.1 p.1.2) *
            dorronsoroCubeGamma (M₂ : ℝ) G₀ p.1.1 p.1.2 := by
          refine tsum_le_tsum fun p ↦ ?_
          rw [mul_comm]
          exact mul_le_mul_right (h𝒲_gt p.1 p.2).le _
      _ ≤ ∑' p : ℤ × (Fin d → ℤ), volume (euclidDyadicCube d p.1 p.2) *
            dorronsoroCubeGamma (M₂ : ℝ) G₀ p.1 p.2 :=
          tsum_comp_le_tsum_of_injective Subtype.val_injective (fun p : ℤ × (Fin d → ℤ) ↦
            volume (euclidDyadicCube d p.1 p.2) *
              dorronsoroCubeGamma (M₂ : ℝ) G₀ p.1 p.2)
      _ = ∑' k : ℤ, ∑' m' : Fin d → ℤ, volume (euclidDyadicCube d k m') *
            dorronsoroCubeGamma (M₂ : ℝ) G₀ k m' := tsum_prod'
      _ ≤ ENNReal.ofReal (C_cube * (M₂ : ℝ) ^ 2) * volume (tsupport G₀) := hG₀_carleson
  have h2 : ENNReal.ofReal ε₀ *
      ∫⁻ u, (∑' p : 𝒲,
        (euclidDyadicCube d p.1.1 p.1.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) u) ≤
      ENNReal.ofReal ε₀ *
        ENNReal.ofReal (C_cube * (M₂ : ℝ) ^ 2 * C_supp / ε₀ * r ^ d) := by
    refine h1.trans ((mul_le_mul_right hvol_tsupp _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hε₀.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp [hε₀.ne']
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hε₀).ne'
    ENNReal.ofReal_ne_top).mp h2

end BiLipschitzHelpers

section BiLipschitzPieces

/-- **Probabilistic coloring step (David–Semmes BPLI $\implies$ compact BPBI).** Every
$(d, C, \theta, M)$-uniformly rectifiable set $E \subseteq \mathbb{R}^m$ ($d \ge 1$) has compact
big pieces of bi-Lipschitz images with uniform constants $(\theta', L_1, L_2)$ depending only on
$(m, d, C, \theta, M)$. -/
theorem exists_compact_bilipschitz_piece_of_ur {m d : ℕ} (hd : 1 ≤ d)
    {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ) {M : ℝ≥0} (hM : 0 < (M : ℝ)) :
    ∃ (θ' : ℝ) (L₁ L₂ : ℝ≥0), 0 < θ' ∧ 0 < (L₁ : ℝ) ∧ 0 < (L₂ : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin m))⦄, IsUniformlyRectifiableSetWith d C θ M E →
        ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, x ∈ E →
          ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
            ∃ (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
              (F : Set (EuclideanSpace ℝ (Fin d))),
              IsCompact F ∧ F ⊆ Metric.ball 0 r ∧
              LipschitzWith L₁ g ∧
              (∀ u ∈ F, ∀ v ∈ F, dist u v ≤ (L₂ : ℝ) * dist (g u) (g v)) ∧
              g '' F ⊆ E ∩ Metric.ball x r ∧
              ENNReal.ofReal (θ' * r ^ d) ≤ μH[d] (g '' F) := by
  let M₁ : ℝ≥0 := Real.toNNReal (Real.sqrt m * (M : ℝ) + 1)
  have hM₁_pos : 0 < (M₁ : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]; positivity
  let M₂ : ℝ≥0 := 3 * M₁
  have hM₂_pos : 0 < (M₂ : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_ofNat]; positivity
  obtain ⟨C_deg, hCdeg_pos, hCdeg⟩ :=
    hausdorffMeasure_image_cube_le_of_degenerate (m := m) (d := d) hd hC hM₂_pos
  obtain ⟨C_cube, hCcube_pos, hCcube⟩ := dorronsoro_dyadic_cube_tsum_le (d := d) (N := m) hd
  have hvol1_lt : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
    measure_closedBall_lt_top
  let v₁ : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal + 1
  have hv₁_pos : 0 < v₁ := by positivity
  let R₀ : ℝ := 8 * Real.sqrt d + 1
  have hR₀_pos : 0 < R₀ := by positivity
  let C_ball : ℝ := R₀ ^ d * v₁
  have hCball_pos : 0 < C_ball := by positivity
  let C_supp : ℝ := (2 * R₀) ^ d * v₁
  have hCsupp_pos : 0 < C_supp := by positivity
  let δ₀ : ℝ := min (1 / 2) (θ / (4 * C_deg * C_ball + 1))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le1 : δ₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδ₀_deg : C_deg * δ₀ * C_ball ≤ θ / 4 := by
    have h1 : δ₀ ≤ θ / (4 * C_deg * C_ball + 1) := min_le_right _ _
    have h2 : 0 < 4 * C_deg * C_ball + 1 := by positivity
    have h3 : δ₀ * (4 * C_deg * C_ball + 1) ≤ θ := (le_div_iff₀ h2).mp h1
    nlinarith
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := norm_le_of_setLAverage_sq_le_of_lipschitzOn
    (d := d) (N := m) (K := 2 * (M₂ : ℝ)) (ε := δ₀ / 16) (by positivity) (by positivity)
  let ε₀ : ℝ := η₀ / 2
  have hε₀_pos : 0 < ε₀ := half_pos hη₀_pos
  let C_W : ℝ := C_cube * (M₂ : ℝ) ^ 2 * C_supp / ε₀
  have hCW_pos : 0 < C_W := by positivity
  let α_d : ℝ≥0 := addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]
  have hα_pos : 0 < (α_d : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
      (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d))
  let K₀ : ℕ := Nat.ceil (4 * (M₁ : ℝ) ^ d * (α_d : ℝ)⁻¹ * C_W / θ) + 1
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by positivity
  let s₀ : ℕ := Nat.clog 2 (4 * d + 1)
  have h2s₀_ge : (4 * d + 1 : ℝ) ≤ (2 : ℝ) ^ s₀ := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (4 * d + 1)
  let M₀ : ℕ := 2 ^ s₀ + 2
  have hM₀_pos : 0 < M₀ := by positivity
  let cardC : ℕ := Fintype.card (Fin d → Fin M₀)
  have hcardC_pos : 0 < cardC := by
    dsimp [cardC]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact pow_pos hM₀_pos d
  let L₂ : ℝ≥0 := Real.toNNReal (4 / (3 * δ₀))
  have hL₂_pos : 0 < (L₂ : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]; positivity
  let θ' : ℝ := (L₂ : ℝ)⁻¹ ^ d * (α_d : ℝ)⁻¹ *
    ((1 / 4) * ((cardC : ℝ)⁻¹ ^ K₀) * ((α_d : ℝ) * θ / (2 * (M₁ : ℝ) ^ d)))
  have hθ'_pos : 0 < θ' := by positivity
  refine ⟨θ', M₁, L₂, hθ'_pos, hM₁_pos, hL₂_pos, fun E hUR x hx r hr hr_diam ↦ ?_⟩
  obtain ⟨g_loc, hg_loc_lip, hg_loc_meas⟩ := hUR.exists_lipschitz_piece hx hr hr_diam
  obtain ⟨g, hg_lip0, hg_eq⟩ := exists_lipschitzWith_extension_of_lipschitzOnWith hg_loc_lip
  have hg_lip : LipschitzWith M₁ g := hg_lip0.weaken (by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    linarith)
  let A : Set (EuclideanSpace ℝ (Fin d)) :=
    {u ∈ Metric.ball 0 r | g u ∈ E ∩ Metric.ball x r}
  have hA_meas : MeasurableSet A :=
    measurableSet_ball.inter
      ((hUR.isADRegularSetWith.isClosed.measurableSet.inter measurableSet_ball).preimage
        hg_lip.continuous.measurable)
  have hgA_eq : g '' A = E ∩ Metric.ball x r ∩ g_loc '' Metric.ball 0 r := by
    ext y
    constructor
    · rintro ⟨u, ⟨huB, huE⟩, rfl⟩
      exact ⟨huE, u, huB, hg_eq huB⟩
    · rintro ⟨hyE, u, huB, rfl⟩
      exact ⟨u, ⟨huB, by rwa [← hg_eq huB]⟩, (hg_eq huB).symm⟩
  have hgA_meas : ENNReal.ofReal (θ * r ^ d) ≤ μH[d] (g '' A) := by
    rw [hgA_eq]; exact hg_loc_meas
  let k₀ : ℤ := ⌈Real.logb 2 (2 * r)⌉
  have hk₀_lo : 2 * r ≤ (2 : ℝ) ^ k₀ := by
    have hlog : Real.logb 2 (2 * r) ≤ (k₀ : ℝ) := Int.le_ceil _
    calc 2 * r = (2 : ℝ) ^ (Real.logb 2 (2 * r)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
      _ = (2 : ℝ) ^ k₀ := Real.rpow_intCast 2 k₀
  have hk₀_hi : (2 : ℝ) ^ k₀ < 4 * r := by
    have hlog : (k₀ : ℝ) < Real.logb 2 (2 * r) + 1 := Int.ceil_lt_add_one _
    calc (2 : ℝ) ^ k₀ = (2 : ℝ) ^ (k₀ : ℝ) := (Real.rpow_intCast 2 k₀).symm
      _ < (2 : ℝ) ^ (Real.logb 2 (2 * r) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog
      _ = (2 : ℝ) ^ (Real.logb 2 (2 * r)) * 2 := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
      _ = 4 * r := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]; ring
  let R_cut : ℝ := R₀ * r
  have hRcut_pos : 0 < R_cut := by positivity
  let G₀ := lipschitzCutoffMap R_cut g
  have hG₀_lip : LipschitzWith M₂ G₀ := lipschitzWith_lipschitzCutoffMap hRcut_pos hg_lip
  have hG₀_cpt : HasCompactSupport G₀ := hasCompactSupport_lipschitzCutoffMap hRcut_pos g
  have hcube3_sub : ∀ {k : ℤ} {m' : Fin d → ℤ}, k ≤ k₀ →
      (euclidDyadicCube d k m' ∩ Metric.ball 0 r).Nonempty →
      euclidDyadicCube3 d k m' ⊆ Metric.closedBall 0 R_cut := by
    rintro k m' hk ⟨u₀, hu₀Q, hu₀B⟩ v hv3
    rw [Metric.mem_closedBall, dist_zero_right]
    have h2k_le : (2 : ℝ) ^ k ≤ 4 * r :=
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk).trans hk₀_hi.le
    have hdiff : ‖v - u₀‖ ≤ 8 * Real.sqrt d * r := by
      have hsq : ‖v - u₀‖ ^ 2 ≤ (8 * Real.sqrt d * r) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ j : Fin d, ‖(v - u₀) j‖ ^ 2
            ≤ ∑ _j : Fin d, (8 * r) ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [PiLp.sub_apply, Real.norm_eq_abs]
              have h1 := hu₀Q j; have h2 := hv3 j
              have habs : |v j - u₀ j| ≤ 2 * (2 : ℝ) ^ k := by
                rw [abs_le]; constructor <;> linarith
              exact pow_le_pow_left₀ (abs_nonneg _) (habs.trans (by linarith)) 2
          _ = (d : ℝ) * (8 * r) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = (8 * Real.sqrt d * r) ^ 2 := by
              simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
      exact le_of_sq_le_sq hsq (by positivity)
    have hu₀_lt : ‖u₀‖ < r := by simpa [dist_zero_right] using Metric.mem_ball.mp hu₀B
    calc ‖v‖ = ‖(v - u₀) + u₀‖ := by abel_nf
      _ ≤ ‖v - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ ≤ 8 * Real.sqrt d * r + r := by linarith
      _ = R_cut := by dsimp [R_cut, R₀]; ring
  have hvol_closedBall : ∀ s : ℝ, 0 < s →
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) s) ≤
        ENNReal.ofReal (s ^ d * v₁) := by
    intro s hs
    have heq : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) s =
        s • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      ext u
      simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
      refine ⟨fun hu ↦ ⟨s⁻¹ • u, ?_, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_le_iff₀ hs, mul_one]
        exact hu
      · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      · rintro ⟨w, hw, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg hs.le]
        exact mul_le_of_le_one_right hs.le hw
    rw [heq, Measure.addHaar_smul_of_nonneg volume hs.le, finrank_euclideanSpace_fin,
      ← ENNReal.ofReal_toReal hvol1_lt.ne, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [v₁]; nlinarith [pow_nonneg hs.le d]
  have hvol_Rcut : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_cut) ≤
      ENNReal.ofReal (C_ball * r ^ d) := by
    refine (hvol_closedBall R_cut hRcut_pos).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [R_cut, C_ball]; rw [mul_pow]; ring_nf; exact le_rfl
  have hvol_tsupp : volume (tsupport G₀) ≤ ENNReal.ofReal (C_supp * r ^ d) := by
    refine (measure_mono (tsupport_lipschitzCutoffMap_subset hRcut_pos g)).trans ?_
    refine (hvol_closedBall (2 * R_cut) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [R_cut, C_supp]
    rw [show 2 * (R₀ * r) = (2 * R₀) * r by ring, mul_pow]; ring_nf; exact le_rfl
  let 𝒜 : Set (ℤ × (Fin d → ℤ)) :=
    {p | p.1 ≤ k₀ ∧ (euclidDyadicCube d p.1 p.2 ∩ Metric.ball 0 r).Nonempty}
  let 𝒲 : Set (ℤ × (Fin d → ℤ)) :=
    {p ∈ 𝒜 | ENNReal.ofReal ε₀ < dorronsoroCubeGamma (M₂ : ℝ) G₀ p.1 p.2}
  have hgood_approx : ∀ p ∈ 𝒜, p ∉ 𝒲 →
      ∃ (b : EuclideanSpace ℝ (Fin m))
        (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)),
        ‖L‖ ≤ (M₂ : ℝ) ∧
        ∀ v ∈ euclidDyadicCube3 d p.1 p.2,
          ‖g v - (b + L v)‖ ≤ (δ₀ / 16) * (2 : ℝ) ^ p.1 := by
    intro p hp𝒜 hp𝒲
    have hgam_le : dorronsoroCubeGamma (M₂ : ℝ) G₀ p.1 p.2 ≤ ENNReal.ofReal ε₀ :=
      not_lt.mp fun hlt ↦ hp𝒲 ⟨hp𝒜, hlt⟩
    have hgam_lt : dorronsoroCubeGamma (M₂ : ℝ) G₀ p.1 p.2 < ENNReal.ofReal η₀ :=
      hgam_le.trans_lt (ENNReal.ofReal_lt_ofReal_iff hη₀_pos |>.mpr (half_lt_self hη₀_pos))
    obtain ⟨b₀, hb₀⟩ := iInf_lt_iff.mp hgam_lt
    obtain ⟨L, hL⟩ := iInf_lt_iff.mp hb₀
    obtain ⟨hL_le, havg_lt⟩ := iInf_lt_iff.mp hL
    have hlip_diff : LipschitzOnWith (Real.toNNReal (2 * (M₂ : ℝ)))
        (fun v ↦ G₀ v - (b₀ + L v)) (euclidDyadicCube3 d p.1 p.2) := by
      refine LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ ?_
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
      have hsplit :
          (G₀ u - (b₀ + L u)) - (G₀ v - (b₀ + L v)) = (G₀ u - G₀ v) - L (u - v) := by
        rw [map_sub]; abel
      rw [hsplit]
      have h1 : ‖G₀ u - G₀ v‖ ≤ (M₂ : ℝ) * ‖u - v‖ := by
        simpa [dist_eq_norm] using hG₀_lip.dist_le_mul u v
      have h2 : ‖L (u - v)‖ ≤ (M₂ : ℝ) * ‖u - v‖ :=
        (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))
      calc ‖(G₀ u - G₀ v) - L (u - v)‖
          ≤ ‖G₀ u - G₀ v‖ + ‖L (u - v)‖ := norm_sub_le _ _
        _ ≤ (M₂ : ℝ) * ‖u - v‖ + (M₂ : ℝ) * ‖u - v‖ := add_le_add h1 h2
        _ = 2 * (M₂ : ℝ) * ‖u - v‖ := by ring
    have hsup := hη₀ hlip_diff havg_lt.le
    refine ⟨b₀ + g 0, L, hL_le, fun v hv ↦ ?_⟩
    have hv_ball : ‖v‖ ≤ R_cut := by
      have := hcube3_sub hp𝒜.1 hp𝒜.2 hv
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hG₀_v : G₀ v = g v - g 0 := lipschitzCutoffMap_eq_sub hRcut_pos g hv_ball
    have heq : g v - (b₀ + g 0 + L v) = G₀ v - (b₀ + L v) := by rw [hG₀_v]; abel
    rw [heq]; exact hsup v hv
  let 𝒟 : Set (ℤ × (Fin d → ℤ)) :=
    {p ∈ 𝒜 | p ∉ 𝒲 ∧ ∃ (b : EuclideanSpace ℝ (Fin m))
      (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)),
      ‖L‖ ≤ (M₂ : ℝ) ∧
      (∀ v ∈ euclidDyadicCube3 d p.1 p.2,
        ‖g v - (b + L v)‖ ≤ (δ₀ / 16) * (2 : ℝ) ^ p.1) ∧
      (∃ v₀ : EuclideanSpace ℝ (Fin d), ‖v₀‖ = 1 ∧ ‖L v₀‖ ≤ δ₀)}
  -- Step A: Remove degenerate cubes via maximal disjoint subfamily
  obtain ⟨𝒟_max, hDmax_sub, hDmax_union, hDmax_disj⟩ :=
    exists_maximal_dyadic_subfamily k₀ 𝒟 (fun p hp ↦ hp.1.1)
  have hD_meas_le : μH[d] (E ∩ g '' (⋃ p ∈ 𝒟, euclidDyadicCube d p.1 p.2)) ≤
      ENNReal.ofReal ((θ / 4) * r ^ d) := by
    rw [hDmax_union]
    have himg : E ∩ g '' (⋃ p ∈ 𝒟_max, euclidDyadicCube d p.1 p.2) =
        ⋃ p : 𝒟_max, (E ∩ g '' euclidDyadicCube d p.1.1 p.1.2) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_iUnion, Subtype.exists]
      constructor
      · rintro ⟨hyE, u, ⟨p, hp, hu⟩, rfl⟩; exact ⟨p, hp, hyE, u, hu, rfl⟩
      · rintro ⟨p, hp, hyE, u, hu, rfl⟩; exact ⟨hyE, u, ⟨p, hp, hu⟩, rfl⟩
    rw [himg]
    have hdisj_sub : Pairwise fun p q : 𝒟_max ↦
        Disjoint (euclidDyadicCube d p.1.1 p.1.2) (euclidDyadicCube d q.1.1 q.1.2) :=
      fun p q hne ↦ hDmax_disj p.2 q.2 (Subtype.coe_injective.ne hne)
    have hunion_sub : (⋃ p : 𝒟_max, euclidDyadicCube d p.1.1 p.1.2) ⊆
        Metric.closedBall 0 R_cut := by
      refine Set.iUnion_subset fun p u hu ↦ ?_
      have hp := (hDmax_sub p.2).1
      refine hcube3_sub hp.1 hp.2 fun j ↦ ?_
      have := hu j
      constructor <;> linarith [show (0 : ℝ) < (2 : ℝ) ^ p.1.1 by positivity]
    calc μH[d] (⋃ p : 𝒟_max, (E ∩ g '' euclidDyadicCube d p.1.1 p.1.2))
        ≤ ∑' p : 𝒟_max, μH[d] (E ∩ g '' euclidDyadicCube d p.1.1 p.1.2) :=
          measure_iUnion_le _
      _ ≤ ∑' p : 𝒟_max, ENNReal.ofReal (C_deg * δ₀ * ((2 : ℝ) ^ p.1.1) ^ d) := by
          refine tsum_le_tsum fun p ↦ ?_
          obtain ⟨-, -, b, L, hL_le, happ, hv₀⟩ := hDmax_sub p.2
          refine hCdeg hUR.isADRegularSetWith hδ₀_pos hδ₀_le1 (b := b) hL_le
            (fun u hu ↦ ?_) hv₀
          have hu3 : u ∈ euclidDyadicCube3 d p.1.1 p.1.2 := fun j ↦ by
            have := hu j
            constructor <;> linarith [show (0 : ℝ) < (2 : ℝ) ^ p.1.1 by positivity]
          exact (happ u hu3).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = ENNReal.ofReal (C_deg * δ₀) *
            ∑' p : 𝒟_max, volume (euclidDyadicCube d p.1.1 p.1.2) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun p ↦ ?_
          rw [volume_euclidDyadicCube, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (C_deg * δ₀) *
            volume (⋃ p : 𝒟_max, euclidDyadicCube d p.1.1 p.1.2) := by
          rw [measure_iUnion hdisj_sub (fun p ↦ measurableSet_euclidDyadicCube d p.1.1 p.1.2)]
      _ ≤ ENNReal.ofReal (C_deg * δ₀) * ENNReal.ofReal (C_ball * r ^ d) :=
          mul_le_mul_right ((measure_mono hunion_sub).trans hvol_Rcut) _
      _ ≤ ENNReal.ofReal ((θ / 4) * r ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc C_deg * δ₀ * (C_ball * r ^ d) = (C_deg * δ₀ * C_ball) * r ^ d := by ring
            _ ≤ (θ / 4) * r ^ d := mul_le_mul_of_nonneg_right hδ₀_deg (pow_nonneg hr.le d)
  let A' : Set (EuclideanSpace ℝ (Fin d)) := A \ ⋃ p ∈ 𝒟, euclidDyadicCube d p.1 p.2
  have hA'_meas : MeasurableSet A' :=
    hA_meas.diff (MeasurableSet.biUnion (Set.to_countable 𝒟) fun p _ ↦
      measurableSet_euclidDyadicCube d p.1 p.2)
  have hgA'_meas : ENNReal.ofReal ((3 * θ / 4) * r ^ d) ≤ μH[d] (g '' A') := by
    have hsub :
        g '' A ⊆ g '' A' ∪ (E ∩ g '' (⋃ p ∈ 𝒟, euclidDyadicCube d p.1 p.2)) := by
      rintro y ⟨u, huA, rfl⟩
      by_cases huD : u ∈ ⋃ p ∈ 𝒟, euclidDyadicCube d p.1 p.2
      · exact Or.inr ⟨huA.2.1, u, huD, rfl⟩
      · exact Or.inl ⟨u, ⟨huA, huD⟩, rfl⟩
    have hsum : ENNReal.ofReal (θ * r ^ d) ≤
        μH[d] (g '' A') + ENNReal.ofReal ((θ / 4) * r ^ d) :=
      hgA_meas.trans ((measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add_right hD_meas_le _)))
    have hθ_split : ENNReal.ofReal (θ * r ^ d) =
        ENNReal.ofReal ((3 * θ / 4) * r ^ d) + ENNReal.ofReal ((θ / 4) * r ^ d) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    rw [hθ_split] at hsum
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum
  -- Step B: Chebyshev bound on the wiggly counting function
  let N_𝒲 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u ↦
    ∑' p : 𝒲, (euclidDyadicCube d p.1.1 p.1.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) u
  have hN_meas : Measurable N_𝒲 :=
    Measurable.tsum fun p ↦
      measurable_const.indicator (measurableSet_euclidDyadicCube d p.1.1 p.1.2)
  have hN_lint : ∫⁻ u, N_𝒲 u ≤ ENNReal.ofReal (C_W * r ^ d) :=
    wiggly_counting_lintegral_le hε₀_pos hCcube_pos hr hCsupp_pos
      (hCcube hG₀_lip hG₀_cpt) hvol_tsupp 𝒲 (fun _ hp ↦ hp.2)
  let B_bad : Set (EuclideanSpace ℝ (Fin d)) := {u ∈ A' | (K₀ : ℝ≥0∞) < N_𝒲 u}
  have hBbad_vol : volume B_bad ≤ ENNReal.ofReal (C_W * r ^ d / (K₀ : ℝ)) := by
    have hsub : B_bad ⊆ {u | (K₀ : ℝ≥0∞) ≤ N_𝒲 u} := fun u hu ↦ hu.2.le
    have hmarkov : (K₀ : ℝ≥0∞) * volume B_bad ≤ ∫⁻ u, N_𝒲 u :=
      (mul_le_mul_right (measure_mono hsub) _).trans
        (mul_meas_ge_le_lintegral₀ hN_meas.aemeasurable (K₀ : ℝ≥0∞))
    have h2 : (K₀ : ℝ≥0∞) * volume B_bad ≤
        (K₀ : ℝ≥0∞) * ENNReal.ofReal (C_W * r ^ d / (K₀ : ℝ)) := by
      refine hmarkov.trans (hN_lint.trans_eq ?_)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K₀)]
      congr 1; field_simp [hK₀_pos.ne']
    exact (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top K₀)).mp h2
  have hgBbad_le : μH[d] (g '' B_bad) ≤ ENNReal.ofReal ((θ / 4) * r ^ d) := by
    calc μH[d] (g '' B_bad)
        ≤ (M₁ : ℝ≥0∞) ^ (d : ℝ) * μH[d] B_bad :=
          hg_lip.hausdorffMeasure_image_le (Nat.cast_nonneg d) B_bad
      _ = ENNReal.ofReal ((M₁ : ℝ) ^ d * (α_d : ℝ)⁻¹) * volume B_bad := by
          rw [ENNReal.rpow_natCast, hausdorffMeasure_eq_inv_scalarFactor_mul_volume, ← mul_assoc]
          congr 1
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow M₁.coe_nonneg,
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_inv_of_pos hα_pos, ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal ((M₁ : ℝ) ^ d * (α_d : ℝ)⁻¹) *
            ENNReal.ofReal (C_W * r ^ d / (K₀ : ℝ)) := mul_le_mul_right hBbad_vol _
      _ ≤ ENNReal.ofReal ((θ / 4) * r ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hK_ge : 4 * (M₁ : ℝ) ^ d * (α_d : ℝ)⁻¹ * C_W / θ ≤ (K₀ : ℝ) := by
            dsimp [K₀]; push_cast
            linarith [Nat.le_ceil (4 * (M₁ : ℝ) ^ d * (α_d : ℝ)⁻¹ * C_W / θ)]
          have h1 : (M₁ : ℝ) ^ d * (α_d : ℝ)⁻¹ * C_W / (K₀ : ℝ) ≤ θ / 4 := by
            rw [div_le_iff₀ hK₀_pos]
            have h2 := (div_le_iff₀ hθ).mp hK_ge
            linarith
          calc (M₁ : ℝ) ^ d * (α_d : ℝ)⁻¹ * (C_W * r ^ d / (K₀ : ℝ))
              = ((M₁ : ℝ) ^ d * (α_d : ℝ)⁻¹ * C_W / (K₀ : ℝ)) * r ^ d := by ring
            _ ≤ (θ / 4) * r ^ d := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr.le d)
  let A'' : Set (EuclideanSpace ℝ (Fin d)) := {u ∈ A' | N_𝒲 u ≤ (K₀ : ℝ≥0∞)}
  have hA''_meas : MeasurableSet A'' :=
    hA'_meas.inter (measurableSet_le hN_meas measurable_const)
  have hgA''_meas : ENNReal.ofReal ((θ / 2) * r ^ d) ≤ μH[d] (g '' A'') := by
    have hsub : g '' A' ⊆ g '' A'' ∪ g '' B_bad := by
      rintro y ⟨u, huA', rfl⟩
      rcases le_or_gt (N_𝒲 u) (K₀ : ℝ≥0∞) with hle | hgt
      · exact Or.inl ⟨u, ⟨huA', hle⟩, rfl⟩
      · exact Or.inr ⟨u, ⟨huA', hgt⟩, rfl⟩
    have hsum : ENNReal.ofReal ((3 * θ / 4) * r ^ d) ≤
        μH[d] (g '' A'') + ENNReal.ofReal ((θ / 4) * r ^ d) :=
      hgA'_meas.trans ((measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add_right hgBbad_le _)))
    have hsplit : ENNReal.ofReal ((3 * θ / 4) * r ^ d) =
        ENNReal.ofReal ((θ / 2) * r ^ d) + ENNReal.ofReal ((θ / 4) * r ^ d) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    rw [hsplit] at hsum
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum
  have hvol_A'' :
      ENNReal.ofReal ((α_d : ℝ) * θ / (2 * (M₁ : ℝ) ^ d) * r ^ d) ≤ volume A'' := by
    have h1 : ENNReal.ofReal ((θ / 2) * r ^ d) ≤
        ENNReal.ofReal ((M₁ : ℝ) ^ d * (α_d : ℝ)⁻¹) * volume A'' := by
      refine hgA''_meas.trans
        ((hg_lip.hausdorffMeasure_image_le (Nat.cast_nonneg d) A'').trans_eq ?_)
      rw [ENNReal.rpow_natCast, hausdorffMeasure_eq_inv_scalarFactor_mul_volume, ← mul_assoc]
      congr 1
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow M₁.coe_nonneg,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_inv_of_pos hα_pos, ENNReal.ofReal_coe_nnreal]
    have h2 : ENNReal.ofReal ((M₁ : ℝ) ^ d * (α_d : ℝ)⁻¹) *
        ENNReal.ofReal ((α_d : ℝ) * θ / (2 * (M₁ : ℝ) ^ d) * r ^ d) ≤
        ENNReal.ofReal ((M₁ : ℝ) ^ d * (α_d : ℝ)⁻¹) * volume A'' := by
      refine le_trans ?_ h1
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      field_simp [hα_pos.ne', hM₁_pos.ne']
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top).mp h2
  -- Step C: Probabilistic coloring selection and anti-Lipschitz verification
  obtain ⟨h₀, F, hF_cpt, hFA'', hF_col, hF_vol⟩ :=
    probabilistic_coloring_selection s₀ M₀ K₀ hM₀_pos k₀ (by positivity) 𝒲 A''
      hA''_meas (fun _ hu ↦ hu.1.1.1) (fun _ hu ↦ hu.2) hvol_A''
  have hF_ball : F ⊆ Metric.ball 0 r := fun _ hu ↦ (hFA'' hu).1.1.1
  have hF_nondeg : ∀ u ∈ F, ∀ {k : ℤ}, k ≤ k₀ → (k, euclidDyadicIdx k u) ∉ 𝒲 →
      ∃ (b : EuclideanSpace ℝ (Fin m))
        (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)),
        (∀ v ∈ euclidDyadicCube3 d k (euclidDyadicIdx k u),
          ‖g v - (b + L v)‖ ≤ (δ₀ / 16) * (2 : ℝ) ^ k) ∧
        (∀ w₀ : EuclideanSpace ℝ (Fin d), ‖w₀‖ = 1 → δ₀ < ‖L w₀‖) := by
    intro u hu k hk hnotW
    have hp𝒜 : (k, euclidDyadicIdx k u) ∈ 𝒜 :=
      ⟨hk, u, mem_euclidDyadicCube_idx k u, hF_ball hu⟩
    obtain ⟨b, L, hL_le, happ⟩ := hgood_approx _ hp𝒜 hnotW
    have hu_notD : (k, euclidDyadicIdx k u) ∉ 𝒟 := fun hD ↦
      (hFA'' hu).1.2 (Set.mem_iUnion₂.mpr ⟨(k, euclidDyadicIdx k u), hD,
        mem_euclidDyadicCube_idx k u⟩)
    refine ⟨b, L, happ, fun w₀ hw₀ ↦ ?_⟩
    by_contra hle
    push Not at hle
    exact hu_notD ⟨hp𝒜, hnotW, b, L, hL_le, happ, w₀, hw₀, hle⟩
  have hanti_raw := antilipschitz_of_colored_nondegenerate hd s₀ M₀ h2s₀_ge rfl hM₀_pos
    k₀ hδ₀_pos hk₀_lo 𝒲 F hF_ball h₀ hF_col hF_nondeg
  have hanti : ∀ u ∈ F, ∀ v ∈ F, dist u v ≤ (L₂ : ℝ) * dist (g u) (g v) := by
    intro u hu v hv
    rw [show (L₂ : ℝ) = 4 / (3 * δ₀) from Real.coe_toNNReal _ (by positivity)]
    exact hanti_raw u hu v hv
  refine ⟨g, F, hF_cpt, hF_ball, hg_lip, hanti, ?_, ?_⟩
  · rintro _ ⟨u, huF, rfl⟩
    exact (hFA'' huF).1.1.2
  · have hinj : Set.InjOn g F := fun u hu v hv hguv ↦ by
      have h1 := hanti u hu v hv
      rw [hguv, dist_self, mul_zero] at h1
      exact dist_le_zero.mp h1
    have hinv_lip : LipschitzOnWith L₂ (Function.invFunOn g F) (g '' F) := by
      refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
      obtain ⟨u₁, hu₁, rfl⟩ := hy₁
      obtain ⟨u₂, hu₂, rfl⟩ := hy₂
      rw [hinj.leftInvOn_invFunOn hu₁, hinj.leftInvOn_invFunOn hu₂]
      exact hanti u₁ hu₁ u₂ hu₂
    have himg_inv : Function.invFunOn g F '' (g '' F) = F := by
      ext u
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        rwa [hinj.leftInvOn_invFunOn hv]
      · intro hu
        exact ⟨g u, ⟨u, hu, rfl⟩, hinj.leftInvOn_invFunOn hu⟩
    have hF_le : μH[d] F ≤ (L₂ : ℝ≥0∞) ^ (d : ℝ) * μH[d] (g '' F) := by
      have h1 := hinv_lip.hausdorffMeasure_image_le (Nat.cast_nonneg d)
      rwa [himg_inv] at h1
    have hmul : (L₂ : ℝ≥0∞) ^ d * ENNReal.ofReal (θ' * r ^ d) ≤
        (L₂ : ℝ≥0∞) ^ d * μH[d] (g '' F) := by
      refine le_trans ?_ (by simpa [ENNReal.rpow_natCast] using hF_le)
      rw [hausdorffMeasure_eq_inv_scalarFactor_mul_volume]
      refine le_trans ?_ (mul_le_mul_right hF_vol.le _)
      change (L₂ : ℝ≥0∞) ^ d * ENNReal.ofReal (θ' * r ^ d) ≤
        (α_d : ℝ≥0∞)⁻¹ * ENNReal.ofReal
          (1 / 4 * (↑cardC)⁻¹ ^ K₀ * (↑α_d * θ / (2 * ↑M₁ ^ d) * r ^ d))
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow L₂.coe_nonneg,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_inv_of_pos hα_pos, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      dsimp [θ', cardC]
      have hL₂_d_ne : (L₂ : ℝ) ^ d ≠ 0 := (pow_pos hL₂_pos d).ne'
      rw [inv_pow]
      field_simp [hL₂_d_ne, hα_pos.ne']
    exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero d (by exact_mod_cast hL₂_pos.ne'))
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)).mp hmul

/-- **Global bi-Lipschitz extension in $\mathbb{R}^{m + d}$.** For every $(d, C, \theta, M)$-UR set
$E \subseteq \mathbb{R}^m$ ($d \ge 1$), every $x \in E$, and every $0 < r \le \mathrm{diam}(E)$,
there exist a global bi-Lipschitz map $g_{\mathrm{ext}} : \mathbb{R}^d \to \mathbb{R}^{m + d}$
and a compact subset $K \subseteq E \cap B(x, r)$ such that
`euclidEmbedLeft '' K ⊆ Set.range g_ext`, $\mathcal{H}^d(K) \ge \theta' r^d$, and
$\mathrm{range}(g_{\mathrm{ext}})$ is globally $(d, C_\Gamma)$-ADR with infinite diameter, all
constants depending only on $(m, d, C, \theta, M)$. -/
theorem exists_global_bilipschitz_of_ur {m d : ℕ} (hd : 1 ≤ d)
    {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ) {M : ℝ≥0} (hM : 0 < (M : ℝ)) :
    ∃ (θ' C_Γ : ℝ) (L_lip L_anti : ℝ≥0),
      0 < θ' ∧ 0 < C_Γ ∧ 0 < (L_lip : ℝ) ∧ 0 < (L_anti : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin m))⦄, IsUniformlyRectifiableSetWith d C θ M E →
        ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, x ∈ E →
          ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
            ∃ (g_ext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m + d)))
              (K : Set (EuclideanSpace ℝ (Fin m))),
              IsCompact K ∧ K ⊆ E ∩ Metric.ball x r ∧
              ENNReal.ofReal (θ' * r ^ d) ≤ μH[d] K ∧
              euclidEmbedLeft '' K ⊆ Set.range g_ext ∧
              LipschitzWith L_lip g_ext ∧ AntilipschitzWith L_anti g_ext ∧
              IsADRegularSetWith d C_Γ (Set.range g_ext) ∧
              Metric.ediam (Set.range g_ext) = ⊤ := by
  obtain ⟨θ', L₁, L₂, hθ', hL₁, hL₂, hbpbi⟩ :=
    exists_compact_bilipschitz_piece_of_ur (m := m) (d := d) hd hC hθ hM
  let L₃ : ℝ≥0 := Real.toNNReal (Real.sqrt d * (L₂ : ℝ) + 1)
  have hL₃_pos : 0 < (L₃ : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]; positivity
  let L_lip : ℝ≥0 := L₁ + 1 + L₃ * L₁
  have hLlip_pos : 0 < (L_lip : ℝ) := by
    rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul]; positivity
  let L_anti : ℝ≥0 := 1 + L₃
  have hLanti_pos : 0 < (L_anti : ℝ) := by
    rw [NNReal.coe_add, NNReal.coe_one]; positivity
  let ω : ℝ := (μH[d] (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  let C_Γ : ℝ := max ((L_lip : ℝ) ^ d * (L_anti : ℝ) ^ d * ω + 1)
    ((L_anti : ℝ) ^ d * (L_lip : ℝ) ^ d / ω + 1)
  have hCΓ_pos : 0 < C_Γ := lt_max_of_lt_left (by positivity)
  refine ⟨θ', C_Γ, L_lip, L_anti, hθ', hCΓ_pos, hLlip_pos, hLanti_pos,
    fun E hUR x hx r hr hr_diam ↦ ?_⟩
  obtain ⟨g, F, hF_cpt, _, hg_lip, hg_anti, hgF_sub, hgF_meas⟩ := hbpbi hUR hx hr hr_diam
  have hinj : Set.InjOn g F := fun u hu v hv hguv ↦ by
    have h1 := hg_anti u hu v hv
    rw [hguv, dist_self, mul_zero] at h1
    exact dist_le_zero.mp h1
  have hinv_lip : LipschitzOnWith L₂ (Function.invFunOn g F) (g '' F) := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    obtain ⟨u₁, hu₁, rfl⟩ := hy₁
    obtain ⟨u₂, hu₂, rfl⟩ := hy₂
    rw [hinj.leftInvOn_invFunOn hu₁, hinj.leftInvOn_invFunOn hu₂]
    exact hg_anti u₁ hu₁ u₂ hu₂
  obtain ⟨Φ, hΦ_lip0, hΦ_eq⟩ := exists_lipschitzWith_extension_of_lipschitzOnWith hinv_lip
  have hΦ_lip : LipschitzWith L₃ Φ := hΦ_lip0.weaken (by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    linarith)
  let g_ext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m + d)) :=
    fun u ↦ euclidAppend (g u) (u - Φ (g u))
  have hg_ext_lip : LipschitzWith L_lip g_ext := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub :
        g_ext u - g_ext v = euclidAppend (g u - g v) ((u - v) - (Φ (g u) - Φ (g v))) := by
      dsimp [g_ext]
      rw [← euclidAppend_sub]
      congr 1; abel
    rw [hsub]
    have h1 : ‖g u - g v‖ ≤ (L₁ : ℝ) * ‖u - v‖ := by
      simpa [dist_eq_norm] using hg_lip.dist_le_mul u v
    have h2 : ‖Φ (g u) - Φ (g v)‖ ≤ (L₃ : ℝ) * ((L₁ : ℝ) * ‖u - v‖) := by
      calc ‖Φ (g u) - Φ (g v)‖ ≤ (L₃ : ℝ) * ‖g u - g v‖ := by
            simpa [dist_eq_norm] using hΦ_lip.dist_le_mul (g u) (g v)
        _ ≤ (L₃ : ℝ) * ((L₁ : ℝ) * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left h1 L₃.coe_nonneg
    calc ‖euclidAppend (g u - g v) ((u - v) - (Φ (g u) - Φ (g v)))‖
        ≤ ‖g u - g v‖ + ‖(u - v) - (Φ (g u) - Φ (g v))‖ := norm_euclidAppend_le_add _ _
      _ ≤ ‖g u - g v‖ + (‖u - v‖ + ‖Φ (g u) - Φ (g v)‖) := by
          linarith [norm_sub_le (u - v) (Φ (g u) - Φ (g v))]
      _ ≤ (L₁ : ℝ) * ‖u - v‖ +
            (‖u - v‖ + (L₃ : ℝ) * ((L₁ : ℝ) * ‖u - v‖)) := by
          linarith
      _ = (L_lip : ℝ) * ‖u - v‖ := by
          dsimp [L_lip]; ring
  have hg_ext_anti : AntilipschitzWith L_anti g_ext := by
    refine AntilipschitzWith.of_le_mul_dist fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub :
        g_ext u - g_ext v = euclidAppend (g u - g v) ((u - Φ (g u)) - (v - Φ (g v))) := by
      dsimp [g_ext]; rw [← euclidAppend_sub]
    have hleft : ‖g u - g v‖ ≤ ‖g_ext u - g_ext v‖ := by
      rw [hsub]; exact norm_left_le_norm_euclidAppend _ _
    have hright : ‖(u - Φ (g u)) - (v - Φ (g v))‖ ≤ ‖g_ext u - g_ext v‖ := by
      rw [hsub]; exact norm_right_le_norm_euclidAppend _ _
    have hsplit :
        u - v = ((u - Φ (g u)) - (v - Φ (g v))) + (Φ (g u) - Φ (g v)) := by abel
    have hΦ : ‖Φ (g u) - Φ (g v)‖ ≤ (L₃ : ℝ) * ‖g_ext u - g_ext v‖ := by
      calc ‖Φ (g u) - Φ (g v)‖ ≤ (L₃ : ℝ) * ‖g u - g v‖ := by
            simpa [dist_eq_norm] using hΦ_lip.dist_le_mul (g u) (g v)
        _ ≤ (L₃ : ℝ) * ‖g_ext u - g_ext v‖ :=
            mul_le_mul_of_nonneg_left hleft L₃.coe_nonneg
    calc ‖u - v‖
        = ‖((u - Φ (g u)) - (v - Φ (g v))) + (Φ (g u) - Φ (g v))‖ := by rw [hsplit]
      _ ≤ ‖(u - Φ (g u)) - (v - Φ (g v))‖ + ‖Φ (g u) - Φ (g v)‖ := norm_add_le _ _
      _ ≤ ‖g_ext u - g_ext v‖ + (L₃ : ℝ) * ‖g_ext u - g_ext v‖ :=
          add_le_add hright hΦ
      _ = (L_anti : ℝ) * ‖g_ext u - g_ext v‖ := by dsimp [L_anti]; ring
  have hK_embed : euclidEmbedLeft '' (g '' F) ⊆ Set.range g_ext := by
    rintro _ ⟨_, ⟨u, huF, rfl⟩, rfl⟩
    refine ⟨u, ?_⟩
    have hΦu : Φ (g u) = u := by
      have h1 := hΦ_eq ⟨u, huF, rfl⟩
      rw [hinj.leftInvOn_invFunOn huF] at h1
      exact h1.symm
    change euclidAppend (g u) (u - Φ (g u)) = euclidAppend (g u) 0
    rw [hΦu, sub_self]
  obtain ⟨hADR, hediam⟩ :=
    isADRegularSetWith_range_of_bilipschitz hd hLlip_pos hLanti_pos hg_ext_lip hg_ext_anti
  exact ⟨g_ext, g '' F, hF_cpt.image hg_lip.continuous, hgF_sub, hgF_meas, hK_embed,
    hg_ext_lip, hg_ext_anti, hADR, hediam⟩

end BiLipschitzPieces

end MeasureTheory
