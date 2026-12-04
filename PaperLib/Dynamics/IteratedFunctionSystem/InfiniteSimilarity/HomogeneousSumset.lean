module

public import PaperLib.Dynamics.IteratedFunctionSystem.InfiniteSimilarity.HomogeneousSubIFS
public import PaperLib.Dynamics.IteratedFunctionSystem.InfiniteSimilarity.MoranSumTree
public import PaperLib.MeasureTheory.Geometric.SlopeProjection

/-!
# Dimension Lower Bounds for Sumsets of Homogeneous Self-Similar Sets

This module establishes two Hausdorff dimension lower bounds for sumsets $E_1 + t E_2$ of
attractors of homogeneous positive-orientation affine iterated function systems on $\mathbb{R}$:

1. `PaperLib.Dynamics.exists_nhds_dimH_homAffineIFS_add_smul_ge`: when $E_1, E_2$ share the same
   contraction ratio $\rho \in (0, 1)$ and $0 < s < \min(1, \dim_{\mathrm{H}} E_1 +
   \dim_{\mathrm{H}} E_2)$, there exists a nonempty open interval $(a, b) \subseteq (0, \infty)$
   such that $\dim_{\mathrm{H}}(E_1 + t E_2) \ge s$ for all $t \in (a, b)$.
2. `PaperLib.Dynamics.dimH_homAffineIFS_add_ge_of_irrational`: when $E_1, E_2$ have contraction
   ratios $\rho_1, \rho_2 \in (0, 1)$ with $\log \rho_1 / \log \rho_2 \notin \mathbb{Q}$, the
   sumset satisfies $\dim_{\mathrm{H}}(E_1 + E_2) \ge \min(1, \dim_{\mathrm{H}} E_1 +
   \dim_{\mathrm{H}} E_2)$.

All results are proved under standard Lean axioms.
-/

public section

open Dynamics Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace PaperLib.Dynamics

/-! ### Section 1: Helpers for Homogeneous Attractors and Covering Balls -/

section HomAffineHelpers

private lemma exists_btwn_of_ofReal_lt_min_one {s : ℝ} {d₀ : ℝ≥0∞}
    (hs : ENNReal.ofReal s < min 1 d₀) :
    ∃ s' s'' : ℝ, s < s' ∧ s' < s'' ∧ ENNReal.ofReal s'' < min 1 d₀ := by
  let d : ℝ≥0∞ := min 1 d₀
  have hd_ne_top : d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have hd_pos : 0 < d.toReal := ENNReal.toReal_pos (bot_le.trans_lt hs).ne' hd_ne_top
  have hs_lt_d : s < d.toReal := by
    refine (ENNReal.ofReal_lt_ofReal_iff hd_pos).mp ?_
    rwa [ENNReal.ofReal_toReal hd_ne_top]
  refine ⟨(2 * s + d.toReal) / 3, (s + 2 * d.toReal) / 3, by linarith, by linarith, ?_⟩
  have hlt : ENNReal.ofReal ((s + 2 * d.toReal) / 3) < ENNReal.ofReal d.toReal :=
    (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr (by linarith)
  rwa [ENNReal.ofReal_toReal hd_ne_top] at hlt

private lemma mapsTo_Icc_homAffineIFS {ρ R : ℝ} (hρ0 : 0 < ρ) {M : ℕ} (u : Fin M → ℝ)
    (hu : ∀ k : Fin M, |u k| ≤ (1 - ρ) * R) (k : Fin M) :
    MapsTo (homAffineIFS ρ u k) (Icc (-R) R) (Icc (-R) R) := by
  intro x hx
  have hx' : |x| ≤ R := abs_le.mpr hx
  have h1 : |ρ * x + u k| ≤ R := calc
    |ρ * x + u k| ≤ |ρ * x| + |u k| := abs_add_le _ _
    _ = ρ * |x| + |u k| := by rw [abs_mul, abs_of_pos hρ0]
    _ ≤ ρ * R + (1 - ρ) * R :=
        add_le_add (mul_le_mul_of_nonneg_left hx' hρ0.le) (hu k)
    _ = R := by ring
  simpa [homAffineIFS_apply] using abs_le.mp h1

private noncomputable def homAttractor {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {M : ℕ} [NeZero M] (u : Fin M → ℝ) : Set ℝ :=
  let : Nonempty (Fin M) := ⟨⟨0, NeZero.pos M⟩⟩
  ((isHyperbolicIFSWith_of_isContractingSimilarity
    (isContractingSimilarity_homAffineIFS hρ0 hρ1 u)).attractor : Set ℝ)

private lemma exists_common_bound_homAffineIFS
    {ρ₁ ρ₂ : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1) (hρ₂0 : 0 < ρ₂) (hρ₂1 : ρ₂ < 1)
    {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (u₁ : Fin M₁ → ℝ) (u₂ : Fin M₂ → ℝ) :
    ∃ R : ℝ, 0 < R ∧
      (∀ k : Fin M₁, |u₁ k| ≤ (1 - ρ₁) * R) ∧
      (∀ k : Fin M₂, |u₂ k| ≤ (1 - ρ₂) * R) ∧
      homAttractor hρ₁0 hρ₁1 u₁ ⊆ Icc (-R) R ∧
      homAttractor hρ₂0 hρ₂1 u₂ ⊆ Icc (-R) R := by
  let : Nonempty (Fin M₁) := ⟨⟨0, NeZero.pos M₁⟩⟩
  let : Nonempty (Fin M₂) := ⟨⟨0, NeZero.pos M₂⟩⟩
  let U₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin M₁ ↦ |u₁ k|
  let U₂ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin M₂ ↦ |u₂ k|
  let R : ℝ := max (max 1 (U₁ / (1 - ρ₁))) (U₂ / (1 - ρ₂))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))
  have hu₁ : ∀ k : Fin M₁, |u₁ k| ≤ (1 - ρ₁) * R := fun k ↦
    (Finset.le_sup' (fun j : Fin M₁ ↦ |u₁ j|) (Finset.mem_univ k)).trans
      ((div_le_iff₀' (sub_pos.mpr hρ₁1)).mp ((le_max_right _ _).trans (le_max_left _ _)))
  have hu₂ : ∀ k : Fin M₂, |u₂ k| ≤ (1 - ρ₂) * R := fun k ↦
    (Finset.le_sup' (fun j : Fin M₂ ↦ |u₂ j|) (Finset.mem_univ k)).trans
      ((div_le_iff₀' (sub_pos.mpr hρ₂1)).mp (le_max_right _ _))
  refine ⟨R, hR_pos, hu₁, hu₂, ?_, ?_⟩
  · dsimp only [homAttractor]
    rw [IsHyperbolicIFSWith.attractor_eq]
    exact attractor_subset_of_mapsTo
      (isHyperbolicIFS_of_isContractingSimilarity
        (isContractingSimilarity_homAffineIFS hρ₁0 hρ₁1 u₁))
      isClosed_Icc ⟨0, by linarith, by linarith⟩ (mapsTo_Icc_homAffineIFS hρ₁0 u₁ hu₁)
  · dsimp only [homAttractor]
    rw [IsHyperbolicIFSWith.attractor_eq]
    exact attractor_subset_of_mapsTo
      (isHyperbolicIFS_of_isContractingSimilarity
        (isContractingSimilarity_homAffineIFS hρ₂0 hρ₂1 u₂))
      isClosed_Icc ⟨0, by linarith, by linarith⟩ (mapsTo_Icc_homAffineIFS hρ₂0 u₂ hu₂)

private lemma abs_wordMap_homAffineIFS_zero_le {ρ R : ℝ} (hρ0 : 0 < ρ) {M : ℕ} (u : Fin M → ℝ)
    (hu : ∀ k : Fin M, |u k| ≤ (1 - ρ) * R) (w : Word (Fin M)) :
    |wordMap (homAffineIFS ρ u) w 0| ≤ (1 - ρ ^ w.length) * R := by
  induction w with
  | nil => simp
  | cons k v ih =>
    rw [wordMap_cons, Function.comp_apply, homAffineIFS_apply, List.length_cons, pow_succ']
    calc |ρ * wordMap (homAffineIFS ρ u) v 0 + u k|
        ≤ |ρ * wordMap (homAffineIFS ρ u) v 0| + |u k| := abs_add_le _ _
      _ = ρ * |wordMap (homAffineIFS ρ u) v 0| + |u k| := by rw [abs_mul, abs_of_pos hρ0]
      _ ≤ ρ * ((1 - ρ ^ v.length) * R) + (1 - ρ) * R :=
          add_le_add (mul_le_mul_of_nonneg_left ih hρ0.le) (hu k)
      _ = (1 - ρ * ρ ^ v.length) * R := by ring

private lemma wordMap_homAffineIFS_mem_attractor {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {M : ℕ} [NeZero M] (u : Fin M → ℝ) (w : Word (Fin M)) :
    ∀ x ∈ homAttractor hρ0 hρ1 u, wordMap (homAffineIFS ρ u) w x ∈ homAttractor hρ0 hρ1 u := by
  intro x hx
  let : Nonempty (Fin M) := ⟨⟨0, NeZero.pos M⟩⟩
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity
    (isContractingSimilarity_homAffineIFS hρ0 hρ1 u)
  change x ∈ (hhyp.attractor : Set ℝ) at hx
  change wordMap (homAffineIFS ρ u) w x ∈ (hhyp.attractor : Set ℝ)
  rw [hhyp.attractor_eq] at hx ⊢
  exact wordMap_image_subset_of_maps (fun k ↦ image_attractor_subset hhyp.isHyperbolicIFS k) w
    (mem_image_of_mem _ hx)

private lemma homAffineIFS_attractor_eq_iUnion_wordMap {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {M : ℕ} [NeZero M] (u : Fin M → ℝ) (n : ℕ) :
    homAttractor hρ0 hρ1 u =
      ⋃ w : Fin n → Fin M, wordMap (homAffineIFS ρ u) (List.ofFn w) '' homAttractor hρ0 hρ1 u := by
  let : Nonempty (Fin M) := ⟨⟨0, NeZero.pos M⟩⟩
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity
    (isContractingSimilarity_homAffineIFS hρ0 hρ1 u)
  have hE1 : homAttractor hρ0 hρ1 u =
      ⋃ k : Fin M, homAffineIFS ρ u k '' homAttractor hρ0 hρ1 u := by
    change (hhyp.attractor : Set ℝ) = ⋃ k : Fin M, homAffineIFS ρ u k '' (hhyp.attractor : Set ℝ)
    rw [hhyp.attractor_eq]
    exact (iUnion_image_attractor hhyp.isHyperbolicIFS).symm
  induction n with
  | zero =>
    ext x
    simp only [mem_iUnion, mem_image]
    exact ⟨fun hx ↦ ⟨Fin.elim0, x, hx, by simp⟩, fun ⟨_, _, hy, h⟩ ↦ by simpa [← h] using hy⟩
  | succ n ih =>
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [hE1] at hx
      obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.mp hx
      rw [ih] at hy
      obtain ⟨v, z, hz, rfl⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨Fin.cons k v, z, hz, by simp [List.ofFn_succ, wordMap_cons]⟩
    · obtain ⟨w, z, hz, rfl⟩ := mem_iUnion.mp hx
      exact wordMap_homAffineIFS_mem_attractor hρ0 hρ1 u (List.ofFn w) z hz

private lemma subset_iUnion_closedBall_add_smul
    {ρ₁ ρ₂ R t r : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1) (hρ₂0 : 0 < ρ₂) (hρ₂1 : ρ₂ < 1)
    (ht : 0 ≤ t) {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (u₁ : Fin M₁ → ℝ) (u₂ : Fin M₂ → ℝ)
    {m₁ m₂ : ℕ}
    (hE₁R : homAttractor hρ₁0 hρ₁1 u₁ ⊆ Icc (-R) R)
    (hE₂R : homAttractor hρ₂0 hρ₂1 u₂ ⊆ Icc (-R) R)
    (hr : ρ₁ ^ m₁ * R + t * (ρ₂ ^ m₂ * R) ≤ r) :
    homAttractor hρ₁0 hρ₁1 u₁ + t • homAttractor hρ₂0 hρ₂1 u₂ ⊆
      ⋃ p : (Fin m₁ → Fin M₁) × (Fin m₂ → Fin M₂),
        closedBall
          (wordMap (homAffineIFS ρ₁ u₁) (List.ofFn p.1) 0 +
            t * wordMap (homAffineIFS ρ₂ u₂) (List.ofFn p.2) 0) r := by
  intro z hz
  rcases Set.mem_add.mp hz with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
  rw [homAffineIFS_attractor_eq_iUnion_wordMap hρ₁0 hρ₁1 u₁ m₁] at hx
  rw [homAffineIFS_attractor_eq_iUnion_wordMap hρ₂0 hρ₂1 u₂ m₂] at hy
  obtain ⟨w₁, x', hx', rfl⟩ := mem_iUnion.mp hx
  obtain ⟨w₂, y', hy', rfl⟩ := mem_iUnion.mp hy
  refine mem_iUnion.mpr ⟨(w₁, w₂), ?_⟩
  rw [mem_closedBall, Real.dist_eq, wordMap_homAffineIFS ρ₁ u₁ _ x',
    wordMap_homAffineIFS ρ₂ u₂ _ y', List.length_ofFn, List.length_ofFn]
  have hx'abs : |x'| ≤ R := abs_le.mpr (hE₁R hx')
  have hy'abs : |y'| ≤ R := abs_le.mpr (hE₂R hy')
  have hsub : ρ₁ ^ m₁ * x' + wordMap (homAffineIFS ρ₁ u₁) (List.ofFn w₁) 0 +
      t • (ρ₂ ^ m₂ * y' + wordMap (homAffineIFS ρ₂ u₂) (List.ofFn w₂) 0) -
      (wordMap (homAffineIFS ρ₁ u₁) (List.ofFn w₁) 0 +
        t * wordMap (homAffineIFS ρ₂ u₂) (List.ofFn w₂) 0) =
      ρ₁ ^ m₁ * x' + t * (ρ₂ ^ m₂ * y') := by
    simp only [smul_eq_mul]; ring
  rw [hsub]
  calc |ρ₁ ^ m₁ * x' + t * (ρ₂ ^ m₂ * y')|
      ≤ |ρ₁ ^ m₁ * x'| + |t * (ρ₂ ^ m₂ * y')| := abs_add_le _ _
    _ = ρ₁ ^ m₁ * |x'| + t * (ρ₂ ^ m₂ * |y'|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hρ₁0 m₁),
          abs_of_nonneg ht, abs_of_pos (pow_pos hρ₂0 m₂)]
    _ ≤ ρ₁ ^ m₁ * R + t * (ρ₂ ^ m₂ * R) := by gcongr
    _ ≤ r := hr

private lemma volume_inter_preimage_rpow_neg_eq_zero {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {N : Set ℝ} (hN : volume N = 0) :
    volume (Ioo (0 : ℝ) 1 ∩ (fun x : ℝ ↦ ρ ^ (-x)) ⁻¹' N) = 0 := by
  have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hK_pos : 0 < (-Real.log ρ)⁻¹ := inv_pos.mpr (neg_pos.mpr hlog_neg)
  let K : ℝ≥0 := ⟨(-Real.log ρ)⁻¹, hK_pos.le⟩
  let g : ℝ → ℝ := fun t ↦ -Real.log t / Real.log ρ
  let S : Set ℝ := N ∩ Ici (1 : ℝ)
  have hS_vol : volume S = 0 := measure_mono_null Set.inter_subset_left hN
  have hsub : Ioo (0 : ℝ) 1 ∩ (fun x : ℝ ↦ ρ ^ (-x)) ⁻¹' N ⊆ g '' S := by
    rintro x ⟨hx, hxN⟩
    refine ⟨ρ ^ (-x), ⟨hxN, ?_⟩, ?_⟩
    · rw [Real.rpow_neg hρ0.le, ← Real.inv_rpow hρ0.le]
      exact Real.one_le_rpow ((one_le_inv₀ hρ0).mpr hρ1.le) hx.1.le
    · dsimp only [g]
      rw [Real.log_rpow hρ0]
      field_simp [hlog_neg.ne]
  have hlog_lip : ∀ t₁ ∈ Ici (1 : ℝ), ∀ t₂ ∈ Ici (1 : ℝ),
      |Real.log t₁ - Real.log t₂| ≤ |t₁ - t₂| := by
    have haux : ∀ a b : ℝ, 1 ≤ a → a ≤ b → Real.log b - Real.log a ≤ b - a := by
      intro a b ha hab
      have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
      have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
      rw [← Real.log_div hb0.ne' ha0.ne']
      calc Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
        _ = (b - a) / a := by field_simp [ha0.ne']
        _ ≤ b - a := div_le_self (sub_nonneg.mpr hab) ha
    intro t₁ ht₁ t₂ ht₂
    rcases le_total t₁ t₂ with hle | hle
    · rw [abs_sub_comm, abs_sub_comm t₁ t₂,
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le zero_lt_one ht₁) hle)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact haux t₁ t₂ ht₁ hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le zero_lt_one ht₂) hle)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact haux t₂ t₁ ht₂ hle
  have hlip : LipschitzOnWith K g S := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    dsimp only [g, K, NNReal.coe_mk]
    have heq : -Real.log t₁ / Real.log ρ - -Real.log t₂ / Real.log ρ =
        (-Real.log ρ)⁻¹ * (Real.log t₁ - Real.log t₂) := by
      field_simp [hlog_neg.ne]; ring
    rw [heq, abs_mul, abs_of_pos hK_pos]
    exact mul_le_mul_of_nonneg_left (hlog_lip t₁ ht₁.2 t₂ ht₂.2) hK_pos.le
  have hle := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [MeasureTheory.hausdorffMeasure_real, hS_vol, mul_zero] at hle
  exact measure_mono_null hsub (le_antisymm hle bot_le)

private lemma isOpen_separated_scale_set {α : Type*} {ρ r s' : ℝ} (hρ0 : 0 < ρ)
    (c₁ c₂ : α → ℝ) (D : ℝ) :
    IsOpen {x ∈ Ioo (0 : ℝ) 1 |
      ∃ W : Finset α, r ^ (-s') ≤ (W.card : ℝ) ∧
        ∀ p ∈ W, ∀ q ∈ W, p ≠ q →
          D < dist (c₁ p + ρ ^ (-x) * c₂ p) (c₁ q + ρ ^ (-x) * c₂ q)} := by
  have heq :
      {x ∈ Ioo (0 : ℝ) 1 |
        ∃ W : Finset α, r ^ (-s') ≤ (W.card : ℝ) ∧
          ∀ p ∈ W, ∀ q ∈ W, p ≠ q →
            D < dist (c₁ p + ρ ^ (-x) * c₂ p) (c₁ q + ρ ^ (-x) * c₂ q)} =
      ⋃ W : Finset α,
        Ioo (0 : ℝ) 1 ∩ {x : ℝ | r ^ (-s') ≤ (W.card : ℝ)} ∩
          ⋂ p ∈ W, ⋂ q ∈ W, ⋂ (_ : p ≠ q),
            {x : ℝ | D < dist (c₁ p + ρ ^ (-x) * c₂ p) (c₁ q + ρ ^ (-x) * c₂ q)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
    exact ⟨fun ⟨hx, W, hc, hs⟩ ↦ ⟨W, ⟨hx, hc⟩, hs⟩, fun ⟨W, ⟨hx, hc⟩, hs⟩ ↦ ⟨hx, W, hc, hs⟩⟩
  rw [heq]
  refine isOpen_iUnion fun W ↦ (isOpen_Ioo.inter isOpen_const).inter ?_
  refine isOpen_biInter_finset fun p _ ↦ isOpen_biInter_finset fun q _ ↦
    isOpen_iInter_of_finite fun _ ↦ ?_
  have hrpow : Continuous fun x : ℝ ↦ ρ ^ (-x) :=
    continuous_const.rpow continuous_neg (fun _ ↦ Or.inl hρ0.ne')
  exact isOpen_Ioi.preimage ((continuous_const.add (hrpow.mul continuous_const)).dist
    (continuous_const.add (hrpow.mul continuous_const)))

end HomAffineHelpers

/-! ### Section 2: Equal-Ratio Open-Neighborhood Dimension Lower Bound -/

section EqualRatioSumset

/-- For two homogeneous positive-orientation affine IFSs sharing the same contraction ratio
$\rho \in (0, 1)$, if $0 < s < \min(1, \dim_{\mathrm{H}} E_1 + \dim_{\mathrm{H}} E_2)$, then
there exists a nonempty open interval $(a, b) \subseteq (0, \infty)$ such that
$\dim_{\mathrm{H}}(E_1 + t E_2) \ge s$ for every $t \in (a, b)$. -/
theorem exists_nhds_dimH_homAffineIFS_add_smul_ge
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (u₁ : Fin M₁ → ℝ) (u₂ : Fin M₂ → ℝ)
    {s : ℝ} (hs0 : 0 < s)
    (hs : let : Nonempty (Fin M₁) := ⟨⟨0, NeZero.pos M₁⟩⟩
      let : Nonempty (Fin M₂) := ⟨⟨0, NeZero.pos M₂⟩⟩
      let E₁ : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity
        (isContractingSimilarity_homAffineIFS hρ0 hρ1 u₁)).attractor : Set ℝ)
      let E₂ : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity
        (isContractingSimilarity_homAffineIFS hρ0 hρ1 u₂)).attractor : Set ℝ)
      ENNReal.ofReal s < min 1 (dimH E₁ + dimH E₂)) :
    let : Nonempty (Fin M₁) := ⟨⟨0, NeZero.pos M₁⟩⟩
    let : Nonempty (Fin M₂) := ⟨⟨0, NeZero.pos M₂⟩⟩
    let E₁ : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity
      (isContractingSimilarity_homAffineIFS hρ0 hρ1 u₁)).attractor : Set ℝ)
    let E₂ : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity
      (isContractingSimilarity_homAffineIFS hρ0 hρ1 u₂)).attractor : Set ℝ)
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ t ∈ Set.Ioo a b, ENNReal.ofReal s ≤ dimH (E₁ + t • E₂) := by
  classical
  intro _ _ E₁ E₂
  let hhyp₁ := isHyperbolicIFSWith_of_isContractingSimilarity
    (isContractingSimilarity_homAffineIFS hρ0 hρ1 u₁)
  let hhyp₂ := isHyperbolicIFSWith_of_isContractingSimilarity
    (isContractingSimilarity_homAffineIFS hρ0 hρ1 u₂)
  have hE₁_comp : IsCompact E₁ := hhyp₁.attractor.isCompact
  have hE₂_comp : IsCompact E₂ := hhyp₂.attractor.isCompact
  have hE₁_ne : E₁.Nonempty := hhyp₁.attractor.nonempty
  have hE₂_ne : E₂.Nonempty := hhyp₂.attractor.nonempty
  obtain ⟨s', s'', hs_lt_s', hs'_lt_s'', hs''_lt_d⟩ := exists_btwn_of_ofReal_lt_min_one hs
  -- Pick a positive Marstrand-good slope t₀.
  have hae := MeasureTheory.ae_dimH_add_smul_ge hE₁_comp.measurableSet hE₂_comp.measurableSet
    hE₁_ne hE₂_ne
  have hex_t₀ : ∃ t₀ : ℝ, 0 < t₀ ∧ min 1 (dimH E₁ + dimH E₂) ≤ dimH (E₁ + t₀ • E₂) := by
    by_contra hall
    push Not at hall
    have hvol0 : volume (Ioi (0 : ℝ)) = 0 :=
      measure_mono_null (fun t ht ↦ not_le_of_gt (hall t ht)) (ae_iff.mp hae)
    simp at hvol0
  obtain ⟨t₀, ht₀_pos, ht₀_dim⟩ := hex_t₀
  obtain ⟨R, hR_pos, hu₁R, hu₂R, hE₁R, hE₂R⟩ :=
    exists_common_bound_homAffineIFS hρ0 hρ1 hρ0 hρ1 u₁ u₂
  let R_sum : ℝ := R * (1 + 2 * t₀) + 1
  have hR_sum_pos : 0 < R_sum := by dsimp [R_sum]; positivity
  obtain ⟨δ₀, hδ₀_pos, hsep_scale⟩ :=
    MeasureTheory.eventually_exists_separated_card_ge_of_lt_dimH
      (hE₁_comp.add (hE₂_comp.smul t₀)).isBounded (by linarith) hs'_lt_s''
      (hs''_lt_d.trans_le ht₀_dim) (by positivity : 0 < 6 * R_sum)
  obtain ⟨n₀, hn₀⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).eventually
    (Iio_mem_nhds hδ₀_pos)).exists
  let n : ℕ := max n₀ 1
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hρn_pos : 0 < ρ ^ n := pow_pos hρ0 n
  have hρn_lt1 : ρ ^ n < 1 := pow_lt_one₀ hρ0.le hρ1 hn_pos.ne'
  have hρn_lt_δ₀ : ρ ^ n < δ₀ :=
    (pow_le_pow_of_le_one hρ0.le hρ1.le (le_max_left _ _)).trans_lt hn₀
  obtain ⟨P, hPF, hP_sep, hP_card⟩ := hsep_scale (ρ ^ n) ⟨hρn_pos, hρn_lt_δ₀⟩
  let c₁ : (Fin n → Fin M₁) → ℝ := fun w ↦ wordMap (homAffineIFS ρ u₁) (List.ofFn w) 0
  let c₂ : (Fin n → Fin M₂) → ℝ := fun w ↦ wordMap (homAffineIFS ρ u₂) (List.ofFn w) 0
  have hcov : E₁ + t₀ • E₂ ⊆ ⋃ p : (Fin n → Fin M₁) × (Fin n → Fin M₂),
      closedBall (c₁ p.1 + t₀ * c₂ p.2) (R_sum * ρ ^ n) := by
    refine subset_iUnion_closedBall_add_smul hρ0 hρ1 hρ0 hρ1 ht₀_pos.le u₁ u₂ hE₁R hE₂R ?_
    have hle : R + t₀ * R ≤ R_sum := by dsimp [R_sum]; nlinarith [hR_pos, ht₀_pos]
    calc ρ ^ n * R + t₀ * (ρ ^ n * R) = (R + t₀ * R) * ρ ^ n := by ring
      _ ≤ R_sum * ρ ^ n := mul_le_mul_of_nonneg_right hle hρn_pos.le
  obtain ⟨W, hW_card, hW_sep⟩ :=
    MeasureTheory.exists_separated_centers_of_subset_iUnion_closedBall
      hcov hPF (by positivity : 0 ≤ 4 * R_sum * ρ ^ n)
      (fun x hx y hy hxy ↦ by linarith [hP_sep x hx y hy hxy])
  have hW_card_ge : (ρ ^ n) ^ (-s') ≤ (W.card : ℝ) := hW_card.symm ▸ hP_card
  have hW_pos : 0 < W.card := by
    have h1 : (1 : ℝ) ≤ (ρ ^ n) ^ (-s') := by
      rw [Real.rpow_neg hρn_pos.le, ← Real.inv_rpow hρn_pos.le]
      exact Real.one_le_rpow ((one_le_inv₀ hρn_pos).mpr hρn_lt1.le) (by linarith)
    exact Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one (h1.trans hW_card_ge))
  have : NeZero W.card := ⟨hW_pos.ne'⟩
  -- Perturb t₀ inside a small open interval (a, b) preserving separation and box invariance.
  let η : ℝ := min (t₀ / 2) (R_sum * ρ ^ n / (2 * R))
  have hη_pos : 0 < η :=
    lt_min (half_pos ht₀_pos) (div_pos (mul_pos hR_sum_pos hρn_pos) (by positivity))
  refine ⟨t₀ - η, t₀ + η, by linarith [min_le_left (t₀ / 2) (R_sum * ρ ^ n / (2 * R))],
    by linarith, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith [ht.1, min_le_left (t₀ / 2) (R_sum * ρ ^ n / (2 * R))]
  have ht_lt : t < 2 * t₀ := by linarith [ht.2, min_le_left (t₀ / 2) (R_sum * ρ ^ n / (2 * R))]
  have ht_dist : |t - t₀| < η := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let e : Fin W.card ≃ W := W.equivFin.symm
  let u_t : Fin W.card → ℝ := fun k ↦ c₁ (e k).1.1 + t * c₂ (e k).1.2
  have hc₁_le : ∀ w : Fin n → Fin M₁, |c₁ w| ≤ (1 - ρ ^ n) * R := fun w ↦ by
    simpa [c₁, List.length_ofFn] using abs_wordMap_homAffineIFS_zero_le hρ0 u₁ hu₁R (List.ofFn w)
  have hc₂_le : ∀ w : Fin n → Fin M₂, |c₂ w| ≤ (1 - ρ ^ n) * R := fun w ↦ by
    simpa [c₂, List.length_ofFn] using abs_wordMap_homAffineIFS_zero_le hρ0 u₂ hu₂R (List.ofFn w)
  have hu_t_le : ∀ k : Fin W.card, |u_t k| ≤ (1 - ρ ^ n) * R_sum := fun k ↦ by
    dsimp [u_t]
    have h1 := hc₁_le (e k).1.1
    have h2 := hc₂_le (e k).1.2
    calc |c₁ (e k).1.1 + t * c₂ (e k).1.2|
        ≤ |c₁ (e k).1.1| + |t * c₂ (e k).1.2| := abs_add_le _ _
      _ = |c₁ (e k).1.1| + t * |c₂ (e k).1.2| := by rw [abs_mul, abs_of_pos ht_pos]
      _ ≤ (1 - ρ ^ n) * R + (2 * t₀) * ((1 - ρ ^ n) * R) :=
          add_le_add h1 (mul_le_mul ht_lt.le h2 (abs_nonneg _) (by positivity))
      _ ≤ (1 - ρ ^ n) * R_sum := by dsimp [R_sum]; nlinarith [sub_pos.mpr hρn_lt1]
  have hsep_t : ∀ i j : Fin W.card, i ≠ j → 2 * ρ ^ n * R_sum < |u_t i - u_t j| := by
    intro i j hij
    have hsep0 := hW_sep (e i).1 (e i).2 (e j).1 (e j).2
      (fun h ↦ hij (e.injective (Subtype.ext h)))
    rw [Real.dist_eq] at hsep0
    have hdiff_c₂ : |c₂ (e i).1.2 - c₂ (e j).1.2| ≤ 2 * R := by
      have hci : |c₂ (e i).1.2| ≤ R := (hc₂_le _).trans (by nlinarith)
      have hcj : |c₂ (e j).1.2| ≤ R := (hc₂_le _).trans (by nlinarith)
      exact (abs_sub _ _).trans (by linarith)
    have hpert : |(t - t₀) * (c₂ (e i).1.2 - c₂ (e j).1.2)| < R_sum * ρ ^ n := by
      rw [abs_mul]
      have hη_mul : η * (2 * R) ≤ R_sum * ρ ^ n :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      calc |t - t₀| * |c₂ (e i).1.2 - c₂ (e j).1.2|
          ≤ |t - t₀| * (2 * R) := mul_le_mul_of_nonneg_left hdiff_c₂ (abs_nonneg _)
        _ < η * (2 * R) := mul_lt_mul_of_pos_right ht_dist (by positivity)
        _ ≤ R_sum * ρ ^ n := hη_mul
    have htri : |(c₁ (e i).1.1 + t₀ * c₂ (e i).1.2) - (c₁ (e j).1.1 + t₀ * c₂ (e j).1.2)| ≤
        |u_t i - u_t j| + |(t - t₀) * (c₂ (e i).1.2 - c₂ (e j).1.2)| := by
      rw [show (c₁ (e i).1.1 + t₀ * c₂ (e i).1.2) - (c₁ (e j).1.1 + t₀ * c₂ (e j).1.2) =
          (u_t i - u_t j) - (t - t₀) * (c₂ (e i).1.2 - c₂ (e j).1.2) by dsimp [u_t]; ring]
      exact abs_sub _ _
    linarith [mul_pos hR_sum_pos hρn_pos]
  let : Nonempty (Fin W.card) := ⟨⟨0, NeZero.pos W.card⟩⟩
  let hhyp_t := isHyperbolicIFSWith_of_isContractingSimilarity
    (isContractingSimilarity_homAffineIFS hρn_pos hρn_lt1 u_t)
  have hdim_t := dimH_homAffineIFS_ge_of_separated hρn_pos hρn_lt1 u_t hR_sum_pos
    (mapsTo_Icc_homAffineIFS hρn_pos u_t hu_t_le) hsep_t
  have hlog_ge : s ≤ Real.log (W.card : ℝ) / Real.log (1 / ρ ^ n) := by
    rw [le_div_iff₀ (Real.log_pos ((one_lt_div hρn_pos).mpr hρn_lt1)), one_div, Real.log_inv]
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hρn_pos _) hW_card_ge
    rw [Real.log_rpow hρn_pos] at h1
    nlinarith [Real.log_neg hρn_pos hρn_lt1]
  have hsub_t : (hhyp_t.attractor : Set ℝ) ⊆ E₁ + t • E₂ := by
    rw [hhyp_t.attractor_eq]
    refine attractor_subset_of_mapsTo hhyp_t.isHyperbolicIFS
      (hE₁_comp.add (hE₂_comp.smul t)).isClosed (hE₁_ne.add hE₂_ne.smul_set) fun k z hz ↦ ?_
    rcases Set.mem_add.mp hz with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    refine Set.mem_add.mpr ⟨wordMap (homAffineIFS ρ u₁) (List.ofFn (e k).1.1) x,
      wordMap_homAffineIFS_mem_attractor hρ0 hρ1 u₁ _ x hx,
      t • wordMap (homAffineIFS ρ u₂) (List.ofFn (e k).1.2) y,
      ⟨_, wordMap_homAffineIFS_mem_attractor hρ0 hρ1 u₂ _ y hy, rfl⟩, ?_⟩
    rw [wordMap_homAffineIFS ρ u₁ _ x, wordMap_homAffineIFS ρ u₂ _ y,
      List.length_ofFn, List.length_ofFn]
    simp only [homAffineIFS_apply, u_t, c₁, c₂, smul_eq_mul]; ring
  exact ((ENNReal.ofReal_le_ofReal hlog_ge).trans hdim_t).trans (dimH_mono hsub_t)

end EqualRatioSumset

/-! ### Section 3: Irrational-Ratio Sumset Dimension Lower Bound -/

section IrrationalRatioSumset

private lemma exists_good_scale_set_of_irrational
    {ρ₁ ρ₂ R s s' s'' η : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1) (hρ₂0 : 0 < ρ₂) (hρ₂1 : ρ₂ < 1)
    (hR : 0 < R) (hs'0 : 0 < s') (hs's'' : s' < s'') (hη0 : 0 < η) (hs_eta : s < (1 - η) * s')
    {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (u₁ : Fin M₁ → ℝ) (u₂ : Fin M₂ → ℝ)
    (hE₁R : homAttractor hρ₁0 hρ₁1 u₁ ⊆ Icc (-R) R)
    (hE₂R : homAttractor hρ₂0 hρ₂1 u₂ ⊆ Icc (-R) R)
    (hs'' : ENNReal.ofReal s'' <
      min 1 (dimH (homAttractor hρ₁0 hρ₁1 u₁) + dimH (homAttractor hρ₂0 hρ₂1 u₂))) :
    let R₀ : ℝ := R * (1 + ρ₁⁻¹) + 1
    let C₀ : ℕ := ⌈Real.log ρ₂ / Real.log ρ₁⌉₊ + 1
    let bm : ℕ → ℕ := fun m ↦ ⌈(m : ℝ) * (Real.log ρ₁ / Real.log ρ₂)⌉₊
    ∃ m : ℕ, 1 ≤ m ∧ s * ((m : ℝ) + (C₀ : ℝ)) ≤ (1 - η) * s' * (m : ℝ) ∧
      ENNReal.ofReal (1 - η / 2) <
        volume {x ∈ Ioo (0 : ℝ) 1 |
          ∃ W : Finset ((Fin m → Fin M₁) × (Fin (bm m) → Fin M₂)),
            (ρ₁ ^ m) ^ (-s') ≤ (W.card : ℝ) ∧
            ∀ p ∈ W, ∀ q ∈ W, p ≠ q →
              4 * R₀ * ρ₁ ^ m <
                dist (wordMap (homAffineIFS ρ₁ u₁) (List.ofFn p.1) 0 +
                      ρ₁ ^ (-x) * wordMap (homAffineIFS ρ₂ u₂) (List.ofFn p.2) 0)
                     (wordMap (homAffineIFS ρ₁ u₁) (List.ofFn q.1) 0 +
                      ρ₁ ^ (-x) * wordMap (homAffineIFS ρ₂ u₂) (List.ofFn q.2) 0)} := by
  intro R₀ C₀ bm
  let : Nonempty (Fin M₁) := ⟨⟨0, NeZero.pos M₁⟩⟩
  let : Nonempty (Fin M₂) := ⟨⟨0, NeZero.pos M₂⟩⟩
  let hhyp₁ := isHyperbolicIFSWith_of_isContractingSimilarity
    (isContractingSimilarity_homAffineIFS hρ₁0 hρ₁1 u₁)
  let hhyp₂ := isHyperbolicIFSWith_of_isContractingSimilarity
    (isContractingSimilarity_homAffineIFS hρ₂0 hρ₂1 u₂)
  let E₁ : Set ℝ := homAttractor hρ₁0 hρ₁1 u₁
  let E₂ : Set ℝ := homAttractor hρ₂0 hρ₂1 u₂
  have hE₁_comp : IsCompact E₁ := hhyp₁.attractor.isCompact
  have hE₂_comp : IsCompact E₂ := hhyp₂.attractor.isCompact
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  have hlog₂_neg : Real.log ρ₂ < 0 := Real.log_neg hρ₂0 hρ₂1
  have hpow_bm_le : ∀ m : ℕ, ρ₂ ^ bm m ≤ ρ₁ ^ m := fun m ↦ by
    have hlog_le : (bm m : ℝ) * Real.log ρ₂ ≤ (m : ℝ) * Real.log ρ₁ := by
      have h1 := mul_le_mul_of_nonpos_right (Nat.le_ceil ((m : ℝ) * (Real.log ρ₁ / Real.log ρ₂)))
        hlog₂_neg.le
      rwa [mul_assoc, div_mul_cancel₀ _ hlog₂_neg.ne] at h1
    rw [← Real.exp_log (pow_pos hρ₂0 (bm m)), ← Real.exp_log (pow_pos hρ₁0 m)]
    exact Real.exp_le_exp.mpr (by simpa [Real.log_pow] using hlog_le)
  let U : ℕ → Set ℝ := fun m ↦
    {x ∈ Ioo (0 : ℝ) 1 |
      ∃ W : Finset ((Fin m → Fin M₁) × (Fin (bm m) → Fin M₂)),
        (ρ₁ ^ m) ^ (-s') ≤ (W.card : ℝ) ∧
        ∀ p ∈ W, ∀ q ∈ W, p ≠ q →
          4 * R₀ * ρ₁ ^ m <
            dist (wordMap (homAffineIFS ρ₁ u₁) (List.ofFn p.1) 0 +
                  ρ₁ ^ (-x) * wordMap (homAffineIFS ρ₂ u₂) (List.ofFn p.2) 0)
                 (wordMap (homAffineIFS ρ₁ u₁) (List.ofFn q.1) 0 +
                  ρ₁ ^ (-x) * wordMap (homAffineIFS ρ₂ u₂) (List.ofFn q.2) 0)}
  have hae_slope := MeasureTheory.ae_dimH_add_smul_ge hE₁_comp.measurableSet hE₂_comp.measurableSet
    hhyp₁.attractor.nonempty hhyp₂.attractor.nonempty
  let N : Set ℝ := {t : ℝ | ¬ min 1 (dimH E₁ + dimH E₂) ≤ dimH (E₁ + t • E₂)}
  have hbad_vol : volume (Ioo (0 : ℝ) 1 ∩ (fun x : ℝ ↦ ρ₁ ^ (-x)) ⁻¹' N) = 0 :=
    volume_inter_preimage_rpow_neg_eq_zero hρ₁0 hρ₁1 (ae_iff.mp hae_slope)
  let A : ℕ → Set ℝ := fun M ↦ ⋂ m ≥ M, U m
  have hA_mono : Monotone A := fun M₁ M₂ hM x hx ↦
    mem_iInter₂.mpr fun m hm ↦ mem_iInter₂.mp hx m (hM.trans hm)
  have hdiff_sub : Ioo (0 : ℝ) 1 \ (⋃ M : ℕ, A M) ⊆
      Ioo (0 : ℝ) 1 ∩ (fun x : ℝ ↦ ρ₁ ^ (-x)) ⁻¹' N := by
    rintro x ⟨hx, hxnot⟩
    refine ⟨hx, ?_⟩
    by_contra hxN
    obtain ⟨δ₀, hδ₀_pos, hsep_scale⟩ :=
      MeasureTheory.eventually_exists_separated_card_ge_of_lt_dimH
        (hE₁_comp.add (hE₂_comp.smul (ρ₁ ^ (-x)))).isBounded hs'0.le hs's''
        (hs''.trans_le (not_not.mp hxN)) (by positivity : 0 < 6 * R₀)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₁0.le hρ₁1).eventually (Iio_mem_nhds hδ₀_pos))
    refine hxnot (mem_iUnion.mpr ⟨M, mem_iInter₂.mpr fun m hm ↦ ?_⟩)
    have hρm_pos : 0 < ρ₁ ^ m := pow_pos hρ₁0 m
    obtain ⟨P, hPF, hP_sep, hP_card⟩ := hsep_scale (ρ₁ ^ m) ⟨hρm_pos, hM m hm⟩
    have ht_pos : 0 < ρ₁ ^ (-x) := Real.rpow_pos_of_pos hρ₁0 (-x)
    have ht_le : ρ₁ ^ (-x) ≤ ρ₁⁻¹ := by
      rw [← Real.rpow_neg_one ρ₁]
      exact Real.rpow_le_rpow_of_exponent_ge hρ₁0 hρ₁1.le (by linarith [hx.2])
    have hcov : E₁ + (ρ₁ ^ (-x)) • E₂ ⊆
        ⋃ p : (Fin m → Fin M₁) × (Fin (bm m) → Fin M₂),
          closedBall
            (wordMap (homAffineIFS ρ₁ u₁) (List.ofFn p.1) 0 +
              ρ₁ ^ (-x) * wordMap (homAffineIFS ρ₂ u₂) (List.ofFn p.2) 0) (R₀ * ρ₁ ^ m) := by
      refine subset_iUnion_closedBall_add_smul hρ₁0 hρ₁1 hρ₂0 hρ₂1 ht_pos.le u₁ u₂ hE₁R hE₂R ?_
      have h1 : ρ₁ ^ (-x) * (ρ₂ ^ bm m * R) ≤ ρ₁⁻¹ * (ρ₁ ^ m * R) :=
        mul_le_mul ht_le (mul_le_mul_of_nonneg_right (hpow_bm_le m) hR.le) (by positivity)
          (inv_nonneg.mpr hρ₁0.le)
      dsimp [R₀]; nlinarith [hρm_pos, hR]
    obtain ⟨W, hW_card, hW_sep⟩ :=
      MeasureTheory.exists_separated_centers_of_subset_iUnion_closedBall
        hcov hPF (by positivity : 0 ≤ 4 * R₀ * ρ₁ ^ m)
        (fun a ha b hb hab ↦ by linarith [hP_sep a ha b hb hab])
    exact ⟨hx, W, hW_card.symm ▸ hP_card, hW_sep⟩
  have h1_le_union : (1 : ℝ≥0∞) ≤ volume (⋃ M : ℕ, A M) := calc
    (1 : ℝ≥0∞) = volume (Ioo (0 : ℝ) 1) := by simp [Real.volume_Ioo]
    _ ≤ volume ((⋃ M : ℕ, A M) ∪ (Ioo (0 : ℝ) 1 \ ⋃ M : ℕ, A M)) :=
        measure_mono fun x hx ↦ by
          by_cases h : x ∈ ⋃ M : ℕ, A M
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
    _ ≤ volume (⋃ M : ℕ, A M) + volume (Ioo (0 : ℝ) 1 \ ⋃ M : ℕ, A M) := measure_union_le _ _
    _ = volume (⋃ M : ℕ, A M) := by rw [measure_mono_null hdiff_sub hbad_vol, add_zero]
  have hlt_union : ENNReal.ofReal (1 - η / 2) < volume (⋃ M : ℕ, A M) := by
    refine lt_of_lt_of_le ?_ h1_le_union
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  have htend_vol : Tendsto (fun M ↦ volume (A M)) atTop (𝓝 (volume (⋃ M : ℕ, A M))) :=
    MeasureTheory.tendsto_measure_iUnion_atTop hA_mono
  obtain ⟨M₀, hM₀⟩ := (htend_vol.eventually (Ioi_mem_nhds hlt_union)).exists
  let m : ℕ := max (max M₀ 1) ⌈s * (C₀ : ℝ) / ((1 - η) * s' - s)⌉₊
  have hm_ineq : s * ((m : ℝ) + (C₀ : ℝ)) ≤ (1 - η) * s' * (m : ℝ) := by
    have hceil : s * (C₀ : ℝ) / ((1 - η) * s' - s) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (max M₀ 1) _)
    linarith [(div_le_iff₀ (sub_pos.mpr hs_eta)).mp hceil]
  exact ⟨m, (le_max_right _ _).trans (le_max_left _ _), hm_ineq,
    hM₀.trans_le (measure_mono fun x hx ↦
      mem_iInter₂.mp hx m ((le_max_left _ _).trans (le_max_left _ _)))⟩

private lemma ofReal_le_dimH_homAffineIFS_add_of_irrational
    {ρ₁ ρ₂ : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1) (hρ₂0 : 0 < ρ₂) (hρ₂1 : ρ₂ < 1)
    (hirr : Irrational (Real.log ρ₁ / Real.log ρ₂))
    {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (u₁ : Fin M₁ → ℝ) (u₂ : Fin M₂ → ℝ)
    {s : ℝ} (hs0 : 0 < s)
    (hs : ENNReal.ofReal s <
      min 1 (dimH (homAttractor hρ₁0 hρ₁1 u₁) + dimH (homAttractor hρ₂0 hρ₂1 u₂))) :
    ENNReal.ofReal s ≤ dimH (homAttractor hρ₁0 hρ₁1 u₁ + homAttractor hρ₂0 hρ₂1 u₂) := by
  classical
  let : Nonempty (Fin M₁) := ⟨⟨0, NeZero.pos M₁⟩⟩
  let : Nonempty (Fin M₂) := ⟨⟨0, NeZero.pos M₂⟩⟩
  let E₁ : Set ℝ := homAttractor hρ₁0 hρ₁1 u₁
  let E₂ : Set ℝ := homAttractor hρ₂0 hρ₂1 u₂
  let hhyp₁ := isHyperbolicIFSWith_of_isContractingSimilarity
    (isContractingSimilarity_homAffineIFS hρ₁0 hρ₁1 u₁)
  let hhyp₂ := isHyperbolicIFSWith_of_isContractingSimilarity
    (isContractingSimilarity_homAffineIFS hρ₂0 hρ₂1 u₂)
  have hE₁_comp : IsCompact E₁ := hhyp₁.attractor.isCompact
  have hE₂_comp : IsCompact E₂ := hhyp₂.attractor.isCompact
  obtain ⟨s', s'', hs_lt_s', hs'_lt_s'', hs''_lt_d⟩ := exists_btwn_of_ofReal_lt_min_one hs
  have hs'0 : 0 < s' := hs0.trans hs_lt_s'
  let η : ℝ := min (1 / 4) ((s' - s) / (2 * s'))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos (sub_pos.mpr hs_lt_s') (by positivity))
  have hs_eta : s < (1 - η) * s' := by
    have h2 : η * (2 * s') ≤ s' - s := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  obtain ⟨R, hR_pos, _, _, hE₁R, hE₂R⟩ := exists_common_bound_homAffineIFS hρ₁0 hρ₁1 hρ₂0 hρ₂1 u₁ u₂
  let R₀ : ℝ := R * (1 + ρ₁⁻¹) + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  let C₀ : ℕ := ⌈Real.log ρ₂ / Real.log ρ₁⌉₊ + 1
  obtain ⟨m, hm_ge1, hm_ineq, hUm_vol⟩ :=
    exists_good_scale_set_of_irrational hρ₁0 hρ₁1 hρ₂0 hρ₂1 hR_pos hs'0 hs'_lt_s'' hη_pos
      hs_eta u₁ u₂ hE₁R hE₂R hs''_lt_d
  have hlog₁_neg : Real.log ρ₁ < 0 := Real.log_neg hρ₁0 hρ₁1
  have hlog₂_neg : Real.log ρ₂ < 0 := Real.log_neg hρ₂0 hρ₂1
  have hratio_pos : 0 < Real.log ρ₂ / Real.log ρ₁ := div_pos_of_neg_of_neg hlog₂_neg hlog₁_neg
  have hratio_inv_pos : 0 < Real.log ρ₁ / Real.log ρ₂ := div_pos_of_neg_of_neg hlog₁_neg hlog₂_neg
  let b : ℕ := ⌈(m : ℝ) * (Real.log ρ₁ / Real.log ρ₂)⌉₊
  have hb_pos : 0 < b := Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hm_ge1) hratio_inv_pos)
  let θ : ℝ := (b : ℝ) * (Real.log ρ₂ / Real.log ρ₁)
  have hθ_ge : (m : ℝ) ≤ θ := by
    have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil ((m : ℝ) * (Real.log ρ₁ / Real.log ρ₂)))
      hratio_pos.le
    dsimp [θ]
    rwa [mul_assoc, div_mul_div_cancel₀ hlog₂_neg.ne, div_self hlog₁_neg.ne, mul_one] at h1
  have hθ_lt : θ < (m : ℝ) + Real.log ρ₂ / Real.log ρ₁ := by
    have h1 := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg m) hratio_inv_pos.le)) hratio_pos
    have h2 : ((m : ℝ) * (Real.log ρ₁ / Real.log ρ₂) + 1) * (Real.log ρ₂ / Real.log ρ₁) =
        (m : ℝ) + Real.log ρ₂ / Real.log ρ₁ := by
      field_simp [hlog₁_neg.ne, hlog₂_neg.ne]
    exact h2 ▸ h1
  have hθ_irr : Irrational θ := by
    intro ⟨q, hq⟩
    refine (show Irrational (Real.log ρ₂ / Real.log ρ₁) by simpa [inv_div] using hirr.inv)
      ⟨q / (b : ℚ), ?_⟩
    push_cast
    rw [hq, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hb_pos.ne')]
  have hρ₂b_eq : ρ₂ ^ b = ρ₁ ^ θ := by
    rw [← Real.exp_log (pow_pos hρ₂0 b), ← Real.exp_log (Real.rpow_pos_of_pos hρ₁0 θ)]
    congr 1; rw [Real.log_pow, Real.log_rpow hρ₁0]; dsimp [θ]; field_simp [hlog₁_neg.ne]
  have hρ₂b_le : ρ₂ ^ b ≤ ρ₁ ^ m := by
    rw [hρ₂b_eq, ← Real.rpow_natCast ρ₁ m]
    exact Real.rpow_le_rpow_of_exponent_ge hρ₁0 hρ₁1.le hθ_ge
  let c₁ : (Fin m → Fin M₁) → ℝ := fun w ↦ wordMap (homAffineIFS ρ₁ u₁) (List.ofFn w) 0
  let c₂ : (Fin b → Fin M₂) → ℝ := fun w ↦ wordMap (homAffineIFS ρ₂ u₂) (List.ofFn w) 0
  let Um : Set ℝ :=
    {x ∈ Ioo (0 : ℝ) 1 |
      ∃ W : Finset ((Fin m → Fin M₁) × (Fin b → Fin M₂)),
        (ρ₁ ^ m) ^ (-s') ≤ (W.card : ℝ) ∧
        ∀ p ∈ W, ∀ q ∈ W, p ≠ q →
          4 * R₀ * ρ₁ ^ m < dist (c₁ p.1 + ρ₁ ^ (-x) * c₂ p.2) (c₁ q.1 + ρ₁ ^ (-x) * c₂ q.2)}
  have hUm_open : IsOpen Um :=
    isOpen_separated_scale_set hρ₁0 (fun p : (Fin m → Fin M₁) × (Fin b → Fin M₂) ↦ c₁ p.1)
      (fun p ↦ c₂ p.2) (4 * R₀ * ρ₁ ^ m)
  -- Orbit of fractional parts, rescaling ratios, and step exponents.
  let xseq : ℕ → ℝ := fun k ↦ Int.fract (-(k : ℝ) * θ)
  let tseq : ℕ → ℝ := fun k ↦ ρ₁ ^ (-xseq k)
  let aseq : ℕ → ℕ := fun k ↦ (-⌊xseq k - θ⌋).toNat
  have haseq_bounds : ∀ k : ℕ, m ≤ aseq k ∧ aseq k ≤ m + C₀ ∧ (aseq k : ℤ) = -⌊xseq k - θ⌋ := by
    intro k
    have hx0 : 0 ≤ xseq k := Int.fract_nonneg _
    have hx1 : xseq k < 1 := Int.fract_lt_one _
    have hfl_lt : ⌊xseq k - θ⌋ < (1 : ℤ) - (m : ℤ) :=
      Int.floor_lt.mpr (by push_cast; linarith)
    have hcoe : (aseq k : ℤ) = -⌊xseq k - θ⌋ := Int.toNat_of_nonneg (by omega)
    have hceil_ge : Real.log ρ₂ / Real.log ρ₁ ≤ (C₀ : ℝ) := by
      have := Nat.le_ceil (Real.log ρ₂ / Real.log ρ₁)
      dsimp [C₀]; push_cast; linarith
    have hfl_ge : -((m : ℤ) + (C₀ : ℤ)) ≤ ⌊xseq k - θ⌋ :=
      Int.le_floor.mpr (by push_cast; linarith)
    exact ⟨by omega, by omega, hcoe⟩
  have hxseq_succ : ∀ k : ℕ, xseq (k + 1) = xseq k - θ + (aseq k : ℝ) := fun k ↦ by
    have h1 : xseq (k + 1) = Int.fract (xseq k - θ) := by
      dsimp [xseq]
      rw [show Int.fract (-(k : ℝ) * θ) - θ =
          (-((k + 1 : ℕ) : ℝ) * θ) - (⌊-(k : ℝ) * θ⌋ : ℝ) by rw [Int.fract]; push_cast; ring,
        Int.fract_sub_intCast]
    have hcoe : (aseq k : ℝ) = -(⌊xseq k - θ⌋ : ℝ) := by exact_mod_cast (haseq_bounds k).2.2
    rw [h1, Int.fract]; linarith
  have htseq_succ : ∀ k : ℕ, tseq k * (ρ₂ ^ b / ρ₁ ^ aseq k) = tseq (k + 1) := fun k ↦ by
    dsimp [tseq]
    rw [hρ₂b_eq, ← Real.rpow_natCast ρ₁ (aseq k), ← Real.rpow_sub hρ₁0, ← Real.rpow_add hρ₁0]
    congr 1; linarith [hxseq_succ k]
  have htseq_bounds : ∀ k : ℕ, 0 < tseq k ∧ tseq k ≤ ρ₁⁻¹ := fun k ↦
    ⟨Real.rpow_pos_of_pos hρ₁0 _, by
      rw [← Real.rpow_neg_one ρ₁]
      exact Real.rpow_le_rpow_of_exponent_ge hρ₁0 hρ₁1.le
        (by linarith [Int.fract_lt_one (-(k : ℝ) * θ)])⟩
  -- Branching sets, step contractions, translations, and Moran tree pieces.
  let chooseW : (k : ℕ) → xseq k ∈ Um → Finset ((Fin m → Fin M₁) × (Fin b → Fin M₂)) :=
    fun k hk ↦ hk.2.choose
  have hchooseW_spec : ∀ k (hk : xseq k ∈ Um),
      (ρ₁ ^ m) ^ (-s') ≤ ((chooseW k hk).card : ℝ) ∧
      ∀ p ∈ chooseW k hk, ∀ q ∈ chooseW k hk, p ≠ q →
        4 * R₀ * ρ₁ ^ m < dist (c₁ p.1 + tseq k * c₂ p.2) (c₁ q.1 + tseq k * c₂ q.2) :=
    fun k hk ↦ hk.2.choose_spec
  let N : ℕ → ℕ := fun k ↦ if hk : xseq k ∈ Um then (chooseW k hk).card else 1
  have hN_ge1 : ∀ k : ℕ, 1 ≤ N k := fun k ↦ by
    dsimp [N]
    split_ifs with hk
    · have hρm_pos : 0 < ρ₁ ^ m := pow_pos hρ₁0 m
      have hρm_lt1 : ρ₁ ^ m < 1 := pow_lt_one₀ hρ₁0.le hρ₁1 (by omega)
      have h1 : (1 : ℝ) ≤ (ρ₁ ^ m) ^ (-s') := by
        rw [Real.rpow_neg hρm_pos.le, ← Real.inv_rpow hρm_pos.le]
        exact Real.one_le_rpow ((one_le_inv₀ hρm_pos).mpr hρm_lt1.le) hs'0.le
      exact_mod_cast h1.trans (hchooseW_spec k hk).1
    · exact le_rfl
  let zero₁ : Fin M₁ := ⟨0, NeZero.pos M₁⟩
  let zero₂ : Fin M₂ := ⟨0, NeZero.pos M₂⟩
  let pair : ℕ → ℕ → (Fin m → Fin M₁) × (Fin b → Fin M₂) := fun k a ↦
    if hk : xseq k ∈ Um then
      if ha : a < (chooseW k hk).card then ((chooseW k hk).equivFin.symm ⟨a, ha⟩).1
      else (fun _ ↦ zero₁, fun _ ↦ zero₂)
    else (fun _ ↦ zero₁, fun _ ↦ zero₂)
  let c₁_ext : ℕ → ℕ → ℝ := fun k a ↦
    wordMap (homAffineIFS ρ₁ u₁)
      (List.ofFn (pair k a).1 ++ List.replicate (aseq k - m) zero₁) 0
  let c₂_step : ℕ → ℕ → ℝ := fun k a ↦ c₂ (pair k a).2
  let rseq : ℕ → ℝ := fun k ↦ ρ₁ ^ aseq k
  let Rseq : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, rseq j
  have hrseq_bounds : ∀ k : ℕ, ρ₁ ^ (m + C₀) ≤ rseq k ∧ rseq k ≤ ρ₁ ^ m := fun k ↦
    ⟨pow_le_pow_of_le_one hρ₁0.le hρ₁1.le (haseq_bounds k).2.1,
      pow_le_pow_of_le_one hρ₁0.le hρ₁1.le (haseq_bounds k).1⟩
  have hRseq_pos : ∀ k : ℕ, 0 < Rseq k := fun k ↦
    Finset.prod_pos fun j _ ↦ pow_pos hρ₁0 (aseq j)
  let trans : (k : ℕ) → (Fin k → ℕ) → ℝ := fun k p ↦
    ∑ j : Fin k, Rseq j.1 * (c₁_ext j.1 (p j) + tseq j.1 * c₂_step j.1 (p j))
  have htrans_snoc : ∀ k (p : Fin k → ℕ) (a : ℕ),
      trans (k + 1) (Fin.snoc p a) = trans k p + Rseq k * (c₁_ext k a + tseq k * c₂_step k a) :=
    fun k p a ↦ by simp [trans, Fin.sum_univ_castSucc]
  let piece : (k : ℕ) → (Fin k → ℕ) → Set ℝ := fun k p ↦
    (fun z : ℝ ↦ Rseq k * z + trans k p) '' (E₁ + tseq k • E₂)
  have hroot : piece 0 Fin.elim0 ⊆ E₁ + E₂ := by
    rintro _ ⟨z, hz, rfl⟩
    have ht0_seq : tseq 0 = 1 := by simp [tseq, xseq]
    simpa [Rseq, trans, ht0_seq] using hz
  have hnest : ∀ k (p : Fin k → ℕ), (∀ j : Fin k, p j < N j.1) → ∀ a < N k,
      piece (k + 1) (Fin.snoc p a) ⊆ piece k p := by
    rintro k p _ a _ _ ⟨z, hz, rfl⟩
    rcases Set.mem_add.mp hz with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    let w₁ : Word (Fin M₁) := List.ofFn (pair k a).1 ++ List.replicate (aseq k - m) zero₁
    let w₂ : Word (Fin M₂) := List.ofFn (pair k a).2
    have hw₁_len : w₁.length = aseq k := by
      simp [w₁, List.length_ofFn, List.length_replicate]; have := (haseq_bounds k).1; omega
    refine ⟨wordMap (homAffineIFS ρ₁ u₁) w₁ x + tseq k * wordMap (homAffineIFS ρ₂ u₂) w₂ y,
      Set.mem_add.mpr ⟨_, wordMap_homAffineIFS_mem_attractor hρ₁0 hρ₁1 u₁ w₁ x hx,
        _, ⟨_, wordMap_homAffineIFS_mem_attractor hρ₂0 hρ₂1 u₂ w₂ y hy, rfl⟩, rfl⟩, ?_⟩
    have htmul : ρ₁ ^ aseq k * tseq (k + 1) = tseq k * ρ₂ ^ b := by
      rw [← htseq_succ k]; field_simp [(pow_pos hρ₁0 (aseq k)).ne']
    rw [show Rseq (k + 1) = Rseq k * ρ₁ ^ aseq k from Finset.prod_range_succ rseq k,
      htrans_snoc k p a, wordMap_homAffineIFS ρ₁ u₁ w₁ x, wordMap_homAffineIFS ρ₂ u₂ w₂ y,
      hw₁_len, show w₂.length = b by simp [w₂]]
    simp only [c₁_ext, c₂_step, c₂, w₁, w₂, smul_eq_mul]
    calc Rseq k * (ρ₁ ^ aseq k * x + wordMap (homAffineIFS ρ₁ u₁)
            (List.ofFn (pair k a).1 ++ List.replicate (aseq k - m) zero₁) 0 +
          tseq k * (ρ₂ ^ b * y + wordMap (homAffineIFS ρ₂ u₂) (List.ofFn (pair k a).2) 0)) +
          trans k p
        = Rseq k * (ρ₁ ^ aseq k * x + (tseq k * ρ₂ ^ b) * y) +
          (trans k p + Rseq k * (wordMap (homAffineIFS ρ₁ u₁)
            (List.ofFn (pair k a).1 ++ List.replicate (aseq k - m) zero₁) 0 +
            tseq k * wordMap (homAffineIFS ρ₂ u₂) (List.ofFn (pair k a).2) 0)) := by ring
      _ = Rseq k * ρ₁ ^ aseq k * (x + tseq (k + 1) * y) +
          (trans k p + Rseq k * (wordMap (homAffineIFS ρ₁ u₁)
            (List.ofFn (pair k a).1 ++ List.replicate (aseq k - m) zero₁) 0 +
            tseq k * wordMap (homAffineIFS ρ₂ u₂) (List.ofFn (pair k a).2) 0)) := by
          rw [← htmul]; ring
  have hdiam : ∀ k p, (∀ j : Fin k, p j < N j.1) → Metric.diam (piece k p) ≤ 2 * R₀ * Rseq k := by
    intro k p _
    refine Metric.diam_le_of_forall_dist_le (by positivity : 0 ≤ 2 * R₀ * Rseq k) ?_
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
    have habs_le : ∀ z ∈ E₁ + tseq k • E₂, |z| ≤ R₀ := by
      intro z hz
      rcases Set.mem_add.mp hz with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
      have ht := htseq_bounds k
      simp only [smul_eq_mul]
      calc |x + tseq k * y| ≤ |x| + |tseq k * y| := abs_add_le _ _
        _ = |x| + tseq k * |y| := by rw [abs_mul, abs_of_pos ht.1]
        _ ≤ R + ρ₁⁻¹ * R := add_le_add (abs_le.mpr (hE₁R hx))
            (mul_le_mul ht.2 (abs_le.mpr (hE₂R hy)) (abs_nonneg _) (inv_nonneg.mpr hρ₁0.le))
        _ ≤ R₀ := by dsimp [R₀]; linarith
    rw [Real.dist_eq, show Rseq k * z₁ + trans k p - (Rseq k * z₂ + trans k p) =
        Rseq k * (z₁ - z₂) by ring, abs_mul, abs_of_pos (hRseq_pos k)]
    have hdiff : |z₁ - z₂| ≤ 2 * R₀ :=
      (abs_sub z₁ z₂).trans (by linarith [habs_le z₁ hz₁, habs_le z₂ hz₂])
    nlinarith [hRseq_pos k]
  have hsep : ∀ k (p : Fin k → ℕ), (∀ j : Fin k, p j < N j.1) →
      ∀ a < N k, ∀ a' < N k, a ≠ a' →
      ∀ w₁ ∈ piece (k + 1) (Fin.snoc p a), ∀ w₂ ∈ piece (k + 1) (Fin.snoc p a'),
        2 * R₀ * Rseq (k + 1) ≤ dist w₁ w₂ := by
    intro k p _ a ha a' ha' hne w₁ hw₁ w₂ hw₂
    have hkU : xseq k ∈ Um := by
      by_contra hnot
      have : N k = 1 := by simp [N, hnot]
      omega
    have ha_card : a < (chooseW k hkU).card := by simpa [N, hkU] using ha
    have ha'_card : a' < (chooseW k hkU).card := by simpa [N, hkU] using ha'
    have hpair_ne : pair k a ≠ pair k a' := by
      intro heq
      simp only [pair, hkU, ha_card, ha'_card, ↓reduceDIte] at heq
      exact hne (congrArg Fin.val ((chooseW k hkU).equivFin.symm.injective (Subtype.ext heq)))
    have hcenter_sep : 4 * R₀ * ρ₁ ^ m <
        dist (c₁ (pair k a).1 + tseq k * c₂_step k a)
             (c₁ (pair k a').1 + tseq k * c₂_step k a') :=
      (hchooseW_spec k hkU).2 (pair k a) (by simp [pair, hkU, ha_card])
        (pair k a') (by simp [pair, hkU, ha'_card]) hpair_ne
    have hball_mem : ∀ j (w : ℝ), w ∈ piece (k + 1) (Fin.snoc p j) →
        dist w (trans k p + Rseq k * (c₁ (pair k j).1 + tseq k * c₂_step k j)) ≤
          Rseq k * R₀ * ρ₁ ^ m := by
      rintro j _ ⟨z, hz, rfl⟩
      rcases Set.mem_add.mp hz with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
      let w_rem : Word (Fin M₁) := List.replicate (aseq k - m) zero₁
      let x' : ℝ := wordMap (homAffineIFS ρ₁ u₁) w_rem x
      have hx'_abs : |x'| ≤ R :=
        abs_le.mpr (hE₁R (wordMap_homAffineIFS_mem_attractor hρ₁0 hρ₁1 u₁ w_rem x hx))
      have hy_abs : |y| ≤ R := abs_le.mpr (hE₂R hy)
      have htmul : ρ₁ ^ aseq k * tseq (k + 1) = tseq k * ρ₂ ^ b := by
        rw [← htseq_succ k]; field_simp [(pow_pos hρ₁0 (aseq k)).ne']
      have hw_len : (List.ofFn (pair k j).1 ++ w_rem).length = aseq k := by
        simp [w_rem, List.length_ofFn, List.length_replicate]; have := (haseq_bounds k).1; omega
      have hx_expand : ρ₁ ^ aseq k * x + c₁_ext k j = ρ₁ ^ m * x' + c₁ (pair k j).1 := by
        rw [show ρ₁ ^ aseq k * x + c₁_ext k j =
            wordMap (homAffineIFS ρ₁ u₁) (List.ofFn (pair k j).1 ++ w_rem) x by
            rw [wordMap_homAffineIFS ρ₁ u₁ _ x, hw_len],
          wordMap_append, Function.comp_apply, wordMap_homAffineIFS ρ₁ u₁ _ x', List.length_ofFn]
      have hsub : Rseq (k + 1) * (x + tseq (k + 1) • y) + trans (k + 1) (Fin.snoc p j) -
          (trans k p + Rseq k * (c₁ (pair k j).1 + tseq k * c₂_step k j)) =
          Rseq k * (ρ₁ ^ m * x' + tseq k * (ρ₂ ^ b * y)) := by
        rw [show Rseq (k + 1) = Rseq k * ρ₁ ^ aseq k from Finset.prod_range_succ rseq k,
          htrans_snoc k p j]
        simp only [smul_eq_mul]
        calc Rseq k * ρ₁ ^ aseq k * (x + tseq (k + 1) * y) +
              (trans k p + Rseq k * (c₁_ext k j + tseq k * c₂_step k j)) -
              (trans k p + Rseq k * (c₁ (pair k j).1 + tseq k * c₂_step k j))
            = Rseq k * ((ρ₁ ^ aseq k * x + c₁_ext k j) - c₁ (pair k j).1 +
                (ρ₁ ^ aseq k * tseq (k + 1)) * y) := by ring
          _ = Rseq k * (ρ₁ ^ m * x' + tseq k * (ρ₂ ^ b * y)) := by rw [hx_expand, htmul]; ring
      rw [Real.dist_eq, hsub, abs_mul, abs_of_pos (hRseq_pos k)]
      have ht := htseq_bounds k
      have hinner : |ρ₁ ^ m * x' + tseq k * (ρ₂ ^ b * y)| ≤ R₀ * ρ₁ ^ m := by
        calc |ρ₁ ^ m * x' + tseq k * (ρ₂ ^ b * y)|
            ≤ |ρ₁ ^ m * x'| + |tseq k * (ρ₂ ^ b * y)| := abs_add_le _ _
          _ = ρ₁ ^ m * |x'| + tseq k * (ρ₂ ^ b * |y|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hρ₁0 m),
                abs_of_pos ht.1, abs_of_pos (pow_pos hρ₂0 b)]
          _ ≤ ρ₁ ^ m * R + ρ₁⁻¹ * (ρ₁ ^ m * R) :=
              add_le_add (mul_le_mul_of_nonneg_left hx'_abs (pow_pos hρ₁0 m).le)
                (mul_le_mul ht.2 (mul_le_mul hρ₂b_le hy_abs (abs_nonneg _) (pow_pos hρ₁0 m).le)
                  (by positivity) (inv_nonneg.mpr hρ₁0.le))
          _ ≤ R₀ * ρ₁ ^ m := by
              have hle : R + ρ₁⁻¹ * R ≤ R₀ := by dsimp [R₀]; linarith
              calc ρ₁ ^ m * R + ρ₁⁻¹ * (ρ₁ ^ m * R) = (R + ρ₁⁻¹ * R) * ρ₁ ^ m := by ring
                _ ≤ R₀ * ρ₁ ^ m := mul_le_mul_of_nonneg_right hle (pow_pos hρ₁0 m).le
      linarith [mul_le_mul_of_nonneg_left hinner (hRseq_pos k).le]
    have hd1 := hball_mem a w₁ hw₁
    have hd2 := hball_mem a' w₂ hw₂
    set z₁ := trans k p + Rseq k * (c₁ (pair k a).1 + tseq k * c₂_step k a)
    set z₂ := trans k p + Rseq k * (c₁ (pair k a').1 + tseq k * c₂_step k a')
    have hz_dist : 4 * R₀ * Rseq k * ρ₁ ^ m < dist z₁ z₂ := by
      have heq : dist z₁ z₂ = Rseq k *
          dist (c₁ (pair k a).1 + tseq k * c₂_step k a)
               (c₁ (pair k a').1 + tseq k * c₂_step k a') := by
        rw [Real.dist_eq, Real.dist_eq]
        dsimp only [z₁, z₂]
        rw [show trans k p + Rseq k * (c₁ (pair k a).1 + tseq k * c₂_step k a) -
              (trans k p + Rseq k * (c₁ (pair k a').1 + tseq k * c₂_step k a')) =
            Rseq k * ((c₁ (pair k a).1 + tseq k * c₂_step k a) -
              (c₁ (pair k a').1 + tseq k * c₂_step k a')) by ring,
          abs_mul, abs_of_pos (hRseq_pos k)]
      rw [heq]; linarith [mul_lt_mul_of_pos_left hcenter_sep (hRseq_pos k)]
    have htri : dist z₁ z₂ ≤ dist w₁ z₁ + dist w₁ w₂ + dist w₂ z₂ := by
      rw [dist_comm w₁ z₁]
      exact (dist_triangle z₁ w₂ z₂).trans (add_le_add (dist_triangle z₁ w₁ w₂) le_rfl)
    have hRsucc_le : Rseq (k + 1) ≤ Rseq k * ρ₁ ^ m := by
      rw [show Rseq (k + 1) = Rseq k * rseq k from Finset.prod_range_succ rseq k]
      exact mul_le_mul_of_nonneg_left (hrseq_bounds k).2 (hRseq_pos k).le
    nlinarith [hR₀_pos]
  -- Asymptotic branching bound from irrational-rotation equidistribution.
  have hbranch : ∃ K₀ : ℕ, ∀ K ≥ K₀, (Rseq K) ^ (-s) ≤ ∏ j ∈ Finset.range K, (N j : ℝ) := by
    obtain ⟨K₀, hK₀⟩ := eventually_card_fract_mem_open_ge hθ_irr hUm_open (fun _ hx ↦ hx.1)
      (c := 1 - η / 2) (c' := 1 - η) (by linarith) hUm_vol
    refine ⟨K₀, fun K hK ↦ ?_⟩
    let S := (Finset.range K).filter fun j : ℕ ↦ xseq j ∈ Um
    have hS_card : (1 - η) * (K : ℝ) ≤ (S.card : ℝ) := by
      convert hK₀ K hK using 2; congr 1; ext j; simp [S, xseq, Um]
    have hprod_N : ρ₁ ^ (-(1 - η) * s' * (m : ℝ) * (K : ℝ)) ≤
        ∏ j ∈ Finset.range K, (N j : ℝ) := by
      have hsub_nat : ∏ j ∈ S, N j ≤ ∏ j ∈ Finset.range K, N j :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun j _ _ ↦ hN_ge1 j
      have hsub_prod : ∏ j ∈ S, (N j : ℝ) ≤ ∏ j ∈ Finset.range K, (N j : ℝ) := by
        exact_mod_cast hsub_nat
      have hterm_ge : ∏ _j ∈ S, (ρ₁ ^ m) ^ (-s') ≤ ∏ j ∈ S, (N j : ℝ) := by
        gcongr with j hj
        have hjU : xseq j ∈ Um := (Finset.mem_filter.mp hj).2
        simp only [N, hjU, ↓reduceDIte]
        exact (hchooseW_spec j hjU).1
      rw [Finset.prod_const, ← Real.rpow_natCast _ S.card, ← Real.rpow_natCast ρ₁ m,
        ← Real.rpow_mul hρ₁0.le, ← Real.rpow_mul hρ₁0.le] at hterm_ge
      have hpow_rw : ((m : ℝ) * -s') * (S.card : ℝ) = -s' * (m : ℝ) * (S.card : ℝ) := by ring
      rw [hpow_rw] at hterm_ge
      have hexp_le : -s' * (m : ℝ) * (S.card : ℝ) ≤ -(1 - η) * s' * (m : ℝ) * (K : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left hS_card (mul_nonneg hs'0.le (Nat.cast_nonneg m))]
      exact (Real.rpow_le_rpow_of_exponent_ge hρ₁0 hρ₁1.le hexp_le).trans
        (hterm_ge.trans hsub_prod)
    have hR_ge : (ρ₁ ^ (m + C₀)) ^ K ≤ Rseq K := by
      rw [show (ρ₁ ^ (m + C₀)) ^ K = ∏ _j ∈ Finset.range K, ρ₁ ^ (m + C₀) by simp]
      dsimp only [Rseq]
      gcongr with j _
      exact (hrseq_bounds j).1
    have hR_pow_le : (Rseq K) ^ (-s) ≤ ρ₁ ^ (-s * ((m : ℝ) + (C₀ : ℝ)) * (K : ℝ)) := by
      have h1 : (Rseq K) ^ (-s) ≤ ((ρ₁ ^ (m + C₀)) ^ K) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos (pow_pos hρ₁0 _) K) hR_ge (by linarith)
      have h2 : ((ρ₁ ^ (m + C₀)) ^ K) ^ (-s) = ρ₁ ^ (-s * ((m : ℝ) + (C₀ : ℝ)) * (K : ℝ)) := by
        rw [← pow_mul, ← Real.rpow_natCast ρ₁, ← Real.rpow_mul hρ₁0.le]; congr 1; push_cast; ring
      exact h2 ▸ h1
    have hexp_cmp : -(1 - η) * s' * (m : ℝ) * (K : ℝ) ≤ -s * ((m : ℝ) + (C₀ : ℝ)) * (K : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hm_ineq (Nat.cast_nonneg K)]
    exact hR_pow_le.trans ((Real.rpow_le_rpow_of_exponent_ge hρ₁0 hρ₁1.le hexp_cmp).trans hprod_N)
  exact ofReal_le_dimH_of_moranTree hN_ge1 (pow_pos hρ₁0 (m + C₀))
    (pow_lt_one₀ hρ₁0.le hρ₁1 (by omega)) hrseq_bounds (by positivity : 0 < 2 * R₀)
    (by positivity : 0 < 2 * R₀) piece
    (fun k p _ ↦ (hE₁_comp.add (hE₂_comp.smul (tseq k))).image
      ((continuous_const.mul continuous_id).add continuous_const))
    (fun k p _ ↦ (hhyp₁.attractor.nonempty.add hhyp₂.attractor.nonempty.smul_set).image _)
    hroot hnest hdiam hsep hs0 hbranch

/-- **Irrational-ratio homogeneous sumset dimension lower bound**: for two homogeneous
positive-orientation affine IFSs on $\mathbb{R}$ with contraction ratios $\rho_1, \rho_2 \in (0, 1)$
satisfying $\log \rho_1 / \log \rho_2 \notin \mathbb{Q}$, their attractors $E_1, E_2$ satisfy
$\min(1, \dim_{\mathrm{H}} E_1 + \dim_{\mathrm{H}} E_2) \le \dim_{\mathrm{H}}(E_1 + E_2)$. -/
theorem dimH_homAffineIFS_add_ge_of_irrational
    {ρ₁ ρ₂ : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1) (hρ₂0 : 0 < ρ₂) (hρ₂1 : ρ₂ < 1)
    (hirr : Irrational (Real.log ρ₁ / Real.log ρ₂))
    {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (u₁ : Fin M₁ → ℝ) (u₂ : Fin M₂ → ℝ) :
    let : Nonempty (Fin M₁) := ⟨⟨0, NeZero.pos M₁⟩⟩
    let : Nonempty (Fin M₂) := ⟨⟨0, NeZero.pos M₂⟩⟩
    let E₁ : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity
      (isContractingSimilarity_homAffineIFS hρ₁0 hρ₁1 u₁)).attractor : Set ℝ)
    let E₂ : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity
      (isContractingSimilarity_homAffineIFS hρ₂0 hρ₂1 u₂)).attractor : Set ℝ)
    min 1 (dimH E₁ + dimH E₂) ≤ dimH (E₁ + E₂) := by
  intro _ _ E₁ E₂
  by_contra hlt
  push Not at hlt
  obtain ⟨s, _, hs_gt, hs_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hs0 : 0 < s := by
    by_contra hsle
    push Not at hsle
    rw [ENNReal.ofReal_eq_zero.mpr hsle] at hs_gt
    exact not_lt_of_ge bot_le hs_gt
  exact not_lt_of_ge
    (ofReal_le_dimH_homAffineIFS_add_of_irrational hρ₁0 hρ₁1 hρ₂0 hρ₂1 hirr u₁ u₂ hs0 hs_lt) hs_gt

end IrrationalRatioSumset

end PaperLib.Dynamics
