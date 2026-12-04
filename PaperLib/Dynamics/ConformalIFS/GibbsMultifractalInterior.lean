module

public import PaperLib.Dynamics.ConformalIFS.GibbsMultifractalUpper

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.HyperbolicMarkovCoding.BirkhoffRatioDichotomy
import PaperLib.Dynamics.HyperbolicMarkovCoding.FullShiftLivsic
import PaperLib.MeasureTheory.Geometric.MeasureDimension

/-!
# Jaerisch–Sumi Multifractal Formalism: Interior and Degenerate Lower Bounds

Develops the hitting-time pointwise dimension evaluator and the Hausdorff dimension lower bounds in
the interior `α ∈ (α₋, α₊)` and degenerate `α₋ = α₊` regimes of the Jaerisch–Sumi multifractal
formalism for pushforward Gibbs measures `ν := μ.map (fun ω ↦ h.codingMap ω.1)`:

1. **Hitting-time pointwise dimension evaluator
   (`Dynamics.lowerPointwiseDim_map_codingMap_eq_of_hitSeq`)**: for any zero-pressure Hölder Gibbs
   measure `μ_any` and any sequence `m : ℕ → ℕ` of interior-word `w₀` visits satisfying
   `m(t + 1) / m(t) → 1` and `S_{m t} ψ_any / S_{m t} φ → γ ≥ 0`, both the logarithmic ball
   ratio converges to `γ` and `lowerPointwiseDim ν_any (h.codingMap ω.1) = ENNReal.ofReal γ`.
2. **Interior lower bound (`Dynamics.le_dimH_lowerPointwiseDimLevelSet_map_codingMap_of_mem_Ioo`)**:
   when `α ∈ (α₋, α₊)`, applying `exists_gibbsMeasure_slopeBeta` at the dual parameter `q` with
   `-β'(q) = α`, Birkhoff's ergodic theorem, and `lowerPointwiseDim_map_codingMap_eq_of_hitSeq`
   yields `ENNReal.ofReal (sftBetaStar (FullRel ι) φ ψ α) ≤ dimH (lowerPointwiseDimLevelSet ν α)`.
3. **Degenerate-spectrum equality
   (`Dynamics.dimH_lowerPointwiseDimLevelSet_map_codingMap_of_birkhoffRatioLower_eq`)**: when
   `α₋ = α₊`, full-shift Livšic cohomology collapse `ψ ~ α • φ` identifies `β*(α) = α = dim_H Λ`
   and forces
   `dimH (lowerPointwiseDimLevelSet ν α) = ENNReal.ofReal (sftBetaStar (FullRel ι) φ ψ α)`.

## Main declarations

- `Dynamics.lowerPointwiseDim_map_codingMap_eq_of_hitSeq`
- `Dynamics.le_lowerPointwiseDim_of_ball_hitSeq`
- `Dynamics.le_dimH_lowerPointwiseDimLevelSet_map_codingMap_of_mem_Ioo`
- `Dynamics.dimH_lowerPointwiseDimLevelSet_map_codingMap_of_birkhoffRatioLower_eq`
-/

@[expose] public section

open Filter Metric MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Dynamics

section InteriorAndDegenerateLowerBound

private lemma seqRestrict_eq_list_ofFn' {ι : Type*} (f : ℕ → ι) (n : ℕ) :
    seqRestrict f n = List.ofFn (fun j : Fin n ↦ f j.1) := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih => rw [seqRestrict_succ, List.ofFn_succ]; congr 1; exact ih _

private lemma oneSidedCylinder_wordToFin_seqRestrict {ι : Type*}
    (ω : OneSidedMarkovSpace (FullRel ι)) (n : ℕ) :
    oneSidedCylinder (FullRel ι) (wordToFin (seqRestrict ω.1 n)) =
      oneSidedCylinder (FullRel ι) (fun j : Fin n ↦ ω.1 j.1) := by
  ext y; simp only [mem_oneSidedCylinder_iff, seqRestrict_eq_list_ofFn', wordToFin_apply]
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · have := h ⟨j.1, by simp⟩; simpa using this
  · have := h ⟨j.1, by simpa using j.2⟩; simpa using this

private lemma mem_oneSidedCylinder_wordToFin_seqRestrict {ι : Type*}
    (ω : OneSidedMarkovSpace (FullRel ι)) (n : ℕ) :
    ω ∈ oneSidedCylinder (FullRel ι) (wordToFin (seqRestrict ω.1 n)) := by
  rw [oneSidedCylinder_wordToFin_seqRestrict]; exact fun _ ↦ rfl

private lemma birkhoffSum_smul_add_smul' {X : Type*} (T : X → X) (φ ψ : X → ℝ)
    (β q : ℝ) (n : ℕ) (x : X) :
    birkhoffSum T (β • φ + q • ψ) n x = β * birkhoffSum T φ n x + q * birkhoffSum T ψ n x := by
  simp only [birkhoffSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    Finset.mul_sum]

private lemma div_le_div_of_nonpos_right' {a b c : ℝ} (hab : a ≤ b) (hc : c ≤ 0) :
    b / c ≤ a / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_right hab (inv_nonpos.mpr hc)

private lemma exists_seq_blocks_shrink_factor {ι : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ}
    {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ (ω : OneSidedMarkovSpace (FullRel ι)) (u v : ℕ), u + J₀ ≤ v →
      diam (wordMap Φ (seqRestrict ω.1 v) '' Icc a b) <
        c₀ * diam (wordMap Φ (seqRestrict ω.1 u) '' Icc a b) := by
  obtain ⟨ξ, hξ, hφ_neg⟩ := oneDimGeometricPotential_neg h
  obtain ⟨Cd, hCd_ge1, hdiam_bds⟩ := exists_diam_wordMap_Icc_birkhoffSum_bounds h
  have hCd_pos : 0 < Cd := zero_lt_one.trans_le hCd_ge1
  have htend : Tendsto (fun n : ℕ ↦ Cd ^ 2 * ξ ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hξ.1.le hξ.2)
  obtain ⟨J₀, hJ₀⟩ := (htend.eventually (gt_mem_nhds hc₀)).exists
  refine ⟨max J₀ 1, le_max_right _ _, fun ω u v huv ↦ ?_⟩
  have huv' : u + J₀ ≤ v := (Nat.add_le_add_left (le_max_left J₀ 1) u).trans huv
  let wu := seqRestrict ω.1 u; let wv := seqRestrict ω.1 v
  have hdu := hdiam_bds wu ω (mem_oneSidedCylinder_wordToFin_seqRestrict ω u)
  have hdv := hdiam_bds wv ω (mem_oneSidedCylinder_wordToFin_seqRestrict ω v)
  rw [length_seqRestrict] at hdu hdv
  let σ := oneSidedMarkovShift (FullRel ι)
  let φ := oneDimGeometricPotential h
  have hsplit : birkhoffSum σ φ v ω =
      birkhoffSum σ φ u ω + birkhoffSum σ φ (v - u) (σ^[u] ω) := by
    have hv_eq : v = u + (v - u) := by omega
    conv_lhs => rw [hv_eq]
    exact birkhoffSum_add_right_apply σ φ u (v - u) ω
  have htail : birkhoffSum σ φ (v - u) (σ^[u] ω) ≤ ((v - u : ℕ) : ℝ) * Real.log ξ := by
    rw [birkhoffSum]
    exact (Finset.sum_le_sum fun k _ ↦ (hφ_neg _).1.le).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hexp_tail : Real.exp (birkhoffSum σ φ (v - u) (σ^[u] ω)) ≤ ξ ^ (v - u) :=
    (Real.exp_le_exp.mpr htail).trans_eq (by rw [Real.exp_nat_mul, Real.exp_log hξ.1])
  have hpow_le : ξ ^ (v - u) ≤ ξ ^ J₀ :=
    pow_le_pow_of_le_one hξ.1.le hξ.2.le (by omega : J₀ ≤ v - u)
  have hexp_u_le : Real.exp (birkhoffSum σ φ u ω) ≤ Cd * diam (wordMap Φ wu '' Icc a b) :=
    calc Real.exp (birkhoffSum σ φ u ω)
        = Cd * (Cd⁻¹ * Real.exp (birkhoffSum σ φ u ω)) := by field_simp [hCd_pos.ne']
      _ ≤ Cd * diam (wordMap Φ wu '' Icc a b) := mul_le_mul_of_nonneg_left hdu.1 hCd_pos.le
  have hdiam_u_pos : 0 < diam (wordMap Φ wu '' Icc a b) :=
    (mul_pos (inv_pos.mpr hCd_pos) (Real.exp_pos _)).trans_le hdu.1
  calc diam (wordMap Φ wv '' Icc a b)
      ≤ Cd * Real.exp (birkhoffSum σ φ v ω) := hdv.2
    _ = Cd * (Real.exp (birkhoffSum σ φ u ω) *
          Real.exp (birkhoffSum σ φ (v - u) (σ^[u] ω))) := by rw [hsplit, Real.exp_add]
    _ ≤ Cd * ((Cd * diam (wordMap Φ wu '' Icc a b)) * ξ ^ J₀) := by
          gcongr; exact hexp_tail.trans hpow_le
    _ = (Cd ^ 2 * ξ ^ J₀) * diam (wordMap Φ wu '' Icc a b) := by ring
    _ < c₀ * diam (wordMap Φ wu '' Icc a b) :=
          mul_lt_mul_of_pos_right hJ₀ hdiam_u_pos

private lemma exists_hitSeq_timeScale {ι : Type*} [Finite ι] {Φ : ι → ℝ → ℝ} {a b : ℝ}
    {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (ω : OneSidedMarkovSpace (FullRel ι)) {m : ℕ → ℕ} (hm_mono : StrictMono m)
    (hm_rat : Tendsto (fun t : ℕ ↦ (m (t + 1) : ℝ) / (m t : ℝ)) atTop (𝓝 1)) :
    ∃ t_of_r : ℝ → ℕ,
      Tendsto t_of_r (𝓝[>] 0) atTop ∧
      (∀ᶠ r : ℝ in 𝓝[>] 0,
        c₀ * diam (wordMap Φ (seqRestrict ω.1 (m (t_of_r r + 1))) '' Icc a b) < r ∧
        r ≤ c₀ * diam (wordMap Φ (seqRestrict ω.1 (m (t_of_r r))) '' Icc a b)) ∧
      Tendsto (fun r : ℝ ↦ Real.log r /
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h)
          (m (t_of_r r)) ω) (𝓝[>] 0) (𝓝 1) ∧
      (∀ t ≥ 1, birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h)
        (m t) ω < 0) ∧
      Tendsto (fun t : ℕ ↦ birkhoffSum (oneSidedMarkovShift (FullRel ι))
        (oneDimGeometricPotential h) (m t) ω) atTop atBot ∧
      (∀ k : ℕ, Tendsto (fun t : ℕ ↦
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h) (m (t + k)) ω /
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h) (m t) ω)
        atTop (𝓝 1)) := by
  classical
  let σ := oneSidedMarkovShift (FullRel ι)
  let φ := oneDimGeometricPotential h
  obtain ⟨ρφ, hρφ, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  obtain ⟨ξ, hξ, hφ_neg⟩ := oneDimGeometricPotential_neg h
  obtain ⟨Cd, hCd_ge1, hdiam_bds⟩ := exists_diam_wordMap_Icc_birkhoffSum_bounds h
  have hCd_pos : 0 < Cd := zero_lt_one.trans_le hCd_ge1
  let Mφ : ℝ := oneSidedSupNorm φ
  have hδφ_pos : 0 < -Real.log ξ := neg_pos.mpr (Real.log_neg hξ.1 hξ.2)
  have hm_ge_id : ∀ t : ℕ, t ≤ m t := hm_mono.id_le
  have hSφ_neg : ∀ t ≥ 1, birkhoffSum σ φ (m t) ω < 0 := fun t ht ↦ by
    have hm1 : 1 ≤ m t := ht.trans (hm_ge_id t)
    rw [birkhoffSum]
    exact Finset.sum_neg (fun k _ ↦ (hφ_neg _).2) ⟨0, Finset.mem_range.mpr hm1⟩
  have hSφ_le : ∀ t : ℕ, birkhoffSum σ φ (m t) ω ≤ -((m t : ℝ) * (-Real.log ξ)) := fun t ↦ by
    rw [birkhoffSum]
    exact (Finset.sum_le_sum fun k _ ↦ (hφ_neg _).1.le).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
  have hS_atBot : Tendsto (fun t : ℕ ↦ birkhoffSum σ φ (m t) ω) atTop atBot := by
    have h1 : Tendsto (fun t : ℕ ↦ (m t : ℝ) * Real.log ξ) atTop atBot :=
      (tendsto_natCast_atTop_atTop.comp hm_mono.tendsto_atTop).atTop_mul_const_of_neg
        (Real.log_neg hξ.1 hξ.2)
    exact tendsto_atBot_mono hSφ_le (h1.congr fun t ↦ by ring)
  have hSφ_next_rat : Tendsto
      (fun t : ℕ ↦ birkhoffSum σ φ (m (t + 1)) ω / birkhoffSum σ φ (m t) ω) atTop (𝓝 1) := by
    have hdiff_le : ∀ t ≥ 1, |birkhoffSum σ φ (m (t + 1)) ω / birkhoffSum σ φ (m t) ω - 1| ≤
        (Mφ / (-Real.log ξ)) * ((m (t + 1) : ℝ) / (m t : ℝ) - 1) := fun t ht ↦ by
      have hm1 : (0 : ℝ) < m t := Nat.cast_pos.mpr (ht.trans (hm_ge_id t))
      have hSn := hSφ_neg t ht
      have hsplit : birkhoffSum σ φ (m (t + 1)) ω - birkhoffSum σ φ (m t) ω =
          birkhoffSum σ φ (m (t + 1) - m t) (σ^[m t] ω) := by
        have hlt : m t < m (t + 1) := hm_mono (Nat.lt_succ_self t)
        have hsub_eq : m (t + 1) = m t + (m (t + 1) - m t) := by omega
        conv_lhs => lhs; rw [hsub_eq]
        rw [birkhoffSum_add_right_apply]; ring
      have hnum_abs : |birkhoffSum σ φ (m (t + 1)) ω - birkhoffSum σ φ (m t) ω| ≤
          ((m (t + 1) : ℝ) - (m t : ℝ)) * Mφ := by
        rw [hsplit, birkhoffSum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun k _ ↦ abs_apply_le_oneSidedSupNorm hφ_hol _).trans_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.cast_sub (hm_mono (Nat.lt_succ_self t)).le]
      have hden_ge : (m t : ℝ) * (-Real.log ξ) ≤ |birkhoffSum σ φ (m t) ω| := by
        rw [abs_of_neg hSn]; linarith [hSφ_le t]
      have hrhs_nn : 0 ≤ ((m (t + 1) : ℝ) - (m t : ℝ)) * Mφ :=
        mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hm_mono (Nat.lt_succ_self t)).le))
          (oneSidedSupNorm_nonneg φ)
      rw [div_sub_one hSn.ne, abs_div]
      calc |birkhoffSum σ φ (m (t + 1)) ω - birkhoffSum σ φ (m t) ω| / |birkhoffSum σ φ (m t) ω|
          ≤ (((m (t + 1) : ℝ) - (m t : ℝ)) * Mφ) / ((m t : ℝ) * (-Real.log ξ)) :=
            div_le_div₀ hrhs_nn hnum_abs (mul_pos hm1 hδφ_pos) hden_ge
        _ = (Mφ / (-Real.log ξ)) * ((m (t + 1) : ℝ) / (m t : ℝ) - 1) := by
            field_simp [hm1.ne', hδφ_pos.ne']
    have hzero : Tendsto (fun t : ℕ ↦ (Mφ / (-Real.log ξ)) * ((m (t + 1) : ℝ) / (m t : ℝ) - 1))
        atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := Mφ / (-Real.log ξ))).mul
        (hm_rat.sub (tendsto_const_nhds (x := (1 : ℝ))))
      rwa [sub_self, mul_zero] at h1
    rw [Metric.tendsto_atTop] at hzero ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hzero ε hε
    refine ⟨max N 1, fun t ht ↦ ?_⟩
    rw [Real.dist_eq]
    have hnonneg : 0 ≤ (Mφ / (-Real.log ξ)) * ((m (t + 1) : ℝ) / (m t : ℝ) - 1) :=
      mul_nonneg (div_nonneg (oneSidedSupNorm_nonneg φ) hδφ_pos.le)
        (sub_nonneg.mpr ((one_le_div (Nat.cast_pos.mpr
          ((le_max_right N 1 |>.trans ht).trans (hm_ge_id t)))).mpr
          (Nat.cast_le.mpr (hm_mono (Nat.lt_succ_self t)).le)))
    exact (hdiff_le t (le_max_right N 1 |>.trans ht)).trans_lt (by
      have hNt := hN t (le_max_left N 1 |>.trans ht)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hNt)
  have hSφ_shift_rat : ∀ k : ℕ, Tendsto
      (fun t : ℕ ↦ birkhoffSum σ φ (m (t + k)) ω / birkhoffSum σ φ (m t) ω) atTop (𝓝 1) := by
    intro k; induction k with
    | zero =>
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ by
        simp [(hSφ_neg t ht).ne]⟩)
    | succ k ih =>
      have heq :
          (fun t : ℕ ↦ birkhoffSum σ φ (m (t + (k + 1))) ω / birkhoffSum σ φ (m t) ω) =ᶠ[atTop]
          fun t ↦ (birkhoffSum σ φ (m ((t + k) + 1)) ω / birkhoffSum σ φ (m (t + k)) ω) *
            (birkhoffSum σ φ (m (t + k)) ω / birkhoffSum σ φ (m t) ω) :=
        eventually_atTop.mpr ⟨1, fun t ht ↦ by
          have hSn := (hSφ_neg (t + k) (by omega)).ne
          dsimp only; rw [← add_assoc, div_mul_div_cancel₀ hSn]⟩
      refine Tendsto.congr' heq.symm ?_
      simpa using (hSφ_next_rat.comp (tendsto_add_atTop_nat k)).mul ih
  have hdiam_eq : ∀ n : ℕ,
      Cd⁻¹ * Real.exp (birkhoffSum σ φ n ω) ≤ diam (wordMap Φ (seqRestrict ω.1 n) '' Icc a b) ∧
        diam (wordMap Φ (seqRestrict ω.1 n) '' Icc a b) ≤ Cd * Real.exp (birkhoffSum σ φ n ω) := by
    intro n
    have hbd := hdiam_bds (seqRestrict ω.1 n) ω (mem_oneSidedCylinder_wordToFin_seqRestrict ω n)
    rwa [length_seqRestrict] at hbd
  have hlog_diam_div : ∀ k : ℕ, Tendsto
      (fun t : ℕ ↦ Real.log (diam (wordMap Φ (seqRestrict ω.1 (m (t + k))) '' Icc a b)) /
        birkhoffSum σ φ (m t) ω) atTop (𝓝 1) := fun k ↦ by
    have hlo_t : Tendsto (fun t : ℕ ↦
        (-Real.log Cd) / birkhoffSum σ φ (m t) ω +
          birkhoffSum σ φ (m (t + k)) ω / birkhoffSum σ φ (m t) ω) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds.div_atBot hS_atBot).add (hSφ_shift_rat k))
    have hhi_t : Tendsto (fun t : ℕ ↦
        Real.log Cd / birkhoffSum σ φ (m t) ω +
          birkhoffSum σ φ (m (t + k)) ω / birkhoffSum σ φ (m t) ω) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds.div_atBot hS_atBot).add (hSφ_shift_rat k))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hhi_t hlo_t ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have hd := (hdiam_eq (m (t + k))).2
      have hd_pos : 0 < diam (wordMap Φ (seqRestrict ω.1 (m (t + k))) '' Icc a b) :=
        (mul_pos (inv_pos.mpr hCd_pos) (Real.exp_pos _)).trans_le (hdiam_eq (m (t + k))).1
      have hlog := Real.log_le_log hd_pos hd
      rw [Real.log_mul hCd_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      rw [← add_div]; exact div_le_div_of_nonpos_right' hlog (hSφ_neg t ht).le
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have hd := (hdiam_eq (m (t + k))).1
      have hlog := Real.log_le_log (mul_pos (inv_pos.mpr hCd_pos) (Real.exp_pos _)) hd
      rw [Real.log_mul (inv_pos.mpr hCd_pos).ne' (Real.exp_pos _).ne', Real.log_inv,
        Real.log_exp] at hlog
      rw [← add_div]; exact div_le_div_of_nonpos_right' hlog (hSφ_neg t ht).le
  let d_seq : ℕ → ℝ := fun t ↦ c₀ * diam (wordMap Φ (seqRestrict ω.1 (m t)) '' Icc a b)
  have hd_pos : ∀ t, 0 < d_seq t := fun t ↦
    mul_pos hc₀ ((mul_pos (inv_pos.mpr hCd_pos) (Real.exp_pos _)).trans_le (hdiam_eq (m t)).1)
  have hd_anti : Antitone d_seq := fun s t hst ↦ by
    dsimp [d_seq]
    refine mul_le_mul_of_nonneg_left ?_ hc₀.le
    have hsub : wordMap Φ (seqRestrict ω.1 (m t)) '' Icc a b ⊆
        wordMap Φ (seqRestrict ω.1 (m s)) '' Icc a b := by
      have hmst : m s ≤ m t := hm_mono.monotone hst
      let suf : Word ι := List.ofFn fun i : Fin (m t - m s) ↦ ω.1 (m s + i.1)
      have heq_w : seqRestrict ω.1 (m t) = seqRestrict ω.1 (m s) ++ suf := by
        rw [seqRestrict_eq_list_ofFn', seqRestrict_eq_list_ofFn']
        exact List.ext_getElem (by simp [suf]; omega) fun j hj _ ↦ by
          simp only [List.length_ofFn] at hj
          by_cases hjs : j < m s
          · simp [List.getElem_append_left, hjs]
          · rw [List.getElem_append_right (by simp; omega)]
            simp [suf, Nat.add_sub_of_le (Nat.not_lt.mp hjs)]
      rw [heq_w, wordMap_append, Set.image_comp]
      exact Set.image_mono (h.wordMap_mapsTo_X suf).image_subset
    exact Metric.diam_mono hsub (h.isCompact_wordMap_image_X _).isBounded
  have hd_tend : Tendsto d_seq atTop (𝓝 0) := by
    have hpow_le : ∀ t : ℕ, d_seq t ≤ c₀ * Cd * ξ ^ (m t) := fun t ↦ by
      dsimp [d_seq]
      have harg : -((m t : ℝ) * (-Real.log ξ)) = (m t : ℝ) * Real.log ξ := by ring
      have hexp : Real.exp (birkhoffSum σ φ (m t) ω) ≤ ξ ^ (m t) :=
        (Real.exp_le_exp.mpr (hSφ_le t)).trans_eq (by
          rw [harg, Real.exp_nat_mul, Real.exp_log hξ.1])
      calc c₀ * diam (wordMap Φ (seqRestrict ω.1 (m t)) '' Icc a b)
          ≤ c₀ * (Cd * Real.exp (birkhoffSum σ φ (m t) ω)) :=
            mul_le_mul_of_nonneg_left (hdiam_eq (m t)).2 hc₀.le
        _ ≤ c₀ * (Cd * ξ ^ (m t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hCd_pos.le) hc₀.le
        _ = c₀ * Cd * ξ ^ (m t) := by ring
    have h0 : Tendsto (fun t : ℕ ↦ c₀ * Cd * ξ ^ (m t)) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hξ.1.le hξ.2).comp hm_mono.tendsto_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun t ↦ (hd_pos t).le) hpow_le
  let t_of_r : ℝ → ℕ := fun r ↦ if hr : ∃ t : ℕ, d_seq t < r then Nat.find hr - 1 else 0
  have ht_atTop : Tendsto t_of_r (𝓝[>] 0) atTop := by
    rw [Filter.tendsto_atTop]; intro N
    have hIoo : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (d_seq (N + 1)) := Ioo_mem_nhdsGT (hd_pos (N + 1))
    filter_upwards [hIoo] with r hr
    have hex : ∃ t : ℕ, d_seq t < r := (hd_tend.eventually (gt_mem_nhds hr.1)).exists
    have hfind_gt : N + 1 < Nat.find hex := by
      by_contra hle; push Not at hle
      have := Nat.find_spec hex; linarith [hd_anti hle, hr.2]
    change N ≤ t_of_r r; dsimp only [t_of_r]; rw [dite_eq_left hex]; omega
  have hball_sand : ∀ᶠ r : ℝ in 𝓝[>] 0, d_seq (t_of_r r + 1) < r ∧ r ≤ d_seq (t_of_r r) := by
    have hIoo : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (d_seq 0) := Ioo_mem_nhdsGT (hd_pos 0)
    filter_upwards [hIoo] with r hr
    have hex : ∃ t : ℕ, d_seq t < r := (hd_tend.eventually (gt_mem_nhds hr.1)).exists
    have hfind_pos : 1 ≤ Nat.find hex := by
      by_contra h0; have hz : Nat.find hex = 0 := by omega
      have := Nat.find_spec hex; rw [hz] at this; linarith [hr.2]
    have hsub1 : t_of_r r + 1 = Nat.find hex := by
      dsimp only [t_of_r]; rw [dite_eq_left hex]; omega
    rw [hsub1]; exact ⟨Nat.find_spec hex, not_lt.mp (Nat.find_min hex (by omega))⟩
  have hlogr_div : Tendsto
      (fun r : ℝ ↦ Real.log r / birkhoffSum σ φ (m (t_of_r r)) ω) (𝓝[>] 0) (𝓝 1) := by
    have hlo_t : Tendsto (fun t : ℕ ↦
        Real.log c₀ / birkhoffSum σ φ (m t) ω +
          Real.log (diam (wordMap Φ (seqRestrict ω.1 (m (t + 1))) '' Icc a b)) /
            birkhoffSum σ φ (m t) ω) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds.div_atBot hS_atBot).add (hlog_diam_div 1))
    have hhi_t : Tendsto (fun t : ℕ ↦
        Real.log c₀ / birkhoffSum σ φ (m t) ω +
          Real.log (diam (wordMap Φ (seqRestrict ω.1 (m t)) '' Icc a b)) /
            birkhoffSum σ φ (m t) ω) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds.div_atBot hS_atBot).add (by simpa using hlog_diam_div 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hhi_t.comp ht_atTop) (hlo_t.comp ht_atTop) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hball_sand, ht_atTop.eventually_ge_atTop 1] with
        r (hr : 0 < r) ⟨_, hle⟩ ht1
      have hlog := Real.log_le_log hr hle
      dsimp [d_seq] at hlog
      have hdiam_pos : 0 < diam (wordMap Φ (seqRestrict ω.1 (m (t_of_r r))) '' Icc a b) :=
        (mul_pos (inv_pos.mpr hCd_pos) (Real.exp_pos _)).trans_le (hdiam_eq (m (t_of_r r))).1
      rw [Real.log_mul hc₀.ne' hdiam_pos.ne'] at hlog
      dsimp only [Function.comp_apply]; rw [← add_div]
      exact div_le_div_of_nonpos_right' hlog (hSφ_neg (t_of_r r) ht1).le
    · filter_upwards [hball_sand, ht_atTop.eventually_ge_atTop 1] with r ⟨hlt, _⟩ ht1
      have hlog := Real.log_le_log (hd_pos (t_of_r r + 1)) hlt.le
      dsimp [d_seq] at hlog
      have hdiam_pos : 0 < diam (wordMap Φ (seqRestrict ω.1 (m (t_of_r r + 1))) '' Icc a b) :=
        (mul_pos (inv_pos.mpr hCd_pos) (Real.exp_pos _)).trans_le (hdiam_eq (m (t_of_r r + 1))).1
      rw [Real.log_mul hc₀.ne' hdiam_pos.ne'] at hlog
      dsimp only [Function.comp_apply]; rw [← add_div]
      exact div_le_div_of_nonpos_right' hlog (hSφ_neg (t_of_r r) ht1).le
  exact ⟨t_of_r, ht_atTop, hball_sand, hlogr_div, hSφ_neg, hS_atBot, hSφ_shift_rat⟩

/-- Pointwise dimension evaluator from an interior-word visit sequence `m : ℕ → ℕ` satisfying
`m (t + 1) / m t → 1` and Birkhoff ratio convergence `S_{m t} ψ_any / S_{m t} φ → γ`. -/
theorem lowerPointwiseDim_map_codingMap_eq_of_hitSeq {ι : Type*} [Finite ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) {ψ_any : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ_any : ℝ}
    {μ_any : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ_any : IsOneSidedGibbsMeasure (FullRel ι) ψ_any 0 μ_any)
    (hψ_any : IsOneSidedHolder ρ_any ψ_any) (hρ_any : ρ_any ∈ Ioo (0 : ℝ) 1)
    {w₀ : Word ι} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hball_in : ∀ (ω : OneSidedMarkovSpace (FullRel ι)) (m : ℕ),
      (oneSidedMarkovShift (FullRel ι))^[m] ω ∈ oneSidedCylinder (FullRel ι) (wordToFin w₀) →
      ball (h.codingMap ω.1) (c₀ * diam (wordMap Φ (seqRestrict ω.1 m) '' Icc a b)) ⊆
        wordMap Φ (seqRestrict ω.1 m) '' Ioo a b)
    {ω : OneSidedMarkovSpace (FullRel ι)} {m : ℕ → ℕ} (hm_mono : StrictMono m)
    (hm_hit : ∀ t : ℕ, (oneSidedMarkovShift (FullRel ι))^[m t] ω ∈
      oneSidedCylinder (FullRel ι) (wordToFin w₀))
    (hm_rat : Tendsto (fun t : ℕ ↦ (m (t + 1) : ℝ) / (m t : ℝ)) atTop (𝓝 1))
    {γ : ℝ}
    (hγ_tend : Tendsto (fun t : ℕ ↦
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ_any (m t) ω /
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h) (m t) ω)
      atTop (𝓝 γ)) :
    Tendsto (fun r : ℝ ↦ pointwiseDimRatio
      (μ_any.map (fun y : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap y.1))
      (h.codingMap ω.1) r) (𝓝[>] 0) (𝓝 (ENNReal.ofReal γ)) ∧
      lowerPointwiseDim
        (μ_any.map (fun y : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap y.1))
        (h.codingMap ω.1) = ENNReal.ofReal γ := by
  classical
  let σ := oneSidedMarkovShift (FullRel ι)
  let φ := oneDimGeometricPotential h
  let π : OneSidedMarkovSpace (FullRel ι) → ℝ := fun y ↦ h.codingMap y.1
  let ν := μ_any.map π
  let x := π ω
  have hprob : IsProbabilityMeasure μ_any := hμ_any.1
  have hprob_ν : IsProbabilityMeasure ν := isProbabilityMeasure_map_codingMap h
  have hno : NullSingletonClass ν := noAtoms_map_codingMap h hμ_any hψ_any hρ_any
  obtain ⟨c₁, hc₁, c₂, hc₂, hb⟩ := hμ_any.exists_pos_mul_bounds
  obtain ⟨J₀, _, hshrink⟩ := exists_seq_blocks_shrink_factor h hc₀
  obtain ⟨t_of_r, ht_atTop, hball_sand, hlogr_div, hSφ_neg, hS_atBot, hSφ_shift_rat⟩ :=
    exists_hitSeq_timeScale h hc₀ ω hm_mono hm_rat
  let d_seq : ℕ → ℝ := fun t ↦ c₀ * diam (wordMap Φ (seqRestrict ω.1 (m t)) '' Icc a b)
  have hm_add_ge : ∀ t k : ℕ, m t + k ≤ m (t + k) := fun t k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hm_mono (Nat.lt_succ_self (t + k))
      rw [Nat.succ_eq_add_one] at h1
      rw [show t + (k + 1) = t + k + 1 by omega]
      omega
  have hlogν_div : Tendsto
      (fun r : ℝ ↦ Real.log (ν.real (ball x r)) / birkhoffSum σ φ (m (t_of_r r)) ω)
      (𝓝[>] 0) (𝓝 γ) := by
    have hlogμ_div : ∀ k : ℕ, Tendsto (fun t : ℕ ↦
        Real.log (μ_any.real (oneSidedCylinder (FullRel ι)
          (wordToFin (seqRestrict ω.1 (m (t + k)))))) / birkhoffSum σ φ (m t) ω)
        atTop (𝓝 γ) := fun k ↦ by
      have hψ_shift : Tendsto (fun t : ℕ ↦
          birkhoffSum σ ψ_any (m (t + k)) ω / birkhoffSum σ φ (m t) ω) atTop (𝓝 γ) := by
        have heq : (fun t : ℕ ↦
            birkhoffSum σ ψ_any (m (t + k)) ω / birkhoffSum σ φ (m t) ω) =ᶠ[atTop]
            fun t ↦ (birkhoffSum σ ψ_any (m (t + k)) ω / birkhoffSum σ φ (m (t + k)) ω) *
              (birkhoffSum σ φ (m (t + k)) ω / birkhoffSum σ φ (m t) ω) :=
          eventually_atTop.mpr ⟨1, fun t ht ↦ by
            have hSn := (hSφ_neg (t + k) (by omega)).ne
            dsimp only; rw [div_mul_div_cancel₀ hSn]⟩
        refine Tendsto.congr' heq.symm ?_
        simpa using (hγ_tend.comp (tendsto_add_atTop_nat k)).mul (hSφ_shift_rat k)
      have hlo := (tendsto_const_nhds (x := Real.log c₁).div_atBot hS_atBot).add hψ_shift
      have hhi := (tendsto_const_nhds (x := Real.log c₂).div_atBot hS_atBot).add hψ_shift
      simp only [zero_add] at hlo hhi
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hhi hlo ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with t ht
        have hcyl_eq := oneSidedCylinder_wordToFin_seqRestrict ω (m (t + k))
        have hup := (hb (m (t + k)) ω).2; rw [neg_zero, zero_mul, zero_add] at hup
        rw [← hcyl_eq] at hup
        have hpos : 0 < μ_any.real (oneSidedCylinder (FullRel ι)
            (wordToFin (seqRestrict ω.1 (m (t + k))))) := by
          rw [hcyl_eq]; exact hμ_any.cylinder_measureReal_pos ω (m (t + k))
        have hlog := Real.log_le_log hpos hup
        rw [Real.log_mul hc₂.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
        rw [← add_div]; exact div_le_div_of_nonpos_right' hlog (hSφ_neg t ht).le
      · filter_upwards [eventually_ge_atTop 1] with t ht
        have hcyl_eq := oneSidedCylinder_wordToFin_seqRestrict ω (m (t + k))
        have hlo_b := (hb (m (t + k)) ω).1; rw [neg_zero, zero_mul, zero_add] at hlo_b
        rw [← hcyl_eq] at hlo_b
        have hlog := Real.log_le_log (mul_pos hc₁ (Real.exp_pos _)) hlo_b
        rw [Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
        rw [← add_div]; exact div_le_div_of_nonpos_right' hlog (hSφ_neg t ht).le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((hlogμ_div 0).comp ht_atTop) ((hlogμ_div (1 + J₀)).comp ht_atTop) ?_ ?_
    · filter_upwards [hball_sand, ht_atTop.eventually_ge_atTop 1] with r ⟨hlt, hle⟩ ht1
      have hsub1 : ball x r ⊆
          ball x (c₀ * diam (wordMap Φ (seqRestrict ω.1 (m (t_of_r r))) '' Icc a b)) :=
        Metric.ball_subset_ball hle
      have hsub2 := hsub1.trans (hball_in ω (m (t_of_r r)) (hm_hit (t_of_r r)))
      rw [h.wordMap_image_Ioo_eq_Ioo _] at hsub2
      have hmeas_eq := (map_codingMap_wordMap_intervals h hno (seqRestrict ω.1 (m (t_of_r r)))).1
      have hν_le : ν.real (ball x r) ≤
          μ_any.real (oneSidedCylinder (FullRel ι)
            (wordToFin (seqRestrict ω.1 (m (t_of_r r))))) := by
        rw [Measure.real_def, Measure.real_def, ← hmeas_eq]
        exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub2)
      have hshr := hshrink ω (m (t_of_r r + 1)) (m (t_of_r r + (1 + J₀))) (by
        rw [← add_assoc]; exact hm_add_ge (t_of_r r + 1) J₀)
      have hd_lt : diam (wordMap Φ (seqRestrict ω.1 (m (t_of_r r + (1 + J₀)))) '' Icc a b) < r :=
        hshr.trans hlt
      have hsub_in : wordMap Φ (seqRestrict ω.1 (m (t_of_r r + (1 + J₀)))) '' Icc a b ⊆ ball x r :=
        fun z hz ↦ by
          rw [mem_ball]
          have hmem := h.codingMap_mem_wordMap_image ω.1 (m (t_of_r r + (1 + J₀)))
          exact (dist_le_diam_of_mem (h.isCompact_wordMap_image_X _).isBounded hz hmem).trans_lt
            hd_lt
      have hmeas_lo := (map_codingMap_wordMap_intervals h hno
        (seqRestrict ω.1 (m (t_of_r r + (1 + J₀))))).2.2.1
      have hμ_lo_pos : 0 < μ_any.real (oneSidedCylinder (FullRel ι)
          (wordToFin (seqRestrict ω.1 (m (t_of_r r + (1 + J₀)))))) := by
        rw [oneSidedCylinder_wordToFin_seqRestrict]
        exact hμ_any.cylinder_measureReal_pos ω _
      have hν_pos : 0 < ν.real (ball x r) := by
        refine hμ_lo_pos.trans_le ?_
        rw [Measure.real_def, Measure.real_def, ← hmeas_lo, ← h.wordMap_image_Icc_eq_Icc _]
        exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub_in)
      have hlog := Real.log_le_log hν_pos hν_le
      dsimp only [Function.comp_apply, add_zero]
      exact div_le_div_of_nonpos_right' hlog (hSφ_neg (t_of_r r) ht1).le
    · filter_upwards [hball_sand, ht_atTop.eventually_ge_atTop 1] with r ⟨hlt, _⟩ ht1
      have hshr := hshrink ω (m (t_of_r r + 1)) (m (t_of_r r + (1 + J₀))) (by
        rw [← add_assoc]; exact hm_add_ge (t_of_r r + 1) J₀)
      have hd_lt : diam (wordMap Φ (seqRestrict ω.1 (m (t_of_r r + (1 + J₀)))) '' Icc a b) < r :=
        hshr.trans hlt
      have hsub_in : wordMap Φ (seqRestrict ω.1 (m (t_of_r r + (1 + J₀)))) '' Icc a b ⊆ ball x r :=
        fun z hz ↦ by
          rw [mem_ball]
          have hmem := h.codingMap_mem_wordMap_image ω.1 (m (t_of_r r + (1 + J₀)))
          exact (dist_le_diam_of_mem (h.isCompact_wordMap_image_X _).isBounded hz hmem).trans_lt
            hd_lt
      have hmeas_lo := (map_codingMap_wordMap_intervals h hno
        (seqRestrict ω.1 (m (t_of_r r + (1 + J₀))))).2.2.1
      have hμ_lo_pos : 0 < μ_any.real (oneSidedCylinder (FullRel ι)
          (wordToFin (seqRestrict ω.1 (m (t_of_r r + (1 + J₀)))))) := by
        rw [oneSidedCylinder_wordToFin_seqRestrict]
        exact hμ_any.cylinder_measureReal_pos ω _
      have hν_ge : μ_any.real (oneSidedCylinder (FullRel ι)
          (wordToFin (seqRestrict ω.1 (m (t_of_r r + (1 + J₀)))))) ≤ ν.real (ball x r) := by
        rw [Measure.real_def, Measure.real_def, ← hmeas_lo, ← h.wordMap_image_Icc_eq_Icc _]
        exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub_in)
      have hlog := Real.log_le_log hμ_lo_pos hν_ge
      dsimp only [Function.comp_apply]
      exact div_le_div_of_nonpos_right' hlog (hSφ_neg (t_of_r r) ht1).le
  have hlog_div : Tendsto
      (fun r : ℝ ↦ Real.log (ν.real (ball x r)) / Real.log r) (𝓝[>] 0) (𝓝 γ) := by
    have hIoo : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
    have heq : (fun r : ℝ ↦ Real.log (ν.real (ball x r)) / Real.log r) =ᶠ[𝓝[>] 0]
        fun r ↦ (Real.log (ν.real (ball x r)) / birkhoffSum σ φ (m (t_of_r r)) ω) /
          (Real.log r / birkhoffSum σ φ (m (t_of_r r)) ω) := by
      filter_upwards [hIoo, ht_atTop.eventually_ge_atTop 1] with r _ ht1
      have hSn : birkhoffSum σ φ (m (t_of_r r)) ω ≠ 0 := (hSφ_neg (t_of_r r) ht1).ne
      field_simp [hSn]
    have hdiv := hlogν_div.div hlogr_div one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr' heq.symm
  have hpt_ratio : Tendsto (fun r : ℝ ↦ pointwiseDimRatio ν x r) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal γ)) := by
    have hball_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, ν (ball x r) ≠ 0 ∧ ν (ball x r) ≠ ⊤ := by
      filter_upwards [hball_sand] with r ⟨hlt, _⟩
      have hshr := hshrink ω (m (t_of_r r + 1)) (m (t_of_r r + (1 + J₀))) (by
        rw [← add_assoc]; exact hm_add_ge (t_of_r r + 1) J₀)
      have hd_lt : diam (wordMap Φ (seqRestrict ω.1 (m (t_of_r r + (1 + J₀)))) '' Icc a b) < r :=
        hshr.trans hlt
      have hsub_in : wordMap Φ (seqRestrict ω.1 (m (t_of_r r + (1 + J₀)))) '' Icc a b ⊆ ball x r :=
        fun z hz ↦ by
          rw [mem_ball]
          have hmem := h.codingMap_mem_wordMap_image ω.1 (m (t_of_r r + (1 + J₀)))
          exact (dist_le_diam_of_mem (h.isCompact_wordMap_image_X _).isBounded hz hmem).trans_lt
            hd_lt
      have hmeas_lo := (map_codingMap_wordMap_intervals h hno
        (seqRestrict ω.1 (m (t_of_r r + (1 + J₀))))).2.2.1
      have hμ_pos : 0 < μ_any (oneSidedCylinder (FullRel ι)
          (wordToFin (seqRestrict ω.1 (m (t_of_r r + (1 + J₀)))))) := by
        rw [oneSidedCylinder_wordToFin_seqRestrict]
        exact (ENNReal.toReal_pos_iff.mp (hμ_any.cylinder_measureReal_pos ω _)).1
      have hν_ne0 : ν (ball x r) ≠ 0 := by
        have hlt0 : 0 < ν (ball x r) := hμ_pos.trans_le (by
          rw [← hmeas_lo, ← h.wordMap_image_Icc_eq_Icc _]; exact measure_mono hsub_in)
        exact hlt0.ne'
      exact ⟨hν_ne0, measure_ne_top ν _⟩
    have hcont : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (Real.log (ν.real (ball x r)) / Real.log r))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal γ)) :=
      (ENNReal.continuous_ofReal.tendsto γ).comp hlog_div
    refine hcont.congr' (hball_pos.mono fun r hr ↦ ?_)
    exact (pointwiseDimRatio_of_ne_zero_of_ne_top hr.1 hr.2).symm
  exact ⟨hpt_ratio, by rw [lowerPointwiseDim_def, hpt_ratio.liminf_eq]⟩

/-- Lower pointwise dimension bound from a sequence of scales
`c₀ * diam (wordMap Φ (seqRestrict ω.1 (m t)) '' Icc a b)` with `m (t + 1) / m t → 1` and
ball upper bounds `ν (ball x (d t)) ≤ ENNReal.ofReal (p t)`. -/
theorem le_lowerPointwiseDim_of_ball_hitSeq {ι : Type*} [Finite ι] {Φ : ι → ℝ → ℝ}
    {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {ω : OneSidedMarkovSpace (FullRel ι)} {m : ℕ → ℕ}
    (hm_mono : StrictMono m)
    (hm_rat : Tendsto (fun t : ℕ ↦ (m (t + 1) : ℝ) / (m t : ℝ)) atTop (𝓝 1))
    {ν : Measure ℝ} [IsFiniteMeasure ν] {p : ℕ → ℝ} (hp_pos : ∀ t : ℕ, 0 < p t)
    (hν_le : ∀ t : ℕ, ν (ball (h.codingMap ω.1)
      (c₀ * diam (wordMap Φ (seqRestrict ω.1 (m t)) '' Icc a b))) ≤ ENNReal.ofReal (p t))
    {γ : ℝ} (hγ_tend : Tendsto (fun t : ℕ ↦ Real.log (p t) /
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h) (m t) ω)
      atTop (𝓝 γ)) :
    ENNReal.ofReal γ ≤ lowerPointwiseDim ν (h.codingMap ω.1) := by
  let σ := oneSidedMarkovShift (FullRel ι)
  let φ := oneDimGeometricPotential h
  let x := h.codingMap ω.1
  obtain ⟨t_of_r, ht_atTop, hball_sand, hlogr_div, hSφ_neg, _, _⟩ :=
    exists_hitSeq_timeScale h hc₀ ω hm_mono hm_rat
  have hlogp_div : Tendsto (fun r : ℝ ↦ Real.log (p (t_of_r r)) / Real.log r)
      (𝓝[>] 0) (𝓝 γ) := by
    have hIoo : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
    have heq : (fun r : ℝ ↦ Real.log (p (t_of_r r)) / Real.log r) =ᶠ[𝓝[>] 0]
        fun r ↦ (Real.log (p (t_of_r r)) / birkhoffSum σ φ (m (t_of_r r)) ω) /
          (Real.log r / birkhoffSum σ φ (m (t_of_r r)) ω) := by
      filter_upwards [hIoo, ht_atTop.eventually_ge_atTop 1] with r _ ht1
      have hSn : birkhoffSum σ φ (m (t_of_r r)) ω ≠ 0 := (hSφ_neg (t_of_r r) ht1).ne
      field_simp [hSn]
    have hdiv := (hγ_tend.comp ht_atTop).div hlogr_div one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr' heq.symm
  rw [ofReal_le_lowerPointwiseDim_iff ⟨1, one_pos, measure_lt_top ν _⟩ γ]
  intro t hlt
  have hIoo : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  filter_upwards [hIoo, hball_sand, hlogp_div.eventually (lt_mem_nhds hlt)] with
    r hr ⟨_, hr_le⟩ hgt
  have hlog_neg : Real.log r < 0 := Real.log_neg hr.1 hr.2
  have hlog_le : Real.log (p (t_of_r r)) ≤ Real.log (r ^ t) := by
    have hmul := mul_le_mul_of_nonpos_right hgt.le hlog_neg.le
    rw [div_mul_cancel₀ _ hlog_neg.ne] at hmul
    rwa [Real.log_rpow hr.1]
  have hp_le : p (t_of_r r) ≤ r ^ t :=
    (Real.log_le_log_iff (hp_pos _) (Real.rpow_pos_of_pos hr.1 _)).mp hlog_le
  exact (measure_mono (Metric.ball_subset_ball hr_le)).trans
    ((hν_le (t_of_r r)).trans (ENNReal.ofReal_le_ofReal hp_le))

private lemma exists_strictMono_hitSeq_of_tendsto_birkhoffAverage {X : Type*} (T : X → X)
    (S : Set X) (x : X) {p : ℝ} (hp : 0 < p)
    (ht : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (S.indicator (1 : X → ℝ)) n x) atTop (𝓝 p)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ t : ℕ, T^[m t] x ∈ S) ∧
      Tendsto (fun t : ℕ ↦ (m (t + 1) : ℝ) / (m t : ℝ)) atTop (𝓝 1) := by
  classical
  have hinf : ∀ N : ℕ, ∃ k ≥ N, T^[k] x ∈ S := fun N ↦ by
    by_contra hno; push Not at hno
    have hconst : ∀ n ≥ N, birkhoffSum T (S.indicator (1 : X → ℝ)) n x ≤ (N : ℝ) := fun n hn ↦ by
      have hn_eq : n = N + (n - N) := by omega
      conv_lhs => rw [hn_eq]
      rw [birkhoffSum_add_right_apply]
      have htail : birkhoffSum T (S.indicator (1 : X → ℝ)) (n - N) (T^[N] x) = 0 := by
        rw [birkhoffSum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [← Function.iterate_add_apply, indicator_of_notMem (hno _ (by omega))]
      have hhead : birkhoffSum T (S.indicator (1 : X → ℝ)) N x ≤ (N : ℝ) := by
        rw [birkhoffSum]
        refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one])
        by_cases hk : T^[k] x ∈ S <;> simp [hk]
      rw [htail, add_zero]
      exact hhead
    have havg : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (S.indicator (1 : X → ℝ)) n x)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (N : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (eventually_atTop.mpr ⟨1, fun _ _ ↦ by
          simp only [birkhoffAverage, smul_eq_mul]
          refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _)) ?_
          rw [birkhoffSum]
          exact Finset.sum_nonneg fun k _ ↦ by by_cases hk : T^[k] x ∈ S <;> simp [hk]⟩)
        (eventually_atTop.mpr ⟨max N 1, fun n hn ↦ by
          simp only [birkhoffAverage, smul_eq_mul]; rw [inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (hconst n (le_max_left N 1 |>.trans hn))
            (Nat.cast_nonneg _)⟩)
    linarith [tendsto_nhds_unique ht havg]
  let m : ℕ → ℕ := Nat.rec (Nat.find (hinf 0)) fun _ prev ↦ Nat.find (hinf (prev + 1))
  have hm_spec : ∀ t : ℕ, T^[m t] x ∈ S ∧ ∀ j : ℕ, m t < j → j < m (t + 1) → T^[j] x ∉ S := by
    intro t; constructor
    · cases t with
      | zero => exact (Nat.find_spec (hinf 0)).2
      | succ t => exact (Nat.find_spec (hinf (m t + 1))).2
    · intro j hj1 hj2
      have hmin := Nat.find_min (hinf (m t + 1)) hj2
      push Not at hmin; exact hmin (by omega)
  have hm_mono : StrictMono m := strictMono_nat_of_lt_succ fun t ↦
    (Nat.find_spec (hinf (m t + 1))).1
  have hsum_step : ∀ t : ℕ,
      birkhoffSum T (S.indicator (1 : X → ℝ)) (m (t + 1)) x =
        birkhoffSum T (S.indicator (1 : X → ℝ)) (m t) x + 1 := by
    intro t
    have hlt : m t < m (t + 1) := hm_mono (Nat.lt_succ_self t)
    have hsplit : m (t + 1) = m t + 1 + (m (t + 1) - (m t + 1)) := by omega
    conv_lhs => rw [hsplit]
    rw [birkhoffSum_add_right_apply, birkhoffSum_add_right_apply, birkhoffSum_one,
      indicator_of_mem (hm_spec t).1, Pi.one_apply]
    have htail : birkhoffSum T (S.indicator (1 : X → ℝ)) (m (t + 1) - (m t + 1))
        (T^[m t + 1] x) = 0 := by
      rw [birkhoffSum]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [← Function.iterate_add_apply, indicator_of_notMem ((hm_spec t).2 _ (by omega) (by omega))]
    rw [htail, add_zero]
  have hrat : Tendsto (fun t : ℕ ↦ (Nat.cast (m (t + 1)) : ℝ) / (Nat.cast (m t) : ℝ))
      atTop (𝓝 1) := by
    have hmt_atTop : Tendsto m atTop atTop := hm_mono.tendsto_atTop
    have hA1 : Tendsto (fun t : ℕ ↦ birkhoffAverage ℝ T (S.indicator (1 : X → ℝ)) (m t) x)
        atTop (𝓝 p) := ht.comp hmt_atTop
    have hA2 : Tendsto (fun t : ℕ ↦ birkhoffAverage ℝ T (S.indicator (1 : X → ℝ)) (m (t + 1)) x)
        atTop (𝓝 p) := ht.comp (hmt_atTop.comp (tendsto_add_atTop_nat 1))
    have hinv : Tendsto (fun t : ℕ ↦ (Nat.cast (m t) : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hmt_atTop
    have hquot : Tendsto (fun t : ℕ ↦
        (birkhoffAverage ℝ T (S.indicator (1 : X → ℝ)) (m t) x + (Nat.cast (m t) : ℝ)⁻¹) /
          birkhoffAverage ℝ T (S.indicator (1 : X → ℝ)) (m (t + 1)) x) atTop (𝓝 ((p + 0) / p)) :=
      (hA1.add hinv).div hA2 hp.ne'
    rw [add_zero, div_self hp.ne'] at hquot
    refine hquot.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    have hmt_pos : (0 : ℝ) < (Nat.cast (m t) : ℝ) := Nat.cast_pos.mpr (ht.trans (hm_mono.id_le t))
    have hmt1_pos : (0 : ℝ) < (Nat.cast (m (t + 1)) : ℝ) :=
      Nat.cast_pos.mpr ((ht.trans (hm_mono.id_le t)).trans (hm_mono (Nat.lt_succ_self t)).le)
    have hsum_pos : 0 < birkhoffSum T (S.indicator (1 : X → ℝ)) (m t) x + 1 :=
      add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun k _ ↦ by by_cases hk : T^[k] x ∈ S <;> simp [hk]) one_pos
    simp only [birkhoffAverage, smul_eq_mul]
    rw [hsum_step t]
    field_simp [hmt_pos.ne', hmt1_pos.ne', hsum_pos.ne']
  exact ⟨m, hm_mono, fun t ↦ (hm_spec t).1, hrat⟩

/-- **Interior multifractal lower bound**: for
`α ∈ (birkhoffRatioLower φ ψ, birkhoffRatioUpper φ ψ)`,
`ENNReal.ofReal (sftBetaStar (FullRel ι) φ ψ α) ≤ dimH (lowerPointwiseDimLevelSet ν α)`. -/
theorem le_dimH_lowerPointwiseDimLevelSet_map_codingMap_of_mem_Ioo {ι : Type*} [Fintype ι]
    [Nontrivial ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) (hψ : IsOneSidedHolder ρ ψ)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {α : ℝ}
    (hα : α ∈ Ioo (birkhoffRatioLower (oneDimGeometricPotential h) ψ)
      (birkhoffRatioUpper (oneDimGeometricPotential h) ψ)) :
    ENNReal.ofReal (sftBetaStar (FullRel ι) (oneDimGeometricPotential h) ψ α) ≤
      dimH (lowerPointwiseDimLevelSet
        (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) α) := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let φ := oneDimGeometricPotential h
  let σ := oneSidedMarkovShift (FullRel ι)
  let π : OneSidedMarkovSpace (FullRel ι) → ℝ := fun ω ↦ h.codingMap ω.1
  let ν := μ.map π
  have hα_pos : 0 < α := (birkhoffRatioLower_pos_of_gibbs h hμ hψ hρ).trans hα.1
  have hs_nn : 0 ≤ sftBetaStar (FullRel ι) φ ψ α :=
    sftBetaStar_nonneg_of_mem_Icc h hψ hρ (Ioo_subset_Icc_self hα)
  obtain ⟨ρφ, hρφ, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  obtain ⟨_, _, hφ_neg⟩ := oneDimGeometricPotential_neg h
  let ρm := max ρφ ρ
  have hρm0 : 0 < ρm := lt_of_lt_of_le hρφ.1 (le_max_left _ _)
  have hρm1 : ρm < 1 := max_lt hρφ.2 hρ.2
  have hφm : IsOneSidedHolder ρm φ := hφ_hol.mono (le_max_left _ _)
  have hψm : IsOneSidedHolder ρm ψ := hψ.mono (le_max_right _ _)
  have hprim : (Matrix.transitionMatrix ℝ (FullRel ι)).IsPrimitive :=
    isPrimitive_transitionMatrix_fullRel
  have hinf_eq := invRatioInf_fullRel_eq_birkhoffRatioLower hρm0 hρm1 hφm hψm
    fun y ↦ (hφ_neg y).2
  have hsup_eq := invRatioSup_fullRel_eq_birkhoffRatioUpper hρm0 hρm1 hφm hψm
    fun y ↦ (hφ_neg y).2
  obtain ⟨q, hq_deriv, hstar_eq⟩ := exists_neg_deriv_sftSlopeBeta_eq_and_sftBetaStar_eq
    hprim hρm0 hρm1 hφm hψm (fun y ↦ (hφ_neg y).2) ⟨hinf_eq.symm ▸ hα.1, hsup_eq.symm ▸ hα.2⟩
  obtain ⟨ρm', μ_q, hρm', hφm', hψm', hηm', hprob_q, hmp_q, herg_q, hgibbs_q, hderiv_q, hIφ_neg⟩ :=
    exists_gibbsMeasure_slopeBeta h hψ hρ q
  have hratio_α : (∫ y, ψ y ∂μ_q) / (∫ y, φ y ∂μ_q) = α := by
    have h1 : (-∫ y, ψ y ∂μ_q) / (∫ y, φ y ∂μ_q) = deriv (sftSlopeBeta (FullRel ι) φ ψ) q :=
      hderiv_q.symm
    rw [neg_div] at h1
    linarith [h1, hq_deriv]
  have hratio_η : (∫ y, (sftSlopeBeta (FullRel ι) φ ψ q • φ + q • ψ) y ∂μ_q) /
      (∫ y, φ y ∂μ_q) = sftBetaStar (FullRel ι) φ ψ α := by
    have hlin : ∫ y, (sftSlopeBeta (FullRel ι) φ ψ q • φ + q • ψ) y ∂μ_q =
        sftSlopeBeta (FullRel ι) φ ψ q * ∫ y, φ y ∂μ_q + q * ∫ y, ψ y ∂μ_q := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add ((hφm'.integrable hρm'.2 μ_q).const_mul _)
        ((hψm'.integrable hρm'.2 μ_q).const_mul _), integral_const_mul, integral_const_mul]
    rw [hlin, add_div, mul_div_cancel_right₀ _ hIφ_neg.ne, mul_div_assoc, hratio_α, mul_comm q α,
      ← hstar_eq]
  obtain ⟨c₀, hc₀, w₀, hw₀_len, hball_raw⟩ := h.exists_ball_subset_wordMap_Ioo_of_shift_mem
  have hball_in : ∀ (ω : OneSidedMarkovSpace (FullRel ι)) (m : ℕ),
      σ^[m] ω ∈ oneSidedCylinder (FullRel ι) (wordToFin w₀) →
      ball (h.codingMap ω.1) (c₀ * diam (wordMap Φ (seqRestrict ω.1 m) '' Icc a b)) ⊆
        wordMap Φ (seqRestrict ω.1 m) '' Ioo a b := fun ω m hω ↦ by
    rw [seqRestrict_eq_list_ofFn']; exact hball_raw m ω hω
  let cyl0 : Set (OneSidedMarkovSpace (FullRel ι)) :=
    oneSidedCylinder (FullRel ι) (wordToFin w₀)
  have hcyl0_m : MeasurableSet cyl0 := measurableSet_oneSidedCylinder _ _
  have hcyl0_pos : 0 < μ_q.real cyl0 := by
    let ω₀ := periodicOneSidedSeq (by omega : 0 < w₀.length)
    have hcyl_eq : cyl0 = oneSidedCylinder (FullRel ι) (fun j : Fin w₀.length ↦ ω₀.1 j.1) := by
      ext y; simp only [cyl0, mem_oneSidedCylinder_iff]
      exact forall_congr' fun j ↦ by
        rw [periodicOneSidedSeq_mem_oneSidedCylinder (by omega : 0 < w₀.length) j]
    rw [hcyl_eq]
    exact hgibbs_q.cylinder_measureReal_pos ω₀ w₀.length
  have hae_φ := herg_q.ae_tendsto_birkhoffAverage_integral (hφm'.integrable hρm'.2 μ_q)
  have hae_ψ := herg_q.ae_tendsto_birkhoffAverage_integral (hψm'.integrable hρm'.2 μ_q)
  have hae_c := herg_q.ae_tendsto_birkhoffAverage_indicator_prob hcyl0_m
  let oneFun : OneSidedMarkovSpace (FullRel ι) → ℝ := 1
  let Ω : Set (OneSidedMarkovSpace (FullRel ι)) :=
    {ω | Tendsto (fun n ↦ birkhoffAverage ℝ σ φ n ω) atTop (𝓝 (∫ y, φ y ∂μ_q)) ∧
      Tendsto (fun n ↦ birkhoffAverage ℝ σ ψ n ω) atTop (𝓝 (∫ y, ψ y ∂μ_q)) ∧
      Tendsto (fun n ↦ birkhoffAverage ℝ σ (cyl0.indicator oneFun) n ω)
        atTop (𝓝 (μ_q.real cyl0))}
  have hΩ_ae : ∀ᵐ ω ∂μ_q, ω ∈ Ω := hae_φ.and (hae_ψ.and hae_c)
  have hΩ_meas : μ_q Ω = 1 := by
    have hc : μ_q Ωᶜ = 0 := ae_iff.mp hΩ_ae
    refine le_antisymm ((measure_mono (subset_univ Ω)).trans_eq measure_univ) ?_
    calc (1 : ℝ≥0∞) = μ_q Set.univ := measure_univ.symm
      _ = μ_q (Ω ∪ Ωᶜ) := by rw [union_compl_self]
      _ ≤ μ_q Ω + μ_q Ωᶜ := measure_union_le Ω Ωᶜ
      _ = μ_q Ω := by rw [hc, add_zero]
  let ν_q := μ_q.map π
  have hprob_νq : IsProbabilityMeasure ν_q := isProbabilityMeasure_map_codingMap h
  let F : Set ℝ := lowerPointwiseDimLevelSet ν α ∩
    {x : ℝ | ENNReal.ofReal (sftBetaStar (FullRel ι) φ ψ α) ≤ lowerPointwiseDim ν_q x}
  have hF_meas : MeasurableSet F :=
    (measurableSet_lowerPointwiseDimLevelSet ν α).inter
      (measurable_lowerPointwiseDim ν_q measurableSet_Ici)
  have hE_sub : π '' Ω ⊆ F := by
    rintro _ ⟨ω, hω, rfl⟩
    obtain ⟨ht_φ, ht_ψ, ht_c⟩ := hω
    obtain ⟨m, hm_mono, hm_hit, hm_rat⟩ :=
      exists_strictMono_hitSeq_of_tendsto_birkhoffAverage σ cyl0 ω hcyl0_pos ht_c
    have hm_atTop : Tendsto m atTop atTop := hm_mono.tendsto_atTop
    have hγ_tend : Tendsto (fun t : ℕ ↦ birkhoffSum σ ψ (m t) ω / birkhoffSum σ φ (m t) ω)
        atTop (𝓝 α) := by
      have hdiv := (ht_ψ.comp hm_atTop).div (ht_φ.comp hm_atTop) hIφ_neg.ne
      rw [hratio_α] at hdiv
      refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
      have hmt_pos : (0 : ℝ) < m t := Nat.cast_pos.mpr (ht.trans (hm_mono.id_le t))
      dsimp only [Pi.div_apply, Function.comp_apply]
      simp only [birkhoffAverage]
      rw [smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ (inv_ne_zero hmt_pos.ne')]
    have hpt1 := (lowerPointwiseDim_map_codingMap_eq_of_hitSeq h hμ hψ hρ hc₀
      hball_in hm_mono hm_hit hm_rat hγ_tend).2
    let η := sftSlopeBeta (FullRel ι) φ ψ q • φ + q • ψ
    have ht_η : Tendsto (fun n ↦ birkhoffAverage ℝ σ η n ω) atTop (𝓝 (∫ y, η y ∂μ_q)) := by
      have h1 := (ht_φ.const_mul (sftSlopeBeta (FullRel ι) φ ψ q)).add (ht_ψ.const_mul q)
      have hlin : ∫ y, η y ∂μ_q =
          sftSlopeBeta (FullRel ι) φ ψ q * ∫ y, φ y ∂μ_q + q * ∫ y, ψ y ∂μ_q := by
        simp only [η, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [integral_add ((hφm'.integrable hρm'.2 μ_q).const_mul _)
          ((hψm'.integrable hρm'.2 μ_q).const_mul _), integral_const_mul, integral_const_mul]
      rw [hlin]
      refine h1.congr fun n ↦ ?_
      simp only [η, birkhoffAverage, smul_eq_mul, birkhoffSum_smul_add_smul']; ring
    have hγ_tend2 : Tendsto (fun t : ℕ ↦ birkhoffSum σ η (m t) ω / birkhoffSum σ φ (m t) ω)
        atTop (𝓝 (sftBetaStar (FullRel ι) φ ψ α)) := by
      have hdiv := (ht_η.comp hm_atTop).div (ht_φ.comp hm_atTop) hIφ_neg.ne
      rw [hratio_η] at hdiv
      refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
      have hmt_pos : (0 : ℝ) < m t := Nat.cast_pos.mpr (ht.trans (hm_mono.id_le t))
      dsimp only [Pi.div_apply, Function.comp_apply]
      simp only [birkhoffAverage]
      rw [smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ (inv_ne_zero hmt_pos.ne')]
    have hpt2 := (lowerPointwiseDim_map_codingMap_eq_of_hitSeq h hgibbs_q hηm' hρm' hc₀
      hball_in hm_mono hm_hit hm_rat hγ_tend2).2
    exact ⟨(mem_lowerPointwiseDimLevelSet_iff_of_nonneg hα_pos.le).mpr hpt1, hpt2.ge⟩
  have hνq_pos : 0 < ν_q F := by
    have hpre : Ω ⊆ π ⁻¹' F := (subset_preimage_image π Ω).trans (preimage_mono hE_sub)
    have h1 : (1 : ℝ≥0∞) ≤ ν_q F := by
      rw [← hΩ_meas, Measure.map_apply (measurable_codingMap_oneSided h) hF_meas]
      exact measure_mono hpre
    exact zero_lt_one.trans_le h1
  exact (ofReal_le_dimH_of_forall_le_lowerPointwiseDim hνq_pos fun _ hx ↦ hx.2).trans
    (dimH_mono inter_subset_left)

/-- **Degenerate-spectrum multifractal equality**: when
`birkhoffRatioLower φ ψ = birkhoffRatioUpper φ ψ` (`φ := oneDimGeometricPotential h`), for
`α = birkhoffRatioLower φ ψ` we have `ENNReal.ofReal α = dimH h.limitSet`,
`sftBetaStar (FullRel ι) φ ψ α = α`, and
`dimH (lowerPointwiseDimLevelSet ν α) = ENNReal.ofReal (sftBetaStar (FullRel ι) φ ψ α)`. -/
theorem dimH_lowerPointwiseDimLevelSet_map_codingMap_of_birkhoffRatioLower_eq {ι : Type*}
    [Fintype ι] [Nontrivial ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) (hψ : IsOneSidedHolder ρ ψ)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (heq : birkhoffRatioLower (oneDimGeometricPotential h) ψ =
      birkhoffRatioUpper (oneDimGeometricPotential h) ψ) :
    let α := birkhoffRatioLower (oneDimGeometricPotential h) ψ
    ENNReal.ofReal α = dimH h.limitSet ∧
    sftBetaStar (FullRel ι) (oneDimGeometricPotential h) ψ α = α ∧
    dimH (lowerPointwiseDimLevelSet
      (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) α) =
      ENNReal.ofReal (sftBetaStar (FullRel ι) (oneDimGeometricPotential h) ψ α) := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let φ := oneDimGeometricPotential h
  let α := birkhoffRatioLower φ ψ
  let π : OneSidedMarkovSpace (FullRel ι) → ℝ := fun ω ↦ h.codingMap ω.1
  let ν := μ.map π
  have hα_Icc : α ∈ Icc (birkhoffRatioLower φ ψ) (birkhoffRatioUpper φ ψ) := ⟨le_rfl, heq.le⟩
  have hα_pos : 0 < α := birkhoffRatioLower_pos_of_gibbs h hμ hψ hρ
  obtain ⟨ρφ, hρφ, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  obtain ⟨ξ, hξ, hφ_neg⟩ := oneDimGeometricPotential_neg h
  let ρm := max ρφ ρ
  have hρm0 : 0 < ρm := lt_of_lt_of_le hρφ.1 (le_max_left _ _)
  have hρm1 : ρm < 1 := max_lt hρφ.2 hρ.2
  have hφm : IsOneSidedHolder ρm φ := hφ_hol.mono (le_max_left _ _)
  have hψm : IsOneSidedHolder ρm ψ := hψ.mono (le_max_right _ _)
  have hprim : (Matrix.transitionMatrix ℝ (FullRel ι)).IsPrimitive :=
    isPrimitive_transitionMatrix_fullRel
  have hS_eq : closure (periodicBirkhoffRatios φ ψ 1) = {α} := by
    rw [← Icc_birkhoffRatio_eq_closure_periodicBirkhoffRatios hρm0 hρm1 hφm hψm
      (fun y ↦ (hφ_neg y).2) 1, ← heq, Set.Icc_self]
  have hfin : (periodicBirkhoffRatios φ ψ 1).Finite :=
    (Set.finite_singleton α).subset (hS_eq ▸ subset_closure)
  obtain ⟨c, hcoh, _, hc_lo, _⟩ :=
    exists_isFullShiftCohomologous_smul_of_finite_periodicBirkhoffRatios
      hρm0 hρm1 hφm hψm (fun y ↦ (hφ_neg y).2) 1 hfin
  have hc_eq : c = α := hc_lo.symm
  subst hc_eq
  let zeroPot : OneSidedMarkovSpace (FullRel ι) → ℝ := fun _ ↦ 0
  let s₀ := sftSlopeBeta (FullRel ι) φ zeroPot 0
  have hP0 : sftTopologicalPressure (FullRel ι) (s₀ • φ) = 0 := by
    have h0 := sftTopologicalPressure_sftSlopeBeta hprim hρm0 hρm1 hφm
      (isOneSidedHolder_const hρm0 (0 : ℝ)) (fun y ↦ (hφ_neg y).2) 0
    simpa [s₀, zeroPot] using h0
  have hs₀_eq_α : s₀ = α := by
    have hPψ : sftTopologicalPressure (FullRel ι) ψ = 0 := by
      obtain ⟨lamψ, hψ_ef, mψ, νψ, νHatψ, hRGψ⟩ :=
        ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρm0 hρm1 hψm
      have hP_eq := (hRGψ.eq_and_pressure_eq_of_isOneSidedGibbsMeasure hprim hμ).1
      rw [hRGψ.sftTopologicalPressure_eq_log_eigval, ← hP_eq]
    have hPαφ : sftTopologicalPressure (FullRel ι) (α • φ) = 0 := by
      have hcoh' : IsFullShiftCohomologous (α • φ) ψ := hcoh.symm
      rw [sftTopologicalPressure_eq_of_isFullShiftCohomologous_of_isOneSidedHolder hψm hcoh', hPψ]
    exact (eq_sftSlopeBeta_of_sftTopologicalPressure_eq_zero hprim hρm0 hρm1 hφm
      (isOneSidedHolder_const hρm0 (0 : ℝ)) (fun y ↦ (hφ_neg y).2)
      (by simpa [zeroPot] using hPαφ)).symm
  have hβ_eq : ∀ q : ℝ, sftSlopeBeta (FullRel ι) φ ψ q = s₀ - α * q := fun q ↦ by
    have hcoh_q : IsFullShiftCohomologous ((s₀ - α * q) • φ + q • ψ) (s₀ • φ) := by
      rw [isFullShiftCohomologous_iff] at hcoh ⊢
      obtain ⟨u, hb, hu⟩ := hcoh
      refine ⟨fun x ↦ q * u x, ?_, fun x ↦ ?_⟩
      · obtain ⟨B, hB⟩ := hb
        exact ⟨|q| * B, fun x ↦ by
          simpa [abs_mul] using mul_le_mul_of_nonneg_left (hB x) (abs_nonneg q)⟩
      · have hux := hu x
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hux ⊢
        calc (s₀ - α * q) * φ x + q * ψ x - s₀ * φ x
            = q * (ψ x - α * φ x) := by ring
          _ = q * (u x - u (oneSidedMarkovShift (FullRel ι) x)) := by rw [hux]
          _ = q * u x - q * u (oneSidedMarkovShift (FullRel ι) x) := by ring
    have hPq : sftTopologicalPressure (FullRel ι) ((s₀ - α * q) • φ + q • ψ) = 0 :=
      (sftTopologicalPressure_eq_of_isFullShiftCohomologous_of_isOneSidedHolder
        (hφm.smul s₀) hcoh_q).trans hP0
    exact (eq_sftSlopeBeta_of_sftTopologicalPressure_eq_zero hprim hρm0 hρm1 hφm hψm
      (fun y ↦ (hφ_neg y).2) hPq).symm
  have hstar_eq : sftBetaStar (FullRel ι) φ ψ α = α := by
    rw [sftBetaStar_def]
    have hrange : (Set.range fun q : ℝ ↦ sftSlopeBeta (FullRel ι) φ ψ q + α * q) = {α} := by
      ext r; simp only [Set.mem_range, hβ_eq, hs₀_eq_α, Set.mem_singleton_iff]
      exact ⟨fun ⟨q, hq⟩ ↦ by linarith, fun hr ↦ ⟨0, by linarith⟩⟩
    rw [hrange, csInf_singleton]
  obtain ⟨lam, hf, m, μ₀, νHat, hRG⟩ :=
    ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρm0 hρm1 (hφm.smul s₀)
  have hprob_μ₀ : IsProbabilityMeasure μ₀ := hRG.isProbabilityMeasure_nu
  have hlog : Real.log lam = 0 := hRG.sftTopologicalPressure_eq_log_eigval.symm.trans hP0
  have hgibbs₀ : IsOneSidedGibbsMeasure (FullRel ι) (s₀ • φ) 0 μ₀ := by
    simpa [hlog] using hRG.isOneSidedGibbsMeasure_nu hprim
  let ν₀ := μ₀.map π
  have hprob_ν₀ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_map_codingMap h
  have hlim_sub : h.limitSet ⊆ lowerPointwiseDimLevelSet ν α := fun x hx ↦ by
    rw [mem_lowerPointwiseDimLevelSet_iff_of_nonneg hα_pos.le]
    have hup := lowerPointwiseDim_le_birkhoffRatioUpper h hμ hψ hρ hx
    change lowerPointwiseDim ν x ≤ ENNReal.ofReal (birkhoffRatioUpper φ ψ) at hup
    rw [← heq] at hup
    exact le_antisymm hup (birkhoffRatioLower_le_lowerPointwiseDim h hμ hψ hρ x)
  have hs₀_eq_ratio : birkhoffRatioLower φ (s₀ • φ) = s₀ := by
    have hrat : ∀ n : ℕ, 1 ≤ n → ∀ y : OneSidedMarkovSpace (FullRel ι),
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) (s₀ • φ) n y /
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n y = s₀ := fun n hn y ↦ by
      have hneg : birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n y < 0 := by
        rw [birkhoffSum]; exact Finset.sum_neg (fun k _ ↦ (hφ_neg _).2) ⟨0, Finset.mem_range.mpr hn⟩
      simp only [birkhoffSum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_div_cancel_right₀ _ hneg.ne
    rw [birkhoffRatioLower_def]
    have hlim (y : OneSidedMarkovSpace (FullRel ι)) : Filter.liminf (fun n : ℕ ↦
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) (s₀ • φ) n y /
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n y) atTop = s₀ :=
      Tendsto.liminf_eq (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
        (hrat n hn y).symm⟩))
    have hr : (Set.range fun y : OneSidedMarkovSpace (FullRel ι) ↦
        Filter.liminf (fun n : ℕ ↦
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) (s₀ • φ) n y /
            birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n y) atTop) = {s₀} := by
      ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
      refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hr ↦ ⟨constOneSidedFull (Classical.arbitrary ι), ?_⟩⟩
      · rw [← hy, hlim y]
      · rw [hr, hlim _]
    rw [hr, csInf_singleton]
  have hlim_closed : IsClosed h.limitSet := by
    have : CompactSpace (ℕ → ι) := Pi.compactSpace
    rw [show h.limitSet = h.codingMap '' univ by ext y; simp [IsConformalIFS.limitSet_def]]
    exact (isCompact_univ.image h.continuous_codingMap).isClosed
  have hν₀_lim : ν₀ h.limitSet = 1 := by
    have hpre : π ⁻¹' h.limitSet = Set.univ := by
      ext ω; simp [π, IsConformalIFS.limitSet_def]
    rw [Measure.map_apply (measurable_codingMap_oneSided h) hlim_closed.measurableSet, hpre,
      measure_univ]
  have hν₀_pos : 0 < ν₀ h.limitSet := by rw [hν₀_lim]; exact zero_lt_one
  have hpt_lo : ∀ x ∈ h.limitSet, ENNReal.ofReal s₀ ≤ lowerPointwiseDim ν₀ x := fun x _ ↦ by
    rw [← hs₀_eq_ratio]
    exact birkhoffRatioLower_le_lowerPointwiseDim h hgibbs₀ (hφm.smul s₀) ⟨hρm0, hρm1⟩ x
  have hdim_lo : ENNReal.ofReal s₀ ≤ dimH h.limitSet :=
    ofReal_le_dimH_of_forall_le_lowerPointwiseDim hν₀_pos hpt_lo
  have hdim_ge : ENNReal.ofReal α ≤ dimH (lowerPointwiseDimLevelSet ν α) := by
    calc ENNReal.ofReal α = ENNReal.ofReal s₀ := by rw [hs₀_eq_α]
      _ ≤ dimH h.limitSet := hdim_lo
      _ ≤ dimH (lowerPointwiseDimLevelSet ν α) := dimH_mono hlim_sub
  have hdim_eq :
      dimH (lowerPointwiseDimLevelSet ν α) = ENNReal.ofReal (sftBetaStar (FullRel ι) φ ψ α) :=
    le_antisymm (dimH_lowerPointwiseDimLevelSet_map_codingMap_le h hμ hψ hρ hα_Icc)
      (by simpa [hstar_eq] using hdim_ge)
  have hlim_le : dimH h.limitSet ≤ ENNReal.ofReal α := by
    calc dimH h.limitSet ≤ dimH (lowerPointwiseDimLevelSet ν α) := dimH_mono hlim_sub
      _ = ENNReal.ofReal (sftBetaStar (FullRel ι) φ ψ α) := hdim_eq
      _ = ENNReal.ofReal α := by rw [hstar_eq]
  refine ⟨le_antisymm (by simpa [hs₀_eq_α] using hdim_lo) hlim_le, hstar_eq, hdim_eq⟩

end InteriorAndDegenerateLowerBound

end Dynamics
