module

public import PaperLib.Analysis.HarmonicAnalysis.MultilinearCalderonZygmund.Basic

import PaperLib.Analysis.HarmonicAnalysis.MultilinearCalderonZygmund.Decomposition
import Mathlib.Logic.Equiv.List
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Endpoint Weak-Type `(1, …, 1) → L^{1/m, ∞}` and Kolmogorov Inequality

Grafakos–Torres endpoint weak-type `(1, …, 1) → L^{1/m, ∞}` boundedness and Kolmogorov's inequality
on finite-measure sets and Euclidean balls for multilinear convolution-type Calderón–Zygmund
operators on finite-dimensional real inner product spaces `E`.

## Main declarations

* `MeasureTheory.IsMultilinearCalderonZygmundOp.exists_weakType_endpoint`: Grafakos–Torres endpoint
  weak-type `(1, …, 1) → L^{1/m, ∞}` estimate, uniform in `A`, `B`, `T`, `K`, `f`, and `t`.
* `MeasureTheory.IsMultilinearCalderonZygmundOp.exists_setLIntegral_enorm_rpow_le`: Kolmogorov's
  inequality on any measurable finite-measure set `S` for `0 < r < (m : ℝ)⁻¹`.
* `MeasureTheory.IsMultilinearCalderonZygmundOp.exists_setLIntegral_ball_enorm_rpow_le` and
  `MeasureTheory.IsMultilinearCalderonZygmundOp.exists_rpow_setLAverage_ball_enorm_rpow_le`:
  Kolmogorov's inequality on Euclidean balls `ball x R` (`R > 0`, `0 < r < (m : ℝ)⁻¹`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section EndpointWeakType

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma enorm_prod_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, eNorm_mul, ih]

/-- Explicit off-ball `L¹` constant for a single Calderón–Zygmund bad piece in dimension `E`. -/
private noncomputable def czBadOffConst (m : ℕ) (ε₀ : ℝ) : ℝ≥0∞ :=
  let n := Module.finrank ℝ E
  ((volume : Measure E) (ball 0 1) * ENNReal.ofReal ((2 : ℝ) ^ (n : ℝ) / (1 - (2 : ℝ) ^ (-ε₀)))) *
    ENNReal.ofReal ((2 : ℝ) ^ ((m * n : ℝ) + ε₀)) *
    (ENNReal.ofReal ((2 : ℝ) ^ ((((m - 1) * n : ℕ) + (n + ε₀ : ℝ)))) *
      ((volume : Measure (PiLp 2 (fun _ : Fin (m - 1) ↦ E))) (ball 0 1) +
        (volume : Measure (PiLp 2 (fun _ : Fin (m - 1) ↦ E))) (ball 0 1) *
          ENNReal.ofReal ((2 : ℝ) ^ ((m - 1) * n) / (1 - (2 : ℝ) ^ (-(n + ε₀ : ℝ)))))) *
    (2 ^ (n + 1) * ENNReal.ofReal ((2 : ℝ) ^ ((m * n : ℝ) + ε₀))) ^ (m - 1) * 2 ^ (n + 1)

private lemma czBadOffConst_lt_top (m : ℕ) (ε₀ : ℝ) : czBadOffConst (E := E) m ε₀ < ∞ := by
  dsimp [czBadOffConst]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_
    (ENNReal.pow_lt_top (ENNReal.mul_lt_top (by finiteness) ENNReal.ofReal_lt_top))) (by finiteness)
  refine ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top,
      ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top⟩))

/-- Almost-everywhere countable subadditivity of `‖T (update u j (czBad g α)) x‖ₑ` over the
Calderón–Zygmund cubes `czCubes g α`, via `L^{q j}` dominated convergence and `L^{q₀}` convergence
in measure. -/
private lemma ae_enorm_update_czBad_le_tsum [Nontrivial E]
    {T : (Fin m → E → ℂ) → E → ℂ} {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ}
    {A B : ℝ≥0} {ε₀ : ℝ} {q : Fin m → ℝ} (hT : IsMultilinearCalderonZygmundOp T K A B ε₀ q)
    {u : Fin m → E → ℂ} (hu : ∀ k, u k ∈ boundedCompactSupportSubmodule (volume : Measure E))
    (j : Fin m) {g : E → ℂ} (hg : g ∈ boundedCompactSupportSubmodule (volume : Measure E))
    {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ∞) :
    ∀ᵐ x : E ∂volume, ‖T (Function.update u j (czBad g α)) x‖ₑ ≤
      ∑' Q : czCubes g α, ‖T (Function.update u j (czBadPiece g Q.1)) x‖ₑ := by
  have : Countable (czCubes g α) := to_countable _
  have : (atTop : Filter (Finset (czCubes g α))).IsCountablyGenerated :=
    (atTop_countable_basis (α := Finset (czCubes g α))).isCountablyGenerated
  obtain ⟨Fs, _, hFs⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset (czCubes g α))
  set b := czBad g α
  have hb_bcs : b ∈ boundedCompactSupportSubmodule (volume : Measure E) :=
    czBad_mem_bcs hg hα0 hαtop
  let S : ℕ → E → ℂ := fun N x ↦ ∑ Q ∈ Fs N, czBadPiece g Q.1 x
  have hS_eq : ∀ N, S N = ∑ Q ∈ Fs N, czBadPiece g Q.1 := fun N ↦ by ext x; simp [S]
  have hS_bcs : ∀ N, S N ∈ boundedCompactSupportSubmodule (volume : Measure E) := fun N ↦ by
    rw [hS_eq N]; exact Submodule.sum_mem _ fun Q _ ↦ czBadPiece_mem_bcs hg Q.1
  have hqj_pos : 0 < q j := zero_lt_one.trans (hT.2.2.1 j)
  have hqj0 : ENNReal.ofReal (q j) ≠ 0 := (ENNReal.ofReal_pos.mpr hqj_pos).ne'
  have hb_lp : MemLp b (ENNReal.ofReal (q j)) volume :=
    memLp_of_mem_boundedCompactSupportSubmodule (volume : Measure E) hb_bcs hqj0
  have hS_dom_pt : ∀ x, (∀ N, ‖S N x - b x‖ₑ ≤ (1 : ℝ≥0) * ‖b x‖ₑ) ∧
      Tendsto (fun N ↦ S N x) atTop (𝓝 (b x)) := fun x ↦ by
    rcases (subsingleton_support_czBadPiece g α x).eq_empty_or_singleton with hemp | ⟨Q₀, hQ₀⟩
    · have h0 : ∀ Q : czCubes g α, czBadPiece g Q.1 x = 0 := fun Q ↦ by
        by_contra hne
        have hmem : Q ∈ Function.support (fun P : czCubes g α ↦ czBadPiece g P.1 x) := hne
        rw [hemp] at hmem; exact hmem
      exact ⟨fun _ ↦ by simp [S, b, czBad_eq_tsum, h0], by simp [S, b, czBad_eq_tsum, h0]⟩
    · have h0 : ∀ Q : czCubes g α, Q ≠ Q₀ → czBadPiece g Q.1 x = 0 := fun Q hne ↦ by
        by_contra hnz
        have hmem : Q ∈ Function.support (fun P : czCubes g α ↦ czBadPiece g P.1 x) := hnz
        rw [hQ₀, Set.mem_singleton_iff] at hmem; exact hne hmem
      have hb_val : b x = czBadPiece g Q₀.1 x := by
        dsimp [b]; rw [czBad_eq_tsum]; exact tsum_eq_single Q₀ h0
      refine ⟨fun N ↦ ?_, ?_⟩
      · dsimp [S]; rw [one_mul, hb_val]
        by_cases hmem : Q₀ ∈ Fs N
        · rw [Finset.sum_eq_single Q₀ (fun Q _ hne ↦ h0 Q hne) (fun hnot ↦ absurd hmem hnot),
            sub_self, eNorm_zero]; exact zero_le
        · rw [Finset.sum_eq_zero fun Q hQ ↦ h0 Q (fun heq ↦ hmem (heq ▸ hQ)), zero_sub, eNorm_neg]
      · rw [hb_val]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_atTop.mp hFs {Q₀}] with N hN
        exact (Finset.sum_eq_single Q₀ (fun Q _ hne ↦ h0 Q hne)
          (fun hnot ↦ absurd (hN (Finset.mem_singleton_self Q₀)) hnot)).symm
  have hS_tendsto_lp : Tendsto (fun N ↦ eLpNorm (S N - b) (ENNReal.ofReal (q j)) volume)
      atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofReal_ne_top
      (.of_forall fun N ↦
        ((mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mp (hS_bcs N)).1)
      hb_lp (.of_forall fun N ↦ .of_forall fun x ↦ (hS_dom_pt x).1 N)
      (.of_forall fun x ↦ (hS_dom_pt x).2)
  set q₀ : ℝ := (∑ k : Fin m, (q k)⁻¹)⁻¹
  have hq0_pos : 0 < q₀ :=
    inv_pos.mpr (Finset.sum_pos (fun k _ ↦ inv_pos.mpr (zero_lt_one.trans (hT.2.2.1 k)))
      ⟨j, Finset.mem_univ j⟩)
  set P_other : ℝ≥0∞ := ∏ k ∈ Finset.univ.erase j, eLpNorm (u k) (ENNReal.ofReal (q k)) volume
  have hP_other_ne : P_other ≠ ∞ := ENNReal.prod_ne_top fun k _ ↦
    (memLp_of_mem_boundedCompactSupportSubmodule (volume : Measure E) (hu k)
      (ENNReal.ofReal_pos.mpr (zero_lt_one.trans (hT.2.2.1 k))).ne').eLpNorm_lt_top.ne
  have hT_tendsto_lp : Tendsto (fun N ↦
      eLpNorm (T (Function.update u j (S N)) - T (Function.update u j b))
        (ENNReal.ofReal q₀) volume) atTop (𝓝 0) := by
    have hmul0 : Tendsto (fun N ↦
        ((B : ℝ≥0∞) * P_other) * eLpNorm (S N - b) (ENNReal.ofReal (q j)) volume) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hS_tendsto_lp
        (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top hP_other_ne))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul0
      (fun _ ↦ zero_le) fun N ↦ ?_
    rw [← eLpNorm_congr_ae (hT.ae_eq_update_sub j (fun k _ ↦ hu k) (hS_bcs N) hb_bcs)]
    have hupd_bcs : ∀ k, Function.update u j (S N - b) k ∈
        boundedCompactSupportSubmodule (volume : Measure E) := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simpa using Submodule.sub_mem _ (hS_bcs N) hb_bcs
      · simpa [hkj] using hu k
    refine (hT.2.2.2.2.2.2.2 _ hupd_bcs).trans_eq ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    have herase : ∏ k ∈ Finset.univ.erase j,
        eLpNorm (Function.update u j (S N - b) k) (ENNReal.ofReal (q k)) volume = P_other :=
      Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [herase]; ring
  obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (ENNReal.ofReal_pos.mpr hq0_pos).ne' hT_tendsto_lp).exists_seq_tendsto_ae
  have hsum_ae : ∀ k : ℕ, ∀ᵐ x : E ∂volume,
      ‖T (Function.update u j (S (ns k))) x‖ₑ ≤
        ∑' Q : czCubes g α, ‖T (Function.update u j (czBadPiece g Q.1)) x‖ₑ := fun k ↦ by
    rw [hS_eq (ns k)]
    filter_upwards [hT.ae_eq_update_sum (Fs (ns k)) j (fun l _ ↦ hu l)
      (fun Q _ ↦ czBadPiece_mem_bcs hg Q.1)] with x hx
    rw [hx]; exact (eNorm_sum_le (Fs (ns k)) _).trans (sum_le_tsum (Fs (ns k)))
  filter_upwards [hns_ae, ae_all_iff.mpr hsum_ae] with x hx_lim hx_le
  exact le_of_tendsto (continuous_eNorm.continuousAt.tendsto.comp hx_lim) (.of_forall hx_le)

/-- Off the `2`-dilated Calderón–Zygmund balls `Ω`, the `L¹` norm of `T` applied to a single
mean-zero bad piece `czBadPiece (g j₀) Q_in` in coordinate `j₀` and `czGood`/`czBad` pieces in
the remaining `m - 1` coordinates is bounded by
`czBadOffConst (E := E) m ε₀ * A * α ^ m * volume (czSet Q)`. -/
private lemma setLIntegral_compl_enorm_update_czBadPiece_le [Nontrivial E]
    {T : (Fin m → E → ℂ) → E → ℂ} {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ}
    {A B : ℝ≥0} {ε₀ : ℝ} {q : Fin m → ℝ} (hT : IsMultilinearCalderonZygmundOp T K A B ε₀ q)
    {g : Fin m → E → ℂ} (hg : ∀ k, g k ∈ boundedCompactSupportSubmodule (volume : Measure E))
    {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ∞) (σ : Fin m → Bool) (j₀ : Fin m)
    {Q_in : ℤ × (Fin (Module.finrank ℝ E) → ℤ)} (hQ : Q_in ∈ czCubes (g j₀) α)
    {u_σ : Fin m → E → ℂ} (hu_eq : u_σ = fun k ↦ if σ k then czGood (g k) α else czBad (g k) α)
    {Ω : Set E}
    (hΩ_eq : Ω = ⋃ k : Fin m, ⋃ P ∈ czCubes (g k) α, ball (czCenter P) (2 * czRadius P)) :
    ∫⁻ x in Ωᶜ, ‖T (Function.update u_σ j₀ (czBadPiece (g j₀) Q_in)) x‖ₑ ∂volume ≤
      czBadOffConst (E := E) m ε₀ * (A : ℝ≥0∞) * α ^ m * volume (czSet (E := E) Q_in) := by
  subst hu_eq; subst hΩ_eq
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hT.1.ne'
  subst hd
  have hd_sub : d + 1 - 1 = d := Nat.add_sub_cancel d 1
  have hn_pos : 0 < Module.finrank ℝ E := Module.finrank_pos (R := ℝ)
  have hε₀ : 0 < ε₀ := hT.2.1.1
  set p : ℝ := ((d + 1 : ℕ) * Module.finrank ℝ E : ℝ) + ε₀
  have hp_pos : 0 < p := by positivity
  let u_σ : Fin (d + 1) → E → ℂ := fun k ↦ if σ k then czGood (g k) α else czBad (g k) α
  let Ω : Set E := ⋃ k : Fin (d + 1), ⋃ P ∈ czCubes (g k) α, ball (czCenter P) (2 * czRadius P)
  let b_Q : E → ℂ := czBadPiece (g j₀) Q_in
  have hbQ_bcs : b_Q ∈ boundedCompactSupportSubmodule (volume : Measure E) :=
    czBadPiece_mem_bcs (hg j₀) Q_in
  have hu_bcs : ∀ k, u_σ k ∈ boundedCompactSupportSubmodule (volume : Measure E) := fun k ↦ by
    dsimp [u_σ]; split_ifs
    exacts [czGood_mem_bcs (hg k) hα0 hαtop, czBad_mem_bcs (hg k) hα0 hαtop]
  let v : Fin (d + 1) → E → ℂ := Function.update u_σ j₀ b_Q
  have hv_bcs : ∀ k, v k ∈ boundedCompactSupportSubmodule (volume : Measure E) := fun k ↦ by
    by_cases hk : k = j₀
    · subst hk; simpa [v] using hbQ_bcs
    · simpa [v, hk] using hu_bcs k
  have hΩ_meas : MeasurableSet Ω := MeasurableSet.iUnion fun k ↦
    MeasurableSet.biUnion (to_countable _) fun P _ ↦ isOpen_ball.measurableSet
  let c_Q : E := czCenter (E := E) Q_in
  let r_Q : ℝ := czRadius (E := E) Q_in
  have hrQ_pos : 0 < r_Q := czRadius_pos Q_in
  -- Pointwise kernel cancellation bound for a.e. `x ∈ Ωᶜ`
  have hpt_ae : ∀ᵐ x : E ∂volume, x ∈ Ωᶜ →
      ‖T v x‖ₑ ≤ (A : ℝ≥0∞) * ENNReal.ofReal (((3 / 4 : ℝ) * r_Q) ^ ε₀) *
        (∫⁻ z : E, ‖b_Q z‖ₑ ∂volume) *
        ∫⁻ w : Fin d → E, (∏ k : Fin d, ‖u_σ (j₀.succAbove k) (w k)‖ₑ) *
          ENNReal.ofReal (((‖x - c_Q‖ / 2) + ∑ k : Fin d, ‖x - w k‖ / 2) ^ (-p)) ∂volume := by
    filter_upwards [hT.2.2.2.2.2.2.1 v hv_bcs] with x hx_rep hxΩ
    have hx_ball : x ∉ ball c_Q (2 * r_Q) := fun hm ↦
      hxΩ (mem_iUnion.mpr ⟨j₀, mem_biUnion hQ hm⟩)
    have hx_dist : 2 * r_Q ≤ ‖x - c_Q‖ := by simpa [mem_ball, dist_eq_norm] using hx_ball
    have hxc_pos : 0 < ‖x - c_Q‖ := lt_of_lt_of_le (by positivity) hx_dist
    have hx_not_supp : x ∉ ⋂ k : Fin (d + 1), tsupport (v k) := fun hmem ↦ by
      have hxj : x ∈ tsupport b_Q := by simpa [v] using mem_iInter.mp hmem j₀
      have hcl := tsupport_czBadPiece_subset (g j₀) Q_in hxj
      rw [mem_closedBall, dist_eq_norm] at hcl; linarith
    rw [hx_rep hx_not_supp]
    let W_full := PiLp 2 (fun _ : Fin (d + 1) ↦ E)
    have hmp_toLp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (d + 1) → E)) volume
        (volume : Measure W_full) :=
      (PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin (d + 1) ↦ E)).symm
    have hmp_shift : MeasurePreserving
        (fun w : Fin (d + 1) → E ↦ fun k ↦ x - w k) volume volume :=
      volume_preserving_pi fun _ ↦ by
        convert (measurePreserving_add_left (volume : Measure E) x).comp
          (Measure.measurePreserving_neg (volume : Measure E)) using 1
        ext y; simp [sub_eq_add_neg]
    let e_j := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ E) j₀
    have hmp_ej : MeasurePreserving e_j volume (volume.prod volume) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ (volume : Measure E)) j₀
    let K_var : E × (Fin d → E) → ℂ := fun q ↦
      K (WithLp.toLp 2 (fun k ↦ x - (e_j.symm q) k))
    have hK_var_meas : AEStronglyMeasurable K_var (volume.prod volume) :=
      hT.2.1.2.1.comp_quasiMeasurePreserving
        (hmp_toLp.comp (hmp_shift.comp hmp_ej.symm)).quasiMeasurePreserving
    obtain ⟨c', hc'_ball, hK_base_meas⟩ : ∃ c', c' ∈ ball c_Q (r_Q / 4) ∧
        AEStronglyMeasurable (fun w : Fin d → E ↦ K_var (c', w)) volume :=
      Measure.exists_mem_of_measure_ne_zero_of_ae
        (Metric.measure_ball_pos volume c_Q (by positivity)).ne'
        (ae_restrict_of_ae hK_var_meas.prodMk_left)
    have hc'_dist : ‖c' - c_Q‖ < r_Q / 4 := by simpa [mem_ball, dist_eq_norm] using hc'_ball
    have htri_xc' : ‖x - c_Q‖ ≤ ‖x - c'‖ + ‖c' - c_Q‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - c') (c' - c_Q)
    have hxc'_lo : (7 / 4 : ℝ) * r_Q ≤ ‖x - c'‖ := by linarith
    have hxc'_half : ‖x - c_Q‖ / 2 ≤ ‖x - c'‖ := by linarith
    have hEq1 : (∫ y : W_full, K y * ∏ k : Fin (d + 1), v k (x - y k)) =
        ∫ q : E × (Fin d → E),
          K_var q * (b_Q q.1 * ∏ k : Fin d, u_σ (j₀.succAbove k) (q.2 k)) := by
      rw [← hmp_toLp.integral_comp (MeasurableEquiv.toLp 2 (Fin (d + 1) → E)).measurableEmbedding,
        ← hmp_shift.integral_comp (MeasurableEquiv.piCongrRight
          fun _ : Fin (d + 1) ↦ (Homeomorph.subLeft x).toMeasurableEquiv).measurableEmbedding,
        ← hmp_ej.symm.integral_comp e_j.symm.measurableEmbedding]
      refine integral_congr_ae (.of_forall fun q ↦ ?_)
      dsimp only [Function.comp_apply, K_var, e_j]
      congr 1; rw [Fin.prod_univ_succAbove _ j₀]
      congr 1
      · simp [v, sub_sub_cancel]
      · exact Finset.prod_congr rfl fun k _ ↦ by simp [v, sub_sub_cancel]
    rw [hEq1]
    have h_int_bQ : Integrable b_Q volume := (memLp_one_iff_integrable).mp
      (memLp_of_mem_boundedCompactSupportSubmodule (volume : Measure E) hbQ_bcs one_ne_zero)
    have h_int_u : Integrable
        (fun w : Fin d → E ↦ ∏ k : Fin d, u_σ (j₀.succAbove k) (w k)) volume :=
      Integrable.fintype_prod fun k ↦ (memLp_one_iff_integrable).mp
        (memLp_of_mem_boundedCompactSupportSubmodule (volume : Measure E)
          (hu_bcs (j₀.succAbove k)) one_ne_zero)
    have h_int_prod : Integrable
        (fun q : E × (Fin d → E) ↦ b_Q q.1 * ∏ k : Fin d, u_σ (j₀.succAbove k) (q.2 k))
        (volume.prod volume) := h_int_bQ.mul_prod h_int_u
    set M_K : ℝ := (A : ℝ) / r_Q ^ ((d + 1) * Module.finrank ℝ E)
    have h_var_bound : ∀ q : E × (Fin d → E),
        ‖K_var q * (b_Q q.1 * ∏ k : Fin d, u_σ (j₀.succAbove k) (q.2 k))‖ ≤
          M_K * ‖b_Q q.1 * ∏ k : Fin d, u_σ (j₀.succAbove k) (q.2 k)‖ := fun q ↦ by
      by_cases hq1 : q.1 ∈ czSet Q_in
      · have hq1_dist : ‖q.1 - c_Q‖ ≤ r_Q / 2 := by
          simpa [mem_closedBall, dist_eq_norm] using czSet_subset_closedBall Q_in hq1
        have hxq1 : r_Q ≤ ‖x - q.1‖ := by
          have htri : ‖x - c_Q‖ ≤ ‖x - q.1‖ + ‖q.1 - c_Q‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (x - q.1) (q.1 - c_Q)
          linarith
        set y : W_full := WithLp.toLp 2 (fun k ↦ x - (e_j.symm q) k)
        have hy_j0 : y j₀ = x - q.1 := by simp [y, e_j]
        have hy_ne : y ≠ 0 := fun h0 ↦ by
          have : y j₀ = 0 := by simp [h0]
          rw [hy_j0] at this; rw [this, norm_zero] at hxq1; linarith
        have hsum_y : r_Q ≤ ∑ k : Fin (d + 1), ‖y k‖ :=
          hxq1.trans (hy_j0 ▸ Finset.single_le_sum (fun k _ ↦ norm_nonneg (y k))
            (Finset.mem_univ j₀))
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hT.2.1.2.2.1 y hy_ne).trans
          (div_le_div_of_nonneg_left A.coe_nonneg (pow_pos hrQ_pos _)
            (pow_le_pow_left₀ hrQ_pos.le hsum_y _))) (norm_nonneg _)
      · simp [b_Q, czBadPiece_of_notMem (g j₀) Q_in hq1]
    have h_base_bound : ∀ w : Fin d → E,
        ‖K_var (c', w) * ∏ k : Fin d, u_σ (j₀.succAbove k) (w k)‖ ≤
          M_K * ‖∏ k : Fin d, u_σ (j₀.succAbove k) (w k)‖ := fun w ↦ by
      set y : W_full := WithLp.toLp 2 (fun k ↦ x - (e_j.symm (c', w)) k)
      have hy_j0 : y j₀ = x - c' := by simp [y, e_j]
      have hxc'_r : r_Q ≤ ‖x - c'‖ := by linarith
      have hy_ne : y ≠ 0 := fun h0 ↦ by
        have : y j₀ = 0 := by simp [h0]
        rw [hy_j0] at this; rw [this, norm_zero] at hxc'_r; linarith
      have hsum_y : r_Q ≤ ∑ k : Fin (d + 1), ‖y k‖ :=
        hxc'_r.trans (hy_j0 ▸ Finset.single_le_sum (fun k _ ↦ norm_nonneg (y k))
          (Finset.mem_univ j₀))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hT.2.1.2.2.1 y hy_ne).trans
        (div_le_div_of_nonneg_left A.coe_nonneg (pow_pos hrQ_pos _)
          (pow_le_pow_left₀ hrQ_pos.le hsum_y _))) (norm_nonneg _)
    have h_int_var : Integrable (fun q : E × (Fin d → E) ↦
        K_var q * (b_Q q.1 * ∏ k : Fin d, u_σ (j₀.succAbove k) (q.2 k))) (volume.prod volume) :=
      Integrable.mono' (h_int_prod.norm.const_mul M_K)
        (hK_var_meas.mul h_int_prod.aestronglyMeasurable) (.of_forall h_var_bound)
    have h_int_base' : Integrable (fun q : E × (Fin d → E) ↦
        K_var (c', q.2) * (b_Q q.1 * ∏ k : Fin d, u_σ (j₀.succAbove k) (q.2 k)))
        (volume.prod volume) := by
      have hbw : Integrable
          (fun w : Fin d → E ↦ K_var (c', w) * ∏ k : Fin d, u_σ (j₀.succAbove k) (w k)) volume :=
        Integrable.mono' (h_int_u.norm.const_mul M_K)
          (hK_base_meas.mul h_int_u.aestronglyMeasurable) (.of_forall h_base_bound)
      exact (h_int_bQ.mul_prod hbw).congr (.of_forall fun q ↦ by dsimp only; ring)
    have h_zero_sub : ∫ q : E × (Fin d → E),
        K_var (c', q.2) * (b_Q q.1 * ∏ k : Fin d, u_σ (j₀.succAbove k) (q.2 k))
        ∂(volume.prod volume) = 0 := by
      have hcomm : (fun q : E × (Fin d → E) ↦
          K_var (c', q.2) * (b_Q q.1 * ∏ k : Fin d, u_σ (j₀.succAbove k) (q.2 k))) =
          (fun q : E × (Fin d → E) ↦
            b_Q q.1 * (K_var (c', q.2) * ∏ k : Fin d, u_σ (j₀.succAbove k) (q.2 k))) := by
        ext q; ring
      rw [hcomm,
        integral_prod_mul (μ := (volume : Measure E)) (ν := (volume : Measure (Fin d → E)))
          b_Q (fun w : Fin d → E ↦ K_var (c', w) * ∏ k : Fin d, u_σ (j₀.succAbove k) (w k)),
        integral_czBadPiece (g j₀) Q_in, zero_mul]
    have hsub_eq : (∫ q : E × (Fin d → E),
        K_var q * (b_Q q.1 * ∏ k : Fin d, u_σ (j₀.succAbove k) (q.2 k))) =
        ∫ q : E × (Fin d → E),
          (K_var q * (b_Q q.1 * ∏ k : Fin d, u_σ (j₀.succAbove k) (q.2 k)) -
            K_var (c', q.2) * (b_Q q.1 * ∏ k : Fin d, u_σ (j₀.succAbove k) (q.2 k)))
          ∂(volume.prod volume) := by
      rw [integral_sub h_int_var h_int_base', h_zero_sub, sub_zero]; rfl
    rw [hsub_eq]
    have h_smooth_pt : ∀ q : E × (Fin d → E),
        ‖(K_var q * (b_Q q.1 * ∏ k : Fin d, u_σ (j₀.succAbove k) (q.2 k)) -
          K_var (c', q.2) * (b_Q q.1 * ∏ k : Fin d, u_σ (j₀.succAbove k) (q.2 k)))‖ₑ ≤
          ((A : ℝ≥0∞) * ENNReal.ofReal (((3 / 4 : ℝ) * r_Q) ^ ε₀) * ‖b_Q q.1‖ₑ) *
            ((∏ k : Fin d, ‖u_σ (j₀.succAbove k) (q.2 k)‖ₑ) *
              ENNReal.ofReal (((‖x - c_Q‖ / 2) + ∑ k : Fin d, ‖x - q.2 k‖ / 2) ^ (-p))) := by
      intro q
      rw [← sub_mul, eNorm_mul, eNorm_mul, enorm_prod_complex]
      by_cases hq1 : q.1 ∈ czSet Q_in
      · have hq1_dist : ‖q.1 - c_Q‖ ≤ r_Q / 2 := by
          simpa [mem_closedBall, dist_eq_norm] using czSet_subset_closedBall Q_in hq1
        have hqc' : ‖q.1 - c'‖ ≤ (3 / 4 : ℝ) * r_Q := by
          have htri : ‖q.1 - c'‖ ≤ ‖q.1 - c_Q‖ + ‖c_Q - c'‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (q.1 - c_Q) (c_Q - c')
          rw [norm_sub_rev c_Q c'] at htri; linarith
        set y : W_full := WithLp.toLp 2 (fun k ↦ x - (e_j.symm (c', q.2)) k)
        have hy_j0 : y j₀ = x - c' := by simp [y, e_j]
        have hy_upd : WithLp.toLp 2 (Function.update y.ofLp j₀ (x - q.1)) =
            WithLp.toLp 2 (fun k ↦ x - (e_j.symm q) k) := by
          ext k; by_cases hk : k = j₀
          · subst hk; simp [y, e_j]
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk; simp [y, e_j, Fin.succAbove_ne]
        have hy_ne : y ≠ 0 := fun h0 ↦ by
          have : y j₀ = 0 := by simp [h0]
          rw [hy_j0] at this; rw [this, norm_zero] at hxc'_lo; linarith
        have hdiff_j0 : y j₀ - (x - q.1) = q.1 - c' := by rw [hy_j0]; abel
        have hsm := hT.2.1.2.2.2 j₀ y (x - q.1) hy_ne
          ⟨j₀, by rw [hdiff_j0, hy_j0]; linarith⟩
        rw [hy_upd, hdiff_j0, norm_sub_rev (K y)] at hsm
        have hden : ((‖x - c_Q‖ / 2) + ∑ k : Fin d, ‖x - q.2 k‖ / 2) ≤
            ∑ k : Fin (d + 1), ‖y k‖ := by
          have hsum_eq : ∑ k : Fin (d + 1), ‖y k‖ = ‖x - c'‖ + ∑ k : Fin d, ‖x - q.2 k‖ := by
            rw [Fin.sum_univ_succAbove _ j₀, hy_j0]
            exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by simp [y, e_j])
          rw [hsum_eq]
          have h1 : ∑ k : Fin d, ‖x - q.2 k‖ / 2 ≤ ∑ k : Fin d, ‖x - q.2 k‖ :=
            Finset.sum_le_sum fun k _ ↦ half_le_self (norm_nonneg _)
          linarith
        have hsum_pos : 0 < ∑ k : Fin (d + 1), ‖y k‖ :=
          lt_of_lt_of_le (by positivity)
            (hxc'_lo.trans (hy_j0 ▸ Finset.single_le_sum (fun k _ ↦ norm_nonneg (y k))
              (Finset.mem_univ j₀)))
        have hK_le : ‖K_var q - K_var (c', q.2)‖ₑ ≤
            (A : ℝ≥0∞) * ENNReal.ofReal (((3 / 4 : ℝ) * r_Q) ^ ε₀) *
              ENNReal.ofReal (((‖x - c_Q‖ / 2) + ∑ k : Fin d, ‖x - q.2 k‖ / 2) ^ (-p)) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (hsm.trans ?_)
          have hbase_pos : 0 < (‖x - c_Q‖ / 2) + ∑ k : Fin d, ‖x - q.2 k‖ / 2 :=
            add_pos_of_pos_of_nonneg (half_pos hxc_pos)
              (Finset.sum_nonneg fun k _ ↦ div_nonneg (norm_nonneg _) zero_le_two)
          rw [div_eq_mul_inv, ← Real.rpow_neg hsum_pos.le]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hqc' hε₀.le)
              A.coe_nonneg)
            (Real.rpow_le_rpow_of_nonpos hbase_pos hden (by linarith))
            (by positivity) (by positivity)
        calc ‖K_var q - K_var (c', q.2)‖ₑ *
              (‖b_Q q.1‖ₑ * ∏ k : Fin d, ‖u_σ (j₀.succAbove k) (q.2 k)‖ₑ)
            ≤ ((A : ℝ≥0∞) * ENNReal.ofReal (((3 / 4 : ℝ) * r_Q) ^ ε₀) *
                ENNReal.ofReal (((‖x - c_Q‖ / 2) + ∑ k : Fin d, ‖x - q.2 k‖ / 2) ^ (-p))) *
                (‖b_Q q.1‖ₑ * ∏ k : Fin d, ‖u_σ (j₀.succAbove k) (q.2 k)‖ₑ) := by gcongr
          _ = _ := by ring
      · simp [b_Q, czBadPiece_of_notMem (g j₀) Q_in hq1]
    have hmeas_bQ : AEMeasurable (fun z : E ↦ ‖b_Q z‖ₑ) volume :=
      ((mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mp hbQ_bcs).1.eNorm
    have hmeas_w : AEMeasurable (fun w : Fin d → E ↦
        (∏ k : Fin d, ‖u_σ (j₀.succAbove k) (w k)‖ₑ) *
          ENNReal.ofReal (((‖x - c_Q‖ / 2) + ∑ k : Fin d, ‖x - w k‖ / 2) ^ (-p))) volume :=
      (Finset.aemeasurable_fun_prod Finset.univ fun k _ ↦
        (((mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mp
          (hu_bcs (j₀.succAbove k))).1.eNorm).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_eval (fun _ : Fin d ↦ (volume : Measure E)) k)).mul
        (ENNReal.measurable_ofReal.comp ((measurable_const.add
          (Finset.measurable_sum Finset.univ fun k _ ↦
            (((continuous_const.sub (continuous_apply k)).norm).div_const
              2).measurable)).pow_const (-p))).aemeasurable
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono h_smooth_pt).trans_eq ?_)
    rw [lintegral_prod_mul (hmeas_bQ.const_mul _) hmeas_w, lintegral_const_mul'' _ hmeas_bQ,
      mul_assoc]
  -- Bound the `w`-integral on `Ωᶜ` and integrate `dist x c_Q ^ (-(n + ε₀))` over `Ωᶜ`
  let K_d : ℝ≥0∞ :=
    ENNReal.ofReal ((2 : ℝ) ^ (((d * Module.finrank ℝ E : ℕ) +
      ((Module.finrank ℝ E : ℝ) + ε₀) : ℝ))) *
      ((volume : Measure (PiLp 2 (fun _ : Fin d ↦ E))) (ball 0 1) +
        (volume : Measure (PiLp 2 (fun _ : Fin d ↦ E))) (ball 0 1) *
          ENNReal.ofReal ((2 : ℝ) ^ (d * Module.finrank ℝ E) /
            (1 - (2 : ℝ) ^ (-((Module.finrank ℝ E : ℝ) + ε₀)))))
  let C_step : ℝ≥0∞ := (2 ^ (Module.finrank ℝ E + 1) * ENNReal.ofReal ((2 : ℝ) ^ p)) ^ d
  let M_const : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ p) * K_d * C_step *
    2 ^ (Module.finrank ℝ E + 1) * (A : ℝ≥0∞) * α ^ (d + 1) * volume (czSet (E := E) Q_in)
  have hpt_Ω : ∀ᵐ x : E ∂volume.restrict Ωᶜ,
      ‖T v x‖ₑ ≤ (M_const * ENNReal.ofReal (r_Q ^ ε₀)) *
        ENNReal.ofReal (dist x c_Q ^ (-((Module.finrank ℝ E : ℝ) + ε₀))) := by
    filter_upwards [ae_restrict_of_ae hpt_ae, ae_restrict_mem hΩ_meas.compl] with x hx_pt hxΩ
    have hx_ball : x ∉ ball c_Q (2 * r_Q) := fun hm ↦
      hxΩ (mem_iUnion.mpr ⟨j₀, mem_biUnion hQ hm⟩)
    have hx_dist : 2 * r_Q ≤ ‖x - c_Q‖ := by simpa [mem_ball, dist_eq_norm] using hx_ball
    have hxc_pos : 0 < ‖x - c_Q‖ := lt_of_lt_of_le (by positivity) hx_dist
    have hx_other : ∀ k : Fin d,
        x ∉ ⋃ P ∈ czCubes (g (j₀.succAbove k)) α, ball (czCenter P) (2 * czRadius P) :=
      fun k hm ↦ hxΩ (mem_iUnion.mpr ⟨j₀.succAbove k, hm⟩)
    have hw_step1 : ∫⁻ w : Fin d → E,
        (∏ k : Fin d, ‖u_σ (j₀.succAbove k) (w k)‖ₑ) *
          ENNReal.ofReal (((‖x - c_Q‖ / 2) + ∑ k : Fin d, ‖x - w k‖ / 2) ^ (-p)) ∂volume ≤
        (C_step * α ^ d) * ∫⁻ w : Fin d → E,
          ENNReal.ofReal (((‖x - c_Q‖ / 2) + ∑ k : Fin d, ‖x - w k‖ / 2) ^ (-p)) ∂volume := by
      simpa [u_σ, C_step, p, mul_pow] using
        lintegral_prod_czGood_or_czBad_mul_rpow_le d
          (fun k ↦ hg (j₀.succAbove k)) hα0 hαtop (fun k ↦ σ (j₀.succAbove k))
          hx_other hp_pos.le (half_pos hxc_pos)
    have hp_eq : ((d * Module.finrank ℝ E : ℕ) + ((Module.finrank ℝ E : ℝ) + ε₀) : ℝ) = p := by
      dsimp [p]; push_cast; ring
    have hw_step2 : ∫⁻ w : Fin d → E,
        ENNReal.ofReal (((‖x - c_Q‖ / 2) + ∑ k : Fin d, ‖x - w k‖ / 2) ^ (-p)) ∂volume ≤
        K_d * ENNReal.ofReal ((‖x - c_Q‖ / 2) ^ (-((Module.finrank ℝ E : ℝ) + ε₀))) := by
      have h := lintegral_ofReal_add_sum_half_norm_sub_le (E := E) d
        (s := (Module.finrank ℝ E : ℝ) + ε₀) (R := ‖x - c_Q‖ / 2)
        (by positivity) (half_pos hxc_pos) x
      rwa [← hp_eq]
    have hrpow_half : ENNReal.ofReal
        ((‖x - c_Q‖ / 2) ^ (-((Module.finrank ℝ E : ℝ) + ε₀))) =
        ENNReal.ofReal ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + ε₀)) *
          ENNReal.ofReal (dist x c_Q ^ (-((Module.finrank ℝ E : ℝ) + ε₀))) := by
      rw [← ENNReal.ofReal_mul (by positivity), dist_eq_norm]
      congr 1
      rw [div_eq_mul_inv, Real.mul_rpow hxc_pos.le (by positivity),
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
    have h34_2 : ENNReal.ofReal (((3 / 4 : ℝ) * r_Q) ^ ε₀) *
          ENNReal.ofReal ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + ε₀)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal (r_Q ^ ε₀) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ((3 / 4 : ℝ) * r_Q) ^ ε₀ ≤ r_Q ^ ε₀ :=
        Real.rpow_le_rpow (by positivity) (by linarith) hε₀.le
      have h2 : (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + ε₀) ≤ (2 : ℝ) ^ p :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by
          dsimp [p]; push_cast; nlinarith [Nat.zero_le d, Nat.zero_le (Module.finrank ℝ E)])
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (mul_comm _ _)
    have hbQ_l1 := lintegral_enorm_czBadPiece_le (g j₀) hQ
    calc ‖T v x‖ₑ
        ≤ (A : ℝ≥0∞) * ENNReal.ofReal (((3 / 4 : ℝ) * r_Q) ^ ε₀) *
            (2 ^ (Module.finrank ℝ E + 1) * α * volume (czSet (E := E) Q_in)) *
            ((C_step * α ^ d) *
              (K_d * ENNReal.ofReal
                ((‖x - c_Q‖ / 2) ^ (-((Module.finrank ℝ E : ℝ) + ε₀))))) := by
          refine (hx_pt hxΩ).trans (mul_le_mul (by gcongr) ?_ zero_le zero_le)
          exact hw_step1.trans (by gcongr)
      _ = ((A : ℝ≥0∞) * (2 ^ (Module.finrank ℝ E + 1) * α * volume (czSet (E := E) Q_in)) *
            (C_step * α ^ d) * K_d) *
            (ENNReal.ofReal (((3 / 4 : ℝ) * r_Q) ^ ε₀) *
              ENNReal.ofReal ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + ε₀))) *
            ENNReal.ofReal (dist x c_Q ^ (-((Module.finrank ℝ E : ℝ) + ε₀))) := by
          rw [hrpow_half]; ring
      _ ≤ ((A : ℝ≥0∞) * (2 ^ (Module.finrank ℝ E + 1) * α * volume (czSet (E := E) Q_in)) *
            (C_step * α ^ d) * K_d) *
            (ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal (r_Q ^ ε₀)) *
            ENNReal.ofReal (dist x c_Q ^ (-((Module.finrank ℝ E : ℝ) + ε₀))) := by gcongr
      _ = (M_const * ENNReal.ofReal (r_Q ^ ε₀)) *
            ENNReal.ofReal (dist x c_Q ^ (-((Module.finrank ℝ E : ℝ) + ε₀))) := by
          dsimp [M_const]; rw [pow_succ']; ring
  have hΩ_sub : Ωᶜ ⊆ {x : E | r_Q < dist x c_Q} := fun x hxΩ ↦ by
    have hx_ball : x ∉ ball c_Q (2 * r_Q) := fun hm ↦
      hxΩ (mem_iUnion.mpr ⟨j₀, mem_biUnion hQ hm⟩)
    have hx_dist : 2 * r_Q ≤ dist x c_Q := by simpa [mem_ball] using hx_ball
    exact lt_of_lt_of_le (by linarith) hx_dist
  have htail : ∫⁻ x in {x : E | r_Q < dist x c_Q},
      ENNReal.ofReal (dist x c_Q ^ (-((Module.finrank ℝ E : ℝ) + ε₀))) ∂volume ≤
      ((volume : Measure E) (ball 0 1) *
        ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E : ℝ) / (1 - (2 : ℝ) ^ (-ε₀)))) *
        ENNReal.ofReal (r_Q ^ (-ε₀)) := by
    have hball_vol : ∀ r : ℝ, r_Q < r →
        (volume : Measure E) (ball c_Q r) ≤
          (volume : Measure E) (ball 0 1) * ENNReal.ofReal (r ^ (Module.finrank ℝ E : ℝ)) :=
      fun r hr ↦ by
        rw [Measure.addHaar_ball_of_pos (volume : Measure E) c_Q (hrQ_pos.trans hr),
          Real.rpow_natCast, mul_comm]
    have h := TauCeti.setLIntegral_ofReal_dist_rpow_neg_le (μ := (volume : Measure E))
      (y := c_Q) (A := (volume : Measure E) (ball 0 1)) (n := (Module.finrank ℝ E : ℝ))
      (s := (Module.finrank ℝ E : ℝ) + ε₀) (R := r_Q) hball_vol (by linarith) hrQ_pos
    have hexp : (Module.finrank ℝ E : ℝ) - ((Module.finrank ℝ E : ℝ) + ε₀) = -ε₀ := by ring
    rw [hexp, ENNReal.ofReal_mul (div_nonneg (by positivity)
      (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))),
      ← mul_assoc] at h
    exact h
  have hrQ_cancel : ENNReal.ofReal (r_Q ^ ε₀) * ENNReal.ofReal (r_Q ^ (-ε₀)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hrQ_pos, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  change ∫⁻ x in Ωᶜ, ‖T v x‖ₑ ∂volume ≤ _
  calc ∫⁻ x in Ωᶜ, ‖T v x‖ₑ ∂volume
      ≤ (M_const * ENNReal.ofReal (r_Q ^ ε₀)) *
          ∫⁻ x in Ωᶜ, ENNReal.ofReal (dist x c_Q ^ (-((Module.finrank ℝ E : ℝ) + ε₀))) ∂volume :=
        (lintegral_mono_ae hpt_Ω).trans_eq (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
          ((continuous_id.dist continuous_const).measurable.pow_const _)))
    _ ≤ (M_const * ENNReal.ofReal (r_Q ^ ε₀)) *
          (((volume : Measure E) (ball 0 1) *
            ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E : ℝ) / (1 - (2 : ℝ) ^ (-ε₀)))) *
            ENNReal.ofReal (r_Q ^ (-ε₀))) := by
        gcongr; exact (lintegral_mono_set hΩ_sub).trans htail
    _ = ((volume : Measure E) (ball 0 1) *
          ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E : ℝ) / (1 - (2 : ℝ) ^ (-ε₀)))) *
          M_const := by
        calc (M_const * ENNReal.ofReal (r_Q ^ ε₀)) *
              (((volume : Measure E) (ball 0 1) *
                ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E : ℝ) / (1 - (2 : ℝ) ^ (-ε₀)))) *
                ENNReal.ofReal (r_Q ^ (-ε₀)))
            = ((volume : Measure E) (ball 0 1) *
                ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E : ℝ) / (1 - (2 : ℝ) ^ (-ε₀)))) *
                M_const * (ENNReal.ofReal (r_Q ^ ε₀) * ENNReal.ofReal (r_Q ^ (-ε₀))) := by ring
          _ = _ := by rw [hrQ_cancel, mul_one]
    _ = czBadOffConst (E := E) (d + 1) ε₀ * (A : ℝ≥0∞) * α ^ (d + 1) *
          volume (czSet (E := E) Q_in) := by
        dsimp [czBadOffConst, M_const, K_d, C_step, p]; ring

/-- Summing `setLIntegral_compl_enorm_update_czBadPiece_le` over `Q ∈ czCubes (g j₀) α` controls
the `L¹(Ωᶜ)` norm of any Boolean term `u_σ` having at least one bad slot `σ j₀ = false`. -/
private lemma setLIntegral_compl_enorm_czBad_term_le [Nontrivial E]
    {T : (Fin m → E → ℂ) → E → ℂ} {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ}
    {A B : ℝ≥0} {ε₀ : ℝ} {q : Fin m → ℝ} (hT : IsMultilinearCalderonZygmundOp T K A B ε₀ q)
    {g : Fin m → E → ℂ} (hg : ∀ k, g k ∈ boundedCompactSupportSubmodule (volume : Measure E))
    {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ∞) {σ : Fin m → Bool} {j₀ : Fin m} (hσ : σ j₀ = false)
    {u_σ : Fin m → E → ℂ} (hu_eq : u_σ = fun k ↦ if σ k then czGood (g k) α else czBad (g k) α)
    {Ω : Set E}
    (hΩ_eq : Ω = ⋃ k : Fin m, ⋃ P ∈ czCubes (g k) α, ball (czCenter P) (2 * czRadius P)) :
    ∫⁻ x in Ωᶜ, ‖T u_σ x‖ₑ ∂volume ≤
      czBadOffConst (E := E) m ε₀ * (A : ℝ≥0∞) * α ^ (m - 1) * (∫⁻ y, ‖g j₀ y‖ₑ ∂volume) := by
  have : Countable (czCubes (g j₀) α) := to_countable _
  have hu_bcs : ∀ k, u_σ k ∈ boundedCompactSupportSubmodule (volume : Measure E) := fun k ↦ by
    rw [hu_eq]; dsimp only; split_ifs
    exacts [czGood_mem_bcs (hg k) hα0 hαtop, czBad_mem_bcs (hg k) hα0 hαtop]
  have hupd_self : Function.update u_σ j₀ (czBad (g j₀) α) = u_σ := by
    ext k x; by_cases hk : k = j₀
    · rw [hk, Function.update_self, hu_eq]; simp [hσ]
    · simp [hk]
  have hae_tsum := ae_enorm_update_czBad_le_tsum hT hu_bcs j₀ (hg j₀) hα0 hαtop
  rw [hupd_self] at hae_tsum
  have hmeas_piece : ∀ Q : czCubes (g j₀) α,
      AEMeasurable (fun x ↦ ‖T (Function.update u_σ j₀ (czBadPiece (g j₀) Q.1)) x‖ₑ)
        (volume.restrict Ωᶜ) := fun Q ↦ by
    have hupd_bcs : ∀ k, Function.update u_σ j₀ (czBadPiece (g j₀) Q.1) k ∈
        boundedCompactSupportSubmodule (volume : Measure E) := fun k ↦ by
      by_cases hk : k = j₀
      · rw [hk, Function.update_self]; exact czBadPiece_mem_bcs (hg j₀) Q.1
      · simpa [hk] using hu_bcs k
    exact ((hT.2.2.2.1 _ hupd_bcs).eNorm).restrict
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hT.1
  calc ∫⁻ x in Ωᶜ, ‖T u_σ x‖ₑ ∂volume
      ≤ ∑' Q : czCubes (g j₀) α,
          ∫⁻ x in Ωᶜ, ‖T (Function.update u_σ j₀ (czBadPiece (g j₀) Q.1)) x‖ₑ ∂volume :=
        (lintegral_mono_ae (ae_restrict_of_ae hae_tsum)).trans_eq (lintegral_tsum hmeas_piece)
    _ ≤ ∑' Q : czCubes (g j₀) α,
          (czBadOffConst (E := E) m ε₀ * (A : ℝ≥0∞) * α ^ m) * volume (czSet (E := E) Q.1) :=
        tsum_le_tsum fun Q ↦
          setLIntegral_compl_enorm_update_czBadPiece_le hT hg hα0 hαtop σ j₀ Q.2 hu_eq hΩ_eq
    _ ≤ (czBadOffConst (E := E) m ε₀ * (A : ℝ≥0∞) * α ^ m) * ((∫⁻ y, ‖g j₀ y‖ₑ ∂volume) / α) := by
        rw [ENNReal.tsum_mul_left]; gcongr; exact tsum_volume_czSet_le (g j₀) hα0 hαtop
    _ = czBadOffConst (E := E) m ε₀ * (A : ℝ≥0∞) * α ^ (m - 1) * (∫⁻ y, ‖g j₀ y‖ₑ ∂volume) := by
        have hpow_m : α ^ m = α ^ (m - 1) * α := by
          conv_lhs => rw [← hm_eq]
          rw [pow_succ]
        rw [hpow_m, div_eq_mul_inv,
          show czBadOffConst (E := E) m ε₀ * (A : ℝ≥0∞) * (α ^ (m - 1) * α) *
            ((∫⁻ y, ‖g j₀ y‖ₑ ∂volume) * α⁻¹) =
            czBadOffConst (E := E) m ε₀ * (A : ℝ≥0∞) * α ^ (m - 1) * (∫⁻ y, ‖g j₀ y‖ₑ ∂volume) *
              (α * α⁻¹) by ring,
          ENNReal.mul_inv_cancel hα0 hαtop, mul_one]

/-- **Grafakos–Torres endpoint weak-type `(1, …, 1) → L^{1/m, ∞}` theorem**:
for `0 < m`, `0 < ε₀`, and `1 < q j`, there exists `C : ℝ≥0` (depending only on `m`, `E`, `ε₀`,
and `q`, and uniform in `A`, `B`, `T`, `K`, `f`, and `t`) such that every `m`-linear
Calderón–Zygmund operator `T` with constants `(A, B)` satisfies
`t ^ (m : ℝ)⁻¹ * volume {x | t < ‖T f x‖ₑ} ≤ C * ((A + B) * ∏ j, ∫⁻ y, ‖f j y‖ₑ) ^ (m : ℝ)⁻¹`
for all `f_j ∈ L_c^∞(E)` and `t : ℝ≥0∞`. -/
theorem IsMultilinearCalderonZygmundOp.exists_weakType_endpoint [Nontrivial E]
    (hm : 0 < m) (ε₀ : ℝ) {q : Fin m → ℝ} (hq : ∀ j, 1 < q j) :
    ∃ C : ℝ≥0, ∀ (A B : ℝ≥0) (T : (Fin m → E → ℂ) → E → ℂ)
      (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ),
      IsMultilinearCalderonZygmundOp T K A B ε₀ q →
      ∀ (f : Fin m → E → ℂ), (∀ j, f j ∈ boundedCompactSupportSubmodule (volume : Measure E)) →
      ∀ t : ℝ≥0∞,
        t ^ (m : ℝ)⁻¹ * volume {x : E | t < ‖T f x‖ₑ} ≤
          (C : ℝ≥0∞) * (((A : ℝ≥0∞) + B) * ∏ j : Fin m, ∫⁻ y, ‖f j y‖ₑ ∂volume) ^ (m : ℝ)⁻¹ := by
  set n := Module.finrank ℝ E
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hminv_pos : 0 < (m : ℝ)⁻¹ := inv_pos.mpr hm_real
  set q₀ : ℝ := (∑ j : Fin m, (q j)⁻¹)⁻¹
  have hq0_pos : 0 < q₀ :=
    inv_pos.mpr (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (zero_lt_one.trans (hq j)))
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
  set C_Ω : ℝ≥0∞ := (m : ℝ≥0∞) * (volume : Measure E) (ball 0 1) *
    ENNReal.ofReal ((2 * Real.sqrt n) ^ n)
  set C_good : ℝ≥0∞ := (2 ^ m : ℝ≥0∞) ^ q₀ * ((2 ^ n : ℝ≥0∞) ^ ((m : ℝ) - q₀⁻¹)) ^ q₀
  set C_tot : ℝ≥0∞ := C_Ω + C_good + (2 ^ m : ℝ≥0∞) * (2 ^ m : ℝ≥0∞) * czBadOffConst (E := E) m ε₀
  have hC_tot_lt : C_tot < ∞ := by
    have hCΩ_lt : C_Ω < ∞ :=
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_ne_top m).lt_top measure_ball_lt_top)
        ENNReal.ofReal_lt_top
    have hCgood_lt : C_good < ∞ :=
      ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0_pos.le (by finiteness))
        (ENNReal.rpow_lt_top_of_nonneg hq0_pos.le (ENNReal.rpow_ne_top_of_nonneg
          (by
            have hsum_lt : ∑ j : Fin m, (q j)⁻¹ < m := by
              calc ∑ j : Fin m, (q j)⁻¹
                  < ∑ _ : Fin m, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty
                    ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j _ ↦ inv_lt_one_of_one_lt₀ (hq j)
                _ = m := by simp
            have hq0_inv : q₀⁻¹ = ∑ j : Fin m, (q j)⁻¹ := inv_inv _
            linarith)
          (by finiteness)))
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hCΩ_lt, hCgood_lt⟩,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (by finiteness) (by finiteness))
        (czBadOffConst_lt_top m ε₀)⟩
  refine ⟨C_tot.toNNReal + 1, fun A B T K hT f hf t ↦ ?_⟩
  have hC_ge : C_tot ≤ ((C_tot.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hC_tot_lt.ne]; exact le_self_add
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [ENNReal.zero_rpow_of_pos hminv_pos]
  rcases eq_or_ne t ∞ with rfl | httop
  · simp
  set M_AB : ℝ≥0∞ := (A : ℝ≥0∞) + B
  rcases eq_or_ne M_AB 0 with hAB0 | hAB_pos
  · have hB0 : B = 0 := ENNReal.coe_eq_zero.mp (add_eq_zero.mp hAB0).2
    have hTf_zero : T f =ᵐ[volume] 0 := by
      have hlp := hT.2.2.2.2.2.2.2 f hf
      rw [hB0, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at hlp
      exact (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq0_pos).ne').mp hlp
    have hnull : volume {x : E | t < ‖T f x‖ₑ} = 0 := by
      refine measure_mono_null (fun x (hx : t < ‖T f x‖ₑ) ↦ ?_) (ae_iff.mp hTf_zero)
      intro h0; simp [h0] at hx
    simp [hnull]
  have hAB_top : M_AB ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩
  have hI_top : ∀ j, (∫⁻ y, ‖f j y‖ₑ ∂volume) ≠ ∞ := fun j ↦
    (hasFiniteIntegral_iff_eNorm.mp ((memLp_one_iff_integrable.mp
      (memLp_of_mem_boundedCompactSupportSubmodule (volume : Measure E) (hf j)
        one_ne_zero)).2)).ne
  by_cases hzero_j : ∃ j, (∫⁻ y, ‖f j y‖ₑ ∂volume) = 0
  · obtain ⟨j₀, hj₀⟩ := hzero_j
    have hfj0_ae : f j₀ =ᵐ[volume] 0 := by
      filter_upwards [(lintegral_eq_zero_iff'
        ((mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mp (hf j₀)).1.eNorm).mp hj₀]
        with y hy using eNorm_eq_zero.mp hy
    have elp0 : eLpNorm (f j₀) (ENNReal.ofReal (q j₀)) volume = 0 := by
      rw [eLpNorm_congr_ae hfj0_ae]; simp
    have hTf_zero : T f =ᵐ[volume] 0 := by
      have hlp := hT.2.2.2.2.2.2.2 f hf
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) elp0, mul_zero, nonpos_iff_eq_zero] at hlp
      exact (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq0_pos).ne').mp hlp
    have hnull : volume {x : E | t < ‖T f x‖ₑ} = 0 := by
      refine measure_mono_null (fun x (hx : t < ‖T f x‖ₑ) ↦ ?_) (ae_iff.mp hTf_zero)
      intro h0; simp [h0] at hx
    simp [hnull]
  push Not at hzero_j
  -- Unit-L¹ normalization: set `g j = (I j)⁻¹ • f j` so `∫⁻ ‖g j‖ₑ = 1`
  let c : Fin m → ℂ := fun j ↦ (((∫⁻ y, ‖f j y‖ₑ ∂volume).toReal : ℂ))⁻¹
  let g : Fin m → E → ℂ := fun j ↦ c j • f j
  have hg_bcs : ∀ j, g j ∈ boundedCompactSupportSubmodule (volume : Measure E) :=
    fun j ↦ Submodule.smul_mem _ (c j) (hf j)
  have hg_l1 : ∀ j, ∫⁻ y, ‖g j y‖ₑ ∂volume = 1 := fun j ↦ by
    set r : ℝ := (∫⁻ y, ‖f j y‖ₑ ∂volume).toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos (hzero_j j) (hI_top j)
    have hpt : ∀ y, ‖g j y‖ₑ = ENNReal.ofReal r⁻¹ * ‖f j y‖ₑ := fun y ↦ by
      change ‖c j * f j y‖ₑ = _
      rw [eNorm_mul]
      congr 1
      dsimp [c]
      rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        ENNReal.ofReal_inv_of_pos hr_pos, ← ENNReal.ofReal_inv_of_pos hr_pos]
    simp_rw [hpt]
    rw [lintegral_const_mul'' _
      ((mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mp (hf j)).1.eNorm,
      ENNReal.ofReal_inv_of_pos hr_pos, ENNReal.ofReal_toReal (hI_top j),
      ENNReal.inv_mul_cancel (hzero_j j) (hI_top j)]
  set P_I : ℝ≥0∞ := ∏ j : Fin m, ∫⁻ y, ‖f j y‖ₑ ∂volume
  have hPI_pos : P_I ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hzero_j j
  have hPI_top : P_I ≠ ∞ := ENNReal.prod_ne_top fun j _ ↦ hI_top j
  let c_inv : Fin m → ℂ := fun j ↦ ((∫⁻ y, ‖f j y‖ₑ ∂volume).toReal : ℂ)
  have hf_eq : f = fun j ↦ c_inv j • g j := by
    ext j y
    have hr_ne : ((∫⁻ z, ‖f j z‖ₑ ∂volume).toReal : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos (hzero_j j) (hI_top j)).ne'
    change f j y = c_inv j * (c j * f j y)
    dsimp [c_inv, c]; rw [← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
  have hae_hom : T f =ᵐ[volume] (∏ j : Fin m, c_inv j) • T g := by
    rw [hf_eq]; exact hT.ae_eq_smul_prod c_inv hg_bcs
  have hprod_cinv : ‖∏ j : Fin m, c_inv j‖ₑ = P_I := by
    rw [enorm_prod_complex]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp [c_inv]
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hI_top j)]
  set lam : ℝ≥0∞ := t / P_I
  have hlam_pos : lam ≠ 0 := ENNReal.div_ne_zero.mpr ⟨ht0, hPI_top⟩
  have hlam_top : lam ≠ ∞ := ENNReal.div_ne_top httop hPI_pos
  have hmeas_eq : volume {x : E | t < ‖T f x‖ₑ} = volume {x : E | lam < ‖T g x‖ₑ} := by
    refine measure_congr ?_
    filter_upwards [hae_hom] with x hx
    rw [hx, Pi.smul_apply, eNorm_smul, hprod_cinv, mul_comm P_I]
    exact (ENNReal.div_lt_iff (.inl hPI_pos) (.inl hPI_top)).symm
  -- Choose Calderón–Zygmund height `α = (lam / M_AB) ^ (1 / m)`
  let α : ℝ≥0∞ := (lam / M_AB) ^ (m : ℝ)⁻¹
  have hratio_pos : lam / M_AB ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hlam_pos, hAB_top⟩
  have hratio_top : lam / M_AB ≠ ∞ := ENNReal.div_ne_top hlam_top hAB_pos
  have hα0 : α ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hratio_pos) hratio_top).ne'
  have hαtop : α ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hminv_pos.le hratio_top
  have hα_pow_m : α ^ m = lam / M_AB := by
    dsimp [α]; rw [← ENNReal.rpow_natCast _ m, ← ENNReal.rpow_mul, inv_mul_cancel₀ hm_real.ne',
      ENNReal.rpow_one]
  let Ω : Set E := ⋃ k : Fin m, ⋃ P ∈ czCubes (g k) α, ball (czCenter P) (2 * czRadius P)
  have hΩ_meas : MeasurableSet Ω := MeasurableSet.iUnion fun k ↦
    MeasurableSet.biUnion (to_countable _) fun P _ ↦ isOpen_ball.measurableSet
  -- 1. Measure of `Ω`
  have hvol_Ω : volume Ω ≤ C_Ω / α := by
    calc volume Ω
        ≤ ∑ k : Fin m, volume (⋃ P ∈ czCubes (g k) α, ball (czCenter P) (2 * czRadius P)) :=
          measure_iUnion_fintype_le volume _
      _ ≤ ∑ k : Fin m,
            (volume : Measure E) (ball 0 1) * ENNReal.ofReal ((2 * Real.sqrt n) ^ n) *
              ((∫⁻ y, ‖g k y‖ₑ ∂volume) / α) :=
          Finset.sum_le_sum fun k _ ↦ volume_biUnion_dilated_czBall_le (g k) hα0 hαtop
      _ = C_Ω / α := by
          simp_rw [hg_l1, div_eq_mul_inv]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [C_Ω]; ring
  -- 2. All-good term `σ_top = fun _ ↦ true`
  let g_good : Fin m → E → ℂ := fun k ↦ czGood (g k) α
  have hgood_bcs : ∀ k, g_good k ∈ boundedCompactSupportSubmodule (volume : Measure E) :=
    fun k ↦ czGood_mem_bcs (hg_bcs k) hα0 hαtop
  have hgood_meas : volume {x : E | lam / (2 ^ m : ℝ≥0∞) ≤ ‖T g_good x‖ₑ} ≤ C_good / α := by
    have hq0_ne0 : ENNReal.ofReal q₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hq0_pos).ne'
    have hε_pos : lam / (2 ^ m : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hlam_pos, by finiteness⟩
    have hε_top : lam / (2 ^ m : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top hlam_top (by finiteness)
    have hcheb := meas_ge_le_mul_pow_eLpNorm_eNorm (volume : Measure E) hq0_ne0
      ENNReal.ofReal_ne_top (f := T g_good) hε_pos (fun htop ↦ absurd htop hε_top)
    rw [ENNReal.toReal_ofReal hq0_pos.le] at hcheb
    have heLp_good : eLpNorm (T g_good) (ENNReal.ofReal q₀) volume ≤
        M_AB * (2 ^ n : ℝ≥0∞) ^ ((m : ℝ) - q₀⁻¹) * α ^ ((m : ℝ) - q₀⁻¹) := by
      have hprod_le : ∏ k : Fin m, eLpNorm (g_good k) (ENNReal.ofReal (q k)) volume ≤
          ∏ k : Fin m, (2 ^ n * α) ^ (1 - (q k)⁻¹) :=
        Finset.prod_le_prod fun k _ ↦ by
          simpa [g_good, hg_l1 k, n] using eLpNorm_czGood_le (hg_bcs k) hα0 (hq k)
      have hprod_eq : (∏ k : Fin m, (2 ^ n * α) ^ (1 - (q k)⁻¹)) =
          (2 ^ n : ℝ≥0∞) ^ ((m : ℝ) - q₀⁻¹) * α ^ ((m : ℝ) - q₀⁻¹) := by
        have hbase0 : (2 ^ n : ℝ≥0∞) * α ≠ 0 := mul_ne_zero (by positivity) hα0
        have hbasetop : (2 ^ n : ℝ≥0∞) * α ≠ ∞ := ENNReal.mul_ne_top (by finiteness) hαtop
        have hrpow_sum : ∀ s : Finset (Fin m),
            (∏ k ∈ s, ((2 ^ n : ℝ≥0∞) * α) ^ (1 - (q k)⁻¹)) =
              ((2 ^ n : ℝ≥0∞) * α) ^ (∑ k ∈ s, (1 - (q k)⁻¹)) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
                ENNReal.rpow_add _ _ hbase0 hbasetop]
        have hsum_exp : ∑ k : Fin m, (1 - (q k)⁻¹) = (m : ℝ) - q₀⁻¹ := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_one, inv_inv]
        have hpos_exp : 0 ≤ (m : ℝ) - q₀⁻¹ := by
          rw [← hsum_exp]
          exact Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀ (hq k).le)
        rw [hrpow_sum Finset.univ, hsum_exp, ENNReal.mul_rpow_of_nonneg _ _ hpos_exp]
      calc eLpNorm (T g_good) (ENNReal.ofReal q₀) volume
          ≤ (B : ℝ≥0∞) * ∏ k : Fin m, eLpNorm (g_good k) (ENNReal.ofReal (q k)) volume :=
            hT.2.2.2.2.2.2.2 g_good hgood_bcs
        _ ≤ M_AB * ((2 ^ n : ℝ≥0∞) ^ ((m : ℝ) - q₀⁻¹) * α ^ ((m : ℝ) - q₀⁻¹)) :=
            mul_le_mul le_add_self (hprod_le.trans_eq hprod_eq) zero_le zero_le
        _ = M_AB * (2 ^ n : ℝ≥0∞) ^ ((m : ℝ) - q₀⁻¹) * α ^ ((m : ℝ) - q₀⁻¹) := by ring
    calc volume {x : E | lam / (2 ^ m : ℝ≥0∞) ≤ ‖T g_good x‖ₑ}
        ≤ (lam / (2 ^ m : ℝ≥0∞))⁻¹ ^ q₀ *
            (M_AB * (2 ^ n : ℝ≥0∞) ^ ((m : ℝ) - q₀⁻¹) * α ^ ((m : ℝ) - q₀⁻¹)) ^ q₀ :=
          hcheb.trans (by gcongr)
      _ = C_good / α := by
          have hinv_div : (lam / (2 ^ m : ℝ≥0∞))⁻¹ = (2 ^ m : ℝ≥0∞) * lam⁻¹ := by
            rw [ENNReal.inv_div (.inr (by finiteness)) (.inr hlam_pos), div_eq_mul_inv]
          have hlam_eq : lam = M_AB * α ^ (m : ℝ) := by
            rw [ENNReal.rpow_natCast, hα_pow_m, ENNReal.mul_div_cancel hAB_pos hAB_top]
          have hlam_inv : lam⁻¹ = M_AB⁻¹ * (α ^ (m : ℝ))⁻¹ := by
            rw [hlam_eq, ENNReal.mul_inv (.inl hAB_pos) (.inl hAB_top)]
          rw [hinv_div, hlam_inv, ENNReal.mul_rpow_of_nonneg _ _ hq0_pos.le,
            ENNReal.mul_rpow_of_nonneg _ _ hq0_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hq0_pos.le,
            ENNReal.mul_rpow_of_nonneg _ _ hq0_pos.le, ← ENNReal.rpow_neg α, ← ENNReal.rpow_mul α,
            ← ENNReal.rpow_mul α]
          have hexp1 : -(m : ℝ) * q₀ = -(m * q₀) := by ring
          have hexp2 : ((m : ℝ) - q₀⁻¹) * q₀ = m * q₀ - 1 := by
            rw [sub_mul, inv_mul_cancel₀ hq0_pos.ne']
          rw [hexp1, hexp2]
          have hM_cancel : (M_AB⁻¹) ^ q₀ * M_AB ^ q₀ = 1 := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0_pos.le,
              ENNReal.inv_mul_cancel hAB_pos hAB_top, ENNReal.one_rpow]
          have hα_combine : α ^ (-(m * q₀)) * α ^ (m * q₀ - 1) = α⁻¹ := by
            rw [← ENNReal.rpow_add _ _ hα0 hαtop, show -(m * q₀) + (m * q₀ - 1) = -1 by ring,
              ENNReal.rpow_neg_one]
          dsimp [C_good]; rw [div_eq_mul_inv]
          calc (2 ^ m : ℝ≥0∞) ^ q₀ * ((M_AB⁻¹) ^ q₀ * α ^ (-(m * q₀))) *
                (M_AB ^ q₀ * ((2 ^ n : ℝ≥0∞) ^ ((m : ℝ) - q₀⁻¹)) ^ q₀ * α ^ (m * q₀ - 1))
              = (2 ^ m : ℝ≥0∞) ^ q₀ * ((2 ^ n : ℝ≥0∞) ^ ((m : ℝ) - q₀⁻¹)) ^ q₀ *
                  ((M_AB⁻¹) ^ q₀ * M_AB ^ q₀) * (α ^ (-(m * q₀)) * α ^ (m * q₀ - 1)) := by ring
            _ = _ := by rw [hM_cancel, hα_combine, mul_one]
  -- 3. Each bad term `σ ≠ (fun _ ↦ true)` on `Ωᶜ`
  let u_term : (Fin m → Bool) → Fin m → E → ℂ :=
    fun σ k ↦ if σ k then czGood (g k) α else czBad (g k) α
  have hbad_meas : ∀ σ : Fin m → Bool, σ ≠ (fun _ ↦ true) →
      volume ({x : E | lam / (2 ^ m : ℝ≥0∞) ≤ ‖T (u_term σ) x‖ₑ} ∩ Ωᶜ) ≤
        ((2 ^ m : ℝ≥0∞) * czBadOffConst (E := E) m ε₀) / α := fun σ hσ_ne ↦ by
    have hex_false : ∃ j₀ : Fin m, σ j₀ = false := by
      by_contra hall; push Not at hall
      exact hσ_ne (funext fun k ↦ Bool.eq_false_iff.not_left.mp (hall k))
    obtain ⟨j₀, hj₀⟩ := hex_false
    have hu_bcs : ∀ k, u_term σ k ∈ boundedCompactSupportSubmodule (volume : Measure E) :=
      fun k ↦ by
        dsimp [u_term]; split_ifs
        exacts [czGood_mem_bcs (hg_bcs k) hα0 hαtop, czBad_mem_bcs (hg_bcs k) hα0 hαtop]
    have hε_pos : lam / (2 ^ m : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hlam_pos, by finiteness⟩
    have hε_top : lam / (2 ^ m : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top hlam_top (by finiteness)
    have hmarkov : (volume.restrict Ωᶜ) {x : E | lam / (2 ^ m : ℝ≥0∞) ≤ ‖T (u_term σ) x‖ₑ} ≤
        (∫⁻ x in Ωᶜ, ‖T (u_term σ) x‖ₑ ∂volume) / (lam / (2 ^ m : ℝ≥0∞)) :=
      meas_ge_le_lintegral_div ((hT.2.2.2.1 _ hu_bcs).eNorm).restrict hε_pos hε_top
    rw [Measure.restrict_apply' hΩ_meas.compl] at hmarkov
    have hl1_bad := setLIntegral_compl_enorm_czBad_term_le hT hg_bcs hα0 hαtop hj₀
      (u_σ := u_term σ) rfl (Ω := Ω) rfl
    rw [hg_l1 j₀, mul_one] at hl1_bad
    have hA_le : (A : ℝ≥0∞) ≤ M_AB := le_self_add
    have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hl1_M : ∫⁻ x in Ωᶜ, ‖T (u_term σ) x‖ₑ ∂volume ≤
        czBadOffConst (E := E) m ε₀ * M_AB * α ^ (m - 1) :=
      hl1_bad.trans (by gcongr)
    calc volume ({x : E | lam / (2 ^ m : ℝ≥0∞) ≤ ‖T (u_term σ) x‖ₑ} ∩ Ωᶜ)
        ≤ (czBadOffConst (E := E) m ε₀ * M_AB * α ^ (m - 1)) / (lam / (2 ^ m : ℝ≥0∞)) :=
          hmarkov.trans (ENNReal.div_le_div_right hl1_M _)
      _ = ((2 ^ m : ℝ≥0∞) * czBadOffConst (E := E) m ε₀) / α := by
          have hlam_eq : lam = M_AB * (α ^ (m - 1) * α) := by
            rw [← pow_succ, hm_eq, hα_pow_m, ENNReal.mul_div_cancel hAB_pos hAB_top]
          have hinv_div : (lam / (2 ^ m : ℝ≥0∞))⁻¹ = (2 ^ m : ℝ≥0∞) * lam⁻¹ := by
            rw [ENNReal.inv_div (.inr (by finiteness)) (.inr hlam_pos), div_eq_mul_inv]
          rw [div_eq_mul_inv, hinv_div, hlam_eq, ENNReal.mul_inv (.inl hAB_pos) (.inl hAB_top),
            ENNReal.mul_inv (.inl (pow_ne_zero _ hα0)) (.inl (ENNReal.pow_ne_top hαtop)),
            div_eq_mul_inv]
          calc czBadOffConst (E := E) m ε₀ * M_AB * α ^ (m - 1) *
                ((2 ^ m : ℝ≥0∞) * (M_AB⁻¹ * ((α ^ (m - 1))⁻¹ * α⁻¹)))
              = (2 ^ m : ℝ≥0∞) * czBadOffConst (E := E) m ε₀ * (M_AB * M_AB⁻¹) *
                  (α ^ (m - 1) * (α ^ (m - 1))⁻¹) * α⁻¹ := by ring
            _ = (2 ^ m : ℝ≥0∞) * czBadOffConst (E := E) m ε₀ * α⁻¹ := by
                rw [ENNReal.mul_inv_cancel hAB_pos hAB_top,
                  ENNReal.mul_inv_cancel (pow_ne_zero _ hα0) (ENNReal.pow_ne_top hαtop),
                  mul_one, mul_one]
  -- 4. Combine the `2^m`-term Boolean expansion `g k = czGood (g k) α + czBad (g k) α`
  have hg_sum : g = fun k ↦ czGood (g k) α + czBad (g k) α :=
    funext fun k ↦ funext fun y ↦ (czGood_add_czBad (g k) α y).symm
  have hae_bool : T g =ᵐ[volume] fun x ↦ ∑ σ : Fin m → Bool, T (u_term σ) x := by
    conv_lhs => rw [hg_sum]
    exact hT.ae_eq_sum_bool (fun k ↦ czGood_mem_bcs (hg_bcs k) hα0 hαtop)
      (fun k ↦ czBad_mem_bcs (hg_bcs k) hα0 hαtop)
  have hlevel_sub : ∀ᵐ x : E ∂volume, x ∈ {x : E | lam < ‖T g x‖ₑ} →
      x ∈ Ω ∪ ⋃ σ : Fin m → Bool, {y : E | lam / (2 ^ m : ℝ≥0∞) ≤ ‖T (u_term σ) y‖ₑ} := by
    filter_upwards [hae_bool] with x hx hlt
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl hxΩ
    · right
      by_contra hall
      simp only [mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hall
      have hle : ‖T g x‖ₑ ≤ lam := by
        calc ‖T g x‖ₑ
            ≤ ∑ σ : Fin m → Bool, ‖T (u_term σ) x‖ₑ := by rw [hx]; exact eNorm_sum_le _ _
          _ ≤ ∑ _ : Fin m → Bool, (lam / (2 ^ m : ℝ≥0∞)) :=
              Finset.sum_le_sum fun σ _ ↦ (hall σ).le
          _ = lam := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
                ENNReal.mul_div_cancel (by positivity) (by finiteness)]
      exact not_lt_of_ge hle hlt
  have hvol_lam : volume {x : E | lam < ‖T g x‖ₑ} ≤ C_tot / α := by
    have hsub_union : {x : E | lam < ‖T g x‖ₑ} ≤ᵐ[volume]
        (Ω ∪ ({y : E | lam / (2 ^ m : ℝ≥0∞) ≤ ‖T g_good y‖ₑ} ∪
          ⋃ σ ∈ (Finset.univ.erase (fun _ : Fin m ↦ true)),
            ({y : E | lam / (2 ^ m : ℝ≥0∞) ≤ ‖T (u_term σ) y‖ₑ} ∩ Ωᶜ))) := by
      filter_upwards [hlevel_sub] with x hx hmem
      rcases hx hmem with hxΩ | hxU
      · exact Or.inl hxΩ
      · by_cases hxΩ : x ∈ Ω
        · exact Or.inl hxΩ
        · obtain ⟨σ, hσ⟩ := mem_iUnion.mp hxU
          by_cases htop : σ = fun _ ↦ true
          · subst htop; exact Or.inr (Or.inl hσ)
          · exact Or.inr (Or.inr (mem_biUnion (Finset.mem_erase.mpr ⟨htop, Finset.mem_univ σ⟩)
              ⟨hσ, hxΩ⟩))
    calc volume {x : E | lam < ‖T g x‖ₑ}
        ≤ volume Ω + (volume {y : E | lam / (2 ^ m : ℝ≥0∞) ≤ ‖T g_good y‖ₑ} +
            ∑ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
              volume ({y : E | lam / (2 ^ m : ℝ≥0∞) ≤ ‖T (u_term σ) y‖ₑ} ∩ Ωᶜ)) :=
          (measure_mono_ae hsub_union).trans ((measure_union_le _ _).trans (add_le_add le_rfl
            ((measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _)))))
      _ ≤ C_Ω / α + (C_good / α +
            ∑ _ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
              ((2 ^ m : ℝ≥0∞) * czBadOffConst (E := E) m ε₀) / α) := by
          gcongr with σ hσ; exact hbad_meas σ (Finset.ne_of_mem_erase hσ)
      _ ≤ C_Ω / α + (C_good / α +
            (2 ^ m : ℝ≥0∞) * (((2 ^ m : ℝ≥0∞) * czBadOffConst (E := E) m ε₀) / α)) := by
          gcongr
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_left ?_ _
          have hcard : (Finset.univ.erase (fun _ : Fin m ↦ true)).card ≤ 2 ^ m :=
            (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (by simp)
          exact_mod_cast hcard
      _ = C_tot / α := by dsimp [C_tot]; simp_rw [div_eq_mul_inv]; ring
  -- 5. Multiply back by `t ^ (1 / m)` and un-normalize `lam = t / P_I`
  rw [hmeas_eq]
  have ht_rpow : t ^ (m : ℝ)⁻¹ * (C_tot / α) = C_tot * (M_AB * P_I) ^ (m : ℝ)⁻¹ := by
    have ht_eq : t = lam * P_I := (ENNReal.div_mul_cancel hPI_pos hPI_top).symm
    have hlam_eq : lam = M_AB * α ^ (m : ℝ) := by
      rw [ENNReal.rpow_natCast, hα_pow_m, ENNReal.mul_div_cancel hAB_pos hAB_top]
    have hα_rpow : (α ^ (m : ℝ)) ^ (m : ℝ)⁻¹ = α := by
      rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hm_real.ne', ENNReal.rpow_one]
    rw [ht_eq, hlam_eq, ENNReal.mul_rpow_of_nonneg _ _ hminv_pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ hminv_pos.le, hα_rpow, div_eq_mul_inv,
      ENNReal.mul_rpow_of_nonneg _ _ hminv_pos.le]
    calc M_AB ^ (m : ℝ)⁻¹ * α * P_I ^ (m : ℝ)⁻¹ * (C_tot * α⁻¹)
        = C_tot * (M_AB ^ (m : ℝ)⁻¹ * P_I ^ (m : ℝ)⁻¹) * (α * α⁻¹) := by ring
      _ = C_tot * (M_AB ^ (m : ℝ)⁻¹ * P_I ^ (m : ℝ)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hα0 hαtop, mul_one]
  calc t ^ (m : ℝ)⁻¹ * volume {x : E | lam < ‖T g x‖ₑ}
      ≤ t ^ (m : ℝ)⁻¹ * (C_tot / α) := by gcongr
    _ = C_tot * (M_AB * P_I) ^ (m : ℝ)⁻¹ := ht_rpow
    _ ≤ ((C_tot.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) * (M_AB * P_I) ^ (m : ℝ)⁻¹ := by gcongr

/-- **Kolmogorov's inequality on finite-measure sets** for multilinear Calderón–Zygmund operators
(`0 < r < (m : ℝ)⁻¹`): on any set `S` of finite volume, `∫⁻ z in S, ‖T g z‖ₑ ^ r` is
controlled by `volume S ^ (1 - m * r) * ((A + B) * ∏ j, ∫⁻ y, ‖g j y‖ₑ) ^ r`. -/
theorem IsMultilinearCalderonZygmundOp.exists_setLIntegral_enorm_rpow_le [Nontrivial E]
    (hm : 0 < m) (ε₀ : ℝ) {q : Fin m → ℝ} (hq : ∀ j, 1 < q j)
    {r : ℝ} (hr : 0 < r) (hrm : r < (m : ℝ)⁻¹) :
    ∃ C : ℝ≥0, ∀ (A B : ℝ≥0) (T : (Fin m → E → ℂ) → E → ℂ)
      (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ),
      IsMultilinearCalderonZygmundOp T K A B ε₀ q →
      ∀ (g : Fin m → E → ℂ), (∀ j, g j ∈ boundedCompactSupportSubmodule (volume : Measure E)) →
      ∀ {S : Set E}, volume S ≠ ∞ →
        ∫⁻ z in S, ‖T g z‖ₑ ^ r ∂volume ≤
          (C : ℝ≥0∞) * volume S ^ (1 - (m : ℝ) * r) *
            (((A : ℝ≥0∞) + B) * ∏ j : Fin m, ∫⁻ y, ‖g j y‖ₑ ∂volume) ^ r := by
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨C_wt, hC_wt⟩ := IsMultilinearCalderonZygmundOp.exists_weakType_endpoint
    (E := E) hm ε₀ hq
  set C_kol : ℝ≥0∞ := ENNReal.ofReal r *
    (ENNReal.ofReal (1 / r) + (C_wt : ℝ≥0∞) * ENNReal.ofReal (1 / ((m : ℝ)⁻¹ - r)))
  have hC_kol_lt : C_kol < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top⟩)
  refine ⟨C_kol.toNNReal + 1, fun A B T K hT g hg {S} hS_top ↦ ?_⟩
  have hC_ge : C_kol ≤ ((C_kol.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hC_kol_lt.ne]; exact le_self_add
  rcases eq_or_ne (volume S) 0 with hS0 | hS_pos
  · simp [Measure.restrict_eq_zero.mpr hS0]
  let M_prod : ℝ≥0∞ := ((A : ℝ≥0∞) + B) * ∏ j : Fin m, ∫⁻ y, ‖g j y‖ₑ ∂volume
  have hM_top : M_prod ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩)
      (ENNReal.prod_ne_top fun j _ ↦
        (hasFiniteIntegral_iff_eNorm.mp ((memLp_one_iff_integrable.mp
          (memLp_of_mem_boundedCompactSupportSubmodule (volume : Measure E) (hg j)
            one_ne_zero)).2)).ne)
  rcases eq_or_ne M_prod 0 with hM0 | hM_pos
  · have hwt0 := hC_wt A B T K hT g hg
    have hae0 : ∀ᵐ z : E ∂volume, ‖T g z‖ₑ = 0 := by
      have hnull_n : ∀ k : ℕ, volume {z : E | ((k : ℝ≥0∞) + 1)⁻¹ < ‖T g z‖ₑ} = 0 := fun k ↦ by
        have hpos : ((k : ℝ≥0∞) + 1)⁻¹ ^ (m : ℝ)⁻¹ ≠ 0 :=
          (ENNReal.rpow_pos (ENNReal.inv_pos.mpr (by finiteness))
            (ENNReal.inv_ne_top.mpr (by simp))).ne'
        have h : ((k : ℝ≥0∞) + 1)⁻¹ ^ (m : ℝ)⁻¹ *
            volume {x : E | ((k : ℝ≥0∞) + 1)⁻¹ < ‖T g x‖ₑ} ≤
            (C_wt : ℝ≥0∞) * M_prod ^ (m : ℝ)⁻¹ := hwt0 ((k : ℝ≥0∞) + 1)⁻¹
        rw [hM0, ENNReal.zero_rpow_of_pos (inv_pos.mpr hm_real), mul_zero,
          nonpos_iff_eq_zero, mul_eq_zero] at h
        exact h.resolve_left hpos
      have hpos_set : {z : E | ¬ ‖T g z‖ₑ = 0} =
          ⋃ k : ℕ, {z : E | ((k : ℝ≥0∞) + 1)⁻¹ < ‖T g z‖ₑ} := by
        ext z; simp only [Set.mem_ofPred_eq, mem_iUnion, ← pos_iff_ne_zero]
        refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ lt_of_le_of_lt zero_le hk⟩
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hz.ne'
        exact ⟨n, (ENNReal.inv_le_inv.mpr le_self_add).trans_lt hn⟩
      rw [ae_iff, hpos_set]; exact measure_iUnion_null hnull_n
    have hint0 : ∫⁻ z in S, ‖T g z‖ₑ ^ r ∂volume = 0 :=
      (lintegral_congr_ae (by filter_upwards [ae_restrict_of_ae hae0] with z hz
                              simp [hz, ENNReal.zero_rpow_of_pos hr])).trans lintegral_zero
    simp [hint0]
  -- Layer-cake split at threshold `Λ := (M_prod / volume S ^ m).toReal`
  rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (volume.restrict S)
    ((hT.2.2.2.1 g hg).eNorm).restrict hr]
  let Λ_enn : ℝ≥0∞ := M_prod / volume S ^ (m : ℝ)
  have hΛ_pos_enn : Λ_enn ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨hM_pos, ENNReal.rpow_ne_top_of_nonneg hm_real.le hS_top⟩
  have hΛ_top_enn : Λ_enn ≠ ∞ :=
    ENNReal.div_ne_top hM_top (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hS_pos) hS_top).ne'
  let Λ : ℝ := Λ_enn.toReal
  have hΛ_pos : 0 < Λ := ENNReal.toReal_pos hΛ_pos_enn hΛ_top_enn
  have hΛ_ofReal : ENNReal.ofReal Λ = Λ_enn := ENNReal.ofReal_toReal hΛ_top_enn
  rw [(Ioc_union_Ioi_eq_Ioi hΛ_pos.le).symm, lintegral_union measurableSet_Ioi
    (Ioc_disjoint_Ioi le_rfl)]
  have hlow : ∫⁻ t in Ioc 0 Λ,
      (volume.restrict S) {z : E | ENNReal.ofReal t < ‖T g z‖ₑ} *
        ENNReal.ofReal (t ^ (r - 1)) ∂volume ≤
      volume S * ENNReal.ofReal (1 / r) * Λ_enn ^ r := by
    calc ∫⁻ t in Ioc 0 Λ,
          (volume.restrict S) {z : E | ENNReal.ofReal t < ‖T g z‖ₑ} *
            ENNReal.ofReal (t ^ (r - 1)) ∂volume
        ≤ ∫⁻ t in Ioc 0 Λ, volume S * ENNReal.ofReal (t ^ (r - 1)) ∂volume :=
          setLIntegral_mono (measurable_const.mul (by fun_prop)) fun t _ ↦
            mul_le_mul_left ((measure_mono (subset_univ _)).trans_eq
              (Measure.restrict_apply_univ S)) _
      _ = volume S * ∫⁻ t in Ioo 0 Λ, ENNReal.ofReal (t ^ (r - 1)) ∂volume := by
          rw [lintegral_const_mul _ (by fun_prop), setLIntegral_congr Ioo_ae_eq_Ioc.symm]
      _ = volume S * ENNReal.ofReal (1 / r) * Λ_enn ^ r := by
          rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hΛ_pos.le, sub_add_cancel,
            show Λ ^ r / r = (1 / r) * Λ ^ r by ring, ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_pos hΛ_pos, hΛ_ofReal, mul_assoc]
  have hhigh : ∫⁻ t in Ioi Λ,
      (volume.restrict S) {z : E | ENNReal.ofReal t < ‖T g z‖ₑ} *
        ENNReal.ofReal (t ^ (r - 1)) ∂volume ≤
      (C_wt : ℝ≥0∞) * M_prod ^ (m : ℝ)⁻¹ *
        ENNReal.ofReal (1 / ((m : ℝ)⁻¹ - r)) * Λ_enn ^ (r - (m : ℝ)⁻¹) := by
    have hpt_high : ∀ t ∈ Ioi Λ,
        (volume.restrict S) {z : E | ENNReal.ofReal t < ‖T g z‖ₑ} *
          ENNReal.ofReal (t ^ (r - 1)) ≤
        ((C_wt : ℝ≥0∞) * M_prod ^ (m : ℝ)⁻¹) *
          ENNReal.ofReal (t ^ (r - (m : ℝ)⁻¹ - 1)) := fun t (ht : Λ < t) ↦ by
      have ht_pos : 0 < t := hΛ_pos.trans ht
      have hwt := hC_wt A B T K hT g hg (ENNReal.ofReal t)
      have ht_rpow_pos : ENNReal.ofReal t ^ (m : ℝ)⁻¹ ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ht_pos) ENNReal.ofReal_ne_top).ne'
      have ht_rpow_top : ENNReal.ofReal t ^ (m : ℝ)⁻¹ ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hm_real.le) ENNReal.ofReal_ne_top
      have hmeas_le : (volume.restrict S) {z : E | ENNReal.ofReal t < ‖T g z‖ₑ} ≤
          ((C_wt : ℝ≥0∞) * M_prod ^ (m : ℝ)⁻¹) * ENNReal.ofReal (t ^ (-(m : ℝ)⁻¹)) := by
        calc (volume.restrict S) {z : E | ENNReal.ofReal t < ‖T g z‖ₑ}
            ≤ volume {z : E | ENNReal.ofReal t < ‖T g z‖ₑ} := Measure.restrict_le_self _
          _ ≤ ((C_wt : ℝ≥0∞) * M_prod ^ (m : ℝ)⁻¹) / (ENNReal.ofReal t ^ (m : ℝ)⁻¹) :=
              (ENNReal.le_div_iff_mul_le (.inl ht_rpow_pos) (.inl ht_rpow_top)).mpr
                (by rw [mul_comm]; exact hwt)
          _ = ((C_wt : ℝ≥0∞) * M_prod ^ (m : ℝ)⁻¹) * ENNReal.ofReal (t ^ (-(m : ℝ)⁻¹)) := by
              rw [div_eq_mul_inv, ← ENNReal.rpow_neg, ← ENNReal.ofReal_rpow_of_pos ht_pos]
      refine (mul_le_mul_left hmeas_le _).trans_eq ?_
      rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht_pos,
        show -(m : ℝ)⁻¹ + (r - 1) = r - (m : ℝ)⁻¹ - 1 by ring]
    calc ∫⁻ t in Ioi Λ,
          (volume.restrict S) {z : E | ENNReal.ofReal t < ‖T g z‖ₑ} *
            ENNReal.ofReal (t ^ (r - 1)) ∂volume
        ≤ ((C_wt : ℝ≥0∞) * M_prod ^ (m : ℝ)⁻¹) *
            ∫⁻ t in Ioi Λ, ENNReal.ofReal (t ^ (r - (m : ℝ)⁻¹ - 1)) ∂volume :=
          (setLIntegral_mono (measurable_const.mul (by fun_prop)) hpt_high).trans_eq
            (lintegral_const_mul _ (by fun_prop))
      _ = (C_wt : ℝ≥0∞) * M_prod ^ (m : ℝ)⁻¹ *
            ENNReal.ofReal (1 / ((m : ℝ)⁻¹ - r)) * Λ_enn ^ (r - (m : ℝ)⁻¹) := by
          rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hΛ_pos, sub_add_cancel]
          have hdiv : -Λ ^ (r - (m : ℝ)⁻¹) / (r - (m : ℝ)⁻¹) =
              (1 / ((m : ℝ)⁻¹ - r)) * Λ ^ (r - (m : ℝ)⁻¹) := by
            have h1 : r - (m : ℝ)⁻¹ = -((m : ℝ)⁻¹ - r) := by ring
            conv_lhs => arg 2; rw [h1]
            rw [neg_div_neg_eq, one_div, div_eq_inv_mul]
          rw [hdiv, ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_pos hΛ_pos, hΛ_ofReal]; ring
  have h_alg1 : volume S * Λ_enn ^ r = volume S ^ (1 - (m : ℝ) * r) * M_prod ^ r := by
    have hdiv_rpow : Λ_enn ^ r = M_prod ^ r * (volume S ^ (m : ℝ)) ^ (-r) := by
      dsimp [Λ_enn]; rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.inv_rpow,
        ← ENNReal.rpow_neg]
    rw [hdiv_rpow, ← ENNReal.rpow_mul,
      show volume S * (M_prod ^ r * volume S ^ ((m : ℝ) * (-r))) =
        (volume S ^ (1 : ℝ) * volume S ^ (-(m : ℝ) * r)) * M_prod ^ r by
        rw [ENNReal.rpow_one, show (m : ℝ) * (-r) = -(m : ℝ) * r by ring]; ring,
      ← ENNReal.rpow_add _ _ hS_pos hS_top, sub_eq_add_neg, neg_mul]
  have h_alg2 : M_prod ^ (m : ℝ)⁻¹ * Λ_enn ^ (r - (m : ℝ)⁻¹) =
      volume S ^ (1 - (m : ℝ) * r) * M_prod ^ r := by
    have hΛ_eq : Λ_enn = M_prod * volume S ^ (-(m : ℝ)) := by
      dsimp [Λ_enn]; rw [div_eq_mul_inv, ← ENNReal.rpow_neg]
    have hvol_neg_ne0 : volume S ^ (-(m : ℝ)) ≠ 0 := by
      rw [ENNReal.rpow_neg]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.rpow_ne_top_of_nonneg hm_real.le hS_top)
    have h1 : Λ_enn ^ (r - (m : ℝ)⁻¹) =
        M_prod ^ (r - (m : ℝ)⁻¹) * (volume S ^ (-(m : ℝ))) ^ (r - (m : ℝ)⁻¹) := by
      rw [hΛ_eq, ENNReal.mul_rpow_of_ne_zero hM_pos hvol_neg_ne0]
    have hexp_m : -(m : ℝ) * (r - (m : ℝ)⁻¹) = 1 - (m : ℝ) * r := by
      linear_combination (mul_inv_cancel₀ hm_real.ne' : (m : ℝ) * (m : ℝ)⁻¹ = 1)
    rw [h1, ← ENNReal.rpow_mul, hexp_m,
      show M_prod ^ (m : ℝ)⁻¹ * (M_prod ^ (r - (m : ℝ)⁻¹) * volume S ^ (1 - (m : ℝ) * r)) =
        volume S ^ (1 - (m : ℝ) * r) * (M_prod ^ (m : ℝ)⁻¹ * M_prod ^ (r - (m : ℝ)⁻¹)) by ring,
      ← ENNReal.rpow_add _ _ hM_pos hM_top, add_sub_cancel]
  calc ENNReal.ofReal r *
        ((∫⁻ t in Ioc 0 Λ,
            (volume.restrict S) {z : E | ENNReal.ofReal t < ‖T g z‖ₑ} *
              ENNReal.ofReal (t ^ (r - 1)) ∂volume) +
          ∫⁻ t in Ioi Λ,
            (volume.restrict S) {z : E | ENNReal.ofReal t < ‖T g z‖ₑ} *
              ENNReal.ofReal (t ^ (r - 1)) ∂volume)
      ≤ ENNReal.ofReal r *
          (volume S * ENNReal.ofReal (1 / r) * Λ_enn ^ r +
            (C_wt : ℝ≥0∞) * M_prod ^ (m : ℝ)⁻¹ *
              ENNReal.ofReal (1 / ((m : ℝ)⁻¹ - r)) * Λ_enn ^ (r - (m : ℝ)⁻¹)) := by gcongr
    _ = C_kol * volume S ^ (1 - (m : ℝ) * r) * M_prod ^ r := by
        have h1' : volume S * ENNReal.ofReal (1 / r) * Λ_enn ^ r =
            ENNReal.ofReal (1 / r) * (volume S * Λ_enn ^ r) := by ring
        have h2' : (C_wt : ℝ≥0∞) * M_prod ^ (m : ℝ)⁻¹ *
              ENNReal.ofReal (1 / ((m : ℝ)⁻¹ - r)) * Λ_enn ^ (r - (m : ℝ)⁻¹) =
            ((C_wt : ℝ≥0∞) * ENNReal.ofReal (1 / ((m : ℝ)⁻¹ - r))) *
              (M_prod ^ (m : ℝ)⁻¹ * Λ_enn ^ (r - (m : ℝ)⁻¹)) := by ring
        rw [h1', h2', h_alg1, h_alg2]; dsimp [C_kol]; ring
    _ ≤ ((C_kol.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) * volume S ^ (1 - (m : ℝ) * r) * M_prod ^ r := by
        gcongr

/-- **Kolmogorov's inequality on Euclidean balls**: for `0 < m`,
`0 < r < (m : ℝ)⁻¹`, and `0 < R`,
`∫⁻ z in ball x R, ‖T g z‖ₑ ^ r` is bounded by
`C * volume (ball x R) * ((A + B) * ∏ j, (volume (ball x R))⁻¹ * ∫⁻ y, ‖g j y‖ₑ) ^ r`. -/
theorem IsMultilinearCalderonZygmundOp.exists_setLIntegral_ball_enorm_rpow_le [Nontrivial E]
    (hm : 0 < m) (ε₀ : ℝ) {q : Fin m → ℝ} (hq : ∀ j, 1 < q j)
    {r : ℝ} (hr : 0 < r) (hrm : r < (m : ℝ)⁻¹) :
    ∃ C : ℝ≥0, ∀ (A B : ℝ≥0) (T : (Fin m → E → ℂ) → E → ℂ)
      (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ),
      IsMultilinearCalderonZygmundOp T K A B ε₀ q →
      ∀ (g : Fin m → E → ℂ), (∀ j, g j ∈ boundedCompactSupportSubmodule (volume : Measure E)) →
      ∀ (x : E) {R : ℝ}, 0 < R →
        ∫⁻ z in ball x R, ‖T g z‖ₑ ^ r ∂volume ≤
          (C : ℝ≥0∞) * volume (ball x R) *
            (((A : ℝ≥0∞) + B) *
              ∏ j : Fin m, ((volume (ball x R))⁻¹ * ∫⁻ y, ‖g j y‖ₑ ∂volume)) ^ r := by
  obtain ⟨C, hC⟩ := IsMultilinearCalderonZygmundOp.exists_setLIntegral_enorm_rpow_le
    (E := E) hm ε₀ hq hr hrm
  refine ⟨C, fun A B T K hT g hg x {R} hR ↦ ?_⟩
  have hB_pos : (volume : Measure E) (ball x R) ≠ 0 := (Metric.measure_ball_pos volume x hR).ne'
  have hB_top : (volume : Measure E) (ball x R) ≠ ∞ := measure_ball_lt_top.ne
  have hkol := hC A B T K hT g hg hB_top
  have hprod_inv : (∏ j : Fin m, ((volume (ball x R))⁻¹ * ∫⁻ y, ‖g j y‖ₑ ∂volume)) =
      ((volume (ball x R))⁻¹) ^ m * ∏ j : Fin m, ∫⁻ y, ‖g j y‖ₑ ∂volume := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hvol_eq : volume (ball x R) *
      (((A : ℝ≥0∞) + B) *
        ∏ j : Fin m, ((volume (ball x R))⁻¹ * ∫⁻ y, ‖g j y‖ₑ ∂volume)) ^ r =
      volume (ball x R) ^ (1 - (m : ℝ) * r) *
        (((A : ℝ≥0∞) + B) * ∏ j : Fin m, ∫⁻ y, ‖g j y‖ₑ ∂volume) ^ r := by
    rw [hprod_inv, ← mul_assoc, mul_comm ((A : ℝ≥0∞) + B), mul_assoc,
      ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_natCast _ m,
      ← ENNReal.rpow_mul, ENNReal.inv_rpow, ← ENNReal.rpow_neg]
    calc volume (ball x R) *
          (volume (ball x R) ^ (-((m : ℝ) * r)) *
            (((A : ℝ≥0∞) + B) * ∏ j : Fin m, ∫⁻ y, ‖g j y‖ₑ ∂volume) ^ r)
        = (volume (ball x R) ^ (1 : ℝ) * volume (ball x R) ^ (-((m : ℝ) * r))) *
            (((A : ℝ≥0∞) + B) * ∏ j : Fin m, ∫⁻ y, ‖g j y‖ₑ ∂volume) ^ r := by
          rw [ENNReal.rpow_one, mul_assoc]
      _ = volume (ball x R) ^ (1 - (m : ℝ) * r) *
            (((A : ℝ≥0∞) + B) * ∏ j : Fin m, ∫⁻ y, ‖g j y‖ₑ ∂volume) ^ r := by
          rw [← ENNReal.rpow_add _ _ hB_pos hB_top, sub_eq_add_neg]
  exact hkol.trans_eq (by rw [mul_assoc, ← hvol_eq, mul_assoc])

/-- **`r`-average Kolmogorov bound on Euclidean balls** (`0 < r < (m : ℝ)⁻¹`, `0 < R`):
`(⨍⁻ z in ball x R, ‖T g z‖ₑ ^ r) ^ r⁻¹` is bounded by
`C * (A + B) * ∏ j, ((volume (ball x R))⁻¹ * ∫⁻ y, ‖g j y‖ₑ)`. -/
theorem IsMultilinearCalderonZygmundOp.exists_rpow_setLAverage_ball_enorm_rpow_le [Nontrivial E]
    (hm : 0 < m) (ε₀ : ℝ) {q : Fin m → ℝ} (hq : ∀ j, 1 < q j)
    {r : ℝ} (hr : 0 < r) (hrm : r < (m : ℝ)⁻¹) :
    ∃ C : ℝ≥0, ∀ (A B : ℝ≥0) (T : (Fin m → E → ℂ) → E → ℂ)
      (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ),
      IsMultilinearCalderonZygmundOp T K A B ε₀ q →
      ∀ (g : Fin m → E → ℂ), (∀ j, g j ∈ boundedCompactSupportSubmodule (volume : Measure E)) →
      ∀ (x : E) {R : ℝ}, 0 < R →
        (⨍⁻ z in ball x R, ‖T g z‖ₑ ^ r ∂volume) ^ r⁻¹ ≤
          (C : ℝ≥0∞) * ((A : ℝ≥0∞) + B) *
            ∏ j : Fin m, ((volume (ball x R))⁻¹ * ∫⁻ y, ‖g j y‖ₑ ∂volume) := by
  obtain ⟨C₀, hC₀⟩ := IsMultilinearCalderonZygmundOp.exists_setLIntegral_ball_enorm_rpow_le
    (E := E) hm ε₀ hq hr hrm
  set C₁ : ℝ≥0∞ := (C₀ : ℝ≥0∞) ^ r⁻¹
  have hC₁_lt : C₁ < ∞ := ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hr.le) ENNReal.coe_ne_top
  refine ⟨C₁.toNNReal + 1, fun A B T K hT g hg x {R} hR ↦ ?_⟩
  have hC₁_ge : C₁ ≤ ((C₁.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hC₁_lt.ne]; exact le_self_add
  have hB_pos : (volume : Measure E) (ball x R) ≠ 0 := (Metric.measure_ball_pos volume x hR).ne'
  have hB_top : (volume : Measure E) (ball x R) ≠ ∞ := measure_ball_lt_top.ne
  have havg_le : ⨍⁻ z in ball x R, ‖T g z‖ₑ ^ r ∂volume ≤
      (C₀ : ℝ≥0∞) * (((A : ℝ≥0∞) + B) *
        ∏ j : Fin m, ((volume (ball x R))⁻¹ * ∫⁻ y, ‖g j y‖ₑ ∂volume)) ^ r := by
    rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (.inl hB_pos) (.inl hB_top)]
    exact (hC₀ A B T K hT g hg x hR).trans_eq (by ring)
  calc (⨍⁻ z in ball x R, ‖T g z‖ₑ ^ r ∂volume) ^ r⁻¹
      ≤ ((C₀ : ℝ≥0∞) * (((A : ℝ≥0∞) + B) *
          ∏ j : Fin m, ((volume (ball x R))⁻¹ * ∫⁻ y, ‖g j y‖ₑ ∂volume)) ^ r) ^ r⁻¹ :=
        ENNReal.rpow_le_rpow havg_le (inv_nonneg.mpr hr.le)
    _ = C₁ * (((A : ℝ≥0∞) + B) *
          ∏ j : Fin m, ((volume (ball x R))⁻¹ * ∫⁻ y, ‖g j y‖ₑ ∂volume)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr.le), ← ENNReal.rpow_mul,
          mul_inv_cancel₀ hr.ne', ENNReal.rpow_one]
    _ ≤ ((C₁.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) * ((A : ℝ≥0∞) + B) *
          ∏ j : Fin m, ((volume (ball x R))⁻¹ * ∫⁻ y, ‖g j y‖ₑ ∂volume) := by
        rw [mul_assoc]; gcongr

end EndpointWeakType

end MeasureTheory
