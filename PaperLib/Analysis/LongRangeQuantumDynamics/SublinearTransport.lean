module

public import PaperLib.Analysis.LongRangeQuantumDynamics.CombesThomas

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Sublinear Bad-Shift Counts and Logarithmic Quantum Transport

Pure-proof under standard Lean axioms of Liu's multidimensional logarithmic quantum dynamical
upper bound for bounded
self-adjoint long-range lattice Hamiltonians $H = A + V$ on $\ell^2(\mathbb{Z}^d; \mathbb{C})$:
combining Combes–Thomas vertical-edge decay, bad-free radial annulus stepping on horizontal
edges, and the Riesz rectangular contour representation of $e^{-i T H} \varphi$ to show that
sublinear bad-shift counts $\#\mathcal{B}_{N, N_1}(c_2, \sigma_1, H, E + i \varepsilon) \le
N^{1 - \delta}$ imply
$\langle\langle |X|^p \rangle\rangle_\varphi(T) \le (\log T)^{p/\delta + \varepsilon}$ and
$\langle |X|^p \rangle_\varphi(T) \le (\log T)^{p/\delta + \varepsilon}$ for all sufficiently
large $T$.

## Main declarations

- `sublinear_badShift_implies_logarithmic_transport_small_uniform`
- `global_logarithmic_transport_of_eventually_uniform`
- `sublinear_badShift_implies_logarithmic_transport_uniform`
- `exists_logarithmic_transport_bound_of_sublinear_badShift_uniform`
- `sublinear_badShift_implies_logarithmic_transport`
- `exists_logarithmic_transport_bound_of_sublinear_badShift`
- `logarithmic_transport_witness_zero`
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Interval lp

namespace Dynamics

private lemma sq_intervalIntegral_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} (hf : Continuous f) :
    ‖∫ t in a..b, f t‖ ^ 2 ≤ (b - a) * ∫ t in a..b, ‖f t‖ ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  have hba : 0 < b - a := sub_pos.2 hlt
  set N : ℝ := ∫ t in a..b, ‖f t‖; set S : ℝ := ∫ t in a..b, ‖f t‖ ^ 2; set c : ℝ := N / (b - a)
  have hnonneg : 0 ≤ ∫ t in a..b, (‖f t‖ - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have h1 : IntervalIntegrable (fun t : ℝ ↦ ‖f t‖ ^ 2) volume a b :=
    (hf.norm.pow 2).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (2 * c) * ‖f t‖) volume a b :=
    (continuous_const.mul hf.norm).intervalIntegrable a b
  have h3 : IntervalIntegrable (fun _ : ℝ ↦ c ^ 2) volume a b :=
    continuous_const.intervalIntegrable a b
  have hexp : ∫ t in a..b, (‖f t‖ - c) ^ 2 = S - 2 * c * N + (b - a) * c ^ 2 := by
    simp_rw [sub_sq, show ∀ t : ℝ, ‖f t‖ ^ 2 - 2 * ‖f t‖ * c + c ^ 2 =
      (‖f t‖ ^ 2 - (2 * c) * ‖f t‖) + c ^ 2 from fun _ ↦ by ring]
    rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have h0 : 0 ≤ S - N ^ 2 / (b - a) := by
    have : S - 2 * c * N + (b - a) * c ^ 2 = S - N ^ 2 / (b - a) := by
      dsimp [c]; field_simp [hba.ne']; ring
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (intervalIntegral.norm_integral_le_integral_norm hab) 2).trans
      (by rwa [sub_nonneg, div_le_iff₀ hba, mul_comm] at h0)

private lemma not_sublinear_badShift_of_one_lt_delta_small {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    (V : (Fin d → ℤ) → ℝ) {K c₂ σ₁ δ ε₀ ε_sub : ℝ} (hδ : 1 < δ) (hε₀ : 0 < ε₀)
    (hspec : spectrum ℂ (longRangeOp A V) ⊆ Complex.ofReal '' Set.Icc (-K + 1) (K - 1))
    {N₀ : ℕ} (hN₀ : ∀ (E ε : ℝ), |E| ≤ K → 0 < ε → ε ≤ ε₀ →
      ∀ N : ℕ, N₀ ≤ N → ((badShiftFinset c₂ σ₁ (longRangeOp A V)
        ((E : ℂ) + (ε : ℂ) * Complex.I) N ⌊(N : ℝ) ^ ε_sub⌋₊).card : ℝ) ≤ (N : ℝ) ^ (1 - δ)) :
    False := by
  set H := longRangeOp A V; have hH := isSelfAdjoint_longRangeOp hA V
  have hlim : Tendsto (fun t : ℝ ↦ t ^ (1 - δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - δ))).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _; simp [neg_sub])
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hlim.eventually_lt_const zero_lt_one)
  obtain ⟨N, hNR⟩ := exists_nat_gt (max (max (N₀ : ℝ) 4) R₀)
  have hN₀_le : N₀ ≤ N := by
    exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNR.le)
  have hN_lt1 : (N : ℝ) ^ (1 - δ) < 1 := hR₀ (N : ℝ) ((le_max_right _ _).trans hNR.le)
  set N₁ : ℕ := ⌊(N : ℝ) ^ ε_sub⌋₊; let Q := latticeBox d N₁
  let HQ := restrictedOp H (Q : Set _)
  have h0Q : (0 : Fin d → ℤ) ∈ (Q : Set (Fin d → ℤ)) := by simp [Q]
  have : Nontrivial (lp (fun _ : (Q : Set (Fin d → ℤ)) ↦ ℂ) 2) :=
    ⟨⟨lp.single 2 ⟨0, h0Q⟩ 1, 0,
      fun h ↦ by simpa using congrArg (fun f : lp _ 2 ↦ f ⟨0, h0Q⟩) h⟩⟩
  have : Nontrivial (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :=
    ⟨⟨lp.single 2 0 1, 0, fun h ↦ by simpa using congrArg (fun f : lp _ 2 ↦ f 0) h⟩⟩
  obtain ⟨w₁, hw₁⟩ := spectrum.nonempty H; obtain ⟨x₁, hx₁, _⟩ := hspec hw₁
  have hK1 : 1 ≤ K := by linarith [hx₁.1, hx₁.2]
  have hH_le_K : ‖H‖ ≤ K := by
    have := hH.isStarNormal; rw [← cfc_id' ℂ H]
    exact norm_cfc_le (by linarith) fun w hw ↦ by
      obtain ⟨t, ht, rfl⟩ := hspec hw
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hHQ_le_K : ‖HQ‖ ≤ K := (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg H) fun u ↦ by
    dsimp only [HQ]; rw [restrictedOp_apply]
    exact ((latticeRestriction _).le_opNorm _).trans ((mul_le_mul (norm_latticeRestriction_le_one _)
      ((H.le_opNorm _).trans_eq (by rw [(latticeSubspaceIncl _).norm_map]))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))).trans hH_le_K
  obtain ⟨w₀, hw₀⟩ := spectrum.nonempty HQ
  have hw₀_re : w₀ = (w₀.re : ℂ) := (isSelfAdjoint_restrictedOp hH _).mem_spectrum_eq_re hw₀
  have hw₀_abs : |w₀.re| ≤ K := by
    have h1 := (spectrum.norm_le_norm_of_mem hw₀).trans hHQ_le_K
    rwa [hw₀_re, Complex.norm_real, Real.norm_eq_abs] at h1
  set E : ℝ := w₀.re; set ε : ℝ := min ε₀ (Real.exp (-((N₁ : ℝ) ^ σ₁)) / 2)
  have hε_pos : 0 < ε := lt_min hε₀ (by positivity); set z : ℂ := (E : ℂ) + (ε : ℂ) * Complex.I
  have hbad := (hN₀ E ε hw₀_abs hε_pos (min_le_left _ _) N hN₀_le).trans_lt hN_lt1
  have hcard0 : (badShiftFinset c₂ σ₁ H z N N₁).card = 0 := by
    by_contra hne
    exact not_le_of_gt hbad (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne))
  have hSG : IsStronglyGoodRegion c₂ σ₁ H z N₁ Q := by
    by_contra hnot
    have h0_nb : (0 : Fin d → ℤ) ∉ badShiftFinset c₂ σ₁ H z N N₁ := by
      rw [Finset.card_eq_zero.1 hcard0]; simp
    have hQm : Q ∈ centeredElementaryRegions d N₁ := by
      rw [centeredElementaryRegions_def]; split_ifs <;> simp [Q]
    exact h0_nb (mem_badShiftFinset_iff.2 ⟨by simp, Q, hQm, by simpa [Q] using hnot⟩)
  have hG_norm : ‖greenOp H (Q : Set _) z‖ ≤ Real.exp ((N₁ : ℝ) ^ σ₁) :=
    (isStronglyGoodRegion_iff.1 hSG).1
  have hz_not : z ∉ spectrum ℂ HQ :=
    notMem_spectrum_of_im_ne_zero (isSelfAdjoint_restrictedOp hH _) (by simp [z, hε_pos.ne'])
  let x_op := -((z - w₀) • greenOp H (Q : Set _) z)
  have hx_norm : ‖x_op‖ < 1 := by
    have hzw : ‖z - w₀‖ = ε := by rw [hw₀_re]; simp [z, E, abs_of_pos hε_pos]
    calc ‖x_op‖ = ‖z - w₀‖ * ‖greenOp H (Q : Set _) z‖ := by simp [x_op, norm_smul]
      _ ≤ (Real.exp (-((N₁ : ℝ) ^ σ₁)) / 2) * Real.exp ((N₁ : ℝ) ^ σ₁) := by
          rw [hzw]; exact mul_le_mul (min_le_right _ _) hG_norm (norm_nonneg _) (by positivity)
      _ = 1 / 2 := by rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
      _ < 1 := by norm_num
  let u₁ : (lp (fun _ : (Q : Set (Fin d → ℤ)) ↦ ℂ) 2 →L[ℂ] _)ˣ :=
    (spectrum.notMem_iff.1 hz_not).unit
  let u₂ : (lp (fun _ : (Q : Set (Fin d → ℤ)) ↦ ℂ) 2 →L[ℂ] _)ˣ :=
    ⟨1 - x_op, ∑' i : ℕ, x_op ^ i, mul_neg_geom_series x_op hx_norm,
      geom_series_mul_neg x_op hx_norm⟩
  have hunit :
      IsUnit (algebraMap ℂ (lp (fun _ : (Q : Set (Fin d → ℤ)) ↦ ℂ) 2 →L[ℂ] _) w₀ - HQ) :=
    ⟨u₁ * u₂, by
      have hu₁ : (u₁ : _ →L[ℂ] _) = z • ContinuousLinearMap.id ℂ _ - HQ := by
        rw [IsUnit.unit_spec, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
      have hsub : (HQ - z • ContinuousLinearMap.id ℂ _) * greenOp H (Q : Set _) z = 1 := by
        rw [greenOp_def]; exact sub_mul_saResolvent_of_notMem_spectrum HQ hz_not
      calc ((u₁ * u₂ : _ˣ) : _ →L[ℂ] _) = -((HQ - z • ContinuousLinearMap.id ℂ _) *
              (1 + (z - w₀) • greenOp H (Q : Set _) z)) := by
            rw [Units.val_mul, hu₁]; dsimp only [u₂, x_op]
            rw [sub_neg_eq_add, ← neg_sub HQ _, neg_mul]
        _ = -((HQ - z • ContinuousLinearMap.id ℂ _) +
              (z - w₀) • ((HQ - z • ContinuousLinearMap.id ℂ _) * greenOp H (Q : Set _) z)) := by
            rw [mul_add, mul_one, mul_smul_comm]
        _ = algebraMap ℂ _ w₀ - HQ := by
            rw [hsub, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
            ext v i; simp [sub_smul]⟩
  exact (spectrum.notMem_iff.2 hunit) hw₀

private noncomputable def rieszSideInt {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (T : ℝ) (γ : ℝ → ℂ) (a b : ℝ)
    (m : Fin d → ℤ) : ℂ :=
  ∫ t in a..b, Complex.exp (-Complex.I * (T : ℂ) * γ t) * (saResolvent H (γ t) φ) m

private lemma sum_sq_rieszSide_le {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) {N : ℕ}
    (s : Finset {m : Fin d → ℤ // (N : ℝ) < ‖m‖})
    {T ε : ℝ} (hT_pos : 0 < T) (hε_eq : ε = T⁻¹)
    {γ : ℝ → ℂ} {a b : ℝ} (hγc : Continuous γ) (hγ_not : ∀ t, γ t ∉ spectrum ℂ H)
    (hγim : ∀ t ∈ Set.Icc a b, (γ t).im ≤ ε) (hab : a ≤ b) {B_s : ℝ}
    (hB : ∀ t ∈ Set.Icc a b, ∑ m ∈ s, ‖(saResolvent H (γ t) φ) m.1‖ ^ 2 ≤ B_s) :
    ∑ m ∈ s, ‖rieszSideInt H φ T γ a b m.1‖ ^ 2 ≤ (b - a) ^ 2 * Real.exp 2 * B_s := by
  let ev (m : {m : Fin d → ℤ // (N : ℝ) < ‖m‖}) :
      (lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2) →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : Fin d → ℤ ↦ ℂ) 2 m.1).comp
      (ContinuousLinearMap.apply ℂ (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) φ)
  have hres : Continuous fun t : ℝ ↦ saResolvent H (γ t) :=
    continuous_saResolvent_comp H hγc hγ_not
  have hcont (m : {m : Fin d → ℤ // (N : ℝ) < ‖m‖}) : Continuous fun t : ℝ ↦
      Complex.exp (-Complex.I * (T : ℂ) * γ t) * (saResolvent H (γ t) φ) m.1 :=
    (Complex.continuous_exp.comp (continuous_const.mul hγc)).mul ((ev m).continuous.comp hres)
  have hcont_n (m : {m : Fin d → ℤ // (N : ℝ) < ‖m‖}) :
      Continuous fun t : ℝ ↦ ‖(saResolvent H (γ t) φ) m.1‖ ^ 2 :=
    ((ev m).continuous.comp hres).norm.pow 2
  have hsum_int :
      ∑ m ∈ s, ‖rieszSideInt H φ T γ a b m.1‖ ^ 2 ≤
        (b - a) * Real.exp 2 *
          ∫ t in a..b, ∑ m ∈ s, ‖(saResolvent H (γ t) φ) m.1‖ ^ 2 := by
    calc ∑ m ∈ s, ‖rieszSideInt H φ T γ a b m.1‖ ^ 2
        = ∑ m ∈ s, ‖∫ t in a..b,
            Complex.exp (-Complex.I * (T : ℂ) * γ t) * (saResolvent H (γ t) φ) m.1‖ ^ 2 := rfl
      _ ≤ ∑ m ∈ s, (b - a) * ∫ t in a..b, ‖Complex.exp (-Complex.I * (T : ℂ) * γ t) *
            (saResolvent H (γ t) φ) m.1‖ ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ sq_intervalIntegral_norm_le hab (hcont m)
      _ ≤ ∑ m ∈ s, (b - a) * (Real.exp 2 * ∫ t in a..b,
            ‖(saResolvent H (γ t) φ) m.1‖ ^ 2) := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hab)
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hab
            ((hcont m).norm.pow 2 |>.intervalIntegrable a b)
            ((continuous_const (y := Real.exp 2) |>.mul (hcont_n m)).intervalIntegrable a b)
            fun t ht ↦ ?_
          have hExp : ‖Complex.exp (-Complex.I * (T : ℂ) * γ t)‖ ≤ Real.exp 1 := by
            rw [Complex.norm_exp, show (-Complex.I * (T : ℂ) * γ t).re = T * (γ t).im by
              simp [Complex.mul_re, Complex.mul_im], Real.exp_le_exp]
            exact (mul_le_mul_of_nonneg_left (hγim t ht) hT_pos.le).trans_eq
              (by rw [hε_eq, mul_inv_cancel₀ hT_pos.ne'])
          have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [norm_mul, mul_pow, hexp2]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hExp 2) (sq_nonneg _)
      _ = (b - a) * Real.exp 2 *
            ∫ t in a..b, ∑ m ∈ s, ‖(saResolvent H (γ t) φ) m.1‖ ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← intervalIntegral.integral_finsetSum
            (fun m _ ↦ (hcont_n m).intervalIntegrable a b)]
          ring
  have hB_int :
      ∫ t in a..b, ∑ m ∈ s, ‖(saResolvent H (γ t) φ) m.1‖ ^ 2 ≤ (b - a) * B_s := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := a) (b := b)
      (f := fun t : ℝ ↦ ∑ m ∈ s, ‖(saResolvent H (γ t) φ) m.1‖ ^ 2)
      (g := fun _ : ℝ ↦ B_s) hab
      ((continuous_finsetSum _ fun m _ ↦ hcont_n m).intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b) hB
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact hsum_int.trans ((mul_le_mul_of_nonneg_left hB_int (by positivity)).trans_eq (by ring))

private lemma floor_rpow_quarter_le_div_eight {N : ℕ} (hN64 : 64 ≤ N) :
    ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤ N / 8 := by
  have hN64r : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN64
  have h4 : (4 : ℝ) ≤ (N : ℝ) / 16 := by linarith
  have h16 : (N : ℝ) ≤ ((N : ℝ) / 16) ^ 4 := calc
    (N : ℝ) = 16 * ((N : ℝ) / 16) := by ring
    _ ≤ 16 * ((N : ℝ) / 16) ^ 2 := by nlinarith
    _ ≤ ((N : ℝ) / 16) ^ 4 := by
      have hsq : (16 : ℝ) ≤ ((N : ℝ) / 16) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((N : ℝ) / 16)]
  have h14 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) / 16 := by
    have h1 := Real.rpow_le_rpow (by positivity) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [show ((N : ℝ) / 16) ^ 4 = ((N : ℝ) / 16) ^ (4 : ℝ) by norm_cast,
      ← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
      Real.rpow_one] at h1
  have h8r : (N : ℝ) ≤ 8 * ((N / 8 : ℕ) : ℝ) + 7 := by
    exact_mod_cast (by omega : N ≤ 8 * (N / 8) + 7)
  by_contra hlt
  have hfl := (by exact_mod_cast (by omega : N / 8 + 1 ≤ ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊) :
    ((N / 8 + 1 : ℕ) : ℝ) ≤ ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊).trans (Nat.floor_le (by positivity))
  push_cast at hfl; linarith

private lemma rieszContour_finset_sum_sq_le {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hH : IsSelfAdjoint H) (φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    {K δ c_h C_h η_v C_v T : ℝ} (hK : 0 < K) (hδ1 : δ ≤ 1)
    (hC_h : 0 < C_h) (hη_v : 0 < η_v) (hC_v : 0 < C_v) (hT1 : 1 ≤ T)
    (hspec : spectrum ℂ H ⊆ Complex.ofReal '' Set.Icc (-K + 1) (K - 1))
    {N M_φ : ℕ} (hN1 : 1 ≤ N) (s : Finset {m : Fin d → ℤ // (N : ℝ) < ‖m‖})
    (hhor_im : ∀ sgn : ℝ, |sgn| = 1 → ∀ u ∈ Set.Icc (-K) K,
      ∑ m ∈ s, ‖(saResolvent H ((u : ℂ) + (sgn * T⁻¹ : ℂ) * Complex.I) φ) m.1‖ ^ 2 ≤
        C_h * (N : ℝ) ^ d * T ^ 4 * Real.exp (-c_h * (N : ℝ) ^ δ) * ‖φ‖ ^ 2)
    (hvert : ∀ sgn : ℝ, |sgn| = 1 → ∀ y : ℝ,
      ∑ m ∈ s, ‖(saResolvent H ((sgn * K : ℂ) + (y : ℂ) * Complex.I) φ) m.1‖ ^ 2 ≤
        C_v * ((2 * (M_φ : ℝ) + 1) ^ d) * Real.exp (-(η_v / 2) * (N : ℝ)) * ‖φ‖ ^ 2) :
    ∑ m ∈ s, ‖(H.schrodingerGroup hH T φ) m.1‖ ^ 2 ≤
      (4 / (2 * Real.pi) ^ 2 * Real.exp 2 * (2 * (2 * K) ^ 2 * C_h + 8 * C_v)) *
        ((N : ℝ) ^ d + (2 * (M_φ : ℝ) + 1) ^ d) * T ^ 5 *
        Real.exp (-(min c_h (η_v / 2)) * (N : ℝ) ^ δ) * ‖φ‖ ^ 2 := by
  have hT_pos : 0 < T := by linarith
  set ε : ℝ := T⁻¹; have hε_pos : 0 < ε := inv_pos.2 hT_pos
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ hT1
  set c : ℝ := min c_h (η_v / 2)
  have hNδ_le : (N : ℝ) ^ δ ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hN1 : (1 : ℝ) ≤ N) hδ1
  have hexp_le : Real.exp (-c_h * (N : ℝ) ^ δ) ≤ Real.exp (-c * (N : ℝ) ^ δ) := by
    rw [Real.exp_le_exp]
    nlinarith [min_le_left c_h (η_v / 2), Real.rpow_nonneg (Nat.cast_nonneg N) δ]
  have hexp_v : Real.exp (-(η_v / 2) * (N : ℝ)) ≤ Real.exp (-c * (N : ℝ) ^ δ) := by
    rw [Real.exp_le_exp]
    linarith [mul_le_mul (min_le_right c_h (η_v / 2)) hNδ_le (by positivity) (by positivity)]
  let γb : ℝ → ℂ := fun u ↦ (u : ℂ) - (ε : ℂ) * Complex.I
  let γt : ℝ → ℂ := fun u ↦ (u : ℂ) + (ε : ℂ) * Complex.I
  let γr : ℝ → ℂ := fun y ↦ (K : ℂ) + (y : ℂ) * Complex.I
  let γl : ℝ → ℂ := fun y ↦ (-K : ℂ) + (y : ℂ) * Complex.I
  have hbot : ∑ m ∈ s, ‖rieszSideInt H φ T γb (-K) K m.1‖ ^ 2 ≤
      (K - -K) ^ 2 * Real.exp 2 *
        (C_h * (N : ℝ) ^ d * T ^ 4 * Real.exp (-c_h * (N : ℝ) ^ δ) * ‖φ‖ ^ 2) :=
    sum_sq_rieszSide_le H φ s hT_pos rfl (by fun_prop)
      (fun u ↦ notMem_spectrum_of_im_ne_zero hH
        (by rw [show (γb u).im = -ε by simp [γb] ]; exact neg_ne_zero.2 hε_pos.ne'))
      (fun u _ ↦ by rw [show (γb u).im = -ε by simp [γb] ]; dsimp only [ε]; linarith)
      (by linarith : -K ≤ K)
      (fun u hu ↦ (hhor_im (-1) (by norm_num) u hu).trans_eq' (by
        rw [show (u : ℂ) + ((-1 : ℝ) : ℂ) * (ε : ℂ) * Complex.I = γb u by
          dsimp only [γb]; push_cast; ring]))
  have htop : ∑ m ∈ s, ‖rieszSideInt H φ T γt (-K) K m.1‖ ^ 2 ≤
      (K - -K) ^ 2 * Real.exp 2 *
        (C_h * (N : ℝ) ^ d * T ^ 4 * Real.exp (-c_h * (N : ℝ) ^ δ) * ‖φ‖ ^ 2) :=
    sum_sq_rieszSide_le H φ s hT_pos rfl (by fun_prop)
      (fun u ↦ notMem_spectrum_of_im_ne_zero hH
        (by rw [show (γt u).im = ε by simp [γt] ]; exact hε_pos.ne'))
      (fun u _ ↦ by rw [show (γt u).im = ε by simp [γt] ]) (by linarith : -K ≤ K)
      (fun u hu ↦ (hhor_im 1 (by norm_num) u hu).trans_eq' (by simp [γt]))
  have hright : ∑ m ∈ s, ‖rieszSideInt H φ T γr (-ε) ε m.1‖ ^ 2 ≤
      (ε - -ε) ^ 2 * Real.exp 2 *
        (C_v * ((2 * (M_φ : ℝ) + 1) ^ d) * Real.exp (-(η_v / 2) * (N : ℝ)) * ‖φ‖ ^ 2) :=
    sum_sq_rieszSide_le H φ s hT_pos rfl (by fun_prop)
      (fun _ ↦ (notMem_spectrum_and_norm_saResolvent_le_one_of_re_ge hH hspec
        (by simp [γr, abs_of_pos hK])).1)
      (fun y hy ↦ by simpa [γr, ε] using hy.2) (by linarith : -ε ≤ ε)
      (fun y _ ↦ (hvert 1 (by norm_num) y).trans_eq' (by simp [γr]))
  have hleft : ∑ m ∈ s, ‖rieszSideInt H φ T γl (-ε) ε m.1‖ ^ 2 ≤
      (ε - -ε) ^ 2 * Real.exp 2 *
        (C_v * ((2 * (M_φ : ℝ) + 1) ^ d) * Real.exp (-(η_v / 2) * (N : ℝ)) * ‖φ‖ ^ 2) :=
    sum_sq_rieszSide_le H φ s hT_pos rfl (by fun_prop)
      (fun _ ↦ (notMem_spectrum_and_norm_saResolvent_le_one_of_re_ge hH hspec
        (by simp [γl, abs_of_pos hK])).1)
      (fun y hy ↦ by simpa [γl, ε] using hy.2) (by linarith : -ε ≤ ε)
      (fun y _ ↦ (hvert (-1) (by norm_num) y).trans_eq' (by simp [γl]))
  have hpt (m : {m : Fin d → ℤ // (N : ℝ) < ‖m‖}) :
      ‖(H.schrodingerGroup hH T φ) m.1‖ ^ 2 ≤ (4 / (2 * Real.pi) ^ 2) *
        (‖rieszSideInt H φ T γb (-K) K m.1‖ ^ 2 + ‖rieszSideInt H φ T γt (-K) K m.1‖ ^ 2 +
          ‖rieszSideInt H φ T γr (-ε) ε m.1‖ ^ 2 + ‖rieszSideInt H φ T γl (-ε) ε m.1‖ ^ 2) := by
    have hnorm_c : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
    have htri : ‖rieszSideInt H φ T γb (-K) K m.1 - rieszSideInt H φ T γt (-K) K m.1 +
          Complex.I * rieszSideInt H φ T γr (-ε) ε m.1 -
          Complex.I * rieszSideInt H φ T γl (-ε) ε m.1‖ ≤
        ‖rieszSideInt H φ T γb (-K) K m.1‖ + ‖rieszSideInt H φ T γt (-K) K m.1‖ +
          ‖rieszSideInt H φ T γr (-ε) ε m.1‖ + ‖rieszSideInt H φ T γl (-ε) ε m.1‖ := by
      have h1 := norm_sub_le
        (rieszSideInt H φ T γb (-K) K m.1 - rieszSideInt H φ T γt (-K) K m.1 +
          Complex.I * rieszSideInt H φ T γr (-ε) ε m.1)
        (Complex.I * rieszSideInt H φ T γl (-ε) ε m.1)
      have h2 := norm_add_le
        (rieszSideInt H φ T γb (-K) K m.1 - rieszSideInt H φ T γt (-K) K m.1)
        (Complex.I * rieszSideInt H φ T γr (-ε) ε m.1)
      have h3 := norm_sub_le (rieszSideInt H φ T γb (-K) K m.1) (rieszSideInt H φ T γt (-K) K m.1)
      simp only [norm_mul, Complex.norm_I, one_mul] at h1 h2; linarith
    have h4sq (a b c' d' : ℝ) : (a + b + c' + d') ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c' ^ 2 + d' ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (c' - d'), sq_nonneg (a + b - c' - d')]
    have hcontour : (H.schrodingerGroup hH T φ) m.1 = -(2 * Real.pi * Complex.I)⁻¹ *
        (rieszSideInt H φ T γb (-K) K m.1 - rieszSideInt H φ T γt (-K) K m.1 +
          Complex.I * rieszSideInt H φ T γr (-ε) ε m.1 -
          Complex.I * rieszSideInt H φ T γl (-ε) ε m.1) := by
      dsimp only [rieszSideInt, γb, γt, γr, γl]
      exact schrodingerGroup_eq_rieszContour H hH hK hε_pos hspec T φ m.1
    rw [hcontour, norm_mul, norm_neg, norm_inv, hnorm_c]
    calc ((2 * Real.pi)⁻¹ * ‖rieszSideInt H φ T γb (-K) K m.1 -
            rieszSideInt H φ T γt (-K) K m.1 +
            Complex.I * rieszSideInt H φ T γr (-ε) ε m.1 -
            Complex.I * rieszSideInt H φ T γl (-ε) ε m.1‖) ^ 2
        ≤ ((2 * Real.pi)⁻¹ * (‖rieszSideInt H φ T γb (-K) K m.1‖ +
            ‖rieszSideInt H φ T γt (-K) K m.1‖ + ‖rieszSideInt H φ T γr (-ε) ε m.1‖ +
            ‖rieszSideInt H φ T γl (-ε) ε m.1‖)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htri (by positivity)) 2
      _ ≤ (2 * Real.pi)⁻¹ ^ 2 * (4 * (‖rieszSideInt H φ T γb (-K) K m.1‖ ^ 2 +
            ‖rieszSideInt H φ T γt (-K) K m.1‖ ^ 2 + ‖rieszSideInt H φ T γr (-ε) ε m.1‖ ^ 2 +
            ‖rieszSideInt H φ T γl (-ε) ε m.1‖ ^ 2)) :=
          (mul_pow _ _ 2).le.trans (mul_le_mul_of_nonneg_left (h4sq _ _ _ _) (by positivity))
      _ = (4 / (2 * Real.pi) ^ 2) * (‖rieszSideInt H φ T γb (-K) K m.1‖ ^ 2 +
            ‖rieszSideInt H φ T γt (-K) K m.1‖ ^ 2 + ‖rieszSideInt H φ T γr (-ε) ε m.1‖ ^ 2 +
            ‖rieszSideInt H φ T γl (-ε) ε m.1‖ ^ 2) := by rw [inv_pow]; ring
  have hT4_T5 : T ^ 4 ≤ T ^ 5 := by nlinarith [pow_nonneg hT_pos.le 4]
  have h2ε_T5 : (2 * ε) ^ 2 ≤ 4 * T ^ 5 := by
    have h5 : (1 : ℝ) ≤ T ^ 5 := one_le_pow₀ hT1; nlinarith [sq_nonneg ε, show ε ≤ 1 from hε1]
  have hsum_step : ∑ m ∈ s, ‖(H.schrodingerGroup hH T φ) m.1‖ ^ 2 ≤ (4 / (2 * Real.pi) ^ 2) *
      (2 * ((K - -K) ^ 2 * Real.exp 2 *
          (C_h * (N : ℝ) ^ d * T ^ 4 * Real.exp (-c_h * (N : ℝ) ^ δ) * ‖φ‖ ^ 2)) +
        2 * ((ε - -ε) ^ 2 * Real.exp 2 *
          (C_v * ((2 * (M_φ : ℝ) + 1) ^ d) * Real.exp (-(η_v / 2) * (N : ℝ)) * ‖φ‖ ^ 2))) := by
    calc ∑ m ∈ s, ‖(H.schrodingerGroup hH T φ) m.1‖ ^ 2
        ≤ (4 / (2 * Real.pi) ^ 2) * ((∑ m ∈ s, ‖rieszSideInt H φ T γb (-K) K m.1‖ ^ 2) +
            (∑ m ∈ s, ‖rieszSideInt H φ T γt (-K) K m.1‖ ^ 2) +
            (∑ m ∈ s, ‖rieszSideInt H φ T γr (-ε) ε m.1‖ ^ 2) +
            (∑ m ∈ s, ‖rieszSideInt H φ T γl (-ε) ε m.1‖ ^ 2)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            Finset.mul_sum]
          exact Finset.sum_le_sum fun m _ ↦ hpt m
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (add_le_add hbot htop) hright) hleft |>.trans_eq (by ring))
          (by positivity)
  have hA1_core : T ^ 4 * Real.exp (-c_h * (N : ℝ) ^ δ) ≤ T ^ 5 * Real.exp (-c * (N : ℝ) ^ δ) :=
    mul_le_mul hT4_T5 hexp_le (Real.exp_pos _).le (by positivity)
  have hA2_core :
      (2 * ε) ^ 2 * Real.exp (-(η_v / 2) * (N : ℝ)) ≤ 4 * T ^ 5 * Real.exp (-c * (N : ℝ) ^ δ) :=
    mul_le_mul h2ε_T5 hexp_v (Real.exp_pos _).le (by positivity)
  have hA1 : 2 * ((K - -K) ^ 2 * Real.exp 2 *
        (C_h * (N : ℝ) ^ d * T ^ 4 * Real.exp (-c_h * (N : ℝ) ^ δ) * ‖φ‖ ^ 2)) ≤
      Real.exp 2 * (2 * (2 * K) ^ 2 * C_h) * (N : ℝ) ^ d * T ^ 5 *
        Real.exp (-c * (N : ℝ) ^ δ) * ‖φ‖ ^ 2 := by
    rw [show K - -K = 2 * K by ring]
    exact (mul_le_mul_of_nonneg_left hA1_core
      (by positivity : 0 ≤ 2 * (2 * K) ^ 2 * Real.exp 2 * C_h * (N : ℝ) ^ d * ‖φ‖ ^ 2)).trans_eq'
        (by ring) |>.trans_eq (by ring)
  have hA2 : 2 * ((ε - -ε) ^ 2 * Real.exp 2 *
        (C_v * ((2 * (M_φ : ℝ) + 1) ^ d) * Real.exp (-(η_v / 2) * (N : ℝ)) * ‖φ‖ ^ 2)) ≤
      Real.exp 2 * (8 * C_v) * (2 * (M_φ : ℝ) + 1) ^ d * T ^ 5 *
        Real.exp (-c * (N : ℝ) ^ δ) * ‖φ‖ ^ 2 := by
    rw [show ε - -ε = 2 * ε by ring]
    exact (mul_le_mul_of_nonneg_left hA2_core
      (by positivity : 0 ≤ 2 * Real.exp 2 * C_v * (2 * (M_φ : ℝ) + 1) ^ d * ‖φ‖ ^ 2)).trans_eq'
        (by ring) |>.trans_eq (by ring)
  have hNN : (N : ℝ) ^ d ≤ (N : ℝ) ^ d + (2 * (M_φ : ℝ) + 1) ^ d :=
    le_add_of_nonneg_right (by positivity)
  have hMM : (2 * (M_φ : ℝ) + 1) ^ d ≤ (N : ℝ) ^ d + (2 * (M_φ : ℝ) + 1) ^ d :=
    le_add_of_nonneg_left (by positivity)
  calc ∑ m ∈ s, ‖(H.schrodingerGroup hH T φ) m.1‖ ^ 2
      ≤ (4 / (2 * Real.pi) ^ 2) * (Real.exp 2 * (2 * (2 * K) ^ 2 * C_h) * (N : ℝ) ^ d * T ^ 5 *
          Real.exp (-c * (N : ℝ) ^ δ) * ‖φ‖ ^ 2 +
          Real.exp 2 * (8 * C_v) * (2 * (M_φ : ℝ) + 1) ^ d * T ^ 5 *
            Real.exp (-c * (N : ℝ) ^ δ) * ‖φ‖ ^ 2) :=
        hsum_step.trans (mul_le_mul_of_nonneg_left (add_le_add hA1 hA2) (by positivity))
    _ ≤ (4 / (2 * Real.pi) ^ 2) *
          (Real.exp 2 * (2 * (2 * K) ^ 2 * C_h) * ((N : ℝ) ^ d + (2 * (M_φ : ℝ) + 1) ^ d) * T ^ 5 *
            Real.exp (-c * (N : ℝ) ^ δ) * ‖φ‖ ^ 2 +
            Real.exp 2 * (8 * C_v) * ((N : ℝ) ^ d + (2 * (M_φ : ℝ) + 1) ^ d) * T ^ 5 *
              Real.exp (-c * (N : ℝ) ^ δ) * ‖φ‖ ^ 2) := by gcongr
    _ = (4 / (2 * Real.pi) ^ 2 * Real.exp 2 * (2 * (2 * K) ^ 2 * C_h + 8 * C_v)) *
          ((N : ℝ) ^ d + (2 * (M_φ : ℝ) + 1) ^ d) * T ^ 5 *
          Real.exp (-c * (N : ℝ) ^ δ) * ‖φ‖ ^ 2 := by ring

private lemma rieszContour_tail_sum_sq_le_small_uniform {d : ℕ} {ι : Type*} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    (V : ι → (Fin d → ℤ) → ℝ) (hV : ∀ i : ι, BddAbove (Set.range fun n ↦ |V i n|))
    {K c₂ σ₁ δ ε₀ ε_sub : ℝ} (hK : 0 < K) (hc₂ : 0 < c₂) (hσ₁0 : 0 < σ₁) (hσ₁1 : σ₁ < 1)
    (hδ1 : δ ≤ 1) (hε₀ : 0 < ε₀) (hε_sub0 : 0 < ε_sub) (hε_sub4 : ε_sub ≤ 1 / 4)
    (hspec : ∀ i : ι,
      spectrum ℂ (longRangeOp A (V i)) ⊆ Complex.ofReal '' Set.Icc (-K + 1) (K - 1))
    {N₀ : ℕ} (hN₀ : ∀ (i : ι) (E ε : ℝ), |E| ≤ K → 0 < ε → ε ≤ ε₀ →
      ∀ N : ℕ, N₀ ≤ N → ((badShiftFinset c₂ σ₁ (longRangeOp A (V i))
        ((E : ℂ) + (ε : ℂ) * Complex.I) N ⌊(N : ℝ) ^ ε_sub⌋₊).card : ℝ) ≤ (N : ℝ) ^ (1 - δ))
    {M_φ : ℕ} {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2} (hφ : ∀ n, n ∉ latticeBox d M_φ → φ n = 0) :
    ∃ c > 0, ∃ C > 0, ∃ N_min : ℕ, 1 ≤ N_min ∧ ∀ i : ι, ∀ N : ℕ, N_min ≤ N →
      ∀ T : ℝ, max 1 ε₀⁻¹ ≤ T →
        Summable (fun m : {m : Fin d → ℤ // (N : ℝ) < ‖m‖} ↦
          ‖((longRangeOp A (V i)).schrodingerGroup
            (isSelfAdjoint_longRangeOp hA (V i)) T φ) m.1‖ ^ 2) ∧
        (∑' m : {m : Fin d → ℤ // (N : ℝ) < ‖m‖},
          ‖((longRangeOp A (V i)).schrodingerGroup
            (isSelfAdjoint_longRangeOp hA (V i)) T φ) m.1‖ ^ 2) ≤
          C * ((N : ℝ) ^ d + (2 * (M_φ : ℝ) + 1) ^ d) * T ^ 5 * Real.exp (-c * (N : ℝ) ^ δ) *
            ‖φ‖ ^ 2 := by
  obtain ⟨c_h, hc_h, C_h, hC_h, N_min_h, N₁_min_h, _, _, htail_h⟩ :=
    exists_resolvent_tail_bound_of_sublinear_badShift_uniform hA hc₂ hσ₁0 hσ₁1 hδ1 M_φ
  obtain ⟨η_v, hη_v, C_v, hC_v, htail_v⟩ := combesThomas_tail_sum_sq_le hA
  let c : ℝ := min c_h (η_v / 2)
  let C : ℝ := 4 / (2 * Real.pi) ^ 2 * Real.exp 2 * (2 * (2 * K) ^ 2 * C_h + 8 * C_v)
  let N_low : ℕ := Nat.ceil ((N₁_min_h : ℝ) ^ ε_sub⁻¹)
  let N_min : ℕ := max N₀ (max N_min_h (max (2 * M_φ) (max 64 N_low)))
  refine ⟨c, lt_min hc_h (half_pos hη_v), C, by positivity, N_min, by omega,
    fun i N hN T hT ↦ ?_⟩
  set H := longRangeOp A (V i); have hH := isSelfAdjoint_longRangeOp hA (V i)
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT; have hT_pos : 0 < T := by linarith
  set ε : ℝ := T⁻¹; have hε_pos : 0 < ε := inv_pos.2 hT_pos
  have hε₀_le : ε ≤ ε₀ := inv_le_of_inv_le₀ hε₀ ((le_max_right _ _).trans hT)
  have hN1 : 1 ≤ N := by omega
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hNh : N_min_h ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNM : 2 * M_φ ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  set N₁ : ℕ := ⌊(N : ℝ) ^ ε_sub⌋₊
  have hN₁_ge : N₁_min_h ≤ N₁ := Nat.le_floor <| by
    have hlow : (N₁_min_h : ℝ) ^ ε_sub⁻¹ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show N_low ≤ N by dsimp [N_min] at hN; omega))
    have h1 := Real.rpow_le_rpow (by positivity) hlow hε_sub0.le
    rwa [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hε_sub0.ne',
      Real.rpow_one] at h1
  have hN₁_le : N₁ ≤ N / 8 :=
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hε_sub4)).trans
      (floor_rpow_quarter_le_div_eight (by dsimp only [N_min] at hN; omega))
  have hsum_all := summable_lp_norm_sq (H.schrodingerGroup hH T φ)
  refine ⟨hsum_all.subtype _, hsum_all.subtype _ |>.tsum_le_of_sum_le fun s ↦ ?_⟩
  refine rieszContour_finset_sum_sq_le H hH φ hK hδ1 hC_h hη_v hC_v hT1 (hspec i) hN1 s ?_ ?_
  · intro sgn hsgn u hu
    set z := (u : ℂ) + (sgn * ε : ℂ) * Complex.I
    have hzim : |z.im| = ε := by simp [z, abs_mul, hsgn, abs_of_pos hε_pos]
    have hbad_z : ((badShiftFinset c₂ σ₁ H z N N₁).card : ℝ) ≤ (N : ℝ) ^ (1 - δ) := by
      rcases abs_eq zero_le_one |>.1 hsgn with rfl | rfl
      · have hz1 : z = (u : ℂ) + (ε : ℂ) * Complex.I := by simp [z]
        rw [hz1]; simpa only [N₁] using hN₀ i u ε (abs_le.2 hu) hε_pos hε₀_le N hN0
      · have hstar : z = star ((u : ℂ) + (ε : ℂ) * Complex.I) := by apply Complex.ext <;> simp [z]
        rw [hstar, badShiftFinset_star_eq c₂ σ₁ hH (by simp [hε_pos.ne'])]
        simpa only [N₁] using hN₀ i u ε (abs_le.2 hu) hε_pos hε₀_le N hN0
    have htail := htail_h (V i) (hV i) N N₁ z φ hNh hN₁_ge hN₁_le
      (by rw [← abs_pos, hzim]; exact hε_pos) hφ hbad_z
    refine (htail.1.sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans (htail.2.trans_eq ?_)
    rw [hzim]
    have hε4 : ε ^ (-4 : ℤ) = T ^ 4 := by
      dsimp only [ε]; rw [inv_zpow, zpow_neg, inv_inv]; norm_num
    rw [hε4]
  · intro sgn hsgn y
    have hrg := notMem_spectrum_and_norm_saResolvent_le_one_of_re_ge hH (hspec i)
      (z := (sgn * K : ℂ) + (y : ℂ) * Complex.I) (by simp [abs_mul, hsgn, abs_of_pos hK])
    have htv := htail_v (V i) _ hrg.1 hrg.2 M_φ N φ hφ hNM
    exact (htv.1.sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans htv.2

private lemma tendsto_exp_mul_rpow_mul_exp_neg_rpow_zero (A B : ℝ) {c θ : ℝ}
    (hc : 0 < c) (hθ : 1 < θ) :
    Tendsto (fun u : ℝ ↦ Real.exp (A * u) * u ^ B * Real.exp (-c * u ^ θ)) atTop (𝓝 0) := by
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (sub_pos.2 hθ)).eventually_ge_atTop ((|A| + |B| + 1) / c))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu; positivity) ?_
  filter_upwards [eventually_ge_atTop (max 1 u₀)] with u hu
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have h1 : |A| + |B| + 1 ≤ c * u ^ (θ - 1) := by
    have := mul_le_mul_of_nonneg_left (hu₀ u ((le_max_right _ _).trans hu)) hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hcθ : (|A| + |B| + 1) * u ≤ c * u ^ θ := by
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ u)
    rwa [mul_assoc, ← Real.rpow_add_one (by positivity : u ≠ 0), sub_add_cancel] at h2
  have huB : u ^ B ≤ Real.exp (|B| * u) := by
    have hB1 : u ^ B ≤ u ^ |B| := Real.rpow_le_rpow_of_exponent_le hu1 (le_abs_self B)
    have hB2 : u ^ |B| ≤ (Real.exp u) ^ |B| :=
      Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp u]) (abs_nonneg B)
    rw [← Real.exp_mul, mul_comm u |B|] at hB2
    exact hB1.trans hB2
  have hexpA : Real.exp (A * u) ≤ Real.exp (|A| * u) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
  calc Real.exp (A * u) * u ^ B * Real.exp (-c * u ^ θ)
      ≤ Real.exp (|A| * u) * Real.exp (|B| * u) * Real.exp (-c * u ^ θ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hexpA huB (by positivity) (by positivity))
          (by positivity)
    _ = Real.exp ((|A| + |B|) * u - c * u ^ θ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)

private lemma integral_Ioi_exp_neg_mul {a c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Set.Ioi a) ∧
      ∫ t in Set.Ioi a, Real.exp (-c * t) = Real.exp (-c * a) / c := by
  have hlim : Tendsto (fun x : ℝ ↦ -Real.exp (-c * x) / c) atTop (𝓝 (-0 / c)) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hc))).neg.div_const c
  have hderiv : ∀ x ∈ Set.Ici a,
      HasDerivAt (fun t ↦ -Real.exp (-c * t) / c) (Real.exp (-c * x)) x :=
    fun x _ ↦ by simpa [hc.ne'] using ((hasDerivAt_id x).const_mul c).neg.exp.neg.div_const c
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ ↦ (Real.exp_pos _).le) hlim,
    (integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun _ _ ↦ (Real.exp_pos _).le) hlim).trans
      (by ring)⟩

private lemma positionMoment_le_rpow_log_of_small_badShift_uniform {d : ℕ} {ι : Type*}
    {C₁ c₁ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    (V : ι → (Fin d → ℤ) → ℝ) (hV : ∀ i : ι, BddAbove (Set.range fun n ↦ |V i n|))
    {K c₂ σ₁ δ ε₀ ε_sub : ℝ} (hK : 0 < K) (hc₂ : 0 < c₂) (hσ₁0 : 0 < σ₁) (hσ₁1 : σ₁ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε₀ : 0 < ε₀) (hε_sub0 : 0 < ε_sub) (hε_sub4 : ε_sub ≤ 1 / 4)
    (hspec : ∀ i : ι,
      spectrum ℂ (longRangeOp A (V i)) ⊆ Complex.ofReal '' Set.Icc (-K + 1) (K - 1))
    {N₀ : ℕ} (hN₀ : ∀ (i : ι) (E ε : ℝ), |E| ≤ K → 0 < ε → ε ≤ ε₀ →
      ∀ N : ℕ, N₀ ≤ N → ((badShiftFinset c₂ σ₁ (longRangeOp A (V i))
        (E + ε * Complex.I) N ⌊(N : ℝ) ^ ε_sub⌋₊).card : ℝ) ≤ (N : ℝ) ^ (1 - δ))
    {M_φ : ℕ} {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2} (hφ : ∀ n, n ∉ latticeBox d M_φ → φ n = 0)
    {p ε' : ℝ} (hp : 0 < p) (hε' : 0 < ε') :
    ∃ T₁ : ℝ, 2 ≤ T₁ ∧ ∀ i : ι, ∀ t : ℝ, T₁ ≤ t →
      positionMoment (longRangeOp A (V i)) (isSelfAdjoint_longRangeOp hA (V i)) p φ t ≤
        (Real.log t) ^ (p / δ + ε') := by
  let α : ℝ := 1 / δ + ε' / (2 * p); have hα_pos : 0 < α := by positivity
  have hαδ : 1 < α * δ := by
    dsimp only [α]; rw [add_mul, one_div_mul_cancel hδ0.ne']
    linarith [show 0 < ε' / (2 * p) * δ by positivity]
  have hpα : p * α = p / δ + ε' / 2 := by dsimp only [α]; field_simp [hp.ne']
  obtain ⟨c_t, hc_t, C_t, hC_t, N_min, _, htail_t⟩ :=
    rieszContour_tail_sum_sq_le_small_uniform hA V hV hK hc₂ hσ₁0 hσ₁1 hδ1 hε₀ hε_sub0 hε_sub4
      hspec hN₀ hφ
  obtain ⟨C_b, hC_b, hball_2p⟩ :=
    exists_ballistic_bound_positionMoment_uniform hA hφ (by positivity : 0 < 2 * p)
  let c_eff : ℝ := (c_t / 2) * (2 : ℝ) ^ (-δ); have hc_eff : 0 < c_eff := by positivity
  have hev_prod (A B K0 : ℝ) : ∀ᶠ u : ℝ in atTop, K0 *
      (Real.exp (A * u) * u ^ B * Real.exp (-c_eff * u ^ (α * δ))) ≤ 1 / 4 := by
    simpa only [mul_zero] using ((tendsto_exp_mul_rpow_mul_exp_neg_rpow_zero A B hc_eff hαδ
      ).const_mul K0).eventually_le_const (by norm_num)
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.1
    ((hev_prod (2 * p) 0 (C_b * (2 : ℝ) ^ (2 * p))).and
      ((hev_prod 5 (α * (d : ℝ)) (C_t * ‖φ‖ ^ 2)).and
        ((hev_prod 5 0 (C_t * (2 * (M_φ : ℝ) + 1) ^ d * ‖φ‖ ^ 2)).and
          (((tendsto_rpow_atTop hα_pos).eventually_ge_atTop (max 2 (N_min : ℝ) + 1)).and
            (((tendsto_rpow_atTop (half_pos hε')).eventually_ge_atTop (‖φ‖ ^ 2 + 1)).and
              (((tendsto_rpow_atTop (by positivity : 0 < p / δ + ε' / 2)).eventually_ge_atTop 1
                ).and (eventually_ge_atTop (max 2 (max 1 ε₀⁻¹)))))))))
  refine ⟨max 2 (Real.exp u₀), le_max_left _ _, fun i t ht ↦ ?_⟩
  set H := longRangeOp A (V i); have hH := isSelfAdjoint_longRangeOp hA (V i)
  set u : ℝ := Real.log t; have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := by linarith
  have hu_ge : u₀ ≤ u :=
    (Real.le_log_iff_exp_le ht_pos).2 ((le_max_right 2 (Real.exp u₀)).trans ht)
  obtain ⟨ha_bd, hb_bd, hc_bd, hu_N, hu_φ, hu_1, hu_t⟩ := hu₀ u hu_ge
  have ht_exp_u : t = Real.exp u := (Real.exp_log ht_pos).symm
  have hT_ge : max 1 ε₀⁻¹ ≤ t :=
    (hu_t.trans' (le_max_right _ _)).trans (by linarith [Real.log_le_sub_one_of_pos ht_pos])
  set N : ℕ := ⌊u ^ α⌋₊
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) ((le_max_left 2 _).trans hu_t)
  have hN_ge : N_min ≤ N := Nat.le_floor ((le_max_right 2 (N_min : ℝ)).trans (by linarith))
  have hN_le : (N : ℝ) ≤ u ^ α := Nat.floor_le (by positivity)
  have hN_low : u ^ α / 2 ≤ (N : ℝ) := by
    have h2 : 2 ≤ u ^ α := by linarith [le_max_left (2 : ℝ) (N_min : ℝ), hu_N]
    linarith [Nat.lt_floor_add_one (u ^ α)]
  have hexp_N : Real.exp (-(c_t / 2) * (N : ℝ) ^ δ) ≤ Real.exp (-c_eff * u ^ (α * δ)) := by
    rw [Real.exp_le_exp]
    have hpow : (u ^ α / 2) ^ δ ≤ (N : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hN_low hδ0.le
    have hrew : (u ^ α / 2) ^ δ = (2 : ℝ) ^ (-δ) * u ^ (α * δ) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hu_pos.le, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]; ring
    rw [hrew] at hpow; dsimp only [c_eff]; nlinarith
  set ψt := H.schrodingerGroup hH t φ
  have hsum_pm := summable_positionMoment_of_longRangeOp hA (hV i) hφ hp t
  let boxCompl : Set (Fin d → ℤ) := (latticeBox d N : Set (Fin d → ℤ))ᶜ
  have hsplit : positionMoment H hH p φ t =
      (∑ n ∈ latticeBox d N, ‖n‖ ^ p * ‖ψt n‖ ^ 2) +
        ∑' n : boxCompl, ‖n.1‖ ^ p * ‖ψt n.1‖ ^ 2 := by
    rw [positionMoment_def]; exact (hsum_pm.sum_add_tsum_compl (s := latticeBox d N)).symm
  have hin : ∑ n ∈ latticeBox d N, ‖n‖ ^ p * ‖ψt n‖ ^ 2 ≤ u ^ (p / δ + ε' / 2) * ‖φ‖ ^ 2 := by
    have h1 : ∀ n ∈ latticeBox d N, ‖n‖ ^ p * ‖ψt n‖ ^ 2 ≤
        u ^ (p / δ + ε' / 2) * ‖ψt n‖ ^ 2 := fun n hn ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← hpα, mul_comm p α, Real.rpow_mul hu_pos.le]
      exact Real.rpow_le_rpow (norm_nonneg _) ((mem_latticeBox_iff_norm_le.1 hn).trans hN_le) hp.le
    calc ∑ n ∈ latticeBox d N, ‖n‖ ^ p * ‖ψt n‖ ^ 2
        ≤ ∑ n ∈ latticeBox d N, u ^ (p / δ + ε' / 2) * ‖ψt n‖ ^ 2 := Finset.sum_le_sum h1
      _ = u ^ (p / δ + ε' / 2) * ∑ n ∈ latticeBox d N, ‖ψt n‖ ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ u ^ (p / δ + ε' / 2) * ‖ψt‖ ^ 2 := mul_le_mul_of_nonneg_left
          (((summable_lp_norm_sq ψt).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans_eq
            (tsum_lp_norm_sq ψt)) (by positivity)
      _ = u ^ (p / δ + ε' / 2) * ‖φ‖ ^ 2 := by rw [H.norm_schrodingerGroup_apply hH t φ]
  let M : ℝ := Real.exp ((c_t / 2) * (N : ℝ) ^ δ); have hM_pos : 0 < M := Real.exp_pos _
  have hpt_out (n : Fin d → ℤ) : ‖n‖ ^ p * ‖ψt n‖ ^ 2 ≤
      M⁻¹ * (‖n‖ ^ (2 * p) * ‖ψt n‖ ^ 2) + M * ‖ψt n‖ ^ 2 := by
    have hnp : ‖n‖ ^ p ≤ M⁻¹ * ‖n‖ ^ (2 * p) + M := by
      rcases le_total (‖n‖ ^ p) M with h | h
      · linarith [show 0 ≤ M⁻¹ * ‖n‖ ^ (2 * p) by positivity]
      · have hm : M * ‖n‖ ^ p ≤ ‖n‖ ^ (2 * p) := by
          rw [mul_comm 2 p, Real.rpow_mul (norm_nonneg _), Real.rpow_two, sq]; gcongr
        have := (mul_le_mul_of_nonneg_left hm (inv_nonneg.2 hM_pos.le)).trans_eq'
          (by rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul])
        linarith [hM_pos]
    calc ‖n‖ ^ p * ‖ψt n‖ ^ 2 ≤ (M⁻¹ * ‖n‖ ^ (2 * p) + M) * ‖ψt n‖ ^ 2 := by gcongr
      _ = M⁻¹ * (‖n‖ ^ (2 * p) * ‖ψt n‖ ^ 2) + M * ‖ψt n‖ ^ 2 := by ring
  have hsum_2p := summable_positionMoment_of_longRangeOp hA (hV i) hφ (by positivity : 0 < 2 * p) t
  have hsum_out : Summable fun n : boxCompl ↦ ‖ψt n.1‖ ^ 2 := (summable_lp_norm_sq ψt).subtype _
  have hout1 : M⁻¹ * (∑' n : boxCompl, ‖n.1‖ ^ (2 * p) * ‖ψt n.1‖ ^ 2) ≤ 1 / 4 := by
    have hb2p := hball_2p (V i) (hV i) t; rw [positionMoment_def] at hb2p
    have h2 := (tsum_subtype_le_univ hsum_2p (fun _ ↦ by positivity) boxCompl).trans hb2p
    have h1t : (1 + |t|) ^ (2 * p) ≤ (2 * Real.exp u) ^ (2 * p) := by
      rw [abs_of_pos ht_pos, ← ht_exp_u]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have hM_inv : M⁻¹ = Real.exp (-(c_t / 2) * (N : ℝ) ^ δ) := by
      dsimp only [M]; rw [← Real.exp_neg]; congr 1; ring
    have hexp_2p : (2 * Real.exp u) ^ (2 * p) = (2 : ℝ) ^ (2 * p) * Real.exp (2 * p * u) := by
      rw [Real.mul_rpow zero_le_two (Real.exp_pos u).le, ← Real.exp_mul, mul_comm u (2 * p)]
    calc M⁻¹ * (∑' n : boxCompl, ‖n.1‖ ^ (2 * p) * ‖ψt n.1‖ ^ 2)
        ≤ Real.exp (-(c_t / 2) * (N : ℝ) ^ δ) * (C_b * (2 * Real.exp u) ^ (2 * p)) := by
          rw [hM_inv]
          exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1t hC_b.le))
            (Real.exp_pos _).le
      _ = C_b * (2 : ℝ) ^ (2 * p) *
            (Real.exp (2 * p * u) * u ^ (0 : ℝ) * Real.exp (-(c_t / 2) * (N : ℝ) ^ δ)) := by
          rw [hexp_2p, Real.rpow_zero]; ring
      _ ≤ C_b * (2 : ℝ) ^ (2 * p) *
            (Real.exp (2 * p * u) * u ^ (0 : ℝ) * Real.exp (-c_eff * u ^ (α * δ))) := by
          gcongr
      _ ≤ 1 / 4 := ha_bd
  have hout2 : M * (∑' n : boxCompl, ‖ψt n.1‖ ^ 2) ≤ 1 / 2 := by
    let e : {m : Fin d → ℤ // (N : ℝ) < ‖m‖} ≃ boxCompl := Equiv.subtypeEquivRight fun m ↦ by
      simp only [boxCompl, Set.mem_compl_iff, Finset.mem_coe, mem_latticeBox_iff_norm_le, not_le]
    obtain ⟨_, hts_t⟩ := htail_t i N hN_ge t hT_ge
    have htsum_eq : ∑' n : boxCompl, ‖ψt n.1‖ ^ 2 =
        ∑' m : {m : Fin d → ℤ // (N : ℝ) < ‖m‖},
          ‖((longRangeOp A (V i)).schrodingerGroup
            (isSelfAdjoint_longRangeOp hA (V i)) t φ) m.1‖ ^ 2 :=
      (e.tsum_eq fun n ↦ ‖ψt n.1‖ ^ 2).symm
    have hMexp : M * Real.exp (-c_t * (N : ℝ) ^ δ) = Real.exp (-(c_t / 2) * (N : ℝ) ^ δ) := by
      dsimp only [M]; rw [← Real.exp_add]; congr 1; ring
    have ht5 : t ^ 5 = Real.exp (5 * u) := by rw [ht_exp_u, ← Real.exp_nat_mul]; norm_num
    have hNd : (N : ℝ) ^ d ≤ u ^ (α * (d : ℝ)) := by
      rw [← Real.rpow_natCast (N : ℝ) d, Real.rpow_mul hu_pos.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (Nat.cast_nonneg _)
    calc M * ∑' n : boxCompl, ‖ψt n.1‖ ^ 2
        ≤ M * (C_t * ((N : ℝ) ^ d + (2 * (M_φ : ℝ) + 1) ^ d) * t ^ 5 *
            Real.exp (-c_t * (N : ℝ) ^ δ) * ‖φ‖ ^ 2) := by
          rw [htsum_eq]; exact mul_le_mul_of_nonneg_left hts_t hM_pos.le
      _ = (C_t * ‖φ‖ ^ 2) *
            (Real.exp (5 * u) * (N : ℝ) ^ d * Real.exp (-(c_t / 2) * (N : ℝ) ^ δ)) +
            (C_t * (2 * (M_φ : ℝ) + 1) ^ d * ‖φ‖ ^ 2) *
              (Real.exp (5 * u) * u ^ (0 : ℝ) * Real.exp (-(c_t / 2) * (N : ℝ) ^ δ)) := by
          rw [← hMexp, ← ht5, Real.rpow_zero]; ring
      _ ≤ (C_t * ‖φ‖ ^ 2) *
            (Real.exp (5 * u) * u ^ (α * (d : ℝ)) * Real.exp (-c_eff * u ^ (α * δ))) +
            (C_t * (2 * (M_φ : ℝ) + 1) ^ d * ‖φ‖ ^ 2) *
              (Real.exp (5 * u) * u ^ (0 : ℝ) * Real.exp (-c_eff * u ^ (α * δ))) := by gcongr
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hb_bd hc_bd
      _ = 1 / 2 := by norm_num
  have hout : ∑' n : boxCompl, ‖n.1‖ ^ p * ‖ψt n.1‖ ^ 2 ≤ 3 / 4 := by
    have hsum_pm' : Summable fun n : boxCompl ↦ ‖n.1‖ ^ p * ‖ψt n.1‖ ^ 2 := hsum_pm.subtype _
    have hsum_2p' : Summable fun n : boxCompl ↦ ‖n.1‖ ^ (2 * p) * ‖ψt n.1‖ ^ 2 :=
      hsum_2p.subtype _
    calc ∑' n : boxCompl, ‖n.1‖ ^ p * ‖ψt n.1‖ ^ 2
        ≤ ∑' n : boxCompl, (M⁻¹ * (‖n.1‖ ^ (2 * p) * ‖ψt n.1‖ ^ 2) + M * ‖ψt n.1‖ ^ 2) :=
          Summable.tsum_le_tsum (fun n ↦ hpt_out n.1) hsum_pm'
            ((hsum_2p'.mul_left _).add (hsum_out.mul_left _))
      _ = M⁻¹ * (∑' n : boxCompl, ‖n.1‖ ^ (2 * p) * ‖ψt n.1‖ ^ 2) +
            M * (∑' n : boxCompl, ‖ψt n.1‖ ^ 2) := by
          rw [(hsum_2p'.mul_left _).tsum_add (hsum_out.mul_left _), tsum_mul_left, tsum_mul_left]
      _ ≤ 1 / 4 + 1 / 2 := add_le_add hout1 hout2
      _ = 3 / 4 := by norm_num
  calc positionMoment H hH p φ t ≤ u ^ (p / δ + ε' / 2) * ‖φ‖ ^ 2 + 3 / 4 := by linarith
    _ ≤ u ^ (p / δ + ε' / 2) * (‖φ‖ ^ 2 + 1) := by nlinarith [hu_1]
    _ ≤ u ^ (p / δ + ε' / 2) * u ^ (ε' / 2) := by gcongr
    _ = u ^ (p / δ + ε') := by rw [← Real.rpow_add hu_pos]; congr 1; ring

private lemma timeAvgPositionMoment_le_of_positionMoment_le_log_uniform {d : ℕ} {ι : Type*}
    {C₁ c₁ : ℝ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    (V : ι → (Fin d → ℤ) → ℝ) (hV : ∀ i : ι, BddAbove (Set.range fun n ↦ |V i n|))
    {M_φ : ℕ} {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2} (hφ : ∀ n, n ∉ latticeBox d M_φ → φ n = 0)
    {p δ ε T₁ C_b : ℝ} (hp : 0 < p) (hδ0 : 0 < δ) (hε : 0 < ε) (hT₁2 : 2 ≤ T₁) (hC_b : 0 < C_b)
    (hball : ∀ (i : ι) (t : ℝ), positionMoment (longRangeOp A (V i))
      (isSelfAdjoint_longRangeOp hA (V i)) p φ t ≤ C_b * (1 + |t|) ^ p)
    (hT₁ : ∀ (i : ι) (t : ℝ), T₁ ≤ t → positionMoment (longRangeOp A (V i))
      (isSelfAdjoint_longRangeOp hA (V i)) p φ t ≤ (Real.log t) ^ (p / δ + ε / 2)) :
    ∃ T₀ ≥ T₁, ∀ i : ι, ∀ T : ℝ, T₀ ≤ T →
      timeAvgPositionMoment (longRangeOp A (V i)) (isSelfAdjoint_longRangeOp hA (V i)) p φ T ≤
        (Real.log T) ^ (p / δ + ε) := by
  set m : ℕ := Nat.ceil p; have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
  have hlim_tail : Tendsto (fun T : ℝ ↦
      (2 * C_b * (2 : ℝ) ^ m * (Nat.factorial m : ℝ)) * (T ^ (m : ℝ) * Real.exp (-1 * T)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_zero (m : ℝ) zero_lt_one).const_mul
        (2 * C_b * (2 : ℝ) ^ m * (Nat.factorial m : ℝ))
  obtain ⟨T₂, hT₂⟩ :=
    eventually_atTop.1 (hlim_tail.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 3))
  have hlim_inv : Tendsto (fun T : ℝ ↦ (2 * T₁ * C_b * (1 + T₁) ^ p) / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.1 <|
    (hlim_inv.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 3)).and
      ((((tendsto_rpow_atTop (by positivity : 0 < p / δ + ε / 2)).comp
        Real.tendsto_log_atTop).eventually_ge_atTop 1).and
        (((tendsto_rpow_atTop (half_pos hε)).comp Real.tendsto_log_atTop).eventually_ge_atTop
          ((2 : ℝ) ^ (p / δ + ε / 2) + 1)))
  refine ⟨max T₁ (max T₂ T₃), le_max_left _ _, fun i T hT ↦ ?_⟩
  set H := longRangeOp A (V i); have hH := isSelfAdjoint_longRangeOp hA (V i)
  have hT_T₁ : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT_T₂ : T₂ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hT_T₃ : T₃ ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have hT2 : 2 ≤ T := hT₁2.trans hT_T₁; have hT_pos : 0 < T := by linarith
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
  obtain ⟨hT_inv, hlog1, hlog2⟩ := hT₃ T hT_T₃
  dsimp only [Function.comp_def] at hlog1 hlog2
  have hT₁_T2 : T₁ ≤ T ^ 2 := hT_T₁.trans (by nlinarith)
  have hf_int := integrableOn_timeAvgPositionMoment_of_longRangeOp hA (hV i) hφ hp hT_pos
  set f : ℝ → ℝ := fun t ↦ Real.exp (-2 * t / T) * positionMoment H hH p φ t
  have hIoc_sub : Set.Ioc T₁ (T ^ 2) ⊆ Set.Ioi (0 : ℝ) :=
    Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by linarith))
  have hsplit1 : ∫ t in Set.Ioi (0 : ℝ), f t =
      (∫ t in Set.Ioc 0 T₁, f t) + (∫ t in Set.Ioc T₁ (T ^ 2), f t) +
        ∫ t in Set.Ioi (T ^ 2), f t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ T₁),
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hf_int.mono_set Set.Ioc_subset_Ioi_self)
        (hf_int.mono_set (Set.Ioi_subset_Ioi (by linarith))),
      ← Set.Ioc_union_Ioi_eq_Ioi hT₁_T2,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hf_int.mono_set hIoc_sub) (hf_int.mono_set (Set.Ioi_subset_Ioi (by positivity)))]; ring
  have hp1 : (2 / T) * ∫ t in Set.Ioc 0 T₁, f t ≤ 1 / 3 := by
    have hle : ∫ t in Set.Ioc 0 T₁, f t ≤ ∫ _t in (0 : ℝ)..T₁, C_b * (1 + T₁) ^ p := by
      rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ T₁)]
      refine setIntegral_mono_on (hf_int.mono_set Set.Ioc_subset_Ioi_self)
        (continuous_const.intervalIntegrable 0 T₁ |>.1) measurableSet_Ioc fun t ht ↦ ?_
      have hexp1 : Real.exp (-2 * t / T) ≤ 1 :=
        Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hT_pos.le)
      have hmom : positionMoment H hH p φ t ≤ C_b * (1 + T₁) ^ p := (hball i t).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (by rw [abs_of_pos ht.1]; linarith [ht.2]) hp.le) hC_b.le)
      exact (mul_le_mul hexp1 hmom (positionMoment_nonneg H hH p φ t) zero_le_one).trans_eq
        (one_mul _)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans
      (by simpa only [show (2 / T) * (T₁ * (C_b * (1 + T₁) ^ p)) =
        (2 * T₁ * C_b * (1 + T₁) ^ p) / T by ring] using hT_inv)
  obtain ⟨he_int0, hexp_int0⟩ := integral_Ioi_exp_neg_mul (a := 0) (div_pos zero_lt_two hT_pos)
  have he_eq (t : ℝ) : Real.exp (-(2 / T) * t) = Real.exp (-2 * t / T) := by congr 1; ring
  have he_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t / T)) (Set.Ioi (0 : ℝ)) := by
    simpa only [he_eq] using he_int0
  have hp2 : (2 / T) * ∫ t in Set.Ioc T₁ (T ^ 2), f t ≤
      (2 : ℝ) ^ (p / δ + ε / 2) * (Real.log T) ^ (p / δ + ε / 2) := by
    have hmono1 : ∫ t in Set.Ioc T₁ (T ^ 2), f t ≤
        ∫ t in Set.Ioc T₁ (T ^ 2), Real.exp (-2 * t / T) * (2 * Real.log T) ^ (p / δ + ε / 2) := by
      refine setIntegral_mono_on (hf_int.mono_set hIoc_sub)
        ((he_int.mono_set hIoc_sub).mul_const _) measurableSet_Ioc fun t ht ↦ ?_
      refine mul_le_mul_of_nonneg_left ((hT₁ i t ht.1.le).trans ?_) (Real.exp_pos _).le
      have hlog_le : Real.log t ≤ 2 * Real.log T := by
        rw [show 2 * Real.log T = Real.log (T ^ 2) by rw [Real.log_pow]; push_cast; ring]
        exact Real.log_le_log (by linarith [ht.1]) ht.2
      exact Real.rpow_le_rpow (Real.log_nonneg (by linarith [ht.1])) hlog_le (by positivity)
    have hmono2 : ∫ t in Set.Ioc T₁ (T ^ 2), Real.exp (-2 * t / T) ≤ T / 2 :=
      (setIntegral_mono_set he_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Eventually.of_forall fun _ hx ↦ hIoc_sub hx)).trans_eq (by
          rw [← funext he_eq, hexp_int0]; simp)
    calc (2 / T) * ∫ t in Set.Ioc T₁ (T ^ 2), f t
        ≤ (2 / T) * ((∫ t in Set.Ioc T₁ (T ^ 2), Real.exp (-2 * t / T)) *
            (2 * Real.log T) ^ (p / δ + ε / 2)) := by
          rw [← integral_mul_const]; exact mul_le_mul_of_nonneg_left hmono1 (by positivity)
      _ ≤ (2 / T) * ((T / 2) * (2 * Real.log T) ^ (p / δ + ε / 2)) := by gcongr
      _ = (2 : ℝ) ^ (p / δ + ε / 2) * (Real.log T) ^ (p / δ + ε / 2) := by
          rw [Real.mul_rpow zero_le_two hlog_pos.le]; field_simp [hT_pos.ne']
  have hp3 : (2 / T) * ∫ t in Set.Ioi (T ^ 2), f t ≤ 1 / 3 := by
    obtain ⟨he_intT0, hexp_intT0⟩ := integral_Ioi_exp_neg_mul (a := T ^ 2) (inv_pos.2 hT_pos)
    have heT_eq (t : ℝ) : Real.exp (-T⁻¹ * t) = Real.exp (-t / T) := by congr 1; ring
    have he_intT : IntegrableOn (fun t : ℝ ↦ Real.exp (-t / T)) (Set.Ioi (T ^ 2)) := by
      simpa only [heT_eq] using he_intT0
    have hint : ∫ t in Set.Ioi (T ^ 2), Real.exp (-t / T) = T * Real.exp (-T) := by
      rw [← funext heT_eq, hexp_intT0, show -T⁻¹ * T ^ 2 = -T by field_simp [hT_pos.ne'],
        div_inv_eq_mul, mul_comm]
    have hmono : ∫ t in Set.Ioi (T ^ 2), f t ≤
        ∫ t in Set.Ioi (T ^ 2), (C_b * (2 * T) ^ m * (Nat.factorial m : ℝ)) *
          Real.exp (-t / T) := by
      refine setIntegral_mono_on (hf_int.mono_set (Set.Ioi_subset_Ioi (by positivity)))
        (he_intT.const_mul _) measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht
      have h1t : (1 + |t|) ^ p ≤ (2 * t) ^ m := by
        have h1 : (1 + |t|) ^ p ≤ (2 * t) ^ p := Real.rpow_le_rpow (by positivity)
          (by rw [abs_of_pos ht_pos]; linarith [ht.out]) hp.le
        have h2 : (2 * t) ^ p ≤ (2 * t) ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [ht.out]) hpm
        rw [Real.rpow_natCast] at h2; exact h1.trans h2
      have hfact : (t / T) ^ m ≤ (Nat.factorial m : ℝ) * Real.exp (t / T) := by
        have h1 := Real.pow_div_factorial_le_exp (t / T) (by positivity) m
        rwa [div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial m : ℝ)), mul_comm] at h1
      have h2t : (2 * t) ^ m = (2 * T) ^ m * (t / T) ^ m := by
        rw [← mul_pow]; congr 1; field_simp [hT_pos.ne']
      calc f t ≤ Real.exp (-2 * t / T) * (C_b * (2 * t) ^ m) := by
            dsimp only [f]; gcongr
            exact (hball i t).trans (mul_le_mul_of_nonneg_left h1t hC_b.le)
        _ ≤ Real.exp (-2 * t / T) * (C_b * ((2 * T) ^ m *
              ((Nat.factorial m : ℝ) * Real.exp (t / T)))) := by rw [h2t]; gcongr
        _ = (C_b * (2 * T) ^ m * (Nat.factorial m : ℝ)) * Real.exp (-t / T) := by
            rw [show Real.exp (-2 * t / T) * (C_b * ((2 * T) ^ m *
                ((Nat.factorial m : ℝ) * Real.exp (t / T)))) =
              (C_b * (2 * T) ^ m * (Nat.factorial m : ℝ)) *
                (Real.exp (-2 * t / T) * Real.exp (t / T)) by ring, ← Real.exp_add]
            congr 2; ring
    calc (2 / T) * ∫ t in Set.Ioi (T ^ 2), f t
        ≤ (2 / T) * ∫ t in Set.Ioi (T ^ 2),
            (C_b * (2 * T) ^ m * (Nat.factorial m : ℝ)) * Real.exp (-t / T) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = (2 / T) * ((C_b * (2 * T) ^ m * (Nat.factorial m : ℝ)) * (T * Real.exp (-T))) := by
          rw [integral_const_mul, hint]
      _ = (2 * C_b * (2 : ℝ) ^ m * (Nat.factorial m : ℝ)) * (T ^ (m : ℝ) * Real.exp (-1 * T)) := by
          rw [mul_pow, Real.rpow_natCast, neg_one_mul]; field_simp [hT_pos.ne']
      _ ≤ 1 / 3 := hT₂ T hT_T₂
  rw [timeAvgPositionMoment_def]; change (2 / T) * ∫ t in Set.Ioi (0 : ℝ), f t ≤ _
  rw [hsplit1, mul_add, mul_add]
  calc (2 / T) * (∫ t in Set.Ioc 0 T₁, f t) + (2 / T) * (∫ t in Set.Ioc T₁ (T ^ 2), f t) +
        (2 / T) * (∫ t in Set.Ioi (T ^ 2), f t)
      ≤ 1 / 3 + (2 : ℝ) ^ (p / δ + ε / 2) * (Real.log T) ^ (p / δ + ε / 2) + 1 / 3 := by
        linarith [hp1, hp2, hp3]
    _ ≤ ((2 : ℝ) ^ (p / δ + ε / 2) + 1) * (Real.log T) ^ (p / δ + ε / 2) := by
        linarith [hlog1]
    _ ≤ (Real.log T) ^ (ε / 2) * (Real.log T) ^ (p / δ + ε / 2) := by gcongr
    _ = (Real.log T) ^ (p / δ + ε) := by rw [← Real.rpow_add hlog_pos]; congr 1; ring

/-- **Potential-uniform single-scale logarithmic quantum dynamical upper bound**:
for an arbitrary family of bounded potentials `V : ι → (Fin d → ℤ) → ℝ` with uniform spectrum
enclosure in `[-K + 1, K - 1]` and uniform sublinear bad-shift counts
`#(badShiftFinset ...) ≤ N ^ (1 - δ)` at a single scale `0 < ε_sub ≤ 1 / 4` (for all `N ≥ N₀`,
`i : ι`, `|E| ≤ K`, `0 < ε ≤ ε₀`), there exists `T₀ > 0` independent of `i` such that both
`timeAvgPositionMoment` and `positionMoment` are at most `(log T) ^ (p / δ + ε)` for all `i : ι`
and `T ≥ T₀`. -/
theorem sublinear_badShift_implies_logarithmic_transport_small_uniform
    {d : ℕ} {ι : Type*} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    (V : ι → (Fin d → ℤ) → ℝ) (hV : ∀ i : ι, BddAbove (Set.range fun n ↦ |V i n|))
    {K c₂ σ₁ δ ε₀ ε_sub : ℝ} (hK : 0 < K) (hc₂ : 0 < c₂) (hσ₁0 : 0 < σ₁) (hσ₁1 : σ₁ < 1)
    (hδ0 : 0 < δ) (hε₀ : 0 < ε₀) (hε_sub0 : 0 < ε_sub) (hε_sub4 : ε_sub ≤ 1 / 4)
    (hspec : ∀ i : ι,
      spectrum ℂ (longRangeOp A (V i)) ⊆ Complex.ofReal '' Set.Icc (-K + 1) (K - 1))
    {N₀ : ℕ} (hN₀ : ∀ (i : ι) (E ε : ℝ), |E| ≤ K → 0 < ε → ε ≤ ε₀ →
      ∀ N : ℕ, N₀ ≤ N → ((badShiftFinset c₂ σ₁ (longRangeOp A (V i))
        (E + ε * Complex.I) N ⌊(N : ℝ) ^ ε_sub⌋₊).card : ℝ) ≤ (N : ℝ) ^ (1 - δ))
    {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (hφ_supp : ∃ M_φ : ℕ, ∀ n, n ∉ latticeBox d M_φ → φ n = 0)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ T₀ > 0, ∀ i : ι, ∀ T : ℝ, T₀ ≤ T →
      timeAvgPositionMoment (longRangeOp A (V i)) (isSelfAdjoint_longRangeOp hA (V i)) p φ T ≤
        (Real.log T) ^ (p / δ + ε) ∧
      positionMoment (longRangeOp A (V i)) (isSelfAdjoint_longRangeOp hA (V i)) p φ T ≤
        (Real.log T) ^ (p / δ + ε) := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have hδ1 : δ ≤ 1 := by
      by_contra hlt
      exact not_sublinear_badShift_of_one_lt_delta_small hA (V i₀) (lt_of_not_ge hlt) hε₀
        (hspec i₀) (hN₀ i₀)
    obtain ⟨M_φ, hφ⟩ := hφ_supp
    obtain ⟨T₁, hT₁2, hT₁⟩ := positionMoment_le_rpow_log_of_small_badShift_uniform
      hA V hV hK hc₂ hσ₁0 hσ₁1 hδ0 hδ1 hε₀ hε_sub0 hε_sub4 hspec hN₀ hφ hp (half_pos hε)
    obtain ⟨C_b, hC_b, hball⟩ := exists_ballistic_bound_positionMoment_uniform hA hφ hp
    obtain ⟨T₀, hT₀1, hT₀⟩ := timeAvgPositionMoment_le_of_positionMoment_le_log_uniform
      hA V hV hφ hp hδ0 hε hT₁2 hC_b (fun i t ↦ hball (V i) (hV i) t) hT₁
    refine ⟨max T₀ (Real.exp 1), by positivity, fun i T hT ↦
      ⟨hT₀ i T ((le_max_left _ _).trans hT), ?_⟩⟩
    have hlog1 : 1 ≤ Real.log T :=
      (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) ((le_max_right _ _).trans hT))).2
        ((le_max_right _ _).trans hT)
    exact (hT₁ i T (hT₀1.trans ((le_max_left _ _).trans hT))).trans
      (Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith))
  · exact ⟨1, zero_lt_one, fun i ↦ absurd ⟨i⟩ hne⟩

/-- **Potential-uniform `[2, ∞)` globalization of an eventual logarithmic transport bound**:
if `timeAvgPositionMoment` and `positionMoment` are uniformly bounded by `(log T) ^ E` (`0 ≤ E`)
for all `i : ι` and `T ≥ T₀`, then by the potential-uniform ballistic upper bound there exists
`C > 0` independent of `i` such that both moments are bounded by `C * (log T) ^ E` for all
`i : ι` and `T ≥ 2`. -/
theorem global_logarithmic_transport_of_eventually_uniform
    {d : ℕ} {ι : Type*} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    (V : ι → (Fin d → ℤ) → ℝ) (hV : ∀ i : ι, BddAbove (Set.range fun n ↦ |V i n|))
    {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (hφ_supp : ∃ M_φ : ℕ, ∀ n, n ∉ latticeBox d M_φ → φ n = 0)
    {p E T₀ : ℝ} (hp : 0 < p) (hE : 0 ≤ E)
    (hT₀ : ∀ i : ι, ∀ T : ℝ, T₀ ≤ T →
      timeAvgPositionMoment (longRangeOp A (V i)) (isSelfAdjoint_longRangeOp hA (V i)) p φ T ≤
        (Real.log T) ^ E ∧
      positionMoment (longRangeOp A (V i)) (isSelfAdjoint_longRangeOp hA (V i)) p φ T ≤
        (Real.log T) ^ E) :
    ∃ C > 0, ∀ i : ι, ∀ T : ℝ, 2 ≤ T →
      timeAvgPositionMoment (longRangeOp A (V i)) (isSelfAdjoint_longRangeOp hA (V i)) p φ T ≤
        C * (Real.log T) ^ E ∧
      positionMoment (longRangeOp A (V i)) (isSelfAdjoint_longRangeOp hA (V i)) p φ T ≤
        C * (Real.log T) ^ E := by
  obtain ⟨M_φ, hφ⟩ := hφ_supp
  obtain ⟨C_b, hC_b, hball⟩ := exists_ballistic_bound_positionMoment_uniform hA hφ hp
  set T_hi : ℝ := max 2 T₀
  have hThi_pos : 0 < T_hi := lt_of_lt_of_le zero_lt_two (le_max_left 2 T₀)
  set m : ℕ := Nat.ceil p; have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K_int : ℝ := C_b * (2 : ℝ) ^ m * (1 + (Nat.factorial m : ℝ) * T_hi ^ m)
  set M_win : ℝ := max (C_b * (1 + T_hi) ^ p) (K_int * T_hi)
  set C : ℝ := max 1 (M_win / (Real.log 2) ^ E)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun i T hT ↦ ?_⟩
  have hlog_ge : (Real.log 2) ^ E ≤ (Real.log T) ^ E :=
    Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log zero_lt_two hT) hE
  have hdiv_le {x : ℝ} (hx : x ≤ M_win) : x ≤ C * (Real.log T) ^ E := by
    have hmw : M_win = (M_win / (Real.log 2) ^ E) * (Real.log 2) ^ E :=
      (div_mul_cancel₀ M_win (Real.rpow_pos_of_pos hlog2_pos E).ne').symm
    exact hx.trans (hmw.trans_le
      (mul_le_mul (le_max_right _ _) hlog_ge (Real.rpow_pos_of_pos hlog2_pos E).le hC_pos.le))
  by_cases hle : T ≤ T_hi
  · set H := longRangeOp A (V i); have hH := isSelfAdjoint_longRangeOp hA (V i)
    refine ⟨hdiv_le ?_, hdiv_le ?_⟩
    · have hint1 :=
        integrableOn_timeAvgPositionMoment_of_longRangeOp hA (hV i) hφ hp (by linarith : 0 < T)
      obtain ⟨he_int0, hexp_int0⟩ := integral_Ioi_exp_neg_mul (a := 0) (inv_pos.2 hThi_pos)
      have hmono : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * t / T) * positionMoment H hH p φ t ≤
          ∫ t in Set.Ioi (0 : ℝ), K_int * Real.exp (-T_hi⁻¹ * t) := by
        refine setIntegral_mono_on hint1 (he_int0.const_mul K_int) measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := ht.out
        have hpow1 : (1 + |t|) ^ p ≤ (1 + t) ^ m := by
          rw [abs_of_pos ht_pos]
          have h1 : (1 + t) ^ p ≤ (1 + t) ^ (m : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hpm
          rwa [Real.rpow_natCast] at h1
        have hpow2 : (1 + t) ^ m ≤ (2 : ℝ) ^ m * (1 + t ^ m) := by
          rcases le_total t 1 with ht1 | ht1
          · exact (pow_le_pow_left₀ (by linarith) (by linarith : 1 + t ≤ 2) m).trans
              (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht_pos.le m]))
          · calc (1 + t) ^ m ≤ (2 * t) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
              _ = (2 : ℝ) ^ m * t ^ m := mul_pow 2 t m
              _ ≤ (2 : ℝ) ^ m * (1 + t ^ m) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hfact : 1 + t ^ m ≤ (1 + (Nat.factorial m : ℝ) * T_hi ^ m) * Real.exp (t / T_hi) := by
          have h1 : (1 : ℝ) ≤ Real.exp (t / T_hi) := Real.one_le_exp (by positivity)
          have h2 : (t / T_hi) ^ m ≤ (Nat.factorial m : ℝ) * Real.exp (t / T_hi) := by
            have h := Real.pow_div_factorial_le_exp (t / T_hi) (by positivity) m
            rwa [div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial m : ℝ)), mul_comm] at h
          have h3 : t ^ m = T_hi ^ m * (t / T_hi) ^ m := by
            rw [← mul_pow]; congr 1; field_simp [hThi_pos.ne']
          have h4 : t ^ m ≤ (Nat.factorial m : ℝ) * T_hi ^ m * Real.exp (t / T_hi) := by
            rw [h3]
            calc T_hi ^ m * (t / T_hi) ^ m
                ≤ T_hi ^ m * ((Nat.factorial m : ℝ) * Real.exp (t / T_hi)) := by gcongr
              _ = (Nat.factorial m : ℝ) * T_hi ^ m * Real.exp (t / T_hi) := by ring
          linarith
        have hexp_le : Real.exp (-2 * t / T) ≤ Real.exp (-2 * t / T_hi) := Real.exp_le_exp.2 (by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          nlinarith [ht_pos, inv_anti₀ (by linarith : (0 : ℝ) < T) hle])
        calc Real.exp (-2 * t / T) * positionMoment H hH p φ t
            ≤ Real.exp (-2 * t / T_hi) *
                (C_b * ((2 : ℝ) ^ m * ((1 + (Nat.factorial m : ℝ) * T_hi ^ m) *
                  Real.exp (t / T_hi)))) :=
              mul_le_mul hexp_le
                ((hball (V i) (hV i) t).trans (mul_le_mul_of_nonneg_left
                  (hpow1.trans (hpow2.trans (mul_le_mul_of_nonneg_left hfact (by positivity))))
                  hC_b.le))
                (positionMoment_nonneg H hH p φ t) (Real.exp_pos _).le
          _ = K_int * Real.exp (-T_hi⁻¹ * t) := by
              dsimp only [K_int]
              rw [show Real.exp (-2 * t / T_hi) *
                  (C_b * ((2 : ℝ) ^ m * ((1 + (Nat.factorial m : ℝ) * T_hi ^ m) *
                    Real.exp (t / T_hi)))) =
                C_b * (2 : ℝ) ^ m * (1 + (Nat.factorial m : ℝ) * T_hi ^ m) *
                  (Real.exp (-2 * t / T_hi) * Real.exp (t / T_hi)) by ring, ← Real.exp_add]
              congr 2; field_simp [hThi_pos.ne']; ring
      have hint_nonneg : 0 ≤ ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-2 * t / T) * positionMoment H hH p φ t :=
        integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (positionMoment_nonneg H hH p φ _)
      rw [timeAvgPositionMoment_def]
      calc (2 / T) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * t / T) * positionMoment H hH p φ t
          ≤ 1 * ∫ t in Set.Ioi (0 : ℝ), K_int * Real.exp (-T_hi⁻¹ * t) :=
            mul_le_mul ((div_le_one (by linarith)).2 hT) hmono hint_nonneg zero_le_one
        _ = K_int * T_hi := by rw [one_mul, integral_const_mul, hexp_int0]; simp
        _ ≤ M_win := le_max_right _ _
    · exact (hball (V i) (hV i) T).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (by positivity) (by rw [abs_of_nonneg (by linarith)]; linarith) hp.le) hC_b.le).trans
          (le_max_left _ _))
  · obtain ⟨h1, h2⟩ := hT₀ i T ((le_max_right 2 T₀).trans (le_of_not_ge hle))
    have hln : 0 ≤ (Real.log T) ^ E :=
      (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) E).le
    exact ⟨h1.trans (le_mul_of_one_le_left hln (le_max_left _ _)),
      h2.trans (le_mul_of_one_le_left hln (le_max_left _ _))⟩

/-- **Potential-uniform Liu's Multidimensional Logarithmic Quantum Dynamical Upper Bound**:
under sublinear bad-shift counts `#(badShiftFinset ...) ≤ N ^ (1 - δ)` uniformly over a family of
bounded potentials `V : ι → (Fin d → ℤ) → ℝ`, `E ∈ [-K, K]`, and `0 < ε ≤ ε₀` for
`N₁ = ⌊N ^ ε_sub⌋₊`, every compactly supported state `φ` satisfies
`timeAvgPositionMoment (longRangeOp A (V i)) _ p φ T ≤ (log T) ^ (p / δ + ε)` and
`positionMoment (longRangeOp A (V i)) _ p φ T ≤ (log T) ^ (p / δ + ε)` for all `i : ι` and all
`T ≥ T₀`, with `T₀ > 0` independent of `i`. -/
theorem sublinear_badShift_implies_logarithmic_transport_uniform
    {d : ℕ} {ι : Type*} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    (V : ι → (Fin d → ℤ) → ℝ) (hV : ∀ i : ι, BddAbove (Set.range fun n ↦ |V i n|))
    {K c₂ σ₁ δ ε₀ : ℝ} (hK : 0 < K) (hc₂ : 0 < c₂) (hσ₁0 : 0 < σ₁) (hσ₁1 : σ₁ < 1)
    (hδ0 : 0 < δ) (hε₀ : 0 < ε₀)
    (hspec : ∀ i : ι,
      spectrum ℂ (longRangeOp A (V i)) ⊆ Complex.ofReal '' Set.Icc (-K + 1) (K - 1))
    (hsub : ∀ ε_sub : ℝ, 0 < ε_sub → ∃ N₀ : ℕ, ∀ (i : ι) (E ε : ℝ), |E| ≤ K → 0 < ε → ε ≤ ε₀ →
      ∀ N : ℕ, N₀ ≤ N → ((badShiftFinset c₂ σ₁ (longRangeOp A (V i))
        (E + ε * Complex.I) N ⌊(N : ℝ) ^ ε_sub⌋₊).card : ℝ) ≤ (N : ℝ) ^ (1 - δ))
    {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (hφ_supp : ∃ M_φ : ℕ, ∀ n, n ∉ latticeBox d M_φ → φ n = 0)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ T₀ > 0, ∀ i : ι, ∀ T : ℝ, T₀ ≤ T →
      timeAvgPositionMoment (longRangeOp A (V i)) (isSelfAdjoint_longRangeOp hA (V i)) p φ T ≤
        (Real.log T) ^ (p / δ + ε) ∧
      positionMoment (longRangeOp A (V i)) (isSelfAdjoint_longRangeOp hA (V i)) p φ T ≤
        (Real.log T) ^ (p / δ + ε) := by
  obtain ⟨N₀, hN₀⟩ := hsub (1 / 4 : ℝ) (by norm_num)
  exact sublinear_badShift_implies_logarithmic_transport_small_uniform
    hA V hV hK hc₂ hσ₁0 hσ₁1 hδ0 hε₀ (by norm_num) le_rfl hspec hN₀ hφ_supp hp hε

/-- Potential-uniform `[2, ∞)` wrapper for Liu's multidimensional logarithmic quantum dynamical
upper bound: under the hypotheses of `sublinear_badShift_implies_logarithmic_transport_uniform`,
there exists `C > 0` independent of `i : ι` such that both `timeAvgPositionMoment` and
`positionMoment` are at most `C * (log T) ^ (p / δ + ε)` for all `i : ι` and `T ≥ 2`. -/
theorem exists_logarithmic_transport_bound_of_sublinear_badShift_uniform
    {d : ℕ} {ι : Type*} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    (V : ι → (Fin d → ℤ) → ℝ) (hV : ∀ i : ι, BddAbove (Set.range fun n ↦ |V i n|))
    {K c₂ σ₁ δ ε₀ : ℝ} (hK : 0 < K) (hc₂ : 0 < c₂) (hσ₁0 : 0 < σ₁) (hσ₁1 : σ₁ < 1)
    (hδ0 : 0 < δ) (hε₀ : 0 < ε₀)
    (hspec : ∀ i : ι,
      spectrum ℂ (longRangeOp A (V i)) ⊆ Complex.ofReal '' Set.Icc (-K + 1) (K - 1))
    (hsub : ∀ ε_sub : ℝ, 0 < ε_sub → ∃ N₀ : ℕ, ∀ (i : ι) (E ε : ℝ), |E| ≤ K → 0 < ε → ε ≤ ε₀ →
      ∀ N : ℕ, N₀ ≤ N → ((badShiftFinset c₂ σ₁ (longRangeOp A (V i))
        (E + ε * Complex.I) N ⌊(N : ℝ) ^ ε_sub⌋₊).card : ℝ) ≤ (N : ℝ) ^ (1 - δ))
    {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (hφ_supp : ∃ M_φ : ℕ, ∀ n, n ∉ latticeBox d M_φ → φ n = 0)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ C > 0, ∀ i : ι, ∀ T : ℝ, 2 ≤ T →
      timeAvgPositionMoment (longRangeOp A (V i)) (isSelfAdjoint_longRangeOp hA (V i)) p φ T ≤
        C * (Real.log T) ^ (p / δ + ε) ∧
      positionMoment (longRangeOp A (V i)) (isSelfAdjoint_longRangeOp hA (V i)) p φ T ≤
        C * (Real.log T) ^ (p / δ + ε) := by
  obtain ⟨T₀, _, hT₀⟩ := sublinear_badShift_implies_logarithmic_transport_uniform
    hA V hV hK hc₂ hσ₁0 hσ₁1 hδ0 hε₀ hspec hsub hφ_supp hp hε
  exact global_logarithmic_transport_of_eventually_uniform hA V hV hφ_supp hp (by positivity) hT₀

/-- **Liu's Multidimensional Logarithmic Quantum Dynamical Upper Bound** (`[LiuQD23, Cor. 2.3]`):
under sublinear bad-shift counts `#(badShiftFinset ...) ≤ N ^ (1 - δ)` uniformly in `E ∈ [-K, K]`
and `0 < ε ≤ ε₀` for `N₁ = ⌊N ^ ε_sub⌋₊`, every compactly supported state `φ` satisfies
`timeAvgPositionMoment H hH p φ T ≤ (log T) ^ (p / δ + ε)` and
`positionMoment H hH p φ T ≤ (log T) ^ (p / δ + ε)` for all sufficiently large `T`. -/
theorem sublinear_badShift_implies_logarithmic_transport {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {K c₂ σ₁ δ ε₀ : ℝ} (hK : 0 < K) (hc₂ : 0 < c₂) (hσ₁0 : 0 < σ₁) (hσ₁1 : σ₁ < 1)
    (hδ0 : 0 < δ) (hε₀ : 0 < ε₀)
    (hspec : spectrum ℂ (longRangeOp A V) ⊆ Complex.ofReal '' Set.Icc (-K + 1) (K - 1))
    (hsub : ∀ ε_sub : ℝ, 0 < ε_sub → ∃ N₀ : ℕ, ∀ (E ε : ℝ), |E| ≤ K → 0 < ε → ε ≤ ε₀ →
      ∀ N : ℕ, N₀ ≤ N → ((badShiftFinset c₂ σ₁ (longRangeOp A V)
        (E + ε * Complex.I) N ⌊(N : ℝ) ^ ε_sub⌋₊).card : ℝ) ≤ (N : ℝ) ^ (1 - δ))
    {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (hφ_supp : ∃ M_φ : ℕ, ∀ n, n ∉ latticeBox d M_φ → φ n = 0)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ T₀ > 0, ∀ T : ℝ, T₀ ≤ T →
      timeAvgPositionMoment (longRangeOp A V) (isSelfAdjoint_longRangeOp hA V) p φ T ≤
        (Real.log T) ^ (p / δ + ε) ∧
      positionMoment (longRangeOp A V) (isSelfAdjoint_longRangeOp hA V) p φ T ≤
        (Real.log T) ^ (p / δ + ε) := by
  obtain ⟨T₀, hT₀_pos, hT₀⟩ := sublinear_badShift_implies_logarithmic_transport_uniform
    (ι := Unit) hA (fun _ ↦ V) (fun _ ↦ hV) hK hc₂ hσ₁0 hσ₁1 hδ0 hε₀ (fun _ ↦ hspec)
    (fun ε_sub hε_sub ↦ by
      obtain ⟨N₀, hN₀⟩ := hsub ε_sub hε_sub
      exact ⟨N₀, fun _ ↦ hN₀⟩)
    hφ_supp hp hε
  exact ⟨T₀, hT₀_pos, hT₀ ()⟩

/-- Global `[2, ∞)` wrapper for Liu's multidimensional logarithmic quantum dynamical upper bound:
under the hypotheses of `sublinear_badShift_implies_logarithmic_transport`, there exists `C > 0`
such that `timeAvgPositionMoment H hH p φ T ≤ C * (log T) ^ (p / δ + ε)` and
`positionMoment H hH p φ T ≤ C * (log T) ^ (p / δ + ε)` for all `T ≥ 2`. -/
theorem exists_logarithmic_transport_bound_of_sublinear_badShift {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {K c₂ σ₁ δ ε₀ : ℝ} (hK : 0 < K) (hc₂ : 0 < c₂) (hσ₁0 : 0 < σ₁) (hσ₁1 : σ₁ < 1)
    (hδ0 : 0 < δ) (hε₀ : 0 < ε₀)
    (hspec : spectrum ℂ (longRangeOp A V) ⊆ Complex.ofReal '' Set.Icc (-K + 1) (K - 1))
    (hsub : ∀ ε_sub : ℝ, 0 < ε_sub → ∃ N₀ : ℕ, ∀ (E ε : ℝ), |E| ≤ K → 0 < ε → ε ≤ ε₀ →
      ∀ N : ℕ, N₀ ≤ N → ((badShiftFinset c₂ σ₁ (longRangeOp A V)
        (E + ε * Complex.I) N ⌊(N : ℝ) ^ ε_sub⌋₊).card : ℝ) ≤ (N : ℝ) ^ (1 - δ))
    {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (hφ_supp : ∃ M_φ : ℕ, ∀ n, n ∉ latticeBox d M_φ → φ n = 0)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ C > 0, ∀ T : ℝ, 2 ≤ T →
      timeAvgPositionMoment (longRangeOp A V) (isSelfAdjoint_longRangeOp hA V) p φ T ≤
        C * (Real.log T) ^ (p / δ + ε) ∧
      positionMoment (longRangeOp A V) (isSelfAdjoint_longRangeOp hA V) p φ T ≤
        C * (Real.log T) ^ (p / δ + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_logarithmic_transport_bound_of_sublinear_badShift_uniform
    (ι := Unit) hA (fun _ ↦ V) (fun _ ↦ hV) hK hc₂ hσ₁0 hσ₁1 hδ0 hε₀ (fun _ ↦ hspec)
    (fun ε_sub hε_sub ↦ by
      obtain ⟨N₀, hN₀⟩ := hsub ε_sub hε_sub
      exact ⟨N₀, fun _ ↦ hN₀⟩)
    hφ_supp hp hε
  exact ⟨C, hC_pos, hC ()⟩

/-! ### 5. Non-Vacuity Witness -/

/-- Active `[Nontrivial]` witness for `sublinear_badShift_implies_logarithmic_transport` and
`exists_logarithmic_transport_bound_of_sublinear_badShift`: on the nontrivial 1-site Hilbert space
`lp (fun _ : Fin 0 → ℤ ↦ ℂ) 2` with `A = 0`, `V = 0`, `K = 2`, `c₂ = 1`, `σ₁ = 1 / 2`,
`δ = 1`, `ε₀ = 1`, and unit state `φ = lp.single 2 0 1`, all hypotheses of both theorems hold and
`timeAvgPositionMoment` and `positionMoment` vanish identically. -/
theorem logarithmic_transport_witness_zero :
    let A : (Fin 0 → ℤ) → (Fin 0 → ℤ) → ℂ := fun _ _ ↦ 0
    let V : (Fin 0 → ℤ) → ℝ := fun _ ↦ 0
    let H := longRangeOp A V
    let hH := isSelfAdjoint_longRangeOp (isLongRangeKernel_zero 0) V
    let φ : lp (fun _ : Fin 0 → ℤ ↦ ℂ) 2 := lp.single 2 0 1
    Nontrivial (lp (fun _ : Fin 0 → ℤ ↦ ℂ) 2) ∧
      (∀ T : ℝ, 2 ≤ T →
        timeAvgPositionMoment H hH 1 φ T = 0 ∧ positionMoment H hH 1 φ T = 0) ∧
      (∃ C > 0, ∀ T : ℝ, 2 ≤ T →
        timeAvgPositionMoment H hH 1 φ T ≤ C * (Real.log T) ^ ((1 : ℝ) / 1 + 1) ∧
        positionMoment H hH 1 φ T ≤ C * (Real.log T) ^ ((1 : ℝ) / 1 + 1)) := by
  intro A V H hH φ
  have hnt : Nontrivial (lp (fun _ : Fin 0 → ℤ ↦ ℂ) 2) :=
    ⟨⟨lp.single 2 0 1, 0, fun h ↦ by simpa using congrArg (fun f : lp _ 2 ↦ f 0) h⟩⟩
  have hA : IsLongRangeKernel 1 1 A := isLongRangeKernel_zero 0
  have hV : BddAbove (Set.range fun n ↦ |V n|) := ⟨0, by rintro _ ⟨_, rfl⟩; simp [V]⟩
  have hHop : H = 0 := by
    ext u n; rw [longRangeOp_apply hA hV]; dsimp only [A, V]; simp
  have hspec : spectrum ℂ H ⊆ Complex.ofReal '' Set.Icc (-2 + 1) (2 - 1) := by
    intro z hz
    have hz0 : z = 0 := by
      by_contra hne
      exact (spectrum.notMem_iff.2 ⟨⟨z • ContinuousLinearMap.id ℂ _,
        z⁻¹ • ContinuousLinearMap.id ℂ _, by ext; simp [hne], by ext; simp [hne]⟩, by
        rw [hHop, sub_zero, Algebra.algebraMap_eq_smul_one]
        change z • ContinuousLinearMap.id ℂ _ = z • 1; rw [ContinuousLinearMap.one_def]⟩) hz
    exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp [hz0]⟩
  have hsub : ∀ ε_sub : ℝ, 0 < ε_sub → ∃ N₀ : ℕ, ∀ (E ε : ℝ), |E| ≤ 2 → 0 < ε → ε ≤ 1 →
      ∀ N : ℕ, N₀ ≤ N → ((badShiftFinset 1 (1 / 2) H
        (E + ε * Complex.I) N ⌊(N : ℝ) ^ ε_sub⌋₊).card : ℝ) ≤ (N : ℝ) ^ (1 - (1 : ℝ)) := by
    intro ε_sub _
    refine ⟨0, fun E ε _ _ _ N _ ↦ ?_⟩
    have hsub_box :
        badShiftFinset 1 (1 / 2) H (E + ε * Complex.I) N ⌊(N : ℝ) ^ ε_sub⌋₊ ⊆ latticeBox 0 N :=
      fun n hn ↦ (mem_badShiftFinset_iff.1 hn).1
    have hcard :
        ((badShiftFinset 1 (1 / 2) H (E + ε * Complex.I) N ⌊(N : ℝ) ^ ε_sub⌋₊).card : ℝ) ≤
          ((latticeBox 0 N).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_box
    rw [card_latticeBox_real, pow_zero] at hcard
    simpa using hcard
  have hφ_supp : ∃ M_φ : ℕ, ∀ n, n ∉ latticeBox 0 M_φ → φ n = 0 :=
    ⟨0, fun n hn ↦ absurd (by rw [Subsingleton.elim n 0]; simp : n ∈ latticeBox 0 0) hn⟩
  refine ⟨hnt, fun T _ ↦ ⟨timeAvgPositionMoment_zero_single_zero 0 zero_lt_one T,
    positionMoment_zero_single_zero 0 zero_lt_one T⟩, ?_⟩
  exact exists_logarithmic_transport_bound_of_sublinear_badShift hA hV (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hspec hsub hφ_supp
    zero_lt_one zero_lt_one

end Dynamics
