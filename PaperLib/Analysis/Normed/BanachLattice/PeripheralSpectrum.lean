module

public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import PaperLib.Analysis.Normed.BanachLattice.OrderedOperator
public import PaperLib.Analysis.Normed.ComplexificationSpectrum
public import PaperLib.Analysis.Spectral.RieszProjection.PowerConvergence

import PaperLib.Analysis.Normed.BanachLattice.BandProjection
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Pringsheim–Schaefer Theorem, Dual Eigenfunctionals, and Peripheral Point Spectrum

This module develops spectral theory for positive operators on ordered Banach spaces, Banach
lattices, and spaces of continuous real-valued functions on compact spaces under standard Lean
axioms:
1. **Neumann resolvent series and Pringsheim–Schaefer theorem**:
   `mem_resolventSet_of_gelfandRadius_lt`, `hasSum_resolvent_of_gelfandRadius_lt`,
   `hasSum_resolvent_apply_of_gelfandRadius_lt`, `isPositiveLinearMap_resolvent`,
   `exists_norm_resolvent_complexify_le`, `gelfandRadius_mem_spectrum`,
   `ofReal_gelfandRadius_mem_spectrum_complexify`, `exists_approx_pos_eigenvector_gelfandRadius`.
2. **Schaefer dual eigenfunctional theorem and strict positivity**:
   `exists_dual_eigenvector_gelfandRadius`, `isStrictlyPositiveDual_of_isIdealIrreducible`.
3. **Peripheral point spectrum, cyclicity, and mean-ergodic duality on `C(A, ℝ)`**:
   `complexAbsMap`, `complexify_abs_le`,
   `exists_strictlyPositiveDual_fixed_of_isIdealIrreducible`,
   `exists_strictlyPos_fixed_of_peripheral_eigenvalue`, `eigenspace_one_eq_span`,
   `eigenspace_complexify_one_eq_span`, `pos_eigenvector_unique`,
   `hasEigenvalue_pow_of_peripheral_eigenvalue`,
   `eq_one_of_peripheral_eigenvalue_of_eventuallyStronglyPositive`,
   `dual_fixedSpace_eq_span_of_isMeanErgodicOp`.
4. **Concrete witnesses on `C(Bool, ℝ)`**: `swapBoolOp`, `avgBoolOp`, `swapBoolOp_witness`,
   `avgBoolOp_witness`.
-/

public section

noncomputable section

open Filter Metric Set Topology TauCeti TauCeti.Complexification
open scoped NNReal

namespace BanachLattice

/-! ### Part 1: Neumann Resolvent Series and the Pringsheim–Schaefer Theorem -/

section NeumannAndPringsheimSchaefer

private lemma neumann_exists_inv_and_hasSum {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] {a : A} {z : 𝕜} (hz : gelfandRadius a < ‖z‖) :
    z ∈ resolventSet 𝕜 a ∧ HasSum (fun n : ℕ ↦ (z⁻¹ ^ (n + 1)) • a ^ n) (resolvent a z) := by
  have hz_pos : 0 < ‖z‖ := (gelfandRadius_nonneg a).trans_lt hz
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  let r : ℝ := (gelfandRadius a + ‖z‖) / 2
  have hr_lt : gelfandRadius a < r := by dsimp [r]; linarith
  have hq0 : 0 ≤ r / ‖z‖ := div_nonneg ((gelfandRadius_nonneg a).trans hr_lt.le) hz_pos.le
  have hq1 : r / ‖z‖ < 1 := (div_lt_one hz_pos).mpr (by dsimp [r]; linarith)
  obtain ⟨C, _, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a hr_lt
  have hnorm_n (n : ℕ) : ‖(z⁻¹ ^ n) • a ^ n‖ ≤ C * (r / ‖z‖) ^ n := by
    rw [norm_smul, norm_pow, norm_inv]
    exact (mul_le_mul_of_nonneg_left (hpow n) (by positivity)).trans_eq
      (by rw [div_eq_mul_inv, mul_pow]; ring)
  let S : A := ∑' n : ℕ, (z⁻¹ ^ (n + 1)) • a ^ n
  have hS : HasSum (fun n : ℕ ↦ (z⁻¹ ^ (n + 1)) • a ^ n) S :=
    (Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left (‖z‖⁻¹ * C))
      fun n ↦ by
        rw [pow_succ', mul_smul, norm_smul, norm_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hnorm_n n) (by positivity)).hasSum
  have hlim1 : Tendsto (fun N : ℕ ↦ (1 : A) - (z⁻¹ ^ N) • a ^ N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (squeeze_zero_norm hnorm_n
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C))
  have htel_l (N : ℕ) : (algebraMap 𝕜 A z - a) * ∑ n ∈ Finset.range N, (z⁻¹ ^ (n + 1)) • a ^ n =
      1 - (z⁻¹ ^ N) • a ^ N := by
    rw [Finset.mul_sum]; simp_rw [show ∀ n, (algebraMap 𝕜 A z - a) * ((z⁻¹ ^ (n + 1)) • a ^ n) =
        (z⁻¹ ^ n) • a ^ n - (z⁻¹ ^ (n + 1)) • a ^ (n + 1) from fun n ↦ by
      rw [Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_smul_comm, one_mul, mul_smul_comm,
        ← pow_succ', pow_succ', ← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]]
    simpa using Finset.sum_range_sub' (fun n : ℕ ↦ (z⁻¹ ^ n) • a ^ n) N
  have hmul_l : (algebraMap 𝕜 A z - a) * S = 1 := tendsto_nhds_unique (((continuous_const.mul
    continuous_id).tendsto S).comp hS.tendsto_sum_nat) (hlim1.congr fun N ↦ (htel_l N).symm)
  have hmul_r : S * (algebraMap 𝕜 A z - a) = 1 := tendsto_nhds_unique (((continuous_id.mul
    continuous_const).tendsto S).comp hS.tendsto_sum_nat) (hlim1.congr fun N ↦
      ((Commute.sum_right _ _ _ fun n _ ↦ (((Algebra.commute_algebraMap_left z a).sub_left
        (Commute.refl a)).pow_right n).smul_right _).eq.symm.trans (htel_l N)).symm)
  have hres := spectrum.mem_resolventSet_of_left_right_inverse hmul_l hmul_r
  exact ⟨hres, ((spectrum.resolvent_eq hres).symm ▸
    Units.eq_inv_of_mul_eq_one_right (by simpa [hres.unit_spec] using hmul_r)) ▸ hS⟩

/-- Every scalar `z : 𝕜` with `gelfandRadius a < ‖z‖` belongs to `resolventSet 𝕜 a`. -/
theorem mem_resolventSet_of_gelfandRadius_lt {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] {a : A} {z : 𝕜} (hz : gelfandRadius a < ‖z‖) :
    z ∈ resolventSet 𝕜 a := (neumann_exists_inv_and_hasSum hz).1

/-- Convergent Neumann series for `resolvent a z` when `gelfandRadius a < ‖z‖`. -/
theorem hasSum_resolvent_of_gelfandRadius_lt {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] {a : A} {z : 𝕜} (hz : gelfandRadius a < ‖z‖) :
    HasSum (fun n : ℕ ↦ (z⁻¹ ^ (n + 1)) • a ^ n) (resolvent a z) :=
  (neumann_exists_inv_and_hasSum hz).2

private lemma isPositiveLinearMap_pow {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] {T : E →L[ℝ] E} (hT : IsPositiveLinearMap T) :
    ∀ n : ℕ, IsPositiveLinearMap (T ^ n)
  | 0 => fun _ hx ↦ by simpa using hx
  | n + 1 => fun _ hx ↦
    by rw [pow_succ', mul_apply_eq_comp]; exact hT (isPositiveLinearMap_pow hT n hx)

/-- Pointwise Neumann series for `resolvent T z x` when `gelfandRadius T < ‖z‖`. -/
theorem hasSum_resolvent_apply_of_gelfandRadius_lt {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E} {z : 𝕜}
    (hz : gelfandRadius T < ‖z‖) (x : E) :
    HasSum (fun n : ℕ ↦ (z⁻¹ ^ (n + 1)) • (T ^ n) x) (resolvent T z x) := by
  simpa using (ContinuousLinearMap.apply 𝕜 E x).hasSum (hasSum_resolvent_of_gelfandRadius_lt hz)

/-- For positive `T : E →L[ℝ] E` on a real Banach space with a closed positive cone,
`resolvent T s` is positive for `s > gelfandRadius T`. -/
theorem isPositiveLinearMap_resolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Preorder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    (hclosed : IsClosed {x : E | 0 ≤ x}) {T : E →L[ℝ] E} (hT : IsPositiveLinearMap T)
    {s : ℝ} (hs : gelfandRadius T < s) : IsPositiveLinearMap (resolvent T s) := by
  have hs_pos : 0 < s := (gelfandRadius_nonneg T).trans_lt hs
  exact fun x hx ↦ hclosed.mem_of_tendsto (hasSum_resolvent_apply_of_gelfandRadius_lt
      (by rwa [Real.norm_eq_abs, abs_of_pos hs_pos]) x).tendsto_sum_nat <|
    Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun n _ ↦
      smul_nonneg (pow_nonneg (inv_nonneg.mpr hs_pos.le) _) (isPositiveLinearMap_pow hT n hx)

/-- Order-norm domination of the complexified resolvent on a real Banach space with a closed
generating normal cone. -/
theorem exists_norm_resolvent_complexify_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Preorder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    (hclosed : IsClosed {x : E | 0 ≤ x}) (hgen : IsGeneratingCone E) (hnorm : IsNormalCone E) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : E →L[ℝ] E}, IsPositiveLinearMap T → ∀ {μ : ℂ},
      gelfandRadius T < ‖μ‖ → ‖resolvent T.complexify μ‖ ≤ K * ‖resolvent T ‖μ‖‖ := by
  obtain ⟨M, hM, hM_le⟩ := hnorm.norm_le_of_le_of_le
  obtain ⟨c, hc, hdecomp⟩ := exists_decomp_norm_le_of_isGeneratingCone hclosed hgen
  refine ⟨8 * M * c, by positivity, fun {T} hT {μ} hμ ↦ ?_⟩
  have hμ_pos : 0 < ‖μ‖ := (gelfandRadius_nonneg T).trans_lt hμ
  have hμ_comp : gelfandRadius T.complexify < ‖μ‖ :=
    (ContinuousLinearMap.gelfandRadius_complexify T).symm ▸ hμ
  have hμ_real : gelfandRadius T < ‖(‖μ‖ : ℝ)‖ := by rwa [Real.norm_eq_abs, abs_of_pos hμ_pos]
  have hpart {x : E} (hx : 0 ≤ x) {v : E} {α : ℕ → ℝ} (hα : ∀ n, |α n| ≤ ‖μ‖⁻¹ ^ (n + 1))
      (hv : HasSum (fun n ↦ α n • (T ^ n) x) v) : ‖v‖ ≤ 2 * M * ‖resolvent T ‖μ‖‖ * ‖x‖ := by
    have hsumR := hasSum_resolvent_apply_of_gelfandRadius_lt hμ_real x
    have hlow : -resolvent T ‖μ‖ x ≤ v := sub_nonneg.mp <| sub_neg_eq_add v _ ▸
      hclosed.mem_of_tendsto (hv.add hsumR).tendsto_sum_nat
        (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun n _ ↦
          add_smul (α n) (‖μ‖⁻¹ ^ (n + 1)) ((T ^ n) x) ▸
            smul_nonneg (by linarith [(abs_le.mp (hα n)).1]) (isPositiveLinearMap_pow hT n hx))
    have hhigh : v ≤ resolvent T ‖μ‖ x := sub_nonneg.mp <|
      hclosed.mem_of_tendsto (hsumR.sub hv).tendsto_sum_nat
        (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun n _ ↦
          sub_smul (‖μ‖⁻¹ ^ (n + 1)) (α n) ((T ^ n) x) ▸
            smul_nonneg (by linarith [(abs_le.mp (hα n)).2]) (isPositiveLinearMap_pow hT n hx))
    have h1 := hM_le _ _ _ hlow hhigh; rw [norm_neg, ← two_mul] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((resolvent T ‖μ‖).le_opNorm x) zero_le_two) hM.le).trans_eq (by ring))
  have hnonneg (x : E) (hx : 0 ≤ x) :
      ‖resolvent T.complexify μ (ofReal x)‖ ≤ 4 * M * ‖resolvent T ‖μ‖‖ * ‖x‖ := by
    have hsumC := hasSum_resolvent_apply_of_gelfandRadius_lt hμ_comp (ofReal x)
    have hcomp (L : Complexification E →L[ℝ] E) (f : ℂ → ℝ) (hf : ∀ w : ℂ, |f w| ≤ ‖w‖)
        (hL : ∀ (y : E) (w : ℂ), L (w • ofReal y) = f w • y) :
        ‖L (resolvent T.complexify μ (ofReal x))‖ ≤ 2 * M * ‖resolvent T ‖μ‖‖ * ‖x‖ :=
      hpart hx (fun n ↦ (hf _).trans_eq (by rw [norm_pow, norm_inv]))
        ((L.hasSum hsumC).congr_fun fun n ↦ by
          rw [← ContinuousLinearMap.complexify_pow, ContinuousLinearMap.complexify_ofReal, hL])
    have hre := hcomp (reCLM E) Complex.re Complex.abs_re_le_norm fun _ _ ↦ by simp [smul_re]
    have him := hcomp (imCLM E) Complex.im Complex.abs_im_le_norm fun _ _ ↦ by simp [smul_im]
    simp only [reCLM_apply, imCLM_apply] at hre him
    linarith [norm_le_norm_re_add_norm_im (resolvent T.complexify μ (ofReal x))]
  have hreal (x : E) :
      ‖resolvent T.complexify μ (ofReal x)‖ ≤ 4 * M * c * ‖resolvent T ‖μ‖‖ * ‖x‖ := by
    obtain ⟨y, z, hy0, hz0, rfl, hyz⟩ := hdecomp x
    rw [show ofReal (y - z) = ofReal y - ofReal z by ext <;> simp, map_sub]
    exact (norm_sub_le _ _).trans <| (by linarith [hnonneg y hy0, hnonneg z hz0] :
      _ ≤ 4 * M * ‖resolvent T ‖μ‖‖ * (‖y‖ + ‖z‖)).trans <|
      (mul_le_mul_of_nonneg_left hyz (by positivity)).trans_eq (by ring)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have htri : ‖resolvent T.complexify μ w‖ ≤ ‖resolvent T.complexify μ (ofReal w.re)‖ +
      ‖resolvent T.complexify μ (ofReal w.im)‖ := by
    conv_lhs => rw [show w = ofReal w.re + Complex.I • ofReal w.im by ext <;> simp [smul_re,
      smul_im], map_add, map_smul]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Complex.norm_I, one_mul])
  linarith [(hreal w.re).trans (mul_le_mul_of_nonneg_left (norm_re_le w) (by positivity)),
    (hreal w.im).trans (mul_le_mul_of_nonneg_left (norm_im_le w) (by positivity))]

private lemma mem_resolventSet_of_norm_resolvent_mul_lt {𝕜 A : Type*} [NormedField 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a : A} {z μ₀ : 𝕜}
    (hz : z ∈ resolventSet 𝕜 a) (hlt : ‖resolvent a z‖ * ‖algebraMap 𝕜 A (μ₀ - z)‖ < 1) :
    μ₀ ∈ resolventSet 𝕜 a := by
  let t : A := -((↑hz.unit⁻¹ : A) * algebraMap 𝕜 A (μ₀ - z))
  have ht : ‖t‖ < 1 := by
    dsimp only [t]; rw [norm_neg, ← spectrum.resolvent_eq hz]
    exact (norm_mul_le _ _).trans_lt hlt
  let u : Aˣ := hz.unit * Units.oneSub t ht
  rw [spectrum.mem_resolventSet_iff, show algebraMap 𝕜 A μ₀ - a = (u : A) by
    dsimp only [u, t]; rw [Units.val_mul, Units.val_oneSub, sub_neg_eq_add, mul_add, mul_one,
      ← mul_assoc, Units.mul_inv, one_mul, hz.unit_spec, map_sub]; abel]; exact u.isUnit

/-- **Pringsheim–Schaefer theorem** (real spectrum): `gelfandRadius T ∈ spectrum ℝ T` for
positive `T` on a real Banach space with a closed generating normal cone. -/
theorem gelfandRadius_mem_spectrum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] [Preorder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    (hclosed : IsClosed {x : E | 0 ≤ x}) (hgen : IsGeneratingCone E) (hnorm : IsNormalCone E)
    {T : E →L[ℝ] E} (hT : IsPositiveLinearMap T) : gelfandRadius T ∈ spectrum ℝ T := by
  have : Nontrivial (Complexification E →L[ℂ] Complexification E) := by
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    exact ⟨1, 0, fun h ↦ hx₀ (by simpa using congrArg (fun L : _ →L[ℂ] _ ↦ (L (ofReal x₀)).re) h)⟩
  let r : ℝ := gelfandRadius T; have hr_nonneg : 0 ≤ r := gelfandRadius_nonneg T
  obtain ⟨μ₀, hμ₀_spec, hμ₀_rad⟩ := spectrum.exists_nnNorm_eq_spectralRadius T.complexify
  rw [ContinuousLinearMap.spectralRadius_complexify_eq_gelfandRadius] at hμ₀_rad
  have hμ₀_norm : ‖μ₀‖ = r := by
    have h1 : (‖μ₀‖₊ : ℝ≥0) = Real.toNNReal r :=
      ENNReal.coe_injective (by simpa [ENNReal.ofReal] using hμ₀_rad)
    simpa [Real.coe_toNNReal r hr_nonneg] using congrArg NNReal.toReal h1
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · change r ∈ spectrum ℝ T; rw [← hr0]
    exact (ContinuousLinearMap.ofReal_mem_spectrum_complexify_iff T 0).mp
      (by simpa [norm_eq_zero.mp (hμ₀_norm.trans hr0.symm)] using hμ₀_spec)
  · by_contra hr_notMem; have hr_res : r ∈ resolventSet ℝ T := Set.notMem_compl_iff.mp hr_notMem
    obtain ⟨K, hK, hK_bound⟩ := exists_norm_resolvent_complexify_le hclosed hgen hnorm
    have h1_lim : Tendsto (fun k : ℕ ↦ 1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    let s : ℕ → ℝ := fun k ↦ (1 + 1 / ((k : ℝ) + 1)) * r
    let z : ℕ → ℂ := fun k ↦ ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * μ₀
    have hz_lim : Tendsto z atTop (𝓝 μ₀) := by
      simpa [z] using ((Complex.continuous_ofReal.tendsto 1).comp h1_lim).mul_const μ₀
    have hz_norm (k : ℕ) : ‖z k‖ = s k := by simp only [z, s, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((k : ℝ) + 1)), hμ₀_norm]
    have hs_gt (k : ℕ) : r < s k := by
      dsimp only [s]; nlinarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hres_lim : Tendsto (fun k ↦ resolvent T (s k)) atTop (𝓝 (resolvent T r)) := by
      have hcont : Continuous (fun t : ℝ ↦ algebraMap ℝ (E →L[ℝ] E) t - T) := by
        simp_rw [Algebra.algebraMap_eq_smul_one]
        exact (continuous_id.smul continuous_const).sub continuous_const
      have hinv := (NormedRing.inverse_continuousAt hr_res.unit).tendsto.comp
        (by rw [hr_res.unit_spec]; exact ((hcont.tendsto r).comp
          (by simpa [s] using h1_lim.mul_const r) :
          Tendsto (fun k ↦ algebraMap ℝ (E →L[ℝ] E) (s k) - T)
            atTop (𝓝 (algebraMap ℝ (E →L[ℝ] E) r - T))))
      rwa [show Ring.inverse (hr_res.unit : E →L[ℝ] E) = resolvent T r by
        rw [hr_res.unit_spec]; rfl] at hinv
    let B : ℝ := K * (‖resolvent T r‖ + 1)
    have hev_diff : ∀ᶠ k : ℕ in atTop, B * ‖μ₀ - z k‖ < 1 :=
      (mul_zero B ▸ ((tendsto_iff_norm_sub_tendsto_zero.mp hz_lim).congr
        fun k ↦ norm_sub_rev (z k) μ₀).const_mul B).eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨k, hk_norm, hk_diff⟩ :=
      ((hres_lim.norm.eventually (gt_mem_nhds (lt_add_one ‖resolvent T r‖))).and hev_diff).exists
    have hzk_res : z k ∈ resolventSet ℂ T.complexify := mem_resolventSet_of_gelfandRadius_lt <| by
      rw [ContinuousLinearMap.gelfandRadius_complexify, hz_norm]; exact hs_gt k
    exact hμ₀_spec (mem_resolventSet_of_norm_resolvent_mul_lt hzk_res
      ((mul_le_mul ((hz_norm k ▸ hK_bound hT (μ := z k) (by rw [hz_norm]; exact hs_gt k)).trans
          (mul_le_mul_of_nonneg_left hk_norm.le hK.le))
        (by rw [Algebra.algebraMap_eq_smul_one, norm_smul]
            exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
        (norm_nonneg _) (by positivity)).trans_lt hk_diff))

/-- **Pringsheim–Schaefer theorem** (complexified spectrum): `(gelfandRadius T : ℂ)` belongs to
`spectrum ℂ T.complexify`. -/
theorem ofReal_gelfandRadius_mem_spectrum_complexify {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] [Preorder E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] (hclosed : IsClosed {x : E | 0 ≤ x}) (hgen : IsGeneratingCone E)
    (hnorm : IsNormalCone E) {T : E →L[ℝ] E} (hT : IsPositiveLinearMap T) :
    (gelfandRadius T : ℂ) ∈ spectrum ℂ T.complexify :=
  (ContinuousLinearMap.ofReal_mem_spectrum_complexify_iff T (gelfandRadius T)).mpr
    (gelfandRadius_mem_spectrum hclosed hgen hnorm hT)

private lemma resolvent_real_cancel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} {s : ℝ} (hs : gelfandRadius T < s) (x : E) :
    (s • (1 : E →L[ℝ] E) - T) (resolvent T s x) = x ∧
      resolvent T s ((s • (1 : E →L[ℝ] E) - T) x) = x := by
  have hres := mem_resolventSet_of_gelfandRadius_lt
    (hs.trans_le ((le_abs_self s).trans_eq (Real.norm_eq_abs s).symm))
  have hm := congrArg (fun L : E →L[ℝ] E ↦ L x) (spectrum.resolvent_eq hres ▸ hres.mul_val_inv)
  have hm' := congrArg (fun L : E →L[ℝ] E ↦ L x) (spectrum.resolvent_eq hres ▸ hres.val_inv_mul)
  simp only [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, sub_apply, smul_apply,
    one_apply_eq_self] at hm hm' ⊢; exact ⟨hm, hm'⟩

private lemma nat_add_one_le_norm_resolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {T : E →L[ℝ] E} (hr : gelfandRadius T ∈ spectrum ℝ T)
    (n : ℕ) : (n : ℝ) + 1 ≤ ‖resolvent T (gelfandRadius T + 1 / ((n : ℝ) + 1))‖ := by
  let s : ℝ := gelfandRadius T + 1 / ((n : ℝ) + 1)
  have hs_res := mem_resolventSet_of_gelfandRadius_lt
    ((lt_add_of_pos_right _ (by positivity) : gelfandRadius T < s).trans_le
      ((le_abs_self s).trans_eq (Real.norm_eq_abs s).symm))
  have hge1 : 1 ≤ ‖resolvent T s‖ * |gelfandRadius T - s| := by
    by_contra hlt; push Not at hlt
    exact hr (mem_resolventSet_of_norm_resolvent_mul_lt hs_res <| by
      rwa [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_eq_abs, norm_one, mul_one])
  rw [show |gelfandRadius T - s| = ((n : ℝ) + 1)⁻¹ by
    simp [s, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]] at hge1
  simpa [s] using (le_mul_inv_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hge1

/-- **Approximate positive eigenvectors at the Gelfand spectral radius**: positive `T` admits
unit nonnegative vectors `u n` with `‖(T - gelfandRadius T • 1) (u n)‖ → 0`. -/
theorem exists_approx_pos_eigenvector_gelfandRadius {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] [Preorder E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] (hclosed : IsClosed {x : E | 0 ≤ x}) (hgen : IsGeneratingCone E)
    (hnorm : IsNormalCone E) {T : E →L[ℝ] E} (hT : IsPositiveLinearMap T) :
    ∃ u : ℕ → E, (∀ n : ℕ, 0 ≤ u n ∧ ‖u n‖ = 1) ∧
      Tendsto (fun n : ℕ ↦ ‖(T - gelfandRadius T • (1 : E →L[ℝ] E)) (u n)‖) atTop (𝓝 0) := by
  classical
  let r : ℝ := gelfandRadius T; let s : ℕ → ℝ := fun n ↦ r + 1 / ((n : ℝ) + 1)
  obtain ⟨c, hc, hdecomp⟩ := exists_decomp_norm_le_of_isGeneratingCone hclosed hgen
  have hs_gt (n : ℕ) : gelfandRadius T < s n := lt_add_of_pos_right _ (by positivity)
  have hR_lb := nat_add_one_le_norm_resolvent (gelfandRadius_mem_spectrum hclosed hgen hnorm hT)
  have hex_v (n : ℕ) : ∃ v : E, 0 ≤ v ∧ ‖v‖ ≤ c ∧ ((n : ℝ) + 1) / 4 ≤ ‖resolvent T (s n) v‖ := by
    let R := resolvent T (s n)
    have hR_pos : 0 < ‖R‖ := (by positivity : (0 : ℝ) < (n : ℝ) + 1).trans_le (hR_lb n)
    obtain ⟨x₀, hxR₀⟩ : ∃ x₀ : E, (‖R‖ / 2) * ‖x₀‖ < ‖R x₀‖ := by
      by_contra hall; push Not at hall; linarith [R.opNorm_le_bound (by positivity) hall]
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hxR₀
    obtain ⟨y, z, hy0, hz0, hxyz, hyz⟩ := hdecomp (‖x₀‖⁻¹ • x₀)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx₀_pos),
      inv_mul_cancel₀ hx₀_pos.ne', mul_one] at hyz
    have hsum : ‖R‖ / 2 < ‖R y‖ + ‖R z‖ :=
      ((lt_inv_mul_iff₀ hx₀_pos).mpr (mul_comm (‖R‖ / 2) ‖x₀‖ ▸ hxR₀)).trans_le <| by
        rw [← abs_of_pos (inv_pos.mpr hx₀_pos), ← Real.norm_eq_abs,
          ← norm_smul ‖x₀‖⁻¹ (R x₀), ← map_smul, hxyz, map_sub]; exact norm_sub_le _ _
    rcases le_total ‖R z‖ ‖R y‖ with hzy | hyz'
    · exact ⟨y, hy0, (le_add_of_nonneg_right (norm_nonneg z)).trans hyz, by linarith [hR_lb n]⟩
    · exact ⟨z, hz0, (le_add_of_nonneg_left (norm_nonneg y)).trans hyz, by linarith [hR_lb n]⟩
  choose v hv0 hv_norm hRv using hex_v; let w : ℕ → E := fun n ↦ resolvent T (s n) (v n)
  have hw_pos (n : ℕ) : 0 < ‖w n‖ := lt_of_lt_of_le (by positivity) (hRv n)
  let u : ℕ → E := fun n ↦ ‖w n‖⁻¹ • w n
  have hu_norm (n : ℕ) : ‖u n‖ = 1 := by simp [u, norm_smul, (hw_pos n).ne']
  refine ⟨u, fun n ↦ ⟨smul_nonneg (inv_nonneg.mpr (hw_pos n).le)
    (isPositiveLinearMap_resolvent hclosed hT (hs_gt n) (hv0 n)), hu_norm n⟩, ?_⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 + 4 * c))
  have hsub_w : (T - r • (1 : E →L[ℝ] E)) (w n) = (1 / ((n : ℝ) + 1)) • w n - v n := by
    rw [sub_apply, smul_apply, one_apply_eq_self, ← (resolvent_real_cancel (hs_gt n) (v n)).1,
      sub_apply, smul_apply, one_apply_eq_self]; simp only [s, add_smul]; abel
  rw [show (T - r • (1 : E →L[ℝ] E)) (u n) = (1 / ((n : ℝ) + 1)) • u n - ‖w n‖⁻¹ • v n by
    dsimp only [u]; rw [map_smul, hsub_w, smul_sub, smul_comm]]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul (1 / ((n : ℝ) + 1)) (u n), norm_smul ‖w n‖⁻¹ (v n), hu_norm n, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw_pos n)),
    abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
  have hres_inv : ‖w n‖⁻¹ ≤ 4 / ((n : ℝ) + 1) :=
    (inv_anti₀ (by positivity) (hRv n)).trans_eq (by rw [inv_div])
  exact (add_le_add le_rfl (mul_le_mul hres_inv (hv_norm n) (norm_nonneg _)
    (by positivity))).trans_eq (by ring)

end NeumannAndPringsheimSchaefer

/-! ### Part 2: Schaefer Dual Eigenfunctional Theorem and Automatic Strict Positivity -/

section DualEigenfunctional

private lemma eq_of_clusterPt_map_tendsto {α : Type*} [TopologicalSpace α] {z : ℕ → α} {w : α}
    (hcl : ClusterPt w (Filter.map z atTop)) {f : α → ℝ} (hf : ContinuousAt f w) {L : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ f (z n)) atTop (𝓝 L)) : f w = L :=
  have : Filter.NeBot (𝓝 w ⊓ Filter.map z atTop) := hcl
  eq_of_nhds_neBot (Filter.map_neBot.mono <| le_inf ((Filter.map_mono inf_le_left).trans hf)
    ((Filter.map_mono inf_le_right).trans (by rwa [Filter.map_map])))

private lemma nonneg_of_clusterPt_map {α : Type*} [TopologicalSpace α] {z : ℕ → α} {w : α}
    (hcl : ClusterPt w (Filter.map z atTop)) {f : α → ℝ} (hf : ContinuousAt f w)
    (hnonneg : ∀ n : ℕ, 0 ≤ f (z n)) : 0 ≤ f w :=
  have : Filter.NeBot (𝓝 w ⊓ Filter.map z atTop) := hcl
  (isClosed_Ici (a := (0 : ℝ))).mem_of_tendsto (hf.tendsto.mono_left inf_le_left)
    (Filter.Eventually.filter_mono inf_le_right <| by
      change ∀ᶠ v in Filter.map z atTop, f v ∈ Set.Ici (0 : ℝ)
      rw [Filter.eventually_map]; exact Filter.Eventually.of_forall hnonneg)

private lemma order_sandwich_of_closedBall_subset_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {u₀ : E} {δ : ℝ} (hδ : 0 < δ) (hball : Metric.closedBall u₀ δ ⊆ {x : E | 0 ≤ x}) (x : E) :
    -((‖x‖ / δ) • u₀) ≤ x ∧ x ≤ (‖x‖ / δ) • u₀ := by
  have hle (y : E) : y ≤ (‖y‖ / δ) • u₀ := by
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have h1 := smul_le_smul_of_nonneg_left (hball <| by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_pos (div_pos hδ hy_pos), div_mul_cancel₀ _ hy_pos.ne'] :
          u₀ - (δ / ‖y‖) • y ∈ {x : E | 0 ≤ x}) (div_nonneg hy_pos.le hδ.le)
      rw [smul_zero, smul_sub, smul_smul, show (‖y‖ / δ) * (δ / ‖y‖) = 1 by field_simp, one_smul]
        at h1; exact sub_nonneg.mp h1
  exact ⟨neg_le.mp (by simpa using hle (-x)), hle x⟩

/-- **Schaefer dual eigenfunctional theorem**: on a nontrivial Banach lattice `E` whose positive
cone has nonempty interior, every positive `T : E →L[ℝ] E` admits a unit-norm positive dual
functional `φ : StrongDual ℝ E` satisfying `∀ x, φ (T x) = gelfandRadius T * φ x`. -/
theorem exists_dual_eigenvector_gelfandRadius {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] (hne : (interior {x : E | 0 ≤ x}).Nonempty)
    {T : E →L[ℝ] E} (hT : IsPositiveLinearMap T) :
    ∃ φ : StrongDual ℝ E, (∀ x : E, 0 ≤ x → 0 ≤ φ x) ∧ ‖φ‖ = 1 ∧
      ∀ x : E, φ (T x) = gelfandRadius T * φ x := by
  classical
  obtain ⟨u₀, hu₀⟩ := hne; obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior u₀ hu₀
  let δ : ℝ := δ₀ / 2; have hδ : 0 < δ := half_pos hδ₀
  have hball : Metric.closedBall u₀ δ ⊆ {x : E | 0 ≤ x} :=
    (Metric.closedBall_subset_ball (half_lt_self hδ₀)).trans (hball₀.trans interior_subset)
  obtain ⟨M, hM, hM_le⟩ := (IsNormalCone.of_hasSolidNorm E).norm_le_of_le_of_le
  let r : ℝ := gelfandRadius T; let s : ℕ → ℝ := fun n ↦ r + 1 / ((n : ℝ) + 1)
  have hr_mem : r ∈ spectrum ℝ T := gelfandRadius_mem_spectrum isClosed_nonneg
    (IsGeneratingCone.of_lattice E) (IsNormalCone.of_hasSolidNorm E) hT
  have hs_gt (n : ℕ) : gelfandRadius T < s n := lt_add_of_pos_right _ (by positivity)
  let w : ℕ → E := fun n ↦ resolvent T (s n) u₀
  have hw_nonneg (n : ℕ) : 0 ≤ w n :=
    isPositiveLinearMap_resolvent isClosed_nonneg hT (hs_gt n) (interior_subset hu₀)
  have hw_lb (n : ℕ) : (δ / (2 * M)) * ((n : ℝ) + 1) ≤ ‖w n‖ := by
    have hposR := isPositiveLinearMap_resolvent isClosed_nonneg hT (hs_gt n)
    have hR_le : ‖resolvent T (s n)‖ ≤ (2 * M / δ) * ‖w n‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
        obtain ⟨hx1, hx2⟩ := order_sandwich_of_closedBall_subset_nonneg hδ hball x
        have hbd := hM_le _ _ _ (by simpa [map_neg, map_smul] using hposR.monotone hx1)
          (by simpa [map_smul] using hposR.monotone hx2)
        rw [norm_neg, ← two_mul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (norm_nonneg x) hδ.le)] at hbd
        exact hbd.trans_eq (by dsimp only [w]; ring)
    exact (show (δ / (2 * M)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) / (2 * M / δ) by field_simp)
      |>.trans_le ((div_le_iff₀' (by positivity : (0 : ℝ) < 2 * M / δ)).mpr
        ((nat_add_one_le_norm_resolvent hr_mem n).trans hR_le))
  have hw_pos (n : ℕ) : 0 < ‖w n‖ := lt_of_lt_of_le (by positivity) (hw_lb n)
  choose η hη_norm hη_apply using fun n ↦ exists_dual_vector ℝ (w n) (hw_pos n).ne'
  let ψ : ℕ → StrongDual ℝ E := fun n ↦ dualPosPart (η n)
  have hψ_w (n : ℕ) : ‖w n‖ ≤ ψ n (w n) :=
    (hη_apply n).symm.le.trans (apply_le_dualPosPart (η n) (hw_nonneg n))
  have hψ_w_pos (n : ℕ) : 0 < ψ n (w n) := (hw_pos n).trans_le (hψ_w n)
  let φseq : ℕ → StrongDual ℝ E := fun n ↦ (ψ n (w n))⁻¹ • (ψ n).comp (resolvent T (s n))
  have hφ_nonneg (n : ℕ) : IsPositiveLinearMap (φseq n) := fun x hx ↦ mul_nonneg
    (inv_nonneg.mpr (hψ_w_pos n).le)
    (dualPosPart_nonneg (η n) (isPositiveLinearMap_resolvent isClosed_nonneg hT (hs_gt n) hx))
  have hφ_u₀ (n : ℕ) : φseq n u₀ = 1 := inv_mul_cancel₀ (hψ_w_pos n).ne'
  have hφ_norm (n : ℕ) : ‖φseq n‖ ≤ δ⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hδ.le) fun x ↦ by
      obtain ⟨hx1, hx2⟩ := order_sandwich_of_closedBall_subset_nonneg hδ hball x
      have h1 : -(‖x‖ / δ) ≤ φseq n x := by simpa [hφ_u₀ n] using (hφ_nonneg n).monotone hx1
      have h2 : φseq n x ≤ ‖x‖ / δ := by simpa [hφ_u₀ n] using (hφ_nonneg n).monotone hx2
      rw [Real.norm_eq_abs, div_eq_inv_mul] at *; exact abs_le.mpr ⟨by linarith, by linarith⟩
  let z : ℕ → WeakDual ℝ E := fun n ↦ StrongDual.toWeakDual (φseq n)
  have hz_mem : Tendsto z atTop
      (𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) δ⁻¹)) :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun n : ℕ ↦ by
      simpa [z, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hφ_norm n)
  obtain ⟨w_lim, -, hcluster⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) δ⁻¹).exists_clusterPt hz_mem
  let φ₀ : StrongDual ℝ E := WeakDual.toStrongDual w_lim
  have heval_cont (x : E) : Continuous (fun v : WeakDual ℝ E ↦ v x) :=
    WeakBilin.eval_continuous (topDualPairing ℝ E) x
  have hφ₀_u₀ : φ₀ u₀ = 1 := eq_of_clusterPt_map_tendsto hcluster (heval_cont u₀).continuousAt
    (tendsto_const_nhds.congr fun n ↦ (hφ_u₀ n).symm)
  have hφ₀_eig (x : E) : φ₀ (T x) = r * φ₀ x := by
    let C : ℝ := δ⁻¹ * ‖x‖ + (2 * M / δ) * ‖x‖
    have hlim : Tendsto (fun n ↦ r * φseq n x - φseq n (T x)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
      have h1 : φseq n ((s n • (1 : E →L[ℝ] E) - T) x) = (ψ n (w n))⁻¹ * ψ n x := by
        dsimp only [φseq]; rw [smul_apply, ContinuousLinearMap.comp_apply,
          (resolvent_real_cancel (hs_gt n) x).2, smul_eq_mul]
      have hsplit : r * φseq n x - φseq n (T x) =
          -(1 / ((n : ℝ) + 1)) * φseq n x + (ψ n (w n))⁻¹ * ψ n x := by
        rw [← h1, show (s n • (1 : E →L[ℝ] E) - T) x = s n • x - T x by
          rw [sub_apply, smul_apply, one_apply_eq_self], map_sub, map_smul, smul_eq_mul]
        dsimp only [s]; ring
      have hinv_le : (ψ n (w n))⁻¹ ≤ (2 * M / δ) * (1 / ((n : ℝ) + 1)) :=
        (inv_anti₀ (by positivity) ((hw_lb n).trans (hψ_w n))).trans_eq (by field_simp)
      have hψx : |ψ n x| ≤ ‖x‖ := ((Real.norm_eq_abs _).symm.trans_le ((ψ n).le_opNorm x)).trans
        (by simpa [hη_norm n] using
          mul_le_mul_of_nonneg_right (norm_dualPosPart_le (η n)) (norm_nonneg x))
      have hφx : |φseq n x| ≤ δ⁻¹ * ‖x‖ := ((Real.norm_eq_abs _).symm.trans_le
        ((φseq n).le_opNorm x)).trans (mul_le_mul_of_nonneg_right (hφ_norm n) (norm_nonneg x))
      have ha : |-(1 / ((n : ℝ) + 1)) * φseq n x| ≤ δ⁻¹ * ‖x‖ * (1 / ((n : ℝ) + 1)) := by
        rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
        exact (mul_le_mul_of_nonneg_left hφx (by positivity)).trans_eq (by ring)
      have hb : |(ψ n (w n))⁻¹ * ψ n x| ≤ (2 * M / δ) * ‖x‖ * (1 / ((n : ℝ) + 1)) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (hψ_w_pos n))]
        exact (mul_le_mul hinv_le hψx (abs_nonneg _) (by positivity)).trans_eq (by ring)
      rw [Real.norm_eq_abs, hsplit]; dsimp only [C]
      exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
    exact (sub_eq_zero.mp <| eq_of_clusterPt_map_tendsto hcluster
      ((continuous_const.mul (heval_cont x)).sub (heval_cont (T x))).continuousAt hlim).symm
  have hφ₀_norm_pos : 0 < ‖φ₀‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hφ₀_u₀
  refine ⟨‖φ₀‖⁻¹ • φ₀, fun x hx ↦ mul_nonneg (inv_nonneg.mpr hφ₀_norm_pos.le)
    (nonneg_of_clusterPt_map hcluster (heval_cont x).continuousAt fun n ↦ hφ_nonneg n hx),
    by simp [norm_smul, hφ₀_norm_pos.ne'],
    fun x ↦ by simp only [smul_apply, smul_eq_mul, hφ₀_eig x]; ring⟩

private lemma abs_smul_le_abs_smul_abs {E : Type*} [AddCommGroup E] [Lattice E]
    [Module ℝ E] [PosSMulMono ℝ E] (c : ℝ) (x : E) : |c • x| ≤ |c| • |x| := by
  have haux (a : ℝ) : a • x ≤ |a| • |x| := by
    rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg ha]; exact smul_le_smul_of_nonneg_left (le_abs_self x) ha
    · rw [abs_of_neg ha]; simpa [smul_neg, neg_smul] using
        smul_le_smul_of_nonneg_left (neg_le_abs x) (neg_pos.mpr ha).le
  exact sup_le (haux c) (by simpa [neg_smul, abs_neg] using haux (-c))

private lemma abs_map_le_map_abs {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] {H : Type*} [FunLike H E F]
    [AddMonoidHomClass H E F] {T : H} (hT : IsPositiveLinearMap T) (x : E) : |T x| ≤ T |x| :=
  sup_le (hT.monotone (le_abs_self x)) (map_neg T x ▸ hT.monotone (neg_le_abs x))

/-- **Automatic strict positivity of positive dual eigenfunctionals**: every nonzero positive
`φ : StrongDual ℝ E` satisfying `∀ x, φ (T x) = r * φ x` for positive ideal-irreducible `T` is
strictly positive. -/
theorem isStrictlyPositiveDual_of_isIdealIrreducible {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {T : E →L[ℝ] E} (hT : IsPositiveLinearMap T) (hirr : IsIdealIrreducible T)
    {φ : StrongDual ℝ E} (hφ_pos : ∀ x : E, 0 ≤ x → 0 ≤ φ x) (hφ_ne : φ ≠ 0) {r : ℝ}
    (hφT : ∀ x : E, φ (T x) = r * φ x) : IsStrictlyPositiveDual φ := by
  have hmono : Monotone φ := IsPositiveLinearMap.monotone (fun _ hx ↦ hφ_pos _ hx)
  let J : Submodule ℝ E :=
    { carrier := {x : E | φ |x| = 0}, zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ le_antisymm ((hmono (abs_add_le x y)).trans_eq
        (by rw [map_add, hx, hy, add_zero])) (hφ_pos _ (abs_nonneg _))
      smul_mem' := fun c x hx ↦ le_antisymm ((hmono (abs_smul_le_abs_smul_abs c x)).trans_eq
        (by rw [map_smul, smul_eq_mul, hx, mul_zero])) (hφ_pos _ (abs_nonneg _)) }
  have hJ_bot : J = ⊥ := ((isIdealIrreducible_iff.mp hirr) J
    (isClosed_singleton.preimage (φ.continuous.comp (continuous_id.sup continuous_neg)))
    ((isLatticeIdeal_iff J).mpr fun x _ hy hxy ↦
      le_antisymm ((hmono hxy).trans_eq hy) (hφ_pos _ (abs_nonneg x)))
    fun x hx ↦ le_antisymm ((hmono (abs_map_le_map_abs hT x)).trans_eq
      (by rw [hφT, hx, mul_zero])) (hφ_pos _ (abs_nonneg _))).resolve_right fun htop ↦
    hφ_ne <| ContinuousLinearMap.ext fun x ↦ by
      have h0 : φ |x| = 0 := by change x ∈ J; rw [htop]; trivial
      rw [zero_apply]; linarith [(hmono (le_abs_self x)).trans_eq h0,
        show -φ x ≤ 0 by simpa [map_neg, h0] using hmono (neg_le_abs x)]
  refine isStrictlyPositiveDual_iff.mpr ⟨hφ_pos, fun x hx hx0 ↦ ?_⟩
  by_contra hle; push Not at hle; have hx_mem : x ∈ J := by
    change φ |x| = 0; rw [abs_of_nonneg hx]; exact le_antisymm hle (hφ_pos x hx)
  rw [hJ_bot, Submodule.mem_bot] at hx_mem; exact hx0 hx_mem
end DualEigenfunctional

/-! ### Part 3: Peripheral Point Spectrum, Uniqueness, and Mean-Ergodic Duality on `C(A, ℝ)` -/

section PeripheralSpectrumContinuousMap

private def evalComplex {A : Type*} [TopologicalSpace A] (z : Complexification C(A, ℝ)) (a : A) :
    ℂ := (z.re a : ℂ) + Complex.I * (z.im a : ℂ)

private lemma ext_evalComplex {A : Type*} [TopologicalSpace A]
    {z₁ z₂ : Complexification C(A, ℝ)} (h : ∀ a : A, evalComplex z₁ a = evalComplex z₂ a) :
    z₁ = z₂ := by
  ext1 <;> refine ContinuousMap.ext fun a ↦ ?_
  · simpa [evalComplex] using congrArg Complex.re (h a)
  · simpa [evalComplex] using congrArg Complex.im (h a)

private lemma evalComplex_smul {A : Type*} [TopologicalSpace A] (c : ℂ)
    (z : Complexification C(A, ℝ)) (a : A) : evalComplex (c • z) a = c * evalComplex z a := by
  apply Complex.ext <;> simp [evalComplex, smul_re, smul_im]; ring

private lemma evalComplex_sub {A : Type*} [TopologicalSpace A] (v₁ v₂ : Complexification C(A, ℝ))
    (a : A) : evalComplex (v₁ - v₂) a = evalComplex v₁ a - evalComplex v₂ a :=
  Complex.ext (by simp [evalComplex]) (by simp [evalComplex])

/-- Pointwise complex modulus `a ↦ ‖(z.re a : ℂ) + I * z.im a‖` on `Complexification C(A, ℝ)`. -/
def complexAbsMap {A : Type*} [TopologicalSpace A] (z : Complexification C(A, ℝ)) : C(A, ℝ) where
  toFun a := ‖(z.re a : ℂ) + Complex.I * (z.im a : ℂ)‖
  continuous_toFun := ((Complex.continuous_ofReal.comp z.re.continuous).add
    (continuous_const.mul (Complex.continuous_ofReal.comp z.im.continuous))).norm

/-- Definitional unfolding of `BanachLattice.complexAbsMap`. -/
theorem complexAbsMap_def {A : Type*} [TopologicalSpace A] :
    complexAbsMap (A := A) = fun z ↦ ⟨fun a ↦ ‖(z.re a : ℂ) + Complex.I * (z.im a : ℂ)‖,
      ((Complex.continuous_ofReal.comp z.re.continuous).add
        (continuous_const.mul (Complex.continuous_ofReal.comp z.im.continuous))).norm⟩ := by rfl

@[simp, grind =]
theorem complexAbsMap_apply {A : Type*} [TopologicalSpace A] (z : Complexification C(A, ℝ))
    (a : A) : complexAbsMap z a = ‖(z.re a : ℂ) + Complex.I * (z.im a : ℂ)‖ := by rfl

/-- `complexAbsMap z` is pointwise nonnegative. -/
theorem complexAbsMap_nonneg {A : Type*} [TopologicalSpace A] (z : Complexification C(A, ℝ)) :
    0 ≤ complexAbsMap z := ContinuousMap.le_def.mpr fun _ ↦ by simp [norm_nonneg]

@[simp]
theorem complexAbsMap_eq_zero_iff {A : Type*} [TopologicalSpace A]
    {z : Complexification C(A, ℝ)} : complexAbsMap z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ext_evalComplex fun a ↦ ?_, fun h ↦ by subst h; ext a; simp⟩
  simpa [evalComplex] using norm_eq_zero.mp (by simpa [evalComplex] using DFunLike.congr_fun h a)

/-- Complex scalar homogeneity of `complexAbsMap`. -/
theorem complexAbsMap_smul {A : Type*} [TopologicalSpace A] (c : ℂ)
    (z : Complexification C(A, ℝ)) : complexAbsMap (c • z) = ‖c‖ • complexAbsMap z := by
  ext a; change ‖evalComplex (c • z) a‖ = ‖c‖ * ‖evalComplex z a‖
  rw [evalComplex_smul, norm_mul]

/-- **Pointwise modulus inequality for positive operators on `C(A, ℝ)`**:
`complexAbsMap (T.complexify z) a ≤ T (complexAbsMap z) a`. -/
theorem complexify_abs_le {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {T : C(A, ℝ) →L[ℝ] C(A, ℝ)} (hT : IsPositiveLinearMap T)
    (z : Complexification C(A, ℝ)) (a : A) :
    complexAbsMap (T.complexify z) a ≤ T (complexAbsMap z) a := by
  let w : ℂ := evalComplex (T.complexify z) a; change ‖w‖ ≤ T (complexAbsMap z) a
  by_cases hw0 : w = 0
  · rw [hw0, norm_zero]; exact ContinuousMap.le_def.mp (hT (complexAbsMap_nonneg z)) a
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0; let θ : ℂ := starRingEnd ℂ w / (‖w‖ : ℂ)
    have hθ_norm : ‖θ‖ = 1 := by simp [θ, div_self hw_pos.ne']
    have hθw_re : (θ * w).re = ‖w‖ := by
      have hprod : θ * w = (‖w‖ : ℂ) := by
        dsimp only [θ]; rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ w) w, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul,
          mul_div_cancel_right₀ _ (by exact_mod_cast hw_pos.ne')]
      simpa using congrArg Complex.re hprod
    have hθw_T : (θ * w).re = T (θ.re • z.re - θ.im • z.im) a := by
      rw [show (θ * w).re = θ.re * (T z.re a) - θ.im * (T z.im a) by
        simp [w, evalComplex, ContinuousLinearMap.complexify_apply_re,
          ContinuousLinearMap.complexify_apply_im], map_sub, map_smul, map_smul]; rfl
    have hdom : θ.re • z.re - θ.im • z.im ≤ complexAbsMap z := ContinuousMap.le_def.mpr fun b ↦ by
      rw [show (θ.re • z.re - θ.im • z.im) b = (θ * evalComplex z b).re by simp [evalComplex]]
      exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, hθ_norm, one_mul]; rfl)
    rw [← hθw_re, hθw_T]; exact ContinuousMap.le_def.mp (hT.monotone hdom) a

private lemma pos_apply_of_nonneg_ne_zero_of_apply_le_smul {A : Type*} [TopologicalSpace A]
    [CompactSpace A] {T : C(A, ℝ) →L[ℝ] C(A, ℝ)} (hT : IsPositiveLinearMap T)
    (hirr : IsIdealIrreducible T) {u : C(A, ℝ)} (hu0 : 0 ≤ u) (hu_ne : u ≠ 0) {c : ℝ}
    (_hc : 0 ≤ c) (hTu : T u ≤ c • u) (a : A) : 0 < u a := by
  let Z : Set A := {b : A | u b = 0}; let J := ContinuousMap.vanishingIdeal Z
  have hJ_inv : ∀ f ∈ J, T f ∈ J := fun f hf ↦ ContinuousMap.mem_vanishingIdeal_iff.mpr
    fun b (hb : u b = 0) ↦ abs_nonpos_iff.mp <| le_of_forall_pos_le_add fun δ hδ ↦ by
      rw [zero_add]; let ε : ℝ := δ / (‖T 1‖ + 1); have hε : 0 < ε := div_pos hδ (by positivity)
      let K : Set A := {x : A | ε ≤ |f x|}
      obtain ⟨M, hM, hfb⟩ : ∃ M : ℝ, 0 ≤ M ∧ |f| ≤ ε • (1 : C(A, ℝ)) + M • u := by
        rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
        · refine ⟨0, le_rfl, ContinuousMap.le_def.mpr fun x ↦ ?_⟩
          have hx_lt : |f x| < ε := not_le.mp fun (hxK : ε ≤ |f x|) ↦ by
            have hx_mem : x ∈ K := hxK; simp [hK_emp] at hx_mem
          simpa [abs, ContinuousMap.sup_apply] using hx_lt.le
        · obtain ⟨x₀, hx₀K, hx₀_min⟩ :=
            (isClosed_le continuous_const (continuous_abs.comp f.continuous)).isCompact
              |>.exists_isMinOn hK_ne u.continuous.continuousOn
          have hux₀ : 0 < u x₀ := lt_of_le_of_ne (ContinuousMap.le_def.mp hu0 x₀) fun h0 ↦ by
            have hge : ε ≤ |f x₀| := hx₀K
            simp [ContinuousMap.mem_vanishingIdeal_iff.mp hf x₀ h0.symm] at hge; linarith
          refine ⟨‖f‖ / u x₀, div_nonneg (norm_nonneg f) hux₀.le,
            ContinuousMap.le_def.mpr fun x ↦ ?_⟩
          change |f| x ≤ ε * 1 + (‖f‖ / u x₀) * u x
          rw [show |f| x = |f x| by simp [abs, ContinuousMap.sup_apply], mul_one]
          by_cases hxK : x ∈ K
          · have h1 : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
            have h2 : ‖f‖ ≤ (‖f‖ / u x₀) * u x := by
              simpa [div_mul_cancel₀ _ hux₀.ne'] using
                mul_le_mul_of_nonneg_left (hx₀_min hxK) (div_nonneg (norm_nonneg f) hux₀.le)
            linarith
          · exact (not_le.mp hxK).le.trans (le_add_of_nonneg_right
              (mul_nonneg (div_nonneg (norm_nonneg f) hux₀.le) (ContinuousMap.le_def.mp hu0 x)))
      have h1 : |(T f) b| ≤ (T |f|) b := by
        simpa [abs, ContinuousMap.sup_apply] using
          ContinuousMap.le_def.mp (abs_map_le_map_abs hT f) b
      have h2 := ContinuousMap.le_def.mp (hT.monotone hfb) b
      rw [map_add, map_smul, map_smul] at h2
      have hTub : (T u) b ≤ 0 := by simpa [hb] using ContinuousMap.le_def.mp hTu b
      have hT1b : (T 1) b ≤ ‖T 1‖ :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (T 1).norm_coe_le_norm b)
      have hε_le : ε * (T 1) b ≤ δ := (mul_le_mul_of_nonneg_left
        (by linarith : (T 1) b ≤ ‖T 1‖ + 1) hε.le).trans_eq (div_mul_cancel₀ δ (by positivity))
      change (T |f|) b ≤ ε * (T 1) b + M * (T u) b at h2; exact h1.trans (h2.trans (by nlinarith))
  have hJ_top : J = ⊤ := ((isIdealIrreducible_iff.mp hirr) J
    (ContinuousMap.isClosed_vanishingIdeal Z) (ContinuousMap.isLatticeIdeal_vanishingIdeal Z)
    hJ_inv).resolve_left fun hbot ↦ hu_ne <| by
      have huJ : u ∈ J := ContinuousMap.mem_vanishingIdeal_iff.mpr fun _ hb ↦ hb
      rwa [hbot, Submodule.mem_bot] at huJ
  exact lt_of_le_of_ne (ContinuousMap.le_def.mp hu0 a) fun h0 ↦ one_ne_zero <|
    ContinuousMap.mem_vanishingIdeal_iff.mp (by rw [hJ_top]; trivial : (1 : C(A, ℝ)) ∈ J) a
      h0.symm

private lemma nontrivial_continuousMap {A : Type*} [TopologicalSpace A] [Nonempty A] :
    Nontrivial C(A, ℝ) :=
  ⟨1, 0, fun h ↦ one_ne_zero (DFunLike.congr_fun h (Classical.arbitrary A))⟩

/-- On a nonempty compact space `A`, every positive ideal-irreducible `T : C(A, ℝ) →L[ℝ] C(A, ℝ)`
with `gelfandRadius T = 1` admits a unit-norm strictly positive fixed dual functional. -/
theorem exists_strictlyPositiveDual_fixed_of_isIdealIrreducible {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [Nonempty A] {T : C(A, ℝ) →L[ℝ] C(A, ℝ)} (hT : IsPositiveLinearMap T)
    (hirr : IsIdealIrreducible T) (hr : gelfandRadius T = 1) :
    ∃ φ : StrongDual ℝ C(A, ℝ),
      IsStrictlyPositiveDual φ ∧ ‖φ‖ = 1 ∧ ∀ f : C(A, ℝ), φ (T f) = φ f := by
  have : Nontrivial C(A, ℝ) := nontrivial_continuousMap
  obtain ⟨φ, hφ_pos, hφ_norm, hφT⟩ :=
    exists_dual_eigenvector_gelfandRadius (ContinuousMap.nonempty_interior_nonneg A) hT
  exact ⟨φ, isStrictlyPositiveDual_of_isIdealIrreducible hT hirr hφ_pos
    (fun h0 ↦ by simp [h0] at hφ_norm) hφT, hφ_norm, fun f ↦ by simpa [hr] using hφT f⟩

private lemma strictlyPos_and_fixed_complexAbsMap {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [Nonempty A] {T : C(A, ℝ) →L[ℝ] C(A, ℝ)} (hT : IsPositiveLinearMap T)
    (hirr : IsIdealIrreducible T) (hr : gelfandRadius T = 1) {μ : ℂ} (hμ : ‖μ‖ = 1)
    {z : Complexification C(A, ℝ)} (hz_ne : z ≠ 0) (hTz : T.complexify z = μ • z) :
    (∀ a : A, 0 < complexAbsMap z a) ∧ T (complexAbsMap z) = complexAbsMap z := by
  let ℓ : C(A, ℝ) := complexAbsMap z; have hℓ_ne : ℓ ≠ 0 := mt complexAbsMap_eq_zero_iff.mp hz_ne
  have hle : ℓ ≤ T ℓ := ContinuousMap.le_def.mpr fun a ↦ by
    have h1 := complexify_abs_le hT z a; rwa [hTz, complexAbsMap_smul, hμ, one_smul] at h1
  obtain ⟨φ, hφ_strict, -, hφT⟩ :=
    exists_strictlyPositiveDual_fixed_of_isIdealIrreducible hT hirr hr
  have hTℓ : T ℓ = ℓ := sub_eq_zero.mp <| by
    by_contra hne; have hpos := hφ_strict.apply_pos (sub_nonneg.mpr hle) hne
    rw [map_sub, hφT ℓ, sub_self] at hpos; exact lt_irrefl 0 hpos
  exact ⟨pos_apply_of_nonneg_ne_zero_of_apply_le_smul hT hirr (complexAbsMap_nonneg z) hℓ_ne
    zero_le_one (by simpa [one_smul] using hTℓ.le), hTℓ⟩

/-- **Strictly positive fixed function from a peripheral eigenvalue**: if `T` is positive,
ideal irreducible, has `gelfandRadius T = 1`, and `T.complexify` has eigenvalue `‖μ‖ = 1`, then
`T` admits a pointwise strictly positive fixed function `ℓ`. -/
theorem exists_strictlyPos_fixed_of_peripheral_eigenvalue {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [Nonempty A] {T : C(A, ℝ) →L[ℝ] C(A, ℝ)} (hT : IsPositiveLinearMap T)
    (hirr : IsIdealIrreducible T) (hr : gelfandRadius T = 1)
    (hper : ∃ μ : ℂ, ‖μ‖ = 1 ∧ Module.End.HasEigenvalue T.complexify.toLinearMap μ) :
    ∃ ℓ : C(A, ℝ), (∀ a : A, 0 < ℓ a) ∧ T ℓ = ℓ := by
  obtain ⟨μ, hμ_norm, hμ_eig⟩ := hper; obtain ⟨z, hz⟩ := hμ_eig.exists_hasEigenvector
  exact ⟨complexAbsMap z, strictlyPos_and_fixed_complexAbsMap hT hirr hr hμ_norm hz.2
    hz.apply_eq_smul⟩

/-- **One-dimensionality of the real fixed-point eigenspace**: `ker (T - 1) = span ℝ {ℓ}`. -/
theorem eigenspace_one_eq_span {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {T : C(A, ℝ) →L[ℝ] C(A, ℝ)} (hT : IsPositiveLinearMap T) (hirr : IsIdealIrreducible T)
    {ℓ : C(A, ℝ)} (hℓ_pos : ∀ a : A, 0 < ℓ a) (hTℓ : T ℓ = ℓ) :
    LinearMap.ker (T - (1 : C(A, ℝ) →L[ℝ] C(A, ℝ))).toLinearMap = Submodule.span ℝ {ℓ} := by
  refine le_antisymm (fun g hg ↦ ?_) ?_
  · have hTg : T g = g := sub_eq_zero.mp (by simpa [sub_apply, one_apply_eq_self] using hg)
    obtain ⟨a₀, -, ha₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (g.continuous.div ℓ.continuous fun a ↦ (hℓ_pos a).ne').continuousOn
    let c : ℝ := g a₀ / ℓ a₀; let h : C(A, ℝ) := g - c • ℓ
    have hh0 : 0 ≤ h := ContinuousMap.le_def.mpr fun a ↦ by
      have hle : c * ℓ a ≤ g a := by simpa [c] using (le_div_iff₀ (hℓ_pos a)).mp (ha₀ trivial)
      change 0 ≤ g a - c * ℓ a; linarith
    have hh_zero : h = 0 := by
      by_contra hne; have hTh : T h = h := by simp [h, map_sub, map_smul, hTg, hTℓ]
      have hha₀ : h a₀ = 0 := by
        change g a₀ - (g a₀ / ℓ a₀) * ℓ a₀ = 0; rw [div_mul_cancel₀ _ (hℓ_pos a₀).ne', sub_self]
      linarith [hha₀, pos_apply_of_nonneg_ne_zero_of_apply_le_smul hT hirr hh0 hne zero_le_one
        (by simpa [one_smul] using hTh.le) a₀]
    rw [sub_eq_zero.mp hh_zero]; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    change (T - 1) ℓ = 0; simp [sub_apply, one_apply_eq_self, hTℓ]

/-- **One-dimensionality of the complexified fixed-point eigenspace**:
`eigenspace T.complexify 1 = span ℂ {ofReal ℓ}`. -/
theorem eigenspace_complexify_one_eq_span {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [Nonempty A] {T : C(A, ℝ) →L[ℝ] C(A, ℝ)} (hT : IsPositiveLinearMap T)
    (hirr : IsIdealIrreducible T) {ℓ : C(A, ℝ)} (hℓ_pos : ∀ a : A, 0 < ℓ a) (hTℓ : T ℓ = ℓ) :
    Module.End.eigenspace T.complexify.toLinearMap 1 = Submodule.span ℂ {ofReal ℓ} := by
  ext z; rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
    ContinuousLinearMap.mem_eigenspace_complexify_ofReal_iff]
  refine ⟨fun ⟨hre, him⟩ ↦ ?_, fun hz ↦ ?_⟩
  · have hmem (f : C(A, ℝ)) (hf : f ∈ Module.End.eigenspace T.toLinearMap 1) :
        f ∈ Submodule.span ℝ {ℓ} := by
      rw [← eigenspace_one_eq_span hT hirr hℓ_pos hTℓ, LinearMap.mem_ker]; change (T - 1) f = 0
      simpa [sub_apply, one_apply_eq_self, one_smul] using
        sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hf)
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (hmem z.re hre)
    obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp (hmem z.im him)
    refine Submodule.mem_span_singleton.mpr ⟨(c₁ : ℂ) + Complex.I * (c₂ : ℂ), ?_⟩
    ext1 <;> simp [smul_re, smul_im, ← hc₁, ← hc₂]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨Module.End.mem_eigenspace_iff.mpr (by simp [smul_re, hTℓ]),
      Module.End.mem_eigenspace_iff.mpr (by simp [smul_im, hTℓ])⟩

/-- **Uniqueness of positive eigenvectors**: every nonzero `g ≥ 0` satisfying `T g = μ • g` has
`μ = 1` and `g ∈ span ℝ {ℓ}`. -/
theorem pos_eigenvector_unique {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {T : C(A, ℝ) →L[ℝ] C(A, ℝ)} (hT : IsPositiveLinearMap T) (hirr : IsIdealIrreducible T)
    {ℓ : C(A, ℝ)} (hℓ_pos : ∀ a : A, 0 < ℓ a) (hTℓ : T ℓ = ℓ) {g : C(A, ℝ)} {μ : ℝ}
    (hg0 : 0 ≤ g) (hg_ne : g ≠ 0) (hTg : T g = μ • g) : μ = 1 ∧ g ∈ Submodule.span ℝ {ℓ} := by
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : A, 0 < g a₁ := by_contra fun hall ↦ hg_ne <| ContinuousMap.ext fun a ↦
    le_antisymm (by push Not at hall; exact hall a) (ContinuousMap.le_def.mp hg0 a)
  have hμ0 : 0 ≤ μ := nonneg_of_mul_nonneg_left
    (by simpa [hTg, smul_eq_mul] using ContinuousMap.le_def.mp (hT hg0) a₁) ha₁
  have hg_pos := pos_apply_of_nonneg_ne_zero_of_apply_le_smul hT hirr hg0 hg_ne hμ0 hTg.le
  have hq_cont : ContinuousOn (⇑g / ⇑ℓ) Set.univ :=
    (g.continuous.div ℓ.continuous fun a ↦ (hℓ_pos a).ne').continuousOn
  obtain ⟨amax, -, hamax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hq_cont
  obtain ⟨amin, -, hamin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hq_cont
  have hμ_le : μ ≤ 1 := by
    have hTle := ContinuousMap.le_def.mp (hT.monotone <| ContinuousMap.le_def.mpr fun a ↦
      show g a ≤ ((g amax / ℓ amax) • ℓ) a from (div_le_iff₀ (hℓ_pos a)).mp (hamax trivial)) amax
    rw [hTg, map_smul, hTℓ, ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      smul_eq_mul, div_mul_cancel₀ _ (hℓ_pos amax).ne'] at hTle; nlinarith [hg_pos amax]
  have h1_le : 1 ≤ μ := by
    have hTge := ContinuousMap.le_def.mp (hT.monotone <| ContinuousMap.le_def.mpr fun a ↦
      show ((g amin / ℓ amin) • ℓ) a ≤ g a from (le_div_iff₀ (hℓ_pos a)).mp (hamin trivial)) amin
    rw [hTg, map_smul, hTℓ, ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      smul_eq_mul, div_mul_cancel₀ _ (hℓ_pos amin).ne'] at hTge; nlinarith [hg_pos amin]
  refine ⟨le_antisymm hμ_le h1_le, ?_⟩
  rw [← eigenspace_one_eq_span hT hirr hℓ_pos hTℓ, LinearMap.mem_ker]
  change (T - 1) g = 0; simp [sub_apply, one_apply_eq_self, hTg, le_antisymm hμ_le h1_le]

private lemma norm_pow_sub_pow_le_of_norm_eq_one {ζ α : ℂ} (hζ : ‖ζ‖ = 1) (hα : ‖α‖ = 1) :
    ∀ m : ℕ, ‖ζ ^ m - α ^ m‖ ≤ (m : ℝ) * ‖ζ - α‖
  | 0 => by simp
  | m + 1 => by
      rw [show ζ ^ (m + 1) - α ^ (m + 1) = ζ ^ m * (ζ - α) + (ζ ^ m - α ^ m) * α by ring,
        Nat.cast_succ]
      have htri := norm_add_le (ζ ^ m * (ζ - α)) ((ζ ^ m - α ^ m) * α)
      rw [norm_mul, norm_mul, norm_pow, hζ, one_pow, one_mul, hα, mul_one] at htri
      exact htri.trans (by have ih := norm_pow_sub_pow_le_of_norm_eq_one hζ hα m; linarith)

private lemma conj_mul_and_sq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    starRingEnd ℂ z * z = 1 ∧ z.re ^ 2 + z.im ^ 2 = 1 :=
  ⟨by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one],
   by have h := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply, hz, one_pow] at h; linarith [sq z.re, sq z.im]⟩

private def unitPhase {A : Type*} [TopologicalSpace A]
    (z : Complexification C(A, ℝ)) (b : A) : ℂ := evalComplex z b / (complexAbsMap z b : ℂ)

private lemma unitPhase_props {A : Type*} [TopologicalSpace A] {z : Complexification C(A, ℝ)}
    (hpos : ∀ b : A, 0 < complexAbsMap z b) :
    Continuous (unitPhase z) ∧ ∀ b : A, ‖unitPhase z b‖ = 1 :=
  ⟨((Complex.continuous_ofReal.comp z.re.continuous).add (continuous_const.mul
    (Complex.continuous_ofReal.comp z.im.continuous))).div
    (Complex.continuous_ofReal.comp (complexAbsMap z).continuous) fun b ↦ by
      exact_mod_cast (hpos b).ne',
   fun b ↦ by dsimp only [unitPhase]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
     abs_of_pos (hpos b), show ‖evalComplex z b‖ = complexAbsMap z b from rfl,
     div_self (hpos b).ne']⟩

private lemma nu_norm_sub_sq_eq_zero {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [Nonempty A] {T : C(A, ℝ) →L[ℝ] C(A, ℝ)} (hT : IsPositiveLinearMap T)
    (hirr : IsIdealIrreducible T) (hr : gelfandRadius T = 1) {μ : ℂ} (hμ : ‖μ‖ = 1)
    {z : Complexification C(A, ℝ)} (hz_ne : z ≠ 0) (hTz : T.complexify z = μ • z) (a : A) :
    have hℓ := strictlyPos_and_fixed_complexAbsMap hT hirr hr hμ hz_ne hTz
    T (complexAbsMap z * ⟨fun b ↦ ‖unitPhase z b - μ * unitPhase z a‖ ^ 2,
      (((unitPhase_props hℓ.1).1).sub continuous_const).norm.pow 2⟩) a = 0 := by
  intro hℓ; let ℓ := complexAbsMap z; let u := unitPhase z
  obtain ⟨hu_cont, hu_norm⟩ : Continuous u ∧ ∀ b : A, ‖u b‖ = 1 := unitPhase_props hℓ.1
  have hmul_u (b : A) : (ℓ b : ℂ) * u b = evalComplex z b :=
    mul_div_cancel₀ _ (by exact_mod_cast (hℓ.1 b).ne')
  let α : ℂ := μ * u a; have hα_norm : ‖α‖ = 1 := by simp [α, hμ, hu_norm a]
  let g : C(A, ℝ) := ⟨fun b ↦ (starRingEnd ℂ α * u b).re,
    Complex.continuous_re.comp (continuous_const.mul hu_cont)⟩
  let q : C(A, ℝ) := ⟨fun b ↦ ‖u b - α‖ ^ 2, (hu_cont.sub continuous_const).norm.pow 2⟩
  have hq_eq : ℓ * q = (2 : ℝ) • ℓ - (2 : ℝ) • (ℓ * g) := ContinuousMap.ext fun b ↦ by
    change ℓ b * ‖u b - α‖ ^ 2 = 2 * ℓ b - 2 * (ℓ b * (starRingEnd ℂ α * u b).re)
    rw [show ‖u b - α‖ ^ 2 = 2 - 2 * (starRingEnd ℂ α * u b).re by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      linarith [(conj_mul_and_sq_of_norm_eq_one (hu_norm b)).2,
        (conj_mul_and_sq_of_norm_eq_one hα_norm).2]]; ring
  have hℓg : ℓ * g = (starRingEnd ℂ α).re • z.re - (starRingEnd ℂ α).im • z.im :=
    ContinuousMap.ext fun b ↦ by
      have hmul : starRingEnd ℂ α * evalComplex z b = (ℓ b : ℂ) * (starRingEnd ℂ α * u b) := by
        rw [← hmul_u b]; ring
      change ℓ b * (starRingEnd ℂ α * u b).re =
        (starRingEnd ℂ α).re * z.re b - (starRingEnd ℂ α).im * z.im b
      rw [show ℓ b * (starRingEnd ℂ α * u b).re = (starRingEnd ℂ α * evalComplex z b).re by
        rw [hmul, Complex.mul_re]; simp]; simp [evalComplex]
  have hT_ℓg : T (ℓ * g) a = ℓ a := by
    rw [hℓg, map_sub, map_smul, map_smul]; have hre : T z.re a = (μ * evalComplex z a).re := by
      simpa [ContinuousLinearMap.complexify_apply_re, smul_re, evalComplex] using
        congrArg (fun v ↦ v.re a) hTz
    have him : T z.im a = (μ * evalComplex z a).im := by
      have := congrArg (fun v ↦ v.im a) hTz; rw [ContinuousLinearMap.complexify_apply_im, smul_im]
        at this; simpa [evalComplex, add_comm] using this
    change (starRingEnd ℂ α).re * T z.re a - (starRingEnd ℂ α).im * T z.im a = ℓ a
    rw [hre, him, ← hmul_u a]
    have hconj : (starRingEnd ℂ α * (μ * ((ℓ a : ℂ) * u a))).re = ℓ a := by
      rw [show starRingEnd ℂ α * (μ * ((ℓ a : ℂ) * u a)) = (ℓ a : ℂ) * (starRingEnd ℂ α * α) by
        dsimp [α]; ring, (conj_mul_and_sq_of_norm_eq_one hα_norm).1, mul_one, Complex.ofReal_re]
    simpa [Complex.mul_re] using hconj
  change T (ℓ * q) a = 0; rw [hq_eq, map_sub, map_smul, map_smul, hℓ.2]
  change 2 * ℓ a - 2 * T (ℓ * g) a = 0; rw [hT_ℓg, sub_self]

/-- **Lotz–Schaefer cyclic peripheral point spectrum theorem**: on `C(A, ℝ)` over a nonempty
compact space `A`, if `T` is positive, ideal irreducible, and has `gelfandRadius T = 1`, then
every peripheral eigenvalue `μ` (`‖μ‖ = 1`) of `T.complexify` satisfies
`HasEigenvalue T.complexify (μ ^ m)` for all `m : ℕ`. -/
theorem hasEigenvalue_pow_of_peripheral_eigenvalue {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [Nonempty A] {T : C(A, ℝ) →L[ℝ] C(A, ℝ)} (hT : IsPositiveLinearMap T)
    (hirr : IsIdealIrreducible T) (hr : gelfandRadius T = 1) {μ : ℂ} (hμ_norm : ‖μ‖ = 1)
    (hμ_eig : Module.End.HasEigenvalue T.complexify.toLinearMap μ) (m : ℕ) :
    Module.End.HasEigenvalue T.complexify.toLinearMap (μ ^ m) := by
  obtain ⟨z, hz⟩ := hμ_eig.exists_hasEigenvector
  have hℓ := strictlyPos_and_fixed_complexAbsMap hT hirr hr hμ_norm hz.2 hz.apply_eq_smul
  let ℓ := complexAbsMap z; let u := unitPhase z
  obtain ⟨hu_cont, hu_norm⟩ : Continuous u ∧ ∀ b : A, ‖u b‖ = 1 := unitPhase_props hℓ.1
  let w : A → ℂ := fun b ↦ (ℓ b : ℂ) * u b ^ m
  have hw_cont : Continuous w := (Complex.continuous_ofReal.comp ℓ.continuous).mul (hu_cont.pow m)
  let zm : Complexification C(A, ℝ) := ⟨⟨fun b ↦ (w b).re, Complex.continuous_re.comp hw_cont⟩,
    ⟨fun b ↦ (w b).im, Complex.continuous_im.comp hw_cont⟩⟩
  have hzm_eval (b : A) : evalComplex zm b = (ℓ b : ℂ) * u b ^ m :=
    Complex.ext (by simp [zm, w, evalComplex]) (by simp [zm, w, evalComplex])
  have hzm_ne : zm ≠ 0 := fun h0 ↦ by
    let a₀ : A := Classical.arbitrary A
    have ha₀ : ‖evalComplex zm a₀‖ = 0 := by rw [h0]; simp [evalComplex]
    rw [hzm_eval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hℓ.1 a₀), norm_pow,
      hu_norm a₀, one_pow, mul_one] at ha₀; linarith [hℓ.1 a₀]
  have hTzm : T.complexify zm = (μ ^ m) • zm := ext_evalComplex fun a ↦ by
    let α : ℂ := μ * u a; have hα_norm : ‖α‖ = 1 := by simp [α, hμ_norm, hu_norm a]
    let diffVec : Complexification C(A, ℝ) := zm - (α ^ m) • ofReal ℓ
    have hdiff_eval (b : A) : evalComplex diffVec b = (ℓ b : ℂ) * (u b ^ m - α ^ m) := by
      rw [evalComplex_sub, hzm_eval b, evalComplex_smul,
        show evalComplex (ofReal ℓ) b = (ℓ b : ℂ) by simp [evalComplex]]; ring
    have hzero_diff : ‖evalComplex (T.complexify diffVec) a‖ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (norm_nonneg _); rw [zero_add]
      by_cases hm0 : m = 0
      · have hdv0 : diffVec = 0 := ext_evalComplex fun b ↦ by
          rw [hdiff_eval b, hm0, pow_zero, pow_zero, sub_self, mul_zero]; simp [evalComplex]
        simp [hdv0, evalComplex, hδ.le]
      · have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        let ε : ℝ := 2 * δ / ((m : ℝ) * ℓ a)
        have hε : 0 < ε := div_pos (mul_pos zero_lt_two hδ) (mul_pos hm_pos (hℓ.1 a))
        let q : C(A, ℝ) := ⟨fun b ↦ ‖u b - α‖ ^ 2, (hu_cont.sub continuous_const).norm.pow 2⟩
        have hpt : ℓ * ⟨fun b ↦ ‖u b ^ m - α ^ m‖, (hu_cont.pow m |>.sub continuous_const).norm⟩ ≤
            ((m : ℝ) * (ε / 2)) • ℓ + ((m : ℝ) / (2 * ε)) • (ℓ * q) :=
          ContinuousMap.le_def.mpr fun b ↦ by
            have hamgm : ‖u b - α‖ ≤ ε / 2 + (1 / (2 * ε)) * ‖u b - α‖ ^ 2 := by
              have hdiv : 0 ≤ (‖u b - α‖ - ε) ^ 2 / (2 * ε) := by positivity
              linarith [show ε / 2 + (1 / (2 * ε)) * ‖u b - α‖ ^ 2 - ‖u b - α‖ =
                (‖u b - α‖ - ε) ^ 2 / (2 * ε) by field_simp [hε.ne']; ring]
            have h1 := (norm_pow_sub_pow_le_of_norm_eq_one (hu_norm b) hα_norm m).trans
              (mul_le_mul_of_nonneg_left hamgm hm_pos.le)
            change ℓ b * ‖u b ^ m - α ^ m‖ ≤
              ((m : ℝ) * (ε / 2)) * ℓ b + ((m : ℝ) / (2 * ε)) * (ℓ b * ‖u b - α‖ ^ 2)
            nlinarith [hℓ.1 b, show (m : ℝ) * (ε / 2 + (1 / (2 * ε)) * ‖u b - α‖ ^ 2) =
              (m : ℝ) * (ε / 2) + ((m : ℝ) / (2 * ε)) * ‖u b - α‖ ^ 2 by ring]
        have hTabs := complexify_abs_le hT diffVec a
        rw [show complexAbsMap diffVec =
          ℓ * ⟨fun b ↦ ‖u b ^ m - α ^ m‖, (hu_cont.pow m |>.sub continuous_const).norm⟩ by
            ext b; change ‖evalComplex diffVec b‖ = ℓ b * ‖u b ^ m - α ^ m‖
            rw [hdiff_eval b, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hℓ.1 b)]]
          at hTabs
        have hTmono := ContinuousMap.le_def.mp (hT.monotone hpt) a
        rw [map_add, map_smul, map_smul, hℓ.2] at hTmono
        change T _ a ≤ ((m : ℝ) * (ε / 2)) * ℓ a + ((m : ℝ) / (2 * ε)) * T (ℓ * q) a at hTmono
        rw [nu_norm_sub_sq_eq_zero hT hirr hr hμ_norm hz.2 hz.apply_eq_smul a, mul_zero, add_zero]
          at hTmono
        exact hTabs.trans (hTmono.trans_eq <| by
          dsimp only [ε]; have hℓa : ℓ a ≠ 0 := (hℓ.1 a).ne'; field_simp)
    have heq : evalComplex (T.complexify zm) a = α ^ m * (ℓ a : ℂ) := sub_eq_zero.mp <| by
      rw [← show evalComplex (T.complexify diffVec) a =
          evalComplex (T.complexify zm) a - α ^ m * (ℓ a : ℂ) by
        dsimp only [diffVec]; rw [map_sub, map_smul, T.complexify_ofReal, hℓ.2,
          evalComplex_sub, evalComplex_smul,
          show evalComplex (ofReal ℓ) a = (ℓ a : ℂ) by simp [evalComplex]]]
      exact norm_eq_zero.mp hzero_diff
    rw [heq, evalComplex_smul, hzm_eval]; dsimp only [α, ℓ, u]; ring
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hTzm, hzm_ne⟩

/-- **Triviality of peripheral point spectrum under eventual strong positivity**: every peripheral
eigenvalue `μ` (`‖μ‖ = 1`) of `T.complexify` for positive eventually strongly positive `T` with
`gelfandRadius T = 1` equals `1`. -/
theorem eq_one_of_peripheral_eigenvalue_of_eventuallyStronglyPositive {A : Type*}
    [TopologicalSpace A] [CompactSpace A] [Nonempty A] {T : C(A, ℝ) →L[ℝ] C(A, ℝ)}
    (hT : IsPositiveLinearMap T) (hsp : IsEventuallyStronglyPositive T)
    (hr : gelfandRadius T = 1) {μ : ℂ} (hμ_norm : ‖μ‖ = 1)
    (hμ_eig : Module.End.HasEigenvalue T.complexify.toLinearMap μ) : μ = 1 := by
  have hirr : IsIdealIrreducible T := hsp.isIdealIrreducible
  obtain ⟨z, hz⟩ := hμ_eig.exists_hasEigenvector
  have hTz : T.complexify z = μ • z := hz.apply_eq_smul
  have hℓ := strictlyPos_and_fixed_complexAbsMap hT hirr hr hμ_norm hz.2 hTz
  let ℓ := complexAbsMap z; let u := unitPhase z
  obtain ⟨hu_cont, hu_norm⟩ : Continuous u ∧ ∀ b : A, ‖u b‖ = 1 := unitPhase_props hℓ.1
  have hmul_u (b : A) : (ℓ b : ℂ) * u b = evalComplex z b :=
    mul_div_cancel₀ _ (by exact_mod_cast (hℓ.1 b).ne')
  let Ku : Set ℂ := u '' Set.univ
  have hKu_mul (w : ℂ) (hw : w ∈ Ku) : μ * w ∈ Ku := by
    rcases hw with ⟨a, -, rfl⟩; by_contra hnotMem
    let q : C(A, ℝ) := ⟨fun b ↦ ‖u b - μ * u a‖ ^ 2, (hu_cont.sub continuous_const).norm.pow 2⟩
    obtain ⟨b₀, -, hb₀⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty q.continuous.continuousOn
    have hc_pos : 0 < q b₀ :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hnotMem ⟨b₀, trivial, heq⟩))
    have hTle := ContinuousMap.le_def.mp (hT.monotone (ContinuousMap.le_def.mpr fun b ↦ by
      change q b₀ * ℓ b ≤ ℓ b * q b
      rw [mul_comm (q b₀)]; exact mul_le_mul_of_nonneg_left (hb₀ trivial) (hℓ.1 b).le :
        q b₀ • ℓ ≤ ℓ * q)) a
    rw [map_smul, hℓ.2, nu_norm_sub_sq_eq_zero hT hirr hr hμ_norm hz.2 hTz a] at hTle
    change q b₀ * ℓ a ≤ 0 at hTle; linarith [mul_pos hc_pos (hℓ.1 a)]
  have hKu_pow : ∀ w ∈ Ku, ∀ n : ℕ, μ ^ n * w ∈ Ku := fun w hw ↦
    Nat.rec (by simpa using hw) fun k ih ↦ by rw [pow_succ', mul_assoc]; exact hKu_mul _ ih
  have hconj_pow_one (p : ℕ) : μ ^ p * starRingEnd ℂ (μ ^ p) = 1 :=
    mul_comm (μ ^ p) _ ▸ (conj_mul_and_sq_of_norm_eq_one (by simp [hμ_norm])).1
  have hKu_conj_pow (w : ℂ) (hw : w ∈ Ku) (p : ℕ) : starRingEnd ℂ (μ ^ p) * w ∈ Ku := by
    have hw_norm : ‖w‖ = 1 := by obtain ⟨b, -, rfl⟩ := hw; exact hu_norm b
    change _ ∈ u '' Set.univ
    rw [← (isCompact_univ.image hu_cont).isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε; let seq : ℕ → ℂ := fun k ↦ μ ^ (k * (p + 1))
    obtain ⟨z₀, -, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : ℂ) 1).isSeqCompact
      (x := seq) fun k ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, norm_pow, hμ_norm, one_pow]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / 2) (half_pos hε)
    let i := φ N; let j := φ (N + 1); have hij_lt : i < j := hφ_mono (Nat.lt_succ_self N)
    have hdist_ij : ‖seq j - seq i‖ < ε := by
      have htri := dist_triangle (seq j) z₀ (seq i)
      rw [dist_comm z₀ (seq i), dist_eq_norm] at htri
      exact (htri.trans_lt (add_lt_add (hN (N + 1) (Nat.le_succ N))
        (hN N le_rfl))).trans_eq (add_halves ε)
    let n : ℕ := (j - i) * (p + 1) - p
    have hnp : n + p + i * (p + 1) = j * (p + 1) := by
      rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ p)
        (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hij_lt))), ← Nat.add_mul,
        Nat.sub_add_cancel hij_lt.le]
    refine ⟨μ ^ n * w, hKu_pow w hw n, ?_⟩; rw [dist_eq_norm, norm_sub_rev]
    have hid : μ ^ (p + i * (p + 1)) * (μ ^ n * w - starRingEnd ℂ (μ ^ p) * w) =
        (seq j - seq i) * w := by
      rw [mul_sub, show μ ^ (p + i * (p + 1)) * (μ ^ n * w) = μ ^ (n + p + i * (p + 1)) * w by
        simp only [pow_add]; ring, hnp,
        show μ ^ (p + i * (p + 1)) * (starRingEnd ℂ (μ ^ p) * w) =
          μ ^ (i * (p + 1)) * (μ ^ p * starRingEnd ℂ (μ ^ p)) * w by rw [pow_add]; ring,
        hconj_pow_one p, mul_one, sub_mul]
    rwa [show ‖μ ^ n * w - starRingEnd ℂ (μ ^ p) * w‖ = ‖seq j - seq i‖ by
      simpa [norm_mul, norm_pow, hμ_norm, hw_norm] using congrArg norm hid]
  by_contra hμ_ne; let a₀ : A := Classical.arbitrary A; let w₀ : ℂ := u a₀
  have hw₀_mem : w₀ ∈ Ku := ⟨a₀, trivial, rfl⟩; let θ : ℂ := starRingEnd ℂ w₀
  have hθw₀ : θ * w₀ = 1 := (conj_mul_and_sq_of_norm_eq_one (hu_norm a₀)).1
  let x : C(A, ℝ) := ℓ - (θ • z).re
  have hx0 : 0 ≤ x := ContinuousMap.le_def.mpr fun b ↦ sub_nonneg.mpr <| by
    rw [show ((θ • z).re) b = (θ * evalComplex z b).re by simp [evalComplex, smul_re]]
    exact (Complex.re_le_norm _).trans_eq
      (by rw [norm_mul, show ‖θ‖ = 1 by simp [θ, w₀, hu_norm a₀], one_mul]; rfl)
  obtain ⟨a₁, -, ha₁⟩ := hKu_mul w₀ hw₀_mem
  have hx_ne : x ≠ 0 := fun hx_zero ↦ by
    have h0 := DFunLike.congr_fun hx_zero a₁
    have hre_a₁ : ((θ • z).re) a₁ = ℓ a₁ * μ.re := by
      rw [show ((θ • z).re) a₁ = (θ * evalComplex z a₁).re by simp [evalComplex, smul_re],
        ← hmul_u a₁, ha₁, show θ * ((ℓ a₁ : ℂ) * (μ * w₀)) = (ℓ a₁ : ℂ) * (μ * (θ * w₀)) by ring,
        hθw₀, mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hμ_re_lt : μ.re < 1 := lt_of_le_of_ne ((Complex.re_le_norm μ).trans_eq hμ_norm)
      fun hre1 ↦ hμ_ne <| Complex.ext hre1 (by
        simp; nlinarith [sq_nonneg μ.im, (conj_mul_and_sq_of_norm_eq_one hμ_norm).2])
    change ℓ a₁ - ((θ • z).re) a₁ = 0 at h0; rw [hre_a₁] at h0; nlinarith [hℓ.1 a₁]
  obtain ⟨p, -, hp_qi⟩ := (isEventuallyStronglyPositive_iff.mp hsp) x hx0 hx_ne
  rw [isQuasiInterior_iff_mem_interior (ContinuousMap.nonempty_interior_nonneg A),
    ContinuousMap.interior_nonneg] at hp_qi
  have hTp_x : (T ^ p) x = ℓ - ((μ ^ p * θ) • z).re := by
    have hTp_ℓ : ∀ k, (T ^ k) ℓ = ℓ := Nat.rec rfl fun k ih ↦ by
      rw [pow_succ', mul_apply_eq_comp, ih, hℓ.2]
    have hTp_z : ∀ k, (T.complexify ^ k) (θ • z) = (μ ^ k * θ) • z := Nat.rec (by simp) fun k ih ↦
      by rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
        show T.complexify z = μ • z from hTz, smul_smul, pow_succ']; ring_nf
    dsimp only [x]; rw [map_sub, hTp_ℓ p, ← ContinuousLinearMap.complexify_apply_re (T ^ p)
      (θ • z), ContinuousLinearMap.complexify_pow, hTp_z p]
  obtain ⟨bp, -, hbp⟩ := hKu_conj_pow w₀ hw₀_mem p
  have hpos_bp : 0 < ((T ^ p) x) bp := hp_qi bp; rw [hTp_x] at hpos_bp
  have hre_bp : (((μ ^ p * θ) • z).re) bp = ℓ bp := by
    rw [show (((μ ^ p * θ) • z).re) bp = ((μ ^ p * θ) * evalComplex z bp).re by
      simp [evalComplex, smul_re], ← hmul_u bp, hbp,
      show (μ ^ p * θ) * ((ℓ bp : ℂ) * (starRingEnd ℂ (μ ^ p) * w₀)) =
        (ℓ bp : ℂ) * ((μ ^ p * starRingEnd ℂ (μ ^ p)) * (θ * w₀)) by ring,
      hconj_pow_one p, hθw₀, mul_one, mul_one, Complex.ofReal_re]
  change 0 < ℓ bp - (((μ ^ p * θ) • z).re) bp at hpos_bp; rw [hre_bp, sub_self] at hpos_bp
  exact lt_irrefl 0 hpos_bp

/-- **Rank-one ergodic projection and dual fixed-space theorem on `C(A, ℝ)`**. -/
theorem dual_fixedSpace_eq_span_of_isMeanErgodicOp {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [Nonempty A] {T : C(A, ℝ) →L[ℝ] C(A, ℝ)} (herg : T.IsMeanErgodicOp)
    (hT : IsPositiveLinearMap T) (hirr : IsIdealIrreducible T) {ℓ : C(A, ℝ)}
    (hℓ_pos : ∀ a : A, 0 < ℓ a) (hTℓ : T ℓ = ℓ) {φ : StrongDual ℝ C(A, ℝ)}
    (hφT : ∀ f : C(A, ℝ), φ (T f) = φ f) (hφℓ : φ ℓ = 1) :
    (∀ f : C(A, ℝ), T.ergodicProjection f = (φ f) • ℓ) ∧
      {ψ : StrongDual ℝ C(A, ℝ) | ∀ f : C(A, ℝ), ψ (T f) = ψ f} =
        (Submodule.span ℝ {φ} : Set (StrongDual ℝ C(A, ℝ))) := by
  have hdual_erg {ψ : StrongDual ℝ C(A, ℝ)} (hψ : ∀ g, ψ (T g) = ψ g) (f : C(A, ℝ)) :
      ψ (T.ergodicProjection f) = ψ f := by
    have hpow : ∀ i, ψ ((T ^ i) f) = ψ f := Nat.rec rfl fun k ih ↦ by
      rw [pow_succ', mul_apply_eq_comp, hψ, ih]
    refine tendsto_nhds_unique ((ψ.continuous.tendsto _).comp
      (T.tendsto_cesaroMean_ergodicProjection herg f)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    dsimp only [Function.comp_apply]; symm
    rw [T.operatorCesaroMean_apply, map_smul, map_sum, smul_eq_mul]; simp_rw [hpow]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn)]
  have hproj (f : C(A, ℝ)) : T.ergodicProjection f = (φ f) • ℓ := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by
      rw [← eigenspace_one_eq_span hT hirr hℓ_pos hTℓ, ← herg.range_ergodicProjection_eq_ker]
      exact ⟨f, rfl⟩ : T.ergodicProjection f ∈ Submodule.span ℝ {ℓ})
    have h1 := hdual_erg hφT f; rw [← hc, map_smul, hφℓ, smul_eq_mul, mul_one] at h1
    rw [← h1, hc]
  refine ⟨hproj, Set.Subset.antisymm (fun ψ hψ ↦ ?_) (fun ψ hψ f ↦ ?_)⟩
  · refine Submodule.mem_span_singleton.mpr ⟨ψ ℓ, ContinuousLinearMap.ext fun f ↦ ?_⟩
    simpa [hproj f, smul_apply, mul_comm] using hdual_erg hψ f
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hψ; simp [smul_apply, hφT f]
end PeripheralSpectrumContinuousMap

/-! ### Part 4: Concrete Witnesses and Sharpness Counterexamples on `C(Bool, ℝ)` -/

section BoolWitnesses

/-- The coordinate-swap operator `(swapBoolOp f) b = f (!b)` on `C(Bool, ℝ)`. -/
def swapBoolOp : C(Bool, ℝ) →L[ℝ] C(Bool, ℝ) := LinearMap.mkContinuous
  { toFun := fun f ↦ ⟨fun b ↦ f (!b), f.continuous.comp continuous_bot⟩
    map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
  1 fun f ↦ (ContinuousMap.norm_le _ (mul_nonneg zero_le_one (norm_nonneg f))).mpr fun b ↦ by
    simpa using f.norm_coe_le_norm (!b)

/-- Definitional unfolding of `BanachLattice.swapBoolOp`. -/
theorem swapBoolOp_def : swapBoolOp = LinearMap.mkContinuous
    { toFun := fun f : C(Bool, ℝ) ↦ ⟨fun b ↦ f (!b), f.continuous.comp continuous_bot⟩
      map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
    1 fun f ↦ (ContinuousMap.norm_le _ (mul_nonneg zero_le_one (norm_nonneg f))).mpr fun b ↦ by
      simpa using f.norm_coe_le_norm (!b) := by rfl

@[simp, grind =]
theorem swapBoolOp_apply (f : C(Bool, ℝ)) (b : Bool) : swapBoolOp f b = f (!b) := by rfl

/-- The coordinate-averaging operator `(2⁻¹ : ℝ) • (1 + swapBoolOp)` on `C(Bool, ℝ)`. -/
def avgBoolOp : C(Bool, ℝ) →L[ℝ] C(Bool, ℝ) :=
  (2⁻¹ : ℝ) • ((1 : C(Bool, ℝ) →L[ℝ] C(Bool, ℝ)) + swapBoolOp)

/-- Definitional unfolding of `BanachLattice.avgBoolOp`. -/
theorem avgBoolOp_def :
    avgBoolOp = (2⁻¹ : ℝ) • ((1 : C(Bool, ℝ) →L[ℝ] C(Bool, ℝ)) + swapBoolOp) := by rfl

@[simp, grind =]
theorem avgBoolOp_apply (f : C(Bool, ℝ)) (b : Bool) : avgBoolOp f b = 2⁻¹ * (f b + f (!b)) := by
  simp [avgBoolOp, one_apply_eq_self, smul_apply]; ring

private lemma norm_swapBoolOp_le_one : ‖swapBoolOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Concrete witness on `C(Bool, ℝ)`: `avgBoolOp` is positive, eventually strongly positive, ideal
irreducible, mean ergodic, has `gelfandRadius avgBoolOp = 1`, and its only peripheral eigenvalue
on `Complexification C(Bool, ℝ)` is `1`. -/
theorem avgBoolOp_witness :
    IsPositiveLinearMap avgBoolOp ∧ IsEventuallyStronglyPositive avgBoolOp ∧
      IsIdealIrreducible avgBoolOp ∧ gelfandRadius avgBoolOp = 1 ∧
      (1 : ℝ) ∈ spectrum ℝ avgBoolOp ∧ avgBoolOp.IsMeanErgodicOp ∧
      ∀ μ : ℂ, ‖μ‖ = 1 → Module.End.HasEigenvalue avgBoolOp.complexify.toLinearMap μ → μ = 1 := by
  have hpos : IsPositiveLinearMap avgBoolOp := fun f hf ↦ ContinuousMap.le_def.mpr fun b ↦ by
    have hle (x : Bool) : 0 ≤ f x := by simpa using ContinuousMap.le_def.mp hf x
    change 0 ≤ 2⁻¹ * (f b + f (!b)); linarith [hle b, hle (!b)]
  have hsp : IsEventuallyStronglyPositive avgBoolOp :=
    isEventuallyStronglyPositive_iff.mpr fun f hf hne ↦ ⟨1, zero_lt_one, by
      rw [pow_one, isQuasiInterior_iff_mem_interior (ContinuousMap.nonempty_interior_nonneg Bool),
        ContinuousMap.interior_nonneg]; intro b
      have h0 : 0 ≤ f false := by simpa using ContinuousMap.le_def.mp hf false
      have h1 : 0 ≤ f true := by simpa using ContinuousMap.le_def.mp hf true
      have hsum : 0 < f false + f true := by_contra fun hle ↦ hne <| ContinuousMap.ext fun x ↦ by
        push Not at hle; change f x = 0; cases x <;> linarith
      rw [avgBoolOp_apply]; cases b <;> simp <;> linarith⟩
  have hidem : ∀ n ≥ 1, avgBoolOp ^ n = avgBoolOp := Nat.le_induction (pow_one _)
    fun _ _ ih ↦ by rw [pow_succ', ih]; ext f b; cases b <;> simp [mul_apply_eq_comp] <;> ring
  have hnorm_le : ‖avgBoolOp‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound avgBoolOp zero_le_one
    fun f ↦ (ContinuousMap.norm_le _ (mul_nonneg zero_le_one (norm_nonneg f))).mpr fun b ↦ by
      have h0 := abs_le.mp (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm b)
      have h1 := abs_le.mp (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (!b))
      rw [avgBoolOp_apply, Real.norm_eq_abs, one_mul, abs_le]; exact ⟨by linarith, by linarith⟩
  have h1_eig : avgBoolOp.complexify (ofReal 1) = (1 : ℂ) • ofReal 1 := by
    rw [ContinuousLinearMap.complexify_ofReal, one_smul]; congr 1; ext b; simp; norm_num
  have hne : (ofReal (1 : C(Bool, ℝ))) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrArg (fun z ↦ z.re false) h)
  have hrad : gelfandRadius avgBoolOp = 1 :=
    le_antisymm ((gelfandRadius_le_norm _).trans hnorm_le) <| by
      simpa using ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify hne h1_eig
  have : Nontrivial C(Bool, ℝ) := nontrivial_continuousMap
  exact ⟨hpos, hsp, hsp.isIdealIrreducible, hrad, hrad ▸ gelfandRadius_mem_spectrum
    (ContinuousMap.isClosed_nonneg Bool) (ContinuousMap.isGeneratingCone Bool)
    (ContinuousMap.isNormalCone_real Bool) hpos,
    ContinuousLinearMap.IsStronglyPowerConvergentOp.isMeanErgodicOp <|
      ContinuousLinearMap.isStronglyPowerConvergentOp_iff.mpr ⟨avgBoolOp, fun f ↦
        tendsto_const_nhds.congr' <|
          (Filter.eventually_ge_atTop 1).mono fun n hn ↦ congrArg (· f) (hidem n hn).symm⟩,
    fun _ hμ ↦ eq_one_of_peripheral_eigenvalue_of_eventuallyStronglyPositive hpos hsp hrad hμ⟩

/-- Concrete sharpness witness on `C(Bool, ℝ)`: `swapBoolOp` is positive, ideal irreducible, mean
ergodic, and has `gelfandRadius swapBoolOp = 1`, yet is not eventually strongly positive and
admits the peripheral eigenvalue `-1` (and cyclic powers `(-1) ^ m`). -/
theorem swapBoolOp_witness :
    IsPositiveLinearMap swapBoolOp ∧ IsIdealIrreducible swapBoolOp ∧
      ¬ IsEventuallyStronglyPositive swapBoolOp ∧ gelfandRadius swapBoolOp = 1 ∧
      Module.End.HasEigenvalue swapBoolOp.complexify.toLinearMap (-1 : ℂ) ∧
      (∀ m : ℕ, Module.End.HasEigenvalue swapBoolOp.complexify.toLinearMap ((-1 : ℂ) ^ m)) ∧
      swapBoolOp.IsMeanErgodicOp := by
  have hpos : IsPositiveLinearMap swapBoolOp := fun f hf ↦ ContinuousMap.le_def.mpr fun b ↦ by
    simpa [swapBoolOp_apply] using ContinuousMap.le_def.mp hf (!b)
  have hirr : IsIdealIrreducible swapBoolOp := isIdealIrreducible_iff.mpr fun I _ hI hinv ↦ by
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right; obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      let u : C(Bool, ℝ) := |f| + swapBoolOp |f|
      have huI : u ∈ I := I.add_mem (hI.abs_mem hfI) (hinv |f| (hI.abs_mem hfI))
      have hc_pos : 0 < |f false| + |f true| := by_contra fun hle ↦ hf0 <|
        ContinuousMap.ext fun b ↦ abs_nonpos_iff.mp <| by
          push Not at hle; cases b <;> linarith [abs_nonneg (f true), abs_nonneg (f false)]
      have h1I : (1 : C(Bool, ℝ)) ∈ I := by
        have := I.smul_mem (|f false| + |f true|)⁻¹ huI
        rwa [show u = (|f false| + |f true|) • (1 : C(Bool, ℝ)) by
          ext b; cases b <;> simp [u, abs, ContinuousMap.sup_apply]; ring,
          inv_smul_smul₀ hc_pos.ne'] at this
      rw [eq_top_iff]; intro g _; refine (isLatticeIdeal_iff I).mp hI (I.smul_mem ‖g‖ h1I)
        (ContinuousMap.le_def.mpr fun b ↦ ?_)
      have hb := g.norm_coe_le_norm b; rw [Real.norm_eq_abs] at hb
      simpa [abs, ContinuousMap.sup_apply, abs_of_nonneg (norm_nonneg g)] using hb
  have hsq : swapBoolOp ^ 2 = 1 := by ext f b; simp [sq, mul_apply_eq_comp]
  have hnot_sp : ¬ IsEventuallyStronglyPositive swapBoolOp := fun hsp ↦ by
    let e0 : C(Bool, ℝ) := ⟨fun b ↦ if b then 0 else 1, continuous_of_discreteTopology⟩
    obtain ⟨p, -, hp_qi⟩ := (isEventuallyStronglyPositive_iff.mp hsp) e0
      (ContinuousMap.le_def.mpr fun b ↦ by cases b <;> simp [e0])
      fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e0] using DFunLike.congr_fun h false)
    rw [isQuasiInterior_iff_mem_interior (ContinuousMap.nonempty_interior_nonneg Bool),
      ContinuousMap.interior_nonneg] at hp_qi
    obtain ⟨b, hb⟩ : ∃ b : Bool, ((swapBoolOp ^ p) e0) b = 0 := by
      rw [show p = 2 * (p / 2) + p % 2 from (Nat.div_add_mod p 2).symm, pow_add, pow_mul, hsq,
        one_pow, one_mul]; rcases Nat.mod_two_eq_zero_or_one p with hm0 | hm1
      · rw [hm0, pow_zero, one_apply_eq_self]; exact ⟨true, rfl⟩
      · rw [hm1, pow_one]; exact ⟨false, rfl⟩
    exact lt_irrefl 0 (hb ▸ hp_qi b)
  let g_alt : C(Bool, ℝ) := ⟨fun b ↦ if b then -1 else 1, continuous_of_discreteTopology⟩
  have hg_alt_ne : ofReal g_alt ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [g_alt] using congrArg (fun z ↦ z.re false) h)
  have hg_alt_eig : swapBoolOp.complexify (ofReal g_alt) = (-1 : ℂ) • ofReal g_alt := by
    rw [ContinuousLinearMap.complexify_ofReal]; ext1 <;> (ext b; cases b <;> simp [g_alt])
  have heig_neg1 : Module.End.HasEigenvalue swapBoolOp.complexify.toLinearMap (-1 : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hg_alt_eig,
      hg_alt_ne⟩
  have hrad : gelfandRadius swapBoolOp = 1 :=
    le_antisymm ((gelfandRadius_le_norm swapBoolOp).trans norm_swapBoolOp_le_one) <| by
      simpa using
        ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify hg_alt_ne hg_alt_eig
  have herg : swapBoolOp.IsMeanErgodicOp := ContinuousLinearMap.isMeanErgodicOp_iff.mpr
    ⟨avgBoolOp, fun f ↦ by
      let h : C(Bool, ℝ) := (2⁻¹ : ℝ) • f
      have hf_eq : f = avgBoolOp f + (h - swapBoolOp h) := by ext b; cases b <;> simp [h] <;> ring
      have hfix : ∀ i : ℕ, (swapBoolOp ^ i) (avgBoolOp f) = avgBoolOp f := Nat.rec (by simp)
        fun k ih ↦ by rw [pow_succ', mul_apply_eq_comp, ih]; ext b; cases b <;> simp <;> ring
      have htel (n : ℕ) : ∑ i ∈ Finset.range n, (swapBoolOp ^ i) (h - swapBoolOp h) =
          h - (swapBoolOp ^ n) h := by
        simp_rw [map_sub, show ∀ i : ℕ, (swapBoolOp ^ i) (swapBoolOp h) =
          (swapBoolOp ^ (i + 1)) h from fun i ↦ by rw [pow_succ, mul_apply_eq_comp]]
        simpa using Finset.sum_range_sub' (fun i : ℕ ↦ (swapBoolOp ^ i) h) n
      have hpow_norm (n : ℕ) : ‖(swapBoolOp ^ n) h‖ ≤ ‖h‖ := ((swapBoolOp ^ n).le_opNorm h).trans
        <| mul_le_of_le_one_left (norm_nonneg h) ((norm_pow_le swapBoolOp n).trans
          (pow_le_one₀ (norm_nonneg swapBoolOp) norm_swapBoolOp_le_one))
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 * ‖h‖))
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hcm : swapBoolOp.operatorCesaroMean n f - avgBoolOp f =
          (n : ℝ)⁻¹ • (h - (swapBoolOp ^ n) h) := by
        conv_lhs => arg 1; rw [swapBoolOp.operatorCesaroMean_apply, hf_eq]
        simp_rw [map_add, Finset.sum_add_distrib, hfix, Finset.sum_const, Finset.card_range,
          ← Nat.cast_smul_eq_nsmul ℝ, htel]
        rw [smul_add, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul,
          add_sub_cancel_left]
      have hn_inv : (n : ℝ)⁻¹ ≤ 2 * (1 / ((n : ℝ) + 1)) := by
        rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (Nat.cast_pos.mpr hn) (by positivity)]
        linarith [show (1 : ℝ) ≤ (n : ℝ) from Nat.one_le_cast.mpr hn]
      rw [hcm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))]
      exact (mul_le_mul hn_inv
        ((norm_sub_le _ _).trans ((add_le_add le_rfl (hpow_norm n)).trans_eq (two_mul _).symm))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)⟩
  exact ⟨hpos, hirr, hnot_sp, hrad, heig_neg1,
    hasEigenvalue_pow_of_peripheral_eigenvalue hpos hirr hrad (by simp) heig_neg1, herg⟩

end BoolWitnesses
end BanachLattice
