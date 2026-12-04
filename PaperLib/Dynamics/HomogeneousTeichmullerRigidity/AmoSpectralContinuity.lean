module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Spectral Continuity for the Almost Mathieu Operator Family

standard Lean axioms Weyl-criterion and Fejér-tent cutoff lemmas establishing quantitative
$1/2$-Hölder
spectral continuity in the frequency parameter $\alpha$ for the Almost Mathieu operator
$H_{\lambda, \alpha, x}$ on $\ell^2(\mathbb{Z}; \mathbb{C})$.

## Main declarations

- `exists_approx_eigenvector_of_mem_spectrum`: Weyl approximate eigenvectors for self-adjoint
  operators on $\ell^2(\mathbb{Z}; \mathbb{C})$.
- `exists_mem_spectrum_near_of_approx_eigenvector`: distance to the spectrum bounded by the
  approximate-eigenvector residual via continuous functional calculus.
- `exists_mem_spectrum_near_of_mem_almostMathieuSpectrum`: quantitative $\sqrt{|\alpha' - \alpha|}$
  spectral proximity from $\alpha$ to any target frequency $\alpha'$ (in particular rationals
  $p/q$), yielding a phase $x_0$ and energy $E' \in \sigma(H_{\lambda, \alpha', x_0})$.
-/

open scoped InnerProductSpace NNReal
open Filter Set Topology PaperLib.Dynamics

namespace Dynamics

public section

local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2

private lemma algebraMap_real_clm_eq_smul_one (E : ℝ) :
    algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E = (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ) := by
  ext ψ n
  rw [Algebra.algebraMap_eq_smul_one]
  change (E : ℝ) • ψ n = (E : ℂ) * ψ n
  exact Complex.real_smul

/-- Weyl criterion (forward): any spectral value $E \in \sigma_{\mathbb{R}}(T)$ of a self-adjoint
bounded operator $T$ on $\ell^2(\mathbb{Z}; \mathbb{C})$ admits unit approximate eigenvectors with
arbitrarily small residual. -/
theorem exists_approx_eigenvector_of_mem_spectrum {T : ℓ²ℤ →L[ℂ] ℓ²ℤ} (hT : IsSelfAdjoint T)
    {E δ : ℝ} (hE : E ∈ spectrum ℝ T) (hδ : 0 < δ) :
    ∃ ψ : ℓ²ℤ, ‖ψ‖ = 1 ∧ ‖(T - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) ψ‖ ≤ δ := by
  set S : ℓ²ℤ →L[ℂ] ℓ²ℤ := T - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)
  have hS_not_unit : ¬ IsUnit S := by
    intro hu
    have hneg : IsUnit (-S) := hu.neg
    have heq : algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - T = -S := by
      rw [algebraMap_real_clm_eq_smul_one]; dsimp [S]; abel
    exact hE (show IsUnit (algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - T) by rw [heq]; exact hneg)
  have hS_sa : IsSelfAdjoint S := by
    have hE_sa : IsSelfAdjoint ((E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) := by
      change star ((E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) = _
      rw [star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
    exact hT.sub hE_sa
  by_contra hno
  push Not at hno
  have hbound : ∀ ψ : ℓ²ℤ, δ * ‖ψ‖ ≤ ‖S ψ‖ := by
    intro ψ
    by_cases hψ : ψ = 0
    · simp [hψ]
    · have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
      let u : ℓ²ℤ := ((‖ψ‖ : ℂ)⁻¹) • ψ
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          inv_mul_cancel₀ hpos.ne']
      have hgt : δ < ‖S u‖ := hno u hu
      have hSu : ‖S u‖ = ‖ψ‖⁻¹ * ‖S ψ‖ := by
        dsimp [u]
        rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      rw [hSu] at hgt
      have hmul := mul_le_mul_of_nonneg_left hgt.le hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
      linarith
  have hanti : AntilipschitzWith (⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩ : ℝ≥0) S := by
    refine S.antilipschitz_of_bound (K := ⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩) fun x ↦ ?_
    change ‖x‖ ≤ δ⁻¹ * ‖S x‖
    rw [inv_mul_eq_div, le_div_iff₀ hδ]
    linarith [hbound x]
  have hunit : IsUnit S := by
    rw [ContinuousLinearMap.isUnit_iff_bijective,
      ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
    refine ⟨?_, ⟨_, hanti⟩⟩
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    have hSy0 : S y = 0 := by
      have h0 : ⟪S (S y), y⟫_ℂ = 0 := hy (S (S y)) ⟨S y, rfl⟩
      have hadj : ContinuousLinearMap.adjoint S = S := by
        rw [← ContinuousLinearMap.star_eq_adjoint]
        exact hS_sa
      rw [← ContinuousLinearMap.adjoint_inner_right S (S y) y, hadj] at h0
      exact inner_self_eq_zero.mp h0
    have hle := hbound y
    rw [hSy0, norm_zero] at hle
    have hy0 : ‖y‖ = 0 := le_antisymm (by nlinarith [norm_nonneg y]) (norm_nonneg y)
    exact norm_eq_zero.mp hy0
  exact hS_not_unit hunit

/-- Weyl criterion (converse): if a self-adjoint operator $T$ on $\ell^2(\mathbb{Z}; \mathbb{C})$
admits a unit vector $\psi$ with $\|(T - E)\psi\| \le \delta$, then $\mathrm{dist}(E, \sigma(T))
\le \delta$. -/
theorem exists_mem_spectrum_near_of_approx_eigenvector {T : ℓ²ℤ →L[ℂ] ℓ²ℤ} (hT : IsSelfAdjoint T)
    {E δ : ℝ} (hδ : 0 ≤ δ) {ψ : ℓ²ℤ} (hψ : ‖ψ‖ = 1)
    (hres : ‖(T - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) ψ‖ ≤ δ) :
    ∃ E' ∈ spectrum ℝ T, |E' - E| ≤ δ := by
  set S : ℓ²ℤ →L[ℂ] ℓ²ℤ := T - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · have hSψ : S ψ = 0 := norm_le_zero_iff.mp hres
    have hψ_ne : ψ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hψ; exact zero_ne_one hψ
    have hnot_inj : ¬ Function.Injective S := by
      intro hinj
      exact hψ_ne (hinj (by rw [hSψ, map_zero]))
    have hnot_unit : ¬ IsUnit S := fun hu ↦
      hnot_inj (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
    refine ⟨E, ?_, by simp⟩
    intro hu
    have hneg : IsUnit (-(algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - T)) := hu.neg
    have heq : -(algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - T) = S := by
      rw [algebraMap_real_clm_eq_smul_one]; dsimp [S]; abel
    exact hnot_unit (heq ▸ hneg)
  · by_contra hno
    push Not at hno
    let f : ℝ → ℝ := fun t ↦ (t - E)⁻¹
    have hne : ∀ t ∈ spectrum ℝ T, t - E ≠ 0 := fun t ht ↦ by
      have hgt := hno t ht
      intro h0
      rw [h0, abs_zero] at hgt
      linarith
    have hf_cont : ContinuousOn f (spectrum ℝ T) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne
    let R : ℓ²ℤ →L[ℂ] ℓ²ℤ := cfc f T
    have hR_norm : ‖R‖ < δ⁻¹ := by
      refine norm_cfc_lt (inv_pos.mpr hδ_pos) fun t ht ↦ ?_
      rw [Real.norm_eq_abs, abs_inv]
      exact (inv_lt_inv₀ (lt_trans hδ_pos (hno t ht)) hδ_pos).mpr (hno t ht)
    have hS_cfc : S = cfc (fun t : ℝ ↦ t - E) T := by
      rw [cfc_sub (fun t : ℝ ↦ t) (fun _ : ℝ ↦ E) T continuousOn_id continuousOn_const,
        cfc_id' ℝ T hT, cfc_const E T hT, algebraMap_real_clm_eq_smul_one]
    have hRS : R * S = 1 := by
      rw [hS_cfc]
      change cfc f T * cfc (fun t : ℝ ↦ t - E) T = 1
      rw [← cfc_mul f (fun t : ℝ ↦ t - E) T hf_cont (continuousOn_id.sub continuousOn_const)]
      have hcongr : (spectrum ℝ T).EqOn (fun t : ℝ ↦ f t * (t - E)) (fun _ ↦ (1 : ℝ)) :=
        fun t ht ↦ inv_mul_cancel₀ (hne t ht)
      rw [cfc_congr hcongr, cfc_const_one ℝ T]
    have hψ_eq : ψ = R (S ψ) := by
      have := congrArg (fun A : ℓ²ℤ →L[ℂ] ℓ²ℤ ↦ A ψ) hRS
      simpa [mul_apply_eq_comp] using this.symm
    have h1 : (1 : ℝ) ≤ ‖R‖ * δ := by
      calc (1 : ℝ) = ‖ψ‖ := hψ.symm
        _ = ‖R (S ψ)‖ := congrArg norm hψ_eq
        _ ≤ ‖R‖ * ‖S ψ‖ := R.le_opNorm (S ψ)
        _ ≤ ‖R‖ * δ := mul_le_mul_of_nonneg_left hres (norm_nonneg R)
    have h2 : ‖R‖ * δ < 1 := by
      calc ‖R‖ * δ < δ⁻¹ * δ := mul_lt_mul_of_pos_right hR_norm hδ_pos
        _ = 1 := inv_mul_cancel₀ hδ_pos.ne'
    linarith

private lemma tsum_shift_mul {g a : ℤ → ℝ} {R : ℕ}
    (hg0 : ∀ k, 0 ≤ g k) (hgsupp : ∀ k : ℤ, R < k.natAbs → g k = 0)
    (ha0 : ∀ n, 0 ≤ a n) (ha : Summable a) :
    (∀ m : ℤ, Summable (fun n : ℤ ↦ g (n - m) * a n)) ∧
    Summable (fun m : ℤ ↦ ∑' n : ℤ, g (n - m) * a n) ∧
    (∑' m : ℤ, ∑' n : ℤ, g (n - m) * a n) =
      (∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), g k) * ∑' n : ℤ, a n := by
  let S : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hg_out : ∀ k : ℤ, k ∉ S → g k = 0 := fun k hk ↦ by
    apply hgsupp
    rw [Finset.mem_Icc] at hk
    omega
  have hg_sum : Summable g := summable_of_ne_finset_zero (s := S) fun k hk ↦ hg_out k hk
  have htsum_g : ∑' k : ℤ, g k = ∑ k ∈ S, g k := tsum_eq_sum fun k hk ↦ hg_out k hk
  have hprod_ga : Summable (fun p : ℤ × ℤ ↦ g p.1 * a p.2) := by
    rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (hg0 p.1) (ha0 p.2))]
    refine ⟨fun k ↦ ha.mul_left (g k), ?_⟩
    simp_rw [tsum_mul_left]
    exact hg_sum.mul_right (∑' n : ℤ, a n)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.2 - p.1, p.2)
      invFun := fun p ↦ (p.2 - p.1, p.2)
      left_inv := fun ⟨k, n⟩ ↦ by ext <;> dsimp; ring
      right_inv := fun ⟨m, n⟩ ↦ by ext <;> dsimp; ring }
  have hf_sum : Summable (fun p : ℤ × ℤ ↦ g (p.2 - p.1) * a p.2) := by
    have heq : (fun p : ℤ × ℤ ↦ g (p.2 - p.1) * a p.2) ∘ e =
        fun p : ℤ × ℤ ↦ g p.1 * a p.2 := by
      ext ⟨k, n⟩; simp [e]
    exact e.summable_iff.mp (heq.symm ▸ hprod_ga)
  have hsplit := (summable_prod_of_nonneg (fun p : ℤ × ℤ ↦
    mul_nonneg (hg0 (p.2 - p.1)) (ha0 p.2))).mp hf_sum
  refine ⟨hsplit.1, hsplit.2, ?_⟩
  rw [← hf_sum.tsum_prod' hsplit.1]
  have he_tsum : (∑' p : ℤ × ℤ, g (p.2 - p.1) * a p.2) =
      ∑' p : ℤ × ℤ, g p.1 * a p.2 := by
    rw [← e.tsum_eq (fun p : ℤ × ℤ ↦ g (p.2 - p.1) * a p.2)]
    exact tsum_congr fun ⟨k, n⟩ ↦ by simp [e]
  rw [he_tsum, hprod_ga.tsum_prod' (fun k ↦ ha.mul_left (g k))]
  simp_rw [tsum_mul_left, tsum_mul_right, htsum_g]
  rfl

private lemma norm_sq_add_three_le (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h1 : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
    linarith [norm_add_le (x + y) z, norm_add_le x y]
  have h2 : ‖x + y + z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖z‖ - ‖x‖)]

private lemma norm_sq_eq_tsum_l2 (ψ : ℓ²ℤ) :
    Summable (fun n : ℤ ↦ ‖ψ n‖ ^ 2) ∧ ∑' n : ℤ, ‖ψ n‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hmem := (lp.memℓp ψ)
  rw [memℓp_gen_iff hp2] at hmem
  have hsum : Summable (fun n : ℤ ↦ ‖ψ n‖ ^ 2) := by
    simpa [Real.rpow_two] using hmem
  have hnorm : ‖ψ‖ ^ (2 : ℝ) = ∑' n : ℤ, ‖ψ n‖ ^ (2 : ℝ) :=
    lp.norm_rpow_eq_tsum hp2 ψ
  refine ⟨hsum, ?_⟩
  simpa [Real.rpow_two] using hnorm.symm

private noncomputable def fejerTent (R : ℕ) (k : ℤ) : ℝ :=
  max 0 (1 - (k.natAbs : ℝ) / (R : ℝ))

private lemma fejerTent_bounds {R : ℕ} (hR : 1 ≤ R) :
    (∀ k : ℤ, 0 ≤ fejerTent R k) ∧
    (∀ k : ℤ, R ≤ k.natAbs → fejerTent R k = 0) ∧
    (R : ℝ) / 4 ≤ ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), fejerTent R k ^ 2 ∧
    ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (fejerTent R (k + 1) - fejerTent R k) ^ 2 ≤
      2 / (R : ℝ) ∧
    ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (fejerTent R (k - 1) - fejerTent R k) ^ 2 ≤
      2 / (R : ℝ) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hχ_nn : ∀ k : ℤ, 0 ≤ fejerTent R k := fun _ ↦ le_max_left _ _
  have hχ_zero : ∀ k : ℤ, R ≤ k.natAbs → fejerTent R k = 0 := fun k hk ↦ by
    dsimp [fejerTent]
    apply max_eq_left
    have hge : (1 : ℝ) ≤ (k.natAbs : ℝ) / (R : ℝ) := by
      rw [one_le_div hR_pos]; exact_mod_cast hk
    linarith
  have hχ_lip : ∀ a b : ℤ,
      |fejerTent R a - fejerTent R b| ≤ |(a.natAbs : ℝ) - (b.natAbs : ℝ)| / (R : ℝ) := by
    intro a b
    have hmax : ∀ u v : ℝ, |max (0 : ℝ) u - max 0 v| ≤ |u - v| := fun u v ↦ by
      rw [abs_le]
      constructor <;> cases le_total 0 u <;> cases le_total 0 v <;>
        simp_all <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
    have h1 := hmax (1 - (a.natAbs : ℝ) / (R : ℝ)) (1 - (b.natAbs : ℝ) / (R : ℝ))
    have h2 : (1 - (a.natAbs : ℝ) / (R : ℝ)) - (1 - (b.natAbs : ℝ) / (R : ℝ)) =
        -((a.natAbs : ℝ) - (b.natAbs : ℝ)) / (R : ℝ) := by ring
    rw [h2, abs_div, abs_neg, abs_of_pos hR_pos] at h1
    exact h1
  have hχ_diff_le : ∀ k : ℤ, |fejerTent R (k + 1) - fejerTent R k| ≤ 1 / (R : ℝ) := fun k ↦ by
    refine (hχ_lip (k + 1) k).trans (div_le_div_of_nonneg_right ?_ hR_pos.le)
    have h1 : ((k + 1).natAbs : ℝ) - (k.natAbs : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : ((k + 1).natAbs : ℤ) - (k.natAbs : ℤ) ≤ 1)
    have h2 : (k.natAbs : ℝ) - ((k + 1).natAbs : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : (k.natAbs : ℤ) - ((k + 1).natAbs : ℤ) ≤ 1)
    rw [abs_le]; constructor <;> linarith
  have hχ_diff_neg_le : ∀ k : ℤ, |fejerTent R (k - 1) - fejerTent R k| ≤ 1 / (R : ℝ) := fun k ↦ by
    have := hχ_diff_le (k - 1)
    rw [sub_add_cancel, abs_sub_comm] at this
    exact this
  let S : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hSχ_ge : (R : ℝ) / 4 ≤ ∑ k ∈ S, fejerTent R k ^ 2 := by
    let K : ℕ := R / 2
    let SK : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
    have hsub : SK ⊆ S := fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega
    have hge_half : ∀ k ∈ SK, (1 / 4 : ℝ) ≤ fejerTent R k ^ 2 := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have hkn : (k.natAbs : ℝ) ≤ (R : ℝ) / 2 := by
        have h2 : (2 : ℝ) * (k.natAbs : ℝ) ≤ (R : ℝ) := by
          exact_mod_cast (by omega : 2 * k.natAbs ≤ R)
        linarith
      have hχ_ge : (1 / 2 : ℝ) ≤ fejerTent R k := by
        refine le_trans ?_ (le_max_right 0 _)
        have hdiv : (k.natAbs : ℝ) / (R : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hR_pos two_pos]; linarith
        linarith
      nlinarith
    have hcard : R ≤ SK.card := by
      have hc : SK.card = 2 * K + 1 := by rw [Int.card_Icc]; omega
      omega
    calc (R : ℝ) / 4 ≤ (SK.card : ℝ) * (1 / 4) := by
          have : (R : ℝ) ≤ (SK.card : ℝ) := by exact_mod_cast hcard
          linarith
      _ = ∑ _k ∈ SK, (1 / 4 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ SK, fejerTent R k ^ 2 := Finset.sum_le_sum hge_half
      _ ≤ ∑ k ∈ S, fejerTent R k ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have hD1_le : ∑ k ∈ S, (fejerTent R (k + 1) - fejerTent R k) ^ 2 ≤ 2 / (R : ℝ) := by
    let S1 : Finset ℤ := Finset.Icc (-(R : ℤ)) ((R : ℤ) - 1)
    have hsub : S1 ⊆ S := fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega
    have hout : ∀ k ∈ S, k ∉ S1 → (fejerTent R (k + 1) - fejerTent R k) ^ 2 = 0 :=
      fun k hk hnot ↦ by
        rw [Finset.mem_Icc] at hk hnot
        have hkR : k = (R : ℤ) := by omega
        rw [hkR, hχ_zero ((R : ℤ) + 1) (by omega), hχ_zero (R : ℤ) (by omega)]; ring
    rw [← Finset.sum_subset hsub hout]
    have hcard : S1.card = 2 * R := by rw [Int.card_Icc]; omega
    calc ∑ k ∈ S1, (fejerTent R (k + 1) - fejerTent R k) ^ 2
        ≤ ∑ _k ∈ S1, (1 / (R : ℝ)) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hχ_diff_le k) 2
      _ = (S1.card : ℝ) * (1 / (R : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * (R : ℝ)) * (1 / (R : ℝ)) ^ 2 := by rw [hcard]; push_cast; rfl
      _ = 2 / (R : ℝ) := by field_simp [hR_pos.ne']
  have hD2_le : ∑ k ∈ S, (fejerTent R (k - 1) - fejerTent R k) ^ 2 ≤ 2 / (R : ℝ) := by
    let S2 : Finset ℤ := Finset.Icc (-(R : ℤ) + 1) (R : ℤ)
    have hsub : S2 ⊆ S := fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega
    have hout : ∀ k ∈ S, k ∉ S2 → (fejerTent R (k - 1) - fejerTent R k) ^ 2 = 0 :=
      fun k hk hnot ↦ by
        rw [Finset.mem_Icc] at hk hnot
        have hkR : k = -(R : ℤ) := by omega
        rw [hkR, hχ_zero (-(R : ℤ) - 1) (by omega), hχ_zero (-(R : ℤ)) (by omega)]; ring
    rw [← Finset.sum_subset hsub hout]
    have hcard : S2.card = 2 * R := by rw [Int.card_Icc]; omega
    calc ∑ k ∈ S2, (fejerTent R (k - 1) - fejerTent R k) ^ 2
        ≤ ∑ _k ∈ S2, (1 / (R : ℝ)) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hχ_diff_neg_le k) 2
      _ = (S2.card : ℝ) * (1 / (R : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * (R : ℝ)) * (1 / (R : ℝ)) ^ 2 := by rw [hcard]; push_cast; rfl
      _ = 2 / (R : ℝ) := by field_simp [hR_pos.ne']
  exact ⟨hχ_nn, hχ_zero, hSχ_ge, hD1_le, hD2_le⟩

private lemma shift_normalize_supported_l2 {lam α E : ℝ} {R : ℕ} {m₀ : ℤ} {φ₀ : ℓ²ℤ}
    (hφ_pos : 0 < ‖φ₀‖)
    (hφ_supp : ∀ n : ℤ, R ≤ (n - m₀).natAbs → φ₀ n = 0)
    (hφ_res : ‖(almostMathieuOperator lam α 0 -
      (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) φ₀‖ ≤ (8 / (R : ℝ)) * ‖φ₀‖) :
    ∃ η : ℓ²ℤ, ‖η‖ = 1 ∧
      (∀ k : ℤ, R ≤ k.natAbs → η k = 0) ∧
      ‖(almostMathieuOperator lam α ((m₀ : ℝ) * α) -
        (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) η‖ ≤ 8 / (R : ℝ) := by
  let S : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hη_mem : Memℓp (fun k : ℤ ↦ ((‖φ₀‖ : ℂ)⁻¹) * φ₀ (k + m₀)) 2 := by
    have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [memℓp_gen_iff hp2]
    refine summable_of_ne_finset_zero (s := S) fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have h0 : φ₀ (k + m₀) = 0 := hφ_supp (k + m₀) (by rw [add_sub_cancel_right]; omega)
    rw [h0, mul_zero, norm_zero, Real.zero_rpow (by norm_num)]
  let η : ℓ²ℤ := ⟨fun k ↦ ((‖φ₀‖ : ℂ)⁻¹) * φ₀ (k + m₀), hη_mem⟩
  have hη_apply : ∀ k : ℤ, η k = ((‖φ₀‖ : ℂ)⁻¹) * φ₀ (k + m₀) := fun _ ↦ rfl
  have hη_norm : ‖η‖ = 1 := by
    have hsq := (norm_sq_eq_tsum_l2 η).2
    have hts : ∑' k : ℤ, ‖η k‖ ^ 2 = 1 := by
      have heq : (fun k : ℤ ↦ ‖η k‖ ^ 2) = fun k : ℤ ↦ (‖φ₀‖ ^ 2)⁻¹ * ‖φ₀ (k + m₀)‖ ^ 2 := by
        ext k
        rw [hη_apply k, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hφ_pos.le,
          mul_pow, inv_pow]
      rw [heq, tsum_mul_left]
      let e : ℤ ≃ ℤ := Equiv.addRight m₀
      have he : (∑' k : ℤ, ‖φ₀ (k + m₀)‖ ^ 2) = ∑' n : ℤ, ‖φ₀ n‖ ^ 2 :=
        e.tsum_eq (fun n : ℤ ↦ ‖φ₀ n‖ ^ 2)
      rw [he, (norm_sq_eq_tsum_l2 φ₀).2]
      exact inv_mul_cancel₀ (pow_pos hφ_pos 2).ne'
    rw [hts] at hsq
    nlinarith [norm_nonneg η]
  have hη_supp : ∀ k : ℤ, R ≤ k.natAbs → η k = 0 := fun k hk ↦ by
    rw [hη_apply k, hφ_supp (k + m₀) (by rwa [add_sub_cancel_right]), mul_zero]
  let H₀ : ℓ²ℤ →L[ℂ] ℓ²ℤ := almostMathieuOperator lam α 0
  let Hm : ℓ²ℤ →L[ℂ] ℓ²ℤ := almostMathieuOperator lam α ((m₀ : ℝ) * α)
  have hη_res : ‖(Hm - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) η‖ ≤ 8 / (R : ℝ) := by
    have hpt : ∀ k : ℤ, ((Hm - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) η) k =
        ((‖φ₀‖ : ℂ)⁻¹) * ((H₀ - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) φ₀) (k + m₀) := by
      intro k
      have hv := isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam
      have hpot : qpPotential α (almostMathieuPotentialFun lam) ((m₀ : ℝ) * α) k =
          qpPotential α (almostMathieuPotentialFun lam) 0 (k + m₀) := by
        rw [qpPotential_apply hv, qpPotential_apply hv]
        congr 2; push_cast; ring
      simp only [FunLike.coe_sub, FunLike.coe_smul, one_apply_eq_self,
        Pi.sub_apply, Pi.smul_apply, lp.coeFn_sub, lp.coeFn_smul,
        smul_eq_mul, Hm, H₀, almostMathieuOperator_def, qpSchrodingerOp_def,
        JacobiOperator.discreteSchrodinger_apply, hpot, hη_apply]
      rw [show k + 1 + m₀ = k + m₀ + 1 by ring, show k - 1 + m₀ = k + m₀ - 1 by ring]
      ring
    have hsq_eq : ‖(Hm - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) η‖ ^ 2 =
        (‖φ₀‖ ^ 2)⁻¹ * ‖(H₀ - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) φ₀‖ ^ 2 := by
      rw [← (norm_sq_eq_tsum_l2 ((Hm - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) η)).2,
        ← (norm_sq_eq_tsum_l2 ((H₀ - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) φ₀)).2]
      have heq : (fun k : ℤ ↦ ‖((Hm - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) η) k‖ ^ 2) =
          fun k : ℤ ↦ (‖φ₀‖ ^ 2)⁻¹ *
            ‖((H₀ - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) φ₀) (k + m₀)‖ ^ 2 := by
        ext k
        rw [hpt k, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hφ_pos.le,
          mul_pow, inv_pow]
      rw [heq, tsum_mul_left]
      congr 1
      let e : ℤ ≃ ℤ := Equiv.addRight m₀
      exact e.tsum_eq (fun n : ℤ ↦ ‖((H₀ - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) φ₀) n‖ ^ 2)
    have hsq_le : ‖(Hm - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) η‖ ^ 2 ≤ (8 / (R : ℝ)) ^ 2 := by
      rw [hsq_eq]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hφ_res 2
      rw [mul_pow] at h1
      calc (‖φ₀‖ ^ 2)⁻¹ * ‖(H₀ - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) φ₀‖ ^ 2
          ≤ (‖φ₀‖ ^ 2)⁻¹ * ((8 / (R : ℝ)) ^ 2 * ‖φ₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg _))
        _ = (8 / (R : ℝ)) ^ 2 := by field_simp [hφ_pos.ne']
    exact le_of_sq_le_sq hsq_le (by positivity)
  exact ⟨η, hη_norm, hη_supp, hη_res⟩

private lemma exists_supported_approx_eigenvector {lam α E : ℝ}
    (hE : E ∈ almostMathieuSpectrum lam α) {R : ℕ} (hR : 1 ≤ R) :
    ∃ (m₀ : ℤ) (η : ℓ²ℤ), ‖η‖ = 1 ∧
      (∀ k : ℤ, R ≤ k.natAbs → η k = 0) ∧
      ‖(almostMathieuOperator lam α ((m₀ : ℝ) * α) -
        (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) η‖ ≤ 8 / (R : ℝ) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  let H₀ : ℓ²ℤ →L[ℂ] ℓ²ℤ := almostMathieuOperator lam α 0
  have hH₀_sa : IsSelfAdjoint H₀ := by
    dsimp only [H₀]; rw [almostMathieuOperator_def]
    exact isSelfAdjoint_qpSchrodingerOp α _ 0
  have hE0 : E ∈ spectrum ℝ H₀ := by
    simpa [almostMathieuSpectrum_def, qpSchrodingerSpectrum_def, almostMathieuOperator_def, H₀]
      using hE
  obtain ⟨ψ, hψ_norm, hψ_res⟩ :=
    exists_approx_eigenvector_of_mem_spectrum hH₀_sa hE0 (div_pos one_pos hR_pos)
  let rψ : ℓ²ℤ := (H₀ - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) ψ
  obtain ⟨hχ_nn, hχ_zero, hSχ_ge, hD1_le, hD2_le⟩ := fejerTent_bounds hR
  let S : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let Sχ : ℝ := ∑ k ∈ S, fejerTent R k ^ 2
  have hSχ_pos : 0 < Sχ := lt_of_lt_of_le (by positivity) hSχ_ge
  have hφ_mem : ∀ m : ℤ, Memℓp (fun n : ℤ ↦ (fejerTent R (n - m) : ℂ) * ψ n) 2 := fun m ↦ by
    have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [memℓp_gen_iff hp2]
    refine summable_of_ne_finset_zero (s := Finset.Icc (m - (R : ℤ)) (m + (R : ℤ))) fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [hχ_zero (n - m) (by omega)]
    simp
  let φ : ℤ → ℓ²ℤ := fun m ↦ ⟨fun n ↦ (fejerTent R (n - m) : ℂ) * ψ n, hφ_mem m⟩
  have hφ_apply : ∀ m n : ℤ, φ m n = (fejerTent R (n - m) : ℂ) * ψ n := fun _ _ ↦ rfl
  have hφ_norm_sq : ∀ m : ℤ, ‖φ m‖ ^ 2 = ∑' n : ℤ, fejerTent R (n - m) ^ 2 * ‖ψ n‖ ^ 2 := fun m ↦ by
    rw [← (norm_sq_eq_tsum_l2 (φ m)).2]
    refine tsum_congr fun n ↦ ?_
    rw [hφ_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_nn _), mul_pow]
  have hψ_sq := norm_sq_eq_tsum_l2 ψ
  have hrψ_sq := norm_sq_eq_tsum_l2 rψ
  have hsum_φ := tsum_shift_mul (g := fun k ↦ fejerTent R k ^ 2) (a := fun n ↦ ‖ψ n‖ ^ 2) (R := R)
    (fun _ ↦ sq_nonneg _) (fun k hk ↦ by rw [hχ_zero k hk.le]; ring)
    (fun _ ↦ sq_nonneg _) hψ_sq.1
  have hsum_r := tsum_shift_mul (g := fun k ↦ fejerTent R k ^ 2) (a := fun n ↦ ‖rψ n‖ ^ 2) (R := R)
    (fun _ ↦ sq_nonneg _) (fun k hk ↦ by rw [hχ_zero k hk.le]; ring)
    (fun _ ↦ sq_nonneg _) hrψ_sq.1
  have hψ_p1_sum : Summable (fun n : ℤ ↦ ‖ψ (n + 1)‖ ^ 2) ∧
      ∑' n : ℤ, ‖ψ (n + 1)‖ ^ 2 = 1 := by
    let e : ℤ ≃ ℤ := Equiv.addRight (1 : ℤ)
    refine ⟨e.summable_iff.mpr hψ_sq.1, ?_⟩
    have he : (∑' n : ℤ, ‖ψ (n + 1)‖ ^ 2) = ∑' n : ℤ, ‖ψ n‖ ^ 2 :=
      e.tsum_eq (fun n : ℤ ↦ ‖ψ n‖ ^ 2)
    rw [he, hψ_sq.2, hψ_norm, one_pow]
  have hψ_m1_sum : Summable (fun n : ℤ ↦ ‖ψ (n - 1)‖ ^ 2) ∧
      ∑' n : ℤ, ‖ψ (n - 1)‖ ^ 2 = 1 := by
    let e : ℤ ≃ ℤ := Equiv.subRight (1 : ℤ)
    refine ⟨e.summable_iff.mpr hψ_sq.1, ?_⟩
    have he : (∑' n : ℤ, ‖ψ (n - 1)‖ ^ 2) = ∑' n : ℤ, ‖ψ n‖ ^ 2 :=
      e.tsum_eq (fun n : ℤ ↦ ‖ψ n‖ ^ 2)
    rw [he, hψ_sq.2, hψ_norm, one_pow]
  have hsum_d1 := tsum_shift_mul (g := fun k ↦ (fejerTent R (k + 1) - fejerTent R k) ^ 2)
    (a := fun n ↦ ‖ψ (n + 1)‖ ^ 2) (R := R) (fun _ ↦ sq_nonneg _)
    (fun k hk ↦ by rw [hχ_zero (k + 1) (by omega), hχ_zero k (by omega)]; ring)
    (fun _ ↦ sq_nonneg _) hψ_p1_sum.1
  have hsum_d2 := tsum_shift_mul (g := fun k ↦ (fejerTent R (k - 1) - fejerTent R k) ^ 2)
    (a := fun n ↦ ‖ψ (n - 1)‖ ^ 2) (R := R) (fun _ ↦ sq_nonneg _)
    (fun k hk ↦ by rw [hχ_zero (k - 1) (by omega), hχ_zero k (by omega)]; ring)
    (fun _ ↦ sq_nonneg _) hψ_m1_sum.1
  have hres_m : ∀ m : ℤ,
      ‖(H₀ - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) (φ m)‖ ^ 2 ≤
        3 * ((∑' n : ℤ, fejerTent R (n - m) ^ 2 * ‖rψ n‖ ^ 2) +
          (∑' n : ℤ, (fejerTent R (n - m + 1) - fejerTent R (n - m)) ^ 2 * ‖ψ (n + 1)‖ ^ 2) +
          (∑' n : ℤ, (fejerTent R (n - m - 1) - fejerTent R (n - m)) ^ 2 * ‖ψ (n - 1)‖ ^ 2)) := by
    intro m
    have hpt : ∀ n : ℤ, ‖((H₀ - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) (φ m)) n‖ ^ 2 ≤
        3 * (fejerTent R (n - m) ^ 2 * ‖rψ n‖ ^ 2 +
          (fejerTent R (n - m + 1) - fejerTent R (n - m)) ^ 2 * ‖ψ (n + 1)‖ ^ 2 +
          (fejerTent R (n - m - 1) - fejerTent R (n - m)) ^ 2 * ‖ψ (n - 1)‖ ^ 2) := by
      intro n
      have hcomm : ((H₀ - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) (φ m)) n =
          (fejerTent R (n - m) : ℂ) * rψ n +
            ((fejerTent R (n - m + 1) - fejerTent R (n - m) : ℝ) : ℂ) * ψ (n + 1) +
            ((fejerTent R (n - m - 1) - fejerTent R (n - m) : ℝ) : ℂ) * ψ (n - 1) := by
        simp only [FunLike.coe_sub, FunLike.coe_smul, one_apply_eq_self,
          Pi.sub_apply, Pi.smul_apply, lp.coeFn_sub, lp.coeFn_smul,
          smul_eq_mul, H₀, almostMathieuOperator_def, qpSchrodingerOp_def,
          JacobiOperator.discreteSchrodinger_apply, rψ, hφ_apply]
        rw [show n + 1 - m = n - m + 1 by ring, show n - 1 - m = n - m - 1 by ring]
        push_cast; ring
      rw [hcomm]
      refine (norm_sq_add_three_le _ _ _).trans_eq ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hl := norm_sq_eq_tsum_l2 ((H₀ - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) (φ m))
    rw [← hl.2]
    have hsrhs := (((hsum_r.1 m).add (hsum_d1.1 m)).add (hsum_d2.1 m)).mul_left 3
    have hle := hl.1.tsum_le_tsum hpt hsrhs
    rw [tsum_mul_left, Summable.tsum_add ((hsum_r.1 m).add (hsum_d1.1 m)) (hsum_d2.1 m),
      Summable.tsum_add (hsum_r.1 m) (hsum_d1.1 m)] at hle
    exact hle
  have hsum_res_le : ∃ m₀ : ℤ,
      ‖(H₀ - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) (φ m₀)‖ ^ 2 <
        (8 / (R : ℝ)) ^ 2 * ‖φ m₀‖ ^ 2 := by
    by_contra hge
    push Not at hge
    have hrhs_sum := ((hsum_r.2.1.add hsum_d1.2.1).add hsum_d2.2.1).mul_left 3
    have hφ_sum_m : Summable (fun m : ℤ ↦ (8 / (R : ℝ)) ^ 2 * ‖φ m‖ ^ 2) := by
      simp_rw [hφ_norm_sq]; exact hsum_φ.2.1.mul_left _
    have htot := hφ_sum_m.tsum_le_tsum (fun m ↦ (hge m).trans (hres_m m)) hrhs_sum
    have hlhs : ∑' m : ℤ, (8 / (R : ℝ)) ^ 2 * ‖φ m‖ ^ 2 = (64 / (R : ℝ) ^ 2) * Sχ := by
      simp_rw [hφ_norm_sq]
      rw [tsum_mul_left, hsum_φ.2.2, hψ_sq.2, hψ_norm, one_pow, mul_one]; ring
    have hrhs : ∑' m : ℤ, 3 * ((∑' n : ℤ, fejerTent R (n - m) ^ 2 * ‖rψ n‖ ^ 2) +
          (∑' n : ℤ, (fejerTent R (n - m + 1) - fejerTent R (n - m)) ^ 2 * ‖ψ (n + 1)‖ ^ 2) +
          (∑' n : ℤ, (fejerTent R (n - m - 1) - fejerTent R (n - m)) ^ 2 * ‖ψ (n - 1)‖ ^ 2)) ≤
        (51 / (R : ℝ) ^ 2) * Sχ := by
      rw [tsum_mul_left, Summable.tsum_add (hsum_r.2.1.add hsum_d1.2.1) hsum_d2.2.1,
        Summable.tsum_add hsum_r.2.1 hsum_d1.2.1, hsum_r.2.2, hsum_d1.2.2, hsum_d2.2.2,
        hrψ_sq.2, hψ_p1_sum.2, hψ_m1_sum.2, mul_one, mul_one]
      have hrψ_sq_le : ‖rψ‖ ^ 2 ≤ (1 / (R : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hψ_res 2
      have hterm1 : Sχ * ‖rψ‖ ^ 2 ≤ (1 / (R : ℝ) ^ 2) * Sχ := by
        rw [show (1 / (R : ℝ) ^ 2) * Sχ = Sχ * (1 / (R : ℝ)) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left hrψ_sq_le hSχ_pos.le
      have hterm2 : 2 / (R : ℝ) + 2 / (R : ℝ) ≤ (16 / (R : ℝ) ^ 2) * Sχ := by
        have : 4 / (R : ℝ) = (16 / (R : ℝ) ^ 2) * ((R : ℝ) / 4) := by field_simp [hR_pos.ne']; ring
        rw [show 2 / (R : ℝ) + 2 / (R : ℝ) = 4 / (R : ℝ) by ring, this]
        exact mul_le_mul_of_nonneg_left hSχ_ge (by positivity)
      have h51 : 3 * ((1 / (R : ℝ) ^ 2) * Sχ + (16 / (R : ℝ) ^ 2) * Sχ) =
          (51 / (R : ℝ) ^ 2) * Sχ := by ring
      change 3 * (Sχ * ‖rψ‖ ^ 2 + _ + _) ≤ (51 / (R : ℝ) ^ 2) * Sχ
      linarith
    rw [hlhs] at htot
    have hstrict : (51 / (R : ℝ) ^ 2) * Sχ < (64 / (R : ℝ) ^ 2) * Sχ :=
      mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by norm_num) (pow_pos hR_pos 2)) hSχ_pos
    linarith
  obtain ⟨m₀, hm₀⟩ := hsum_res_le
  have hφ_pos : 0 < ‖φ m₀‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖φ m₀‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_pow two_ne_zero, mul_zero] at hm₀
    linarith [sq_nonneg ‖(H₀ - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) (φ m₀)‖]
  have hφ_res : ‖(H₀ - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) (φ m₀)‖ ≤
      (8 / (R : ℝ)) * ‖φ m₀‖ :=
    le_of_sq_le_sq (by rw [mul_pow]; exact hm₀.le) (mul_nonneg (by positivity) hφ_pos.le)
  have hφ_supp : ∀ n : ℤ, R ≤ (n - m₀).natAbs → φ m₀ n = 0 := fun n hn ↦ by
    rw [hφ_apply, hχ_zero (n - m₀) hn, Complex.ofReal_zero, zero_mul]
  obtain ⟨η, hη_norm, hη_supp, hη_res⟩ :=
    shift_normalize_supported_l2 hφ_pos hφ_supp hφ_res
  exact ⟨m₀, η, hη_norm, hη_supp, hη_res⟩

/-- Quantitative $1/2$-Hölder spectral continuity of the Almost Mathieu family in frequency:
for every $E \in \Sigma_{\lambda, \alpha}$ and any target frequency $\alpha' \in \mathbb{R}$,
there exist a phase $x_0 \in \mathbb{R}$ and energy $E' \in \sigma(H_{\lambda, \alpha', x_0})$
within $(8 + 4\pi|\lambda|)\sqrt{|\alpha' - \alpha|} + 4\pi|\lambda||\alpha' - \alpha|$ of $E$. -/
theorem exists_mem_spectrum_near_of_mem_almostMathieuSpectrum
    {lam α α' E : ℝ} (hE : E ∈ almostMathieuSpectrum lam α) :
    ∃ x₀ : ℝ, ∃ E' ∈ spectrum ℝ (almostMathieuOperator lam α' x₀),
      |E' - E| ≤ (8 + 4 * Real.pi * |lam|) * Real.sqrt |α' - α| +
        4 * Real.pi * |lam| * |α' - α| := by
  by_cases hα : α' = α
  · subst hα
    refine ⟨0, E, ?_, by simp⟩
    simpa [almostMathieuSpectrum_def, qpSchrodingerSpectrum_def, almostMathieuOperator_def] using hE
  set d : ℝ := |α' - α|
  have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hα)
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  let R : ℕ := Nat.ceil (1 / Real.sqrt d)
  have hR_ge : 1 / Real.sqrt d ≤ (R : ℝ) := Nat.le_ceil _
  have hR_one : 1 ≤ R := by
    by_contra h0
    have hR0 : R = 0 := by omega
    rw [hR0, Nat.cast_zero] at hR_ge
    linarith [div_pos one_pos hsq_pos]
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_lt : (R : ℝ) < 1 / Real.sqrt d + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨m₀, η, hη_norm, hη_supp, hη_res⟩ := exists_supported_approx_eigenvector hE hR_one
  let x₀ : ℝ := (m₀ : ℝ) * α
  let Hα : ℓ²ℤ →L[ℂ] ℓ²ℤ := almostMathieuOperator lam α x₀
  let Hα' : ℓ²ℤ →L[ℂ] ℓ²ℤ := almostMathieuOperator lam α' x₀
  have hdiff_le : ‖(Hα' - Hα) η‖ ≤ 4 * Real.pi * |lam| * (R : ℝ) * d := by
    set C : ℝ := 4 * Real.pi * |lam| * (R : ℝ) * d
    have hC0 : 0 ≤ C := by positivity
    have hpt : ∀ k : ℤ, ‖((Hα' - Hα) η) k‖ ^ 2 ≤ C ^ 2 * ‖η k‖ ^ 2 := by
      intro k
      by_cases hk : R ≤ k.natAbs
      · have hη0 : η k = 0 := hη_supp k hk
        have hval : ((Hα' - Hα) η) k = 0 := by
          simp only [FunLike.coe_sub, Pi.sub_apply, lp.coeFn_sub, Hα', Hα,
            almostMathieuOperator_def, qpSchrodingerOp_def,
            JacobiOperator.discreteSchrodinger_apply, hη0, mul_zero, add_zero, sub_self]
        rw [hval, hη0, norm_zero, zero_pow two_ne_zero, mul_zero]
      · push Not at hk
        have hv := isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam
        have hval : ((Hα' - Hα) η) k =
            ((2 * lam * Real.cos (2 * Real.pi * (x₀ + (k : ℝ) * α')) -
              2 * lam * Real.cos (2 * Real.pi * (x₀ + (k : ℝ) * α)) : ℝ) : ℂ) * η k := by
          simp only [FunLike.coe_sub, Pi.sub_apply, lp.coeFn_sub, Hα', Hα,
            almostMathieuOperator_def, qpSchrodingerOp_def,
            JacobiOperator.discreteSchrodinger_apply, qpPotential_apply hv,
            almostMathieuPotentialFun_apply]
          have hre : ∀ t : ℝ, (2 * (lam : ℂ) * Complex.cos (2 * (Real.pi : ℂ) * (t : ℂ))).re =
              2 * lam * Real.cos (2 * Real.pi * t) := fun t ↦ by
            rw [show (2 : ℂ) * (lam : ℂ) * Complex.cos (2 * (Real.pi : ℂ) * (t : ℂ)) =
                ((2 * lam * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) by push_cast; rfl]
            exact Complex.ofReal_re _
          rw [hre, hre]
          push_cast
          ring
        rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (sq_nonneg _)
        rw [show 2 * lam * Real.cos (2 * Real.pi * (x₀ + (k : ℝ) * α')) -
              2 * lam * Real.cos (2 * Real.pi * (x₀ + (k : ℝ) * α)) =
            2 * lam * (Real.cos (2 * Real.pi * (x₀ + (k : ℝ) * α')) -
              Real.cos (2 * Real.pi * (x₀ + (k : ℝ) * α))) by ring, abs_mul, abs_mul,
          abs_of_pos two_pos]
        have hcos := Real.abs_cos_sub_cos_le
          (2 * Real.pi * (x₀ + (k : ℝ) * α')) (2 * Real.pi * (x₀ + (k : ℝ) * α))
        have harg : |2 * Real.pi * (x₀ + (k : ℝ) * α') - 2 * Real.pi * (x₀ + (k : ℝ) * α)| =
            2 * Real.pi * (k.natAbs : ℝ) * d := by
          rw [show 2 * Real.pi * (x₀ + (k : ℝ) * α') - 2 * Real.pi * (x₀ + (k : ℝ) * α) =
              2 * Real.pi * (k : ℝ) * (α' - α) by ring, abs_mul, abs_mul,
            abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          have hkabs : |(k : ℝ)| = (k.natAbs : ℝ) := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
          rw [hkabs]
        have hkR : (k.natAbs : ℝ) ≤ (R : ℝ) := by exact_mod_cast hk.le
        have hcos_le : |Real.cos (2 * Real.pi * (x₀ + (k : ℝ) * α')) -
            Real.cos (2 * Real.pi * (x₀ + (k : ℝ) * α))| ≤ 2 * Real.pi * (R : ℝ) * d := by
          calc _ ≤ 2 * Real.pi * (k.natAbs : ℝ) * d := harg ▸ hcos
            _ ≤ 2 * Real.pi * (R : ℝ) * d := by
                have h1 := mul_le_mul_of_nonneg_left hkR (by positivity : 0 ≤ 2 * Real.pi)
                exact mul_le_mul_of_nonneg_right h1 hd_pos.le
        calc 2 * |lam| * |Real.cos (2 * Real.pi * (x₀ + (k : ℝ) * α')) -
              Real.cos (2 * Real.pi * (x₀ + (k : ℝ) * α))|
            ≤ 2 * |lam| * (2 * Real.pi * (R : ℝ) * d) :=
              mul_le_mul_of_nonneg_left hcos_le (by positivity)
          _ = C := by dsimp [C]; ring
    have hsq_le : ‖(Hα' - Hα) η‖ ^ 2 ≤ C ^ 2 := by
      have hl := norm_sq_eq_tsum_l2 ((Hα' - Hα) η)
      have hr := norm_sq_eq_tsum_l2 η
      rw [← hl.2]
      calc ∑' k : ℤ, ‖((Hα' - Hα) η) k‖ ^ 2
          ≤ ∑' k : ℤ, C ^ 2 * ‖η k‖ ^ 2 := hl.1.tsum_le_tsum hpt (hr.1.mul_left _)
        _ = C ^ 2 * ∑' k : ℤ, ‖η k‖ ^ 2 := tsum_mul_left
        _ = C ^ 2 := by rw [hr.2, hη_norm, one_pow, mul_one]
    exact le_of_sq_le_sq hsq_le hC0
  have hres' : ‖(Hα' - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) η‖ ≤
      8 / (R : ℝ) + 4 * Real.pi * |lam| * (R : ℝ) * d := by
    have hsplit : (Hα' - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) η =
        (Hα - (E : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) η + (Hα' - Hα) η := by simp
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hη_res hdiff_le)
  have hbound_le : 8 / (R : ℝ) + 4 * Real.pi * |lam| * (R : ℝ) * d ≤
      (8 + 4 * Real.pi * |lam|) * Real.sqrt d + 4 * Real.pi * |lam| * d := by
    have h1 : 8 / (R : ℝ) ≤ 8 * Real.sqrt d := by
      have hinv : 1 / (R : ℝ) ≤ Real.sqrt d := by
        rw [div_le_iff₀ hR_pos]
        have := (div_le_iff₀ hsq_pos).mp hR_ge
        linarith
      rw [show (8 : ℝ) / (R : ℝ) = 8 * (1 / (R : ℝ)) by ring]
      linarith
    have h2 : (R : ℝ) * d ≤ Real.sqrt d + d := by
      have hmul := mul_le_mul_of_nonneg_right hR_lt.le hd_pos.le
      have hsimp : (1 / Real.sqrt d + 1) * d = Real.sqrt d + d := by
        have hsq2 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
        field_simp [hsq_pos.ne']
        nlinarith [hsq2]
      linarith
    have h3 : 4 * Real.pi * |lam| * (R : ℝ) * d ≤ 4 * Real.pi * |lam| * (Real.sqrt d + d) := by
      rw [mul_assoc (4 * Real.pi * |lam|)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hHα'_sa : IsSelfAdjoint Hα' := by
    dsimp only [Hα']; rw [almostMathieuOperator_def]
    exact isSelfAdjoint_qpSchrodingerOp α' _ x₀
  obtain ⟨E', hE'_mem, hE'_dist⟩ := exists_mem_spectrum_near_of_approx_eigenvector hHα'_sa
    (by positivity) hη_norm (hres'.trans hbound_le)
  exact ⟨x₀, E', hE'_mem, hE'_dist⟩

end

end Dynamics
