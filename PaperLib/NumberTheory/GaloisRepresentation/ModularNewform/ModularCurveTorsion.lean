module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveModel
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Meromorphic.FactorizedRational
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Growth
import TauCeti.Analysis.Complex.RiemannSurface.FiberMultiset
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Meromorphic.Identity
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField

/-!
# Analytic $n$-th Roots and the Kummer Multiplier Map on $X_1(L)$

For every integer level $L \ge 5$ and $n \ge 1$, this module extracts global meromorphic $n$-th
roots on the upper half-plane $\mathbb{H}$ for meromorphic functions on $X_1(L)$ whose divisor is
divisible by $n$, analyzes their cusp $q$-expansion germs (using the parabolic stabilizer
characterizations `sl2zToPSL2R_smul_infty_iff_one_zero` and `mapGL_rat_smul_infty_iff_one_zero`)
to prove parabolic triviality of the resulting $\mu_n(\mathbb{C})$-valued $\Gamma_1(L)$-multiplier
system, constructs the canonical Kummer homomorphism
$$\mathrm{Pic}^0(\mathcal{M}(X_1(L)))[n] \longrightarrow
  \mathrm{Hom}_{\mathrm{par}}(\Gamma_1(L), \mu_n(\mathbb{C})),$$
and proves its injectivity (`kummerMultiplierX1_injective`), under standard Lean axioms.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009.
-/

public noncomputable section

open CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint
  PeriodPair Set Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.EisensteinSeries TauCeti.Fuchsian TauCeti.ModularGroup TensorProduct UpperHalfPlane
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open scoped IntermediateField Manifold MatrixGroups ModularForm Pointwise Topology
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCurveTorsion

/-! ### 1. Global Meromorphic $n$-th Roots on the Upper Half-Plane -/

/-- The open horizontal upper half-plane $\{w \in \mathbb{C} \mid M < \mathrm{Im}\, w\}$. -/
abbrev uhpHalfPlane (M : ℝ) : Set ℂ := {w : ℂ | M < w.im}

theorem isOpen_uhpHalfPlane (M : ℝ) : IsOpen (uhpHalfPlane M) :=
  isOpen_lt continuous_const Complex.continuous_im

theorem isPreconnected_uhpHalfPlane (M : ℝ) : IsPreconnected (uhpHalfPlane M) :=
  ((convex_Ioi M).linear_preimage Complex.imCLM.toLinearMap).isPreconnected

/-- The open upper half-plane $\{w \in \mathbb{C} \mid 0 < \mathrm{Im}\, w\}$ in $\mathbb{C}$. -/
abbrev uhpOpen : Set ℂ := uhpHalfPlane 0

theorem isConnected_uhpOpen : IsConnected uhpOpen :=
  ⟨⟨Complex.I, by simp [uhpOpen, uhpHalfPlane]⟩, isPreconnected_uhpHalfPlane 0⟩

private lemma eqOn_const_of_analyticOnNhd_pow_eq_one {V : Set ℂ} (hVo : IsOpen V)
    (hVp : IsPreconnected V) {q : ℂ → ℂ} (hq : AnalyticOnNhd ℂ q V) {n : ℕ} (hn : n ≠ 0)
    (hpow : ∀ z ∈ V, q z ^ n = 1) : ∀ z₁ ∈ V, ∀ z₂ ∈ V, q z₁ = q z₂ :=
  fun _ hz₁ _ hz₂ ↦ hVo.is_const_of_deriv_eq_zero hVp
    (fun z hz ↦ (hq z hz).differentiableAt.differentiableWithinAt) (fun z hz ↦ by
      have hqz : DifferentiableAt ℂ q z := (hq z hz).differentiableAt
      have hne : q z ≠ 0 := fun h0 ↦ by
        have h1 := hpow z hz; rw [h0, zero_pow hn] at h1; norm_num at h1
      have hd : deriv (fun w ↦ q w ^ n) z = 0 := by
        rw [(Filter.eventuallyEq_of_mem (hVo.mem_nhds hz) hpow).deriv_eq, deriv_const]
      rw [deriv_fun_pow hqz n] at hd
      exact (mul_eq_zero.mp hd).resolve_left
        (mul_ne_zero (Nat.cast_ne_zero.mpr hn) (pow_ne_zero _ hne))) hz₁ hz₂

private lemma quotient_meromorphicOn_eq_const {V : Set ℂ} (hVo : IsOpen V)
    (hVp : IsPreconnected V) {g₁ g₂ : ℂ → ℂ} (hg₁ : MeromorphicOn g₁ V)
    (hg₂ : MeromorphicOn g₂ V) (hnt₁ : ∀ z ∈ V, meromorphicOrderAt g₁ z ≠ ⊤)
    (hnt₂ : ∀ z ∈ V, meromorphicOrderAt g₂ z ≠ ⊤) {n : ℕ} (hn : n ≠ 0)
    (hpow : ∀ z ∈ V, g₁ ^ n =ᶠ[𝓝[≠] z] g₂ ^ n) {z₀ : ℂ} (hz₀ : z₀ ∈ V) :
    ∃! ζ : rootsOfUnity n ℂ, ∀ z ∈ V, g₁ =ᶠ[𝓝[≠] z] fun w ↦ ((ζ : ℂˣ) : ℂ) * g₂ w := by
  let q := toMeromorphicNFOn (g₁ * g₂⁻¹) V
  have hq_nf : MeromorphicNFOn q V := meromorphicNFOn_toMeromorphicNFOn _ V
  have hqm : MeromorphicOn (g₁ * g₂⁻¹) V := hg₁.mul hg₂.inv
  have hq_ord0 (z : ℂ) (hz : z ∈ V) : meromorphicOrderAt q z = 0 := by
    have hp := meromorphicOrderAt_congr (hpow z hz)
    rw [meromorphicOrderAt_pow (hg₁ z hz), meromorphicOrderAt_pow (hg₂ z hz)] at hp
    obtain ⟨a₁, ha₁⟩ := WithTop.ne_top_iff_exists.mp (hnt₁ z hz)
    obtain ⟨a₂, ha₂⟩ := WithTop.ne_top_iff_exists.mp (hnt₂ z hz)
    rw [← ha₁, ← ha₂, ← WithTop.coe_natCast, ← WithTop.coe_mul,
      ← WithTop.coe_mul, WithTop.coe_inj] at hp
    have ha_eq : a₁ = a₂ := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) hp
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm hz,
      meromorphicOrderAt_mul (hg₁ z hz) (hg₂ z hz).inv, meromorphicOrderAt_inv, ← ha₁, ← ha₂,
      ha_eq, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, add_neg_cancel,
      WithTop.coe_zero]
  have hq_an : AnalyticOnNhd ℂ q V := by
    rw [← hq_nf.divisor_nonneg_iff_analyticOnNhd]; intro z
    by_cases hz : z ∈ V
    · rw [hq_nf.meromorphicOn.divisor_apply hz, hq_ord0 z hz]; simp
    · simp [hz]
  have hqn1 (z : ℂ) (hz : z ∈ V) : q z ^ n = 1 := by
    have hev : (fun w ↦ q w ^ n) =ᶠ[𝓝[≠] z] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE hz, hpow z hz,
        (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hg₂ z hz)).mp (hnt₂ z hz)]
        with w hqw hpw hw2
      have hqw' : q w = g₁ w * (g₂ w)⁻¹ := hqw
      have hpw' : g₁ w ^ n = g₂ w ^ n := hpw
      rw [hqw', mul_pow, inv_pow, hpw', mul_inv_cancel₀ (pow_ne_zero n hw2)]
    exact tendsto_nhds_unique_of_eventuallyEq
      (((hq_an z hz).continuousAt.pow n).tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.mono_left nhdsWithin_le_nhds) hev
  have hc := eqOn_const_of_analyticOnNhd_pow_eq_one hVo hVp hq_an hn hqn1
  have hqz0_ne : q z₀ ≠ 0 := fun h0 ↦ by
    have h1 := hqn1 z₀ hz₀; rw [h0, zero_pow hn] at h1; norm_num at h1
  let ζ : rootsOfUnity n ℂ := ⟨Units.mk0 (q z₀) hqz0_ne,
    (mem_rootsOfUnity n _).mpr (Units.ext (by simp [hqn1 z₀ hz₀]))⟩
  have hζ_ev (z : ℂ) (hz : z ∈ V) : g₁ =ᶠ[𝓝[≠] z] fun w ↦ ((ζ : ℂˣ) : ℂ) * g₂ w := by
    filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE hz,
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hg₂ z hz)).mp (hnt₂ z hz),
      nhdsWithin_le_nhds (hVo.mem_nhds hz)] with w hqw hw2 hwV
    have hcw : q w = ((ζ : ℂˣ) : ℂ) := hc w hwV z₀ hz₀
    have hqw' : q w = g₁ w * (g₂ w)⁻¹ := hqw
    rw [hcw] at hqw'; rw [hqw', mul_assoc, inv_mul_cancel₀ hw2, mul_one]
  refine ⟨ζ, hζ_ev, fun ζ' hζ' ↦ ?_⟩
  obtain ⟨w, ⟨hw1, hw2⟩, hw_nz⟩ := ((hζ' z₀ hz₀).and (hζ_ev z₀ hz₀) |>.and
    ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hg₂ z₀ hz₀)).mp (hnt₂ z₀ hz₀))).exists
  exact Subtype.ext (Units.ext (mul_right_cancel₀ hw_nz (hw1.symm.trans hw2)))

private def uhpDisc (m : ℕ) : Set ℂ :=
  Metric.ball (((m + 1 + ((m : ℝ) + 2)⁻¹ : ℝ) : ℂ) * Complex.I) (m + 1)

private lemma closure_uhpDisc_subset (m : ℕ) : closure (uhpDisc m) ⊆ uhpOpen := by
  intro w hw
  have hcb := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hw)
  rw [dist_eq_norm] at hcb
  let c : ℝ := (m : ℝ) + 1 + ((m : ℝ) + 2)⁻¹
  have him : |w.im - c| ≤ m + 1 := by
    have h1 := (Complex.abs_im_le_norm (w - (c : ℂ) * Complex.I)).trans hcb
    simpa only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] using h1
  have hpos : (0 : ℝ) < ((m : ℝ) + 2)⁻¹ := by positivity
  change 0 < w.im; dsimp only [c] at him; linarith [abs_le.mp him]

private lemma uhpDisc_mono : Monotone uhpDisc := by
  refine monotone_nat_of_le_succ fun m w hw ↦ ?_
  rw [uhpDisc, Metric.mem_ball, dist_eq_norm] at hw ⊢
  set c₁ : ℝ := (m : ℝ) + 1 + ((m : ℝ) + 2)⁻¹
  set c₂ : ℝ := ((m + 1 : ℕ) : ℝ) + 1 + (((m + 1 : ℕ) : ℝ) + 2)⁻¹
  have hnorm : ‖((c₁ : ℂ) * Complex.I) - ((c₂ : ℂ) * Complex.I)‖ = |c₁ - c₂| := by
    rw [show ((c₁ : ℂ) * Complex.I) - ((c₂ : ℂ) * Complex.I) = ((c₁ - c₂ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hinv_lt : (((m + 1 : ℕ) : ℝ) + 2)⁻¹ < ((m : ℝ) + 2)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by push_cast; linarith)
  have hinv_pos : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) + 2)⁻¹ := by positivity
  have hinv_le : ((m : ℝ) + 2)⁻¹ ≤ 1 / 2 :=
    one_div (2 : ℝ) ▸ inv_anti₀ (by positivity) (by linarith)
  have hdiff : c₁ - c₂ = -1 + ((m : ℝ) + 2)⁻¹ - (((m + 1 : ℕ) : ℝ) + 2)⁻¹ := by
    dsimp only [c₁, c₂]; push_cast; ring
  have habs : |c₁ - c₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc ‖w - (c₂ : ℂ) * Complex.I‖
      ≤ ‖w - (c₁ : ℂ) * Complex.I‖ + ‖(c₁ : ℂ) * Complex.I - (c₂ : ℂ) * Complex.I‖ :=
        norm_sub_le_norm_sub_add_norm_sub w _ _
    _ < ((m + 1 : ℕ) : ℝ) + 1 := by rw [hnorm]; push_cast; linarith

private lemma exists_mem_uhpDisc {z : ℂ} (hz : z ∈ uhpOpen) : ∃ m : ℕ, z ∈ uhpDisc m := by
  have him : 0 < z.im := hz
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 / z.im) ((z.re ^ 2 + z.im ^ 2) / z.im))
  have hm1 := (div_lt_iff₀ him).mp ((le_max_left _ _).trans_lt hm)
  have hm2 := (div_lt_iff₀ him).mp ((le_max_right _ _).trans_lt hm)
  refine ⟨m, ?_⟩; rw [uhpDisc, Metric.mem_ball, dist_eq_norm]
  set δ : ℝ := ((m : ℝ) + 2)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hδ_im : 2 * δ ≤ z.im := by
    dsimp only [δ]; rw [mul_inv_le_iff₀ (by positivity)]; nlinarith
  set c : ℝ := (m : ℝ) + 1 + δ
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (z - (c : ℂ) * Complex.I).re = z.re := by simp
  have him' : (z - (c : ℂ) * Complex.I).im = z.im - c := by simp
  rw [hre, him']; dsimp only [c]; nlinarith

private lemma exists_meromorphicNFOn_disc_pow_eq {f : ℂ → ℂ} (hf : MeromorphicOn f uhpOpen)
    (hne : ∀ z ∈ uhpOpen, meromorphicOrderAt f z ≠ ⊤) {n : ℕ} (hn : n ≠ 0)
    (hdvd : ∀ z ∈ uhpOpen, (n : ℤ) ∣ MeromorphicOn.divisor f uhpOpen z) (m : ℕ) :
    ∃ g : ℂ → ℂ, MeromorphicNFOn g (uhpDisc m) ∧
      (∀ z ∈ uhpDisc m, meromorphicOrderAt g z ≠ ⊤) ∧
      ∀ z ∈ uhpDisc m, g ^ n =ᶠ[𝓝[≠] z] f := by
  let B := uhpDisc m; have hBU : B ⊆ uhpOpen := subset_closure.trans (closure_uhpDisc_subset m)
  have hfB : MeromorphicOn f B := hf.mono_set hBU
  let _decB : DecidablePred (· ∈ B) := Classical.decPred _
  let d : ℂ → ℤ := fun u ↦ if u ∈ B then MeromorphicOn.divisor f uhpOpen u / (n : ℤ) else 0
  have hd_fin : d.HasFiniteSupport :=
    (MeromorphicOn.divisor_finite_inter_support (f := f) Metric.isBounded_ball
      (closure_uhpDisc_subset m)).subset fun u hu ↦ by
      by_cases huB : u ∈ B
      · exact ⟨huB, fun h0 ↦ hu (by simp [d, huB, h0])⟩
      · exact (hu (by simp [d, huB])).elim
  let P : ℂ → ℂ := ∏ᶠ u, (· - u) ^ d u
  have hP_mero : MeromorphicOn P B :=
    (Function.FactorizedRational.meromorphicNFOn d B).meromorphicOn
  have hPn_mero : MeromorphicOn (P ^ n)⁻¹ B := (hP_mero.pow n).inv
  have hP_nt (z : ℂ) : meromorphicOrderAt P z ≠ ⊤ :=
    Function.FactorizedRational.meromorphicOrderAt_ne_top d
  let A := toMeromorphicNFOn ((P ^ n)⁻¹ * f) B
  have hA_nf : MeromorphicNFOn A B := meromorphicNFOn_toMeromorphicNFOn _ B
  have hA_ord0 (z : ℂ) (hz : z ∈ B) : meromorphicOrderAt A z = 0 := by
    rw [meromorphicOrderAt_toMeromorphicNFOn (hPn_mero.mul hfB) hz,
      meromorphicOrderAt_mul (hPn_mero z hz) (hfB z hz),
      meromorphicOrderAt_inv, meromorphicOrderAt_pow (hP_mero z hz),
      Function.FactorizedRational.meromorphicOrderAt_eq d hd_fin,
      show meromorphicOrderAt f z = (MeromorphicOn.divisor f uhpOpen z : WithTop ℤ) by
        rw [hf.divisor_apply (hBU hz), WithTop.coe_untop₀_of_ne_top (hne z (hBU hz))],
      ← WithTop.coe_natCast, ← WithTop.coe_mul,
      show (n : ℤ) * d z = MeromorphicOn.divisor f uhpOpen z by
        simp only [d, hz, ↓reduceIte]; rw [mul_comm]; exact Int.ediv_mul_cancel (hdvd z (hBU hz)),
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, neg_add_cancel,
      WithTop.coe_zero]
  have hA_an : AnalyticOnNhd ℂ A B := by
    rw [← hA_nf.divisor_nonneg_iff_analyticOnNhd]; intro z
    by_cases hz : z ∈ B <;> simp [hz, hA_nf.meromorphicOn.divisor_apply, hA_ord0]
  have hA_nz (z : ℂ) (hz : z ∈ B) : A z ≠ 0 :=
    (hA_nf hz).meromorphicOrderAt_eq_zero_iff.mp (hA_ord0 z hz)
  have hsc : IsSimplyConnected B :=
    have : ContractibleSpace B :=
      (convex_ball _ _).contractibleSpace (Metric.nonempty_ball.mpr (by positivity))
    SimplyConnectedSpace.ofContractible _
  obtain ⟨ψ, hψ_diff, hψ_pow⟩ := TauCeti.exists_differentiableOn_pow_eq hsc Metric.isOpen_ball
    (fun z hz ↦ (hA_an z hz).differentiableAt.differentiableWithinAt)
    (by rintro ⟨z, hz, hz0⟩; exact hA_nz z hz hz0) hn
  have hψ_an : AnalyticOnNhd ℂ ψ B := fun z hz ↦
    hψ_diff.analyticAt (Metric.isOpen_ball.mem_nhds hz)
  let g := toMeromorphicNFOn (P * ψ) B
  have hPψ_mero : MeromorphicOn (P * ψ) B := hP_mero.mul hψ_an.meromorphicOn
  refine ⟨g, meromorphicNFOn_toMeromorphicNFOn _ B, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [meromorphicOrderAt_toMeromorphicNFOn hPψ_mero hz,
      meromorphicOrderAt_mul (hP_mero z hz) (hψ_an z hz).meromorphicAt]
    have hψ_nz : ψ z ≠ 0 := fun h0 ↦ hA_nz z hz (by
      have hpw : ψ z ^ n = A z := hψ_pow hz
      rw [← hpw, h0, zero_pow hn])
    rw [(hψ_an z hz).meromorphicOrderAt_eq, (hψ_an z hz).analyticOrderAt_eq_zero.mpr hψ_nz]
    simpa using hP_nt z
  · filter_upwards [hPψ_mero.toMeromorphicNFOn_eq_self_on_nhdsNE hz,
      (hPn_mero.mul hfB).toMeromorphicNFOn_eq_self_on_nhdsNE hz,
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hP_mero z hz)).mp (hP_nt z),
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz)] with w hgw hAw hPw hwB
    have hgw' : g w = P w * ψ w := hgw
    have hAw' : A w = (P w ^ n)⁻¹ * f w := hAw
    have hψw : ψ w ^ n = A w := hψ_pow hwB
    change g w ^ n = f w
    rw [hgw', mul_pow, hψw, hAw', ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hPw), one_mul]

private lemma meromorphicNFAt_const_mul {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicNFAt f z)
    {c : ℂ} (hc : c ≠ 0) : MeromorphicNFAt (fun w ↦ c * f w) z := by
  rcases hf with h0 | ⟨k, g, hg, hgz, hfg⟩
  · exact Or.inl (h0.mono fun w hw ↦ by simp [hw])
  · refine Or.inr ⟨k, fun w ↦ c * g w, analyticAt_const.mul hg, mul_ne_zero hc hgz, ?_⟩
    filter_upwards [hfg] with w hw
    simp only [smul_eq_mul, Pi.mul_apply] at hw ⊢
    rw [hw, mul_left_comm]

private lemma meromorphicNFAt_apply_eq_zero_of_neg {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicNFAt f z) (hneg : meromorphicOrderAt f z < 0) : f z = 0 := by
  rcases hf with h0 | ⟨k, g, hg, hgz, hfg⟩
  · exact h0.self_of_nhds
  · have hord : meromorphicOrderAt f z = (k : WithTop ℤ) := by
      rw [meromorphicOrderAt_congr (hfg.filter_mono nhdsWithin_le_nhds),
        show (fun x ↦ x - z) ^ k • g = ((id - fun _ ↦ z) ^ k) * g by rfl,
        meromorphicOrderAt_mul (((MeromorphicAt.id z).sub (MeromorphicAt.const z z)).zpow k)
          hg.meromorphicAt,
        show meromorphicOrderAt ((id - fun _ ↦ z) ^ k) z = (k : WithTop ℤ) from
          meromorphicOrderAt_zpow_id_sub_const,
        hg.meromorphicOrderAt_eq, hg.analyticOrderAt_eq_zero.mpr hgz]
      simp
    have hk : k < 0 := by rw [hord] at hneg; exact WithTop.coe_lt_coe.mp hneg
    have hval : f z = (z - z) ^ k * g z := hfg.self_of_nhds
    rw [hval, sub_self, _root_.zero_zpow _ hk.ne, zero_mul]

theorem exists_meromorphicNFOn_uhp_pow_eq {f : ℂ → ℂ} (hf : MeromorphicOn f uhpOpen)
    (hne : ∀ z ∈ uhpOpen, meromorphicOrderAt f z ≠ ⊤) {n : ℕ} (hn : n ≠ 0)
    (hdvd : ∀ z ∈ uhpOpen, (n : ℤ) ∣ MeromorphicOn.divisor f uhpOpen z) :
    ∃ g : ℂ → ℂ, MeromorphicNFOn g uhpOpen ∧
      (∀ z ∈ uhpOpen, meromorphicOrderAt g z ≠ ⊤) ∧
      ∀ z ∈ uhpOpen, g ^ n =ᶠ[𝓝[≠] z] f := by
  choose gm hgm_nf hgm_nt hgm_pow using exists_meromorphicNFOn_disc_pow_eq hf hne hn hdvd
  let w₀ : ℂ := ((3 / 2 : ℝ) : ℂ) * Complex.I
  have hw₀ : w₀ ∈ uhpDisc 0 := by
    rw [uhpDisc, Metric.mem_ball, dist_eq_norm,
      show w₀ - (((0 : ℕ) + 1 + (((0 : ℕ) : ℝ) + 2)⁻¹ : ℝ) : ℂ) * Complex.I = 0 by
        dsimp only [w₀]; push_cast; ring, norm_zero]; positivity
  have halign (m : ℕ) : ∃ ζ : rootsOfUnity n ℂ, ∀ z ∈ uhpDisc 0,
      gm 0 z = ((ζ : ℂˣ) : ℂ) * gm m z := by
    obtain ⟨ζ, hζ, -⟩ := quotient_meromorphicOn_eq_const Metric.isOpen_ball
      (convex_ball _ _).isPreconnected (hgm_nf 0).meromorphicOn
      (fun z hz ↦ (hgm_nf m).meromorphicOn z (uhpDisc_mono (Nat.zero_le m) hz)) (hgm_nt 0)
      (fun z hz ↦ hgm_nt m z (uhpDisc_mono (Nat.zero_le m) hz)) hn
      (fun z hz ↦ (hgm_pow 0 z hz).trans (hgm_pow m z (uhpDisc_mono (Nat.zero_le m) hz)).symm) hw₀
    refine ⟨ζ, (hgm_nf 0).eqOn_of_isPreconnected (fun z hz ↦
      meromorphicNFAt_const_mul (hgm_nf m (uhpDisc_mono (Nat.zero_le m) hz))
        (Units.ne_zero (ζ : ℂˣ))) (convex_ball _ _).isPreconnected hw₀ (hζ w₀ hw₀)⟩
  choose ζ hζ using halign
  let Gm (m : ℕ) : ℂ → ℂ := fun z ↦ ((ζ m : ℂˣ) : ℂ) * gm m z
  have hGm_nf (m : ℕ) : MeromorphicNFOn (Gm m) (uhpDisc m) := fun z hz ↦
    meromorphicNFAt_const_mul (hgm_nf m hz) (Units.ne_zero (ζ m : ℂˣ))
  have hGm_pow (m : ℕ) (z : ℂ) (hz : z ∈ uhpDisc m) : Gm m ^ n =ᶠ[𝓝[≠] z] f := by
    have hζn : ((ζ m : ℂˣ) : ℂ) ^ n = 1 := by
      simpa using congrArg (fun u : ℂˣ ↦ (u : ℂ)) ((mem_rootsOfUnity n _).mp (ζ m).2)
    filter_upwards [hgm_pow m z hz] with w hw
    simp only [Gm, Pi.pow_apply, mul_pow, hζn, one_mul]
    exact hw
  have hGm_nt (m : ℕ) (z : ℂ) (hz : z ∈ uhpDisc m) : meromorphicOrderAt (Gm m) z ≠ ⊤ := by
    intro htop; have hp := meromorphicOrderAt_congr (hGm_pow m z hz)
    rw [meromorphicOrderAt_pow ((hGm_nf m).meromorphicOn z hz), htop,
      WithTop.mul_top (by exact_mod_cast hn)] at hp
    exact hne z (subset_closure.trans (closure_uhpDisc_subset m) hz) hp.symm
  have hGm_compat {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) : Set.EqOn (Gm m₁) (Gm m₂) (uhpDisc m₁) :=
    (hGm_nf m₁).eqOn_of_isPreconnected (fun z hz ↦ hGm_nf m₂ (uhpDisc_mono hle hz))
      (convex_ball _ _).isPreconnected (uhpDisc_mono (Nat.zero_le m₁) hw₀) <| by
        filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hw₀)] with w hw
        dsimp only [Gm]; rw [← hζ m₁ w hw, ← hζ m₂ w hw]
  let _decU : DecidablePred (· ∈ uhpOpen) := Classical.decPred _
  let G : ℂ → ℂ := fun z ↦ if hz : z ∈ uhpOpen then Gm (exists_mem_uhpDisc hz).choose z else 0
  have hG_eq (m : ℕ) : Set.EqOn G (Gm m) (uhpDisc m) := fun z hz ↦ by
    have hzU : z ∈ uhpOpen := subset_closure.trans (closure_uhpDisc_subset m) hz
    simp only [G, hzU, ↓reduceDIte]
    rcases le_total (exists_mem_uhpDisc hzU).choose m with hkm | hmk
    · exact hGm_compat hkm (exists_mem_uhpDisc hzU).choose_spec
    · exact (hGm_compat hmk hz).symm
  refine ⟨G, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨m, hm⟩ := exists_mem_uhpDisc hz
    exact (meromorphicNFAt_congr (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hm)
      (hG_eq m))).mpr (hGm_nf m hm)
  · obtain ⟨m, hm⟩ := exists_mem_uhpDisc hz
    rw [meromorphicOrderAt_congr ((Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hm)
      (hG_eq m)).filter_mono nhdsWithin_le_nhds)]
    exact hGm_nt m z hm
  · obtain ⟨m, hm⟩ := exists_mem_uhpDisc hz
    refine (?_ : G ^ n =ᶠ[𝓝[≠] z] Gm m ^ n).trans (hGm_pow m z hm)
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hm)] with w hw
    simp only [Pi.pow_apply, hG_eq m hw]

/-- Pullback of the finite part of a meromorphic function on $X_1(L)$ to $\mathbb{C}$ via the
upper half-plane quotient map and `UpperHalfPlane.ofComplex`. -/
abbrev pullbackUhp {L : ℕ} (H : RiemannSurface.MeromorphicFunction (X1 L)) : ℂ → ℂ :=
  (H.finitePart ∘ ofQuotient ∘ Quotient.mk _) ∘ ofComplex

private lemma meromorphicOn_pullbackUhp {L : ℕ}
    (H : RiemannSurface.MeromorphicFunction (X1 L)) :
    MeromorphicOn (pullbackUhp H) uhpOpen := fun w hw ↦
  TauCeti.UpperHalfPlane.meromorphicAt_iff_meromorphicAt_comp_ofComplex.mp
    (meromorphicAt_ofQuotient_mk_iff.mp
      (H.meromorphicAt_finitePart (.ofQuotient (Quotient.mk _ (⟨w, hw⟩ : ℍ)))))

private lemma meromorphicOrderAt_pullbackUhp {L : ℕ} (hL : 4 ≤ L)
    (H : RiemannSurface.MeromorphicFunction (X1 L)) {w : ℂ} (hw : w ∈ uhpOpen) :
    meromorphicOrderAt (pullbackUhp H) w =
      RiemannSurface.MeromorphicFunction.order (.ofQuotient (Quotient.mk'' (⟨w, hw⟩ : ℍ))) H := by
  let τ : ℍ := ⟨w, hw⟩
  have hsub : Unique ↥(stabilizer ((Gamma1 L).map sl2zToPSL2R) τ) := by
    rw [stabilizer_Gamma1_map_eq_bot hL τ]; infer_instance
  change meromorphicOrderAt ((H.finitePart ∘ ofQuotient ∘ Quotient.mk _) ∘ ofComplex) (τ : ℂ) = _
  rw [← TauCeti.UpperHalfPlane.meromorphicOrderAt_eq_meromorphicOrderAt_comp_ofComplex,
    meromorphicOrderAt_comp_ofQuotient_mk, Nat.card_unique, Nat.cast_one, one_mul,
    ← RiemannSurface.MeromorphicFunction.order_apply, Quotient.mk''_eq_mk]

/-- Fractional linear transformation on $\mathbb{C}$ associated to
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
@[expose]
def sl2MobiusComplex (γ : SL(2, ℤ)) (w : ℂ) : ℂ :=
  (((γ 0 0 : ℤ) : ℂ) * w + ((γ 0 1 : ℤ) : ℂ)) / (((γ 1 0 : ℤ) : ℂ) * w + ((γ 1 1 : ℤ) : ℂ))

theorem sl2MobiusComplex_eq_coe_smul (γ : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    sl2MobiusComplex γ w = ((γ • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [sl2MobiusComplex]

private lemma sl2MobiusComplex_mem_uhpOpen (γ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ uhpOpen) :
    sl2MobiusComplex γ w ∈ uhpOpen := by
  rw [sl2MobiusComplex_eq_coe_smul γ hw]; exact (γ • (⟨w, hw⟩ : ℍ)).im_pos

private lemma analyticAt_sl2MobiusComplex (γ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ uhpOpen) :
    AnalyticAt ℂ (sl2MobiusComplex γ) w := by
  have hden : ((γ 1 0 : ℤ) : ℂ) * w + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    simpa [denom] using denom_ne_zero γ (⟨w, hw⟩ : ℍ)
  exact ((analyticAt_const.mul analyticAt_id).add analyticAt_const).div
    ((analyticAt_const.mul analyticAt_id).add analyticAt_const) hden

private lemma tendsto_sl2MobiusComplex_nhdsNE (γ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ uhpOpen) :
    Tendsto (sl2MobiusComplex γ) (𝓝[≠] w) (𝓝[≠] (sl2MobiusComplex γ w)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(analyticAt_sl2MobiusComplex γ hw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [nhdsWithin_le_nhds ((isOpen_uhpHalfPlane 0).mem_nhds hw), self_mem_nhdsWithin]
    with u hu hne heq
  rw [sl2MobiusComplex_eq_coe_smul γ hu, sl2MobiusComplex_eq_coe_smul γ hw] at heq
  exact hne (congrArg UpperHalfPlane.coe (MulAction.injective γ (UpperHalfPlane.ext heq)))

theorem pullbackUhp_comp_gamma1 {L : ℕ} (H : RiemannSurface.MeromorphicFunction (X1 L))
    (γ : ↥(Gamma1 L)) {w : ℂ} (hw : w ∈ uhpOpen) :
    pullbackUhp H ∘ sl2MobiusComplex γ.1 =ᶠ[𝓝[≠] w] pullbackUhp H := by
  filter_upwards [nhdsWithin_le_nhds ((isOpen_uhpHalfPlane 0).mem_nhds hw)] with u hu
  have hu' : 0 < u.im := hu
  have h1 := sl2MobiusComplex_eq_coe_smul γ.1 hu'
  have h2 : 0 < (γ.1 • (⟨u, hu'⟩ : ℍ)).im := (γ.1 • (⟨u, hu'⟩ : ℍ)).im_pos
  simp only [pullbackUhp, Function.comp_apply, h1, ofComplex_apply_of_im_pos hu',
    ofComplex_apply_of_im_pos h2]
  congr 2; apply Quotient.sound
  exact MulAction.orbitRel_apply.mpr
    ⟨⟨sl2zToPSL2R γ.1, Subgroup.mem_map_of_mem _ γ.2⟩, sl2zToPSL2R_smul γ.1 _⟩

private lemma meromorphicOn_comp_sl2MobiusComplex {G : ℂ → ℂ} (hG : MeromorphicOn G uhpOpen)
    (hnt : ∀ z ∈ uhpOpen, meromorphicOrderAt G z ≠ ⊤) (γ : SL(2, ℤ)) :
    MeromorphicOn (G ∘ sl2MobiusComplex γ) uhpOpen ∧
      ∀ z ∈ uhpOpen, meromorphicOrderAt (G ∘ sl2MobiusComplex γ) z ≠ ⊤ := by
  have hm : MeromorphicOn (G ∘ sl2MobiusComplex γ) uhpOpen := fun z hz ↦
    (hG _ (sl2MobiusComplex_mem_uhpOpen γ hz)).comp_analyticAt (analyticAt_sl2MobiusComplex γ hz)
  refine ⟨hm, fun z hz ↦ (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm z hz)).mpr <|
    (tendsto_sl2MobiusComplex_nhdsNE γ hz).eventually
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero
        (hG _ (sl2MobiusComplex_mem_uhpOpen γ hz))).mp
        (hnt _ (sl2MobiusComplex_mem_uhpOpen γ hz)))⟩

theorem existsUnique_multiplier_of_root {L : ℕ} {G : ℂ → ℂ} (hG : MeromorphicOn G uhpOpen)
    (hnt : ∀ z ∈ uhpOpen, meromorphicOrderAt G z ≠ ⊤) {n : ℕ} (hn : n ≠ 0)
    {f : ℂ → ℂ} (hpow : ∀ z ∈ uhpOpen, G ^ n =ᶠ[𝓝[≠] z] f)
    (hinv : ∀ γ ∈ Gamma1 L, ∀ z ∈ uhpOpen, f ∘ sl2MobiusComplex γ =ᶠ[𝓝[≠] z] f)
    (γ : ↥(Gamma1 L)) :
    ∃! ζ : rootsOfUnity n ℂ, ∀ z ∈ uhpOpen,
      G ∘ sl2MobiusComplex γ.1 =ᶠ[𝓝[≠] z] fun w ↦ ((ζ : ℂˣ) : ℂ) * G w := by
  obtain ⟨hmc, hntc⟩ := meromorphicOn_comp_sl2MobiusComplex hG hnt γ.1
  have hzI : Complex.I ∈ uhpOpen := by simp [uhpOpen, uhpHalfPlane]
  refine quotient_meromorphicOn_eq_const (isOpen_uhpHalfPlane 0) (isPreconnected_uhpHalfPlane 0)
    hmc hG hntc hnt hn (fun z hz ↦ ?_) hzI
  have hpull : (G ∘ sl2MobiusComplex γ.1) ^ n =ᶠ[𝓝[≠] z] f ∘ sl2MobiusComplex γ.1 :=
    (tendsto_sl2MobiusComplex_nhdsNE γ.1 hz).eventually
      (hpow _ (sl2MobiusComplex_mem_uhpOpen γ.1 hz))
  exact hpull.trans ((hinv γ.1 γ.2 z hz).trans (hpow z hz).symm)

/-- The $\mu_n(\mathbb{C})$-valued $\Gamma_1(L)$-multiplier character attached to a global
meromorphic $n$-th root $G$ on the upper half-plane of a $\Gamma_1(L)$-invariant function $f$. -/
def unitMultiplierOfRoot {L n : ℕ} (hn : n ≠ 0) {G f : ℂ → ℂ}
    (hG : MeromorphicOn G uhpOpen) (hnt : ∀ z ∈ uhpOpen, meromorphicOrderAt G z ≠ ⊤)
    (hpow : ∀ z ∈ uhpOpen, G ^ n =ᶠ[𝓝[≠] z] f)
    (hinv : ∀ γ ∈ Gamma1 L, ∀ z ∈ uhpOpen, f ∘ sl2MobiusComplex γ =ᶠ[𝓝[≠] z] f) :
    ↥(Gamma1 L) →* rootsOfUnity n ℂ where
  toFun γ := (existsUnique_multiplier_of_root hG hnt hn hpow hinv γ).choose
  map_one' := (existsUnique_multiplier_of_root hG hnt hn hpow hinv 1).unique
    (existsUnique_multiplier_of_root hG hnt hn hpow hinv 1).choose_spec.1 (y₂ := 1) fun z hz ↦ by
      filter_upwards [nhdsWithin_le_nhds ((isOpen_uhpHalfPlane 0).mem_nhds hz)] with w hw
      have h1 := sl2MobiusComplex_eq_coe_smul 1 hw
      rw [one_smul] at h1
      simp only [Function.comp_apply, Subgroup.coe_one, h1, Units.val_one, one_mul]
  map_mul' γ₁ γ₂ := (existsUnique_multiplier_of_root hG hnt hn hpow hinv (γ₁ * γ₂)).unique
    (existsUnique_multiplier_of_root hG hnt hn hpow hinv (γ₁ * γ₂)).choose_spec.1
    (y₂ := (existsUnique_multiplier_of_root hG hnt hn hpow hinv γ₁).choose *
      (existsUnique_multiplier_of_root hG hnt hn hpow hinv γ₂).choose) fun z hz ↦ by
      have h₁ := (tendsto_sl2MobiusComplex_nhdsNE γ₂.1 hz).eventually
        ((existsUnique_multiplier_of_root hG hnt hn hpow hinv γ₁).choose_spec.1 _
          (sl2MobiusComplex_mem_uhpOpen γ₂.1 hz))
      have h₂ := (existsUnique_multiplier_of_root hG hnt hn hpow hinv γ₂).choose_spec.1 z hz
      filter_upwards [nhdsWithin_le_nhds ((isOpen_uhpHalfPlane 0).mem_nhds hz), h₁, h₂]
        with w hw hw₁ hw₂
      have hm_eq : sl2MobiusComplex (γ₁ * γ₂).1 w =
          sl2MobiusComplex γ₁.1 (sl2MobiusComplex γ₂.1 w) := by
        rw [sl2MobiusComplex_eq_coe_smul (γ₁ * γ₂).1 hw, Subgroup.coe_mul, mul_smul,
          ← sl2MobiusComplex_eq_coe_smul γ₁.1 (γ₂.1 • (⟨w, hw⟩ : ℍ)).im_pos]
        congr 1; exact (sl2MobiusComplex_eq_coe_smul γ₂.1 hw).symm
      have hw₁' : G (sl2MobiusComplex γ₁.1 (sl2MobiusComplex γ₂.1 w)) =
          (((existsUnique_multiplier_of_root hG hnt hn hpow hinv γ₁).choose : ℂˣ) : ℂ) *
            G (sl2MobiusComplex γ₂.1 w) := hw₁
      have hw₂' : G (sl2MobiusComplex γ₂.1 w) =
          (((existsUnique_multiplier_of_root hG hnt hn hpow hinv γ₂).choose : ℂˣ) : ℂ) *
            G w := hw₂
      simp only [Function.comp_apply, hm_eq]
      rw [hw₁', hw₂', Subgroup.coe_mul, Units.val_mul, mul_assoc]

theorem unitMultiplierOfRoot_spec {L n : ℕ} (hn : n ≠ 0) {G f : ℂ → ℂ}
    (hG : MeromorphicOn G uhpOpen) (hnt : ∀ z ∈ uhpOpen, meromorphicOrderAt G z ≠ ⊤)
    (hpow : ∀ z ∈ uhpOpen, G ^ n =ᶠ[𝓝[≠] z] f)
    (hinv : ∀ γ ∈ Gamma1 L, ∀ z ∈ uhpOpen, f ∘ sl2MobiusComplex γ =ᶠ[𝓝[≠] z] f)
    (γ : ↥(Gamma1 L)) :
    ∀ z ∈ uhpOpen, G ∘ sl2MobiusComplex γ.1 =ᶠ[𝓝[≠] z]
      fun w ↦ ((unitMultiplierOfRoot hn hG hnt hpow hinv γ : ℂˣ) : ℂ) * G w :=
  (existsUnique_multiplier_of_root hG hnt hn hpow hinv γ).choose_spec.1

theorem unitMultiplierOfRoot_eq_of_eventuallyEq {L n : ℕ} (hn : n ≠ 0) {G f : ℂ → ℂ}
    (hG : MeromorphicOn G uhpOpen) (hnt : ∀ z ∈ uhpOpen, meromorphicOrderAt G z ≠ ⊤)
    (hpow : ∀ z ∈ uhpOpen, G ^ n =ᶠ[𝓝[≠] z] f)
    (hinv : ∀ γ ∈ Gamma1 L, ∀ z ∈ uhpOpen, f ∘ sl2MobiusComplex γ =ᶠ[𝓝[≠] z] f)
    (γ : ↥(Gamma1 L)) {ζ : rootsOfUnity n ℂ}
    (hζ : ∀ z ∈ uhpOpen, G ∘ sl2MobiusComplex γ.1 =ᶠ[𝓝[≠] z] fun w ↦ ((ζ : ℂˣ) : ℂ) * G w) :
    unitMultiplierOfRoot hn hG hnt hpow hinv γ = ζ :=
  (existsUnique_multiplier_of_root hG hnt hn hpow hinv γ).unique
    (unitMultiplierOfRoot_spec hn hG hnt hpow hinv γ) hζ

theorem unitMultiplierOfRoot_indep {L n : ℕ} (hn : n ≠ 0) {G₁ G₂ f₁ f₂ : ℂ → ℂ}
    (hG₁ : MeromorphicOn G₁ uhpOpen) (hnt₁ : ∀ z ∈ uhpOpen, meromorphicOrderAt G₁ z ≠ ⊤)
    (hpow₁ : ∀ z ∈ uhpOpen, G₁ ^ n =ᶠ[𝓝[≠] z] f₁)
    (hinv₁ : ∀ γ ∈ Gamma1 L, ∀ z ∈ uhpOpen, f₁ ∘ sl2MobiusComplex γ =ᶠ[𝓝[≠] z] f₁)
    (hG₂ : MeromorphicOn G₂ uhpOpen) (hnt₂ : ∀ z ∈ uhpOpen, meromorphicOrderAt G₂ z ≠ ⊤)
    (hpow₂ : ∀ z ∈ uhpOpen, G₂ ^ n =ᶠ[𝓝[≠] z] f₂)
    (hinv₂ : ∀ γ ∈ Gamma1 L, ∀ z ∈ uhpOpen, f₂ ∘ sl2MobiusComplex γ =ᶠ[𝓝[≠] z] f₂)
    {c : ℂ} (hc : c ≠ 0) (hf : ∀ z ∈ uhpOpen, f₁ =ᶠ[𝓝[≠] z] fun w ↦ c * f₂ w) :
    unitMultiplierOfRoot hn hG₁ hnt₁ hpow₁ hinv₁ =
      unitMultiplierOfRoot hn hG₂ hnt₂ hpow₂ hinv₂ := by
  obtain ⟨a, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hn)
  have ha : a ≠ 0 := fun h0 ↦ hc (by rw [h0, zero_pow hn])
  have hzI : Complex.I ∈ uhpOpen := by simp [uhpOpen, uhpHalfPlane]
  have haG₂_m : MeromorphicOn (fun w ↦ a * G₂ w) uhpOpen :=
    (AnalyticOnNhd.meromorphicOn fun _ _ ↦ analyticAt_const).mul hG₂
  have haG₂_nt (z : ℂ) (hz : z ∈ uhpOpen) : meromorphicOrderAt (fun w ↦ a * G₂ w) z ≠ ⊤ := by
    refine (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (haG₂_m z hz)).mpr ?_
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hG₂ z hz)).mp (hnt₂ z hz)]
      with w hw using mul_ne_zero ha hw
  obtain ⟨ζ₀, hζ₀, -⟩ := quotient_meromorphicOn_eq_const (isOpen_uhpHalfPlane 0)
    (isPreconnected_uhpHalfPlane 0) hG₁ haG₂_m hnt₁ haG₂_nt hn (fun z hz ↦
      (hpow₁ z hz).trans ((hf z hz).trans ((hpow₂ z hz).symm.mono fun w hw ↦ by
        simp only [Pi.pow_apply] at hw ⊢; rw [hw, mul_pow]))) hzI
  refine MonoidHom.ext fun γ ↦ unitMultiplierOfRoot_eq_of_eventuallyEq hn hG₁ hnt₁ hpow₁ hinv₁ γ ?_
  intro z hz
  have hspec₂ := unitMultiplierOfRoot_spec hn hG₂ hnt₂ hpow₂ hinv₂ γ z hz
  filter_upwards [(tendsto_sl2MobiusComplex_nhdsNE γ.1 hz).eventually
    (hζ₀ _ (sl2MobiusComplex_mem_uhpOpen γ.1 hz)), hspec₂, hζ₀ z hz] with w hw1 hw2 hw3
  simp only [Function.comp_apply] at hw1 hw2 ⊢
  rw [hw1, hw2, hw3]; ring

theorem sl2zToPSL2R_smul_infty_iff_one_zero {δ : SL(2, ℤ)} :
    sl2zToPSL2R δ • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) ↔ δ 1 0 = 0 :=
  TauCeti.sl2zToPSL2R_smul_infty_eq_infty_iff δ

theorem mapGL_rat_smul_infty_iff_one_zero {δ : SL(2, ℤ)} :
    Matrix.SpecialLinearGroup.mapGL ℚ δ • (∞ : OnePoint ℚ) = (∞ : OnePoint ℚ) ↔ δ 1 0 = 0 := by
  rw [smul_infty_eq_self_iff]; simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

private lemma exists_cusp_root_germ {L n : ℕ} (hn : n ≠ 0)
    (H : (RiemannSurface.MeromorphicFunction (X1 L))ˣ) (a : SL(2, ℤ))
    (Dc : ((Gamma1 L).map sl2zToPSL2R).CuspDatum)
    (hDc_sc : Dc.scaling = sl2zToPSL2R a⁻¹) {k : ℤ}
    (hk : RiemannSurface.MeromorphicFunction.order (.ofCusp Dc.cuspOrbit) H.1 =
      (((n : ℤ) * k : ℤ) : WithTop ℤ))
    {G : ℂ → ℂ} (hG_nf : MeromorphicNFOn G uhpOpen)
    (hnt : ∀ z ∈ uhpOpen, meromorphicOrderAt G z ≠ ⊤)
    (hpow : ∀ z ∈ uhpOpen, G ^ n =ᶠ[𝓝[≠] z] pullbackUhp H.1) :
    ∃ (M : ℝ) (ψ : ℂ → ℂ) (r : ℝ) (ζ₀ : rootsOfUnity n ℂ),
      1 ≤ M ∧ 0 < r ∧ AnalyticOnNhd ℂ ψ (Metric.ball 0 r) ∧
      (∀ q ∈ Metric.ball 0 r, ψ q ≠ 0) ∧
      (∀ w ∈ uhpHalfPlane M, Periodic.qParam Dc.width w ∈ Metric.ball 0 r) ∧
      (∀ w ∈ uhpHalfPlane M, 0 ≤ meromorphicOrderAt G (sl2MobiusComplex a w)) ∧
      ∀ w ∈ uhpHalfPlane M, G (sl2MobiusComplex a w) =
        ((ζ₀ : ℂˣ) : ℂ) * (Periodic.qParam Dc.width w ^ k * ψ (Periodic.qParam Dc.width w)) := by
  let Ψ := UpperHalfPlane.cuspFunction Dc.width
    fun z ↦ H.1.finitePart (.ofQuotient (Quotient.mk _ (Dc.scaling⁻¹ • z)))
  have hΨ_mero : _root_.MeromorphicAt Ψ 0 := meromorphicAt_cuspFunction_finitePart Dc H.1
  have hΨ_ord : meromorphicOrderAt Ψ 0 = (((n : ℤ) * k : ℤ) : WithTop ℤ) := by
    rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hΨ_mero, ← laurentQExpansion_apply,
      CompactifiedQuotient.orderTop_laurentQExpansion, hk]
  let qpow : ℂ → ℂ := (id : ℂ → ℂ) ^ (-((n : ℤ) * k))
  have hq_mero : _root_.MeromorphicAt qpow 0 := (MeromorphicAt.id (0 : ℂ)).zpow _
  let A := toMeromorphicNFAt (qpow * Ψ) 0
  have hA_nf : MeromorphicNFAt A 0 := meromorphicNFAt_toMeromorphicNFAt
  have hA_ord0 : meromorphicOrderAt A 0 = 0 := by
    rw [(hq_mero.mul hΨ_mero).meromorphicOrderAt_toMeromorphicNFAt,
      meromorphicOrderAt_mul hq_mero hΨ_mero,
      meromorphicOrderAt_zpow (MeromorphicAt.id (0 : ℂ)),
      meromorphicOrderAt_id, mul_one, hΨ_ord, ← WithTop.coe_add, neg_add_cancel,
      WithTop.coe_zero]
  have hA_an : AnalyticAt ℂ A 0 :=
    hA_nf.meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [hA_ord0])
  have hA_nz : A 0 ≠ 0 := hA_nf.meromorphicOrderAt_eq_zero_iff.mp hA_ord0
  obtain ⟨ψ, hψ_an, hψ_eq⟩ := (TauCeti.exists_eventuallyEq_pow_iff_dvd hA_an hn).mpr
    (by rw [hA_an.analyticOrderAt_eq_zero.mpr hA_nz]; exact dvd_zero _)
  have hψ0_nz : ψ 0 ≠ 0 := fun h0 ↦ hA_nz (by
    have := hψ_eq.self_of_nhds; rwa [h0, zero_pow hn] at this)
  have hΨ_ev : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Ψ q = (q ^ k * ψ q) ^ n := by
    filter_upwards [(hq_mero.mul hΨ_mero).eq_nhdsNE_toMeromorphicNFAt,
      nhdsWithin_le_nhds hψ_eq, self_mem_nhdsWithin] with q hAq hψq hq0
    have hAq' : q ^ (-((n : ℤ) * k)) * Ψ q = A q := hAq
    rw [← hAq'] at hψq
    have hqk : q ^ ((n : ℤ) * k) ≠ 0 := zpow_ne_zero _ hq0
    rw [mul_pow, ← zpow_natCast, ← _root_.zpow_mul, mul_comm k (n : ℤ), ← hψq, ← mul_assoc,
      _root_.zpow_neg, mul_inv_cancel₀ hqk, one_mul]
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp
    (hψ_an.eventually_analyticAt.and (hψ_an.continuousAt.eventually_ne hψ0_nz) |>.and
      (eventually_nhdsWithin_iff.mp hΨ_ev))
  obtain ⟨M₀, hM₀⟩ := (UpperHalfPlane.atImInfty_mem _).mp
    ((TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty Dc.width_pos).eventually
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr_pos)))
  set M := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right M₀ 1
  have hV_sub : uhpHalfPlane M ⊆ uhpOpen := fun w hw ↦ by
    change 0 < w.im; have : M < w.im := hw; linarith
  have hq_in_ball (w : ℂ) (hw : w ∈ uhpHalfPlane M) :
      Periodic.qParam Dc.width w ∈ Metric.ball 0 r :=
    hM₀ ⟨w, hV_sub hw⟩ ((le_max_left M₀ 1).trans (le_of_lt hw))
  let Gloc : ℂ → ℂ := fun w ↦ Periodic.qParam Dc.width w ^ k * ψ (Periodic.qParam Dc.width w)
  have hq_an_all (w : ℂ) : AnalyticAt ℂ (Periodic.qParam Dc.width) w := by
    unfold Periodic.qParam; exact ((analyticAt_const.mul analyticAt_id).div_const).cexp
  have hGloc_an : AnalyticOnNhd ℂ Gloc (uhpHalfPlane M) := fun w hw ↦
    ((hq_an_all w).zpow (Periodic.qParam_ne_zero w)).mul
      ((hr_ball (Metric.mem_ball.mp (hq_in_ball w hw))).1.1.comp (hq_an_all w))
  have hGloc_nz (w : ℂ) (hw : w ∈ uhpHalfPlane M) : Gloc w ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (Periodic.qParam_ne_zero w))
      (hr_ball (Metric.mem_ball.mp (hq_in_ball w hw))).1.2
  have hGloc_nt (w : ℂ) (hw : w ∈ uhpHalfPlane M) : meromorphicOrderAt Gloc w ≠ ⊤ := by
    rw [(hGloc_an w hw).meromorphicOrderAt_eq,
      (hGloc_an w hw).analyticOrderAt_eq_zero.mpr (hGloc_nz w hw)]
    exact WithTop.coe_ne_top
  obtain ⟨hm_sc, hnt_sc⟩ := meromorphicOn_comp_sl2MobiusComplex hG_nf.meromorphicOn hnt a
  have hper_H : Periodic ((fun z : ℍ ↦ H.1.finitePart (.ofQuotient
      (Quotient.mk _ (Dc.scaling⁻¹ • z)))) ∘ ofComplex) Dc.width :=
    TauCeti.Subgroup.CuspDatum.periodic_comp_ofComplex_inv_smul Dc
      (fun z ↦ H.1.finitePart (.ofQuotient (Quotient.mk _ z))) fun g z ↦
        congrArg (fun p ↦ H.1.finitePart (.ofQuotient p))
          (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit z g.1)))
  have hpow_eq (z : ℂ) (hz : z ∈ uhpHalfPlane M) :
      (G ∘ sl2MobiusComplex a) ^ n =ᶠ[𝓝[≠] z] Gloc ^ n := by
    have hzU : z ∈ uhpOpen := hV_sub hz
    filter_upwards [(tendsto_sl2MobiusComplex_nhdsNE a hzU).eventually
        (hpow _ (sl2MobiusComplex_mem_uhpOpen a hzU)),
      nhdsWithin_le_nhds ((isOpen_uhpHalfPlane M).mem_nhds hz)] with w hpw hw
    refine hpw.trans ?_
    have hwU : 0 < w.im := hV_sub hw
    let τ : ℍ := ⟨w, hwU⟩
    have hsc_inv : Dc.scaling⁻¹ • τ = a • τ := by
      rw [hDc_sc, map_inv, inv_inv, sl2zToPSL2R_smul]
    have hpull_w : pullbackUhp H.1 (sl2MobiusComplex a w) =
        H.1.finitePart (.ofQuotient (Quotient.mk _ (Dc.scaling⁻¹ • τ))) := by
      simp only [Function.comp_apply, sl2MobiusComplex_eq_coe_smul a hwU, pullbackUhp,
        ofComplex_apply, hsc_inv]; rfl
    rw [hpull_w, ← UpperHalfPlane.eq_cuspFunction τ Dc.width_pos.ne' hper_H]
    exact (hr_ball (Metric.mem_ball.mp (hq_in_ball w hw))).2 (Periodic.qParam_ne_zero w)
  let w₁ : ℂ := Complex.I * ((M + 1 : ℝ) : ℂ)
  have hw₁ : w₁ ∈ uhpHalfPlane M := by change M < w₁.im; simp [w₁]
  obtain ⟨ζ₀, hζ₀, -⟩ := quotient_meromorphicOn_eq_const (isOpen_uhpHalfPlane M)
    (isPreconnected_uhpHalfPlane M) (hm_sc.mono_set hV_sub) hGloc_an.meromorphicOn
    (fun z hz ↦ hnt_sc z (hV_sub hz)) hGloc_nt hn hpow_eq hw₁
  have hord_nn (w : ℂ) (hw : w ∈ uhpHalfPlane M) :
      0 ≤ meromorphicOrderAt G (sl2MobiusComplex a w) := by
    have hwU : w ∈ uhpOpen := hV_sub hw
    by_contra hneg; push Not at hneg
    have ht_comp := (tendsto_cobounded_of_meromorphicOrderAt_neg hneg).comp
      (tendsto_sl2MobiusComplex_nhdsNE a hwU)
    have hconv : Tendsto (G ∘ sl2MobiusComplex a) (𝓝[≠] w)
        (𝓝 (((ζ₀ : ℂˣ) : ℂ) * Gloc w)) :=
      ((analyticAt_const.mul (hGloc_an w hw)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' (hζ₀ w hw).symm
    obtain ⟨u, hu1, hu2⟩ :=
      ((hconv.eventually (Metric.ball_mem_nhds _ one_pos)).and
        (ht_comp.eventually (Bornology.isBounded_def.mp
          (Metric.isBounded_ball (x := ((ζ₀ : ℂˣ) : ℂ) * Gloc w) (r := 1))))).exists
    exact hu2 hu1
  have hG_pt (w : ℂ) (hw : w ∈ uhpHalfPlane M) :
      G (sl2MobiusComplex a w) = ((ζ₀ : ℂˣ) : ℂ) * Gloc w := by
    have hwU : w ∈ uhpOpen := hV_sub hw
    have hanG :=
      (hG_nf (sl2MobiusComplex_mem_uhpOpen a hwU)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
        (hord_nn w hw)
    have hcont_G : ContinuousAt (G ∘ sl2MobiusComplex a) w :=
      hanG.continuousAt.comp (analyticAt_sl2MobiusComplex a hwU).continuousAt
    exact tendsto_nhds_unique_of_eventuallyEq (hcont_G.tendsto.mono_left nhdsWithin_le_nhds)
      (((analyticAt_const.mul (hGloc_an w hw)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
      (hζ₀ w hw)
  exact ⟨M, ψ, r, ζ₀, hM1, hr_pos, fun q hq ↦ (hr_ball (Metric.mem_ball.mp hq)).1.1,
    fun q hq ↦ (hr_ball (Metric.mem_ball.mp hq)).1.2, hq_in_ball, hord_nn, hG_pt⟩

private lemma unitMultiplier_mem_parabolic {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : n ≠ 0)
    (H : (RiemannSurface.MeromorphicFunction (X1 L))ˣ)
    (hdiv : ∀ x : X1 L, ∃ k : ℤ,
      RiemannSurface.MeromorphicFunction.order x H.1 = (((n : ℤ) * k : ℤ) : WithTop ℤ))
    {G : ℂ → ℂ} (hG_nf : MeromorphicNFOn G uhpOpen)
    (hnt : ∀ z ∈ uhpOpen, meromorphicOrderAt G z ≠ ⊤)
    (hpow : ∀ z ∈ uhpOpen, G ^ n =ᶠ[𝓝[≠] z] pullbackUhp H.1) :
    unitMultiplierOfRoot hn hG_nf.meromorphicOn hnt hpow
      (fun γ hγ _ hz ↦ pullbackUhp_comp_gamma1 H.1 ⟨γ, hγ⟩ hz) ∈
      parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ) := by
  have : NeZero L := ⟨by omega⟩
  intro γ α hα; obtain ⟨a, rfl⟩ := α.exists_mem_SL2 ℤ
  have ha_fix : Matrix.SpecialLinearGroup.mapGL ℚ (a⁻¹ * γ.1 * a) • (∞ : OnePoint ℚ) =
      (∞ : OnePoint ℚ) := by
    rw [map_mul, map_mul, mul_smul, mul_smul, hα, map_inv, inv_smul_eq_iff]
  have h10 : (a⁻¹ * γ.1 * a) 1 0 = 0 := mapGL_rat_smul_infty_iff_one_zero.mp ha_fix
  let c : OnePoint ℝ := sl2zToPSL2R a • (∞ : OnePoint ℝ)
  have hc_cusp : ((Gamma1 L).map sl2zToPSL2R).IsCuspPoint c := by
    rw [(Gamma1 L).isCuspPoint_map_sl2zToPSL2R_iff_orbit_infty]
    exact ⟨⟨psl2zToPSL2R (QuotientGroup.mk a), MonoidHom.mem_range.mpr ⟨_, rfl⟩⟩,
      by change psl2zToPSL2R (QuotientGroup.mk a) • (∞ : OnePoint ℝ) = c; rw [psl2zToPSL2R_mk]⟩
  obtain ⟨Dc, hDc_cusp, hDc_sc⟩ := hc_cusp.exists_cuspDatum (σ := sl2zToPSL2R a⁻¹)
    (by dsimp only [c]; rw [map_inv, inv_smul_smul])
  obtain ⟨k, hk⟩ := hdiv (.ofCusp Dc.cuspOrbit)
  obtain ⟨M, ψ, r, ζ₀, hM1, -, -, hψ_nz, hq_ball, -, hG_pt⟩ :=
    exists_cusp_root_germ hn H a Dc hDc_sc hk hG_nf hnt hpow
  let gpsl : ↥((Gamma1 L).map sl2zToPSL2R) := ⟨sl2zToPSL2R γ.1, Subgroup.mem_map_of_mem _ γ.2⟩
  have hstab : gpsl ∈ stabilizer ((Gamma1 L).map sl2zToPSL2R) Dc.cusp := by
    rw [mem_stabilizer_iff, Subgroup.smul_def, hDc_cusp]
    dsimp only [gpsl, c]
    have hconj : sl2zToPSL2R γ.1 • (sl2zToPSL2R a • (∞ : OnePoint ℝ)) =
        sl2zToPSL2R a • (sl2zToPSL2R (a⁻¹ * γ.1 * a) • (∞ : OnePoint ℝ)) := by
      rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, ← mul_assoc, mul_inv_cancel_left]
    rw [hconj, sl2zToPSL2R_smul_infty_iff_one_zero.mpr h10]
  rw [← Dc.zpowers_generator] at hstab
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hstab
  let w₁ : ℂ := Complex.I * ((M + 1 : ℝ) : ℂ)
  have hw₁ : w₁ ∈ uhpHalfPlane M := by change M < w₁.im; simp [w₁]
  have hw₁U : w₁ ∈ uhpOpen := by change 0 < w₁.im; simp [w₁]; linarith
  let ζγ := unitMultiplierOfRoot hn hG_nf.meromorphicOn hnt hpow
    (fun δ hδ _ hz ↦ pullbackUhp_comp_gamma1 H.1 ⟨δ, hδ⟩ hz) γ
  have hspec_γ := unitMultiplierOfRoot_spec hn hG_nf.meromorphicOn hnt hpow
    (fun δ hδ _ hz ↦ pullbackUhp_comp_gamma1 H.1 ⟨δ, hδ⟩ hz) γ
  have hev_mult := (tendsto_sl2MobiusComplex_nhdsNE a hw₁U).eventually
    (hspec_γ _ (sl2MobiusComplex_mem_uhpOpen a hw₁U))
  obtain ⟨w, hw_mu, hw_M⟩ :=
    (hev_mult.and (nhdsWithin_le_nhds ((isOpen_uhpHalfPlane M).mem_nhds hw₁))).exists
  have hw_sh_M : w + ((m : ℝ) * Dc.width : ℝ) ∈ uhpHalfPlane M := by
    change M < (w + ((m : ℝ) * Dc.width : ℝ)).im; simp [show M < w.im from hw_M]
  have hwU : 0 < w.im := by have : M < w.im := hw_M; linarith
  let τ : ℍ := ⟨w, hwU⟩
  have hsc_inv : Dc.scaling⁻¹ • τ = a • τ := by rw [hDc_sc, map_inv, inv_inv, sl2zToPSL2R_smul]
  have hsm := Dc.scaling_smul_generator_zpow m (Dc.scaling⁻¹ • τ)
  rw [hm, smul_inv_smul] at hsm
  have hsm' : sl2zToPSL2R γ.1 • (Dc.scaling⁻¹ • τ) =
      Dc.scaling⁻¹ • (((m : ℝ) * Dc.width) +ᵥ τ) :=
    (inv_smul_eq_iff.mpr hsm.symm).symm
  rw [hsc_inv, sl2zToPSL2R_smul, hDc_sc, map_inv, inv_inv, sl2zToPSL2R_smul] at hsm'
  have hmob_w : sl2MobiusComplex γ.1 (sl2MobiusComplex a w) =
      sl2MobiusComplex a (w + ((m : ℝ) * Dc.width : ℝ)) := by
    rw [sl2MobiusComplex_eq_coe_smul a hwU, sl2MobiusComplex_eq_coe_smul γ.1 (a • τ).im_pos,
      show (⟨((a • τ : ℍ) : ℂ), (a • τ).im_pos⟩ : ℍ) = a • τ from rfl, hsm',
      sl2MobiusComplex_eq_coe_smul a (by simp [hwU])]
    congr 2; ext; simp only [UpperHalfPlane.coe_vadd, τ]; push_cast; ring
  have hqp : Periodic.qParam Dc.width (w + ((m : ℝ) * Dc.width : ℝ)) =
      Periodic.qParam Dc.width w := by
    rw [Periodic.qParam, Periodic.qParam, mul_add, add_div, Complex.exp_add]
    have h1 : 2 * ↑Real.pi * Complex.I * ↑((m : ℝ) * Dc.width) / (Dc.width : ℂ) =
        (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; field_simp [Dc.width_pos.ne']
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hw_mu' : G (sl2MobiusComplex γ.1 (sl2MobiusComplex a w)) =
      ((ζγ : ℂˣ) : ℂ) * G (sl2MobiusComplex a w) := hw_mu
  rw [hmob_w, hG_pt _ hw_sh_M, hqp, hG_pt _ hw_M] at hw_mu'
  have hnz : ((ζ₀ : ℂˣ) : ℂ) *
      (Periodic.qParam Dc.width w ^ k * ψ (Periodic.qParam Dc.width w)) ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) (mul_ne_zero
      (zpow_ne_zero _ (Periodic.qParam_ne_zero w)) (hψ_nz _ (hq_ball w hw_M)))
  exact Subtype.ext (Units.ext (mul_right_cancel₀ hnz (hw_mu'.symm.trans (one_mul _).symm)))

theorem exists_unit_principal_eq_nsmul {L : ℕ} (hL : 5 ≤ L) {n : ℕ}
    (c : _root_.AddSubgroup.torsionBy (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ)) :
    ∃ (D : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L)))
      (H : (RiemannSurface.MeromorphicFunction (X1 L))ˣ),
      Divisor.degree D = 0 ∧ (Place.orderSystem (isFunctionField_X1 hL)).divisorClass D = c.1.1 ∧
      Divisor.principal (isFunctionField_X1 hL) H = n • D := by
  obtain ⟨D₀, hD₀⟩ := Divisor.degreeZeroClassHom_surjective (isFunctionField_X1 hL) c.1
  have htor : (n : ℤ) • c.1 = 0 := (Submodule.mem_torsionBy_iff (n : ℤ) c.1).mp c.2
  rw [natCast_zsmul] at htor
  have hzero : Divisor.degreeZeroClassHom (isFunctionField_X1 hL) (n • D₀) = 0 := by
    rw [map_nsmul, hD₀, htor]
  obtain ⟨H, hH⟩ := (Divisor.degreeZeroClassHom_eq_zero_iff (isFunctionField_X1 hL)).mp hzero
  exact ⟨D₀.1, H, AddMonoidHom.mem_ker.mp D₀.2,
    (Divisor.coe_degreeZeroClassHom_apply _ D₀).symm.trans (congrArg Subtype.val hD₀), hH⟩

private lemma order_dvd_of_principal_eq_nsmul {L : ℕ} (hL : 5 ≤ L) {n : ℕ}
    {D : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L))}
    {H : (RiemannSurface.MeromorphicFunction (X1 L))ˣ}
    (hH : Divisor.principal (isFunctionField_X1 hL) H = n • D) (x : X1 L) :
    ∃ k : ℤ, RiemannSurface.MeromorphicFunction.order x H.1 =
      (((n : ℤ) * k : ℤ) : WithTop ℤ) := by
  refine ⟨D.coeff (placeEquivX1 hL x), ?_⟩
  rw [order_eq_ord_placeEquivX1 hL x (Units.ne_zero H)]
  have hc := congrArg (fun E : Divisor ℂ _ ↦ E.coeff (placeEquivX1 hL x)) hH
  rw [Divisor.coeff_principal] at hc
  change ((placeEquivX1 hL x).ord H.1 : WithTop ℤ) = _
  rw [hc]; simp

theorem root_hypotheses_of_unit {L : ℕ} (hL : 5 ≤ L) {n : ℕ}
    {D : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L))}
    {H : (RiemannSurface.MeromorphicFunction (X1 L))ˣ}
    (hH : Divisor.principal (isFunctionField_X1 hL) H = n • D) :
    MeromorphicOn (pullbackUhp H.1) uhpOpen ∧
      (∀ z ∈ uhpOpen, meromorphicOrderAt (pullbackUhp H.1) z ≠ ⊤) ∧
      ∀ z ∈ uhpOpen, (n : ℤ) ∣ MeromorphicOn.divisor (pullbackUhp H.1) uhpOpen z := by
  have : NeZero L := ⟨by omega⟩
  have hm := meromorphicOn_pullbackUhp H.1
  have hnt (z : ℂ) (hz : z ∈ uhpOpen) : meromorphicOrderAt (pullbackUhp H.1) z ≠ ⊤ := by
    rw [meromorphicOrderAt_pullbackUhp (by omega) H.1 hz]
    exact ((RiemannSurface.MeromorphicFunction.order _).ne_top_iff).mpr (Units.ne_zero H)
  refine ⟨hm, hnt, fun z hz ↦ ?_⟩
  obtain ⟨k, hk⟩ := order_dvd_of_principal_eq_nsmul hL hH (.ofQuotient (Quotient.mk'' ⟨z, hz⟩))
  rw [hm.divisor_apply hz, meromorphicOrderAt_pullbackUhp (by omega) H.1 hz, hk,
    WithTop.untop₀_coe]
  exact ⟨k, rfl⟩

/-- View a multiplicative parabolic-trivial homomorphism $\Gamma \to M$ as an additive homomorphism
`Additive ↥Γ →+ Additive M` in `parabolicAddHomSubgroup Γ (Additive M)`. -/
@[expose]
def homToAddParabolic {Γ : Subgroup SL(2, ℤ)} {M : Type*} [CommGroup M]
    (χ : parabolicHomSubgroup Γ M) : parabolicAddHomSubgroup Γ (Additive M) :=
  ⟨{ toFun := fun g ↦ Additive.ofMul (χ.1 (Additive.toMul g))
     map_zero' := by simp
     map_add' := fun g₁ g₂ ↦ by simp [toMul_add, map_mul, ofMul_mul] },
   fun γ α hα ↦ by simp [χ.2 γ α hα]⟩

@[simp] theorem homToAddParabolic_apply {Γ : Subgroup SL(2, ℤ)} {M : Type*} [CommGroup M]
    (χ : parabolicHomSubgroup Γ M) (g : Additive ↥Γ) :
    (homToAddParabolic χ).1 g = Additive.ofMul (χ.1 (Additive.toMul g)) := rfl

private lemma eq_algebraMap_of_principal_eq_zero {L : ℕ} (hL : 5 ≤ L)
    {U : (RiemannSurface.MeromorphicFunction (X1 L))ˣ}
    (hU : Divisor.principal (isFunctionField_X1 hL) U = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ U.1 = algebraMap ℂ (RiemannSurface.MeromorphicFunction (X1 L)) c := by
  have halg : IsAlgebraic ℂ U.1 := by
    by_contra htr
    have hdeg := Divisor.degree_poles (isFunctionField_X1 hL) U htr
    have h0 : Divisor.poles (isFunctionField_X1 hL) U = 0 := by
      ext P; change (Divisor.poles (isFunctionField_X1 hL) U).coeff P = 0
      rw [Divisor.coeff_poles]
      have hc := congrArg (fun E : Divisor ℂ _ ↦ E.coeff P) hU
      rw [Divisor.coeff_principal] at hc; simp [hc]
    rw [h0, Divisor.degree_zero] at hdeg
    have _fd : FiniteDimensional (IntermediateField.adjoin ℂ {U.1})
        (RiemannSurface.MeromorphicFunction (X1 L)) :=
      (isFunctionField_X1 hL).finiteDimensional_adjoin htr
    exact Module.finrank_pos.ne' (Int.ofNat.inj hdeg.symm)
  have hint : IsIntegral ℂ U.1 := halg.isIntegral
  have hq : (minpoly ℂ U.1).leadingCoeff = 1 := minpoly.monic hint
  have hd : (minpoly ℂ U.1).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hint)
  have hae : _root_.Polynomial.aeval U.1 (minpoly ℂ U.1) = 0 := minpoly.aeval ℂ U.1
  rw [_root_.Polynomial.eq_X_add_C_of_degree_eq_one hd, hq, _root_.Polynomial.C_1, one_mul,
    map_add, _root_.Polynomial.aeval_X, _root_.Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hae
  refine ⟨-(minpoly ℂ U.1).coeff 0, fun h0 ↦ Units.ne_zero U ?_, hae.trans (map_neg _ _).symm⟩
  rw [hae, ← map_neg, h0, map_zero]

theorem tendsto_ofComplex_nhdsNE {z : ℂ} (hz : z ∈ uhpOpen) :
    Tendsto ofComplex (𝓝[≠] z) (𝓝[≠] (⟨z, hz⟩ : ℍ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [ofComplex_apply_of_im_pos hz] using
      (mdifferentiableAt_ofComplex hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz), self_mem_nhdsWithin]
      with w hw hne heq
    exact hne (by simpa [ofComplex_apply_of_im_pos hw] using congrArg UpperHalfPlane.coe heq)

private lemma tendsto_ofQuotient_comp_ofComplex_nhdsNE {L : ℕ} {z : ℂ}
    (hz : z ∈ uhpOpen) :
    Tendsto ((CompactifiedQuotient.ofQuotient (Γ := (Gamma1 L).map sl2zToPSL2R) ∘
      Quotient.mk _) ∘ ofComplex) (𝓝[≠] z)
      (𝓝[≠] (.ofQuotient (Quotient.mk _ (⟨z, hz⟩ : ℍ)) : X1 L)) := by
  let τ : ℍ := ⟨z, hz⟩
  let ΓP := (Gamma1 L).map sl2zToPSL2R
  obtain ⟨U, hU, -, -, -, hUx, -⟩ :=
    TauCeti.RiemannSurface.exists_nhds_localMultiplicity_fiber_sum
      (.of_forall (mdifferentiable_quotientMk ΓP)) (ΓP.not_eventuallyConst_quotientMk τ) univ_mem
  refine (tendsto_nhdsWithin_iff.mpr
    ⟨(CompactifiedQuotient.continuous_ofQuotient.comp
      continuous_quotient_mk').continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩).comp
      (tendsto_ofComplex_nhdsNE hz)
  filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with w hwU hwne hπeq
  have hmem : w ∈ Quotient.mk _ ⁻¹' {Quotient.mk (orbitRel ΓP ℍ) τ} ∩ U :=
    ⟨CompactifiedQuotient.ofQuotient_injective hπeq, hwU⟩
  rw [hUx, mem_singleton_iff] at hmem; exact hwne hmem

private lemma pullbackUhp_mul_eventuallyEq {L : ℕ}
    (H₁ H₂ : RiemannSurface.MeromorphicFunction (X1 L)) {z : ℂ} (hz : z ∈ uhpOpen) :
    pullbackUhp (H₁ * H₂) =ᶠ[𝓝[≠] z] pullbackUhp H₁ * pullbackUhp H₂ :=
  (RiemannSurface.MeromorphicFunction.finitePart_mul_eventuallyEq H₁ H₂ _).comp_tendsto
    (tendsto_ofQuotient_comp_ofComplex_nhdsNE hz)

private lemma pullbackUhp_pow_eventuallyEq {L : ℕ}
    (H : RiemannSurface.MeromorphicFunction (X1 L)) (n : ℕ) {z : ℂ} (hz : z ∈ uhpOpen) :
    pullbackUhp (H ^ n) =ᶠ[𝓝[≠] z] pullbackUhp H ^ n := by
  induction n with
  | zero =>
    filter_upwards [nhdsWithin_le_nhds ((isOpen_uhpHalfPlane 0).mem_nhds hz)] with w _
    simp [pullbackUhp]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (pullbackUhp_mul_eventuallyEq (H ^ m) H hz).trans (ih.mul .rfl)

/-- Parabolic-trivial $\mu_n(\mathbb{C})$-multiplier character on $\Gamma_1(L)$ associated to a
unit $H \in \mathcal{M}(X_1(L))^\times$ with $\mathrm{div}(H) = n D$. -/
def kummerMultiplierOfUnit {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n)
    {D : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L))}
    {H : (RiemannSurface.MeromorphicFunction (X1 L))ˣ}
    (hH : Divisor.principal (isFunctionField_X1 hL) H = n • D) :
    parabolicHomSubgroup (Gamma1 L) (rootsOfUnity n ℂ) :=
  let hrh := root_hypotheses_of_unit hL hH
  let ex := exists_meromorphicNFOn_uhp_pow_eq hrh.1 hrh.2.1 (by omega) hrh.2.2
  ⟨unitMultiplierOfRoot (by omega) ex.choose_spec.1.meromorphicOn ex.choose_spec.2.1
    ex.choose_spec.2.2 (fun γ hγ _ hz ↦ pullbackUhp_comp_gamma1 H.1 ⟨γ, hγ⟩ hz),
   unitMultiplier_mem_parabolic hL (by omega) H (order_dvd_of_principal_eq_nsmul hL hH)
    ex.choose_spec.1 ex.choose_spec.2.1 ex.choose_spec.2.2⟩

theorem kummerMultiplierOfUnit_wellDefined {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n)
    {D₁ D₂ : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L))}
    {H₁ H₂ : (RiemannSurface.MeromorphicFunction (X1 L))ˣ}
    (hH₁ : Divisor.principal (isFunctionField_X1 hL) H₁ = n • D₁)
    (hH₂ : Divisor.principal (isFunctionField_X1 hL) H₂ = n • D₂)
    (hclass : (Place.orderSystem (isFunctionField_X1 hL)).divisorClass D₁ =
      (Place.orderSystem (isFunctionField_X1 hL)).divisorClass D₂) :
    kummerMultiplierOfUnit hL hn hH₁ = kummerMultiplierOfUnit hL hn hH₂ := by
  have : NeZero L := ⟨by omega⟩
  have hsub : (Place.orderSystem (isFunctionField_X1 hL)).divisorClass (D₁ - D₂) = 0 := by
    rw [map_sub, hclass, sub_self]
  obtain ⟨H₀, hH₀⟩ := (Divisor.divisorClass_eq_zero_iff (isFunctionField_X1 hL)).mp hsub
  have hU0 : Divisor.principal (isFunctionField_X1 hL) (H₁ * (H₂ * H₀ ^ n)⁻¹) = 0 := by
    rw [Divisor.principal_mul, Divisor.principal_inv, Divisor.principal_mul,
      ← zpow_natCast H₀ n, Divisor.principal_zpow, natCast_zsmul, hH₁, hH₂, hH₀, smul_sub]
    abel
  obtain ⟨c, hc, hc_eq⟩ := eq_algebraMap_of_principal_eq_zero hL hU0
  have hH₁_eq : H₁.1 = algebraMap ℂ _ c * (H₂.1 * H₀.1 ^ n) := by
    have hmul := congrArg (· * (H₂ * H₀ ^ n).1) hc_eq
    simpa [Units.val_mul, mul_assoc] using hmul
  let hrh₁ := root_hypotheses_of_unit hL hH₁
  let ex₁ := exists_meromorphicNFOn_uhp_pow_eq hrh₁.1 hrh₁.2.1 (by omega) hrh₁.2.2
  let hrh₂ := root_hypotheses_of_unit hL hH₂
  let ex₂ := exists_meromorphicNFOn_uhp_pow_eq hrh₂.1 hrh₂.2.1 (by omega) hrh₂.2.2
  let G₂' := ex₂.choose * pullbackUhp H₀.1
  have hH₀_m := meromorphicOn_pullbackUhp H₀.1
  have hH₀_nt (z : ℂ) (hz : z ∈ uhpOpen) : meromorphicOrderAt (pullbackUhp H₀.1) z ≠ ⊤ := by
    rw [meromorphicOrderAt_pullbackUhp (by omega) H₀.1 hz]
    exact ((RiemannSurface.MeromorphicFunction.order _).ne_top_iff).mpr (Units.ne_zero H₀)
  have hG₂'_m : MeromorphicOn G₂' uhpOpen := ex₂.choose_spec.1.meromorphicOn.mul hH₀_m
  have hG₂'_nt (z : ℂ) (hz : z ∈ uhpOpen) : meromorphicOrderAt G₂' z ≠ ⊤ := by
    rw [meromorphicOrderAt_mul (ex₂.choose_spec.1.meromorphicOn z hz) (hH₀_m z hz)]
    exact WithTop.add_ne_top.mpr ⟨ex₂.choose_spec.2.1 z hz, hH₀_nt z hz⟩
  have hpow₂' (z : ℂ) (hz : z ∈ uhpOpen) : G₂' ^ n =ᶠ[𝓝[≠] z] pullbackUhp (H₂.1 * H₀.1 ^ n) := by
    have hmul_pow : G₂' ^ n = ex₂.choose ^ n * pullbackUhp H₀.1 ^ n := by
      ext w; simp [G₂', mul_pow]
    rw [hmul_pow]
    exact (ex₂.choose_spec.2.2 z hz |>.mul .rfl).trans
      (((.rfl : pullbackUhp H₂.1 =ᶠ[𝓝[≠] z] _).mul
        (pullbackUhp_pow_eventuallyEq H₀.1 n hz).symm).trans
          (pullbackUhp_mul_eventuallyEq H₂.1 (H₀.1 ^ n) hz).symm)
  have h1 := unitMultiplierOfRoot_indep (L := L) (by omega) ex₁.choose_spec.1.meromorphicOn
    ex₁.choose_spec.2.1 ex₁.choose_spec.2.2
    (fun γ hγ _ hz ↦ pullbackUhp_comp_gamma1 H₁.1 ⟨γ, hγ⟩ hz)
    hG₂'_m hG₂'_nt hpow₂'
    (fun γ hγ _ hz ↦ pullbackUhp_comp_gamma1 (H₂.1 * H₀.1 ^ n) ⟨γ, hγ⟩ hz) hc fun z hz ↦ by
      rw [hH₁_eq]
      refine (pullbackUhp_mul_eventuallyEq (algebraMap ℂ _ c) (H₂.1 * H₀.1 ^ n) hz).trans ?_
      filter_upwards [nhdsWithin_le_nhds ((isOpen_uhpHalfPlane 0).mem_nhds hz)] with w _
      simp [pullbackUhp]
  apply Subtype.ext; rw [kummerMultiplierOfUnit, kummerMultiplierOfUnit]; dsimp only
  rw [h1]; refine MonoidHom.ext fun γ ↦ ?_
  refine unitMultiplierOfRoot_eq_of_eventuallyEq (by omega) hG₂'_m hG₂'_nt hpow₂'
    (fun δ hδ _ hz ↦ pullbackUhp_comp_gamma1 (H₂.1 * H₀.1 ^ n) ⟨δ, hδ⟩ hz) γ fun z hz ↦ ?_
  have hspec₂ := unitMultiplierOfRoot_spec (by omega) ex₂.choose_spec.1.meromorphicOn
    ex₂.choose_spec.2.1 ex₂.choose_spec.2.2
    (fun δ hδ _ hz ↦ pullbackUhp_comp_gamma1 H₂.1 ⟨δ, hδ⟩ hz) γ z hz
  filter_upwards [hspec₂, pullbackUhp_comp_gamma1 H₀.1 γ hz] with w hw2 hw0
  simp only [G₂', Function.comp_apply, Pi.mul_apply] at hw2 hw0 ⊢
  rw [hw2, hw0, mul_assoc]

theorem kummerMultiplierOfUnit_eq_of_root {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n)
    {D : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L))}
    {H : (RiemannSurface.MeromorphicFunction (X1 L))ˣ}
    (hH : Divisor.principal (isFunctionField_X1 hL) H = n • D)
    {G : ℂ → ℂ} (hG : MeromorphicOn G uhpOpen)
    (hnt : ∀ z ∈ uhpOpen, meromorphicOrderAt G z ≠ ⊤)
    (hpow : ∀ z ∈ uhpOpen, G ^ n =ᶠ[𝓝[≠] z] pullbackUhp H.1) :
    (kummerMultiplierOfUnit hL hn hH).1 =
      unitMultiplierOfRoot (by omega) hG hnt hpow
        (fun γ hγ _ hz ↦ pullbackUhp_comp_gamma1 H.1 ⟨γ, hγ⟩ hz) := by
  have : NeZero L := ⟨by omega⟩
  rw [kummerMultiplierOfUnit]; dsimp only
  exact unitMultiplierOfRoot_indep (by omega) _ _ _ _ hG hnt hpow _ one_ne_zero fun _ _ ↦
    Filter.Eventually.of_forall fun _ ↦ (one_mul _).symm

/-- Forward analytic Kummer homomorphism from $\mathrm{Pic}^0(\mathcal{M}(X_1(L)))[n]$ to
parabolic-trivial homomorphisms $\Gamma_1(L) \to \mu_n(\mathbb{C})$. -/
private lemma kummerMultiplierOfUnit_mul {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n)
    {D₁ D₂ : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L))}
    {H₁ H₂ : (RiemannSurface.MeromorphicFunction (X1 L))ˣ}
    (hH₁ : Divisor.principal (isFunctionField_X1 hL) H₁ = n • D₁)
    (hH₂ : Divisor.principal (isFunctionField_X1 hL) H₂ = n • D₂)
    (hH₁₂ : Divisor.principal (isFunctionField_X1 hL) (H₁ * H₂) = n • (D₁ + D₂)) :
    homToAddParabolic (kummerMultiplierOfUnit hL hn hH₁₂) =
      homToAddParabolic (kummerMultiplierOfUnit hL hn hH₁) +
      homToAddParabolic (kummerMultiplierOfUnit hL hn hH₂) := by
  have : NeZero L := ⟨by omega⟩
  let hrh₁ := root_hypotheses_of_unit hL hH₁
  let ex₁ := exists_meromorphicNFOn_uhp_pow_eq hrh₁.1 hrh₁.2.1 (by omega) hrh₁.2.2
  let hrh₂ := root_hypotheses_of_unit hL hH₂
  let ex₂ := exists_meromorphicNFOn_uhp_pow_eq hrh₂.1 hrh₂.2.1 (by omega) hrh₂.2.2
  let G₁₂ := ex₁.choose * ex₂.choose
  have hG₁₂_m : MeromorphicOn G₁₂ uhpOpen :=
    ex₁.choose_spec.1.meromorphicOn.mul ex₂.choose_spec.1.meromorphicOn
  have hG₁₂_nt (z : ℂ) (hz : z ∈ uhpOpen) : meromorphicOrderAt G₁₂ z ≠ ⊤ := by
    rw [meromorphicOrderAt_mul (ex₁.choose_spec.1.meromorphicOn z hz)
      (ex₂.choose_spec.1.meromorphicOn z hz)]
    exact WithTop.add_ne_top.mpr ⟨ex₁.choose_spec.2.1 z hz, ex₂.choose_spec.2.1 z hz⟩
  have hG₁₂_pow (z : ℂ) (hz : z ∈ uhpOpen) :
      G₁₂ ^ n =ᶠ[𝓝[≠] z] pullbackUhp (H₁ * H₂).1 := by
    have hp : G₁₂ ^ n = ex₁.choose ^ n * ex₂.choose ^ n := by ext w; simp [G₁₂, mul_pow]
    rw [hp]
    exact (ex₁.choose_spec.2.2 z hz |>.mul (ex₂.choose_spec.2.2 z hz)).trans
      (pullbackUhp_mul_eventuallyEq H₁.1 H₂.1 hz).symm
  have hk₁₂ := kummerMultiplierOfUnit_eq_of_root hL hn hH₁₂ hG₁₂_m hG₁₂_nt hG₁₂_pow
  have hk₁ := kummerMultiplierOfUnit_eq_of_root hL hn hH₁ ex₁.choose_spec.1.meromorphicOn
    ex₁.choose_spec.2.1 ex₁.choose_spec.2.2
  have hk₂ := kummerMultiplierOfUnit_eq_of_root hL hn hH₂ ex₂.choose_spec.1.meromorphicOn
    ex₂.choose_spec.2.1 ex₂.choose_spec.2.2
  refine Subtype.ext (AddMonoidHom.ext fun g ↦ ?_)
  let γ := Additive.toMul g
  rw [AddSubgroup.coe_add, AddMonoidHom.add_apply, homToAddParabolic_apply,
    homToAddParabolic_apply, homToAddParabolic_apply, hk₁₂, hk₁, hk₂, ← ofMul_mul]
  refine congrArg Additive.ofMul ?_
  refine unitMultiplierOfRoot_eq_of_eventuallyEq (by omega) hG₁₂_m hG₁₂_nt hG₁₂_pow
    (fun δ hδ _ hw ↦ pullbackUhp_comp_gamma1 (H₁ * H₂).1 ⟨δ, hδ⟩ hw) γ fun z hz ↦ ?_
  have hspec₁ := unitMultiplierOfRoot_spec (by omega) ex₁.choose_spec.1.meromorphicOn
    ex₁.choose_spec.2.1 ex₁.choose_spec.2.2
    (fun δ hδ _ hw ↦ pullbackUhp_comp_gamma1 H₁.1 ⟨δ, hδ⟩ hw) γ z hz
  have hspec₂ := unitMultiplierOfRoot_spec (by omega) ex₂.choose_spec.1.meromorphicOn
    ex₂.choose_spec.2.1 ex₂.choose_spec.2.2
    (fun δ hδ _ hw ↦ pullbackUhp_comp_gamma1 H₂.1 ⟨δ, hδ⟩ hw) γ z hz
  filter_upwards [hspec₁, hspec₂] with w hw1 hw2
  simp only [G₁₂, Function.comp_apply, Pi.mul_apply, Subgroup.coe_mul, Units.val_mul] at hw1 hw2 ⊢
  rw [hw1, hw2]; ring

private def kummerMultiplierX1Fun {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n)
    (c : _root_.AddSubgroup.torsionBy (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ)) :
    parabolicAddHomSubgroup (Gamma1 L) (Additive (rootsOfUnity n ℂ)) :=
  homToAddParabolic
    (kummerMultiplierOfUnit hL hn
      (exists_unit_principal_eq_nsmul hL (n := n) c).choose_spec.choose_spec.2.2)

private lemma kummerMultiplierX1Fun_eq_of_unit {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n)
    (c : _root_.AddSubgroup.torsionBy (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ))
    {D : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L))}
    {H : (RiemannSurface.MeromorphicFunction (X1 L))ˣ}
    (hcls : (Place.orderSystem (isFunctionField_X1 hL)).divisorClass D = c.1.1)
    (hH : Divisor.principal (isFunctionField_X1 hL) H = n • D) :
    kummerMultiplierX1Fun hL hn c = homToAddParabolic (kummerMultiplierOfUnit hL hn hH) := by
  unfold kummerMultiplierX1Fun
  rw [kummerMultiplierOfUnit_wellDefined hL hn _ hH
    ((exists_unit_principal_eq_nsmul hL (n := n) c).choose_spec.choose_spec.2.1.trans hcls.symm)]

private lemma kummerMultiplierX1Fun_zero {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    kummerMultiplierX1Fun hL hn 0 = 0 := by
  have h0 : Divisor.principal (isFunctionField_X1 hL) 1 = n • (0 : Divisor ℂ _) := by simp
  rw [kummerMultiplierX1Fun_eq_of_unit hL hn 0 (D := 0) (H := 1) (by simp) h0]
  have : NeZero L := ⟨by omega⟩
  have h1_m : MeromorphicOn (fun _ : ℂ ↦ (1 : ℂ)) uhpOpen :=
    AnalyticOnNhd.meromorphicOn fun _ _ ↦ analyticAt_const
  have h1_nt (z : ℂ) (_ : z ∈ uhpOpen) : meromorphicOrderAt (fun _ : ℂ ↦ (1 : ℂ)) z ≠ ⊤ := by
    rw [analyticAt_const.meromorphicOrderAt_eq,
      analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero]; exact WithTop.coe_ne_top
  have h1_pow (z : ℂ) (hz : z ∈ uhpOpen) : (fun _ : ℂ ↦ (1 : ℂ)) ^ n =ᶠ[𝓝[≠] z]
      pullbackUhp (1 : (RiemannSurface.MeromorphicFunction (X1 L))ˣ).1 := by
    filter_upwards [nhdsWithin_le_nhds ((isOpen_uhpHalfPlane 0).mem_nhds hz)] with w _
    simp [pullbackUhp]
  have hkeq := kummerMultiplierOfUnit_eq_of_root hL hn h0 h1_m h1_nt h1_pow
  refine Subtype.ext (AddMonoidHom.ext fun g ↦ ?_)
  rw [homToAddParabolic_apply, hkeq]
  have htriv : unitMultiplierOfRoot (by omega) h1_m h1_nt h1_pow
      (fun δ hδ _ hz ↦ pullbackUhp_comp_gamma1
        (1 : (RiemannSurface.MeromorphicFunction (X1 L))ˣ).1 ⟨δ, hδ⟩ hz)
      (Additive.toMul g) = 1 :=
    unitMultiplierOfRoot_eq_of_eventuallyEq (by omega) h1_m h1_nt h1_pow _ _ fun _ _ ↦ by
      filter_upwards with _
      simp only [Function.comp_apply, OneMemClass.coe_one, Units.val_one, one_mul]
  simp [htriv]

private lemma kummerMultiplierX1Fun_add {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n)
    (c₁ c₂ : _root_.AddSubgroup.torsionBy (Divisor.degreeClass (isFunctionField_X1 hL)).ker
      (n : ℤ)) :
    kummerMultiplierX1Fun hL hn (c₁ + c₂) =
      kummerMultiplierX1Fun hL hn c₁ + kummerMultiplierX1Fun hL hn c₂ :=
  (exists_unit_principal_eq_nsmul hL (n := n) c₁).elim fun D₁ hD₁ ↦
    hD₁.elim fun H₁ ⟨_, hcls₁, hH₁⟩ ↦
      (exists_unit_principal_eq_nsmul hL (n := n) c₂).elim fun D₂ hD₂ ↦
        hD₂.elim fun H₂ ⟨_, hcls₂, hH₂⟩ ↦ by
          have hH₁₂ : Divisor.principal (isFunctionField_X1 hL) (H₁ * H₂) = n • (D₁ + D₂) :=
            (Divisor.principal_mul (isFunctionField_X1 hL) H₁ H₂).trans
              ((congrArg₂ (· + ·) hH₁ hH₂).trans (smul_add n D₁ D₂).symm)
          have hcls₁₂ : (Place.orderSystem (isFunctionField_X1 hL)).divisorClass (D₁ + D₂) =
              (c₁ + c₂).1.1 :=
            (AddMonoidHom.map_add (Place.orderSystem (isFunctionField_X1 hL)).divisorClass
              D₁ D₂).trans (congrArg₂ (· + ·) hcls₁ hcls₂)
          exact (kummerMultiplierX1Fun_eq_of_unit hL hn (c₁ + c₂) hcls₁₂ hH₁₂).trans
            ((kummerMultiplierOfUnit_mul hL hn hH₁ hH₂ hH₁₂).trans
              (congrArg₂ (· + ·) (kummerMultiplierX1Fun_eq_of_unit hL hn c₁ hcls₁ hH₁).symm
                (kummerMultiplierX1Fun_eq_of_unit hL hn c₂ hcls₂ hH₂).symm))

/-- The canonical analytic Kummer homomorphism from the $n$-torsion Picard group
$\mathrm{Pic}^0(\mathcal{M}(X_1(L)))[n]$ to parabolic-trivial homomorphisms
$\Gamma_1(L) \to \mu_n(\mathbb{C})$. -/
def kummerMultiplierX1 {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    _root_.AddSubgroup.torsionBy (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ) →+
      parabolicAddHomSubgroup (Gamma1 L) (Additive (rootsOfUnity n ℂ)) where
  toFun := kummerMultiplierX1Fun hL hn
  map_zero' := kummerMultiplierX1Fun_zero hL hn
  map_add' := kummerMultiplierX1Fun_add hL hn

theorem kummerMultiplierX1_apply_eq_of_unit {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n)
    (c : _root_.AddSubgroup.torsionBy (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ))
    {D : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L))}
    {H : (RiemannSurface.MeromorphicFunction (X1 L))ˣ}
    (hcls : (Place.orderSystem (isFunctionField_X1 hL)).divisorClass D = c.1.1)
    (hH : Divisor.principal (isFunctionField_X1 hL) H = n • D) :
    kummerMultiplierX1 hL hn c = homToAddParabolic (kummerMultiplierOfUnit hL hn hH) :=
  kummerMultiplierX1Fun_eq_of_unit hL hn c hcls hH

private lemma exists_principal_of_unitMultiplier_eq_one {L : ℕ} (hL : 5 ≤ L) {n : ℕ}
    (hn : 1 ≤ n) {D : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L))}
    {H : (RiemannSurface.MeromorphicFunction (X1 L))ˣ}
    (hH : Divisor.principal (isFunctionField_X1 hL) H = n • D)
    {G : ℂ → ℂ} (hG_nf : MeromorphicNFOn G uhpOpen)
    (hG_nt : ∀ z ∈ uhpOpen, meromorphicOrderAt G z ≠ ⊤)
    (hG_pow : ∀ z ∈ uhpOpen, G ^ n =ᶠ[𝓝[≠] z] pullbackUhp H.1)
    (hmult_one : ∀ γ : ↥(Gamma1 L),
      unitMultiplierOfRoot (by omega) hG_nf.meromorphicOn hG_nt hG_pow
        (fun δ hδ _ hz ↦ pullbackUhp_comp_gamma1 H.1 ⟨δ, hδ⟩ hz) γ = 1) :
    ∃ H₀ : (RiemannSurface.MeromorphicFunction (X1 L))ˣ,
      Divisor.principal (isFunctionField_X1 hL) H₀ = D := by
  have : NeZero L := ⟨by omega⟩
  have hG_inv (γ : ↥(Gamma1 L)) (z : ℍ) : G ((γ.1 • z : ℍ) : ℂ) = G (z : ℂ) := by
    have hz : (z : ℂ) ∈ uhpOpen := z.im_pos
    have hγz : ((γ.1 • z : ℍ) : ℂ) ∈ uhpOpen := (γ.1 • z).im_pos
    have hspec := unitMultiplierOfRoot_spec (by omega) hG_nf.meromorphicOn hG_nt hG_pow
      (fun δ hδ _ hw ↦ pullbackUhp_comp_gamma1 H.1 ⟨δ, hδ⟩ hw) γ (z : ℂ) hz
    rw [hmult_one γ] at hspec
    have hev : G ∘ sl2MobiusComplex γ.1 =ᶠ[𝓝[≠] (z : ℂ)] G := by simpa using hspec
    have hord_eq : meromorphicOrderAt G ((γ.1 • z : ℍ) : ℂ) = meromorphicOrderAt G (z : ℂ) := by
      have hp1 := meromorphicOrderAt_congr (hG_pow _ hγz)
      have hp2 := meromorphicOrderAt_congr (hG_pow _ hz)
      rw [meromorphicOrderAt_pow (hG_nf.meromorphicOn _ hγz),
        meromorphicOrderAt_pullbackUhp (by omega) H.1 hγz] at hp1
      rw [meromorphicOrderAt_pow (hG_nf.meromorphicOn _ hz),
        meromorphicOrderAt_pullbackUhp (by omega) H.1 hz] at hp2
      have hquot : (.ofQuotient (Quotient.mk'' (γ.1 • z)) : X1 L) =
          .ofQuotient (Quotient.mk'' z) := by
        congr 1; apply Quotient.sound'; rw [MulAction.orbitRel_apply]
        exact ⟨⟨sl2zToPSL2R γ.1, Subgroup.mem_map_of_mem _ γ.2⟩, sl2zToPSL2R_smul γ.1 z⟩
      rw [hquot, ← hp2] at hp1
      obtain ⟨a₁, ha₁⟩ := WithTop.ne_top_iff_exists.mp (hG_nt _ hγz)
      obtain ⟨a₂, ha₂⟩ := WithTop.ne_top_iff_exists.mp (hG_nt _ hz)
      rw [← ha₁, ← ha₂, ← WithTop.coe_natCast, ← WithTop.coe_mul,
        ← WithTop.coe_mul, WithTop.coe_inj] at hp1
      rw [← ha₁, ← ha₂, mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) hp1]
    by_cases hnonneg : 0 ≤ meromorphicOrderAt G (z : ℂ)
    · have han1 := (hG_nf hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp hnonneg
      have han2 := (hG_nf hγz).meromorphicOrderAt_nonneg_iff_analyticAt.mp (hord_eq ▸ hnonneg)
      have hcont_lhs : ContinuousAt (G ∘ sl2MobiusComplex γ.1) (z : ℂ) := by
        refine ContinuousAt.comp ?_ (analyticAt_sl2MobiusComplex γ.1 hz).continuousAt
        rw [sl2MobiusComplex_eq_coe_smul γ.1 z.im_pos]
        exact han2.continuousAt
      simpa [Function.comp_apply, sl2MobiusComplex_eq_coe_smul γ.1 z.im_pos] using
        tendsto_nhds_unique_of_eventuallyEq (hcont_lhs.tendsto.mono_left nhdsWithin_le_nhds)
          (han1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
    · push Not at hnonneg
      rw [meromorphicNFAt_apply_eq_zero_of_neg (hG_nf hz) hnonneg,
        meromorphicNFAt_apply_eq_zero_of_neg (hG_nf hγz) (hord_eq ▸ hnonneg)]
  let ΓG := (Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have hG_inv_GL (g : GL (Fin 2) ℝ) (hg : g ∈ ΓG) (z : ℍ) : G ((g • z : ℍ) : ℂ) = G (z : ℂ) := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg; exact hG_inv ⟨γ, hγ⟩ z
  have hG_mero_H (z : ℍ) : TauCeti.RiemannSurface.MeromorphicAt (fun w : ℍ ↦ G (w : ℂ)) z := by
    rw [TauCeti.UpperHalfPlane.meromorphicAt_iff_meromorphicAt_comp_ofComplex]
    refine (hG_nf.meromorphicOn (z : ℂ) z.im_pos).congr ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with w hw
    simp [Function.comp_apply, ofComplex_apply_of_im_pos hw]
  have hG_growth (C : ΓG.detOnePSLImage.CuspOrbit) :
      ∃ (Dc' : ΓG.detOnePSLImage.CuspDatum) (K : ℤ), Dc'.cuspOrbit = C ∧
        (∀ᶠ z in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℍ ↦ G (w : ℂ))
          (Dc'.scaling⁻¹ • z)) ∧
        (fun z : ℍ ↦ G ((Dc'.scaling⁻¹ • z : ℍ) : ℂ)) =O[atImInfty]
          fun z ↦ Real.exp (2 * Real.pi * K * z.im / Dc'.width) := by
    have eeq : ((Gamma1 L).map sl2zToPSL2R) = ΓG.detOnePSLImage :=
      (Subgroup.detOnePSLImage_map_mapGL (Gamma1 L)).symm
    obtain ⟨cp, rfl⟩ := Subgroup.cuspOrbitMk_surjective C
    have hc1 : ((Gamma1 L).map sl2zToPSL2R).IsCuspPoint (cp : OnePoint ℝ) := by
      rw [eeq]; exact Subgroup.mem_cuspPoints.mp cp.2
    obtain ⟨p, hp⟩ := mem_orbit_iff.mp
      (((Gamma1 L).isCuspPoint_map_sl2zToPSL2R_iff_orbit_infty (cp : OnePoint ℝ)).mp hc1)
    obtain ⟨q, hq⟩ := p.2
    induction q using QuotientGroup.induction_on with
    | H a =>
      have hsc : sl2zToPSL2R a⁻¹ • (cp : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
        rw [map_inv, inv_smul_eq_iff, ← psl2zToPSL2R_mk, hq]; exact hp.symm
      obtain ⟨Dc, _, hDc_sc⟩ := hc1.exists_cuspDatum hsc
      obtain ⟨k, hk⟩ := order_dvd_of_principal_eq_nsmul hL hH (.ofCusp Dc.cuspOrbit)
      obtain ⟨M, ψ, r, ζ₀, _, hr_pos, hψ_an, _, _, hord_nn, hG_pt⟩ :=
        exists_cusp_root_germ (by omega) H a Dc hDc_sc hk hG_nf hG_nt hG_pow
      obtain ⟨Dc', hDc'_c, hDc'_sc⟩ := (Subgroup.mem_cuspPoints.mp cp.2).exists_cuspDatum hsc
      have hDO : Dc'.cuspOrbit = ΓG.detOnePSLImage.cuspOrbitMk cp := Subtype.ext (by simp [hDc'_c])
      have hw_eq : Dc'.width = Dc.width := by
        obtain ⟨_, _, hw1⟩ := TauCeti.Subgroup.CuspDatum.exists_width_eq_nat_mul
          (Subgroup.detOnePSLImage_map_mapGL (Gamma1 L)).le Dc' Dc (hDc'_sc.trans hDc_sc.symm)
        obtain ⟨_, _, hw2⟩ := TauCeti.Subgroup.CuspDatum.exists_width_eq_nat_mul
          (Subgroup.detOnePSLImage_map_mapGL (Gamma1 L)).symm.le Dc Dc' (hDc_sc.trans hDc'_sc.symm)
        exact le_antisymm
          (TauCeti.Subgroup.CuspDatum.width_le_of_width_eq_nat_mul Dc Dc' hw2 le_rfl)
          (TauCeti.Subgroup.CuspDatum.width_le_of_width_eq_nat_mul Dc' Dc hw1 le_rfl)
      refine ⟨Dc', -k, hDO, ?_, ?_⟩
      · rw [UpperHalfPlane.atImInfty, Filter.eventually_comap]
        refine Filter.eventually_atTop.mpr ⟨M + 1, fun y hy z hzy ↦ ?_⟩
        have hzM : (z : ℂ) ∈ uhpHalfPlane M := by change M < z.im; linarith
        have hsc_z : Dc'.scaling⁻¹ • z = a • z := by
          rw [hDc'_sc, map_inv, inv_inv, sl2zToPSL2R_smul]
        rw [hsc_z]
        have ho := hord_nn (z : ℂ) hzM
        rw [sl2MobiusComplex_eq_coe_smul a z.im_pos] at ho
        refine UpperHalfPlane.mdifferentiableAt_iff.mpr ?_
        exact (((hG_nf (a • z).im_pos).meromorphicOrderAt_nonneg_iff_analyticAt.mp
          ho).differentiableAt).congr_of_eventuallyEq (by
            filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds (a • z).im_pos] with w hw
            simp [Function.comp_apply, ofComplex_apply_of_im_pos hw])
      · obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp
          ((hψ_an 0 (Metric.mem_ball_self hr_pos)).continuousAt.norm.eventually
            (gt_mem_nhds (lt_add_one ‖ψ 0‖)))
        rw [Asymptotics.isBigO_iff]; refine ⟨‖ψ 0‖ + 1, ?_⟩
        filter_upwards [(TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty Dc.width_pos).eventually
            (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (lt_min hδ hr_pos))),
          (UpperHalfPlane.atImInfty_mem {z : ℍ | M + 1 ≤ z.im}).mpr ⟨M + 1, fun _ h ↦ h⟩]
          with z hzr' hzM'
        have hzM : (z : ℂ) ∈ uhpHalfPlane M := by change M < z.im; linarith
        have hsc_z : Dc'.scaling⁻¹ • z = a • z := by
          rw [hDc'_sc, map_inv, inv_inv, sl2zToPSL2R_smul]
        rw [hsc_z, ← sl2MobiusComplex_eq_coe_smul a z.im_pos, hG_pt (z : ℂ) hzM]
        have hζ_norm : ‖((ζ₀ : ℂˣ) : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := n)
          (by simpa using congrArg (fun u : ℂˣ ↦ (u : ℂ)) ((mem_rootsOfUnity n _).mp ζ₀.2))
          (by omega)
        have hq_norm : ‖Periodic.qParam Dc.width (z : ℂ) ^ k‖ =
            Real.exp (2 * Real.pi * ((-k : ℤ) : ℝ) * z.im / Dc'.width) := by
          rw [norm_zpow, Periodic.norm_qParam, hw_eq, ← Real.rpow_intCast, ← Real.exp_mul]
          congr 1; simp only [UpperHalfPlane.coe_im]; push_cast; ring
        rw [norm_mul, norm_mul, hζ_norm, one_mul, hq_norm, Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_comm (‖ψ 0‖ + 1)]
        exact mul_le_mul_of_nonneg_left
          (le_of_lt (hδb (lt_of_lt_of_le (Metric.mem_ball.mp hzr') (min_le_left _ _))))
          (Real.exp_pos _).le
  obtain ⟨G_desc, hG_ev, _⟩ := Subgroup.exists_meromorphicFunction_of_modular_quotient
    hG_inv_GL hG_mero_H hG_growth
  let H₀_fn : RiemannSurface.MeromorphicFunction (X1 L) :=
    Subgroup.compactifiedQuotientComap (Subgroup.detOnePSLImage_map_mapGL (Gamma1 L)).symm.le G_desc
  have hc_inf : ((Gamma1 L).map sl2zToPSL2R).IsCuspPoint (∞ : OnePoint ℝ) := by
    rw [(Gamma1 L).isCuspPoint_map_sl2zToPSL2R_iff_orbit_infty]; exact ⟨1, by simp⟩
  obtain ⟨Dinf, _, hDinf_sc⟩ := hc_inf.exists_cuspDatum (σ := 1) (by simp)
  have hH₀_pow : H₀_fn ^ n = H.1 := by
    apply laurentQExpansion_injective Dinf
    rw [map_pow, ← map_pow (laurentQExpansion Dinf), laurentQExpansion_apply,
      laurentQExpansion_apply]
    refine TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_eventuallyEq Dinf.width_pos ?_
    obtain ⟨k_inf, hk_inf⟩ := order_dvd_of_principal_eq_nsmul hL hH (.ofCusp Dinf.cuspOrbit)
    obtain ⟨M_inf, _, _, _, _, _, _, _, _, hord_nn, _⟩ := exists_cusp_root_germ (by omega) H 1 Dinf
      (by simp [hDinf_sc]) hk_inf hG_nf hG_nt hG_pow
    filter_upwards [(UpperHalfPlane.atImInfty_mem {z : ℍ | M_inf + 1 ≤ z.im}).mpr
        ⟨M_inf + 1, fun _ h ↦ h⟩] with z hzM'
    have hzM : (z : ℂ) ∈ uhpHalfPlane M_inf := by change M_inf < z.im; linarith
    have hsc1 : Dinf.scaling⁻¹ • z = z := by rw [hDinf_sc, inv_one, one_smul]
    rw [hsc1]
    have h_ord0 : 0 ≤ meromorphicOrderAt G (z : ℂ) := by
      have ho := hord_nn (z : ℂ) hzM
      rwa [sl2MobiusComplex_eq_coe_smul 1 z.im_pos, one_smul] at ho
    have hcontG : ContinuousAt (fun u : ℍ ↦ G (u : ℂ)) z :=
      ((hG_nf z.im_pos).meromorphicOrderAt_nonneg_iff_analyticAt.mp h_ord0).continuousAt.comp
        UpperHalfPlane.continuous_coe.continuousAt
    have hG_apply := Subgroup.CompactifiedQuotient.apply_ofQuotient_mk_of_continuousAt hG_ev hcontG
    have hH₀_val : H₀_fn (.ofQuotient (Quotient.mk _ z)) = (G (z : ℂ) : OnePoint ℂ) := by
      unfold H₀_fn
      rw [Subgroup.compactifiedQuotientComap_apply, compactifiedQuotientMap_ofQuotient,
        TauCeti.Setoid.map_of_le_mk, hG_apply]
    have hH₀n_val : (H₀_fn ^ n) (.ofQuotient (Quotient.mk _ z)) =
        ((G (z : ℂ) ^ n : ℂ) : OnePoint ℂ) :=
      RiemannSurface.MeromorphicFunction.pow_apply_of_eq_coe hH₀_val n
    have hH_ord0 : (0 : WithTop ℤ) ≤
        RiemannSurface.MeromorphicFunction.order (.ofQuotient (Quotient.mk'' z)) H.1 := by
      rw [← meromorphicOrderAt_pullbackUhp (by omega) H.1 z.im_pos,
        ← meromorphicOrderAt_congr (hG_pow (z : ℂ) z.im_pos),
        meromorphicOrderAt_pow (hG_nf.meromorphicOn (z : ℂ) z.im_pos)]
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (hG_nt (z : ℂ) z.im_pos)
      rw [← ha] at h_ord0 ⊢
      rw [← WithTop.coe_natCast, ← WithTop.coe_mul, ← WithTop.coe_zero, WithTop.coe_le_coe]
      exact mul_nonneg (Nat.cast_nonneg n) (WithTop.coe_le_coe.mp h_ord0)
    have hH_cont := RiemannSurface.MeromorphicFunction.continuousAt_finitePart
      (RiemannSurface.MeromorphicFunction.order_nonneg_iff.mp hH_ord0)
    have hcont_pull : ContinuousAt (pullbackUhp H.1) (z : ℂ) := by
      refine ContinuousAt.comp ?_ (mdifferentiableAt_ofComplex z.im_pos).continuousAt
      rw [ofComplex_apply z]
      exact (hH_cont.comp CompactifiedQuotient.continuous_ofQuotient.continuousAt).comp
        continuous_quotient_mk'.continuousAt
    have hval_eq : G (z : ℂ) ^ n = H.1.finitePart (.ofQuotient (Quotient.mk _ z)) := by
      simpa [pullbackUhp, ofComplex_apply] using tendsto_nhds_unique_of_eventuallyEq
        (((hG_nf z.im_pos).meromorphicOrderAt_nonneg_iff_analyticAt.mp h_ord0).continuousAt.pow n
          |>.tendsto.mono_left nhdsWithin_le_nhds)
        (hcont_pull.tendsto.mono_left nhdsWithin_le_nhds) (hG_pow (z : ℂ) z.im_pos)
    rw [RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hH₀n_val, hval_eq]
  have hH₀_ne : H₀_fn ≠ 0 := fun h0 ↦ Units.ne_zero H (by rw [← hH₀_pow, h0, zero_pow (by omega)])
  let H₀ := Units.mk0 H₀_fn hH₀_ne
  have hH_eq : H = H₀ ^ n := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hH₀_pow.symm)
  refine ⟨H₀, ?_⟩
  have hns : n • D = n • Divisor.principal (isFunctionField_X1 hL) H₀ := by
    rw [← hH, hH_eq, ← zpow_natCast H₀ n, Divisor.principal_zpow, natCast_zsmul]
  ext P; have hc := congrArg (fun E : Divisor ℂ _ ↦ E P) hns
  simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul] at hc
  exact (mul_left_cancel₀ (by omega : (n : ℤ) ≠ 0) hc).symm

theorem kummerMultiplierX1_injective {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (kummerMultiplierX1 hL hn) := by
  rw [injective_iff_map_eq_zero]; intro c hc0
  apply Subtype.ext; apply Subtype.ext; change c.1.1 = 0
  exact (exists_unit_principal_eq_nsmul hL (n := n) c).elim fun D hD ↦
    hD.elim fun H ⟨_, hcls, hH⟩ ↦
      have hrh := root_hypotheses_of_unit hL hH
      (exists_meromorphicNFOn_uhp_pow_eq hrh.1 hrh.2.1 (by omega) hrh.2.2).elim
        fun G ⟨hG_nf, hG_nt, hG_pow⟩ ↦
          have hmult_one (γ : ↥(Gamma1 L)) :
              unitMultiplierOfRoot (by omega) hG_nf.meromorphicOn hG_nt hG_pow
                (fun δ hδ _ hz ↦ pullbackUhp_comp_gamma1 H.1 ⟨δ, hδ⟩ hz) γ = 1 := by
            have hc0' := (kummerMultiplierX1_apply_eq_of_unit hL hn c hcls hH).symm.trans hc0
            have hkeq :=
              kummerMultiplierOfUnit_eq_of_root hL hn hH hG_nf.meromorphicOn hG_nt hG_pow
            have h0 :=
              congrArg (fun φ : parabolicAddHomSubgroup _ _ ↦ φ.1 (Additive.ofMul γ)) hc0'
            rw [homToAddParabolic_apply, hkeq] at h0
            exact Additive.ofMul.injective (by simpa using h0)
          (exists_principal_of_unitMultiplier_eq_one hL hn hH hG_nf hG_nt hG_pow hmult_one).elim
            fun H₀ hH₀ ↦
              hcls.symm.trans ((Divisor.divisorClass_eq_zero_iff (isFunctionField_X1 hL)).mpr
                ⟨H₀, hH₀⟩)


end PaperLib.GaloisRepresentation.ModularNewform.ModularCurveTorsion
