module

public import PaperLib.Probability.BranchingProcess.KestenLocalLimit.PGFRegularity
public import PaperLib.Probability.BranchingProcess.KestenLocalLimit.FourierAsymptotics
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.ImplicitFunction
import TauCeti.Analysis.Complex.Sqrt

/-!
# Singularity Analysis and Periodic Local Asymptotics for Multitype Progeny

This module carries out the Drmota–Stephenson Lyapunov–Schmidt reduction and square-root Puiseux
uniformization at $z = 1$ for the weighted total progeny generating function $y(z)$ of a critical,
irreducible, nondegenerate multitype Bienaymé–Galton–Watson tree with small exponential moments,
and combines it with the Fourier singularity transfer lemma (`FourierAsymptotics`) and analytic
continuation away from $z^d = 1$ (`PGFRegularity`) to prove Stephenson's (2018) Lemma 2.2.

## Main results

- `PaperLib.exists_sqrt_puiseux_progenyGenFun`: Lyapunov–Schmidt reduction and square-root Puiseux
  expansion $y_i(z) = Y_i(\sqrt{1 - z})$ near $z = 1$ on the closed unit disk, with $Y$ analytic
  at $0$, $Y_i(0) = 1$, and $Y_i'(0) = -\kappa r_i$ for a constant $\kappa > 0$.
- `PaperLib.exists_periodic_asymptotic_weightedProgenyProb`: periodic $q^{-3/2}$ local asymptotic
  $q^{3/2} p_i(q) \to C r_i$ along $q \equiv a_i \pmod{d}$ for a common constant $C > 0$.

## Source correspondence

- Drmota (1997), *Systems of functional equations*, Random Structures Algorithms 10 (1997),
  103–124, Theorem 1: `PaperLib.exists_sqrt_puiseux_progenyGenFun`.
- Stephenson (2018), *Local convergence of large critical multi-type Galton–Watson trees and
  applications to random maps*, J. Theor. Probab. 31 (2018), 159–205, Lemma 2.2:
  `PaperLib.exists_periodic_asymptotic_weightedProgenyProb`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Real Topology

namespace PaperLib

/-! ### 1. Complex square-root analyticity and connectedness helpers -/

section Helpers

private lemma analyticAt_complex_sqrt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.sqrt z :=
  Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds hz)

private lemma complex_sqrt_ofReal_pos {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  have hsq : (Complex.sqrt (x : ℂ)) ^ 2 = ((Real.sqrt x : ℂ)) ^ 2 := by
    rw [Complex.sq_sqrt, ← Complex.ofReal_pow, Real.sq_sqrt hx]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · have hre : 0 ≤ (Complex.sqrt (x : ℂ)).re := Complex.sqrt_re_nonneg _
    rw [h, Complex.neg_re, Complex.ofReal_re] at hre
    have h0 : Real.sqrt x = 0 := le_antisymm (by linarith) (Real.sqrt_nonneg x)
    rw [h, h0]; simp

private lemma complex_re_lt_one_of_norm_le_one_of_ne_one {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) : z.re < 1 := by
  have hre_le : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
  refine lt_of_le_of_ne hre_le fun heq ↦ hne ?_
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 := sq_le_sq' (by linarith [norm_nonneg z]) hz
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    nlinarith
  have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
  exact Complex.ext heq him

private lemma isPreconnected_closedBall_inter_ball_re_lt_one (δ : ℝ) :
    IsPreconnected
      (Metric.closedBall (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) δ ∩ {z : ℂ | z.re < 1}) := by
  have h1 : Convex ℝ (Metric.closedBall (0 : ℂ) 1) := convex_closedBall 0 1
  have h2 : Convex ℝ (Metric.ball (1 : ℂ) δ) := convex_ball 1 δ
  have h3 : Convex ℝ {z : ℂ | z.re < 1} :=
    convex_halfSpace_lt (f := fun z : ℂ ↦ z.re)
      ⟨fun x y ↦ Complex.add_re x y, fun c x ↦ by simp⟩ 1
  exact ((h1.inter h2).inter h3).isPreconnected

private lemma complex_exp_mul_I_ne_one {θ : ℝ}
    (hθ_mem : θ ∈ Set.Icc (-Real.pi) Real.pi) (hθ_ne : θ ≠ 0) :
    Complex.exp ((θ : ℂ) * Complex.I) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hmul : (θ : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ)) := by
    have h1 : (θ : ℂ) * Complex.I = ((k : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by
      rw [hk]; ring
    exact mul_right_cancel₀ Complex.I_ne_zero h1
  have hreal : θ = (k : ℝ) * (2 * Real.pi) := by exact_mod_cast hmul
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk0 : k ≠ 0 := by
    intro h0; subst h0; simp only [Int.cast_zero, zero_mul] at hreal; exact hθ_ne hreal
  rcases lt_or_gt_of_ne hk0 with hlt | hgt
  · have hkle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have : θ ≤ -2 * Real.pi := by nlinarith
    linarith [hθ_mem.1]
  · have hkge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
    have : 2 * Real.pi ≤ θ := by nlinarith
    linarith [hθ_mem.2]

private lemma progenyGenFun_one_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (γ : ι → ℕ) (i : ι) :
    progenyGenFun ζ γ i 1 = 1 := by
  rw [progenyGenFun_def]
  simp only [one_pow, mul_one]
  simpa using (Complex.ofRealCLM.hasSum
    (hasSum_weightedProgenyProb_one ζ hnondeg hcrit hirr γ i)).tsum_eq

private lemma multitypeComplexPGF_one_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (i : ι) :
    multitypeComplexPGF ζ i (fun _ ↦ 1) = 1 := by
  simp only [multitypeComplexPGF_def, one_pow, Finset.prod_const_one, mul_one]
  have h1 : HasSum (fun w : List ι ↦ (ζ i w).toReal) 1 := by
    have h' : HasSum (fun w ↦ ((ζ i w).toNNReal : ℝ≥0∞)) ((1 : ℝ≥0) : ℝ≥0∞) := by
      simpa [ENNReal.coe_toNNReal ((ζ i).apply_ne_top _)] using (ζ i).hasSum_coe_one
    exact NNReal.hasSum_coe.mpr (ENNReal.hasSum_coe.mp h')
  simpa using (Complex.ofRealCLM.hasSum h1).tsum_eq

end Helpers

/-! ### 2. Square-root Puiseux expansion at `z = 1` (Drmota–Stephenson) -/

section SqrtPuiseux

private lemma exists_lyapunov_schmidt_bifurcation
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (hexp : HasSmallExpMomentsMultitype ζ) (γ : ι → ℕ) (hγ : ∃ l : ι, 0 < γ l) :
    ∃ (l : ι → ℝ) (s_U : ℂ × ℂ → ι → ℂ) (ψ : ℂ → ℂ) (c_quad : ℝ),
      (∀ i, 0 < l i) ∧ 0 < c_quad ∧
      AnalyticAt ℂ s_U (1, 0) ∧ s_U (1, 0) = (fun _ ↦ 1) ∧
      fderiv ℂ s_U (1, 0) (0, 1) = (fun i ↦ -(multitypeRightPerronVec ζ i : ℂ)) ∧
      AnalyticAt ℂ ψ 0 ∧ ψ 0 = 1 ∧ deriv ψ 0 = 0 ∧
      Tendsto (fun t : ℂ ↦ (1 - ψ t) / t ^ 2) (𝓝[≠] 0) (𝓝 (c_quad : ℂ)) ∧
      (∀ᶠ p : ℂ × (ι → ℂ) in 𝓝 ((1 : ℂ), (fun _ ↦ (1 : ℂ))),
        (∀ i, p.2 i = p.1 ^ (γ i) * multitypeComplexPGF ζ i p.2) →
          let t := ∑ i : ι, (l i : ℂ) * (1 - p.2 i)
          ψ t = p.1 ∧ s_U (p.1, t) = p.2) := by
  obtain ⟨i_γ, hi_γ⟩ := hγ
  have hne : Nonempty ι := ⟨i_γ⟩
  obtain ⟨ρ₁, hρ₁, hPhi_diff⟩ := exists_pgf_radius_differentiable hexp
  set r : ι → ℝ := multitypeRightPerronVec ζ
  have hMr : multitypeMeanMatrix ζ *ᵥ r = r :=
    multitypeMeanMatrix_mulVec_multitypeRightPerronVec_of_isCritical hcrit hirr
  obtain ⟨l, hl_pos, hlr, hlM⟩ := exists_left_perron_vec hne hcrit hirr
  obtain ⟨B, hB_pos, hB_lim⟩ :=
    exists_pgf_second_deriv_pos hnondeg hcrit hirr hexp hl_pos hlM
  set A : ℝ := ∑ i : ι, l i * (γ i : ℝ)
  have hA_pos : 0 < A := by
    have hterm : 0 < l i_γ * (γ i_γ : ℝ) :=
      mul_pos (hl_pos i_γ) (by exact_mod_cast hi_γ)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun i _ ↦ mul_nonneg (hl_pos i).le (Nat.cast_nonneg _)) (Finset.mem_univ i_γ))
  -- Define Perron vectors, linear functional `φ_l`, hyperplane `H = ker φ_l`, and projection `P_H`.
  let ones : ι → ℂ := fun _ ↦ 1
  let rC : ι → ℂ := fun i ↦ (r i : ℂ)
  let φ_l : (ι → ℂ) →L[ℂ] ℂ :=
    ∑ i : ι, (l i : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i
  have hφ_l_apply : ∀ v : ι → ℂ, φ_l v = ∑ i : ι, (l i : ℂ) * v i := fun v ↦ by
    simp only [φ_l, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hφ_l_rC : φ_l rC = 1 := by
    rw [hφ_l_apply]
    have h1 : ∑ i : ι, l i * r i = 1 := hlr
    dsimp only [rC]
    exact_mod_cast h1
  let H : Submodule ℂ (ι → ℂ) := LinearMap.ker φ_l.toLinearMap
  let P_raw : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
    ContinuousLinearMap.id ℂ (ι → ℂ) - φ_l.smulRight rC
  have hP_raw_mem : ∀ v : ι → ℂ, P_raw v ∈ H := fun v ↦ by
    change φ_l (v - (φ_l v) • rC) = 0
    rw [map_sub, map_smul, hφ_l_rC, smul_eq_mul, mul_one, sub_self]
  let P_H : (ι → ℂ) →L[ℂ] H := P_raw.codRestrict H hP_raw_mem
  have hP_H_val : ∀ v : ι → ℂ, (P_H v : ι → ℂ) = v - (φ_l v) • rC := fun _ ↦ rfl
  have hdecomp : ∀ v : ι → ℂ, (φ_l v) • rC + (P_H v : ι → ℂ) = v := fun v ↦ by
    rw [hP_H_val]; abel
  -- Fundamental equation map `F (z, s)_i = s_i - z^(γ i) * Φ_i(s)`.
  let F : ℂ × (ι → ℂ) → (ι → ℂ) :=
    fun p i ↦ p.2 i - p.1 ^ (γ i) * multitypeComplexPGF ζ i p.2
  have hF_one : F (1, ones) = 0 := by
    ext i; simp [F, ones, multitypeComplexPGF_one_eq_one]
  have hones_norm : ‖ones‖ < ρ₁ :=
    lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [ones]) hρ₁
  have hF_diff : ∀ p : ℂ × (ι → ℂ), ‖p.2‖ < ρ₁ → DifferentiableAt ℂ F p := fun p hp ↦ by
    rw [differentiableAt_pi]; intro i
    have h1 : DifferentiableAt ℂ (fun q : ℂ × (ι → ℂ) ↦ q.2 i) p :=
      (differentiableAt_pi.mp differentiableAt_snd) i
    have h2 : DifferentiableAt ℂ (fun q : ℂ × (ι → ℂ) ↦ q.1 ^ (γ i)) p :=
      differentiableAt_fst.pow (γ i)
    have h3 : DifferentiableAt ℂ (fun q : ℂ × (ι → ℂ) ↦ multitypeComplexPGF ζ i q.2) p :=
      (hPhi_diff i p.2 hp).comp p differentiableAt_snd
    exact h1.fun_sub (h2.mul h3)
  -- Linear map `I - M : (ι → ℂ) →L[ℂ] (ι → ℂ)` is `∂₂ F (1, ones)`.
  let IsubM : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
    ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i -
        fderiv ℂ (multitypeComplexPGF ζ i) ones
  have hIsubM_apply : ∀ (v : ι → ℂ) (i : ι),
      IsubM v i = v i - ∑ j : ι, ((multitypeMeanMatrix ζ i j : ℝ) : ℂ) * v j := fun v i ↦ by
    simp only [IsubM, ContinuousLinearMap.pi_apply, sub_apply, ContinuousLinearMap.proj_apply,
      ones, fderiv_multitypeComplexPGF_one hexp]
  have hF_fderiv_s : HasFDerivAt (fun s : ι → ℂ ↦ F (1, s)) IsubM ones := by
    rw [hasFDerivAt_pi]; intro i
    have h1 : HasFDerivAt (fun s : ι → ℂ ↦ s i)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) ones :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).hasFDerivAt
    have h2 : HasFDerivAt (multitypeComplexPGF ζ i)
        (fderiv ℂ (multitypeComplexPGF ζ i) ones) ones :=
      (hPhi_diff i ones hones_norm).hasFDerivAt
    simpa [F, IsubM] using h1.fun_sub h2
  have hφ_IsubM : ∀ v : ι → ℂ, φ_l (IsubM v) = 0 := fun v ↦ by
    rw [hφ_l_apply]
    simp_rw [hIsubM_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hright : ∑ j : ι, ∑ i : ι,
        (l i : ℂ) * (((multitypeMeanMatrix ζ i j : ℝ) : ℂ) * v j) =
        ∑ j : ι, (l j : ℂ) * v j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlj : ∑ i : ι, l i * multitypeMeanMatrix ζ i j = l j := congrFun hlM j
      have hljC : ∑ i : ι, (l i : ℂ) * (multitypeMeanMatrix ζ i j : ℂ) = (l j : ℂ) := by
        exact_mod_cast hlj
      rw [← hljC, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hright, sub_self]
  have hIsubM_rC : IsubM rC = 0 := by
    ext i; rw [hIsubM_apply, Pi.zero_apply]
    have hri : ∑ j : ι, multitypeMeanMatrix ζ i j * r j = r i := congrFun hMr i
    have hriC : ∑ j : ι, ((multitypeMeanMatrix ζ i j : ℝ) : ℂ) * rC j = rC i := by
      dsimp only [rC]
      exact_mod_cast hri
    rw [hriC, sub_self]
  -- Step 1: Lyapunov–Schmidt reduction on `H` via `TauCeti` implicit function theorem.
  let s_param : (ℂ × ℂ) × H → (ι → ℂ) := fun q ↦ ones - q.1.2 • rC + q.2.1
  let G_H : (ℂ × ℂ) × H → H := fun q ↦ P_H (F (q.1.1, s_param q))
  have hGH_zero : G_H ((1, 0), 0) = 0 := by
    simp [G_H, s_param, hF_one]
  have hGH_diff : ∀ᶠ q : (ℂ × ℂ) × H in 𝓝 ((1, 0), 0), DifferentiableAt ℂ G_H q := by
    have hcont : Continuous s_param :=
      (continuous_const.sub (continuous_snd.comp continuous_fst |>.smul continuous_const)).add
        (continuous_subtype_val.comp continuous_snd)
    have hopen : IsOpen {q : (ℂ × ℂ) × H | ‖s_param q‖ < ρ₁} :=
      isOpen_lt hcont.norm continuous_const
    have hmem : ((1, 0), (0 : H)) ∈ {q : (ℂ × ℂ) × H | ‖s_param q‖ < ρ₁} := by
      simpa [s_param] using hones_norm
    filter_upwards [hopen.mem_nhds hmem] with q hq
    have hs_diff : DifferentiableAt ℂ s_param q :=
      ((differentiableAt_const ones).fun_sub
        ((differentiableAt_snd.comp q differentiableAt_fst).smul_const rC)).fun_add
        ((H.subtypeL.differentiableAt).comp q differentiableAt_snd)
    have hpair_diff : DifferentiableAt ℂ (fun x : (ℂ × ℂ) × H ↦ (x.1.1, s_param x)) q :=
      (differentiableAt_fst.comp q differentiableAt_fst).prodMk hs_diff
    exact P_H.differentiableAt.comp q ((hF_diff _ hq).comp q hpair_diff)
  let L_H : H →L[ℂ] H := (P_H.comp IsubM).comp H.subtypeL
  have hLH_eq : fderiv ℂ G_H ((1, 0), 0) ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) H = L_H := by
    have hfd : HasFDerivAt (fun u : H ↦ G_H ((1, 0), u)) L_H 0 := by
      have hadd : HasFDerivAt (fun u : H ↦ ones + (u : ι → ℂ)) H.subtypeL 0 := by
        simpa using (hasFDerivAt_const ones (0 : H)).fun_add H.subtypeL.hasFDerivAt
      have hF1 : HasFDerivAt (fun u : H ↦ F (1, ones + (u : ι → ℂ)))
          (IsubM.comp H.subtypeL) 0 := by
        have h0 : ones + ((0 : H) : ι → ℂ) = ones := by simp
        have hF_at : HasFDerivAt (fun s : ι → ℂ ↦ F (1, s)) IsubM (ones + ((0 : H) : ι → ℂ)) := by
          rw [h0]; exact hF_fderiv_s
        simpa [Function.comp_def] using hF_at.comp (0 : H) hadd
      have hPF1 := P_H.hasFDerivAt.comp (0 : H) hF1
      simpa [G_H, s_param, L_H, Function.comp_def, ContinuousLinearMap.comp_assoc] using hPF1
    have hcomp : HasFDerivAt (fun u : H ↦ G_H ((1, 0), u))
        (fderiv ℂ G_H ((1, 0), 0) ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) H) 0 := by
      have hinr : HasFDerivAt (fun u : H ↦ ((1, 0), u))
          (ContinuousLinearMap.inr ℂ (ℂ × ℂ) H) 0 :=
        (hasFDerivAt_const ((1 : ℂ), (0 : ℂ)) (0 : H)).prodMk (hasFDerivAt_id 0)
      exact (hGH_diff.self_of_nhds.hasFDerivAt).comp (0 : H) hinr
    exact hcomp.unique hfd
  have hLH_inj : Function.Injective L_H := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hPH_zero : P_H (IsubM u.1) = 0 := hu
    have hIsubM_zero : IsubM u.1 = 0 := by
      have hd := hdecomp (IsubM u.1)
      rw [hφ_IsubM u.1, hPH_zero] at hd
      simpa using hd.symm
    have hMv : ∀ i, ∑ j : ι, ((multitypeMeanMatrix ζ i j : ℝ) : ℂ) * u.1 j = u.1 i := fun i ↦ by
      have hi := congrFun hIsubM_zero i
      rw [hIsubM_apply, Pi.zero_apply] at hi
      exact (sub_eq_zero.mp hi).symm
    obtain ⟨c, hc⟩ := ker_sub_meanMatrix_complex hcrit hirr hMv
    have hu_eq : u.1 = c • rC := by ext i; simp [rC, r, hc i]
    have hφu : φ_l u.1 = 0 := u.2
    rw [hu_eq, map_smul, hφ_l_rC, smul_eq_mul, mul_one] at hφu
    apply Subtype.ext
    rw [hu_eq, hφu, zero_smul]; rfl
  have hLH_inv :
      (fderiv ℂ G_H ((1, 0), 0) ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) H).IsInvertible := by
    rw [hLH_eq]
    have hbij : Function.Bijective L_H.toLinearMap :=
      ⟨hLH_inj, LinearMap.injective_iff_surjective.mp hLH_inj⟩
    exact ⟨(LinearEquiv.ofBijective L_H.toLinearMap hbij).toContinuousLinearEquiv, by ext v; rfl⟩
  obtain ⟨U_raw, hU_ana_raw, hU_val_raw, hU_sol_raw, hU_uniq_raw⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt hGH_diff hLH_inv
  rw [hGH_zero] at hU_ana_raw hU_val_raw hU_sol_raw hU_uniq_raw
  let U : ℂ × ℂ → H := fun p ↦ U_raw (p, 0)
  have hU_ana_ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (1, 0), AnalyticAt ℂ U p := by
    have hcont : ContinuousAt (fun p : ℂ × ℂ ↦ (p, (0 : H))) (1, 0) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually hU_ana_raw] with p hp
    have hpair : AnalyticAt ℂ (fun x : ℂ × ℂ ↦ (x, (0 : H))) p :=
      AnalyticAt.prod analyticAt_id analyticAt_const
    exact hp.comp_of_eq hpair rfl
  have hU_val : U (1, 0) = 0 := hU_val_raw
  have hU_sol : ∀ᶠ p : ℂ × ℂ in 𝓝 (1, 0), G_H (p, U p) = 0 := by
    have hcont : ContinuousAt (fun p : ℂ × ℂ ↦ (p, (0 : H))) (1, 0) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually hU_sol_raw] with p hp
    exact hp
  have hU_uniq : ∀ᶠ q : (ℂ × ℂ) × H in 𝓝 ((1, 0), 0), G_H q = 0 ↔ U q.1 = q.2 := by
    have hcont : ContinuousAt (fun q : (ℂ × ℂ) × H ↦ (q, (0 : H))) ((1, 0), 0) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually hU_uniq_raw] with q hq
    exact hq
  -- Prove `deriv (fun t ↦ U (1, t)) 0 = 0` by differentiating `t ↦ G_H ((1, t), U (1, t)) = 0`.
  have hU_deriv_t : deriv (fun t : ℂ ↦ U (1, t)) 0 = 0 := by
    have hU1_diff : DifferentiableAt ℂ (fun t : ℂ ↦ U (1, t)) 0 :=
      (hU_ana_ev.self_of_nhds.differentiableAt).comp 0
        ((differentiableAt_const (1 : ℂ)).prodMk differentiableAt_id)
    have hfd_s : HasDerivAt (fun t : ℂ ↦ ones - t • rC + (U (1, t)).1)
        (-rC + (deriv (fun t : ℂ ↦ U (1, t)) 0).1) 0 := by
      have h1 : HasDerivAt (fun t : ℂ ↦ ones - t • rC) (-rC) 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) ones).fun_sub ((hasDerivAt_id (0 : ℂ)).smul_const rC)
      have h2 : HasDerivAt (fun t : ℂ ↦ (U (1, t)).1) (deriv (fun t : ℂ ↦ U (1, t)) 0).1 0 :=
        H.subtypeL.hasFDerivAt.comp_hasDerivAt 0 hU1_diff.hasDerivAt
      exact h1.fun_add h2
    have hs0 : ones - (0 : ℂ) • rC + (U (1, 0)).1 = ones := by simp [hU_val]
    have hfd_comp : HasDerivAt (fun t : ℂ ↦ G_H ((1, t), U (1, t)))
        (P_H (IsubM (-rC + (deriv (fun t : ℂ ↦ U (1, t)) 0).1))) 0 := by
      have hF1 : HasDerivAt (fun t : ℂ ↦ F (1, ones - t • rC + (U (1, t)).1))
          (IsubM (-rC + (deriv (fun t : ℂ ↦ U (1, t)) 0).1)) 0 := by
        have hF_at : HasFDerivAt (fun s : ι → ℂ ↦ F (1, s)) IsubM
            (ones - (0 : ℂ) • rC + (U (1, 0)).1) := by
          rw [hs0]; exact hF_fderiv_s
        simpa [Function.comp_def] using hF_at.comp_hasDerivAt 0 hfd_s
      simpa [Function.comp_def] using P_H.hasFDerivAt.comp_hasDerivAt 0 hF1
    have hzero_ev : (fun t : ℂ ↦ G_H ((1, t), U (1, t))) =ᶠ[𝓝 0] fun _ ↦ (0 : H) := by
      have hcont : ContinuousAt (fun t : ℂ ↦ ((1 : ℂ), t)) 0 :=
        continuousAt_const.prodMk continuousAt_id
      exact hcont.eventually hU_sol
    have hderiv0 : HasDerivAt (fun t : ℂ ↦ G_H ((1, t), U (1, t))) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : H)).congr_of_eventuallyEq hzero_ev
    have heq := hfd_comp.unique hderiv0
    rw [map_add, map_neg, hIsubM_rC, neg_zero, zero_add] at heq
    exact hLH_inj (by simpa [L_H] using heq)
  -- Step 2: Scalar bifurcation equation `g (t, z) = φ_l (F (z, s_U (z, t))) = 0`.
  let s_U : ℂ × ℂ → (ι → ℂ) := fun p ↦ ones - p.2 • rC + (U p).1
  let g : ℂ × ℂ → ℂ := fun p ↦ φ_l (F (p.2, s_U (p.2, p.1)))
  have hsU_one : s_U (1, 0) = ones := by simp [s_U, hU_val]
  have hsU_ana_ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (1, 0), AnalyticAt ℂ s_U p := by
    filter_upwards [hU_ana_ev] with p hp
    exact (AnalyticAt.sub analyticAt_const (AnalyticAt.smul analyticAt_snd analyticAt_const)).add
      ((H.subtypeL.analyticAt _).comp hp)
  have hsU_fderiv_01 : fderiv ℂ s_U (1, 0) (0, 1) = -rC := by
    have hinr : HasDerivAt (fun t : ℂ ↦ ((1 : ℂ), t)) (0, 1) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℂ) (1 : ℂ)) (hasDerivAt_id (0 : ℂ))
    have hc : HasDerivAt (fun t : ℂ ↦ s_U (1, t)) (fderiv ℂ s_U (1, 0) (0, 1)) 0 := by
      simpa [Function.comp_def] using
        (hsU_ana_ev.self_of_nhds.differentiableAt.hasFDerivAt).comp_hasDerivAt 0 hinr
    have hU1_diff : DifferentiableAt ℂ (fun t : ℂ ↦ U (1, t)) 0 :=
      (hU_ana_ev.self_of_nhds.differentiableAt).comp 0
        ((differentiableAt_const (1 : ℂ)).prodMk differentiableAt_id)
    have hdir : HasDerivAt (fun t : ℂ ↦ s_U (1, t)) (-rC) 0 := by
      have h1 : HasDerivAt (fun t : ℂ ↦ ones - t • rC) (-rC) 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) ones).fun_sub ((hasDerivAt_id (0 : ℂ)).smul_const rC)
      have h2 : HasDerivAt (fun t : ℂ ↦ (U (1, t)).1) 0 0 := by
        have := H.subtypeL.hasFDerivAt.comp_hasDerivAt 0 hU1_diff.hasDerivAt
        simpa [hU_deriv_t, Function.comp_def] using this
      simpa [s_U] using h1.fun_add h2
    exact hc.unique hdir
  have hg_zero : g (0, 1) = 0 := by simp [g, hsU_one, hF_one]
  have hg_diff_ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 1), DifferentiableAt ℂ g p := by
    have hswap : ContinuousAt (fun p : ℂ × ℂ ↦ (p.2, p.1)) (0, 1) :=
      continuousAt_snd.prodMk continuousAt_fst
    have hnorm_ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (1, 0), ‖s_U p‖ < ρ₁ := by
      have hcont : ContinuousAt s_U (1, 0) := hsU_ana_ev.self_of_nhds.continuousAt
      have hev := hcont.eventually (Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_zero_right, hsU_one]; exact hones_norm))
      exact hev.mono fun p hp ↦ by simpa [Metric.mem_ball, dist_zero_right] using hp
    filter_upwards [hswap.eventually (hsU_ana_ev.and hnorm_ev)] with p ⟨hana, hnorm⟩
    have hswap_d : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (q.2, q.1)) p :=
      differentiableAt_snd.prodMk differentiableAt_fst
    have h1b : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ s_U (q.2, q.1)) p := by
      simpa [Function.comp_def] using hana.differentiableAt.comp p hswap_d
    have h1 : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (q.2, s_U (q.2, q.1))) p :=
      differentiableAt_snd.prodMk h1b
    exact φ_l.differentiableAt.comp p ((hF_diff _ hnorm).comp p h1)
  -- Express `g (t, z) = Ψ (s_U (z, t)) + ∑ i, l i * (1 - z^(γ i)) * Φ_i (s_U (z, t))`.
  let Ψ : (ι → ℂ) → ℂ := fun s ↦ φ_l (F (1, s))
  have hΨ_fderiv_one : HasFDerivAt Ψ (0 : (ι → ℂ) →L[ℂ] ℂ) ones := by
    have h1 : HasFDerivAt Ψ (φ_l.comp IsubM) ones := by
      simpa [Ψ, Function.comp_def] using φ_l.hasFDerivAt.comp ones hF_fderiv_s
    convert h1 using 1; ext v; exact (hφ_IsubM v).symm
  have hg_split : ∀ t z : ℂ,
      g (t, z) = Ψ (s_U (z, t)) +
        ∑ i : ι, (l i : ℂ) * (1 - z ^ (γ i)) * multitypeComplexPGF ζ i (s_U (z, t)) := by
    intro t z
    simp only [g, Ψ, hφ_l_apply, F, one_pow, one_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hg_deriv_z : HasDerivAt (fun z : ℂ ↦ g (0, z)) (-(A : ℂ)) 1 := by
    have hs_d : DifferentiableAt ℂ (fun z : ℂ ↦ s_U (z, 0)) 1 := by
      have hpair : DifferentiableAt ℂ (fun z : ℂ ↦ (z, (0 : ℂ))) 1 :=
        differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ))
      simpa [Function.comp_def] using hsU_ana_ev.self_of_nhds.differentiableAt.comp (1 : ℂ) hpair
    have hΨ_d : HasDerivAt (fun z : ℂ ↦ Ψ (s_U (z, 0))) 0 1 := by
      have hΨ_at : HasFDerivAt Ψ (0 : (ι → ℂ) →L[ℂ] ℂ) (s_U (1, 0)) := by
        rw [hsU_one]; exact hΨ_fderiv_one
      simpa [Function.comp_def] using hΨ_at.comp_hasDerivAt 1 hs_d.hasDerivAt
    have hsum_d : HasDerivAt
        (fun z : ℂ ↦ ∑ i : ι, (l i : ℂ) * (1 - z ^ (γ i)) *
          multitypeComplexPGF ζ i (s_U (z, 0))) (-(A : ℂ)) 1 := by
      have hterm : ∀ i : ι, HasDerivAt
          (fun z : ℂ ↦ (l i : ℂ) * (1 - z ^ (γ i)) * multitypeComplexPGF ζ i (s_U (z, 0)))
          (-((l i : ℂ) * (γ i : ℂ))) 1 := fun i ↦ by
        have h1 : HasDerivAt (fun z : ℂ ↦ 1 - z ^ (γ i)) (-((γ i : ℂ) * (1 : ℂ) ^ (γ i - 1))) 1 :=
          by simpa using (hasDerivAt_const (1 : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_pow (γ i) (1 : ℂ))
        have h1' : HasDerivAt (fun z : ℂ ↦ (l i : ℂ) * (1 - z ^ (γ i)))
            (-((l i : ℂ) * (γ i : ℂ))) 1 := by
          convert h1.const_mul (l i : ℂ) using 1; simp
        have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ multitypeComplexPGF ζ i (s_U (z, 0))) 1 :=
          (hPhi_diff i (s_U (1, 0)) (hsU_one.symm ▸ hones_norm)).comp 1 hs_d
        have hmul := h1'.fun_mul h2.hasDerivAt
        rw [one_pow, sub_self, mul_zero, zero_mul, add_zero, hsU_one,
          multitypeComplexPGF_one_eq_one, mul_one] at hmul
        exact hmul
      convert HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦ hterm i using 1
      dsimp only [A]; push_cast; rw [Finset.sum_neg_distrib]
    convert hΨ_d.fun_add hsum_d using 1
    · ext z; exact hg_split 0 z
    · ring
  have hg_inv : (fderiv ℂ g (0, 1) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    have hcomp : HasDerivAt (fun z : ℂ ↦ g (0, z))
        ((fderiv ℂ g (0, 1) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) 1) 1 := by
      have hinr : HasFDerivAt (fun z : ℂ ↦ ((0 : ℂ), z)) (ContinuousLinearMap.inr ℂ ℂ ℂ) 1 :=
        (hasFDerivAt_const (0 : ℂ) (1 : ℂ)).prodMk (hasFDerivAt_id (1 : ℂ))
      simpa [Function.comp_def] using
        ((hg_diff_ev.self_of_nhds.hasFDerivAt).comp (1 : ℂ) hinr).hasDerivAt
    have hval : (fderiv ℂ g (0, 1) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) 1 = -(A : ℂ) :=
      hcomp.unique hg_deriv_z
    have hneA : -(A : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hA_pos.ne')
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (-(A : ℂ)) hneA), ?_⟩
    ext; simp [hval]
  obtain ⟨ψ_raw, hψ_ana_raw, hψ_val_raw, hψ_sol_raw, hψ_uniq_raw⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt hg_diff_ev hg_inv
  rw [hg_zero] at hψ_ana_raw hψ_val_raw hψ_sol_raw hψ_uniq_raw
  let ψ : ℂ → ℂ := fun t ↦ ψ_raw (t, 0)
  have hψ_ana : AnalyticAt ℂ ψ 0 := by
    have hpair : AnalyticAt ℂ (fun t : ℂ ↦ (t, (0 : ℂ))) 0 :=
      AnalyticAt.prod analyticAt_id analyticAt_const
    exact hψ_ana_raw.self_of_nhds.comp_of_eq hpair (by simp)
  have hψ_val : ψ 0 = 1 := hψ_val_raw
  have hψ_sol : ∀ᶠ t : ℂ in 𝓝 0, g (t, ψ t) = 0 := by
    have hcont : ContinuousAt (fun t : ℂ ↦ (t, (0 : ℂ))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    exact hcont.eventually hψ_sol_raw
  have hψ_uniq : ∀ᶠ q : ℂ × ℂ in 𝓝 (0, 1), g q = 0 ↔ ψ q.1 = q.2 := by
    have hcont : ContinuousAt (fun q : ℂ × ℂ ↦ (q, (0 : ℂ))) (0, 1) :=
      continuousAt_id.prodMk continuousAt_const
    exact hcont.eventually hψ_uniq_raw
  -- Show `deriv ψ 0 = 0` by differentiating `t ↦ g (t, ψ t) = 0` at `0`.
  have hψ_deriv0 : deriv ψ 0 = 0 := by
    have hgt1 : HasDerivAt (fun t : ℂ ↦ g (t, 1)) 0 0 := by
      have hs_d : DifferentiableAt ℂ (fun t : ℂ ↦ s_U (1, t)) 0 := by
        have hpair : DifferentiableAt ℂ (fun t : ℂ ↦ ((1 : ℂ), t)) 0 :=
          (differentiableAt_const (1 : ℂ)).prodMk differentiableAt_id
        simpa [Function.comp_def] using hsU_ana_ev.self_of_nhds.differentiableAt.comp (0 : ℂ) hpair
      have hΨ_at : HasFDerivAt Ψ (0 : (ι → ℂ) →L[ℂ] ℂ) (s_U (1, 0)) := by
        rw [hsU_one]; exact hΨ_fderiv_one
      have h1 : HasDerivAt (fun t : ℂ ↦ Ψ (s_U (1, t))) 0 0 := by
        simpa [Function.comp_def] using hΨ_at.comp_hasDerivAt 0 hs_d.hasDerivAt
      exact h1
    have hdg1 : fderiv ℂ g (0, 1) (1, 0) = 0 := by
      have hinl : HasFDerivAt (fun t : ℂ ↦ (t, (1 : ℂ))) (ContinuousLinearMap.inl ℂ ℂ ℂ) 0 :=
        (hasFDerivAt_id (0 : ℂ)).prodMk (hasFDerivAt_const (1 : ℂ) (0 : ℂ))
      have hcomp := ((hg_diff_ev.self_of_nhds.hasFDerivAt).comp (0 : ℂ) hinl).hasDerivAt
      simpa [Function.comp_def] using hcomp.unique hgt1
    have hdg2 : fderiv ℂ g (0, 1) (0, 1) = -(A : ℂ) := by
      have hinr : HasFDerivAt (fun z : ℂ ↦ ((0 : ℂ), z)) (ContinuousLinearMap.inr ℂ ℂ ℂ) 1 :=
        (hasFDerivAt_const (0 : ℂ) (1 : ℂ)).prodMk (hasFDerivAt_id (1 : ℂ))
      have hcomp := ((hg_diff_ev.self_of_nhds.hasFDerivAt).comp (1 : ℂ) hinr).hasDerivAt
      simpa [Function.comp_def] using hcomp.unique hg_deriv_z
    have hpair : HasDerivAt (fun t : ℂ ↦ (t, ψ t)) (1, deriv ψ 0) 0 :=
      HasDerivAt.prodMk (hasDerivAt_id (0 : ℂ)) hψ_ana.differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun t : ℂ ↦ g (t, ψ t))
        (fderiv ℂ g (0, 1) (1, deriv ψ 0)) 0 := by
      have h0 : ((0 : ℂ), ψ 0) = (0, 1) := by simp [hψ_val]
      have hg_at : HasFDerivAt g (fderiv ℂ g (0, 1)) (0, ψ 0) := by
        rw [h0]; exact hg_diff_ev.self_of_nhds.hasFDerivAt
      simpa [Function.comp_def] using hg_at.comp_hasDerivAt 0 hpair
    have hzero : HasDerivAt (fun t : ℂ ↦ g (t, ψ t)) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hψ_sol
    have heq : fderiv ℂ g (0, 1) (1, deriv ψ 0) = 0 := hcomp.unique hzero
    have hsplit : (1, deriv ψ 0) = (1, (0 : ℂ)) + deriv ψ 0 • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, hdg1, hdg2, zero_add, smul_eq_mul] at heq
    have hneA : -(A : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hA_pos.ne')
    exact (mul_eq_zero.mp heq).resolve_right hneA
  -- Step 3: Show `u(t) = (U(ψ t, t)).1 = O(t^2)` and `(1 - ψ t) / t^2 → B / A`.
  let u_curv : ℂ → (ι → ℂ) := fun t ↦ (U (ψ t, t)).1
  have hu_ana : AnalyticAt ℂ u_curv 0 := by
    have hpair : AnalyticAt ℂ (fun t : ℂ ↦ (ψ t, t)) 0 := hψ_ana.prod analyticAt_id
    have h0 : (ψ 0, (0 : ℂ)) = (1, 0) := by simp [hψ_val]
    exact (H.subtypeL.analyticAt _).comp (hU_ana_ev.self_of_nhds.comp_of_eq hpair h0)
  have hu_0 : u_curv 0 = 0 := by simp [u_curv, hψ_val, hU_val]
  have hu_d0 : deriv u_curv 0 = 0 := by
    have hpair : HasDerivAt (fun t : ℂ ↦ (ψ t, t)) (0, 1) 0 := by
      simpa [hψ_deriv0] using
        HasDerivAt.prodMk hψ_ana.differentiableAt.hasDerivAt (hasDerivAt_id (0 : ℂ))
    have h0 : (ψ 0, (0 : ℂ)) = (1, 0) := by simp [hψ_val]
    have hU_comp : HasDerivAt (fun t : ℂ ↦ U (ψ t, t)) (fderiv ℂ U (1, 0) (0, 1)) 0 := by
      have hU_at : HasFDerivAt U (fderiv ℂ U (1, 0)) (ψ 0, 0) := by
        rw [h0]; exact hU_ana_ev.self_of_nhds.differentiableAt.hasFDerivAt
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt (l := U) (f := fun t : ℂ ↦ (ψ t, t)) 0 hU_at hpair
    have hU_01 : fderiv ℂ U (1, 0) (0, 1) = 0 := by
      have hinr : HasDerivAt (fun t : ℂ ↦ ((1 : ℂ), t)) (0, 1) 0 :=
        HasDerivAt.prodMk (hasDerivAt_const (0 : ℂ) (1 : ℂ)) (hasDerivAt_id (0 : ℂ))
      have hc : HasDerivAt (fun t : ℂ ↦ U (1, t)) (fderiv ℂ U (1, 0) (0, 1)) 0 := by
        simpa [Function.comp_def] using
          (hU_ana_ev.self_of_nhds.differentiableAt.hasFDerivAt).comp_hasDerivAt 0 hinr
      rw [← hc.deriv]; exact hU_deriv_t
    rw [hU_01] at hU_comp
    have hc2 := H.subtypeL.hasFDerivAt.comp_hasDerivAt 0 hU_comp
    simpa [u_curv, Function.comp_def] using hc2.deriv
  have hu_O2 : ∃ C : ℝ, ∀ᶠ t : ℂ in 𝓝 0, ‖u_curv t‖ ≤ C * ‖t‖ ^ 2 := by
    let u2 : ℂ → (ι → ℂ) := dslope (dslope u_curv 0) 0
    have hu2_cont : ContinuousAt u2 0 := ((hu_ana.dslope 0).dslope 0).continuousAt
    refine ⟨‖u2 0‖ + 1, ?_⟩
    have hev := hu2_cont.eventually (Metric.ball_mem_nhds (u2 0) zero_lt_one)
    refine hev.mono fun t ht ↦ ?_
    have hnorm_u2 : ‖u2 t‖ ≤ ‖u2 0‖ + 1 := by
      have hd : ‖u2 t - u2 0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ht
      have htri := norm_sub_norm_le (u2 t) (u2 0)
      linarith
    have heq : u_curv t = (t ^ 2) • u2 t := by
      have h1 : (t - 0) • dslope u_curv 0 t = u_curv t := by
        simpa [hu_0] using sub_smul_dslope_of_zero hu_0 t
      have hd0 : dslope u_curv 0 0 = 0 := by rw [dslope_same, hu_d0]
      have h2 : (t - 0) • u2 t = dslope u_curv 0 t := by
        simpa [u2, hd0] using sub_smul_dslope_of_zero hd0 t
      rw [← h1, ← h2, sub_zero, smul_smul, sq]
    rw [heq, norm_smul, norm_pow]
    nlinarith [sq_nonneg ‖t‖]
  have hΨ_lim : Tendsto (fun t : ℂ ↦ Ψ (s_U (ψ t, t)) / t ^ 2) (𝓝[≠] 0) (𝓝 (-(B : ℂ))) := by
    have hlim := hB_lim u_curv hu_O2
    refine hlim.congr fun t ↦ ?_
    congr 1
    simp only [Ψ, hφ_l_apply, F, one_pow, one_mul, s_U, u_curv, ones, rC]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi : (fun _ : ι ↦ (1 : ℂ)) - t • (fun j ↦ (r j : ℂ)) + (U (ψ t, t)).1 =
        fun j ↦ 1 - t * (r j : ℂ) + (U (ψ t, t)).1 j := by
      ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hpi]
  let Q : ℂ → ℂ := fun t ↦ ∑ i : ι, (l i : ℂ) *
    (∑ k ∈ Finset.range (γ i), (ψ t) ^ k) * multitypeComplexPGF ζ i (s_U (ψ t, t))
  have hQ_lim : Tendsto Q (𝓝 0) (𝓝 (A : ℂ)) := by
    have hψ_cont : ContinuousAt ψ 0 := hψ_ana.continuousAt
    have hs_cont : ContinuousAt (fun t : ℂ ↦ s_U (ψ t, t)) 0 := by
      have h0 : (ψ 0, (0 : ℂ)) = (1, 0) := by simp [hψ_val]
      exact hsU_ana_ev.self_of_nhds.continuousAt.comp_of_eq (hψ_cont.prodMk continuousAt_id) h0
    have hQ_t : Tendsto Q (𝓝 0) (𝓝 (∑ i : ι, (l i : ℂ) * (γ i : ℂ) * 1)) := by
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      have hpoly : Tendsto (fun t : ℂ ↦ ∑ k ∈ Finset.range (γ i), (ψ t) ^ k)
          (𝓝 0) (𝓝 (γ i : ℂ)) := by
        have h1 : Tendsto (fun t : ℂ ↦ ∑ k ∈ Finset.range (γ i), (ψ t) ^ k)
            (𝓝 0) (𝓝 (∑ _k ∈ Finset.range (γ i), (1 : ℂ))) :=
          tendsto_finsetSum _ fun k _ ↦ by simpa [hψ_val] using (hψ_cont.tendsto.pow k)
        simpa [Finset.sum_const, Finset.card_range] using h1
      have hPhi_c : Tendsto (fun t : ℂ ↦ multitypeComplexPGF ζ i (s_U (ψ t, t))) (𝓝 0) (𝓝 1) := by
        have hs0 : s_U (ψ 0, 0) = ones := by rw [hψ_val, hsU_one]
        have hcont := (hPhi_diff i ones hones_norm).continuousAt.comp_of_eq hs_cont hs0
        simpa [Function.comp_def, hs0, ones, multitypeComplexPGF_one_eq_one] using hcont.tendsto
      exact (tendsto_const_nhds.mul hpoly).mul hPhi_c
    have hA_eq : ∑ i : ι, (l i : ℂ) * (γ i : ℂ) * 1 = (A : ℂ) := by
      simp only [mul_one, A]; push_cast; rfl
    rwa [hA_eq] at hQ_t
  have h1sub_lim : Tendsto (fun t : ℂ ↦ (1 - ψ t) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (((B / A : ℝ) : ℂ))) := by
    have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
    have hQ_ne : ∀ᶠ t : ℂ in 𝓝[≠] 0, Q t ≠ 0 :=
      nhdsWithin_le_nhds (hQ_lim.eventually_ne hA_ne)
    have hdiv : Tendsto (fun t : ℂ ↦ -(Ψ (s_U (ψ t, t)) / t ^ 2) / Q t)
        (𝓝[≠] 0) (𝓝 (-(-(B : ℂ)) / (A : ℂ))) :=
      hΨ_lim.neg.div (hQ_lim.mono_left nhdsWithin_le_nhds) hA_ne
    have hval : -(-(B : ℂ)) / (A : ℂ) = ((B / A : ℝ) : ℂ) := by push_cast; ring
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hψ_sol, hQ_ne] with t ht hQt
    have hsp := hg_split t (ψ t)
    rw [ht] at hsp
    have hfac : ∑ i : ι, (l i : ℂ) * (1 - (ψ t) ^ (γ i)) *
        multitypeComplexPGF ζ i (s_U (ψ t, t)) = (1 - ψ t) * Q t := by
      simp only [Q]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgeom : (1 - ψ t) * ∑ k ∈ Finset.range (γ i), (ψ t) ^ k = 1 - (ψ t) ^ (γ i) := by
        simpa [mul_comm] using geom_sum_mul_neg (ψ t) (γ i)
      calc (l i : ℂ) * (1 - (ψ t) ^ (γ i)) * multitypeComplexPGF ζ i (s_U (ψ t, t))
          = (l i : ℂ) * ((1 - ψ t) * ∑ k ∈ Finset.range (γ i), (ψ t) ^ k) *
              multitypeComplexPGF ζ i (s_U (ψ t, t)) := by rw [hgeom]
        _ = (1 - ψ t) * ((l i : ℂ) * (∑ k ∈ Finset.range (γ i), (ψ t) ^ k) *
              multitypeComplexPGF ζ i (s_U (ψ t, t))) := by ring
    rw [hfac] at hsp
    have hΨ_eq : -Ψ (s_U (ψ t, t)) = (1 - ψ t) * Q t := by linear_combination hsp
    rw [← neg_div, div_div, hΨ_eq, mul_div_mul_right _ _ hQt]
  -- Package uniqueness near `(1, ones)`.
  have huniq : ∀ᶠ p : ℂ × (ι → ℂ) in 𝓝 ((1 : ℂ), ones),
      (∀ i, p.2 i = p.1 ^ (γ i) * multitypeComplexPGF ζ i p.2) →
        let t := ∑ i : ι, (l i : ℂ) * (1 - p.2 i)
        ψ t = p.1 ∧ s_U (p.1, t) = p.2 := by
    have ht_cont : Continuous (fun p : ℂ × (ι → ℂ) ↦ φ_l (ones - p.2)) :=
      φ_l.continuous.comp (continuous_const.sub continuous_snd)
    have hu_cont : Continuous (fun p : ℂ × (ι → ℂ) ↦ P_H (p.2 - ones)) :=
      P_H.continuous.comp (continuous_snd.sub continuous_const)
    have h1 : ContinuousAt (fun p : ℂ × (ι → ℂ) ↦
        ((p.1, φ_l (ones - p.2)), P_H (p.2 - ones))) (1, ones) :=
      ((continuous_fst.prodMk ht_cont).prodMk hu_cont).continuousAt
    have h1_val : (((1 : ℂ), φ_l (ones - ones)), P_H (ones - ones)) = ((1, 0), 0) := by simp
    have hev1 := (h1_val ▸ h1.tendsto).eventually hU_uniq
    have h2 : ContinuousAt (fun p : ℂ × (ι → ℂ) ↦ (φ_l (ones - p.2), p.1)) (1, ones) :=
      (ht_cont.prodMk continuous_fst).continuousAt
    have h2_val : (φ_l (ones - ones), (1 : ℂ)) = (0, 1) := by simp
    have hev2 := (h2_val ▸ h2.tendsto).eventually hψ_uniq
    filter_upwards [hev1, hev2] with p hpU hpψ hpF
    have hFp : F p = 0 := by ext i; exact sub_eq_zero.mpr (hpF i)
    have hp_decomp : ones - (φ_l (ones - p.2)) • rC + (P_H (p.2 - ones)).1 = p.2 := by
      have hd := hdecomp (p.2 - ones)
      have hneg : φ_l (p.2 - ones) = -φ_l (ones - p.2) := by rw [← map_neg, neg_sub]
      rw [hneg, neg_smul] at hd
      have hadd := congrArg (ones + ·) hd
      simpa [sub_eq_add_neg, add_assoc] using hadd
    have hGHp : G_H ((p.1, φ_l (ones - p.2)), P_H (p.2 - ones)) = 0 := by
      dsimp only [G_H, s_param]
      rw [hp_decomp, Prod.eta, hFp, map_zero]
    have hu_eq : U (p.1, φ_l (ones - p.2)) = P_H (p.2 - ones) := hpU.mp hGHp
    have hs_eq : s_U (p.1, φ_l (ones - p.2)) = p.2 := by
      simp only [s_U, hu_eq, hp_decomp]
    have hgp : g (φ_l (ones - p.2), p.1) = 0 := by
      dsimp only [g]
      rw [hs_eq, Prod.eta, hFp, map_zero]
    have hψ_eq : ψ (φ_l (ones - p.2)) = p.1 := hpψ.mp hgp
    have ht_eq : φ_l (ones - p.2) = ∑ i : ι, (l i : ℂ) * (1 - p.2 i) := by
      rw [hφ_l_apply]; rfl
    rw [ht_eq] at hψ_eq hs_eq
    exact ⟨hψ_eq, hs_eq⟩
  refine ⟨l, s_U, ψ, B / A, hl_pos, div_pos hB_pos hA_pos, hsU_ana_ev.self_of_nhds,
    hsU_one, ?_, hψ_ana, hψ_val, hψ_deriv0, h1sub_lim, huniq⟩
  ext i; exact congrFun hsU_fderiv_01 i

/-- **Square-root Puiseux expansion at $z = 1$**: for a critical, irreducible, nondegenerate
multitype Bienaymé–Galton–Watson tree with small exponential moments and nontrivial weight vector
$\gamma \not\equiv 0$, there exist $\kappa > 0$ and a function $Y : \mathbb{C} \to (\iota \to
\mathbb{C})$ analytic at $0$ with $Y_i(0) = 1$, $Y_i'(0) = -\kappa r_i$, and
$y_i(z) = Y_i(\sqrt{1 - z})$ for all $z$ near $1$ with $\|z\| \le 1$. -/
theorem exists_sqrt_puiseux_progenyGenFun
    {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (hexp : HasSmallExpMomentsMultitype ζ) (γ : ι → ℕ) (hγ : ∃ l : ι, 0 < γ l) :
    ∃ (κ : ℝ) (Y : ℂ → ι → ℂ), 0 < κ ∧ AnalyticAt ℂ Y 0 ∧
      (∀ i, Y 0 i = 1) ∧
      (∀ i, deriv (fun w ↦ Y w i) 0 = -((κ * multitypeRightPerronVec ζ i : ℝ) : ℂ)) ∧
      (∀ᶠ z : ℂ in 𝓝 (1 : ℂ), ‖z‖ ≤ 1 →
        ∀ i, progenyGenFun ζ γ i z = Y (Complex.sqrt (1 - z)) i) := by
  obtain ⟨l, s_U, ψ, c_quad, hl_pos, hc_pos, hsU_ana, hsU_one, hsU_fderiv_01,
    hψ_ana, hψ_val, hψ_deriv0, h1sub_lim, huniq⟩ :=
    exists_lyapunov_schmidt_bifurcation ζ hnondeg hcrit hirr hexp γ hγ
  set r : ι → ℝ := multitypeRightPerronVec ζ
  -- Factor `1 - ψ t = t^2 * h t`, define `W t = t * √(h t)`, and invert `W` to `τ`.
  let f_ψ : ℂ → ℂ := fun t ↦ 1 - ψ t
  have hfψ_ana : AnalyticAt ℂ f_ψ 0 := AnalyticAt.sub analyticAt_const hψ_ana
  have hfψ_0 : f_ψ 0 = 0 := by simp [f_ψ, hψ_val]
  have hfψ_d0 : deriv f_ψ 0 = 0 := by
    have h1 : HasDerivAt f_ψ (0 - deriv ψ 0) 0 :=
      (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub hψ_ana.differentiableAt.hasDerivAt
    rw [hψ_deriv0, sub_zero] at h1; exact h1.deriv
  let h : ℂ → ℂ := dslope (dslope f_ψ 0) 0
  have hh_ana : AnalyticAt ℂ h 0 := (hfψ_ana.dslope 0).dslope 0
  have hh_eq : ∀ t : ℂ, 1 - ψ t = t ^ 2 * h t := fun t ↦ by
    have h1 : (t - 0) • dslope f_ψ 0 t = f_ψ t := by
      simpa [hfψ_0] using sub_smul_dslope_of_zero hfψ_0 t
    have hd0 : dslope f_ψ 0 0 = 0 := by rw [dslope_same, hfψ_d0]
    have h2 : (t - 0) • h t = dslope f_ψ 0 t := by
      simpa [h, hd0] using sub_smul_dslope_of_zero hd0 t
    have h3 : t ^ 2 * h t = f_ψ t := by
      rw [← h1, ← h2, sub_zero, smul_eq_mul, smul_eq_mul]; ring
    exact h3.symm
  have hh_0 : h 0 = (c_quad : ℂ) := by
    have hlim1 : Tendsto h (𝓝[≠] 0) (𝓝 (h 0)) :=
      hh_ana.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto h (𝓝[≠] 0) (𝓝 (c_quad : ℂ)) := by
      refine h1sub_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hh_eq t, mul_div_cancel_left₀ _ (pow_ne_zero 2 ht)]
    exact tendsto_nhds_unique hlim1 hlim2
  have hh0_slit : h 0 ∈ Complex.slitPlane := by
    rw [hh_0, Complex.mem_slitPlane_iff]
    exact Or.inl (by simp [hc_pos])
  let W : ℂ → ℂ := fun t ↦ t * Complex.sqrt (h t)
  have hW_ana : AnalyticAt ℂ W 0 :=
    AnalyticAt.mul analyticAt_id ((analyticAt_complex_sqrt hh0_slit).comp hh_ana)
  have hW_0 : W 0 = 0 := by simp [W]
  have hW_sq : ∀ t : ℂ, (W t) ^ 2 = 1 - ψ t := fun t ↦ by
    simp only [W, mul_pow, Complex.sq_sqrt, hh_eq]
  have hW_deriv0 : deriv W 0 = ((Real.sqrt c_quad : ℝ) : ℂ) := by
    have hsq_diff : DifferentiableAt ℂ (fun t : ℂ ↦ Complex.sqrt (h t)) 0 :=
      ((analyticAt_complex_sqrt hh0_slit).comp hh_ana).differentiableAt
    have hd : HasDerivAt W (1 * Complex.sqrt (h 0) + 0 * deriv (fun t ↦ Complex.sqrt (h t)) 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).fun_mul hsq_diff.hasDerivAt
    rw [hd.deriv, one_mul, zero_mul, add_zero, hh_0, complex_sqrt_ofReal_pos hc_pos.le]
  let GW : ℂ × ℂ → ℂ := fun p ↦ W p.2 - p.1
  have hGW_diff : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), DifferentiableAt ℂ GW p := by
    filter_upwards [continuousAt_snd.eventually hW_ana.eventually_analyticAt] with p hp
    exact (hp.differentiableAt.comp p differentiableAt_snd).fun_sub differentiableAt_fst
  have hGW_inv : (fderiv ℂ GW (0, 0) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    have hcomp : HasDerivAt (fun t : ℂ ↦ GW (0, t))
        ((fderiv ℂ GW (0, 0) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) 1) 0 := by
      have hinr : HasFDerivAt (fun t : ℂ ↦ ((0 : ℂ), t)) (ContinuousLinearMap.inr ℂ ℂ ℂ) 0 :=
        (hasFDerivAt_const (0 : ℂ) (0 : ℂ)).prodMk (hasFDerivAt_id (0 : ℂ))
      simpa [Function.comp_def] using
        ((hGW_diff.self_of_nhds.hasFDerivAt).comp (0 : ℂ) hinr).hasDerivAt
    have hdirect : HasDerivAt (fun t : ℂ ↦ GW (0, t)) ((Real.sqrt c_quad : ℝ) : ℂ) 0 := by
      simpa [GW, hW_deriv0] using hW_ana.differentiableAt.hasDerivAt
    have hval := hcomp.unique hdirect
    have hne_sq : ((Real.sqrt c_quad : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc_pos).ne'
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ
      (Units.mk0 ((Real.sqrt c_quad : ℝ) : ℂ) hne_sq), ?_⟩
    ext; simp [hval]
  obtain ⟨τ_raw, hτ_ana_raw, hτ_val_raw, hτ_sol_raw, hτ_uniq_raw⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt hGW_diff hGW_inv
  have hGW0 : GW (0, 0) = 0 := by simp [GW, hW_0]
  rw [hGW0] at hτ_ana_raw hτ_val_raw hτ_sol_raw hτ_uniq_raw
  let τ : ℂ → ℂ := fun w ↦ τ_raw (w, 0)
  have hτ_ana : AnalyticAt ℂ τ 0 := by
    have hpair : AnalyticAt ℂ (fun w : ℂ ↦ (w, (0 : ℂ))) 0 :=
      AnalyticAt.prod analyticAt_id analyticAt_const
    exact hτ_ana_raw.self_of_nhds.comp_of_eq hpair (by simp)
  have hτ_val : τ 0 = 0 := hτ_val_raw
  have hτ_sol : ∀ᶠ w : ℂ in 𝓝 0, W (τ w) = w := by
    have hcont : ContinuousAt (fun w : ℂ ↦ (w, (0 : ℂ))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually hτ_sol_raw] with w hw
    exact sub_eq_zero.mp hw
  have hτ_uniq : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), W p.2 = p.1 ↔ τ p.1 = p.2 := by
    have hcont : ContinuousAt (fun p : ℂ × ℂ ↦ (p, (0 : ℂ))) (0, 0) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually hτ_uniq_raw] with p hp
    simpa [GW, sub_eq_zero] using hp
  set κ : ℝ := Real.sqrt c_quad⁻¹
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (inv_pos.mpr hc_pos)
  have hτ_deriv0 : deriv τ 0 = (κ : ℂ) := by
    have hcomp : HasDerivAt (fun w : ℂ ↦ W (τ w)) (deriv W 0 * deriv τ 0) 0 := by
      have hW_at : HasDerivAt W (deriv W 0) (τ 0) := by
        rw [hτ_val]; exact hW_ana.differentiableAt.hasDerivAt
      simpa [Function.comp_def] using hW_at.comp 0 hτ_ana.differentiableAt.hasDerivAt
    have hid : HasDerivAt (fun w : ℂ ↦ W (τ w)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hτ_sol
    have heq : ((Real.sqrt c_quad : ℝ) : ℂ) * deriv τ 0 = 1 := by
      rw [← hW_deriv0]; exact hcomp.unique hid
    have hprod : ((Real.sqrt c_quad : ℝ) : ℂ) * (κ : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
        Real.sqrt_one, Complex.ofReal_one]
    have hne_sq : ((Real.sqrt c_quad : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc_pos).ne'
    exact mul_left_cancel₀ hne_sq (heq.trans hprod.symm)
  -- Define `Y w = s_U (1 - w^2, τ w)` and verify its analyticity, value, and derivative.
  let Y : ℂ → ι → ℂ := fun w ↦ s_U (1 - w ^ 2, τ w)
  have hY_ana : AnalyticAt ℂ Y 0 := by
    have hpair : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w ^ 2, τ w)) 0 :=
      (AnalyticAt.sub analyticAt_const (AnalyticAt.pow analyticAt_id 2)).prod hτ_ana
    have h0 : (1 - (0 : ℂ) ^ 2, τ 0) = (1, 0) := by simp [hτ_val]
    exact hsU_ana.comp_of_eq hpair h0
  have hY_0 : ∀ i, Y 0 i = 1 := fun i ↦ by
    have h0 : Y 0 = fun _ ↦ 1 := by simp [Y, hτ_val, hsU_one]
    simp [h0]
  have hY_deriv : ∀ i, deriv (fun w : ℂ ↦ Y w i) 0 = -((κ * r i : ℝ) : ℂ) := fun i ↦ by
    have hpair : HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2, τ w)) (0, (κ : ℂ)) 0 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) 0 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_pow 2 (0 : ℂ))
      have h2 : HasDerivAt τ (κ : ℂ) 0 := hτ_deriv0 ▸ hτ_ana.differentiableAt.hasDerivAt
      exact HasDerivAt.prodMk h1 h2
    have h0 : (1 - (0 : ℂ) ^ 2, τ 0) = (1, 0) := by simp [hτ_val]
    have hsU_at : HasFDerivAt s_U (fderiv ℂ s_U (1, 0)) (1 - (0 : ℂ) ^ 2, τ 0) := by
      rw [h0]; exact hsU_ana.differentiableAt.hasFDerivAt
    have hY_d : HasDerivAt Y (fderiv ℂ s_U (1, 0) (0, (κ : ℂ))) 0 := by
      simpa [Y, Function.comp_def] using hsU_at.comp_hasDerivAt 0 hpair
    have hval : fderiv ℂ s_U (1, 0) (0, (κ : ℂ)) = (κ : ℂ) • (fun j ↦ -(r j : ℂ)) := by
      have hsmul : ((0 : ℂ), (κ : ℂ)) = (κ : ℂ) • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
      rw [hsmul, map_smul, hsU_fderiv_01]
    have hproj : HasFDerivAt (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) (Y 0) :=
      ContinuousLinearMap.hasFDerivAt _
    have hi_d : HasDerivAt (fun w : ℂ ↦ Y w i) (-((κ * r i : ℝ) : ℂ)) 0 := by
      have hc := hproj.comp_hasDerivAt 0 hY_d
      rw [hval] at hc
      simpa [Function.comp_def, Complex.ofReal_mul] using hc
    exact hi_d.deriv
  -- Identify `y z = Y (√(1 - z))` for `‖z‖ ≤ 1` near `z = 1`.
  refine ⟨κ, Y, hκ_pos, hY_ana, hY_0, hY_deriv, ?_⟩
  let y : ℂ → ι → ℂ := fun z i ↦ progenyGenFun ζ γ i z
  have hy_one : y 1 = fun _ ↦ 1 := by
    ext i; exact progenyGenFun_one_eq_one ζ hnondeg hcrit hirr γ i
  have hy_cwa : ContinuousWithinAt y (Metric.closedBall (0 : ℂ) 1) 1 := by
    have hcont_on : ContinuousOn y (Metric.closedBall (0 : ℂ) 1) :=
      continuousOn_pi.mpr fun i ↦ continuousOn_progenyGenFun ζ γ i
    exact hcont_on 1 (by simp [Metric.mem_closedBall])
  let t_y : ℂ → ℂ := fun z ↦ ∑ i : ι, (l i : ℂ) * (1 - y z i)
  have hty_one : t_y 1 = 0 := by simp [t_y, hy_one]
  have hty_on : ContinuousOn t_y (Metric.closedBall (0 : ℂ) 1) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_const.mul (continuousOn_const.sub (continuousOn_progenyGenFun ζ γ i))
  have hty_cwa : ContinuousWithinAt t_y (Metric.closedBall (0 : ℂ) 1) 1 :=
    hty_on 1 (by simp [Metric.mem_closedBall])
  have hW_cont_ev : ∀ᶠ t : ℂ in 𝓝 0, ContinuousAt W t :=
    hW_ana.eventually_analyticAt.mono fun _ ht ↦ ht.continuousAt
  have hh_re_ev : ∀ᶠ t : ℂ in 𝓝 0, 0 < (Complex.sqrt (h t)).re := by
    have hcont : ContinuousAt (fun t ↦ (Complex.sqrt (h t)).re) 0 :=
      Complex.continuous_re.continuousAt.comp
        ((analyticAt_complex_sqrt hh0_slit).comp hh_ana).continuousAt
    have hpos0 : 0 < (Complex.sqrt (h 0)).re := (Complex.sqrt_re_pos_iff _).mpr hh0_slit
    exact hcont.eventually (Ioi_mem_nhds hpos0)
  have hev_uniq : ∀ᶠ z : ℂ in 𝓝[Metric.closedBall (0 : ℂ) 1] 1,
      (∀ i, y z i = z ^ (γ i) * multitypeComplexPGF ζ i (y z)) →
        ψ (t_y z) = z ∧ s_U (z, t_y z) = y z := by
    have hc : ContinuousWithinAt (fun z ↦ (z, y z)) (Metric.closedBall (0 : ℂ) 1) 1 :=
      continuousWithinAt_id.prodMk hy_cwa
    have h0 : ((1 : ℂ), y 1) = (1, fun _ ↦ 1) := by simp [hy_one]
    exact (h0 ▸ hc.tendsto).eventually huniq
  have hev_τ : ∀ᶠ z : ℂ in 𝓝[Metric.closedBall (0 : ℂ) 1] 1,
      W (t_y z) = Complex.sqrt (1 - z) ↔ τ (Complex.sqrt (1 - z)) = t_y z := by
    have hsq_cwa : ContinuousWithinAt (fun z : ℂ ↦ Complex.sqrt (1 - z))
        (Metric.closedBall (0 : ℂ) 1) 1 := by
      have hcont : ContinuousAt (fun z : ℂ ↦ Complex.sqrt (1 - z)) 1 :=
        (Complex.continuousAt_sqrt (z := (0 : ℂ)) (Or.inl (by simp))).comp_of_eq
          (continuousAt_const.sub continuousAt_id) (by simp)
      exact hcont.continuousWithinAt
    have hc : ContinuousWithinAt (fun z ↦ (Complex.sqrt (1 - z), t_y z))
        (Metric.closedBall (0 : ℂ) 1) 1 :=
      hsq_cwa.prodMk hty_cwa
    have h0 : (Complex.sqrt (1 - (1 : ℂ)), t_y 1) = (0, 0) := by simp [hty_one]
    exact (h0 ▸ hc.tendsto).eventually hτ_uniq
  have hev_W : ∀ᶠ z : ℂ in 𝓝[Metric.closedBall (0 : ℂ) 1] 1,
      ContinuousAt W (t_y z) ∧ 0 < (Complex.sqrt (h (t_y z))).re :=
    (hty_one ▸ hty_cwa.tendsto).eventually (hW_cont_ev.and hh_re_ev)
  have hev_all := hev_uniq.and (hev_τ.and hev_W)
  rw [eventually_nhdsWithin_iff] at hev_all
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hev_all
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_half : δ' ≤ 1 / 2 := min_le_right _ _
  let D : Set ℂ := Metric.closedBall (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) δ' ∩ {z : ℂ | z.re < 1}
  have hD_sub : ∀ z ∈ D,
      ((∀ i, y z i = z ^ (γ i) * multitypeComplexPGF ζ i (y z)) →
        ψ (t_y z) = z ∧ s_U (z, t_y z) = y z) ∧
      (W (t_y z) = Complex.sqrt (1 - z) ↔ τ (Complex.sqrt (1 - z)) = t_y z) ∧
      ContinuousAt W (t_y z) ∧ 0 < (Complex.sqrt (h (t_y z))).re := fun z hz ↦
    hδ_sub (Metric.ball_subset_ball hδ'_le hz.1.2) hz.1.1
  have huniq_on_D : ∀ z ∈ D, ψ (t_y z) = z ∧ s_U (z, t_y z) = y z := fun z hz ↦
    (hD_sub z hz).1 fun i ↦
      progenyGenFun_eq_pow_mul_complexPGF ζ γ i (by simpa [Metric.mem_closedBall] using hz.1.1)
  -- Prove `W (t_y z) = Complex.sqrt (1 - z)` on `D` via `IsPreconnected.eq_of_sq_eq`.
  have hW_eq_sqrt_D : Set.EqOn (fun z ↦ W (t_y z)) (fun z ↦ Complex.sqrt (1 - z)) D := by
    have hconn : IsPreconnected D := isPreconnected_closedBall_inter_ball_re_lt_one δ'
    have hcont_W : ContinuousOn (fun z ↦ W (t_y z)) D := fun z hz ↦
      (hD_sub z hz).2.2.1.comp_continuousWithinAt ((hty_on z hz.1.1).mono fun _ hx ↦ hx.1.1)
    have hcont_sq : ContinuousOn (fun z ↦ Complex.sqrt (1 - z)) D := fun z hz ↦ by
      have hre : 0 < (1 - z).re := by simp [sub_pos.mpr hz.2]
      exact (Complex.continuousAt_sqrt (Or.inl hre.le)).comp_continuousWithinAt
        (continuousWithinAt_const.sub continuousWithinAt_id)
    have hsq_eq : Set.EqOn ((fun z ↦ W (t_y z)) ^ 2) ((fun z ↦ Complex.sqrt (1 - z)) ^ 2) D :=
      fun z hz ↦ by simp only [Pi.pow_apply, hW_sq, Complex.sq_sqrt, (huniq_on_D z hz).1]
    have hne0 : ∀ {z : ℂ}, z ∈ D → Complex.sqrt (1 - z) ≠ 0 := fun {z} hz ↦ by
      rw [ne_eq, Complex.sqrt_eq_zero_iff, sub_eq_zero]
      intro h; subst h; exact lt_irrefl 1 (by simpa using hz.2)
    -- Test point `x₀ = 1 - δ' / 2 ∈ D` where `t_y x₀` is a nonnegative real number.
    let ε : ℝ := δ' / 2
    have hε_pos : 0 < ε := by positivity
    let x₀ : ℂ := ((1 - ε : ℝ) : ℂ)
    have hx₀_D : x₀ ∈ D := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (by dsimp only [ε]; linarith)]
        dsimp only [ε]; linarith
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : x₀ - 1 = ((-ε : ℝ) : ℂ) := by dsimp [x₀]; push_cast; ring
        rw [hsub, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
        dsimp only [ε]; linarith
      · change x₀.re < 1; simp only [x₀, Complex.ofReal_re]; linarith
    have hx₀_eq : W (t_y x₀) = Complex.sqrt (1 - x₀) := by
      have hsq : (W (t_y x₀)) ^ 2 = (Complex.sqrt (1 - x₀)) ^ 2 := hsq_eq hx₀_D
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact h
      · exfalso
        have h1sub_x0 : 1 - x₀ = (ε : ℂ) := by dsimp [x₀]; push_cast; ring
        have hsq_pos : 0 < (Complex.sqrt (1 - x₀)).re := by
          rw [h1sub_x0, complex_sqrt_ofReal_pos hε_pos.le, Complex.ofReal_re]
          exact Real.sqrt_pos.mpr hε_pos
        have hy_real : ∀ i, ∃ v : ℝ, v ≤ 1 ∧ y x₀ i = (v : ℂ) := fun i ↦ by
          refine ⟨∑' q : ℕ, weightedProgenyProb ζ γ i q * (1 - ε) ^ q, ?_, ?_⟩
          · have hle : ∀ q : ℕ, weightedProgenyProb ζ γ i q * (1 - ε) ^ q ≤
                weightedProgenyProb ζ γ i q := fun q ↦
              mul_le_of_le_one_right (weightedProgenyProb_nonneg ζ γ i q)
                (pow_le_one₀ (by dsimp only [ε]; linarith) (by linarith))
            have hsum_q : Summable fun q : ℕ ↦ weightedProgenyProb ζ γ i q * (1 - ε) ^ q :=
              Summable.of_nonneg_of_le (fun q ↦ mul_nonneg (weightedProgenyProb_nonneg ζ γ i q)
                (pow_nonneg (by dsimp only [ε]; linarith) q)) hle
                (summable_weightedProgenyProb ζ γ i)
            calc ∑' q : ℕ, weightedProgenyProb ζ γ i q * (1 - ε) ^ q
                ≤ ∑' q : ℕ, weightedProgenyProb ζ γ i q :=
                  hsum_q.tsum_le_tsum hle (summable_weightedProgenyProb ζ γ i)
              _ = 1 := (hasSum_weightedProgenyProb_one ζ hnondeg hcrit hirr γ i).tsum_eq
          · rw [show y x₀ i = ∑' q : ℕ, (weightedProgenyProb ζ γ i q : ℂ) * x₀ ^ q from
              progenyGenFun_def ζ γ i x₀, Complex.ofReal_tsum]
            exact tsum_congr fun q ↦ by simp [x₀]
        choose v hv_le hv_eq using hy_real
        let t_real : ℝ := ∑ i : ι, l i * (1 - v i)
        have ht_real_nn : 0 ≤ t_real :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hl_pos i).le (sub_nonneg.mpr (hv_le i))
        have hty_real : t_y x₀ = (t_real : ℂ) := by
          simp only [t_y, hv_eq, t_real]; push_cast; rfl
        have hW_re_nn : 0 ≤ (W (t_y x₀)).re := by
          simp only [W, hty_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          have hsh_pos := (hD_sub x₀ hx₀_D).2.2.2
          rw [hty_real] at hsh_pos
          exact mul_nonneg ht_real_nn hsh_pos.le
        rw [h, Complex.neg_re] at hW_re_nn
        linarith
    exact hconn.eq_of_sq_eq hcont_W hcont_sq hsq_eq hne0 hx₀_D hx₀_eq
  -- Conclude on `Metric.ball 1 δ'`.
  filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hδ'_pos] with z hz hz_norm
  by_cases hz1 : z = 1
  · subst hz1; intro i
    rw [sub_self, Complex.sqrt_zero, hY_0 i]
    exact progenyGenFun_one_eq_one ζ hnondeg hcrit hirr γ i
  · have hz_D : z ∈ D := ⟨⟨by simpa [Metric.mem_closedBall] using hz_norm, hz⟩,
      complex_re_lt_one_of_norm_le_one_of_ne_one hz_norm hz1⟩
    have hW_eq : W (t_y z) = Complex.sqrt (1 - z) := hW_eq_sqrt_D hz_D
    have hτ_eq : τ (Complex.sqrt (1 - z)) = t_y z := (hD_sub z hz_D).2.1.mp hW_eq
    have hs_eq : s_U (z, t_y z) = y z := (huniq_on_D z hz_D).2
    have h1sub : 1 - (Complex.sqrt (1 - z)) ^ 2 = z := by rw [Complex.sq_sqrt]; ring
    intro i
    change y z i = Y (Complex.sqrt (1 - z)) i
    simp only [Y, h1sub, hτ_eq, hs_eq]

end SqrtPuiseux

/-! ### 3. Periodic local asymptotic for weighted total progeny (Stephenson, Lemma 2.2) -/

section PeriodicAsymptotic

private lemma progenyGenFun_eq_periodic_tsum {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) {d a₀ : ℕ} (hd : 0 < d)
    (hzero : ∀ q, q % d ≠ a₀ → weightedProgenyProb ζ γ i q = 0)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    progenyGenFun ζ γ i z =
      z ^ a₀ * ∑' m : ℕ, (weightedProgenyProb ζ γ i (a₀ + m * d) : ℂ) * (z ^ d) ^ m := by
  let g : ℕ → ℂ := fun q ↦ (weightedProgenyProb ζ γ i q : ℂ) * z ^ q
  have hsum_g : Summable g := summable_progenyGenFun ζ γ i hz
  have hsupp : Function.support g ⊆ Set.range (fun m : ℕ ↦ a₀ + m * d) := by
    intro q hq
    have hmod : q % d = a₀ := by
      by_contra hne
      apply hq
      simp [g, hzero q hne]
    refine ⟨q / d, ?_⟩
    have := Nat.mod_add_div q d
    rw [hmod, mul_comm] at this
    exact this
  have hinj : Function.Injective (fun m : ℕ ↦ a₀ + m * d) := by
    intro m₁ m₂ h
    dsimp only at h
    have h1 : m₁ * d = m₂ * d := by omega
    exact mul_right_cancel₀ hd.ne' h1
  rw [progenyGenFun_def, ← tsum_mul_left]
  change ∑' q : ℕ, g q = _
  rw [← tsum_subtype_eq_of_support_subset hsupp, tsum_range g hinj]
  refine tsum_congr fun m ↦ ?_
  dsimp only [g]
  rw [pow_add, pow_mul]; ring

private lemma hasSum_periodic_weightedProgenyProb_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (γ : ι → ℕ) (i : ι) {d a₀ : ℕ} (hd : 0 < d)
    (hzero : ∀ q, q % d ≠ a₀ → weightedProgenyProb ζ γ i q = 0) :
    ∑' m : ℕ, (weightedProgenyProb ζ γ i (a₀ + m * d) : ℂ) = 1 := by
  have h := progenyGenFun_eq_periodic_tsum ζ γ i hd hzero (z := 1) (by simp)
  rw [progenyGenFun_one_eq_one ζ hnondeg hcrit hirr γ i] at h
  simpa using h.symm

/-- **Stephenson (2018), Lemma 2.2**: For a critical, irreducible, nondegenerate multitype
Bienaymé–Galton–Watson tree with small exponential moments and nontrivial weight vector
$\gamma \not\equiv 0$, there exist a common span $d \ge 1$, residues $a : \iota \to \mathbb{N}$,
and a constant $C > 0$ independent of the root type $i$ such that $p_i(q) = 0$ whenever
$q \not\equiv a_i \pmod{d}$ and
$q^{3/2} p_i(q) \to C r_i$ as $q \to \infty$ along $q \equiv a_i \pmod{d}$. -/
theorem exists_periodic_asymptotic_weightedProgenyProb
    {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (hexp : HasSmallExpMomentsMultitype ζ) (γ : ι → ℕ) (hγ : ∃ l : ι, 0 < γ l) :
    ∃ (d : ℕ) (a : ι → ℕ) (C : ℝ), 0 < d ∧ 0 < C ∧
      (∀ i q, q % d ≠ a i % d → weightedProgenyProb ζ γ i q = 0) ∧
      (∀ i, Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (3 / 2 : ℝ) * weightedProgenyProb ζ γ i q)
        (atTop ⊓ 𝓟 {q : ℕ | q % d = a i % d})
        (𝓝 (C * multitypeRightPerronVec ζ i))) := by
  obtain ⟨d, a, hd_pos, _, hzero, hgen⟩ :=
    exists_common_span_weightedProgenyProb ζ hnondeg hcrit hirr γ hγ
  obtain ⟨κ, Y, hκ_pos, hY_ana, hY0, hY', hY_eq⟩ :=
    exists_sqrt_puiseux_progenyGenFun ζ hnondeg hcrit hirr hexp γ hγ
  let C : ℝ := (d : ℝ) * κ / (2 * Real.sqrt Real.pi)
  have hC_pos : 0 < C := by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  refine ⟨d, a, C, hd_pos, hC_pos, hzero, fun i ↦ ?_⟩
  let a₀ : ℕ := a i % d
  have hzero_i : ∀ q, q % d ≠ a₀ → weightedProgenyProb ζ γ i q = 0 := hzero i
  let c : ℕ → ℝ := fun m ↦ weightedProgenyProb ζ γ i (a₀ + m * d)
  have hc_nn : ∀ m, 0 ≤ c m := fun m ↦ weightedProgenyProb_nonneg ζ γ i _
  have hc_sum : Summable fun m : ℕ ↦ ‖c m‖ := by
    have hinj : Function.Injective (fun m : ℕ ↦ a₀ + m * d) := by
      intro m₁ m₂ h
      dsimp only at h
      have h1 : m₁ * d = m₂ * d := by omega
      exact mul_right_cancel₀ hd_pos.ne' h1
    have h1 : Summable c := (summable_weightedProgenyProb ζ γ i).comp_injective hinj
    exact h1.congr fun m ↦ (Real.norm_of_nonneg (hc_nn m)).symm
  -- Step 1: Analytic continuation of `∑ c_m u^m` away from `u = 1`.
  have haway : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, θ ≠ 0 →
      ∃ F : ℂ → ℂ, (∀ᶠ u in 𝓝 (Complex.exp (θ * Complex.I)), DifferentiableAt ℂ F u) ∧
        ∀ᶠ u in 𝓝 (Complex.exp (θ * Complex.I)), ‖u‖ ≤ 1 →
          F u = ∑' m : ℕ, (c m : ℂ) * u ^ m := by
    intro θ hθ_mem hθ_ne
    let u₀ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let z₀ : ℂ := Complex.exp (((θ / (d : ℝ) : ℝ) : ℂ) * Complex.I)
    have hz₀_norm : ‖z₀‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ / (d : ℝ))
    have hz₀_pow_eq : z₀ ^ d = u₀ := by
      dsimp only [z₀, u₀]
      rw [← Complex.exp_nat_mul]
      congr 1
      have hdR : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      push_cast; field_simp [hdR]
    have hz₀_pow_ne : z₀ ^ d ≠ 1 := by
      rw [hz₀_pow_eq]; exact complex_exp_mul_I_ne_one hθ_mem hθ_ne
    obtain ⟨Fy, hFy_diff, hFy_eq⟩ :=
      exists_analytic_continuation_progenyGenFun_of_pow_ne_one ζ hnondeg hcrit hirr hexp γ
        hgen hz₀_norm hz₀_pow_ne
    let z_loc : ℂ → ℂ := fun u ↦ z₀ * Complex.exp (Complex.log (u / u₀) / (d : ℂ))
    have hu₀_ne : u₀ ≠ 0 := Complex.exp_ne_zero _
    have hz_loc_u0 : z_loc u₀ = z₀ := by simp [z_loc, div_self hu₀_ne]
    have hdiv_slit : ∀ᶠ u : ℂ in 𝓝 u₀, u / u₀ ∈ Complex.slitPlane := by
      have hcont : ContinuousAt (fun u : ℂ ↦ u / u₀) u₀ :=
        continuousAt_id.div_const u₀
      exact hcont.eventually (Complex.isOpen_slitPlane.mem_nhds (by
        dsimp only; rw [div_self hu₀_ne]; exact Complex.one_mem_slitPlane))
    have hz_loc_diff : ∀ᶠ u : ℂ in 𝓝 u₀, DifferentiableAt ℂ z_loc u := by
      filter_upwards [hdiv_slit] with u hu
      have hdiv_d : DifferentiableAt ℂ (fun x : ℂ ↦ x / u₀) u :=
        differentiableAt_id.div_const u₀
      have hlog_d : DifferentiableAt ℂ (fun x : ℂ ↦ Complex.log (x / u₀)) u := by
        simpa [Function.comp_def] using (Complex.differentiableAt_log hu).comp u hdiv_d
      exact (differentiableAt_const z₀).mul (hlog_d.div_const (d : ℂ)).cexp
    have hz_loc_pow : ∀ᶠ u : ℂ in 𝓝 u₀, (z_loc u) ^ d = u := by
      filter_upwards [hdiv_slit] with u hu
      have hu_div_ne : u / u₀ ≠ 0 := Complex.slitPlane_ne_zero hu
      dsimp only [z_loc]
      rw [mul_pow, hz₀_pow_eq, ← Complex.exp_nat_mul]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      rw [mul_div_cancel₀ _ hdC, Complex.exp_log hu_div_ne, mul_div_cancel₀ _ hu₀_ne]
    have hz_loc_ne0 : ∀ u : ℂ, z_loc u ≠ 0 := fun u ↦
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have hz_loc_tend : Tendsto z_loc (𝓝 u₀) (𝓝 z₀) :=
      hz_loc_u0 ▸ hz_loc_diff.self_of_nhds.continuousAt.tendsto
    refine ⟨fun u ↦ ((z_loc u) ^ a₀)⁻¹ * Fy (z_loc u) i, ?_, ?_⟩
    · filter_upwards [hz_loc_diff, hz_loc_tend.eventually hFy_diff] with u hu hFy_u
      have h1 : DifferentiableAt ℂ (fun x : ℂ ↦ ((z_loc x) ^ a₀)⁻¹) u :=
        (hu.pow a₀).inv (pow_ne_zero a₀ (hz_loc_ne0 u))
      have h2 : DifferentiableAt ℂ (fun x : ℂ ↦ Fy (z_loc x) i) u :=
        ((differentiableAt_pi.mp hFy_u) i).comp u hu
      exact h1.mul h2
    · filter_upwards [hz_loc_pow, hz_loc_tend.eventually hFy_eq] with u hpow hFyeq hu1
      have hz_norm : ‖z_loc u‖ ≤ 1 := by
        have h1 : ‖z_loc u‖ ^ d ≤ 1 := by
          rw [← norm_pow, hpow]; exact hu1
        by_contra hgt; push Not at hgt
        have : 1 < ‖z_loc u‖ ^ d := one_lt_pow₀ hgt hd_pos.ne'
        linarith
      have hFy_val : Fy (z_loc u) i = progenyGenFun ζ γ i (z_loc u) :=
        congrFun (hFyeq hz_norm) i
      rw [hFy_val, progenyGenFun_eq_periodic_tsum ζ γ i hd_pos hzero_i hz_norm, hpow]
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero a₀ (hz_loc_ne0 u)), one_mul]
  -- Step 2: Square-root singularity of `∑ c_m u^m` at `u = 1`.
  let α : ℝ := κ / Real.sqrt (d : ℝ) * multitypeRightPerronVec ζ i
  have hnear : ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      H 0 = ∑' m : ℕ, (c m : ℂ) ∧ deriv H 0 = -(α : ℂ) ∧
      ∀ᶠ u in 𝓝 (1 : ℂ), ‖u‖ ≤ 1 →
        ∑' m : ℕ, (c m : ℂ) * u ^ m = H (Complex.sqrt (1 - u)) := by
    let z₁ : ℂ → ℂ := fun u ↦ Complex.exp (Complex.log u / (d : ℂ))
    have hz1_ana : AnalyticAt ℂ z₁ 1 :=
      ((AnalyticAt.clog analyticAt_id Complex.one_mem_slitPlane).div analyticAt_const
        (Nat.cast_ne_zero.mpr hd_pos.ne')).cexp
    have hz1_1 : z₁ 1 = 1 := by simp [z₁]
    have hz1_d1 : deriv z₁ 1 = 1 / (d : ℂ) := by
      have hlog : HasDerivAt Complex.log 1 1 := by
        simpa using Complex.hasDerivAt_log Complex.one_mem_slitPlane
      have hdiv : HasDerivAt (fun u : ℂ ↦ Complex.log u / (d : ℂ)) (1 / (d : ℂ)) 1 :=
        hlog.div_const (d : ℂ)
      have hexp' : HasDerivAt z₁ (Complex.exp (Complex.log 1 / (d : ℂ)) * (1 / (d : ℂ))) 1 :=
        hdiv.cexp
      simpa using hexp'.deriv
    have hz1_pow : ∀ᶠ u : ℂ in 𝓝 (1 : ℂ), (z₁ u) ^ d = u := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane] with u hu
      dsimp only [z₁]
      rw [← Complex.exp_nat_mul]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      rw [mul_div_cancel₀ _ hdC, Complex.exp_log (Complex.slitPlane_ne_zero hu)]
    let k : ℂ → ℂ := fun u ↦ -dslope (fun x ↦ 1 - z₁ x) 1 u
    have hk_ana : AnalyticAt ℂ k 1 := ((AnalyticAt.sub analyticAt_const hz1_ana).dslope 1).neg
    have hk_eq : ∀ u : ℂ, 1 - z₁ u = (1 - u) * k u := fun u ↦ by
      have h0 : (fun x ↦ 1 - z₁ x) 1 = 0 := by simp [hz1_1]
      have h1 := sub_smul_dslope_of_zero (f := fun x ↦ 1 - z₁ x) h0 u
      simp only [smul_eq_mul] at h1
      dsimp only [k]
      linear_combination h1.symm
    have hk_1 : k 1 = 1 / (d : ℂ) := by
      dsimp only [k]; rw [dslope_same]
      have h1 : HasDerivAt (fun x ↦ 1 - z₁ x) (0 - 1 / (d : ℂ)) 1 :=
        (hasDerivAt_const (1 : ℂ) (1 : ℂ)).fun_sub (hz1_d1 ▸ hz1_ana.differentiableAt.hasDerivAt)
      rw [h1.deriv]; ring
    have hk1_slit : k 1 ∈ Complex.slitPlane := by
      rw [hk_1, Complex.mem_slitPlane_iff]
      refine Or.inl ?_
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hcast : (1 / (d : ℂ)) = ((1 / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]; positivity
    let H : ℂ → ℂ := fun w ↦
      ((z₁ (1 - w ^ 2)) ^ a₀)⁻¹ * Y (w * Complex.sqrt (k (1 - w ^ 2))) i
    have h1sub_ana : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w ^ 2) 0 :=
      AnalyticAt.sub analyticAt_const (AnalyticAt.pow analyticAt_id 2)
    have h1sub_0 : (1 : ℂ) - (0 : ℂ) ^ 2 = 1 := by ring
    have hfac1_ana : AnalyticAt ℂ (fun w : ℂ ↦ ((z₁ (1 - w ^ 2)) ^ a₀)⁻¹) 0 := by
      have hz_c : AnalyticAt ℂ (fun w : ℂ ↦ z₁ (1 - w ^ 2)) 0 :=
        hz1_ana.comp_of_eq h1sub_ana h1sub_0
      exact (hz_c.pow a₀).inv (by simp [hz1_1])
    have hsqk_ana : AnalyticAt ℂ (fun w : ℂ ↦ Complex.sqrt (k (1 - w ^ 2))) 0 :=
      (analyticAt_complex_sqrt (by simpa [h1sub_0] using hk1_slit)).comp
        (hk_ana.comp_of_eq h1sub_ana h1sub_0)
    have harg_ana : AnalyticAt ℂ (fun w : ℂ ↦ w * Complex.sqrt (k (1 - w ^ 2))) 0 :=
      AnalyticAt.mul analyticAt_id hsqk_ana
    have hY_i_ana : AnalyticAt ℂ (fun w : ℂ ↦ Y w i) 0 :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).analyticAt _).comp hY_ana
    have hH_ana : AnalyticAt ℂ H 0 := by
      have h0 : (0 : ℂ) * Complex.sqrt (k (1 - (0 : ℂ) ^ 2)) = 0 := by simp
      exact hfac1_ana.mul (hY_i_ana.comp_of_eq harg_ana h0)
    have hH0 : H 0 = ∑' m : ℕ, (c m : ℂ) := by
      rw [hasSum_periodic_weightedProgenyProb_one ζ hnondeg hcrit hirr γ i hd_pos hzero_i]
      simp [H, hz1_1, hY0 i]
    have hH_deriv : deriv H 0 = -(α : ℂ) := by
      have hd_1sub : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) 0 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_pow 2 (0 : ℂ))
      have hd_fac1 : HasDerivAt (fun w : ℂ ↦ ((z₁ (1 - w ^ 2)) ^ a₀)⁻¹) 0 0 := by
        have houter : DifferentiableAt ℂ (fun u : ℂ ↦ ((z₁ u) ^ a₀)⁻¹) 1 :=
          (hz1_ana.differentiableAt.pow a₀).inv (by simp [hz1_1])
        have houter_at : HasDerivAt (fun u : ℂ ↦ ((z₁ u) ^ a₀)⁻¹)
            (deriv (fun u : ℂ ↦ ((z₁ u) ^ a₀)⁻¹) 1) (1 - (0 : ℂ) ^ 2) := by
          simpa [h1sub_0] using houter.hasDerivAt
        simpa [Function.comp_def] using houter_at.comp 0 hd_1sub
      have hd_arg : HasDerivAt (fun w : ℂ ↦ w * Complex.sqrt (k (1 - w ^ 2)))
          (Complex.sqrt (k 1)) 0 := by
        have h1 := (hasDerivAt_id (0 : ℂ)).fun_mul hsqk_ana.differentiableAt.hasDerivAt
        simpa [h1sub_0] using h1
      have hd_Y : HasDerivAt (fun w : ℂ ↦ Y (w * Complex.sqrt (k (1 - w ^ 2))) i)
          (-((κ * multitypeRightPerronVec ζ i : ℝ) : ℂ) * Complex.sqrt (k 1)) 0 := by
        have h0 : (0 : ℂ) * Complex.sqrt (k (1 - (0 : ℂ) ^ 2)) = 0 := by simp
        have hYi : HasDerivAt (fun w : ℂ ↦ Y w i)
            (-((κ * multitypeRightPerronVec ζ i : ℝ) : ℂ)) 0 :=
          hY' i ▸ hY_i_ana.differentiableAt.hasDerivAt
        have hYi_at : HasDerivAt (fun w : ℂ ↦ Y w i)
            (-((κ * multitypeRightPerronVec ζ i : ℝ) : ℂ))
            ((0 : ℂ) * Complex.sqrt (k (1 - (0 : ℂ) ^ 2))) := by
          simpa [h0] using hYi
        simpa [Function.comp_def] using hYi_at.comp 0 hd_arg
      have hd_H := hd_fac1.fun_mul hd_Y
      rw [hd_H.deriv, zero_mul, zero_add]
      have hsqk1 : Complex.sqrt (k 1) = ((Real.sqrt (d : ℝ))⁻¹ : ℂ) := by
        rw [hk_1]
        have hcast : (1 / (d : ℂ)) = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; simp
        rw [hcast, complex_sqrt_ofReal_pos (by positivity), Real.sqrt_inv, Complex.ofReal_inv]
      rw [hsqk1]
      simp only [h1sub_0, hz1_1, one_pow, inv_one, one_mul, α]
      push_cast; ring
    -- Identify `Complex.sqrt (1 - z₁ u) = Complex.sqrt (1 - u) * Complex.sqrt (k u)` near `1`.
    have hev_k_slit : ∀ᶠ u : ℂ in 𝓝 (1 : ℂ), k u ∈ Complex.slitPlane :=
      hk_ana.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hk1_slit)
    have hev_z1_Y : ∀ᶠ u : ℂ in 𝓝 (1 : ℂ), ‖z₁ u‖ ≤ 1 →
        ∀ j, progenyGenFun ζ γ j (z₁ u) = Y (Complex.sqrt (1 - z₁ u)) j :=
      (hz1_1 ▸ hz1_ana.continuousAt.tendsto).eventually hY_eq
    have hev_k_cont : ∀ᶠ u : ℂ in 𝓝 (1 : ℂ), ContinuousAt k u :=
      hk_ana.eventually_analyticAt.mono fun _ hu ↦ hu.continuousAt
    have hev_all :=
      hz1_pow.and (hev_k_slit.and (hev_z1_Y.and (hev_k_cont.and
        (hz1_ana.eventually_analyticAt.mono fun _ hu ↦ hu.continuousAt))))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hev_all
    let δ' : ℝ := min δ (1 / 2)
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
    have hδ'_le : δ' ≤ δ := min_le_left _ _
    have hδ'_half : δ' ≤ 1 / 2 := min_le_right _ _
    let D : Set ℂ := Metric.closedBall (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) δ' ∩ {u : ℂ | u.re < 1}
    have hsq_eq_D : Set.EqOn (fun u ↦ Complex.sqrt (1 - z₁ u))
        (fun u ↦ Complex.sqrt (1 - u) * Complex.sqrt (k u)) D := by
      have hconn : IsPreconnected D := isPreconnected_closedBall_inter_ball_re_lt_one δ'
      have hcont_L : ContinuousOn (fun u ↦ Complex.sqrt (1 - z₁ u)) D := by
        intro u hu
        have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hu.1.1
        have hpow := (hδ_sub (Metric.ball_subset_ball hδ'_le hu.1.2)).1
        have hz_norm : ‖z₁ u‖ ≤ 1 := by
          have h1 : ‖z₁ u‖ ^ d ≤ 1 := by rw [← norm_pow, hpow]; exact hu_norm
          by_contra hgt; push Not at hgt
          have : 1 < ‖z₁ u‖ ^ d := one_lt_pow₀ hgt hd_pos.ne'
          linarith
        have hre : 0 ≤ (1 - z₁ u).re := by
          simp only [Complex.sub_re, Complex.one_re, sub_nonneg]
          exact (Complex.re_le_norm _).trans hz_norm
        have hz1_c := (hδ_sub (Metric.ball_subset_ball hδ'_le hu.1.2)).2.2.2.2
        have hsub_c : ContinuousAt (fun x ↦ (1 : ℂ) - z₁ x) u :=
          continuousAt_const.sub hz1_c
        exact ((Complex.continuousAt_sqrt (Or.inl hre)).comp_of_eq hsub_c rfl).continuousWithinAt
      have hcont_R : ContinuousOn (fun u ↦ Complex.sqrt (1 - u) * Complex.sqrt (k u)) D := by
        intro u hu
        have hre : 0 < (1 - u).re := by simp [sub_pos.mpr hu.2]
        have h1 : ContinuousAt (fun x ↦ Complex.sqrt (1 - x)) u :=
          (Complex.continuousAt_sqrt (Or.inl hre.le)).comp (continuousAt_const.sub continuousAt_id)
        have hks := (hδ_sub (Metric.ball_subset_ball hδ'_le hu.1.2)).2.1
        have hkc := (hδ_sub (Metric.ball_subset_ball hδ'_le hu.1.2)).2.2.2.1
        have h2 : ContinuousAt (fun x ↦ Complex.sqrt (k x)) u :=
          (analyticAt_complex_sqrt hks).continuousAt.comp hkc
        exact (h1.mul h2).continuousWithinAt
      have hsq_eq : Set.EqOn ((fun u ↦ Complex.sqrt (1 - z₁ u)) ^ 2)
          ((fun u ↦ Complex.sqrt (1 - u) * Complex.sqrt (k u)) ^ 2) D := by
        intro u _
        simp only [Pi.pow_apply, mul_pow, Complex.sq_sqrt, hk_eq]
      have hne0 : ∀ {u : ℂ}, u ∈ D → Complex.sqrt (1 - u) * Complex.sqrt (k u) ≠ 0 :=
        fun {u} hu ↦ by
          refine mul_ne_zero ?_ ?_
          · rw [ne_eq, Complex.sqrt_eq_zero_iff, sub_eq_zero]
            intro h; subst h; exact lt_irrefl 1 (by simpa using hu.2)
          · rw [ne_eq, Complex.sqrt_eq_zero_iff]
            exact Complex.slitPlane_ne_zero (hδ_sub (Metric.ball_subset_ball hδ'_le hu.1.2)).2.1
      let ε : ℝ := δ' / 2
      have hε_pos : 0 < ε := by positivity
      let u₀ : ℂ := ((1 - ε : ℝ) : ℂ)
      have hu₀_D : u₀ ∈ D := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (by dsimp only [ε]; linarith)]
          dsimp only [ε]; linarith
        · rw [Metric.mem_ball, dist_eq_norm]
          have hsub : u₀ - 1 = ((-ε : ℝ) : ℂ) := by dsimp [u₀]; push_cast; ring
          rw [hsub, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
          dsimp only [ε]; linarith
        · simp only [Set.mem_ofPred_eq, u₀, Complex.ofReal_re]; linarith
      have hu₀_eq : Complex.sqrt (1 - z₁ u₀) = Complex.sqrt (1 - u₀) * Complex.sqrt (k u₀) := by
        have hsq := hsq_eq hu₀_D
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · exact h
        · exfalso
          dsimp only at h
          have h1sub_u0 : 1 - u₀ = (ε : ℂ) := by dsimp [u₀]; push_cast; ring
          have hsq1 : Complex.sqrt (1 - u₀) = (Real.sqrt ε : ℂ) := by
            rw [h1sub_u0, complex_sqrt_ofReal_pos hε_pos.le]
          have hku0_pos : 0 < (Complex.sqrt (k u₀)).re :=
            (Complex.sqrt_re_pos_iff _).mpr (hδ_sub (Metric.ball_subset_ball hδ'_le hu₀_D.1.2)).2.1
          have hR_pos : 0 < (Complex.sqrt (1 - u₀) * Complex.sqrt (k u₀)).re := by
            rw [hsq1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            exact mul_pos (Real.sqrt_pos.mpr hε_pos) hku0_pos
          have hL_nn : 0 ≤ (Complex.sqrt (1 - z₁ u₀)).re := Complex.sqrt_re_nonneg _
          rw [h, Complex.neg_re] at hL_nn
          linarith
      exact hconn.eq_of_sq_eq hcont_L hcont_R hsq_eq hne0 hu₀_D hu₀_eq
    refine ⟨H, hH_ana, hH0, hH_deriv, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hδ'_pos] with u hu hu_norm
    by_cases hu1 : u = 1
    · subst hu1; simp [hH0]
    · have hu_D : u ∈ D := ⟨⟨by simpa [Metric.mem_closedBall] using hu_norm, hu⟩,
        complex_re_lt_one_of_norm_le_one_of_ne_one hu_norm hu1⟩
      have hprop := hδ_sub (Metric.ball_subset_ball hδ'_le hu)
      have hpow : (z₁ u) ^ d = u := hprop.1
      have hz_norm : ‖z₁ u‖ ≤ 1 := by
        have h1 : ‖z₁ u‖ ^ d ≤ 1 := by rw [← norm_pow, hpow]; exact hu_norm
        by_contra hgt; push Not at hgt
        have : 1 < ‖z₁ u‖ ^ d := one_lt_pow₀ hgt hd_pos.ne'
        linarith
      have hY_u : progenyGenFun ζ γ i (z₁ u) = Y (Complex.sqrt (1 - z₁ u)) i :=
        hprop.2.2.1 hz_norm i
      have h1sub_sq : 1 - (Complex.sqrt (1 - u)) ^ 2 = u := by
        rw [Complex.sq_sqrt]; ring
      have hz1_ne : z₁ u ≠ 0 := Complex.exp_ne_zero _
      have hper := progenyGenFun_eq_periodic_tsum ζ γ i hd_pos hzero_i hz_norm
      rw [hpow] at hper
      have htsum : ∑' m : ℕ, (c m : ℂ) * u ^ m = ((z₁ u) ^ a₀)⁻¹ * progenyGenFun ζ γ i (z₁ u) := by
        rw [hper, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero a₀ hz1_ne), one_mul]
      have hsq_u : Complex.sqrt (1 - z₁ u) = Complex.sqrt (1 - u) * Complex.sqrt (k u) :=
        hsq_eq_D hu_D
      rw [htsum, hY_u, hsq_u]
      simp only [H, h1sub_sq]
  -- Step 3: Apply the Fourier singularity transfer lemma and rescale `m ↦ a₀ + m * d`.
  have hm_lim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) * c m) atTop
      (𝓝 (α / (2 * Real.sqrt Real.pi))) :=
    tendsto_rpow_mul_coeff_of_sqrt_singularity hc_sum haway hnear
  have hdiv_tendsto : Tendsto (fun q : ℕ ↦ q / d)
      (atTop ⊓ 𝓟 {q : ℕ | q % d = a₀}) atTop := by
    rw [tendsto_atTop]
    intro M
    exact Filter.mem_inf_of_left
      (Filter.eventually_atTop.mpr ⟨M * d, fun q hq ↦ (Nat.le_div_iff_mul_le hd_pos).mpr hq⟩)
  have hcm_lim : Tendsto (fun q : ℕ ↦ ((q / d : ℕ) : ℝ) ^ (3 / 2 : ℝ) * c (q / d))
      (atTop ⊓ 𝓟 {q : ℕ | q % d = a₀}) (𝓝 (α / (2 * Real.sqrt Real.pi))) :=
    hm_lim.comp hdiv_tendsto
  have hratio_lim : Tendsto (fun q : ℕ ↦ ((q : ℝ) / ((q / d : ℕ) : ℝ)) ^ (3 / 2 : ℝ))
      (atTop ⊓ 𝓟 {q : ℕ | q % d = a₀}) (𝓝 ((d : ℝ) ^ (3 / 2 : ℝ))) := by
    have hbase : Tendsto (fun m : ℕ ↦ ((a₀ + m * d : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 (d : ℝ)) := by
      have h1 : Tendsto (fun m : ℕ ↦ (a₀ : ℝ) / (m : ℝ) + (d : ℝ)) atTop (𝓝 (0 + (d : ℝ))) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
      rw [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hm0]
    have hpow : Tendsto (fun m : ℕ ↦ (((a₀ + m * d : ℕ) : ℝ) / (m : ℝ)) ^ (3 / 2 : ℝ))
        atTop (𝓝 ((d : ℝ) ^ (3 / 2 : ℝ))) := by
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      exact (continuousAt_id.rpow_const (Or.inl hdR.ne')).tendsto.comp hbase
    refine (hpow.comp hdiv_tendsto).congr' ?_
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with q hq
    change q % d = a₀ at hq
    have hq_eq : a₀ + q / d * d = q := by
      have := Nat.mod_add_div q d
      rw [hq, mul_comm] at this; exact this
    simp only [Function.comp_apply, hq_eq]
  have hprod := hratio_lim.mul hcm_lim
  have hlim_val : (d : ℝ) ^ (3 / 2 : ℝ) * (α / (2 * Real.sqrt Real.pi)) =
      C * multitypeRightPerronVec ζ i := by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hsq_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdR
    have hd_rpow : (d : ℝ) ^ (3 / 2 : ℝ) = (d : ℝ) * Real.sqrt (d : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hdR, Real.rpow_one]
    rw [hd_rpow]
    dsimp only [α, C]
    field_simp [hsq_pos.ne']
  rw [hlim_val] at hprod
  refine hprod.congr' ?_
  have hev_ge : ∀ᶠ q : ℕ in atTop ⊓ 𝓟 {q : ℕ | q % d = a₀}, d ≤ q :=
    Filter.mem_inf_of_left (eventually_ge_atTop d)
  filter_upwards [hev_ge, Filter.mem_inf_of_right (Filter.mem_principal_self _)] with q hq_ge hq_mod
  change q % d = a₀ at hq_mod
  have hm_pos : 0 < q / d := Nat.div_pos hq_ge hd_pos
  have hmR_pos : (0 : ℝ) < ((q / d : ℕ) : ℝ) := by exact_mod_cast hm_pos
  have hq_eq : a₀ + q / d * d = q := by
    have := Nat.mod_add_div q d
    rw [hq_mod, mul_comm] at this; exact this
  have hcq : c (q / d) = weightedProgenyProb ζ γ i q := by dsimp [c]; rw [hq_eq]
  rw [hcq, Real.div_rpow (Nat.cast_nonneg q) hmR_pos.le]
  field_simp [(Real.rpow_pos_of_pos hmR_pos _).ne']

end PeriodicAsymptotic

end PaperLib
