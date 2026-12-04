/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.PDE.Homogenization.HConvergence
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import PaperLib.Analysis.PDE.Homogenization.DiscreteCompactness
import PaperLib.Analysis.PDE.Homogenization.DiscreteFluxDivergence
import PaperLib.Analysis.PDE.Homogenization.ErgodicMeshAveraging
import PaperLib.Analysis.PDE.Homogenization.StationaryCorrector
import PaperLib.Analysis.PDE.Homogenization.TartarFluxLimit
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Stochastic Homogenization of Elliptic Difference Operators

Proof of the Piatnitski--Remy stochastic homogenization theorem for stationary ergodic
divergence-form elliptic difference operators on bounded Lipschitz domains in $\mathbb{R}^d$
($d \ge 1$) under standard Lean axioms, combining the stationary Hilbert-space corrector theory,
continuous-scale Tempelman ergodic mesh averaging, Fréchet--Kolmogorov discrete compactness, and
Tartar's oscillating-test-function flux identification via the Urysohn subsequence principle.

## Main results

* `PaperLib.EllipticHomogenization.exists_homogenized_matrix_of_ergodic_zdAction`: unconditional
  stochastic homogenization theorem producing a deterministic symmetric uniformly elliptic matrix
  $A_0$ to which $k \mapsto \mathcal{A}(T_k \omega)$ discretely $H$-converges almost surely on any
  bounded Lipschitz domain $Q \subseteq \mathbb{R}^d$ ($d \ge 1$).

## References

* S. M. Kozlov, *Averaging of difference schemes*, Math. USSR-Sb. 57(2), 351--369, 1987.
* A. Piatnitski and E. Remy, *Homogenization of elliptic difference operators*, SIAM J. Math.
  Anal. 33(1), 53--83, 2001, Theorem 2.17.
-/

public section
open EllipticHomogenization
open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology
namespace PaperLib.EllipticHomogenization
noncomputable section

section Helpers

private lemma tendsto_nhdsGT_zero_of_subseq {F : ℝ → ℝ} {L : ℝ}
    (hsub : ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ F (ε (φ n))) atTop (𝓝 L)) :
    Tendsto F (𝓝[>] 0) (𝓝 L) := by
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  have hex : ∀ n : ℕ, ∃ x : ℝ, 0 < x ∧ x < 1 / ((n : ℝ) + 1) ∧ δ ≤ dist (F x) L := fun n ↦ by
    have hmem : Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by positivity)
    obtain ⟨x, hdist, hx0, hxn⟩ := (hfreq.and_eventually hmem).exists
    exact ⟨x, hx0, hxn, hdist⟩
  choose ε hε_pos hε_lt hε_dist using hex
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hε_pos n).le) (fun n ↦ (hε_lt n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, _, hφ_lim⟩ := hsub ε hε_pos hε_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hφ_lim δ hδ)
  exact not_lt_of_ge (hε_dist (φ N)) (hN N le_rfl)

private lemma weak_tendsto_of_strong_eLpNorm {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} {u_n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_n : ∀ n, MemLp (u_n n) 2 (volume.restrict Q))
    (hu₀ : MemLp u₀ 2 (volume.restrict Q))
    (hstrong : Tendsto (fun n ↦ eLpNorm (fun x ↦ u_n n x - u₀ x) 2 (volume.restrict Q))
      atTop (𝓝 0))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 (volume.restrict Q)) :
    Tendsto (fun n ↦ ∫ x in Q, u_n n x * g x) atTop (𝓝 (∫ x in Q, u₀ x * g x)) := by
  have hinner : ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : MemLp v 2 (volume.restrict Q)),
      ∫ x in Q, v x * g x = ⟪hv.toLp v, hg.toLp g⟫_ℝ := fun {v} hv ↦ by
    rw [L2.inner_def]
    exact integral_congr_ae ((hv.coeFn_toLp.and hg.coeFn_toLp).mono fun x ⟨hvx, hgx⟩ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hvx, hgx, mul_comm])
  have hnorm_lim : Tendsto (fun n ↦ ‖(hu_n n).toLp (u_n n) - hu₀.toLp u₀‖) atTop (𝓝 0) := by
    have htoReal : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u_n n x - u₀ x) 2 (volume.restrict Q)).toReal)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hstrong
    refine htoReal.congr fun n ↦ ?_
    have heq : (hu_n n).toLp (u_n n) - hu₀.toLp u₀ =
        ((hu_n n).sub hu₀).toLp (u_n n - u₀) := Lp.ext <| by
      filter_upwards [Lp.coeFn_sub ((hu_n n).toLp (u_n n)) (hu₀.toLp u₀),
        (hu_n n).coeFn_toLp, hu₀.coeFn_toLp, ((hu_n n).sub hu₀).coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
    rw [heq, Lp.norm_toLp]
    rfl
  rw [Metric.tendsto_nhds]
  intro η hη
  have hmul : Tendsto (fun n ↦ ‖(hu_n n).toLp (u_n n) - hu₀.toLp u₀‖ * ‖hg.toLp g‖)
      atTop (𝓝 0) := by
    simpa using hnorm_lim.mul_const ‖hg.toLp g‖
  filter_upwards [(tendsto_order.mp hmul).2 η hη] with n hn
  rw [Real.dist_eq, hinner (hu_n n), hinner hu₀, ← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans_lt hn

private lemma isWeakSolutionDirichlet_unique_const {d : ℕ} [NeZero d]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ_open : IsOpen Q) (hQ_bdd : Bornology.IsBounded Q)
    {A₀ : Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A₀) lam Lam)
    {f : Lp ℝ 2 (volume.restrict Q)} {u₁ u₂ : W1p0 volume ⟨Q, hQ_open⟩ 2}
    (hu₁ : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ A₀) 0 0 f u₁)
    (hu₂ : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ A₀) 0 0 f u₂) :
    u₁ = u₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  obtain ⟨R₀, hR₀⟩ := hQ_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
  have hlam : 0 < lam := (TauCeti.PDE.uniformlyEllipticOn_iff.mp hEll).1
  have huniq := TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball
    (Omega := ⟨Q, hQ_open⟩) (a := fun _ ↦ A₀) (b := 0) (c := 0) (beta := 0) (gamma := 0)
    hEll aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (z := 0) (R := R₀) hR₀ (by simpa using hlam) f
  exact huniq.unique hu₁ hu₂

private lemma memLp_meshExtend_of_bounded {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ_open : IsOpen Q) (hQ_bdd : Bornology.IsBounded Q)
    {ε : ℝ} (hε : 0 < ε) (u : (Fin d → ℤ) → ℝ) :
    MemLp (meshExtend ε u) 2 (volume.restrict Q) := by
  obtain ⟨R, hR⟩ := hQ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let B : ℤ := ⌈(max R 0 + ε) / ε⌉
  have hfin : Set.Finite (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-B) B) :=
    Set.Finite.pi fun _ ↦ Set.finite_Icc (-B) B
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hQ_bdd.measure_lt_top]⟩
  refine MemLp.of_bound (measurable_meshExtend ε u).aestronglyMeasurable
    (∑ k ∈ hfin.toFinset, |u k|) (ae_restrict_of_forall_mem hQ_open.measurableSet fun x hx ↦ ?_)
  have hm : meshIndex ε x ∈ hfin.toFinset := hfin.mem_toFinset.mpr fun r _ ↦ by
    have hxr : |x r| ≤ max R 0 := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x r).trans
        ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0))
    have hBg : (max R 0 + ε) / ε ≤ (B : ℝ) := Int.le_ceil _
    have hup : (meshIndex ε x r : ℝ) ≤ (B : ℝ) := (Int.floor_le _).trans <| le_trans (by
      rw [show x r / ε + 1 / 2 = (x r + ε / 2) / ε by field_simp [hε.ne']]
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hxr).2]) hε.le) hBg
    have hlo : -(B : ℝ) ≤ (meshIndex ε x r : ℝ) := le_trans (by
      calc -(B : ℝ) ≤ -(max R 0 + ε) / ε := (neg_le_neg hBg).trans_eq (neg_div _ _).symm
        _ ≤ (x r - ε / 2) / ε := div_le_div_of_nonneg_right (by linarith [(abs_le.mp hxr).1]) hε.le
        _ = x r / ε + 1 / 2 - 1 := by field_simp [hε.ne']; ring) (Int.sub_one_lt_floor _).le
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hup⟩
  rw [Real.norm_eq_abs, meshExtend_def]
  exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (u k)) hm

private lemma isHomogenizedMatrix_of_corrector_realization {d : ℕ} [NeZero d]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBoundedLipschitzDomain Q)
    {Λ : Finset (Fin d → ℤ)} (hΛ_symm : IsSymmetricStencil Λ)
    (hΛ_basis : ContainsCoordBasis Λ)
    {A : (Fin d → ℤ) → Matrix Λ Λ ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA_symm : ∀ k, (A k).IsSymm)
    (hA_bd : ∀ k (i j : Λ), |A k i j| ≤ c₁)
    (hA_coerc : ∀ k (η : Λ → ℝ),
      c₂ * ∑ r : Fin d, (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 +
        η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, A k i j * η j * η i)
    {A₀ : Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}
    (hA₀_symm : A₀.IsSymm)
    (hA₀_ell : TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A₀) lam Lam)
    {q : Fin d → Λ → (Fin d → ℤ) → ℝ}
    (hq_div : ∀ s k, ∑ i : Λ, (q s i (k - i.1) - q s i k) = 0)
    {C_q : ℝ} (hC_q : 0 ≤ C_q)
    (hq_l2 : ∀ s (i : Λ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε),
      ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ (isBoundedLipschitzDomain_iff.mp hQ).1 hε,
        (q s i k) ^ 2 ≤ C_q)
    (hF_weak : ∀ (r s : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ), MemLp g 2 (volume.restrict Q) →
      Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (fun k ↦ ∑ i : Λ, (i.1 r : ℝ) * q s i k) x * g x)
        (𝓝[>] 0) (𝓝 (A₀ r s * ∫ x in Q, g x)))
    {Φ : Fin d → ℕ → (Fin d → ℤ) → ℝ} {M_Φ : Fin d → ℕ → ℝ}
    (hΦ_bd : ∀ s m k, |Φ s m k| ≤ M_Φ s m)
    {C_R : ℝ} (hC_R : 0 ≤ C_R)
    (hR_l2 : ∀ (s : Fin d) (m : ℕ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε),
      ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ (isBoundedLipschitzDomain_iff.mp hQ).1 hε,
        ∑ i : Λ,
          ((∑ j : Λ, A k i j * ((j.1 s : ℝ) + (Φ s m (k + j.1) - Φ s m k))) - q s i k) ^ 2 ≤
        C_R / ((m : ℝ) + 1) ^ 2) :
    IsHomogenizedMatrix Q hQ.isOpen Λ A A₀ := by
  have hQb : Bornology.IsBounded Q := (isBoundedLipschitzDomain_iff.mp hQ).1
  rw [isHomogenizedMatrix_iff, discreteHConvergesOn_iff]
  intro f f_fam hf_conv u_fam hu_ev u₀ hu₀
  obtain ⟨M_H, M_ξ, hM_H, hM_ξ, hapriori⟩ :=
    discrete_energy_apriori_bound_of_isBoundedLipschitzDomain hQ hΛ_symm hΛ_basis hc₁ hc₂ hA_bd
      hA_coerc hf_conv hu_ev
  have hsubseq_all : ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ g, MemLp g 2 (volume.restrict Q) →
          Tendsto (fun n ↦ ∫ x in Q, meshExtend (ε (φ n)) (u_fam (ε (φ n))) x * g x)
            atTop (𝓝 (∫ x in Q, W1p.value (u₀ : W1p volume ⟨Q, hQ.isOpen⟩ 2) x * g x))) ∧
        (∀ (r : Fin d) g, MemLp g 2 (volume.restrict Q) →
          Tendsto (fun n ↦ ∫ x in Q,
            meshExtend (ε (φ n)) (latticeDiffOp (ε (φ n)) (Pi.single r 1) (u_fam (ε (φ n)))) x *
              g x)
            atTop (𝓝 (∫ x in Q, W1p.gradient (u₀ : W1p volume ⟨Q, hQ.isOpen⟩ 2) x r * g x))) ∧
        (∀ (r : Fin d) g, MemLp g 2 (volume.restrict Q) →
          Tendsto (fun n ↦ ∫ x in Q,
            meshExtend (ε (φ n)) (fun k ↦ discreteFluxVec (ε (φ n)) Λ A (u_fam (ε (φ n))) k r) x *
              g x)
            atTop (𝓝 (∫ x in Q,
              (A₀ *ᵥ W1p.gradient (u₀ : W1p volume ⟨Q, hQ.isOpen⟩ 2) x) r * g x))) := by
    intro ε hε hε_lim
    have hεgt : Tendsto ε atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Eventually.of_forall hε⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hεgt.eventually hapriori)
    let ε' : ℕ → ℝ := fun n ↦ ε (n + N₀)
    have hε' : ∀ n, 0 < ε' n := fun n ↦ hε (n + N₀)
    have hε'_lim : Tendsto ε' atTop (𝓝 0) := hε_lim.comp (tendsto_add_atTop_nat N₀)
    have hprop : ∀ n, IsSupportedOnGrid Q (ε' n) (u_fam (ε' n)) ∧
        (∀ k ∈ discreteGrid Q (ε' n), discreteDivOp (ε' n) Λ A (u_fam (ε' n)) k = f_fam (ε' n) k) ∧
        discreteH10NormSq Q Λ hQb (ε' n) (hε' n) (u_fam (ε' n)) ≤ M_H ^ 2 ∧
        (∀ (r : Fin d) k, k ∉ discreteClosureFinset Q Λ hQb (hε' n) →
          discreteFluxVec (ε' n) Λ A (u_fam (ε' n)) k r = 0) ∧
        ∀ r : Fin d,
          eLpNorm (meshExtend (ε' n) (fun k ↦ discreteFluxVec (ε' n) Λ A (u_fam (ε' n)) k r))
            2 volume ≤ ENNReal.ofReal M_ξ :=
      fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n) (hε' n)
    obtain ⟨u_star, p, ψ, hψ_mono, hu_strong, hgrad_weak, hflux_weak⟩ :=
      exists_subseq_discrete_compactness hQ hΛ_symm hΛ_basis hε' hε'_lim
        (fun n ↦ (hprop n).1) hM_H (fun n ↦ (hprop n).2.2.1)
        (ξ := fun n r k ↦ discreteFluxVec (ε' n) Λ A (u_fam (ε' n)) k r)
        (fun n r k hk ↦ (hprop n).2.2.2.1 r k hk) hM_ξ (fun n r ↦ (hprop n).2.2.2.2 r)
    let φ : ℕ → ℕ := fun n ↦ ψ n + N₀
    have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) N₀
    have hεφ_gt : Tendsto (fun n ↦ ε (φ n)) atTop (𝓝[>] 0) :=
      hεgt.comp hφ_mono.tendsto_atTop
    obtain ⟨hp_ae, hu_star_sol⟩ := tartar_flux_identification_of_correctors hQ hΛ_symm hc₁.le
      hA_symm hA_bd hA₀_symm hA₀_ell hq_div hC_q hq_l2 hF_weak hΦ_bd hC_R hR_l2
      (fun n ↦ hε (φ n)) (hε_lim.comp hφ_mono.tendsto_atTop)
      (hf_conv.comp hεφ_gt) (fun n ↦ (hprop (ψ n)).1) (fun n ↦ (hprop (ψ n)).2.1)
      hM_H (fun n ↦ (hprop (ψ n)).2.2.1) hu_strong hflux_weak
    have hu_eq_u₀ : u_star = u₀ :=
      isWeakSolutionDirichlet_unique_const hQ.isOpen hQb hA₀_ell hu_star_sol hu₀
    subst hu_eq_u₀
    refine ⟨φ, hφ_mono, fun g hg ↦ ?_, hgrad_weak, fun r g hg ↦ ?_⟩
    · exact weak_tendsto_of_strong_eLpNorm
        (fun n ↦ memLp_meshExtend_of_bounded hQ.isOpen hQb (hε (φ n)) (u_fam (ε (φ n))))
        (Lp.memLp (W1p.value (u_star : W1p volume ⟨Q, hQ.isOpen⟩ 2))) hu_strong hg
    · have hlim_eq : ∫ x in Q, p r x * g x =
          ∫ x in Q, (A₀ *ᵥ W1p.gradient (u_star : W1p volume ⟨Q, hQ.isOpen⟩ 2) x) r * g x :=
        integral_congr_ae ((hp_ae r).mono fun x hx ↦ by dsimp only; rw [hx])
      simpa only [hlim_eq] using hflux_weak r g hg
  refine ⟨fun g hg ↦ tendsto_nhdsGT_zero_of_subseq fun ε hε hε_lim ↦ ?_,
    fun r g hg ↦ tendsto_nhdsGT_zero_of_subseq fun ε hε hε_lim ↦ ?_,
    fun r g hg ↦ tendsto_nhdsGT_zero_of_subseq fun ε hε hε_lim ↦ ?_⟩
  · obtain ⟨φ, hφ, h1, -, -⟩ := hsubseq_all ε hε hε_lim
    exact ⟨φ, hφ, h1 g hg⟩
  · obtain ⟨φ, hφ, -, h2, -⟩ := hsubseq_all ε hε hε_lim
    exact ⟨φ, hφ, h2 r g hg⟩
  · obtain ⟨φ, hφ, -, -, h3⟩ := hsubseq_all ε hε hε_lim
    exact ⟨φ, hφ, h3 r g hg⟩

end Helpers

/-- **Stochastic homogenization of elliptic difference operators** (Piatnitski--Remy, *SIAM J.
Math. Anal.* 33(1), 53--83, 2001, Theorem 2.17): for a probability space $(\Omega, \mu)$ equipped
with a measurable, measure-preserving, ergodic $\mathbb{Z}^d$-action $T$ ($d \ge 1$), a bounded
Lipschitz domain $Q \subseteq \mathbb{R}^d$, a symmetric finite stencil $\Lambda \subseteq
\mathbb{Z}^d$ containing the signed coordinate basis, and a measurable symmetric random
conductivity matrix $\mathcal{A} : \Omega \to \mathbb{R}^{\Lambda \times \Lambda}$ satisfying
$\mu$-almost sure uniform entry bounds and nearest-neighbor quadratic coercivity, there exist a
deterministic symmetric matrix $A_0 \in \mathbb{R}^{d \times d}$ and constants $0 < \lambda \le
\Lambda_0$ such that $x \mapsto A_0$ is uniformly elliptic on $Q$ and $\mu$-almost surely
$k \mapsto \mathcal{A}(T_k \omega)$ discretely $H$-converges on $Q$ to $A_0$. -/
theorem exists_homogenized_matrix_of_ergodic_zdAction
    {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT_meas : ∀ k, Measurable (T k)) (hT0 : ∀ ω, T 0 ω = ω)
    (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ)
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ k, T k ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ_lip : IsBoundedLipschitzDomain Q)
    {Λ : Finset (Fin d → ℤ)} (hΛ_symm : IsSymmetricStencil Λ)
    (hΛ_basis : ContainsCoordBasis Λ)
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    (hA_symm : ∀ ω, (A_st ω).IsSymm)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (hA_coerc : ∀ᵐ ω ∂μ, ∀ η : Λ → ℝ,
      c₂ * ∑ r : Fin d, (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 +
        η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, A_st ω i j * η j * η i) :
    ∃ (A₀ : Matrix (Fin d) (Fin d) ℝ) (lam Lam : ℝ),
      A₀.IsSymm ∧ 0 < lam ∧ lam ≤ Lam ∧
        TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A₀) lam Lam ∧
        ∀ᵐ ω ∂μ, IsHomogenizedMatrix Q hQ_lip.isOpen Λ (fun k ↦ A_st (T k ω)) A₀ := by
  have hQb : Bornology.IsBounded Q := (isBoundedLipschitzDomain_iff.mp hQ_lip).1
  obtain ⟨R₀, hQ_ball₀⟩ := hQb.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hQ_ball : Q ⊆ Metric.ball 0 R := hQ_ball₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  obtain ⟨A₀, lam, Lam, q, F, Φ, M_Φ, hA₀_symm, -, hlam, hle, hEll_all, -, hq_memLp,
    hq_div_free, hF_eq, hF_memLp, hF_int, -, hΦ_bdd, hR_memLp, hR_int_bound⟩ :=
    exists_stationary_corrector_homogenized_matrix hT0 hTadd hmp hΛ_basis hA_meas hA_symm
      hc₁.le hc₂ hA_bound hA_coerc
  have hEll : TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A₀) lam Lam := hEll_all Q
  have hae_bd : ∀ᵐ ω ∂μ, ∀ k (i j : Λ), |A_st (T k ω) i j| ≤ c₁ :=
    ae_all_iff.mpr fun k ↦ (hmp k).quasiMeasurePreserving.ae hA_bound
  have hae_coerc : ∀ᵐ ω ∂μ, ∀ k (η : Λ → ℝ),
      c₂ * ∑ r : Fin d, (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 +
        η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, A_st (T k ω) i j * η j * η i :=
    ae_all_iff.mpr fun k ↦ (hmp k).quasiMeasurePreserving.ae hA_coerc
  have hae_div : ∀ᵐ ω ∂μ, ∀ (s : Fin d) (k : Fin d → ℤ),
      ∑ i : Λ, (q s i (T (k - i.1) ω) - q s i (T k ω)) = 0 :=
    ae_all_iff.mpr fun s ↦ ae_all_iff.mpr fun k ↦
      ((hmp k).quasiMeasurePreserving.ae (hq_div_free s)).mono fun ω hω ↦ by
        simpa only [← hTadd, neg_add_eq_sub] using hω
  let C_q : ℝ := (2 * R + 4) ^ d * ((∑ s : Fin d, ∑ i : Λ, ∫ ω', (q s i ω') ^ 2 ∂μ) + 1)
  have hC_q_nn : 0 ≤ C_q := mul_nonneg (pow_nonneg (by positivity) d) <| add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    zero_le_one
  have hae_q_l2 : ∀ᵐ ω ∂μ, ∀ (s : Fin d) (i : Λ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε),
      ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb hε, (q s i (T k ω)) ^ 2 ≤ C_q := by
    refine ae_all_iff.mpr fun s ↦ ae_all_iff.mpr fun i ↦ ?_
    have hq_sq_int : Integrable (fun ω ↦ (q s i ω) ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hq_memLp s i).integrable_sq
    refine (ae_eventually_meshSum_le_of_ergodic hT_meas hT0 hTadd hmp herg hR hQ_ball hQb Λ
      hq_sq_int (fun _ ↦ sq_nonneg _) one_pos).mono fun ω hω ↦
        hω.mono fun ε hε_bd hε ↦ (hε_bd hε).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (pow_nonneg (by positivity) d)
    exact (Finset.single_le_sum (f := fun j : Λ ↦ ∫ ω', (q s j ω') ^ 2 ∂μ)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun r : Fin d ↦ ∑ j : Λ, ∫ ω', (q r j ω') ^ 2 ∂μ)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Finset.mem_univ s))
  have hae_F_weak : ∀ᵐ ω ∂μ, ∀ (r s : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      MemLp g 2 (volume.restrict Q) →
      Tendsto (fun ε ↦ ∫ x in Q,
        meshExtend ε (fun k ↦ ∑ i : Λ, (i.1 r : ℝ) * q s i (T k ω)) x * g x)
        (𝓝[>] 0) (𝓝 (A₀ r s * ∫ x in Q, g x)) := by
    refine ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun s ↦ ?_
    refine (ae_tendsto_setIntegral_meshExtend_ergodic hT_meas hT0 hTadd hmp herg hQ_lip.isOpen hQb
      (hF_memLp r s)).mono fun ω hω g hg ↦ ?_
    rw [hF_int r s] at hω
    simpa only [hF_eq] using hω g hg
  let C_R : ℝ := 2 * (2 * R + 4) ^ d
  have hC_R_nn : 0 ≤ C_R := by positivity
  have hae_R_l2 : ∀ᵐ ω ∂μ, ∀ (s : Fin d) (m : ℕ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε),
      ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb hε, ∑ i : Λ,
        ((∑ j : Λ, A_st (T k ω) i j *
          ((j.1 s : ℝ) + (Φ s m (T (k + j.1) ω) - Φ s m (T k ω)))) - q s i (T k ω)) ^ 2 ≤
        C_R / ((m : ℝ) + 1) ^ 2 := by
    refine ae_all_iff.mpr fun s ↦ ae_all_iff.mpr fun m ↦ ?_
    let R_sq : Ω → ℝ := fun ω ↦ ∑ i : Λ,
      ((∑ j : Λ, A_st ω i j * ((j.1 s : ℝ) + (Φ s m (T j.1 ω) - Φ s m ω))) - q s i ω) ^ 2
    have hR_sq_int : Integrable R_sq μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ by
        simpa only [Real.norm_eq_abs, sq_abs] using (hR_memLp s m i).integrable_sq
    have hR_sq_nn : ∀ ω, 0 ≤ R_sq ω := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hη_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) ^ 2 := by positivity
    refine (ae_eventually_meshSum_le_of_ergodic hT_meas hT0 hTadd hmp herg hR hQ_ball hQb Λ
      hR_sq_int hR_sq_nn hη_pos).mono fun ω hω ↦ hω.mono fun ε hε_bd hε ↦ ?_
    have hshift : ∑ k ∈ discreteClosureFinset Q Λ hQb hε, ∑ i : Λ,
          ((∑ j : Λ, A_st (T k ω) i j *
            ((j.1 s : ℝ) + (Φ s m (T (k + j.1) ω) - Φ s m (T k ω)))) - q s i (T k ω)) ^ 2 =
        ∑ k ∈ discreteClosureFinset Q Λ hQb hε, R_sq (T k ω) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        have hTkj : ∀ j : Λ, T (k + j.1) ω = T j.1 (T k ω) := fun j ↦ by
          rw [add_comm k j.1, hTadd j.1 k ω]
        simp_rw [hTkj]
    rw [hshift]
    have hint_le : ∫ ω', R_sq ω' ∂μ ≤ 1 / ((m : ℝ) + 1) ^ 2 := by
      simpa only [one_div, inv_pow] using hR_int_bound s m
    exact (hε_bd hε).trans <|
      (mul_le_mul_of_nonneg_left (add_le_add hint_le le_rfl)
        (pow_nonneg (by positivity) d)).trans_eq (by dsimp only [C_R]; ring)
  refine ⟨A₀, lam, Lam, hA₀_symm, hlam, hle, hEll, ?_⟩
  filter_upwards [hae_bd, hae_coerc, hae_div, hae_q_l2, hae_F_weak, hae_R_l2] with
    ω hω_bd hω_coerc hω_div hω_ql2 hω_F hω_Rl2
  exact isHomogenizedMatrix_of_corrector_realization hQ_lip hΛ_symm hΛ_basis hc₁ hc₂
    (fun k ↦ hA_symm (T k ω)) hω_bd hω_coerc hA₀_symm hEll hω_div hC_q_nn hω_ql2 hω_F
    (fun s m k ↦ hΦ_bdd s m (T k ω)) hC_R_nn hω_Rl2

end
end PaperLib.EllipticHomogenization
