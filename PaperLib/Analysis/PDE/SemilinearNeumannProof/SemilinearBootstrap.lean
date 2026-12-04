module

public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary

import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
import PaperLib.Analysis.PDE.SemilinearNeumannProof.SemilinearInteriorBound
import PaperLib.Analysis.PDE.SemilinearNeumannProof.UnboundedInitialApprox

/-!
# Semilinear Parabolic Homogeneous Neumann Existence: Full Bootstrap Assembly

This module assembles the complete unconditional proof (under standard Lean axioms) of the
Friedman / Ladyženskaja–Solonnikov–Ural'ceva global classical existence theorem for semilinear
parabolic homogeneous Neumann initial-boundary value problems on arbitrary (possibly unbounded)
$C^{3,\alpha}$ defining-function domains $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$):
$$
\partial_t u = \frac{1}{2}\Delta u + \langle b(z), \nabla u \rangle + F(z, u)
  \quad \text{in } (0, T] \times \Omega,
\qquad
\langle \nabla u, \nu_\Omega \rangle = 0 \quad \text{on } (0, T] \times \partial\Omega,
\qquad
u(0, \cdot) = u_0 \quad \text{on } \overline{\Omega}.
$$

## Proof architecture

1. **Time rescaling & McShane–Whitney extension**: Set $T' = T / 2$, $\delta' = \alpha / 2$,
   and $b_{\mathrm{op}}(x) = -2 b(x)$. Using the a priori bound
   $R_0 = e^{(2 M_F + 1) T'} \max(M_0, 2 M_F) + 1$, extend $2 F(x, \mathrm{clamp}_{R_0}(r))$ from
   $\overline{\Omega} \times \mathbb{R}$ to $\mathbb{R}^d \times \mathbb{R}$ by a spatial
   McShane–Whitney inf-convolution preserving global boundedness and uniform $(\alpha, 1)$
   Hölder–Lipschitz regularity.
2. **Smooth compatible approximation**: Approximate $u_0$ locally uniformly on $\overline{\Omega}$
   by globally $C^2_b(\mathbb{R}^d) \cap C^{2,\delta'}(\overline{\Omega})$ functions $u_{0,k}$ with
   $|u_{0,k}| \le M_0$ and $\langle \nabla u_{0,k}, -\nu_{\mathrm{in}} \rangle = 0$ on
   $\partial\Omega$ (`exists_unbounded_neumann_c2Holder_approx`), and solve each smooth semilinear
   problem via `exists_smooth_semilinear_neumann_solution` to obtain $v_k$.
3. **Uniform sup bound & locally uniform Cauchy convergence**:
   `abs_le_of_parabolic_neumann_subsolution` yields $|v_k| \le R_0 - 1 < R_0$ uniformly in $k$, and
   `exists_local_tail_comparison_parabolic_neumann` shows $(v_k)$ is locally uniformly Cauchy on
   $[0, T'] \times \overline{\Omega}$, converging locally uniformly to a bounded continuous limit
   $v$ with $v(\cdot, 0) = u_0$.
4. **Uniform interior Hölder bootstrap & positive-time slice extension**:
   `exists_uniform_interior_parabolic_holder_bound` gives a uniform interior parabolic Hölder bound
   on $v_k$ passing pointwise to $v \circ \mathrm{timeShift}\,\tau \in C^{\delta',\delta'/2}$.
   For each $\eta \in (0, T]$, solving the zero-initial-data linear parabolic Neumann problem once
   for $W_\eta$ with forcing $\chi(s) G(x, v) + \chi'(s) v$ (where $\chi = 1$ on $[\eta/2, T']$)
   and applying `exists_local_tail_comparison_parabolic_neumann` to $W_\eta - \chi v_k$ yields
   $W_\eta = \chi v$ on $\overline{Q_{T'}}$, supplying the $C^2_b(\mathbb{R}^d)$ slice extension
   $U(t, x) = W_\eta(x, t/2)$ and time derivative
   $\partial_t u(t, x) = \frac{1}{2} \partial_s W_\eta(x, t/2)$ on $[\eta, T]$.

## Main declarations

* `PaperLib.PDE.exists_classicalSemilinearNeumannSolution_proof`

## References

* A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964, Ch. 5
  (§3–§4, Theorem 2) and Ch. 7 (§4, Theorem 4).
* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasilinear Equations of
  Parabolic Type*, Transl. Math. Monogr. **23**, Amer. Math. Soc., 1968, Ch. IV (Theorem 5.3) and
  Ch. V (§7, Theorem 7.4).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap TauCeti ParabolicSpaceTime
open TauCeti.PDE
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Laplacian

namespace PaperLib.PDE

section BootstrapHelpers

private lemma rpow_add_le_rpow_add_rpow {α a b : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ α ≤ a ^ α + b ^ α := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hα0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow hα0.ne']
  have hs_pos : 0 < a + b := add_pos ha_pos hb_pos
  have ha_le : a / (a + b) ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
  have hb_le : b / (a + b) ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
  have ha_rpow : a / (a + b) ≤ (a / (a + b)) ^ α := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hs_pos) ha_le hα1
  have hb_rpow : b / (a + b) ≤ (b / (a + b)) ^ α := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hs_pos) hb_le hα1
  have hsum : 1 ≤ (a / (a + b)) ^ α + (b / (a + b)) ^ α := by
    have h1 : a / (a + b) + b / (a + b) = 1 := by field_simp [hs_pos.ne']
    linarith
  rw [Real.div_rpow ha_pos.le hs_pos.le, Real.div_rpow hb_pos.le hs_pos.le, ← add_div] at hsum
  exact (one_le_div (Real.rpow_pos_of_pos hs_pos α)).mp hsum

private lemma abs_clamp_sub_le (R r₁ r₂ : ℝ) :
    |max (-R) (min R r₁) - max (-R) (min R r₂)| ≤ |r₁ - r₂| := by
  have hmax : ∀ c a b : ℝ, |max c a - max c b| ≤ |a - b| := fun c a b ↦ by
    rcases le_total c a with hca | hca <;> rcases le_total c b with hcb | hcb <;>
      simp only [max_eq_right, max_eq_left, hca, hcb, sub_self, abs_zero, abs_nonneg, le_rfl]
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hmin : ∀ c a b : ℝ, |min c a - min c b| ≤ |a - b| := fun c a b ↦ by
    rcases le_total c a with hca | hca <;> rcases le_total c b with hcb | hcb <;>
      simp only [min_eq_left, min_eq_right, hca, hcb, sub_self, abs_zero, abs_nonneg, le_rfl]
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  exact (hmax (-R) _ _).trans (hmin R r₁ r₂)

private lemma abs_clamp_le_abs {R : ℝ} (hR : 0 ≤ R) (r : ℝ) :
    |max (-R) (min R r)| ≤ |r| := by
  have h := abs_clamp_sub_le R r 0
  have h0 : max (-R) (min R (0 : ℝ)) = 0 := by
    rw [min_eq_right hR, max_eq_right (by linarith)]
  simpa [h0] using h

private lemma exists_mcshane_nonlinearity_ext {d : ℕ} {α R₀ MF KR : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : (closure Ω).Nonempty)
    (hα : 0 < α ∧ α < 1) (hR₀ : 0 < R₀) (hMF : 0 ≤ MF) (hKR : 0 ≤ KR)
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_lin : ∀ x ∈ closure Ω, ∀ r : ℝ, |F x r| ≤ MF * (1 + |r|))
    (hF_reg : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ∀ r₁ ∈ Icc (-R₀) R₀, ∀ r₂ ∈ Icc (-R₀) R₀,
        |F x r₁ - F y r₂| ≤ KR * (‖x - y‖ ^ α + |r₁ - r₂|)) :
    ∃ G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
      (∀ x ∈ closure Ω, ∀ r : ℝ, G x r = 2 * F x (max (-R₀) (min R₀ r))) ∧
      (∀ x r, |G x r| ≤ 2 * MF * (1 + R₀)) ∧
      (∀ x y r₁ r₂,
        |G x r₁ - G y r₂| ≤ (2 * KR) * (‖x - y‖ ^ α + |r₁ - r₂|)) := by
  set MG : ℝ := 2 * MF * (1 + R₀)
  set LG : ℝ := 2 * KR
  have hMG : 0 ≤ MG := by dsimp [MG]; positivity
  have hLG : 0 ≤ LG := by dsimp [LG]; positivity
  let cl : ℝ → ℝ := fun r ↦ max (-R₀) (min R₀ r)
  have hcl_mem : ∀ r : ℝ, cl r ∈ Icc (-R₀) R₀ := fun r ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl_abs : ∀ r : ℝ, |cl r| ≤ R₀ := fun r ↦ abs_le.mpr (hcl_mem r)
  let Fcl : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x r ↦ 2 * F x (cl r)
  have hFcl_bd : ∀ x ∈ closure Ω, ∀ r : ℝ, |Fcl x r| ≤ MG := fun x hx r ↦ by
    dsimp only [Fcl, MG]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 := hF_lin x hx (cl r)
    have h2 : 1 + |cl r| ≤ 1 + R₀ := by linarith [hcl_abs r]
    have h3 : MF * (1 + |cl r|) ≤ MF * (1 + R₀) := mul_le_mul_of_nonneg_left h2 hMF
    linarith
  have hFcl_lip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ r₁ r₂ : ℝ,
      |Fcl x r₁ - Fcl y r₂| ≤ LG * (‖x - y‖ ^ α + |r₁ - r₂|) :=
    fun x hx y hy r₁ r₂ ↦ by
      dsimp only [Fcl, LG]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 := hF_reg x hx y hy (cl r₁) (hcl_mem r₁) (cl r₂) (hcl_mem r₂)
      have h2 := abs_clamp_sub_le R₀ r₁ r₂
      have h3 : KR * (‖x - y‖ ^ α + |cl r₁ - cl r₂|) ≤
          KR * (‖x - y‖ ^ α + |r₁ - r₂|) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hKR
      linarith
  let S : EuclideanSpace ℝ (Fin d) → ℝ → Set ℝ := fun x r ↦
    (fun z ↦ Fcl z r + LG * ‖x - z‖ ^ α) '' closure Ω
  have hS_ne : ∀ x r, (S x r).Nonempty := fun x r ↦ hΩ_ne.image _
  have hS_bdd : ∀ x r, BddBelow (S x r) := fun x r ↦ ⟨-MG, by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := (abs_le.mp (hFcl_bd z hz r)).1
    have h2 : 0 ≤ LG * ‖x - z‖ ^ α := mul_nonneg hLG (Real.rpow_nonneg (norm_nonneg _) _)
    linarith⟩
  let Graw : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x r ↦ sInf (S x r)
  let G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x r ↦ max (-MG) (min MG (Graw x r))
  have hGraw_eq : ∀ x ∈ closure Ω, ∀ r : ℝ, Graw x r = Fcl x r := fun x hx r ↦ by
    apply le_antisymm
    · have hmem : Fcl x r ∈ S x r := ⟨x, hx, by
        simp [Real.zero_rpow hα.1.ne']⟩
      exact csInf_le (hS_bdd x r) hmem
    · refine le_csInf (hS_ne x r) ?_
      rintro _ ⟨z, hz, rfl⟩
      have h1 := (abs_le.mp (hFcl_lip x hx z hz r r)).2
      rw [sub_self, abs_zero, add_zero] at h1
      linarith
  have hGraw_lip : ∀ x y r₁ r₂,
      |Graw x r₁ - Graw y r₂| ≤ LG * (‖x - y‖ ^ α + |r₁ - r₂|) := by
    have hone : ∀ x y r₁ r₂,
        Graw x r₁ - Graw y r₂ ≤ LG * (‖x - y‖ ^ α + |r₁ - r₂|) := by
      intro x y r₁ r₂
      suffices h : Graw x r₁ - LG * (‖x - y‖ ^ α + |r₁ - r₂|) ≤ Graw y r₂ by linarith
      refine le_csInf (hS_ne y r₂) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hle : Graw x r₁ ≤ Fcl z r₁ + LG * ‖x - z‖ ^ α :=
        csInf_le (hS_bdd x r₁) ⟨z, hz, rfl⟩
      have hFz : Fcl z r₁ - Fcl z r₂ ≤ LG * |r₁ - r₂| := by
        have h1 := (abs_le.mp (hFcl_lip z hz z hz r₁ r₂)).2
        rwa [sub_self, norm_zero, Real.zero_rpow hα.1.ne', zero_add] at h1
      have htri : ‖x - z‖ ^ α ≤ ‖x - y‖ ^ α + ‖y - z‖ ^ α := by
        have hnm : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)
        exact (Real.rpow_le_rpow (norm_nonneg _) hnm hα.1.le).trans
          (rpow_add_le_rpow_add_rpow hα.1 hα.2.le (norm_nonneg _) (norm_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left htri hLG
      linarith
    intro x y r₁ r₂
    refine abs_le.mpr ⟨?_, hone x y r₁ r₂⟩
    have hsym := hone y x r₂ r₁
    rw [norm_sub_rev, abs_sub_comm] at hsym
    linarith
  refine ⟨G, fun x hx r ↦ ?_, fun x r ↦ ?_, fun x y r₁ r₂ ↦ ?_⟩
  · dsimp only [G]
    rw [hGraw_eq x hx r]
    have hbd := abs_le.mp (hFcl_bd x hx r)
    rw [min_eq_right hbd.2, max_eq_right hbd.1]
  · dsimp only [G]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · exact (abs_clamp_sub_le MG (Graw x r₁) (Graw y r₂)).trans (hGraw_lip x y r₁ r₂)

private lemma isHolderRegularParabolicCoeffs_negTwo_smul {d : ℕ} {α δ' T' Mb : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hδ'0 : 0 < δ') (hδ'α : δ' ≤ α) (hα1 : α < 1) (hT' : 0 < T') (hMb : 0 ≤ Mb)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_bd : ∀ x ∈ closure Ω, ‖b x‖ ≤ Mb)
    (hb_hol : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖b x - b y‖ ≤ Mb * ‖x - y‖ ^ α) :
    IsHolderRegularParabolicCoeffs δ' Ω T'
      (fun p ↦ (-2 : ℝ) • b p.space) (fun _ ↦ 0) := by
  have hδ'1 : δ' < 1 := lt_of_le_of_lt hδ'α hα1
  have hα0 : 0 < α := lt_of_lt_of_le hδ'0 hδ'α
  rw [isHolderRegularParabolicCoeffs_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hsup : ∀ p ∈ closure (parabolicCylinder Ω T'),
        |((-2 : ℝ) • b p.space) i| ≤ 2 * Mb := by
      intro p hp
      have hpx : p.space ∈ closure Ω := ((mem_closure_parabolicCylinder_iff hT').mp hp).1
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hi : |b p.space i| ≤ ‖b p.space‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (b p.space) i
      linarith [hb_bd p.space hpx]
    have hdiff : ∀ p ∈ closure (parabolicCylinder Ω T'),
        ∀ q ∈ closure (parabolicCylinder Ω T') \ {p},
          |((-2 : ℝ) • b p.space) i - ((-2 : ℝ) • b q.space) i| ≤
            (4 * Mb) * dist p q ^ δ' := by
      intro p hp q hq
      have hpx : p.space ∈ closure Ω := ((mem_closure_parabolicCylinder_iff hT').mp hp).1
      have hqx : q.space ∈ closure Ω := ((mem_closure_parabolicCylinder_iff hT').mp hq.1).1
      have hsp_le : ‖p.space - q.space‖ ≤ dist p q := by
        rw [← dist_eq_norm]
        have h1 := ParabolicSpaceTime.edist_space_le p q
        rwa [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h1
      have hcoord : |((-2 : ℝ) • b p.space) i - ((-2 : ℝ) • b q.space) i| ≤
          2 * ‖b p.space - b q.space‖ := by
        rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
          abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hi : |b p.space i - b q.space i| ≤ ‖b p.space - b q.space‖ := by
          rw [← Real.norm_eq_abs, ← PiLp.sub_apply]
          exact PiLp.norm_apply_le (b p.space - b q.space) i
        linarith
      rcases le_or_gt ‖p.space - q.space‖ 1 with hle1 | hgt1
      · have hsp_rpow : ‖p.space - q.space‖ ^ α ≤ dist p q ^ δ' := by
          rcases eq_or_lt_of_le (norm_nonneg (p.space - q.space)) with h0 | hpos
          · rw [← h0, Real.zero_rpow hα0.ne']; exact Real.rpow_nonneg dist_nonneg δ'
          · exact (Real.rpow_le_rpow_of_exponent_ge hpos hle1 hδ'α).trans
              (Real.rpow_le_rpow hpos.le hsp_le hδ'0.le)
        calc |((-2 : ℝ) • b p.space) i - ((-2 : ℝ) • b q.space) i|
            ≤ 2 * ‖b p.space - b q.space‖ := hcoord
          _ ≤ 2 * (Mb * ‖p.space - q.space‖ ^ α) :=
              mul_le_mul_of_nonneg_left (hb_hol p.space hpx q.space hqx) (by norm_num)
          _ ≤ 2 * (Mb * dist p q ^ δ') :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsp_rpow hMb) (by norm_num)
          _ ≤ (4 * Mb) * dist p q ^ δ' := by
              have hnn : 0 ≤ Mb * dist p q ^ δ' :=
                mul_nonneg hMb (Real.rpow_nonneg dist_nonneg δ')
              linarith
      · have hdist_ge1 : 1 ≤ dist p q := le_trans hgt1.le hsp_le
        have hrpow_ge1 : 1 ≤ dist p q ^ δ' := Real.one_le_rpow hdist_ge1 hδ'0.le
        calc |((-2 : ℝ) • b p.space) i - ((-2 : ℝ) • b q.space) i|
            ≤ 2 * ‖b p.space - b q.space‖ := hcoord
          _ ≤ 2 * (‖b p.space‖ + ‖b q.space‖) := by
              linarith [norm_sub_le (b p.space) (b q.space)]
          _ ≤ 4 * Mb := by linarith [hb_bd p.space hpx, hb_bd q.space hqx]
          _ ≤ (4 * Mb) * dist p q ^ δ' := le_mul_of_one_le_right (by positivity) hrpow_ge1
    have hcont : ContinuousOn (fun p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) ↦
        ((-2 : ℝ) • b p.space) i) (closure (parabolicCylinder Ω T')) := by
      rw [Metric.continuousOn_iff]
      intro p hp ε hε
      have hM_pos : 0 < 4 * Mb + 1 := by linarith
      refine ⟨(ε / (4 * Mb + 1)) ^ (1 / δ'), Real.rpow_pos_of_pos (by positivity) _,
        fun q hq hdist ↦ ?_⟩
      by_cases hqp : q = p
      · subst hqp; simp [hε]
      · rw [Real.dist_eq, abs_sub_comm]
        have h1 := hdiff p hp q ⟨hq, hqp⟩
        rw [dist_comm] at h1
        have h2 : dist q p ^ δ' < ε / (4 * Mb + 1) := by
          calc dist q p ^ δ'
              < ((ε / (4 * Mb + 1)) ^ (1 / δ')) ^ δ' :=
                Real.rpow_lt_rpow dist_nonneg hdist hδ'0
            _ = ε / (4 * Mb + 1) := by
                rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ'0.ne', Real.rpow_one]
        calc |((-2 : ℝ) • b p.space) i - ((-2 : ℝ) • b q.space) i|
            ≤ (4 * Mb) * dist q p ^ δ' := h1
          _ ≤ (4 * Mb + 1) * dist q p ^ δ' :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg δ')
          _ < (4 * Mb + 1) * (ε / (4 * Mb + 1)) := mul_lt_mul_of_pos_left h2 hM_pos
          _ = ε := mul_div_cancel₀ ε hM_pos.ne'
    have hen : parabolicHolderENorm δ' Ω T' (fun p ↦ ((-2 : ℝ) • b p.space) i) ≤
        ENNReal.ofReal (2 * Mb) + ENNReal.ofReal (4 * Mb) :=
      parabolicHolderENorm_le_of_bounds hsup hdiff
    exact memParabolicHolder_iff.mpr ⟨hδ'0, hδ'1, hcont,
      hen.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)⟩
  · rw [memParabolicHolder_iff]
    refine ⟨hδ'0, hδ'1, continuousOn_const, ?_⟩
    change parabolicHolderENorm δ' Ω T' 0 < (⊤ : ℝ≥0∞)
    rw [parabolicHolderENorm_zero]
    exact ENNReal.zero_lt_top

private lemma memSpatialC2Holder_zero_bs {d : ℕ} {δ' : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hδ'0 : 0 < δ') (hδ'1 : δ' < 1) :
    MemSpatialC2Holder δ' Ω (fun _ ↦ 0) := by
  have hsp0 : spatialHolderENorm δ' Ω (fun _ ↦ 0) = 0 := by
    rw [spatialHolderENorm_apply, spatialC0ENorm_apply]; simp
  have hg0 : ∀ i : Fin d,
      (fun x : EuclideanSpace ℝ (Fin d) ↦ gradient (fun _ ↦ (0 : ℝ)) x i) =
        fun _ ↦ 0 := by
    intro i; funext x
    rw [gradient_apply_eq_fderiv, (hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply]
  have hs0 : ∀ i j : Fin d,
      spatialSecondPartial i j (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) =
        fun _ ↦ 0 := by
    intro i j; funext x
    rw [spatialSecondPartial_apply, hg0 j, (hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply]
  have he0 : spatialC2HolderENorm δ' Ω (fun _ ↦ 0) = 0 := by
    rw [spatialC2HolderENorm_apply]
    simp_rw [hg0, hs0, hsp0]
    simp
  exact memSpatialC2Holder_iff.mpr
    ⟨hδ'0, hδ'1, contDiff_const, by rw [he0]; exact ENNReal.zero_lt_top⟩

private lemma laplacian_sub_mul_eq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y ↦ f y - c * g y) x = Δ f x - c * Δ g x := by
  have heq : (fun y ↦ f y - c * g y) = f + fun y ↦ (-c) • g y := by
    ext y; simp [sub_eq_add_neg]
  have hsmul : Δ (fun y ↦ (-c) • g y) x = (-c) • Δ g x :=
    InnerProductSpace.laplacian_smul (-c) hg.contDiffAt
  rw [heq, hf.contDiffAt.laplacian_add (hg.const_smul (-c)).contDiffAt, hsmul]
  simp [sub_eq_add_neg]

private lemma gradient_sub_mul_eq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ f y - c * g y) x = gradient f x - c • gradient g x := by
  ext i
  have hfd := (hf.differentiable (by norm_num) x).hasFDerivAt.fun_sub
    ((hg.differentiable (by norm_num) x).hasFDerivAt.const_mul c)
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv,
    gradient_apply_eq_fderiv, gradient_apply_eq_fderiv, hfd.fderiv, _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul]

private lemma laplacian_sub_eq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y ↦ f y - g y) x = Δ f x - Δ g x := by
  simpa using laplacian_sub_mul_eq 1 hf hg x

private lemma gradient_sub_eq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ f y - g y) x = gradient f x - gradient g x := by
  simpa using gradient_sub_mul_eq 1 hf hg x

private lemma laplacian_eq_sum_parabolicSpatialSecondPartial {d : ℕ}
    {W : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ} {s : ℝ}
    (hcd : ContDiff ℝ 2 (fun y ↦ W (ofCoords y s))) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y ↦ W (ofCoords y s)) x =
      ∑ i : Fin d, parabolicSpatialSecondPartial i i W (ofCoords x s) := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ W (ofCoords y s))) x :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdiff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [parabolicSpatialSecondPartial_apply, space_ofCoords, time_ofCoords,
    spatialSecondPartial_apply, EuclideanSpace.basisFun_apply]
  have hfun : (fun y ↦ gradient (fun z ↦ W (ofCoords z s)) y i) =
      fun y ↦ fderiv ℝ (fun z ↦ W (ofCoords z s)) y (EuclideanSpace.single i 1) :=
    funext fun y ↦ gradient_apply_eq_fderiv _ y i
  rw [hfun]

private lemma linear_cutoff_eq_mul_limit {d : ℕ}
    {α r₀ M δ' T' Mb_op LG R₀ r₁ r₂ L₁ M_W : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {b_op : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {v W_η : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ}
    {v_seq : ℕ → ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hd_pos : 0 < d) (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    (hT' : 0 < T') (hMb_op : 0 ≤ Mb_op) (hLG : 0 ≤ LG) (hR₀_pos : 0 < R₀)
    (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < r₂) (hL₁ : 0 < L₁)
    (hd1 : ∀ s : ℝ, |deriv (timeCutoff r₁ r₂) s| ≤ L₁ * (r₂ - r₁)⁻¹)
    (hb_op_bd : ∀ x ∈ Ω, ‖b_op x‖ ≤ Mb_op)
    (hG_lip : ∀ x y r₁' r₂',
      |G x r₁' - G y r₂'| ≤ LG * (‖x - y‖ ^ α + |r₁' - r₂'|))
    (hv_c21 : ∀ k, MemParabolicC21Holder δ' Ω T' (v_seq k))
    (hv_tdiff : ∀ k, ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T',
      DifferentiableAt ℝ (fun s ↦ v_seq k (ofCoords x s)) t)
    (hv_pde : ∀ k, ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T',
      parabolicNeumannOp (fun p ↦ b_op p.space) (fun _ ↦ 0) (v_seq k) (ofCoords x t) =
        G x (v_seq k (ofCoords x t)))
    (hv_bc : ∀ k, ∀ q ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) T',
      ⟪gradient (fun y ↦ v_seq k (ofCoords y t)) q, -inwardUnitNormal Ω q⟫_ℝ = 0)
    (hv_sl : ∀ k, ∃ M_sl : ℝ, ∀ t ∈ Icc (0 : ℝ) T', ∀ x : EuclideanSpace ℝ (Fin d),
      |v_seq k (ofCoords x t)| ≤ M_sl ∧
      ‖gradient (fun y ↦ v_seq k (ofCoords y t)) x‖ ≤ M_sl ∧
      |Δ (fun y ↦ v_seq k (ofCoords y t)) x| ≤ M_sl)
    (hv_cont_uc : ∀ k, ContinuousOn (Function.uncurry fun t x ↦ v_seq k (ofCoords x t))
      (Icc 0 T' ×ˢ closure Ω))
    (hv_sup_R₀ : ∀ k, ∀ p ∈ closure (parabolicCylinder Ω T'), |v_seq k p| ≤ R₀)
    (hv_sup_R₀_lim : ∀ p ∈ closure (parabolicCylinder Ω T'), |v p| ≤ R₀)
    (hv_conv_loc : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        ∀ x ∈ closure Ω, ‖x‖ ≤ R → ∀ t ∈ Icc (0 : ℝ) T',
          |v_seq k (ofCoords x t) - v (ofCoords x t)| ≤ ε)
    (hW_c21 : MemParabolicC21Holder δ' Ω T' W_η)
    (hW_tdiff : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T',
      DifferentiableAt ℝ (fun s ↦ W_η (ofCoords x s)) t)
    (hW_pde : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T',
      parabolicNeumannOp (fun p ↦ b_op p.space) (fun _ ↦ 0) W_η (ofCoords x t) =
        timeCutoff r₁ r₂ t * G x (v (ofCoords x t)) +
          deriv (timeCutoff r₁ r₂) t * v (ofCoords x t))
    (hW_bc : ∀ q ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) T',
      ⟪gradient (fun y ↦ W_η (ofCoords y t)) q,
        (definingDomainBundle Ω).outwardNormal q⟫_ℝ = 0)
    (hW_init : ∀ x : EuclideanSpace ℝ (Fin d), W_η (ofCoords x 0) = 0)
    (hW_sl : ∀ s ∈ Icc (0 : ℝ) T', ∀ x : EuclideanSpace ℝ (Fin d),
      |W_η (ofCoords x s)| ≤ M_W ∧
      ‖gradient (fun y ↦ W_η (ofCoords y s)) x‖ ≤ M_W ∧
      |Δ (fun y ↦ W_η (ofCoords y s)) x| ≤ M_W)
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)))
    (hp : p ∈ closure (parabolicCylinder Ω T')) :
    W_η p = timeCutoff r₁ r₂ p.time * v p := by
  obtain ⟨C_tail, hCtail_pos, htail_cmp⟩ :=
    exists_local_tail_comparison_parabolic_neumann hd_pos hΩ hα hT' zero_lt_one hMb_op
  obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hT').mp hp
  suffices h : ∀ ε : ℝ, 0 < ε → |W_η p - timeCutoff r₁ r₂ p.time * v p| < ε by
    have h0 : |W_η p - timeCutoff r₁ r₂ p.time * v p| = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by linarith [h ε hε]) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  intro ε hε
  let χ : ℝ → ℝ := timeCutoff r₁ r₂
  set C_f : ℝ := LG + L₁ * (r₂ - r₁)⁻¹
  have hCf_pos : 0 < C_f := by
    have h1 : 0 < L₁ * (r₂ - r₁)⁻¹ := mul_pos hL₁ (inv_pos.mpr (sub_pos.mpr hr₁_lt))
    dsimp [C_f]; linarith
  set Mf_glob : ℝ := C_f * (2 * R₀)
  have hMfglob_nn : 0 ≤ Mf_glob := by dsimp [Mf_glob]; positivity
  set E1 : ℝ := Real.exp T'
  have hE1_pos : 0 < E1 := Real.exp_pos T'
  set R_loc : ℝ := max (‖p.space‖ + 1)
    (Real.sqrt (E1 * C_tail * Mf_glob * (1 + ‖p.space‖ ^ 2) * (6 / ε) + 1))
  have hRloc_pos : 0 < R_loc := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hp_le_Rloc : ‖p.space‖ ≤ R_loc := le_trans (by linarith) (le_max_left _ _)
  have htail_lt : E1 * (C_tail * (max 0 Mf_glob / (1 + R_loc ^ 2)) * (1 + ‖p.space‖ ^ 2)) <
      ε / 3 := by
    rw [max_eq_right hMfglob_nn]
    have hsq : E1 * C_tail * Mf_glob * (1 + ‖p.space‖ ^ 2) * (6 / ε) + 1 ≤ R_loc ^ 2 := by
      have hnn : 0 ≤ E1 * C_tail * Mf_glob * (1 + ‖p.space‖ ^ 2) * (6 / ε) + 1 := by
        positivity
      calc E1 * C_tail * Mf_glob * (1 + ‖p.space‖ ^ 2) * (6 / ε) + 1
          = (Real.sqrt (E1 * C_tail * Mf_glob * (1 + ‖p.space‖ ^ 2) * (6 / ε) + 1)) ^ 2 :=
            (Real.sq_sqrt hnn).symm
        _ ≤ R_loc ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    have hden : 0 < 1 + R_loc ^ 2 := by positivity
    have h1 : E1 * C_tail * Mf_glob * (1 + ‖p.space‖ ^ 2) * (6 / ε) < 1 + R_loc ^ 2 := by
      linarith
    have h2 : E1 * C_tail * Mf_glob * (1 + ‖p.space‖ ^ 2) / (1 + R_loc ^ 2) < ε / 6 := by
      rw [div_lt_iff₀ hden]
      have h3 := mul_lt_mul_of_pos_right h1 (show 0 < ε / 6 by linarith)
      have h4 : E1 * C_tail * Mf_glob * (1 + ‖p.space‖ ^ 2) * (6 / ε) * (ε / 6) =
          E1 * C_tail * Mf_glob * (1 + ‖p.space‖ ^ 2) := by field_simp [hε.ne']
      linarith
    have heq : E1 * (C_tail * (Mf_glob / (1 + R_loc ^ 2)) * (1 + ‖p.space‖ ^ 2)) =
        E1 * C_tail * Mf_glob * (1 + ‖p.space‖ ^ 2) / (1 + R_loc ^ 2) := by ring
    linarith
  set δ_loc : ℝ := min (ε / 4) (ε / (4 * E1 * C_f))
  have hδloc_pos : 0 < δ_loc := lt_min (by linarith) (by positivity)
  obtain ⟨k, hk⟩ := hv_conv_loc R_loc hRloc_pos δ_loc hδloc_pos
  have hk_loc : ∀ x ∈ closure Ω, ‖x‖ ≤ R_loc → ∀ s ∈ Icc (0 : ℝ) T',
      |v_seq k (ofCoords x s) - v (ofCoords x s)| ≤ δ_loc := hk k le_rfl
  have hW_cont_uc : ContinuousOn (Function.uncurry fun s x ↦ W_η (ofCoords x s))
      (Icc 0 T' ×ˢ closure Ω) := by
    have hcontW : ContinuousOn W_η (closure (parabolicCylinder Ω T')) :=
      (memParabolicC21Holder_iff.mp hW_c21).2.2.2.2.2.1
    have hmap : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ofCoords q.2 q.1) :=
      continuous_ofCoords.comp (continuous_snd.prodMk continuous_fst)
    exact hcontW.comp hmap.continuousOn fun q hq ↦ by
      rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]
      exact ⟨hq.2, hq.1⟩
  obtain ⟨M_sl_k, hMslk⟩ := hv_sl k
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_timeCutoff r₁ r₂
  have hχ_cont : Continuous χ := hχ_cd.continuous
  have hCfδ_nn : 0 ≤ C_f * δ_loc := mul_nonneg hCf_pos.le hδloc_pos.le
  have hcmp := htail_cmp le_rfl zero_lt_one hRloc_pos le_rfl le_rfl
    hCfδ_nn hMfglob_nn
    (b := fun _ x ↦ b_op x) (fun _ _ x hx ↦ hb_op_bd x hx)
    (u := fun s x ↦ W_η (ofCoords x s) - χ s * v_seq k (ofCoords x s))
    (U := fun s x ↦ W_η (ofCoords x s) - χ s * v_seq k (ofCoords x s))
    (dt_u := fun s x ↦ parabolicTimeDeriv W_η (ofCoords x s) -
      (deriv χ s * v_seq k (ofCoords x s) +
        χ s * parabolicTimeDeriv (v_seq k) (ofCoords x s)))
    (hW_cont_uc.sub ((hχ_cont.comp continuous_fst).continuousOn.mul (hv_cont_uc k)))
    ⟨M_W + M_sl_k, fun s hs x _ ↦ by
      have h1 := (hW_sl s hs x).1
      have h2 : |χ s * v_seq k (ofCoords x s)| ≤ M_sl_k := by
        rw [abs_mul]
        exact (mul_le_mul (abs_timeCutoff_le_one r₁ r₂ s) (hMslk s hs x).1 (abs_nonneg _)
          zero_le_one).trans (by rw [one_mul])
      exact (abs_sub _ _).trans (add_le_add h1 h2)⟩
    (fun _ _ _ _ ↦ rfl)
    (fun s hs ↦ ((memParabolicC21Holder_iff.mp hW_c21).2.2.2.1 s ⟨hs.1.le, hs.2⟩).sub
      (contDiff_const.mul ((memParabolicC21Holder_iff.mp (hv_c21 k)).2.2.2.1 s
        ⟨hs.1.le, hs.2⟩)))
    (fun s hs x hx ↦ by
      have hdW := hW_tdiff x (subset_closure hx) s ⟨hs.1.le, hs.2⟩
      have hdv := hv_tdiff k x (subset_closure hx) s ⟨hs.1.le, hs.2⟩
      have hdχ : DifferentiableAt ℝ χ s := hχ_cd.differentiable (by simp) s
      have h1 : parabolicTimeDeriv W_η (ofCoords x s) =
          deriv (fun r ↦ W_η (ofCoords x r)) s := by simp [parabolicTimeDeriv_apply]
      have h2 : parabolicTimeDeriv (v_seq k) (ofCoords x s) =
          deriv (fun r ↦ v_seq k (ofCoords x r)) s := by simp [parabolicTimeDeriv_apply]
      rw [h1, h2]
      exact (hdW.hasDerivAt.sub (hdχ.hasDerivAt.mul hdv.hasDerivAt)).hasDerivWithinAt)
    (fun s hs x hx hxR ↦ by
      have hW_p := hW_pde x (subset_closure hx) s ⟨hs.1.le, hs.2⟩
      have hv_p := hv_pde k x (subset_closure hx) s ⟨hs.1.le, hs.2⟩
      simp only [parabolicNeumannOp_apply, parabolicSpatialGrad_apply, space_ofCoords,
        time_ofCoords, zero_mul, add_zero] at hW_p hv_p
      have hcdW := (memParabolicC21Holder_iff.mp hW_c21).2.2.2.1 s ⟨hs.1.le, hs.2⟩
      have hcdv := (memParabolicC21Holder_iff.mp (hv_c21 k)).2.2.2.1 s ⟨hs.1.le, hs.2⟩
      rw [laplacian_sub_mul_eq (χ s) hcdW hcdv x, gradient_sub_mul_eq (χ s) hcdW hcdv x,
        one_mul, inner_sub_right, real_inner_smul_right, zero_mul, zero_add]
      have heq_op : parabolicTimeDeriv W_η (ofCoords x s) -
          (deriv χ s * v_seq k (ofCoords x s) +
            χ s * parabolicTimeDeriv (v_seq k) (ofCoords x s)) -
          (Δ (fun y ↦ W_η (ofCoords y s)) x -
            χ s * Δ (fun y ↦ v_seq k (ofCoords y s)) x) +
          (⟪b_op x, gradient (fun y ↦ W_η (ofCoords y s)) x⟫_ℝ -
            χ s * ⟪b_op x, gradient (fun y ↦ v_seq k (ofCoords y s)) x⟫_ℝ) =
          χ s * (G x (v (ofCoords x s)) - G x (v_seq k (ofCoords x s))) +
            deriv χ s * (v (ofCoords x s) - v_seq k (ofCoords x s)) := by
        linear_combination hW_p - χ s * hv_p
      rw [heq_op]
      have hlip1 := hG_lip x x (v (ofCoords x s)) (v_seq k (ofCoords x s))
      rw [sub_self, norm_zero, Real.zero_rpow hα.1.ne', zero_add] at hlip1
      have hdiff_loc : |v (ofCoords x s) - v_seq k (ofCoords x s)| ≤ δ_loc := by
        rw [abs_sub_comm]; exact hk_loc x (subset_closure hx) hxR s ⟨hs.1.le, hs.2⟩
      have ht1 : |χ s * (G x (v (ofCoords x s)) - G x (v_seq k (ofCoords x s)))| ≤
          LG * δ_loc := by
        rw [abs_mul]
        exact (mul_le_mul (abs_timeCutoff_le_one r₁ r₂ s)
          (hlip1.trans (mul_le_mul_of_nonneg_left hdiff_loc hLG)) (abs_nonneg _)
          zero_le_one).trans (by rw [one_mul])
      have ht2 : |deriv χ s * (v (ofCoords x s) - v_seq k (ofCoords x s))| ≤
          L₁ * (r₂ - r₁)⁻¹ * δ_loc := by
        rw [abs_mul]
        exact mul_le_mul (hd1 s) hdiff_loc (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans (by dsimp [C_f]; linarith))
    (fun s hs x hx ↦ by
      have hW_p := hW_pde x (subset_closure hx) s ⟨hs.1.le, hs.2⟩
      have hv_p := hv_pde k x (subset_closure hx) s ⟨hs.1.le, hs.2⟩
      simp only [parabolicNeumannOp_apply, parabolicSpatialGrad_apply, space_ofCoords,
        time_ofCoords, zero_mul, add_zero] at hW_p hv_p
      have hcdW := (memParabolicC21Holder_iff.mp hW_c21).2.2.2.1 s ⟨hs.1.le, hs.2⟩
      have hcdv := (memParabolicC21Holder_iff.mp (hv_c21 k)).2.2.2.1 s ⟨hs.1.le, hs.2⟩
      rw [laplacian_sub_mul_eq (χ s) hcdW hcdv x, gradient_sub_mul_eq (χ s) hcdW hcdv x,
        one_mul, inner_sub_right, real_inner_smul_right, zero_mul, zero_add]
      have heq_op : parabolicTimeDeriv W_η (ofCoords x s) -
          (deriv χ s * v_seq k (ofCoords x s) +
            χ s * parabolicTimeDeriv (v_seq k) (ofCoords x s)) -
          (Δ (fun y ↦ W_η (ofCoords y s)) x -
            χ s * Δ (fun y ↦ v_seq k (ofCoords y s)) x) +
          (⟪b_op x, gradient (fun y ↦ W_η (ofCoords y s)) x⟫_ℝ -
            χ s * ⟪b_op x, gradient (fun y ↦ v_seq k (ofCoords y s)) x⟫_ℝ) =
          χ s * (G x (v (ofCoords x s)) - G x (v_seq k (ofCoords x s))) +
            deriv χ s * (v (ofCoords x s) - v_seq k (ofCoords x s)) := by
        linear_combination hW_p - χ s * hv_p
      rw [heq_op]
      have hmem_xs : ofCoords x s ∈ closure (parabolicCylinder Ω T') := by
        rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]
        exact ⟨subset_closure hx, ⟨hs.1.le, hs.2⟩⟩
      have hdiff_g : |v (ofCoords x s) - v_seq k (ofCoords x s)| ≤ 2 * R₀ := by
        linarith [abs_sub (v (ofCoords x s)) (v_seq k (ofCoords x s)),
          hv_sup_R₀_lim _ hmem_xs, hv_sup_R₀ k _ hmem_xs]
      have hlip1 := hG_lip x x (v (ofCoords x s)) (v_seq k (ofCoords x s))
      rw [sub_self, norm_zero, Real.zero_rpow hα.1.ne', zero_add] at hlip1
      have ht1 : |χ s * (G x (v (ofCoords x s)) - G x (v_seq k (ofCoords x s)))| ≤
          LG * (2 * R₀) := by
        rw [abs_mul]
        exact (mul_le_mul (abs_timeCutoff_le_one r₁ r₂ s)
          (hlip1.trans (mul_le_mul_of_nonneg_left hdiff_g hLG)) (abs_nonneg _)
          zero_le_one).trans (by rw [one_mul])
      have ht2 : |deriv χ s * (v (ofCoords x s) - v_seq k (ofCoords x s))| ≤
          L₁ * (r₂ - r₁)⁻¹ * (2 * R₀) := by
        rw [abs_mul]
        exact mul_le_mul (hd1 s) hdiff_g (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans (by dsimp [Mf_glob, C_f]; linarith))
    (fun s hs q hq ↦ by
      have hcdW := (memParabolicC21Holder_iff.mp hW_c21).2.2.2.1 s ⟨hs.1.le, hs.2⟩
      have hcdv := (memParabolicC21Holder_iff.mp (hv_c21 k)).2.2.2.1 s ⟨hs.1.le, hs.2⟩
      have hWbc := hW_bc q hq s ⟨hs.1.le, hs.2⟩
      rw [definingDomainBundle_outwardNormal] at hWbc
      rw [gradient_sub_mul_eq (χ s) hcdW hcdv q, inner_sub_left, real_inner_smul_left, hWbc,
        hv_bc k q hq s ⟨hs.1.le, hs.2⟩, mul_zero, sub_self])
    (fun x _ _ ↦ by
      dsimp only [χ]
      rw [hW_init x, timeCutoff_of_le hr₁_lt hr₁_pos.le, zero_mul, sub_self, abs_zero])
    (fun x _ ↦ by
      dsimp only [χ]
      rw [hW_init x, timeCutoff_of_le hr₁_lt hr₁_pos.le, zero_mul, sub_self, abs_zero])
    p.time hpt p.space hpx
  have hmax_eq : max 0 (C_f * δ_loc / (1 - 0)) = C_f * δ_loc := by
    rw [sub_zero, div_one, max_eq_right hCfδ_nn]
  rw [ofCoords_space_time, hmax_eq] at hcmp
  have hmul := mul_le_mul_of_nonneg_left hcmp (Real.exp_pos (1 * p.time)).le
  have hcancel : Real.exp (1 * p.time) * (Real.exp (-1 * p.time) *
      |W_η p - χ p.time * v_seq k p|) = |W_η p - χ p.time * v_seq k p| := by
    rw [← mul_assoc, ← Real.exp_add, show 1 * p.time + -1 * p.time = 0 by ring,
      Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  have hexp_le : Real.exp (1 * p.time) ≤ E1 :=
    Real.exp_le_exp.mpr (by linarith [hpt.2])
  have hW_vk : |W_η p - χ p.time * v_seq k p| ≤
      E1 * (C_f * δ_loc +
        C_tail * (max 0 Mf_glob / (1 + R_loc ^ 2)) * (1 + ‖p.space‖ ^ 2)) :=
    hmul.trans (mul_le_mul_of_nonneg_right hexp_le (by positivity))
  have hloc_term : E1 * (C_f * δ_loc) ≤ ε / 4 := by
    have h1 : δ_loc ≤ ε / (4 * E1 * C_f) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hE1_pos hCf_pos).le
    have h3 : E1 * C_f * (ε / (4 * E1 * C_f)) = ε / 4 := by
      field_simp [hE1_pos.ne', hCf_pos.ne']
    linarith
  have hvk_v : |χ p.time * v_seq k p - χ p.time * v p| ≤ ε / 4 := by
    rw [← mul_sub, abs_mul]
    have h1 : |v_seq k p - v p| ≤ δ_loc := by
      simpa [ofCoords_space_time] using hk_loc p.space hpx hp_le_Rloc p.time hpt
    have h2 : δ_loc ≤ ε / 4 := min_le_left _ _
    exact (mul_le_mul (abs_timeCutoff_le_one r₁ r₂ p.time) (h1.trans h2)
      (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have htri : |W_η p - χ p.time * v p| ≤
      |W_η p - χ p.time * v_seq k p| + |χ p.time * v_seq k p - χ p.time * v p| :=
    abs_sub_le _ _ _
  linarith

end BootstrapHelpers

section MainBootstrapTheorem

/-- Unconditional proof of `PaperLib.PDE.exists_classicalSemilinearNeumannSolution` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), returning the exact expanded conjunction
of `IsClassicalNeumannParabolicSolution Ω b F u₀ T u`. -/
theorem exists_classicalSemilinearNeumannSolution_proof {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    {T : ℝ} (hT : 0 < T)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∃ Mb : ℝ, (∀ x ∈ closure Ω, ‖b x‖ ≤ Mb) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖b x - b y‖ ≤ Mb * ‖x - y‖ ^ α))
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_lin : ∃ MF : ℝ, 0 ≤ MF ∧
      ∀ x ∈ closure Ω, ∀ r : ℝ, |F x r| ≤ MF * (1 + |r|))
    (hF_reg : ∀ R : ℝ, 0 < R → ∃ KR : ℝ, 0 ≤ KR ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        ∀ r₁ ∈ Icc (-R) R, ∀ r₂ ∈ Icc (-R) R,
          |F x r₁ - F y r₂| ≤ KR * (‖x - y‖ ^ α + |r₁ - r₂|))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_cont : ContinuousOn u₀ (closure Ω))
    (hu₀_bdd : ∃ M₀ : ℝ, ∀ x ∈ closure Ω, |u₀ x| ≤ M₀) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      0 < T ∧ ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ closure Ω) ∧
        (∃ Mu : ℝ, ∀ t ∈ Icc 0 T, ∀ z ∈ closure Ω, |u t z| ≤ Mu) ∧
        (∀ z ∈ closure Ω, u 0 z = u₀ z) ∧
        ∀ η : ℝ, 0 < η → η ≤ T →
          ∃ (dt_u U : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (Mη : ℝ),
            (∀ t ∈ Icc η T, ∀ z ∈ closure Ω, U t z = u t z) ∧
            (∀ t ∈ Icc η T, ContDiff ℝ 2 (U t)) ∧
            (∀ t ∈ Icc η T, ∀ x : EuclideanSpace ℝ (Fin d),
              |U t x| ≤ Mη ∧ ‖gradient (U t) x‖ ≤ Mη ∧ |Δ (U t) x| ≤ Mη) ∧
            ContinuousOn (Function.uncurry dt_u) (Icc η T ×ˢ closure Ω) ∧
            ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (U p.1) p.2)
              (Icc η T ×ˢ closure Ω) ∧
            ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Δ (U p.1) p.2)
              (Icc η T ×ˢ closure Ω) ∧
            (∀ t ∈ Icc η T, ∀ z ∈ closure Ω, |dt_u t z| ≤ Mη) ∧
            (∀ z ∈ closure Ω, ∀ t ∈ Icc η T,
              HasDerivWithinAt (fun τ ↦ u τ z) (dt_u t z) (Icc η T) t) ∧
            (∀ t ∈ Icc η T, ∀ z ∈ closure Ω,
              dt_u t z =
                (1 / 2 : ℝ) * Δ (U t) z + ⟪b z, gradient (U t) z⟫_ℝ + F z (u t z)) ∧
            (∀ t ∈ Icc η T, ∀ q ∈ frontier Ω,
              ⟪gradient (U t) q, inwardUnitNormal Ω q⟫_ℝ = 0) := by
  classical
  -- Case 1: Empty domain is vacuous (`closure ∅ = ∅`, `frontier ∅ = ∅`)
  rcases eq_empty_or_nonempty Ω with rfl | hΩ_ne
  · refine ⟨fun _ _ ↦ 0, hT, by simp, ⟨0, by simp⟩, by simp, fun η _ _ ↦ ?_⟩
    refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, 0, by simp, fun _ _ ↦ contDiff_const,
      fun _ _ x ↦ ?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
    have hl0 : Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 := by
      have heq : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) =
          (0 : ℝ) • fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) := by ext; simp
      rw [heq, InnerProductSpace.laplacian_smul (0 : ℝ) contDiff_const.contDiffAt, zero_smul]
    simp [hl0]
  -- Case 2: Nonempty domain (`1 ≤ d`, `(closure Ω).Nonempty`)
  have hd : 1 ≤ d := hΩ.one_le_dim
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  obtain ⟨x₀, hx₀⟩ := hΩ_ne.closure
  obtain ⟨Mb, hb_bd, hb_hol⟩ := hb
  have hMb : 0 ≤ Mb := le_trans (norm_nonneg (b x₀)) (hb_bd x₀ hx₀)
  obtain ⟨MF, hMF, hF_lin_bd⟩ := hF_lin
  obtain ⟨M₀, hu₀_bd⟩ := hu₀_bdd
  have hM₀ : 0 ≤ M₀ := le_trans (abs_nonneg (u₀ x₀)) (hu₀_bd x₀ hx₀)
  -- Rescaled parameters: `T' = T / 2`, `δ' = α / 2 ∈ (0, 1/2)`, `b_op = -2 • b`
  set T' : ℝ := T / 2
  have hT' : 0 < T' := half_pos hT
  set δ' : ℝ := α / 2
  have hδ'0 : 0 < δ' := half_pos hα.1
  have hδ'half : δ' < 1 / 2 := by dsimp [δ']; linarith [hα.2]
  have hδ'1 : δ' < 1 := lt_trans hδ'half (by norm_num)
  have hδ'α : δ' ≤ α := by dsimp [δ']; linarith [hα.1]
  let b_op : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (-2 : ℝ) • b x
  set Mb_op : ℝ := 2 * Mb
  have hMb_op : 0 ≤ Mb_op := by dsimp [Mb_op]; positivity
  have hb_op_bd : ∀ x ∈ Ω, ‖b_op x‖ ≤ Mb_op := fun x hx ↦ by
    dsimp only [b_op, Mb_op]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hb_bd x (subset_closure hx)) (by norm_num)
  have hb_op_reg :
      IsHolderRegularParabolicCoeffs δ' Ω T' (fun p ↦ b_op p.space) (fun _ ↦ 0) :=
    isHolderRegularParabolicCoeffs_negTwo_smul hδ'0 hδ'α hα.2 hT' hMb hb_bd hb_hol
  -- A priori amplitude cap `R₀` and global McShane–Whitney cutoff extension `G` of `2 * F`
  set R_cap : ℝ := Real.exp ((2 * MF + 1) * T') * max M₀ (2 * MF)
  have hRcap_nn : 0 ≤ R_cap := by dsimp [R_cap]; positivity
  set R₀ : ℝ := R_cap + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith
  obtain ⟨KR₀, hKR₀, hF_reg_R₀⟩ := hF_reg R₀ hR₀_pos
  obtain ⟨G, hG_eq, hG_bd, hG_lip⟩ :=
    exists_mcshane_nonlinearity_ext hΩ_ne.closure hα hR₀_pos hMF hKR₀ hF_lin_bd hF_reg_R₀
  set MG : ℝ := 2 * MF * (1 + R₀)
  set LG : ℝ := 2 * KR₀
  have hMG : 0 ≤ MG := by dsimp [MG]; positivity
  have hLG : 0 ≤ LG := by dsimp [LG]; positivity
  -- Step 1: Smooth Neumann-compatible approximation sequence `u₀_seq`
  obtain ⟨u₀_seq, M_glob, hu₀_c2, hu₀_glob, hu₀_bd_M₀, hu₀_bc, hu₀_conv⟩ :=
    exists_unbounded_neumann_c2Holder_approx hd hΩ hδ'0 hδ'1 hu₀_cont hM₀ hu₀_bd
  -- Step 2: Solve each smooth semilinear problem via Picard solver -> sequence `v_k`
  have hv_exists : ∀ k : ℕ, ∃ w : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ,
      MemParabolicC21Holder δ' Ω T' w ∧
      (∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T',
        DifferentiableAt ℝ (fun s ↦ w (ofCoords x s)) t) ∧
      (∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T',
        parabolicNeumannOp (fun p ↦ b_op p.space) (fun _ ↦ 0) w (ofCoords x t) =
          G x (w (ofCoords x t))) ∧
      (∀ q ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) T',
        ⟪gradient (fun y ↦ w (ofCoords y t)) q, -inwardUnitNormal Ω q⟫_ℝ = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), w (ofCoords x 0) = u₀_seq k x) ∧
      (∃ M_sl : ℝ, ∀ t ∈ Icc (0 : ℝ) T', ∀ x : EuclideanSpace ℝ (Fin d),
        |w (ofCoords x t)| ≤ M_sl ∧
        ‖gradient (fun y ↦ w (ofCoords y t)) x‖ ≤ M_sl ∧
        |Δ (fun y ↦ w (ofCoords y t)) x| ≤ M_sl) := fun k ↦
    exists_smooth_semilinear_neumann_solution hd hΩ hα hδ'0 hδ'half hδ'α hT' hMb_op hMG hLG
      hb_op_bd hb_op_reg hG_bd hG_lip hM₀ (hu₀_glob k).1 (hu₀_c2 k) (hu₀_bd_M₀ k)
      (hu₀_glob k).2 (hu₀_bc k)
  let v_seq : ℕ → ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun k ↦ Classical.choose (hv_exists k)
  have hv_c21 : ∀ k, MemParabolicC21Holder δ' Ω T' (v_seq k) :=
    fun k ↦ (Classical.choose_spec (hv_exists k)).1
  have hv_tdiff : ∀ k, ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T',
      DifferentiableAt ℝ (fun s ↦ v_seq k (ofCoords x s)) t :=
    fun k ↦ (Classical.choose_spec (hv_exists k)).2.1
  have hv_pde : ∀ k, ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T',
      parabolicNeumannOp (fun p ↦ b_op p.space) (fun _ ↦ 0) (v_seq k) (ofCoords x t) =
        G x (v_seq k (ofCoords x t)) :=
    fun k ↦ (Classical.choose_spec (hv_exists k)).2.2.1
  have hv_bc : ∀ k, ∀ q ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) T',
      ⟪gradient (fun y ↦ v_seq k (ofCoords y t)) q, -inwardUnitNormal Ω q⟫_ℝ = 0 :=
    fun k ↦ (Classical.choose_spec (hv_exists k)).2.2.2.1
  have hv_init : ∀ k, ∀ x : EuclideanSpace ℝ (Fin d), v_seq k (ofCoords x 0) = u₀_seq k x :=
    fun k ↦ (Classical.choose_spec (hv_exists k)).2.2.2.2.1
  have hv_sl : ∀ k, ∃ M_sl : ℝ,
      ∀ t ∈ Icc (0 : ℝ) T', ∀ x : EuclideanSpace ℝ (Fin d),
        |v_seq k (ofCoords x t)| ≤ M_sl ∧
        ‖gradient (fun y ↦ v_seq k (ofCoords y t)) x‖ ≤ M_sl ∧
        |Δ (fun y ↦ v_seq k (ofCoords y t)) x| ≤ M_sl :=
    fun k ↦ (Classical.choose_spec (hv_exists k)).2.2.2.2.2
  have hv_cont_uc : ∀ k, ContinuousOn (Function.uncurry fun t x ↦ v_seq k (ofCoords x t))
      (Icc 0 T' ×ˢ closure Ω) := fun k ↦ by
    have hcont : ContinuousOn (v_seq k) (closure (parabolicCylinder Ω T')) :=
      (memParabolicC21Holder_iff.mp (hv_c21 k)).2.2.2.2.2.1
    have hmap : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ofCoords p.2 p.1) :=
      continuous_ofCoords.comp (continuous_snd.prodMk continuous_fst)
    exact hcont.comp hmap.continuousOn fun p hp ↦ by
      rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]
      exact ⟨hp.2, hp.1⟩
  -- Step 3: Uniform amplitude bound `|v_seq k p| ≤ R_cap < R₀` on `closure Q_{T'}`
  have hv_sup_cap : ∀ k, ∀ p ∈ closure (parabolicCylinder Ω T'), |v_seq k p| ≤ R_cap := by
    intro k p hp
    obtain ⟨M_sl, hMsl⟩ := hv_sl k
    have hmp := abs_le_of_parabolic_neumann_subsolution hd_pos hΩ hα hT' zero_lt_one hMb_op
      (by positivity : 0 ≤ 2 * MF) (by linarith : 2 * MF < 2 * MF + 1) hM₀
      (by positivity : 0 ≤ 2 * MF)
      (b := fun _ x ↦ b_op x) (fun _ _ x hx ↦ hb_op_bd x hx)
      (u := fun t x ↦ v_seq k (ofCoords x t)) (U := fun t x ↦ v_seq k (ofCoords x t))
      (dt_u := fun t x ↦ parabolicTimeDeriv (v_seq k) (ofCoords x t))
      (hv_cont_uc k)
      ⟨M_sl, fun t ht x _ ↦ (hMsl t ht x).1⟩
      (fun _ _ _ _ ↦ rfl)
      (fun t ht ↦ (memParabolicC21Holder_iff.mp (hv_c21 k)).2.2.2.1 t ⟨ht.1.le, ht.2⟩)
      (fun t ht x hx ↦ by
        have hda := hv_tdiff k x (subset_closure hx) t ⟨ht.1.le, ht.2⟩
        have hderiv : parabolicTimeDeriv (v_seq k) (ofCoords x t) =
            deriv (fun s ↦ v_seq k (ofCoords x s)) t := by
          simp [parabolicTimeDeriv_apply]
        rw [hderiv]; exact hda.hasDerivAt.hasDerivWithinAt)
      (fun t ht x hx ↦ by
        have hpde := hv_pde k x (subset_closure hx) t ⟨ht.1.le, ht.2⟩
        simp only [parabolicNeumannOp_apply, parabolicSpatialGrad_apply, space_ofCoords,
          time_ofCoords, zero_mul, add_zero] at hpde
        rw [one_mul, hpde, hG_eq x (subset_closure hx)]
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 := hF_lin_bd x (subset_closure hx) (max (-R₀) (min R₀ (v_seq k (ofCoords x t))))
        have h2 := abs_clamp_le_abs hR₀_pos.le (v_seq k (ofCoords x t))
        have hexp : 1 ≤ Real.exp ((2 * MF + 1) * t) :=
          Real.one_le_exp (mul_nonneg (by linarith) ht.1.le)
        have h3 : 2 * MF * (1 + |max (-R₀) (min R₀ (v_seq k (ofCoords x t)))|) ≤
            2 * MF * (1 + |v_seq k (ofCoords x t)|) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        nlinarith)
      (fun t ht q hq ↦ hv_bc k q hq t ⟨ht.1.le, ht.2⟩)
      (fun x hx ↦ by rw [hv_init k x]; exact hu₀_bd_M₀ k x hx)
    obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hT').mp hp
    have h1 := hmp p.time hpt p.space hpx
    have hsub1 : 2 * MF + 1 - 2 * MF = 1 := by ring
    rw [ofCoords_space_time, hsub1, div_one] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((2 * MF + 1) * p.time)).le
    have hcancel : Real.exp ((2 * MF + 1) * p.time) *
        (Real.exp (-(2 * MF + 1) * p.time) * |v_seq k p|) = |v_seq k p| := by
      rw [← mul_assoc, ← Real.exp_add,
        show (2 * MF + 1) * p.time + -(2 * MF + 1) * p.time = 0 by ring, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    have hexp_le : Real.exp ((2 * MF + 1) * p.time) ≤ Real.exp ((2 * MF + 1) * T') :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpt.2 (by linarith))
    exact hmul.trans (mul_le_mul_of_nonneg_right hexp_le (by positivity))
  have hv_sup_R₀ : ∀ k, ∀ p ∈ closure (parabolicCylinder Ω T'), |v_seq k p| ≤ R₀ :=
    fun k p hp ↦ (hv_sup_cap k p hp).trans (by dsimp [R₀]; linarith)
  -- Step 4: Locally uniform Cauchy convergence of `v_seq` on `closure Q_{T'}`
  obtain ⟨C_tail, hCtail_pos, htail_cmp⟩ :=
    exists_local_tail_comparison_parabolic_neumann hd_pos hΩ hα hT' zero_lt_one hMb_op
  have hv_cauchy_loc : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ k : ℕ, N ≤ k → ∀ m : ℕ, N ≤ m →
        ∀ x ∈ closure Ω, ‖x‖ ≤ R → ∀ t ∈ Icc (0 : ℝ) T',
          |v_seq k (ofCoords x t) - v_seq m (ofCoords x t)| < ε := by
    intro R hR ε hε
    set lam : ℝ := LG + 1
    have hlam_gt : LG < lam := by dsimp [lam]; linarith
    have hlam_pos : 0 < lam := by dsimp [lam]; positivity
    set E_lam : ℝ := Real.exp (lam * T')
    have hElam_pos : 0 < E_lam := Real.exp_pos _
    set R_big : ℝ := max R (Real.sqrt (E_lam * C_tail * (2 * M₀) * (1 + R ^ 2) * (4 / ε) + 1))
    have hRbig_pos : 0 < R_big := lt_of_lt_of_le hR (le_max_left _ _)
    have hRbig_ge_R : R ≤ R_big := le_max_left _ _
    have htail_small : E_lam * (C_tail * (max (2 * M₀) 0 / (1 + R_big ^ 2)) * (1 + R ^ 2)) <
        ε / 2 := by
      rw [max_eq_left (by positivity : (0 : ℝ) ≤ 2 * M₀)]
      have hsq : E_lam * C_tail * (2 * M₀) * (1 + R ^ 2) * (4 / ε) + 1 ≤ R_big ^ 2 := by
        have hnn : 0 ≤ E_lam * C_tail * (2 * M₀) * (1 + R ^ 2) * (4 / ε) + 1 := by positivity
        calc E_lam * C_tail * (2 * M₀) * (1 + R ^ 2) * (4 / ε) + 1
            = (Real.sqrt (E_lam * C_tail * (2 * M₀) * (1 + R ^ 2) * (4 / ε) + 1)) ^ 2 :=
              (Real.sq_sqrt hnn).symm
          _ ≤ R_big ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
      have hden_pos : 0 < 1 + R_big ^ 2 := by positivity
      have h1 : E_lam * C_tail * (2 * M₀) * (1 + R ^ 2) * (4 / ε) < 1 + R_big ^ 2 := by linarith
      have h2 : E_lam * C_tail * (2 * M₀) * (1 + R ^ 2) / (1 + R_big ^ 2) < ε / 4 := by
        rw [div_lt_iff₀ hden_pos]
        have h3 := mul_lt_mul_of_pos_right h1 (show 0 < ε / 4 by linarith)
        have h4 : E_lam * C_tail * (2 * M₀) * (1 + R ^ 2) * (4 / ε) * (ε / 4) =
            E_lam * C_tail * (2 * M₀) * (1 + R ^ 2) := by field_simp [hε.ne']
        linarith
      have heq : E_lam * (C_tail * (2 * M₀ / (1 + R_big ^ 2)) * (1 + R ^ 2)) =
          E_lam * C_tail * (2 * M₀) * (1 + R ^ 2) / (1 + R_big ^ 2) := by ring
      linarith
    set δ_init : ℝ := ε / (4 * E_lam)
    have hδinit_pos : 0 < δ_init := by positivity
    obtain ⟨N, hN⟩ := hu₀_conv R_big hRbig_pos (δ_init / 2) (half_pos hδinit_pos)
    refine ⟨N, fun k hk m hm x hx hxR t ht ↦ ?_⟩
    obtain ⟨M_sl_k, hMslk⟩ := hv_sl k
    obtain ⟨M_sl_m, hMslm⟩ := hv_sl m
    have hcmp := htail_cmp hLG hlam_gt hRbig_pos hδinit_pos.le
      (by positivity : 0 ≤ 2 * M₀) le_rfl le_rfl
      (b := fun _ y ↦ b_op y) (fun _ _ y hy ↦ hb_op_bd y hy)
      (u := fun s y ↦ v_seq k (ofCoords y s) - v_seq m (ofCoords y s))
      (U := fun s y ↦ v_seq k (ofCoords y s) - v_seq m (ofCoords y s))
      (dt_u := fun s y ↦ parabolicTimeDeriv (v_seq k) (ofCoords y s) -
        parabolicTimeDeriv (v_seq m) (ofCoords y s))
      ((hv_cont_uc k).sub (hv_cont_uc m))
      ⟨M_sl_k + M_sl_m, fun s hs y _ ↦
        (abs_sub _ _).trans (add_le_add (hMslk s hs y).1 (hMslm s hs y).1)⟩
      (fun _ _ _ _ ↦ rfl)
      (fun s hs ↦ ((memParabolicC21Holder_iff.mp (hv_c21 k)).2.2.2.1 s ⟨hs.1.le, hs.2⟩).sub
        ((memParabolicC21Holder_iff.mp (hv_c21 m)).2.2.2.1 s ⟨hs.1.le, hs.2⟩))
      (fun s hs y hy ↦ by
        have hdk := hv_tdiff k y (subset_closure hy) s ⟨hs.1.le, hs.2⟩
        have hdm := hv_tdiff m y (subset_closure hy) s ⟨hs.1.le, hs.2⟩
        have h1 : parabolicTimeDeriv (v_seq k) (ofCoords y s) =
            deriv (fun r ↦ v_seq k (ofCoords y r)) s := by simp [parabolicTimeDeriv_apply]
        have h2 : parabolicTimeDeriv (v_seq m) (ofCoords y s) =
            deriv (fun r ↦ v_seq m (ofCoords y r)) s := by simp [parabolicTimeDeriv_apply]
        rw [h1, h2]
        exact (hdk.hasDerivAt.sub hdm.hasDerivAt).hasDerivWithinAt)
      (fun s hs y hy _ ↦ by
        have hpk := hv_pde k y (subset_closure hy) s ⟨hs.1.le, hs.2⟩
        have hpm := hv_pde m y (subset_closure hy) s ⟨hs.1.le, hs.2⟩
        simp only [parabolicNeumannOp_apply, parabolicSpatialGrad_apply, space_ofCoords,
          time_ofCoords, zero_mul, add_zero] at hpk hpm
        have hcd_k := (memParabolicC21Holder_iff.mp (hv_c21 k)).2.2.2.1 s ⟨hs.1.le, hs.2⟩
        have hcd_m := (memParabolicC21Holder_iff.mp (hv_c21 m)).2.2.2.1 s ⟨hs.1.le, hs.2⟩
        rw [laplacian_sub_eq hcd_k hcd_m y, gradient_sub_eq hcd_k hcd_m y, one_mul,
          inner_sub_right]
        have heq_op : (parabolicTimeDeriv (v_seq k) (ofCoords y s) -
            parabolicTimeDeriv (v_seq m) (ofCoords y s)) -
            (Δ (fun z ↦ v_seq k (ofCoords z s)) y - Δ (fun z ↦ v_seq m (ofCoords z s)) y) +
            (⟪b_op y, gradient (fun z ↦ v_seq k (ofCoords z s)) y⟫_ℝ -
              ⟪b_op y, gradient (fun z ↦ v_seq m (ofCoords z s)) y⟫_ℝ) =
            G y (v_seq k (ofCoords y s)) - G y (v_seq m (ofCoords y s)) := by
          linear_combination hpk - hpm
        rw [heq_op, add_zero]
        have hlip1 := hG_lip y y (v_seq k (ofCoords y s)) (v_seq m (ofCoords y s))
        rwa [sub_self, norm_zero, Real.zero_rpow hα.1.ne', zero_add] at hlip1)
      (fun s hs y hy ↦ by
        have hpk := hv_pde k y (subset_closure hy) s ⟨hs.1.le, hs.2⟩
        have hpm := hv_pde m y (subset_closure hy) s ⟨hs.1.le, hs.2⟩
        simp only [parabolicNeumannOp_apply, parabolicSpatialGrad_apply, space_ofCoords,
          time_ofCoords, zero_mul, add_zero] at hpk hpm
        have hcd_k := (memParabolicC21Holder_iff.mp (hv_c21 k)).2.2.2.1 s ⟨hs.1.le, hs.2⟩
        have hcd_m := (memParabolicC21Holder_iff.mp (hv_c21 m)).2.2.2.1 s ⟨hs.1.le, hs.2⟩
        rw [laplacian_sub_eq hcd_k hcd_m y, gradient_sub_eq hcd_k hcd_m y, one_mul,
          inner_sub_right]
        have heq_op : (parabolicTimeDeriv (v_seq k) (ofCoords y s) -
            parabolicTimeDeriv (v_seq m) (ofCoords y s)) -
            (Δ (fun z ↦ v_seq k (ofCoords z s)) y - Δ (fun z ↦ v_seq m (ofCoords z s)) y) +
            (⟪b_op y, gradient (fun z ↦ v_seq k (ofCoords z s)) y⟫_ℝ -
              ⟪b_op y, gradient (fun z ↦ v_seq m (ofCoords z s)) y⟫_ℝ) =
            G y (v_seq k (ofCoords y s)) - G y (v_seq m (ofCoords y s)) := by
          linear_combination hpk - hpm
        rw [heq_op, add_zero]
        have hlip1 := hG_lip y y (v_seq k (ofCoords y s)) (v_seq m (ofCoords y s))
        rwa [sub_self, norm_zero, Real.zero_rpow hα.1.ne', zero_add] at hlip1)
      (fun s hs q hq ↦ by
        have hcd_k := (memParabolicC21Holder_iff.mp (hv_c21 k)).2.2.2.1 s ⟨hs.1.le, hs.2⟩
        have hcd_m := (memParabolicC21Holder_iff.mp (hv_c21 m)).2.2.2.1 s ⟨hs.1.le, hs.2⟩
        rw [gradient_sub_eq hcd_k hcd_m q, inner_sub_left, hv_bc k q hq s ⟨hs.1.le, hs.2⟩,
          hv_bc m q hq s ⟨hs.1.le, hs.2⟩, sub_self])
      (fun y hy hyR ↦ by
        rw [hv_init k y, hv_init m y]
        have h1 := hN k hk y hy hyR
        have h2 := hN m hm y hy hyR
        have htri : |u₀_seq k y - u₀_seq m y| ≤
            |u₀_seq k y - u₀ y| + |u₀_seq m y - u₀ y| := by
          simpa [abs_sub_comm (u₀ y) (u₀_seq m y)] using
            abs_sub_le (u₀_seq k y) (u₀ y) (u₀_seq m y)
        linarith)
      (fun y hy ↦ by
        rw [hv_init k y, hv_init m y]
        linarith [abs_sub (u₀_seq k y) (u₀_seq m y),
          hu₀_bd_M₀ k y hy, hu₀_bd_M₀ m y hy])
      t ht x hx
    rw [zero_div, max_eq_left hδinit_pos.le] at hcmp
    have hmul := mul_le_mul_of_nonneg_left hcmp (Real.exp_pos (lam * t)).le
    have hcancel : Real.exp (lam * t) * (Real.exp (-lam * t) *
        |v_seq k (ofCoords x t) - v_seq m (ofCoords x t)|) =
        |v_seq k (ofCoords x t) - v_seq m (ofCoords x t)| := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [hcancel] at hmul
    have hexp_le : Real.exp (lam * t) ≤ E_lam :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam_pos.le)
    have hnorm_sq : 1 + ‖x‖ ^ 2 ≤ 1 + R ^ 2 := by nlinarith [norm_nonneg x]
    have htail_x : C_tail * (max (2 * M₀) 0 / (1 + R_big ^ 2)) * (1 + ‖x‖ ^ 2) ≤
        C_tail * (max (2 * M₀) 0 / (1 + R_big ^ 2)) * (1 + R ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
    have hbound : |v_seq k (ofCoords x t) - v_seq m (ofCoords x t)| ≤
        E_lam * (δ_init + C_tail * (max (2 * M₀) 0 / (1 + R_big ^ 2)) * (1 + R ^ 2)) :=
      hmul.trans (mul_le_mul hexp_le (add_le_add le_rfl htail_x) (by positivity) hElam_pos.le)
    have hterm1 : E_lam * δ_init = ε / 4 := by
      dsimp only [δ_init]; field_simp [hElam_pos.ne']
    linarith
  -- Step 5: Define the pointwise limit `v` and derive locally uniform convergence & continuity
  let v : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p ↦ limUnder atTop (fun k ↦ v_seq k p)
  have hv_tend : ∀ p ∈ closure (parabolicCylinder Ω T'),
      Tendsto (fun k ↦ v_seq k p) atTop (𝓝 (v p)) := fun p hp ↦ by
    obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hT').mp hp
    have hcauchy : CauchySeq (fun k ↦ v_seq k p) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hv_cauchy_loc (‖p.space‖ + 1) (by positivity) ε hε
      refine ⟨N, fun k hk m hm ↦ ?_⟩
      rw [Real.dist_eq]
      simpa [ofCoords_space_time] using hN k hk m hm p.space hpx (by linarith) p.time hpt
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)
  have hv_conv_loc : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        ∀ x ∈ closure Ω, ‖x‖ ≤ R → ∀ t ∈ Icc (0 : ℝ) T',
          |v_seq k (ofCoords x t) - v (ofCoords x t)| ≤ ε := fun R hR ε hε ↦ by
    obtain ⟨N, hN⟩ := hv_cauchy_loc R hR ε hε
    refine ⟨N, fun k hk x hx hxR t ht ↦ ?_⟩
    have hmem : ofCoords x t ∈ closure (parabolicCylinder Ω T') := by
      rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]; exact ⟨hx, ht⟩
    exact le_of_tendsto ((tendsto_const_nhds.sub (hv_tend _ hmem)).abs)
      (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ (hN k hk m hm x hx hxR t ht).le⟩)
  have hv_cont : ContinuousOn v (closure (parabolicCylinder Ω T')) := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    obtain ⟨hpx, _⟩ := (mem_closure_parabolicCylinder_iff hT').mp hp
    obtain ⟨N, hN⟩ := hv_conv_loc (‖p.space‖ + 2) (by positivity) (ε / 4) (by linarith)
    have hcontN : ContinuousOn (v_seq N) (closure (parabolicCylinder Ω T')) :=
      (memParabolicC21Holder_iff.mp (hv_c21 N)).2.2.2.2.2.1
    obtain ⟨δ_c, hδc_pos, hδc⟩ :=
      Metric.continuousOn_iff.mp hcontN p hp (ε / 4) (by linarith)
    refine ⟨min δ_c 1, lt_min hδc_pos zero_lt_one, fun q hq hdist ↦ ?_⟩
    obtain ⟨hqx, hqt⟩ := (mem_closure_parabolicCylinder_iff hT').mp hq
    obtain ⟨_, hpt⟩ := (mem_closure_parabolicCylinder_iff hT').mp hp
    have hsp_le : ‖q.space - p.space‖ ≤ dist q p := by
      rw [← dist_eq_norm]
      have h1 := ParabolicSpaceTime.edist_space_le q p
      rwa [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h1
    have hq_norm : ‖q.space‖ ≤ ‖p.space‖ + 2 := by
      have htri : ‖q.space‖ ≤ ‖q.space - p.space‖ + ‖p.space‖ := by
        simpa [sub_add_cancel] using norm_add_le (q.space - p.space) p.space
      linarith [hdist.trans_le (min_le_right _ _)]
    have h1 : |v_seq N q - v q| ≤ ε / 4 := by
      simpa [ofCoords_space_time] using hN N le_rfl q.space hqx hq_norm q.time hqt
    have h2 : |v_seq N p - v p| ≤ ε / 4 := by
      simpa [ofCoords_space_time] using hN N le_rfl p.space hpx (by linarith) p.time hpt
    have h3 : |v_seq N q - v_seq N p| < ε / 4 := by
      simpa [Real.dist_eq] using hδc q hq (hdist.trans_le (min_le_left _ _))
    rw [Real.dist_eq]
    have htri : |v q - v p| ≤
        |v q - v_seq N q| + |v_seq N q - v_seq N p| + |v_seq N p - v p| := by
      have ha := abs_sub_le (v q) (v_seq N q) (v p)
      have hb := abs_sub_le (v_seq N q) (v_seq N p) (v p)
      linarith
    rw [abs_sub_comm (v q) (v_seq N q)] at htri
    linarith
  have hv_sup_cap_lim : ∀ p ∈ closure (parabolicCylinder Ω T'), |v p| ≤ R_cap := fun p hp ↦
    le_of_tendsto (hv_tend p hp).abs (Eventually.of_forall fun k ↦ hv_sup_cap k p hp)
  have hv_sup_R₀_lim : ∀ p ∈ closure (parabolicCylinder Ω T'), |v p| ≤ R₀ := fun p hp ↦
    (hv_sup_cap_lim p hp).trans (by dsimp [R₀]; linarith)
  have hv_init_lim : ∀ x ∈ closure Ω, v (ofCoords x 0) = u₀ x := fun x hx ↦ by
    have hmem : ofCoords x 0 ∈ closure (parabolicCylinder Ω T') := by
      rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]
      exact ⟨hx, ⟨le_rfl, hT'.le⟩⟩
    have htend1 : Tendsto (fun k ↦ u₀_seq k x) atTop (𝓝 (v (ofCoords x 0))) := by
      simpa only [hv_init] using hv_tend (ofCoords x 0) hmem
    have htend2 : Tendsto (fun k ↦ u₀_seq k x) atTop (𝓝 (u₀ x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hu₀_conv (‖x‖ + 1) (by positivity) ε hε
      exact ⟨N, fun k hk ↦ by rw [Real.dist_eq]; exact hN k hk x hx (by linarith)⟩
    exact tendsto_nhds_unique htend1 htend2
  -- Step 6: Uniform interior parabolic Hölder bound passed pointwise from `v_seq k` to `v`
  obtain ⟨C_boot, hCboot_nn, hboot⟩ :=
    exists_uniform_interior_parabolic_holder_bound hd hΩ hα hδ'0 hδ'half hδ'α hT' hMb_op hMG
      hLG hR₀_pos.le hb_op_bd hb_op_reg hG_bd hG_lip
  have hv_shift_holder : ∀ τ ∈ Ioo (0 : ℝ) T',
      MemParabolicHolder δ' Ω (T' - τ) (fun p ↦ v (timeShift τ p)) := fun τ hτ ↦ by
    have hTτ : 0 < T' - τ := sub_pos.mpr hτ.2
    set B_τ : ℝ := C_boot * (min 1 τ)⁻¹ ^ 2
    have hBτ_nn : 0 ≤ B_τ := by dsimp [B_τ]; positivity
    have hsh_mem : ∀ p ∈ closure (parabolicCylinder Ω (T' - τ)),
        timeShift τ p ∈ closure (parabolicCylinder Ω T') := fun p hp ↦ by
      obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hTτ).mp hp
      rw [mem_closure_parabolicCylinder_iff hT', space_timeShift, time_timeShift]
      exact ⟨hpx, ⟨by linarith [hpt.1, hτ.1], by linarith [hpt.2]⟩⟩
    have hvk_sh : ∀ k, MemParabolicHolder δ' Ω (T' - τ) (fun p ↦ v_seq k (timeShift τ p)) :=
      fun k ↦ ((memParabolicInteriorC21Holder_iff.mp
        (hv_c21 k).memParabolicInteriorC21Holder).2.2.2 τ hτ).memParabolicHolder
    have hvk_bd : ∀ k,
        parabolicHolderNorm δ' Ω (T' - τ) (fun p ↦ v_seq k (timeShift τ p)) ≤ B_τ :=
      fun k ↦ hboot hτ (hv_c21 k) (hv_pde k) (hv_bc k) (hv_sup_R₀ k)
    have hsup : ∀ p ∈ closure (parabolicCylinder Ω (T' - τ)), |v (timeShift τ p)| ≤ B_τ :=
      fun p hp ↦ le_of_tendsto (hv_tend _ (hsh_mem p hp)).abs (Eventually.of_forall fun k ↦
        (abs_le_parabolicHolderNorm (hvk_sh k) hp).trans (hvk_bd k))
    have hdiff : ∀ p ∈ closure (parabolicCylinder Ω (T' - τ)),
        ∀ q ∈ closure (parabolicCylinder Ω (T' - τ)) \ {p},
          |v (timeShift τ p) - v (timeShift τ q)| ≤ B_τ * dist p q ^ δ' := fun p hp q hq ↦
      le_of_tendsto (((hv_tend _ (hsh_mem p hp)).sub (hv_tend _ (hsh_mem q hq.1))).abs)
        (Eventually.of_forall fun k ↦
          (abs_sub_le_parabolicHolderNorm (hvk_sh k) hp hq.1).trans
            (mul_le_mul_of_nonneg_right (hvk_bd k) (Real.rpow_nonneg dist_nonneg δ')))
    have hcont_sh : ContinuousOn (fun p ↦ v (timeShift τ p))
        (closure (parabolicCylinder Ω (T' - τ))) :=
      hv_cont.comp (timeShift τ).continuous.continuousOn hsh_mem
    have hen := parabolicHolderENorm_le_of_bounds hsup hdiff
    exact memParabolicHolder_iff.mpr ⟨hδ'0, hδ'1, hcont_sh,
      hen.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)⟩
  -- Step 7: Obtain linear Neumann solver and timeCutoff derivative bounds for positive-time slices
  let δnn : ℝ≥0 := ⟨δ', hδ'0.le⟩
  have hδnn0 : 0 < δnn := NNReal.coe_lt_coe.mp hδ'0
  have hδnn1 : δnn < 1 := NNReal.coe_lt_coe.mp hδ'1
  obtain ⟨C_par, hCpar_nn, hlin⟩ :=
    exists_unbounded_parabolic_neumann_solver hd hΩ hδnn0 hδnn1 hT' hb_op_reg
  obtain ⟨L₁, L₂, hL₁, hL₂, hcut_bds⟩ := exists_timeCutoff_deriv_bounds
  -- Step 8: Define the rescaled solution `u t z := v (ofCoords z (t / 2))` and verify all axioms
  let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t z ↦ v (ofCoords z (t / 2))
  refine ⟨u, hT, ?_, ⟨R_cap, fun t ht z hz ↦ ?_⟩, fun z hz ↦ ?_,
    fun η hη0 hηT ↦ ?_⟩
  · -- Continuity of `uncurry u` on `[0, T] × closure Ω`
    have hmap : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ofCoords p.2 (p.1 / 2)) :=
      continuous_ofCoords.comp (continuous_snd.prodMk (continuous_fst.div_const 2))
    exact hv_cont.comp hmap.continuousOn fun p hp ↦ by
      rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]
      exact ⟨hp.2, ⟨by linarith [hp.1.1], by dsimp [T']; linarith [hp.1.2]⟩⟩
  · -- Uniform boundedness `|u t z| ≤ R_cap`
    have hmem : ofCoords z (t / 2) ∈ closure (parabolicCylinder Ω T') := by
      rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]
      exact ⟨hz, ⟨by linarith [ht.1], by dsimp [T']; linarith [ht.2]⟩⟩
    exact hv_sup_cap_lim _ hmem
  · -- Initial condition `u 0 z = u₀ z`
    dsimp only [u]; rw [zero_div]; exact hv_init_lim z hz
  · -- Positive-time slice extension on `[η, T]`
    set η' : ℝ := η / 2
    have hη'0 : 0 < η' := half_pos hη0
    have hη'T' : η' ≤ T' := by dsimp [η', T']; linarith
    set r₂ : ℝ := min (η' / 2) 1
    set r₁ : ℝ := r₂ / 2
    have hr₂_pos : 0 < r₂ := lt_min (half_pos hη'0) zero_lt_one
    have hr₁_pos : 0 < r₁ := half_pos hr₂_pos
    have hr₁_lt : r₁ < r₂ := half_lt_self hr₂_pos
    have hr₂_lt_η' : r₂ < η' := (min_le_left _ _).trans_lt (half_lt_self hη'0)
    have hr₂_lt_T' : r₂ < T' := lt_of_lt_of_le hr₂_lt_η' hη'T'
    have hr_diff_le1 : r₂ - r₁ ≤ 1 := by
      have hr₂_le1 : r₂ ≤ 1 := min_le_right _ _
      dsimp [r₁]; linarith
    set χ : ℝ → ℝ := timeCutoff r₁ r₂
    obtain ⟨hd1, _, hlip1, hlip2⟩ := hcut_bds hr₁_lt
    -- Show forcing `f_η := χ * G(·, v) + χ' * v` lies in `C^{δ', δ'/2}` on `[0, T']`
    have hv_sh_r1 : MemParabolicHolder δ' Ω (T' - r₁) (fun p ↦ v (timeShift r₁ p)) :=
      hv_shift_holder r₁ ⟨hr₁_pos, hr₁_lt.trans hr₂_lt_T'⟩
    have hGv_sh :=
      (memParabolicHolder_comp_nonlin hδ'0 hδ'α hα.2 hMG hLG hG_bd hG_lip hv_sh_r1).1
    have hGv_sh_eq : (fun p ↦ G (timeShift r₁ p).space (v (timeShift r₁ p))) =
        fun p ↦ G p.space (v (timeShift r₁ p)) := funext fun p ↦ by rw [space_timeShift]
    have hGv_cont :
        ContinuousOn (fun p ↦ G p.space (v p)) (closure (parabolicCylinder Ω T')) := by
      rw [Metric.continuousOn_iff]
      intro p hp ε hε
      have hLG1 : 0 < LG + 1 := by linarith
      obtain ⟨δ_v, hδv_pos, hδv⟩ :=
        Metric.continuousOn_iff.mp hv_cont p hp (ε / (2 * (LG + 1))) (by positivity)
      set η_x : ℝ := (ε / (2 * (LG + 1))) ^ (1 / α)
      refine ⟨min δ_v η_x, lt_min hδv_pos (Real.rpow_pos_of_pos (by positivity) _),
        fun q hq hdist ↦ ?_⟩
      have hsp_le : ‖q.space - p.space‖ ≤ dist q p := by
        rw [← dist_eq_norm]
        have h1 := ParabolicSpaceTime.edist_space_le q p
        rwa [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h1
      have hsp_rpow : ‖q.space - p.space‖ ^ α < ε / (2 * (LG + 1)) := by
        calc ‖q.space - p.space‖ ^ α
            < η_x ^ α := Real.rpow_lt_rpow (norm_nonneg _)
                (hsp_le.trans_lt (hdist.trans_le (min_le_right _ _))) hα.1
          _ = ε / (2 * (LG + 1)) := by
              dsimp [η_x]
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.1.ne', Real.rpow_one]
      have hv_lt : |v q - v p| < ε / (2 * (LG + 1)) := by
        simpa [Real.dist_eq] using hδv q hq (hdist.trans_le (min_le_left _ _))
      rw [Real.dist_eq]
      calc |G q.space (v q) - G p.space (v p)|
          ≤ LG * (‖q.space - p.space‖ ^ α + |v q - v p|) := hG_lip _ _ _ _
        _ ≤ (LG + 1) * (‖q.space - p.space‖ ^ α + |v q - v p|) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ < (LG + 1) * (ε / (2 * (LG + 1)) + ε / (2 * (LG + 1))) :=
            mul_lt_mul_of_pos_left (add_lt_add hsp_rpow hv_lt) hLG1
        _ = ε := by field_simp [hLG1.ne']; ring
    have hχG := (parabolicHolderNorm_timeCutoff_mul_shift_le hδ'0 hδ'1 hr₁_pos hr₁_lt
      hr₂_lt_T' hL₁ hlip1 hMG hGv_cont (fun p _ ↦ hG_bd _ _) (by rwa [hGv_sh_eq])).1
    have hχ'v := (parabolicHolderNorm_deriv_timeCutoff_mul_le hδ'0 hδ'1 hr₁_pos hr₁_lt
      hr₂_lt_T' hr_diff_le1 hL₁ hL₂ hd1 hlip2 hR₀_pos.le hv_cont hv_sup_R₀_lim hv_sh_r1).1
    let f_η : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p ↦ χ p.time * G p.space (v p) + deriv χ p.time * v p
    have hf_η : MemParabolicHolder δ' Ω T' f_η := (memParabolicHolder_add hχG hχ'v).1
    -- Solve zero-initial-data linear problem once for `W_η`
    have hzero_bc : ∀ x ∈ frontier Ω,
        ⟪gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x,
          (definingDomainBundle Ω).outwardNormal x⟫_ℝ = 0 := fun x _ ↦ by
      have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 := by
        ext i
        rw [PiLp.zero_apply, gradient_apply_eq_fderiv, (hasFDerivAt_const (0 : ℝ) x).fderiv,
          zero_apply]
      rw [hg0, inner_zero_left]
    have hzero_glob : ∀ x : EuclideanSpace ℝ (Fin d),
        |(0 : ℝ)| ≤ 0 ∧
        ‖gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x‖ ≤ 0 ∧
        |Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x| ≤ 0 := fun x ↦ by
      have hl0 : Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 := by
        have heq : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) =
            (0 : ℝ) • fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) := by ext; simp
        rw [heq, InnerProductSpace.laplacian_smul (0 : ℝ) contDiff_const.contDiffAt, zero_smul]
      simp [hl0]
    obtain ⟨W_η, hW_c21, hW_tdiff, hW_pde, hW_bc, hW_init, _, hW_sl_fn⟩ :=
      hlin f_η (fun _ ↦ 0) hf_η (memSpatialC2Holder_zero_bs hδ'0 hδ'1) hzero_bc
    set M_W : ℝ := 0 + C_par * (spatialC2HolderNorm δ' Ω (fun _ ↦ 0) +
      parabolicHolderNorm δ' Ω T' f_η)
    have hW_sl : ∀ s ∈ Icc (0 : ℝ) T', ∀ x : EuclideanSpace ℝ (Fin d),
        |W_η (ofCoords x s)| ≤ M_W ∧
        ‖gradient (fun y ↦ W_η (ofCoords y s)) x‖ ≤ M_W ∧
        |Δ (fun y ↦ W_η (ofCoords y s)) x| ≤ M_W := hW_sl_fn 0 hzero_glob
    -- Identify `W_η p = χ p.time * v p` on `closure Q_{T'}` via local-tail comparison
    have hW_eq_χv : ∀ p ∈ closure (parabolicCylinder Ω T'), W_η p = χ p.time * v p :=
      fun p hp ↦ linear_cutoff_eq_mul_limit hd_pos hΩ hα hT' hMb_op hLG hR₀_pos hr₁_pos
        hr₁_lt (by linarith : 0 < L₁) hd1 hb_op_bd hG_lip hv_c21 hv_tdiff hv_pde
        hv_bc hv_sl hv_cont_uc hv_sup_R₀ hv_sup_R₀_lim hv_conv_loc hW_c21 hW_tdiff
        (fun x hx s hs ↦ by simpa [f_η, χ] using hW_pde x hx s hs) hW_bc hW_init hW_sl p hp
    -- Assemble slice witnesses `dt_u`, `U`, `Mη` on `[η, T]`
    let U : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ W_η (ofCoords x (t / 2))
    let dt_u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t x ↦ (1 / 2 : ℝ) * parabolicTimeDeriv W_η (ofCoords x (t / 2))
    set Mη : ℝ := max M_W ((1 / 2 : ℝ) * M_W + Mb * M_W + MF * (1 + R₀))
    have hU_eq : ∀ t ∈ Icc η T, ∀ z ∈ closure Ω, U t z = u t z := fun t ht z hz ↦ by
      have hmem : ofCoords z (t / 2) ∈ closure (parabolicCylinder Ω T') := by
        rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]
        exact ⟨hz, ⟨by linarith [ht.1, hη0], by dsimp [T']; linarith [ht.2]⟩⟩
      have hχ1 : χ (t / 2) = 1 :=
        timeCutoff_of_ge hr₁_lt (by have : η' ≤ t / 2 := by dsimp [η']; linarith [ht.1]
                                    linarith [hr₂_lt_η'])
      dsimp only [U, u]
      rw [hW_eq_χv _ hmem, time_ofCoords, hχ1, one_mul]
    have hpde_slice : ∀ t ∈ Icc η T, ∀ z ∈ closure Ω,
        dt_u t z = (1 / 2 : ℝ) * Δ (U t) z + ⟪b z, gradient (U t) z⟫_ℝ + F z (u t z) := by
      intro t ht z hz
      have ht_half : t / 2 ∈ Icc (0 : ℝ) T' :=
        ⟨by linarith [ht.1, hη0], by dsimp [T']; linarith [ht.2]⟩
      have hW_p := hW_pde z hz (t / 2) ht_half
      simp only [parabolicNeumannOp_apply, parabolicSpatialGrad_apply, space_ofCoords,
        time_ofCoords, zero_mul, add_zero, f_η, b_op, real_inner_smul_left] at hW_p
      have ht_gt_r2 : r₂ < t / 2 := lt_of_lt_of_le hr₂_lt_η' (by dsimp [η']; linarith [ht.1])
      have hχ1 : χ (t / 2) = 1 := timeCutoff_of_ge hr₁_lt ht_gt_r2.le
      have hderivχ0 : deriv χ (t / 2) = 0 := by
        have hev : χ =ᶠ[𝓝 (t / 2)] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds ht_gt_r2] with s hs
          exact timeCutoff_of_ge hr₁_lt hs.le
        rw [hev.deriv_eq, deriv_const]
      have hmem : ofCoords z (t / 2) ∈ closure (parabolicCylinder Ω T') := by
        rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]
        exact ⟨hz, ht_half⟩
      have hv_bd : |v (ofCoords z (t / 2))| ≤ R₀ := hv_sup_R₀_lim _ hmem
      have hcl_eq : max (-R₀) (min R₀ (v (ofCoords z (t / 2)))) = v (ofCoords z (t / 2)) := by
        have hbd := abs_le.mp hv_bd
        rw [min_eq_right hbd.2, max_eq_right hbd.1]
      rw [hχ1, hderivχ0, one_mul, zero_mul, add_zero, hG_eq z hz, hcl_eq] at hW_p
      dsimp only [dt_u, U, u]
      linarith
    have hmap_slice :
        Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ofCoords p.2 (p.1 / 2)) :=
      continuous_ofCoords.comp (continuous_snd.prodMk (continuous_fst.div_const 2))
    have hmaps_slice : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ofCoords p.2 (p.1 / 2))
        (Icc η T ×ˢ closure Ω) (closure (parabolicCylinder Ω T')) := fun p hp ↦ by
      rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]
      exact ⟨hp.2, ⟨by linarith [hp.1.1, hη0], by dsimp [T']; linarith [hp.1.2]⟩⟩
    refine ⟨dt_u, U, Mη, hU_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpde_slice, ?_⟩
    · -- `ContDiff ℝ 2 (U t)`
      intro t ht
      exact (memParabolicC21Holder_iff.mp hW_c21).2.2.2.1 (t / 2)
        ⟨by linarith [ht.1, hη0], by dsimp [T']; linarith [ht.2]⟩
    · -- Global `ℝ^d` spatial `C^2_b` bounds for `U t`
      intro t ht x
      have h1 := hW_sl (t / 2) ⟨by linarith [ht.1, hη0], by dsimp [T']; linarith [ht.2]⟩ x
      exact ⟨h1.1.trans (le_max_left _ _), h1.2.1.trans (le_max_left _ _),
        h1.2.2.trans (le_max_left _ _)⟩
    · -- `ContinuousOn (Function.uncurry dt_u) (Icc η T ×ˢ closure Ω)`
      have hcont_dt := (memParabolicC21Holder_iff.mp hW_c21).2.2.2.2.2.2.2.2.1
      exact continuousOn_const.mul (hcont_dt.comp hmap_slice.continuousOn hmaps_slice)
    · -- `ContinuousOn (fun p ↦ gradient (U p.1) p.2) (Icc η T ×ˢ closure Ω)`
      have hcont_g : ∀ i : Fin d, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          gradient (U p.1) p.2 i) (Icc η T ×ˢ closure Ω) := fun i ↦ by
        have hi := ((memParabolicC21Holder_iff.mp hW_c21).2.2.2.2.2.2.1 i).comp
          hmap_slice.continuousOn hmaps_slice
        refine hi.congr fun p _ ↦ ?_
        simp only [Function.comp_apply, parabolicSpatialGrad_apply, space_ofCoords,
          time_ofCoords, U]
      exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr hcont_g)
    · -- `ContinuousOn (fun p ↦ Δ (U p.1) p.2) (Icc η T ×ˢ closure Ω)`
      have hcont_sum : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin d, parabolicSpatialSecondPartial i i W_η (ofCoords p.2 (p.1 / 2)))
          (Icc η T ×ˢ closure Ω) := by
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (((memParabolicC21Holder_iff.mp hW_c21).2.2.2.2.2.2.2.1 a a).comp
            hmap_slice.continuousOn hmaps_slice).add ih
      refine hcont_sum.congr fun p hp ↦ ?_
      have hcd := (memParabolicC21Holder_iff.mp hW_c21).2.2.2.1 (p.1 / 2)
        ⟨by linarith [hp.1.1, hη0], by dsimp [T']; linarith [hp.1.2]⟩
      exact laplacian_eq_sum_parabolicSpatialSecondPartial hcd p.2
    · -- Uniform bound `|dt_u t z| ≤ Mη` on `[η, T] × closure Ω`
      intro t ht z hz
      rw [hpde_slice t ht z hz]
      have ht_half : t / 2 ∈ Icc (0 : ℝ) T' :=
        ⟨by linarith [ht.1, hη0], by dsimp [T']; linarith [ht.2]⟩
      have hsl := hW_sl (t / 2) ht_half z
      have hmem : ofCoords z (t / 2) ∈ closure (parabolicCylinder Ω T') := by
        rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]
        exact ⟨hz, ht_half⟩
      have h1 : |(1 / 2 : ℝ) * Δ (U t) z| ≤ (1 / 2 : ℝ) * M_W := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left hsl.2.2 (by norm_num)
      have h2 : |⟪b z, gradient (U t) z⟫_ℝ| ≤ Mb * M_W :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (hb_bd z hz) hsl.2.1 (norm_nonneg _) hMb)
      have h3 : |F z (u t z)| ≤ MF * (1 + R₀) :=
        (hF_lin_bd z hz (u t z)).trans
          (mul_le_mul_of_nonneg_left (by linarith [hv_sup_R₀_lim _ hmem]) hMF)
      have htri : |(1 / 2 : ℝ) * Δ (U t) z + ⟪b z, gradient (U t) z⟫_ℝ + F z (u t z)| ≤
          |(1 / 2 : ℝ) * Δ (U t) z| + |⟪b z, gradient (U t) z⟫_ℝ| + |F z (u t z)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      exact (htri.trans (by linarith only [h1, h2, h3])).trans (le_max_right _ _)
    · -- Time derivative `HasDerivWithinAt (fun τ ↦ u τ z) (dt_u t z) (Icc η T) t`
      intro z hz t ht
      have ht_half : t / 2 ∈ Icc (0 : ℝ) T' :=
        ⟨by linarith [ht.1, hη0], by dsimp [T']; linarith [ht.2]⟩
      have hdW := hW_tdiff z hz (t / 2) ht_half
      have hhalf : HasDerivAt (fun τ : ℝ ↦ τ / 2) (1 / 2 : ℝ) t := by
        simpa using (hasDerivAt_id t).div_const (2 : ℝ)
      have hcomp := hdW.hasDerivAt.comp t hhalf
      have hval : deriv (fun s ↦ W_η (ofCoords z s)) (t / 2) * (1 / 2 : ℝ) = dt_u t z := by
        dsimp only [dt_u]; simp [parabolicTimeDeriv_apply, mul_comm]
      rw [hval] at hcomp
      exact hcomp.hasDerivWithinAt.congr (fun τ hτ ↦ (hU_eq τ hτ z hz).symm)
        (hU_eq t ht z hz).symm
    · -- Homogeneous Neumann boundary condition `⟪∇(U t) q, inwardUnitNormal Ω q⟫ = 0`
      intro t ht q hq
      have hbc := hW_bc q hq (t / 2)
        ⟨by linarith [ht.1, hη0], by dsimp [T']; linarith [ht.2]⟩
      rw [definingDomainBundle_outwardNormal, inner_neg_right, neg_eq_zero] at hbc
      exact hbc

end MainBootstrapTheorem

end PaperLib.PDE

end
