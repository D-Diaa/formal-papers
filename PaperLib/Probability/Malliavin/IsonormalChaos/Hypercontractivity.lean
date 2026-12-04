module

public import PaperLib.Probability.Malliavin.IsonormalChaos.WienerChaos
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import PaperLib.Probability.LogSobolev.Hypercontractivity
import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Mehler
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Inhomogeneous Wiener–Itô Chaos and Nelson–Bonami Hypercontractivity

This module develops the inhomogeneous Wiener–Itô chaos $\mathcal{C}^q = \bigoplus_{k=0}^q
\mathcal{H}_k$, process-indexed chaos $\mathcal{C}^q(W; P)$, ambient Gaussian chaos
$\mathcal{C}^q(P)$, and Nelson–Bonami chaos hypercontractivity:

1. **Product Gaussian chaos on $(\mathbb{R}^\iota, \gamma^\iota)$**:
   `ProbabilityTheory.inhomogWienerChaosSubmodule`, `MvPolynomial` embedding into
   `inhomogWienerChaosSubmodule`, homogeneous chaos hypercontractivity via Mehler's eigenfunction
   identity and `ProbabilityTheory.hypercontractivity_stdGaussian_mvPolynomial`, and inhomogeneous
   chaos / multivariate polynomial hypercontractivity
   $\lVert Z \rVert_{L^p(\gamma^\iota)} \le (q + 1)(p - 1)^{q/2}
   \lVert Z \rVert_{L^2(\gamma^\iota)}$.
2. **General probability spaces and Gaussian processes**:
   Affine pushforward from $\gamma^m$ via covariance square root (`CFC.sqrt`) for arbitrary
   `HasGaussianLaw` tuples, `ProbabilityTheory.InProcessWienerChaos` ($\mathcal{C}^q(W; P)$),
   `ProbabilityTheory.InWienerChaos` ($\mathcal{C}^q(P)$), vector-space, degree-monotonicity, and
   $L^2(P)$-limit closure API, all-$L^p$ integrability, and Friz–Victoir Lemma 15.21 two-sided
   hypercontractivity bounds.
3. **Witnesses and sharpness**:
   `[Nontrivial]` separation witnesses for degree $2$ vs $1$, $L^2(\gamma) \setminus \bigcup_q
   \mathcal{C}^q(\gamma)$ via $\exp(x^2 / 6)$, and dimension/order unboundedness of
   $\lVert \prod_{i=1}^q x_i \rVert_{L^4(\gamma^q)} = 3^{q/4}$.

## Main declarations

* `inhomogWienerChaosSubmodule`, `inhomogWienerChaosSubmodule_def`,
  `wienerChaosSubmodule_le_inhomogWienerChaosSubmodule`, `inhomogWienerChaosSubmodule_mono`,
  `eval_mvPolynomial_memLp_pi_gaussianReal`,
  `toLp_eval_mvPolynomial_mem_inhomogWienerChaosSubmodule`,
  `rpow_integral_abs_rpow_le_of_mem_wienerChaosSubmodule`,
  `rpow_integral_abs_rpow_le_of_mem_inhomogWienerChaosSubmodule`,
  `rpow_integral_abs_eval_mvPolynomial_rpow_le_pi_gaussianReal`.
* `rpow_integral_abs_eval_rpow_le_of_hasGaussianLaw`, `InProcessWienerChaos`,
  `inProcessWienerChaos_def`, `inProcessWienerChaos_iff`, `InWienerChaos`, `inWienerChaos_def`,
  `inWienerChaos_iff`, `InProcessWienerChaos.inWienerChaos`, `InWienerChaos.memLp`,
  `InWienerChaos.integrable_abs_rpow`, `InWienerChaos.rpow_integral_sq_le_rpow_integral_rpow`,
  `InWienerChaos.rpow_integral_rpow_le_mul_rpow_integral_sq`, `InWienerChaos.hypercontractivity`,
  `InProcessWienerChaos.memLp`, `InProcessWienerChaos.integrable_abs_rpow`,
  `InProcessWienerChaos.hypercontractivity`.
* `InProcessWienerChaos.const`, `InProcessWienerChaos.zero`, `InProcessWienerChaos.eval`,
  `InProcessWienerChaos.mul_eval`, `InProcessWienerChaos.sq_eval`,
  `InProcessWienerChaos.mono`, `InProcessWienerChaos.congr_ae`, `InProcessWienerChaos.add`,
  `InProcessWienerChaos.sub`, `InProcessWienerChaos.neg`, `InProcessWienerChaos.const_mul`,
  `InProcessWienerChaos.sum`, `InProcessWienerChaos.of_tendsto_eLpNorm_two`,
  `InWienerChaos.mono`, `InWienerChaos.congr_ae`, `InWienerChaos.of_tendsto_eLpNorm_two`.
* `exists_inProcessWienerChaos_degree_two_not_one`, `exists_memLp_two_not_inWienerChaos`,
  `norm_l4_prod_coord_pi_gaussianReal`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory MvPolynomial
open scoped ENNReal MatrixOrder NNReal Topology

namespace ProbabilityTheory

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### 1. Inhomogeneous Wiener–Itô Chaos and Hypercontractivity on `(ι → ℝ, γ^ι)` -/

section ProductGaussianChaos

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- The `q`-th **inhomogeneous Wiener–Itô chaos subspace** `⨆ k ∈ range (q + 1), H_k` on
`(ι → ℝ, γ^ι)`. -/
def inhomogWienerChaosSubmodule (q : ℕ) : Submodule ℝ (Lp ℝ 2 γ[ι]) :=
  ⨆ k ∈ Finset.range (q + 1), wienerChaosSubmodule ι k

/-- Definitional expansion of `inhomogWienerChaosSubmodule ι q`. -/
lemma inhomogWienerChaosSubmodule_def (q : ℕ) :
    inhomogWienerChaosSubmodule ι q = ⨆ k ∈ Finset.range (q + 1), wienerChaosSubmodule ι k := rfl

/-- Each homogeneous chaos `wienerChaosSubmodule ι k` with `k ≤ q` lies inside
`inhomogWienerChaosSubmodule ι q`. -/
theorem wienerChaosSubmodule_le_inhomogWienerChaosSubmodule {k q : ℕ} (hkq : k ≤ q) :
    wienerChaosSubmodule ι k ≤ inhomogWienerChaosSubmodule ι q :=
  le_iSup₂ (f := fun j _ ↦ wienerChaosSubmodule ι j) k (Finset.mem_range.mpr (by omega))

/-- Degree monotonicity of `inhomogWienerChaosSubmodule`. -/
theorem inhomogWienerChaosSubmodule_mono {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    inhomogWienerChaosSubmodule ι q₁ ≤ inhomogWienerChaosSubmodule ι q₂ :=
  iSup₂_le fun _ hk ↦ wienerChaosSubmodule_le_inhomogWienerChaosSubmodule
    (by have := Finset.mem_range.mp hk; omega)

private lemma memLp_eval_pow_pi_gaussianReal (i : ι) (n : ℕ) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    MemLp (fun x : ι → ℝ ↦ x i ^ n) r γ[ι] := by
  rcases eq_or_ne n 0 with rfl | hn; · simpa using memLp_const (1 : ℝ)
  have h1d : MemLp (fun y : ℝ ↦ y ^ n) r (gaussianReal 0 1) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · exact memLp_zero_iff_aestronglyMeasurable.mpr (by fun_prop)
    have hdiv := (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) ((n : ℝ≥0∞) * r)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hr)).norm_rpow_div (n : ℝ≥0∞)
    have hexp : ((n : ℝ≥0∞) * r) / (n : ℝ≥0∞) = r := by
      rw [mul_comm, mul_div_assoc, ENNReal.div_self (Nat.cast_ne_zero.mpr hn)
        (ENNReal.natCast_ne_top n), mul_one]
    rw [hexp, ENNReal.toReal_natCast] at hdiv
    exact hdiv.congr_norm (by fun_prop) (Eventually.of_forall fun y ↦ by simp [Real.norm_eq_abs])
  exact h1d.comp_measurePreserving (measurePreserving_eval (fun _ ↦ gaussianReal 0 1) i)

/-- Every multivariate polynomial evaluation `x ↦ MvPolynomial.eval x P` belongs to `L^r(γ^ι)`
for every finite exponent `r ≠ ∞`. -/
theorem eval_mvPolynomial_memLp_pi_gaussianReal (P : MvPolynomial ι ℝ) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    MemLp (fun x : ι → ℝ ↦ eval x P) r γ[ι] := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [show (fun x : ι → ℝ ↦ eval x (monomial s c)) =
        fun x ↦ c * ∏ i ∈ s.support, x i ^ s i by ext x; rw [eval_monomial, Finsupp.prod]]
    rcases eq_or_ne s.support.card 0 with hcard | hcard
    · simp [Finset.card_eq_zero.mp hcard, memLp_const]
    · have hmem := MeasureTheory.MemLp.fun_prod (s := s.support)
        (f := fun i (x : ι → ℝ) ↦ x i ^ s i) (p := fun _ ↦ (s.support.card : ℝ≥0∞) * r)
        fun i _ ↦ memLp_eval_pow_pi_gaussianReal i (s i)
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hr)
      have hexp : (∑ _i ∈ s.support, ((s.support.card : ℝ≥0∞) * r)⁻¹)⁻¹ = r := by
        have hinner : (s.support.card : ℝ≥0∞) * ((s.support.card : ℝ≥0∞) * r)⁻¹ = r⁻¹ := by
          rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hcard))
            (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hcard) (ENNReal.natCast_ne_top _), one_mul]
        rw [Finset.sum_const, nsmul_eq_mul, hinner, inv_inv]
      exact (hexp ▸ hmem).const_mul c
  | add P Q hP hQ =>
    have hsum : (fun x : ι → ℝ ↦ eval x (P + Q)) = (fun x ↦ eval x P) + fun x ↦ eval x Q := by
      ext x; simp
    rw [hsum]; exact hP.add hQ

private lemma monomial_mem_span_hermite_real (m : ℕ) :
    Polynomial.X ^ m ∈ Submodule.span ℝ (TauCeti.hermiteℝ '' Set.Iic m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hdeg : (TauCeti.hermiteℝ m).degree = (m : WithBot ℕ) := TauCeti.degree_hermiteℝ m
    have hnat : (TauCeti.hermiteℝ m).natDegree = m :=
      Polynomial.natDegree_eq_of_degree_eq_some hdeg
    have hpoly : TauCeti.hermiteℝ m = (Polynomial.hermite m).map (Int.castRingHom ℝ) :=
      Polynomial.funext fun x ↦ by rw [TauCeti.eval_hermiteℝ, Polynomial.eval_map]; rfl
    have hcoeff_m : (TauCeti.hermiteℝ m).coeff m = 1 := by
      have hm : ((Polynomial.hermite m).map (Int.castRingHom ℝ)).Monic :=
        (Polynomial.hermite_monic m).map (Int.castRingHom ℝ)
      have hlead : ((Polynomial.hermite m).map (Int.castRingHom ℝ)).leadingCoeff = 1 :=
        hm.leadingCoeff
      rw [Polynomial.leadingCoeff, ← hpoly, hnat] at hlead; exact hlead
    let tail : Polynomial ℝ := Polynomial.X ^ m - TauCeti.hermiteℝ m
    rw [show Polynomial.X ^ m = TauCeti.hermiteℝ m + tail by simp [tail]]
    refine add_mem (Submodule.subset_span ⟨m, Set.mem_Iic.mpr le_rfl, rfl⟩) ?_
    have htail_deg : tail.degree < (m : WithBot ℕ) := by
      have hle : tail.degree ≤ (m : WithBot ℕ) :=
        Polynomial.degree_sub_le _ _ |>.trans (max_le (Polynomial.degree_X_pow_le m) hdeg.le)
      have hcm : tail.coeff m = 0 := by simp [tail, Polynomial.coeff_X_pow, hcoeff_m]
      rcases eq_or_ne tail 0 with h0 | hne
      · by_cases hm0 : m = 0; · subst hm0; simp [h0]
        · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe m
      · refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hnat_t : tail.natDegree = m := Polynomial.natDegree_eq_of_degree_eq_some heq
        exact (by rw [← hnat_t]
                  exact Polynomial.leadingCoeff_ne_zero.mpr hne : tail.coeff m ≠ 0) hcm
    rcases eq_or_ne tail 0 with h0 | hne; · simp [h0]
    have hlt : tail.natDegree < m := WithBot.coe_lt_coe.mp (by
      have hdeg_coe : (tail.natDegree : WithBot ℕ) < (m : WithBot ℕ) := by
        rw [← Polynomial.degree_eq_natDegree hne]; exact htail_deg
      exact hdeg_coe)
    rw [Polynomial.as_sum_range' tail m hlt]
    refine Submodule.sum_mem _ fun k hk ↦ ?_; rw [← Polynomial.smul_X_eq_monomial]
    exact Submodule.smul_mem _ _ (Submodule.span_mono
      (Set.image_mono (Set.Iic_subset_Iic.mpr (Finset.mem_range.mp hk).le))
      (ih k (Finset.mem_range.mp hk)))

private lemma hermiteℝ_eval_eq (k : ℕ) (z : ℝ) :
    Polynomial.aeval z (TauCeti.hermiteℝ k) = Polynomial.aeval z (Polynomial.hermite k) := by
  rw [← TauCeti.eval_hermiteℝ, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; simp

private lemma prod_hermiteℝ_eval_mem_wienerChaos (a : ι → ℕ) :
    (eval_mvPolynomial_memLp_pi_gaussianReal
        (∏ i : ι, Polynomial.aeval (MvPolynomial.X i) (TauCeti.hermiteℝ (a i)))
        (by simp : (2 : ℝ≥0∞) ≠ ∞)).toLp
      (fun x : ι → ℝ ↦ eval x
        (∏ i : ι, Polynomial.aeval (MvPolynomial.X i) (TauCeti.hermiteℝ (a i)))) ∈
      wienerChaosSubmodule ι (∑ i : ι, a i) := by
  let c : ℝ := ∏ i : ι, Real.sqrt ((a i).factorial : ℝ)
  have heq : (eval_mvPolynomial_memLp_pi_gaussianReal
        (∏ i : ι, Polynomial.aeval (MvPolynomial.X i) (TauCeti.hermiteℝ (a i)))
        (by simp : (2 : ℝ≥0∞) ≠ ∞)).toLp
      (fun x : ι → ℝ ↦
        eval x (∏ i : ι, Polynomial.aeval (MvPolynomial.X i) (TauCeti.hermiteℝ (a i)))) =
      c • TauCeti.gaussianHermitePiBasis ℝ ι a := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (eval_mvPolynomial_memLp_pi_gaussianReal
        (∏ i : ι, Polynomial.aeval (MvPolynomial.X i) (TauCeti.hermiteℝ (a i)))
        (by simp : (2 : ℝ≥0∞) ≠ ∞)),
      Lp.coeFn_smul c (TauCeti.gaussianHermitePiBasis ℝ ι a),
      TauCeti.coeFn_gaussianHermitePiBasis ℝ ι a] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (a i).factorial_pos)).ne'
    have hprod_eval :
        eval x (∏ i : ι, Polynomial.aeval (MvPolynomial.X i) (TauCeti.hermiteℝ (a i))) =
        ∏ i : ι, Polynomial.aeval (x i) (Polynomial.hermite (a i)) := by
      rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [← hermiteℝ_eval_eq]
      induction TauCeti.hermiteℝ (a i) using Polynomial.induction_on' with
      | add _ _ hp hq => simp [hp, hq]
      | monomial _ _ => simp
    rw [hprod_eval, Finset.prod_div_distrib]
    exact (mul_div_cancel₀ _ hc_ne).symm
  rw [heq]; exact Submodule.smul_mem _ c (gaussianHermitePiBasis_mem_wienerChaosSubmodule (by simp))

private def mvPolynomialToL2 : MvPolynomial ι ℝ →ₗ[ℝ] Lp ℝ 2 γ[ι] where
  toFun P := (eval_mvPolynomial_memLp_pi_gaussianReal P
    (by simp : (2 : ℝ≥0∞) ≠ ∞)).toLp (fun x ↦ eval x P)
  map_add' P Q := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (eval_mvPolynomial_memLp_pi_gaussianReal (P + Q)
        (by simp : (2 : ℝ≥0∞) ≠ ∞)),
      Lp.coeFn_add ((eval_mvPolynomial_memLp_pi_gaussianReal P
        (by simp : (2 : ℝ≥0∞) ≠ ∞)).toLp (fun x ↦ eval x P))
        ((eval_mvPolynomial_memLp_pi_gaussianReal Q
          (by simp : (2 : ℝ≥0∞) ≠ ∞)).toLp (fun x ↦ eval x Q)),
      MemLp.coeFn_toLp (eval_mvPolynomial_memLp_pi_gaussianReal P (by simp : (2 : ℝ≥0∞) ≠ ∞)),
      MemLp.coeFn_toLp (eval_mvPolynomial_memLp_pi_gaussianReal Q (by simp : (2 : ℝ≥0∞) ≠ ∞))]
      with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, map_add]
  map_smul' c P := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (eval_mvPolynomial_memLp_pi_gaussianReal (c • P)
        (by simp : (2 : ℝ≥0∞) ≠ ∞)),
      Lp.coeFn_smul c ((eval_mvPolynomial_memLp_pi_gaussianReal P
        (by simp : (2 : ℝ≥0∞) ≠ ∞)).toLp (fun x ↦ eval x P)),
      MemLp.coeFn_toLp (eval_mvPolynomial_memLp_pi_gaussianReal P (by simp : (2 : ℝ≥0∞) ≠ ∞))]
      with x h1 h2 h3
    simp only [RingHom.id_apply] at *
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, smul_eq_C_mul, map_mul, eval_C]

private lemma monomial_toLp_mem_inhomogWienerChaosSubmodule {q : ℕ} (s : ι →₀ ℕ) (c : ℝ)
    (hs : s.sum (fun _ e ↦ e) ≤ q) :
    mvPolynomialToL2 (monomial s c) ∈ inhomogWienerChaosSubmodule ι q := by
  classical
  have hmon : monomial s c = c • ∏ i : ι, MvPolynomial.X i ^ s i := by
    rw [monomial_eq, Algebra.smul_def, algebraMap_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun i _ ↦ by simp)]
  rw [hmon, map_smul]; refine Submodule.smul_mem _ c ?_
  have hpow (i : ι) : MvPolynomial.X i ^ s i ∈
      Submodule.span ℝ ((fun k : ℕ ↦
        Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℝ) (TauCeti.hermiteℝ k)) ''
          Set.Iic (s i)) := by
    have hmap := Submodule.mem_map_of_mem
      (f := (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℝ)).toLinearMap)
      (monomial_mem_span_hermite_real (s i))
    simpa [Submodule.map_span, Set.image_image] using hmap
  have hsub (t : Finset ι) : (∏ i ∈ t, MvPolynomial.X i ^ s i) ∈
      Submodule.span ℝ ((fun a : ι → ℕ ↦
        ∏ i ∈ t, Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℝ)
          (TauCeti.hermiteℝ (a i))) '' {a : ι → ℕ | ∀ i ∈ t, a i ≤ s i}) := by
    induction t using Finset.induction_on with
    | empty => exact Submodule.subset_span ⟨0, by simp, by simp⟩
    | @insert i t hit ih =>
      rw [Finset.prod_insert hit]
      refine Submodule.span_induction (p := fun u _ ↦ MvPolynomial.X i ^ s i * u ∈ _)
        ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact add_mem h1 h2)
        (fun r _ _ h1 ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r h1) ih
      rintro u ⟨b, hb, rfl⟩
      refine Submodule.span_induction (p := fun v _ ↦
          v * ∏ j ∈ t, Polynomial.aeval (MvPolynomial.X j) (TauCeti.hermiteℝ (b j)) ∈ _)
        ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact add_mem h1 h2)
        (fun r _ _ h1 ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h1) (hpow i)
      rintro v ⟨k, hk, rfl⟩
      refine Submodule.subset_span ⟨Function.update b i k, fun j hj ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hj with rfl | hjt
        · simpa using hk
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hjt hit)]; exact hb j hjt
      · dsimp only; rw [Finset.prod_insert hit, Function.update_self]
        congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hit)]
  have hprod := hsub Finset.univ; simp only [Finset.mem_univ, forall_true_left] at hprod
  have hmap := Submodule.mem_map_of_mem (f := mvPolynomialToL2) hprod
  rw [Submodule.map_span] at hmap
  refine Submodule.span_le.mpr ?_ hmap
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  have hsum_le : ∑ i : ι, a i ≤ q := (Finset.sum_le_sum fun i _ ↦ ha i).trans
    ((Finsupp.sum_fintype _ _ (fun _ ↦ rfl)).symm.le.trans hs)
  exact wienerChaosSubmodule_le_inhomogWienerChaosSubmodule hsum_le
    (prod_hermiteℝ_eval_mem_wienerChaos a)

/-- Every multivariate polynomial `P : MvPolynomial ι ℝ` of `P.totalDegree ≤ q` embeds into the
`q`-th inhomogeneous Wiener chaos subspace `inhomogWienerChaosSubmodule ι q`. -/
theorem toLp_eval_mvPolynomial_mem_inhomogWienerChaosSubmodule {q : ℕ} (P : MvPolynomial ι ℝ)
    (hP : P.totalDegree ≤ q) :
    (eval_mvPolynomial_memLp_pi_gaussianReal P (by simp : (2 : ℝ≥0∞) ≠ ∞)).toLp
        (fun x : ι → ℝ ↦ eval x P) ∈ inhomogWienerChaosSubmodule ι q := by
  change mvPolynomialToL2 P ∈ inhomogWienerChaosSubmodule ι q
  rw [P.as_sum, map_sum]
  exact Submodule.sum_mem _ fun s hs ↦
    monomial_toLp_mem_inhomogWienerChaosSubmodule s (P.coeff s) ((le_totalDegree hs).trans hP)

private lemma mehler_aeval_hermite (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    TauCeti.Probability.mehler t (fun y ↦ Polynomial.aeval y (Polynomial.hermite n)) x =
      Real.exp (-(n : ℝ) * t) * Polynomial.aeval x (Polynomial.hermite n) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · rw [show (fun y : ℝ ↦ Polynomial.aeval y (Polynomial.hermite 1)) = id from
          funext fun y ↦ by simp, TauCeti.Probability.mehler_id]
      simp
    · set a : ℝ := Real.exp (-t); set b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
      have ht1 : 0 ≤ 1 - Real.exp (-2 * t) := by
        linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]
      have hab : a ^ 2 + b ^ 2 = 1 := by
        have ha2 : a ^ 2 = Real.exp (-2 * t) := by
          dsimp only [a]; rw [sq, ← Real.exp_add]; congr 1; ring
        linarith [Real.sq_sqrt ht1]
      let P_aff (m : ℕ) : Polynomial ℝ :=
        (TauCeti.hermiteℝ m).comp (Polynomial.C (a * x) + Polynomial.C b * Polynomial.X)
      have hq_int (m : ℕ) : Integrable
          (fun y ↦ Polynomial.aeval (a * x + b * y) (Polynomial.hermite m)) (gaussianReal 0 1) :=
        (TauCeti.integrable_eval_of_forall_integrable_pow
          (fun j ↦ TauCeti.integrable_pow_gaussianReal 0 1 j) (P_aff m)).congr
          (Eventually.of_forall fun y ↦ by simp [P_aff, TauCeti.eval_hermiteℝ])
      let q : ℝ → ℝ := fun y ↦ Polynomial.aeval (a * x + b * y) (Polynomial.hermite (k + 1))
      have hyq_int : Integrable (fun y ↦ y * q y) (gaussianReal 0 1) :=
        (TauCeti.integrable_eval_of_forall_integrable_pow
          (fun j ↦ TauCeti.integrable_pow_gaussianReal 0 1 j)
          (Polynomial.X * P_aff (k + 1))).congr
          (Eventually.of_forall fun y ↦ by simp [P_aff, q, TauCeti.eval_hermiteℝ])
      have hq_deriv (y : ℝ) : HasDerivAt q (((k + 1 : ℕ) : ℝ) * b *
          Polynomial.aeval (a * x + b * y) (Polynomial.hermite k)) y := by
        have haff : HasDerivAt (fun y : ℝ ↦ a * x + b * y) b y := by
          simpa using ((hasDerivAt_id y).const_mul b).const_add (a * x)
        refine (((Polynomial.hermite (k + 1)).hasDerivAt_aeval
          (a * x + b * y)).comp y haff).congr_deriv ?_
        rw [Polynomial.derivative_hermite_succ]
        simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, map_add, map_mul, map_natCast, map_one]
        ring
      have hderiv_eq : deriv q = fun y ↦
          ((k + 1 : ℕ) : ℝ) * b * Polynomial.aeval (a * x + b * y) (Polynomial.hermite k) :=
        funext fun y ↦ (hq_deriv y).deriv
      have hibp : ∫ y, y * q y ∂(gaussianReal 0 1) = ((k + 1 : ℕ) : ℝ) * b *
          TauCeti.Probability.mehler t (fun z ↦ Polynomial.aeval z (Polynomial.hermite k)) x := by
        rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal q
          (fun y ↦ (hq_deriv y).differentiableAt) hyq_int
          (by rw [hderiv_eq]; exact (hq_int k).const_mul _),
          hderiv_eq, integral_const_mul, TauCeti.Probability.mehler_def]
      have hrec_fn : (fun y ↦ Polynomial.aeval (a * x + b * y) (Polynomial.hermite (k + 2))) =
          fun y ↦ (a * x) * q y + b * (y * q y) -
            ((k + 1 : ℕ) : ℝ) * Polynomial.aeval (a * x + b * y) (Polynomial.hermite k) :=
        funext fun y ↦ by
          rw [Polynomial.hermite_add_two]
          simp only [q, map_sub, map_mul, Polynomial.aeval_X, map_nsmul, Nat.cast_add,
            Nat.cast_one]; ring
      have h12 : Integrable (fun y ↦ (a * x) * q y + b * (y * q y)) (gaussianReal 0 1) :=
        ((hq_int (k + 1)).const_mul (a * x)).add (hyq_int.const_mul b)
      rw [TauCeti.Probability.mehler_def, hrec_fn, integral_sub h12 ((hq_int k).const_mul _),
        integral_add ((hq_int (k + 1)).const_mul (a * x)) (hyq_int.const_mul b),
        integral_const_mul, integral_const_mul, integral_const_mul, hibp,
        show ∫ y, q y ∂(gaussianReal 0 1) = TauCeti.Probability.mehler t
          (fun z ↦ Polynomial.aeval z (Polynomial.hermite (k + 1))) x by
          dsimp only [q, a, b]; rw [TauCeti.Probability.mehler_def],
        show ∫ y, Polynomial.aeval (a * x + b * y) (Polynomial.hermite k) ∂(gaussianReal 0 1) =
          TauCeti.Probability.mehler t (fun z ↦ Polynomial.aeval z (Polynomial.hermite k)) x by
          dsimp only [a, b]; rw [TauCeti.Probability.mehler_def],
        ih (k + 1) (by omega) x, ih k (by omega) x]
      have hexp1 : Real.exp (-((k + 2 : ℕ) : ℝ) * t) =
          a * Real.exp (-((k + 1 : ℕ) : ℝ) * t) := by
        dsimp only [a]; rw [← Real.exp_add]; congr 1; push_cast; ring
      have hexp2 : Real.exp (-((k + 2 : ℕ) : ℝ) * t) = a ^ 2 * Real.exp (-(k : ℝ) * t) := by
        dsimp only [a]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      have hx_rec : Polynomial.aeval x (Polynomial.hermite (k + 2)) =
          x * Polynomial.aeval x (Polynomial.hermite (k + 1)) -
            ((k + 1 : ℕ) : ℝ) * Polynomial.aeval x (Polynomial.hermite k) := by
        rw [Polynomial.hermite_add_two]
        simp only [map_sub, map_mul, Polynomial.aeval_X, map_nsmul, Nat.cast_add, Nat.cast_one]
        ring
      rw [hx_rec]
      linear_combination (x * Polynomial.aeval x (Polynomial.hermite (k + 1))) * hexp1.symm +
        ((k + 1 : ℕ) : ℝ) * Polynomial.aeval x (Polynomial.hermite k) *
          Real.exp (-(k : ℝ) * t) * hab +
        ((k + 1 : ℕ) : ℝ) * Polynomial.aeval x (Polynomial.hermite k) * hexp2

private lemma stdGaussianMehler_eval_prod_hermite {k : ℕ} {a : ι → ℕ} (ha : ∑ i, a i = k)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ ι) :
    stdGaussianMehler t (fun z : EuclideanSpace ℝ ι ↦
        ∏ i : ι, Polynomial.aeval (z.ofLp i) (Polynomial.hermite (a i)) /
          Real.sqrt ((a i).factorial : ℝ)) x =
      Real.exp (-(k : ℝ) * t) *
        (∏ i : ι, Polynomial.aeval (x.ofLp i) (Polynomial.hermite (a i)) /
          Real.sqrt ((a i).factorial : ℝ)) := by
  classical
  rw [stdGaussianMehler_def]
  have hmap : stdGaussian (EuclideanSpace ℝ ι) =
      γ[ι].map (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := map_pi_eq_stdGaussian.symm
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
  have hcont_prod : Continuous (fun z : EuclideanSpace ℝ ι ↦
      ∏ i : ι, Polynomial.aeval (z.ofLp i) (Polynomial.hermite (a i)) /
        Real.sqrt ((a i).factorial : ℝ)) := by
    have hprod : Continuous (∏ i : ι, fun z : EuclideanSpace ℝ ι ↦
        Polynomial.aeval (z.ofLp i) (Polynomial.hermite (a i)) /
          Real.sqrt ((a i).factorial : ℝ)) :=
      Finset.prod_induction _ Continuous (fun _ _ hf hg ↦ hf.mul hg) continuous_const
        fun i _ ↦ Continuous.div_const (by
          simp_rw [← TauCeti.eval_hermiteℝ]
          exact (TauCeti.hermiteℝ (a i)).continuous.comp (PiLp.continuous_apply 2 _ i)) _
    exact hprod.congr fun z ↦ Finset.prod_apply z Finset.univ _
  have hmeas_arg : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ ι ↦
        ∏ i : ι,
          Polynomial.aeval
              ((Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y).ofLp i)
              (Polynomial.hermite (a i)) / Real.sqrt ((a i).factorial : ℝ))
      (γ[ι].map (WithLp.toLp 2)) :=
    (hcont_prod.comp (by fun_prop : Continuous fun y : EuclideanSpace ℝ ι ↦
      Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)).aestronglyMeasurable
  rw [hmap, integral_map hmeas_toLp.aemeasurable hmeas_arg]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [integral_fintype_prod_eq_prod (f := fun i (yi : ℝ) ↦
    Polynomial.aeval (Real.exp (-t) * x.ofLp i + Real.sqrt (1 - Real.exp (-2 * t)) * yi)
      (Polynomial.hermite (a i)) / Real.sqrt ((a i).factorial : ℝ))]
  have hfac (i : ι) :
      ∫ yi : ℝ,
        Polynomial.aeval (Real.exp (-t) * x.ofLp i + Real.sqrt (1 - Real.exp (-2 * t)) * yi)
          (Polynomial.hermite (a i)) / Real.sqrt ((a i).factorial : ℝ) ∂(gaussianReal 0 1) =
      Real.exp (-(a i : ℝ) * t) *
        (Polynomial.aeval (x.ofLp i) (Polynomial.hermite (a i)) /
          Real.sqrt ((a i).factorial : ℝ)) := by
    simp_rw [div_eq_mul_inv]; rw [integral_mul_const]
    have hm := mehler_aeval_hermite (a i) ht (x.ofLp i)
    rw [TauCeti.Probability.mehler_def] at hm; rw [hm, mul_assoc]
  simp_rw [hfac, Finset.prod_mul_distrib]
  congr 1; rw [← Real.exp_sum, ← Finset.sum_mul, Finset.sum_neg_distrib, ← Nat.cast_sum, ha]

private def multiIndexPoly (a : ι → ℕ) : MvPolynomial ι ℝ :=
  ∏ i : ι, Polynomial.aeval (MvPolynomial.X i) (TauCeti.hermiteℝ (a i)) *
    C (Real.sqrt ((a i).factorial : ℝ))⁻¹

private lemma eval_multiIndexPoly (a : ι → ℕ) (z : ι → ℝ) :
    eval z (multiIndexPoly a) =
      ∏ i : ι, Polynomial.aeval (z i) (Polynomial.hermite (a i)) /
        Real.sqrt ((a i).factorial : ℝ) := by
  dsimp [multiIndexPoly]; rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_mul, eval_C, div_eq_mul_inv]; congr 1; rw [← hermiteℝ_eval_eq]
  induction TauCeti.hermiteℝ (a i) using Polynomial.induction_on' with
  | add _ _ hp hq => simp [hp, hq]
  | monomial _ _ => simp

private lemma mem_wienerChaosSubmodule_exists_mvPolynomial {k : ℕ} {Z : Lp ℝ 2 γ[ι]}
    (hZ : Z ∈ wienerChaosSubmodule ι k) :
    ∃ P : MvPolynomial ι ℝ,
      (∀ (t : ℝ), 0 ≤ t → ∀ x : EuclideanSpace ℝ ι,
        stdGaussianMehler t (fun z : EuclideanSpace ℝ ι ↦ eval z.ofLp P) x =
          Real.exp (-(k : ℝ) * t) * eval x.ofLp P) ∧
      (⇑Z =ᵐ[γ[ι]] fun z : ι → ℝ ↦ eval z P) := by
  classical
  have hrepr : Z = ∑ a ∈ multiIndexFiber ι k,
      inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι a) Z •
        TauCeti.gaussianHermitePiBasis ℝ ι a := by
    have h := wienerChaosProj_apply_eq_sum (ι := ι) k Z
    rwa [wienerChaosProj_eq_self_of_mem hZ] at h
  let P : MvPolynomial ι ℝ := ∑ a ∈ multiIndexFiber ι k,
    C (inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι a) Z) * multiIndexPoly a
  refine ⟨P, fun t ht x ↦ ?_, ?_⟩
  · have hP_eval (z : EuclideanSpace ℝ ι) :
        eval z.ofLp P = ∑ a ∈ multiIndexFiber ι k,
          inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι a) Z * eval z.ofLp (multiIndexPoly a) := by
      dsimp [P]; rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [map_mul, eval_C]
    simp_rw [hP_eval]
    have hadd_int : ∀ a ∈ multiIndexFiber ι k,
        Integrable (fun y : EuclideanSpace ℝ ι ↦
          inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι a) Z *
            eval (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y).ofLp
              (multiIndexPoly a))
          (stdGaussian (EuclideanSpace ℝ ι)) := fun a _ ↦ by
      have hint_poly : Integrable (fun y : EuclideanSpace ℝ ι ↦
          eval (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y).ofLp
            (multiIndexPoly a)) (stdGaussian (EuclideanSpace ℝ ι)) := by
        let Q : MvPolynomial ι ℝ := MvPolynomial.aeval (fun i ↦
            C (Real.exp (-t) * x.ofLp i) + C (Real.sqrt (1 - Real.exp (-2 * t))) * X i)
            (multiIndexPoly a)
        have hQ_eval : (fun y : EuclideanSpace ℝ ι ↦
            eval (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y).ofLp
              (multiIndexPoly a)) = fun y : EuclideanSpace ℝ ι ↦ eval y.ofLp Q := by
          ext y; dsimp [Q]
          rw [aeval_eq_eval₂Hom, coe_eval₂Hom, ← eval₂_id, eval₂_comp_left (eval y.ofLp)]
          congr 1
          · ext r; simp
          · ext i; simp [mul_comm]
        rw [hQ_eval]
        have hmp : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
            γ[ι] (stdGaussian (EuclideanSpace ℝ ι)) :=
          ⟨(PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable, map_pi_eq_stdGaussian⟩
        exact (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding).mp
          (by simpa [Function.comp_def] using
            (eval_mvPolynomial_memLp_pi_gaussianReal (ι := ι) Q (by simp)).integrable one_le_two)
      exact hint_poly.const_mul _
    rw [stdGaussianMehler_def, integral_finsetSum _ hadd_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [integral_const_mul]
    have hm := stdGaussianMehler_eval_prod_hermite (by simpa using ha) ht x
    simp_rw [← eval_multiIndexPoly] at hm
    rw [stdGaussianMehler_def] at hm; rw [hm]; ring
  · have hae_terms (a : ι → ℕ) :
        ⇑(inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι a) Z •
            TauCeti.gaussianHermitePiBasis ℝ ι a) =ᵐ[γ[ι]]
          fun z : ι → ℝ ↦
            inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι a) Z * eval z (multiIndexPoly a) := by
      filter_upwards [Lp.coeFn_smul (inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι a) Z)
          (TauCeti.gaussianHermitePiBasis ℝ ι a),
        TauCeti.coeFn_gaussianHermitePiBasis ℝ ι a] with z h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]; simp [eval_multiIndexPoly]
    have hsum_ae := Lp.coeFn_finsetSum (multiIndexFiber ι k) (fun a ↦
      inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι a) Z •
        TauCeti.gaussianHermitePiBasis ℝ ι a)
    conv_lhs => rw [hrepr]
    filter_upwards [hsum_ae, ae_all_iff.mpr fun a : ι → ℕ ↦ hae_terms a] with z hz1 hz2
    rw [hz1, Finset.sum_apply]; dsimp [P]; rw [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hz2 a, map_mul, eval_C]

/-- **Nelson–Bonami hypercontractivity on homogeneous Wiener chaos** `H_k(γ^ι)`:
for `2 ≤ p` and `Z ∈ wienerChaosSubmodule ι k`, `Z ∈ L^p(γ^ι)` and
`(∫ x, |Z x| ^ p ∂γ^ι) ^ (1 / p) ≤ (p - 1) ^ (k / 2) * ‖Z‖`. -/
theorem rpow_integral_abs_rpow_le_of_mem_wienerChaosSubmodule {k : ℕ} {Z : Lp ℝ 2 γ[ι]}
    (hZ : Z ∈ wienerChaosSubmodule ι k) {p : ℝ} (hp : 2 ≤ p) :
    MemLp Z (ENNReal.ofReal p) γ[ι] ∧
      (∫ x, |Z x| ^ p ∂γ[ι]) ^ (1 / p) ≤ (p - 1) ^ ((k : ℝ) / 2) * ‖Z‖ := by
  obtain ⟨P, hP_eig, hZ_ae⟩ := mem_wienerChaosSubmodule_exists_mvPolynomial hZ
  have hp_pos : 0 < p := two_pos.trans_le hp
  have hZ_memLp : MemLp (⇑Z) (ENNReal.ofReal p) γ[ι] :=
    (eval_mvPolynomial_memLp_pi_gaussianReal P ENNReal.ofReal_ne_top).ae_eq hZ_ae.symm
  refine ⟨hZ_memLp, ?_⟩
  have hnorm_eq : (∫ x, |Z x| ^ p ∂γ[ι]) ^ (1 / p) =
      (∫ x, |eval x P| ^ p ∂γ[ι]) ^ (1 / p) := by
    congr 1; exact integral_congr_ae (hZ_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hL2_eq : ‖Z‖ = (∫ x, |eval x P| ^ (2 : ℝ) ∂γ[ι]) ^ ((1 : ℝ) / 2) := by
    have hsq : ‖Z‖ ^ 2 = ∫ x, |eval x P| ^ (2 : ℝ) ∂γ[ι] := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (hZ_ae.mono fun x hx ↦ by simp [hx, sq_abs])
    rw [← Real.sqrt_eq_rpow, ← hsq, Real.sqrt_sq (norm_nonneg Z)]
  rw [hnorm_eq, hL2_eq]
  rcases hp.eq_or_lt with rfl | hp2
  · norm_num
  have hpm1_pos : 0 < p - 1 := by linarith
  let t : ℝ := (1 / 2 : ℝ) * Real.log (p - 1)
  have ht : 0 ≤ t := mul_nonneg (by positivity) (Real.log_nonneg (by linarith : 1 ≤ p - 1))
  have hexp_cond : Real.exp (-t) = Real.sqrt ((2 - 1) / (p - 1)) := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, one_div, Real.sqrt_eq_rpow,
      Real.inv_rpow hpm1_pos.le, ← Real.rpow_neg hpm1_pos.le,
      ← Real.exp_log (Real.rpow_pos_of_pos hpm1_pos _), Real.log_rpow hpm1_pos]
    congr 1; dsimp [t]; ring
  have hnelson := hypercontractivity_stdGaussian_mvPolynomial (σ := ι) (p := 2) (q := p) (t := t)
    one_lt_two hp2.le ht hexp_cond.le P
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ))
      γ[ι] (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨(MeasurableEquiv.toLp 2 (ι → ℝ)).measurable, map_pi_eq_stdGaussian⟩
  have hP_euc (s : ℝ) : ∫ x : EuclideanSpace ℝ ι, |eval x.ofLp P| ^ s
      ∂stdGaussian (EuclideanSpace ℝ ι) = ∫ x : ι → ℝ, |eval x P| ^ s ∂γ[ι] :=
    (hmp.integral_comp' (g := fun x : EuclideanSpace ℝ ι ↦ |eval x.ofLp P| ^ s)).symm
  have heig : (fun x : EuclideanSpace ℝ ι ↦
        |stdGaussianMehler t (fun z ↦ eval z.ofLp P) x| ^ p) =
      fun x ↦ ((p - 1) ^ (-(k : ℝ) / 2)) ^ p * |eval x.ofLp P| ^ p := by
    ext x; rw [hP_eig t ht x, abs_mul, abs_of_pos (Real.exp_pos _),
      Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _)]
    congr 2; rw [← Real.exp_log (Real.rpow_pos_of_pos hpm1_pos _), Real.log_rpow hpm1_pos]
    congr 1; dsimp [t]; ring
  rw [heig, integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg hpm1_pos.le _) p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    ← Real.rpow_mul (Real.rpow_nonneg hpm1_pos.le _), mul_one_div_cancel hp_pos.ne',
    Real.rpow_one, hP_euc p, hP_euc 2] at hnelson
  have hmul := mul_le_mul_of_nonneg_left hnelson (Real.rpow_nonneg hpm1_pos.le ((k : ℝ) / 2))
  have hcancel : (p - 1) ^ ((k : ℝ) / 2) * ((p - 1) ^ (-(k : ℝ) / 2) *
      (∫ x, |eval x P| ^ p ∂γ[ι]) ^ (1 / p)) = (∫ x, |eval x P| ^ p ∂γ[ι]) ^ (1 / p) := by
    rw [← mul_assoc, ← Real.rpow_add hpm1_pos, show (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, one_mul]
  rwa [hcancel] at hmul

/-- **Nelson–Bonami hypercontractivity on inhomogeneous Wiener chaos** `C^q(γ^ι)`:
for `2 ≤ p` and `Z ∈ inhomogWienerChaosSubmodule ι q`, `Z ∈ L^p(γ^ι)` and
`(∫ x, |Z x| ^ p ∂γ^ι) ^ (1 / p) ≤ (q + 1) * (p - 1) ^ (q / 2) * ‖Z‖`. -/
theorem rpow_integral_abs_rpow_le_of_mem_inhomogWienerChaosSubmodule {q : ℕ} {Z : Lp ℝ 2 γ[ι]}
    (hZ : Z ∈ inhomogWienerChaosSubmodule ι q) {p : ℝ} (hp : 2 ≤ p) :
    MemLp Z (ENNReal.ofReal p) γ[ι] ∧
      (∫ x, |Z x| ^ p ∂γ[ι]) ^ (1 / p) ≤ ((q : ℝ) + 1) * (p - 1) ^ ((q : ℝ) / 2) * ‖Z‖ := by
  have hp_pos : 0 < p := two_pos.trans_le hp
  have h1p : 1 ≤ ENNReal.ofReal p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hZ_sum : Z = ∑ k ∈ Finset.range (q + 1), wienerChaosProj ι k Z := by
    have hperp : ∀ m : ℕ, m ∉ Finset.range (q + 1) → wienerChaosProj ι m Z = 0 := by
      intro m hm
      have hm_gt : q < m := by simpa [Finset.mem_range, not_lt, Nat.succ_le_iff] using hm
      have hortho : wienerChaosSubmodule ι m ⟂ inhomogWienerChaosSubmodule ι q := by
        rw [inhomogWienerChaosSubmodule_def]
        refine Submodule.isOrtho_iSup_right.mpr fun k ↦ Submodule.isOrtho_iSup_right.mpr fun hk ↦
          isOrtho_wienerChaosSubmodule
            (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega)
      exact (Submodule.starProjection_apply_eq_zero_iff (K := wienerChaosSubmodule ι m)).mpr
        fun w hw ↦ (Submodule.isOrtho_iff_inner_eq.mp hortho) w hw Z hZ
    exact (hasSum_wienerChaosProj Z).unique (hasSum_sum_of_ne_finset_zero hperp)
  have hshell (k : ℕ) :
      MemLp (⇑(wienerChaosProj ι k Z)) (ENNReal.ofReal p) γ[ι] ∧
        (∫ x, |wienerChaosProj ι k Z x| ^ p ∂γ[ι]) ^ (1 / p) ≤
          (p - 1) ^ ((k : ℝ) / 2) * ‖wienerChaosProj ι k Z‖ :=
    rpow_integral_abs_rpow_le_of_mem_wienerChaosSubmodule (wienerChaosProj_mem k Z) hp
  have hfn_ae : ⇑Z =ᵐ[γ[ι]] ∑ k ∈ Finset.range (q + 1), ⇑(wienerChaosProj ι k Z) := by
    have hfn := Lp.coeFn_finsetSum (Finset.range (q + 1)) (fun k ↦ wienerChaosProj ι k Z)
    conv_lhs => rw [hZ_sum]
    filter_upwards [hfn] with x hx; simp only [Finset.sum_apply] at hx ⊢; exact hx
  have hZ_memLp : MemLp (⇑Z) (ENNReal.ofReal p) γ[ι] :=
    (memLp_finsetSum' (Finset.range (q + 1)) fun k _ ↦ (hshell k).1).ae_eq hfn_ae.symm
  refine ⟨hZ_memLp, ?_⟩
  have hel_eq (f : Lp ℝ 2 γ[ι]) (hf : MemLp (⇑f) (ENNReal.ofReal p) γ[ι]) :
      (eLpNorm (⇑f) (ENNReal.ofReal p) γ[ι]).toReal = (∫ x, |f x| ^ p ∂γ[ι]) ^ (1 / p) := by
    rw [MeasureTheory.toReal_eLpNorm, MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
      (by simp [hp_pos]) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le, one_div]
    simp_rw [Real.norm_eq_abs]
  have hsum_le : eLpNorm (⇑Z) (ENNReal.ofReal p) γ[ι] ≤
      ∑ k ∈ Finset.range (q + 1), eLpNorm (⇑(wienerChaosProj ι k Z)) (ENNReal.ofReal p) γ[ι] :=
    (eLpNorm_congr_ae hfn_ae).trans_le (eLpNorm_sum_le h1p)
  have htoReal_le : (eLpNorm (⇑Z) (ENNReal.ofReal p) γ[ι]).toReal ≤
      ∑ k ∈ Finset.range (q + 1),
        (eLpNorm (⇑(wienerChaosProj ι k Z)) (ENNReal.ofReal p) γ[ι]).toReal := by
    rw [← ENNReal.toReal_sum fun k _ ↦ (hshell k).1.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun k _ ↦ (hshell k).1.eLpNorm_ne_top) hsum_le
  rw [hel_eq Z hZ_memLp] at htoReal_le
  simp_rw [fun k ↦ hel_eq (wienerChaosProj ι k Z) (hshell k).1] at htoReal_le
  refine htoReal_le.trans ?_
  have hterm (k : ℕ) (hk : k ∈ Finset.range (q + 1)) :
      (∫ x, |wienerChaosProj ι k Z x| ^ p ∂γ[ι]) ^ (1 / p) ≤ (p - 1) ^ ((q : ℝ) / 2) * ‖Z‖ := by
    have hk_le : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (hshell k).2.trans (mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by gcongr))
      ((wienerChaosSubmodule ι k).norm_starProjection_apply_le Z) (norm_nonneg _)
      (Real.rpow_nonneg (by linarith) _))
  calc ∑ k ∈ Finset.range (q + 1), (∫ x, |wienerChaosProj ι k Z x| ^ p ∂γ[ι]) ^ (1 / p)
      ≤ ∑ _k ∈ Finset.range (q + 1), (p - 1) ^ ((q : ℝ) / 2) * ‖Z‖ := Finset.sum_le_sum hterm
    _ = ((q : ℝ) + 1) * (p - 1) ^ ((q : ℝ) / 2) * ‖Z‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- **Nelson–Bonami hypercontractivity for multivariate polynomials** on `(ι → ℝ, γ^ι)`:
if `P : MvPolynomial ι ℝ` has `P.totalDegree ≤ q` and `2 ≤ p`, then
`(∫ x, |eval x P| ^ p ∂γ^ι) ^ (1 / p) ≤ (q + 1) * (p - 1) ^ (q / 2) *
(∫ x, |eval x P| ^ 2 ∂γ^ι) ^ (1 / 2)`. -/
theorem rpow_integral_abs_eval_mvPolynomial_rpow_le_pi_gaussianReal {q : ℕ}
    (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ q) {p : ℝ} (hp : 2 ≤ p) :
    (∫ x : ι → ℝ, |eval x P| ^ p ∂γ[ι]) ^ (1 / p) ≤
      ((q : ℝ) + 1) * (p - 1) ^ ((q : ℝ) / 2) *
        (∫ x : ι → ℝ, |eval x P| ^ (2 : ℝ) ∂γ[ι]) ^ ((1 : ℝ) / 2) := by
  let Z : Lp ℝ 2 γ[ι] := (eval_mvPolynomial_memLp_pi_gaussianReal P (by simp)).toLp
    (fun x ↦ eval x P)
  have hbound := (rpow_integral_abs_rpow_le_of_mem_inhomogWienerChaosSubmodule
    (toLp_eval_mvPolynomial_mem_inhomogWienerChaosSubmodule P hP) hp).2
  have hae : ⇑Z =ᵐ[γ[ι]] fun x : ι → ℝ ↦ eval x P := MemLp.coeFn_toLp _
  have hLp : ∫ x : ι → ℝ, |Z x| ^ p ∂γ[ι] = ∫ x : ι → ℝ, |eval x P| ^ p ∂γ[ι] :=
    integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hL2 : ‖Z‖ = (∫ x : ι → ℝ, |eval x P| ^ (2 : ℝ) ∂γ[ι]) ^ ((1 : ℝ) / 2) := by
    have hsq : ‖Z‖ ^ 2 = ∫ x : ι → ℝ, |eval x P| ^ (2 : ℝ) ∂γ[ι] := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (hae.mono fun x hx ↦ by simp [hx, sq_abs])
    rw [← Real.sqrt_eq_rpow, ← hsq, Real.sqrt_sq (norm_nonneg Z)]
  rwa [hLp, hL2] at hbound

end ProductGaussianChaos

/-! ### 2. Affine Pushforward, General Chaos Spaces, Closure, and Hypercontractivity -/

section AffinePushforwardAndChaos

private noncomputable def affineMatrixPullback {m : ℕ} (μ : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (Q : MvPolynomial (Fin m) ℝ) : MvPolynomial (Fin m) ℝ :=
  MvPolynomial.aeval (fun i : Fin m ↦ C (μ i) + ∑ j : Fin m, C (A i j) * X j) Q

private lemma eval_affineMatrixPullback {m : ℕ} (μ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Q : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) :
    eval z (affineMatrixPullback μ A Q) = eval (fun i ↦ μ i + ∑ j : Fin m, A i j * z j) Q := by
  dsimp [affineMatrixPullback]
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma totalDegree_affineMatrixPullback_le {m : ℕ} (μ : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (Q : MvPolynomial (Fin m) ℝ) :
    (affineMatrixPullback μ A Q).totalDegree ≤ Q.totalDegree := by
  dsimp [affineMatrixPullback]
  have hlin (i : Fin m) :
      (C (μ i) + ∑ j : Fin m, C (A i j) * X j : MvPolynomial (Fin m) ℝ).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le fun j _ ↦
      (totalDegree_mul _ _).trans (by simp)))
  conv_lhs => rw [Q.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [aeval_monomial, Finsupp.prod, algebraMap_eq]
  refine ((totalDegree_mul _ _).trans ?_).trans (le_totalDegree hs)
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (s i) (hlin i)))

private lemma hasLaw_affine_pi_gaussianReal_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {G : Ω → Fin m → ℝ} (hG : HasGaussianLaw G P) :
    ∃ (μ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ),
      HasLaw G (γ[Fin m].map fun z i ↦ μ i + ∑ j : Fin m, A i j * z j) P := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let G_euc : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ WithLp.toLp 2 (G ω)
  have hG_euc : HasGaussianLaw G_euc P := hG.toLp_pi 2
  let m₀ : EuclideanSpace ℝ (Fin m) := ∫ ω, G_euc ω ∂P
  let S : Matrix (Fin m) (Fin m) ℝ := TauCeti.covMatrix (P.map G_euc)
  have hS : S.PosSemidef := by
    have : IsGaussian (P.map G_euc) := hG_euc.isGaussian_map
    exact TauCeti.posSemidef_covMatrix (P.map G_euc) IsGaussian.memLp_two_id
  have hlaw_euc : HasLaw G_euc (multivariateGaussian m₀ S) P := by
    refine ⟨hG_euc.aemeasurable, ?_⟩
    have : IsGaussian (P.map G_euc) := hG_euc.isGaussian_map
    apply IsGaussian.ext
    · simp only [id_eq, integral_id_multivariateGaussian]
      exact integral_map hG_euc.aemeasurable aestronglyMeasurable_id
    · ext x y
      rw [TauCeti.covarianceBilin_eq_covMatrix (P.map G_euc) IsGaussian.memLp_two_id x y,
        covarianceBilin_multivariateGaussian hS]
      simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
        dotProduct_comm, S]
  let A : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt S
  refine ⟨m₀.ofLp, A, ⟨hG.aemeasurable, ?_⟩⟩
  have hG_eq : G = WithLp.ofLp ∘ G_euc := rfl
  rw [hG_eq, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hG_euc.aemeasurable,
    hlaw_euc.map_eq, multivariateGaussian, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable]
  congr 1

/-- **Multivariate Gaussian polynomial hypercontractivity**: for any `G : Ω → Fin m → ℝ` with
`HasGaussianLaw G P`, any `Q : MvPolynomial (Fin m) ℝ` with `Q.totalDegree ≤ q`, and `2 ≤ p`,
`(fun ω ↦ eval (G ω) Q)` belongs to all finite `L^r(P)` spaces and satisfies
`(∫ ω, |eval (G ω) Q| ^ p ∂P) ^ (1 / p) ≤ (q + 1) * (p - 1) ^ (q / 2) *
(∫ ω, |eval (G ω) Q| ^ 2 ∂P) ^ (1 / 2)`. -/
theorem rpow_integral_abs_eval_rpow_le_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m q : ℕ} {G : Ω → Fin m → ℝ} (hG : HasGaussianLaw G P)
    (Q : MvPolynomial (Fin m) ℝ) (hQ : Q.totalDegree ≤ q) {p : ℝ} (hp : 2 ≤ p) :
    (∀ r : ℝ≥0∞, r ≠ ∞ → MemLp (fun ω ↦ eval (G ω) Q) r P) ∧
      (∫ ω, |eval (G ω) Q| ^ p ∂P) ^ (1 / p) ≤
        ((q : ℝ) + 1) * (p - 1) ^ ((q : ℝ) / 2) *
          (∫ ω, |eval (G ω) Q| ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) := by
  obtain ⟨μ, A, hlaw⟩ := hasLaw_affine_pi_gaussianReal_of_hasGaussianLaw hG
  let Q' : MvPolynomial (Fin m) ℝ := affineMatrixPullback μ A Q
  have hQ' : Q'.totalDegree ≤ q := (totalDegree_affineMatrixPullback_le μ A Q).trans hQ
  have hT_meas : Measurable (fun z : Fin m → ℝ ↦ fun i ↦ μ i + ∑ j : Fin m, A i j * z j) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.add
      (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))
  have hcomp_eval : (fun z : Fin m → ℝ ↦ eval (fun i ↦ μ i + ∑ j : Fin m, A i j * z j) Q) =
      fun z ↦ eval z Q' := by ext z; exact (eval_affineMatrixPullback μ A Q z).symm
  have hmem : ∀ r : ℝ≥0∞, r ≠ ∞ → MemLp (fun ω ↦ eval (G ω) Q) r P := fun r hr ↦
    (memLp_map_measure_iff (MvPolynomial.continuous_eval Q).aestronglyMeasurable
      hG.aemeasurable).mp (hlaw.map_eq ▸
        (memLp_map_measure_iff (MvPolynomial.continuous_eval Q).aestronglyMeasurable
          hT_meas.aemeasurable).mpr (by simpa only [Function.comp_def, hcomp_eval] using
            eval_mvPolynomial_memLp_pi_gaussianReal Q' hr))
  refine ⟨hmem, ?_⟩
  have hint_eq (s : ℝ) (hs : 0 ≤ s) :
      ∫ ω, |eval (G ω) Q| ^ s ∂P = ∫ z : Fin m → ℝ, |eval z Q'| ^ s ∂γ[Fin m] := by
    have hcont : Continuous (fun y : Fin m → ℝ ↦ |eval y Q| ^ s) :=
      (MvPolynomial.continuous_eval Q).abs.rpow_const fun _ ↦ Or.inr hs
    have h1 := hlaw.integral_comp (f := fun y : Fin m → ℝ ↦ |eval y Q| ^ s)
      hcont.aestronglyMeasurable
    simp only [Function.comp_def] at h1
    rw [h1, integral_map hT_meas.aemeasurable hcont.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [eval_affineMatrixPullback])
  rw [hint_eq p (two_pos.trans_le hp).le, hint_eq 2 (by norm_num)]
  exact rpow_integral_abs_eval_mvPolynomial_rpow_le_pi_gaussianReal Q' hQ' hp

section ChaosDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Process-indexed **inhomogeneous Wiener–Itô chaos** $\mathcal{C}^q(W; P)$ of order `q`:
`W` is a real-valued Gaussian process under `P`, `Z ∈ L²(P)`, and `Z` lies in the `L²(P)`-closure
of real multivariate polynomials of total degree at most `q` evaluated on finite coordinate tuples
of `W`. -/
def InProcessWienerChaos {ι : Type*} (W : ι → Ω → ℝ) (P : Measure Ω) (q : ℕ)
    (Z : Ω → ℝ) : Prop :=
  IsGaussianProcess W P ∧ MemLp Z 2 P ∧
    ∀ ε > 0, ∃ (m : ℕ) (idx : Fin m → ι) (Q : MvPolynomial (Fin m) ℝ),
      Q.totalDegree ≤ q ∧
        eLpNorm (Z - fun ω ↦ eval (fun j ↦ W (idx j) ω) Q) 2 P < ENNReal.ofReal ε

/-- Definitional expansion of `InProcessWienerChaos`. -/
lemma inProcessWienerChaos_def {ι : Type*} (W : ι → Ω → ℝ) (P : Measure Ω) (q : ℕ) (Z : Ω → ℝ) :
    InProcessWienerChaos W P q Z ↔ IsGaussianProcess W P ∧ MemLp Z 2 P ∧
      ∀ ε > 0, ∃ (m : ℕ) (idx : Fin m → ι) (Q : MvPolynomial (Fin m) ℝ),
        Q.totalDegree ≤ q ∧
          eLpNorm (Z - fun ω ↦ eval (fun j ↦ W (idx j) ω) Q) 2 P < ENNReal.ofReal ε := Iff.rfl

/-- Characterization of `InProcessWienerChaos`. -/
@[simp, grind =]
lemma inProcessWienerChaos_iff {ι : Type*} {W : ι → Ω → ℝ} {P : Measure Ω} {q : ℕ} {Z : Ω → ℝ} :
    InProcessWienerChaos W P q Z ↔ IsGaussianProcess W P ∧ MemLp Z 2 P ∧
      ∀ ε > 0, ∃ (m : ℕ) (idx : Fin m → ι) (Q : MvPolynomial (Fin m) ℝ),
        Q.totalDegree ≤ q ∧
          eLpNorm (Z - fun ω ↦ eval (fun j ↦ W (idx j) ω) Q) 2 P < ENNReal.ofReal ε := Iff.rfl

/-- Ambient **inhomogeneous Wiener–Itô chaos** $\mathcal{C}^q(P)$ of order `q` on `(Ω, P)`:
`P` is a probability measure, `Z ∈ L²(P)`, and `Z` lies in the `L²(P)`-closure of real
multivariate polynomials of total degree at most `q` evaluated on jointly Gaussian finite tuples
`G : Ω → Fin m → ℝ`. -/
def InWienerChaos (P : Measure Ω) (q : ℕ) (Z : Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ MemLp Z 2 P ∧
    ∀ ε > 0, ∃ (m : ℕ) (G : Ω → Fin m → ℝ) (Q : MvPolynomial (Fin m) ℝ),
      HasGaussianLaw G P ∧ Q.totalDegree ≤ q ∧
        eLpNorm (Z - fun ω ↦ eval (G ω) Q) 2 P < ENNReal.ofReal ε

/-- Definitional expansion of `InWienerChaos`. -/
lemma inWienerChaos_def (P : Measure Ω) (q : ℕ) (Z : Ω → ℝ) :
    InWienerChaos P q Z ↔ IsProbabilityMeasure P ∧ MemLp Z 2 P ∧
      ∀ ε > 0, ∃ (m : ℕ) (G : Ω → Fin m → ℝ) (Q : MvPolynomial (Fin m) ℝ),
        HasGaussianLaw G P ∧ Q.totalDegree ≤ q ∧
          eLpNorm (Z - fun ω ↦ eval (G ω) Q) 2 P < ENNReal.ofReal ε := Iff.rfl

/-- Characterization of `InWienerChaos`. -/
@[simp, grind =]
lemma inWienerChaos_iff {P : Measure Ω} {q : ℕ} {Z : Ω → ℝ} :
    InWienerChaos P q Z ↔ IsProbabilityMeasure P ∧ MemLp Z 2 P ∧
      ∀ ε > 0, ∃ (m : ℕ) (G : Ω → Fin m → ℝ) (Q : MvPolynomial (Fin m) ℝ),
        HasGaussianLaw G P ∧ Q.totalDegree ≤ q ∧
          eLpNorm (Z - fun ω ↦ eval (G ω) Q) 2 P < ENNReal.ofReal ε := Iff.rfl

/-- Every element of process-indexed Wiener chaos `InProcessWienerChaos W P q` belongs to ambient
Wiener chaos `InWienerChaos P q`. -/
theorem InProcessWienerChaos.inWienerChaos {ι : Type*} {W : ι → Ω → ℝ} {P : Measure Ω} {q : ℕ}
    {Z : Ω → ℝ} (hZ : InProcessWienerChaos W P q Z) : InWienerChaos P q Z := by
  classical
  rcases hZ with ⟨hW, hZ2, happrox⟩
  refine ⟨IsGaussianProcess.isProbabilityMeasure hW, hZ2, fun ε hε ↦ ?_⟩
  obtain ⟨m, idx, Q, hQ, heLp⟩ := happrox ε hε
  let I : Finset ι := Finset.univ.image idx
  let L : (I → ℝ) →L[ℝ] (Fin m → ℝ) :=
    { toFun := fun x j ↦ x ⟨idx j, Finset.mem_image_of_mem idx (Finset.mem_univ j)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hG : HasGaussianLaw (fun ω (j : Fin m) ↦ W (idx j) ω) P := by
    have hcomp : (fun ω (j : Fin m) ↦ W (idx j) ω) = L ∘ fun ω ↦ I.restrict (W · ω) := by
      ext ω j; rfl
    rw [hcomp]; exact (hW.hasGaussianLaw I).map L
  exact ⟨m, fun ω j ↦ W (idx j) ω, Q, hG, hQ, heLp⟩

end ChaosDefs

section HypercontractivityGeneral

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma eLpNorm_real_toReal_eq {f : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) P) :
    (eLpNorm f (ENNReal.ofReal p) P).toReal = (∫ ω, |f ω| ^ p ∂P) ^ (1 / p) := by
  rw [MeasureTheory.toReal_eLpNorm, MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
    (by simp [hp]) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, one_div]
  simp_rw [Real.norm_eq_abs]

private lemma inWienerChaos_hypercontractivity_core {q : ℕ} {Z : Ω → ℝ}
    (hZ : InWienerChaos P q Z) {p : ℝ} (hp : 2 ≤ p) :
    MemLp Z (ENNReal.ofReal p) P ∧
      (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ≤
        ((q : ℝ) + 1) * (p - 1) ^ ((q : ℝ) / 2) *
          (∫ ω, |Z ω| ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) := by
  rcases hZ with ⟨hP_prob, hZ2, happrox⟩
  have hp_pos : 0 < p := two_pos.trans_le hp
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  choose m G Q hG hQ hdist using fun n : ℕ ↦ happrox ((n : ℝ) + 1)⁻¹ (by positivity)
  let Yn : ℕ → Ω → ℝ := fun n ω ↦ eval (G n ω) (Q n)
  have hYn_mem : ∀ n (r : ℝ≥0∞), r ≠ ∞ → MemLp (Yn n) r P := fun n r hr ↦
    (rpow_integral_abs_eval_rpow_le_of_hasGaussianLaw (hG n) (Q n) (hQ n) hp).1 r hr
  have hYn_bound (n : ℕ) : (∫ ω, |Yn n ω| ^ p ∂P) ^ (1 / p) ≤
      ((q : ℝ) + 1) * (p - 1) ^ ((q : ℝ) / 2) *
        (∫ ω, |Yn n ω| ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) :=
    (rpow_integral_abs_eval_rpow_le_of_hasGaussianLaw (hG n) (Q n) (hQ n) hp).2
  have hYn_tend_L2 : Tendsto (fun n ↦ eLpNorm (Yn n - Z) 2 P) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · subst hε_top; exact Eventually.of_forall fun _ ↦ le_top
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hε.ne' hε_top)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [eLpNorm_sub_comm]
    refine (hdist n).le.trans ((ENNReal.ofReal_le_iff_le_toReal hε_top).mpr ?_)
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
    exact hinv.trans (by simpa [one_div] using hN.le)
  have hYn_meas : TendstoInMeasure P Yn atTop Z :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hYn_tend_L2
  have hYn_L2_tend : Tendsto (fun n ↦ eLpNorm (Yn n) 2 P) atTop (𝓝 (eLpNorm Z 2 P)) := by
    rw [ENNReal.tendsto_nhds hZ2.eLpNorm_ne_top]; intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hYn_tend_L2 ε hε] with n hn
    have h1 : eLpNorm Z 2 P ≤ eLpNorm (Yn n) 2 P + eLpNorm (Yn n - Z) 2 P := by
      have h := eLpNorm_add_le (μ := P) (f := Yn n) (g := Z - Yn n) (p := 2) one_le_two
      simp only [add_sub_cancel] at h; rwa [eLpNorm_sub_comm Z (Yn n)] at h
    have h2 : eLpNorm (Yn n) 2 P ≤ eLpNorm Z 2 P + eLpNorm (Yn n - Z) 2 P := by
      simpa only [add_sub_cancel] using
        eLpNorm_add_le (μ := P) (f := Z) (g := Yn n - Z) (p := 2) one_le_two
    exact ⟨tsub_le_iff_right.mpr (h1.trans (add_le_add_right hn _)),
      h2.trans (add_le_add_right hn _)⟩
  have hZ2_real : (eLpNorm Z 2 P).toReal = (∫ ω, |Z ω| ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) := by
    simpa only [ENNReal.ofReal_ofNat] using
      eLpNorm_real_toReal_eq two_pos (by simpa only [ENNReal.ofReal_ofNat] using hZ2)
  let C : ℝ := ((q : ℝ) + 1) * (p - 1) ^ ((q : ℝ) / 2)
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  have hdelta : ∀ δ > 0, eLpNorm Z (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (C * ((eLpNorm Z 2 P).toReal + δ)) := fun δ hδ ↦ by
    have hev : ∀ᶠ n in atTop, eLpNorm (Yn n) 2 P ≤ ENNReal.ofReal ((eLpNorm Z 2 P).toReal + δ) :=
      ((tendsto_order.1 hYn_L2_tend).2 _ (by
        have hlt : eLpNorm Z 2 P < ENNReal.ofReal ((eLpNorm Z 2 P).toReal + δ) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hZ2.eLpNorm_ne_top]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hδ)
        exact hlt)).mono fun _ hn ↦ hn.le
    refine eLpNorm_le_of_tendstoInMeasure (hev.mono fun n hn ↦ ?_) hYn_meas
      fun n ↦ (hYn_mem n (ENNReal.ofReal p) hp_ne_top).aestronglyMeasurable
    have hp_le : (eLpNorm (Yn n) (ENNReal.ofReal p) P).toReal ≤
        C * ((eLpNorm Z 2 P).toReal + δ) := by
      rw [eLpNorm_real_toReal_eq hp_pos (hYn_mem n (ENNReal.ofReal p) hp_ne_top)]
      refine (hYn_bound n).trans ?_
      have h2 := eLpNorm_real_toReal_eq two_pos
        (by simpa only [ENNReal.ofReal_ofNat] using hYn_mem n 2 (by simp))
      simp only [ENNReal.ofReal_ofNat] at h2; rw [← h2]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hn) hC_nn
    rw [← ENNReal.ofReal_toReal (hYn_mem n _ hp_ne_top).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hp_le
  have hZ_eLp_le :
      eLpNorm Z (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * (eLpNorm Z 2 P).toReal) := by
    have htend :
        Tendsto (fun k : ℕ ↦ ENNReal.ofReal (C * ((eLpNorm Z 2 P).toReal + 1 / ((k : ℝ) + 1))))
          atTop (𝓝 (ENNReal.ofReal (C * ((eLpNorm Z 2 P).toReal + 0)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_const.mul (continuous_const.add continuous_id)).continuousAt.tendsto.comp
          tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa only [add_zero] using ge_of_tendsto htend (Eventually.of_forall fun k ↦
      hdelta (1 / ((k : ℝ) + 1)) (by positivity))
  have hZ_memLp : MemLp Z (ENNReal.ofReal p) P := hZ_eLp_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hZ_memLp, ?_⟩
  rw [← eLpNorm_real_toReal_eq hp_pos hZ_memLp, ← hZ2_real]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hZ_eLp_le

/-- Every random variable in ambient Wiener chaos `InWienerChaos P q` belongs to `L^r(P)` for
all finite `r ≠ ∞`. -/
theorem InWienerChaos.memLp {q : ℕ} {Z : Ω → ℝ} (hZ : InWienerChaos P q Z)
    {r : ℝ≥0∞} (hr : r ≠ ∞) : MemLp Z r P := by
  have : IsProbabilityMeasure P := hZ.1
  rcases le_or_gt r 2 with hr2 | hr2
  · exact hZ.2.1.mono_exponent hr2
  · have hr_real : 2 ≤ r.toReal := by
      rw [← ENNReal.toReal_ofNat]; exact ENNReal.toReal_mono hr hr2.le
    have hmem := (inWienerChaos_hypercontractivity_core hZ hr_real).1
    rwa [ENNReal.ofReal_toReal hr] at hmem

/-- Every random variable in ambient Wiener chaos `InWienerChaos P q` satisfies
`Integrable (fun ω ↦ |Z ω| ^ r) P` for all `0 ≤ r`. -/
theorem InWienerChaos.integrable_abs_rpow {q : ℕ} {Z : Ω → ℝ} (hZ : InWienerChaos P q Z)
    {r : ℝ} (hr : 0 ≤ r) : Integrable (fun ω ↦ |Z ω| ^ r) P := by
  have : IsProbabilityMeasure P := hZ.1
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  have hmem := hZ.memLp (r := ENNReal.ofReal r) ENNReal.ofReal_ne_top
  have hmeas := hmem.aestronglyMeasurable; have hlt := hmem.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hr_pos]) ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hr_pos.le] at hlt
  have hfin : ∫⁻ ω, ‖Z ω‖ₑ ^ r ∂P < ⊤ := by
    have hpow := ENNReal.rpow_lt_top_of_nonneg hr_pos.le hlt.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at hpow
  refine ⟨(hmeas.norm.aemeasurable.pow_const r).aestronglyMeasurable.congr
    (Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs]), ?_⟩
  simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le] using hfin

/-- Lower `L^2 ≤ L^p` moment inequality for `InWienerChaos P q` (`2 ≤ p`). -/
theorem InWienerChaos.rpow_integral_sq_le_rpow_integral_rpow {q : ℕ} {Z : Ω → ℝ}
    (hZ : InWienerChaos P q Z) {p : ℝ} (hp : 2 ≤ p) :
    (∫ ω, |Z ω| ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) ≤ (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) := by
  have : IsProbabilityMeasure P := hZ.1
  have hZ_mem := hZ.memLp (r := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hcomp := eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := Z) (p := 2) (q := ENNReal.ofReal p)
    (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp)
  have h2_eq : (eLpNorm Z 2 P).toReal = (∫ ω, |Z ω| ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) := by
    simpa only [ENNReal.ofReal_ofNat] using
      eLpNorm_real_toReal_eq two_pos (by simpa only [ENNReal.ofReal_ofNat] using hZ.2.1)
  rw [← h2_eq, ← eLpNorm_real_toReal_eq (two_pos.trans_le hp) hZ_mem]
  exact ENNReal.toReal_mono hZ_mem.eLpNorm_ne_top hcomp

/-- Upper Nelson–Bonami hypercontractivity inequality for `InWienerChaos P q` (`2 ≤ p`):
`(∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ≤ (q + 1) * (p - 1) ^ (q / 2) * (∫ ω, |Z ω| ^ 2 ∂P) ^ (1 / 2)`. -/
theorem InWienerChaos.rpow_integral_rpow_le_mul_rpow_integral_sq {q : ℕ} {Z : Ω → ℝ}
    (hZ : InWienerChaos P q Z) {p : ℝ} (hp : 2 ≤ p) :
    (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ≤
      ((q : ℝ) + 1) * (p - 1) ^ ((q : ℝ) / 2) *
        (∫ ω, |Z ω| ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) :=
  (inWienerChaos_hypercontractivity_core hZ hp).2

/-- **Friz–Victoir Lemma 15.21 (Nelson–Bonami chaos hypercontractivity)** for `InWienerChaos P q`:
for `2 ≤ p` (including `2 < p`),
`(∫ ω, |Z ω| ^ 2 ∂P) ^ (1 / 2) ≤ (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p)` and
`(∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ≤ (q + 1) * (p - 1) ^ (q / 2) *
(∫ ω, |Z ω| ^ 2 ∂P) ^ (1 / 2)`. -/
theorem InWienerChaos.hypercontractivity {q : ℕ} {Z : Ω → ℝ} (hZ : InWienerChaos P q Z)
    {p : ℝ} (hp : 2 ≤ p) :
    (∫ ω, |Z ω| ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) ≤ (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ∧
      (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ≤
        ((q : ℝ) + 1) * (p - 1) ^ ((q : ℝ) / 2) *
          (∫ ω, |Z ω| ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) :=
  ⟨hZ.rpow_integral_sq_le_rpow_integral_rpow hp,
    hZ.rpow_integral_rpow_le_mul_rpow_integral_sq hp⟩

/-- Every random variable in `InProcessWienerChaos W P q` belongs to `L^r(P)` for all `r ≠ ∞`. -/
theorem InProcessWienerChaos.memLp {ι : Type*} {W : ι → Ω → ℝ} {q : ℕ} {Z : Ω → ℝ}
    (hZ : InProcessWienerChaos W P q Z) {r : ℝ≥0∞} (hr : r ≠ ∞) : MemLp Z r P :=
  hZ.inWienerChaos.memLp hr

/-- Every random variable in `InProcessWienerChaos W P q` satisfies
`Integrable (fun ω ↦ |Z ω| ^ r) P` for all `0 ≤ r`. -/
theorem InProcessWienerChaos.integrable_abs_rpow {ι : Type*} {W : ι → Ω → ℝ} {q : ℕ}
    {Z : Ω → ℝ} (hZ : InProcessWienerChaos W P q Z) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ω ↦ |Z ω| ^ r) P :=
  hZ.inWienerChaos.integrable_abs_rpow hr

/-- **Friz–Victoir Lemma 15.21** for process-indexed Wiener chaos `InProcessWienerChaos W P q`:
for `2 ≤ p`,
`(∫ ω, |Z ω| ^ 2 ∂P) ^ (1 / 2) ≤ (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p)` and
`(∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ≤ (q + 1) * (p - 1) ^ (q / 2) *
(∫ ω, |Z ω| ^ 2 ∂P) ^ (1 / 2)`. -/
theorem InProcessWienerChaos.hypercontractivity {ι : Type*} {W : ι → Ω → ℝ} {q : ℕ}
    {Z : Ω → ℝ} (hZ : InProcessWienerChaos W P q Z) {p : ℝ} (hp : 2 ≤ p) :
    (∫ ω, |Z ω| ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) ≤ (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ∧
      (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ≤
        ((q : ℝ) + 1) * (p - 1) ^ ((q : ℝ) / 2) *
          (∫ ω, |Z ω| ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) :=
  hZ.inWienerChaos.hypercontractivity hp

end HypercontractivityGeneral

section ClosureAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Constant functions belong to `InProcessWienerChaos W P q` for any Gaussian process `W` and
order `q`. -/
theorem InProcessWienerChaos.const {ι : Type*} {W : ι → Ω → ℝ} (hW : IsGaussianProcess W P)
    (q : ℕ) (c : ℝ) : InProcessWienerChaos W P q (fun _ ↦ c) := by
  have : IsProbabilityMeasure P := IsGaussianProcess.isProbabilityMeasure hW
  refine ⟨hW, memLp_const c, fun ε hε ↦ ⟨0, Fin.elim0, C c, by simp, ?_⟩⟩
  rw [show ((fun _ : Ω ↦ c) - fun ω : Ω ↦ eval (fun j : Fin 0 ↦ W (Fin.elim0 j) ω) (C c)) = 0 by
    ext; simp, eLpNorm_zero]; exact ENNReal.ofReal_pos.mpr hε

/-- The zero function belongs to `InProcessWienerChaos W P q`. -/
theorem InProcessWienerChaos.zero {ι : Type*} {W : ι → Ω → ℝ} (hW : IsGaussianProcess W P)
    (q : ℕ) : InProcessWienerChaos W P q 0 := InProcessWienerChaos.const hW q 0

/-- Every coordinate `W s` belongs to `InProcessWienerChaos W P 1` (and hence `C^q` for
`1 ≤ q`). -/
theorem InProcessWienerChaos.eval {ι : Type*} {W : ι → Ω → ℝ} (hW : IsGaussianProcess W P)
    (s : ι) : InProcessWienerChaos W P 1 (W s) := by
  refine ⟨hW, (IsGaussianProcess.hasGaussianLaw_eval hW s).memLp_two,
    fun ε hε ↦ ⟨1, fun _ ↦ s, X 0, by simp, ?_⟩⟩
  rw [show (W s - fun ω ↦ MvPolynomial.eval (fun _ : Fin 1 ↦ W s ω) (X 0)) = 0 by ext; simp,
    eLpNorm_zero]; exact ENNReal.ofReal_pos.mpr hε

/-- Any coordinate product `W s * W t` belongs to `InProcessWienerChaos W P 2`. -/
theorem InProcessWienerChaos.mul_eval {ι : Type*} {W : ι → Ω → ℝ} (hW : IsGaussianProcess W P)
    (s t : ι) : InProcessWienerChaos W P 2 (fun ω ↦ W s ω * W t ω) := by
  have hs4 : MemLp (W s) 4 P := (IsGaussianProcess.hasGaussianLaw_eval hW s).memLp (by simp)
  have ht4 : MemLp (W t) 4 P := (IsGaussianProcess.hasGaussianLaw_eval hW t).memLp (by simp)
  have h4 : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  refine ⟨hW, hs4.mul ht4 (hpqr := ⟨h4⟩),
    fun ε hε ↦ ⟨2, ![s, t], X 0 * X 1, (totalDegree_mul _ _).trans (by simp), ?_⟩⟩
  rw [show ((fun ω ↦ W s ω * W t ω) -
      fun ω ↦ MvPolynomial.eval (fun j : Fin 2 ↦ W (![s, t] j) ω) (X 0 * X 1)) = 0 by
    ext; simp, eLpNorm_zero]; exact ENNReal.ofReal_pos.mpr hε

/-- Any squared coordinate `(W s) ^ 2` belongs to `InProcessWienerChaos W P 2`. -/
theorem InProcessWienerChaos.sq_eval {ι : Type*} {W : ι → Ω → ℝ} (hW : IsGaussianProcess W P)
    (s : ι) : InProcessWienerChaos W P 2 (fun ω ↦ W s ω ^ 2) := by
  simpa only [sq] using InProcessWienerChaos.mul_eval hW s s

/-- Degree monotonicity for `InProcessWienerChaos`: if `q₁ ≤ q₂`, then
`C^{q₁}(W; P) ⊆ C^{q₂}(W; P)`. -/
theorem InProcessWienerChaos.mono {ι : Type*} {W : ι → Ω → ℝ} {q₁ q₂ : ℕ} {Z : Ω → ℝ}
    (hq : q₁ ≤ q₂) (hZ : InProcessWienerChaos W P q₁ Z) : InProcessWienerChaos W P q₂ Z := by
  rcases hZ with ⟨hW, hZ2, happrox⟩; refine ⟨hW, hZ2, fun ε hε ↦ ?_⟩
  obtain ⟨m, idx, Q, hQ, heLp⟩ := happrox ε hε; exact ⟨m, idx, Q, hQ.trans hq, heLp⟩

/-- Degree monotonicity for `InWienerChaos`: if `q₁ ≤ q₂`, then `C^{q₁}(P) ⊆ C^{q₂}(P)`. -/
theorem InWienerChaos.mono {q₁ q₂ : ℕ} {Z : Ω → ℝ} (hq : q₁ ≤ q₂) (hZ : InWienerChaos P q₁ Z) :
    InWienerChaos P q₂ Z := by
  rcases hZ with ⟨hP, hZ2, happrox⟩; refine ⟨hP, hZ2, fun ε hε ↦ ?_⟩
  obtain ⟨m, G, Q, hG, hQ, heLp⟩ := happrox ε hε; exact ⟨m, G, Q, hG, hQ.trans hq, heLp⟩

/-- Closure of `InProcessWienerChaos` under `P`-almost everywhere equality. -/
theorem InProcessWienerChaos.congr_ae {ι : Type*} {W : ι → Ω → ℝ} {q : ℕ} {Z Z' : Ω → ℝ}
    (hZ : InProcessWienerChaos W P q Z) (hZZ' : Z =ᵐ[P] Z') :
    InProcessWienerChaos W P q Z' := by
  rcases hZ with ⟨hW, hZ2, happrox⟩; refine ⟨hW, hZ2.ae_eq hZZ', fun ε hε ↦ ?_⟩
  obtain ⟨m, idx, Q, hQ, heLp⟩ := happrox ε hε; refine ⟨m, idx, Q, hQ, ?_⟩
  exact (eLpNorm_congr_ae (hZZ'.symm.mono fun ω hω ↦ by simp [hω])).trans_lt heLp

/-- Closure of `InWienerChaos` under `P`-almost everywhere equality. -/
theorem InWienerChaos.congr_ae {q : ℕ} {Z Z' : Ω → ℝ} (hZ : InWienerChaos P q Z)
    (hZZ' : Z =ᵐ[P] Z') : InWienerChaos P q Z' := by
  rcases hZ with ⟨hP, hZ2, happrox⟩; refine ⟨hP, hZ2.ae_eq hZZ', fun ε hε ↦ ?_⟩
  obtain ⟨m, G, Q, hG, hQ, heLp⟩ := happrox ε hε; refine ⟨m, G, Q, hG, hQ, ?_⟩
  exact (eLpNorm_congr_ae (hZZ'.symm.mono fun ω hω ↦ by simp [hω])).trans_lt heLp

/-- Closure of `InProcessWienerChaos` under addition. -/
theorem InProcessWienerChaos.add {ι : Type*} {W : ι → Ω → ℝ} {q : ℕ} {Z₁ Z₂ : Ω → ℝ}
    (h₁ : InProcessWienerChaos W P q Z₁) (h₂ : InProcessWienerChaos W P q Z₂) :
    InProcessWienerChaos W P q (Z₁ + Z₂) := by
  rcases h₁ with ⟨hW, hZ₁, ha₁⟩; rcases h₂ with ⟨_, hZ₂, ha₂⟩
  refine ⟨hW, hZ₁.add hZ₂, fun ε hε ↦ ?_⟩
  obtain ⟨m₁, idx₁, Q₁, hQ₁, heLp₁⟩ := ha₁ (ε / 2) (half_pos hε)
  obtain ⟨m₂, idx₂, Q₂, hQ₂, heLp₂⟩ := ha₂ (ε / 2) (half_pos hε)
  let idx : Fin (m₁ + m₂) → ι := Fin.append idx₁ idx₂
  let Q : MvPolynomial (Fin (m₁ + m₂)) ℝ :=
    rename (Fin.castAdd m₂) Q₁ + rename (Fin.natAdd m₁) Q₂
  have hQ : Q.totalDegree ≤ q := (totalDegree_add _ _).trans (max_le
    ((totalDegree_rename_le _ _).trans hQ₁) ((totalDegree_rename_le _ _).trans hQ₂))
  have hev : (fun ω ↦ MvPolynomial.eval (fun j ↦ W (idx j) ω) Q) =
      (fun ω ↦ MvPolynomial.eval (fun j ↦ W (idx₁ j) ω) Q₁) +
        (fun ω ↦ MvPolynomial.eval (fun j ↦ W (idx₂ j) ω) Q₂) := by
    ext ω; dsimp [Q, idx]; rw [map_add, eval_rename, eval_rename]
    have hL : (fun j ↦ W (Fin.append idx₁ idx₂ j) ω) ∘ Fin.castAdd m₂ = fun j ↦ W (idx₁ j) ω :=
      funext fun j ↦ by simp
    have hR : (fun j ↦ W (Fin.append idx₁ idx₂ j) ω) ∘ Fin.natAdd m₁ = fun j ↦ W (idx₂ j) ω :=
      funext fun j ↦ by simp
    congr 1; · exact congrArg (fun f ↦ MvPolynomial.eval f Q₁) hL
    · exact congrArg (fun f ↦ MvPolynomial.eval f Q₂) hR
  refine ⟨m₁ + m₂, idx, Q, hQ, ?_⟩; rw [hev]
  rw [show (Z₁ + Z₂ - ((fun ω ↦ MvPolynomial.eval (fun j ↦ W (idx₁ j) ω) Q₁) +
        fun ω ↦ MvPolynomial.eval (fun j ↦ W (idx₂ j) ω) Q₂)) =
      (Z₁ - fun ω ↦ MvPolynomial.eval (fun j ↦ W (idx₁ j) ω) Q₁) +
        (Z₂ - fun ω ↦ MvPolynomial.eval (fun j ↦ W (idx₂ j) ω) Q₂) by ext ω; simp; ring]
  exact (eLpNorm_add_le (μ := P) (p := 2) one_le_two).trans_lt
    ((ENNReal.add_lt_add heLp₁ heLp₂).trans_eq
      (by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]))

/-- Closure of `InProcessWienerChaos` under scalar multiplication. -/
theorem InProcessWienerChaos.const_mul {ι : Type*} {W : ι → Ω → ℝ} {q : ℕ} {Z : Ω → ℝ}
    (c : ℝ) (hZ : InProcessWienerChaos W P q Z) :
    InProcessWienerChaos W P q (fun ω ↦ c * Z ω) := by
  rcases hZ with ⟨hW, hZ2, happrox⟩
  refine ⟨hW, hZ2.const_mul c, fun ε hε ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨0, Fin.elim0, 0, by simp, ?_⟩
    rw [show ((fun ω : Ω ↦ (0 : ℝ) * Z ω) -
        fun ω : Ω ↦ MvPolynomial.eval (fun j : Fin 0 ↦ W (Fin.elim0 j) ω) 0) = 0 by
      ext ω; simp, eLpNorm_zero]; exact ENNReal.ofReal_pos.mpr hε
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨m, idx, Q, hQ, heLp⟩ := happrox (ε / |c|) (div_pos hε hc_pos)
    refine ⟨m, idx, C c * Q, (totalDegree_mul _ _).trans (by simp [hQ]), ?_⟩
    have hsub : ((fun ω ↦ c * Z ω) - fun ω ↦ MvPolynomial.eval (fun j ↦ W (idx j) ω) (C c * Q)) =
        c • (Z - fun ω ↦ MvPolynomial.eval (fun j ↦ W (idx j) ω) Q) := by
      ext ω; simp [mul_sub]
    rw [hsub, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
    have hmul :
        ENNReal.ofReal |c| * eLpNorm (Z - fun ω ↦ MvPolynomial.eval (fun j ↦ W (idx j) ω) Q) 2 P <
          ENNReal.ofReal |c| * ENNReal.ofReal (ε / |c|) :=
      (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hc_pos).ne'
        ENNReal.ofReal_ne_top).mpr heLp
    rwa [← ENNReal.ofReal_mul hc_pos.le, mul_div_cancel₀ _ hc_pos.ne'] at hmul

/-- Closure of `InProcessWienerChaos` under negation. -/
theorem InProcessWienerChaos.neg {ι : Type*} {W : ι → Ω → ℝ} {q : ℕ} {Z : Ω → ℝ}
    (hZ : InProcessWienerChaos W P q Z) : InProcessWienerChaos W P q (-Z) := by
  have heq : -Z = fun ω ↦ (-1 : ℝ) * Z ω := by ext ω; simp
  rw [heq]; exact hZ.const_mul (-1)

/-- Closure of `InProcessWienerChaos` under subtraction. -/
theorem InProcessWienerChaos.sub {ι : Type*} {W : ι → Ω → ℝ} {q : ℕ} {Z₁ Z₂ : Ω → ℝ}
    (h₁ : InProcessWienerChaos W P q Z₁) (h₂ : InProcessWienerChaos W P q Z₂) :
    InProcessWienerChaos W P q (Z₁ - Z₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Closure of `InProcessWienerChaos` under finite sums. -/
theorem InProcessWienerChaos.sum {ι κ : Type*} {W : ι → Ω → ℝ} (hW : IsGaussianProcess W P)
    (q : ℕ) (s : Finset κ) (Z : κ → Ω → ℝ)
    (hZ : ∀ k ∈ s, InProcessWienerChaos W P q (Z k)) :
    InProcessWienerChaos W P q (∑ k ∈ s, Z k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact InProcessWienerChaos.zero hW q
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (hZ k (Finset.mem_insert_self k s)).add (ih fun j hj ↦ hZ j (Finset.mem_insert_of_mem hj))

/-- **$L^2(P)$-limit closure of `InProcessWienerChaos`**: if `Zₙ ∈ C^q(W; P)` along a nontrivial
filter `l` and `eLpNorm (Zₙ - Z) 2 P → 0` then
`Z ∈ C^q(W; P)`. -/
theorem InProcessWienerChaos.of_tendsto_eLpNorm_two {ι α : Type*} {l : Filter α} [NeBot l]
    {W : ι → Ω → ℝ} {q : ℕ} {Z : Ω → ℝ} {Zseq : α → Ω → ℝ}
    (hZseq : ∀ᶠ a in l, InProcessWienerChaos W P q (Zseq a))
    (htend : Tendsto (fun a ↦ eLpNorm (Zseq a - Z) 2 P) l (𝓝 0)) :
    InProcessWienerChaos W P q Z := by
  obtain ⟨a₀, ha₀_mem, ha₀_lt⟩ := (hZseq.and ((tendsto_order.1 htend).2 1 zero_lt_one)).exists
  have hZ2 : MemLp Z 2 P := by
    rw [show Z = Zseq a₀ - (Zseq a₀ - Z) by ext ω; simp]
    exact ha₀_mem.2.1.sub (ha₀_lt.trans_le le_top)
  refine ⟨ha₀_mem.1, hZ2, fun ε hε ↦ ?_⟩
  obtain ⟨a, ha_mem, ha_lt⟩ :=
    (hZseq.and ((tendsto_order.1 htend).2 _ (ENNReal.ofReal_pos.mpr (half_pos hε)))).exists
  obtain ⟨m, idx, Q, hQ, hQa⟩ := ha_mem.2.2 (ε / 2) (half_pos hε)
  refine ⟨m, idx, Q, hQ, ?_⟩
  rw [show (Z - fun ω ↦ MvPolynomial.eval (fun j ↦ W (idx j) ω) Q) =
      (Z - Zseq a) + (Zseq a - fun ω ↦ MvPolynomial.eval (fun j ↦ W (idx j) ω) Q) by ext; simp]
  have htri := eLpNorm_add_le (μ := P) (p := 2) (f := Z - Zseq a)
    (g := Zseq a - fun ω ↦ MvPolynomial.eval (fun j ↦ W (idx j) ω) Q) one_le_two
  rw [eLpNorm_sub_comm Z (Zseq a)] at htri
  exact htri.trans_lt ((ENNReal.add_lt_add ha_lt hQa).trans_eq
    (by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]))

/-- **$L^2(P)$-limit closure of `InWienerChaos`**: if `Zₙ ∈ C^q(P)` along a nontrivial filter `l`
and `eLpNorm (Zₙ - Z) 2 P → 0` then `Z ∈ C^q(P)`. -/
theorem InWienerChaos.of_tendsto_eLpNorm_two {α : Type*} {l : Filter α} [NeBot l]
    {q : ℕ} {Z : Ω → ℝ} {Zseq : α → Ω → ℝ}
    (hZseq : ∀ᶠ a in l, InWienerChaos P q (Zseq a))
    (htend : Tendsto (fun a ↦ eLpNorm (Zseq a - Z) 2 P) l (𝓝 0)) :
    InWienerChaos P q Z := by
  obtain ⟨a₀, ha₀_mem, ha₀_lt⟩ := (hZseq.and ((tendsto_order.1 htend).2 1 zero_lt_one)).exists
  have hZ2 : MemLp Z 2 P := by
    rw [show Z = Zseq a₀ - (Zseq a₀ - Z) by ext ω; simp]
    exact ha₀_mem.2.1.sub (ha₀_lt.trans_le le_top)
  refine ⟨ha₀_mem.1, hZ2, fun ε hε ↦ ?_⟩
  obtain ⟨a, ha_mem, ha_lt⟩ :=
    (hZseq.and ((tendsto_order.1 htend).2 _ (ENNReal.ofReal_pos.mpr (half_pos hε)))).exists
  obtain ⟨m, G, Q, hG, hQ, hQa⟩ := ha_mem.2.2 (ε / 2) (half_pos hε)
  refine ⟨m, G, Q, hG, hQ, ?_⟩
  rw [show (Z - fun ω ↦ MvPolynomial.eval (G ω) Q) =
      (Z - Zseq a) + (Zseq a - fun ω ↦ MvPolynomial.eval (G ω) Q) by ext; simp]
  have htri := eLpNorm_add_le (μ := P) (p := 2) (f := Z - Zseq a)
    (g := Zseq a - fun ω ↦ MvPolynomial.eval (G ω) Q) one_le_two
  rw [eLpNorm_sub_comm Z (Zseq a)] at htri
  exact htri.trans_lt ((ENNReal.add_lt_add ha_lt hQa).trans_eq
    (by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]))

end ClosureAPI

end AffinePushforwardAndChaos

/-! ### 3. Benchmark Witnesses and Sharpness -/

section Witnesses

/-- **Positive and negative degree-separation witness**: on `(ℝ, gaussianReal 0 1)` with coordinate
process `W _ x = x`, `x ↦ x ^ 2` belongs to `InProcessWienerChaos W (gaussianReal 0 1) 2`
but does not belong to `InProcessWienerChaos W (gaussianReal 0 1) 1`. -/
theorem exists_inProcessWienerChaos_degree_two_not_one :
    Nontrivial ℝ ∧
      let W : Unit → ℝ → ℝ := fun _ x ↦ x
      InProcessWienerChaos W (gaussianReal 0 1) 2 (fun x ↦ x ^ 2) ∧
        ¬ InProcessWienerChaos W (gaussianReal 0 1) 1 (fun x ↦ x ^ 2) := by
  refine ⟨inferInstance, ?_⟩
  let W : Unit → ℝ → ℝ := fun _ x ↦ x
  have hW : IsGaussianProcess W (gaussianReal 0 1) := by
    refine ⟨fun I ↦ ?_⟩
    let L : ℝ →L[ℝ] (I → ℝ) :=
      { toFun := fun x _ ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hcomp : (fun x : ℝ ↦ I.restrict (W · x)) = L ∘ id := by ext x i; rfl
    rw [hcomp]; exact (isGaussian_gaussianReal 0 1).hasGaussianLaw_id.map L
  refine ⟨InProcessWienerChaos.sq_eval hW (), fun h1 ↦ ?_⟩
  obtain ⟨m, idx, Q, hQ_deg, heLp⟩ := h1.2.2 1 one_pos
  -- Specializing `Q : MvPolynomial (Fin m) ℝ` along `j ↦ x` yields a univariate polynomial
  -- `p : Polynomial ℝ` with `p.natDegree ≤ 1`, i.e., `x ↦ c₀ + c₁ * x`!
  let φ : MvPolynomial (Fin m) ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval (fun _ : Fin m ↦ Polynomial.X)
  let p : Polynomial ℝ := φ Q
  have hp_deg : p.natDegree ≤ 1 := by
    dsimp [p]; rw [Q.as_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    have hmon : φ (monomial s (Q.coeff s)) =
        Polynomial.C (Q.coeff s) * Polynomial.X ^ ∑ i : Fin m, s i := by
      simp [φ, aeval_monomial, Finsupp.prod_fintype, Finset.prod_pow_eq_pow_sum]
    rw [hmon]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact (by simpa [Finsupp.sum_fintype] using (le_totalDegree hs).trans hQ_deg)
  let c₀ : ℝ := p.coeff 0
  let c₁ : ℝ := p.coeff 1
  have hp_eval : ∀ x : ℝ, eval (fun j : Fin m ↦ W (idx j) x) Q = c₀ + c₁ * x := fun x ↦ by
    have hev : ∀ R : MvPolynomial (Fin m) ℝ, eval (fun _ : Fin m ↦ x) R = (φ R).eval x := by
      intro R; induction R using MvPolynomial.induction_on with
      | C r => simp [φ]
      | add a b ha hb => simp [φ, ha, hb]
      | mul_X a i ha => simp [φ, ha]
    have hlin : p = Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X := by
      ext n; rcases n with _ | _ | k
      · simp [c₀]
      · simp [c₁]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 2)]
    change eval (fun _ : Fin m ↦ x) Q = _
    rw [hev Q]; change p.eval x = _; rw [hlin]; simp
  have hdiff_mem : MemLp (fun x : ℝ ↦ x ^ 2 - (c₀ + c₁ * x)) 2 (gaussianReal 0 1) := by
    have hp_eq : (fun x : ℝ ↦ x ^ 2 - (c₀ + c₁ * x)) =
        fun x ↦ (Polynomial.X ^ 2 - (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X)).eval x :=
      by ext x; simp
    rw [hp_eq]; exact TauCeti.memLp_two_eval_gaussianReal 0 1 _
  have hsq_ge : (2 : ℝ) ≤ ∫ x : ℝ, (x ^ 2 - (c₀ + c₁ * x)) ^ 2 ∂(gaussianReal 0 1) := by
    have hid : (fun x : ℝ ↦ (x ^ 2 - (c₀ + c₁ * x)) ^ 2) =
        fun x ↦ ((x ^ 2 - 1) ^ 2 + 2 * (x ^ 2 - 1) * (1 - c₀ - c₁ * x)) +
          (1 - c₀ - c₁ * x) ^ 2 := by ext x; ring
    have hi1 : Integrable (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) (gaussianReal 0 1) :=
      ((TauCeti.memLp_two_eval_gaussianReal 0 1 (Polynomial.X ^ 2 - 1)).integrable_sq).congr
        (Eventually.of_forall fun x ↦ by simp)
    have hi2 : Integrable (fun x : ℝ ↦ 2 * (x ^ 2 - 1) * (1 - c₀ - c₁ * x)) (gaussianReal 0 1) :=
      ((TauCeti.memLp_two_eval_gaussianReal 0 1
        (2 * (Polynomial.X ^ 2 - 1) *
          (Polynomial.C (1 - c₀) - Polynomial.C c₁ * Polynomial.X))).integrable
        one_le_two).congr (Eventually.of_forall fun x ↦ by simp [sub_sub])
    have hi3 : Integrable (fun x : ℝ ↦ (1 - c₀ - c₁ * x) ^ 2) (gaussianReal 0 1) :=
      ((TauCeti.memLp_two_eval_gaussianReal 0 1
        (Polynomial.C (1 - c₀) - Polynomial.C c₁ * Polynomial.X)).integrable_sq).congr
        (Eventually.of_forall fun x ↦ by simp [sub_sub])
    have horth : ∫ x : ℝ, 2 * (x ^ 2 - 1) * (1 - c₀ - c₁ * x) ∂(gaussianReal 0 1) = 0 := by
      have hpt : (fun x : ℝ ↦ 2 * (x ^ 2 - 1) * (1 - c₀ - c₁ * x)) =
          fun x ↦ (2 * (1 - c₀)) * (Polynomial.aeval x (Polynomial.hermite 0) *
            Polynomial.aeval x (Polynomial.hermite 2)) -
          (2 * c₁) * (Polynomial.aeval x (Polynomial.hermite 1) *
            Polynomial.aeval x (Polynomial.hermite 2)) := by
        ext x; simp [Polynomial.hermite_succ]; ring
      have h02 : Integrable (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite 0) *
          Polynomial.aeval x (Polynomial.hermite 2)) (gaussianReal 0 1) :=
        ((TauCeti.memLp_two_eval_gaussianReal 0 1 (TauCeti.hermiteℝ 0)).integrable_mul
          (TauCeti.memLp_two_eval_gaussianReal 0 1 (TauCeti.hermiteℝ 2))).congr
          (Eventually.of_forall fun x ↦ by simp [TauCeti.eval_hermiteℝ])
      have h12 : Integrable (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite 1) *
          Polynomial.aeval x (Polynomial.hermite 2)) (gaussianReal 0 1) :=
        ((TauCeti.memLp_two_eval_gaussianReal 0 1 (TauCeti.hermiteℝ 1)).integrable_mul
          (TauCeti.memLp_two_eval_gaussianReal 0 1 (TauCeti.hermiteℝ 2))).congr
          (Eventually.of_forall fun x ↦ by simp [TauCeti.eval_hermiteℝ])
      rw [hpt, integral_sub (h02.const_mul _) (h12.const_mul _), integral_const_mul,
        integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal 0 2,
        TauCeti.integral_hermite_mul_hermite_gaussianReal 1 2]; simp
    have hnorm2 : ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) = 2 := by
      have hH2 : (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) = fun x ↦
          Polynomial.aeval x (Polynomial.hermite 2) *
            Polynomial.aeval x (Polynomial.hermite 2) := by
        ext x; simp [Polynomial.hermite_succ]; ring
      rw [hH2, TauCeti.integral_hermite_mul_hermite_gaussianReal]; norm_num
    have hs1 : ∫ x : ℝ, (x ^ 2 - (c₀ + c₁ * x)) ^ 2 ∂(gaussianReal 0 1) =
        (∫ x : ℝ, (x ^ 2 - 1) ^ 2 + 2 * (x ^ 2 - 1) * (1 - c₀ - c₁ * x) ∂(gaussianReal 0 1)) +
          ∫ x : ℝ, (1 - c₀ - c₁ * x) ^ 2 ∂(gaussianReal 0 1) := by
      rw [hid]; exact integral_add (hi1.add hi2) hi3
    rw [hs1, integral_add hi1 hi2, horth, hnorm2, add_zero]
    linarith [integral_nonneg (μ := gaussianReal 0 1) fun x : ℝ ↦ sq_nonneg (1 - c₀ - c₁ * x)]
  have heLp_ge : 1 ≤ eLpNorm (fun x : ℝ ↦ x ^ 2 - (c₀ + c₁ * x)) 2 (gaussianReal 0 1) := by
    have h1 : (1 : ℝ) ≤ (∫ x : ℝ, |x ^ 2 - (c₀ + c₁ * x)| ^ (2 : ℝ) ∂(gaussianReal 0 1)) ^
        ((1 : ℝ) / 2) := by
      have h1' : (1 : ℝ) ≤ ∫ x : ℝ, (x ^ 2 - (c₀ + c₁ * x)) ^ 2 ∂(gaussianReal 0 1) := by linarith
      simpa [Real.rpow_two, sq_abs] using Real.one_le_rpow h1' (by norm_num)
    have h2 : eLpNorm (fun x : ℝ ↦ x ^ 2 - (c₀ + c₁ * x)) 2 (gaussianReal 0 1) =
        ENNReal.ofReal ((∫ x : ℝ, |x ^ 2 - (c₀ + c₁ * x)| ^ (2 : ℝ) ∂(gaussianReal 0 1)) ^
          ((1 : ℝ) / 2)) := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, one_div] using
        hdiff_mem.eLpNorm_eq_integral_rpow_norm two_ne_zero (by simp)
    rw [h2, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
  have heLp' : eLpNorm (fun x : ℝ ↦ x ^ 2 - (c₀ + c₁ * x)) 2 (gaussianReal 0 1) < 1 := by
    have hsub_eq : ((fun x : ℝ ↦ x ^ 2) - fun ω ↦ eval (fun j : Fin m ↦ W (idx j) ω) Q) =
        fun x : ℝ ↦ x ^ 2 - (c₀ + c₁ * x) := by ext x; simp [hp_eval x]
    rw [hsub_eq] at heLp; simpa using heLp
  exact not_lt_of_ge heLp_ge heLp'

/-- **Tail-integrability separation witness**: on `(ℝ, gaussianReal 0 1)`, `x ↦ exp (x ^ 2 / 6)`
belongs to `L^2(gaussianReal 0 1)` yet fails to belong to `InWienerChaos (gaussianReal 0 1) q`
for every `q : ℕ`. -/
theorem exists_memLp_two_not_inWienerChaos :
    Nontrivial ℝ ∧
      MemLp (fun x : ℝ ↦ Real.exp (x ^ 2 / 6)) 2 (gaussianReal 0 1) ∧
        ∀ q : ℕ, ¬ InWienerChaos (gaussianReal 0 1) q (fun x : ℝ ↦ Real.exp (x ^ 2 / 6)) := by
  refine ⟨inferInstance, ?_, fun q hq ↦ ?_⟩
  · have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (x ^ 2 / 6)) (gaussianReal 0 1) :=
      (Real.continuous_exp.comp ((continuous_pow 2).div_const 6)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmeas,
      TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
    have hpt : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp (x ^ 2 / 6) ^ 2) =
        fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 6 : ℝ) * x ^ 2) := by
      ext x
      rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one, ← Real.exp_nat_mul,
        Nat.cast_ofNat, mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hpt]; exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 6)).const_mul _
  · have hint_half : Integrable (fun x : ℝ ↦ Real.exp (x ^ 2 / 2)) (gaussianReal 0 1) :=
      (hq.integrable_abs_rpow (r := 4) (by norm_num)).mono'
        (Real.continuous_exp.comp ((continuous_pow 2).div_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
            ← Real.exp_mul]
          exact Real.exp_le_exp.mpr (by linarith [sq_nonneg x]))
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
      at hint_half
    have hconst : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp (x ^ 2 / 2)) =
        fun _ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ := by
      ext x; rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc,
        ← Real.exp_add, show -(x ^ 2 / 2) + x ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one]
    rw [hconst, integrable_const_iff] at hint_half
    rcases hint_half with h0 | hfin
    · exact (by positivity : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0) h0
    · exact absurd hfin.measure_univ_lt_top (by simp)

/-- **Order-dependence sharpness witness**: on `(Fin q → ℝ, γ^(Fin q))`, the `q`-th chaos
product `Z_q(x) = ∏ i, x i` belongs to `wienerChaosSubmodule (Fin q) q` (and hence
`inhomogWienerChaosSubmodule (Fin q) q`) with unit `L²` norm and `L⁴` norm `3 ^ (q / 4)`,
showing that no dimension- and order-independent hypercontractivity constant can exist. -/
theorem norm_l4_prod_coord_pi_gaussianReal (q : ℕ) :
    let Z : (Fin q → ℝ) → ℝ := fun x ↦ ∏ i : Fin q, x i
    (eval_mvPolynomial_memLp_pi_gaussianReal (∏ i : Fin q, X i) (by simp)).toLp
        (fun x ↦ eval x (∏ i : Fin q, X i)) ∈ wienerChaosSubmodule (Fin q) q ∧
      (∫ x : Fin q → ℝ, |Z x| ^ (2 : ℝ) ∂γ[Fin q]) ^ ((1 : ℝ) / 2) = 1 ∧
      (∫ x : Fin q → ℝ, |Z x| ^ (4 : ℝ) ∂γ[Fin q]) ^ ((1 : ℝ) / 4) = (3 : ℝ) ^ ((q : ℝ) / 4) := by
  intro Z
  let a : Fin q → ℕ := fun _ ↦ 1
  have ha_mem : a ∈ multiIndexFiber (Fin q) q := by simp [a]
  have hmem : (eval_mvPolynomial_memLp_pi_gaussianReal (∏ i : Fin q, X i) (by simp)).toLp
      (fun x ↦ eval x (∏ i : Fin q, X i)) = TauCeti.gaussianHermitePiBasis ℝ (Fin q) a := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp
        (eval_mvPolynomial_memLp_pi_gaussianReal (∏ i : Fin q, X i) (by simp : (2 : ℝ≥0∞) ≠ ∞)),
      TauCeti.coeFn_gaussianHermitePiBasis ℝ (Fin q) a] with x h1 h2
    rw [h1, h2]
    simp only [map_prod, eval_X, Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; simp [a]
  refine ⟨hmem ▸ gaussianHermitePiBasis_mem_wienerChaosSubmodule ha_mem, ?_, ?_⟩
  · have hprod : (fun x : Fin q → ℝ ↦ |Z x| ^ (2 : ℝ)) = fun x ↦ ∏ i : Fin q, x i ^ 2 := by
      ext x; dsimp [Z]; rw [Real.rpow_two, sq_abs, Finset.prod_pow]
    rw [hprod, integral_fintype_prod_eq_pow (f := fun t : ℝ ↦ t ^ 2),
      TauCeti.Probability.integral_sq_gaussianReal]; simp
  · have hprod : (fun x : Fin q → ℝ ↦ |Z x| ^ (4 : ℝ)) = fun x ↦ ∏ i : Fin q, x i ^ 4 := by
      ext x; dsimp [Z]
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul, Finset.prod_pow]
    have h4 : ∫ t : ℝ, t ^ 4 ∂(gaussianReal 0 1) = 3 := by
      have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 2
      simpa [Nat.doubleFactorial] using h
    rw [hprod, integral_fintype_prod_eq_pow (f := fun t : ℝ ↦ t ^ 4), h4, Fintype.card_fin,
      ← Real.rpow_natCast (3 : ℝ) q, ← Real.rpow_mul (by norm_num)]
    congr 1; ring

end Witnesses

end ProbabilityTheory
