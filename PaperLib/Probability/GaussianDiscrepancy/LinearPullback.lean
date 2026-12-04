module

public import PaperLib.Combinatorics.Discrepancy.SetSystem
public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.GaussianDiscrepancy.GaussianScaling

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Gaussian Linear-Combination Pullbacks, Norm-Expanding Subspaces, and Gluskin–Giannopoulos

Building on `PaperLib.Probability.GaussianDiscrepancy.GaussianScaling`, this module establishes:

1. **Spectral Gaussian linear-map pullback (`ProbabilityTheory.stdGaussian_contraction_preimage_ge`,
   `ProbabilityTheory.stdGaussian_subspace_linearImage_ge`,
   `ProbabilityTheory.stdGaussian_linearCombo_preimage_ge`)**: diagonalizing $L \circ L^\dagger$ on
   the target inner product space yields both the contraction preimage inequality
   $\gamma_W(L^{-1}(K_0)) \ge \gamma_H(K_0)$ (hence norm-expanding subspace monotonicity
   $\gamma_{F(H)}(F(K \cap H)) \ge \gamma_H(K \cap H)$) and Rothvoss's linear-combination pullback
   bound $\gamma_m(\{x \in \mathbb{R}^m : \sum_{i=1}^m x_i v_i \in K\}) \ge
   \gamma_E(K) \exp(-\sum_{i=1}^m \|v_i\|^2) \ge \gamma_E(K) e^{-\beta m}$.
2. **Symmetric Gaussian shift lower bound and Gluskin–Giannopoulos partial-sign theorem
   (`ProbabilityTheory.stdGaussian_vadd_ge_exp_neg_norm_sq_div_two`,
   `ProbabilityTheory.exists_partialSignVector_mem_two_smul`)**: combining the symmetric-body shift
   inequality $\gamma_E(w + K) \ge e^{-\|w\|^2 / 2} \gamma_E(K)$, tangent-line Jensen averaging on
   the hypercube, and McDiarmid antipodal concentration yields a partial sign vector
   $y \in \{-1, 0, 1\}^m$ with $|\mathrm{supp}(y)| \ge m / 2$ and $\sum_{i=1}^m y_i v_i \in 2 K$
   whenever $\gamma_E(K) \ge e^{-\delta m}$, $\|v_i\| \le \delta$, and $0 < \delta \le 1 / 9$.

## Main declarations

- `ProbabilityTheory.stdGaussian_contraction_preimage_ge`,
  `ProbabilityTheory.stdGaussian_subspace_linearImage_ge`: Gaussian measure monotonicity under
  linear contractions and norm-expanding subspace maps.
- `ProbabilityTheory.linearComboCLM`,
  `ProbabilityTheory.stdGaussian_linearCombo_preimage_ge_exp_sum`,
  `ProbabilityTheory.stdGaussian_linearCombo_preimage_ge`: Gaussian measure of linear-combination
  pullbacks $Q = \{x \in \mathbb{R}^m : \sum_{i=1}^m x_i v_i \in K\}$.
- `ProbabilityTheory.stdGaussian_vadd_ge_exp_neg_norm_sq_div_two`: symmetric Gaussian shift lower
  bound $\gamma_E(w + K) \ge e^{-\|w\|^2 / 2} \gamma_E(K)$.
- `ProbabilityTheory.exists_partialSignVector_mem_two_smul`: Gluskin–Giannopoulos partial-sign
  pigeonhole theorem.
-/

public section

noncomputable section

open Discrepancy Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Section 1: Spectral Gaussian Linear-Map Pullback and Norm-Expanding Subspaces -/

section SpectralPullback

/-- Master spectral pullback identity: for any linear map $L \colon W \to_{\mathbb{R}} H$ between
finite-dimensional real inner product spaces, pushing `stdGaussian W` forward along $L$ equals
pushing `stdGaussian (EuclideanSpace ℝ (Fin d))` along $b^{-1} \circ \mathrm{diagScale}(\sigma)$,
where $b$ is an orthonormal eigenbasis of $L \circ L^\dagger$ with eigenvalues $\mu_j = \sigma_j^2$.
Consequently $\gamma_W(L^{-1}(K_0)) \ge (\prod_j \max(1, \sigma_j))^{-1} \gamma_H(K_0)$. -/
private lemma stdGaussian_linearMap_preimage_spectral_ge {W H : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (L : W →ₗ[ℝ] H) {K₀ : Set H} (hK_meas : MeasurableSet K₀)
    (hK_conv : Convex ℝ K₀) (hK_sym : ∀ x ∈ K₀, -x ∈ K₀) :
    let d := Module.finrank ℝ H
    let T : H →ₗ[ℝ] H := L.comp (LinearMap.adjoint L)
    have hT : T.IsSymmetric := fun x y ↦ by
      dsimp [T]; rw [← LinearMap.adjoint_inner_right L, LinearMap.adjoint_inner_left L]
    (∏ j : Fin d, max 1 √(hT.eigenvalues rfl j))⁻¹ * (stdGaussian H).real K₀ ≤
      (stdGaussian W).real (L ⁻¹' K₀) ∧
    (∀ j : Fin d,
      hT.eigenvalues rfl j = ‖LinearMap.adjoint L (hT.eigenvectorBasis rfl j)‖ ^ 2) := by
  let d := Module.finrank ℝ H
  let T : H →ₗ[ℝ] H := L.comp (LinearMap.adjoint L)
  have hT : T.IsSymmetric := fun x y ↦ by
    dsimp [T]; rw [← LinearMap.adjoint_inner_right L, LinearMap.adjoint_inner_left L]
  let b : OrthonormalBasis (Fin d) ℝ H := hT.eigenvectorBasis rfl
  let μ : Fin d → ℝ := hT.eigenvalues rfl
  have hμ_eq : ∀ j : Fin d, μ j = ‖LinearMap.adjoint L (b j)‖ ^ 2 := fun j ↦ by
    have heig : T (b j) = μ j • b j := by simp [b, μ]
    have hin : ⟪T (b j), b j⟫ = μ j := by
      rw [heig, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        b.orthonormal.1 j, one_pow, mul_one]
    have hadj : ⟪T (b j), b j⟫ = ‖LinearMap.adjoint L (b j)‖ ^ 2 := by
      change ⟪L (LinearMap.adjoint L (b j)), b j⟫ = _
      rw [← LinearMap.adjoint_inner_right L, real_inner_self_eq_norm_sq]
    exact hin.symm.trans hadj
  let σ : Fin d → ℝ := fun j ↦ √(μ j)
  have hσ_sq : ∀ j : Fin d, σ j ^ 2 = μ j := fun j ↦
    Real.sq_sqrt (by rw [hμ_eq j]; positivity)
  let L_clm : W →L[ℝ] H := L.toContinuousLinearMap
  let M_clm : EuclideanSpace ℝ (Fin d) →L[ℝ] H :=
    b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp (diagScale σ)
  have hmap_eq : (stdGaussian W).map L_clm =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map M_clm := by
    apply Measure.ext_of_charFun
    funext t
    have hL_char : charFun ((stdGaussian W).map L_clm) t =
        Complex.exp (-((‖LinearMap.adjoint L t‖ : ℂ) ^ 2) / 2) := by
      calc charFun ((stdGaussian W).map L_clm) t
          = charFun (stdGaussian W) (LinearMap.adjoint L t) := by
              rw [charFun_apply, charFun_apply,
                integral_map L_clm.continuous.aemeasurable (by fun_prop)]
              refine integral_congr_ae (.of_forall fun w ↦ ?_)
              change Complex.exp (↑⟪L w, t⟫ * Complex.I) = _
              rw [← LinearMap.adjoint_inner_right L]
        _ = Complex.exp (-((‖LinearMap.adjoint L t‖ : ℂ) ^ 2) / 2) := by
              rw [charFun_stdGaussian]
    have hM_char : charFun ((stdGaussian (EuclideanSpace ℝ (Fin d))).map M_clm) t =
        Complex.exp (-((‖diagScale σ (b.repr t)‖ : ℂ) ^ 2) / 2) := by
      calc charFun ((stdGaussian (EuclideanSpace ℝ (Fin d))).map M_clm) t
          = charFun (stdGaussian (EuclideanSpace ℝ (Fin d))) (diagScale σ (b.repr t)) := by
              rw [charFun_apply, charFun_apply,
                integral_map M_clm.continuous.aemeasurable (by fun_prop)]
              refine integral_congr_ae (.of_forall fun y ↦ ?_)
              dsimp only [M_clm, ContinuousLinearMap.comp_apply,
                LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
              have h1 : ⟪b.repr.symm (diagScale σ y), t⟫ = ⟪diagScale σ y, b.repr t⟫ :=
                b.repr.symm.inner_map_eq_flip (diagScale σ y) t
              have h2 : ⟪diagScale σ y, b.repr t⟫ = ⟪y, diagScale σ (b.repr t)⟫ := by
                simp only [PiLp.inner_apply, diagScale_apply, RCLike.inner_apply,
                  RCLike.conj_to_real]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
              rw [h1, h2]
        _ = Complex.exp (-((‖diagScale σ (b.repr t)‖ : ℂ) ^ 2) / 2) := by
              rw [charFun_stdGaussian]
    have hnorm_eq : ‖LinearMap.adjoint L t‖ ^ 2 = ‖diagScale σ (b.repr t)‖ ^ 2 := by
      have hlhs : ‖LinearMap.adjoint L t‖ ^ 2 = ⟪T t, t⟫ := by
        dsimp [T]; rw [← LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
      have hTt : b.repr (T t) = WithLp.toLp 2 (fun j ↦ μ j * (b.repr t).ofLp j) := by
        ext j
        simpa [b, μ] using hT.eigenvectorBasis_apply_self_apply rfl t j
      have hrhs : ⟪T t, t⟫ = ‖diagScale σ (b.repr t)‖ ^ 2 := by
        rw [← b.repr.inner_map_map (T t) t, hTt, PiLp.inner_apply,
          EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [diagScale_apply, RCLike.inner_apply, RCLike.conj_to_real, Real.norm_eq_abs,
          sq_abs, mul_pow, hσ_sq j]
        ring
      exact hlhs.trans hrhs
    have hnormC : (‖LinearMap.adjoint L t‖ : ℂ) ^ 2 = (‖diagScale σ (b.repr t)‖ : ℂ) ^ 2 := by
      exact_mod_cast hnorm_eq
    rw [hL_char, hM_char, hnormC]
  refine ⟨?_, hμ_eq⟩
  let K₁ : Set (EuclideanSpace ℝ (Fin d)) := b.repr.symm ⁻¹' K₀
  have hK₁_meas : MeasurableSet K₁ := hK_meas.preimage b.repr.symm.continuous.measurable
  have hK₁_conv : Convex ℝ K₁ := hK_conv.linear_preimage b.repr.symm.toLinearMap
  have hK₁_sym : ∀ y ∈ K₁, -y ∈ K₁ := fun y hy ↦ by
    change b.repr.symm (-y) ∈ K₀; rw [map_neg]; exact hK_sym _ hy
  have hK₁_gauss : (stdGaussian (EuclideanSpace ℝ (Fin d))).real K₁ = (stdGaussian H).real K₀ := by
    rw [← map_linearIsometryEquiv_stdGaussian b.repr.symm]
    simp [K₁, measureReal_def, Measure.map_apply b.repr.symm.continuous.measurable hK_meas]
  have hpull : (stdGaussian W).real (L ⁻¹' K₀) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (diagScale σ ⁻¹' K₁) := by
    have h1 : (stdGaussian W).real (L ⁻¹' K₀) = ((stdGaussian W).map L_clm).real K₀ := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply L_clm.continuous.measurable hK_meas]
      rfl
    have h2 : ((stdGaussian (EuclideanSpace ℝ (Fin d))).map M_clm).real K₀ =
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real (diagScale σ ⁻¹' K₁) := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply M_clm.continuous.measurable hK_meas]
      rfl
    rw [h1, hmap_eq, h2]
  have hdiag := stdGaussian_diagScale_preimage_ge hK₁_meas hK₁_conv hK₁_sym σ
  have habs : (∏ j : Fin d, max 1 |σ j|) = ∏ j : Fin d, max 1 √(μ j) :=
    Finset.prod_congr rfl fun j _ ↦ by dsimp [σ]; rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hpull, ← hK₁_gauss, ← habs]
  exact hdiag

/-- **Gaussian Contraction Preimage Inequality**: if $L \colon W \to_{\mathbb{R}} H$ is a linear
contraction ($\|L w\| \le \|w\|$ for all $w \in W$) and $K_0 \subseteq H$ is Borel-measurable,
convex, and origin-symmetric, then $\gamma_W(L^{-1}(K_0)) \ge \gamma_H(K_0)$. -/
theorem stdGaussian_contraction_preimage_ge {W H : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (L : W →ₗ[ℝ] H) (hL : ∀ w : W, ‖L w‖ ≤ ‖w‖)
    {K₀ : Set H} (hK_meas : MeasurableSet K₀)
    (hK_conv : Convex ℝ K₀) (hK_sym : ∀ x ∈ K₀, -x ∈ K₀) :
    (stdGaussian H).real K₀ ≤ (stdGaussian W).real (L ⁻¹' K₀) := by
  have hspec := stdGaussian_linearMap_preimage_spectral_ge L hK_meas hK_conv hK_sym
  dsimp only at hspec
  obtain ⟨hle, hμ⟩ := hspec
  have hadj_le : ∀ h : H, ‖LinearMap.adjoint L h‖ ≤ ‖h‖ := fun h ↦ by
    rcases eq_or_ne (LinearMap.adjoint L h) 0 with h0 | hne
    · rw [h0, norm_zero]; exact norm_nonneg h
    · have hp : 0 < ‖LinearMap.adjoint L h‖ := norm_pos_iff.mpr hne
      have hsq : ‖LinearMap.adjoint L h‖ ^ 2 ≤ ‖h‖ * ‖LinearMap.adjoint L h‖ := by
        calc ‖LinearMap.adjoint L h‖ ^ 2
            = ⟪LinearMap.adjoint L h, LinearMap.adjoint L h⟫ :=
              (real_inner_self_eq_norm_sq _).symm
          _ = ⟪h, L (LinearMap.adjoint L h)⟫ :=
              LinearMap.adjoint_inner_left L (LinearMap.adjoint L h) h
          _ ≤ ‖h‖ * ‖L (LinearMap.adjoint L h)‖ := real_inner_le_norm _ _
          _ ≤ ‖h‖ * ‖LinearMap.adjoint L h‖ :=
              mul_le_mul_of_nonneg_left (hL _) (norm_nonneg h)
      nlinarith
  let T : H →ₗ[ℝ] H := L.comp (LinearMap.adjoint L)
  have hT : T.IsSymmetric := fun x y ↦ by
    dsimp [T]; rw [← LinearMap.adjoint_inner_right L, LinearMap.adjoint_inner_left L]
  have hprod_one : (∏ j : Fin (Module.finrank ℝ H), max 1 √(hT.eigenvalues rfl j)) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ max_eq_left ?_
    rw [hμ j, Real.sqrt_sq (norm_nonneg _)]
    exact (hadj_le _).trans (hT.eigenvectorBasis rfl |>.orthonormal.1 j).le
  simpa [hprod_one] using hle

/-- **Norm-Expanding Subspace Gaussian Monotonicity**: if $H \subseteq E$ is a linear subspace,
$F \colon E \to_{\mathbb{R}} E$ satisfies $\|F v\| \ge \|v\|$ for all $v \in H$, and
$K \subseteq E$ is Borel-measurable, convex, and origin-symmetric, then
$\gamma_{F(H)}(F(K \cap H)) \ge \gamma_H(K \cap H)$. -/
theorem stdGaussian_subspace_linearImage_ge {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (H : Submodule ℝ E) (F : E →ₗ[ℝ] E) (hF : ∀ v ∈ H, ‖v‖ ≤ ‖F v‖)
    {K : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) :
    (stdGaussian H).real ((Subtype.val : H → E) ⁻¹' K) ≤
      (stdGaussian (Submodule.map F H)).real
        ((Subtype.val : Submodule.map F H → E) ⁻¹' (F '' (K ∩ H))) := by
  let W : Submodule ℝ E := Submodule.map F H
  let FH : H →ₗ[ℝ] W :=
    { toFun := fun v ↦ ⟨F v.1, ⟨v.1, v.2, rfl⟩⟩
      map_add' := fun u v ↦ Subtype.ext (map_add F u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smul F c v.1) }
  have hFH_inj : Function.Injective FH := fun u v huv ↦ by
    have h0 : F (u.1 - v.1) = 0 := by
      have heq : F u.1 = F v.1 := congrArg Subtype.val huv
      rw [map_sub, heq, sub_self]
    have hnorm0 : ‖u.1 - v.1‖ ≤ 0 :=
      (hF (u.1 - v.1) (H.sub_mem u.2 v.2)).trans_eq (by rw [h0, norm_zero])
    exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0))
  have hFH_surj : Function.Surjective FH := fun w ↦ by
    obtain ⟨v, hvH, hv_eq⟩ := w.2
    exact ⟨⟨v, hvH⟩, Subtype.ext hv_eq⟩
  let eF : H ≃ₗ[ℝ] W := LinearEquiv.ofBijective FH ⟨hFH_inj, hFH_surj⟩
  let G : W →ₗ[ℝ] H := eF.symm.toLinearMap
  have hG_norm : ∀ w : W, ‖G w‖ ≤ ‖w‖ := fun w ↦ by
    have hw_eq : FH (G w) = w := eF.apply_symm_apply w
    have hval : F (G w).1 = w.1 := congrArg Subtype.val hw_eq
    calc ‖G w‖ = ‖(G w).1‖ := rfl
      _ ≤ ‖F (G w).1‖ := hF (G w).1 (G w).2
      _ = ‖w‖ := by rw [hval]; rfl
  let K₀ : Set H := (Subtype.val : H → E) ⁻¹' K
  have hK₀_meas : MeasurableSet K₀ := hK_meas.preimage continuous_subtype_val.measurable
  have hK₀_conv : Convex ℝ K₀ := hK_conv.linear_preimage H.subtype
  have hK₀_sym : ∀ v ∈ K₀, -v ∈ K₀ := fun v hv ↦ hK_sym v.1 hv
  have hset_eq : (Subtype.val : W → E) ⁻¹' (F '' (K ∩ H)) = G ⁻¹' K₀ := by
    ext w
    constructor
    · rintro ⟨u, ⟨huK, huH⟩, hu_eq⟩
      have heq : FH ⟨u, huH⟩ = w := Subtype.ext hu_eq
      have hGw : G w = ⟨u, huH⟩ := by
        simpa [G] using (eF.symm_apply_eq.mpr heq.symm)
      change (G w).1 ∈ K
      rw [hGw]; exact huK
    · intro hw
      refine ⟨(G w).1, ⟨hw, (G w).2⟩, ?_⟩
      exact congrArg Subtype.val (eF.apply_symm_apply w)
  rw [hset_eq]
  exact stdGaussian_contraction_preimage_ge G hG_norm hK₀_meas hK₀_conv hK₀_sym

/-- Continuous linear map $x \mapsto \sum_{i=1}^m x_i v_i$ on `EuclideanSpace ℝ (Fin m)`. -/
def linearComboCLM {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin m → E) : EuclideanSpace ℝ (Fin m) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ∑ i : Fin m, x.ofLp i • v i
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [mul_smul, Finset.smul_sum] }

/-- Evaluation of `linearComboCLM v x` as $\sum_{i=1}^m x_i v_i$. -/
@[simp]
theorem linearComboCLM_apply {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin m → E) (x : EuclideanSpace ℝ (Fin m)) :
    linearComboCLM v x = ∑ i : Fin m, x.ofLp i • v i := by rfl

/-- **Gaussian Linear-Combination Pullback Bound (Sharp Sum-of-Norms Form)**:
for any Borel-measurable convex origin-symmetric set $K \subseteq E$ and $v_1, \dots, v_m \in E$,
$\gamma_m(\{x \in \mathbb{R}^m : \sum_{i=1}^m x_i v_i \in K\}) \ge
\gamma_E(K) \exp(-\sum_{i=1}^m \|v_i\|^2)$. -/
theorem stdGaussian_linearCombo_preimage_ge_exp_sum {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (v : Fin m → E) :
    (stdGaussian E).real K * Real.exp (-∑ i : Fin m, ‖v i‖ ^ 2) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin m))).real (linearComboCLM v ⁻¹' K) := by
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E := (linearComboCLM v).toLinearMap
  obtain ⟨hle, hμ⟩ := stdGaussian_linearMap_preimage_spectral_ge L hK_meas hK_conv hK_sym
  let d := Module.finrank ℝ E
  let T : E →ₗ[ℝ] E := L.comp (LinearMap.adjoint L)
  have hT : T.IsSymmetric := fun x y ↦ by
    dsimp [T]; rw [← LinearMap.adjoint_inner_right L, LinearMap.adjoint_inner_left L]
  let b : OrthonormalBasis (Fin d) ℝ E := hT.eigenvectorBasis rfl
  have hadj_apply : ∀ h : E,
      LinearMap.adjoint L h = WithLp.toLp 2 (fun i : Fin m ↦ ⟪v i, h⟫) := fun h ↦ by
    apply ext_inner_left ℝ
    intro x
    rw [LinearMap.adjoint_inner_right L]
    change ⟪linearComboCLM v x, h⟫ = _
    rw [linearComboCLM_apply, sum_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [inner_smul_left, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  have hsum_eig : ∑ j : Fin d, hT.eigenvalues rfl j = ∑ i : Fin m, ‖v i‖ ^ 2 := by
    calc ∑ j : Fin d, hT.eigenvalues rfl j
        = ∑ j : Fin d, ‖LinearMap.adjoint L (b j)‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ hμ j
      _ = ∑ j : Fin d, ∑ i : Fin m, ⟪v i, b j⟫ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hadj_apply (b j), EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs, sq_abs]
      _ = ∑ i : Fin m, ∑ j : Fin d, ⟪b j, v i⟫ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_comm]
      _ = ∑ i : Fin m, ‖v i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hparseval := b.sum_sq_inner_right (v i)
          simpa using hparseval
  have hprod_le : (∏ j : Fin d, max 1 √(hT.eigenvalues rfl j)) ≤
      Real.exp (∑ i : Fin m, ‖v i‖ ^ 2) := by
    calc (∏ j : Fin d, max 1 √(hT.eigenvalues rfl j))
        ≤ ∏ j : Fin d, Real.exp (hT.eigenvalues rfl j) := by
          gcongr with j _
          set a : ℝ := hT.eigenvalues rfl j
          have ha : 0 ≤ a := by dsimp [a]; rw [hμ j]; positivity
          have hmax_le : max 1 √a ≤ a + 1 := by
            refine max_le (by linarith) ?_
            have hsq : (√a - 1 / 2) ^ 2 ≥ 0 := sq_nonneg _
            nlinarith [Real.sq_sqrt ha]
          exact hmax_le.trans (Real.add_one_le_exp a)
      _ = Real.exp (∑ j : Fin d, hT.eigenvalues rfl j) := (Real.exp_sum _ _).symm
      _ = Real.exp (∑ i : Fin m, ‖v i‖ ^ 2) := by rw [hsum_eig]
  have hinv_ge : Real.exp (-∑ i : Fin m, ‖v i‖ ^ 2) ≤
      (∏ j : Fin d, max 1 √(hT.eigenvalues rfl j))⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Finset.prod_pos fun _ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
      hprod_le
  calc (stdGaussian E).real K * Real.exp (-∑ i : Fin m, ‖v i‖ ^ 2)
      = Real.exp (-∑ i : Fin m, ‖v i‖ ^ 2) * (stdGaussian E).real K := mul_comm _ _
    _ ≤ (∏ j : Fin d, max 1 √(hT.eigenvalues rfl j))⁻¹ * (stdGaussian E).real K :=
        mul_le_mul_of_nonneg_right hinv_ge measureReal_nonneg
    _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin m))).real (linearComboCLM v ⁻¹' K) := hle

/-- **Gaussian Linear-Combination Pullback Bound ($\beta m$ Form)**:
if $\|v_i\|^2 \le \beta$ for all $i \in \{1, \dots, m\}$ and $K \subseteq E$ is Borel-measurable,
convex, and origin-symmetric, then
$\gamma_m(\{x \in \mathbb{R}^m : \sum_{i=1}^m x_i v_i \in K\}) \ge \gamma_E(K) e^{-\beta m}$. -/
theorem stdGaussian_linearCombo_preimage_ge {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (v : Fin m → E) {β : ℝ}
    (hv : ∀ i : Fin m, ‖v i‖ ^ 2 ≤ β) :
    (stdGaussian E).real K * Real.exp (-β * (m : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin m))).real (linearComboCLM v ⁻¹' K) := by
  have hsum : ∑ i : Fin m, ‖v i‖ ^ 2 ≤ β * (m : ℝ) := by
    calc ∑ i : Fin m, ‖v i‖ ^ 2 ≤ ∑ _i : Fin m, β := Finset.sum_le_sum fun i _ ↦ hv i
      _ = β * (m : ℝ) := by simp [mul_comm]
  have hexp : Real.exp (-β * (m : ℝ)) ≤ Real.exp (-∑ i : Fin m, ‖v i‖ ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left hexp measureReal_nonneg).trans
    (stdGaussian_linearCombo_preimage_ge_exp_sum hK_meas hK_conv hK_sym v)

end SpectralPullback

/-! ### Section 2: Symmetric Gaussian Shift and Gluskin–Giannopoulos Theorem -/

section GluskinGiannopoulos

/-- **Symmetric Gaussian Shift Lower Bound**: for every Borel-measurable origin-symmetric set
$K \subseteq E$ and shift vector $w \in E$,
$\gamma_E((w + \cdot)^{-1}(K)) \ge e^{-\|w\|^2 / 2} \gamma_E(K)$. -/
theorem stdGaussian_vadd_ge_exp_neg_norm_sq_div_two {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_meas : MeasurableSet K) (hK_sym : ∀ x ∈ K, -x ∈ K) (w : E) :
    Real.exp (-‖w‖ ^ 2 / 2) * (stdGaussian E).real K ≤
      (stdGaussian E).real ((w + ·) ⁻¹' K) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set u : E := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hwn,
        inv_mul_cancel₀ hwn.ne']
    have hw_eq : w = ‖w‖ • u := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
    let L := ℝ ∙ u
    let ψ : ℝ × Lᗮ → E := fun q ↦ q.1 • u + (q.2 : E)
    have hψ_cont : Continuous ψ :=
      (continuous_fst.smul continuous_const).add (continuous_subtype_val.comp continuous_snd)
    have hψ_map : ((gaussianReal 0 1).prod (stdGaussian Lᗮ)).map ψ = stdGaussian E :=
      map_unitLine_prod_stdGaussian hu
    let s' : Set (ℝ × Lᗮ) := ψ ⁻¹' K
    have hs'_meas : MeasurableSet s' := hK_meas.preimage hψ_cont.measurable
    let f : ℝ → ℝ≥0∞ := fun t ↦ (stdGaussian Lᗮ) (Prod.mk t ⁻¹' s')
    have hf_meas : Measurable f := measurable_measure_prodMk_left hs'_meas
    have hf_even : ∀ t : ℝ, f (-t) = f t := fun t ↦ by
      have hset : Prod.mk (-t) ⁻¹' s' = -(Prod.mk t ⁻¹' s') := by
        ext y
        simp only [mem_preimage, Set.mem_neg, s', ψ]
        constructor <;> intro h
        · have hneg := hK_sym _ h
          simpa [neg_smul, neg_add_rev, add_comm] using hneg
        · have hneg := hK_sym _ h
          simpa [neg_smul, neg_add_rev, add_comm] using hneg
      dsimp only [f]; rw [hset, Measure.measure_neg]
    have hK_int : (stdGaussian E) K = ∫⁻ t : ℝ, f t ∂gaussianReal 0 1 := by
      rw [← hψ_map, Measure.map_apply hψ_cont.measurable hK_meas, Measure.prod_apply hs'_meas]
    have hKw_int : (stdGaussian E) ((w + ·) ⁻¹' K) =
        ∫⁻ t : ℝ, (f ∘ (· + ‖w‖)) t ∂gaussianReal 0 1 := by
      have hpre : ψ ⁻¹' ((w + ·) ⁻¹' K) = (fun q : ℝ × Lᗮ ↦ (q.1 + ‖w‖, q.2)) ⁻¹' s' := by
        ext q
        change w + (q.1 • u + (q.2 : E)) ∈ K ↔ (q.1 + ‖w‖) • u + (q.2 : E) ∈ K
        exact Iff.of_eq (congrArg (· ∈ K) (by nth_rw 1 [hw_eq]; rw [add_smul]; module))
      have hm_sh : Measurable (fun q : ℝ × Lᗮ ↦ (q.1 + ‖w‖, q.2)) :=
        (measurable_fst.add_const ‖w‖).prodMk measurable_snd
      rw [← hψ_map, Measure.map_apply hψ_cont.measurable
        (hK_meas.preimage (measurable_const_add w)), hpre,
        Measure.prod_apply (hs'_meas.preimage hm_sh)]
      refine lintegral_congr fun t ↦ ?_
      rfl
    -- Exactly the same 1D cosh lintegral calculation on `f`:
    set r : ℝ := ‖w‖
    have hcosh : ∀ t : ℝ,
        2 * Real.exp (-r ^ 2 / 2) * gaussianPDFReal 0 1 t ≤
          gaussianPDFReal 0 1 (t - r) + gaussianPDFReal 0 1 (-t - r) := fun t ↦ by
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      have hsum_ge2 : 2 ≤ Real.exp (r * t) + Real.exp (-(r * t)) := by
        have hsq : 0 ≤ (Real.exp (r * t) - 1) ^ 2 := sq_nonneg _
        have hmul : Real.exp (r * t) * Real.exp (-(r * t)) = 1 := by
          rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (r * t)]
      have he1 : -(t - r) ^ 2 / 2 = -r ^ 2 / 2 + (-t ^ 2 / 2) + r * t := by ring
      have he2 : -(-t - r) ^ 2 / 2 = -r ^ 2 / 2 + (-t ^ 2 / 2) + -(r * t) := by ring
      rw [he1, he2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
      have hc : 0 ≤ (√(2 * π))⁻¹ * (Real.exp (-r ^ 2 / 2) * Real.exp (-t ^ 2 / 2)) := by positivity
      calc 2 * Real.exp (-r ^ 2 / 2) * ((√(2 * π))⁻¹ * Real.exp (-t ^ 2 / 2))
          = ((√(2 * π))⁻¹ * (Real.exp (-r ^ 2 / 2) * Real.exp (-t ^ 2 / 2))) * 2 := by ring
        _ ≤ ((√(2 * π))⁻¹ * (Real.exp (-r ^ 2 / 2) * Real.exp (-t ^ 2 / 2))) *
              (Real.exp (r * t) + Real.exp (-(r * t))) := mul_le_mul_of_nonneg_left hsum_ge2 hc
        _ = _ := by ring
    have hshift1 : ∫⁻ t : ℝ, (f ∘ (· + r)) t ∂gaussianReal 0 1 =
        ∫⁻ s_1 : ℝ, gaussianPDF 0 1 (s_1 - r) * f s_1 ∂volume := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
          (hf_meas.comp (measurable_add_const r))]
      have htr := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun s_1 : ℝ ↦ gaussianPDF 0 1 (s_1 - r) * f s_1) r
      simpa [add_sub_cancel_right] using htr
    have hshift2 : ∫⁻ s_1 : ℝ, gaussianPDF 0 1 (s_1 - r) * f s_1 ∂volume =
        ∫⁻ s_1 : ℝ, gaussianPDF 0 1 (-s_1 - r) * f s_1 ∂volume := by
      have hhaar := Measure.map_addHaar_smul (volume : Measure ℝ) (r := (-1 : ℝ)) (by norm_num)
      simp only [Module.finrank_self, pow_one] at hhaar
      have h1 : ENNReal.ofReal |(-1 : ℝ)⁻¹| = 1 := by norm_num
      rw [h1, one_smul] at hhaar
      let g : ℝ → ℝ≥0∞ := fun s_1 ↦ gaussianPDF 0 1 (s_1 - r) * f s_1
      have hg_meas : Measurable g :=
        ((measurable_gaussianPDF 0 1).comp (measurable_id.sub_const r)).mul hf_meas
      calc ∫⁻ s_1 : ℝ, g s_1 ∂volume
          = ∫⁻ s_1 : ℝ, g s_1 ∂(volume.map ((-1 : ℝ) • ·)) := by rw [hhaar]
        _ = ∫⁻ s_1 : ℝ, g ((-1 : ℝ) • s_1) ∂volume :=
            lintegral_map hg_meas (measurable_const_smul (-1 : ℝ))
        _ = ∫⁻ s_1 : ℝ, gaussianPDF 0 1 (-s_1 - r) * f s_1 ∂volume := by
            refine lintegral_congr fun s_1 ↦ ?_
            dsimp [g]; rw [neg_one_mul, hf_even]
    have hsum_enn : ENNReal.ofReal (2 * Real.exp (-r ^ 2 / 2)) * (stdGaussian E) K ≤
        2 * (stdGaussian E) ((w + ·) ⁻¹' K) := by
      rw [two_mul ((stdGaussian E) _), hKw_int, hshift1]
      nth_rw 2 [hshift2]
      rw [← lintegral_add_left
        (by fun_prop : Measurable fun s_1 : ℝ ↦ gaussianPDF 0 1 (s_1 - r) * f s_1),
        hK_int, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hf_meas,
        ← lintegral_const_mul _ ((measurable_gaussianPDF 0 1).mul hf_meas)]
      refine lintegral_mono fun t ↦ ?_
      dsimp only [Pi.mul_apply]
      rw [← mul_assoc, ← add_mul]
      gcongr
      simp only [gaussianPDF]
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (gaussianPDFReal_nonneg 0 1 _) (gaussianPDFReal_nonneg 0 1 _)]
      exact ENNReal.ofReal_le_ofReal (hcosh t)
    have hne_top : 2 * (stdGaussian E) ((w + ·) ⁻¹' K) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
    have hreal := ENNReal.toReal_mono hne_top hsum_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (by positivity), ← measureReal_def, ← measureReal_def] at hreal
    linarith

/-- Finite-sum linearity and integrability for Bochner integrals of real-valued functions. -/
theorem integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ ∧
      (∫ ω, (∑ i ∈ s, g i ω) ∂μ) = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      obtain ⟨hint_t, heq_t⟩ := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      have ha_int := hg a (Finset.mem_insert_self a t)
      have hfn : (fun ω ↦ ∑ i ∈ insert a t, g i ω) =
          fun ω ↦ g a ω + ∑ i ∈ t, g i ω := by
        funext ω; exact Finset.sum_insert ha
      rw [hfn, Finset.sum_insert ha]
      exact ⟨ha_int.add hint_t, (integral_add ha_int hint_t).trans (by rw [heq_t])⟩

/-- Rademacher sign value $\pm 1 \in \mathbb{R}$ associated with a Boolean coordinate. -/
private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private lemma boolSign_isSignVector {m : ℕ} (b : Fin m → Bool) :
    IsSignVector (fun i ↦ boolSign (b i)) := fun i ↦ by
  rcases Bool.dichotomy (b i) with hb | hb <;> simp [boolSign, hb]

private lemma sum_norm_sq_boolSign {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Fin m → E) :
    ∑ b : Fin m → Bool, ‖∑ i : Fin m, boolSign (b i) • v i‖ ^ 2 =
      (2 ^ m : ℝ) * ∑ i : Fin m, ‖v i‖ ^ 2 := by
  have hexp : ∀ b : Fin m → Bool,
      ‖∑ i : Fin m, boolSign (b i) • v i‖ ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, boolSign (b i) * boolSign (b j) * ⟪v i, v j⟫ := fun b ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner_sum : ∀ i : Fin m,
      ∑ b : Fin m → Bool, ∑ j : Fin m, boolSign (b i) * boolSign (b j) * ⟪v i, v j⟫ =
        (2 ^ m : ℝ) * ‖v i‖ ^ 2 := fun i ↦ by
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin m,
        ∑ b : Fin m → Bool, boolSign (b i) * boolSign (b j) * ⟪v i, v j⟫ =
          if j = i then (2 ^ m : ℝ) * ‖v i‖ ^ 2 else 0 := fun j ↦ by
      split_ifs with hji
      · subst hji
        have hsq1 : ∀ b : Fin m → Bool, boolSign (b j) * boolSign (b j) = 1 := fun b ↦ by
          cases b j <;> simp [boolSign]
        simp_rw [hsq1, one_mul, real_inner_self_eq_norm_sq]
        simp [Fintype.card_bool]
      · let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
          { toFun := fun b ↦ Function.update b i (!b i)
            invFun := fun b ↦ Function.update b i (!b i)
            left_inv := fun b ↦ by ext k; by_cases hk : k = i <;> simp [hk]
            right_inv := fun b ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
        have hneg : ∀ b : Fin m → Bool,
            boolSign (flip b i) * boolSign (flip b j) * ⟪v i, v j⟫ =
              -(boolSign (b i) * boolSign (b j) * ⟪v i, v j⟫) := fun b ↦ by
          have hfi : flip b i = !b i := by simp [flip]
          have hfj : flip b j = b j := by simp [flip, hji]
          rw [hfi, hfj]
          cases b i <;> cases b j <;> simp [boolSign]
        have hsum_eq := Equiv.sum_comp flip
          (fun b : Fin m → Bool ↦ boolSign (b i) * boolSign (b j) * ⟪v i, v j⟫)
        simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
        linarith
    simp_rw [hterm]
    simp
  simp_rw [hinner_sum, ← Finset.mul_sum]

/-- Antipodal McDiarmid hypercube diameter bound: any nonempty subset $S \subseteq \{0, 1\}^m$
($m \ge 1$) of cardinality $|S| > 2^m e^{-m / 8}$ contains two vertices at Hamming distance
$\ge m / 2$. -/
private lemma exists_hammingDist_ge_half_of_card_gt {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin m → Bool)} (hcard : (2 ^ m : ℝ) * Real.exp (-(m : ℝ) / 8) < (S.card : ℝ)) :
    ∃ b₁ ∈ S, ∃ b₂ ∈ S, (m : ℝ) / 2 ≤ ((Finset.univ.filter fun i ↦ b₁ i ≠ b₂ i).card : ℝ) := by
  have hS_ne : S.Nonempty := by
    refine Finset.card_pos.mp ?_
    have hpos : (0 : ℝ) < (S.card : ℝ) := lt_trans (by positivity) hcard
    exact_mod_cast hpos
  by_contra hno
  push Not at hno
  let hd : (Fin m → Bool) → (Fin m → Bool) → ℝ :=
    fun x y ↦ ((Finset.univ.filter fun i : Fin m ↦ x i ≠ y i).card : ℝ)
  let f : (Fin m → Bool) → ℝ := fun x ↦ S.inf' hS_ne (fun b ↦ hd x b)
  have hf_meas : Measurable f := measurable_of_finite f
  have hbd : HasBoundedDifferences f (fun _ : Fin m ↦ (1 : ℝ)) := by
    refine hasBoundedDifferences_iff_update.mpr fun i x val ↦ ?_
    rw [abs_sub_comm]
    have hhd_step : ∀ b : Fin m → Bool, |hd x b - hd (Function.update x i val) b| ≤ 1 := fun b ↦ by
      dsimp only [hd]
      have hsub1 : (Finset.univ.filter fun k : Fin m ↦ x k ≠ b k) ⊆
          insert i (Finset.univ.filter fun k : Fin m ↦ Function.update x i val k ≠ b k) := by
        intro k hk
        by_cases hki : k = i
        · simp [hki]
        · exact Finset.mem_insert_of_mem (by simpa [hki] using hk)
      have hsub2 : (Finset.univ.filter fun k : Fin m ↦ Function.update x i val k ≠ b k) ⊆
          insert i (Finset.univ.filter fun k : Fin m ↦ x k ≠ b k) := by
        intro k hk
        by_cases hki : k = i
        · simp [hki]
        · exact Finset.mem_insert_of_mem (by simpa [hki] using hk)
      have hc1 : (Finset.univ.filter fun k : Fin m ↦ x k ≠ b k).card ≤
          (Finset.univ.filter fun k : Fin m ↦ Function.update x i val k ≠ b k).card + 1 :=
        (Finset.card_le_card hsub1).trans (Finset.card_insert_le _ _)
      have hc2 : (Finset.univ.filter fun k : Fin m ↦ Function.update x i val k ≠ b k).card ≤
          (Finset.univ.filter fun k : Fin m ↦ x k ≠ b k).card + 1 :=
        (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)
      have hc1R : ((Finset.univ.filter fun k ↦ x k ≠ b k).card : ℝ) ≤
          ((Finset.univ.filter fun k ↦ Function.update x i val k ≠ b k).card : ℝ) + 1 := by
        exact_mod_cast hc1
      have hc2R : ((Finset.univ.filter fun k ↦ Function.update x i val k ≠ b k).card : ℝ) ≤
          ((Finset.univ.filter fun k ↦ x k ≠ b k).card : ℝ) + 1 := by
        exact_mod_cast hc2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hle1 : f x ≤ f (Function.update x i val) + 1 := by
      obtain ⟨b₀, hb₀, hb₀_eq⟩ := Finset.exists_mem_eq_inf' hS_ne
        (fun b ↦ hd (Function.update x i val) b)
      calc f x ≤ hd x b₀ := Finset.inf'_le _ hb₀
        _ ≤ hd (Function.update x i val) b₀ + 1 := by linarith [(abs_le.mp (hhd_step b₀)).2]
        _ = f (Function.update x i val) + 1 := by dsimp [f]; rw [hb₀_eq]
    have hle2 : f (Function.update x i val) ≤ f x + 1 := by
      obtain ⟨b₀, hb₀, hb₀_eq⟩ := Finset.exists_mem_eq_inf' hS_ne (fun b ↦ hd x b)
      calc f (Function.update x i val) ≤ hd (Function.update x i val) b₀ := Finset.inf'_le _ hb₀
        _ ≤ hd x b₀ + 1 := by linarith [(abs_le.mp (hhd_step b₀)).1]
        _ = f x + 1 := by dsimp [f]; rw [hb₀_eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let phalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μi : Fin m → Measure Bool := fun _ ↦ bernoulliMeasure true false phalf
  let πμ : Measure (Fin m → Bool) := Measure.pi μi
  have hsing : ∀ x : Fin m → Bool, πμ.real {x} = (2 ^ m : ℝ)⁻¹ := fun x ↦ by
    have hpi_eq : ({x} : Set (Fin m → Bool)) = Set.univ.pi (fun i ↦ {x i}) := by
      ext y; simp [funext_iff]
    have h1 : ∀ b : Bool, (bernoulliMeasure true false phalf) {b} = ENNReal.ofReal (1 / 2) := by
      intro b
      have hr : (bernoulliMeasure true false phalf).real {b} = 1 / 2 := by
        cases b <;> simp [phalf]; norm_num
      rw [← ofReal_measureReal, hr]
    have henn : πμ {x} = ENNReal.ofReal ((2 ^ m : ℝ)⁻¹) := by
      rw [hpi_eq, Measure.pi_pi]
      dsimp only [μi]
      simp_rw [h1]
      rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (by positivity),
        one_div, inv_pow]
    rw [measureReal_def, henn, ENNReal.toReal_ofReal (by positivity)]
  have hfin_meas : ∀ A : Finset (Fin m → Bool),
      πμ.real (A : Set (Fin m → Bool)) = (A.card : ℝ) / (2 ^ m : ℝ) := fun A ↦ by
    have hunion : (A : Set (Fin m → Bool)) = ⋃ x ∈ A, ({x} : Set (Fin m → Bool)) := by
      ext x; simp
    rw [measureReal_def, hunion, measure_biUnion_finset
      (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x),
      ENNReal.toReal_sum (fun x _ ↦ measure_ne_top _ _)]
    simp_rw [← measureReal_def, hsing]
    simp [div_eq_mul_inv]
  have hf_zero : ∀ b ∈ S, f b = 0 := fun b hb ↦ by
    refine le_antisymm ?_ ?_
    · calc f b ≤ hd b b := Finset.inf'_le _ hb
        _ = 0 := by simp [hd]
    · exact Finset.le_inf' hS_ne _ fun _ _ ↦ Nat.cast_nonneg _
  let negMap : (Fin m → Bool) ↪ (Fin m → Bool) :=
    ⟨fun x i ↦ !x i, fun x y hxy ↦ funext fun i ↦ Bool.not_inj (congrFun hxy i)⟩
  let Sneg : Finset (Fin m → Bool) := S.map negMap
  have hSneg_card : Sneg.card = S.card := Finset.card_map _
  have hf_neg : ∀ y ∈ Sneg, (m : ℝ) / 2 < f y := fun y hy ↦ by
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨b', hb'S, hb'_eq⟩ := Finset.exists_mem_eq_inf' hS_ne (fun b' ↦ hd (negMap b) b')
    dsimp [f]; rw [hb'_eq]
    have hcompl : hd (negMap b) b' + hd b b' = (m : ℝ) := by
      dsimp [hd, negMap]
      have hcard_sum : (Finset.univ.filter fun i : Fin m ↦ (!b i) ≠ b' i).card +
          (Finset.univ.filter fun i : Fin m ↦ b i ≠ b' i).card = m := by
        simp_rw [Finset.card_filter]
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin m, ((if (!b i) ≠ b' i then 1 else 0) + (if b i ≠ b' i then 1 else 0))
            = ∑ _i : Fin m, 1 := Finset.sum_congr rfl fun i _ ↦ by
                cases b i <;> cases b' i <;> simp
          _ = m := by simp
      exact_mod_cast hcard_sum
    linarith [hno b hbS b' hb'S]
  set μf : ℝ := ∫ y, f y ∂πμ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsum_c : (∑ _i : Fin m, (1 : ℝ) ^ 2) = (m : ℝ) := by simp
  have hexp_eq : -2 * ((m : ℝ) / 4) ^ 2 / (∑ _i : Fin m, (1 : ℝ) ^ 2) = -(m : ℝ) / 8 := by
    rw [hsum_c]; field_simp [hm_pos.ne']; ring
  have hprob_le : (S.card : ℝ) / (2 ^ m : ℝ) ≤ Real.exp (-(m : ℝ) / 8) := by
    rcases le_total ((m : ℝ) / 4) μf with hhi | hlo
    · have hsub : (S : Set (Fin m → Bool)) ⊆ {x | f x - μf ≤ -((m : ℝ) / 4)} := fun b hb ↦ by
        simp only [Set.mem_ofPred_eq, hf_zero b hb]; linarith
      calc (S.card : ℝ) / (2 ^ m : ℝ)
          = πμ.real (S : Set (Fin m → Bool)) := (hfin_meas S).symm
        _ ≤ πμ.real {x | f x - μf ≤ -((m : ℝ) / 4)} := measureReal_mono hsub
        _ ≤ Real.exp (-2 * ((m : ℝ) / 4) ^ 2 / ∑ _i : Fin m, (1 : ℝ) ^ 2) :=
            hbd.measureReal_sub_integral_le_neg_le μi hf_meas (by positivity)
        _ = Real.exp (-(m : ℝ) / 8) := by rw [hexp_eq]
    · have hsub : (Sneg : Set (Fin m → Bool)) ⊆ {x | (m : ℝ) / 4 ≤ f x - μf} := fun y hy ↦ by
        simp only [Set.mem_ofPred_eq]; linarith [hf_neg y hy]
      calc (S.card : ℝ) / (2 ^ m : ℝ)
          = (Sneg.card : ℝ) / (2 ^ m : ℝ) := by rw [hSneg_card]
        _ = πμ.real (Sneg : Set (Fin m → Bool)) := (hfin_meas Sneg).symm
        _ ≤ πμ.real {x | (m : ℝ) / 4 ≤ f x - μf} := measureReal_mono hsub
        _ ≤ Real.exp (-2 * ((m : ℝ) / 4) ^ 2 / ∑ _i : Fin m, (1 : ℝ) ^ 2) :=
            hbd.measureReal_sub_integral_ge_le μi hf_meas (by positivity)
        _ = Real.exp (-(m : ℝ) / 8) := by rw [hexp_eq]
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  rw [div_le_iff₀ h2m_pos, mul_comm] at hprob_le
  linarith

/-- **Gluskin–Giannopoulos Partial-Sign Pigeonhole Theorem**:
for any $0 < \delta \le 1 / 9$, Borel-measurable convex origin-symmetric set $K \subseteq E$ with
$\gamma_E(K) \ge e^{-\delta m}$, and vectors $v_1, \dots, v_m \in E$ with $\|v_i\| \le \delta$,
there exists a partial sign vector $y \in \{-1, 0, 1\}^m$ with $|\{i : y_i \ne 0\}| \ge m / 2$
such that $\sum_{i=1}^m y_i v_i \in 2 K$. -/
theorem exists_partialSignVector_mem_two_smul {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 9)
    {K : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-δ * (m : ℝ)) ≤ (stdGaussian E).real K)
    (v : Fin m → E) (hv : ∀ i : Fin m, ‖v i‖ ≤ δ) :
    ∃ y : Fin m → ℝ,
      IsPartialSignVector y ∧
      (m : ℝ) / 2 ≤ ((Finset.univ.filter fun i : Fin m ↦ y i ≠ 0).card : ℝ) ∧
      ∑ i : Fin m, y i • v i ∈ (2 : ℝ) • K := by
  have hK_ne : K.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hK_gauss
    linarith [Real.exp_pos (-δ * (m : ℝ))]
  have h0_mem : (0 : E) ∈ K := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    simpa using hK_conv hx₀ (hK_sym x₀ hx₀) (a := 1 / 2) (b := 1 / 2)
      (by positivity) (by positivity) (by ring)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨fun _ ↦ 0, fun i ↦ Fin.elim0 i, by simp, ?_⟩
    exact ⟨0, h0_mem, by simp⟩
  · let w : (Fin m → Bool) → E := fun b ↦ (1 / 2 : ℝ) • ∑ i : Fin m, boolSign (b i) • v i
    let A : (Fin m → Bool) → Set E := fun b ↦ ((-w b) + ·) ⁻¹' K
    have hA_meas : ∀ b, MeasurableSet (A b) := fun b ↦
      hK_meas.preimage (measurable_const_add (-w b))
    -- Lower bound the sum of Gaussian measures `∑ b, μ.real (A b)`:
    let μ := stdGaussian E
    let x_b : (Fin m → Bool) → ℝ := fun b ↦ ‖w b‖ ^ 2 / 2
    let avg : ℝ := (2 ^ m : ℝ)⁻¹ * ∑ b : Fin m → Bool, x_b b
    have havg_le : avg ≤ δ ^ 2 * (m : ℝ) / 8 := by
      have hsum_w : ∑ b : Fin m → Bool, x_b b = (2 ^ m : ℝ) * (∑ i : Fin m, ‖v i‖ ^ 2) / 8 := by
        have hw_sq : ∀ b,
            x_b b = (1 / 8 : ℝ) * ‖∑ i : Fin m, boolSign (b i) • v i‖ ^ 2 := fun b ↦ by
          dsimp [x_b, w]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; ring
        simp_rw [hw_sq, ← Finset.mul_sum, sum_norm_sq_boolSign]
        ring
      have hv_sum : ∑ i : Fin m, ‖v i‖ ^ 2 ≤ (m : ℝ) * δ ^ 2 := by
        calc ∑ i : Fin m, ‖v i‖ ^ 2
            ≤ ∑ _i : Fin m, δ ^ 2 := Finset.sum_le_sum fun i _ ↦
              sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hδ0]; exact hv i)
          _ = (m : ℝ) * δ ^ 2 := by simp
      dsimp [avg]
      rw [hsum_w]
      have h2m_ne : (2 ^ m : ℝ) ≠ 0 := by positivity
      calc (2 ^ m : ℝ)⁻¹ * ((2 ^ m : ℝ) * (∑ i : Fin m, ‖v i‖ ^ 2) / 8)
          = (∑ i : Fin m, ‖v i‖ ^ 2) / 8 := by field_simp [h2m_ne]
        _ ≤ ((m : ℝ) * δ ^ 2) / 8 := div_le_div_of_nonneg_right hv_sum (by positivity)
        _ = δ ^ 2 * (m : ℝ) / 8 := by ring
    have hjensen : (2 ^ m : ℝ) * Real.exp (-avg) ≤ ∑ b : Fin m → Bool, Real.exp (-x_b b) := by
      have hpt : ∀ b : Fin m → Bool,
          Real.exp (-avg) * (1 - (x_b b - avg)) ≤ Real.exp (-x_b b) := fun b ↦ by
        have h1 := Real.add_one_le_exp (-(x_b b - avg))
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-avg)).le
        rwa [← Real.exp_add, show -avg + -(x_b b - avg) = -x_b b by ring,
          show -(x_b b - avg) + 1 = 1 - (x_b b - avg) by ring] at hmul
      calc (2 ^ m : ℝ) * Real.exp (-avg)
          = Real.exp (-avg) * ∑ b : Fin m → Bool, (1 - (x_b b - avg)) := by
              have hcard_bool : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
                simp
              rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.sum_const, hcard_bool, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow,
                Nat.cast_ofNat]
              have hcancel : (2 ^ m : ℝ) * avg = ∑ b : Fin m → Bool, x_b b := by
                dsimp [avg]; field_simp [(by positivity : (2 ^ m : ℝ) ≠ 0)]
              rw [hcancel]; ring
        _ = ∑ b : Fin m → Bool, Real.exp (-avg) * (1 - (x_b b - avg)) := Finset.mul_sum _ _ _
        _ ≤ ∑ b : Fin m → Bool, Real.exp (-x_b b) := Finset.sum_le_sum fun b _ ↦ hpt b
    have hsum_gt : (2 ^ m : ℝ) * Real.exp (-(m : ℝ) / 8) < ∑ b : Fin m → Bool, μ.real (A b) := by
      have hrate : δ + δ ^ 2 / 8 < 1 / 8 := by nlinarith
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hexp_strict : Real.exp (-(m : ℝ) / 8) < Real.exp (-(δ + δ ^ 2 / 8) * (m : ℝ)) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      calc (2 ^ m : ℝ) * Real.exp (-(m : ℝ) / 8)
          < (2 ^ m : ℝ) * Real.exp (-(δ + δ ^ 2 / 8) * (m : ℝ)) :=
            mul_lt_mul_of_pos_left hexp_strict (by positivity)
        _ = ((2 ^ m : ℝ) * Real.exp (-(δ ^ 2 * (m : ℝ) / 8))) * Real.exp (-δ * (m : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ ((2 ^ m : ℝ) * Real.exp (-avg)) * μ.real K := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg havg_le)) (by positivity))
              hK_gauss (Real.exp_pos _).le (by positivity)
        _ ≤ (∑ b : Fin m → Bool, Real.exp (-x_b b)) * μ.real K :=
            mul_le_mul_of_nonneg_right hjensen measureReal_nonneg
        _ = ∑ b : Fin m → Bool, Real.exp (-‖-w b‖ ^ 2 / 2) * μ.real K := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ by
              dsimp only [x_b]; rw [norm_neg, neg_div]
        _ ≤ ∑ b : Fin m → Bool, μ.real (A b) :=
            Finset.sum_le_sum fun b _ ↦
              stdGaussian_vadd_ge_exp_neg_norm_sq_div_two hK_meas hK_sym (-w b)
    -- Pigeonhole over `z : E` using `∫ z, ∑ b, (A b).indicator 1 z ∂μ = ∑ b, μ.real (A b)`:
    let countFun : E → ℝ := fun z ↦ ∑ b : Fin m → Bool, (A b).indicator (fun _ ↦ (1 : ℝ)) z
    have hcount_both := integrable_and_integral_finset_sum μ Finset.univ
      (g := fun b z ↦ (A b).indicator (fun _ ↦ (1 : ℝ)) z)
      (fun b _ ↦ (integrable_const (1 : ℝ)).indicator (hA_meas b))
    have hcount_int : ∫ z : E, countFun z ∂μ = ∑ b : Fin m → Bool, μ.real (A b) := by
      dsimp [countFun]
      rw [hcount_both.2]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_indicator (hA_meas b), setIntegral_const, smul_eq_mul, mul_one]
    have hex_z : ∃ z₀ : E, (2 ^ m : ℝ) * Real.exp (-(m : ℝ) / 8) < countFun z₀ := by
      by_contra hall; push Not at hall
      have hle : ∫ z : E, countFun z ∂μ ≤ (2 ^ m : ℝ) * Real.exp (-(m : ℝ) / 8) :=
        (integral_mono hcount_both.1 (integrable_const _) hall).trans_eq (by simp [μ])
      linarith
    obtain ⟨z₀, hz₀⟩ := hex_z
    classical
    let S : Finset (Fin m → Bool) := Finset.univ.filter fun b ↦ z₀ ∈ A b
    have hS_eq : countFun z₀ = (S.card : ℝ) := by
      dsimp [countFun, S]; rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by by_cases hb : z₀ ∈ A b <;> simp [hb]
    rw [hS_eq] at hz₀
    obtain ⟨b₁, hb₁S, b₂, hb₂S, hham⟩ := exists_hammingDist_ge_half_of_card_gt hm_pos hz₀
    let y : Fin m → ℝ := fun i ↦ (boolSign (b₂ i) - boolSign (b₁ i)) / 2
    have hy_part : IsPartialSignVector y :=
      (boolSign_isSignVector b₂).isPartialSignVector_half_sub (boolSign_isSignVector b₁)
    have hsupp_eq : (Finset.univ.filter fun i : Fin m ↦ y i ≠ 0) =
        (Finset.univ.filter fun i : Fin m ↦ b₁ i ≠ b₂ i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y]
      cases b₁ i <;> cases b₂ i <;> norm_num [boolSign]
    refine ⟨y, hy_part, by rwa [hsupp_eq], ?_⟩
    have hz₁ : -w b₁ + z₀ ∈ K := (Finset.mem_filter.mp hb₁S).2
    have hz₂ : -w b₂ + z₀ ∈ K := (Finset.mem_filter.mp hb₂S).2
    have hmid : (1 / 2 : ℝ) • (-w b₁ + z₀) + (1 / 2 : ℝ) • -(-w b₂ + z₀) ∈ K :=
      hK_conv hz₁ (hK_sym _ hz₂) (by positivity) (by positivity) (by ring)
    refine ⟨(1 / 2 : ℝ) • (-w b₁ + z₀) + (1 / 2 : ℝ) • -(-w b₂ + z₀), hmid, ?_⟩
    have hsum_y : ∑ i : Fin m, y i • v i = w b₂ - w b₁ := by
      dsimp [y, w]
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_eq_inv_mul, mul_smul, sub_smul, smul_sub]
      norm_num
    rw [hsum_y]
    module

end GluskinGiannopoulos

end ProbabilityTheory

end
