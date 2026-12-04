/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.JackEvaluation
public import PaperLib.Combinatorics.SymmetricFunction.Jack.JackSkew

/-!
# Exact Jack Hook Norms, Thoma Evaluations, and Jack Positivity

For $\theta > 0$, this module bridges `JackEvaluation`, `JackInner`, `JackSkew`, and `ThomaBase`
to establish:

1. **Exact Jack Hook Norm Formula (`j_lambda`)**:
   $\langle P_\lambda, P_\lambda \rangle_\theta = j_\lambda(\theta)$ and
   $Q_\lambda(\cdot; \theta) = j_\lambda(\theta)^{-1} P_\lambda(\cdot; \theta)$, together with the
   hook-ratio proportionality between $P_{\lambda/\mu}$ and $Q_{\lambda/\mu}$.
2. **Pure Alpha, Pure Beta, and Plancherel Evaluations**:
   explicit evaluation formulas for $P_\lambda(\Alpha(a); \theta)$, $Q_\lambda(\Beta(b); \theta)$
   (including constant $\Beta((c/\theta)^M)$), and $Q_\lambda(\mathrm{Planch}(t/\theta); \theta)$.
3. **Jack-Positivity and Skew-Jack-Positivity**:
   `TauCeti.SymmetricFunction.IsJackPositive` and
   `TauCeti.SymmetricFunction.IsSkewJackPositive`, unconditional Jack-positivity for pure alpha,
   pure beta, Plancherel, and counit specializations, pointwise limit stability, `specUnion` /
   `specNSmul` / `omegaTheta` closure for skew-Jack positivity, and the truncation limit
   representation of arbitrary Thoma specializations.
4. **Positive and Negative Nontrivial Witnesses**:
   concrete specializations exhibiting Jack positivity (strictly positive on all partitions) and
   failure of Jack positivity (including a specialization positive on every power sum $p_k$).

## Main declarations

- `TauCeti.stableJackNorm_eq_jackHookRatio`,
  `TauCeti.SymmetricFunction.stableJackQ_eq_jackHookRatio_inv_smul_stableJackP`,
  `TauCeti.SymmetricFunction.skewJackP_eq_smul_skewJackQ`: exact Jack hook norm formula and
  $Q_\lambda$ / $P_{\lambda/\mu}$ normalizations.
- `TauCeti.SymmetricFunction.thomaSpec_pureAlpha_stableJackP`,
  `TauCeti.SymmetricFunction.thomaSpec_pureBeta_stableJackQ`,
  `TauCeti.SymmetricFunction.thomaSpec_pureBeta_const_div_stableJackQ`,
  `TauCeti.SymmetricFunction.thomaSpec_plancherel_stableJackQ`: exact evaluations at pure alpha,
  pure beta, and Plancherel specializations.
- `TauCeti.SymmetricFunction.IsJackPositive`, `TauCeti.SymmetricFunction.IsSkewJackPositive`,
  `TauCeti.SymmetricFunction.IsSkewJackPositive.isJackPositive`,
  `TauCeti.SymmetricFunction.isJackPositive_pureAlpha`,
  `TauCeti.SymmetricFunction.isJackPositive_pureBeta`,
  `TauCeti.SymmetricFunction.isJackPositive_plancherel`,
  `TauCeti.SymmetricFunction.isSkewJackPositive_specUnion`,
  `TauCeti.SymmetricFunction.isSkewJackPositive_of_tendsto`,
  `TauCeti.SymmetricFunction.tendsto_thomaSpec_truncation`: positivity, closure, and approximation
  infrastructure.
- `TauCeti.SymmetricFunction.exists_isJackPositive`,
  `TauCeti.SymmetricFunction.exists_not_isJackPositive`: nontrivial positive and negative witnesses.
-/

public section

namespace TauCeti

open DirectSum Finset MvPolynomial

/-! ### 1. Exact Jack Hook Norm Formula (`j_lambda`) -/

section JackNormFormula

/-- Arm length of the conjugate partition: $a_{\lambda'}(s) = l_\lambda(s.\mathrm{swap})$. -/
theorem jackArm_conjugate {n : ℕ} (lam : n.Partition) (s : ℕ × ℕ) :
    jackArm lam.conjugate s = jackLeg lam s.swap := by
  rw [jackArm_def, jackLeg_def, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.armLength_transpose]

/-- Leg length of the conjugate partition: $l_{\lambda'}(s) = a_\lambda(s.\mathrm{swap})$. -/
theorem jackLeg_conjugate {n : ℕ} (lam : n.Partition) (s : ℕ × ℕ) :
    jackLeg lam.conjugate s = jackArm lam s.swap := by
  rw [jackLeg_def, jackArm_def, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.legLength_transpose]

/-- Lower Jack hook of the conjugate partition at $\theta^{-1}$:
$h_*^{\lambda'}(s; \theta^{-1}) = \theta^{-1} h^*_\lambda(s.\mathrm{swap}; \theta)$. -/
theorem jackLowerHook_inv_conjugate {θ : ℝ} (hθ : θ ≠ 0) {n : ℕ} (lam : n.Partition)
    (s : ℕ × ℕ) :
    jackLowerHook θ⁻¹ lam.conjugate s = θ⁻¹ * jackUpperHook θ lam s.swap := by
  rw [jackLowerHook_apply, jackUpperHook_apply, jackArm_conjugate, jackLeg_conjugate, mul_add,
    mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hθ, one_mul,
    add_comm (jackLeg lam s.swap : ℝ)]

/-- Upper Jack hook of the conjugate partition at $\theta^{-1}$:
$h^*_{\lambda'}(s; \theta^{-1}) = \theta^{-1} h_*^\lambda(s.\mathrm{swap}; \theta)$. -/
theorem jackUpperHook_inv_conjugate {θ : ℝ} (hθ : θ ≠ 0) {n : ℕ} (lam : n.Partition)
    (s : ℕ × ℕ) :
    jackUpperHook θ⁻¹ lam.conjugate s = θ⁻¹ * jackLowerHook θ lam s.swap := by
  rw [jackUpperHook_apply, jackLowerHook_apply, jackArm_conjugate, jackLeg_conjugate, mul_add,
    mul_add, ← mul_assoc, inv_mul_cancel₀ hθ, one_mul]
  ring

private lemma prod_cells_conjugate {n : ℕ} (lam : n.Partition) (f : ℕ × ℕ → ℝ) :
    ∏ s ∈ (YoungDiagram.ofPartition lam.conjugate).cells, f s =
      ∏ s ∈ (YoungDiagram.ofPartition lam).cells, f s.swap := by
  refine Finset.prod_bij (fun s _ ↦ s.swap) (fun s hs ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun s hs ↦ ⟨s.swap, ?_, Prod.swap_swap s⟩) (fun _ _ ↦ rfl)
  · rwa [YoungDiagram.mem_cells, ← YoungDiagram.mem_transpose,
      ← YoungDiagram.ofPartition_conjugate]
  · rwa [YoungDiagram.mem_cells, YoungDiagram.ofPartition_conjugate, YoungDiagram.mem_transpose,
      Prod.swap_swap]

/-- Conjugate inversion of the Jack hook ratio:
$j_{\lambda'}(\theta^{-1}) = j_\lambda(\theta)^{-1}$ for $\theta \ne 0$. -/
theorem jackHookRatio_conjugate {θ : ℝ} (hθ : θ ≠ 0) {n : ℕ} (lam : n.Partition) :
    jackHookRatio θ⁻¹ lam.conjugate = (jackHookRatio θ lam)⁻¹ := by
  rw [jackHookRatio_def, jackHookRatio_def, ← Finset.prod_inv_distrib, prod_cells_conjugate]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [jackUpperHook_inv_conjugate hθ, jackLowerHook_inv_conjugate hθ, Prod.swap_swap,
    mul_div_mul_left _ _ (inv_ne_zero hθ), inv_div]

private lemma thomaSpec_plancherel_comp_omegaTheta {θ : ℝ} (hθ : 0 < θ) :
    (PaperLib.SymmetricFunction.thomaSpec θ⁻¹
        (PaperLib.SymmetricFunction.ThomaCone.plancherel θ hθ.le)).comp
      (PaperLib.SymmetricFunction.omegaTheta θ).toAlgHom =
      PaperLib.SymmetricFunction.thomaSpec θ
        (PaperLib.SymmetricFunction.ThomaCone.plancherel 1 zero_le_one) :=
  PaperLib.SymmetricFunction.algHom_ext_psum.mpr fun k hk ↦ by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      PaperLib.SymmetricFunction.omegaTheta_of_stablePsum hθ.ne' hk, map_smul, smul_eq_mul,
      PaperLib.SymmetricFunction.thomaSpec_plancherel,
      PaperLib.SymmetricFunction.thomaSpec_plancherel]
    split_ifs with hk1
    · subst hk1; simp [inv_mul_cancel₀ hθ.ne']
    · simp

/-- **Exact Jack Hook Norm Formula (`j_lambda`)**: for $\theta > 0$ and $\lambda \vdash n$,
$$\langle P_\lambda, P_\lambda \rangle_\theta
  = \prod_{s \in \lambda} \frac{a_\lambda(s) + \theta l_\lambda(s) + 1}
      {a_\lambda(s) + \theta l_\lambda(s) + \theta}.$$ -/
theorem stableJackNorm_eq_jackHookRatio {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    stableJackNorm hθ lam = jackHookRatio θ lam := by
  have hspec := congrArg
    (PaperLib.SymmetricFunction.thomaSpec θ⁻¹
      (PaperLib.SymmetricFunction.ThomaCone.plancherel θ hθ.le))
    (SymmetricFunction.omegaTheta_stableJackQ hθ lam)
  have hLHS :
      PaperLib.SymmetricFunction.thomaSpec θ⁻¹
          (PaperLib.SymmetricFunction.ThomaCone.plancherel θ hθ.le)
        (PaperLib.SymmetricFunction.omegaTheta θ (SymmetricFunction.stableJackQ hθ lam)) =
      (stableJackNorm hθ lam)⁻¹ *
        ∏ s ∈ (YoungDiagram.ofPartition lam).cells, θ / jackLowerHook θ lam s := by
    have hcomp := DFunLike.congr_fun (thomaSpec_plancherel_comp_omegaTheta hθ)
      (SymmetricFunction.stableJackQ hθ lam)
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hcomp
    rw [hcomp, SymmetricFunction.stableJackQ_eq_inv_smul_stableJackP, map_smul, smul_eq_mul]
    congr 1
    have hpl := SymmetricFunction.thomaSpec_plancherel_stableJackP hθ hθ.le lam
    have hpl_eq :
        PaperLib.SymmetricFunction.ThomaCone.plancherel (θ / θ) (div_nonneg hθ.le hθ.le) =
          PaperLib.SymmetricFunction.ThomaCone.plancherel 1 zero_le_one := by
      ext <;> simp [div_self hθ.ne']
    rwa [hpl_eq] at hpl
  have hRHS :
      PaperLib.SymmetricFunction.thomaSpec θ⁻¹
          (PaperLib.SymmetricFunction.ThomaCone.plancherel θ hθ.le)
        (SymmetricFunction.stableJackP (inv_pos.mpr hθ) lam.conjugate) =
      ∏ s ∈ (YoungDiagram.ofPartition lam).cells, θ / jackUpperHook θ lam s := by
    have hpl := SymmetricFunction.thomaSpec_plancherel_stableJackP (inv_pos.mpr hθ) zero_le_one
      lam.conjugate
    have hpl_eq : PaperLib.SymmetricFunction.ThomaCone.plancherel (1 / θ⁻¹)
          (div_nonneg zero_le_one (inv_pos.mpr hθ).le) =
        PaperLib.SymmetricFunction.ThomaCone.plancherel θ hθ.le := by
      ext <;> simp
    rw [hpl_eq] at hpl
    rw [hpl, prod_cells_conjugate]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [jackLowerHook_inv_conjugate hθ.ne' lam s.swap, Prod.swap_swap, div_mul_eq_div_div,
      one_div, inv_inv]
  rw [hLHS, hRHS] at hspec
  have hprodL : ∏ s ∈ (YoungDiagram.ofPartition lam).cells, θ / jackLowerHook θ lam s =
      (∏ _s ∈ (YoungDiagram.ofPartition lam).cells, θ) /
        ∏ s ∈ (YoungDiagram.ofPartition lam).cells, jackLowerHook θ lam s :=
    Finset.prod_div_distrib _ _
  have hprodU : ∏ s ∈ (YoungDiagram.ofPartition lam).cells, θ / jackUpperHook θ lam s =
      (∏ _s ∈ (YoungDiagram.ofPartition lam).cells, θ) /
        ∏ s ∈ (YoungDiagram.ofPartition lam).cells, jackUpperHook θ lam s :=
    Finset.prod_div_distrib _ _
  rw [hprodL, hprodU] at hspec
  have hT_ne : ∏ _s ∈ (YoungDiagram.ofPartition lam).cells, θ ≠ 0 :=
    (Finset.prod_pos fun _ _ ↦ hθ).ne'
  have hL_ne : ∏ s ∈ (YoungDiagram.ofPartition lam).cells, jackLowerHook θ lam s ≠ 0 :=
    (Finset.prod_pos fun s _ ↦ jackLowerHook_pos hθ lam s).ne'
  have hU_ne : ∏ s ∈ (YoungDiagram.ofPartition lam).cells, jackUpperHook θ lam s ≠ 0 :=
    (Finset.prod_pos fun s _ ↦ jackUpperHook_pos hθ.le lam s).ne'
  have hratio : (stableJackNorm hθ lam)⁻¹ = (jackHookRatio θ lam)⁻¹ := by
    rw [jackHookRatio_def, Finset.prod_div_distrib _ _, inv_div]
    field_simp [hT_ne, hL_ne, hU_ne] at hspec ⊢
    exact hspec
  exact inv_injective hratio

namespace SymmetricFunction

/-- **$Q$-normalization in terms of `jackHookRatio` (`j_lambda`)**:
$$Q_\lambda(\cdot; \theta) = j_\lambda(\theta)^{-1} P_\lambda(\cdot; \theta).$$ -/
theorem stableJackQ_eq_jackHookRatio_inv_smul_stableJackP {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (lam : n.Partition) :
    SymmetricFunction.stableJackQ hθ lam =
      (jackHookRatio θ lam)⁻¹ • SymmetricFunction.stableJackP hθ lam := by
  rw [SymmetricFunction.stableJackQ_eq_inv_smul_stableJackP, stableJackNorm_eq_jackHookRatio]

/-- Proportionality between $P$-skew and $Q$-skew Jack symmetric functions:
$P_{\lambda/\mu}(\cdot; \theta) = \frac{j_\lambda(\theta)}{j_\mu(\theta)}
Q_{\lambda/\mu}(\cdot; \theta)$. -/
theorem skewJackP_eq_smul_skewJackQ {θ : ℝ} (hθ : 0 < θ) {n m : ℕ}
    (lam : n.Partition) (mu : m.Partition) :
    SymmetricFunction.skewJackP hθ lam mu =
      (jackHookRatio θ lam / jackHookRatio θ mu) • SymmetricFunction.skewJackQ hθ lam mu := by
  refine sub_eq_zero.mp
    ((PaperLib.SymmetricFunction.jackInner_nondegenerate hθ.ne').1 _ fun f ↦ ?_)
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero, SymmetricFunction.jackInner_skewJackP,
    map_smul, LinearMap.smul_apply, smul_eq_mul, SymmetricFunction.jackInner_skewJackQ,
    SymmetricFunction.stableJackQ_eq_jackHookRatio_inv_smul_stableJackP, Algebra.smul_mul_assoc]
  have hlam_ne : jackHookRatio θ lam ≠ 0 := (jackHookRatio_pos hθ lam).ne'
  have hmu_ne : jackHookRatio θ mu ≠ 0 := (jackHookRatio_pos hθ mu).ne'
  field_simp [hlam_ne, hmu_ne]

/-- Proportionality between $Q$-skew and $P$-skew Jack symmetric functions:
$Q_{\lambda/\mu}(\cdot; \theta) = \frac{j_\mu(\theta)}{j_\lambda(\theta)}
P_{\lambda/\mu}(\cdot; \theta)$. -/
theorem skewJackQ_eq_smul_skewJackP {θ : ℝ} (hθ : 0 < θ) {n m : ℕ}
    (lam : n.Partition) (mu : m.Partition) :
    SymmetricFunction.skewJackQ hθ lam mu =
      (jackHookRatio θ mu / jackHookRatio θ lam) • SymmetricFunction.skewJackP hθ lam mu := by
  rw [skewJackP_eq_smul_skewJackQ hθ lam mu, smul_smul]
  have hlam_ne : jackHookRatio θ lam ≠ 0 := (jackHookRatio_pos hθ lam).ne'
  have hmu_ne : jackHookRatio θ mu ≠ 0 := (jackHookRatio_pos hθ mu).ne'
  rw [div_mul_div_comm, mul_comm (jackHookRatio θ mu), div_self (mul_ne_zero hlam_ne hmu_ne),
    one_smul]

end SymmetricFunction
end JackNormFormula

/-! ### 2. Pure Alpha, Pure Beta, and Plancherel Evaluations -/

namespace SymmetricFunction
open PaperLib.SymmetricFunction
section Evaluations

private lemma aeval_real_eq_eval {σ : Type*} (a : σ → ℝ) (p : MvPolynomial σ ℝ) :
    MvPolynomial.aeval a p = MvPolynomial.eval a p := rfl

private lemma eval_smul_of_isHomogeneous {m n : ℕ} {P : MvPolynomial (Fin m) ℝ}
    (hP : P.IsHomogeneous n) (c : ℝ) (a : Fin m → ℝ) :
    MvPolynomial.eval (fun i ↦ c * a i) P = c ^ n * MvPolynomial.eval a P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : ∑ i : Fin m, d i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hP (mem_support_iff.mp hd)
  rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- Finite-variable specialization of `SymmetricFunction.stableJackP` recovers `jackPolyPart`. -/
@[simp, grind =]
theorem specialization_stableJackP {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (d : ℕ)
    (lam : n.Partition) :
    SymmetricFunction.specialization ℝ d (SymmetricFunction.stableJackP hθ lam) =
      jackPolyPart d θ lam := by
  rw [SymmetricFunction.stableJackP_def, SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stableJackP]

/-- **Pure alpha evaluation (`exam:pure_alpha`)**: for $\theta > 0$ and $a : \mathrm{Fin}\, m \to
\mathbb{R}_{\ge 0}$,
$$P_\lambda(\Alpha(a); \theta) = P_\lambda(a_0, \dots, a_{m-1}; \theta).$$ -/
theorem thomaSpec_pureAlpha_stableJackP {θ : ℝ} (hθ : 0 < θ) {m n : ℕ} (a : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (lam : n.Partition) :
    thomaSpec θ (ThomaCone.pureAlpha a ha) (SymmetricFunction.stableJackP hθ lam) =
      MvPolynomial.eval a (jackPolyPart m θ lam) := by
  rw [thomaSpec_pureAlpha, AlgHom.comp_apply, specialization_stableJackP, aeval_real_eq_eval]

/-- Vanishing of `thomaSpec_pureAlpha_stableJackP` when $\ell(\lambda) > m$. -/
theorem thomaSpec_pureAlpha_stableJackP_eq_zero_of_lt {θ : ℝ} (hθ : 0 < θ) {m n : ℕ}
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) {lam : n.Partition} (hlt : m < lam.parts.card) :
    thomaSpec θ (ThomaCone.pureAlpha a ha) (SymmetricFunction.stableJackP hθ lam) = 0 := by
  rw [thomaSpec_pureAlpha_stableJackP, jackPolyPart_of_lt θ hlt, map_zero]

/-- **Pure alpha evaluation of $Q_\lambda$**:
$$Q_\lambda(\Alpha(a); \theta) = j_\lambda(\theta)^{-1} P_\lambda(a; \theta).$$ -/
theorem thomaSpec_pureAlpha_stableJackQ {θ : ℝ} (hθ : 0 < θ) {m n : ℕ} (a : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (lam : n.Partition) :
    thomaSpec θ (ThomaCone.pureAlpha a ha) (SymmetricFunction.stableJackQ hθ lam) =
      (jackHookRatio θ lam)⁻¹ * MvPolynomial.eval a (jackPolyPart m θ lam) := by
  rw [stableJackQ_eq_jackHookRatio_inv_smul_stableJackP, map_smul, smul_eq_mul,
    thomaSpec_pureAlpha_stableJackP]

/-- **Constant pure alpha evaluation of $P_\lambda$**:
$$P_\lambda(\Alpha(c^m); \theta) = c^{|\lambda|} P_\lambda(1^m; \theta).$$ -/
theorem thomaSpec_pureAlpha_const_stableJackP {θ c : ℝ} (hθ : 0 < θ) (hc : 0 ≤ c) (m : ℕ)
    {n : ℕ} (lam : n.Partition) :
    thomaSpec θ (ThomaCone.pureAlpha (fun _ : Fin m ↦ c) (fun _ ↦ hc))
        (SymmetricFunction.stableJackP hθ lam) =
      c ^ n * MvPolynomial.eval (fun _ : Fin m ↦ (1 : ℝ)) (jackPolyPart m θ lam) := by
  have hhom : (jackPolyPart m θ lam).IsHomogeneous n :=
    (mem_symmetricHomogeneousSubmodule.mp
      (jackPolyPart_mem_symmetricHomogeneousSubmodule hθ lam)).2
  rw [thomaSpec_pureAlpha_stableJackP]
  simpa using eval_smul_of_isHomogeneous hhom c (fun _ : Fin m ↦ (1 : ℝ))

/-- **Constant pure alpha evaluation of $Q_\lambda$**:
$$Q_\lambda(\Alpha(c^m); \theta) = c^{|\lambda|} j_\lambda(\theta)^{-1} P_\lambda(1^m; \theta).$$ -/
theorem thomaSpec_pureAlpha_const_stableJackQ {θ c : ℝ} (hθ : 0 < θ) (hc : 0 ≤ c) (m : ℕ)
    {n : ℕ} (lam : n.Partition) :
    thomaSpec θ (ThomaCone.pureAlpha (fun _ : Fin m ↦ c) (fun _ ↦ hc))
        (SymmetricFunction.stableJackQ hθ lam) =
      c ^ n * (jackHookRatio θ lam)⁻¹ *
        MvPolynomial.eval (fun _ : Fin m ↦ (1 : ℝ)) (jackPolyPart m θ lam) := by
  rw [stableJackQ_eq_jackHookRatio_inv_smul_stableJackP, map_smul, smul_eq_mul,
    thomaSpec_pureAlpha_const_stableJackP]
  ring

/-- **Pure beta evaluation of $Q_\lambda$ (`exam:pure_beta`)**: for $\theta > 0$ and
$b : \mathrm{Fin}\, m \to \mathbb{R}_{\ge 0}$,
$$Q_\lambda(\Beta(b); \theta) = P_{\lambda'}(\theta b_0, \dots, \theta b_{m-1}; \theta^{-1}).$$ -/
theorem thomaSpec_pureBeta_stableJackQ {θ : ℝ} (hθ : 0 < θ) {m n : ℕ} (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) (lam : n.Partition) :
    thomaSpec θ (ThomaCone.pureBeta b hb) (SymmetricFunction.stableJackQ hθ lam) =
      MvPolynomial.eval (fun i ↦ θ * b i) (jackPolyPart m θ⁻¹ lam.conjugate) := by
  rw [thomaSpec_pureBeta hθ b hb, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    SymmetricFunction.omegaTheta_stableJackQ hθ lam, thomaSpec_pureAlpha, AlgHom.comp_apply,
    specialization_stableJackP, aeval_real_eq_eval]

/-- Vanishing of `thomaSpec_pureBeta_stableJackQ` when $\ell(\lambda') > m$. -/
theorem thomaSpec_pureBeta_stableJackQ_eq_zero_of_lt {θ : ℝ} (hθ : 0 < θ) {m n : ℕ}
    (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i) {lam : n.Partition}
    (hlt : m < lam.conjugate.parts.card) :
    thomaSpec θ (ThomaCone.pureBeta b hb) (SymmetricFunction.stableJackQ hθ lam) = 0 := by
  rw [thomaSpec_pureBeta_stableJackQ, jackPolyPart_of_lt θ⁻¹ hlt, map_zero]

/-- **Constant pure beta evaluation (`eqn:jack_eval_beta`)**:
$$Q_\lambda(\Beta((c/\theta)^m); \theta) = c^{|\lambda|} P_{\lambda'}(1^m; \theta^{-1}).$$ -/
theorem thomaSpec_pureBeta_const_div_stableJackQ {θ c : ℝ} (hθ : 0 < θ) (hc : 0 ≤ c)
    (m : ℕ) {n : ℕ} (lam : n.Partition) :
    thomaSpec θ (ThomaCone.pureBeta (fun _ : Fin m ↦ c / θ) (fun _ ↦ div_nonneg hc hθ.le))
        (SymmetricFunction.stableJackQ hθ lam) =
      c ^ n *
        MvPolynomial.eval (fun _ : Fin m ↦ (1 : ℝ)) (jackPolyPart m θ⁻¹ lam.conjugate) := by
  have hhom : (jackPolyPart m θ⁻¹ lam.conjugate).IsHomogeneous n :=
    (mem_symmetricHomogeneousSubmodule.mp
      (jackPolyPart_mem_symmetricHomogeneousSubmodule (inv_pos.mpr hθ) lam.conjugate)).2
  rw [thomaSpec_pureBeta_stableJackQ]
  have hmul : (fun _ : Fin m ↦ θ * (c / θ)) = fun _ ↦ c * (1 : ℝ) := by
    ext _; rw [mul_div_cancel₀ c hθ.ne', mul_one]
  rw [hmul, eval_smul_of_isHomogeneous hhom c (fun _ : Fin m ↦ (1 : ℝ))]

/-- **Explicit hook-product form of constant pure beta evaluation**:
$$Q_\lambda(\Beta((c/\theta)^m); \theta)
  = c^{|\lambda|} \prod_{(i,j) \in \lambda} \frac{m + \theta i - j}
      {a_\lambda(i, j) + \theta l_\lambda(i, j) + 1}.$$ -/
theorem thomaSpec_pureBeta_const_div_stableJackQ_eq_prod {θ c : ℝ} (hθ : 0 < θ) (hc : 0 ≤ c)
    (m : ℕ) {n : ℕ} (lam : n.Partition) :
    thomaSpec θ (ThomaCone.pureBeta (fun _ : Fin m ↦ c / θ) (fun _ ↦ div_nonneg hc hθ.le))
        (SymmetricFunction.stableJackQ hθ lam) =
      c ^ n * ∏ s ∈ (YoungDiagram.ofPartition lam).cells,
        ((m : ℝ) + θ * (s.1 : ℝ) - (s.2 : ℝ)) / jackUpperHook θ lam s := by
  rw [thomaSpec_pureBeta_const_div_stableJackQ hθ hc m lam,
    eval_one_jackPolyPart_eq_prod m (inv_pos.mpr hθ) lam.conjugate, prod_cells_conjugate]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [jackLowerHook_inv_conjugate hθ.ne' lam s.swap, Prod.swap_swap, Prod.fst_swap,
    Prod.snd_swap]
  field_simp [hθ.ne']

/-- **Pure beta evaluation of $P_\lambda$**:
$$P_\lambda(\Beta(b); \theta) = j_\lambda(\theta)
P_{\lambda'}(\theta b_0, \dots, \theta b_{m-1}; \theta^{-1}).$$ -/
theorem thomaSpec_pureBeta_stableJackP {θ : ℝ} (hθ : 0 < θ) {m n : ℕ} (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) (lam : n.Partition) :
    thomaSpec θ (ThomaCone.pureBeta b hb) (SymmetricFunction.stableJackP hθ lam) =
      jackHookRatio θ lam *
        MvPolynomial.eval (fun i ↦ θ * b i) (jackPolyPart m θ⁻¹ lam.conjugate) := by
  have h := congrArg (jackHookRatio θ lam * ·) (thomaSpec_pureBeta_stableJackQ hθ b hb lam)
  rw [← smul_eq_mul, ← map_smul, stableJackQ_eq_jackHookRatio_inv_smul_stableJackP, smul_smul,
    mul_inv_cancel₀ (jackHookRatio_pos hθ lam).ne', one_smul] at h
  exact h

/-- **Exact Plancherel evaluation of $Q_\lambda$ (`eq:formal_pure_plancherel`)**: for $\theta > 0$,
$t \ge 0$, and $\lambda \vdash n$,
$$Q_\lambda(\mathrm{Planch}(t/\theta); \theta)
  = \prod_{s \in \lambda} \frac{t}{a_\lambda(s) + \theta l_\lambda(s) + 1}.$$ -/
theorem thomaSpec_plancherel_stableJackQ {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) {n : ℕ}
    (lam : n.Partition) :
    thomaSpec θ (ThomaCone.plancherel (t / θ) (div_nonneg ht hθ.le))
        (SymmetricFunction.stableJackQ hθ lam) =
      ∏ s ∈ (YoungDiagram.ofPartition lam).cells, t / jackUpperHook θ lam s := by
  rw [stableJackQ_eq_jackHookRatio_inv_smul_stableJackP, map_smul, smul_eq_mul,
    thomaSpec_plancherel_stableJackP hθ ht lam, jackHookRatio_def, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [inv_div, div_mul_div_comm, mul_comm (jackUpperHook θ lam s)]
  exact mul_div_mul_left t (jackUpperHook θ lam s) (jackLowerHook_pos hθ lam s).ne'

/-- Strict positivity of $Q_\lambda(\mathrm{Planch}(t/\theta); \theta)$ for $t > 0, \theta > 0$. -/
theorem thomaSpec_plancherel_stableJackQ_pos {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) {n : ℕ}
    (lam : n.Partition) :
    0 < thomaSpec θ (ThomaCone.plancherel (t / θ) (div_nonneg ht.le hθ.le))
        (SymmetricFunction.stableJackQ hθ lam) := by
  rw [thomaSpec_plancherel_stableJackQ hθ ht.le lam]
  exact Finset.prod_pos fun s _ ↦ div_pos ht (jackUpperHook_pos hθ.le lam s)

end Evaluations

/-! ### 3. Jack-Positivity and Skew-Jack-Positivity of Specializations -/

section JackPositivity

/-- A specialization $\rho : \Lambda_{\mathbb{R}} \to \mathbb{R}$ is **Jack-positive** (at
parameter $\theta > 0$) if $\rho(P_\lambda(\cdot; \theta)) \ge 0$ for all partitions $\lambda$. -/
def IsJackPositive {θ : ℝ} (hθ : 0 < θ) (ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ) : Prop :=
  ∀ {n : ℕ} (lam : n.Partition), 0 ≤ ρ (SymmetricFunction.stableJackP hθ lam)

@[simp, grind =]
theorem isJackPositive_iff {θ : ℝ} (hθ : 0 < θ) (ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ) :
    IsJackPositive hθ ρ ↔
      ∀ {n : ℕ} (lam : n.Partition), 0 ≤ ρ (SymmetricFunction.stableJackP hθ lam) :=
  Iff.rfl

/-- Characterization of `IsJackPositive` in the $Q$-normalized Jack basis. -/
theorem isJackPositive_iff_stableJackQ {θ : ℝ} (hθ : 0 < θ)
    (ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ) :
    IsJackPositive hθ ρ ↔
      ∀ {n : ℕ} (lam : n.Partition), 0 ≤ ρ (SymmetricFunction.stableJackQ hθ lam) := by
  refine ⟨fun h n lam ↦ ?_, fun h n lam ↦ ?_⟩
  · rw [stableJackQ_eq_jackHookRatio_inv_smul_stableJackP, map_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (jackHookRatio_pos hθ lam).le) (h lam)
  · have hq := h lam
    rw [stableJackQ_eq_jackHookRatio_inv_smul_stableJackP, map_smul, smul_eq_mul] at hq
    exact nonneg_of_mul_nonneg_right hq (inv_pos.mpr (jackHookRatio_pos hθ lam))

/-- A specialization $\rho : \Lambda_{\mathbb{R}} \to \mathbb{R}$ is **skew-Jack-positive** (at
parameter $\theta > 0$) if $\rho(Q_{\lambda/\mu}(\cdot; \theta)) \ge 0$ for all partitions
$\lambda, \mu$. -/
def IsSkewJackPositive {θ : ℝ} (hθ : 0 < θ)
    (ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ) : Prop :=
  ∀ {n m : ℕ} (lam : n.Partition) (mu : m.Partition),
    0 ≤ ρ (SymmetricFunction.skewJackQ hθ lam mu)

@[simp, grind =]
theorem isSkewJackPositive_iff {θ : ℝ} (hθ : 0 < θ)
    (ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ) :
    IsSkewJackPositive hθ ρ ↔
      ∀ {n m : ℕ} (lam : n.Partition) (mu : m.Partition),
        0 ≤ ρ (SymmetricFunction.skewJackQ hθ lam mu) :=
  Iff.rfl

/-- Characterization of `IsSkewJackPositive` in terms of $P_{\lambda/\mu}$. -/
theorem isSkewJackPositive_iff_skewJackP {θ : ℝ} (hθ : 0 < θ)
    (ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ) :
    IsSkewJackPositive hθ ρ ↔
      ∀ {n m : ℕ} (lam : n.Partition) (mu : m.Partition),
        0 ≤ ρ (SymmetricFunction.skewJackP hθ lam mu) := by
  refine ⟨fun h n m lam mu ↦ ?_, fun h n m lam mu ↦ ?_⟩
  · rw [skewJackP_eq_smul_skewJackQ, map_smul, smul_eq_mul]
    exact mul_nonneg (div_nonneg (jackHookRatio_pos hθ lam).le (jackHookRatio_pos hθ mu).le)
      (h lam mu)
  · rw [skewJackQ_eq_smul_skewJackP, map_smul, smul_eq_mul]
    exact mul_nonneg (div_nonneg (jackHookRatio_pos hθ mu).le (jackHookRatio_pos hθ lam).le)
      (h lam mu)

/-- Every skew-Jack-positive specialization is Jack-positive. -/
theorem IsSkewJackPositive.isJackPositive {θ : ℝ} {hθ : 0 < θ}
    {ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ} (hρ : IsSkewJackPositive hθ ρ) :
    IsJackPositive hθ ρ :=
  (isJackPositive_iff_stableJackQ hθ ρ).mpr fun lam ↦ by
    simpa [SymmetricFunction.skewJackQ_zero_right] using
      hρ lam (Nat.Partition.indiscrete 0)

private lemma partition_eq_of_eq_zero {m : ℕ} (hm : m = 0) (ν₁ ν₂ : m.Partition) :
    ν₁ = ν₂ := by
  subst hm
  exact Subsingleton.elim _ _

private lemma stableJackP_zero_eq_one {θ : ℝ} (hθ : 0 < θ) (mu : (0 : ℕ).Partition) :
    SymmetricFunction.stableJackP hθ mu = 1 := by
  have h0 : mu = Nat.Partition.indiscrete 0 := Subsingleton.elim _ _
  subst h0
  have h1 : TauCeti.stableJackP hθ (Nat.Partition.indiscrete 0) =
      stableMsymm ℝ (Nat.Partition.indiscrete 0) := by
    have hrepr := (stableMsymmBasis ℝ 0).sum_repr
      (TauCeti.stableJackP hθ (Nat.Partition.indiscrete 0))
    rw [Finset.sum_eq_single (Nat.Partition.indiscrete 0)
      (fun ν _ hν ↦ absurd (Subsingleton.elim ν _) hν) (fun h ↦ absurd (mem_univ _) h),
      stableMsymmBasis_repr_stableJackP_self, one_smul, stableMsymmBasis_apply] at hrepr
    exact hrepr.symm
  rw [SymmetricFunction.stableJackP_def, h1, stableMsymm_zero,
    SymmetricFunction.of_stableSymmetricOne]

private lemma stableJackQ_zero_eq_one {θ : ℝ} (hθ : 0 < θ) (mu : (0 : ℕ).Partition) :
    SymmetricFunction.stableJackQ hθ mu = 1 := by
  rw [SymmetricFunction.stableJackQ_eq_inv_smul_stableJackP, stableJackNorm_zero, inv_one, one_smul,
    stableJackP_zero_eq_one hθ mu]

private lemma stableJackP_of_deg_zero {θ : ℝ} (hθ : 0 < θ) {d : ℕ} (hd : d = 0)
    (mu : d.Partition) : SymmetricFunction.stableJackP hθ mu = 1 := by
  subst hd
  exact stableJackP_zero_eq_one hθ mu

private lemma stableJackQ_of_deg_zero {θ : ℝ} (hθ : 0 < θ) {d : ℕ} (hd : d = 0)
    (mu : d.Partition) : SymmetricFunction.stableJackQ hθ mu = 1 := by
  subst hd
  exact stableJackQ_zero_eq_one hθ mu

private lemma skewJackQ_of_same_deg {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam mu : n.Partition) :
    SymmetricFunction.skewJackQ hθ lam mu = if lam = mu then 1 else 0 := by
  rw [SymmetricFunction.skewJackQ_def, ite_eq_left le_rfl]
  let ν₀ : (n - n).Partition := Nat.Partition.indiscrete (n - n)
  rw [Finset.sum_eq_single ν₀
    (fun ν _ hν ↦ absurd (partition_eq_of_eq_zero (Nat.sub_self n) ν ν₀) hν)
    (fun h ↦ absurd (mem_univ _) h)]
  rw [stableJackP_of_deg_zero hθ (Nat.sub_self n) ν₀,
    stableJackQ_of_deg_zero hθ (Nat.sub_self n) ν₀,
    mul_one, PaperLib.SymmetricFunction.jackInner_comm,
    SymmetricFunction.jackInner_stableJackP_stableJackQ]
  have hsig : (⟨n, mu⟩ : Σ k : ℕ, k.Partition) = ⟨n, lam⟩ ↔ lam = mu :=
    ⟨fun h ↦ by cases h; rfl, fun h ↦ by subst h; rfl⟩
  simp [hsig]

private lemma counitAlgHom_of_stablePsum {k : ℕ} (hk : k ≠ 0) :
    Bialgebra.counitAlgHom ℝ (SymmetricFunction ℝ)
      (DirectSum.of _ k (stablePsum ℝ hk)) = 0 := by
  rw [Bialgebra.counitAlgHom_apply, counit_of_ne_zero ℝ hk]

private lemma counitAlgHom_of_deg_pos {d : ℕ} (hd : 0 < d) (g : stableSymmetricSubmodule ℝ d) :
    Bialgebra.counitAlgHom ℝ (SymmetricFunction ℝ) (DirectSum.of _ d g) = 0 := by
  have hexp : (DirectSum.of _ d g : SymmetricFunction ℝ) =
      ∑ μ : d.Partition, (stablePsumBasis ℝ d).repr g μ •
        DirectSum.of _ d (stablePsumPartBases ℝ μ) := by
    conv_lhs => rw [← (stablePsumBasis ℝ d).sum_repr g, ← DirectSum.lof_eq_of (R := ℝ)]
    simp only [map_sum, map_smul, DirectSum.lof_eq_of, stablePsumBasis_apply]
  rw [hexp, map_sum]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  rw [map_smul, smul_eq_mul, of_stablePsumPart_bases]
  have hmem : ∃ x ∈ μ.parts, 0 < x := by
    by_contra hno
    push Not at hno
    have hsum0 : μ.parts.sum = 0 :=
      Multiset.sum_eq_zero fun x hx ↦ Nat.eq_zero_of_le_zero (hno x hx)
    rw [μ.parts_sum] at hsum0
    omega
  obtain ⟨x, hx, _⟩ := hmem
  have hp : Bialgebra.counitAlgHom ℝ (SymmetricFunction ℝ) (Multiset.pmap (fun k hk ↦
      (DirectSum.of _ k (stablePsum ℝ (Nat.pos_iff_ne_zero.mp hk)) : SymmetricFunction ℝ))
      μ.parts (fun _ hk ↦ μ.parts_pos hk)).prod = 0 := by
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff]
    exact Multiset.mem_map.mpr ⟨_, Multiset.mem_pmap.mpr ⟨x, hx, rfl⟩,
      counitAlgHom_of_stablePsum _⟩
  rw [hp, mul_zero]

/-- The counit specialization $f \mapsto f(0, 0, \dots)$ is skew-Jack-positive. -/
theorem isSkewJackPositive_counit {θ : ℝ} (hθ : 0 < θ) :
    IsSkewJackPositive hθ (Bialgebra.counitAlgHom ℝ (SymmetricFunction ℝ)) := by
  intro n m lam mu
  by_cases hlt : n < m
  · rw [SymmetricFunction.skewJackQ_eq_zero_of_lt hθ hlt, map_zero]
  · have hmn : m ≤ n := Nat.le_of_not_lt hlt
    rcases eq_or_lt_of_le hmn with rfl | hmlt
    · rw [skewJackQ_of_same_deg hθ lam mu]
      split_ifs <;> simp
    · have hdeg : SymmetricFunction.skewJackQ hθ lam mu =
          DirectSum.of _ (n - m)
            (∑ ν : (n - m).Partition,
              PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ lam)
                (SymmetricFunction.stableJackP hθ mu * SymmetricFunction.stableJackP hθ ν) •
                TauCeti.stableJackQ hθ ν) := by
        rw [SymmetricFunction.skewJackQ_def, ite_eq_left hmn, ← DirectSum.lof_eq_of (R := ℝ),
          map_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [map_smul, DirectSum.lof_eq_of, ← SymmetricFunction.stableJackQ_def]
      rw [hdeg, counitAlgHom_of_deg_pos (Nat.sub_pos_of_lt hmlt)]

/-- The counit specialization is Jack-positive. -/
theorem isJackPositive_counit {θ : ℝ} (hθ : 0 < θ) :
    IsJackPositive hθ (Bialgebra.counitAlgHom ℝ (SymmetricFunction ℝ)) :=
  IsSkewJackPositive.isJackPositive (isSkewJackPositive_counit hθ)

/-- Every pure alpha specialization $\Alpha(a)$ is Jack-positive for $\theta > 0$. -/
theorem isJackPositive_pureAlpha {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (a : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    IsJackPositive hθ (thomaSpec θ (ThomaCone.pureAlpha a ha)) := by
  intro n lam
  rw [thomaSpec_pureAlpha_stableJackP hθ a ha lam]
  by_cases hcard : lam.parts.card ≤ m
  · rw [jackPolyPart_of_le θ hcard, MvPolynomial.eval_eq']
    refine Finset.sum_nonneg fun d _ ↦ mul_nonneg (coeff_jackPoly_nonneg hθ _ d) ?_
    exact Finset.prod_nonneg fun i _ ↦ pow_nonneg (ha i) (d i)
  · rw [jackPolyPart_of_lt θ (not_le.mp hcard), map_zero]

/-- Every pure beta specialization $\Beta(b)$ is Jack-positive for $\theta > 0$. -/
theorem isJackPositive_pureBeta {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) :
    IsJackPositive hθ (thomaSpec θ (ThomaCone.pureBeta b hb)) :=
  (isJackPositive_iff_stableJackQ hθ _).mpr fun {n} lam ↦ by
    rw [thomaSpec_pureBeta_stableJackQ hθ b hb lam]
    by_cases hcard : lam.conjugate.parts.card ≤ m
    · rw [jackPolyPart_of_le θ⁻¹ hcard, MvPolynomial.eval_eq']
      refine Finset.sum_nonneg fun d _ ↦
        mul_nonneg (coeff_jackPoly_nonneg (inv_pos.mpr hθ) _ d) ?_
      exact Finset.prod_nonneg fun i _ ↦ pow_nonneg (mul_nonneg hθ.le (hb i)) (d i)
    · rw [jackPolyPart_of_lt θ⁻¹ (not_le.mp hcard), map_zero]

/-- Every Plancherel specialization $\mathrm{Planch}(\delta)$ ($\delta \ge 0$) is Jack-positive
for $\theta > 0$. -/
theorem isJackPositive_plancherel {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 ≤ δ) :
    IsJackPositive hθ (thomaSpec θ (ThomaCone.plancherel δ hδ)) := by
  intro n lam
  have hpl := thomaSpec_plancherel_stableJackP hθ (mul_nonneg hδ hθ.le) lam
  have hdiv : δ * θ / θ = δ := mul_div_cancel_right₀ δ hθ.ne'
  have hcongr : thomaSpec θ (ThomaCone.plancherel δ hδ) =
      thomaSpec θ (ThomaCone.plancherel (δ * θ / θ)
        (div_nonneg (mul_nonneg hδ hθ.le) hθ.le)) := by
    congr 1
    ext <;> simp [hdiv]
  rw [hcongr, hpl]
  exact Finset.prod_nonneg fun s _ ↦
    div_nonneg (mul_nonneg hδ hθ.le) (jackLowerHook_pos hθ lam s).le

/-- Pointwise limits preserve `IsJackPositive`. -/
theorem isJackPositive_of_tendsto {θ : ℝ} (hθ : 0 < θ)
    {ρs : ℕ → SymmetricFunction ℝ →ₐ[ℝ] ℝ}
    {ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ}
    (htend : ∀ x, Filter.Tendsto (fun k ↦ ρs k x) Filter.atTop (nhds (ρ x)))
    (hpos : ∀ k, IsJackPositive hθ (ρs k)) :
    IsJackPositive hθ ρ := fun lam ↦
  ge_of_tendsto (htend (SymmetricFunction.stableJackP hθ lam))
    (Filter.Eventually.of_forall fun k ↦ hpos k lam)

/-- Pointwise limits preserve `IsSkewJackPositive`. -/
theorem isSkewJackPositive_of_tendsto {θ : ℝ} (hθ : 0 < θ)
    {ρs : ℕ → SymmetricFunction ℝ →ₐ[ℝ] ℝ}
    {ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ}
    (htend : ∀ x, Filter.Tendsto (fun k ↦ ρs k x) Filter.atTop (nhds (ρ x)))
    (hpos : ∀ k, IsSkewJackPositive hθ (ρs k)) :
    IsSkewJackPositive hθ ρ := fun lam mu ↦
  ge_of_tendsto (htend (SymmetricFunction.skewJackQ hθ lam mu))
    (Filter.Eventually.of_forall fun k ↦ hpos k lam mu)

/-- Closure of `IsSkewJackPositive` under specialization union `specUnion` (via `Q_skew`). -/
theorem isSkewJackPositive_specUnion {θ : ℝ} {hθ : 0 < θ}
    {ρ₁ ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] ℝ}
    (h₁ : IsSkewJackPositive hθ ρ₁) (h₂ : IsSkewJackPositive hθ ρ₂) :
    IsSkewJackPositive hθ (PaperLib.SymmetricFunction.specUnion ρ₁ ρ₂) := fun lam mu ↦ by
  rw [specUnion_skewJackQ]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun ν _ ↦
    mul_nonneg (h₁ ν mu) (h₂ lam ν)

/-- Closure of `IsSkewJackPositive` under $k$-fold specialization union `specNSmul`. -/
theorem isSkewJackPositive_specNSmul {θ : ℝ} {hθ : 0 < θ} (k : ℕ)
    {ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ} (hρ : IsSkewJackPositive hθ ρ) :
    IsSkewJackPositive hθ (PaperLib.SymmetricFunction.specNSmul k ρ) := by
  induction k with
  | zero =>
    intro n m lam mu
    rw [specNSmul_zero]
    simpa using isSkewJackPositive_counit hθ lam mu
  | succ k ih =>
    rw [specNSmul_succ]
    exact isSkewJackPositive_specUnion ih hρ

/-- $\omega_\theta$ duality for `IsSkewJackPositive`: if $\rho$ is skew-Jack-positive at
parameter $\theta^{-1}$, then $\rho \circ \omega_\theta$ is skew-Jack-positive at $\theta$. -/
theorem isSkewJackPositive_omegaTheta {θ : ℝ} (hθ : 0 < θ)
    {ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ} (hρ : IsSkewJackPositive (inv_pos.mpr hθ) ρ) :
    IsSkewJackPositive hθ (ρ.comp (PaperLib.SymmetricFunction.omegaTheta θ).toAlgHom) :=
  fun lam mu ↦ by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, SymmetricFunction.omegaTheta_skewJackQ hθ lam mu]
    exact (isSkewJackPositive_iff_skewJackP (inv_pos.mpr hθ) ρ).mp hρ
      lam.conjugate mu.conjugate

/-- Splitting a finite pure alpha specialization into a `specUnion` of its prefix and last
coordinate. -/
theorem thomaSpec_pureAlpha_succ_eq_specUnion (θ : ℝ) {m : ℕ} (a : Fin (m + 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    thomaSpec θ (ThomaCone.pureAlpha a ha) =
      PaperLib.SymmetricFunction.specUnion
        (thomaSpec θ (ThomaCone.pureAlpha (fun i : Fin m ↦ a i.castSucc)
          fun i ↦ ha i.castSucc))
        (thomaSpec θ (ThomaCone.pureAlpha (fun _ : Fin 1 ↦ a (Fin.last m))
          fun _ ↦ ha (Fin.last m))) := by
  refine algHom_ext_psum.mpr fun k hk ↦ ?_
  rw [specUnion_of_stablePsum _ _ hk, thomaSpec_pureAlpha, thomaSpec_pureAlpha,
    thomaSpec_pureAlpha]
  simp only [AlgHom.comp_apply, specialization_of, coe_stableSymmetricProj_stablePsum, psum,
    map_sum, map_pow, aeval_X]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_one]

/-- Splitting a finite pure beta specialization into a `specUnion` of its prefix and last
coordinate. -/
theorem thomaSpec_pureBeta_succ_eq_specUnion {θ : ℝ} (hθ : 0 < θ) {m : ℕ}
    (b : Fin (m + 1) → ℝ) (hb : ∀ i, 0 ≤ b i) :
    thomaSpec θ (ThomaCone.pureBeta b hb) =
      PaperLib.SymmetricFunction.specUnion
        (thomaSpec θ (ThomaCone.pureBeta (fun i : Fin m ↦ b i.castSucc) fun i ↦ hb i.castSucc))
        (thomaSpec θ (ThomaCone.pureBeta (fun _ : Fin 1 ↦ b (Fin.last m))
          fun _ ↦ hb (Fin.last m))) := by
  refine algHom_ext_psum.mpr fun k hk ↦ ?_
  rw [specUnion_of_stablePsum _ _ hk, thomaSpec_pureBeta hθ, thomaSpec_pureBeta hθ,
    thomaSpec_pureBeta hθ]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omegaTheta_of_stablePsum hθ.ne' hk,
    map_smul, smul_eq_mul, thomaSpec_pureAlpha, specialization_of,
    coe_stableSymmetricProj_stablePsum, psum, map_sum, map_pow, aeval_X]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_one, mul_add]

/-- Homogeneous scaling of a 1-variable pure alpha specialization on `skewJackQ`. -/
theorem thomaSpec_pureAlpha_singleton_skewJackQ {θ c : ℝ} (hθ : 0 < θ) (hc : 0 ≤ c)
    {n m : ℕ} (lam : n.Partition) (mu : m.Partition) :
    thomaSpec θ (ThomaCone.pureAlpha (fun _ : Fin 1 ↦ c) fun _ ↦ hc)
        (SymmetricFunction.skewJackQ hθ lam mu) =
      c ^ (n - m) * thomaSpec θ (ThomaCone.pureAlpha (fun _ : Fin 1 ↦ 1) fun _ ↦ zero_le_one)
        (SymmetricFunction.skewJackQ hθ lam mu) := by
  by_cases hmn : m ≤ n
  · have hdeg : SymmetricFunction.skewJackQ hθ lam mu =
        DirectSum.of _ (n - m)
          (∑ ν : (n - m).Partition,
            PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ lam)
              (SymmetricFunction.stableJackP hθ mu * SymmetricFunction.stableJackP hθ ν) •
              TauCeti.stableJackQ hθ ν) := by
      rw [SymmetricFunction.skewJackQ_def, ite_eq_left hmn, ← DirectSum.lof_eq_of (R := ℝ),
        map_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [map_smul, DirectSum.lof_eq_of, ← SymmetricFunction.stableJackQ_def]
    let g := ∑ ν : (n - m).Partition,
      PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ lam)
        (SymmetricFunction.stableJackP hθ mu * SymmetricFunction.stableJackP hθ ν) •
        TauCeti.stableJackQ hθ ν
    let P : MvPolynomial (Fin 1) ℝ :=
      (stableSymmetricProj ℝ (n - m) 1 g : MvPolynomial (Fin 1) ℝ)
    have hhom : P.IsHomogeneous (n - m) :=
      (mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj ℝ (n - m) 1 g).2).2
    rw [hdeg, thomaSpec_pureAlpha, thomaSpec_pureAlpha, AlgHom.comp_apply, AlgHom.comp_apply,
      specialization_of, aeval_real_eq_eval]
    have hc_eq : (fun _ : Fin 1 ↦ c) = fun i ↦ c * (fun _ : Fin 1 ↦ (1 : ℝ)) i := by
      ext i; simp
    change MvPolynomial.eval (fun _ : Fin 1 ↦ c) P =
      c ^ (n - m) * MvPolynomial.eval (fun _ : Fin 1 ↦ 1) P
    rw [hc_eq]
    exact eval_smul_of_isHomogeneous hhom c (fun _ : Fin 1 ↦ 1)
  · rw [SymmetricFunction.skewJackQ_eq_zero_of_lt hθ (lt_of_not_ge hmn), map_zero, map_zero,
      mul_zero]

private lemma jackPolyPart_one_indiscrete {θ : ℝ} (hθ : 0 < θ) (r : ℕ) :
    jackPolyPart 1 θ (Nat.Partition.indiscrete r) = X (0 : Fin 1) ^ r := by
  have hhom : (jackPolyPart 1 θ (Nat.Partition.indiscrete r)).IsHomogeneous r :=
    (mem_symmetricHomogeneousSubmodule.mp
      (jackPolyPart_mem_symmetricHomogeneousSubmodule hθ (Nat.Partition.indiscrete r))).2
  have hcard : (Nat.Partition.indiscrete r).parts.card ≤ 1 := by
    by_cases hr : r = 0
    · subst hr; simp
    · simp [Nat.Partition.indiscrete_parts hr]
  have hpart : partTuple 1 (Nat.Partition.indiscrete r) = fun _ : Fin 1 ↦ r := by
    ext i
    fin_cases i
    by_cases hr : r = 0
    · subst hr; simp [partTuple_def]
    · simp [partTuple_def, Nat.Partition.indiscrete_parts hr]
  have hcoeff :
      (jackPolyPart 1 θ (Nat.Partition.indiscrete r)).coeff (Finsupp.single 0 r) = 1 := by
    rw [jackPolyPart_of_le θ hcard, hpart]
    have hanti : Antitone (fun _ : Fin 1 ↦ r) := fun _ _ _ ↦ le_rfl
    have hsym : Finsupp.equivFunOnFinite.symm (fun _ : Fin 1 ↦ r) = Finsupp.single 0 r :=
      Finsupp.ext fun i ↦ by fin_cases i; simp
    rw [← hsym]
    exact coeff_jackPoly_self hθ hanti
  have hdeg1 :
      ∀ d : Fin 1 →₀ ℕ, d ∈ (jackPolyPart 1 θ (Nat.Partition.indiscrete r)).support →
        d = Finsupp.single 0 r := fun d hd ↦ by
    have hwt := hhom (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply] at hwt
    have hd0 : d 0 = r := by simpa [Finsupp.sum_fintype] using hwt
    exact Finsupp.ext fun i ↦ by fin_cases i; simp [hd0]
  rw [(jackPolyPart 1 θ (Nat.Partition.indiscrete r)).as_sum,
    Finset.sum_eq_single (Finsupp.single 0 r)
      (fun d hd hne ↦ absurd (hdeg1 d hd) hne)
      (fun hnot ↦ by
        exfalso
        exact hnot (mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))),
    hcoeff, MvPolynomial.X_pow_eq_monomial]

/-- Exact inner-product expression for the 1-variable pure alpha evaluation of `skewJackQ`:
$$Q_{\lambda/\mu}(\Alpha(1); \theta) = \langle Q_\lambda, P_\mu Q_{(n - m)} \rangle_\theta$$
for $m \le n$. -/
theorem thomaSpec_pureAlpha_singleton_one_skewJackQ_eq {θ : ℝ} (hθ : 0 < θ) {n m : ℕ}
    (hmn : m ≤ n) (lam : n.Partition) (mu : m.Partition) :
    thomaSpec θ (ThomaCone.pureAlpha (fun _ : Fin 1 ↦ 1) fun _ ↦ zero_le_one)
        (SymmetricFunction.skewJackQ hθ lam mu) =
      PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ lam)
        (SymmetricFunction.stableJackP hθ mu *
          SymmetricFunction.stableJackQ hθ (Nat.Partition.indiscrete (n - m))) := by
  rw [SymmetricFunction.skewJackQ_def, ite_eq_left hmn, map_sum]
  have hcard1 : ∀ ν : (n - m).Partition, ν.parts.card ≤ 1 →
      ν = Nat.Partition.indiscrete (n - m) := fun ν hν ↦ by
    by_cases hr : n - m = 0
    · exact partition_eq_of_eq_zero hr ν _
    · have hpos : 0 < ν.parts.card := by
        by_contra h0
        have h0' : ν.parts = 0 := Multiset.card_eq_zero.mp (by omega)
        have hs := ν.parts_sum
        rw [h0', Multiset.sum_zero] at hs
        exact hr hs.symm
      have h1 : ν.parts.card = 1 := by omega
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1
      have ha_eq : a = n - m := by
        have hs := ν.parts_sum
        rw [ha, Multiset.sum_singleton] at hs
        exact hs
      ext1
      rw [ha, ha_eq, Nat.Partition.indiscrete_parts hr]
  rw [Finset.sum_eq_single (Nat.Partition.indiscrete (n - m))]
  · rw [map_smul, smul_eq_mul, thomaSpec_pureAlpha_stableJackQ,
      jackPolyPart_one_indiscrete hθ (n - m), map_pow, eval_X]
    simp only [one_pow, mul_one]
    rw [SymmetricFunction.stableJackQ_eq_jackHookRatio_inv_smul_stableJackP hθ
      (Nat.Partition.indiscrete (n - m)), mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  · intro ν _ hν
    rw [map_smul, smul_eq_mul, thomaSpec_pureAlpha_stableJackQ]
    have hgt : 1 < ν.parts.card := by
      by_contra hle
      exact hν (hcard1 ν (Nat.le_of_not_lt hle))
    rw [jackPolyPart_of_lt θ hgt, map_zero, mul_zero, mul_zero]
  · intro h; exact absurd (mem_univ _) h

/-- Finite-truncation approximation of an arbitrary Thoma specialization $\rho_\omega$ ($\omega \in
\Omega$) by unions of finite pure alpha, finite pure beta, and Plancherel specializations. -/
theorem tendsto_thomaSpec_truncation {θ : ℝ} (hθ : 0 < θ) (ω : ThomaCone)
    (x : SymmetricFunction ℝ) :
    let δ' : ℝ := ω.delta - ∑' i, (ω.alpha i + ω.beta i)
    let hδ' : 0 ≤ δ' := sub_nonneg.mpr ω.tsum_add_le_delta
    let ρ : ℕ → (SymmetricFunction ℝ →ₐ[ℝ] ℝ) := fun K ↦
      PaperLib.SymmetricFunction.specUnion
        (thomaSpec θ (ThomaCone.pureAlpha (fun i : Fin K ↦ ω.alpha i.1)
          fun i ↦ ω.alpha_nonneg i.1))
        (PaperLib.SymmetricFunction.specUnion
          (thomaSpec θ (ThomaCone.pureBeta (fun i : Fin K ↦ ω.beta i.1)
            fun i ↦ ω.beta_nonneg i.1))
          (thomaSpec θ (ThomaCone.plancherel δ' hδ')))
    Filter.Tendsto (fun K ↦ ρ K x) Filter.atTop (nhds (thomaSpec θ ω x)) := by
  intro δ' hδ' ρ
  have hpsum : ∀ r : ℕ, Filter.Tendsto (fun K : ℕ ↦
        ρ K (DirectSum.of _ (r + 1) (stablePsum ℝ (Nat.succ_ne_zero r))))
      Filter.atTop
      (nhds (thomaSpec θ ω
        (DirectSum.of _ (r + 1) (stablePsum ℝ (Nat.succ_ne_zero r))))) := fun r ↦ by
    cases r with
    | zero =>
      have hsum_ab : Summable fun i ↦ ω.alpha i + ω.beta i :=
        ω.summable_alpha.add ω.summable_beta
      have ht := (hsum_ab.hasSum.tendsto_sum_nat).add_const δ'
      have hlim : (∑' i, (ω.alpha i + ω.beta i)) + δ' = ω.delta := by
        dsimp [δ']; ring
      rw [hlim] at ht
      change Filter.Tendsto
        (fun K ↦ ρ K (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero))) Filter.atTop
        (nhds (thomaSpec θ ω (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero))))
      rw [thomaSpec_of_stablePsum_one]
      refine ht.congr fun K ↦ ?_
      dsimp only [ρ]
      rw [specUnion_of_stablePsum _ _ one_ne_zero, specUnion_of_stablePsum _ _ one_ne_zero,
        thomaSpec_of_stablePsum_one, thomaSpec_of_stablePsum_one, thomaSpec_of_stablePsum_one,
        ThomaCone.pureAlpha_delta, ThomaCone.pureBeta_delta, ThomaCone.plancherel_delta,
        ← add_assoc, ← Finset.sum_add_distrib,
        Fin.sum_univ_eq_sum_range (fun i ↦ ω.alpha i + ω.beta i) K]
    | succ r' =>
      let k := r' + 2
      have hk2 : 2 ≤ k := by omega
      have hterm := summable_thomaSpec_term θ ω (by omega : 1 ≤ k)
      have ht := hterm.hasSum.tendsto_sum_nat
      change Filter.Tendsto
        (fun K ↦ ρ K (DirectSum.of _ k (stablePsum ℝ (Nat.succ_ne_zero (r' + 1)))))
          Filter.atTop
        (nhds (thomaSpec θ ω (DirectSum.of _ k (stablePsum ℝ (Nat.succ_ne_zero (r' + 1))))))
      rw [thomaSpec_of_stablePsum_of_two_le θ ω hk2]
      refine ht.congr fun K ↦ ?_
      dsimp only [ρ]
      rw [specUnion_of_stablePsum _ _ (Nat.succ_ne_zero (r' + 1)),
        specUnion_of_stablePsum _ _ (Nat.succ_ne_zero (r' + 1)),
        thomaSpec_pureAlpha, AlgHom.comp_apply, specialization_of,
        coe_stableSymmetricProj_stablePsum, psum, map_sum,
        thomaSpec_pureBeta hθ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        omegaTheta_of_stablePsum hθ.ne' (Nat.succ_ne_zero (r' + 1)), map_smul, smul_eq_mul,
        thomaSpec_pureAlpha, AlgHom.comp_apply, specialization_of,
        coe_stableSymmetricProj_stablePsum, psum, map_sum,
        thomaSpec_plancherel θ hδ' _, ite_eq_right (by omega)]
      simp only [map_pow, aeval_X, mul_pow, ← Finset.mul_sum, add_zero]
      have hθk : (-1 : ℝ) ^ (k - 1) * θ⁻¹ * θ ^ k = (-θ) ^ (k - 1) := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_lhs => rhs; rw [hk_eq, pow_succ']
        rw [mul_assoc, ← mul_assoc θ⁻¹ θ, inv_mul_cancel₀ hθ.ne', one_mul, ← mul_pow,
          neg_one_mul]
      rw [show (-1 : ℝ) ^ (k - 1) * θ⁻¹ * (θ ^ k * ∑ x : Fin K, ω.beta x.1 ^ k) =
          ((-1 : ℝ) ^ (k - 1) * θ⁻¹ * θ ^ k) * ∑ x : Fin K, ω.beta x.1 ^ k by ring,
        hθk, Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ ω.alpha i ^ k) K,
        Fin.sum_univ_eq_sum_range (fun i ↦ (-θ) ^ (k - 1) * ω.beta i ^ k) K,
        ← Finset.sum_add_distrib]
  obtain ⟨p, rfl⟩ := (psumAlgEquiv ℝ).surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [psumAlgEquiv_apply, psumAlgHom_def, aeval_C, AlgHom.commutes]
    exact tendsto_const_nhds
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p r ih =>
    simp only [map_mul, psumAlgEquiv_apply, psumAlgHom_X]
    exact ih.mul (hpsum r)

end JackPositivity

/-! ### 4. Positive and Negative Nontrivial Witnesses -/

section Witnesses

/-- Positive nontrivial witness: for every $\theta > 0$, there exists a specialization $\rho$ that
is Jack-positive, strictly positive on every $P_\lambda$, and nonvanishing on $p_2$. -/
theorem exists_isJackPositive {θ : ℝ} (hθ : 0 < θ) :
    ∃ ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ,
      IsJackPositive hθ ρ ∧
      (∀ {n : ℕ} (lam : n.Partition), 0 < ρ (SymmetricFunction.stableJackP hθ lam)) ∧
      (∃ ρ' : SymmetricFunction ℝ →ₐ[ℝ] ℝ,
        IsJackPositive hθ ρ' ∧
        ρ' (DirectSum.of _ 2 (stablePsum ℝ (by norm_num))) ≠ 0) := by
  refine ⟨thomaSpec θ (ThomaCone.plancherel (1 / θ) (div_nonneg zero_le_one hθ.le)),
    isJackPositive_plancherel hθ _,
    fun lam ↦ thomaSpec_plancherel_stableJackP_pos hθ zero_lt_one lam,
    thomaSpec θ (ThomaCone.pureAlpha ![2, 1] (fun i ↦ by fin_cases i <;> norm_num)),
    isJackPositive_pureAlpha hθ _ _, ?_⟩
  rw [thomaSpec_pureAlpha, AlgHom.comp_apply, specialization_of,
    coe_stableSymmetricProj_stablePsum, psum, map_sum, Fin.sum_univ_two]
  simp
  norm_num

/-- Negative nontrivial witness: for every $\theta > 0$, there exists a specialization $\rho$ that
is strictly positive on every power sum $p_k$ ($k \ge 1$) yet fails to be Jack-positive (and hence
also fails to be skew-Jack-positive). -/
theorem exists_not_isJackPositive {θ : ℝ} (hθ : 0 < θ) :
    ∃ ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ,
      (∀ {k : ℕ} (hk : k ≠ 0), 0 < ρ (DirectSum.of _ k (stablePsum ℝ hk))) ∧
      ¬ IsJackPositive hθ ρ ∧ ¬ IsSkewJackPositive hθ ρ := by
  let ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ :=
    psumLift fun k ↦ if k = 1 then (1 : ℝ) else 2
  have hnot : ¬ IsJackPositive hθ ρ := by
    intro hpos
    let lam : (2 : ℕ).Partition := Nat.Partition.ones 2
    have hlam_parts : lam.parts = {1, 1} := by
      rw [Nat.Partition.ones_parts]
      rfl
    have hlam_min : ∀ ν : (2 : ℕ).Partition, lam ≠ ν → ¬ lam.Dominates ν := by
      intro ν hne hdom
      have htake1 := Nat.Partition.dominates_iff.mp hdom 1
      have hlam_sort : lam.parts.sort (· ≥ ·) = [1, 1] :=
        (Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq, hlam_parts]; rfl)).eq_of_pairwise'
          (Multiset.pairwise_sort _ _) (by decide)
      rw [hlam_sort] at htake1
      cases hs : ν.parts.sort (· ≥ ·) with
      | nil =>
        have hsum := ν.sum_sort_parts
        rw [hs, List.sum_nil] at hsum
        omega
      | cons a tl =>
        have ha1 : a ≤ 1 := by simpa [hs] using htake1
        have hpair := Multiset.pairwise_sort ν.parts (· ≥ ·)
        rw [hs, List.pairwise_cons] at hpair
        have hall1 : ∀ x ∈ ν.parts, x = 1 := fun x hx ↦ by
          have hx_pos := ν.parts_pos hx
          have hx_sort : x ∈ a :: tl := hs ▸ (Multiset.mem_sort _).mpr hx
          rcases List.mem_cons.mp hx_sort with rfl | hxtl
          · omega
          · have hax : x ≤ a := hpair.1 x hxtl
            omega
        have hcard : ν.parts.card = 2 := by
          have hsum := ν.parts_sum
          rw [Multiset.eq_replicate.mpr ⟨rfl, hall1⟩, Multiset.sum_replicate, smul_eq_mul,
            mul_one] at hsum
          exact hsum
        exact hne (Nat.Partition.ext (by
          rw [hlam_parts, Multiset.eq_replicate.mpr ⟨rfl, hall1⟩, hcard]
          rfl))
    have hP_eq_m : TauCeti.stableJackP hθ lam = stableMsymm ℝ lam := by
      have hrepr := (stableMsymmBasis ℝ 2).sum_repr (TauCeti.stableJackP hθ lam)
      rw [Finset.sum_eq_single lam
        (fun ν _ hν ↦ by
          rw [stableMsymmBasis_repr_stableJackP_eq_zero_of_not_dominates hθ (hlam_min ν hν.symm),
            zero_smul])
        (fun h ↦ absurd (mem_univ _) h),
        stableMsymmBasis_repr_stableJackP_self, one_smul, stableMsymmBasis_apply] at hrepr
      exact hrepr.symm
    have h2 : (DirectSum.of _ 2 (stableMsymm ℝ lam) : SymmetricFunction ℝ) =
        ((1 / 2 : ℝ) • ((DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) ^ 2 -
          DirectSum.of _ 2 (stablePsum ℝ (by norm_num)))) := by
      refine SymmetricFunction.ext_specialization fun d ↦ ?_
      rw [map_smul, map_sub, map_pow, SymmetricFunction.specialization_of,
        coe_stableSymmetricProj_stableMsymm, SymmetricFunction.specialization_of,
        coe_stableSymmetricProj_stablePsum, SymmetricFunction.specialization_of,
        coe_stableSymmetricProj_stablePsum, psum, psum]
      have hsum_diff : (∑ i : Fin d, (X i : MvPolynomial (Fin d) ℝ) ^ 1) ^ 2 -
          ∑ i : Fin d, (X i : MvPolynomial (Fin d) ℝ) ^ 2 =
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (X i * X j : MvPolynomial (Fin d) ℝ) := by
        simp only [pow_one]
        rw [sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum,
          ← Finset.add_sum_erase Finset.univ (fun j ↦ (X i * X j : MvPolynomial (Fin d) ℝ))
            (Finset.mem_univ i),
          ← sq, add_sub_cancel_left]
      rw [hsum_diff]
      ext m
      rw [coeff_smul, smul_eq_mul, coeff_sum]
      simp_rw [coeff_sum, X, monomial_mul_monomial, one_mul, coeff_monomial]
      by_cases hdeg : m.degree = 2
      · rw [TauCeti.coeff_msymm ℝ lam hdeg]
        have hsum_m : ∑ x : Fin d, m x = 2 := by simpa [Finsupp.degree_eq_sum] using hdeg
        by_cases ha : ∃ a : Fin d, 2 ≤ m a
        · obtain ⟨a, ha⟩ := ha
          have hm_single : m = Finsupp.single a 2 := by
            refine Finsupp.ext fun x ↦ ?_
            by_cases hxa : x = a
            · subst hxa
              have hle : m x ≤ 2 := hsum_m ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ x)
              have hmx : m x = 2 := by omega
              simp [hmx]
            · have hle : m a + m x ≤ 2 := by
                rw [← hsum_m, ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ a)]
                exact Nat.add_le_add_left (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩)) _
              have hx0 : m x = 0 := by omega
              simp [hxa, hx0]
          have hwp_ne : TauCeti.weightPartition m hdeg ≠ lam := by
            intro hweq
            have hcard := congrArg (fun ν : (2 : ℕ).Partition ↦ ν.parts.card) hweq
            rw [TauCeti.weightPartition_parts, Multiset.card_map, Finset.card_val,
              hlam_parts] at hcard
            have hle1 : m.support.card ≤ 1 := by
              rw [hm_single]
              exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)
            simp at hcard
            omega
          rw [ite_eq_right hwp_ne]
          have hrhs0 : ∀ i : Fin d, ∀ j ∈ Finset.univ.erase i,
              Finsupp.single i 1 + Finsupp.single j 1 ≠ m := by
            intro i j hj heq
            have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
            have hj1 : Finsupp.single i (1 : ℕ) j + Finsupp.single j (1 : ℕ) j = 1 := by
              simp [hjne.symm]
            have hmj := congrArg (fun f : Fin d →₀ ℕ ↦ f j) heq
            rw [Finsupp.add_apply, hj1, hm_single, Finsupp.single_apply] at hmj
            split_ifs at hmj; omega
          rw [Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦
            ite_eq_right (hrhs0 i j hj), mul_zero]
        · push Not at ha
          have hm1 : ∀ x ∈ m.support, m x = 1 := fun x hx ↦ by
            have hpos := Finsupp.mem_support_iff.mp hx
            have hle := ha x
            omega
          have hcard2 : m.support.card = 2 := by
            have hsum_s : ∑ x ∈ m.support, m x = 2 :=
              (Finset.sum_subset (Finset.subset_univ _)
                (fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx)).trans hsum_m
            rw [Finset.sum_congr rfl hm1, Finset.sum_const, smul_eq_mul, mul_one] at hsum_s
            exact hsum_s
          obtain ⟨a, b, hab, hsupp⟩ := Finset.card_eq_two.mp hcard2
          have hma : m a = 1 := hm1 a (hsupp ▸ Finset.mem_insert_self a {b})
          have hmb : m b = 1 :=
            hm1 b (hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          have hwp_eq : TauCeti.weightPartition m hdeg = lam := by
            rw [Nat.Partition.ext_iff, TauCeti.weightPartition_parts, hlam_parts, hsupp]
            have hval : ({a, b} : Finset (Fin d)).val = a ::ₘ b ::ₘ 0 := by
              rw [Finset.insert_val_of_notMem (by simp [hab]), Finset.singleton_val]
              rfl
            rw [hval, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero, hma, hmb]
            rfl
          rw [ite_eq_left hwp_eq]
          have hm_eq : m = Finsupp.single a 1 + Finsupp.single b 1 := by
            refine Finsupp.ext fun x ↦ ?_
            by_cases hxa : x = a
            · subst hxa; simp [hab, hma]
            · by_cases hxb : x = b
              · subst hxb; simp [Ne.symm hab, hmb]
              · have hx_not : x ∉ m.support := by simp [hsupp, hxa, hxb]
                simp [Finsupp.notMem_support_iff.mp hx_not, hxa, hxb]
          have hrhs_iff : ∀ i : Fin d, ∀ j ∈ Finset.univ.erase i,
              (Finsupp.single i 1 + Finsupp.single j 1 = m) ↔
                (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
            intro i j hj
            have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
            constructor
            · intro heq
              have hi_supp : i ∈ m.support := by
                rw [Finsupp.mem_support_iff, ← heq]
                simp
              have hj_supp : j ∈ m.support := by
                rw [Finsupp.mem_support_iff, ← heq]
                simp
              rw [hsupp] at hi_supp hj_supp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi_supp hj_supp
              rcases hi_supp with rfl | rfl <;> rcases hj_supp with hj' | hj'
              · exact absurd hj' hjne
              · exact Or.inl ⟨rfl, hj'⟩
              · exact Or.inr ⟨rfl, hj'⟩
              · exact absurd hj' hjne
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact hm_eq.symm
              · rw [hm_eq, add_comm]
          have hsum_eval : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
              if Finsupp.single i 1 + Finsupp.single j 1 = m then (1 : ℝ) else 0) = 2 := by
            have hrew : ∀ i : Fin d, (∑ j ∈ Finset.univ.erase i,
                if Finsupp.single i 1 + Finsupp.single j 1 = m then (1 : ℝ) else 0) =
                if i = a ∨ i = b then 1 else 0 := fun i ↦ by
              by_cases hia : i = a
              · subst hia
                rw [ite_eq_left (Or.inl rfl),
                  Finset.sum_eq_single b
                    (fun j hj hjb ↦ ite_eq_right fun h ↦ by
                      rcases (hrhs_iff i j hj).mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩
                      · exact hjb rfl
                      · exact hab rfl)
                    (fun hb_not ↦ absurd (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
                      hb_not),
                  ite_eq_left ((hrhs_iff i b
                    (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)).mpr
                    (Or.inl ⟨rfl, rfl⟩))]
              · by_cases hib : i = b
                · subst hib
                  rw [ite_eq_left (Or.inr rfl),
                    Finset.sum_eq_single a
                      (fun j hj hja ↦ ite_eq_right fun h ↦ by
                        rcases (hrhs_iff i j hj).mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩
                        · exact hia rfl
                        · exact hja rfl)
                      (fun ha_not ↦ absurd (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)
                        ha_not),
                    ite_eq_left ((hrhs_iff i a
                      (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)).mpr
                      (Or.inr ⟨rfl, rfl⟩))]
                · rw [ite_eq_right fun h ↦ h.elim hia hib]
                  exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun h ↦ by
                    rcases (hrhs_iff i j hj).mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact hia rfl
                    · exact hib rfl
            simp_rw [hrew]
            rw [Finset.sum_eq_add a b hab
              (fun i _ hia ↦ ite_eq_right fun h ↦ h.elim hia.1 hia.2)
              (fun ha_not ↦ absurd (Finset.mem_univ a) ha_not)
              (fun hb_not ↦ absurd (Finset.mem_univ b) hb_not),
              ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
            norm_num
          rw [hsum_eval]
          norm_num
      · rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne ℝ lam hdeg]
        have hrhs0 : ∀ i : Fin d, ∀ j ∈ Finset.univ.erase i,
            Finsupp.single i 1 + Finsupp.single j 1 ≠ m := by
          intro i j _ heq
          have hdeg2 : (Finsupp.single i 1 + Finsupp.single j 1).degree = 2 := by
            simp [Finsupp.degree_eq_sum, Finset.sum_add_distrib]
          exact hdeg (heq ▸ hdeg2)
        rw [Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦
          ite_eq_right (hrhs0 i j hj), mul_zero]
    have hval := hpos lam
    rw [SymmetricFunction.stableJackP_def, hP_eq_m, h2, map_smul, map_sub, map_pow, smul_eq_mul,
      psumLift_of_stablePsum, psumLift_of_stablePsum] at hval
    norm_num at hval
  refine ⟨ρ, fun {k} hk ↦ ?_, hnot,
    fun hskew ↦ hnot (IsSkewJackPositive.isJackPositive hskew)⟩
  rw [psumLift_of_stablePsum]
  split_ifs <;> norm_num

end Witnesses

end SymmetricFunction
end TauCeti
