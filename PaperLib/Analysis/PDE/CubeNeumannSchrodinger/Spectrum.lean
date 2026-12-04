module

public import PaperLib.Analysis.PDE.CubeNeumannSchrodinger.BarronRegularity
public import TauCeti.Analysis.InnerProductSpace.Variational.Rayleigh

import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Variational Spectral Theory and Ground-State Stability on $(0, 1)^d$

This module develops the variational spectral theory and spectral-gap stability estimates for the
Neumann Schrödinger operator $-\Delta + V$ on $(0, 1)^d$ with essentially bounded potential
$V \in L^\infty((0, 1)^d)$ satisfying $V \ge V_{\min} > 0$ a.e.:

1. **Rayleigh quotient and ground-state eigenvalue** (`schrodingerRayleighQuotient`,
   `schrodingerGroundEigenvalue`): defines $\mathcal{E}_V(u) = a_V(u, u) / \|u\|_{L^2}^2$ and
   $\lambda_0 = \|S_V\|^{-1}$, proving positivity, enclosure $V_{\min} \le \lambda_0 \le V_{\max}$,
   the exact Rayleigh minimum (`isLeast_schrodingerRayleighQuotient`), and existence of a
   normalized weak ground state (`exists_schrodingerGroundState`).
2. **Discrete spectrum and eigenbasis** (`finiteDimensional_eigenspace_schrodingerInvL2`,
   `exists_hilbertBasis_schrodinger`): packages finite-dimensionality of nonzero eigenspaces and
   the Hilbert--Schmidt orthonormal eigenbasis of $L^2((0, 1)^d)$ consisting of weak
   $H^1((0, 1)^d)$ eigenfunctions of $-\Delta + V$.
3. **Spectral gap from a simple ground-state eigenspace**
   (`exists_spectralGap_of_eigenspace_eq_span`, `exists_spectralGap_of_finrank_eigenspace_eq_one`,
   `exists_spectralGap_barron`): subtracting the rank-$1$ projection $r P_0$ from the compact
   symmetric positive operator $S_V$ yields a compact symmetric positive operator $S_\perp$ with
   $\|S_\perp\| < r = \lambda_0^{-1}$, giving a strict spectral gap $\lambda_0 < \lambda_1$ on
   $u_0^\perp$ (and unconditionally for positive $V \in \mathcal{B}^s([0, 1]^d)$).
4. **Quantitative ground-state stability** (`groundProj`, `groundProjPerp`,
   `norm_value_groundProjPerp_sq_le`, `norm_gradient_groundProjPerp_sq_le`,
   `norm_groundProjPerp_sq_le`, `norm_groundProjPerp_sq_le_of_norm_eq_one`): proves $L^2$,
   gradient, and full $H^1$ stability bounds for $P^\perp u$ in terms of the Rayleigh excess
   $\mathcal{E}_V(u) - \lambda_0$ and spectral gap $\lambda_1 - \lambda_0 > 0$, together with a
   concrete witness for $V = 1$ on $(0, 1)$.

## Main declarations

* `TauCeti.PDE.schrodingerRayleighQuotient`, `TauCeti.PDE.schrodingerRayleighQuotient_def`,
  `TauCeti.PDE.schrodingerRayleighQuotient_smul`, `TauCeti.PDE.le_schrodingerRayleighQuotient`,
  `TauCeti.PDE.schrodingerRayleighQuotient_const_one_le`
* `TauCeti.PDE.schrodingerGroundEigenvalue`, `TauCeti.PDE.schrodingerGroundEigenvalue_def`,
  `TauCeti.PDE.schrodingerGroundEigenvalue_pos`, `TauCeti.PDE.le_schrodingerGroundEigenvalue`,
  `TauCeti.PDE.schrodingerGroundEigenvalue_le`,
  `TauCeti.PDE.isLeast_schrodingerRayleighQuotient`,
  `TauCeti.PDE.schrodingerGroundEigenvalue_mul_norm_value_sq_le`,
  `TauCeti.PDE.exists_schrodingerGroundState`
* `TauCeti.PDE.finiteDimensional_eigenspace_schrodingerInvL2`,
  `TauCeti.PDE.exists_hilbertBasis_schrodinger`
* `TauCeti.PDE.exists_spectralGap_of_eigenspace_eq_span`,
  `TauCeti.PDE.exists_spectralGap_of_finrank_eigenspace_eq_one`,
  `TauCeti.PDE.exists_spectralGap_barron`
* `TauCeti.PDE.groundProj`, `TauCeti.PDE.groundProj_def`,
  `TauCeti.PDE.groundProjPerp`, `TauCeti.PDE.groundProjPerp_def`,
  `TauCeti.PDE.inner_value_groundProjPerp`, `TauCeti.PDE.norm_value_sq_eq_proj_add_perp`,
  `TauCeti.PDE.norm_value_groundProjPerp_sq_le`,
  `TauCeti.PDE.norm_gradient_groundProjPerp_sq_le`,
  `TauCeti.PDE.norm_groundProjPerp_sq_le`,
  `TauCeti.PDE.norm_groundProjPerp_sq_le_of_norm_eq_one`,
  `TauCeti.PDE.schrodingerSpectrum_const_one_witness`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Real

/-! ### Abstract Hilbert-space variational spectral helpers -/

section AbstractVariational

private lemma rayleigh_smul_aux {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) {c : ℝ} (hc : c ≠ 0)
    (u : V) : B (c • u) (c • u) / ‖J (c • u)‖ ^ 2 = B u u / ‖J u‖ ^ 2 := by
  rw [B.map_smul, smul_apply, (B u).map_smul, smul_eq_mul, smul_eq_mul, map_smul, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc, ← sq]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

private lemma exists_normalized_groundState_aux {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (hsym : ∀ u v, B u v = B v u) {J : V →L[ℝ] H} (hJ_cpt : IsCompactOperator J) (hJ_ne : J ≠ 0) :
    let lam₀ := ‖hB.formSolutionOperator J‖⁻¹
    ∃ u₀ : V, ‖J u₀‖ = 1 ∧ (∀ v : V, B u₀ v = lam₀ * ⟪J u₀, J v⟫_ℝ) ∧
      B u₀ u₀ = lam₀ ∧ B u₀ u₀ / ‖J u₀‖ ^ 2 = lam₀ := by
  intro lam₀
  obtain ⟨u, hu0, heq⟩ :=
    hB.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner hJ_cpt hsym hJ_ne
  have hJu : J u ≠ 0 := hB.apply_ne_zero_of_forall_apply_eq_smul_inner J hu0 heq
  set c : ℝ := ‖J u‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hJu
  set u₀ : V := c⁻¹ • u
  have hu₀_norm : ‖J u₀‖ = 1 := by
    rw [show u₀ = c⁻¹ • u from rfl, map_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
    exact inv_mul_cancel₀ hc_pos.ne'
  have hu₀_eig : ∀ v : V, B u₀ v = lam₀ * ⟪J u₀, J v⟫_ℝ := fun v ↦ by
    rw [show u₀ = c⁻¹ • u from rfl, B.map_smul, smul_apply, smul_eq_mul, heq v, map_smul,
      real_inner_smul_left, mul_left_comm]
  have hu₀_self : B u₀ u₀ = lam₀ := by
    rw [hu₀_eig u₀, real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one]
  refine ⟨u₀, hu₀_norm, hu₀_eig, hu₀_self, ?_⟩
  rw [hu₀_self, hu₀_norm, one_pow, div_one]

private lemma exists_hilbertBasis_coercive_aux {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (hsym : ∀ u v, B u v = B v u) {J : V →L[ℝ] H} (hJ_cpt : IsCompactOperator J)
    (hJ_dense : DenseRange J) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (kappa : s → ℝ) (u : s → V),
      ⇑b = ((↑) : s → H) ∧
      (∀ x : s, ‖hB.formSolutionOperator J‖⁻¹ ≤ kappa x) ∧
      (∀ x : s, 0 < kappa x) ∧
      (∀ x : s, u x ≠ 0) ∧
      (∀ x : s, J (u x) = (x : H)) ∧
      (∀ (x : s) (v : V), B (u x) v = kappa x * ⟪J (u x), J v⟫_ℝ) ∧
      (∀ h : H, HasSum (fun x : s ↦ (kappa x)⁻¹ • b.repr h x • b x)
        (hB.formSolutionOperator J h)) := by
  obtain ⟨s, b, kappa, u, hb, hpos, hune, hJu, heq, hsum⟩ :=
    hB.exists_hilbertBasis_forall_apply_eq_smul_inner hJ_cpt hJ_dense hsym
  refine ⟨s, b, kappa, u, hb, fun x ↦ ?_, hpos, hune, hJu, heq, hsum⟩
  have hnormx : ‖J (u x)‖ = 1 := by rw [hJu x, ← hb]; exact b.orthonormal.1 x
  have hlb := hB.inv_norm_formSolutionOperator_mul_norm_apply_sq_le J hsym (u x)
  have hself : B (u x) (u x) = kappa x := by
    rw [heq x (u x), real_inner_self_eq_norm_sq, hnormx, one_pow, mul_one]
  rwa [hnormx, one_pow, mul_one, hself] at hlb

private def rankOneProjH {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : H) : H →L[ℝ] H := (innerSL ℝ e).smulRight e

private lemma rankOneProjH_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e f : H) : rankOneProjH e f = ⟪e, f⟫_ℝ • e := by
  simp [rankOneProjH]

private lemma isSymmetric_rankOneProjH {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : H) : LinearMap.IsSymmetric (rankOneProjH e : H →ₗ[ℝ] H) := by
  intro f g
  simp only [ContinuousLinearMap.coe_coe, rankOneProjH_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [real_inner_comm f e]; ring

private lemma isCompactOperator_rankOneProjH {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : H) : IsCompactOperator (rankOneProjH e) := by
  have hle : LinearMap.range (rankOneProjH e : H →ₗ[ℝ] H) ≤ Submodule.span ℝ {e} := by
    rintro _ ⟨f, rfl⟩
    rw [ContinuousLinearMap.coe_coe, rankOneProjH_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton e))
  have _ : FiniteDimensional ℝ (Submodule.span ℝ {e}) :=
    FiniteDimensional.span_of_finite ℝ (finite_singleton e)
  have _ : FiniteDimensional ℝ (LinearMap.range (rankOneProjH e : H →ₗ[ℝ] H)) :=
    Submodule.finiteDimensional_of_le hle
  have hfr : (rankOneProjH e : H →ₗ[ℝ] H).HasFiniteRange := by
    rw [LinearMap.hasFiniteRange_iff_range, ← Module.Finite.iff_fg]; infer_instance
  exact hfr.isCompactOperator

private lemma hasEigenvalue_norm_of_compact_symm_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {T : H →L[ℝ] H} (hT_cpt : IsCompactOperator T)
    (hT_sym : LinearMap.IsSymmetric (T : H →ₗ[ℝ] H))
    (hT_nonneg : ∀ f : H, 0 ≤ ⟪f, T f⟫_ℝ) (hT_ne : T ≠ 0) :
    Module.End.HasEigenvalue (T : H →ₗ[ℝ] H) ‖T‖ := by
  have hnorm_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT_ne
  have hnorm_or_neg : ‖T‖ ∈ spectrum ℝ T ∨ -‖T‖ ∈ spectrum ℝ T := by
    simp_rw [spectrum, Set.mem_compl_iff]
    by_contra! h
    obtain ⟨δ, hδ, hle⟩ := T.abs_rayleighQuotient_le_of_norm_mem_resolventSet h.1 h.2
    have hsup := ciSup_le hle
    have heq := ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T hT_sym
    linarith
  have hnorm_mem : ‖T‖ ∈ spectrum ℝ T := hnorm_or_neg.resolve_right fun hneg ↦ by
    have hneg_eig : Module.End.HasEigenvalue (T : H →ₗ[ℝ] H) (-‖T‖) :=
      (hT_cpt.hasEigenvalue_iff_mem_spectrum (neg_ne_zero.mpr hnorm_pos.ne')).mpr hneg
    have hnonneg : 0 ≤ -‖T‖ := eigenvalue_nonneg_of_nonneg hneg_eig hT_nonneg
    linarith
  exact (hT_cpt.hasEigenvalue_iff_mem_spectrum hnorm_pos.ne').mpr hnorm_mem

private lemma norm_sub_rankOneProjH_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : H →L[ℝ] H} (hS_cpt : IsCompactOperator S)
    (hS_sym : LinearMap.IsSymmetric (S : H →ₗ[ℝ] H)) (hS_nn : ∀ f : H, 0 ≤ ⟪f, S f⟫_ℝ)
    (hS_pos : 0 < ‖S‖) {e : H} (hnorm : ‖e‖ = 1)
    (hsimple : Module.End.eigenspace (S : H →ₗ[ℝ] H) ‖S‖ = Submodule.span ℝ {e}) :
    ‖S - ‖S‖ • rankOneProjH e‖ < ‖S‖ := by
  set r : ℝ := ‖S‖
  have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  have _ : Nontrivial H := nontrivial_of_ne e 0 he_ne
  have hSe : S e = r • e :=
    Module.End.mem_eigenspace_iff.mp (hsimple ▸ Submodule.subset_span (mem_singleton e))
  set S_perp : H →L[ℝ] H := S - r • rankOneProjH e
  have hS_perp_cpt : IsCompactOperator S_perp :=
    hS_cpt.sub ((isCompactOperator_rankOneProjH e).smul r)
  have hS_perp_sym : LinearMap.IsSymmetric (S_perp : H →ₗ[ℝ] H) := by
    intro f g
    simp only [S_perp, ContinuousLinearMap.coe_coe, sub_apply, smul_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have h1 := hS_sym f g
    have h2 := isSymmetric_rankOneProjH e f g
    simp only [ContinuousLinearMap.coe_coe] at h1 h2
    rw [h1, h2]
  have hS_perp_e : S_perp e = 0 := by
    simp only [S_perp, sub_apply, smul_apply, rankOneProjH_apply,
      real_inner_self_eq_norm_sq, hnorm, one_pow, one_smul, hSe, sub_self]
  have hS_perp_orth : ∀ f : H, ⟪e, f⟫_ℝ = 0 → S_perp f = S f := fun f hf ↦ by
    simp only [S_perp, sub_apply, smul_apply, rankOneProjH_apply, hf, zero_smul, smul_zero,
      sub_zero]
  have hS_perp_quad : ∀ f : H, 0 ≤ ⟪f, S_perp f⟫_ℝ ∧ ⟪f, S_perp f⟫_ℝ ≤ r * ‖f‖ ^ 2 := by
    intro f
    set α : ℝ := ⟪e, f⟫_ℝ
    set f_perp : H := f - α • e
    have hf_orth : ⟪e, f_perp⟫_ℝ = 0 := by
      dsimp only [f_perp, α]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one,
        sub_self]
    have hf_eq : f = α • e + f_perp := (add_sub_cancel (α • e) f).symm
    have hS_perp_f : S_perp f = S f_perp := by
      rw [hf_eq, map_add, map_smul, hS_perp_e, smul_zero, zero_add, hS_perp_orth f_perp hf_orth]
    have hinner_eq : ⟪f, S_perp f⟫_ℝ = ⟪f_perp, S f_perp⟫_ℝ := by
      rw [hS_perp_f, hf_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have h0 : ⟪e, S f_perp⟫_ℝ = 0 := by
        have hsym := hS_sym e f_perp
        simp only [ContinuousLinearMap.coe_coe] at hsym
        rw [← hsym, hSe, inner_smul_left, RCLike.conj_to_real, hf_orth, mul_zero]
      rw [h0, mul_zero, zero_add]
    have hpyth : ‖f‖ ^ 2 = α ^ 2 + ‖f_perp‖ ^ 2 := by
      rw [hf_eq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hnorm, mul_one, sq_abs,
        inner_smul_left, RCLike.conj_to_real, hf_orth, mul_zero, mul_zero, add_zero]
    have hupper : ⟪f_perp, S f_perp⟫_ℝ ≤ r * ‖f‖ ^ 2 := calc
      ⟪f_perp, S f_perp⟫_ℝ ≤ ‖f_perp‖ * ‖S f_perp‖ := real_inner_le_norm _ _
      _ ≤ ‖f_perp‖ * (r * ‖f_perp‖) :=
          mul_le_mul_of_nonneg_left (S.le_opNorm f_perp) (norm_nonneg _)
      _ = r * ‖f_perp‖ ^ 2 := by ring
      _ ≤ r * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg α]) hS_pos.le
    exact ⟨hinner_eq ▸ hS_nn f_perp, hinner_eq ▸ hupper⟩
  have hnorm_le : ‖S_perp‖ ≤ r := by
    rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient S_perp hS_perp_sym]
    refine ciSup_le fun f ↦ ?_
    by_cases hf : f = 0
    · simp [hf, hS_pos.le]
    · have hf2 : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
      have hq := hS_perp_quad f
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        RCLike.re_to_real, real_inner_comm, abs_of_nonneg (div_nonneg hq.1 hf2.le),
        div_le_iff₀ hf2]
      exact hq.2
  refine lt_of_le_of_ne hnorm_le fun hEq ↦ ?_
  have hne0 : S_perp ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hEq; exact hS_pos.ne hEq
  obtain ⟨z, hz_mem, hz_ne⟩ :=
    (hasEigenvalue_norm_of_compact_symm_nonneg hS_perp_cpt hS_perp_sym
      (fun f ↦ (hS_perp_quad f).1) hne0).exists_hasEigenvector
  have hSz : S_perp z = r • z := hEq ▸ Module.End.mem_eigenspace_iff.mp hz_mem
  have hz_orth : ⟪e, z⟫_ℝ = 0 := by
    have h1 : r * ⟪e, z⟫_ℝ = 0 := calc
      r * ⟪e, z⟫_ℝ = ⟪e, r • z⟫_ℝ := (inner_smul_right _ _ _).symm
      _ = ⟪e, S_perp z⟫_ℝ := by rw [hSz]
      _ = ⟪S_perp e, z⟫_ℝ := (hS_perp_sym e z).symm
      _ = 0 := by rw [hS_perp_e, inner_zero_left]
    exact (mul_eq_zero.mp h1).resolve_left hS_pos.ne'
  have hz_Seig : z ∈ Module.End.eigenspace (S : H →ₗ[ℝ] H) r := by
    rw [Module.End.mem_eigenspace_iff]
    change S z = r • z
    rw [← hS_perp_orth z hz_orth, hSz]
  rw [hsimple, Submodule.mem_span_singleton] at hz_Seig
  obtain ⟨c, rfl⟩ := hz_Seig
  rw [inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one] at hz_orth
  exact hz_ne (by rw [hz_orth, zero_smul])

private lemma exists_spectralGap_coercive_aux {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (hsym : ∀ u v, B u v = B v u) {J : V →L[ℝ] H} (hJ_cpt : IsCompactOperator J) (hJ_ne : J ≠ 0)
    {u₀ : V} (hnorm : ‖J u₀‖ = 1)
    (hsimple : Module.End.eigenspace (hB.formSolutionOperator J : H →ₗ[ℝ] H)
        ‖hB.formSolutionOperator J‖ = Submodule.span ℝ {J u₀}) :
    ∃ lam₁ : ℝ, ‖hB.formSolutionOperator J‖⁻¹ < lam₁ ∧
      ∀ w : V, ⟪J w, J u₀⟫_ℝ = 0 → lam₁ * ‖J w‖ ^ 2 ≤ B w w := by
  set S : H →L[ℝ] H := hB.formSolutionOperator J
  set r : ℝ := ‖S‖
  set e : H := J u₀
  have hr_pos : 0 < r := norm_pos_iff.mpr (hB.formSolutionOperator_ne_zero hJ_ne)
  set S_perp : H →L[ℝ] H := S - r • rankOneProjH e
  have hnorm_lt : ‖S_perp‖ < r := norm_sub_rankOneProjH_lt
    (hB.isCompactOperator_formSolutionOperator hJ_cpt)
    (hB.isSymmetric_formSolutionOperator J hsym)
    (hB.inner_formSolutionOperator_self_nonneg J) hr_pos hnorm hsimple
  set r₁ : ℝ := max ‖S_perp‖ (r / 2)
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (half_pos hr_pos) (le_max_right _ _)
  have hr₁_lt : r₁ < r := max_lt hnorm_lt (half_lt_self hr_pos)
  refine ⟨r₁⁻¹, (inv_lt_inv₀ hr_pos hr₁_pos).mpr hr₁_lt, fun w hw ↦ ?_⟩
  have hw_orth : ⟪e, J w⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw
  have hS_perp_w : S_perp (J w) = S (J w) := by
    simp only [S_perp, sub_apply, smul_apply, rankOneProjH_apply, hw_orth, zero_smul, smul_zero,
      sub_zero]
  set z : V := hB.formSolutionMap J (J w)
  have hzw : B z w = ‖J w‖ ^ 2 := by
    rw [hB.apply_formSolutionMap, real_inner_self_eq_norm_sq]
  have hzz : B z z ≤ r₁ * ‖J w‖ ^ 2 := calc
    B z z = ⟪J w, S_perp (J w)⟫_ℝ := by
        rw [hB.apply_formSolutionMap, ← hB.formSolutionOperator_apply, hS_perp_w]
    _ ≤ ‖J w‖ * ‖S_perp (J w)‖ := real_inner_le_norm _ _
    _ ≤ ‖J w‖ * (‖S_perp‖ * ‖J w‖) :=
        mul_le_mul_of_nonneg_left (S_perp.le_opNorm (J w)) (norm_nonneg _)
    _ = ‖S_perp‖ * ‖J w‖ ^ 2 := by ring
    _ ≤ r₁ * ‖J w‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hcs : (‖J w‖ ^ 2) ^ 2 ≤ B z z * B w w := by
    rw [← hzw]
    exact B.toBilinForm.apply_sq_le_of_symm hB.apply_self_nonneg ⟨hsym⟩ z w
  rw [inv_mul_le_iff₀ hr₁_pos]
  rcases eq_or_lt_of_le (sq_nonneg ‖J w‖) with h0 | hpos
  · rw [← h0]; exact mul_nonneg hr₁_pos.le (hB.apply_self_nonneg w)
  · refine le_of_mul_le_mul_right ?_ hpos
    calc ‖J w‖ ^ 2 * ‖J w‖ ^ 2 = (‖J w‖ ^ 2) ^ 2 := by ring
      _ ≤ B z z * B w w := hcs
      _ ≤ (r₁ * ‖J w‖ ^ 2) * B w w := mul_le_mul_of_nonneg_right hzz (hB.apply_self_nonneg w)
      _ = r₁ * B w w * ‖J w‖ ^ 2 := by ring

private lemma eigenspace_eq_span_of_finrank_eq_one_aux {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {J : V →L[ℝ] H} (hJ_cpt : IsCompactOperator J) (hJ_ne : J ≠ 0) {u₀ : V} (hnorm : ‖J u₀‖ = 1)
    (heig : ∀ v : V, B u₀ v = ‖hB.formSolutionOperator J‖⁻¹ * ⟪J u₀, J v⟫_ℝ)
    (hfin : Module.finrank ℝ
      (Module.End.eigenspace (hB.formSolutionOperator J : H →ₗ[ℝ] H)
        ‖hB.formSolutionOperator J‖) = 1) :
    Module.End.eigenspace (hB.formSolutionOperator J : H →ₗ[ℝ] H)
      ‖hB.formSolutionOperator J‖ = Submodule.span ℝ {J u₀} := by
  have hr_pos : 0 < ‖hB.formSolutionOperator J‖ :=
    norm_pos_iff.mpr (hB.formSolutionOperator_ne_zero hJ_ne)
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hmem : J u₀ ∈ Module.End.eigenspace (hB.formSolutionOperator J : H →ₗ[ℝ] H)
      ‖hB.formSolutionOperator J‖ := by
    have hev := hB.hasEigenvector_formSolutionOperator J hu₀_ne heig
    rw [inv_inv] at hev
    have hsm := (Module.End.eigenspace _ _).smul_mem ‖hB.formSolutionOperator J‖ hev.1
    rwa [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul] at hsm
  have _ : FiniteDimensional ℝ
      (Module.End.eigenspace (hB.formSolutionOperator J : H →ₗ[ℝ] H)
        ‖hB.formSolutionOperator J‖) :=
    hB.finiteDimensional_eigenspace_formSolutionOperator hJ_cpt hr_pos.ne'
  have hle : Submodule.span ℝ {J u₀} ≤
      Module.End.eigenspace (hB.formSolutionOperator J : H →ₗ[ℝ] H)
        ‖hB.formSolutionOperator J‖ :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  have hne : J u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hne, hfin])).symm

end AbstractVariational

/-! ### Part 1: Rayleigh quotient and ground-state eigenvalue -/

section RayleighAndGroundState

variable {d : ℕ}

private def valueLCubeSpec (d : ℕ) : H1Cube d →L[ℝ] L2Cube d :=
  TauCeti.W1p.valueL (mu := volume) (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2)

private lemma valueLCubeSpec_apply (u : H1Cube d) :
    valueLCubeSpec d u = (TauCeti.W1p.value u : L2Cube d) :=
  TauCeti.W1p.valueL_apply u

private lemma norm_valueLCubeSpec (u : H1Cube d) :
    ‖valueLCubeSpec d u‖ = ‖(TauCeti.W1p.value u : L2Cube d)‖ :=
  congrArg (norm (E := L2Cube d)) (valueLCubeSpec_apply u)

private lemma inner_valueLCubeSpec (u v : H1Cube d) :
    ⟪valueLCubeSpec d u, valueLCubeSpec d v⟫_ℝ =
      ⟪(TauCeti.W1p.value u : L2Cube d), (TauCeti.W1p.value v : L2Cube d)⟫_ℝ :=
  congrArg₂ (inner ℝ (E := L2Cube d)) (valueLCubeSpec_apply u) (valueLCubeSpec_apply v)

private lemma valueLCubeSpec_ne_zero_iff (u : H1Cube d) :
    valueLCubeSpec d u ≠ 0 ↔ (TauCeti.W1p.value u : L2Cube d) ≠ 0 :=
  not_congr (Iff.of_eq (congrArg (· = (0 : L2Cube d)) (valueLCubeSpec_apply u)))

private lemma isCompactOperator_valueLCubeSpec (d : ℕ) :
    IsCompactOperator (valueLCubeSpec d) :=
  isCompactOperator_valueL_unitOpenCube d

private lemma denseRange_valueLCubeSpec (d : ℕ) :
    DenseRange (valueLCubeSpec d) :=
  denseRange_valueL_unitOpenCube d

private lemma valueLCubeSpec_ne_zero (d : ℕ) :
    valueLCubeSpec d ≠ 0 :=
  valueL_unitOpenCube_ne_zero d

private lemma norm_value_sq_eq_valueLCubeSpec (u : H1Cube d) :
    ‖TauCeti.W1p.value u‖ ^ 2 = ‖valueLCubeSpec d u‖ ^ 2 := by
  have h1 : ∫ x in SpectralBarron.unitOpenCube d, TauCeti.W1p.value u x ^ 2 =
      ‖TauCeti.W1p.value u‖ ^ 2 :=
    TauCeti.W1p.integral_value_sq_eq_norm_value_sq u
  have h2 : ∫ x in SpectralBarron.unitOpenCube d, (valueLCubeSpec d u) x ^ 2 =
      ‖valueLCubeSpec d u‖ ^ 2 := by
    have hinner := L2.inner_def (𝕜 := ℝ) (valueLCubeSpec d u) (valueLCubeSpec d u)
    rw [real_inner_self_eq_norm_sq] at hinner
    refine (integral_congr_ae ?_).trans hinner.symm
    filter_upwards with x
    simp [sq]
  have hfn : (fun x ↦ TauCeti.W1p.value u x ^ 2) = (fun x ↦ (valueLCubeSpec d u) x ^ 2) := by
    funext x
    exact congrArg (fun f : L2Cube d ↦ f x ^ 2) (valueLCubeSpec_apply u).symm
  exact h1.symm.trans ((congrArg (∫ x in SpectralBarron.unitOpenCube d, · x) hfn).trans h2)

private lemma norm_value_eq_valueLCubeSpec (u : H1Cube d) :
    ‖TauCeti.W1p.value u‖ = ‖valueLCubeSpec d u‖ := by
  have hsq := norm_value_sq_eq_valueLCubeSpec u
  nlinarith [norm_nonneg (TauCeti.W1p.value u), norm_nonneg (valueLCubeSpec d u)]

private lemma inner_value_eq_valueLCubeSpec (u v : H1Cube d) :
    ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ =
      ⟪valueLCubeSpec d u, valueLCubeSpec d v⟫_ℝ := by
  have hp1 := norm_add_sq_real (TauCeti.W1p.value u) (TauCeti.W1p.value v)
  have hp2 := norm_add_sq_real (valueLCubeSpec d u) (valueLCubeSpec d v)
  have hadd1 : TauCeti.W1p.value (u + v) = TauCeti.W1p.value u + TauCeti.W1p.value v := by
    rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  have hadd2 : valueLCubeSpec d (u + v) = valueLCubeSpec d u + valueLCubeSpec d v :=
    map_add (valueLCubeSpec d) u v
  have hadd : ‖TauCeti.W1p.value u + TauCeti.W1p.value v‖ ^ 2 =
      ‖valueLCubeSpec d u + valueLCubeSpec d v‖ ^ 2 := by
    rw [← hadd1, ← hadd2]
    exact norm_value_sq_eq_valueLCubeSpec (u + v)
  have hu := norm_value_sq_eq_valueLCubeSpec u
  have hv := norm_value_sq_eq_valueLCubeSpec v
  linarith

private lemma schrodingerInvL2_eq_formSol {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    schrodingerInvL2 d V hV hV_min hV_lower =
      (isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionOperator
        (valueLCubeSpec d) := by
  ext1 f
  rw [schrodingerInvL2_apply,
    (isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionOperator_apply
      (valueLCubeSpec d) f, valueLCubeSpec_apply]
  congr 1
  refine (isCoercive_schrodingerForm hV hV_min hV_lower).eq_formSolutionMap
    (valueLCubeSpec d) fun v ↦ ?_
  rw [schrodingerForm_schrodingerInvW1p hV hV_min hV_lower f v, valueLCubeSpec_apply v]

/-- The Rayleigh quotient $\mathcal{E}_V(u) = a_V(u, u) / \|u\|_{L^2((0, 1)^d)}^2$ of the
Neumann Schrödinger bilinear form on $H^1((0, 1)^d)$. -/
def schrodingerRayleighQuotient (d : ℕ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) (u : H1Cube d) : ℝ :=
  schrodingerForm d V hV u u / ‖(TauCeti.W1p.value u : L2Cube d)‖ ^ 2

/-- Definitional expansion of `schrodingerRayleighQuotient`. -/
lemma schrodingerRayleighQuotient_def (d : ℕ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) (u : H1Cube d) :
    schrodingerRayleighQuotient d V hV u =
      schrodingerForm d V hV u u / ‖(TauCeti.W1p.value u : L2Cube d)‖ ^ 2 := by
  rfl

/-- Scaling invariance of `schrodingerRayleighQuotient` under nonzero real scalars. -/
@[simp]
theorem schrodingerRayleighQuotient_smul {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {c : ℝ} (hc : c ≠ 0)
    (u : H1Cube d) :
    schrodingerRayleighQuotient d V hV (c • u) = schrodingerRayleighQuotient d V hV u := by
  rw [schrodingerRayleighQuotient_def, schrodingerRayleighQuotient_def,
    ← valueLCubeSpec_apply (c • u), ← valueLCubeSpec_apply u]
  exact rayleigh_smul_aux (schrodingerForm d V hV) (valueLCubeSpec d) hc u

/-- Lower bound `V_min ≤ schrodingerRayleighQuotient d V hV u` whenever $V \ge V_{\min}$ a.e.
and `TauCeti.W1p.value u ≠ 0`. -/
theorem le_schrodingerRayleighQuotient {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x)
    {u : H1Cube d} (hu : (TauCeti.W1p.value u : L2Cube d) ≠ 0) :
    V_min ≤ schrodingerRayleighQuotient d V hV u := by
  rw [schrodingerRayleighQuotient_def, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))]
  exact mul_norm_value_sq_le_schrodingerForm hV hV_lower u

/-- The constant function $1 \in H^1((0, 1)^d)$ has Rayleigh quotient at most $V_{\max}$ whenever
$V \le V_{\max}$ a.e. -/
theorem schrodingerRayleighQuotient_const_one_le {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_max : ℝ}
    (hV_upper : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V x ≤ V_max) :
    schrodingerRayleighQuotient d V hV
        (TauCeti.W1p.const (mu := volume) (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2) 1)
      ≤ V_max := by
  set oneW : H1Cube d :=
    TauCeti.W1p.const (mu := volume) (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2) 1
  have hone_norm : ‖(TauCeti.W1p.value oneW : L2Cube d)‖ = 1 := by
    rw [TauCeti.W1p.value_const, Lp.norm_const]
    · simp [Measure.real]
    · norm_num
  have hone_grad : TauCeti.W1p.gradient oneW = 0 := TauCeti.W1p.gradient_const 1
  rw [schrodingerRayleighQuotient_def, hone_norm, one_pow, div_one, schrodingerForm_apply,
    hone_grad, inner_zero_left, zero_add]
  have hint_sq : ∫ x in SpectralBarron.unitOpenCube d, TauCeti.W1p.value oneW x ^ 2 = 1 := by
    have h := TauCeti.W1p.integral_value_sq_eq_norm_value_sq oneW
    rw [hone_norm, one_pow] at h
    exact h
  have hmem_sq : Integrable (fun x ↦ TauCeti.W1p.value oneW x ^ 2)
      (volume.restrict (SpectralBarron.unitOpenCube d)) :=
    (Lp.memLp (TauCeti.W1p.value oneW)).integrable_sq
  calc ∫ x in SpectralBarron.unitOpenCube d,
          V x * (TauCeti.W1p.value oneW x * TauCeti.W1p.value oneW x)
      ≤ ∫ x in SpectralBarron.unitOpenCube d, V_max * TauCeti.W1p.value oneW x ^ 2 := by
        refine integral_mono_ae (integrable_potential_mul_value hV oneW oneW)
          (hmem_sq.const_mul V_max) ?_
        filter_upwards [hV_upper] with x hx
        rw [sq]
        exact mul_le_mul_of_nonneg_right hx (mul_self_nonneg _)
    _ = V_max * ∫ x in SpectralBarron.unitOpenCube d, TauCeti.W1p.value oneW x ^ 2 :=
        integral_const_mul _ _
    _ = V_max := by rw [hint_sq, mul_one]

/-- The ground-state eigenvalue $\lambda_0 = \|S_V\|_{\mathcal{L}(L^2)}^{-1}$ of the Neumann
Schrödinger operator $-\Delta + V$ on $(0, 1)^d$. -/
def schrodingerGroundEigenvalue (d : ℕ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) : ℝ :=
  ‖schrodingerInvL2 d V hV hV_min hV_lower‖⁻¹

/-- Definitional expansion of `schrodingerGroundEigenvalue`. -/
lemma schrodingerGroundEigenvalue_def (d : ℕ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    schrodingerGroundEigenvalue d V hV hV_min hV_lower =
      ‖schrodingerInvL2 d V hV hV_min hV_lower‖⁻¹ := by
  rfl

private lemma schrodingerGroundEigenvalue_eq_formSol {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    schrodingerGroundEigenvalue d V hV hV_min hV_lower =
      ‖(isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionOperator
        (valueLCubeSpec d)‖⁻¹ := by
  rw [schrodingerGroundEigenvalue_def, schrodingerInvL2_eq_formSol hV hV_min hV_lower]

/-- Strict positivity of the operator norm `‖schrodingerInvL2‖`. -/
lemma norm_schrodingerInvL2_pos {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    0 < ‖schrodingerInvL2 d V hV hV_min hV_lower‖ := by
  rw [schrodingerInvL2_eq_formSol hV hV_min hV_lower]
  exact norm_pos_iff.mpr <|
    (isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionOperator_ne_zero
      (J := valueLCubeSpec d) (valueLCubeSpec_ne_zero d)

/-- Strict positivity of the ground-state eigenvalue $\lambda_0 > 0$. -/
theorem schrodingerGroundEigenvalue_pos {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    0 < schrodingerGroundEigenvalue d V hV hV_min hV_lower :=
  inv_pos.mpr (norm_schrodingerInvL2_pos hV hV_min hV_lower)

/-- Lower bound `V_min ≤ schrodingerGroundEigenvalue d V hV hV_min hV_lower`. -/
theorem le_schrodingerGroundEigenvalue {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    V_min ≤ schrodingerGroundEigenvalue d V hV hV_min hV_lower := by
  rw [schrodingerGroundEigenvalue_def]
  have hle := norm_schrodingerInvL2_le hV hV_min hV_lower
  have hpos := norm_schrodingerInvL2_pos hV hV_min hV_lower
  simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hV_min) hpos).mpr hle

/-- Ground-state variational lower bound `λ₀ * ‖W1p.value u‖ ^ 2 ≤ a_V(u, u)`. -/
theorem schrodingerGroundEigenvalue_mul_norm_value_sq_le {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x)
    (u : H1Cube d) :
    schrodingerGroundEigenvalue d V hV hV_min hV_lower *
        ‖(TauCeti.W1p.value u : L2Cube d)‖ ^ 2 ≤
      schrodingerForm d V hV u u := by
  rw [schrodingerGroundEigenvalue_eq_formSol hV hV_min hV_lower, ← valueLCubeSpec_apply u]
  exact (isCoercive_schrodingerForm hV hV_min
    hV_lower).inv_norm_formSolutionOperator_mul_norm_apply_sq_le
    (valueLCubeSpec d) (schrodingerForm_symm V hV) u

/-- **Rayleigh quotient variational principle**: `schrodingerGroundEigenvalue` is the exact minimum
of `schrodingerRayleighQuotient` over all $u \in H^1((0, 1)^d)$ with `W1p.value u ≠ 0`. -/
theorem isLeast_schrodingerRayleighQuotient {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    IsLeast
      {r : ℝ | ∃ u : H1Cube d,
        (TauCeti.W1p.value u : L2Cube d) ≠ 0 ∧ schrodingerRayleighQuotient d V hV u = r}
      (schrodingerGroundEigenvalue d V hV hV_min hV_lower) := by
  have hleast :=
    (isCoercive_schrodingerForm hV hV_min hV_lower).isLeast_rayleighQuotient
      (J := valueLCubeSpec d) (isCompactOperator_valueLCubeSpec d)
      (schrodingerForm_symm V hV) (valueLCubeSpec_ne_zero d)
  rw [← schrodingerGroundEigenvalue_eq_formSol hV hV_min hV_lower] at hleast
  refine ⟨?_, ?_⟩
  · rcases hleast.1 with ⟨u, hu, hr⟩
    refine ⟨u, (valueLCubeSpec_ne_zero_iff u).mp hu, ?_⟩
    rw [schrodingerRayleighQuotient_def, ← norm_valueLCubeSpec u]
    exact hr
  · rintro r ⟨u, hu, rfl⟩
    refine hleast.2 ⟨u, (valueLCubeSpec_ne_zero_iff u).mpr hu, ?_⟩
    exact (congrArg (schrodingerForm d V hV u u / · ^ 2) (norm_valueLCubeSpec u)).trans
      (schrodingerRayleighQuotient_def d V hV u).symm

/-- Upper bound `schrodingerGroundEigenvalue d V hV hV_min hV_lower ≤ V_max` whenever
$V \le V_{\max}$ a.e. on $(0, 1)^d$. -/
theorem schrodingerGroundEigenvalue_le {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min V_max : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x)
    (hV_upper : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V x ≤ V_max) :
    schrodingerGroundEigenvalue d V hV hV_min hV_lower ≤ V_max := by
  set oneW : H1Cube d :=
    TauCeti.W1p.const (mu := volume) (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2) 1
  have hone_norm : ‖(TauCeti.W1p.value oneW : L2Cube d)‖ = 1 := by
    rw [TauCeti.W1p.value_const, Lp.norm_const]
    · simp [Measure.real]
    · norm_num
  have hone_ne : (TauCeti.W1p.value oneW : L2Cube d) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hone_norm]; exact one_ne_zero)
  exact ((isLeast_schrodingerRayleighQuotient hV hV_min hV_lower).2 ⟨oneW, hone_ne, rfl⟩).trans
    (schrodingerRayleighQuotient_const_one_le hV hV_upper)

/-- **Existence of a normalized weak ground state**: there exists $u_0 \in H^1((0, 1)^d)$ with
$\|u_0\|_{L^2} = 1$, $a_V(u_0, v) = \lambda_0 \langle u_0, v \rangle_{L^2}$ for all
$v \in H^1((0, 1)^d)$, and $\mathcal{E}_V(u_0) = a_V(u_0, u_0) = \lambda_0$. -/
theorem exists_schrodingerGroundState {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    ∃ u₀ : H1Cube d,
      ‖(TauCeti.W1p.value u₀ : L2Cube d)‖ = 1 ∧
      (∀ v : H1Cube d,
        schrodingerForm d V hV u₀ v =
          schrodingerGroundEigenvalue d V hV hV_min hV_lower *
            ⟪(TauCeti.W1p.value u₀ : L2Cube d), (TauCeti.W1p.value v : L2Cube d)⟫_ℝ) ∧
      schrodingerForm d V hV u₀ u₀ =
        schrodingerGroundEigenvalue d V hV hV_min hV_lower ∧
      schrodingerRayleighQuotient d V hV u₀ =
        schrodingerGroundEigenvalue d V hV hV_min hV_lower := by
  obtain ⟨u₀, hnorm, heig, hself, hray⟩ :=
    exists_normalized_groundState_aux (isCoercive_schrodingerForm hV hV_min hV_lower)
      (schrodingerForm_symm V hV) (J := valueLCubeSpec d)
      (isCompactOperator_valueLCubeSpec d) (valueLCubeSpec_ne_zero d)
  have hlam := (schrodingerGroundEigenvalue_eq_formSol hV hV_min hV_lower).symm
  refine ⟨u₀, (norm_valueLCubeSpec u₀).symm.trans hnorm, fun v ↦ ?_, hself.trans hlam, ?_⟩
  · rw [heig v, hlam, inner_valueLCubeSpec u₀ v]
  · rw [schrodingerRayleighQuotient_def, ← norm_valueLCubeSpec u₀]
    exact hray.trans hlam

end RayleighAndGroundState

/-! ### Part 2: Discrete spectrum and orthonormal eigenbasis -/

section DiscreteSpectrum

variable {d : ℕ}

/-- Every nonzero eigenspace of `schrodingerInvL2` is finite-dimensional. -/
theorem finiteDimensional_eigenspace_schrodingerInvL2 {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x)
    {mu : ℝ} (hmu : mu ≠ 0) :
    FiniteDimensional ℝ
      (Module.End.eigenspace
        (schrodingerInvL2 d V hV hV_min hV_lower : L2Cube d →ₗ[ℝ] L2Cube d) mu) :=
  (isCompactOperator_schrodingerInvL2 hV hV_min hV_lower).finiteDimensional_eigenspace hmu

/-- **Hilbert--Schmidt orthonormal eigenbasis for $-\Delta + V$**: there exists an orthonormal
Hilbert basis `b` of $L^2((0, 1)^d)$ indexed by `s : Set (L2Cube d)`, positive eigenvalues
`kappa : s → ℝ` bounded below by `schrodingerGroundEigenvalue`, and weak eigenfunctions
`u : s → H1Cube d` with `(W1p.value (u x) : L2Cube d) = x`, solving
$a_V(u_x, v) = \kappa_x \langle u_x, v \rangle_{L^2}$ for all $v \in H^1((0, 1)^d)$ and
diagonalizing `schrodingerInvL2`. -/
theorem exists_hilbertBasis_schrodinger {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    ∃ (s : Set (L2Cube d)) (b : HilbertBasis s ℝ (L2Cube d))
      (kappa : s → ℝ) (u : s → H1Cube d),
      ⇑b = ((↑) : s → L2Cube d) ∧
      (∀ x : s, schrodingerGroundEigenvalue d V hV hV_min hV_lower ≤ kappa x) ∧
      (∀ x : s, 0 < kappa x) ∧
      (∀ x : s, u x ≠ 0) ∧
      (∀ x : s, (TauCeti.W1p.value (u x) : L2Cube d) = (x : L2Cube d)) ∧
      (∀ (x : s) (v : H1Cube d),
        schrodingerForm d V hV (u x) v =
          kappa x * ⟪(TauCeti.W1p.value (u x) : L2Cube d),
            (TauCeti.W1p.value v : L2Cube d)⟫_ℝ) ∧
      (∀ h : L2Cube d,
        HasSum (fun x : s ↦ (kappa x)⁻¹ • b.repr h x • b x)
          (schrodingerInvL2 d V hV hV_min hV_lower h)) := by
  obtain ⟨s, b, kappa, u, hb, hlb, hpos, hune, hJu, heq, hsum⟩ :=
    exists_hilbertBasis_coercive_aux (isCoercive_schrodingerForm hV hV_min hV_lower)
      (schrodingerForm_symm V hV) (J := valueLCubeSpec d)
      (isCompactOperator_valueLCubeSpec d) (denseRange_valueLCubeSpec d)
  have hlam := schrodingerGroundEigenvalue_eq_formSol hV hV_min hV_lower
  have hS := schrodingerInvL2_eq_formSol hV hV_min hV_lower
  refine ⟨s, b, kappa, u, hb, fun x ↦ hlam.trans_le (hlb x), hpos, hune,
    fun x ↦ (valueLCubeSpec_apply (u x)).symm.trans (hJu x),
    fun x v ↦ (heq x v).trans (by rw [inner_valueLCubeSpec (u x) v]),
    fun h ↦ by rw [hS]; exact hsum h⟩

end DiscreteSpectrum

/-! ### Part 3: Spectral gap from a simple ground-state eigenspace -/

section SpectralGap

variable {d : ℕ}

private lemma exists_spectralGap_of_eigenspace_eq_span_aux {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x)
    {u₀ : H1Cube d} (hnorm : ‖valueLCubeSpec d u₀‖ = 1)
    (hsimple :
      Module.End.eigenspace
          ((isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionOperator
            (valueLCubeSpec d) : L2Cube d →ₗ[ℝ] L2Cube d)
          ‖(isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionOperator
            (valueLCubeSpec d)‖ =
        Submodule.span ℝ {valueLCubeSpec d u₀}) :
    ∃ lam₁ : ℝ, schrodingerGroundEigenvalue d V hV hV_min hV_lower < lam₁ ∧
      ∀ w : H1Cube d,
        ⟪(TauCeti.W1p.value w : L2Cube d), (TauCeti.W1p.value u₀ : L2Cube d)⟫_ℝ = 0 →
        lam₁ * ‖(TauCeti.W1p.value w : L2Cube d)‖ ^ 2 ≤ schrodingerForm d V hV w w := by
  have hlam := schrodingerGroundEigenvalue_eq_formSol hV hV_min hV_lower
  obtain ⟨lam₁, hgap, hspec⟩ :=
    exists_spectralGap_coercive_aux (isCoercive_schrodingerForm hV hV_min hV_lower)
      (schrodingerForm_symm V hV) (J := valueLCubeSpec d)
      (isCompactOperator_valueLCubeSpec d) (valueLCubeSpec_ne_zero d) hnorm hsimple
  refine ⟨lam₁, hlam.trans_lt hgap, fun w hw ↦ ?_⟩
  have h := hspec w ((inner_valueLCubeSpec w u₀).trans hw)
  rwa [norm_valueLCubeSpec w] at h

/-- **Strict spectral gap from a simple ground-state eigenspace**: if `u₀ : H1Cube d` is
normalized (`‖W1p.value u₀‖ = 1`) and spans the ground-state eigenspace of `schrodingerInvL2` at
$r = \|S_V\|$, then there exists $\lambda_1 > \lambda_0$ such that
$\lambda_1 \|w\|_{L^2}^2 \le a_V(w, w)$ for every $w \in H^1((0, 1)^d)$ with
$\langle w, u_0 \rangle_{L^2} = 0$. -/
theorem exists_spectralGap_of_eigenspace_eq_span {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x)
    {u₀ : H1Cube d} (hnorm : ‖(TauCeti.W1p.value u₀ : L2Cube d)‖ = 1)
    (hsimple :
      Module.End.eigenspace
          (schrodingerInvL2 d V hV hV_min hV_lower : L2Cube d →ₗ[ℝ] L2Cube d)
          ‖schrodingerInvL2 d V hV hV_min hV_lower‖ =
        Submodule.span ℝ {(TauCeti.W1p.value u₀ : L2Cube d)}) :
    ∃ lam₁ : ℝ, schrodingerGroundEigenvalue d V hV hV_min hV_lower < lam₁ ∧
      ∀ w : H1Cube d,
        ⟪(TauCeti.W1p.value w : L2Cube d), (TauCeti.W1p.value u₀ : L2Cube d)⟫_ℝ = 0 →
        lam₁ * ‖(TauCeti.W1p.value w : L2Cube d)‖ ^ 2 ≤ schrodingerForm d V hV w w := by
  have hS := schrodingerInvL2_eq_formSol hV hV_min hV_lower
  have hnorm' : ‖valueLCubeSpec d u₀‖ = 1 := (norm_valueLCubeSpec u₀).trans hnorm
  have hsimple' :
      Module.End.eigenspace
        ((isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionOperator
          (valueLCubeSpec d) : L2Cube d →ₗ[ℝ] L2Cube d)
        ‖(isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionOperator
          (valueLCubeSpec d)‖ =
      Submodule.span ℝ {valueLCubeSpec d u₀} := by
    rw [valueLCubeSpec_apply u₀, ← hS]
    exact hsimple
  exact exists_spectralGap_of_eigenspace_eq_span_aux hV hV_min hV_lower hnorm' hsimple'

/-- **Spectral gap from `finrank = 1` of the ground-state eigenspace**: if `u₀ : H1Cube d` is a
normalized weak ground state (`‖W1p.value u₀‖ = 1`) and the ground-state eigenspace of
`schrodingerInvL2` has dimension $1$, then there exists $\lambda_1 > \lambda_0$ with
$\lambda_1 \|w\|_{L^2}^2 \le a_V(w, w)$ for all $w \perp u_0$ in $L^2((0, 1)^d)$. -/
theorem exists_spectralGap_of_finrank_eigenspace_eq_one {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x)
    {u₀ : H1Cube d} (hnorm : ‖(TauCeti.W1p.value u₀ : L2Cube d)‖ = 1)
    (heig : ∀ v : H1Cube d,
      schrodingerForm d V hV u₀ v =
        schrodingerGroundEigenvalue d V hV hV_min hV_lower *
          ⟪(TauCeti.W1p.value u₀ : L2Cube d), (TauCeti.W1p.value v : L2Cube d)⟫_ℝ)
    (hfin : Module.finrank ℝ
      (Module.End.eigenspace
        (schrodingerInvL2 d V hV hV_min hV_lower : L2Cube d →ₗ[ℝ] L2Cube d)
        ‖schrodingerInvL2 d V hV hV_min hV_lower‖) = 1) :
    ∃ lam₁ : ℝ, schrodingerGroundEigenvalue d V hV hV_min hV_lower < lam₁ ∧
      ∀ w : H1Cube d,
        ⟪(TauCeti.W1p.value w : L2Cube d), (TauCeti.W1p.value u₀ : L2Cube d)⟫_ℝ = 0 →
        lam₁ * ‖(TauCeti.W1p.value w : L2Cube d)‖ ^ 2 ≤ schrodingerForm d V hV w w := by
  have hS := schrodingerInvL2_eq_formSol hV hV_min hV_lower
  have hlam := schrodingerGroundEigenvalue_eq_formSol hV hV_min hV_lower
  have hnorm' : ‖valueLCubeSpec d u₀‖ = 1 := (norm_valueLCubeSpec u₀).trans hnorm
  have heig' : ∀ v : H1Cube d,
      schrodingerForm d V hV u₀ v =
        ‖(isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionOperator
          (valueLCubeSpec d)‖⁻¹ *
          ⟪valueLCubeSpec d u₀, valueLCubeSpec d v⟫_ℝ := fun v ↦ by
    rw [inner_valueLCubeSpec u₀ v, ← hlam]
    exact heig v
  have hfin' : Module.finrank ℝ
      (Module.End.eigenspace
        ((isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionOperator
          (valueLCubeSpec d) : L2Cube d →ₗ[ℝ] L2Cube d)
        ‖(isCoercive_schrodingerForm hV hV_min hV_lower).formSolutionOperator
          (valueLCubeSpec d)‖) = 1 := by
    rw [← hS]
    exact hfin
  have hspan := eigenspace_eq_span_of_finrank_eq_one_aux
    (isCoercive_schrodingerForm hV hV_min hV_lower) (J := valueLCubeSpec d)
    (isCompactOperator_valueLCubeSpec d) (valueLCubeSpec_ne_zero d) hnorm' heig' hfin'
  exact exists_spectralGap_of_eigenspace_eq_span_aux hV hV_min hV_lower hnorm' hspan

private lemma valueLCubeSpec_toW1p_barron {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s)
    {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x)
    (u : SpectralBarron d (s + 2)) :
    valueLCubeSpec d (SpectralBarron.toW1p d (by linarith : (1 : ℝ) ≤ s + 2) u) =
      SpectralBarron.toL2 d (s + 2) u := by
  have h1 := congrArg (SpectralBarron.toW1p d (by linarith : (1 : ℝ) ≤ s + 2))
    (barronSchrodingerInv_barronSchrodingerOp hs V hV_min hV_lower u).symm
  have h2 := toW1p_barronSchrodingerInv_eq_schrodingerInvW1p hs V hV_min hV_lower
    (barronSchrodingerOp d hs V u)
  have h3 := congrArg (valueLCubeSpec d) (h1.trans h2)
  have h4 := valueLCubeSpec_apply (schrodingerInvW1p d V.eval (memLp_barron_eval V) hV_min
    (ae_lower_of_barron_lower hV_lower)
    (SpectralBarron.toL2 d s (barronSchrodingerOp d hs V u)))
  have h5 := (schrodingerInvL2_apply (memLp_barron_eval V) hV_min
    (ae_lower_of_barron_lower hV_lower)
    (SpectralBarron.toL2 d s (barronSchrodingerOp d hs V u))).symm
  have h6 := (toL2_barronSchrodingerInv_eq_schrodingerInvL2 hs V hV_min hV_lower
    (barronSchrodingerOp d hs V u)).symm
  have h7 := congrArg (SpectralBarron.toL2 d (s + 2))
    (barronSchrodingerInv_barronSchrodingerOp hs V hV_min hV_lower u)
  exact h3.trans (h4.trans (h5.trans (h6.trans h7)))

private lemma schrodingerForm_toW1p_eq_inner_valueLCubeSpec_op {s : ℝ} (hs : 0 ≤ s)
    (V : SpectralBarron d s) (u : SpectralBarron d (s + 2)) (v : H1Cube d) :
    schrodingerForm d V.eval (memLp_barron_eval V)
        (SpectralBarron.toW1p d (by linarith : (1 : ℝ) ≤ s + 2) u) v =
      ⟪SpectralBarron.toL2 d s (barronSchrodingerOp d hs V u), valueLCubeSpec d v⟫_ℝ :=
  (schrodingerForm_toW1p_eq_inner_barronSchrodingerOp hs V u v).trans
    (congrArg (inner ℝ (E := L2Cube d) (SpectralBarron.toL2 d s (barronSchrodingerOp d hs V u)))
      (valueLCubeSpec_apply v).symm)

/-- **Unconditional spectral gap for spectral Barron potentials**: for every $s \ge 0$ and
$V \in \mathcal{B}^s([0, 1]^d)$ with $V \ge V_{\min} > 0$ on $[0, 1]^d$, the Krein–Rutman ground
state $u^\star \in \mathcal{B}^{s + 2}([0, 1]^d)$ has a strictly positive spectral gap
$\lambda_0 < \lambda_1$. -/
theorem exists_spectralGap_barron {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x) :
    ∃ (uStar : SpectralBarron d (s + 2)) (lam₁ : ℝ),
      ‖SpectralBarron.toL2 d (s + 2) uStar‖ = 1 ∧
      (∀ x ∈ SpectralBarron.unitClosedCube d, 0 < uStar.eval x) ∧
      (∀ v : H1Cube d,
        schrodingerForm d V.eval (memLp_barron_eval V)
            (SpectralBarron.toW1p d (by linarith) uStar) v =
          schrodingerGroundEigenvalue d V.eval (memLp_barron_eval V) hV_min
              (ae_lower_of_barron_lower hV_lower) *
            ⟪TauCeti.W1p.value (SpectralBarron.toW1p d (by linarith) uStar),
              TauCeti.W1p.value v⟫_ℝ) ∧
      schrodingerGroundEigenvalue d V.eval (memLp_barron_eval V) hV_min
        (ae_lower_of_barron_lower hV_lower) < lam₁ ∧
      (∀ w : H1Cube d,
        ⟪TauCeti.W1p.value w,
          TauCeti.W1p.value (SpectralBarron.toW1p d (by linarith) uStar)⟫_ℝ = 0 →
        lam₁ * ‖TauCeti.W1p.value w‖ ^ 2 ≤
          schrodingerForm d V.eval (memLp_barron_eval V) w w) := by
  obtain ⟨_, _, _, uStar, hnorm, hpos, hpde, _, heig_L2, _, _⟩ :=
    exists_barron_groundState_regularity hs V hV_min hV_lower
  have hval :
      valueLCubeSpec d (SpectralBarron.toW1p d (by linarith : (1 : ℝ) ≤ s + 2) uStar) =
        SpectralBarron.toL2 d (s + 2) uStar :=
    valueLCubeSpec_toW1p_barron hs V hV_min hV_lower uStar
  have hu₀_norm_spec :
      ‖valueLCubeSpec d (SpectralBarron.toW1p d (by linarith : (1 : ℝ) ≤ s + 2) uStar)‖ = 1 :=
    (congrArg (norm (E := L2Cube d)) hval).trans hnorm
  have hspan_spec :
      Module.End.eigenspace
          ((isCoercive_schrodingerForm (memLp_barron_eval V) hV_min
            (ae_lower_of_barron_lower hV_lower)).formSolutionOperator
            (valueLCubeSpec d) : L2Cube d →ₗ[ℝ] L2Cube d)
          ‖(isCoercive_schrodingerForm (memLp_barron_eval V) hV_min
            (ae_lower_of_barron_lower hV_lower)).formSolutionOperator
            (valueLCubeSpec d)‖ =
        Submodule.span ℝ
          {valueLCubeSpec d (SpectralBarron.toW1p d (by linarith : (1 : ℝ) ≤ s + 2) uStar)} := by
    have hS := schrodingerInvL2_eq_formSol (memLp_barron_eval V) hV_min
      (ae_lower_of_barron_lower hV_lower)
    rw [← hS]
    exact heig_L2.trans (congrArg (fun g : L2Cube d ↦ Submodule.span ℝ {g}) hval.symm)
  have hlam := schrodingerGroundEigenvalue_eq_formSol (memLp_barron_eval V) hV_min
    (ae_lower_of_barron_lower hV_lower)
  obtain ⟨lam₁, hgap, hspec⟩ :=
    exists_spectralGap_coercive_aux
      (isCoercive_schrodingerForm (memLp_barron_eval V) hV_min
        (ae_lower_of_barron_lower hV_lower))
      (schrodingerForm_symm V.eval (memLp_barron_eval V)) (J := valueLCubeSpec d)
      (isCompactOperator_valueLCubeSpec d) (valueLCubeSpec_ne_zero d) hu₀_norm_spec hspan_spec
  have hemb : SpectralBarron.toL2 d s
      (SpectralBarron.embed d hs (by linarith : s ≤ s + 2) uStar) =
      SpectralBarron.toL2 d (s + 2) uStar := by
    apply Lp.ext
    filter_upwards [SpectralBarron.coeFn_toL2
        (SpectralBarron.embed d hs (by linarith : s ≤ s + 2) uStar),
      SpectralBarron.coeFn_toL2 uStar] with x h1 h2
    rw [h1, h2, SpectralBarron.eval_embed]
  have htoL2_op : SpectralBarron.toL2 d s (barronSchrodingerOp d hs V uStar) =
      schrodingerGroundEigenvalue d V.eval (memLp_barron_eval V) hV_min
          (ae_lower_of_barron_lower hV_lower) •
        SpectralBarron.toL2 d (s + 2) uStar := by
    rw [schrodingerGroundEigenvalue_def, hpde, map_smul, hemb]
  have hu₀_eig : ∀ v : H1Cube d,
      schrodingerForm d V.eval (memLp_barron_eval V)
          (SpectralBarron.toW1p d (by linarith) uStar) v =
        schrodingerGroundEigenvalue d V.eval (memLp_barron_eval V) hV_min
            (ae_lower_of_barron_lower hV_lower) *
          ⟪TauCeti.W1p.value (SpectralBarron.toW1p d (by linarith) uStar),
            TauCeti.W1p.value v⟫_ℝ := by
    intro v
    have h1 := schrodingerForm_toW1p_eq_inner_valueLCubeSpec_op hs V uStar v
    have h2 := congrArg (fun g : L2Cube d ↦ ⟪g, valueLCubeSpec d v⟫_ℝ) htoL2_op
    have h3 := real_inner_smul_left (SpectralBarron.toL2 d (s + 2) uStar) (valueLCubeSpec d v)
      (schrodingerGroundEigenvalue d V.eval (memLp_barron_eval V) hV_min
        (ae_lower_of_barron_lower hV_lower))
    have h4 := congrArg
      (fun g : L2Cube d ↦
        schrodingerGroundEigenvalue d V.eval (memLp_barron_eval V) hV_min
            (ae_lower_of_barron_lower hV_lower) *
          ⟪g, valueLCubeSpec d v⟫_ℝ)
      hval.symm
    have h5 := congrArg
      (schrodingerGroundEigenvalue d V.eval (memLp_barron_eval V) hV_min
          (ae_lower_of_barron_lower hV_lower) * ·)
      (inner_value_eq_valueLCubeSpec (SpectralBarron.toW1p d (by linarith) uStar) v).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  refine ⟨uStar, lam₁, hnorm, hpos, hu₀_eig, hlam.trans_lt hgap, fun w hw ↦ ?_⟩
  have hw_spec :
      ⟪valueLCubeSpec d w,
        valueLCubeSpec d (SpectralBarron.toW1p d (by linarith) uStar)⟫_ℝ = 0 :=
    (inner_value_eq_valueLCubeSpec w _).symm.trans hw
  exact (congrArg (lam₁ * ·) (norm_value_sq_eq_valueLCubeSpec w)).trans_le (hspec w hw_spec)

end SpectralGap

/-! ### Part 4: Quantitative ground-state stability under a spectral gap -/

section Stability

variable {d : ℕ}

private lemma symm_bilinear_smul_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ x y, B x y = B y x) (α : ℝ) (x y : E) :
    B (α • x + y) (α • x + y) = α ^ 2 * B x x + 2 * α * B x y + B y y := by
  rw [B.map_add, add_apply, B.map_smul, smul_apply, (B x).map_add, (B y).map_add,
    (B x).map_smul, (B y).map_smul, hsym y x]
  simp only [smul_eq_mul]; ring

private lemma value_inner_self_eq_norm_sq (u : H1Cube d) :
    ⟪TauCeti.W1p.value u, TauCeti.W1p.value u⟫_ℝ = ‖TauCeti.W1p.value u‖ ^ 2 :=
  real_inner_self_eq_norm_sq (TauCeti.W1p.value u)

/-- The $L^2$-orthogonal projection of $u \in H^1((0, 1)^d)$ onto a normalized ground state
$u^\star \in H^1((0, 1)^d)$: $P_0 u = \langle u, u^\star \rangle_{L^2} u^\star$. -/
def groundProj (uStar u : H1Cube d) : H1Cube d :=
  ⟪TauCeti.W1p.value u, TauCeti.W1p.value uStar⟫_ℝ • uStar

/-- Definitional expansion of `groundProj`. -/
lemma groundProj_def (uStar u : H1Cube d) :
    groundProj uStar u = ⟪TauCeti.W1p.value u, TauCeti.W1p.value uStar⟫_ℝ • uStar := by
  rfl

/-- The $L^2$-orthogonal remainder $P^\perp u = u - P_0 u \in H^1((0, 1)^d)$ of $u$ relative to a
normalized ground state $u^\star \in H^1((0, 1)^d)$. -/
def groundProjPerp (uStar u : H1Cube d) : H1Cube d :=
  u - groundProj uStar u

/-- Definitional expansion of `groundProjPerp`. -/
lemma groundProjPerp_def (uStar u : H1Cube d) :
    groundProjPerp uStar u = u - groundProj uStar u := by
  rfl

private lemma value_groundProj (uStar u : H1Cube d) :
    TauCeti.W1p.value (groundProj uStar u) =
      ⟪TauCeti.W1p.value u, TauCeti.W1p.value uStar⟫_ℝ • TauCeti.W1p.value uStar := by
  rw [groundProj_def, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]

private lemma value_groundProjPerp (uStar u : H1Cube d) :
    TauCeti.W1p.value (groundProjPerp uStar u) =
      TauCeti.W1p.value u -
        ⟪TauCeti.W1p.value u, TauCeti.W1p.value uStar⟫_ℝ • TauCeti.W1p.value uStar := by
  rw [groundProjPerp_def, ← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
    TauCeti.W1p.valueL_apply, value_groundProj]

/-- `groundProjPerp uStar u` is $L^2$-orthogonal to `uStar` whenever `‖W1p.value uStar‖ = 1`. -/
@[simp]
theorem inner_value_groundProjPerp {uStar : H1Cube d} (hnorm : ‖TauCeti.W1p.value uStar‖ = 1)
    (u : H1Cube d) :
    ⟪TauCeti.W1p.value (groundProjPerp uStar u), TauCeti.W1p.value uStar⟫_ℝ = 0 := by
  rw [value_groundProjPerp, inner_sub_left, inner_smul_left, conj_trivial,
    value_inner_self_eq_norm_sq, hnorm, one_pow, mul_one, sub_self]

/-- Pythagorean identity
`‖value u‖ ^ 2 = ⟪value u, value uStar⟫ ^ 2 + ‖value (groundProjPerp uStar u)‖ ^ 2`. -/
theorem norm_value_sq_eq_proj_add_perp {uStar : H1Cube d}
    (hnorm : ‖TauCeti.W1p.value uStar‖ = 1) (u : H1Cube d) :
    ‖TauCeti.W1p.value u‖ ^ 2 =
      ⟪TauCeti.W1p.value u, TauCeti.W1p.value uStar⟫_ℝ ^ 2 +
        ‖TauCeti.W1p.value (groundProjPerp uStar u)‖ ^ 2 := by
  have hsum : TauCeti.W1p.value u =
      TauCeti.W1p.value (groundProj uStar u) + TauCeti.W1p.value (groundProjPerp uStar u) := by
    rw [value_groundProj, value_groundProjPerp, add_sub_cancel]
  have horth : ⟪TauCeti.W1p.value (groundProj uStar u),
      TauCeti.W1p.value (groundProjPerp uStar u)⟫_ℝ = 0 := by
    rw [value_groundProj, inner_smul_left, conj_trivial]
    have h0 :
        ⟪TauCeti.W1p.value uStar, TauCeti.W1p.value (groundProjPerp uStar u)⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact inner_value_groundProjPerp hnorm u
    rw [h0, mul_zero]
  have hnorm_proj : ‖TauCeti.W1p.value (groundProj uStar u)‖ ^ 2 =
      ⟪TauCeti.W1p.value u, TauCeti.W1p.value uStar⟫_ℝ ^ 2 := by
    rw [value_groundProj, norm_smul, Real.norm_eq_abs, hnorm, mul_one, sq_abs]
  calc ‖TauCeti.W1p.value u‖ ^ 2
      = ‖TauCeti.W1p.value (groundProj uStar u) +
          TauCeti.W1p.value (groundProjPerp uStar u)‖ ^ 2 := by rw [hsum]
    _ = ‖TauCeti.W1p.value (groundProj uStar u)‖ ^ 2 +
          2 * ⟪TauCeti.W1p.value (groundProj uStar u),
            TauCeti.W1p.value (groundProjPerp uStar u)⟫_ℝ +
          ‖TauCeti.W1p.value (groundProjPerp uStar u)‖ ^ 2 := norm_add_sq_real _ _
    _ = ⟪TauCeti.W1p.value u, TauCeti.W1p.value uStar⟫_ℝ ^ 2 +
          ‖TauCeti.W1p.value (groundProjPerp uStar u)‖ ^ 2 := by
        rw [horth, mul_zero, add_zero, hnorm_proj]

private lemma schrodingerRayleighQuotient_eq_div_norm_value
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) (u : H1Cube d) :
    schrodingerRayleighQuotient d V hV u =
      schrodingerForm d V hV u u / ‖TauCeti.W1p.value u‖ ^ 2 := by
  rw [schrodingerRayleighQuotient_def, ← norm_valueLCubeSpec u,
    ← norm_value_sq_eq_valueLCubeSpec u]

private lemma schrodingerForm_sub_mul_norm_sq_eq_groundProjPerp
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {uStar : H1Cube d}
    {lam₀ : ℝ}
    (heig : ∀ v : H1Cube d,
      schrodingerForm d V hV uStar v =
        lam₀ * ⟪TauCeti.W1p.value uStar, TauCeti.W1p.value v⟫_ℝ)
    (hnorm : ‖TauCeti.W1p.value uStar‖ = 1) (u : H1Cube d) :
    schrodingerForm d V hV u u - lam₀ * ‖TauCeti.W1p.value u‖ ^ 2 =
      schrodingerForm d V hV (groundProjPerp uStar u) (groundProjPerp uStar u) -
        lam₀ * ‖TauCeti.W1p.value (groundProjPerp uStar u)‖ ^ 2 := by
  set α : ℝ := ⟪TauCeti.W1p.value u, TauCeti.W1p.value uStar⟫_ℝ
  set w : H1Cube d := groundProjPerp uStar u
  have hu_eq : u = α • uStar + w := (add_sub_cancel (α • uStar) u).symm
  have horth : ⟪TauCeti.W1p.value uStar, TauCeti.W1p.value w⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_value_groundProjPerp hnorm u
  have hcross : schrodingerForm d V hV uStar w = 0 := by rw [heig w, horth, mul_zero]
  have hself : schrodingerForm d V hV uStar uStar = lam₀ := by
    rw [heig uStar, value_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
  have h1 : schrodingerForm d V hV u u =
      α ^ 2 * schrodingerForm d V hV uStar uStar +
        2 * α * schrodingerForm d V hV uStar w + schrodingerForm d V hV w w := by
    conv_lhs => rw [hu_eq]
    exact symm_bilinear_smul_add (schrodingerForm d V hV) (schrodingerForm_symm V hV) α uStar w
  have hnorm_u := norm_value_sq_eq_proj_add_perp hnorm u
  have halg : ∀ {au as ac aw nu nw : ℝ},
      au = α ^ 2 * as + 2 * α * ac + aw → as = lam₀ → ac = 0 → nu = α ^ 2 + nw →
      au - lam₀ * nu = aw - lam₀ * nw := fun h1 h2 h3 h4 ↦ by rw [h1, h2, h3, h4]; ring
  exact halg h1 hself hcross hnorm_u

/-- **$L^2$ ground-state stability bound**: for any $u \in H^1((0, 1)^d)$ with `W1p.value u ≠ 0`,
$$
  \|P^\perp u\|_{L^2}^2
    \le \frac{1}{\lambda_1 - \lambda_0}
        \bigl(\mathcal{E}_V(u) - \lambda_0\bigr)\,\|u\|_{L^2}^2.
$$ -/
theorem norm_value_groundProjPerp_sq_le {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {uStar : H1Cube d}
    {lam₀ lam₁ : ℝ}
    (heig : ∀ v : H1Cube d,
      schrodingerForm d V hV uStar v =
        lam₀ * ⟪TauCeti.W1p.value uStar, TauCeti.W1p.value v⟫_ℝ)
    (hnorm : ‖TauCeti.W1p.value uStar‖ = 1) (hgap : lam₀ < lam₁)
    (hspec : ∀ w : H1Cube d,
      ⟪TauCeti.W1p.value w, TauCeti.W1p.value uStar⟫_ℝ = 0 →
      lam₁ * ‖TauCeti.W1p.value w‖ ^ 2 ≤ schrodingerForm d V hV w w)
    {u : H1Cube d} (hu : TauCeti.W1p.value u ≠ 0) :
    ‖TauCeti.W1p.value (groundProjPerp uStar u)‖ ^ 2 ≤
      (1 / (lam₁ - lam₀)) *
        (schrodingerRayleighQuotient d V hV u - lam₀) *
        ‖TauCeti.W1p.value u‖ ^ 2 := by
  set w : H1Cube d := groundProjPerp uStar u
  have hspec_w := hspec w (inner_value_groundProjPerp hnorm u)
  have hquad := schrodingerForm_sub_mul_norm_sq_eq_groundProjPerp hV heig hnorm u
  have hden_pos : 0 < ‖TauCeti.W1p.value u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hgap_pos : 0 < lam₁ - lam₀ := sub_pos.mpr hgap
  rw [schrodingerRayleighQuotient_eq_div_norm_value]
  have halg : ∀ {au aw nu nw : ℝ}, 0 < nu → lam₁ * nw ≤ aw →
      au - lam₀ * nu = aw - lam₀ * nw →
      nw ≤ (1 / (lam₁ - lam₀)) * (au / nu - lam₀) * nu := by
    intro au aw nu nw hnu hsp hq
    have hrew : (1 / (lam₁ - lam₀)) * (au / nu - lam₀) * nu =
        (au - lam₀ * nu) / (lam₁ - lam₀) := by field_simp [hnu.ne', hgap_pos.ne']
    rw [hrew, le_div_iff₀ hgap_pos]; linarith
  exact halg hden_pos hspec_w hquad

/-- **Gradient ground-state stability bound**: when $V \ge 0$ a.e., for every
$u \in H^1((0, 1)^d)$ with `W1p.value u ≠ 0`,
$$
  \|\nabla(P^\perp u)\|_{L^2}^2
    \le \frac{\lambda_1}{\lambda_1 - \lambda_0}
        \bigl(\mathcal{E}_V(u) - \lambda_0\bigr)\,\|u\|_{L^2}^2.
$$ -/
theorem norm_gradient_groundProjPerp_sq_le {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d)))
    (hV_nonneg : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), 0 ≤ V x)
    {uStar : H1Cube d} {lam₀ lam₁ : ℝ}
    (heig : ∀ v : H1Cube d,
      schrodingerForm d V hV uStar v =
        lam₀ * ⟪TauCeti.W1p.value uStar, TauCeti.W1p.value v⟫_ℝ)
    (hnorm : ‖TauCeti.W1p.value uStar‖ = 1) (hgap : lam₀ < lam₁)
    (hspec : ∀ w : H1Cube d,
      ⟪TauCeti.W1p.value w, TauCeti.W1p.value uStar⟫_ℝ = 0 →
      lam₁ * ‖TauCeti.W1p.value w‖ ^ 2 ≤ schrodingerForm d V hV w w)
    {u : H1Cube d} (hu : TauCeti.W1p.value u ≠ 0) :
    ‖TauCeti.W1p.gradient (groundProjPerp uStar u)‖ ^ 2 ≤
      (lam₁ / (lam₁ - lam₀)) *
        (schrodingerRayleighQuotient d V hV u - lam₀) *
        ‖TauCeti.W1p.value u‖ ^ 2 := by
  set w : H1Cube d := groundProjPerp uStar u
  have hden_pos : 0 < ‖TauCeti.W1p.value u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hgap_pos : 0 < lam₁ - lam₀ := sub_pos.mpr hgap
  have hlam₀_nn : 0 ≤ lam₀ := by
    have h1 := mul_norm_value_sq_le_schrodingerForm hV hV_nonneg uStar
    rw [heig uStar, value_inner_self_eq_norm_sq, hnorm, one_pow, mul_one, mul_one] at h1
    exact h1
  have hpot_nn :
      0 ≤ ∫ x in SpectralBarron.unitOpenCube d,
        V x * (TauCeti.W1p.value w x * TauCeti.W1p.value w x) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hV_nonneg] with x hx
    exact mul_nonneg hx (mul_self_nonneg _)
  have hgrad_le : ‖TauCeti.W1p.gradient w‖ ^ 2 ≤ schrodingerForm d V hV w w := by
    rw [schrodingerForm_apply, real_inner_self_eq_norm_sq]; linarith
  have hquad := schrodingerForm_sub_mul_norm_sq_eq_groundProjPerp hV heig hnorm u
  have hl2 := norm_value_groundProjPerp_sq_le hV heig hnorm hgap hspec hu
  rw [schrodingerRayleighQuotient_eq_div_norm_value] at hl2 ⊢
  have halg : ∀ {g au aw nu nw : ℝ}, 0 < nu → g ≤ aw →
      au - lam₀ * nu = aw - lam₀ * nw →
      nw ≤ (1 / (lam₁ - lam₀)) * (au / nu - lam₀) * nu →
      g ≤ (lam₁ / (lam₁ - lam₀)) * (au / nu - lam₀) * nu := by
    intro g au aw nu nw hnu hg hq hl
    have hex : (au / nu - lam₀) * nu = au - lam₀ * nu := by field_simp [hnu.ne']
    have hcomb : g ≤ (au / nu - lam₀) * nu +
        lam₀ * ((1 / (lam₁ - lam₀)) * (au / nu - lam₀) * nu) := by
      have : aw = (au / nu - lam₀) * nu + lam₀ * nw := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hl hlam₀_nn]
    refine hcomb.trans_eq ?_
    field_simp [hgap_pos.ne']; ring
  exact halg hden_pos hgrad_le hquad hl2

/-- **Full $H^1$ ground-state stability bound**: for every $u \in H^1((0, 1)^d)$ with
`W1p.value u ≠ 0`,
$$
  \|P^\perp u\|_{H^1}^2
    \le \frac{1 + \lambda_1}{\lambda_1 - \lambda_0}
        \bigl(\mathcal{E}_V(u) - \lambda_0\bigr)\,\|u\|_{L^2}^2.
$$ -/
theorem norm_groundProjPerp_sq_le {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d)))
    (hV_nonneg : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), 0 ≤ V x)
    {uStar : H1Cube d} {lam₀ lam₁ : ℝ}
    (heig : ∀ v : H1Cube d,
      schrodingerForm d V hV uStar v =
        lam₀ * ⟪TauCeti.W1p.value uStar, TauCeti.W1p.value v⟫_ℝ)
    (hnorm : ‖TauCeti.W1p.value uStar‖ = 1) (hgap : lam₀ < lam₁)
    (hspec : ∀ w : H1Cube d,
      ⟪TauCeti.W1p.value w, TauCeti.W1p.value uStar⟫_ℝ = 0 →
      lam₁ * ‖TauCeti.W1p.value w‖ ^ 2 ≤ schrodingerForm d V hV w w)
    {u : H1Cube d} (hu : TauCeti.W1p.value u ≠ 0) :
    ‖groundProjPerp uStar u‖ ^ 2 ≤
      ((1 + lam₁) / (lam₁ - lam₀)) *
        (schrodingerRayleighQuotient d V hV u - lam₀) *
        ‖TauCeti.W1p.value u‖ ^ 2 := by
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  have hl2 := norm_value_groundProjPerp_sq_le hV heig hnorm hgap hspec hu
  have hgrad := norm_gradient_groundProjPerp_sq_le hV hV_nonneg heig hnorm hgap hspec hu
  have hgap_ne : lam₁ - lam₀ ≠ 0 := (sub_pos.mpr hgap).ne'
  refine (add_le_add hl2 hgrad).trans_eq ?_
  field_simp [hgap_ne]

/-- **Normalized $H^1$ ground-state stability bound**: for every $u \in H^1((0, 1)^d)$ normalized to
$\|u\|_{L^2((0, 1)^d)} = 1$,
$$
  \|P^\perp u\|_{H^1}^2
    \le \frac{1 + \lambda_1}{\lambda_1 - \lambda_0}
        \bigl(\mathcal{E}_V(u) - \lambda_0\bigr).
$$ -/
theorem norm_groundProjPerp_sq_le_of_norm_eq_one {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d)))
    (hV_nonneg : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), 0 ≤ V x)
    {uStar : H1Cube d} {lam₀ lam₁ : ℝ}
    (heig : ∀ v : H1Cube d,
      schrodingerForm d V hV uStar v =
        lam₀ * ⟪TauCeti.W1p.value uStar, TauCeti.W1p.value v⟫_ℝ)
    (hnorm : ‖TauCeti.W1p.value uStar‖ = 1) (hgap : lam₀ < lam₁)
    (hspec : ∀ w : H1Cube d,
      ⟪TauCeti.W1p.value w, TauCeti.W1p.value uStar⟫_ℝ = 0 →
      lam₁ * ‖TauCeti.W1p.value w‖ ^ 2 ≤ schrodingerForm d V hV w w)
    {u : H1Cube d} (hu : ‖TauCeti.W1p.value u‖ = 1) :
    ‖groundProjPerp uStar u‖ ^ 2 ≤
      ((1 + lam₁) / (lam₁ - lam₀)) * (schrodingerRayleighQuotient d V hV u - lam₀) := by
  have hne : TauCeti.W1p.value u ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  simpa only [hu, one_pow, mul_one] using
    norm_groundProjPerp_sq_le hV hV_nonneg heig hnorm hgap hspec hne

/-! ### Concrete `[Nontrivial]` witness: constant potential $V = 1$ on $(0, 1)$ -/

/-- Concrete `[Nontrivial]` witness for the spectral theory on $(0, 1)$ with constant potential
$V = 1$: the ground-state eigenvalue is $\lambda_0 = 1$, there exists a strictly positive spectral
gap $\lambda_1 > 1$ orthogonal to the Barron ground state, and the $H^1$ stability estimate holds
for every $u \in H^1((0, 1))$ with $\|u\|_{L^2} = 1$. -/
theorem schrodingerSpectrum_const_one_witness :
    let V : SpectralBarron 1 0 := 1
    let hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube 1, (1 : ℝ) ≤ V.eval x :=
      fun _ _ ↦ by simp [V]
    schrodingerGroundEigenvalue 1 V.eval (memLp_barron_eval V) zero_lt_one
        (ae_lower_of_barron_lower hV_lower) = 1 ∧
      ∃ (uStar : SpectralBarron 1 (0 + 2)) (lam₁ : ℝ),
        1 < lam₁ ∧
        ∀ u : H1Cube 1, ‖TauCeti.W1p.value u‖ = 1 →
          ‖groundProjPerp (SpectralBarron.toW1p 1 (by norm_num) uStar) u‖ ^ 2 ≤
            ((1 + lam₁) / (lam₁ - 1)) *
              (schrodingerRayleighQuotient 1 V.eval (memLp_barron_eval V) u - 1) := by
  intro V hV_lower
  have hnormS :
      ‖schrodingerInvL2 1 V.eval (memLp_barron_eval V) zero_lt_one
        (ae_lower_of_barron_lower hV_lower)‖ = 1 :=
    barronGroundState_const_one_witness.1
  have hlam₀ :
      schrodingerGroundEigenvalue 1 V.eval (memLp_barron_eval V) zero_lt_one
        (ae_lower_of_barron_lower hV_lower) = 1 := by
    rw [schrodingerGroundEigenvalue_def, hnormS, inv_one]
  obtain ⟨uStar, lam₁, hnorm, _, heig, hgap, hspec⟩ :=
    exists_spectralGap_barron le_rfl V zero_lt_one hV_lower
  have hV_nonneg :
      ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube 1), (0 : ℝ) ≤ V.eval x := by
    filter_upwards [ae_lower_of_barron_lower hV_lower] with x hx
    linarith
  have hval :
      valueLCubeSpec 1 (SpectralBarron.toW1p 1 (by norm_num) uStar) =
        SpectralBarron.toL2 1 (0 + 2) uStar :=
    valueLCubeSpec_toW1p_barron le_rfl V zero_lt_one hV_lower uStar
  have hu₀_norm : ‖TauCeti.W1p.value (SpectralBarron.toW1p 1 (by norm_num) uStar)‖ = 1 :=
    (norm_value_eq_valueLCubeSpec _).trans ((congrArg (norm (E := L2Cube 1)) hval).trans hnorm)
  have hu₀_eig : ∀ v : H1Cube 1,
      schrodingerForm 1 V.eval (memLp_barron_eval V)
          (SpectralBarron.toW1p 1 (by norm_num) uStar) v =
        (1 : ℝ) *
          ⟪TauCeti.W1p.value (SpectralBarron.toW1p 1 (by norm_num) uStar),
            TauCeti.W1p.value v⟫_ℝ :=
    fun v ↦ (heig v).trans (congrArg (· * _) hlam₀)
  have hgap1 : (1 : ℝ) < lam₁ := hlam₀ ▸ hgap
  refine ⟨hlam₀, uStar, lam₁, hgap1, fun u hu ↦ ?_⟩
  exact norm_groundProjPerp_sq_le_of_norm_eq_one (memLp_barron_eval V) hV_nonneg hu₀_eig hu₀_norm
    hgap1 hspec hu

end Stability

end TauCeti.PDE
