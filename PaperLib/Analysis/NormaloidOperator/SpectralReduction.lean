module

public import PaperLib.Analysis.NormaloidOperator.Basic
public import PaperLib.Analysis.NormaloidOperator.DirectIntegral
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Spectral Reduction, Principal Roots of Normal Operators, and Normaloid Roots

Unconditional principal `n`-th roots of bounded normal operators via the Borel functional
calculus, kernel/closed-range reducing decompositions for normal operators, Conway's reducibility
theorem for operators commuting with non-scalar normal operators, the spectral-annulus normality
criterion for roots of normal operators, fiberwise direct-integral normality bridges, and
separable cyclic `*`-reducing subspaces.

## Main declarations

- Principal `n`-th roots: `Complex.principalNthRoot`, `Complex.norm_principalNthRoot`,
  `Complex.principalNthRoot_pow`, `Complex.measurable_principalNthRoot`,
  `ContinuousLinearMap.principalNthRootOp`, `ContinuousLinearMap.isStarNormal_principalNthRootOp`,
  `ContinuousLinearMap.principalNthRootOp_pow`, `ContinuousLinearMap.exists_isStarNormal_pow_eq`.
- Kernel/range reducing decomposition:
  `IsStarNormal.orthogonal_ker_eq_topologicalClosure_range`,
  `IsStarNormal.orthogonal_topologicalClosure_range_eq_ker`,
  `IsStarNormal.isReducing_ker_of_commute`,
  `IsStarNormal.isReducing_topologicalClosure_range_of_commute`,
  `ContinuousLinearMap.isReducing_ker_pow_of_isStarNormal`,
  `ContinuousLinearMap.isReducing_topologicalClosure_range_pow_of_isStarNormal` (reusing Mathlib's
  `ContinuousLinearMap.IsStarNormal.ker_adjoint_eq_ker` and
  `ContinuousLinearMap.IsStarNormal.orthogonal_range`).
- Conway reducibility:
  `ContinuousLinearMap.isReducibleOperator_of_commute_isStarNormal_not_isScalarOperator`,
  `IsStarNormal.isReducibleOperator_of_one_lt_rank`.
- Spectral-annulus root theorem:
  `ContinuousLinearMap.norm_apply_eq_norm_adjoint_apply_of_isStarNormal_pow`,
  `ContinuousLinearMap.isStarNormal_of_isStarNormal_pow_of_reducing_norm_pow`,
  `ContinuousLinearMap.IsCompletelyNormaloid.isStarNormal_of_isStarNormal_pow`.
- Direct-integral normaloid bridge: `ContinuousLinearMap.IsCompletelyNormaloid.ae_isNormaloid`,
  `ContinuousLinearMap.IsNormaloid.isScalarMultipleOfUnitary_of_pow_eq_smul_one`,
  `ContinuousLinearMap.IsNormaloid.isStarNormal_of_pow_eq_smul_one`,
  `ContinuousLinearMap.IsCompletelyNormaloid.isStarNormal_of_pow_eq_diagonalisableOp`.
- Separable cyclic `*`-reducing subspace: `ContinuousLinearMap.starWordEval`,
  `ContinuousLinearMap.cyclicStarSubspace`, `ContinuousLinearMap.self_mem_cyclicStarSubspace`,
  `ContinuousLinearMap.isClosed_cyclicStarSubspace`,
  `ContinuousLinearMap.instSeparableSpaceCyclicStarSubspace`,
  `ContinuousLinearMap.isReducing_cyclicStarSubspace`,
  `ContinuousLinearMap.isStarNormal_iff_forall_restrict_cyclicStarSubspace`.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped InnerProductSpace ENNReal NNReal

/-! ### Section 1: Principal `n`-th Roots of Complex Numbers and Normal Operators -/

namespace Complex

/-- The Borel-measurable principal `n`-th root of a complex number `ζ`, given in polar form by
`‖ζ‖ ^ (1 / n) * exp (I * arg ζ / n)`. -/
noncomputable def principalNthRoot (n : ℕ) (ζ : ℂ) : ℂ :=
  ((‖ζ‖ ^ (1 / (n : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (ζ.arg : ℂ) * (1 / (n : ℂ)))

theorem principalNthRoot_def (n : ℕ) (ζ : ℂ) :
    principalNthRoot n ζ =
      ((‖ζ‖ ^ (1 / (n : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (ζ.arg : ℂ) * (1 / (n : ℂ))) :=
  rfl

@[simp]
theorem norm_principalNthRoot (n : ℕ) (ζ : ℂ) :
    ‖principalNthRoot n ζ‖ = ‖ζ‖ ^ (1 / (n : ℝ)) := by
  rw [principalNthRoot_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ζ) _)]
  have hexp : Complex.I * (ζ.arg : ℂ) * (1 / (n : ℂ)) =
      ((ζ.arg / (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem principalNthRoot_zero {n : ℕ} (hn : 1 ≤ n) : principalNthRoot n 0 = 0 := by
  rw [principalNthRoot_def, norm_zero, Real.zero_rpow (by positivity), Complex.ofReal_zero,
    zero_mul]

/-- Raising the principal `n`-th root of `ζ` to the `n`-th power recovers `ζ` for `n ≥ 1`. -/
theorem principalNthRoot_pow {n : ℕ} (hn : 1 ≤ n) (ζ : ℂ) : (principalNthRoot n ζ) ^ n = ζ := by
  by_cases hζ : ζ = 0
  · rw [hζ, principalNthRoot_zero hn, zero_pow (by omega)]
  · rw [principalNthRoot_def, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    have hr : (‖ζ‖ ^ (1 / (n : ℝ))) ^ n = ‖ζ‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ζ),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he : (n : ℂ) * (Complex.I * (ζ.arg : ℂ) * (1 / (n : ℂ))) = (ζ.arg : ℂ) * Complex.I := by
      field_simp [hnC]
    rw [hr, he]; exact Complex.norm_mul_exp_arg_mul_I ζ

/-- The principal `n`-th root is Borel measurable on `ℂ`. -/
@[fun_prop]
theorem measurable_principalNthRoot (n : ℕ) : Measurable (principalNthRoot n) :=
  (Complex.measurable_ofReal.comp (continuous_norm.measurable.pow_const _)).mul
    (Complex.continuous_exp.measurable.comp
      ((measurable_const.mul (Complex.measurable_ofReal.comp Complex.measurable_arg)).mul
        measurable_const))

end Complex

namespace ContinuousLinearMap

section PrincipalNthRootOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_le_norm_of_mem_spectrum_clm (N : H →L[ℂ] H) {z : ℂ} (hz : z ∈ spectrum ℂ N) :
    ‖z‖ ≤ ‖N‖ := by
  by_cases hsub : Subsingleton H
  · have h1 : algebraMap ℂ (H →L[ℂ] H) z - N = 1 := Subsingleton.elim _ _
    exact False.elim (hz (spectrum.mem_resolventSet_iff.mpr (h1.symm ▸ isUnit_one)))
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    exact spectrum.norm_le_norm_of_mem hz

/-- The canonical Borel-functional-calculus principal `n`-th root of a bounded normal operator `N`
on a complex Hilbert space. -/
noncomputable def principalNthRootOp (N : H →L[ℂ] H) [IsStarNormal N] (n : ℕ) : H →L[ℂ] H :=
  N.borelCalculus <|
    TauCeti.BoundedBorelFunction.ofFunction (fun z : spectrum ℂ N ↦ Complex.principalNthRoot n z.1)
      ((Complex.measurable_principalNthRoot n).comp measurable_subtype_coe)
      ⟨‖N‖ ^ (1 / (n : ℝ)), Real.rpow_nonneg (norm_nonneg N) _, fun z ↦ by
        rw [Complex.norm_principalNthRoot]
        by_cases hsub : Subsingleton H
        · have h1 : algebraMap ℂ (H →L[ℂ] H) z.1 - N = 1 := Subsingleton.elim _ _
          exact False.elim (z.2 (spectrum.mem_resolventSet_iff.mpr (h1.symm ▸ isUnit_one)))
        · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
          exact Real.rpow_le_rpow (norm_nonneg z.1) (spectrum.norm_le_norm_of_mem z.2)
            (by positivity)⟩

theorem principalNthRootOp_def (N : H →L[ℂ] H) [IsStarNormal N] (n : ℕ) :
    N.principalNthRootOp n =
      N.borelCalculus
        (TauCeti.BoundedBorelFunction.ofFunction
          (fun z : spectrum ℂ N ↦ Complex.principalNthRoot n z.1)
          ((Complex.measurable_principalNthRoot n).comp measurable_subtype_coe)
          ⟨‖N‖ ^ (1 / (n : ℝ)), Real.rpow_nonneg (norm_nonneg N) _, fun z ↦ by
            rw [Complex.norm_principalNthRoot]
            exact Real.rpow_le_rpow (norm_nonneg z.1) (norm_le_norm_of_mem_spectrum_clm N z.2)
              (by positivity)⟩) :=
  rfl

/-- Norm bound `‖principalNthRootOp N n‖ ≤ ‖N‖ ^ (1 / n)`. -/
theorem norm_principalNthRootOp_le (N : H →L[ℂ] H) [IsStarNormal N] (n : ℕ) :
    ‖N.principalNthRootOp n‖ ≤ ‖N‖ ^ (1 / (n : ℝ)) := by
  rw [principalNthRootOp_def]
  exact N.norm_borelCalculus_le (Real.rpow_nonneg (norm_nonneg N) _) fun z ↦ by
    rw [TauCeti.BoundedBorelFunction.ofFunction_apply, Complex.norm_principalNthRoot]
    exact Real.rpow_le_rpow (norm_nonneg z.1) (norm_le_norm_of_mem_spectrum_clm N z.2)
      (by positivity)

/-- Any operator commuting with a normal operator `N` commutes with `principalNthRootOp N n`. -/
theorem commute_principalNthRootOp_of_commute {T N : H →L[ℂ] H} [IsStarNormal N]
    (h : Commute T N) (n : ℕ) : Commute T (N.principalNthRootOp n) := by
  rw [principalNthRootOp_def]; exact (N.forall_commute_borelCalculus_iff T).mpr h _

/-- The principal `n`-th root of a normal operator is normal. -/
theorem isStarNormal_principalNthRootOp (N : H →L[ℂ] H) [IsStarNormal N] (n : ℕ) :
    IsStarNormal (N.principalNthRootOp n) := by
  refine ⟨?_⟩; rw [principalNthRootOp_def, ← map_star]
  exact N.commute_borelCalculus_borelCalculus _ _

/-- For `n ≥ 1`, raising `principalNthRootOp N n` to the `n`-th power recovers `N`. -/
theorem principalNthRootOp_pow (N : H →L[ℂ] H) [IsStarNormal N] {n : ℕ} (hn : 1 ≤ n) :
    (N.principalNthRootOp n) ^ n = N := by
  rw [principalNthRootOp_def, ← map_pow]
  convert N.borelCalculus_restrict_id
  ext z; simp [Complex.principalNthRoot_pow hn]

/-- Every bounded normal operator on a complex Hilbert space admits a normal `n`-th root for every
`n ≥ 1`. -/
theorem exists_isStarNormal_pow_eq (N : H →L[ℂ] H) [IsStarNormal N] {n : ℕ} (hn : 1 ≤ n) :
    ∃ R : H →L[ℂ] H, IsStarNormal R ∧ R ^ n = N :=
  ⟨N.principalNthRootOp n, N.isStarNormal_principalNthRootOp n, N.principalNthRootOp_pow hn⟩

end PrincipalNthRootOp

end ContinuousLinearMap

/-! ### Section 2: Kernel and Closed-Range Reducing Decomposition for Normal Operators -/

namespace IsStarNormal

section KernelRangeRCLike

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The orthogonal complement of the kernel of a normal operator equals the closure of its
range. -/
theorem orthogonal_ker_eq_topologicalClosure_range {N : H →L[𝕜] H} (hN : IsStarNormal N) :
    (LinearMap.ker (N : H →ₗ[𝕜] H))ᗮ = (LinearMap.range (N : H →ₗ[𝕜] H)).topologicalClosure := by
  rw [← ContinuousLinearMap.IsStarNormal.orthogonal_range hN,
    Submodule.orthogonal_orthogonal_eq_closure]

/-- The orthogonal complement of the closed range of a normal operator equals its kernel. -/
theorem orthogonal_topologicalClosure_range_eq_ker {N : H →L[𝕜] H} (hN : IsStarNormal N) :
    (LinearMap.range (N : H →ₗ[𝕜] H)).topologicalClosureᗮ = LinearMap.ker (N : H →ₗ[𝕜] H) := by
  rw [Submodule.orthogonal_closure, ContinuousLinearMap.IsStarNormal.orthogonal_range hN]

end KernelRangeRCLike

section KernelRangeReducing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `F` commutes with a normal operator `N`, then `ker N` reduces `F`. -/
theorem isReducing_ker_of_commute {N F : H →L[ℂ] H} (hN : IsStarNormal N) (hFN : Commute F N) :
    (LinearMap.ker (N : H →ₗ[ℂ] H)).IsReducing (F : Module.End ℂ H) := by
  have : CompleteSpace (LinearMap.ker (N : H →ₗ[ℂ] H)) := N.isClosed_ker.completeSpace_coe
  have hFadj : Commute F.adjoint N := by
    have h2 : star (F * star N) = star (star N * F) :=
      congrArg star (hN.commute_star_right hFN).eq
    rw [star_mul, star_mul, star_star, ContinuousLinearMap.star_eq_adjoint] at h2; exact h2.symm
  have hinv : ∀ G : H →L[ℂ] H, Commute G N →
      LinearMap.ker (N : H →ₗ[ℂ] H) ∈ Module.End.invtSubmodule (G : Module.End ℂ H) :=
    fun G hGN ↦ (Module.End.mem_invtSubmodule _).mpr fun x hx ↦ by
      simp only [Submodule.mem_comap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
      calc N (G x) = (N * G) x := rfl
        _ = (G * N) x := by rw [hGN.eq]
        _ = 0 := by change G (N x) = 0; rw [hx, map_zero]
  exact ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
    ⟨hinv F hFN, hinv F.adjoint hFadj⟩

/-- If `F` commutes with a normal operator `N`, then `closure (range N)` reduces `F`. -/
theorem isReducing_topologicalClosure_range_of_commute {N F : H →L[ℂ] H} (hN : IsStarNormal N)
    (hFN : Commute F N) :
    (LinearMap.range (N : H →ₗ[ℂ] H)).topologicalClosure.IsReducing (F : Module.End ℂ H) := by
  have : CompleteSpace (LinearMap.ker (N : H →ₗ[ℂ] H)) := N.isClosed_ker.completeSpace_coe
  rw [← hN.orthogonal_ker_eq_topologicalClosure_range]
  exact (Submodule.isReducing_orthogonal_iff _ _).mpr (hN.isReducing_ker_of_commute hFN)

end KernelRangeReducing

end IsStarNormal

namespace ContinuousLinearMap

section KernelRangePow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `T ^ n` is normal, then `ker (T ^ n)` reduces `T`. -/
theorem isReducing_ker_pow_of_isStarNormal {T : H →L[ℂ] H} {n : ℕ} (hN : IsStarNormal (T ^ n)) :
    (LinearMap.ker ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H)).IsReducing (T : Module.End ℂ H) :=
  hN.isReducing_ker_of_commute ((Commute.refl T).pow_right n)

/-- If `T ^ n` is normal, then `closure (range (T ^ n))` reduces `T`. -/
theorem isReducing_topologicalClosure_range_pow_of_isStarNormal {T : H →L[ℂ] H} {n : ℕ}
    (hN : IsStarNormal (T ^ n)) :
    (LinearMap.range ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure.IsReducing
      (T : Module.End ℂ H) :=
  hN.isReducing_topologicalClosure_range_of_commute ((Commute.refl T).pow_right n)

end KernelRangePow

/-! ### Section 3: Conway's Reducibility Theorem -/

section ProjectionHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma isClosed_range_of_isIdempotent {P : H →L[ℂ] H} (hP : P * P = P) :
    IsClosed (LinearMap.range (P : H →ₗ[ℂ] H) : Set H) := by
  have hEq : LinearMap.range (P : H →ₗ[ℂ] H) =
      LinearMap.ker (((1 : H →L[ℂ] H) - P : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, coe_coe, sub_apply, one_def, id_apply,
      sub_eq_zero]
    refine ⟨?_, fun hy ↦ ⟨y, hy.symm⟩⟩
    rintro ⟨x, rfl⟩; change P x = (P * P) x; rw [hP]
  rw [hEq]; exact ((1 : H →L[ℂ] H) - P).isClosed_ker

private lemma isReducing_range_of_proj_commute [CompleteSpace H] {T P : H →L[ℂ] H} (hP : P * P = P)
    (hsa : IsSelfAdjoint P) (hcomm : Commute T P) :
    (LinearMap.range (P : H →ₗ[ℂ] H)).IsReducing (T : Module.End ℂ H) := by
  have : CompleteSpace (LinearMap.range (P : H →ₗ[ℂ] H)) :=
    (isClosed_range_of_isIdempotent hP).completeSpace_coe
  have hcomm_adj : Commute T.adjoint P := by
    have h2 : star (T * P) = star (P * T) := congrArg star hcomm.eq
    simp only [star_mul, hsa.star_eq, star_eq_adjoint] at h2; exact h2.symm
  rw [isReducing_iff_mem_invtSubmodule_adjoint]
  refine ⟨(Module.End.mem_invtSubmodule _).mpr ?_, (Module.End.mem_invtSubmodule _).mpr ?_⟩
  · rintro _ ⟨u, rfl⟩; exact ⟨T u, by change (P * T) u = (T * P) u; rw [hcomm.eq]⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨T.adjoint u, by change (P * T.adjoint) u = (T.adjoint * P) u; rw [hcomm_adj.eq]⟩

end ProjectionHelpers

section ConwayReducibility

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Conway's reducibility theorem**: any bounded operator commuting with a non-scalar normal
operator on a complex Hilbert space is reducible. -/
theorem isReducibleOperator_of_commute_isStarNormal_not_isScalarOperator {T N : H →L[ℂ] H}
    [IsStarNormal N] (hN : ¬ N.IsScalarOperator) (hcomm : Commute T N) :
    T.IsReducibleOperator := by
  have hntH : Nontrivial H := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h; exact hN ⟨0, Subsingleton.elim _ _⟩
  have htwo : ∃ z₁ ∈ spectrum ℂ N, ∃ z₂ ∈ spectrum ℂ N, z₁ ≠ z₂ := by
    by_contra hsing; push Not at hsing
    obtain ⟨z₀, hz₀⟩ := spectrum.nonempty N
    set M : H →L[ℂ] H := N - z₀ • (1 : H →L[ℂ] H)
    have hM_norm : IsStarNormal M := ⟨by
      rw [show star M = star N - star z₀ • (1 : H →L[ℂ] H) by simp [M, star_smul]]
      exact ((IsStarNormal.star_comm_self (x := N)).sub_left
        (Commute.smul_left (Commute.one_left _) _)).sub_right
        (Commute.smul_right (Commute.one_right _) _)⟩
    have hspec_zero : ∀ w ∈ spectrum ℂ M, w = 0 := fun w hw ↦ by
      have hw' : w + z₀ ∈ spectrum ℂ N := by
        rw [spectrum.mem_iff] at hw ⊢
        rwa [show algebraMap ℂ (H →L[ℂ] H) (w + z₀) - N = algebraMap ℂ (H →L[ℂ] H) w - M by
          simp only [M, map_add, Algebra.algebraMap_eq_smul_one]; abel]
      exact add_eq_right.mp (hsing (w + z₀) hw' z₀ hz₀)
    have hsr : spectralRadius ℂ M = 0 := by
      rw [spectralRadius]; refine le_antisymm (iSup₂_le fun w hw ↦ ?_) bot_le
      rcases mem_quasispectrum_iff.mp hw with rfl | hw'
      · simp
      · simp [hspec_zero w hw']
    have hM0 : M = 0 := eq_zero_of_isNormaloid_of_spectralRadius_eq_zero
      (hM_norm.isQuasinormal.isHyponormal.isParanormal.isKParanormal le_rfl).isNormaloid hsr
    exact hN ⟨z₀, sub_eq_zero.mp hM0⟩
  obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := htwo
  have hne' : (⟨z₁, hz₁⟩ : spectrum ℂ N) ≠ ⟨z₂, hz₂⟩ := fun h ↦ hne (congrArg Subtype.val h)
  obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hdisj⟩ := t2_separation hne'
  set P := N.spectralPVM.proj U₁ hU₁.measurableSet
  set Q := N.spectralPVM.proj U₂ hU₂.measurableSet
  have hP_ne : P ≠ 0 := N.spectralPVM_proj_ne_zero hU₁ ⟨⟨z₁, hz₁⟩, hx₁⟩
  have hQ_ne : Q ≠ 0 := N.spectralPVM_proj_ne_zero hU₂ ⟨⟨z₂, hz₂⟩, hx₂⟩
  have hPQ : P * Q = 0 :=
    N.spectralPVM.proj_mul_eq_zero_of_disjoint hU₁.measurableSet hU₂.measurableSet hdisj
  refine ⟨LinearMap.range (P : H →ₗ[ℂ] H),
    isClosed_range_of_isIdempotent (N.spectralPVM.proj_idem U₁ hU₁.measurableSet), ⟨?_, ?_⟩,
    isReducing_range_of_proj_commute (N.spectralPVM.proj_idem U₁ hU₁.measurableSet)
      (N.spectralPVM.isSelfAdjoint_proj U₁ hU₁.measurableSet)
      ((N.forall_commute_spectralPVM_proj_iff T).mpr hcomm U₁ hU₁.measurableSet)⟩
  · intro hbot; apply hP_ne; ext v
    have hv : P v ∈ (⊥ : Submodule ℂ H) := hbot ▸ ⟨v, rfl⟩; simpa using hv
  · intro htop; apply hQ_ne; ext w
    obtain ⟨u, hu⟩ : Q w ∈ LinearMap.range (P : H →ₗ[ℂ] H) := htop.symm ▸ Submodule.mem_top
    have hPw : P (Q w) = Q w := hu ▸ N.spectralPVM.proj_apply_proj U₁ hU₁.measurableSet u
    have hzero : P (Q w) = 0 := by change (P * Q) w = 0; rw [hPQ, zero_apply]
    simpa [hPw] using hzero

end ConwayReducibility

end ContinuousLinearMap

namespace IsStarNormal

/-- Every bounded normal operator on a complex Hilbert space of rank `> 1` is reducible. -/
theorem isReducibleOperator_of_one_lt_rank {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N : H →L[ℂ] H} (hN : IsStarNormal N)
    (hrank : 1 < Module.rank ℂ H) : N.IsReducibleOperator := by
  by_cases hsc : N.IsScalarOperator
  · obtain ⟨c, rfl⟩ := hsc
    have hnt : Nontrivial H := by
      by_contra h; rw [not_nontrivial_iff_subsingleton] at h; simp [rank_subsingleton'] at hrank
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    let M : Submodule ℂ H := Submodule.span ℂ {v}
    refine ⟨M, Submodule.isClosed_of_finiteDimensional M, ⟨?_, ?_⟩, ?_⟩
    · intro hbot
      exact hv ((Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton v)))
    · intro htop
      have h1 : Module.rank ℂ M ≤ 1 := by simpa [M] using rank_span_le (R := ℂ) ({v} : Set H)
      have h2 : Module.rank ℂ M = Module.rank ℂ H := htop ▸ rank_top ℂ H
      exact not_lt_of_ge (h2 ▸ h1) hrank
    · rw [Submodule.isReducing_iff]
      exact ⟨(Module.End.mem_invtSubmodule _).mpr fun x hx ↦ by simpa using M.smul_mem c hx,
        (Module.End.mem_invtSubmodule _).mpr fun x hx ↦ by simpa using Mᗮ.smul_mem c hx⟩
  · exact ContinuousLinearMap.isReducibleOperator_of_commute_isStarNormal_not_isScalarOperator
      hsc (Commute.refl N)

end IsStarNormal

/-! ### Section 4: The Spectral-Annulus Root Theorem -/

namespace ContinuousLinearMap

section SpectralAnnulusHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_sq_sum_of_pairwise_orthogonal {ι : Type*} (s : Finset ι) (f : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have horth_a : ⟪f a, ∑ i ∈ s, f i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_insert_self a s)
        i (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [show ‖f a + ∑ i ∈ s, f i‖ ^ 2 = ‖f a‖ ^ 2 + ‖∑ i ∈ s, f i‖ ^ 2 by
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_a,
      ih (fun i hi j hj hij ↦ horth i (Finset.mem_insert_of_mem hi)
        j (Finset.mem_insert_of_mem hj) hij)]

private lemma norm_pow_apply_le (A : H →L[ℂ] H) (k : ℕ) (v : H) :
    ‖(A ^ k) v‖ ≤ ‖A‖ ^ k * ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg A))

end SpectralAnnulusHelpers

section SpectralAnnulusRoot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma pvm_proj_biUnion_finset {X ι : Type*} [MeasurableSpace X]
    (P : TauCeti.ProjValMeasure X H) (s : Finset ι) (B : ι → Set X)
    (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j)) :
    P.proj (⋃ i ∈ s, B i) (Finset.measurableSet_biUnion s fun i _ ↦ hB i) =
      ∑ i ∈ s, P.proj (B i) (hB i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    have hd : Disjoint (B a) (⋃ i ∈ s, B i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hdisj (fun h ↦ ha (h ▸ hi))
    rw [← P.proj_union (hB a) (Finset.measurableSet_biUnion s fun i _ ↦ hB i) hd]
    exact P.proj_congr (by simp) _ _

private lemma norm_apply_bounds_on_annulus (N : H →L[ℂ] H) [IsStarNormal N]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {B : Set (spectrum ℂ N)} (hB : MeasurableSet B)
    (hspec : ∀ z ∈ B, a ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ b) {y : H}
    (hy : N.spectralPVM.proj B hB y = y) :
    a * ‖y‖ ≤ ‖N y‖ ∧ ‖N y‖ ≤ b * ‖y‖ := by
  set f_id : TauCeti.BoundedBorelFunction (spectrum ℂ N) :=
    TauCeti.BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ N))
  set g : TauCeti.BoundedBorelFunction (spectrum ℂ N) :=
    f_id * TauCeti.BoundedBorelFunction.indicator B hB 1
  have hNy : N y = N.borelCalculus g y := by
    calc N y = N (N.spectralPVM.proj B hB y) := by rw [hy]
      _ = (N * N.spectralPVM.proj B hB) y := rfl
      _ = (N.borelCalculus f_id *
          N.borelCalculus (TauCeti.BoundedBorelFunction.indicator B hB 1)) y := by
        rw [N.borelCalculus_restrict_id, N.borelCalculus_indicator hB]
      _ = N.borelCalculus g y := by rw [← map_mul]
  have hsq : ‖N y‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂(N.diagMeasure y) := by
    rw [hNy, N.norm_sq_borelCalculus_apply]
  have hmeas_y : (N.diagMeasure y).real B = ‖y‖ ^ 2 := by
    rw [measureReal_def, ← N.spectralPVM_diag y, ← N.spectralPVM.norm_sq_proj_apply B hB y, hy]
  have hint_g : Integrable (fun z ↦ ‖g z‖ ^ 2) (N.diagMeasure y) :=
    Integrable.of_bound (g.measurable.norm.pow_const 2).aestronglyMeasurable (‖g‖ ^ 2)
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (g.norm_coe_le_norm z) 2)
  have hint_const : ∀ c : ℝ, Integrable (B.indicator fun _ : spectrum ℂ N ↦ c) (N.diagMeasure y) :=
    fun c ↦ (integrable_const c).indicator hB
  have hlb_pt : ∀ z : spectrum ℂ N, B.indicator (fun _ ↦ a ^ 2) z ≤ ‖g z‖ ^ 2 := fun z ↦ by
    by_cases hz : z ∈ B
    · simp only [Set.indicator_of_mem hz, g, f_id, TauCeti.BoundedBorelFunction.mul_apply,
        TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
        ContinuousMap.id_apply, TauCeti.BoundedBorelFunction.indicator_apply,
        TauCeti.BoundedBorelFunction.one_apply, mul_one]
      exact pow_le_pow_left₀ ha (hspec z hz).1 2
    · simp [Set.indicator_of_notMem hz]
  have hub_pt : ∀ z : spectrum ℂ N, ‖g z‖ ^ 2 ≤ B.indicator (fun _ ↦ b ^ 2) z := fun z ↦ by
    by_cases hz : z ∈ B
    · simp only [Set.indicator_of_mem hz, g, f_id, TauCeti.BoundedBorelFunction.mul_apply,
        TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
        ContinuousMap.id_apply, TauCeti.BoundedBorelFunction.indicator_apply,
        TauCeti.BoundedBorelFunction.one_apply, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg z.1) (hspec z hz).2 2
    · simp [Set.indicator_of_notMem hz, g]
  have hlb_sq : (a * ‖y‖) ^ 2 ≤ ‖N y‖ ^ 2 := by
    calc (a * ‖y‖) ^ 2 = (N.diagMeasure y).real B * a ^ 2 := by rw [hmeas_y]; ring
      _ = ∫ z, B.indicator (fun _ ↦ a ^ 2) z ∂(N.diagMeasure y) := by
        rw [integral_indicator_const _ hB, smul_eq_mul]
      _ ≤ ‖N y‖ ^ 2 := hsq ▸ integral_mono (hint_const _) hint_g hlb_pt
  have hub_sq : ‖N y‖ ^ 2 ≤ (b * ‖y‖) ^ 2 := by
    calc ‖N y‖ ^ 2 ≤ ∫ z, B.indicator (fun _ ↦ b ^ 2) z ∂(N.diagMeasure y) :=
        hsq.symm ▸ integral_mono hint_g (hint_const _) hub_pt
      _ = (N.diagMeasure y).real B * b ^ 2 := by rw [integral_indicator_const _ hB, smul_eq_mul]
      _ = (b * ‖y‖) ^ 2 := by rw [hmeas_y]; ring
  exact ⟨(sq_le_sq₀ (mul_nonneg ha (norm_nonneg y)) (norm_nonneg _)).mp hlb_sq,
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg y))).mp hub_sq⟩

private lemma annulus_piece_diff_bound {T : H →L[ℂ] H} {n : ℕ} (hn : 1 ≤ n) [IsStarNormal (T ^ n)]
    (h_red : ∀ (M : Submodule ℂ H), IsClosed (M : Set H) →
      ∀ (hM : M.IsReducing (T : Module.End ℂ H)),
        ‖(T.restrict hM.mapsTo) ^ n‖ = ‖T.restrict hM.mapsTo‖ ^ n)
    {a b R δ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hR : 0 < R) (hδ : 0 < δ)
    (hab : b - a = δ) (hbR : b ≤ R) (hδb : δ ≤ b)
    {B : Set (spectrum ℂ (T ^ n))} (hB : MeasurableSet B)
    (hspec : ∀ z ∈ B, a ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ b) (x : H) :
    |‖T ((T ^ n).spectralPVM.proj B hB x)‖ ^ 2 -
        ‖T.adjoint ((T ^ n).spectralPVM.proj B hB x)‖ ^ 2| ≤
      (2 * R ^ (1 / (n : ℝ)) * δ ^ (1 / (n : ℝ))) *
        ‖(T ^ n).spectralPVM.proj B hB x‖ ^ 2 := by
  set P : H →L[ℂ] H := (T ^ n).spectralPVM.proj B hB
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hP_comm : Commute T P :=
    ((T ^ n).forall_commute_spectralPVM_proj_iff T).mpr ((Commute.refl T).pow_right n) B hB
  set Mj : Submodule ℂ H := LinearMap.range (P : H →ₗ[ℂ] H)
  have hMj_cl : IsClosed (Mj : Set H) :=
    isClosed_range_of_isIdempotent ((T ^ n).spectralPVM.proj_idem B hB)
  have : CompleteSpace Mj := hMj_cl.completeSpace_coe
  have hMj_red : Mj.IsReducing (T : Module.End ℂ H) :=
    isReducing_range_of_proj_commute ((T ^ n).spectralPVM.proj_idem B hB)
      ((T ^ n).spectralPVM.isSelfAdjoint_proj B hB) hP_comm
  have hMj_adj : ∀ v ∈ Mj, T.adjoint v ∈ Mj :=
    fun _ hv ↦ (isReducing_iff_mem_invtSubmodule_adjoint.mp hMj_red).2 hv
  have hbounds : ∀ y : Mj, a * ‖y‖ ≤ ‖(T ^ n) (y : H)‖ ∧ ‖(T ^ n) (y : H)‖ ≤ b * ‖y‖ := fun y ↦ by
    obtain ⟨w, hw⟩ := y.2
    have hPy : (T ^ n).spectralPVM.proj B hB (y : H) = y := by
      rw [← hw]; exact (T ^ n).spectralPVM.proj_apply_proj B hB w
    exact norm_apply_bounds_on_annulus (T ^ n) ha hb.le hB hspec hPy
  set Tj : Mj →L[ℂ] Mj := T.restrict hMj_red.mapsTo
  have hTj_pow_y : ∀ y : Mj, ((Tj ^ n) y : H) = (T ^ n) (y : H) := fun y ↦ by
    have h := congrArg (fun f : Mj →L[ℂ] Mj ↦ (f y : H)) (restrict_pow hMj_red.mapsTo n)
    simpa [Tj] using h.symm
  have hTj_pow_le : ‖Tj ^ n‖ ≤ b :=
    opNorm_le_bound _ hb.le fun y ↦ by rw [← Submodule.norm_coe, hTj_pow_y y]; exact (hbounds y).2
  set u : ℝ := b ^ (1 / (n : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hb _
  have hu_pow : u ^ n = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hTj_le : ‖Tj‖ ≤ u := by
    have hpow : ‖Tj‖ ^ n ≤ u ^ n := by rw [hu_pow, ← h_red Mj hMj_cl hMj_red]; exact hTj_pow_le
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge hpow (pow_lt_pow_left₀ hlt hu_pos.le (by omega))
  have hTjadj_le : ‖Tj.adjoint‖ ≤ u := by simpa [adjoint.norm_map] using hTj_le
  set y : Mj := ⟨P x, ⟨x, rfl⟩⟩
  have hTy_ub : ‖T (y : H)‖ ≤ u * ‖y‖ :=
    (Tj.le_opNorm y).trans (mul_le_mul_of_nonneg_right hTj_le (norm_nonneg y))
  have hTadjy_ub : ‖T.adjoint (y : H)‖ ≤ u * ‖y‖ := by
    simpa [Tj, adjoint_restrict hMj_red.mapsTo hMj_adj] using
      (Tj.adjoint.le_opNorm y).trans (mul_le_mul_of_nonneg_right hTjadj_le (norm_nonneg y))
  set l : ℝ := a / u ^ (n - 1)
  have hl_nn : 0 ≤ l := div_nonneg ha (pow_nonneg hu_pos.le _)
  have hTy_lb : l * ‖y‖ ≤ ‖T (y : H)‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hu_pos _)]
    have hdecomp : ((Tj ^ (n - 1)) (Tj y) : H) = (T ^ n) (y : H) := by
      rw [← mul_apply_eq_comp, ← pow_succ, Nat.sub_add_cancel hn, hTj_pow_y y]
    calc a * ‖y‖ ≤ ‖(T ^ n) (y : H)‖ := (hbounds y).1
      _ = ‖(Tj ^ (n - 1)) (Tj y)‖ := by rw [← Submodule.norm_coe, hdecomp]
      _ ≤ ‖Tj‖ ^ (n - 1) * ‖Tj y‖ := norm_pow_apply_le Tj (n - 1) (Tj y)
      _ ≤ u ^ (n - 1) * ‖T (y : H)‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hTj_le _) (norm_nonneg _)
      _ = ‖T (y : H)‖ * u ^ (n - 1) := mul_comm _ _
  have hTadjy_lb : l * ‖y‖ ≤ ‖T.adjoint (y : H)‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hu_pos _)]
    have hNadj_eq : (T ^ n).adjoint = T.adjoint ^ n := by
      rw [← star_eq_adjoint, ← star_eq_adjoint, star_pow]
    have hdecomp : ((Tj.adjoint ^ (n - 1)) (Tj.adjoint y) : H) = (T ^ n).adjoint (y : H) := by
      rw [← mul_apply_eq_comp, ← pow_succ, Nat.sub_add_cancel hn, hNadj_eq]
      simpa [Tj, adjoint_restrict hMj_red.mapsTo hMj_adj] using
        (congrArg (fun f : Mj →L[ℂ] Mj ↦ (f y : H)) (restrict_pow hMj_adj n)).symm
    calc a * ‖y‖ ≤ ‖(T ^ n) (y : H)‖ := (hbounds y).1
      _ = ‖(T ^ n).adjoint (y : H)‖ :=
        isStarNormal_iff_norm_eq_adjoint.mp ‹IsStarNormal (T ^ n)› (y : H)
      _ = ‖(Tj.adjoint ^ (n - 1)) (Tj.adjoint y)‖ := by rw [← Submodule.norm_coe, hdecomp]
      _ ≤ ‖Tj.adjoint‖ ^ (n - 1) * ‖Tj.adjoint y‖ :=
        norm_pow_apply_le Tj.adjoint (n - 1) (Tj.adjoint y)
      _ ≤ u ^ (n - 1) * ‖T.adjoint (y : H)‖ := by
        simpa [Tj, adjoint_restrict hMj_red.mapsTo hMj_adj] using
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hTjadj_le _) (norm_nonneg _)
      _ = ‖T.adjoint (y : H)‖ * u ^ (n - 1) := mul_comm _ _
  have hul_diff : u - l ≤ δ ^ (1 / (n : ℝ)) := by
    have hprod : (u - l) * u ^ (n - 1) = δ := by
      rw [sub_mul, ← pow_succ', Nat.sub_add_cancel hn, hu_pow,
        div_mul_cancel₀ _ (pow_ne_zero _ hu_pos.ne'), hab]
    set r0 : ℝ := δ ^ (1 / (n : ℝ))
    have hr0_pos : 0 < r0 := Real.rpow_pos_of_pos hδ _
    have hr0_pow : r0 * r0 ^ (n - 1) = δ := by
      rw [← pow_succ', Nat.sub_add_cancel hn, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    exact le_of_mul_le_mul_right (by
      rw [hprod, ← hr0_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr0_pos.le (Real.rpow_le_rpow hδ.le hδb (by positivity)) _) hr0_pos.le)
      (pow_pos hu_pos _)
  have hu_le : u ≤ R ^ (1 / (n : ℝ)) := Real.rpow_le_rpow hb.le hbR (by positivity)
  have hl_le_u : l ≤ u := by
    rw [div_le_iff₀ (pow_pos hu_pos _), ← pow_succ', Nat.sub_add_cancel hn, hu_pow]; linarith
  have hdiff_sq : u ^ 2 - l ^ 2 ≤ 2 * R ^ (1 / (n : ℝ)) * δ ^ (1 / (n : ℝ)) := by
    rw [show u ^ 2 - l ^ 2 = (u + l) * (u - l) by ring]
    exact mul_le_mul (by linarith) hul_diff (sub_nonneg.mpr hl_le_u) (by positivity)
  have hT_sq_ub : ‖T (P x)‖ ^ 2 ≤ u ^ 2 * ‖P x‖ ^ 2 := by
    simpa [mul_pow, y] using pow_le_pow_left₀ (norm_nonneg _) hTy_ub 2
  have hT_sq_lb : l ^ 2 * ‖P x‖ ^ 2 ≤ ‖T (P x)‖ ^ 2 := by
    simpa [mul_pow, y] using pow_le_pow_left₀ (mul_nonneg hl_nn (norm_nonneg y)) hTy_lb 2
  have hA_sq_ub : ‖T.adjoint (P x)‖ ^ 2 ≤ u ^ 2 * ‖P x‖ ^ 2 := by
    simpa [mul_pow, y] using pow_le_pow_left₀ (norm_nonneg _) hTadjy_ub 2
  have hA_sq_lb : l ^ 2 * ‖P x‖ ^ 2 ≤ ‖T.adjoint (P x)‖ ^ 2 := by
    simpa [mul_pow, y] using pow_le_pow_left₀ (mul_nonneg hl_nn (norm_nonneg y)) hTadjy_lb 2
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖P x‖]

private lemma annulus_diff_bound {T : H →L[ℂ] H} {n : ℕ} (hn : 1 ≤ n) [IsStarNormal (T ^ n)]
    (h_red : ∀ (M : Submodule ℂ H), IsClosed (M : Set H) →
      ∀ (hM : M.IsReducing (T : Module.End ℂ H)),
        ‖(T.restrict hM.mapsTo) ^ n‖ = ‖T.restrict hM.mapsTo‖ ^ n)
    (x : H) (m : ℕ) :
    |‖T x‖ ^ 2 - ‖T.adjoint x‖ ^ 2| ≤
      2 * (‖T ^ n‖ + 1) ^ (1 / (n : ℝ)) *
        ((‖T ^ n‖ + 1) / ((m : ℝ) + 1)) ^ (1 / (n : ℝ)) * ‖x‖ ^ 2 := by
  set N : H →L[ℂ] H := T ^ n
  set R : ℝ := ‖N‖ + 1
  set M : ℕ := m + 1
  have hR_pos : 0 < R := by positivity
  have hM_pos : (0 : ℝ) < M := by positivity
  let a : Fin M → ℝ := fun j ↦ (j.1 : ℝ) * R / (M : ℝ)
  let b : Fin M → ℝ := fun j ↦ ((j.1 : ℝ) + 1) * R / (M : ℝ)
  let B : Fin M → Set (spectrum ℂ N) := fun j ↦
    (fun z : spectrum ℂ N ↦ ‖z.1‖) ⁻¹' Set.Ico (a j) (b j)
  have hB_meas : ∀ j : Fin M, MeasurableSet (B j) := fun j ↦
    measurableSet_Ico.preimage (continuous_norm.comp continuous_subtype_val).measurable
  have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := fun i j hij ↦ by
    refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have h1 : ((i.1 : ℝ) + 1) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hba : b i ≤ a j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hR_pos.le) hM_pos.le
      linarith [hzi.2, hzj.1]
    · have h1 : ((j.1 : ℝ) + 1) ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hba : b j ≤ a i :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hR_pos.le) hM_pos.le
      linarith [hzj.2, hzi.1]
  have hB_cover : (⋃ j ∈ (Finset.univ : Finset (Fin M)), B j) = Set.univ := by
    ext z; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true]
    have hzR : ‖z.1‖ < R := lt_of_le_of_lt (norm_le_norm_of_mem_spectrum_clm N z.2) (by linarith)
    set t : ℝ := ‖z.1‖ * (M : ℝ) / R
    have ht0 : 0 ≤ t := by positivity
    refine ⟨⟨Nat.floor t, (Nat.floor_lt ht0).mpr ((div_lt_iff₀ hR_pos).mpr (by nlinarith))⟩, ?_, ?_⟩
    · change (Nat.floor t : ℝ) * R / (M : ℝ) ≤ ‖z.1‖
      rw [div_le_iff₀ hM_pos]; linarith [(le_div_iff₀ hR_pos).mp (Nat.floor_le ht0)]
    · change ‖z.1‖ < ((Nat.floor t : ℝ) + 1) * R / (M : ℝ)
      rw [lt_div_iff₀ hM_pos]; linarith [(div_lt_iff₀ hR_pos).mp (Nat.lt_floor_add_one t)]
  let Pj : Fin M → H →L[ℂ] H := fun j ↦ N.spectralPVM.proj (B j) (hB_meas j)
  have hsum_P : ∑ j : Fin M, Pj j = 1 := by
    rw [← pvm_proj_biUnion_finset N.spectralPVM Finset.univ B hB_meas hB_disj,
      N.spectralPVM.proj_congr hB_cover _ MeasurableSet.univ, N.spectralPVM.proj_univ]; rfl
  have hT_comm : ∀ j : Fin M, Commute T (Pj j) := fun j ↦
    (N.forall_commute_spectralPVM_proj_iff T).mpr ((Commute.refl T).pow_right n) (B j) (hB_meas j)
  have hTadj_comm : ∀ j : Fin M, Commute T.adjoint (Pj j) := fun j ↦ by
    have h2 : star (T * Pj j) = star (Pj j * T) := congrArg star (hT_comm j).eq
    rw [star_mul, star_mul, (N.spectralPVM.isSelfAdjoint_proj (B j) (hB_meas j)).star_eq,
      star_eq_adjoint] at h2; exact h2.symm
  have horth_P : ∀ (v : H) (i j : Fin M), i ≠ j → ⟪Pj i v, Pj j v⟫_ℂ = 0 := fun v i j hij ↦ by
    calc ⟪Pj i v, Pj j v⟫_ℂ = ⟪v, Pj i (Pj j v)⟫_ℂ :=
          (N.spectralPVM.isSelfAdjoint_proj (B i) (hB_meas i)).isSymmetric v _
      _ = 0 := by
          rw [← mul_apply_eq_comp,
            N.spectralPVM.proj_mul_eq_zero_of_disjoint (hB_meas i) (hB_meas j) (hB_disj hij),
            zero_apply, inner_zero_right]
  have hx_sum : ∑ j : Fin M, Pj j x = x := by rw [← sum_apply, hsum_P]; rfl
  have hnx_sq : ‖x‖ ^ 2 = ∑ j : Fin M, ‖Pj j x‖ ^ 2 := by
    nth_rw 1 [← hx_sum]
    exact norm_sq_sum_of_pairwise_orthogonal Finset.univ _ fun i _ j _ hij ↦ horth_P x i j hij
  have hnTx_sq : ‖T x‖ ^ 2 = ∑ j : Fin M, ‖T (Pj j x)‖ ^ 2 := by
    nth_rw 1 [← show ∑ j : Fin M, T (Pj j x) = T x by rw [← map_sum, hx_sum]]
    exact norm_sq_sum_of_pairwise_orthogonal Finset.univ _ fun i _ j _ hij ↦ by
      rw [show T (Pj i x) = Pj i (T x) from congrArg (fun f : H →L[ℂ] H ↦ f x) (hT_comm i).eq,
        show T (Pj j x) = Pj j (T x) from congrArg (fun f : H →L[ℂ] H ↦ f x) (hT_comm j).eq]
      exact horth_P (T x) i j hij
  have hnTadjx_sq : ‖T.adjoint x‖ ^ 2 = ∑ j : Fin M, ‖T.adjoint (Pj j x)‖ ^ 2 := by
    nth_rw 1 [← show ∑ j : Fin M, T.adjoint (Pj j x) = T.adjoint x by rw [← map_sum, hx_sum]]
    exact norm_sq_sum_of_pairwise_orthogonal Finset.univ _ fun i _ j _ hij ↦ by
      rw [show T.adjoint (Pj i x) = Pj i (T.adjoint x) from
          congrArg (fun f : H →L[ℂ] H ↦ f x) (hTadj_comm i).eq,
        show T.adjoint (Pj j x) = Pj j (T.adjoint x) from
          congrArg (fun f : H →L[ℂ] H ↦ f x) (hTadj_comm j).eq]
      exact horth_P (T.adjoint x) i j hij
  set C : ℝ := 2 * R ^ (1 / (n : ℝ)) * (R / (M : ℝ)) ^ (1 / (n : ℝ))
  have hpiece : ∀ j : Fin M, |‖T (Pj j x)‖ ^ 2 - ‖T.adjoint (Pj j x)‖ ^ 2| ≤
      C * ‖Pj j x‖ ^ 2 := fun j ↦
    annulus_piece_diff_bound hn h_red (a := a j) (b := b j) (R := R) (δ := R / (M : ℝ))
      (by positivity) (by positivity) hR_pos (div_pos hR_pos hM_pos)
      (by simp only [a, b]; ring)
      ((div_le_iff₀ hM_pos).mpr (by
        have hj1 : ((j.1 : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast j.2
        nlinarith))
      (div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) j.1, hR_pos]) hM_pos.le)
      (hB_meas j) (fun z hz ↦ ⟨hz.1, hz.2.le⟩) x
  calc |‖T x‖ ^ 2 - ‖T.adjoint x‖ ^ 2|
      = |∑ j : Fin M, (‖T (Pj j x)‖ ^ 2 - ‖T.adjoint (Pj j x)‖ ^ 2)| := by
        rw [hnTx_sq, hnTadjx_sq, Finset.sum_sub_distrib]
    _ ≤ ∑ j : Fin M, |‖T (Pj j x)‖ ^ 2 - ‖T.adjoint (Pj j x)‖ ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin M, C * ‖Pj j x‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hpiece j
    _ = C * ‖x‖ ^ 2 := by rw [← Finset.mul_sum, ← hnx_sq]
    _ = 2 * (‖T ^ n‖ + 1) ^ (1 / (n : ℝ)) *
        ((‖T ^ n‖ + 1) / ((m : ℝ) + 1)) ^ (1 / (n : ℝ)) * ‖x‖ ^ 2 := by simp [C, R, M, N]

/-- **Spectral-annulus root theorem**: if `T ^ n` is normal (`n ≥ 1`) and every closed reducing
restriction `T|_M` satisfies `‖(T|_M) ^ n‖ = ‖T|_M‖ ^ n`, then `‖T x‖ = ‖T.adjoint x‖` for all
`x`. -/
theorem norm_apply_eq_norm_adjoint_apply_of_isStarNormal_pow {T : H →L[ℂ] H} {n : ℕ}
    (hn : 1 ≤ n) [IsStarNormal (T ^ n)]
    (h_red : ∀ (M : Submodule ℂ H), IsClosed (M : Set H) →
      ∀ (hM : M.IsReducing (T : Module.End ℂ H)),
        ‖(T.restrict hM.mapsTo) ^ n‖ = ‖T.restrict hM.mapsTo‖ ^ n) :
    ∀ x : H, ‖T x‖ = ‖T.adjoint x‖ := fun x ↦ by
  have hdiff0 : |‖T x‖ ^ 2 - ‖T.adjoint x‖ ^ 2| ≤ 0 := by
    have hdiv : Tendsto (fun m : ℕ ↦ (‖T ^ n‖ + 1) / ((m : ℝ) + 1)) atTop (nhds 0) := by
      simpa only [mul_zero, div_eq_mul_inv, one_mul] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (‖T ^ n‖ + 1)
    have hrpow : Tendsto (fun m : ℕ ↦ ((‖T ^ n‖ + 1) / ((m : ℝ) + 1)) ^ (1 / (n : ℝ)))
        atTop (nhds 0) := by
      have hcont : Continuous fun t : ℝ ↦ t ^ (1 / (n : ℝ)) :=
        Real.continuous_rpow_const (by positivity)
      have hz0 : (0 : ℝ) ^ (1 / (n : ℝ)) = 0 := Real.zero_rpow (by positivity : (1 / (n : ℝ)) ≠ 0)
      simpa only [Function.comp_def, hz0] using (hcont.tendsto 0).comp hdiv
    have hlim : Tendsto (fun m : ℕ ↦
        2 * (‖T ^ n‖ + 1) ^ (1 / (n : ℝ)) *
          ((‖T ^ n‖ + 1) / ((m : ℝ) + 1)) ^ (1 / (n : ℝ)) * ‖x‖ ^ 2) atTop (nhds 0) := by
      simpa using (hrpow.const_mul (2 * (‖T ^ n‖ + 1) ^ (1 / (n : ℝ)))).mul_const (‖x‖ ^ 2)
    exact ge_of_tendsto' hlim (annulus_diff_bound hn h_red x)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp (abs_nonpos_iff.mp hdiff0))

/-- If `T ^ n` is normal (`n ≥ 1`) and every closed reducing restriction `T|_M` satisfies
`‖(T|_M) ^ n‖ = ‖T|_M‖ ^ n`, then `T` is normal. -/
theorem isStarNormal_of_isStarNormal_pow_of_reducing_norm_pow {T : H →L[ℂ] H} {n : ℕ}
    (hn : 1 ≤ n) [IsStarNormal (T ^ n)]
    (h_red : ∀ (M : Submodule ℂ H), IsClosed (M : Set H) →
      ∀ (hM : M.IsReducing (T : Module.End ℂ H)),
        ‖(T.restrict hM.mapsTo) ^ n‖ = ‖T.restrict hM.mapsTo‖ ^ n) :
    IsStarNormal T :=
  isStarNormal_iff_norm_eq_adjoint.mpr
    (norm_apply_eq_norm_adjoint_apply_of_isStarNormal_pow hn h_red)

/-- Every completely normaloid `n`-th root (`n ≥ 1`) of a normal operator is normal. -/
theorem IsCompletelyNormaloid.isStarNormal_of_isStarNormal_pow {T : H →L[ℂ] H}
    (hT : T.IsCompletelyNormaloid) {n : ℕ} (hn : 1 ≤ n) [IsStarNormal (T ^ n)] :
    IsStarNormal T :=
  isStarNormal_of_isStarNormal_pow_of_reducing_norm_pow hn fun M hM_cl hM ↦ hT M hM_cl hM n hn

end SpectralAnnulusRoot

/-! ### Section 5: Direct-Integral Normaloid Bridge -/

section DirectIntegralBridge

variable {Λ H : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If a decomposable operator on a `σ`-finite constant-fiber direct integral is completely
normaloid, then its fibers are normaloid almost everywhere. -/
theorem IsCompletelyNormaloid.ae_isNormaloid [SigmaFinite μ] {T : Λ → (H →L[ℂ] H)}
    {hT : MemLp T ⊤ μ} (hCN : (decomposableOp μ T hT).IsCompletelyNormaloid) :
    ∀ᵐ ω ∂μ, (T ω).IsNormaloid :=
  (ae_numericalRadius_eq_norm_of_decomposableRestrict T hT fun _ hE ↦
    (isNormaloid_iff_numericalRadius_eq_norm _).mp <|
      hCN (decomposableSubspace μ hE) (isClosed_decomposableSubspace hE)
        (isReducing_decomposableSubspace hE T hT)).mono fun _ hω ↦
    (isNormaloid_iff_numericalRadius_eq_norm _).mpr hω

/-- Any normaloid operator `A` satisfying `A ^ n = c • 1` (`n ≥ 1`) is a scalar multiple of a
unitary operator. -/
theorem IsNormaloid.isScalarMultipleOfUnitary_of_pow_eq_smul_one {A : H →L[ℂ] H}
    (hA : A.IsNormaloid) {n : ℕ} (hn : 1 ≤ n) {c : ℂ} (hpow : A ^ n = c • (1 : H →L[ℂ] H)) :
    A.IsScalarMultipleOfUnitary := by
  by_cases hsub : Subsingleton H
  · exact ⟨0, 1, Subsingleton.elim _ _⟩
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    by_cases hc : c = 0
    · rw [hc, zero_smul] at hpow
      exact ⟨0, 1, by simp [eq_zero_of_isNormaloid_of_pow_eq_zero hA hn hpow]⟩
    · set r : ℂ := Complex.principalNthRoot n c
      have hr_pow : r ^ n = c := Complex.principalNthRoot_pow hn c
      have hr_norm_pos : 0 < ‖r‖ := by
        rw [Complex.norm_principalNthRoot]; exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hc) _
      have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp hr_norm_pos.ne'
      set U : H →L[ℂ] H := r⁻¹ • A
      have hU_pow : U ^ n = 1 := by
        rw [smul_pow, inv_pow, hr_pow, hpow, smul_smul, inv_mul_cancel₀ hc, one_smul]
      have hA_norm_pow : ‖A‖ ^ n = ‖r‖ ^ n := by
        rw [← hA n hn, hpow, norm_smul, norm_one, mul_one, ← norm_pow, hr_pow]
      have hA_norm : ‖A‖ = ‖r‖ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (ne_of_lt (pow_lt_pow_left₀ hlt (norm_nonneg A) (by omega))) hA_norm_pow
        · exact (ne_of_gt (pow_lt_pow_left₀ hgt hr_norm_pos.le (by omega))) hA_norm_pow
      have hU_norm : ‖U‖ = 1 := by
        rw [norm_smul, norm_inv, hA_norm, inv_mul_cancel₀ hr_norm_pos.ne']
      set B : H →L[ℂ] H := U ^ (n - 1)
      have hB_norm : ‖B‖ ≤ 1 := by
        rcases eq_or_lt_of_le hn with rfl | hgt
        · simp [B]
        · exact (norm_pow_le' U (by omega)).trans (by rw [hU_norm, one_pow])
      have hU_unit : U ∈ unitary (H →L[ℂ] H) := mem_unitary_of_norm_le_one
        (by rw [← pow_succ', Nat.sub_add_cancel hn, hU_pow])
        (by rw [← pow_succ, Nat.sub_add_cancel hn, hU_pow]) hU_norm.le hB_norm
      exact ⟨r, ⟨U, hU_unit⟩, by simp [U, smul_smul, mul_inv_cancel₀ hr_ne]⟩

/-- Any normaloid operator `A` satisfying `A ^ n = c • 1` (`n ≥ 1`) is normal. -/
theorem IsNormaloid.isStarNormal_of_pow_eq_smul_one {A : H →L[ℂ] H} (hA : A.IsNormaloid)
    {n : ℕ} (hn : 1 ≤ n) {c : ℂ} (hpow : A ^ n = c • (1 : H →L[ℂ] H)) : IsStarNormal A :=
  (hA.isScalarMultipleOfUnitary_of_pow_eq_smul_one hn hpow).isStarNormal

/-- If a completely normaloid decomposable operator on a `σ`-finite direct integral has a
diagonalisable `n`-th power (`n ≥ 1`), then it is normal. -/
theorem IsCompletelyNormaloid.isStarNormal_of_pow_eq_diagonalisableOp [SigmaFinite μ]
    {T : Λ → (H →L[ℂ] H)} {hT : MemLp T ⊤ μ} {φ : Λ → ℂ} {hφ : MemLp φ ⊤ μ}
    (hCN : (decomposableOp μ T hT).IsCompletelyNormaloid) {n : ℕ} (hn : 1 ≤ n)
    (hpow : (decomposableOp μ T hT) ^ n = diagonalisableOp μ φ hφ) :
    IsStarNormal (decomposableOp μ T hT) := by
  rw [isStarNormal_decomposableOp_iff hT]
  filter_upwards [hCN.ae_isNormaloid,
    ae_pow_eq_smul_one_of_pow_eq_diagonalisableOp hT hφ hpow] with ω hN hω
  exact hN.isStarNormal_of_pow_eq_smul_one hn hω

end DirectIntegralBridge

/-! ### Section 6: Separable Cyclic `*`-Reducing Subspace -/

section CyclicStarSubspace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Evaluates a word over `{T, T.adjoint}` indexed by `List Bool`, where `false` stands for `T` and
`true` stands for `T.adjoint`. -/
noncomputable def starWordEval (T : H →L[𝕜] H) : List Bool → H →L[𝕜] H
  | [] => 1
  | false :: w => T * starWordEval T w
  | true :: w => T.adjoint * starWordEval T w

@[simp] theorem starWordEval_nil (T : H →L[𝕜] H) : starWordEval T [] = 1 := rfl

@[simp] theorem starWordEval_cons_false (T : H →L[𝕜] H) (w : List Bool) :
    starWordEval T (false :: w) = T * starWordEval T w := rfl

@[simp] theorem starWordEval_cons_true (T : H →L[𝕜] H) (w : List Bool) :
    starWordEval T (true :: w) = T.adjoint * starWordEval T w := rfl

/-- The closed linear span of the `*`-orbit `{starWordEval T w x | w : List Bool}` of a vector
`x` under a bounded Hilbert-space operator `T`. -/
noncomputable def cyclicStarSubspace (T : H →L[𝕜] H) (x : H) : Submodule 𝕜 H :=
  (Submodule.span 𝕜 (Set.range fun w : List Bool ↦ starWordEval T w x)).topologicalClosure

theorem cyclicStarSubspace_def (T : H →L[𝕜] H) (x : H) :
    cyclicStarSubspace T x =
      (Submodule.span 𝕜 (Set.range fun w : List Bool ↦ starWordEval T w x)).topologicalClosure :=
  rfl

/-- Every vector `x` belongs to its cyclic `*`-subspace `cyclicStarSubspace T x`. -/
theorem self_mem_cyclicStarSubspace (T : H →L[𝕜] H) (x : H) : x ∈ cyclicStarSubspace T x :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨[], by simp⟩)

/-- The cyclic `*`-subspace `cyclicStarSubspace T x` is closed. -/
theorem isClosed_cyclicStarSubspace (T : H →L[𝕜] H) (x : H) :
    IsClosed (cyclicStarSubspace T x : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- The cyclic `*`-subspace `cyclicStarSubspace T x` is complete. -/
instance instCompleteSpaceCyclicStarSubspace (T : H →L[𝕜] H) (x : H) :
    CompleteSpace (cyclicStarSubspace T x) :=
  (isClosed_cyclicStarSubspace T x).completeSpace_coe

/-- The cyclic `*`-subspace `cyclicStarSubspace T x` is separable. -/
instance instSeparableSpaceCyclicStarSubspace (T : H →L[𝕜] H) (x : H) :
    TopologicalSpace.SeparableSpace (cyclicStarSubspace T x) :=
  (((Set.countable_range fun w : List Bool ↦
    starWordEval T w x).isSeparable.span).closure).separableSpace

/-- The cyclic `*`-subspace `cyclicStarSubspace T x` reduces `T`. -/
theorem isReducing_cyclicStarSubspace (T : H →L[𝕜] H) (x : H) :
    (cyclicStarSubspace T x).IsReducing (T : Module.End 𝕜 H) := by
  rw [isReducing_iff_mem_invtSubmodule_adjoint]
  have hinv : ∀ (S : H →L[𝕜] H),
      (∀ w : List Bool, S (starWordEval T w x) ∈
        Set.range fun u : List Bool ↦ starWordEval T u x) →
      cyclicStarSubspace T x ∈ Module.End.invtSubmodule (S : Module.End 𝕜 H) := fun S hS ↦
    Submodule.topologicalClosure_minimal (s := Submodule.span 𝕜 _)
      (t := (cyclicStarSubspace T x).comap (S : Module.End 𝕜 H))
      (Submodule.span_le.mpr fun _ ⟨w, hw⟩ ↦ hw ▸ Submodule.le_topologicalClosure _
        (Submodule.subset_span (hS w)))
      ((isClosed_cyclicStarSubspace T x).preimage S.continuous)
  exact ⟨hinv T fun w ↦ ⟨false :: w, rfl⟩, hinv T.adjoint fun w ↦ ⟨true :: w, rfl⟩⟩

/-- A bounded Hilbert-space operator `T` is normal iff its restriction to every separable cyclic
`*`-reducing subspace `cyclicStarSubspace T x` is normal. -/
theorem isStarNormal_iff_forall_restrict_cyclicStarSubspace (T : H →L[𝕜] H) :
    IsStarNormal T ↔
      ∀ x : H, IsStarNormal (T.restrict (isReducing_cyclicStarSubspace T x).mapsTo) := by
  refine ⟨fun hN x ↦ hN.restrict (isReducing_cyclicStarSubspace T x).mapsTo
    (fun _ hy ↦ (isReducing_iff_mem_invtSubmodule_adjoint.mp
      (isReducing_cyclicStarSubspace T x)).2 hy), fun h ↦ ?_⟩
  rw [isStarNormal_iff_norm_eq_adjoint]; intro x
  have hred := isReducing_cyclicStarSubspace T x
  have hM' : ∀ y ∈ cyclicStarSubspace T x, T.adjoint y ∈ cyclicStarSubspace T x :=
    fun _ hy ↦ (isReducing_iff_mem_invtSubmodule_adjoint.mp hred).2 hy
  have hx := isStarNormal_iff_norm_eq_adjoint.mp (h x) ⟨x, self_mem_cyclicStarSubspace T x⟩
  rwa [adjoint_restrict hred.mapsTo hM'] at hx

end CyclicStarSubspace

end ContinuousLinearMap
