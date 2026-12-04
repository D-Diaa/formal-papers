module

public import PaperLib.Analysis.InnerProductSpace.CowenDouglas
public import PaperLib.Analysis.NormaloidOperator.Basic
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.NormaloidOperator.SpectralReduction
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Star Commutants, Schur's Lemma, and Cowen--Douglas Decompositions

Hilbert-space operator theory for irreducible operators, Schur's lemma, Fang--Jiang--Wu unitary
equivalence of minimal reducing projections, finite-dimensional `*`-commutant decompositions into
irreducible summands, and the Chen--Douglas--Guo `n ^ 2` commutant dimension bound for operators
in the Cowen--Douglas class `B_n(Ω)`.

## Main declarations

* `ContinuousLinearMap.isIrreducibleOperator_iff_closed_reducing`,
  `ContinuousLinearMap.isIrreducibleOperator_adjoint_iff`,
  `ContinuousLinearMap.isIrreducibleOperator_iff_commute_eq_smul_one`: characterizations of
  `ContinuousLinearMap.IsIrreducibleOperator` on complete complex Hilbert spaces, including
  Schur's lemma deduced from spectral reduction of commuting normal operators.
* `ContinuousLinearMap.exists_linearIsometryEquiv_intertwine_of_isIrreducibleOperator`:
  Fang--Jiang--Wu unitary equivalence of irreducible restrictions whose orthogonal projections have
  nonzero product.
* `ContinuousLinearMap.starCommutant`, `ContinuousLinearMap.starCommutant_def`,
  `ContinuousLinearMap.mem_starCommutant_iff`,
  `ContinuousLinearMap.exists_orthogonal_reducing_isIrreducibleOperator_of_finiteDimensional`:
  the unital `ℂ`-`StarSubalgebra` `{S | Commute S T ∧ Commute S (T†)}` and finite orthogonal
  decomposition into nontrivial irreducible reducing summands whenever it is finite-dimensional.
* `ContinuousLinearMap.finrank_starCommutant_le_sq_of_isCowenDouglas`,
  `ContinuousLinearMap.exists_orthogonal_reducing_isIrreducibleOperator_of_isCowenDouglas`:
  the Chen--Douglas--Guo dimension bound `Module.finrank ℂ T.starCommutant ≤ n ^ 2` and resulting
  finite irreducible decomposition for `T ∈ B_n(Ω)` on a connected open set `Ω ⊆ ℂ`.
* `ContinuousLinearMap.isIrreducibleOperator_backwardShift`,
  `ContinuousLinearMap.isIrreducibleOperator_forwardShift`,
  `ContinuousLinearMap.isIrreducibleOperator_id_complex`,
  `ContinuousLinearMap.not_isIrreducibleOperator_zero_finTwo`: concrete witnesses on
  `lp (fun _ : ℕ ↦ ℂ) 2`, `ℂ`, and `EuclideanSpace ℂ (Fin 2)` under standard Lean axioms.
-/

public section
noncomputable section
open scoped InnerProduct InnerProductSpace Topology

namespace ContinuousLinearMap

open PaperLib.ContinuousLinearMap

/-! ### Section 1: Irreducible Operators, Schur's Lemma, and Intertwining Equivalence -/

section IrreducibleAndSchur
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma commute_adjoint_of_commute {X A : H →L[ℂ] H} (h : Commute X A) :
    Commute (X†) (A†) := by
  have h1 := congrArg ContinuousLinearMap.adjoint h.eq
  simp only [mul_def, adjoint_comp] at h1
  exact h1.symm

private lemma norm_eq_of_adjoint_apply_self {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F) (x : E) (hx : (A†) (A x) = x) : ‖A x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← RCLike.ofReal_inj (K := ℂ),
    RCLike.ofReal_pow, RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
    ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← adjoint_inner_left, hx]

/-- On a complete complex Hilbert space, `T` is irreducible if and only if every closed subspace
invariant under both `T` and `T†` is `⊥` or `⊤`. -/
theorem isIrreducibleOperator_iff_closed_reducing {T : H →L[ℂ] H} :
    T.IsIrreducibleOperator ↔
      ∀ K : Submodule ℂ H, IsClosed (K : Set H) →
        (∀ x ∈ K, T x ∈ K) → (∀ x ∈ K, (T†) x ∈ K) → K = ⊥ ∨ K = ⊤ := by
  rw [isIrreducibleOperator_iff, isReducibleOperator_iff]
  refine ⟨fun hT K hK_cl hKT hKT' ↦ ?_, fun h ⟨K, hK_cl, hK_nt, hK_red⟩ ↦ ?_⟩
  · by_contra hne
    push Not at hne
    have : CompleteSpace ↥K := hK_cl.completeSpace_coe
    exact hT ⟨K, hK_cl, ⟨hne.1.symm, hne.2⟩,
      isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hKT, hKT'⟩⟩
  · have : CompleteSpace ↥K := hK_cl.completeSpace_coe
    have ⟨hKT, hKT'⟩ := isReducing_iff_mem_invtSubmodule_adjoint.mp hK_red
    rcases h K hK_cl hKT hKT' with rfl | rfl
    · exact hK_nt.ne_bot rfl
    · exact hK_nt.ne_top rfl

/-- A bounded operator `T` on a complete complex Hilbert space is irreducible if and only if `T†`
is irreducible. -/
theorem isIrreducibleOperator_adjoint_iff {T : H →L[ℂ] H} :
    (T†).IsIrreducibleOperator ↔ T.IsIrreducibleOperator := by
  rw [isIrreducibleOperator_iff_closed_reducing, isIrreducibleOperator_iff_closed_reducing,
    adjoint_adjoint]
  exact ⟨fun h K hK h1 h2 ↦ h K hK h2 h1, fun h K hK h1 h2 ↦ h K hK h2 h1⟩

/-- **Schur's lemma** for bounded operators on a nontrivial complete complex Hilbert space: `T` is
irreducible if and only if every bounded operator commuting with both `T` and `T†` is a scalar
multiple of the identity. -/
theorem isIrreducibleOperator_iff_commute_eq_smul_one [Nontrivial H] {T : H →L[ℂ] H} :
    T.IsIrreducibleOperator ↔
      ∀ S : H →L[ℂ] H, Commute S T → Commute S (T†) → ∃ c : ℂ, S = c • (1 : H →L[ℂ] H) := by
  refine ⟨fun hT S hST hSTadj ↦ ?_, fun hcomm ↦ ?_⟩
  · have hSadjT : Commute (S†) T := by
      simpa only [adjoint_adjoint] using commute_adjoint_of_commute hSTadj
    let A : H →L[ℂ] H := ((2 : ℂ)⁻¹) • (S + S†)
    let B : H →L[ℂ] H := ((-(2 : ℂ)⁻¹) * Complex.I) • (S - S†)
    have hAsa : IsSelfAdjoint A := by
      rw [isSelfAdjoint_iff', map_smulₛₗ, map_add, adjoint_adjoint, map_inv₀, Complex.conj_ofNat,
        add_comm]
    have hBsa : IsSelfAdjoint B := by
      rw [isSelfAdjoint_iff', map_smulₛₗ, map_sub, adjoint_adjoint]
      have hcoeff :
          starRingEnd ℂ ((-(2 : ℂ)⁻¹) * Complex.I) = -((-(2 : ℂ)⁻¹) * Complex.I) := by
        rw [map_mul, map_neg, map_inv₀, Complex.conj_ofNat, Complex.conj_I]
        ring
      rw [hcoeff, neg_smul, ← smul_neg, neg_sub]
    have : IsStarNormal A := hAsa.isStarNormal
    have : IsStarNormal B := hBsa.isStarNormal
    have hTA : Commute T A := ((hST.add_left hSadjT).smul_left _).symm
    have hTB : Commute T B := ((hST.sub_left hSadjT).smul_left _).symm
    have hA_sc : A.IsScalarOperator := by
      by_contra hA_nsc
      exact hT (isReducibleOperator_of_commute_isStarNormal_not_isScalarOperator hA_nsc hTA)
    have hB_sc : B.IsScalarOperator := by
      by_contra hB_nsc
      exact hT (isReducibleOperator_of_commute_isStarNormal_not_isScalarOperator hB_nsc hTB)
    obtain ⟨a, ha⟩ := hA_sc
    obtain ⟨b, hb⟩ := hB_sc
    refine ⟨a + Complex.I * b, ?_⟩
    rw [add_smul, mul_smul, ← ha, ← hb]
    ext x
    simp only [A, B, add_apply, sub_apply, smul_apply]
    have hcoeff1 : (2 : ℂ)⁻¹ + Complex.I * (-(2 : ℂ)⁻¹ * Complex.I) = 1 := by
      calc (2 : ℂ)⁻¹ + Complex.I * (-(2 : ℂ)⁻¹ * Complex.I)
          = (2 : ℂ)⁻¹ * (1 - Complex.I * Complex.I) := by ring
        _ = 1 := by rw [Complex.I_mul_I]; norm_num
    have hcoeff2 : (2 : ℂ)⁻¹ - Complex.I * (-(2 : ℂ)⁻¹ * Complex.I) = 0 := by
      calc (2 : ℂ)⁻¹ - Complex.I * (-(2 : ℂ)⁻¹ * Complex.I)
          = (2 : ℂ)⁻¹ * (1 + Complex.I * Complex.I) := by ring
        _ = 0 := by rw [Complex.I_mul_I]; norm_num
    calc S x = (1 : ℂ) • S x + (0 : ℂ) • (S†) x := by simp
      _ = ((2 : ℂ)⁻¹ + Complex.I * (-(2 : ℂ)⁻¹ * Complex.I)) • S x +
            ((2 : ℂ)⁻¹ - Complex.I * (-(2 : ℂ)⁻¹ * Complex.I)) • (S†) x := by rw [hcoeff1, hcoeff2]
      _ = (2 : ℂ)⁻¹ • (S x + (S†) x) +
            Complex.I • ((-(2 : ℂ)⁻¹ * Complex.I) • (S x - (S†) x)) := by
          simp only [add_smul, sub_smul, smul_add, smul_sub, smul_smul]; abel
  · rw [isIrreducibleOperator_iff_closed_reducing]
    intro K hK_cl hKT hKT'
    have : CompleteSpace ↥K := hK_cl.completeSpace_coe
    have hred : K.IsReducing (T : Module.End ℂ H) :=
      isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hKT, hKT'⟩
    obtain ⟨c, hc⟩ := hcomm K.starProjection
      (Submodule.isReducing_coe_iff_commute_starProjection.mp hred)
      (Submodule.isReducing_coe_iff_commute_starProjection.mp (isReducing_adjoint_iff.mpr hred))
    have hidem : (c * c) • (1 : H →L[ℂ] H) = c • (1 : H →L[ℂ] H) := by
      have h := K.isIdempotentElem_starProjection.eq
      rw [hc, mul_def] at h
      ext x
      simpa [smul_smul] using DFunLike.congr_fun h x
    have hc_eq : c * c = c := by
      obtain ⟨v, hv⟩ := exists_ne (0 : H)
      have h := DFunLike.congr_fun hidem v
      simp only [smul_apply, one_apply_eq_self] at h
      exact smul_left_injective ℂ hv h
    rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hc_eq) with rfl | h1
    · left
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      have h := DFunLike.congr_fun hc x
      rwa [Submodule.starProjection_eq_self_iff.mpr hx, zero_smul, zero_apply] at h
    · right
      rw [eq_top_iff]
      intro x _
      have h := DFunLike.congr_fun hc x
      rw [sub_eq_zero.mp h1, one_smul, one_apply_eq_self] at h
      rw [← h]
      exact K.starProjection_apply_mem x

/-- **Fang--Jiang--Wu equivalence of minimal reducing projections**: if `M` and `N` are closed
reducing subspaces of `T : H →L[ℂ] H` on which `T` restricts to irreducible operators and
`M.starProjection ∘L N.starProjection ≠ 0`, then `T.restrict hNT` and `T.restrict hMT` are
unitarily equivalent. -/
theorem exists_linearIsometryEquiv_intertwine_of_isIrreducibleOperator {T : H →L[ℂ] H}
    {M N : Submodule ℂ H}
    (hM_cl : IsClosed (M : Set H)) (hN_cl : IsClosed (N : Set H))
    (hMT : ∀ x ∈ M, T x ∈ M) (hMT' : ∀ x ∈ M, (T†) x ∈ M)
    (hNT : ∀ x ∈ N, T x ∈ N) (hNT' : ∀ x ∈ N, (T†) x ∈ N)
    [CompleteSpace ↥M] [CompleteSpace ↥N]
    (hM_irr : (T.restrict hMT).IsIrreducibleOperator)
    (hN_irr : (T.restrict hNT).IsIrreducibleOperator)
    (hne : M.starProjection ∘L N.starProjection ≠ 0) :
    ∃ U : ↥N ≃ₗᵢ[ℂ] ↥M,
      U.toLinearIsometry.toContinuousLinearMap ∘L T.restrict hNT =
        T.restrict hMT ∘L U.toLinearIsometry.toContinuousLinearMap := by
  have : CompleteSpace ↥M := hM_cl.completeSpace_coe
  have : CompleteSpace ↥N := hN_cl.completeSpace_coe
  have : Nontrivial ↥N := Submodule.nontrivial_iff_ne_bot.mpr fun hbot ↦ hne <| by
    ext x
    have h0 : N.starProjection x ∈ (⊥ : Submodule ℂ H) := hbot ▸ N.starProjection_apply_mem x
    rw [Submodule.mem_bot] at h0
    simp [h0]
  have hM_red : M.IsReducing (T : Module.End ℂ H) :=
    isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hMT, hMT'⟩
  have hM_commT : Commute M.starProjection T :=
    Submodule.isReducing_coe_iff_commute_starProjection.mp hM_red
  have hM_commTadj : Commute M.starProjection (T†) :=
    Submodule.isReducing_coe_iff_commute_starProjection.mp (isReducing_adjoint_iff.mpr hM_red)
  let X : ↥N →L[ℂ] ↥M := M.orthogonalProjectionOnto ∘L N.subtypeL
  have hX_ne : X ≠ 0 := fun h0 ↦ hne <| by
    ext x
    have h0x := congrArg Subtype.val (DFunLike.congr_fun h0 (N.orthogonalProjectionOnto x))
    rw [comp_apply, Submodule.starProjection_apply, zero_apply]
    exact h0x
  have hXT : X ∘L T.restrict hNT = T.restrict hMT ∘L X := by
    ext y
    change ((M.orthogonalProjectionOnto (T (y : H)) : M) : H) =
      T ((M.orthogonalProjectionOnto (y : H) : M) : H)
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    exact DFunLike.congr_fun hM_commT.eq (y : H)
  have hXTadj : X ∘L (T.restrict hNT)† = (T.restrict hMT)† ∘L X := by
    rw [adjoint_restrict hNT hNT', adjoint_restrict hMT hMT']
    ext y
    change ((M.orthogonalProjectionOnto ((T†) (y : H)) : M) : H) =
      (T†) ((M.orthogonalProjectionOnto (y : H) : M) : H)
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    exact DFunLike.congr_fun hM_commTadj.eq (y : H)
  have hXadjT : T.restrict hNT ∘L (X†) = (X†) ∘L T.restrict hMT := by
    simpa only [adjoint_comp, adjoint_adjoint] using congrArg ContinuousLinearMap.adjoint hXTadj
  have hXadjTadj : (T.restrict hNT)† ∘L (X†) = (X†) ∘L (T.restrict hMT)† := by
    simpa only [adjoint_comp, adjoint_adjoint] using congrArg ContinuousLinearMap.adjoint hXT
  obtain ⟨c, hc⟩ := (isIrreducibleOperator_iff_commute_eq_smul_one.mp hN_irr) ((X†) ∘L X)
    (by rw [commute_iff_eq, mul_def, mul_def, comp_assoc, hXT, ← comp_assoc, ← hXadjT, comp_assoc])
    (by rw [commute_iff_eq, mul_def, mul_def, comp_assoc, hXTadj, ← comp_assoc, ← hXadjTadj,
      comp_assoc])
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : ↥N)
  let u : ↥N := (‖y₀‖⁻¹ : ℂ) • y₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg y₀),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀)]
  have hc_val : c = (‖X u‖ : ℂ) ^ 2 := by
    have h2 := congrArg (inner ℂ u) (DFunLike.congr_fun hc u)
    rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), smul_apply,
      one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hu_norm] at h2
    simp at h2
    exact h2.symm
  set r : ℝ := ‖X u‖
  have hr_pos : 0 < r := norm_pos_iff.mpr fun hXu0 ↦ hX_ne <| by
    have hc0 : c = 0 := by
      rw [hc_val]
      dsimp only [r]
      rw [hXu0, norm_zero, Complex.ofReal_zero, zero_pow two_ne_zero]
    ext z
    have hz := congrArg (inner ℂ z) (DFunLike.congr_fun hc z)
    rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      hc0, zero_smul, zero_apply, inner_zero_right] at hz
    rw [(norm_eq_zero (a := X z)).mp (Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp hz)),
      zero_apply, ZeroMemClass.coe_zero]
  let W₀ : ↥N →L[ℂ] ↥M := (r⁻¹ : ℂ) • X
  have hW₀_isom : (W₀†) ∘L W₀ = 1 := by
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    rw [map_smulₛₗ, smul_comp, comp_smul, smul_smul, hc, hc_val, smul_smul]
    have hcoeff : starRingEnd ℂ (r⁻¹ : ℂ) * (r⁻¹ : ℂ) * ((r : ℂ) ^ 2) = 1 := by
      rw [map_inv₀, Complex.conj_ofReal]
      field_simp [hr_ne]
    rw [hcoeff, one_smul]
  have hW₀T : W₀ ∘L T.restrict hNT = T.restrict hMT ∘L W₀ := by rw [smul_comp, comp_smul, hXT]
  have hW₀Tadj : W₀ ∘L (T.restrict hNT)† = (T.restrict hMT)† ∘L W₀ := by
    rw [smul_comp, comp_smul, hXTadj]
  have hW₀_norm : ∀ z : ↥N, ‖W₀ z‖ = ‖z‖ := fun z ↦
    norm_eq_of_adjoint_apply_self W₀ z
      (by simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hW₀_isom z)
  let W₀_li : ↥N →ₗᵢ[ℂ] ↥M := ⟨W₀.toLinearMap, hW₀_norm⟩
  let R : Submodule ℂ ↥M := LinearMap.range (W₀ : ↥N →ₗ[ℂ] ↥M)
  have hR_closed : IsClosed (R : Set ↥M) := W₀_li.isometry.isClosedEmbedding.isClosed_range
  have hR_irr := (isIrreducibleOperator_iff_closed_reducing.mp hM_irr) R hR_closed
    (by
      rintro _ ⟨z, rfl⟩
      exact ⟨T.restrict hNT z, by simpa only [coe_coe, comp_apply] using DFunLike.congr_fun hW₀T z⟩)
    (by
      rintro _ ⟨z, rfl⟩
      exact ⟨((T.restrict hNT)†) z, by
        simpa only [coe_coe, comp_apply] using DFunLike.congr_fun hW₀Tadj z⟩)
  have hR_top : R = ⊤ := hR_irr.resolve_left fun hbot ↦ by
    have hW₀u_mem : W₀ u ∈ R := ⟨u, rfl⟩
    rw [hbot, Submodule.mem_bot] at hW₀u_mem
    have hnorm1 : ‖W₀ u‖ = 1 := by
      have h1 := norm_eq_of_adjoint_apply_self W₀ u
        (by simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hW₀_isom u)
      rwa [hu_norm] at h1
    rw [hW₀u_mem, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  refine ⟨LinearIsometryEquiv.ofSurjective W₀_li (LinearMap.range_eq_top.mp hR_top), ?_⟩
  ext z
  change ((W₀ (T.restrict hNT z) : ↥M) : H) = ((T.restrict hMT (W₀ z) : ↥M) : H)
  exact congrArg Subtype.val (DFunLike.congr_fun hW₀T z)

end IrreducibleAndSchur

/-! ### Section 2: Star Commutant and Chen--Douglas--Guo Commutant Theory -/

section StarCommutantAndCowenDouglas
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `*`-commutant `{S : H →L[ℂ] H | Commute S T ∧ Commute S (T†)}` of a bounded operator
`T : H →L[ℂ] H` as a unital `ℂ`-`StarSubalgebra`. -/
def starCommutant (T : H →L[ℂ] H) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {S : H →L[ℂ] H | Commute S T ∧ Commute S (T†)}
  mul_mem' hX hY := ⟨hX.1.mul_left hY.1, hX.2.mul_left hY.2⟩
  one_mem' := ⟨Commute.one_left T, Commute.one_left (T†)⟩
  add_mem' hX hY := ⟨hX.1.add_left hY.1, hX.2.add_left hY.2⟩
  zero_mem' := ⟨Commute.zero_left T, Commute.zero_left (T†)⟩
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨(Commute.one_left T).smul_left c, (Commute.one_left (T†)).smul_left c⟩
  star_mem' {X} hX := by
    rw [star_eq_adjoint]
    exact ⟨by simpa only [adjoint_adjoint] using commute_adjoint_of_commute hX.2,
      commute_adjoint_of_commute hX.1⟩

/-- Unfolds the carrier of `ContinuousLinearMap.starCommutant`. -/
theorem starCommutant_def (T : H →L[ℂ] H) :
    (T.starCommutant : Set (H →L[ℂ] H)) = {S : H →L[ℂ] H | Commute S T ∧ Commute S (T†)} := by
  rfl

/-- Membership characterization for `ContinuousLinearMap.starCommutant`. -/
@[simp, grind =]
theorem mem_starCommutant_iff {T S : H →L[ℂ] H} :
    S ∈ T.starCommutant ↔ Commute S T ∧ Commute S (T†) := by
  rfl

private lemma commute_conj_linearIsometryEquiv {A B : Type*} [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (V : A ≃ₗᵢ[ℂ] B) (P Q : A →L[ℂ] A) (hPQ : Commute P Q) :
    Commute ((V : A →L[ℂ] B) ∘L P ∘L (V.symm : B →L[ℂ] A))
      ((V : A →L[ℂ] B) ∘L Q ∘L (V.symm : B →L[ℂ] A)) := by
  ext y
  have hc := DFunLike.congr_fun hPQ.eq (V.symm y)
  simp only [mul_apply_eq_comp, comp_apply]
  change V (P (V.symm (V (Q (V.symm y))))) = V (Q (V.symm (V (P (V.symm y)))))
  rw [V.symm_apply_apply, V.symm_apply_apply]
  exact congrArg V hc

private def starCommutantConjEquiv {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : E ≃ₗᵢ[ℂ] F) {T₁ : E →L[ℂ] E} {T₂ : F →L[ℂ] F}
    (hconj : (U : E →L[ℂ] F) ∘L T₁ ∘L (U.symm : F →L[ℂ] E) = T₂) :
    T₁.starCommutant ≃ₗ[ℂ] T₂.starCommutant := by
  have hadj_U : ((U : E →L[ℂ] F)†) = (U.symm : F →L[ℂ] E) := by
    ext y
    refine ext_inner_left ℂ fun x ↦ ?_
    rw [adjoint_inner_right]
    change ⟪U x, y⟫_ℂ = ⟪x, U.symm y⟫_ℂ
    rw [← U.inner_map_map x (U.symm y), U.apply_symm_apply]
  have hadj_Usymm : ((U.symm : F →L[ℂ] E)†) = (U : E →L[ℂ] F) := by rw [← hadj_U, adjoint_adjoint]
  have hconj' : (U.symm : F →L[ℂ] E) ∘L T₂ ∘L (U : E →L[ℂ] F) = T₁ := by
    ext x
    have h := congrArg U.symm (DFunLike.congr_fun hconj (U x))
    change U.symm (U (T₁ (U.symm (U x)))) = U.symm (T₂ (U x)) at h
    rw [U.symm_apply_apply, U.symm_apply_apply] at h
    exact h.symm
  have hT₂adj : T₂† = (U : E →L[ℂ] F) ∘L (T₁†) ∘L (U.symm : F →L[ℂ] E) := by
    rw [← hconj, adjoint_comp, adjoint_comp, hadj_U, hadj_Usymm, ← comp_assoc]
  have hT₁adj : T₁† = (U.symm : F →L[ℂ] E) ∘L (T₂†) ∘L (U : E →L[ℂ] F) := by
    rw [← hconj', adjoint_comp, adjoint_comp, hadj_U, hadj_Usymm, ← comp_assoc]
  exact
    { toFun := fun X ↦ ⟨(U : E →L[ℂ] F) ∘L X.1 ∘L (U.symm : F →L[ℂ] E), by
        rw [mem_starCommutant_iff, hT₂adj, ← hconj]
        exact ⟨commute_conj_linearIsometryEquiv U X.1 T₁ X.2.1,
          commute_conj_linearIsometryEquiv U X.1 (T₁†) X.2.2⟩⟩
      invFun := fun Y ↦ ⟨(U.symm : F →L[ℂ] E) ∘L Y.1 ∘L (U : E →L[ℂ] F), by
        rw [mem_starCommutant_iff, hT₁adj, ← hconj']
        exact ⟨commute_conj_linearIsometryEquiv U.symm Y.1 T₂ Y.2.1,
          commute_conj_linearIsometryEquiv U.symm Y.1 (T₂†) Y.2.2⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by ext y; simp [comp_apply]
      map_smul' := fun _ _ ↦ Subtype.ext <| by ext y; simp [comp_apply]
      left_inv := fun _ ↦ Subtype.ext <| by ext x; simp [comp_apply]
      right_inv := fun _ ↦ Subtype.ext <| by ext y; simp [comp_apply] }

private def extendSubmoduleCLM (K : Submodule ℂ H) [CompleteSpace ↥K] :
    (↥K →L[ℂ] ↥K) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun Y := K.subtypeL ∘L Y ∘L K.orthogonalProjectionOnto
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

private lemma extendSubmoduleCLM_mem_starCommutant {T : H →L[ℂ] H}
    {K : Submodule ℂ H} [CompleteSpace ↥K]
    (hK : ∀ x ∈ K, T x ∈ K) (hK' : ∀ x ∈ K, (T†) x ∈ K)
    {Y : ↥K →L[ℂ] ↥K} (hY : Y ∈ (T.restrict hK).starCommutant) :
    extendSubmoduleCLM K Y ∈ T.starCommutant := by
  have hK_red : K.IsReducing (T : Module.End ℂ H) :=
    isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hK, hK'⟩
  have hK_commT : Commute K.starProjection T :=
    Submodule.isReducing_coe_iff_commute_starProjection.mp hK_red
  have hK_commTadj : Commute K.starProjection (T†) :=
    Submodule.isReducing_coe_iff_commute_starProjection.mp (isReducing_adjoint_iff.mpr hK_red)
  rw [mem_starCommutant_iff] at hY ⊢
  refine ⟨?_, ?_⟩
  · ext x
    have hproj : K.orthogonalProjectionOnto (T x) =
        T.restrict hK (K.orthogonalProjectionOnto x) := Subtype.ext <| by
      have hc := DFunLike.congr_fun hK_commT.eq x
      rw [mul_apply_eq_comp, mul_apply_eq_comp, Submodule.starProjection_apply,
        Submodule.starProjection_apply] at hc
      exact hc
    have hcomm := DFunLike.congr_fun hY.1.eq (K.orthogonalProjectionOnto x)
    simp only [mul_apply_eq_comp] at hcomm
    simp only [extendSubmoduleCLM, LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp,
      comp_apply, Submodule.subtypeL_apply, hproj, hcomm, coe_restrict_apply]
  · ext x
    have hproj : K.orthogonalProjectionOnto ((T†) x) =
        ((T†).restrict hK') (K.orthogonalProjectionOnto x) := Subtype.ext <| by
      have hc := DFunLike.congr_fun hK_commTadj.eq x
      rw [mul_apply_eq_comp, mul_apply_eq_comp, Submodule.starProjection_apply,
        Submodule.starProjection_apply] at hc
      exact hc
    have hcomm := DFunLike.congr_fun hY.2.eq (K.orthogonalProjectionOnto x)
    rw [adjoint_restrict hK hK'] at hcomm
    simp only [mul_apply_eq_comp] at hcomm
    simp only [extendSubmoduleCLM, LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp,
      comp_apply, Submodule.subtypeL_apply, hproj, hcomm, coe_restrict_apply]

private lemma finrank_starCommutant_split_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {S : E →L[ℂ] E} [FiniteDimensional ℂ S.starCommutant]
    {L : Submodule ℂ E} [CompleteSpace ↥L] [CompleteSpace ↥(Lᗮ : Submodule ℂ E)]
    (hL_ne_bot : L ≠ ⊥) (hL_ne_top : L ≠ ⊤)
    (hL : ∀ x ∈ L, S x ∈ L) (hL' : ∀ x ∈ L, (S†) x ∈ L) :
    let hL_orth : ∀ x ∈ (Lᗮ : Submodule ℂ E), S x ∈ (Lᗮ : Submodule ℂ E) :=
      (isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hL, hL'⟩).orthogonal_mem_invtSubmodule
    FiniteDimensional ℂ (S.restrict hL).starCommutant ∧
      FiniteDimensional ℂ (S.restrict hL_orth).starCommutant ∧
      Module.finrank ℂ (S.restrict hL).starCommutant < Module.finrank ℂ S.starCommutant ∧
      Module.finrank ℂ (S.restrict hL_orth).starCommutant < Module.finrank ℂ S.starCommutant := by
  intro hL_orth
  have hL_red : L.IsReducing (S : Module.End ℂ E) :=
    isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hL, hL'⟩
  have hL_orth' : ∀ x ∈ (Lᗮ : Submodule ℂ E), (S†) x ∈ (Lᗮ : Submodule ℂ E) :=
    (isReducing_adjoint_iff.mpr hL_red).orthogonal_mem_invtSubmodule
  let φ : (S.restrict hL).starCommutant × (S.restrict hL_orth).starCommutant →ₗ[ℂ]
      S.starCommutant :=
    { toFun := fun p ↦ ⟨extendSubmoduleCLM L p.1.1 + extendSubmoduleCLM (Lᗮ : Submodule ℂ E) p.2.1,
        add_mem (extendSubmoduleCLM_mem_starCommutant hL hL' p.1.2)
          (extendSubmoduleCLM_mem_starCommutant hL_orth hL_orth' p.2.2)⟩
      map_add' := fun a b ↦ Subtype.ext <| by
        change extendSubmoduleCLM L (a.1.1 + b.1.1) +
            extendSubmoduleCLM (Lᗮ : Submodule ℂ E) (a.2.1 + b.2.1) =
          (extendSubmoduleCLM L a.1.1 + extendSubmoduleCLM (Lᗮ : Submodule ℂ E) a.2.1) +
            (extendSubmoduleCLM L b.1.1 + extendSubmoduleCLM (Lᗮ : Submodule ℂ E) b.2.1)
        rw [map_add, map_add]
        abel
      map_smul' := fun c a ↦ Subtype.ext <| by
        change extendSubmoduleCLM L (c • a.1.1) +
            extendSubmoduleCLM (Lᗮ : Submodule ℂ E) (c • a.2.1) =
          c • (extendSubmoduleCLM L a.1.1 + extendSubmoduleCLM (Lᗮ : Submodule ℂ E) a.2.1)
        rw [map_smul, map_smul, smul_add] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨Y₁, _⟩, ⟨Y₂, _⟩⟩ h0
    have h0' : extendSubmoduleCLM L Y₁ + extendSubmoduleCLM (Lᗮ : Submodule ℂ E) Y₂ = 0 :=
      congrArg Subtype.val h0
    have hY₁0 : Y₁ = 0 := by
      ext u
      have hu := DFunLike.congr_fun h0' (u : E)
      have horth0 : (Lᗮ : Submodule ℂ E).orthogonalProjectionOnto (u : E) = 0 :=
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (Submodule.le_orthogonal_orthogonal L u.2)
      simp only [extendSubmoduleCLM, LinearMap.coe_mk, AddHom.coe_mk, add_apply, comp_apply,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, Submodule.subtypeL_apply,
        horth0, map_zero, add_zero, zero_apply] at hu
      exact hu
    have hY₂0 : Y₂ = 0 := by
      ext v
      have hv := DFunLike.congr_fun h0' (v : E)
      have horth0 : L.orthogonalProjectionOnto (v : E) = 0 :=
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal v.2
      simp only [extendSubmoduleCLM, LinearMap.coe_mk, AddHom.coe_mk, add_apply, comp_apply,
        horth0, map_zero, zero_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.subtypeL_apply, zero_apply] at hv
      exact hv
    exact Prod.ext (Subtype.ext hY₁0) (Subtype.ext hY₂0)
  have : FiniteDimensional ℂ ((S.restrict hL).starCommutant × (S.restrict hL_orth).starCommutant) :=
    FiniteDimensional.of_injective φ hφ_inj
  have hfin1 : FiniteDimensional ℂ (S.restrict hL).starCommutant := Module.Finite.of_surjective
    (LinearMap.fst ℂ (S.restrict hL).starCommutant (S.restrict hL_orth).starCommutant)
    LinearMap.fst_surjective
  have hfin2 : FiniteDimensional ℂ (S.restrict hL_orth).starCommutant := Module.Finite.of_surjective
    (LinearMap.snd ℂ (S.restrict hL).starCommutant (S.restrict hL_orth).starCommutant)
    LinearMap.snd_surjective
  have hle : Module.finrank ℂ (S.restrict hL).starCommutant +
      Module.finrank ℂ (S.restrict hL_orth).starCommutant ≤ Module.finrank ℂ S.starCommutant := by
    rw [← Module.finrank_prod]
    exact LinearMap.finrank_le_finrank_of_injective hφ_inj
  have hpos1 : 0 < Module.finrank ℂ (S.restrict hL).starCommutant := by
    have : Nontrivial ↥L := Submodule.nontrivial_iff_ne_bot.mpr hL_ne_bot
    have : Nontrivial (S.restrict hL).starCommutant := ⟨⟨1, 0, fun h10 ↦ by
      obtain ⟨u, hu⟩ := exists_ne (0 : ↥L)
      exact hu (by simpa using DFunLike.congr_fun (congrArg Subtype.val h10) u)⟩⟩
    exact Module.finrank_pos
  have hpos2 : 0 < Module.finrank ℂ (S.restrict hL_orth).starCommutant := by
    have hL_orth_ne_bot : (Lᗮ : Submodule ℂ E) ≠ ⊥ := fun hbot ↦ hL_ne_top <| by
      rw [← Submodule.orthogonal_orthogonal L, hbot, Submodule.bot_orthogonal_eq_top]
    have : Nontrivial ↥(Lᗮ : Submodule ℂ E) := Submodule.nontrivial_iff_ne_bot.mpr hL_orth_ne_bot
    have : Nontrivial (S.restrict hL_orth).starCommutant := ⟨⟨1, 0, fun h10 ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : ↥(Lᗮ : Submodule ℂ E))
      exact hv (by simpa using DFunLike.congr_fun (congrArg Subtype.val h10) v)⟩⟩
    exact Module.finrank_pos
  exact ⟨hfin1, hfin2, by omega, by omega⟩

private def submoduleMapEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : Submodule ℂ E) (L : Submodule ℂ ↥K) : ↥L ≃ₗᵢ[ℂ] ↥(L.map K.subtype) where
  toFun v := ⟨(v.1 : E), Submodule.mem_map_of_mem v.2⟩
  invFun w := ⟨⟨(w : E), by obtain ⟨v, _, hv⟩ := w.2; exact hv ▸ v.2⟩, by
    obtain ⟨v, hv, hvw⟩ := w.2; exact (Subtype.ext hvw : v = ⟨(w : E), _⟩) ▸ hv⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

/-- **Finite-dimensional `*`-commutant decomposition**: if the `*`-commutant of `T : H →L[ℂ] H` is
finite-dimensional, then `H` decomposes into finitely many pairwise orthogonal closed reducing
subspaces on each of which `T` is nontrivial and irreducible. -/
theorem exists_orthogonal_reducing_isIrreducibleOperator_of_finiteDimensional {T : H →L[ℂ] H}
    (hfin : FiniteDimensional ℂ T.starCommutant) :
    ∃ (k : ℕ) (M : Fin k → Submodule ℂ H),
      (∀ i, IsClosed (M i : Set H)) ∧
      (Pairwise fun i j ↦ (M i).IsOrtho (M j)) ∧
      (⨆ i, M i = ⊤) ∧
      ∀ i, ∃ hT : ∀ x ∈ M i, T x ∈ M i,
        Nontrivial ↥(M i) ∧ (T.restrict hT).IsIrreducibleOperator := by
  have h_irr_congr : ∀ {N₁ N₂ : Submodule ℂ H} (_hEq : N₁ = N₂)
      (hN₁ : ∀ x ∈ N₁, T x ∈ N₁) (hN₂ : ∀ x ∈ N₂, T x ∈ N₂),
      (Nontrivial ↥N₁ ∧ (T.restrict hN₁).IsIrreducibleOperator) →
      Nontrivial ↥N₂ ∧ (T.restrict hN₂).IsIrreducibleOperator := by
    rintro N₁ _ rfl _ _ hIrr
    exact hIrr
  have h_ind : ∀ (d : ℕ) (K : Submodule ℂ H) [CompleteSpace ↥K]
      (hK_closed : IsClosed (K : Set H)) (hK : ∀ x ∈ K, T x ∈ K) (hK' : ∀ x ∈ K, (T†) x ∈ K),
      FiniteDimensional ℂ (T.restrict hK).starCommutant →
      Module.finrank ℂ (T.restrict hK).starCommutant ≤ d →
      ∃ (k : ℕ) (M : Fin k → Submodule ℂ H),
        (∀ i, IsClosed (M i : Set H)) ∧
        (Pairwise fun i j ↦ (M i).IsOrtho (M j)) ∧
        (⨆ i, M i = K) ∧
        ∀ i, ∃ hM : ∀ x ∈ M i, T x ∈ M i,
          Nontrivial ↥(M i) ∧ (T.restrict hM).IsIrreducibleOperator := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro K _ hK_closed hK hK' hTK_fin hd
      by_cases hK_bot : K = ⊥
      · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
          by rw [iSup_of_empty, hK_bot], fun i ↦ i.elim0⟩
      · have hntK : Nontrivial ↥K := Submodule.nontrivial_iff_ne_bot.mpr hK_bot
        by_cases hTK_irr : (T.restrict hK).IsIrreducibleOperator
        · exact ⟨1, fun _ ↦ K, fun _ ↦ hK_closed,
            fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ciSup_unique,
            fun _ ↦ ⟨hK, hntK, hTK_irr⟩⟩
        · rw [isIrreducibleOperator_iff_closed_reducing] at hTK_irr
          push Not at hTK_irr
          obtain ⟨L, hL_closed, hL, hL', hL_ne_bot, hL_ne_top⟩ := hTK_irr
          have : CompleteSpace ↥L := hL_closed.completeSpace_coe
          have : CompleteSpace ↥(Lᗮ : Submodule ℂ ↥K) :=
            (Submodule.isClosed_orthogonal L).completeSpace_coe
          have hL_red : L.IsReducing ((T.restrict hK : ↥K →L[ℂ] ↥K) : Module.End ℂ ↥K) :=
            isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hL, hL'⟩
          have hL_orth : ∀ u ∈ (Lᗮ : Submodule ℂ ↥K), T.restrict hK u ∈ (Lᗮ : Submodule ℂ ↥K) :=
            hL_red.orthogonal_mem_invtSubmodule
          have hL_orth' : ∀ u ∈ (Lᗮ : Submodule ℂ ↥K),
              ((T.restrict hK)†) u ∈ (Lᗮ : Submodule ℂ ↥K) :=
            (isReducing_adjoint_iff.mpr hL_red).orthogonal_mem_invtSubmodule
          obtain ⟨hfinL, hfinLorth, hlt1, hlt2⟩ :=
            finrank_starCommutant_split_lt hL_ne_bot hL_ne_top hL hL'
          let eK : ↥K →ₗᵢ[ℂ] H := K.subtypeₗᵢ
          let K₁ : Submodule ℂ H := L.map K.subtype
          let K₂ : Submodule ℂ H := (Lᗮ : Submodule ℂ ↥K).map K.subtype
          have hK₁_closed : IsClosed (K₁ : Set H) := by
            have hset : (K₁ : Set H) = eK '' (L : Set ↥K) := by ext x; simp [K₁, eK]
            rw [hset]
            exact eK.isometry.isClosedEmbedding.isClosedMap _ hL_closed
          have hK₂_closed : IsClosed (K₂ : Set H) := by
            have hset : (K₂ : Set H) = eK '' ((Lᗮ : Submodule ℂ ↥K) : Set ↥K) := by
              ext x; simp [K₂, eK]
            rw [hset]
            exact eK.isometry.isClosedEmbedding.isClosedMap _ (Submodule.isClosed_orthogonal L)
          have hK₁ : ∀ x ∈ K₁, T x ∈ K₁ := by
            rintro _ ⟨u, hu, rfl⟩
            exact ⟨T.restrict hK u, hL u hu, rfl⟩
          have hK₁' : ∀ x ∈ K₁, (T†) x ∈ K₁ := by
            rintro _ ⟨u, hu, rfl⟩
            refine ⟨((T.restrict hK)†) u, hL' u hu, ?_⟩
            rw [adjoint_restrict hK hK']
            rfl
          have hK₂ : ∀ x ∈ K₂, T x ∈ K₂ := by
            rintro _ ⟨u, hu, rfl⟩
            exact ⟨T.restrict hK u, hL_orth u hu, rfl⟩
          have hK₂' : ∀ x ∈ K₂, (T†) x ∈ K₂ := by
            rintro _ ⟨u, hu, rfl⟩
            refine ⟨((T.restrict hK)†) u, hL_orth' u hu, ?_⟩
            rw [adjoint_restrict hK hK']
            rfl
          have : CompleteSpace ↥K₁ := hK₁_closed.completeSpace_coe
          have : CompleteSpace ↥K₂ := hK₂_closed.completeSpace_coe
          let ψ₁ := starCommutantConjEquiv (submoduleMapEquiv K L)
            (show ((submoduleMapEquiv K L : ↥L →L[ℂ] ↥K₁) ∘L (T.restrict hK).restrict hL ∘L
              ((submoduleMapEquiv K L).symm : ↥K₁ →L[ℂ] ↥L)) = T.restrict hK₁ by ext w; rfl)
          let ψ₂ := starCommutantConjEquiv (submoduleMapEquiv K (Lᗮ : Submodule ℂ ↥K))
            (show ((submoduleMapEquiv K (Lᗮ : Submodule ℂ ↥K) :
                ↥(Lᗮ : Submodule ℂ ↥K) →L[ℂ] ↥K₂) ∘L (T.restrict hK).restrict hL_orth ∘L
              ((submoduleMapEquiv K (Lᗮ : Submodule ℂ ↥K)).symm :
                ↥K₂ →L[ℂ] ↥(Lᗮ : Submodule ℂ ↥K))) = T.restrict hK₂ by ext w; rfl)
          have : FiniteDimensional ℂ (T.restrict hK₁).starCommutant :=
            LinearEquiv.finiteDimensional ψ₁
          have : FiniteDimensional ℂ (T.restrict hK₂).starCommutant :=
            LinearEquiv.finiteDimensional ψ₂
          have hfin1 : Module.finrank ℂ (T.restrict hK₁).starCommutant < d :=
            ψ₁.finrank_eq ▸ lt_of_lt_of_le hlt1 hd
          have hfin2 : Module.finrank ℂ (T.restrict hK₂).starCommutant < d :=
            ψ₂.finrank_eq ▸ lt_of_lt_of_le hlt2 hd
          obtain ⟨k₁, M₁, hM₁_cl, hM₁_orth, hM₁_sup, hM₁_irr⟩ :=
            ih _ hfin1 K₁ hK₁_closed hK₁ hK₁' inferInstance le_rfl
          obtain ⟨k₂, M₂, hM₂_cl, hM₂_orth, hM₂_sup, hM₂_irr⟩ :=
            ih _ hfin2 K₂ hK₂_closed hK₂ hK₂' inferInstance le_rfl
          have hK₁K₂_orth : K₁.IsOrtho K₂ := by
            rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
            exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal L v).mp hv u hu)
          refine ⟨k₁ + k₂, Fin.append M₁ M₂, ?_, ?_, ?_, ?_⟩
          · exact Fin.addCases (fun i₁ ↦ by simpa only [Fin.append_left] using hM₁_cl i₁)
              (fun i₂ ↦ by simpa only [Fin.append_right] using hM₂_cl i₂)
          · intro i j hij
            revert hij
            refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
            · refine Fin.addCases (fun j₁ hij ↦ ?_) (fun j₂ _ ↦ ?_) j
              · simp only [Fin.append_left]
                exact hM₁_orth fun h ↦ hij (congrArg (Fin.castAdd k₂) h)
              · simp only [Fin.append_left, Fin.append_right]
                exact hK₁K₂_orth.mono (hM₁_sup ▸ le_iSup M₁ i₁) (hM₂_sup ▸ le_iSup M₂ j₂)
            · refine Fin.addCases (fun j₁ _ ↦ ?_) (fun j₂ hij ↦ ?_) j
              · simp only [Fin.append_right, Fin.append_left]
                exact hK₁K₂_orth.symm.mono (hM₂_sup ▸ le_iSup M₂ i₂) (hM₁_sup ▸ le_iSup M₁ j₁)
              · simp only [Fin.append_right]
                exact hM₂_orth fun h ↦ hij (congrArg (Fin.natAdd k₁) h)
          · have hsup_app : (⨆ i, Fin.append M₁ M₂ i) = (⨆ i₁, M₁ i₁) ⊔ (⨆ i₂, M₂ i₂) :=
              le_antisymm (iSup_le (Fin.addCases
                (fun i₁ ↦ by simp only [Fin.append_left]; exact (le_iSup M₁ i₁).trans le_sup_left)
                (fun i₂ ↦ by
                  simp only [Fin.append_right]; exact (le_iSup M₂ i₂).trans le_sup_right)))
                (sup_le
                  (iSup_le fun i₁ ↦ (le_iSup (Fin.append M₁ M₂) (Fin.castAdd k₂ i₁)).trans'
                    (by rw [Fin.append_left]))
                  (iSup_le fun i₂ ↦ (le_iSup (Fin.append M₁ M₂) (Fin.natAdd k₁ i₂)).trans'
                    (by rw [Fin.append_right])))
            rw [hsup_app, hM₁_sup, hM₂_sup]
            simp only [K₁, K₂, ← Submodule.map_sup,
              Submodule.sup_orthogonal_of_hasOrthogonalProjection, Submodule.map_top,
              Submodule.range_subtype]
          · intro i
            refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
            · obtain ⟨hM, hIrr⟩ := hM₁_irr i₁
              have hM' : ∀ x ∈ Fin.append M₁ M₂ (Fin.castAdd k₂ i₁),
                  T x ∈ Fin.append M₁ M₂ (Fin.castAdd k₂ i₁) := by
                simpa only [Fin.append_left] using hM
              exact ⟨hM', h_irr_congr (Fin.append_left M₁ M₂ i₁).symm hM hM' hIrr⟩
            · obtain ⟨hM, hIrr⟩ := hM₂_irr i₂
              have hM' : ∀ x ∈ Fin.append M₁ M₂ (Fin.natAdd k₁ i₂),
                  T x ∈ Fin.append M₁ M₂ (Fin.natAdd k₁ i₂) := by
                simpa only [Fin.append_right] using hM
              exact ⟨hM', h_irr_congr (Fin.append_right M₁ M₂ i₂).symm hM hM' hIrr⟩
  let eTop : ↥(⊤ : Submodule ℂ H) ≃ₗᵢ[ℂ] H :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, trivial⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  have hTop : ∀ x ∈ (⊤ : Submodule ℂ H), T x ∈ (⊤ : Submodule ℂ H) := fun _ _ ↦ trivial
  have hTop' : ∀ x ∈ (⊤ : Submodule ℂ H), (T†) x ∈ (⊤ : Submodule ℂ H) := fun _ _ ↦ trivial
  have : CompleteSpace ↥(⊤ : Submodule ℂ H) := isClosed_univ.completeSpace_coe
  let ψTop := starCommutantConjEquiv eTop.symm
    (show ((eTop.symm : H →L[ℂ] ↥(⊤ : Submodule ℂ H)) ∘L T ∘L
      (eTop : ↥(⊤ : Submodule ℂ H) →L[ℂ] H)) = T.restrict hTop by ext u; rfl)
  have : FiniteDimensional ℂ (T.restrict hTop).starCommutant := LinearEquiv.finiteDimensional ψTop
  exact h_ind (Module.finrank ℂ (T.restrict hTop).starCommutant) ⊤ isClosed_univ hTop hTop'
    inferInstance le_rfl

private lemma trace_sq_eq_sum_eigenvalues {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {A : E →ₗ[ℂ] E} (hAsa : A.IsSymmetric) :
    LinearMap.trace ℂ E (A ^ 2) =
      ((∑ i : Fin (Module.finrank ℂ E), (hAsa.eigenvalues rfl i) ^ 2 : ℝ) : ℂ) := by
  let b := (hAsa.eigenvectorBasis rfl).toBasis
  have hentry (i : Fin (Module.finrank ℂ E)) :
      LinearMap.toMatrix b b (A ^ 2) i i = ((hAsa.eigenvalues rfl i) ^ 2 : ℝ) := by
    rw [LinearMap.toMatrix_apply]
    have hA2 : (A ^ 2) (b i) = ((hAsa.eigenvalues rfl i : ℂ) ^ 2) • b i := by
      dsimp only [b]
      rw [OrthonormalBasis.coe_toBasis, sq]
      change A (A (hAsa.eigenvectorBasis rfl i)) = _
      rw [hAsa.apply_eigenvectorBasis, map_smul, hAsa.apply_eigenvectorBasis, smul_smul, ← sq]
      rfl
    rw [hA2, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one, Complex.ofReal_pow]
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, hentry, Complex.ofReal_sum]

private lemma eq_zero_of_isSelfAdjoint_trace_sq_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {A : E →ₗ[ℂ] E}
    (hAsa : A.IsSymmetric) (htr : LinearMap.trace ℂ E (A ^ 2) = 0) : A = 0 := by
  rw [trace_sq_eq_sum_eigenvalues hAsa, Complex.ofReal_eq_zero] at htr
  have heig0 : ∀ i ∈ Finset.univ, (hAsa.eigenvalues rfl i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp htr
  refine (hAsa.eigenvectorBasis rfl).toBasis.ext fun i ↦ ?_
  have hi0 := sq_eq_zero_iff.mp (heig0 i (Finset.mem_univ i))
  dsimp only [OrthonormalBasis.coe_toBasis]
  change A (hAsa.eigenvectorBasis rfl i) = 0
  simp [hAsa.apply_eigenvectorBasis, hi0]

private lemma const_on_ball_of_differentiableOn_real {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ r))
    (hreal : ∀ z ∈ Metric.ball z₀ r, star (f z) = f z) :
    ∀ z ∈ Metric.ball z₀ r, f z = f z₀ := by
  by_cases hr : 0 < r
  · have hderiv0 : ∀ w ∈ Metric.ball z₀ r, deriv f w = 0 := by
      intro w hw
      have hdiff : DifferentiableAt ℂ f w := hf.differentiableAt (Metric.isOpen_ball.mem_nhds hw)
      have hg₀ : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id (0 : ℝ))
      have hg₁ : HasDerivAt (fun t : ℝ ↦ w + (t : ℂ)) (1 : ℂ) 0 := HasDerivAt.const_add w hg₀
      have hg₂ : HasDerivAt (fun t : ℝ ↦ w + (t : ℂ) * Complex.I) Complex.I 0 := by
        simpa using HasDerivAt.const_add w (HasDerivAt.mul_const hg₀ Complex.I)
      have hdiff₀ : HasDerivAt f (deriv f w) (w + (0 : ℝ)) := by simpa using hdiff.hasDerivAt
      have hdiff₀' : HasDerivAt f (deriv f w) (w + (0 : ℝ) * Complex.I) := by
        simpa using hdiff.hasDerivAt
      have hderiv_re : HasDerivAt (fun t : ℝ ↦ f (w + (t : ℂ))) (deriv f w) 0 := by
        simpa only [Function.comp_def, one_smul] using HasDerivAt.scomp (0 : ℝ) hdiff₀ hg₁
      have hderiv_im : HasDerivAt (fun t : ℝ ↦ f (w + (t : ℂ) * Complex.I))
          (Complex.I * deriv f w) 0 :=
        HasDerivAt.scomp (0 : ℝ) hdiff₀' hg₂
      have hstar1 : star (deriv f w) = deriv f w := by
        have hconj_d : HasDerivAt (fun t : ℝ ↦ star (f (w + (t : ℂ)))) (star (deriv f w)) 0 :=
          (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hderiv_re
        have hcont1 : ContinuousAt (fun t : ℝ ↦ w + (t : ℂ)) 0 :=
          (continuous_const.add Complex.continuous_ofReal).continuousAt
        have hev :
            (fun t : ℝ ↦ f (w + (t : ℂ))) =ᶠ[𝓝 0] (fun t : ℝ ↦ star (f (w + (t : ℂ)))) := by
          filter_upwards [hcont1.preimage_mem_nhds
            (by simpa using Metric.isOpen_ball.mem_nhds hw)] with t ht using (hreal _ ht).symm
        exact (HasDerivAt.congr_of_eventuallyEq hconj_d hev).unique hderiv_re
      have hstar2 : star (Complex.I * deriv f w) = Complex.I * deriv f w := by
        have hconj_d : HasDerivAt (fun t : ℝ ↦ star (f (w + (t : ℂ) * Complex.I)))
            (star (Complex.I * deriv f w)) 0 :=
          (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hderiv_im
        have hcont2 : ContinuousAt (fun t : ℝ ↦ w + (t : ℂ) * Complex.I) 0 :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        have hev : (fun t : ℝ ↦ f (w + (t : ℂ) * Complex.I)) =ᶠ[𝓝 0]
            (fun t : ℝ ↦ star (f (w + (t : ℂ) * Complex.I))) := by
          filter_upwards [hcont2.preimage_mem_nhds
            (by simpa using Metric.isOpen_ball.mem_nhds hw)] with t ht using (hreal _ ht).symm
        exact (HasDerivAt.congr_of_eventuallyEq hconj_d hev).unique hderiv_im
      rw [star_mul, hstar1, Complex.star_def, Complex.conj_I] at hstar2
      have h0 : ((2 : ℂ) * Complex.I) * deriv f w = 0 := by
        linear_combination -congrArg (· + Complex.I * deriv f w) hstar2
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    intro z hz
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected hf
      (fun w hw ↦ hderiv0 w hw) hz (Metric.mem_ball_self hr)
  · intro z hz
    exfalso
    linarith [Metric.mem_ball.mp hz, dist_nonneg (x := z) (y := z₀)]

private lemma eq_zero_of_commute_cowenDouglas_of_ker_eq_zero {n : ℕ} {Ω : Set ℂ} {T X : H →L[ℂ] H}
    (hT : IsCowenDouglas n Ω T) (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hXT : Commute X T) (hXTadj : Commute X (T†)) {w₀ : ℂ} (hw₀ : w₀ ∈ Ω)
    (hXw₀ : ∀ v ∈ LinearMap.ker ((T - w₀ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H), X v = 0) : X = 0 := by
  let Y : H →L[ℂ] H := (X†) ∘L X
  have hXadjT : Commute (X†) T := by
    simpa only [adjoint_adjoint] using commute_adjoint_of_commute hXTadj
  have hYT : Commute Y T := hXadjT.mul_left hXT
  have hYsa : IsSelfAdjoint Y := (isPositive_adjoint_comp_self X).isSelfAdjoint
  let S : Set ℂ := {z ∈ Ω | ∀ v ∈ LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H), Y v = 0}
  have hw₀S : w₀ ∈ S := ⟨hw₀, fun v hv ↦ by simp [Y, hXw₀ v hv]⟩
  have hlocal : ∀ z₀ ∈ Ω, ∃ r > 0, Metric.ball z₀ r ⊆ Ω ∧
      ((∃ z₁ ∈ Metric.ball z₀ r, z₁ ∈ S) → ∀ z ∈ Metric.ball z₀ r, z ∈ S) := by
    intro z₀ hz₀
    let A₀ : H →L[ℂ] H := T - z₀ • (1 : H →L[ℂ] H)
    let R₀ : H →L[ℂ] H := canonicalRightInverse A₀
    have hA₀R₀ : A₀ ∘L R₀ = 1 := by
      have hsurj : LinearMap.range (((A₀†)† : H →L[ℂ] H) : H →ₗ[ℂ] H) = ⊤ := by
        rw [adjoint_adjoint]
        exact hT.range_sub_smul_eq_top hz₀
      have hu : IsUnit (A₀ ∘L (A₀†)) := by
        have h := isUnit_adjoint_comp_self_of_range_adjoint_eq_top hsurj
        rwa [adjoint_adjoint] at h
      dsimp only [R₀]
      rw [canonicalRightInverse_def, ← comp_assoc]
      exact Ring.mul_inverse_cancel (A₀ ∘L (A₀†)) hu
    obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hΩ_open z₀ hz₀
    set r : ℝ := min δ ((‖R₀‖ + 1)⁻¹)
    have hr_pos : 0 < r := lt_min hδ (inv_pos.mpr (by positivity))
    have hr_ball : Metric.ball z₀ r ⊆ Ω :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball_sub
    let Kz (z : ℂ) : Submodule ℂ H := LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)
    let K₀ : Submodule ℂ H := LinearMap.ker (A₀ : H →ₗ[ℂ] H)
    have : FiniteDimensional ℂ ↥K₀ := hT.finiteDimensional_ker hz₀
    have : CompleteSpace ↥K₀ := A₀.isClosed_ker.completeSpace_coe
    let P₀ : H →L[ℂ] H := 1 - R₀ ∘L A₀
    have hP₀_mem (x : H) : P₀ x ∈ K₀ := by
      rw [LinearMap.mem_ker, coe_coe, ← comp_apply]
      have hA₀P₀ : A₀ ∘L P₀ = 0 := by
        rw [comp_sub, one_def, comp_id, ← comp_assoc, hA₀R₀, one_def, id_comp, sub_self]
      rw [hA₀P₀, zero_apply]
    have hu_norm {z : ℂ} (hz : z ∈ Metric.ball z₀ r) : ‖(z - z₀) • R₀‖ < 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hz' : ‖z - z₀‖ < (‖R₀‖ + 1)⁻¹ := hz.trans_le (min_le_right _ _)
      calc ‖(z - z₀) • R₀‖ = ‖z - z₀‖ * ‖R₀‖ := norm_smul _ _
        _ ≤ ‖z - z₀‖ * (‖R₀‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (‖R₀‖ + 1)⁻¹ * (‖R₀‖ + 1) := mul_lt_mul_of_pos_right hz' (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    let U_inv (z : ℂ) : H →L[ℂ] H := Ring.inverse (1 - (z - z₀) • R₀)
    have hU_unit {z : ℂ} (hz : z ∈ Metric.ball z₀ r) : IsUnit (1 - (z - z₀) • R₀) :=
      (Units.oneSub ((z - z₀) • R₀) (hu_norm hz)).isUnit
    have hU_apply {z : ℂ} (hz : z ∈ Metric.ball z₀ r) (x : H) :
        (1 - (z - z₀) • R₀) (U_inv z x) = x := by
      dsimp only [U_inv]
      simpa only [mul_apply_eq_comp, comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hU_unit hz)) x
    have hU_apply' {z : ℂ} (hz : z ∈ Metric.ball z₀ r) (x : H) :
        U_inv z ((1 - (z - z₀) • R₀) x) = x := by
      dsimp only [U_inv]
      simpa only [mul_apply_eq_comp, comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hU_unit hz)) x
    have hU_maps {z : ℂ} (hz : z ∈ Metric.ball z₀ r) (e : ↥K₀) : U_inv z (e : H) ∈ Kz z := by
      rw [LinearMap.mem_ker]
      have hA₀_eq : A₀ ((1 - (z - z₀) • R₀) (U_inv z (e : H))) = 0 := by
        rw [hU_apply hz]
        exact LinearMap.mem_ker.mp e.2
      simp only [sub_apply, one_apply_eq_self, smul_apply, map_sub, map_smul] at hA₀_eq
      have hR₀ : A₀ (R₀ (U_inv z (e : H))) = U_inv z (e : H) := by
        simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hA₀R₀ (U_inv z (e : H))
      rw [hR₀] at hA₀_eq
      have hsub : T - z • (1 : H →L[ℂ] H) = A₀ - (z - z₀) • (1 : H →L[ℂ] H) := by
        ext x; simp [A₀, sub_smul]
      change (T - z • (1 : H →L[ℂ] H)) (U_inv z (e : H)) = 0
      rw [hsub, sub_apply, smul_apply, one_apply_eq_self]
      exact hA₀_eq
    have hP₀_left_inv {z : ℂ} (hz : z ∈ Metric.ball z₀ r) {v : H} (hv : v ∈ Kz z) :
        U_inv z (P₀ v) = v := by
      have hv0 : (T - z • (1 : H →L[ℂ] H)) v = 0 := LinearMap.mem_ker.mp hv
      have hTv : T v = z • v := sub_eq_zero.mp (by simpa using hv0)
      have hA₀v : A₀ v = (z - z₀) • v := by simp [A₀, hTv, sub_smul]
      have hP₀v : P₀ v = (1 - (z - z₀) • R₀) v := by simp [P₀, hA₀v, map_smul]
      rw [hP₀v, hU_apply' hz]
    let M (z : ℂ) : ↥K₀ →L[ℂ] ↥K₀ :=
      { toLinearMap :=
          { toFun := fun e ↦ ⟨P₀ (Y (U_inv z (e : H))), hP₀_mem _⟩
            map_add' := fun _ _ ↦ Subtype.ext <| by simp [map_add]
            map_smul' := fun _ _ ↦ Subtype.ext <| by simp [map_smul] }
        cont := by fun_prop }
    have hYz_inv {z : ℂ} (v : H) (hv : v ∈ Kz z) : Y v ∈ Kz z := by
      rw [LinearMap.mem_ker] at hv ⊢
      have hTv : T v = z • v := sub_eq_zero.mp hv
      have hTYv : T (Y v) = z • Y v := by
        have hc := DFunLike.congr_fun hYT.eq v
        simp only [mul_apply_eq_comp, hTv, map_smul] at hc
        exact hc.symm
      change T (Y v) - z • Y v = 0
      simp [hTYv]
    have hM_sim {z : ℂ} (hz : z ∈ Metric.ball z₀ r) :
        have : FiniteDimensional ℂ ↥(Kz z) := hT.finiteDimensional_ker (hr_ball hz)
        ∃ (e : ↥K₀ ≃ₗ[ℂ] ↥(Kz z)), (M z : ↥K₀ →ₗ[ℂ] ↥K₀) =
          e.symm.toLinearMap ∘ₗ ((Y.restrict hYz_inv : ↥(Kz z) →L[ℂ] ↥(Kz z)) :
            ↥(Kz z) →ₗ[ℂ] ↥(Kz z)) ∘ₗ e.toLinearMap := by
      intro _
      have hfin_eq : Module.finrank ℂ ↥K₀ = Module.finrank ℂ ↥(Kz z) :=
        (hT.finrank_ker_eq hz₀).trans (hT.finrank_ker_eq (hr_ball hz)).symm
      let φ : ↥K₀ →ₗ[ℂ] ↥(Kz z) :=
        { toFun := fun e ↦ ⟨U_inv z (e : H), hU_maps hz e⟩
          map_add' := fun _ _ ↦ Subtype.ext <| by simp [map_add]
          map_smul' := fun _ _ ↦ Subtype.ext <| by simp [map_smul] }
      have hφ_inj : Function.Injective φ := by
        intro e₁ e₂ h
        have h2 := congrArg (fun x : H ↦ (1 - (z - z₀) • R₀) x) (congrArg Subtype.val h)
        change (1 - (z - z₀) • R₀) (U_inv z (e₁ : H)) =
          (1 - (z - z₀) • R₀) (U_inv z (e₂ : H)) at h2
        rw [hU_apply hz, hU_apply hz] at h2
        exact Subtype.ext h2
      let e := LinearEquiv.ofBijective φ
        ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hφ_inj⟩
      refine ⟨e, ?_⟩
      ext u
      dsimp only [M, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearEquiv.coe_coe, coe_restrict_apply]
      have hY_mem : Y (U_inv z (u : H)) ∈ Kz z := hYz_inv _ (hU_maps hz u)
      have hleft' : U_inv z ((e.symm ⟨Y (U_inv z (u : H)), hY_mem⟩ : ↥K₀) : H) =
          Y (U_inv z (u : H)) := congrArg Subtype.val (e.apply_symm_apply _)
      have h2 := congrArg (fun x : H ↦ (1 - (z - z₀) • R₀) x)
        (hleft'.trans (hP₀_left_inv hz hY_mem).symm)
      rw [hU_apply hz, hU_apply hz] at h2
      exact h2.symm
    let trCLM : (↥K₀ →L[ℂ] ↥K₀) →L[ℂ] ℂ :=
      ((LinearMap.trace ℂ ↥K₀).comp
        (ContinuousLinearMap.coeLM ℂ : (↥K₀ →L[ℂ] ↥K₀) →ₗ[ℂ] (↥K₀ →ₗ[ℂ] ↥K₀))).toContinuousLinearMap
    let f : ℂ → ℂ := fun z ↦ trCLM (M z ^ 2)
    have hf_diff : DifferentiableOn ℂ f (Metric.ball z₀ r) := by
      intro z hz
      have hsub_diff : DifferentiableAt ℂ
          (fun w : ℂ ↦ (1 : H →L[ℂ] H) - (w - z₀) • R₀) z := by fun_prop
      have hU_diff : DifferentiableAt ℂ U_inv z :=
        show DifferentiableAt ℂ (Ring.inverse ∘ fun w : ℂ ↦ (1 : H →L[ℂ] H) - (w - z₀) • R₀) z from
          (differentiableAt_inverse (hU_unit hz)).comp z hsub_diff
      let post : (H →L[ℂ] H) →L[ℂ] (↥K₀ →L[ℂ] ↥K₀) :=
        (compL ℂ ↥K₀ H ↥K₀ (K₀.orthogonalProjectionOnto ∘L P₀ ∘L Y)).comp
          ((compL ℂ ↥K₀ H H).flip K₀.subtypeL)
      have hM_eq : M = fun w ↦ post (U_inv w) := by
        ext w u
        simp only [M, post, comp_apply, ContinuousLinearMap.flip_apply]
        exact (Submodule.starProjection_eq_self_iff.mpr (hP₀_mem _)).symm
      have hM_diff : DifferentiableAt ℂ M z := by
        rw [hM_eq]
        exact post.differentiableAt.comp z hU_diff
      have hM2_diff : DifferentiableAt ℂ (fun w ↦ M w ^ 2) z := by
        simp_rw [pow_two]
        exact DifferentiableAt.mul (𝕜 := ℂ) (E := ℂ) (𝔸 := ↥K₀ →L[ℂ] ↥K₀) hM_diff hM_diff
      exact (trCLM.differentiableAt.comp z hM2_diff).differentiableWithinAt
    have hf_tr_eq {z : ℂ} (hz : z ∈ Metric.ball z₀ r) :
        have : FiniteDimensional ℂ ↥(Kz z) := hT.finiteDimensional_ker (hr_ball hz)
        f z = LinearMap.trace ℂ ↥(Kz z)
          (((Y.restrict hYz_inv : ↥(Kz z) →L[ℂ] ↥(Kz z)) : ↥(Kz z) →ₗ[ℂ] ↥(Kz z)) ^ 2) := by
      intro _
      obtain ⟨e, he⟩ := hM_sim hz
      change LinearMap.trace ℂ ↥K₀ ((M z ^ 2 : ↥K₀ →L[ℂ] ↥K₀) : ↥K₀ →ₗ[ℂ] ↥K₀) = _
      have hM2 : ((M z ^ 2 : ↥K₀ →L[ℂ] ↥K₀) : ↥K₀ →ₗ[ℂ] ↥K₀) = e.symm.toLinearMap ∘ₗ
          (((Y.restrict hYz_inv : ↥(Kz z) →L[ℂ] ↥(Kz z)) : ↥(Kz z) →ₗ[ℂ] ↥(Kz z)) ^ 2) ∘ₗ
            e.symm.symm.toLinearMap := by
        rw [sq, toLinearMap_mul, he, sq]
        ext u
        simp only [mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm]
      rw [hM2]
      exact LinearMap.trace_conj'
        (((Y.restrict hYz_inv : ↥(Kz z) →L[ℂ] ↥(Kz z)) : ↥(Kz z) →ₗ[ℂ] ↥(Kz z)) ^ 2) e.symm
    have hf_real : ∀ z ∈ Metric.ball z₀ r, star (f z) = f z := by
      intro z hz
      have : FiniteDimensional ℂ ↥(Kz z) := hT.finiteDimensional_ker (hr_ball hz)
      rw [hf_tr_eq hz, trace_sq_eq_sum_eigenvalues (E := ↥(Kz z))
        (fun u v ↦ (isSelfAdjoint_iff_isSymmetric.mp hYsa) u v),
        Complex.star_def, Complex.conj_ofReal]
    have hf_const := const_on_ball_of_differentiableOn_real hf_diff hf_real
    have hf_zero_iff : ∀ z ∈ Metric.ball z₀ r, f z = 0 ↔ z ∈ S := by
      intro z hz
      have : FiniteDimensional ℂ ↥(Kz z) := hT.finiteDimensional_ker (hr_ball hz)
      rw [hf_tr_eq hz]
      refine ⟨fun htr0 ↦ ⟨hr_ball hz, fun v hv ↦ ?_⟩, fun hzS ↦ ?_⟩
      · have hYz0 := eq_zero_of_isSelfAdjoint_trace_sq_eq_zero (E := ↥(Kz z))
          (fun u w ↦ (isSelfAdjoint_iff_isSymmetric.mp hYsa) u w) htr0
        exact congrArg Subtype.val (LinearMap.congr_fun hYz0 ⟨v, hv⟩)
      · have hYz0 :
            ((Y.restrict hYz_inv : ↥(Kz z) →L[ℂ] ↥(Kz z)) : ↥(Kz z) →ₗ[ℂ] ↥(Kz z)) = 0 := by
          ext ⟨v, hv⟩
          exact hzS.2 v hv
        rw [hYz0, sq, zero_mul, map_zero]
    refine ⟨r, hr_pos, hr_ball, fun ⟨z₁, hz₁_ball, hz₁_S⟩ z hz_ball ↦ ?_⟩
    rw [← hf_zero_iff z hz_ball, hf_const z hz_ball, ← hf_const z₁ hz₁_ball,
      hf_zero_iff z₁ hz₁_ball]
    exact hz₁_S
  have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun z₀ hz₀ ↦ by
    obtain ⟨r, hr_pos, _, hprop⟩ := hlocal z₀ hz₀.1
    exact ⟨r, hr_pos, fun z hz ↦ hprop ⟨z₀, Metric.mem_ball_self hr_pos, hz₀⟩ z hz⟩
  have hS_closed : closure S ∩ Ω ⊆ S := by
    rintro z₀ ⟨hz₀_cl, hz₀_Ω⟩
    obtain ⟨r, hr_pos, _, hprop⟩ := hlocal z₀ hz₀_Ω
    obtain ⟨z₁, hz₁_S, hz₁_dist⟩ := Metric.mem_closure_iff.mp hz₀_cl r hr_pos
    exact hprop ⟨z₁, Metric.mem_ball.mpr (by simpa [dist_comm] using hz₁_dist), hz₁_S⟩ z₀
      (Metric.mem_ball_self hr_pos)
  have hS_eq : S = Ω := Set.Subset.antisymm (fun _ h ↦ h.1)
    (hΩ_conn.isPreconnected.subset_of_closure_inter_subset hS_open ⟨w₀, hw₀, hw₀S⟩ hS_closed)
  have hsub_ker : (⨆ z ∈ Ω, LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) ≤
      LinearMap.ker (X : H →ₗ[ℂ] H) := by
    refine iSup₂_le fun z hz v hv ↦ ?_
    have hYv0 : Y v = 0 := (hS_eq ▸ hz).2 v hv
    have h1 : ⟪v, Y v⟫_ℂ = 0 := by rw [hYv0, inner_zero_right]
    rw [show Y v = (X†) (X v) from rfl, adjoint_inner_right,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h1
    exact norm_eq_zero.mp (Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp h1))
  have hker_X := Submodule.topologicalClosure_minimal
    (s := ⨆ z ∈ Ω, LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H))
    (t := LinearMap.ker (X : H →ₗ[ℂ] H)) hsub_ker X.isClosed_ker
  rw [hT.topologicalClosure_iSup_ker_eq_top] at hker_X
  ext x
  exact LinearMap.mem_ker.mp (hker_X (Submodule.mem_top : x ∈ ⊤))

/-- **Chen--Douglas--Guo commutant dimension bound**: if `T : H →L[ℂ] H` belongs to the
Cowen--Douglas class `B_n(Ω)` for a connected open set `Ω ⊆ ℂ`, then the `*`-commutant of `T` is
finite-dimensional with `Module.finrank ℂ T.starCommutant ≤ n ^ 2`. -/
theorem finrank_starCommutant_le_sq_of_isCowenDouglas {n : ℕ} {Ω : Set ℂ} {T : H →L[ℂ] H}
    (hT : IsCowenDouglas n Ω T) (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) :
    FiniteDimensional ℂ T.starCommutant ∧ Module.finrank ℂ T.starCommutant ≤ n ^ 2 := by
  obtain ⟨w₀, hw₀⟩ := hΩ_conn.nonempty
  let K₀ : Submodule ℂ H := LinearMap.ker ((T - w₀ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)
  have : FiniteDimensional ℂ ↥K₀ := hT.finiteDimensional_ker hw₀
  have hmaps : ∀ X ∈ T.starCommutant, ∀ v ∈ K₀, X v ∈ K₀ := by
    intro X hX v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hTv : T v = w₀ • v := sub_eq_zero.mp (by simpa using hv)
    have hTXv : T (X v) = w₀ • X v := by
      have hc := DFunLike.congr_fun hX.1.eq v
      simp only [mul_apply_eq_comp, hTv, map_smul] at hc
      exact hc.symm
    simp [hTXv]
  let Φ : T.starCommutant →ₗ[ℂ] (↥K₀ →ₗ[ℂ] ↥K₀) :=
    { toFun := fun X ↦ (X.1 : H →ₗ[ℂ] H).restrict (hmaps X.1 X.2)
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro X hX0
    exact Subtype.ext <| eq_zero_of_commute_cowenDouglas_of_ker_eq_zero hT hΩ_open hΩ_conn
      X.2.1 X.2.2 hw₀ fun v hv ↦ congrArg Subtype.val (LinearMap.congr_fun hX0 ⟨v, hv⟩)
  have : FiniteDimensional ℂ T.starCommutant := FiniteDimensional.of_injective Φ hΦ_inj
  refine ⟨inferInstance, ?_⟩
  calc Module.finrank ℂ T.starCommutant
      ≤ Module.finrank ℂ (↥K₀ →ₗ[ℂ] ↥K₀) := LinearMap.finrank_le_finrank_of_injective hΦ_inj
    _ = Module.finrank ℂ ↥K₀ * Module.finrank ℂ ↥K₀ := Module.finrank_linearMap ℂ ℂ ↥K₀ ↥K₀
    _ = n * n := by rw [hT.finrank_ker_eq hw₀]
    _ = n ^ 2 := (sq n).symm

/-- Every Cowen--Douglas operator `T ∈ B_n(Ω)` on a connected open set `Ω ⊆ ℂ` decomposes into
finitely many pairwise orthogonal closed reducing subspaces on each of which `T` is nontrivial
and irreducible. -/
theorem exists_orthogonal_reducing_isIrreducibleOperator_of_isCowenDouglas {n : ℕ} {Ω : Set ℂ}
    {T : H →L[ℂ] H} (hT : IsCowenDouglas n Ω T) (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) :
    ∃ (k : ℕ) (M : Fin k → Submodule ℂ H),
      (∀ i, IsClosed (M i : Set H)) ∧
      (Pairwise fun i j ↦ (M i).IsOrtho (M j)) ∧
      (⨆ i, M i = ⊤) ∧
      ∀ i, ∃ hT : ∀ x ∈ M i, T x ∈ M i,
        Nontrivial ↥(M i) ∧ (T.restrict hT).IsIrreducibleOperator :=
  exists_orthogonal_reducing_isIrreducibleOperator_of_finiteDimensional
    (finrank_starCommutant_le_sq_of_isCowenDouglas hT hΩ_open hΩ_conn).1

end StarCommutantAndCowenDouglas

/-! ### Section 3: Non-Degenerate Witnesses on `ℓ²(ℕ, ℂ)`, `ℂ`, and `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Positive witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the unilateral backward shift `backwardShift` is
irreducible (via the Chen--Douglas--Guo `1 ^ 2 = 1` commutant bound on `B_1(Metric.ball 0 1)` and
Schur's lemma). -/
theorem isIrreducibleOperator_backwardShift : backwardShift.IsIrreducibleOperator := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ by
    have := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) h; simp at this⟩⟩
  obtain ⟨hfin, hle⟩ := finrank_starCommutant_le_sq_of_isCowenDouglas
    isCowenDouglas_backwardShift Metric.isOpen_ball
    ⟨⟨(0 : ℂ), Metric.mem_ball_self zero_lt_one⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  rw [one_pow] at hle
  rw [isIrreducibleOperator_iff_commute_eq_smul_one]
  intro S hST hSTadj
  let u : backwardShift.starCommutant := ⟨1, Commute.one_left _, Commute.one_left _⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h1 := DFunLike.congr_fun (congrArg Subtype.val h0) (lp.single 2 0 (1 : ℂ))
    have h2 := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) h1
    simp [u] at h2
  have : Nontrivial backwardShift.starCommutant := ⟨⟨u, 0, hu_ne⟩⟩
  have hfin_eq : Module.finrank ℂ backwardShift.starCommutant = 1 :=
    le_antisymm hle (Nat.succ_le_of_lt Module.finrank_pos)
  have hspan : Submodule.span ℂ ({u} : Set backwardShift.starCommutant) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hu_ne).trans hfin_eq.symm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (show ⟨S, hST, hSTadj⟩ ∈ Submodule.span ℂ ({u} : Set backwardShift.starCommutant) by
      rw [hspan]; trivial)
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- Positive witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the unilateral forward shift `forwardShift` is
irreducible. -/
theorem isIrreducibleOperator_forwardShift : forwardShift.IsIrreducibleOperator := by
  rw [← adjoint_backwardShift, isIrreducibleOperator_adjoint_iff]
  exact isIrreducibleOperator_backwardShift

/-- Positive witness on `ℂ`: `(1 : ℂ →L[ℂ] ℂ)` is irreducible. -/
theorem isIrreducibleOperator_id_complex : (1 : ℂ →L[ℂ] ℂ).IsIrreducibleOperator := by
  rw [isIrreducibleOperator_iff_commute_eq_smul_one]
  intro S _ _
  refine ⟨S 1, ?_⟩
  ext
  simp [mul_comm]

/-- Negative witness on `EuclideanSpace ℂ (Fin 2)`: the zero operator is not irreducible. -/
theorem not_isIrreducibleOperator_zero_finTwo :
    ¬ (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).IsIrreducibleOperator := by
  rw [isIrreducibleOperator_iff_commute_eq_smul_one]
  intro hcomm
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  have hadj0 : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))† = 0 := map_zero _
  obtain ⟨c, hc⟩ := hcomm P (Commute.zero_right P) (by rw [hadj0]; exact Commute.zero_right P)
  have hc1 : c = 1 := by
    have h0' := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) (DFunLike.congr_fun hc e₀)
    simpa [P, e₀, InnerProductSpace.rankOne_apply] using h0'.symm
  have hc0 : c = 0 := by
    have h1' := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1)
      (DFunLike.congr_fun hc (EuclideanSpace.single 1 (1 : ℂ)))
    simpa [P, e₀, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left] using h1'.symm
  exact zero_ne_one (hc0.symm.trans hc1)

end Witnesses
end ContinuousLinearMap
