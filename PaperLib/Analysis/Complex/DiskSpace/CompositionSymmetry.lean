module

public import PaperLib.Analysis.Complex.DiskSpace.Hilbert
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic

import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.RankOneExt
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity

/-!
# Complex Symmetry and Unitary Rigidity of Composition Operators on $H^2(\mathbb{D})$

Building on `PaperLib.Analysis.Complex.DiskSpace.Hilbert`,
`PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic`, and
`PaperLib.Analysis.OperatorTheory.ComplexSymmetric.RankOneExt`, this module develops unitary
rigidity, Schwarz-conjugation ($J$-)symmetry criteria, parabolic affine non-complex-symmetry, and
constant-symbol complex symmetry for composition and weighted composition operators on the Hardy
Hilbert space `Complex.DiskHardySpace 2` ($H^2(\mathbb{D})$) (S. R. Garcia and W. R. Wogen,
*Trans. Amer. Math. Soc.* 362 (2010), 6065–6077; S. R. Garcia and C. Hammond, *Oper. Theory Adv.
Appl.* 236 (2014), 171–179; P. S. Bourdon and S. W. Noor, *J. Math. Anal. Appl.* 429 (2015),
105–110; S. K. Narayan, D. Sievewright, and M. Tjani, *Proc. Amer. Math. Soc.* 148 (2020),
2117–2127):

1. **Schwarz conjugation on $H^2(\mathbb{D})$**: `conjInvolution 2` is an involutive antiunitary
   conjugation (`PaperLib.InnerProductSpace.IsConjugation (conjInvolution 2)`).
2. **Automorphism rigidity of unitary weighted composition operators**: if
   `weightedCompOp ψ φ h` is unitary on `DiskHardySpace 2`, then `ψ` vanishes nowhere on
   `Metric.ball (0 : ℂ) 1` and `φ` maps `Metric.ball (0 : ℂ) 1` bijectively onto itself.
3. **Parabolic affine symbols without interior fixed points**: for `0 < lam < 1` and
   `φ(z) = lam * z + (1 - lam)`, neither `compOp 2 hφ hmaps` nor any nonzero scalar multiple
   `c • compOp 2 hφ hmaps` is complex symmetric on `DiskHardySpace 2`.
4. **Garcia--Hammond $J$-symmetry criteria and homogeneous linear symbols**: exact
   Szegő-kernel characterizations of `PaperLib.ContinuousLinearMap.IsCSymmetric (conjInvolution 2)`
   for `weightedCompOp ψ φ h` and `compOp 2 hφ hmaps`, together with complex symmetry for
   homogeneous linear symbols `z ↦ a * z`.
5. **Constant-symbol weighted composition operators**: every bounded weighted composition operator
   `weightedCompOp ψ (fun _ ↦ α) h` (and unweighted `compOp 2` with constant symbol) has rank at
   most one and is therefore complex symmetric on `DiskHardySpace 2`.

All results are proved under standard Lean axioms.

## Main declarations

- `Complex.DiskHardySpace.conjInvolution_conjInvolution`,
  `Complex.DiskHardySpace.isConjugation_conjInvolution_two`: involutivity of `conjInvolution p`
  and `PaperLib.InnerProductSpace.IsConjugation (conjInvolution 2)`.
- `Complex.DiskHardySpace.bijOn_of_unitary_weightedCompOp`,
  `Complex.DiskHardySpace.bijOn_of_unitary_compOp`: nonvanishing weights and disc-automorphism
  symbols for unitary weighted and unweighted composition operators on `DiskHardySpace 2`.
- `Complex.DiskHardySpace.differentiableOn_affine_no_fixedPt`,
  `Complex.DiskHardySpace.mapsTo_affine_no_fixedPt`,
  `Complex.DiskHardySpace.not_isComplexSymmetric_compOp_affine_no_fixedPt`,
  `Complex.DiskHardySpace.not_isComplexSymmetric_smul_compOp_affine_no_fixedPt`:
  non-complex-symmetry of `C_φ` and `c • C_φ` (`c ≠ 0`) for `φ(z) = lam * z + (1 - lam)`,
  `0 < lam < 1`.
- `Complex.DiskHardySpace.isCSymmetric_conjInvolution_weightedCompOp_iff`,
  `Complex.DiskHardySpace.isCSymmetric_conjInvolution_compOp_iff`,
  `Complex.DiskHardySpace.isCSymmetric_conjInvolution_compOp_mul_left`,
  `Complex.DiskHardySpace.isComplexSymmetric_compOp_mul_left`:
  Schwarz-conjugation symmetry criteria and complex symmetry of homogeneous linear symbols.
- `Complex.DiskHardySpace.isComplexSymmetric_weightedCompOp_const`,
  `Complex.DiskHardySpace.isComplexSymmetric_compOp_const`:
  complex symmetry of constant-symbol weighted and unweighted composition operators on
  `DiskHardySpace 2`.
-/

public section

open Filter Metric Set Topology
open PaperLib
open scoped ComplexConjugate InnerProductSpace

namespace Complex.DiskHardySpace

/-! ### Section 1: Schwarz Conjugation on `DiskHardySpace` -/

section SchwarzConjugation

/-- Applying the Schwarz involution `conjInvolution p` twice is the identity on
`DiskHardySpace p`. -/
@[simp, grind =]
theorem conjInvolution_conjInvolution (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    conjInvolution p (conjInvolution p f) = f := by
  ext z _
  rw [conjInvolution_apply, conjInvolution_apply, star_star, star_star]

/-- On the Hardy Hilbert space `DiskHardySpace 2`, the Schwarz involution `conjInvolution 2`
($f \mapsto (z \mapsto \overline{f(\bar z)})$) is an antiunitary conjugation
(`InnerProductSpace.IsConjugation`). -/
theorem isConjugation_conjInvolution_two : InnerProductSpace.IsConjugation (conjInvolution 2) :=
  InnerProductSpace.isConjugation_iff.mpr (conjInvolution_conjInvolution 2)

end SchwarzConjugation

/-! ### Section 2: Automorphism Rigidity of Unitary Weighted Composition Operators -/

section UnitaryWeightedComp

/-- If a weighted composition operator `weightedCompOp ψ φ h` on `DiskHardySpace 2` is unitary,
then `ψ` vanishes nowhere on `Metric.ball (0 : ℂ) 1` and `φ` maps `Metric.ball (0 : ℂ) 1`
bijectively onto itself. -/
theorem bijOn_of_unitary_weightedCompOp {ψ φ : ℂ → ℂ} (h : InducesWeightedCompOp ψ φ)
    (hu : weightedCompOp ψ φ h ∈ unitary (DiskHardySpace 2 →L[ℂ] DiskHardySpace 2)) :
    (∀ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0) ∧ BijOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  set W : DiskHardySpace 2 →L[ℂ] DiskHardySpace 2 := weightedCompOp ψ φ h
  obtain ⟨_, hφ, hmaps, _⟩ := (inducesWeightedCompOp_iff ψ φ).mp h
  have hWWa : W * star W = 1 := (Unitary.mem_iff.mp hu).2
  have hadj_inner : ∀ x y : DiskHardySpace 2, ⟪W.adjoint x, W.adjoint y⟫_ℂ = ⟪x, y⟫_ℂ :=
    fun x y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hWWa,
        one_apply_eq_self]
  have hgram : ∀ {z ζ : ℂ}, z ∈ ball (0 : ℂ) 1 → ζ ∈ ball (0 : ℂ) 1 →
      ψ z * starRingEnd ℂ (ψ ζ) * (1 - φ z * starRingEnd ℂ (φ ζ))⁻¹ =
        (1 - z * starRingEnd ℂ ζ)⁻¹ := fun {z ζ} hz hζ ↦ by
    have hi := hadj_inner (reproducingKernel z) (reproducingKernel ζ)
    rw [adjoint_weightedCompOp_reproducingKernel ψ φ h hz,
      adjoint_weightedCompOp_reproducingKernel ψ φ h hζ, inner_smul_left, inner_smul_right,
      Complex.conj_conj, inner_reproducingKernel_reproducingKernel (hmaps hz) (hmaps hζ),
      inner_reproducingKernel_reproducingKernel hz hζ, ← mul_assoc] at hi
    exact hi
  have hnorm_gram : ∀ {z ζ : ℂ}, z ∈ ball (0 : ℂ) 1 → ζ ∈ ball (0 : ℂ) 1 →
      ‖ψ z‖ * ‖ψ ζ‖ / ‖1 - starRingEnd ℂ (φ z) * φ ζ‖ =
        1 / ‖1 - starRingEnd ℂ z * ζ‖ := fun {z ζ} hz hζ ↦ by
    have h1 := congrArg norm (hgram hz hζ)
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_inv, norm_inv, ← div_eq_mul_inv,
      ← one_div] at h1
    have hconj1 : ‖1 - φ z * starRingEnd ℂ (φ ζ)‖ = ‖1 - starRingEnd ℂ (φ z) * φ ζ‖ := by
      rw [← Complex.norm_conj (1 - φ z * starRingEnd ℂ (φ ζ))]
      simp
    have hconj2 : ‖1 - z * starRingEnd ℂ ζ‖ = ‖1 - starRingEnd ℂ z * ζ‖ := by
      rw [← Complex.norm_conj (1 - z * starRingEnd ℂ ζ)]
      simp
    rwa [hconj1, hconj2] at h1
  have hdiag : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      1 - ‖φ z‖ ^ 2 = ‖ψ z‖ ^ 2 * (1 - ‖z‖ ^ 2) := fun {z} hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hφz1 : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hmaps hz)
    have hdz : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1
    have hdφz : 0 < 1 - ‖φ z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hφz1
    have hng := hnorm_gram hz hz
    rw [TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hφz1.le,
      TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hz1.le, ← sq,
      div_eq_div_iff hdφz.ne' hdz.ne', one_mul] at hng
    exact hng.symm
  have hψ_ne : ∀ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0 := fun z hz h0 ↦ by
    have hdφz : 0 < 1 - ‖φ z‖ ^ 2 :=
      TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps hz))
    have hd := hdiag hz
    rw [h0, norm_zero] at hd
    norm_num at hd
    linarith
  refine ⟨hψ_ne, ?_⟩
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hhalf_mem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num [mem_ball_zero_iff]
  refine TauCeti.bijOn_ball_of_pseudoHyperbolicExpr_map_eq hφ hmaps h0_mem hhalf_mem
    (by norm_num) ?_
  have hden_φ : 0 < ‖1 - starRingEnd ℂ (φ (1 / 2)) * φ 0‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp (hmaps h0_mem)).le (mem_ball_zero_iff.mp (hmaps hhalf_mem))
  have hden_0 : 0 < ‖1 - starRingEnd ℂ (1 / 2 : ℂ) * 0‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp h0_mem).le (mem_ball_zero_iff.mp hhalf_mem)
  have hsq_gram : ‖ψ (1 / 2)‖ ^ 2 * ‖ψ 0‖ ^ 2 / ‖1 - starRingEnd ℂ (φ (1 / 2)) * φ 0‖ ^ 2 =
      1 / ‖1 - starRingEnd ℂ (1 / 2 : ℂ) * 0‖ ^ 2 := by
    have hng := congrArg (· ^ 2) (hnorm_gram hhalf_mem h0_mem)
    simpa only [div_pow, mul_pow, one_pow] using hng
  have hp_id : ∀ u v : ℂ, 0 < ‖1 - starRingEnd ℂ v * u‖ →
      1 - TauCeti.pseudoHyperbolicExpr u v ^ 2 =
        (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) / ‖1 - starRingEnd ℂ v * u‖ ^ 2 := fun u v hpos ↦ by
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow,
      one_sub_div (sq_pos_of_pos hpos).ne',
      TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub]
  have hp_eq_sq :
      TauCeti.pseudoHyperbolicExpr (φ 0) (φ (1 / 2)) ^ 2 =
        TauCeti.pseudoHyperbolicExpr 0 (1 / 2) ^ 2 := by
    have hL := hp_id (φ 0) (φ (1 / 2)) hden_φ
    have hR := hp_id 0 (1 / 2) hden_0
    rw [hdiag h0_mem, hdiag hhalf_mem] at hL
    have hprod : (‖ψ 0‖ ^ 2 * (1 - ‖(0 : ℂ)‖ ^ 2)) *
          (‖ψ (1 / 2)‖ ^ 2 * (1 - ‖(1 / 2 : ℂ)‖ ^ 2)) /
          ‖1 - starRingEnd ℂ (φ (1 / 2)) * φ 0‖ ^ 2 =
        (1 - ‖(0 : ℂ)‖ ^ 2) * (1 - ‖(1 / 2 : ℂ)‖ ^ 2) *
          (‖ψ (1 / 2)‖ ^ 2 * ‖ψ 0‖ ^ 2 / ‖1 - starRingEnd ℂ (φ (1 / 2)) * φ 0‖ ^ 2) := by
      ring
    rw [hprod, hsq_gram, mul_one_div] at hL
    linarith
  exact (sq_eq_sq₀ (TauCeti.pseudoHyperbolicExpr_nonneg _ _)
    (TauCeti.pseudoHyperbolicExpr_nonneg _ _)).mp hp_eq_sq

/-- If an unweighted composition operator `compOp 2 hφ hmaps` on `DiskHardySpace 2` is unitary,
then `φ` maps `Metric.ball (0 : ℂ) 1` bijectively onto itself. -/
theorem bijOn_of_unitary_compOp {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hu : compOp 2 hφ hmaps ∈ unitary (DiskHardySpace 2 →L[ℂ] DiskHardySpace 2)) :
    BijOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  rw [← weightedCompOp_one_eq_compOp hφ hmaps] at hu
  exact (bijOn_of_unitary_weightedCompOp _ hu).2

end UnitaryWeightedComp

/-! ### Section 3: Non-Complex-Symmetry for Parabolic Affine Symbols Without Interior Fixed Points
-/

section AffineNoFixedPoint

/-- Holomorphicity of the boundary-fixing affine map `z ↦ (lam : ℂ) * z + (1 - (lam : ℂ))` on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_affine_no_fixedPt (lam : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (lam : ℂ) * z + (1 - (lam : ℂ))) (ball (0 : ℂ) 1) := by
  intro z _
  exact (((differentiableAt_const (lam : ℂ)).mul differentiableAt_id).add
    (differentiableAt_const (1 - (lam : ℂ)))).differentiableWithinAt

/-- For `lam ∈ (0, 1)`, the affine map `z ↦ (lam : ℂ) * z + (1 - (lam : ℂ))` maps
`Metric.ball (0 : ℂ) 1` into itself. -/
theorem mapsTo_affine_no_fixedPt {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    MapsTo (fun z : ℂ ↦ (lam : ℂ) * z + (1 - (lam : ℂ))) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [mem_ball_zero_iff]
  have hsub : (1 : ℂ) - (lam : ℂ) = ((1 - lam : ℝ) : ℂ) := by
    push_cast
    rfl
  calc ‖(lam : ℂ) * z + (1 - (lam : ℂ))‖
      ≤ ‖(lam : ℂ) * z‖ + ‖(1 : ℂ) - (lam : ℂ)‖ := norm_add_le _ _
    _ = lam * ‖z‖ + (1 - lam) := by
        rw [norm_mul, hsub, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0.le,
          Real.norm_of_nonneg (by linarith)]
    _ < lam * 1 + (1 - lam) := by nlinarith
    _ = 1 := by ring

private noncomputable def oneSubPowPoly (n : ℕ) : DiskHardySpace 2 :=
  ∑ j ∈ Finset.range (n + 1), ((-1 : ℂ) ^ j * (n.choose j : ℂ)) • monomial 2 j

private lemma oneSubPowPoly_apply_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    oneSubPowPoly n z = (1 - z) ^ n := by
  have hev : ∀ s : Finset ℕ,
      (∑ j ∈ s, ((-1 : ℂ) ^ j * (n.choose j : ℂ)) • monomial 2 j) z =
        ∑ j ∈ s, (-1 : ℂ) ^ j * (n.choose j : ℂ) * z ^ j := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_apply]
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_apply, smul_apply, monomial_apply_of_mem a hz, ih]
  rw [oneSubPowPoly, hev, show (1 - z : ℂ) = -z + 1 by ring, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, neg_eq_neg_one_mul z, mul_pow]
  ring

private lemma eq_zero_of_adjoint_compOp_affine_eq_smul {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hφ : DifferentiableOn ℂ (fun z : ℂ ↦ (lam : ℂ) * z + (1 - (lam : ℂ))) (ball (0 : ℂ) 1))
    (hmaps : MapsTo (fun z : ℂ ↦ (lam : ℂ) * z + (1 - (lam : ℂ)))
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {g : DiskHardySpace 2} (hg_adj : (compOp 2 hφ hmaps).adjoint g = (lam : ℂ) • g) :
    g = 0 := by
  set T : DiskHardySpace 2 →L[ℂ] DiskHardySpace 2 := compOp 2 hφ hmaps
  have hTp : ∀ n : ℕ, T (oneSubPowPoly n) = (lam : ℂ) ^ n • oneSubPowPoly n := fun n ↦ by
    ext z hz
    rw [compOp_apply_of_mem 2 hφ hmaps _ hz, smul_apply, oneSubPowPoly_apply_of_mem n (hmaps hz),
      oneSubPowPoly_apply_of_mem n hz, ← mul_pow]
    congr 1
    ring
  have horth : ∀ n : ℕ, n ≠ 1 → ⟪oneSubPowPoly n, g⟫_ℂ = 0 := fun n hn ↦ by
    have hpair : (lam : ℂ) * ⟪g, oneSubPowPoly n⟫_ℂ =
        (lam : ℂ) ^ n * ⟪g, oneSubPowPoly n⟫_ℂ := by
      calc (lam : ℂ) * ⟪g, oneSubPowPoly n⟫_ℂ
          = ⟪(lam : ℂ) • g, oneSubPowPoly n⟫_ℂ := by rw [inner_smul_left, Complex.conj_ofReal]
        _ = ⟪T.adjoint g, oneSubPowPoly n⟫_ℂ := by rw [hg_adj]
        _ = ⟪g, T (oneSubPowPoly n)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left T _ g
        _ = (lam : ℂ) ^ n * ⟪g, oneSubPowPoly n⟫_ℂ := by rw [hTp n, inner_smul_right]
    have hne_lam : (lam : ℂ) - (lam : ℂ) ^ n ≠ 0 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [pow_zero]
        linarith
      · linarith [pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega : 1 < n), pow_one lam]
    have hzero : ⟪g, oneSubPowPoly n⟫_ℂ = 0 :=
      (mul_eq_zero.mp (show ((lam : ℂ) - (lam : ℂ) ^ n) * ⟪g, oneSubPowPoly n⟫_ℂ = 0 by
        linear_combination hpair)).resolve_left hne_lam
    rw [← inner_conj_symm, hzero, map_zero]
  have hmon_decomp : ∀ k : ℕ, monomial 2 k =
      ∑ n ∈ Finset.range (k + 1), ((-1 : ℂ) ^ n * (k.choose n : ℂ)) • oneSubPowPoly n :=
    fun k ↦ by
      ext z hz
      have hev : ∀ s : Finset ℕ,
          (∑ n ∈ s, ((-1 : ℂ) ^ n * (k.choose n : ℂ)) • oneSubPowPoly n) z =
            ∑ n ∈ s, (-1 : ℂ) ^ n * (k.choose n : ℂ) * (1 - z) ^ n := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_apply]
        | cons a s _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons, add_apply, smul_apply,
            oneSubPowPoly_apply_of_mem a hz, ih]
      rw [monomial_apply_of_mem k hz, hev, show z = -(1 - z) + 1 by ring, add_pow]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul (1 - z), mul_pow]
      ring
  set c₁ : ℂ := -⟪oneSubPowPoly 1, g⟫_ℂ
  have hcoeff : ∀ k : ℕ, taylorCoeffCLM 2 k g = (k : ℂ) * c₁ := fun k ↦ by
    rw [← hilbertBasisMonomial_repr, HilbertBasis.repr_apply_apply, hilbertBasisMonomial_apply,
      hmon_decomp k, sum_inner]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [horth 0 (by omega)]
    · rw [Finset.sum_eq_single 1]
      · rw [inner_smul_left]
        simp [c₁]
      · intro n _ hn1
        rw [inner_smul_left, horth n hn1, mul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega : 1 < k + 1)) hnot
  have hc₁_zero : c₁ = 0 := by
    by_contra hc₁_ne
    have hc₁_pos : 0 < ‖c₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc₁_ne)
    have hlim := (parseval_diskHardySpace_two g).summable.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (‖c₁‖ ^ 2) hc₁_pos
    set m : ℕ := max N 1
    have hm_lt := hN m (le_max_left N 1)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right N 1
    have hm_ge : ‖c₁‖ ^ 2 ≤ ‖taylorCoeffCLM 2 m g‖ ^ 2 := by
      rw [hcoeff m, norm_mul, Complex.norm_natCast, mul_pow]
      calc ‖c₁‖ ^ 2 = 1 ^ 2 * ‖c₁‖ ^ 2 := by ring
        _ ≤ (m : ℝ) ^ 2 * ‖c₁‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hm1 2) (sq_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hm_lt
    linarith
  exact ext_of_taylorCoeffCLM_eq fun k ↦ by simp [hcoeff k, hc₁_zero]

/-- For `0 < lam < 1`, the composition operator on `DiskHardySpace 2` induced by the
boundary-fixing affine map `φ(z) = lam * z + (1 - lam)` is not complex symmetric. -/
theorem not_isComplexSymmetric_compOp_affine_no_fixedPt {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1)
    (hφ : DifferentiableOn ℂ (fun z : ℂ ↦ (lam : ℂ) * z + (1 - (lam : ℂ)))
      (ball (0 : ℂ) 1) := differentiableOn_affine_no_fixedPt lam)
    (hmaps : MapsTo (fun z : ℂ ↦ (lam : ℂ) * z + (1 - (lam : ℂ)))
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := mapsTo_affine_no_fixedPt h0 h1) :
    ¬ (compOp 2 hφ hmaps).IsComplexSymmetric := by
  set T : DiskHardySpace 2 →L[ℂ] DiskHardySpace 2 := compOp 2 hφ hmaps
  intro hCS_ex
  obtain ⟨C, hC, hCS⟩ := ContinuousLinearMap.isComplexSymmetric_iff.mp hCS_ex
  set h₁ : DiskHardySpace 2 := monomial 2 0 - monomial 2 1
  have hh₁_ne : h₁ ≠ 0 := fun hzero ↦ by
    have ht := congrArg (taylorCoeffCLM 2 0) hzero
    simp [h₁, taylorCoeffCLM_monomial] at ht
  have hh₁_eig : T h₁ = (lam : ℂ) • h₁ := by
    ext z hz
    rw [compOp_apply_of_mem 2 hφ hmaps h₁ hz, smul_apply, sub_apply, sub_apply,
      monomial_apply_of_mem 0 (hmaps hz), monomial_apply_of_mem 1 (hmaps hz),
      monomial_apply_of_mem 0 hz, monomial_apply_of_mem 1 hz]
    ring
  have hCh₁_adj : T.adjoint (C h₁) = (lam : ℂ) • C h₁ := by
    have hadj := (hCS.apply_eq_smul_iff hC (lam : ℂ) h₁).mp hh₁_eig
    rwa [Complex.conj_ofReal] at hadj
  have hCh₁_zero : C h₁ = 0 :=
    eq_zero_of_adjoint_compOp_affine_eq_smul h0 h1 hφ hmaps hCh₁_adj
  exact hh₁_ne (C.injective (hCh₁_zero.trans (map_zero C).symm))

/-- For `0 < lam < 1` and any nonzero scalar `c : ℂ`, the scaled composition operator
`c • compOp 2 hφ hmaps` for `φ(z) = lam * z + (1 - lam)` is not complex symmetric on
`DiskHardySpace 2`. -/
theorem not_isComplexSymmetric_smul_compOp_affine_no_fixedPt {lam : ℝ} {c : ℂ}
    (h0 : 0 < lam) (h1 : lam < 1) (hc : c ≠ 0)
    (hφ : DifferentiableOn ℂ (fun z : ℂ ↦ (lam : ℂ) * z + (1 - (lam : ℂ)))
      (ball (0 : ℂ) 1) := differentiableOn_affine_no_fixedPt lam)
    (hmaps : MapsTo (fun z : ℂ ↦ (lam : ℂ) * z + (1 - (lam : ℂ)))
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := mapsTo_affine_no_fixedPt h0 h1) :
    ¬ (c • compOp 2 hφ hmaps).IsComplexSymmetric := by
  intro hCS
  have hCS' := hCS.smul c⁻¹
  rw [inv_smul_smul₀ hc] at hCS'
  exact not_isComplexSymmetric_compOp_affine_no_fixedPt h0 h1 hφ hmaps hCS'

end AffineNoFixedPoint

/-! ### Section 4: Garcia--Hammond $J$-Symmetry Criteria on `DiskHardySpace 2` -/

section GarciaHammondSymmetry

/-- A weighted composition operator `weightedCompOp ψ φ h` on `DiskHardySpace 2` is symmetric with
respect to the Schwarz conjugation `conjInvolution 2` if and only if
`ψ z * (1 - φ u * z) = ψ u * (1 - u * φ z)` for all `u, z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isCSymmetric_conjInvolution_weightedCompOp_iff {ψ φ : ℂ → ℂ}
    (h : InducesWeightedCompOp ψ φ) :
    ContinuousLinearMap.IsCSymmetric (conjInvolution 2) (weightedCompOp ψ φ h) ↔
      ∀ u ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
        ψ z * (1 - φ u * z) = ψ u * (1 - u * φ z) := by
  set W : DiskHardySpace 2 →L[ℂ] DiskHardySpace 2 := weightedCompOp ψ φ h
  obtain ⟨_, _, hmaps, _⟩ := (inducesWeightedCompOp_iff ψ φ).mp h
  rw [isConjugation_conjInvolution_two.isCSymmetric_iff_intertwine]
  have hker_eval : ∀ {u z : ℂ}, u ∈ ball (0 : ℂ) 1 → z ∈ ball (0 : ℂ) 1 →
      (W (conjInvolution 2 (reproducingKernel u)) z =
          conjInvolution 2 (W.adjoint (reproducingKernel u)) z ↔
        ψ z * (1 - φ u * z) = ψ u * (1 - u * φ z)) := fun {u z} hu hz ↦ by
    have hsu : star u ∈ ball (0 : ℂ) 1 := by simpa [mem_ball, dist_zero_right] using hu
    have hφu : φ u ∈ ball (0 : ℂ) 1 := hmaps hu
    have hsφu : star (φ u) ∈ ball (0 : ℂ) 1 := by simpa [mem_ball, dist_zero_right] using hφu
    have hφz : φ z ∈ ball (0 : ℂ) 1 := hmaps hz
    have hden₁ : 1 - u * φ z ≠ 0 := by
      simpa using TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hφz hsu
    have hden₂ : 1 - φ u * z ≠ 0 := by
      simpa using TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hsφu
    rw [conjInvolution_reproducingKernel, weightedCompOp_apply_of_mem ψ φ h _ hz,
      reproducingKernel_apply_of_mem hsu hφz, adjoint_weightedCompOp_reproducingKernel ψ φ h hu,
      map_smulₛₗ, Complex.conj_conj, conjInvolution_reproducingKernel, smul_apply,
      reproducingKernel_apply_of_mem hsφu hz]
    simp only [Complex.star_def, Complex.conj_conj, ← div_eq_mul_inv]
    exact div_eq_div_iff hden₁ hden₂
  refine ⟨fun hCS u hu z hz ↦ (hker_eval hu hz).mp (congrArg (· z) (hCS (reproducingKernel u))),
    fun hcond f ↦ ?_⟩
  set L₁ : DiskHardySpace 2 →ₛₗ[starRingEnd ℂ] DiskHardySpace 2 :=
    W.toLinearMap ∘ₛₗ (conjInvolution 2).toLinearMap
  set L₂ : DiskHardySpace 2 →ₛₗ[starRingEnd ℂ] DiskHardySpace 2 :=
    (conjInvolution 2).toLinearMap ∘ₛₗ W.adjoint.toLinearMap
  have hspan_le : Submodule.span ℂ (reproducingKernel '' ball (0 : ℂ) 1) ≤
      LinearMap.eqLocus L₁ L₂ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    change W (conjInvolution 2 (reproducingKernel u)) =
      conjInvolution 2 (W.adjoint (reproducingKernel u))
    ext z hz
    exact (hker_eval hu hz).mpr (hcond u hu z hz)
  have hclosed : IsClosed (LinearMap.eqLocus L₁ L₂ : Set (DiskHardySpace 2)) :=
    isClosed_eq (W.continuous.comp (conjInvolution 2).continuous)
      ((conjInvolution 2).continuous.comp W.adjoint.continuous)
  have htop : closure (LinearMap.eqLocus L₁ L₂ : Set (DiskHardySpace 2)) = univ :=
    dense_iff_closure_eq.mp (dense_span_reproducingKernel.mono hspan_le)
  rw [hclosed.closure_eq] at htop
  have hf_set : f ∈ (LinearMap.eqLocus L₁ L₂ : Set (DiskHardySpace 2)) := by
    rw [htop]
    exact mem_univ f
  exact SetLike.mem_coe.mp hf_set

/-- An unweighted composition operator `compOp 2 hφ hmaps` on `DiskHardySpace 2` is symmetric with
respect to `conjInvolution 2` if and only if `φ u * z = u * φ z` for all
`u, z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isCSymmetric_conjInvolution_compOp_iff {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ContinuousLinearMap.IsCSymmetric (conjInvolution 2) (compOp 2 hφ hmaps) ↔
      ∀ u ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1, φ u * z = u * φ z := by
  rw [← weightedCompOp_one_eq_compOp hφ hmaps, isCSymmetric_conjInvolution_weightedCompOp_iff]
  refine forall₂_congr fun u _ ↦ forall₂_congr fun z _ ↦ ?_
  simp only [one_mul]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-- Every homogeneous linear self-map `z ↦ a * z` of `Metric.ball (0 : ℂ) 1` induces a
`conjInvolution 2`-symmetric composition operator on `DiskHardySpace 2`. -/
theorem isCSymmetric_conjInvolution_compOp_mul_left {a : ℂ}
    (hφ : DifferentiableOn ℂ (fun z : ℂ ↦ a * z) (ball (0 : ℂ) 1))
    (hmaps : MapsTo (fun z : ℂ ↦ a * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ContinuousLinearMap.IsCSymmetric (conjInvolution 2) (compOp 2 hφ hmaps) := by
  rw [isCSymmetric_conjInvolution_compOp_iff]
  intro u _ z _
  ring

/-- Every homogeneous linear self-map `z ↦ a * z` of `Metric.ball (0 : ℂ) 1` induces a complex
symmetric composition operator on `DiskHardySpace 2`. -/
theorem isComplexSymmetric_compOp_mul_left {a : ℂ}
    (hφ : DifferentiableOn ℂ (fun z : ℂ ↦ a * z) (ball (0 : ℂ) 1))
    (hmaps : MapsTo (fun z : ℂ ↦ a * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    (compOp 2 hφ hmaps).IsComplexSymmetric :=
  ContinuousLinearMap.isComplexSymmetric_iff.mpr
    ⟨conjInvolution 2, isConjugation_conjInvolution_two,
      isCSymmetric_conjInvolution_compOp_mul_left hφ hmaps⟩

end GarciaHammondSymmetry

/-! ### Section 5: Complex Symmetry of Constant-Symbol Weighted Composition Operators -/

section ConstantSymbolSymmetry

/-- Every bounded weighted composition operator `weightedCompOp ψ (fun _ ↦ α) h` on
`DiskHardySpace 2` with constant symbol `fun _ ↦ α` has at-most-one-dimensional range and is
therefore complex symmetric. -/
theorem isComplexSymmetric_weightedCompOp_const {ψ : ℂ → ℂ} {α : ℂ}
    (h : InducesWeightedCompOp ψ (fun _ ↦ α)) :
    (weightedCompOp ψ (fun _ ↦ α) h).IsComplexSymmetric := by
  obtain ⟨_, _, hmaps, _⟩ := (inducesWeightedCompOp_iff ψ (fun _ ↦ α)).mp h
  have hα : α ∈ ball (0 : ℂ) 1 := hmaps (mem_ball_self zero_lt_one)
  set v : DiskHardySpace 2 := weightedCompOp ψ (fun _ ↦ α) h (monomial 2 0)
  refine ContinuousLinearMap.isComplexSymmetric_of_forall_exists_eq_smul (v := v) fun f ↦
    ⟨f α, ?_⟩
  ext z hz
  rw [weightedCompOp_apply_of_mem ψ (fun _ ↦ α) h f hz, smul_apply,
    weightedCompOp_apply_of_mem ψ (fun _ ↦ α) h (monomial 2 0) hz,
    monomial_apply_of_mem 0 hα, pow_zero, mul_one, mul_comm]

/-- Every unweighted composition operator `compOp 2 hφ hmaps` on `DiskHardySpace 2` with constant
symbol `fun _ ↦ α` is complex symmetric. -/
theorem isComplexSymmetric_compOp_const {α : ℂ}
    (hφ : DifferentiableOn ℂ (fun _ : ℂ ↦ α) (ball (0 : ℂ) 1))
    (hmaps : MapsTo (fun _ : ℂ ↦ α) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    (compOp 2 hφ hmaps).IsComplexSymmetric := by
  rw [← weightedCompOp_one_eq_compOp hφ hmaps]
  exact isComplexSymmetric_weightedCompOp_const _

end ConstantSymbolSymmetry

end Complex.DiskHardySpace
