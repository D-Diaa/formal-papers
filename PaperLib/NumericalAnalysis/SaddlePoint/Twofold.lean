module

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import PaperLib.NumericalAnalysis.SaddlePoint.Malkus

import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi

/-!
# Twofold Saddle-Point Inf–Sup Equivalence and Tensor-Product Couplings

Hilbert-space and matrix-algebraic theory for Type-1 twofold saddle-point problems and
tensor-product constraint couplings:
1. **Howell–Walkington Hilbert-space twofold inf–sup equivalence**
   (`ContinuousLinearMap.twofoldConstraint`): joint constraint `(v, (q, μ)) ↦ b v q + c v μ` on
   `V × WithLp 2 (Q × L)`, kernel intersection, exact-constant kernel restriction, quantitative
   converse assembly, and three-way equivalences.
2. **Nonsymmetric Type-1 twofold saddle-point matrices and weighted algebraic inf–sup**
   (`Matrix.twofoldSaddleMatrix`, `Matrix.scaledTwofoldSaddleMatrix`,
   `Matrix.SatisfiesWeightedInfSupOn`, `Matrix.SatisfiesWeightedInfSup`): nonsingularity and
   unique solvability under joint-kernel coercivity without symmetry of `A`, bounded-above `sSup`
   ratio characterization, isometric bridge to `ContinuousLinearMap.SatisfiesInfSupWith`,
   equivalence with `Matrix.HasFullRowRank` and `Matrix.algInfSup`, and weighted matrix
   Howell–Walkington equivalences.
3. **Kronecker and stacked Kronecker inf–sup transfer** (`Matrix.stackedRows`,
   `Matrix.stackedKronecker`): product-constant transfer on `ker (C ⊗ₖ Ξᵀ)` and multi-block
   stacked Kronecker full-row-rank / quantitative inf–sup transfer.
4. **Witnesses and sharpness counterexamples** on `Fin 3` and `Fin 2`.

## Main declarations

- `ContinuousLinearMap`: `twofoldConstraint`, `ker_twofoldConstraint`,
  `satisfiesInfSupWith_twofoldConstraint_comm`,
  `satisfiesInfSupWith_split_left_of_twofoldConstraint`,
  `satisfiesInfSupWith_split_right_of_twofoldConstraint`,
  `satisfiesInfSupWith_twofoldConstraint_of_split_left`,
  `satisfiesInfSupWith_twofoldConstraint_of_split_right`,
  `exists_satisfiesInfSupWith_twofoldConstraint_iff_left`,
  `exists_satisfiesInfSupWith_twofoldConstraint_iff_right`,
  `exists_satisfiesInfSupWith_split_left_iff_right`.
- `Matrix`: `twofoldSaddleMatrix`, `scaledTwofoldSaddleMatrix`,
  `scaledTwofoldSaddleMatrix_mulVec_eq_zero_iff`, `isUnit_scaledTwofoldSaddleMatrix`,
  `isUnit_twofoldSaddleMatrix`, `existsUnique_scaledTwofoldSaddleMatrix_mulVec`,
  `existsUnique_twofoldSaddleMatrix_mulVec`, `SatisfiesWeightedInfSupOn`,
  `SatisfiesWeightedInfSup`, `weightedInfSupRatioSet`, `bddAbove_weightedInfSupRatioSet`,
  `satisfiesWeightedInfSupOn_iff_sSup`, `weightedSpaceEquiv`, `weightedMatrixBilinear`,
  `satisfiesWeightedInfSupOn_iff_satisfiesInfSupWith`,
  `satisfiesWeightedInfSup_iff_satisfiesInfSupWith`, `satisfiesWeightedInfSup_algInfSup`,
  `exists_satisfiesWeightedInfSup_iff_hasFullRowRank`, `satisfiesWeightedInfSup_iff_le_algInfSup`,
  `posDef_fromBlocks_zero`, `satisfiesWeightedInfSup_split_left_of_fromRows`,
  `satisfiesWeightedInfSup_split_right_of_fromRows`,
  `exists_satisfiesWeightedInfSup_fromRows_iff_left`,
  `exists_satisfiesWeightedInfSup_fromRows_iff_right`,
  `fromRows_hasFullRowRank_iff_weightedInfSup_left`,
  `fromRows_hasFullRowRank_iff_weightedInfSup_right`, `weightedInfSup_split_left_iff_right`,
  `satisfiesWeightedInfSupOn_kronecker_ker`, `satisfiesWeightedInfSup_kronecker`,
  `HasFullRowRank.kronecker_transpose`, `stackedRows`, `stackedKronecker`,
  `HasFullRowRank.stackedKronecker`, `satisfiesWeightedInfSup_stackedKronecker`,
  `satisfiesWeightedInfSup_stackedKronecker_of_nonempty`,
  `exists_twofoldSaddleMatrix_nonsymm_witness_fin_three`,
  `exists_twofoldSaddleMatrix_kernel_sharpness_fin_two`,
  `exists_stackedKronecker_witness_and_counterexample_fin_two`.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace Matrix MatrixOrder Kronecker

/-! ### 1. Hilbert-Space Howell–Walkington Twofold Inf–Sup Equivalence -/

namespace ContinuousLinearMap

section TwofoldSeminormed

variable {V Q L : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup Q] [NormedSpace ℝ Q] [SeminormedAddCommGroup L] [NormedSpace ℝ L]

/-- Joint twofold constraint `(v, (q, μ)) ↦ b v q + c v μ` on `V × WithLp 2 (Q × L)`. -/
noncomputable def twofoldConstraint (b : V →L[ℝ] Q →L[ℝ] ℝ) (c : V →L[ℝ] L →L[ℝ] ℝ) :
    V →L[ℝ] WithLp 2 (Q × L) →L[ℝ] ℝ :=
  b.bilinearComp (.id ℝ V) (WithLp.fstL 2 ℝ Q L) + c.bilinearComp (.id ℝ V) (WithLp.sndL 2 ℝ Q L)

/-- Definitional unfolding of `ContinuousLinearMap.twofoldConstraint`. -/
theorem twofoldConstraint_def (b : V →L[ℝ] Q →L[ℝ] ℝ) (c : V →L[ℝ] L →L[ℝ] ℝ) :
    twofoldConstraint b c =
      b.bilinearComp (.id ℝ V) (WithLp.fstL 2 ℝ Q L) +
        c.bilinearComp (.id ℝ V) (WithLp.sndL 2 ℝ Q L) := by rfl

@[simp, grind =]
theorem twofoldConstraint_apply (b : V →L[ℝ] Q →L[ℝ] ℝ) (c : V →L[ℝ] L →L[ℝ] ℝ)
    (v : V) (ql : WithLp 2 (Q × L)) :
    twofoldConstraint b c v ql = b v ql.fst + c v ql.snd := by rfl

/-- The primal kernel of `twofoldConstraint b c` is `b.ker ⊓ c.ker`. -/
theorem ker_twofoldConstraint (b : V →L[ℝ] Q →L[ℝ] ℝ) (c : V →L[ℝ] L →L[ℝ] ℝ) :
    (twofoldConstraint b c).ker = b.ker ⊓ c.ker := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_inf, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.ext_iff, zero_apply, twofoldConstraint_apply]
  refine ⟨fun h ↦ ⟨fun q ↦ ?_, fun μ ↦ ?_⟩, fun ⟨hb, hc⟩ ql ↦ by rw [hb, hc, add_zero]⟩
  · simpa using h (WithLp.toLp 2 (q, (0 : L)))
  · simpa using h (WithLp.toLp 2 ((0 : Q), μ))

private lemma satisfiesInfSupWith_twofoldConstraint_symm
    {b : V →L[ℝ] Q →L[ℝ] ℝ} {c : V →L[ℝ] L →L[ℝ] ℝ} {β : ℝ}
    (h : (twofoldConstraint b c).flip.SatisfiesInfSupWith β) :
    (twofoldConstraint c b).flip.SatisfiesInfSupWith β := by
  rw [satisfiesInfSupWith_iff]
  refine ⟨h.pos, fun lq ↦ ?_⟩
  let ql : WithLp 2 (Q × L) := LinearIsometryEquiv.withLpProdComm 2 ℝ L Q lq
  have hflip : (twofoldConstraint c b).flip lq = (twofoldConstraint b c).flip ql := by
    ext v
    simp only [flip_apply, twofoldConstraint_apply, ql, LinearIsometryEquiv.withLpProdComm_apply,
      WithLp.toLp_fst, WithLp.toLp_snd]
    exact add_comm _ _
  rw [hflip, ← (LinearIsometryEquiv.withLpProdComm 2 ℝ L Q).norm_map lq]
  exact h.mul_norm_le ql

/-- Swapping `(b, c)` to `(c, b)` preserves `SatisfiesInfSupWith` with the same constant `β`. -/
theorem satisfiesInfSupWith_twofoldConstraint_comm
    {b : V →L[ℝ] Q →L[ℝ] ℝ} {c : V →L[ℝ] L →L[ℝ] ℝ} {β : ℝ} :
    (twofoldConstraint b c).flip.SatisfiesInfSupWith β ↔
      (twofoldConstraint c b).flip.SatisfiesInfSupWith β :=
  ⟨satisfiesInfSupWith_twofoldConstraint_symm, satisfiesInfSupWith_twofoldConstraint_symm⟩

/-- Joint inf–sup stability of `twofoldConstraint b c` implies inf–sup stability of `b` with `β`. -/
theorem satisfiesInfSupWith_left_of_twofoldConstraint
    {b : V →L[ℝ] Q →L[ℝ] ℝ} {c : V →L[ℝ] L →L[ℝ] ℝ} {β : ℝ}
    (hbc : (twofoldConstraint b c).flip.SatisfiesInfSupWith β) :
    b.flip.SatisfiesInfSupWith β := by
  rw [satisfiesInfSupWith_iff]
  refine ⟨hbc.pos, fun q ↦ ?_⟩
  have hflip : (twofoldConstraint b c).flip (WithLp.toLp 2 (q, (0 : L))) = b.flip q := by
    ext v; simp
  simpa [hflip] using hbc.mul_norm_le (WithLp.toLp 2 (q, (0 : L)))

/-- Joint inf–sup stability of `twofoldConstraint b c` implies inf–sup stability of `c` with `β`. -/
theorem satisfiesInfSupWith_right_of_twofoldConstraint
    {b : V →L[ℝ] Q →L[ℝ] ℝ} {c : V →L[ℝ] L →L[ℝ] ℝ} {β : ℝ}
    (hbc : (twofoldConstraint b c).flip.SatisfiesInfSupWith β) :
    c.flip.SatisfiesInfSupWith β :=
  satisfiesInfSupWith_left_of_twofoldConstraint (satisfiesInfSupWith_twofoldConstraint_comm.mp hbc)

/-- **Howell–Walkington Converse Assembly (Left Split → Joint):** if `b.flip` satisfies inf–sup
with `β₁` and `c` on `b.ker` satisfies inf–sup with `β₂`, then `(twofoldConstraint b c).flip`
satisfies joint inf–sup with `β₁ * β₂ / √((β₂ + ‖c‖)² + β₁²)`. -/
theorem satisfiesInfSupWith_twofoldConstraint_of_split_left
    {b : V →L[ℝ] Q →L[ℝ] ℝ} {c : V →L[ℝ] L →L[ℝ] ℝ} {β₁ β₂ : ℝ}
    (hb : b.flip.SatisfiesInfSupWith β₁)
    (hc : (c.bilinearComp b.ker.subtypeL (.id ℝ L)).flip.SatisfiesInfSupWith β₂) :
    (twofoldConstraint b c).flip.SatisfiesInfSupWith
      (β₁ * β₂ / Real.sqrt ((β₂ + ‖c‖) ^ 2 + β₁ ^ 2)) := by
  have hβ₁ : 0 < β₁ := hb.pos
  have hβ₂ : 0 < β₂ := hc.pos
  have hrad : 0 < (β₂ + ‖c‖) ^ 2 + β₁ ^ 2 := by positivity
  have hden : 0 < Real.sqrt ((β₂ + ‖c‖) ^ 2 + β₁ ^ 2) := Real.sqrt_pos.mpr hrad
  rw [satisfiesInfSupWith_iff]
  refine ⟨div_pos (mul_pos hβ₁ hβ₂) hden, fun ql ↦ ?_⟩
  let f : V →L[ℝ] ℝ := (twofoldConstraint b c).flip ql
  let cK := (c.bilinearComp b.ker.subtypeL (.id ℝ L)).flip
  have hcK_le : ‖cK ql.snd‖ ≤ ‖f‖ := (cK ql.snd).opNorm_le_bound (norm_nonneg f) fun w ↦ by
    have hk : b w.1 = 0 := w.2
    have hval : cK ql.snd w = f w.1 := by
      change c w.1 ql.snd = b w.1 ql.fst + c w.1 ql.snd; simp [hk]
    rw [hval]; exact f.le_opNorm w.1
  have hμ : β₂ * ‖ql.snd‖ ≤ ‖f‖ := (hc.mul_norm_le ql.snd).trans hcK_le
  have hb_le : ‖b.flip ql.fst‖ ≤ ‖f‖ + ‖c‖ * ‖ql.snd‖ :=
    (b.flip ql.fst).opNorm_le_bound (by positivity) fun v ↦ by
      have hsub : b v ql.fst = f v - c v ql.snd := by
        change b v ql.fst = (b v ql.fst + c v ql.snd) - c v ql.snd; ring
      calc ‖b.flip ql.fst v‖ = ‖f v - c v ql.snd‖ := by change ‖b v ql.fst‖ = _; rw [hsub]
        _ ≤ ‖f‖ * ‖v‖ + ‖c‖ * ‖v‖ * ‖ql.snd‖ :=
            (norm_sub_le _ _).trans (add_le_add (f.le_opNorm v) (c.le_opNorm₂ v ql.snd))
        _ = (‖f‖ + ‖c‖ * ‖ql.snd‖) * ‖v‖ := by ring
  have hq_prod : (β₁ * β₂) * ‖ql.fst‖ ≤ (β₂ + ‖c‖) * ‖f‖ := by
    have hq2 := mul_le_mul_of_nonneg_left ((hb.mul_norm_le ql.fst).trans hb_le) hβ₂.le
    nlinarith [mul_le_mul_of_nonneg_left hμ (norm_nonneg c)]
  have hμ_prod : (β₁ * β₂) * ‖ql.snd‖ ≤ β₁ * ‖f‖ := by
    linarith [mul_le_mul_of_nonneg_left hμ hβ₁.le]
  have hsq : ((β₁ * β₂) * ‖ql‖) ^ 2 ≤ (Real.sqrt ((β₂ + ‖c‖) ^ 2 + β₁ ^ 2) * ‖f‖) ^ 2 := by
    have hq_sq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hq_prod
    have hμ_sq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hμ_prod
    rw [mul_pow, mul_pow, mul_pow, WithLp.prod_norm_sq_eq_of_L2, Real.sq_sqrt hrad.le]; nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  linarith [(sq_le_sq₀ (by positivity) (by positivity)).mp hsq]

/-- **Howell–Walkington Converse Assembly (Right Split → Joint):** symmetric converse with constant
`β₂ * β₁ / √((β₁ + ‖b‖)² + β₂²)`. -/
theorem satisfiesInfSupWith_twofoldConstraint_of_split_right
    {b : V →L[ℝ] Q →L[ℝ] ℝ} {c : V →L[ℝ] L →L[ℝ] ℝ} {β₁ β₂ : ℝ}
    (hb : (b.bilinearComp c.ker.subtypeL (.id ℝ Q)).flip.SatisfiesInfSupWith β₁)
    (hc : c.flip.SatisfiesInfSupWith β₂) :
    (twofoldConstraint b c).flip.SatisfiesInfSupWith
      (β₂ * β₁ / Real.sqrt ((β₁ + ‖b‖) ^ 2 + β₂ ^ 2)) :=
  satisfiesInfSupWith_twofoldConstraint_comm.mpr
    (satisfiesInfSupWith_twofoldConstraint_of_split_left hc hb)

end TwofoldSeminormed

section TwofoldHilbert

/-- **Howell–Walkington Kernel Restriction (Left):** on complete real inner product spaces `V` and
`Q`, joint inf–sup stability with `β` implies inf–sup stability of `c` on `b.ker` with `β`. -/
theorem satisfiesInfSupWith_ker_left_of_twofoldConstraint
    {V Q L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [SeminormedAddCommGroup L] [NormedSpace ℝ L]
    {b : V →L[ℝ] Q →L[ℝ] ℝ} {c : V →L[ℝ] L →L[ℝ] ℝ} {β : ℝ}
    (hbc : (twofoldConstraint b c).flip.SatisfiesInfSupWith β) :
    (c.bilinearComp b.ker.subtypeL (.id ℝ L)).flip.SatisfiesInfSupWith β := by
  have hb := satisfiesInfSupWith_left_of_twofoldConstraint hbc
  have : CompleteSpace b.ker := b.isClosed_ker.completeSpace_coe
  have ha : ∀ v ∈ b.ker, (1 : ℝ) * ‖v‖ ^ 2 ≤ innerSL ℝ v v := fun v _ ↦ by
    rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  rw [satisfiesInfSupWith_iff]
  refine ⟨hbc.pos, fun μ ↦ ?_⟩
  let f_μ : StrongDual ℝ V := (c.flip μ).comp (b.ker.starProjection - .id ℝ V)
  let z : V := brezziPrimal (innerSL ℝ) b zero_lt_one ha hb f_μ 0
  let q_μ : Q := brezziMultiplier (innerSL ℝ) b zero_lt_one ha hb f_μ 0
  have hz_ker : z ∈ b.ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; ext q
    exact brezziConstraint_eq (innerSL ℝ) b zero_lt_one ha hb f_μ 0 q
  have hz_zero : z = 0 := by
    have heq := brezziPrimal_eq (innerSL ℝ) b zero_lt_one ha hb f_μ 0 z
    have hbz : b z q_μ = 0 := by have hk : b z = 0 := hz_ker; simp [hk]
    have hf_z : f_μ z = 0 := by simp [f_μ, b.ker.starProjection_eq_self_iff.mpr hz_ker]
    rw [innerSL_apply_apply] at heq; change ⟪z, z⟫_ℝ + b z q_μ = f_μ z at heq
    rw [hbz, add_zero, hf_z] at heq; exact inner_self_eq_zero.mp heq
  have hdecomp (v : V) : b v q_μ + c v μ = c (b.ker.starProjection v) μ := by
    have heq := brezziPrimal_eq (innerSL ℝ) b zero_lt_one ha hb f_μ 0 v
    rw [innerSL_apply_apply] at heq
    simp only [f_μ, comp_apply, sub_apply, id_apply, flip_apply, map_sub] at heq
    change ⟪z, v⟫_ℝ + b v q_μ = c (b.ker.starProjection v) μ - c v μ at heq
    rw [hz_zero, inner_zero_left, zero_add] at heq; linarith
  let ql : WithLp 2 (Q × L) := WithLp.toLp 2 (q_μ, μ)
  have hμ_le : ‖μ‖ ≤ ‖ql‖ := (sq_le_sq₀ (norm_nonneg μ) (norm_nonneg ql)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖μ‖ ^ 2 ≤ ‖q_μ‖ ^ 2 + ‖μ‖ ^ 2
    nlinarith [sq_nonneg ‖q_μ‖]
  let cK := (c.bilinearComp b.ker.subtypeL (.id ℝ L)).flip
  have hql_le : ‖(twofoldConstraint b c).flip ql‖ ≤ ‖cK μ‖ :=
    ((twofoldConstraint b c).flip ql).opNorm_le_bound (norm_nonneg (cK μ)) fun v ↦ by
      let w : b.ker := ⟨b.ker.starProjection v, b.ker.starProjection_apply_mem v⟩
      have hval : ((twofoldConstraint b c).flip ql) v = cK μ w := hdecomp v
      calc ‖((twofoldConstraint b c).flip ql) v‖ = ‖cK μ w‖ := by rw [hval]
        _ ≤ ‖cK μ‖ * ‖v‖ := ((cK μ).le_opNorm w).trans
            (mul_le_mul_of_nonneg_left (b.ker.norm_starProjection_apply_le v) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hμ_le hbc.pos.le).trans ((hbc.mul_norm_le ql).trans hql_le)

/-- **Howell–Walkington Kernel Restriction (Right):** symmetric kernel restriction onto `c.ker`. -/
theorem satisfiesInfSupWith_ker_right_of_twofoldConstraint
    {V Q L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [SeminormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {b : V →L[ℝ] Q →L[ℝ] ℝ} {c : V →L[ℝ] L →L[ℝ] ℝ} {β : ℝ}
    (hbc : (twofoldConstraint b c).flip.SatisfiesInfSupWith β) :
    (b.bilinearComp c.ker.subtypeL (.id ℝ Q)).flip.SatisfiesInfSupWith β :=
  satisfiesInfSupWith_ker_left_of_twofoldConstraint
    (satisfiesInfSupWith_twofoldConstraint_comm.mp hbc)

/-- Joint inf–sup with `β` implies both `b` and `c` on `b.ker` satisfy inf–sup with `β`. -/
theorem satisfiesInfSupWith_split_left_of_twofoldConstraint {V Q L : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [SeminormedAddCommGroup L] [NormedSpace ℝ L] {b : V →L[ℝ] Q →L[ℝ] ℝ} {c : V →L[ℝ] L →L[ℝ] ℝ}
    {β : ℝ} (hbc : (twofoldConstraint b c).flip.SatisfiesInfSupWith β) :
    b.flip.SatisfiesInfSupWith β ∧
      (c.bilinearComp b.ker.subtypeL (.id ℝ L)).flip.SatisfiesInfSupWith β :=
  ⟨satisfiesInfSupWith_left_of_twofoldConstraint hbc,
    satisfiesInfSupWith_ker_left_of_twofoldConstraint hbc⟩

/-- Joint inf–sup with `β` implies both `b` on `c.ker` and `c` satisfy inf–sup with `β`. -/
theorem satisfiesInfSupWith_split_right_of_twofoldConstraint {V Q L : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [SeminormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {b : V →L[ℝ] Q →L[ℝ] ℝ} {c : V →L[ℝ] L →L[ℝ] ℝ} {β : ℝ}
    (hbc : (twofoldConstraint b c).flip.SatisfiesInfSupWith β) :
    (b.bilinearComp c.ker.subtypeL (.id ℝ Q)).flip.SatisfiesInfSupWith β ∧
      c.flip.SatisfiesInfSupWith β :=
  ⟨satisfiesInfSupWith_ker_right_of_twofoldConstraint hbc,
    satisfiesInfSupWith_right_of_twofoldConstraint hbc⟩

/-- **Howell–Walkington Twofold Inf–Sup Equivalence (Left Split).** -/
theorem exists_satisfiesInfSupWith_twofoldConstraint_iff_left {V Q L : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [SeminormedAddCommGroup L] [NormedSpace ℝ L] {b : V →L[ℝ] Q →L[ℝ] ℝ} {c : V →L[ℝ] L →L[ℝ] ℝ} :
    (∃ β : ℝ, (twofoldConstraint b c).flip.SatisfiesInfSupWith β) ↔
      (∃ β₁ : ℝ, b.flip.SatisfiesInfSupWith β₁) ∧
        (∃ β₂ : ℝ, (c.bilinearComp b.ker.subtypeL (.id ℝ L)).flip.SatisfiesInfSupWith β₂) :=
  ⟨fun ⟨β, hβ⟩ ↦ ⟨⟨β, (satisfiesInfSupWith_split_left_of_twofoldConstraint hβ).1⟩,
    ⟨β, (satisfiesInfSupWith_split_left_of_twofoldConstraint hβ).2⟩⟩,
    fun ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨_, satisfiesInfSupWith_twofoldConstraint_of_split_left h₁ h₂⟩⟩

/-- **Howell–Walkington Twofold Inf–Sup Equivalence (Right Split).** -/
theorem exists_satisfiesInfSupWith_twofoldConstraint_iff_right {V Q L : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [SeminormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {b : V →L[ℝ] Q →L[ℝ] ℝ} {c : V →L[ℝ] L →L[ℝ] ℝ} :
    (∃ β : ℝ, (twofoldConstraint b c).flip.SatisfiesInfSupWith β) ↔
      (∃ β₁ : ℝ, (b.bilinearComp c.ker.subtypeL (.id ℝ Q)).flip.SatisfiesInfSupWith β₁) ∧
        (∃ β₂ : ℝ, c.flip.SatisfiesInfSupWith β₂) :=
  ⟨fun ⟨β, hβ⟩ ↦ ⟨⟨β, (satisfiesInfSupWith_split_right_of_twofoldConstraint hβ).1⟩,
    ⟨β, (satisfiesInfSupWith_split_right_of_twofoldConstraint hβ).2⟩⟩,
    fun ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨_, satisfiesInfSupWith_twofoldConstraint_of_split_right h₁ h₂⟩⟩

/-- **Symmetry of Split Inf–Sup Conditions** on real Hilbert spaces. -/
theorem exists_satisfiesInfSupWith_split_left_iff_right {V Q L : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {b : V →L[ℝ] Q →L[ℝ] ℝ} {c : V →L[ℝ] L →L[ℝ] ℝ} :
    ((∃ β₁ : ℝ, b.flip.SatisfiesInfSupWith β₁) ∧
      (∃ β₂ : ℝ, (c.bilinearComp b.ker.subtypeL (.id ℝ L)).flip.SatisfiesInfSupWith β₂)) ↔
      ((∃ β₁ : ℝ, (b.bilinearComp c.ker.subtypeL (.id ℝ Q)).flip.SatisfiesInfSupWith β₁) ∧
        (∃ β₂ : ℝ, c.flip.SatisfiesInfSupWith β₂)) :=
  exists_satisfiesInfSupWith_twofoldConstraint_iff_left.symm.trans
    exists_satisfiesInfSupWith_twofoldConstraint_iff_right

end TwofoldHilbert

end ContinuousLinearMap

/-! ### 2. Nonsymmetric Type-1 Twofold Saddle-Point Matrices & Weighted Algebraic Inf–Sup -/

namespace Matrix

section TwofoldSaddleMatrix

variable {n m l R : Type*}

/-- Type-1 twofold saddle-point 3×3 block matrix `[[A, Bᵀ, Cᵀ], [B, 0, 0], [C, 0, 0]]`. -/
def twofoldSaddleMatrix [Zero R] (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l n R) :
    Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R := fromBlocks3 A Bᵀ Cᵀ B 0 0 C 0 0

/-- Scaled Type-1 twofold saddle-point matrix `[[A, γ • Bᵀ, γ • Cᵀ], [B, 0, 0], [C, 0, 0]]`. -/
def scaledTwofoldSaddleMatrix [Zero R] [SMul R R] (γ : R) (A : Matrix n n R)
    (B : Matrix m n R) (C : Matrix l n R) : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R :=
  fromBlocks3 A (γ • Bᵀ) (γ • Cᵀ) B 0 0 C 0 0

/-- Definitional unfolding of `Matrix.twofoldSaddleMatrix`. -/
theorem twofoldSaddleMatrix_def [Zero R] (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l n R) :
    twofoldSaddleMatrix A B C = fromBlocks3 A Bᵀ Cᵀ B 0 0 C 0 0 := by rfl

/-- Definitional unfolding of `Matrix.scaledTwofoldSaddleMatrix`. -/
theorem scaledTwofoldSaddleMatrix_def [Zero R] [SMul R R] (γ : R) (A : Matrix n n R)
    (B : Matrix m n R) (C : Matrix l n R) :
    scaledTwofoldSaddleMatrix γ A B C = fromBlocks3 A (γ • Bᵀ) (γ • Cᵀ) B 0 0 C 0 0 := by rfl

/-- At `γ = 1`, `scaledTwofoldSaddleMatrix` specializes to `twofoldSaddleMatrix`. -/
theorem twofoldSaddleMatrix_eq_scaledTwofoldSaddleMatrix_one [MonoidWithZero R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l n R) :
    twofoldSaddleMatrix A B C = scaledTwofoldSaddleMatrix 1 A B C := by
  rw [twofoldSaddleMatrix_def, scaledTwofoldSaddleMatrix_def, one_smul, one_smul]

/-- Block matrix-vector product of `twofoldSaddleMatrix A B C` with `vec3 u p μ`. -/
theorem twofoldSaddleMatrix_mulVec_vec3 [Fintype n] [Fintype m] [Fintype l]
    [NonUnitalNonAssocSemiring R] (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l n R)
    (u : n → R) (p : m → R) (μ : l → R) :
    twofoldSaddleMatrix A B C *ᵥ vec3 u p μ =
      vec3 (A *ᵥ u + Bᵀ *ᵥ p + Cᵀ *ᵥ μ) (B *ᵥ u) (C *ᵥ u) := by
  rw [twofoldSaddleMatrix_def, fromBlocks3_mulVec_vec3]; simp only [zero_mulVec, add_zero]

/-- Block matrix-vector product of `scaledTwofoldSaddleMatrix γ A B C` with `vec3 u p μ`. -/
theorem scaledTwofoldSaddleMatrix_mulVec_vec3 [Fintype n] [Fintype m] [Fintype l] [Semiring R]
    (γ : R) (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l n R)
    (u : n → R) (p : m → R) (μ : l → R) :
    scaledTwofoldSaddleMatrix γ A B C *ᵥ vec3 u p μ =
      vec3 (A *ᵥ u + (γ • Bᵀ) *ᵥ p + (γ • Cᵀ) *ᵥ μ) (B *ᵥ u) (C *ᵥ u) := by
  rw [scaledTwofoldSaddleMatrix_def, fromBlocks3_mulVec_vec3]; simp only [zero_mulVec, add_zero]

/-- Transpose of `twofoldSaddleMatrix A B C` replaces `A` by `Aᵀ`. -/
theorem twofoldSaddleMatrix_transpose [Zero R] (A : Matrix n n R) (B : Matrix m n R)
    (C : Matrix l n R) : (twofoldSaddleMatrix A B C)ᵀ = twofoldSaddleMatrix Aᵀ B C := by
  rw [twofoldSaddleMatrix_def, twofoldSaddleMatrix_def, fromBlocks3_transpose]
  simp only [transpose_transpose, transpose_zero]

/-- `twofoldSaddleMatrix A B C` is symmetric if and only if `A` is symmetric. -/
theorem isSymm_twofoldSaddleMatrix_iff [Zero R] {A : Matrix n n R} {B : Matrix m n R}
    {C : Matrix l n R} : (twofoldSaddleMatrix A B C).IsSymm ↔ A.IsSymm := by
  rw [Matrix.IsSymm, Matrix.IsSymm, twofoldSaddleMatrix_transpose, twofoldSaddleMatrix_def,
    twofoldSaddleMatrix_def, fromBlocks3_ext_iff]; simp

/-- Transpose formula for `scaledTwofoldSaddleMatrix γ A B C`. -/
theorem scaledTwofoldSaddleMatrix_transpose [Semiring R] (γ : R) (A : Matrix n n R)
    (B : Matrix m n R) (C : Matrix l n R) :
    (scaledTwofoldSaddleMatrix γ A B C)ᵀ = fromBlocks3 Aᵀ Bᵀ Cᵀ (γ • B) 0 0 (γ • C) 0 0 := by
  rw [scaledTwofoldSaddleMatrix_def, fromBlocks3_transpose]
  simp only [transpose_smul, transpose_transpose, transpose_zero]

end TwofoldSaddleMatrix

section TwofoldSaddleNonsingular

variable {n m l : Type*} [Fintype n] [Fintype m] [Fintype l]

/-- **Nonsymmetric Type-1 Twofold Saddle-Point Kernel Triviality:** over `ℝ`, if `γ ≠ 0`, `A` is
coercive with `α > 0` on `ker B ∩ ker C` (without symmetry of `A`), and `fromRows B C` has full row
rank, then `scaledTwofoldSaddleMatrix γ A B C *ᵥ w = 0 ↔ w = 0`. -/
theorem scaledTwofoldSaddleMatrix_mulVec_eq_zero_iff {γ α : ℝ} {A : Matrix n n ℝ}
    {B : Matrix m n ℝ} {C : Matrix l n ℝ} (hγ : γ ≠ 0) (hα : 0 < α)
    (hA : ∀ v : n → ℝ, B *ᵥ v = 0 → C *ᵥ v = 0 → α * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v))
    (hBC : (fromRows B C).HasFullRowRank) {w : (n ⊕ m) ⊕ l → ℝ} :
    scaledTwofoldSaddleMatrix γ A B C *ᵥ w = 0 ↔ w = 0 := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [hw, mulVec_zero]⟩
  set u : n → ℝ := fun i ↦ w (Sum.inl (Sum.inl i))
  set p : m → ℝ := fun j ↦ w (Sum.inl (Sum.inr j))
  set μ : l → ℝ := fun k ↦ w (Sum.inr k)
  have hw_eq : vec3 u p μ = w := vec3_surjective w
  rw [← hw_eq, scaledTwofoldSaddleMatrix_mulVec_vec3, vec3_eq_zero_iff] at hw
  obtain ⟨h1, hBu, hCu⟩ := hw
  have huB : u ⬝ᵥ ((γ • Bᵀ) *ᵥ p) = 0 := by
    rw [smul_mulVec, dotProduct_smul, dotProduct_mulVec, vecMul_transpose, hBu, zero_dotProduct,
      smul_zero]
  have huC : u ⬝ᵥ ((γ • Cᵀ) *ᵥ μ) = 0 := by
    rw [smul_mulVec, dotProduct_smul, dotProduct_mulVec, vecMul_transpose, hCu, zero_dotProduct,
      smul_zero]
  have huAu : u ⬝ᵥ (A *ᵥ u) = 0 := by
    have hdot : u ⬝ᵥ (A *ᵥ u + (γ • Bᵀ) *ᵥ p + (γ • Cᵀ) *ᵥ μ) = 0 := by rw [h1, dotProduct_zero]
    rwa [dotProduct_add, dotProduct_add, huB, huC, add_zero, add_zero] at hdot
  have hu_nonneg : 0 ≤ u ⬝ᵥ u := by simpa only [star_trivial] using dotProduct_star_self_nonneg u
  have hu_zero : u = 0 := dotProduct_star_self_eq_zero.mp <| by
    simpa only [star_trivial] using
      le_antisymm (nonpos_of_mul_nonpos_right (huAu ▸ hA u hBu hCu) hα) hu_nonneg
  rw [hu_zero, mulVec_zero, zero_add, smul_mulVec, smul_mulVec, ← smul_add] at h1
  have hfrom : (fromRows B C)ᵀ *ᵥ Sum.elim p μ = 0 := by
    rw [transpose_fromRows, fromCols_mulVec_sumElim, (smul_eq_zero.mp h1).resolve_left hγ]
  have hpμ : Sum.elim p μ = 0 := hBC.transpose_mulVec_eq_zero_iff.mp hfrom
  rw [← hw_eq, hu_zero, (funext fun j ↦ congrFun hpμ (Sum.inl j) : p = 0),
    (funext fun k ↦ congrFun hpμ (Sum.inr k) : μ = 0), vec3_zero]

/-- Unscaled kernel triviality for `twofoldSaddleMatrix A B C`. -/
theorem twofoldSaddleMatrix_mulVec_eq_zero_iff {α : ℝ} {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    {C : Matrix l n ℝ} (hα : 0 < α)
    (hA : ∀ v : n → ℝ, B *ᵥ v = 0 → C *ᵥ v = 0 → α * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v))
    (hBC : (fromRows B C).HasFullRowRank) {w : (n ⊕ m) ⊕ l → ℝ} :
    twofoldSaddleMatrix A B C *ᵥ w = 0 ↔ w = 0 := by
  rw [twofoldSaddleMatrix_eq_scaledTwofoldSaddleMatrix_one]
  exact scaledTwofoldSaddleMatrix_mulVec_eq_zero_iff one_ne_zero hα hA hBC

/-- **Nonsymmetric Type-1 Twofold Saddle-Point Invertibility** (`IsUnit`). -/
theorem isUnit_scaledTwofoldSaddleMatrix [DecidableEq n] [DecidableEq m] [DecidableEq l]
    {γ α : ℝ} {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l n ℝ} (hγ : γ ≠ 0) (hα : 0 < α)
    (hA : ∀ v : n → ℝ, B *ᵥ v = 0 → C *ᵥ v = 0 → α * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v))
    (hBC : (fromRows B C).HasFullRowRank) : IsUnit (scaledTwofoldSaddleMatrix γ A B C) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hw_ne ((scaledTwofoldSaddleMatrix_mulVec_eq_zero_iff hγ hα hA hBC).mp hw0)

/-- Invertibility (`IsUnit`) of `twofoldSaddleMatrix A B C`. -/
theorem isUnit_twofoldSaddleMatrix [DecidableEq n] [DecidableEq m] [DecidableEq l]
    {α : ℝ} {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l n ℝ} (hα : 0 < α)
    (hA : ∀ v : n → ℝ, B *ᵥ v = 0 → C *ᵥ v = 0 → α * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v))
    (hBC : (fromRows B C).HasFullRowRank) : IsUnit (twofoldSaddleMatrix A B C) :=
  twofoldSaddleMatrix_eq_scaledTwofoldSaddleMatrix_one A B C ▸
    isUnit_scaledTwofoldSaddleMatrix one_ne_zero hα hA hBC

/-- **Unique Solvability of Scaled Type-1 Twofold Saddle-Point Systems.** -/
theorem existsUnique_scaledTwofoldSaddleMatrix_mulVec {γ α : ℝ} {A : Matrix n n ℝ}
    {B : Matrix m n ℝ} {C : Matrix l n ℝ} (hγ : γ ≠ 0) (hα : 0 < α)
    (hA : ∀ v : n → ℝ, B *ᵥ v = 0 → C *ᵥ v = 0 → α * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v))
    (hBC : (fromRows B C).HasFullRowRank) (rhs : (n ⊕ m) ⊕ l → ℝ) :
    ∃! w : (n ⊕ m) ⊕ l → ℝ, scaledTwofoldSaddleMatrix γ A B C *ᵥ w = rhs := by
  classical
  obtain ⟨u, hu⟩ := isUnit_scaledTwofoldSaddleMatrix hγ hα hA hBC
  refine ⟨(↑u⁻¹ : Matrix _ _ ℝ) *ᵥ rhs, ?_, fun w hw ↦ ?_⟩
  · dsimp only; rw [← hu, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · rw [← one_mulVec w, ← Units.inv_mul u, ← mulVec_mulVec, hu, hw]

/-- Unique solvability of unscaled Type-1 twofold saddle-point systems. -/
theorem existsUnique_twofoldSaddleMatrix_mulVec {α : ℝ} {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    {C : Matrix l n ℝ} (hα : 0 < α)
    (hA : ∀ v : n → ℝ, B *ᵥ v = 0 → C *ᵥ v = 0 → α * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v))
    (hBC : (fromRows B C).HasFullRowRank) (rhs : (n ⊕ m) ⊕ l → ℝ) :
    ∃! w : (n ⊕ m) ⊕ l → ℝ, twofoldSaddleMatrix A B C *ᵥ w = rhs := by
  rw [twofoldSaddleMatrix_eq_scaledTwofoldSaddleMatrix_one]
  exact existsUnique_scaledTwofoldSaddleMatrix_mulVec one_ne_zero hα hA hBC rhs

end TwofoldSaddleNonsingular

section WeightedInfSup

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Weighted algebraic inf–sup condition for `B : Matrix m n ℝ` on `K : Submodule ℝ (n → ℝ)`. -/
def SatisfiesWeightedInfSupOn (X_u : Matrix n n ℝ) (X_p : Matrix m m ℝ) (B : Matrix m n ℝ)
    (K : Submodule ℝ (n → ℝ)) (β : ℝ) : Prop :=
  0 < β ∧ ∀ q : m → ℝ, q ≠ 0 → ∃ v ∈ K, v ≠ 0 ∧ β * qNorm X_u v * qNorm X_p q ≤ q ⬝ᵥ (B *ᵥ v)

/-- Definitional unfolding of `Matrix.SatisfiesWeightedInfSupOn`. -/
theorem satisfiesWeightedInfSupOn_def (X_u : Matrix n n ℝ) (X_p : Matrix m m ℝ) (B : Matrix m n ℝ)
    (K : Submodule ℝ (n → ℝ)) (β : ℝ) :
    SatisfiesWeightedInfSupOn X_u X_p B K β = (0 < β ∧ ∀ q : m → ℝ, q ≠ 0 →
      ∃ v ∈ K, v ≠ 0 ∧ β * qNorm X_u v * qNorm X_p q ≤ q ⬝ᵥ (B *ᵥ v)) := by rfl

@[simp, grind =]
theorem satisfiesWeightedInfSupOn_iff {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ} {B : Matrix m n ℝ}
    {K : Submodule ℝ (n → ℝ)} {β : ℝ} :
    SatisfiesWeightedInfSupOn X_u X_p B K β ↔ 0 < β ∧ ∀ q : m → ℝ, q ≠ 0 →
      ∃ v ∈ K, v ≠ 0 ∧ β * qNorm X_u v * qNorm X_p q ≤ q ⬝ᵥ (B *ᵥ v) := by rfl

/-- Unconstrained weighted algebraic inf–sup condition on `⊤`. -/
def SatisfiesWeightedInfSup (X_u : Matrix n n ℝ) (X_p : Matrix m m ℝ) (B : Matrix m n ℝ)
    (β : ℝ) : Prop := SatisfiesWeightedInfSupOn X_u X_p B ⊤ β

/-- Definitional unfolding of `Matrix.SatisfiesWeightedInfSup`. -/
theorem satisfiesWeightedInfSup_def (X_u : Matrix n n ℝ) (X_p : Matrix m m ℝ) (B : Matrix m n ℝ)
    (β : ℝ) : SatisfiesWeightedInfSup X_u X_p B β = SatisfiesWeightedInfSupOn X_u X_p B ⊤ β := by
  rfl

@[simp, grind =]
theorem satisfiesWeightedInfSup_iff {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ} {B : Matrix m n ℝ}
    {β : ℝ} :
    SatisfiesWeightedInfSup X_u X_p B β ↔ 0 < β ∧ ∀ q : m → ℝ, q ≠ 0 →
      ∃ v : n → ℝ, v ≠ 0 ∧ β * qNorm X_u v * qNorm X_p q ≤ q ⬝ᵥ (B *ᵥ v) := by
  simp [satisfiesWeightedInfSup_def]

/-- Positivity of `β` from `SatisfiesWeightedInfSupOn`. -/
theorem SatisfiesWeightedInfSupOn.pos {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ} {B : Matrix m n ℝ}
    {K : Submodule ℝ (n → ℝ)} {β : ℝ} (h : SatisfiesWeightedInfSupOn X_u X_p B K β) : 0 < β := h.1

/-- Monotonicity of `SatisfiesWeightedInfSupOn` in `β` and `K`. -/
theorem SatisfiesWeightedInfSupOn.mono {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ} {B : Matrix m n ℝ}
    {K₁ K₂ : Submodule ℝ (n → ℝ)} {β₁ β₂ : ℝ} (h : SatisfiesWeightedInfSupOn X_u X_p B K₁ β₂)
    (hK : K₁ ≤ K₂) (hβ₁ : 0 < β₁) (hle : β₁ ≤ β₂) : SatisfiesWeightedInfSupOn X_u X_p B K₂ β₁ := by
  refine ⟨hβ₁, fun q hq ↦ ?_⟩
  obtain ⟨v, hvK, hv0, hbound⟩ := h.2 q hq
  refine ⟨v, hK hvK, hv0, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hle (mul_nonneg (qNorm_nonneg X_u v) (qNorm_nonneg X_p q))]

/-- Positivity of `β` from `SatisfiesWeightedInfSup`. -/
theorem SatisfiesWeightedInfSup.pos {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ} {B : Matrix m n ℝ}
    {β : ℝ} (h : SatisfiesWeightedInfSup X_u X_p B β) : 0 < β := h.1

/-- Monotonicity of `SatisfiesWeightedInfSup` in `β`. -/
theorem SatisfiesWeightedInfSup.mono {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ} {B : Matrix m n ℝ}
    {β₁ β₂ : ℝ} (h : SatisfiesWeightedInfSup X_u X_p B β₂) (hβ₁ : 0 < β₁) (hle : β₁ ≤ β₂) :
    SatisfiesWeightedInfSup X_u X_p B β₁ := SatisfiesWeightedInfSupOn.mono h le_rfl hβ₁ hle

/-- Weighted Babuška–Brezzi quotients `(q ⬝ᵥ (B *ᵥ v)) / (qNorm X_u v * qNorm X_p q)` on `K`. -/
def weightedInfSupRatioSet (X_u : Matrix n n ℝ) (X_p : Matrix m m ℝ) (B : Matrix m n ℝ)
    (K : Submodule ℝ (n → ℝ)) (q : m → ℝ) : Set ℝ :=
  {r : ℝ | ∃ v ∈ K, v ≠ 0 ∧ r = (q ⬝ᵥ (B *ᵥ v)) / (qNorm X_u v * qNorm X_p q)}

/-- Definitional unfolding of `Matrix.weightedInfSupRatioSet`. -/
theorem weightedInfSupRatioSet_def (X_u : Matrix n n ℝ) (X_p : Matrix m m ℝ) (B : Matrix m n ℝ)
    (K : Submodule ℝ (n → ℝ)) (q : m → ℝ) : weightedInfSupRatioSet X_u X_p B K q =
      {r : ℝ | ∃ v ∈ K, v ≠ 0 ∧ r = (q ⬝ᵥ (B *ᵥ v)) / (qNorm X_u v * qNorm X_p q)} := by rfl

@[simp, grind =]
theorem mem_weightedInfSupRatioSet_iff {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ} {B : Matrix m n ℝ}
    {K : Submodule ℝ (n → ℝ)} {q : m → ℝ} {r : ℝ} : r ∈ weightedInfSupRatioSet X_u X_p B K q ↔
      ∃ v ∈ K, v ≠ 0 ∧ r = (q ⬝ᵥ (B *ᵥ v)) / (qNorm X_u v * qNorm X_p q) := by rfl

/-- Explicit Cauchy–Schwarz upper-boundedness of `weightedInfSupRatioSet X_u X_p B K q`. -/
theorem bddAbove_weightedInfSupRatioSet {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ}
    (hXu : X_u.PosDef) (hXp : X_p.PosDef) (B : Matrix m n ℝ) (K : Submodule ℝ (n → ℝ))
    (q : m → ℝ) : BddAbove (weightedInfSupRatioSet X_u X_p B K q) := by
  classical
  by_cases hq : q = 0
  · refine ⟨0, ?_⟩; rintro r ⟨_, -, -, rfl⟩; simp [hq]
  · refine ⟨qNorm X_u⁻¹ (Bᵀ *ᵥ q) / qNorm X_p q, ?_⟩; rintro r ⟨v, -, hv0, rfl⟩
    have hv_pos := qNorm_pos hXu hv0; have hq_pos := qNorm_pos hXp hq
    have hdot : q ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ (Bᵀ *ᵥ q) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    have hcs := (le_abs_self _).trans (abs_dotProduct_le_qNorm_mul_qNorm_inv hXu v (Bᵀ *ᵥ q))
    rw [hdot, div_le_div_iff₀ (mul_pos hv_pos hq_pos) hq_pos]; nlinarith

private lemma dotProduct_mulVec_self_of_mul_self {ι : Type*} [Fintype ι] {S X : Matrix ι ι ℝ}
    (hS : Sᵀ = S) (hSX : S * S = X) (v : ι → ℝ) : (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (X *ᵥ v) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hS, mulVec_mulVec, hSX,
    dotProduct_comm]

private lemma sqrt_mulVec_dotProduct_invSqrt_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {X_u : Matrix ι ι ℝ} {X_p : Matrix κ κ ℝ}
    (hXu : X_u.PosDef) (hXp : X_p.PosDef) (M : Matrix κ ι ℝ) (v : ι → ℝ) (q : κ → ℝ) :
    (CFC.sqrt X_p *ᵥ q) ⬝ᵥ ((hXp.invSqrt * M * hXu.invSqrt) *ᵥ (CFC.sqrt X_u *ᵥ v)) =
      q ⬝ᵥ (M *ᵥ v) := by
  have hsym : (CFC.sqrt X_p)ᵀ = CFC.sqrt X_p := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X_p)).isHermitian.eq
  rw [mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, hsym,
    Matrix.mul_assoc, hXu.invSqrt_mul_sqrt, Matrix.mul_one, mulVec_mulVec, ← Matrix.mul_assoc,
    hXp.sqrt_mul_invSqrt, Matrix.one_mul]

private lemma infSup_isometry_bridge {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ} (hXu : X_u.PosDef) (hXp : X_p.PosDef)
    {B : Matrix m n ℝ} (φ : (n → ℝ) ≃ₗ[ℝ] E) (ψ : (m → ℝ) ≃ₗ[ℝ] F) (b : E →L[ℝ] F →L[ℝ] ℝ)
    (hφ : ∀ v, ‖φ v‖ = qNorm X_u v) (hψ : ∀ q, ‖ψ q‖ = qNorm X_p q)
    (hb : ∀ v q, b (φ v) (ψ q) = q ⬝ᵥ (B *ᵥ v)) (K : Submodule ℝ (n → ℝ)) {β : ℝ} :
    SatisfiesWeightedInfSupOn X_u X_p B K β ↔
      (b.bilinearComp (K.map φ.toLinearMap).subtypeL (.id ℝ F)).flip.SatisfiesInfSupWith β := by
  let K_E : Submodule ℝ E := K.map φ.toLinearMap
  let b_K := b.bilinearComp K_E.subtypeL (.id ℝ F)
  rw [satisfiesWeightedInfSupOn_iff, ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨fun ⟨hβ, h⟩ ↦ ⟨hβ, fun y ↦ ?_⟩, fun ⟨hβ, h⟩ ↦ ⟨hβ, fun q hq ↦ ?_⟩⟩
  · by_cases hy : y = 0
    · simp [hy]
    · let q : m → ℝ := ψ.symm y
      have hq : q ≠ 0 := fun h0 ↦ hy (ψ.symm.map_eq_zero_iff.mp h0)
      obtain ⟨v, hvK, hv0, hbound⟩ := h q hq
      let x : K_E := ⟨φ v, ⟨v, hvK, rfl⟩⟩
      have hx_pos : 0 < ‖x‖ := (hφ v).symm ▸ qNorm_pos hXu hv0
      have hpair : q ⬝ᵥ (B *ᵥ v) = (b_K.flip y) x := by
        change q ⬝ᵥ (B *ᵥ v) = b (φ v) y; rw [← ψ.apply_symm_apply y, hb]
      have hprod : β * ‖x‖ * ‖y‖ ≤ ‖b_K.flip y‖ * ‖x‖ := by
        calc β * ‖x‖ * ‖y‖ = β * qNorm X_u v * qNorm X_p q := by
              change β * ‖φ v‖ * ‖y‖ = _; rw [hφ, ← hψ q, ψ.apply_symm_apply]
          _ ≤ ‖(b_K.flip y) x‖ :=
              (hbound.trans (le_abs_self _)).trans (by rw [hpair, Real.norm_eq_abs])
          _ ≤ ‖b_K.flip y‖ * ‖x‖ := (b_K.flip y).le_opNorm x
      exact le_of_mul_le_mul_right (by linarith) hx_pos
  · let y : F := ψ q
    have hy_pos : 0 < ‖y‖ := (hψ q).symm ▸ qNorm_pos hXp hq
    let s : K_E := (InnerProductSpace.toDual ℝ K_E).symm (b_K.flip y)
    have hs_ge : β * ‖y‖ ≤ ‖s‖ := ((InnerProductSpace.toDual ℝ K_E).symm.norm_map _).symm ▸ h y
    have hs_pos : 0 < ‖s‖ := lt_of_lt_of_le (mul_pos hβ hy_pos) hs_ge
    obtain ⟨v, hvK, hv_eq⟩ := s.2
    have hv_eq' : φ v = s.1 := hv_eq
    have hv0 : v ≠ 0 := fun h0 ↦
      hs_pos.ne' (Submodule.coe_eq_zero.mp (by rw [← hv_eq', h0, map_zero]) ▸ norm_zero)
    refine ⟨v, hvK, hv0, ?_⟩
    have hpair : q ⬝ᵥ (B *ᵥ v) = ‖s‖ ^ 2 := by
      calc q ⬝ᵥ (B *ᵥ v) = b (φ v) (ψ q) := (hb v q).symm
        _ = (b_K.flip y) s := by change b (φ v) y = b s.1 y; rw [hv_eq']
        _ = ‖s‖ ^ 2 := InnerProductSpace.toDual_symm_apply.symm.trans (real_inner_self_eq_norm_sq s)
    have hxv : qNorm X_u v = ‖s‖ := by rw [← hφ v, hv_eq']; rfl
    rw [hpair, hxv, ← hψ q, sq]; nlinarith

private lemma subtypeL_top_satisfiesInfSupWith_iff {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (b : E →L[ℝ] F →L[ℝ] ℝ) {β : ℝ} :
    (b.bilinearComp (⊤ : Submodule ℝ E).subtypeL (.id ℝ F)).flip.SatisfiesInfSupWith β ↔
      b.flip.SatisfiesInfSupWith β := by
  have hnorm (y : F) :
      ‖(b.bilinearComp (⊤ : Submodule ℝ E).subtypeL (.id ℝ F)).flip y‖ = ‖b.flip y‖ :=
    le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ (b.flip y).le_opNorm x.1)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦
        ((b.bilinearComp (⊤ : Submodule ℝ E).subtypeL (.id ℝ F)).flip y).le_opNorm ⟨x, trivial⟩)
  simp_rw [ContinuousLinearMap.satisfiesInfSupWith_iff, hnorm]

section WeightedEuclideanBridge

/-- Isometric coordinate map `v ↦ WithLp.toLp 2 (CFC.sqrt X_u *ᵥ v)` onto `EuclideanSpace ℝ n`. -/
noncomputable def weightedSpaceEquiv [DecidableEq n] {X_u : Matrix n n ℝ} (hXu : X_u.PosDef) :
    (n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ n where
  toFun v := WithLp.toLp 2 (CFC.sqrt X_u *ᵥ v)
  map_add' x y := by simp [mulVec_add]
  map_smul' c x := by simp [mulVec_smul]
  invFun x := hXu.invSqrt *ᵥ x.ofLp
  left_inv v := by simp [mulVec_mulVec, hXu.invSqrt_mul_sqrt]
  right_inv x := by apply WithLp.ofLp_injective 2; simp [mulVec_mulVec, hXu.sqrt_mul_invSqrt]

/-- Definitional unfolding of `Matrix.weightedSpaceEquiv`. -/
theorem weightedSpaceEquiv_def [DecidableEq n] {X_u : Matrix n n ℝ} (hXu : X_u.PosDef)
    (v : n → ℝ) : weightedSpaceEquiv hXu v = WithLp.toLp 2 (CFC.sqrt X_u *ᵥ v) := by rfl

@[simp, grind =]
theorem weightedSpaceEquiv_apply [DecidableEq n] {X_u : Matrix n n ℝ} (hXu : X_u.PosDef)
    (v : n → ℝ) : (weightedSpaceEquiv hXu v).ofLp = CFC.sqrt X_u *ᵥ v := by rfl

@[simp, grind =]
theorem weightedSpaceEquiv_symm_apply [DecidableEq n] {X_u : Matrix n n ℝ} (hXu : X_u.PosDef)
    (x : EuclideanSpace ℝ n) : (weightedSpaceEquiv hXu).symm x = hXu.invSqrt *ᵥ x.ofLp := by rfl

/-- `weightedSpaceEquiv hXu` preserves the weighted norm. -/
theorem norm_weightedSpaceEquiv [DecidableEq n] {X_u : Matrix n n ℝ} (hXu : X_u.PosDef)
    (v : n → ℝ) : ‖weightedSpaceEquiv hXu v‖ = qNorm X_u v := by
  have hsym : (CFC.sqrt X_u)ᵀ = CFC.sqrt X_u := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X_u)).isHermitian.eq
  refine (sq_eq_sq₀ (norm_nonneg _) (qNorm_nonneg X_u v)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, qNorm_sq hXu.posSemidef, qNormSq_def, qInner_def,
    ← dotProduct_mulVec_self_of_mul_self hsym (CFC.sqrt_mul_sqrt_self X_u hXu.posSemidef.nonneg) v]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- Normalized continuous bilinear form on `EuclideanSpace ℝ n × EuclideanSpace ℝ m` via inverse
square roots `hXp.invSqrt * B * hXu.invSqrt`. -/
noncomputable def weightedMatrixBilinear [DecidableEq n] [DecidableEq m]
    {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ}
    (hXu : X_u.PosDef) (hXp : X_p.PosDef) (B : Matrix m n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m →L[ℝ] ℝ :=
  (innerSL ℝ : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m →L[ℝ] ℝ).bilinearComp
    (hXp.invSqrt * B * hXu.invSqrt).toEuclideanLin.toContinuousLinearMap
    (.id ℝ (EuclideanSpace ℝ m))

/-- Definitional unfolding of `Matrix.weightedMatrixBilinear`. -/
theorem weightedMatrixBilinear_def [DecidableEq n] [DecidableEq m] {X_u : Matrix n n ℝ}
    {X_p : Matrix m m ℝ} (hXu : X_u.PosDef) (hXp : X_p.PosDef) (B : Matrix m n ℝ) :
    weightedMatrixBilinear hXu hXp B =
      (innerSL ℝ : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m →L[ℝ] ℝ).bilinearComp
        (hXp.invSqrt * B * hXu.invSqrt).toEuclideanLin.toContinuousLinearMap
        (.id ℝ (EuclideanSpace ℝ m)) := by rfl

@[simp, grind =]
theorem weightedMatrixBilinear_apply [DecidableEq n] [DecidableEq m] {X_u : Matrix n n ℝ}
    {X_p : Matrix m m ℝ} (hXu : X_u.PosDef) (hXp : X_p.PosDef) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    weightedMatrixBilinear hXu hXp B x y =
      y.ofLp ⬝ᵥ ((hXp.invSqrt * B * hXu.invSqrt) *ᵥ x.ofLp) := by
  rw [weightedMatrixBilinear_def, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap']
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toLpLin_apply, dotProduct]

/-- Evaluating `weightedMatrixBilinear` on `weightedSpaceEquiv` images recovers `q ⬝ᵥ (B *ᵥ v)`. -/
theorem weightedMatrixBilinear_weightedSpaceEquiv [DecidableEq n] [DecidableEq m]
    {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ} (hXu : X_u.PosDef) (hXp : X_p.PosDef)
    (B : Matrix m n ℝ) (v : n → ℝ) (q : m → ℝ) :
    weightedMatrixBilinear hXu hXp B (weightedSpaceEquiv hXu v) (weightedSpaceEquiv hXp q) =
      q ⬝ᵥ (B *ᵥ v) := by
  rw [weightedMatrixBilinear_apply, weightedSpaceEquiv_apply, weightedSpaceEquiv_apply]
  exact sqrt_mulVec_dotProduct_invSqrt_mul hXu hXp B v q

/-- Primal kernel of `weightedMatrixBilinear hXu hXp B` as mapped `LinearMap.ker B.mulVecLin`. -/
theorem ker_weightedMatrixBilinear [DecidableEq n] [DecidableEq m] {X_u : Matrix n n ℝ}
    {X_p : Matrix m m ℝ} (hXu : X_u.PosDef) (hXp : X_p.PosDef) (B : Matrix m n ℝ) :
    (weightedMatrixBilinear hXu hXp B).ker =
      (LinearMap.ker B.mulVecLin).map (weightedSpaceEquiv hXu).toLinearMap := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_map, LinearEquiv.coe_coe]
  refine ⟨fun hx ↦ ?_, fun ⟨v, hv, hxv⟩ ↦ ?_⟩
  · refine ⟨(weightedSpaceEquiv hXu).symm x, ?_, (weightedSpaceEquiv hXu).apply_symm_apply x⟩
    change B *ᵥ (hXu.invSqrt *ᵥ x.ofLp) = 0
    let w := (hXp.invSqrt * B * hXu.invSqrt) *ᵥ x.ofLp
    have hww : w ⬝ᵥ w = 0 := by simpa [w] using congr($(hx) (WithLp.toLp 2 w))
    have hnorm0 : w = 0 := dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using hww)
    calc B *ᵥ (hXu.invSqrt *ᵥ x.ofLp)
        = (CFC.sqrt X_p * hXp.invSqrt) *ᵥ (B *ᵥ (hXu.invSqrt *ᵥ x.ofLp)) := by
            rw [hXp.sqrt_mul_invSqrt, one_mulVec]
      _ = CFC.sqrt X_p *ᵥ w := by simp only [w, mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hnorm0, mulVec_zero]
  · subst hxv; ext y
    rw [weightedMatrixBilinear_apply, zero_apply, weightedSpaceEquiv_apply]
    have hBv : B *ᵥ v = 0 := hv
    rw [mulVec_mulVec, Matrix.mul_assoc, hXu.invSqrt_mul_sqrt, Matrix.mul_one,
      ← mulVec_mulVec, hBv, mulVec_zero, dotProduct_zero]

/-- **Isometric Bridge to `ContinuousLinearMap.SatisfiesInfSupWith`** with exact constant `β`. -/
theorem satisfiesWeightedInfSupOn_iff_satisfiesInfSupWith [DecidableEq n] [DecidableEq m]
    {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ} (hXu : X_u.PosDef) (hXp : X_p.PosDef)
    {B : Matrix m n ℝ} {K : Submodule ℝ (n → ℝ)} {β : ℝ} :
    SatisfiesWeightedInfSupOn X_u X_p B K β ↔
      ((weightedMatrixBilinear hXu hXp B).bilinearComp
        (K.map (weightedSpaceEquiv hXu).toLinearMap).subtypeL
        (.id ℝ (EuclideanSpace ℝ m))).flip.SatisfiesInfSupWith β :=
  infSup_isometry_bridge hXu hXp (weightedSpaceEquiv hXu) (weightedSpaceEquiv hXp)
    (weightedMatrixBilinear hXu hXp B) (norm_weightedSpaceEquiv hXu) (norm_weightedSpaceEquiv hXp)
    (weightedMatrixBilinear_weightedSpaceEquiv hXu hXp B) K

/-- Unconstrained specialization of `satisfiesWeightedInfSupOn_iff_satisfiesInfSupWith`. -/
theorem satisfiesWeightedInfSup_iff_satisfiesInfSupWith [DecidableEq n] [DecidableEq m]
    {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ} (hXu : X_u.PosDef) (hXp : X_p.PosDef)
    {B : Matrix m n ℝ} {β : ℝ} : SatisfiesWeightedInfSup X_u X_p B β ↔
      (weightedMatrixBilinear hXu hXp B).flip.SatisfiesInfSupWith β := by
  rw [satisfiesWeightedInfSup_def, satisfiesWeightedInfSupOn_iff_satisfiesInfSupWith hXu hXp,
    Submodule.map_top, (weightedSpaceEquiv hXu).range]
  exact subtypeL_top_satisfiesInfSupWith_iff _

end WeightedEuclideanBridge

/-- **Equivalence with the Bounded-Above `sSup` Ratio Form** for positive-definite `X_u`, `X_p`. -/
theorem satisfiesWeightedInfSupOn_iff_sSup {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ}
    (hXu : X_u.PosDef) (hXp : X_p.PosDef) {B : Matrix m n ℝ} {K : Submodule ℝ (n → ℝ)} {β : ℝ} :
    SatisfiesWeightedInfSupOn X_u X_p B K β ↔
      0 < β ∧ ∀ q : m → ℝ, q ≠ 0 → β ≤ sSup (weightedInfSupRatioSet X_u X_p B K q) := by
  classical
  refine ⟨fun ⟨hβ, h⟩ ↦ ⟨hβ, fun q hq ↦ ?_⟩, fun ⟨hβ, h⟩ ↦ ?_⟩
  · obtain ⟨v, hvK, hv0, hbound⟩ := h q hq
    have hden := mul_pos (qNorm_pos hXu hv0) (qNorm_pos hXp hq)
    exact ((le_div_iff₀ hden).mpr (by linarith)).trans
      (le_csSup (bddAbove_weightedInfSupRatioSet hXu hXp B K q) ⟨v, hvK, hv0, rfl⟩)
  · rw [satisfiesWeightedInfSupOn_iff_satisfiesInfSupWith hXu hXp,
      ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨hβ, fun y ↦ ?_⟩
    by_cases hy : y = 0
    · simp [hy]
    · let K_E : Submodule ℝ (EuclideanSpace ℝ n) := K.map (weightedSpaceEquiv hXu).toLinearMap
      let b_K := (weightedMatrixBilinear hXu hXp B).bilinearComp K_E.subtypeL
        (.id ℝ (EuclideanSpace ℝ m))
      let q : m → ℝ := (weightedSpaceEquiv hXp).symm y
      have hq : q ≠ 0 := fun h0 ↦ hy ((weightedSpaceEquiv hXp).symm.map_eq_zero_iff.mp h0)
      have hy_eq : weightedSpaceEquiv hXp q = y := (weightedSpaceEquiv hXp).apply_symm_apply y
      have hqy_pos : 0 < qNorm X_p q := qNorm_pos hXp hq
      have hqy_norm : qNorm X_p q = ‖y‖ := by rw [← norm_weightedSpaceEquiv hXp q, hy_eq]
      have hβ_le := h q hq
      have hne : (weightedInfSupRatioSet X_u X_p B K q).Nonempty := by
        by_contra hempty; rw [Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hβ_le
        linarith
      have hsup_le : sSup (weightedInfSupRatioSet X_u X_p B K q) ≤ ‖b_K.flip y‖ / ‖y‖ := by
        refine csSup_le hne ?_; rintro r ⟨v, hvK, hv0, rfl⟩
        let x : K_E := ⟨weightedSpaceEquiv hXu v, ⟨v, hvK, rfl⟩⟩
        have hx_norm : qNorm X_u v = ‖x‖ := (norm_weightedSpaceEquiv hXu v).symm
        have hx_pos : 0 < ‖x‖ := hx_norm ▸ qNorm_pos hXu hv0
        have hpair : q ⬝ᵥ (B *ᵥ v) = (b_K.flip y) x := by
          change q ⬝ᵥ (B *ᵥ v) = weightedMatrixBilinear hXu hXp B (weightedSpaceEquiv hXu v) y
          rw [← hy_eq, weightedMatrixBilinear_weightedSpaceEquiv]
        rw [hx_norm, hqy_norm, div_le_div_iff₀ (mul_pos hx_pos (hqy_norm ▸ hqy_pos))
          (hqy_norm ▸ hqy_pos), hpair]
        nlinarith [(le_abs_self _).trans (Real.norm_eq_abs _ ▸ (b_K.flip y).le_opNorm x)]
      exact (le_div_iff₀ (hqy_norm ▸ hqy_pos)).mp (hβ_le.trans hsup_le)

/-- On a nonempty constraint index set `m`, a full-row-rank matrix `B` satisfies
`SatisfiesWeightedInfSup X_u X_p B (algInfSup B X_u X_p)`. -/
theorem satisfiesWeightedInfSup_algInfSup [Nonempty m] {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ}
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) (hXu : X_u.PosDef) (hXp : X_p.PosDef) :
    SatisfiesWeightedInfSup X_u X_p B (algInfSup B X_u X_p) := by
  classical
  have hpos := algInfSup_pos hB hXu hXp
  refine satisfiesWeightedInfSup_iff.mpr ⟨hpos, fun q hq ↦ ?_⟩
  let hNormPos := hXp.posDef_invSqrt_mul_mul_invSqrt (hB.posDef_mul_inv_mul_transpose hXu)
  let v : n → ℝ := X_u⁻¹ *ᵥ (Bᵀ *ᵥ q)
  have hXuv : X_u *ᵥ v = Bᵀ *ᵥ q := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv X_u (X_u.isUnit_iff_isUnit_det.mp hXu.isUnit),
      one_mulVec]
  have hv0 : v ≠ 0 := fun h0 ↦
    hq (hB.transpose_mulVec_eq_zero_iff.mp (by rw [← hXuv, h0, mulVec_zero]))
  have hpair : q ⬝ᵥ (B *ᵥ v) = qNormSq X_u v := by
    rw [qNormSq_def, qInner_def, hXuv, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hray : (algInfSup B X_u X_p) ^ 2 * qNormSq X_p q ≤ qNormSq X_u v := by
    have hsym : (CFC.sqrt X_p)ᵀ = CFC.sqrt X_p := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X_p)).isHermitian.eq
    rw [algInfSup_sq_eq_minEigenvalue hB hXu hXp, ← hpair, qNormSq_def, qInner_def]
    simp only [v, mulVec_mulVec, Matrix.mul_assoc]
    have hray0 :=
      hNormPos.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le (CFC.sqrt X_p *ᵥ q)
    rw [dotProduct_mulVec_self_of_mul_self hsym (CFC.sqrt_mul_sqrt_self X_p hXp.posSemidef.nonneg),
      sqrt_mulVec_dotProduct_invSqrt_mul hXp hXp (B * X_u⁻¹ * Bᵀ) q q] at hray0
    simpa only [Matrix.mul_assoc] using hray0
  have hle_norm : algInfSup B X_u X_p * qNorm X_p q ≤ qNorm X_u v :=
    (sq_le_sq₀ (mul_nonneg hpos.le (qNorm_nonneg X_p q)) (qNorm_nonneg X_u v)).mp
      (by rwa [mul_pow, qNorm_sq hXp.posSemidef, qNorm_sq hXu.posSemidef])
  refine ⟨v, hv0, ?_⟩; rw [hpair, ← qNorm_sq hXu.posSemidef, sq]; nlinarith [qNorm_nonneg X_u v]

/-- **Characterization of Full Row Rank via Weighted Algebraic Inf–Sup.** -/
theorem exists_satisfiesWeightedInfSup_iff_hasFullRowRank {X_u : Matrix n n ℝ}
    {X_p : Matrix m m ℝ} (hXu : X_u.PosDef) (hXp : X_p.PosDef) {B : Matrix m n ℝ} :
    (∃ β : ℝ, SatisfiesWeightedInfSup X_u X_p B β) ↔ B.HasFullRowRank := by
  refine ⟨fun ⟨β, hβ⟩ ↦ ?_, fun hB ↦ ?_⟩
  · rw [hasFullRowRank_iff_transpose_mulVec_injective]; intro q₁ q₂ hq; by_contra hne
    have hsub_ne : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨v, hv0, hbound⟩ := (satisfiesWeightedInfSup_iff.mp hβ).2 (q₁ - q₂) hsub_ne
    have hzero : (q₁ - q₂) ⬝ᵥ (B *ᵥ v) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_sub, hq, sub_self, zero_dotProduct]
    linarith [mul_pos (mul_pos hβ.pos (qNorm_pos hXu hv0)) (qNorm_pos hXp hsub_ne)]
  · by_cases hm : Nonempty m
    · exact ⟨algInfSup B X_u X_p, satisfiesWeightedInfSup_algInfSup hB hXu hXp⟩
    · have : IsEmpty m := not_nonempty_iff.mp hm
      exact ⟨1, satisfiesWeightedInfSup_iff.mpr
        ⟨zero_lt_one, fun q hq ↦ (hq (Subsingleton.elim q 0)).elim⟩⟩

/-- Exact comparison with Malkus's `algInfSup` on a nonempty constraint index set `m`. -/
theorem satisfiesWeightedInfSup_iff_le_algInfSup [Nonempty m] {X_u : Matrix n n ℝ}
    {X_p : Matrix m m ℝ} {B : Matrix m n ℝ} (hB : B.HasFullRowRank) (hXu : X_u.PosDef)
    (hXp : X_p.PosDef) {β : ℝ} :
    SatisfiesWeightedInfSup X_u X_p B β ↔ 0 < β ∧ β ≤ algInfSup B X_u X_p := by
  refine ⟨fun h ↦ ⟨h.pos, le_algInfSup_of_forall_exists hXu hXp fun q hq ↦ ?_⟩,
    fun ⟨hβ, hle⟩ ↦ (satisfiesWeightedInfSup_algInfSup hB hXu hXp).mono hβ hle⟩
  obtain ⟨v, hv0, hbound⟩ := (satisfiesWeightedInfSup_iff.mp h).2 q hq
  refine ⟨v, hv0, ?_⟩
  have hBq : v ⬝ᵥ (Bᵀ *ᵥ q) = q ⬝ᵥ (B *ᵥ v) := by
    rw [dotProduct_comm, mulVec_transpose, dotProduct_mulVec]
  rw [hBq]; simpa only [qNorm_def, qNormSq_def, qInner_def] using hbound

end WeightedInfSup

section WeightedTwofoldEquivalence

/-- A 2×2 block-diagonal matrix of positive-definite real matrices is positive definite. -/
theorem posDef_fromBlocks_zero {m l : Type*} [Finite m] [Finite l] {X_p : Matrix m m ℝ}
    {X_lam : Matrix l l ℝ} (hXp : X_p.PosDef) (hXlam : X_lam.PosDef) :
    (fromBlocks X_p (0 : Matrix m l ℝ) (0 : Matrix l m ℝ) X_lam).PosDef := by
  cases nonempty_fintype m; cases nonempty_fintype l
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [IsHermitian, fromBlocks_conjTranspose, hXp.isHermitian.eq, hXlam.isHermitian.eq,
      conjTranspose_zero, conjTranspose_zero]
  · let q : m → ℝ := z ∘ Sum.inl; let μ : l → ℝ := z ∘ Sum.inr
    have hz_eq : Sum.elim q μ = z := by ext (j | k) <;> rfl
    have hqμ : q ≠ 0 ∨ μ ≠ 0 := by
      by_contra hnot; push Not at hnot; apply hz
      rw [← hz_eq, hnot.1, hnot.2]; ext (j | k) <;> rfl
    have hquad : star z ⬝ᵥ (fromBlocks X_p 0 0 X_lam *ᵥ z) = qNormSq X_p q + qNormSq X_lam μ := by
      rw [star_trivial, ← hz_eq, fromBlocks_mulVec]
      simp only [zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, qNormSq_def, qInner_def]
    rw [hquad]
    rcases hqμ with hq | hμ
    · exact add_pos_of_pos_of_nonneg (qNormSq_pos hXp hq) (qNormSq_nonneg hXlam.posSemidef μ)
    · exact add_pos_of_nonneg_of_pos (qNormSq_nonneg hXp.posSemidef q) (qNormSq_pos hXlam hμ)

variable {n m l : Type*} [Fintype n] [Fintype m] [Fintype l]

private lemma satisfiesWeightedInfSup_fromRows_iff_twofoldConstraint
    [DecidableEq n] [DecidableEq m] [DecidableEq l] {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ}
    {X_lam : Matrix l l ℝ} (hXu : X_u.PosDef) (hXp : X_p.PosDef) (hXlam : X_lam.PosDef)
    {B : Matrix m n ℝ} {C : Matrix l n ℝ} {β : ℝ} :
    SatisfiesWeightedInfSup X_u (fromBlocks X_p 0 0 X_lam) (fromRows B C) β ↔
      (ContinuousLinearMap.twofoldConstraint (weightedMatrixBilinear hXu hXp B)
        (weightedMatrixBilinear hXu hXlam C)).flip.SatisfiesInfSupWith β := by
  let ψ : (m ⊕ l → ℝ) ≃ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ l) :=
    (LinearEquiv.sumArrowLequivProdArrow m l ℝ ℝ).trans
      (((weightedSpaceEquiv hXp).prodCongr (weightedSpaceEquiv hXlam)).trans
        (WithLp.linearEquiv 2 ℝ _).symm)
  have hψ (z : m ⊕ l → ℝ) : ‖ψ z‖ = qNorm (fromBlocks X_p 0 0 X_lam) z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (qNorm_nonneg _ z)).mp ?_
    have hz_eq : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by ext (j | k) <;> rfl
    rw [WithLp.prod_norm_sq_eq_of_L2, qNorm_sq (posDef_fromBlocks_zero hXp hXlam).posSemidef]
    change ‖weightedSpaceEquiv hXp (z ∘ Sum.inl)‖ ^ 2 +
      ‖weightedSpaceEquiv hXlam (z ∘ Sum.inr)‖ ^ 2 = _
    rw [norm_weightedSpaceEquiv, norm_weightedSpaceEquiv, qNorm_sq hXp.posSemidef,
      qNorm_sq hXlam.posSemidef, ← hz_eq]
    simp only [qNormSq_def, qInner_def, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add,
      dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl,
      Sum.elim_comp_inr]
  have hpair (v : n → ℝ) (z : m ⊕ l → ℝ) :
      ContinuousLinearMap.twofoldConstraint (weightedMatrixBilinear hXu hXp B)
        (weightedMatrixBilinear hXu hXlam C) (weightedSpaceEquiv hXu v) (ψ z) =
        z ⬝ᵥ (fromRows B C *ᵥ v) := by
    rw [ContinuousLinearMap.twofoldConstraint_apply]
    change weightedMatrixBilinear hXu hXp B (weightedSpaceEquiv hXu v)
        (weightedSpaceEquiv hXp (z ∘ Sum.inl)) +
      weightedMatrixBilinear hXu hXlam C (weightedSpaceEquiv hXu v)
        (weightedSpaceEquiv hXlam (z ∘ Sum.inr)) = _
    rw [weightedMatrixBilinear_weightedSpaceEquiv, weightedMatrixBilinear_weightedSpaceEquiv]
    simp only [fromRows_mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply]
  rw [satisfiesWeightedInfSup_def, infSup_isometry_bridge hXu (posDef_fromBlocks_zero hXp hXlam)
      (weightedSpaceEquiv hXu) ψ _ (norm_weightedSpaceEquiv hXu) hψ hpair ⊤,
    Submodule.map_top, (weightedSpaceEquiv hXu).range]
  exact subtypeL_top_satisfiesInfSupWith_iff _

/-- Quantitative joint-to-left-split weighted inf–sup implication with exact constant `β`. -/
theorem satisfiesWeightedInfSup_split_left_of_fromRows {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ}
    {X_lam : Matrix l l ℝ} (hXu : X_u.PosDef) (hXp : X_p.PosDef) (hXlam : X_lam.PosDef)
    {B : Matrix m n ℝ} {C : Matrix l n ℝ} {β : ℝ}
    (hBC : SatisfiesWeightedInfSup X_u (fromBlocks X_p 0 0 X_lam) (fromRows B C) β) :
    SatisfiesWeightedInfSup X_u X_p B β ∧
      SatisfiesWeightedInfSupOn X_u X_lam C (LinearMap.ker B.mulVecLin) β := by
  classical
  rw [satisfiesWeightedInfSup_fromRows_iff_twofoldConstraint hXu hXp hXlam] at hBC
  obtain ⟨hb, hc⟩ := ContinuousLinearMap.satisfiesInfSupWith_split_left_of_twofoldConstraint hBC
  rw [satisfiesWeightedInfSup_iff_satisfiesInfSupWith hXu hXp,
    satisfiesWeightedInfSupOn_iff_satisfiesInfSupWith hXu hXlam,
    ← ker_weightedMatrixBilinear hXu hXp B]; exact ⟨hb, hc⟩

/-- Quantitative joint-to-right-split weighted inf–sup implication with exact constant `β`. -/
theorem satisfiesWeightedInfSup_split_right_of_fromRows {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ}
    {X_lam : Matrix l l ℝ} (hXu : X_u.PosDef) (hXp : X_p.PosDef) (hXlam : X_lam.PosDef)
    {B : Matrix m n ℝ} {C : Matrix l n ℝ} {β : ℝ}
    (hBC : SatisfiesWeightedInfSup X_u (fromBlocks X_p 0 0 X_lam) (fromRows B C) β) :
    SatisfiesWeightedInfSupOn X_u X_p B (LinearMap.ker C.mulVecLin) β ∧
      SatisfiesWeightedInfSup X_u X_lam C β := by
  classical
  rw [satisfiesWeightedInfSup_fromRows_iff_twofoldConstraint hXu hXp hXlam] at hBC
  obtain ⟨hb, hc⟩ := ContinuousLinearMap.satisfiesInfSupWith_split_right_of_twofoldConstraint hBC
  rw [satisfiesWeightedInfSupOn_iff_satisfiesInfSupWith hXu hXp,
    satisfiesWeightedInfSup_iff_satisfiesInfSupWith hXu hXlam,
    ← ker_weightedMatrixBilinear hXu hXlam C]; exact ⟨hb, hc⟩

/-- **Weighted Matrix Howell–Walkington Equivalence (Left Split).** -/
theorem exists_satisfiesWeightedInfSup_fromRows_iff_left {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ}
    {X_lam : Matrix l l ℝ} (hXu : X_u.PosDef) (hXp : X_p.PosDef) (hXlam : X_lam.PosDef)
    {B : Matrix m n ℝ} {C : Matrix l n ℝ} :
    (∃ β : ℝ, SatisfiesWeightedInfSup X_u (fromBlocks X_p 0 0 X_lam) (fromRows B C) β) ↔
      (∃ β₁ : ℝ, SatisfiesWeightedInfSup X_u X_p B β₁) ∧
        (∃ β₂ : ℝ, SatisfiesWeightedInfSupOn X_u X_lam C (LinearMap.ker B.mulVecLin) β₂) := by
  classical
  have h := ContinuousLinearMap.exists_satisfiesInfSupWith_twofoldConstraint_iff_left
    (b := weightedMatrixBilinear hXu hXp B) (c := weightedMatrixBilinear hXu hXlam C)
  rw [ker_weightedMatrixBilinear hXu hXp B] at h
  simp_rw [satisfiesWeightedInfSup_fromRows_iff_twofoldConstraint hXu hXp hXlam,
    satisfiesWeightedInfSup_iff_satisfiesInfSupWith hXu hXp,
    satisfiesWeightedInfSupOn_iff_satisfiesInfSupWith hXu hXlam]; exact h

/-- **Weighted Matrix Howell–Walkington Equivalence (Right Split).** -/
theorem exists_satisfiesWeightedInfSup_fromRows_iff_right {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ}
    {X_lam : Matrix l l ℝ} (hXu : X_u.PosDef) (hXp : X_p.PosDef) (hXlam : X_lam.PosDef)
    {B : Matrix m n ℝ} {C : Matrix l n ℝ} :
    (∃ β : ℝ, SatisfiesWeightedInfSup X_u (fromBlocks X_p 0 0 X_lam) (fromRows B C) β) ↔
      (∃ β₁ : ℝ, SatisfiesWeightedInfSupOn X_u X_p B (LinearMap.ker C.mulVecLin) β₁) ∧
        (∃ β₂ : ℝ, SatisfiesWeightedInfSup X_u X_lam C β₂) := by
  classical
  have h := ContinuousLinearMap.exists_satisfiesInfSupWith_twofoldConstraint_iff_right
    (b := weightedMatrixBilinear hXu hXp B) (c := weightedMatrixBilinear hXu hXlam C)
  rw [ker_weightedMatrixBilinear hXu hXlam C] at h
  simp_rw [satisfiesWeightedInfSup_fromRows_iff_twofoldConstraint hXu hXp hXlam,
    satisfiesWeightedInfSupOn_iff_satisfiesInfSupWith hXu hXp,
    satisfiesWeightedInfSup_iff_satisfiesInfSupWith hXu hXlam]; exact h

/-- Equivalence between `(fromRows B C).HasFullRowRank` and left-split weighted inf–sup. -/
theorem fromRows_hasFullRowRank_iff_weightedInfSup_left {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ}
    {X_lam : Matrix l l ℝ} (hXu : X_u.PosDef) (hXp : X_p.PosDef) (hXlam : X_lam.PosDef)
    {B : Matrix m n ℝ} {C : Matrix l n ℝ} :
    (fromRows B C).HasFullRowRank ↔
      (∃ β₁ : ℝ, SatisfiesWeightedInfSup X_u X_p B β₁) ∧
        (∃ β₂ : ℝ, SatisfiesWeightedInfSupOn X_u X_lam C (LinearMap.ker B.mulVecLin) β₂) :=
  (exists_satisfiesWeightedInfSup_iff_hasFullRowRank hXu
    (posDef_fromBlocks_zero hXp hXlam)).symm.trans
    (exists_satisfiesWeightedInfSup_fromRows_iff_left hXu hXp hXlam)

/-- Equivalence between `(fromRows B C).HasFullRowRank` and right-split weighted inf–sup. -/
theorem fromRows_hasFullRowRank_iff_weightedInfSup_right {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ}
    {X_lam : Matrix l l ℝ} (hXu : X_u.PosDef) (hXp : X_p.PosDef) (hXlam : X_lam.PosDef)
    {B : Matrix m n ℝ} {C : Matrix l n ℝ} :
    (fromRows B C).HasFullRowRank ↔
      (∃ β₁ : ℝ, SatisfiesWeightedInfSupOn X_u X_p B (LinearMap.ker C.mulVecLin) β₁) ∧
        (∃ β₂ : ℝ, SatisfiesWeightedInfSup X_u X_lam C β₂) :=
  (exists_satisfiesWeightedInfSup_iff_hasFullRowRank hXu
    (posDef_fromBlocks_zero hXp hXlam)).symm.trans
    (exists_satisfiesWeightedInfSup_fromRows_iff_right hXu hXp hXlam)

/-- Symmetry of the two split weighted algebraic inf–sup conditions. -/
theorem weightedInfSup_split_left_iff_right {X_u : Matrix n n ℝ} {X_p : Matrix m m ℝ}
    {X_lam : Matrix l l ℝ} (hXu : X_u.PosDef) (hXp : X_p.PosDef) (hXlam : X_lam.PosDef)
    {B : Matrix m n ℝ} {C : Matrix l n ℝ} :
    ((∃ β₁ : ℝ, SatisfiesWeightedInfSup X_u X_p B β₁) ∧
      (∃ β₂ : ℝ, SatisfiesWeightedInfSupOn X_u X_lam C (LinearMap.ker B.mulVecLin) β₂)) ↔
      ((∃ β₁ : ℝ, SatisfiesWeightedInfSupOn X_u X_p B (LinearMap.ker C.mulVecLin) β₁) ∧
        (∃ β₂ : ℝ, SatisfiesWeightedInfSup X_u X_lam C β₂)) :=
  (exists_satisfiesWeightedInfSup_fromRows_iff_left hXu hXp hXlam).symm.trans
    (exists_satisfiesWeightedInfSup_fromRows_iff_right hXu hXp hXlam)

end WeightedTwofoldEquivalence

/-! ### 3. Kronecker & Block-Stacked Kronecker Constrained Inf–Sup Transfer -/

section KroneckerInfSup

private lemma transpose_mulVec_norm_sq_ge_of_satisfiesWeightedInfSup_one
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℝ} {β : ℝ} (hM : SatisfiesWeightedInfSup 1 1 M β) (y : m → ℝ) :
    β ^ 2 * (y ⬝ᵥ y) ≤ (Mᵀ *ᵥ y) ⬝ᵥ (Mᵀ *ᵥ y) := by
  by_cases hy : y = 0
  · simp [hy]
  · obtain ⟨w, hw0, hbound⟩ := (satisfiesWeightedInfSup_iff.mp hM).2 y hy
    have hw_pos : 0 < qNorm 1 w := qNorm_pos PosDef.one hw0
    have hdot : y ⬝ᵥ (M *ᵥ w) = qInner 1 (Mᵀ *ᵥ y) w := by
      rw [qInner_one, dotProduct_mulVec, ← mulVec_transpose]
    have hcs : y ⬝ᵥ (M *ᵥ w) ≤ qNorm 1 (Mᵀ *ᵥ y) * qNorm 1 w := by
      rw [hdot]
      exact (le_abs_self _).trans (abs_qInner_le_qNorm_mul_qNorm PosSemidef.one (Mᵀ *ᵥ y) w)
    have hlin : β * qNorm 1 y ≤ qNorm 1 (Mᵀ *ᵥ y) := le_of_mul_le_mul_right (by linarith) hw_pos
    have hsq := (sq_le_sq₀ (mul_nonneg hM.pos.le (qNorm_nonneg 1 y))
      (qNorm_nonneg 1 (Mᵀ *ᵥ y))).mpr hlin
    rwa [mul_pow, qNorm_sq PosSemidef.one, qNorm_sq PosSemidef.one, qNormSq_one, qNormSq_one] at hsq

private lemma dotProduct_kronecker_transpose_mulVec
    {m_s n_s m_t n_t : Type*} [Fintype m_s] [Fintype n_s] [Fintype m_t] [Fintype n_t]
    (B : Matrix m_s n_s ℝ) (Ψ : Matrix n_t m_t ℝ)
    (q : m_s × m_t → ℝ) (v : n_s × n_t → ℝ) :
    q ⬝ᵥ ((B ⊗ₖ Ψᵀ) *ᵥ v) =
      ∑ i_t : n_t,
        (fun j_s ↦ (Ψ *ᵥ fun j_t ↦ q (j_s, j_t)) i_t) ⬝ᵥ (B *ᵥ fun i_s ↦ v (i_s, i_t)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kronecker_apply, transpose_apply]
  have hL :
      (∑ j_s : m_s, ∑ j_t : m_t, q (j_s, j_t) *
        ∑ i_s : n_s, ∑ i_t : n_t, B j_s i_s * Ψ i_t j_t * v (i_s, i_t)) =
      ∑ i_t : n_t, ∑ j_s : m_s, ∑ j_t : m_t, ∑ i_s : n_s,
        q (j_s, j_t) * (B j_s i_s * Ψ i_t j_t * v (i_s, i_t)) := by
    simp_rw [Finset.mul_sum]
    have h1 :
        (∑ j_s : m_s, ∑ j_t : m_t, ∑ i_s : n_s, ∑ i_t : n_t,
          q (j_s, j_t) * (B j_s i_s * Ψ i_t j_t * v (i_s, i_t))) =
        ∑ j_s : m_s, ∑ j_t : m_t, ∑ i_t : n_t, ∑ i_s : n_s,
          q (j_s, j_t) * (B j_s i_s * Ψ i_t j_t * v (i_s, i_t)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have h2 :
        (∑ j_s : m_s, ∑ j_t : m_t, ∑ i_t : n_t, ∑ i_s : n_s,
          q (j_s, j_t) * (B j_s i_s * Ψ i_t j_t * v (i_s, i_t))) =
        ∑ j_s : m_s, ∑ i_t : n_t, ∑ j_t : m_t, ∑ i_s : n_s,
          q (j_s, j_t) * (B j_s i_s * Ψ i_t j_t * v (i_s, i_t)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h1, h2, Finset.sum_comm]
  rw [hL]
  refine Finset.sum_congr rfl fun i_t _ ↦ Finset.sum_congr rfl fun j_s _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j_t _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i_s _ ↦ by ring

/-- **Kronecker Constrained Inf–Sup Transfer:** Euclidean inf–sup of `B` on `ker C` with `β_s` and
of `Ψᵀ` with `β_t` transfers to `B ⊗ₖ Ψᵀ` on `ker (C ⊗ₖ Ξᵀ)` with product constant `β_s * β_t`. -/
theorem satisfiesWeightedInfSupOn_kronecker_ker
    {m_s n_s l_s m_t n_t l_t : Type*}
    [Fintype m_s] [DecidableEq m_s] [Fintype n_s] [DecidableEq n_s]
    [Fintype m_t] [DecidableEq m_t] [Fintype n_t] [DecidableEq n_t]
    {B : Matrix m_s n_s ℝ} {C : Matrix l_s n_s ℝ}
    {Ψ : Matrix n_t m_t ℝ} (Ξ : Matrix n_t l_t ℝ) {β_s β_t : ℝ}
    (hBs : SatisfiesWeightedInfSupOn 1 1 B (LinearMap.ker C.mulVecLin) β_s)
    (hΨt : SatisfiesWeightedInfSup 1 1 Ψᵀ β_t) :
    SatisfiesWeightedInfSupOn 1 1 (B ⊗ₖ Ψᵀ)
      (LinearMap.ker (C ⊗ₖ Ξᵀ).mulVecLin) (β_s * β_t) := by
  have hβs : 0 < β_s := hBs.pos
  have hβt : 0 < β_t := hΨt.pos
  let K_C : Submodule ℝ (EuclideanSpace ℝ n_s) :=
    (LinearMap.ker C.mulVecLin).comap (EuclideanSpace.equiv n_s ℝ).toLinearMap
  let P₀ : EuclideanSpace ℝ n_s →L[ℝ] EuclideanSpace ℝ n_s := K_C.starProjection
  let L_s : (m_s → ℝ) → (n_s → ℝ) := fun y_s ↦ (P₀ (WithLp.toLp 2 (Bᵀ *ᵥ y_s))).ofLp
  have hL_ker (y_s : m_s → ℝ) : C *ᵥ L_s y_s = 0 :=
    K_C.starProjection_apply_mem (WithLp.toLp 2 (Bᵀ *ᵥ y_s))
  have hL_pair (y_s : m_s → ℝ) : y_s ⬝ᵥ (B *ᵥ L_s y_s) = L_s y_s ⬝ᵥ L_s y_s := by
    let z := WithLp.toLp 2 (Bᵀ *ᵥ y_s)
    have hidem : P₀ (P₀ z) = P₀ z :=
      K_C.starProjection_eq_self_iff.mpr (K_C.starProjection_apply_mem z)
    have h1 : y_s ⬝ᵥ (B *ᵥ L_s y_s) = ⟪z, P₀ z⟫_ℝ := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
      simp only [z, L_s, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
    have h2 : ⟪z, P₀ z⟫_ℝ = ⟪P₀ z, P₀ z⟫_ℝ := by
      calc ⟪z, P₀ z⟫_ℝ = ⟪z, P₀ (P₀ z)⟫_ℝ := by rw [hidem]
        _ = ⟪P₀ z, P₀ z⟫_ℝ := (K_C.inner_starProjection_left_eq_right z (P₀ z)).symm
    have h3 : ⟪P₀ z, P₀ z⟫_ℝ = L_s y_s ⬝ᵥ L_s y_s := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]; rfl
    rw [h1, h2, h3]
  have hL_bound (y_s : m_s → ℝ) : β_s ^ 2 * (y_s ⬝ᵥ y_s) ≤ L_s y_s ⬝ᵥ L_s y_s := by
    by_cases hy_s : y_s = 0
    · simp only [hy_s, dotProduct_zero, mul_zero]
      simpa only [star_trivial] using dotProduct_star_self_nonneg (L_s 0)
    · obtain ⟨w, hwK, hw0, hbound⟩ := (satisfiesWeightedInfSupOn_iff.mp hBs).2 y_s hy_s
      let w_E : EuclideanSpace ℝ n_s := WithLp.toLp 2 w
      have hw_fix : P₀ w_E = w_E := K_C.starProjection_eq_self_iff.mpr hwK
      let z := WithLp.toLp 2 (Bᵀ *ᵥ y_s)
      have hpair : y_s ⬝ᵥ (B *ᵥ w) = ⟪P₀ z, w_E⟫_ℝ := by
        calc y_s ⬝ᵥ (B *ᵥ w) = (Bᵀ *ᵥ y_s) ⬝ᵥ w := by rw [dotProduct_mulVec, ← mulVec_transpose]
          _ = ⟪z, P₀ w_E⟫_ℝ := by
              rw [hw_fix]
              simp only [z, w_E, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
                mul_comm]
          _ = ⟪P₀ z, w_E⟫_ℝ := (K_C.inner_starProjection_left_eq_right z w_E).symm
      have hnorm_P : ‖P₀ z‖ = qNorm 1 (L_s y_s) :=
        (sq_eq_sq₀ (norm_nonneg _) (qNorm_nonneg 1 _)).mp <| by
          rw [← real_inner_self_eq_norm_sq (P₀ z), qNorm_sq PosSemidef.one, qNormSq_one]
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]; rfl
      have hnorm_w : ‖w_E‖ = qNorm 1 w :=
        (sq_eq_sq₀ (norm_nonneg _) (qNorm_nonneg 1 _)).mp <| by
          rw [← real_inner_self_eq_norm_sq w_E, qNorm_sq PosSemidef.one, qNormSq_one]
          simp only [w_E, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      have hcs : y_s ⬝ᵥ (B *ᵥ w) ≤ qNorm 1 (L_s y_s) * qNorm 1 w := by
        rw [hpair, ← hnorm_P, ← hnorm_w]; exact real_inner_le_norm (P₀ z) w_E
      have hlin : β_s * qNorm 1 y_s ≤ qNorm 1 (L_s y_s) :=
        le_of_mul_le_mul_right (by linarith) (qNorm_pos PosDef.one hw0)
      have hsq := (sq_le_sq₀ (mul_nonneg hβs.le (qNorm_nonneg 1 y_s))
        (qNorm_nonneg 1 (L_s y_s))).mpr hlin
      rwa [mul_pow, qNorm_sq PosSemidef.one, qNorm_sq PosSemidef.one, qNormSq_one,
        qNormSq_one] at hsq
  have hΨ_bound (z_t : m_t → ℝ) : β_t ^ 2 * (z_t ⬝ᵥ z_t) ≤ (Ψ *ᵥ z_t) ⬝ᵥ (Ψ *ᵥ z_t) := by
    simpa only [transpose_transpose] using
      transpose_mulVec_norm_sq_ge_of_satisfiesWeightedInfSup_one hΨt z_t
  rw [satisfiesWeightedInfSupOn_iff]
  refine ⟨mul_pos hβs hβt, fun q hq ↦ ?_⟩
  let u : m_s × n_t → ℝ := fun ji ↦ (Ψ *ᵥ fun j_t ↦ q (ji.1, j_t)) ji.2
  let v : n_s × n_t → ℝ := fun ii ↦ L_s (fun j_s ↦ u (j_s, ii.2)) ii.1
  have hv_ker : v ∈ LinearMap.ker (C ⊗ₖ Ξᵀ).mulVecLin := by
    change (C ⊗ₖ Ξᵀ) *ᵥ v = 0; ext ⟨r_s, r_t⟩
    simp only [Pi.zero_apply, mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, v]
    have hswap :
        (∑ c_s : n_s, ∑ c_t : n_t, C r_s c_s * Ξᵀ r_t c_t * L_s (fun j_s ↦ u (j_s, c_t)) c_s) =
        ∑ c_t : n_t, Ξᵀ r_t c_t * (C *ᵥ L_s (fun j_s ↦ u (j_s, c_t))) r_s := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c_t _ ↦ ?_
      simp only [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hswap]; simp [hL_ker]
  have hv_pair : q ⬝ᵥ ((B ⊗ₖ Ψᵀ) *ᵥ v) = v ⬝ᵥ v := by
    rw [dotProduct_kronecker_transpose_mulVec]
    exact (Finset.sum_congr rfl fun i_t _ ↦ hL_pair (fun j_s ↦ u (j_s, i_t))).trans
      (by simp only [dotProduct, Fintype.sum_prod_type, v]; exact Finset.sum_comm)
  have hv_sq : (β_s * β_t) ^ 2 * (q ⬝ᵥ q) ≤ v ⬝ᵥ v := by
    have hstep1 : β_s ^ 2 * (u ⬝ᵥ u) ≤ v ⬝ᵥ v := by
      have hv_sum : v ⬝ᵥ v =
          ∑ i_t : n_t, L_s (fun j_s ↦ u (j_s, i_t)) ⬝ᵥ L_s (fun j_s ↦ u (j_s, i_t)) := by
        simp only [dotProduct, Fintype.sum_prod_type, v]; exact Finset.sum_comm
      have hu_sum : β_s ^ 2 * (u ⬝ᵥ u) =
          ∑ i_t : n_t, β_s ^ 2 * ((fun j_s ↦ u (j_s, i_t)) ⬝ᵥ fun j_s ↦ u (j_s, i_t)) := by
        simp only [dotProduct, Fintype.sum_prod_type]; rw [Finset.sum_comm, Finset.mul_sum]
      rw [hv_sum, hu_sum]; exact Finset.sum_le_sum fun _ _ ↦ hL_bound _
    have hstep2 : β_t ^ 2 * (q ⬝ᵥ q) ≤ u ⬝ᵥ u := by
      have hu_sum : u ⬝ᵥ u =
          ∑ j_s : m_s, (Ψ *ᵥ fun j_t ↦ q (j_s, j_t)) ⬝ᵥ (Ψ *ᵥ fun j_t ↦ q (j_s, j_t)) := by
        simp only [dotProduct, Fintype.sum_prod_type, u]
      have hq_sum : β_t ^ 2 * (q ⬝ᵥ q) =
          ∑ j_s : m_s, β_t ^ 2 * ((fun j_t ↦ q (j_s, j_t)) ⬝ᵥ fun j_t ↦ q (j_s, j_t)) := by
        simp only [dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
      rw [hu_sum, hq_sum]; exact Finset.sum_le_sum fun _ _ ↦ hΨ_bound _
    nlinarith [mul_le_mul_of_nonneg_left hstep2 (sq_nonneg β_s), sq_nonneg β_s]
  have hv0 : v ≠ 0 := fun h0 ↦ by
    have hq_pos : 0 < q ⬝ᵥ q := by simpa only [qNormSq_one] using qNormSq_pos PosDef.one hq
    rw [h0, dotProduct_zero] at hv_sq
    linarith [mul_pos (sq_pos_of_pos (mul_pos hβs hβt)) hq_pos]
  have hv_norm : (β_s * β_t) * qNorm 1 q ≤ qNorm 1 v :=
    (sq_le_sq₀ (mul_nonneg (mul_pos hβs hβt).le (qNorm_nonneg 1 q)) (qNorm_nonneg 1 v)).mp
      (by rwa [mul_pow, qNorm_sq PosSemidef.one, qNorm_sq PosSemidef.one, qNormSq_one, qNormSq_one])
  refine ⟨v, hv_ker, hv0, ?_⟩
  rw [hv_pair, ← qNormSq_one, ← qNorm_sq PosSemidef.one, sq]; nlinarith [qNorm_nonneg 1 v]

/-- Unconstrained Kronecker inf–sup transfer with product constant `β_s * β_t`. -/
theorem satisfiesWeightedInfSup_kronecker {m_s n_s m_t n_t : Type*}
    [Fintype m_s] [DecidableEq m_s] [Fintype n_s] [DecidableEq n_s]
    [Fintype m_t] [DecidableEq m_t] [Fintype n_t] [DecidableEq n_t]
    {B : Matrix m_s n_s ℝ} {Ψ : Matrix n_t m_t ℝ} {β_s β_t : ℝ}
    (hBs : SatisfiesWeightedInfSup 1 1 B β_s) (hΨt : SatisfiesWeightedInfSup 1 1 Ψᵀ β_t) :
    SatisfiesWeightedInfSup 1 1 (B ⊗ₖ Ψᵀ) (β_s * β_t) := by
  have hks : LinearMap.ker (0 : Matrix (Fin 2) n_s ℝ).mulVecLin = ⊤ := by
    rw [Matrix.mulVecLin_zero, LinearMap.ker_zero]
  have hkst :
      LinearMap.ker ((0 : Matrix (Fin 2) n_s ℝ) ⊗ₖ (0 : Matrix n_t (Fin 2) ℝ)ᵀ).mulVecLin = ⊤ := by
    rw [zero_kronecker, Matrix.mulVecLin_zero, LinearMap.ker_zero]
  rw [satisfiesWeightedInfSup_def] at hBs ⊢; rw [← hks] at hBs; rw [← hkst]
  exact satisfiesWeightedInfSupOn_kronecker_ker (0 : Matrix n_t (Fin 2) ℝ) hBs hΨt

/-- If `B` and `Ψᵀ` have full row rank over `ℝ`, then `B ⊗ₖ Ψᵀ` has full row rank. -/
theorem HasFullRowRank.kronecker_transpose {m_s n_s m_t n_t : Type*}
    [Finite m_s] [Fintype n_s] [Finite m_t] [Fintype n_t]
    {B : Matrix m_s n_s ℝ} {Ψ : Matrix n_t m_t ℝ}
    (hB : B.HasFullRowRank) (hΨ : Ψᵀ.HasFullRowRank) : (B ⊗ₖ Ψᵀ).HasFullRowRank := by
  classical
  cases nonempty_fintype m_s; cases nonempty_fintype m_t
  obtain ⟨β_s, hβs⟩ := (exists_satisfiesWeightedInfSup_iff_hasFullRowRank .one .one).mpr hB
  obtain ⟨β_t, hβt⟩ := (exists_satisfiesWeightedInfSup_iff_hasFullRowRank .one .one).mpr hΨ
  exact (exists_satisfiesWeightedInfSup_iff_hasFullRowRank .one .one).mp
    ⟨β_s * β_t, satisfiesWeightedInfSup_kronecker hβs hβt⟩

end KroneckerInfSup

section StackedKronecker

variable {K n_s n_t : Type*} {l m_t : K → Type*}

/-- Vertically stacked matrix `Matrix (Σ k, l k) n_s R` assembling row blocks `C k`. -/
def stackedRows {R : Type*} (C : (k : K) → Matrix (l k) n_s R) : Matrix (Σ k, l k) n_s R :=
  Matrix.of fun kr c_s ↦ C kr.1 kr.2 c_s

/-- Definitional unfolding of `Matrix.stackedRows`. -/
theorem stackedRows_def {R : Type*} (C : (k : K) → Matrix (l k) n_s R) :
    stackedRows C = Matrix.of fun kr c_s ↦ C kr.1 kr.2 c_s := by rfl

@[simp, grind =]
theorem stackedRows_apply {R : Type*} (C : (k : K) → Matrix (l k) n_s R)
    (k : K) (r_s : l k) (c_s : n_s) : stackedRows C ⟨k, r_s⟩ c_s = C k r_s c_s := by rfl

/-- Multi-block row-stacked Kronecker matrix assembling `C k ⊗ₖ (Ψ k)ᵀ` across `k : K`. -/
def stackedKronecker {R : Type*} [Mul R] (C : (k : K) → Matrix (l k) n_s R)
    (Ψ : (k : K) → Matrix n_t (m_t k) R) : Matrix (Σ k, l k × m_t k) (n_s × n_t) R :=
  Matrix.of fun krr cc ↦ C krr.1 krr.2.1 cc.1 * Ψ krr.1 cc.2 krr.2.2

/-- Definitional unfolding of `Matrix.stackedKronecker`. -/
theorem stackedKronecker_def {R : Type*} [Mul R] (C : (k : K) → Matrix (l k) n_s R)
    (Ψ : (k : K) → Matrix n_t (m_t k) R) : stackedKronecker C Ψ =
      Matrix.of fun krr cc ↦ C krr.1 krr.2.1 cc.1 * Ψ krr.1 cc.2 krr.2.2 := by rfl

@[simp, grind =]
theorem stackedKronecker_apply {R : Type*} [Mul R] (C : (k : K) → Matrix (l k) n_s R)
    (Ψ : (k : K) → Matrix n_t (m_t k) R) (k : K) (r_s : l k) (r_t : m_t k) (c_s : n_s)
    (c_t : n_t) : stackedKronecker C Ψ ⟨k, r_s, r_t⟩ (c_s, c_t) = C k r_s c_s * Ψ k c_t r_t := by
  rfl

private lemma stackedKronecker_transpose_mulVec_apply [Fintype K] [∀ k, Fintype (l k)]
    [∀ k, Fintype (m_t k)] (C : (k : K) → Matrix (l k) n_s ℝ) (Ψ : (k : K) → Matrix n_t (m_t k) ℝ)
    (y : (Σ k, l k × m_t k) → ℝ) (i_s : n_s) (i_t : n_t) :
    ((stackedKronecker C Ψ)ᵀ *ᵥ y) (i_s, i_t) =
      ((stackedRows C)ᵀ *ᵥ fun kr ↦ ((Ψ kr.1) *ᵥ fun r_t ↦ y ⟨kr.1, kr.2, r_t⟩) i_t) i_s := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type, transpose_apply,
    stackedKronecker_apply, stackedRows_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Multi-Block Stacked Kronecker Full Row Rank.** -/
theorem HasFullRowRank.stackedKronecker [Finite K] [∀ k, Finite (l k)] [∀ k, Finite (m_t k)]
    [Fintype n_s] [Fintype n_t] {C : (k : K) → Matrix (l k) n_s ℝ}
    {Ψ : (k : K) → Matrix n_t (m_t k) ℝ} (hC : (stackedRows C).HasFullRowRank)
    (hΨ : ∀ k : K, (Ψ k)ᵀ.HasFullRowRank) : (Matrix.stackedKronecker C Ψ).HasFullRowRank := by
  cases nonempty_fintype K; have := fun k ↦ Fintype.ofFinite (l k)
  have := fun k ↦ Fintype.ofFinite (m_t k)
  rw [hasFullRowRank_iff_transpose_mulVec_injective]; intro y₁ y₂ hy
  have hsub : (Matrix.stackedKronecker C Ψ)ᵀ *ᵥ (y₁ - y₂) = 0 := by rw [mulVec_sub, hy, sub_self]
  suffices h0 : y₁ - y₂ = 0 from sub_eq_zero.mp h0
  set y := y₁ - y₂
  have hslice_t (i_t : n_t) :
      (fun kr : Σ k, l k ↦ ((Ψ kr.1) *ᵥ fun r_t ↦ y ⟨kr.1, kr.2, r_t⟩) i_t) = 0 :=
    hC.transpose_mulVec_eq_zero_iff.mp <| funext fun i_s ↦ by
      rw [← stackedKronecker_transpose_mulVec_apply C Ψ y i_s i_t]; exact congrFun hsub (i_s, i_t)
  ext ⟨k, r_s, r_t⟩
  have hΨk : (Ψ k)ᵀᵀ *ᵥ (fun r_t' ↦ y ⟨k, r_s, r_t'⟩) = 0 := by
    rw [transpose_transpose]; ext i_t; exact congrFun (hslice_t i_t) ⟨k, r_s⟩
  exact congrFun ((hΨ k).transpose_mulVec_eq_zero_iff.mp hΨk) r_t

section StackedKroneckerInfSup

variable [Fintype K] [DecidableEq K] [∀ k, Fintype (l k)] [∀ k, DecidableEq (l k)]
  [∀ k, Fintype (m_t k)] [∀ k, DecidableEq (m_t k)]
  [Fintype n_s] [DecidableEq n_s] [Fintype n_t] [DecidableEq n_t]

/-- **Quantitative Multi-Block Stacked Kronecker Inf–Sup Transfer** with constant `β_s * β_t`. -/
theorem satisfiesWeightedInfSup_stackedKronecker
    {C : (k : K) → Matrix (l k) n_s ℝ} {Ψ : (k : K) → Matrix n_t (m_t k) ℝ} {β_s β_t : ℝ}
    (hC : SatisfiesWeightedInfSup 1 1 (stackedRows C) β_s)
    (hβt : 0 < β_t) (hΨ : ∀ k : K, SatisfiesWeightedInfSup 1 1 (Ψ k)ᵀ β_t) :
    SatisfiesWeightedInfSup 1 1 (stackedKronecker C Ψ) (β_s * β_t) := by
  have hβs : 0 < β_s := hC.pos
  rw [satisfiesWeightedInfSup_iff]
  refine ⟨mul_pos hβs hβt, fun y hy ↦ ?_⟩
  let v : n_s × n_t → ℝ := (stackedKronecker C Ψ)ᵀ *ᵥ y
  let u : (Σ k, l k) → n_t → ℝ := fun kr i_t ↦ ((Ψ kr.1) *ᵥ fun r_t ↦ y ⟨kr.1, kr.2, r_t⟩) i_t
  have hv_sq : (β_s * β_t) ^ 2 * (y ⬝ᵥ y) ≤ v ⬝ᵥ v := by
    have hstep1 : β_s ^ 2 * (∑ i_t : n_t, (fun kr ↦ u kr i_t) ⬝ᵥ (fun kr ↦ u kr i_t)) ≤ v ⬝ᵥ v := by
      have hv_sum : v ⬝ᵥ v = ∑ i_t : n_t,
          ((stackedRows C)ᵀ *ᵥ fun kr ↦ u kr i_t) ⬝ᵥ ((stackedRows C)ᵀ *ᵥ fun kr ↦ u kr i_t) := by
        simp only [dotProduct, Fintype.sum_prod_type, v, stackedKronecker_transpose_mulVec_apply, u]
        exact Finset.sum_comm
      rw [hv_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun _ _ ↦
        transpose_mulVec_norm_sq_ge_of_satisfiesWeightedInfSup_one hC _
    have hstep2 :
        β_t ^ 2 * (y ⬝ᵥ y) ≤ ∑ i_t : n_t, (fun kr ↦ u kr i_t) ⬝ᵥ (fun kr ↦ u kr i_t) := by
      have hu_swap : (∑ i_t : n_t, (fun kr ↦ u kr i_t) ⬝ᵥ (fun kr ↦ u kr i_t)) =
          ∑ k : K, ∑ r_s : l k,
            ((Ψ k) *ᵥ fun r_t ↦ y ⟨k, r_s, r_t⟩) ⬝ᵥ ((Ψ k) *ᵥ fun r_t ↦ y ⟨k, r_s, r_t⟩) := by
        simp only [dotProduct, Fintype.sum_sigma, u]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hy_sum : β_t ^ 2 * (y ⬝ᵥ y) = ∑ k : K, ∑ r_s : l k,
          β_t ^ 2 * ((fun r_t ↦ y ⟨k, r_s, r_t⟩) ⬝ᵥ fun r_t ↦ y ⟨k, r_s, r_t⟩) := by
        simp only [dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum]
      rw [hu_swap, hy_sum]
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun _ _ ↦ ?_
      simpa only [transpose_transpose] using
        transpose_mulVec_norm_sq_ge_of_satisfiesWeightedInfSup_one (hΨ k) _
    nlinarith [mul_le_mul_of_nonneg_left hstep2 (sq_nonneg β_s), sq_nonneg β_s]
  have hv0 : v ≠ 0 := fun h0 ↦ by
    have hy_pos : 0 < y ⬝ᵥ y := by simpa only [qNormSq_one] using qNormSq_pos PosDef.one hy
    rw [h0, dotProduct_zero] at hv_sq
    linarith [mul_pos (sq_pos_of_pos (mul_pos hβs hβt)) hy_pos]
  have hv_pair : y ⬝ᵥ (stackedKronecker C Ψ *ᵥ v) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have hv_norm : (β_s * β_t) * qNorm 1 y ≤ qNorm 1 v :=
    (sq_le_sq₀ (mul_nonneg (mul_pos hβs hβt).le (qNorm_nonneg 1 y)) (qNorm_nonneg 1 v)).mp
      (by rwa [mul_pow, qNorm_sq PosSemidef.one, qNorm_sq PosSemidef.one, qNormSq_one, qNormSq_one])
  refine ⟨v, hv0, ?_⟩
  rw [hv_pair, ← qNormSq_one, ← qNorm_sq PosSemidef.one, sq]; nlinarith [qNorm_nonneg 1 v]

/-- Nonempty-index specialization of `satisfiesWeightedInfSup_stackedKronecker`. -/
theorem satisfiesWeightedInfSup_stackedKronecker_of_nonempty [Nonempty K]
    {C : (k : K) → Matrix (l k) n_s ℝ} {Ψ : (k : K) → Matrix n_t (m_t k) ℝ} {β_s β_t : ℝ}
    (hC : SatisfiesWeightedInfSup 1 1 (stackedRows C) β_s)
    (hΨ : ∀ k : K, SatisfiesWeightedInfSup 1 1 (Ψ k)ᵀ β_t) :
    SatisfiesWeightedInfSup 1 1 (stackedKronecker C Ψ) (β_s * β_t) :=
  let ⟨k₀⟩ := ‹Nonempty K›; satisfiesWeightedInfSup_stackedKronecker hC (hΨ k₀).pos hΨ

end StackedKroneckerInfSup

end StackedKronecker

/-! ### 4. Domain-Authentic `[Nontrivial]` Witnesses & Sharpness Counterexamples -/

section Witnesses

private lemma satisfiesWeightedInfSup_one_of_isometric_section
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℝ} (g : (m → ℝ) → (n → ℝ))
    (hnorm : ∀ q : m → ℝ, g q ⬝ᵥ g q = q ⬝ᵥ q) (hsec : ∀ q : m → ℝ, q ⬝ᵥ (M *ᵥ g q) = q ⬝ᵥ q) :
    SatisfiesWeightedInfSup 1 1 M 1 := by
  rw [satisfiesWeightedInfSup_iff]
  refine ⟨zero_lt_one, fun q hq ↦ ?_⟩
  have hgv0 : g q ≠ 0 := fun h0 ↦ by
    have hq_pos : 0 < q ⬝ᵥ q := by simpa only [qNormSq_one] using qNormSq_pos PosDef.one hq
    have hgn := hnorm q; rw [h0, dotProduct_zero] at hgn; linarith
  refine ⟨g q, hgv0, ?_⟩
  have hqn : qNorm 1 (g q) = qNorm 1 q := by
    rw [qNorm_def, qNorm_def, qNormSq_one, qNormSq_one, hnorm q]
  rw [one_mul, hqn, ← sq, qNorm_sq PosSemidef.one, qNormSq_one, hsec q]

/-- **Nonsymmetric Coercive Twofold Saddle-Point Witness on `Fin 3`:** concrete nonsymmetric
coercive `A`, `B = [[1, 0, 0]]`, and `C = [[0, 1, 0]]` satisfying all three Howell–Walkington
conditions with constant `1` and `IsUnit (scaledTwofoldSaddleMatrix γ A B C)` for every `γ ≠ 0`. -/
theorem exists_twofoldSaddleMatrix_nonsymm_witness_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Matrix (Fin 1) (Fin 3) ℝ),
      ¬ A.IsSymm ∧ (∀ v : Fin 3 → ℝ, 1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) ∧
      SatisfiesWeightedInfSup 1 1 (fromRows B C) 1 ∧ SatisfiesWeightedInfSup 1 1 B 1 ∧
      SatisfiesWeightedInfSupOn 1 1 C (LinearMap.ker B.mulVecLin) 1 ∧
      SatisfiesWeightedInfSupOn 1 1 B (LinearMap.ker C.mulVecLin) 1 ∧
      SatisfiesWeightedInfSup 1 1 C 1 ∧
      (∀ γ : ℝ, γ ≠ 0 → IsUnit (scaledTwofoldSaddleMatrix γ A B C)) ∧
      IsUnit (twofoldSaddleMatrix A B C) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else if i = j then 1 else 0
  let B : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let C : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  have hnot_symm : ¬ A.IsSymm := fun hsym ↦ by
    have h01 : Aᵀ 0 1 = A 0 1 := congrFun (congrFun hsym 0) 1
    simp [A] at h01; norm_num at h01
  have hcoer : ∀ v : Fin 3 → ℝ, 1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := fun v ↦ by
    simp only [A, dotProduct, mulVec, Fin.sum_univ_three, of_apply]; norm_num; linarith
  have hjoint : SatisfiesWeightedInfSup 1 1 (fromRows B C) 1 :=
    satisfiesWeightedInfSup_one_of_isometric_section
      (fun z j ↦ if j = 0 then z (Sum.inl 0) else if j = 1 then z (Sum.inr 0) else 0)
      (fun _ ↦ by simp [dotProduct, Fin.sum_univ_three, Fintype.sum_sum_type])
      (fun _ ↦ by simp [dotProduct, Fintype.sum_sum_type, mulVec, Fin.sum_univ_three, B, C])
  have h1_block : (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hjb : SatisfiesWeightedInfSup 1 (fromBlocks 1 0 0 1) (fromRows B C) 1 := by rwa [h1_block]
  obtain ⟨hB1, hC_kerB⟩ := satisfiesWeightedInfSup_split_left_of_fromRows .one .one .one hjb
  obtain ⟨hB_kerC, hC1⟩ := satisfiesWeightedInfSup_split_right_of_fromRows .one .one .one hjb
  have hBC_rank := (exists_satisfiesWeightedInfSup_iff_hasFullRowRank .one .one).mp ⟨1, hjoint⟩
  exact ⟨A, B, C, hnot_symm, hcoer, hjoint, hB1, hC_kerB, hB_kerC, hC1,
    fun γ hγ ↦ isUnit_scaledTwofoldSaddleMatrix hγ zero_lt_one (fun v _ _ ↦ hcoer v) hBC_rank,
    isUnit_twofoldSaddleMatrix zero_lt_one (fun v _ _ ↦ hcoer v) hBC_rank⟩

/-- **Sharpness Counterexample for Kernel-Constrained Inf–Sup on `Fin 2`:** `B = C = [[1, 0]]` both
satisfy unconstrained `SatisfiesWeightedInfSup 1 1 _ 1`, yet `C` fails `ker B`-constrained inf–sup
and `twofoldSaddleMatrix 1 B C` is singular. -/
theorem exists_twofoldSaddleMatrix_kernel_sharpness_fin_two :
    ∃ B C : Matrix (Fin 1) (Fin 2) ℝ,
      SatisfiesWeightedInfSup 1 1 B 1 ∧ SatisfiesWeightedInfSup 1 1 C 1 ∧
      B.HasFullRowRank ∧ C.HasFullRowRank ∧
      (∀ β : ℝ, ¬ SatisfiesWeightedInfSupOn 1 1 C (LinearMap.ker B.mulVecLin) β) ∧
      ¬ (fromRows B C).HasFullRowRank ∧
      ¬ IsUnit (twofoldSaddleMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) B C) := by
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hB_infsup : SatisfiesWeightedInfSup 1 1 B 1 :=
    satisfiesWeightedInfSup_one_of_isometric_section (fun q j ↦ if j = 0 then q 0 else 0)
      (fun _ ↦ by simp [dotProduct]) (fun _ ↦ by simp [dotProduct, mulVec, B])
  have hB_rank := (exists_satisfiesWeightedInfSup_iff_hasFullRowRank .one .one).mp ⟨1, hB_infsup⟩
  have hnot_ker : ∀ β : ℝ, ¬ SatisfiesWeightedInfSupOn 1 1 B (LinearMap.ker B.mulVecLin) β := by
    intro β hβ; let q : Fin 1 → ℝ := fun _ ↦ 1
    have hq : q ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
    obtain ⟨v, hv_ker, hv0, hbound⟩ := (satisfiesWeightedInfSupOn_iff.mp hβ).2 q hq
    have hBv : B *ᵥ v = 0 := hv_ker; rw [hBv, dotProduct_zero] at hbound
    linarith [mul_pos (mul_pos hβ.pos (qNorm_pos .one hv0)) (qNorm_pos .one hq)]
  have hnot_joint : ¬ (fromRows B B).HasFullRowRank := by
    rw [fromRows_hasFullRowRank_iff_weightedInfSup_left .one .one .one]
    rintro ⟨-, ⟨β₂, hβ₂⟩⟩; exact hnot_ker β₂ hβ₂
  have hnot_unit : ¬ IsUnit (twofoldSaddleMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) B B) := by
    rintro ⟨u, hu⟩
    let w := vec3 (0 : Fin 2 → ℝ) (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (-1 : ℝ))
    have hw_ne : w ≠ 0 := fun h0 ↦ one_ne_zero (congrFun (vec3_eq_zero_iff.mp h0).2.1 0)
    have hmul0 : twofoldSaddleMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) B B *ᵥ w = 0 := by
      rw [twofoldSaddleMatrix_mulVec_vec3, mulVec_zero, zero_add, vec3_eq_zero_iff]
      refine ⟨?_, mulVec_zero B, mulVec_zero B⟩; ext j; simp [mulVec, dotProduct, B]
    exact hw_ne (by rw [← one_mulVec w, ← Units.inv_mul u, ← mulVec_mulVec, hu, hmul0, mulVec_zero])
  exact ⟨B, B, hB_infsup, hB_infsup, hB_rank, hB_rank, hnot_ker, hnot_joint, hnot_unit⟩

/-- **Positive and Sharpness Witnesses for `stackedKronecker` on `Fin 2`.** -/
theorem exists_stackedKronecker_witness_and_counterexample_fin_two :
    ∃ (C₁ C₂ : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ) (Ψ : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ),
      SatisfiesWeightedInfSup 1 1 (stackedKronecker C₁ Ψ) 1 ∧
      (stackedKronecker C₁ Ψ).HasFullRowRank ∧
      (∀ k : Fin 2, (C₂ k).HasFullRowRank ∧ (Ψ k)ᵀ.HasFullRowRank) ∧
      ¬ (stackedKronecker C₂ Ψ).HasFullRowRank := by
  let C₁ : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun k ↦ Matrix.of fun _ j ↦ if j = k then 1 else 0
  let C₂ : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let Ψ : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hC₁ : SatisfiesWeightedInfSup 1 1 (stackedRows C₁) 1 :=
    satisfiesWeightedInfSup_one_of_isometric_section (fun q k ↦ q ⟨k, 0⟩)
      (fun _ ↦ by simp [dotProduct, Fintype.sum_sigma, Fin.sum_univ_two])
      (fun _ ↦ by simp [dotProduct, Fintype.sum_sigma, mulVec, Fin.sum_univ_two, C₁])
  have hΨ : ∀ k : Fin 2, SatisfiesWeightedInfSup 1 1 (Ψ k)ᵀ 1 := fun _ ↦
    satisfiesWeightedInfSup_one_of_isometric_section (fun q i ↦ if i = 0 then q 0 else 0)
      (fun _ ↦ by simp [dotProduct]) (fun _ ↦ by simp [dotProduct, mulVec, Ψ])
  have hstack₁ : SatisfiesWeightedInfSup 1 1 (stackedKronecker C₁ Ψ) 1 := by
    simpa only [one_mul] using satisfiesWeightedInfSup_stackedKronecker_of_nonempty hC₁ hΨ
  have hstack₁_rank := (exists_satisfiesWeightedInfSup_iff_hasFullRowRank .one .one).mp ⟨1, hstack₁⟩
  have hC₂_each : ∀ k : Fin 2, (C₂ k).HasFullRowRank ∧ (Ψ k)ᵀ.HasFullRowRank := fun k ↦ by
    have hΨr := (exists_satisfiesWeightedInfSup_iff_hasFullRowRank .one .one).mp ⟨1, hΨ k⟩
    exact ⟨(by ext r c; simp [C₂, Ψ] : C₂ k = (Ψ k)ᵀ) ▸ hΨr, hΨr⟩
  have hnot_stack₂ : ¬ (stackedKronecker C₂ Ψ).HasFullRowRank := fun hfull ↦ by
    let y : (Σ k : Fin 2, Fin 1 × Fin 1) → ℝ := fun krr ↦ if krr.1 = 0 then 1 else -1
    have hy_ne : y ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, 0, 0⟩)
    have hty : (stackedKronecker C₂ Ψ)ᵀ *ᵥ y = 0 := by
      ext ⟨i_s, i_t⟩
      simp [mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type, Fin.sum_univ_two,
        C₂, Ψ, y]
    exact hy_ne (hfull.transpose_mulVec_eq_zero_iff.mp hty)
  exact ⟨C₁, C₂, Ψ, hstack₁, hstack₁_rank, hC₂_each, hnot_stack₂⟩

end Witnesses

end Matrix
