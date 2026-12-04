module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import TauCeti.Analysis.Normed.Operator.CompletelyContinuous
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Diagonal

import TauCeti.Analysis.Fredholm.FiniteRank
import TauCeti.Analysis.Fredholm.NormalForm
import TauCeti.Analysis.Normed.Operator.RowCompact.Diagonal

/-!
# Completely Continuous Perturbations of Fredholm Operators and Ultrametric Schechter Theory

Over a nontrivially normed field `𝕜` that need not be locally compact or connected (such as `ℚ_[p]`
or `ℂ_[p]`), bounded compact operators can collapse to the zero subspace, whereas Serre's
completely continuous operators `ContinuousLinearMap.IsCompletelyContinuous` (operator-norm limits
of finite-rank continuous linear maps) retain the full Fredholm and Weyl perturbation theory.

First, we establish the sequential operator-norm finite-rank characterization of
`IsCompletelyContinuous` over arbitrary nontrivially normed fields. Next, over any complete
nontrivially normed field `𝕜` and from a Banach space `E` into a normed space `F`, splitting a
completely continuous operator `K = (K - R) + R` into a sufficiently small operator-norm error
`K - R` plus a finite-rank operator `R` combines open operator-norm stability of Fredholmness and
index with finite-rank perturbation invariance, bypassing scalar homotopy arguments on totally
disconnected fields. For endomorphisms, adapting the Fredholm normal-form decomposition without
`IsRCLikeNormedField` characterizes Weyl operators as `IsUnit + HasFiniteRange` (and on Banach
spaces as `IsUnit + IsCompletelyContinuous`), yielding completely continuous perturbation invariance
of `essentialSpectrum` and `weylSpectrum` together with Schechter's intersection formula across
completely continuous perturbations. Finally, we instantiate the theory on the infinite-dimensional
non-Archimedean model space `C₀(ℕ, ℚ_[p])` via the diagonal operator with entries `p ^ n`.

## Main definitions

* `PaperLib.ZeroAtInftyContinuousMap.padicPowSeq`: the bounded `p`-adic geometric sequence
  `n ↦ (p : ℚ_[p]) ^ n` in `ℕ →ᵇ ℚ_[p]`.

## Main results

* `PaperLib.ContinuousLinearMap.isCompletelyContinuous_iff_exists_seq_hasFiniteRange`,
  `PaperLib.ContinuousLinearMap.isCompletelyContinuous_iff_exists_seq_finiteDimensional_range`:
  sequential operator-norm finite-rank characterizations of completely continuous maps over normed
  fields.
* `PaperLib.ContinuousLinearMap.IsFredholm.add_isCompletelyContinuous`,
  `PaperLib.ContinuousLinearMap.isFredholm_add_isCompletelyContinuous_iff`,
  `PaperLib.ContinuousLinearMap.index_add_of_isCompletelyContinuous`,
  `PaperLib.ContinuousLinearMap.IsWeyl.add_isCompletelyContinuous`,
  `PaperLib.ContinuousLinearMap.isWeyl_add_isCompletelyContinuous_iff`: Fredholm, index, and Weyl
  stability under completely continuous perturbations over any complete nontrivially normed field.
* `PaperLib.ContinuousLinearMap.isWeyl_iff_exists_isUnit_add_hasFiniteRange_of_completeSpace`,
  `PaperLib.ContinuousLinearMap.isWeyl_completelyContinuous_tfae`,
  `PaperLib.ContinuousLinearMap.isWeyl_iff_exists_isUnit_add_isCompletelyContinuous`:
  invertible-plus-perturbation characterizations of Weyl endomorphisms without
  `IsRCLikeNormedField`.
* `PaperLib.ContinuousLinearMap.essentialSpectrum_add_of_isCompletelyContinuous`,
  `PaperLib.ContinuousLinearMap.weylSpectrum_add_of_isCompletelyContinuous`,
  `PaperLib.ContinuousLinearMap.mem_weylSpectrum_iff_forall_isCompletelyContinuous`,
  `PaperLib.ContinuousLinearMap.weylSpectrum_eq_iInter_isCompletelyContinuous`: spectral
  perturbation invariance and Schechter's theorem for completely continuous operators.
* `PaperLib.ZeroAtInftyContinuousMap.isCompletelyContinuous_diagonalCLM_padicPowSeq`,
  `PaperLib.ZeroAtInftyContinuousMap.not_isFiniteRank_diagonalCLM_padicPowSeq`,
  `PaperLib.ZeroAtInftyContinuousMap.isWeyl_one_add_diagonalCLM_padicPowSeq`,
  `PaperLib.ZeroAtInftyContinuousMap.weylSpectrum_one_add_diagonalCLM_padicPowSeq`: concrete
  `p`-adic infinite-rank completely continuous witness on `C₀(ℕ, ℚ_[p])`.

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach $p$-adiques*,
  Publ. Math. IHÉS **12** (1962), 69–85, DOI: `10.1007/bf02684276`.
* C. Perez-Garcia and W. H. Schikhof, *Locally Convex Spaces over Non-Archimedean Valued Fields*,
  Cambridge University Press, 2010, DOI: `10.1017/cbo9780511729959`.
* P. Schneider, *Nonarchimedean Functional Analysis*, Springer, 2002,
  DOI: `10.1007/978-3-662-04728-6`.
-/

public section

open Filter Set Submodule
open scoped Topology ZeroAtInfty BoundedContinuousFunction

namespace PaperLib

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### Sequential operator-norm characterization of completely continuous operators -/

section SequentialCharacterization

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Over a nontrivially normed field, `u : E →L[𝕜] F` is completely continuous if and only if it is
the operator-norm limit of a sequence of continuous linear maps with finite-rank range
(`LinearMap.HasFiniteRange`). -/
theorem isCompletelyContinuous_iff_exists_seq_hasFiniteRange {u : E →L[𝕜] F} :
    u.IsCompletelyContinuous ↔
      ∃ T : ℕ → E →L[𝕜] F, (∀ n, LinearMap.HasFiniteRange (T n).toLinearMap) ∧
        Filter.Tendsto (fun n ↦ ‖T n - u‖) Filter.atTop (𝓝 0) := by
  constructor
  · intro hu
    have happrox (n : ℕ) :
        ∃ v : E →L[𝕜] F, (v : E →ₗ[𝕜] F).IsFiniteRank ∧
          ∀ x, ‖u x - v x‖ ≤ (1 / ((n : ℝ) + 1)) * ‖x‖ :=
      isCompletelyContinuous_iff.mp hu (1 / ((n : ℝ) + 1)) (by positivity)
    choose T hT_rank hT_bound using happrox
    refine ⟨T, fun n ↦ (hT_rank n).hasFiniteRange, ?_⟩
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]
    exact opNorm_le_bound _ (by positivity) fun x ↦ by
      simpa only [sub_apply] using hT_bound n x
  · rintro ⟨T, hT_fin, hT_lim⟩
    refine isCompletelyContinuous_iff.mpr fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := (hT_lim.eventually (gt_mem_nhds hε)).exists
    refine ⟨T n, (hT_fin n).isFiniteRank, fun x ↦ ?_⟩
    calc ‖u x - T n x‖ = ‖(T n - u) x‖ := by rw [sub_apply, norm_sub_rev]
      _ ≤ ‖T n - u‖ * ‖x‖ := le_opNorm (T n - u) x
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hn.le (norm_nonneg x)

/-- Over a nontrivially normed field, `u : E →L[𝕜] F` is completely continuous if and only if it is
the operator-norm limit of a sequence of continuous linear maps with finite-dimensional range. -/
theorem isCompletelyContinuous_iff_exists_seq_finiteDimensional_range {u : E →L[𝕜] F} :
    u.IsCompletelyContinuous ↔
      ∃ T : ℕ → E →L[𝕜] F, (∀ n, FiniteDimensional 𝕜 (LinearMap.range (T n : E →ₗ[𝕜] F))) ∧
        Filter.Tendsto (fun n ↦ ‖T n - u‖) Filter.atTop (𝓝 0) := by
  rw [isCompletelyContinuous_iff_exists_seq_hasFiniteRange]
  refine exists_congr fun T ↦ and_congr_left fun _ ↦ forall_congr' fun n ↦ ?_
  exact LinearMap.hasFiniteRange_iff_range.trans (Submodule.fg_iff_finiteDimensional _)

end SequentialCharacterization

/-! ### Fredholm, index, and Weyl stability under completely continuous perturbations -/

section FredholmPerturbation

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma isFredholm_and_index_add_of_isCompletelyContinuous {T K : E →L[𝕜] F}
    (hT : T.IsFredholm) (hK : K.IsCompletelyContinuous) :
    (T + K).IsFredholm ∧ (T + K).index = T.index := by
  obtain ⟨ε, hε, hball⟩ := hT.exists_pos_isFredholm_and_index_eq_of_norm_sub_lt
  obtain ⟨R, hR_rank, hR_bound⟩ := isCompletelyContinuous_iff.mp hK (ε / 2) (half_pos hε)
  have hKR_lt : ‖K - R‖ < ε :=
    (opNorm_le_bound _ (half_pos hε).le fun x ↦ by
      simpa only [sub_apply] using hR_bound x).trans_lt (half_lt_self hε)
  have hsub : (T + (K - R)) - T = K - R := add_sub_cancel_left T (K - R)
  obtain ⟨hS_fred, hS_idx⟩ := hball (T + (K - R)) (hsub.symm ▸ hKR_lt)
  have hR_fin : LinearMap.HasFiniteRange R.toLinearMap := hR_rank.hasFiniteRange
  have hTK : T + K = (T + (K - R)) + R := by abel
  rw [hTK]
  exact ⟨hS_fred.add_hasFiniteRange hR_fin,
    (index_add_of_hasFiniteRange hS_fred hR_fin).trans hS_idx⟩

/-- Adding a completely continuous operator from a Banach space to a normed space over a complete
nontrivially normed field preserves Fredholmness. -/
theorem IsFredholm.add_isCompletelyContinuous {T K : E →L[𝕜] F}
    (hT : T.IsFredholm) (hK : K.IsCompletelyContinuous) : (T + K).IsFredholm :=
  (isFredholm_and_index_add_of_isCompletelyContinuous hT hK).1

/-- Subtracting a completely continuous operator from a Banach space to a normed space over a
complete nontrivially normed field preserves Fredholmness. -/
theorem IsFredholm.sub_isCompletelyContinuous {T K : E →L[𝕜] F}
    (hT : T.IsFredholm) (hK : K.IsCompletelyContinuous) : (T - K).IsFredholm :=
  sub_eq_add_neg T K ▸ IsFredholm.add_isCompletelyContinuous hT hK.neg

/-- Fredholmness is invariant under adding a completely continuous operator. -/
theorem isFredholm_add_isCompletelyContinuous_iff {T K : E →L[𝕜] F}
    (hK : K.IsCompletelyContinuous) : (T + K).IsFredholm ↔ T.IsFredholm :=
  ⟨fun h ↦ by simpa only [add_sub_cancel_right] using IsFredholm.sub_isCompletelyContinuous h hK,
    fun h ↦ IsFredholm.add_isCompletelyContinuous h hK⟩

/-- Fredholmness is invariant under subtracting a completely continuous operator. -/
theorem isFredholm_sub_isCompletelyContinuous_iff {T K : E →L[𝕜] F}
    (hK : K.IsCompletelyContinuous) : (T - K).IsFredholm ↔ T.IsFredholm :=
  ⟨fun h ↦ by simpa only [sub_add_cancel] using IsFredholm.add_isCompletelyContinuous h hK,
    fun h ↦ IsFredholm.sub_isCompletelyContinuous h hK⟩

/-- Adding a completely continuous operator preserves the Fredholm index over any complete
nontrivially normed field. -/
theorem index_add_of_isCompletelyContinuous {T K : E →L[𝕜] F}
    (hT : T.IsFredholm) (hK : K.IsCompletelyContinuous) : (T + K).index = T.index :=
  (isFredholm_and_index_add_of_isCompletelyContinuous hT hK).2

/-- Subtracting a completely continuous operator preserves the Fredholm index over any complete
nontrivially normed field. -/
theorem index_sub_of_isCompletelyContinuous {T K : E →L[𝕜] F}
    (hT : T.IsFredholm) (hK : K.IsCompletelyContinuous) : (T - K).index = T.index :=
  sub_eq_add_neg T K ▸ index_add_of_isCompletelyContinuous hT hK.neg

/-- Adding a completely continuous operator preserves the Weyl property (`IsWeyl`). -/
theorem IsWeyl.add_isCompletelyContinuous {T K : E →L[𝕜] F}
    (hT : T.IsWeyl) (hK : K.IsCompletelyContinuous) : (T + K).IsWeyl :=
  isWeyl_iff.mpr ⟨IsFredholm.add_isCompletelyContinuous hT.isFredholm hK,
    (index_add_of_isCompletelyContinuous hT.isFredholm hK).trans hT.index_eq_zero⟩

/-- Subtracting a completely continuous operator preserves the Weyl property (`IsWeyl`). -/
theorem IsWeyl.sub_isCompletelyContinuous {T K : E →L[𝕜] F}
    (hT : T.IsWeyl) (hK : K.IsCompletelyContinuous) : (T - K).IsWeyl :=
  sub_eq_add_neg T K ▸ IsWeyl.add_isCompletelyContinuous hT hK.neg

/-- `ContinuousLinearMap.IsWeyl` is invariant under adding a completely continuous operator. -/
theorem isWeyl_add_isCompletelyContinuous_iff {T K : E →L[𝕜] F}
    (hK : K.IsCompletelyContinuous) : (T + K).IsWeyl ↔ T.IsWeyl :=
  ⟨fun h ↦ by simpa only [add_sub_cancel_right] using IsWeyl.sub_isCompletelyContinuous h hK,
    fun h ↦ IsWeyl.add_isCompletelyContinuous h hK⟩

/-- `ContinuousLinearMap.IsWeyl` is invariant under subtracting a completely continuous operator. -/
theorem isWeyl_sub_isCompletelyContinuous_iff {T K : E →L[𝕜] F}
    (hK : K.IsCompletelyContinuous) : (T - K).IsWeyl ↔ T.IsWeyl :=
  ⟨fun h ↦ by simpa only [sub_add_cancel] using IsWeyl.add_isCompletelyContinuous h hK,
    fun h ↦ IsWeyl.sub_isCompletelyContinuous h hK⟩

end FredholmPerturbation

/-! ### Weyl endomorphism decompositions and Schechter's theorem -/

section WeylFiniteRangeDecomposition

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma exists_isUnit_add_hasFiniteRange_of_isWeyl {A : E →L[𝕜] E} (hA : A.IsWeyl) :
    ∃ U R : E →L[𝕜] E, IsUnit U ∧ LinearMap.HasFiniteRange R.toLinearMap ∧ A = U + R := by
  have hF : A.IsFredholm := hA.isFredholm
  have hind : A.index = 0 := hA.index_eq_zero
  obtain ⟨pkg⟩ := hF.nonempty_fredholmPackage
  have := pkg.decDom.finite_X₀; have := pkg.decCodom.finite_X₀; have := hF.finite_coker
  have hfr_eq : Module.finrank 𝕜 pkg.decDom.X₀ = Module.finrank 𝕜 pkg.decCodom.X₀ := by
    have hidx := A.index_eq_finrank_sub
    have hcod := (quotientEquivOfIsCompl _ _ pkg.decCodom.isTopCompl.isCompl).finrank_eq
    rw [pkg.ker_eq, pkg.range_eq] at *; omega
  let e₀ : pkg.decDom.X₀ ≃L[𝕜] pkg.decCodom.X₀ :=
    (LinearEquiv.ofFinrankEq _ _ hfr_eq).toContinuousLinearEquiv
  let eU : E ≃L[𝕜] E := pkg.normalFormEquivL.trans <|
    ((ContinuousLinearEquiv.refl 𝕜 pkg.decCodom.X₁).prodCongr e₀).trans
      (Submodule.prodEquivOfIsTopCompl _ _ pkg.decCodom.isTopCompl)
  let π₀ : E →L[𝕜] pkg.decDom.X₀ :=
    pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm
  let R₀ : E →L[𝕜] E :=
    pkg.decCodom.X₀.subtypeL ∘L (e₀ : pkg.decDom.X₀ →L[𝕜] pkg.decCodom.X₀) ∘L π₀
  have hR₀ : LinearMap.range R₀.toLinearMap ≤ pkg.decCodom.X₀ := by
    rintro _ ⟨x, rfl⟩; exact (e₀ (π₀ x)).2
  have : FiniteDimensional 𝕜 (LinearMap.range (-R₀).toLinearMap) := by
    rw [toLinearMap_neg, LinearMap.range_neg]; exact Submodule.finiteDimensional_of_le hR₀
  have heq : A = (eU : E →L[𝕜] E) + -R₀ := _root_.ContinuousLinearMap.ext fun x ↦ by
    have hUx : eU x = (pkg.decCodom.proj (A x) : E) + (e₀ (π₀ x) : E) := by
      change Submodule.prodEquivOfIsTopCompl _ _ pkg.decCodom.isTopCompl
        ((pkg.normalFormEquivL x).1, e₀ ((pkg.normalFormEquivL x).2)) = _
      rw [pkg.normalFormEquivL_fst, pkg.normalFormEquivL_snd, Submodule.coe_prodEquivOfIsTopCompl,
        Submodule.coe_prodEquivOfIsCompl']
    have hAx : (pkg.decCodom.proj (A x) : E) = A x := congrArg Subtype.val
      (Submodule.projectionOntoL_apply_left pkg.decCodom.isTopCompl ⟨A x, pkg.range_eq ▸ ⟨x, rfl⟩⟩)
    rw [add_apply, neg_apply]; change A x = eU x + -(e₀ (π₀ x) : E)
    rw [hUx, hAx, add_neg_cancel_right]
  exact ⟨(eU : E →L[𝕜] E), -R₀,
    ⟨⟨eU, eU.symm, _root_.ContinuousLinearMap.ext eU.right_inv,
      _root_.ContinuousLinearMap.ext eU.left_inv⟩, rfl⟩,
    Module.Finite.iff_fg.mp inferInstance, heq⟩

/-- Over any complete nontrivially normed field `𝕜`, a bounded endomorphism `A : E →L[𝕜] E` of a
normed space is a Weyl operator if and only if it decomposes as `U + R` with `U` a unit and `R` of
finite-dimensional range (`LinearMap.HasFiniteRange`). -/
theorem isWeyl_iff_exists_isUnit_add_hasFiniteRange_of_completeSpace {A : E →L[𝕜] E} :
    A.IsWeyl ↔
      ∃ U R : E →L[𝕜] E, IsUnit U ∧ LinearMap.HasFiniteRange R.toLinearMap ∧ A = U + R :=
  ⟨exists_isUnit_add_hasFiniteRange_of_isWeyl,
    fun ⟨_, _, hU, hR, hA⟩ ↦ hA ▸ hU.isWeyl.add_hasFiniteRange hR⟩

end WeylFiniteRangeDecomposition

section SchechterCompletelyContinuous

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- **Perturbation characterizations of Weyl operators on a Banach space (`List.TFAE`)**: over any
complete nontrivially normed field, `A : E →L[𝕜] E` is Weyl iff `A = U + R` with `IsUnit U` and
finite-rank `R`, iff `A = U + K` with `IsUnit U` and completely continuous `K`. -/
theorem isWeyl_completelyContinuous_tfae (A : E →L[𝕜] E) :
    [ A.IsWeyl,
      ∃ U R : E →L[𝕜] E, IsUnit U ∧ LinearMap.HasFiniteRange R.toLinearMap ∧ A = U + R,
      ∃ U K : E →L[𝕜] E, IsUnit U ∧ K.IsCompletelyContinuous ∧ A = U + K ].TFAE := by
  tfae_have 1 → 2 := isWeyl_iff_exists_isUnit_add_hasFiniteRange_of_completeSpace.mp
  tfae_have 2 → 3 := fun ⟨U, R, hU, hR, hA⟩ ↦ ⟨U, R, hU, hR.isFiniteRank.isCompletelyContinuous, hA⟩
  tfae_have 3 → 1 := fun ⟨U, K, hU, hK, hA⟩ ↦
    hA ▸ IsWeyl.add_isCompletelyContinuous hU.isWeyl hK
  tfae_finish

/-- Completely continuous perturbation characterization of Weyl endomorphisms on a Banach space over
a complete nontrivially normed field. -/
theorem isWeyl_iff_exists_isUnit_add_isCompletelyContinuous {A : E →L[𝕜] E} :
    A.IsWeyl ↔ ∃ U K : E →L[𝕜] E, IsUnit U ∧ K.IsCompletelyContinuous ∧ A = U + K :=
  (isWeyl_completelyContinuous_tfae A).out 1 3

/-- Completely continuous perturbation invariance of the Fredholm essential spectrum. -/
@[simp]
theorem essentialSpectrum_add_of_isCompletelyContinuous (T : E →L[𝕜] E) {K : E →L[𝕜] E}
    (hK : K.IsCompletelyContinuous) : essentialSpectrum 𝕜 (T + K) = essentialSpectrum 𝕜 T := by
  ext μ
  rw [mem_essentialSpectrum_iff, mem_essentialSpectrum_iff, add_sub_right_comm,
    isFredholm_add_isCompletelyContinuous_iff hK]

/-- Subtracting a completely continuous operator leaves `essentialSpectrum 𝕜 T` unchanged. -/
@[simp]
theorem essentialSpectrum_sub_of_isCompletelyContinuous (T : E →L[𝕜] E) {K : E →L[𝕜] E}
    (hK : K.IsCompletelyContinuous) : essentialSpectrum 𝕜 (T - K) = essentialSpectrum 𝕜 T :=
  sub_eq_add_neg T K ▸ essentialSpectrum_add_of_isCompletelyContinuous T hK.neg

/-- Completely continuous perturbation invariance of the Weyl spectrum over any complete
nontrivially normed field. -/
@[simp]
theorem weylSpectrum_add_of_isCompletelyContinuous (T : E →L[𝕜] E) {K : E →L[𝕜] E}
    (hK : K.IsCompletelyContinuous) : weylSpectrum 𝕜 (T + K) = weylSpectrum 𝕜 T := by
  ext μ
  rw [mem_weylSpectrum_iff, mem_weylSpectrum_iff, add_sub_right_comm,
    isWeyl_add_isCompletelyContinuous_iff hK]

/-- Subtracting a completely continuous operator leaves `weylSpectrum 𝕜 T` unchanged. -/
@[simp]
theorem weylSpectrum_sub_of_isCompletelyContinuous (T : E →L[𝕜] E) {K : E →L[𝕜] E}
    (hK : K.IsCompletelyContinuous) : weylSpectrum 𝕜 (T - K) = weylSpectrum 𝕜 T :=
  sub_eq_add_neg T K ▸ weylSpectrum_add_of_isCompletelyContinuous T hK.neg

/-- Pointwise membership characterization of `weylSpectrum 𝕜 T` across all completely continuous
perturbations on a Banach space over a complete nontrivially normed field. -/
theorem mem_weylSpectrum_iff_forall_isCompletelyContinuous {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ weylSpectrum 𝕜 T ↔
      ∀ K : E →L[𝕜] E, K.IsCompletelyContinuous → μ ∈ spectrum 𝕜 (T + K) := by
  refine ⟨fun hμ K hK ↦ weylSpectrum_subset_spectrum (T + K)
    ((weylSpectrum_add_of_isCompletelyContinuous T hK).symm ▸ hμ),
    fun hall ↦ mem_weylSpectrum_iff.mpr fun hW ↦ ?_⟩
  obtain ⟨U, K, hU, hK, hTK⟩ := isWeyl_iff_exists_isUnit_add_isCompletelyContinuous.mp hW
  have hmem := hall (-K) hK.neg
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hmem
  have heq : μ • (1 : E →L[𝕜] E) - (T + -K) = -U := by rw [eq_sub_of_add_eq hTK.symm]; abel
  exact hmem (heq ▸ hU.neg)

/-- **Schechter's theorem for completely continuous operators** (`iInter` form): on a Banach space
over any complete nontrivially normed field `𝕜`, `weylSpectrum 𝕜 T` is the intersection of
`spectrum 𝕜 (T + K)` over all completely continuous endomorphisms `K`. -/
theorem weylSpectrum_eq_iInter_isCompletelyContinuous (T : E →L[𝕜] E) :
    weylSpectrum 𝕜 T =
      ⋂ (K : {K : E →L[𝕜] E // K.IsCompletelyContinuous}), spectrum 𝕜 (T + K.1) := by
  ext μ
  simp only [mem_iInter, Subtype.forall, mem_weylSpectrum_iff_forall_isCompletelyContinuous]

/-- **Schechter's theorem for completely continuous operators** (`sInter` form). -/
theorem weylSpectrum_eq_sInter_isCompletelyContinuous (T : E →L[𝕜] E) :
    weylSpectrum 𝕜 T =
      sInter ((fun K : E →L[𝕜] E ↦ spectrum 𝕜 (T + K)) '' {K | K.IsCompletelyContinuous}) := by
  ext μ
  rw [mem_weylSpectrum_iff_forall_isCompletelyContinuous, mem_sInter]
  exact ⟨fun h s ⟨K, hK, hs⟩ ↦ hs ▸ h K hK, fun h K hK ↦ h (spectrum 𝕜 (T + K)) ⟨K, hK, rfl⟩⟩

end SchechterCompletelyContinuous

end ContinuousLinearMap

/-! ### Concrete `p`-adic witness on `C₀(ℕ, ℚ_[p])` -/

namespace ZeroAtInftyContinuousMap

open _root_.ZeroAtInftyContinuousMap

section PadicWitness

variable (p : ℕ) [Fact p.Prime]

/-- The bounded `p`-adic geometric sequence `n ↦ (p : ℚ_[p]) ^ n` in `ℕ →ᵇ ℚ_[p]`. -/
noncomputable def padicPowSeq : ℕ →ᵇ ℚ_[p] :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n : ℕ ↦ (p : ℚ_[p]) ^ n) 1
    fun n ↦ by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le

/-- Definitional unfolding of `PaperLib.ZeroAtInftyContinuousMap.padicPowSeq`. -/
theorem padicPowSeq_def :
    padicPowSeq p =
      BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n : ℕ ↦ (p : ℚ_[p]) ^ n) 1
        (fun n ↦ by
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le) :=
  (rfl)

/-- Evaluation of `PaperLib.ZeroAtInftyContinuousMap.padicPowSeq` at `n : ℕ`. -/
@[simp, grind =]
theorem padicPowSeq_apply (n : ℕ) : padicPowSeq p n = (p : ℚ_[p]) ^ n := (rfl)

/-- The sequence `padicPowSeq p` tends to `0` along `Filter.cofinite` in `ℚ_[p]`. -/
theorem tendsto_padicPowSeq : Filter.Tendsto (padicPowSeq p) Filter.cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  simpa only [padicPowSeq_apply, norm_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℚ_[p])) Padic.norm_p_lt_one

/-- On the ultrametric Banach space `C₀(ℕ, ℚ_[p])`, the diagonal operator with entries `p ^ n` is
completely continuous. -/
theorem isCompletelyContinuous_diagonalCLM_padicPowSeq :
    (diagonalCLM (padicPowSeq p)).IsCompletelyContinuous :=
  isCompletelyContinuous_diagonalCLM (tendsto_padicPowSeq p)

/-- On `C₀(ℕ, ℚ_[p])`, the diagonal operator with entries `p ^ n` does not have finite rank. -/
theorem not_isFiniteRank_diagonalCLM_padicPowSeq :
    ¬ ((diagonalCLM (padicPowSeq p) : C₀(ℕ, ℚ_[p]) →L[ℚ_[p]] C₀(ℕ, ℚ_[p])) :
        C₀(ℕ, ℚ_[p]) →ₗ[ℚ_[p]] C₀(ℕ, ℚ_[p])).IsFiniteRank := by
  refine not_isFiniteRank_diagonalCLM (Set.infinite_univ.mono fun n _ ↦ ?_)
  rw [Set.mem_ofPred_eq, padicPowSeq_apply]
  exact IsUnit.pow n (Ne.isUnit (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

/-- The non-Archimedean Banach space `C₀(ℕ, ℚ_[p])` is infinite-dimensional over `ℚ_[p]`. -/
theorem not_finiteDimensional_zeroAtInfty_padic : ¬ FiniteDimensional ℚ_[p] C₀(ℕ, ℚ_[p]) :=
  fun _ ↦ not_isFiniteRank_diagonalCLM_padicPowSeq p LinearMap.IsFiniteRank.of_finite_rng

/-- Perturbing the identity on `C₀(ℕ, ℚ_[p])` by the infinite-rank completely continuous diagonal
operator `diagonalCLM (padicPowSeq p)` yields a Weyl operator. -/
theorem isWeyl_one_add_diagonalCLM_padicPowSeq :
    (1 + diagonalCLM (padicPowSeq p) : C₀(ℕ, ℚ_[p]) →L[ℚ_[p]] C₀(ℕ, ℚ_[p])).IsWeyl :=
  ContinuousLinearMap.IsWeyl.add_isCompletelyContinuous
    (isUnit_one : IsUnit (1 : C₀(ℕ, ℚ_[p]) →L[ℚ_[p]] C₀(ℕ, ℚ_[p]))).isWeyl
    (isCompletelyContinuous_diagonalCLM_padicPowSeq p)

/-- Completely continuous perturbation invariance of the Weyl spectrum instantiated on
`1 + diagonalCLM (padicPowSeq p)` over `C₀(ℕ, ℚ_[p])`. -/
theorem weylSpectrum_one_add_diagonalCLM_padicPowSeq :
    _root_.ContinuousLinearMap.weylSpectrum ℚ_[p] (1 + diagonalCLM (padicPowSeq p)) =
      _root_.ContinuousLinearMap.weylSpectrum ℚ_[p]
        (1 : C₀(ℕ, ℚ_[p]) →L[ℚ_[p]] C₀(ℕ, ℚ_[p])) :=
  ContinuousLinearMap.weylSpectrum_add_of_isCompletelyContinuous 1
    (isCompletelyContinuous_diagonalCLM_padicPowSeq p)

/-- On `C₀(ℕ, ℚ_[p])`, the Weyl spectrum of the identity operator is `{1}`. -/
theorem weylSpectrum_one_zeroAtInfty_padic :
    _root_.ContinuousLinearMap.weylSpectrum ℚ_[p]
      (1 : C₀(ℕ, ℚ_[p]) →L[ℚ_[p]] C₀(ℕ, ℚ_[p])) = {1} := by
  ext μ
  rw [_root_.ContinuousLinearMap.mem_weylSpectrum_iff, Set.mem_singleton_iff]
  constructor
  · intro hμ
    by_contra hne
    have hsmul : (1 : C₀(ℕ, ℚ_[p]) →L[ℚ_[p]] C₀(ℕ, ℚ_[p])) - μ • 1 = (1 - μ) • 1 := by
      ext f x; simp [sub_mul]
    have hW : ((1 - μ) • (1 : C₀(ℕ, ℚ_[p]) →L[ℚ_[p]] C₀(ℕ, ℚ_[p]))).IsWeyl :=
      isUnit_one.isWeyl.smul (sub_ne_zero.mpr (Ne.symm hne))
    exact hμ (hsmul ▸ hW)
  · rintro rfl hW
    have hzero : (1 : C₀(ℕ, ℚ_[p]) →L[ℚ_[p]] C₀(ℕ, ℚ_[p])) - (1 : ℚ_[p]) • 1 = 0 := by
      ext f; simp
    rw [hzero] at hW
    have hker : (0 : C₀(ℕ, ℚ_[p]) →L[ℚ_[p]] C₀(ℕ, ℚ_[p])).ker = ⊤ := LinearMap.ker_zero
    have hfin := hW.isFredholm.finite_ker
    rw [hker] at hfin
    exact not_finiteDimensional_zeroAtInfty_padic p
      (LinearEquiv.finiteDimensional Submodule.topEquiv)

/-- On `C₀(ℕ, ℚ_[p])`, `weylSpectrum ℚ_[p] (1 + diagonalCLM (padicPowSeq p)) = {1}`. -/
theorem weylSpectrum_one_add_diagonalCLM_padicPowSeq_eq_singleton :
    _root_.ContinuousLinearMap.weylSpectrum ℚ_[p] (1 + diagonalCLM (padicPowSeq p)) = {1} :=
  (weylSpectrum_one_add_diagonalCLM_padicPowSeq p).trans (weylSpectrum_one_zeroAtInfty_padic p)

end PadicWitness

end ZeroAtInftyContinuousMap

end PaperLib

end
