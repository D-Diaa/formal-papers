module

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Optimization.MonotoneOperator.SmoothMonotone
import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Hilbert-Space Variational Inequalities, Gap Functionals, Weak Sharpness, and Nuclear Norm

Infinite-dimensional Minty–KKM existence for monotone variational inequalities (including
hierarchical variational inequalities over operator zero sets), unboundedness of ranges of
maximally monotone operators with bounded domains, optimality and feasibility gap functionals,
weak sharpness, and variational duality and subdifferential maximal monotonicity for the finite-
dimensional nuclear norm.

## Main definitions

- `PaperLib.MonotoneOperator.optGap` (`optGap_def`): optimality gap over `zeroSet M`.
- `PaperLib.MonotoneOperator.feasGapBounded` (`feasGapBounded_def`): $R$-restricted feasibility
  gap over `graph M`.
- `PaperLib.MonotoneOperator.feasGapEReal` (`feasGapEReal_def`): extended-real feasibility gap
  over `graph M`.
- `PaperLib.MonotoneOperator.IsWeaklySharpZeroSet` (`isWeaklySharpZeroSet_def`,
  `isWeaklySharpZeroSet_iff`): weak sharpness of order $\rho$ with constant $\kappa$ for
  `zeroSet M`.
- `PaperLib.LinearMap.nuclearNorm` (`nuclearNorm_def`): nuclear norm
  $\|T\|_* = \sum_i \sigma_i(T)$ on finite-dimensional real inner product spaces.
- `PaperLib.Matrix.frobeniusPairing` (`frobeniusPairing_apply`, `frobeniusPairing_eq_inner`):
  Frobenius bilinear pairing on real $m \times n$ matrices.

## Main results

- **Minty–KKM VI existence**:
  `PaperLib.MonotoneOperator.exists_isVariationalInequalitySol_of_closed_convex_bounded`,
  `PaperLib.MonotoneOperator.exists_isVariationalInequalitySol_zeroSet`,
  `PaperLib.MonotoneOperator.existsUnique_isVariationalInequalitySol_zeroSet_of_isStrictlyMonotone`,
  `PaperLib.MonotoneOperator.existsUnique_isVariationalInequalitySol_zeroSet_of_isStronglyMonotone`.
- **Range unboundedness** (`PaperLib.MonotoneOperator`):
  `not_isBounded_operatorRange_of_isMaximalMonotone_of_isBounded_effectiveDomain`.
- **Optimality gap**:
  `PaperLib.MonotoneOperator.bddAbove_optGap_image_of_bounded`,
  `PaperLib.MonotoneOperator.bddAbove_optGap_image_of_lipschitzWith`,
  `PaperLib.MonotoneOperator.optGap_nonneg_of_mem_zeroSet`,
  `PaperLib.MonotoneOperator.optGap_nonpos_of_isVariationalInequalitySol`,
  `PaperLib.MonotoneOperator.optGap_eq_zero_of_isVariationalInequalitySol`,
  `PaperLib.MonotoneOperator.optGap_le_zero_iff_isVariationalInequalitySol`,
  `PaperLib.MonotoneOperator.optGap_le_zero_iff_isVariationalInequalitySol_of_lipschitzWith`,
  `PaperLib.MonotoneOperator.neg_mul_infDist_le_optGap`,
  `PaperLib.MonotoneOperator.neg_mul_infDist_le_optGap_of_isBounded`,
  `PaperLib.MonotoneOperator.optGap_weakSeqLsc_le`,
  `PaperLib.MonotoneOperator.optGap_weakSeqLsc_le_of_isBounded`.
- **Feasibility gaps and weak sharpness**:
  `PaperLib.MonotoneOperator.bddAbove_feasGapBounded`,
  `PaperLib.MonotoneOperator.feasGapBounded_nonneg`,
  `PaperLib.MonotoneOperator.mem_zeroSet_iff_forall_feasGapBounded_nonpos`,
  `PaperLib.MonotoneOperator.feasGapBounded_weakSeqLsc_le`,
  `PaperLib.MonotoneOperator.mem_zeroSet_iff_feasGapEReal_le_zero`,
  `PaperLib.MonotoneOperator.feasGapEReal_nonneg_of_nonempty`,
  `PaperLib.MonotoneOperator.feasGapEReal_opAdd_convexNormalCone_eq_iSup`,
  `PaperLib.MonotoneOperator.feasGapEReal_opAdd_convexNormalCone_eq`,
  `PaperLib.MonotoneOperator.mul_infDist_rpow_le_sSup_of_opAdd_convexNormalCone`.
- **Nuclear norm variational duality and subdifferential**:
  `PaperLib.LinearMap.nuclearNorm_nonneg`, `PaperLib.LinearMap.nuclearNorm_zero`,
  `PaperLib.LinearMap.nuclearNorm_eq_sum_fin`,
  `PaperLib.LinearMap.nuclearNorm_eq_sSup_trace_adjoint_comp`,
  `PaperLib.LinearMap.nuclearNorm_add_le`, `PaperLib.LinearMap.nuclearNorm_smul`,
  `PaperLib.LinearMap.convexOn_nuclearNorm`, `PaperLib.LinearMap.abs_trace_adjoint_comp_le`,
  `PaperLib.LinearMap.abs_nuclearNorm_sub_le`, `PaperLib.LinearMap.lipschitzWith_nuclearNorm`,
  `PaperLib.Matrix.isMaximalMonotone_subdifferential_nuclearNorm`,
  `PaperLib.Matrix.effectiveDomain_subdifferential_nuclearNorm`.

## References

- G. J. Minty, *Monotone (nonlinear) operators in Hilbert space*, Duke Math. J. **29** (1962),
  no. 3, 341–346, `doi:10.1215/s0012-7094-62-02933-2`.
- R. T. Rockafellar, *Monotone operators and the proximal point algorithm*, SIAM J. Control
  Optim. **14** (1976), no. 5, 877–898, `doi:10.1137/0314056`.
- F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer Series in Operations Research and Financial Engineering, Springer, 2003,
  `doi:10.1007/b97544`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, `doi:10.1007/978-3-319-48311-5`.
- E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms & Analyses via Monotone
  Operators*, Cambridge University Press, 2022, `doi:10.1017/9781009160865`.
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace PaperLib.MonotoneOperator

open _root_.MonotoneOperator

/-! ### Infinite-Dimensional Minty–KKM Variational Inequality Existence -/

section HilbertVIExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma surjective_inclusionInDoubleDual_hilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  let x : H := e.symm (Φ.comp e.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfe : f = e (e.symm f) := (e.apply_symm_apply f).symm
  conv_lhs => rw [hfe]
  conv_rhs => rw [hfe]
  change (InnerProductSpace.toDual ℝ H (e.symm f)) x =
    (Φ.comp e.toContinuousLinearMap) (e.symm f)
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm]
  exact DFunLike.congr_fun (e.apply_symm_apply (Φ.comp e.toContinuousLinearMap)) (e.symm f)

/-- **Infinite-dimensional Minty–KKM existence**: if $K \subseteq H$ is nonempty, closed, convex,
and bounded in a real Hilbert space and $G : H \to H$ is continuous and monotone on $K$, then
$\mathrm{VI}(K, G)$ admits at least one solution. -/
theorem exists_isVariationalInequalitySol_of_closed_convex_bounded {K : Set H}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (hbdd : Bornology.IsBounded K) {G : H → H} (hG_cont : ContinuousOn G K)
    (hG_mono : GameTheory.IsMonotoneOperatorOn K G) :
    ∃ u, GameTheory.IsVariationalInequalitySol K G u := by
  let Kw : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' K
  have hKw_ne : Kw.Nonempty := hne.image (toWeakSpace ℝ H)
  have hKw_comp : IsCompact Kw :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      surjective_inclusionInDoubleDual_hilbert hclosed hconv hbdd
  have hKw_conv : Convex ℝ Kw := hconv.linear_image (toWeakSpace ℝ H).toLinearMap
  let C : H → Set H := fun v ↦ K ∩ {u : H | 0 ≤ ⟪G v, v - u⟫_ℝ}
  let F : WeakSpace ℝ H → Set (WeakSpace ℝ H) := fun w ↦
    toWeakSpace ℝ H '' C ((toWeakSpace ℝ H).symm w)
  have hC_closed : ∀ v : H, IsClosed (C v) := fun v ↦
    hclosed.inter (isClosed_le continuous_const
      (continuous_const.inner (continuous_const.sub continuous_id)))
  have hC_conv : ∀ v : H, Convex ℝ (C v) := fun v ↦ by
    refine hconv.inter fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_
    change 0 ≤ ⟪G v, v - (a • u₁ + b • u₂)⟫_ℝ
    have hv_eq : v - (a • u₁ + b • u₂) = a • (v - u₁) + b • (v - u₂) := by
      have hv_comb : v = (a + b) • v := by rw [hab, one_smul]
      calc v - (a • u₁ + b • u₂) = (a + b) • v - (a • u₁ + b • u₂) := by rw [← hv_comb]
        _ = a • (v - u₁) + b • (v - u₂) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hv_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonneg (mul_nonneg ha hu₁) (mul_nonneg hb hu₂)
  have hF_closed : ∀ w ∈ Kw, IsClosed (((↑) : Kw → WeakSpace ℝ H) ⁻¹' F w) := fun w _ ↦ by
    have hFw_closed : IsClosed (F w) := by
      dsimp only [F]
      rw [← (hC_closed ((toWeakSpace ℝ H).symm w)).closure_eq,
        (hC_conv ((toWeakSpace ℝ H).symm w)).toWeakSpace_closure ℝ]
      exact isClosed_closure
    exact hFw_closed.preimage continuous_subtype_val
  have hF_kkm : IsKKMMapOn Kw F := by
    intro A hAKw hAfin _ z hz
    classical
    let A₀ : Set H := (toWeakSpace ℝ H).symm '' A
    have hA₀_fin : A₀.Finite := hAfin.image (toWeakSpace ℝ H).symm
    have hA₀_sub : A₀ ⊆ K := by
      rintro v ⟨w, hwA, rfl⟩
      obtain ⟨v', hv'K, hv'w⟩ := hAKw hwA
      simpa [← hv'w] using hv'K
    let u : H := (toWeakSpace ℝ H).symm z
    have hu_hull : u ∈ convexHull ℝ A₀ := by
      have hz_img : z ∈ (toWeakSpace ℝ H).toLinearMap '' convexHull ℝ A₀ := by
        rw [LinearMap.image_convexHull]
        have himg : (toWeakSpace ℝ H).toLinearMap '' A₀ = A := by
          ext w
          simp only [A₀, Set.mem_image, LinearEquiv.coe_coe, exists_exists_and_eq_and,
            LinearEquiv.apply_symm_apply, exists_eq_right]
        rwa [himg]
      obtain ⟨u', hu', hu'z⟩ := hz_img
      have hu'_eq : u' = u := by
        dsimp only [u]
        rw [← hu'z]
        exact ((toWeakSpace ℝ H).symm_apply_apply u').symm
      rwa [← hu'_eq]
    have huK : u ∈ K := convexHull_min hA₀_sub hconv hu_hull
    let s : Finset H := hA₀_fin.toFinset
    have hs_eq : (s : Set H) = A₀ := hA₀_fin.coe_toFinset
    have hu_mem_s : u ∈ convexHull ℝ (s : Set H) := hs_eq ▸ hu_hull
    obtain ⟨w, hw_nn, hw_sum, hcomb⟩ := Finset.mem_convexHull'.mp hu_mem_s
    have hsum_nonneg : 0 ≤ ∑ v ∈ s, w v * ⟪G v, v - u⟫_ℝ := by
      have hdrop : ∑ v ∈ s, w v * ⟪G u, v - u⟫_ℝ = 0 := by
        have hvec : ∑ v ∈ s, w v • (v - u) = 0 := by
          simp only [smul_sub, Finset.sum_sub_distrib, hcomb, ← Finset.sum_smul, hw_sum,
            one_smul, sub_self]
        calc ∑ v ∈ s, w v * ⟪G u, v - u⟫_ℝ
            = ∑ v ∈ s, ⟪G u, w v • (v - u)⟫_ℝ := Finset.sum_congr rfl fun v _ ↦ by
              rw [real_inner_smul_right]
          _ = ⟪G u, ∑ v ∈ s, w v • (v - u)⟫_ℝ := by rw [inner_sum]
          _ = 0 := by rw [hvec, inner_zero_right]
      have hdiff : ∑ v ∈ s, w v * ⟪G v, v - u⟫_ℝ =
          ∑ v ∈ s, w v * ⟪G v - G u, v - u⟫_ℝ + ∑ v ∈ s, w v * ⟪G u, v - u⟫_ℝ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← mul_add, ← inner_add_left, sub_add_cancel]
      rw [hdiff, hdrop, add_zero]
      refine Finset.sum_nonneg fun v hv ↦ mul_nonneg (hw_nn v hv) ?_
      exact hG_mono v (hA₀_sub (hs_eq ▸ hv)) u huK
    have hex_pos : ∃ v ∈ s, 0 ≤ ⟪G v, v - u⟫_ℝ := by
      by_contra hneg
      push Not at hneg
      obtain ⟨v₀, hv₀_s, hv₀_pos⟩ : ∃ v₀ ∈ s, 0 < w v₀ := by
        by_contra hall0
        push Not at hall0
        linarith [hw_sum, Finset.sum_eq_zero fun v hv ↦ le_antisymm (hall0 v hv) (hw_nn v hv)]
      have hterm_le : ∀ v ∈ s, w v * ⟪G v, v - u⟫_ℝ ≤ 0 := fun v hv ↦
        mul_nonpos_of_nonneg_of_nonpos (hw_nn v hv) (hneg v hv).le
      have hstrict : w v₀ * ⟪G v₀, v₀ - u⟫_ℝ < 0 :=
        mul_neg_of_pos_of_neg hv₀_pos (hneg v₀ hv₀_s)
      have hlt : ∑ v ∈ s, w v * ⟪G v, v - u⟫_ℝ < 0 := by
        simpa only [Finset.sum_const_zero] using
          Finset.sum_lt_sum hterm_le ⟨v₀, hv₀_s, hstrict⟩
      exact not_lt_of_ge hsum_nonneg hlt
    obtain ⟨v, hv_s, hv_ge⟩ := hex_pos
    have hv_A₀ : v ∈ A₀ := hs_eq ▸ hv_s
    obtain ⟨w₀, hw₀_A, hw₀_eq⟩ := hv_A₀
    refine Set.mem_biUnion hw₀_A ⟨u, ⟨huK, ?_⟩, ?_⟩
    · simpa only [Set.mem_ofPred_eq, hw₀_eq] using hv_ge
    · dsimp only [u]; exact (toWeakSpace ℝ H).apply_symm_apply z
  obtain ⟨zStar, hzStar_Kw, hzStar_all⟩ :=
    hF_kkm.exists_mem_forall_mem_of_isCompact Set.Subset.rfl hKw_ne hKw_comp hKw_conv hF_closed
  let uStar : H := (toWeakSpace ℝ H).symm zStar
  have huStar_K : uStar ∈ K := by
    obtain ⟨u', hu'K, hu'z⟩ := hzStar_Kw
    have heq : u' = uStar := ((toWeakSpace ℝ H).symm_apply_apply u').symm.trans
      (congrArg (toWeakSpace ℝ H).symm hu'z)
    exact heq ▸ hu'K
  refine ⟨uStar, (GameTheory.isVariationalInequalitySol_iff_minty hconv hG_mono hG_cont).mpr
    ⟨huStar_K, fun v hvK ↦ ?_⟩⟩
  obtain ⟨u', hu'C, hu'z⟩ := hzStar_all (toWeakSpace ℝ H v) (Set.mem_image_of_mem _ hvK)
  have hu'_eq : u' = uStar := ((toWeakSpace ℝ H).symm_apply_apply u').symm.trans
    (congrArg (toWeakSpace ℝ H).symm hu'z)
  simpa only [C, Set.mem_inter_iff, Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply,
    hu'_eq] using hu'C.2

/-- **Hierarchical Minty–KKM existence over zero sets**: if $M : H \to \mathcal{P}(H)$ is
maximally monotone on a real Hilbert space with bounded effective domain and nonempty zero set
$\mathcal{S}_0 = \mathrm{zer}(M)$, and $G : H \to H$ is continuous and monotone on $\mathcal{S}_0$,
then $\mathrm{VI}(\mathcal{S}_0, G)$ admits at least one solution. -/
theorem exists_isVariationalInequalitySol_zeroSet {M : H → Set H} (hM : IsMaximalMonotone M)
    (hbdd : Bornology.IsBounded (effectiveDomain M)) (hzer : (zeroSet M).Nonempty)
    {G : H → H} (hG_cont : ContinuousOn G (zeroSet M))
    (hG_mono : GameTheory.IsMonotoneOperatorOn (zeroSet M) G) :
    ∃ u, GameTheory.IsVariationalInequalitySol (zeroSet M) G u := by
  have hzer_sub : zeroSet M ⊆ effectiveDomain M := fun x hx ↦ ⟨0, hx⟩
  exact exists_isVariationalInequalitySol_of_closed_convex_bounded hzer hM.isClosed_zeroSet
    hM.convex_zeroSet (hbdd.subset hzer_sub) hG_cont hG_mono

/-- **Hierarchical uniqueness under strict monotonicity**: under the hypotheses of
`exists_isVariationalInequalitySol_zeroSet`, if $G$ is strictly monotone on $\mathrm{zer}(M)$, then
$\mathrm{VI}(\mathrm{zer}(M), G)$ admits a unique solution. -/
theorem existsUnique_isVariationalInequalitySol_zeroSet_of_isStrictlyMonotone {M : H → Set H}
    (hM : IsMaximalMonotone M) (hbdd : Bornology.IsBounded (effectiveDomain M))
    (hzer : (zeroSet M).Nonempty) {G : H → H} (hG_cont : ContinuousOn G (zeroSet M))
    (hG_strict : GameTheory.IsStrictlyMonotoneOperatorOn (zeroSet M) G) :
    ∃! u, GameTheory.IsVariationalInequalitySol (zeroSet M) G u := by
  obtain ⟨u, hu⟩ := exists_isVariationalInequalitySol_zeroSet hM hbdd hzer hG_cont
    hG_strict.isMonotoneOperatorOn
  exact ⟨u, hu, fun v hv ↦
    GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn hG_strict hv hu⟩

/-- **Hierarchical existence and uniqueness under strong monotonicity**: if
$M : H \to \mathcal{P}(H)$ is maximally monotone on a real Hilbert space with bounded effective
domain and nonempty zero set, and $G : H \to H$ is continuous and $\mu$-strongly monotone
($\mu > 0$) on $\mathrm{zer}(M)$, then $\mathrm{VI}(\mathrm{zer}(M), G)$ admits a unique
solution. -/
theorem existsUnique_isVariationalInequalitySol_zeroSet_of_isStronglyMonotone {M : H → Set H}
    (hM : IsMaximalMonotone M) (hbdd : Bornology.IsBounded (effectiveDomain M))
    (hzer : (zeroSet M).Nonempty) {G : H → H} {μ : ℝ} (hμ : 0 < μ)
    (hG_cont : ContinuousOn G (zeroSet M))
    (hG_strong : GameTheory.IsStronglyMonotoneOperatorOn (zeroSet M) μ G) :
    ∃! u, GameTheory.IsVariationalInequalitySol (zeroSet M) G u :=
  existsUnique_isVariationalInequalitySol_zeroSet_of_isStrictlyMonotone hM hbdd hzer hG_cont
    (hG_strong.isStrictlyMonotoneOperatorOn hμ)

end HilbertVIExistence

/-! ### Unboundedness of Range under Bounded Domain -/

section RangeUnbounded

/-- **Unboundedness of range under bounded domain**: on any nontrivial real inner product space,
if $M : H \to \mathcal{P}(H)$ is maximally monotone and $\mathrm{dom}(M)$ is bounded, then
$\mathrm{ran}(M)$ is unbounded. -/
theorem not_isBounded_operatorRange_of_isMaximalMonotone_of_isBounded_effectiveDomain
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]
    {M : H → Set H} (hM : IsMaximalMonotone M) (hbdd : Bornology.IsBounded (effectiveDomain M)) :
    ¬ Bornology.IsBounded (operatorRange M) := by
  intro hrange_bdd
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
  let u : H := ‖u₀‖⁻¹ • u₀
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let B : ℝ := max 0 B₀
  have hB_dom : ∀ y ∈ effectiveDomain M, ‖y‖ ≤ B := fun y hy ↦ (hB₀ y hy).trans (le_max_right 0 B₀)
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hrange_bdd
  let R : ℝ := max 0 R₀
  have hR_ran : ∀ v ∈ operatorRange M, ‖v‖ ≤ R := fun v hv ↦ (hR₀ v hv).trans (le_max_right 0 R₀)
  let x : H := (B + 1) • u
  have hx_norm : ‖x‖ = B + 1 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
  have hx_notMem : x ∉ effectiveDomain M := by
    intro hx_dom
    have hle := hB_dom x hx_dom
    linarith
  let t : ℝ := (2 * B + 1) * R + 1
  have hmem_x : t • u ∈ M x := by
    refine hM.mem_of_monotone fun y v hv ↦ ?_
    have hy_norm : ‖y‖ ≤ B := hB_dom y ⟨v, hv⟩
    have hv_norm : ‖v‖ ≤ R := hR_ran v ⟨y, hv⟩
    have hxu : 1 ≤ ⟪x - y, u⟫_ℝ := by
      have hcs : ⟪y, u⟫_ℝ ≤ B := by
        calc ⟪y, u⟫_ℝ ≤ ‖y‖ * ‖u‖ := real_inner_le_norm y u
          _ = ‖y‖ := by rw [hu_norm, mul_one]
          _ ≤ B := hy_norm
      have hxx : ⟪x, u⟫_ℝ = B + 1 := by
        dsimp only [x]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
      rw [inner_sub_left, hxx]
      linarith
    have hxv : ⟪x - y, v⟫_ℝ ≤ (2 * B + 1) * R := by
      have hxy_norm : ‖x - y‖ ≤ 2 * B + 1 := by
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ ≤ (B + 1) + B := add_le_add hx_norm.le hy_norm
          _ = 2 * B + 1 := by ring
      calc ⟪x - y, v⟫_ℝ ≤ ‖x - y‖ * ‖v‖ := real_inner_le_norm (x - y) v
        _ ≤ (2 * B + 1) * R := mul_le_mul hxy_norm hv_norm (norm_nonneg v) (by positivity)
    rw [inner_sub_right, real_inner_smul_right]
    nlinarith [show (0 : ℝ) < t by positivity]
  exact hx_notMem ⟨t • u, hmem_x⟩

end RangeUnbounded

/-! ### Optimality Gap, Feasibility Gaps, and Weak Sharpness -/

section GapFunctionals

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **optimality gap** $\mathrm{Gap}_{\mathrm{opt}}(u) =
\sup_{v \in \mathrm{zer}(M)} \langle G(v), u - v \rangle$ for $G : H \to H$ over the zero set of
$M : H \to \mathcal{P}(H)$. -/
noncomputable def optGap (M : H → Set H) (G : H → H) (u : H) : ℝ :=
  sSup ((fun v ↦ ⟪G v, u - v⟫_ℝ) '' zeroSet M)

/-- Definitional unfolding of `PaperLib.MonotoneOperator.optGap`. -/
theorem optGap_def (M : H → Set H) (G : H → H) (u : H) :
    optGap M G u = sSup ((fun v ↦ ⟪G v, u - v⟫_ℝ) '' zeroSet M) := by rfl

/-- Boundedness of $\mathrm{zer}(M)$ and uniform norm boundedness of $G$ on $\mathrm{zer}(M)$
ensure `BddAbove` for the supremum defining `optGap M G u`. -/
theorem bddAbove_optGap_image_of_bounded {M : H → Set H} {G : H → H}
    (hbdd : Bornology.IsBounded (zeroSet M)) {C_G : ℝ} (hG : ∀ v ∈ zeroSet M, ‖G v‖ ≤ C_G)
    (u : H) : BddAbove ((fun v ↦ ⟪G v, u - v⟫_ℝ) '' zeroSet M) := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let R : ℝ := max 0 R₀
  let C : ℝ := max 0 C_G
  refine ⟨C * (‖u‖ + R), ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hvR : ‖v‖ ≤ R := (hR₀ v hv).trans (le_max_right 0 R₀)
  have hGC : ‖G v‖ ≤ C := (hG v hv).trans (le_max_right 0 C_G)
  calc ⟪G v, u - v⟫_ℝ ≤ ‖G v‖ * ‖u - v‖ := real_inner_le_norm (G v) (u - v)
    _ ≤ C * (‖u‖ + R) := by
        refine mul_le_mul hGC ?_ (norm_nonneg _) (le_max_left 0 C_G)
        linarith [norm_sub_le u v]

/-- Boundedness of $\mathrm{zer}(M)$ and global Lipschitz continuity of $G$ ensure `BddAbove` for
the supremum defining `optGap M G u`. -/
theorem bddAbove_optGap_image_of_lipschitzWith {M : H → Set H} {G : H → H} {K : ℝ≥0}
    (hbdd : Bornology.IsBounded (zeroSet M)) (hG : LipschitzWith K G) (u : H) :
    BddAbove ((fun v ↦ ⟪G v, u - v⟫_ℝ) '' zeroSet M) := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let R : ℝ := max 0 R₀
  refine bddAbove_optGap_image_of_bounded hbdd (C_G := ‖G 0‖ + (K : ℝ) * R) (fun v hv ↦ ?_) u
  have hlip : ‖G v - G 0‖ ≤ (K : ℝ) * ‖v‖ := by
    simpa only [dist_eq_norm, sub_zero] using hG.dist_le_mul v 0
  have hvR : ‖v‖ ≤ R := (hR₀ v hv).trans (le_max_right 0 R₀)
  calc ‖G v‖ = ‖(G v - G 0) + G 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖G v - G 0‖ + ‖G 0‖ := norm_add_le _ _
    _ ≤ (K : ℝ) * ‖v‖ + ‖G 0‖ := by linarith
    _ ≤ ‖G 0‖ + (K : ℝ) * R := by nlinarith [K.coe_nonneg]

/-- At any $u \in \mathrm{zer}(M)$ where the defining supremum is bounded above, `optGap M G u` is
nonnegative. -/
theorem optGap_nonneg_of_mem_zeroSet {M : H → Set H} {G : H → H} {u : H}
    (hu : u ∈ zeroSet M) (hbdd : BddAbove ((fun v ↦ ⟪G v, u - v⟫_ℝ) '' zeroSet M)) :
    0 ≤ optGap M G u := by
  have h0 : (0 : ℝ) ∈ (fun v ↦ ⟪G v, u - v⟫_ℝ) '' zeroSet M :=
    ⟨u, hu, by simp only [sub_self, inner_zero_right]⟩
  exact le_csSup hbdd h0

/-- If $G$ is monotone on $\mathrm{zer}(M)$ and $u$ solves $\mathrm{VI}(\mathrm{zer}(M), G)$, then
$\mathrm{Gap}_{\mathrm{opt}}(u) \le 0$. -/
theorem optGap_nonpos_of_isVariationalInequalitySol {M : H → Set H} {G : H → H} {u : H}
    (hmono : GameTheory.IsMonotoneOperatorOn (zeroSet M) G)
    (hvi : GameTheory.IsVariationalInequalitySol (zeroSet M) G u) : optGap M G u ≤ 0 := by
  refine Real.sSup_nonpos ?_
  rintro _ ⟨v, hv, rfl⟩
  dsimp only
  have h1 : 0 ≤ ⟪G u, v - u⟫_ℝ := hvi.2 v hv
  have h2 : 0 ≤ ⟪G v - G u, v - u⟫_ℝ := hmono v hv u hvi.1
  rw [inner_sub_left] at h2
  rw [show u - v = -(v - u) by abel, inner_neg_right, neg_nonpos]
  linarith

/-- If $G$ is monotone on $\mathrm{zer}(M)$ and $u$ solves $\mathrm{VI}(\mathrm{zer}(M), G)$, then
$\mathrm{Gap}_{\mathrm{opt}}(u) = 0$. -/
theorem optGap_eq_zero_of_isVariationalInequalitySol {M : H → Set H} {G : H → H} {u : H}
    (hmono : GameTheory.IsMonotoneOperatorOn (zeroSet M) G)
    (hvi : GameTheory.IsVariationalInequalitySol (zeroSet M) G u) : optGap M G u = 0 := by
  have hle : optGap M G u ≤ 0 := optGap_nonpos_of_isVariationalInequalitySol hmono hvi
  have hbdd : BddAbove ((fun v ↦ ⟪G v, u - v⟫_ℝ) '' zeroSet M) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    have h1 : 0 ≤ ⟪G u, v - u⟫_ℝ := hvi.2 v hv
    have h2 : 0 ≤ ⟪G v - G u, v - u⟫_ℝ := hmono v hv u hvi.1
    rw [inner_sub_left] at h2
    rw [show u - v = -(v - u) by abel, inner_neg_right, neg_nonpos]
    linarith
  exact le_antisymm hle (optGap_nonneg_of_mem_zeroSet hvi.1 hbdd)

/-- Characterization of $\mathrm{VI}(\mathrm{zer}(M), G)$ via the optimality gap at
$u \in \mathrm{zer}(M)$: when $M$ is maximally monotone, $G$ is continuous and monotone on
$\mathrm{zer}(M)$, and the optimality-gap image is bounded above, $\mathrm{Gap}_{\mathrm{opt}}(u)
\le 0$ if and only if $u$ solves $\mathrm{VI}(\mathrm{zer}(M), G)$. -/
theorem optGap_le_zero_iff_isVariationalInequalitySol {M : H → Set H}
    (hM : IsMaximalMonotone M) {G : H → H} (hG_cont : ContinuousOn G (zeroSet M))
    (hG_mono : GameTheory.IsMonotoneOperatorOn (zeroSet M) G) {u : H}
    (hu : u ∈ zeroSet M) (hbdd : BddAbove ((fun v ↦ ⟪G v, u - v⟫_ℝ) '' zeroSet M)) :
    optGap M G u ≤ 0 ↔ GameTheory.IsVariationalInequalitySol (zeroSet M) G u := by
  rw [GameTheory.isVariationalInequalitySol_iff_minty hM.convex_zeroSet hG_mono hG_cont]
  refine ⟨fun hle ↦ ⟨hu, fun v hv ↦ ?_⟩, fun ⟨_, hminty⟩ ↦ ?_⟩
  · have hv_le : ⟪G v, u - v⟫_ℝ ≤ optGap M G u := le_csSup hbdd ⟨v, hv, rfl⟩
    have hv_nonpos : ⟪G v, u - v⟫_ℝ ≤ 0 := hv_le.trans hle
    rwa [show u - v = -(v - u) by abel, inner_neg_right, neg_nonpos] at hv_nonpos
  · refine Real.sSup_nonpos ?_
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [show u - v = -(v - u) by abel, inner_neg_right, neg_nonpos]
    exact hminty v hv

/-- Characterization of $\mathrm{VI}(\mathrm{zer}(M), G)$ via `optGap` when $\mathrm{zer}(M)$
is bounded and $G$ is globally `K`-Lipschitz. -/
theorem optGap_le_zero_iff_isVariationalInequalitySol_of_lipschitzWith {M : H → Set H}
    (hM : IsMaximalMonotone M) (hbdd : Bornology.IsBounded (zeroSet M)) {G : H → H} {K : ℝ≥0}
    (hG_mono : GameTheory.IsMonotoneOperatorOn (zeroSet M) G) (hG_lip : LipschitzWith K G)
    {u : H} (hu : u ∈ zeroSet M) :
    optGap M G u ≤ 0 ↔ GameTheory.IsVariationalInequalitySol (zeroSet M) G u :=
  optGap_le_zero_iff_isVariationalInequalitySol hM hG_lip.continuous.continuousOn hG_mono hu
    (bddAbove_optGap_image_of_lipschitzWith hbdd hG_lip u)

/-- Lower bound $\mathrm{Gap}_{\mathrm{opt}}(u) \ge -C_G \cdot \mathrm{dist}(u, \mathrm{zer}(M))$
when $\mathrm{zer}(M)$ is nonempty, $\|G(v)\| \le C_G$ on $\mathrm{zer}(M)$, and the supremum image
is bounded above. -/
theorem neg_mul_infDist_le_optGap {M : H → Set H} {G : H → H} {C_G : ℝ}
    (hzer : (zeroSet M).Nonempty) (hG : ∀ v ∈ zeroSet M, ‖G v‖ ≤ C_G) {u : H}
    (hbdd : BddAbove ((fun v ↦ ⟪G v, u - v⟫_ℝ) '' zeroSet M)) :
    -C_G * Metric.infDist u (zeroSet M) ≤ optGap M G u := by
  obtain ⟨v₀, hv₀⟩ := hzer
  have hC_nn : 0 ≤ C_G := (norm_nonneg (G v₀)).trans (hG v₀ hv₀)
  have hpoint : ∀ v ∈ zeroSet M, -(C_G * dist u v) ≤ optGap M G u := fun v hv ↦ by
    have hcs : -⟪G v, u - v⟫_ℝ ≤ C_G * dist u v := by
      rw [← inner_neg_right, dist_eq_norm]
      calc ⟪G v, -(u - v)⟫_ℝ ≤ ‖G v‖ * ‖-(u - v)‖ := real_inner_le_norm _ _
        _ = ‖G v‖ * ‖u - v‖ := by rw [norm_neg]
        _ ≤ C_G * ‖u - v‖ := mul_le_mul_of_nonneg_right (hG v hv) (norm_nonneg _)
    have hle_sup : ⟪G v, u - v⟫_ℝ ≤ optGap M G u := le_csSup hbdd ⟨v, hv, rfl⟩
    linarith
  rcases eq_or_lt_of_le hC_nn with rfl | hC_pos
  · have h0 := hpoint v₀ hv₀
    simpa only [zero_mul, neg_zero] using h0
  · have hdiv : -(optGap M G u) / C_G ≤ Metric.infDist u (zeroSet M) := by
      refine (Metric.le_infDist ⟨v₀, hv₀⟩).mpr fun v hv ↦ ?_
      rw [div_le_iff₀ hC_pos, mul_comm]
      linarith [hpoint v hv]
    have hmul := mul_le_mul_of_nonneg_left hdiv hC_pos.le
    rw [mul_div_cancel₀ _ hC_pos.ne'] at hmul
    linarith

/-- Lower bound $\mathrm{Gap}_{\mathrm{opt}}(u) \ge -C_G \cdot \mathrm{dist}(u, \mathrm{zer}(M))$
when $\mathrm{zer}(M)$ is nonempty and bounded and $\|G(v)\| \le C_G$ on $\mathrm{zer}(M)$. -/
theorem neg_mul_infDist_le_optGap_of_isBounded {M : H → Set H} {G : H → H} {C_G : ℝ}
    (hzer : (zeroSet M).Nonempty) (hbdd : Bornology.IsBounded (zeroSet M))
    (hG : ∀ v ∈ zeroSet M, ‖G v‖ ≤ C_G) (u : H) :
    -C_G * Metric.infDist u (zeroSet M) ≤ optGap M G u :=
  neg_mul_infDist_le_optGap hzer hG (bddAbove_optGap_image_of_bounded hbdd hG u)

/-- **Weak sequential lower semicontinuity of `optGap`**: if $u_k \rightharpoonup u^*$ weakly,
$\mathrm{Gap}_{\mathrm{opt}}(u_k) \le b_k$ with $b_k \to l$, $\mathrm{zer}(M)$ is nonempty, and
each optimality-gap image at $u_k$ is bounded above, then $\mathrm{Gap}_{\mathrm{opt}}(u^*) \le l$.
-/
theorem optGap_weakSeqLsc_le {M : H → Set H} {G : H → H} (hzer : (zeroSet M).Nonempty)
    {u : ℕ → H} {uStar : H}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H uStar)))
    {b : ℕ → ℝ} {l : ℝ} (hle : ∀ k, optGap M G (u k) ≤ b k) (hb : Tendsto b atTop (𝓝 l))
    (hbdd : ∀ k, BddAbove ((fun v ↦ ⟪G v, u k - v⟫_ℝ) '' zeroSet M)) :
    optGap M G uStar ≤ l := by
  have himg_ne : ((fun v ↦ ⟪G v, uStar - v⟫_ℝ) '' zeroSet M).Nonempty :=
    let ⟨v₀, hv₀⟩ := hzer
    ⟨⟪G v₀, uStar - v₀⟫_ℝ, v₀, hv₀, rfl⟩
  refine csSup_le himg_ne ?_
  rintro _ ⟨v, hv, rfl⟩
  have hlim_in : Tendsto (fun k ↦ ⟪G v, u k - v⟫_ℝ) atTop (𝓝 ⟪G v, uStar - v⟫_ℝ) := by
    have h1 := tendsto_inner_of_tendsto_toWeakSpace hu (G v)
    have h2 := h1.sub (tendsto_const_nhds (x := ⟪G v, v⟫_ℝ))
    simpa only [inner_sub_right] using h2
  have hpt_le : ∀ k, ⟪G v, u k - v⟫_ℝ ≤ b k := fun k ↦
    (le_csSup (hbdd k) ⟨v, hv, rfl⟩).trans (hle k)
  exact le_of_tendsto_of_tendsto hlim_in hb (Eventually.of_forall hpt_le)

/-- Weak sequential lower semicontinuity of `optGap` when $\mathrm{zer}(M)$ is nonempty and
bounded and $\|G(v)\| \le C_G$ on $\mathrm{zer}(M)$. -/
theorem optGap_weakSeqLsc_le_of_isBounded {M : H → Set H} {G : H → H} {C_G : ℝ}
    (hzer : (zeroSet M).Nonempty) (hbdd : Bornology.IsBounded (zeroSet M))
    (hG : ∀ v ∈ zeroSet M, ‖G v‖ ≤ C_G) {u : ℕ → H} {uStar : H}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H uStar)))
    {b : ℕ → ℝ} {l : ℝ} (hle : ∀ k, optGap M G (u k) ≤ b k) (hb : Tendsto b atTop (𝓝 l)) :
    optGap M G uStar ≤ l :=
  optGap_weakSeqLsc_le hzer hu hle hb fun k ↦ bddAbove_optGap_image_of_bounded hbdd hG (u k)

/-- The **$R$-restricted feasibility gap** $\mathrm{Gap}_{\mathrm{feas}}^{(R)}(x) =
\sup\{\langle v, x - y \rangle \mid (y, v) \in \mathrm{gra}(M),\; \|v\| \le R\}$. -/
noncomputable def feasGapBounded (M : H → Set H) (R : ℝ) (x : H) : ℝ :=
  sSup ((fun p : H × H ↦ ⟪p.2, x - p.1⟫_ℝ) '' {p ∈ graph M | ‖p.2‖ ≤ R})

/-- Definitional unfolding of `PaperLib.MonotoneOperator.feasGapBounded`. -/
theorem feasGapBounded_def (M : H → Set H) (R : ℝ) (x : H) :
    feasGapBounded M R x =
      sSup ((fun p : H × H ↦ ⟪p.2, x - p.1⟫_ℝ) '' {p ∈ graph M | ‖p.2‖ ≤ R}) := by rfl

/-- Boundedness of $\mathrm{dom}(M)$ ensures `BddAbove` for the $R$-restricted feasibility gap. -/
theorem bddAbove_feasGapBounded {M : H → Set H} (hbdd : Bornology.IsBounded (effectiveDomain M))
    (R : ℝ) (x : H) :
    BddAbove ((fun p : H × H ↦ ⟪p.2, x - p.1⟫_ℝ) '' {p ∈ graph M | ‖p.2‖ ≤ R}) := by
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let B : ℝ := max 0 B₀
  let R' : ℝ := max 0 R
  refine ⟨R' * (‖x‖ + B), ?_⟩
  rintro _ ⟨p, ⟨hp_graph, hp_norm⟩, rfl⟩
  have hp_dom : ‖p.1‖ ≤ B := (hB₀ p.1 ⟨p.2, hp_graph⟩).trans (le_max_right 0 B₀)
  have hp_R : ‖p.2‖ ≤ R' := hp_norm.trans (le_max_right 0 R)
  calc ⟪p.2, x - p.1⟫_ℝ ≤ ‖p.2‖ * ‖x - p.1‖ := real_inner_le_norm p.2 (x - p.1)
    _ ≤ R' * (‖x‖ + B) := by
        refine mul_le_mul hp_R ?_ (norm_nonneg _) (le_max_left 0 R)
        linarith [norm_sub_le x p.1]

/-- For $R \ge 0$, if $\mathrm{zer}(M)$ is nonempty and $\mathrm{dom}(M)$ is bounded, then
`feasGapBounded M R x` is nonnegative. -/
theorem feasGapBounded_nonneg {M : H → Set H} (hzer : (zeroSet M).Nonempty)
    (hbdd : Bornology.IsBounded (effectiveDomain M)) {R : ℝ} (hR : 0 ≤ R) (x : H) :
    0 ≤ feasGapBounded M R x := by
  obtain ⟨y₀, hy₀⟩ := hzer
  have hmem : (0 : ℝ) ∈ (fun p : H × H ↦ ⟪p.2, x - p.1⟫_ℝ) '' {p ∈ graph M | ‖p.2‖ ≤ R} :=
    ⟨(y₀, 0), ⟨hy₀, by simpa only [norm_zero] using hR⟩, by simp only [inner_zero_left]⟩
  exact le_csSup (bddAbove_feasGapBounded hbdd R x) hmem

/-- Zero-set characterization via restricted feasibility gaps: for a maximally monotone operator $M$
with bounded effective domain, $x \in \mathrm{zer}(M)$ if and only if
$\mathrm{Gap}_{\mathrm{feas}}^{(R)}(x) \le 0$ for every $R \ge 0$. -/
theorem mem_zeroSet_iff_forall_feasGapBounded_nonpos {M : H → Set H}
    (hM : IsMaximalMonotone M) (hbdd : Bornology.IsBounded (effectiveDomain M)) (x : H) :
    x ∈ zeroSet M ↔ ∀ R ≥ 0, feasGapBounded M R x ≤ 0 := by
  constructor
  · intro hx R _
    refine Real.sSup_nonpos ?_
    rintro _ ⟨p, ⟨hp_graph, _⟩, rfl⟩
    dsimp only
    have hmono := hM.isSetMonotone hp_graph hx
    rw [sub_zero, show p.1 - x = -(x - p.1) by abel, inner_neg_left, neg_nonneg] at hmono
    rwa [real_inner_comm] at hmono
  · intro hle
    refine hM.mem_of_monotone fun y v hv ↦ ?_
    have hR : ‖v‖ ≥ 0 := norm_nonneg v
    have hmem : ⟪v, x - y⟫_ℝ ∈
        (fun p : H × H ↦ ⟪p.2, x - p.1⟫_ℝ) '' {p ∈ graph M | ‖p.2‖ ≤ ‖v‖} :=
      ⟨(y, v), ⟨hv, le_rfl⟩, rfl⟩
    have hgap := (le_csSup (bddAbove_feasGapBounded hbdd ‖v‖ x) hmem).trans (hle ‖v‖ hR)
    rw [zero_sub, inner_neg_right, neg_nonneg, real_inner_comm]
    exact hgap

/-- **Weak sequential lower semicontinuity of `feasGapBounded`**: if $\mathrm{dom}(M)$ is
bounded, $u_k \rightharpoonup u^*$ weakly, and $\mathrm{Gap}_{\mathrm{feas}}^{(R)}(u_k) \le b_k$
with $b_k \to l$, then $\mathrm{Gap}_{\mathrm{feas}}^{(R)}(u^*) \le l$. -/
theorem feasGapBounded_weakSeqLsc_le {M : H → Set H}
    (hbdd : Bornology.IsBounded (effectiveDomain M)) {R : ℝ} {u : ℕ → H} {uStar : H}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H uStar)))
    {b : ℕ → ℝ} {l : ℝ} (hle : ∀ k, feasGapBounded M R (u k) ≤ b k)
    (hb : Tendsto b atTop (𝓝 l)) :
    feasGapBounded M R uStar ≤ l := by
  by_cases hne : {p ∈ graph M | ‖p.2‖ ≤ R}.Nonempty
  · have himg_ne :
        ((fun p : H × H ↦ ⟪p.2, uStar - p.1⟫_ℝ) '' {p ∈ graph M | ‖p.2‖ ≤ R}).Nonempty :=
      let ⟨p₀, hp₀⟩ := hne
      ⟨⟪p₀.2, uStar - p₀.1⟫_ℝ, p₀, hp₀, rfl⟩
    refine csSup_le himg_ne ?_
    rintro _ ⟨p, hp, rfl⟩
    have hlim_in : Tendsto (fun k ↦ ⟪p.2, u k - p.1⟫_ℝ) atTop (𝓝 ⟪p.2, uStar - p.1⟫_ℝ) := by
      have h1 := tendsto_inner_of_tendsto_toWeakSpace hu p.2
      have h2 := h1.sub (tendsto_const_nhds (x := ⟪p.2, p.1⟫_ℝ))
      simpa only [inner_sub_right] using h2
    have hpt_le : ∀ k, ⟪p.2, u k - p.1⟫_ℝ ≤ b k := fun k ↦
      (le_csSup (bddAbove_feasGapBounded hbdd R (u k)) ⟨p, hp, rfl⟩).trans (hle k)
    exact le_of_tendsto_of_tendsto hlim_in hb (Eventually.of_forall hpt_le)
  · have hzero : ∀ x : H, feasGapBounded M R x = 0 := fun x ↦ by
      rw [feasGapBounded_def, Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty,
        Real.sSup_empty]
    have h0_le : 0 ≤ l := le_of_tendsto_of_tendsto tendsto_const_nhds hb
      (Eventually.of_forall fun k ↦ by simpa only [hzero] using hle k)
    simpa only [hzero] using h0_le

/-- The **extended-real feasibility gap** $\mathrm{Gap}_{\mathrm{feas}}(x) =
\sup_{(y, v) \in \mathrm{gra}(M)} \langle v, x - y \rangle \in \overline{\mathbb{R}}$. -/
noncomputable def feasGapEReal (M : H → Set H) (x : H) : EReal :=
  ⨆ p : graph M, (⟪p.1.2, x - p.1.1⟫_ℝ : EReal)

/-- Definitional unfolding of `PaperLib.MonotoneOperator.feasGapEReal`. -/
theorem feasGapEReal_def (M : H → Set H) (x : H) :
    feasGapEReal M x = ⨆ p : graph M, (⟪p.1.2, x - p.1.1⟫_ℝ : EReal) := by rfl

/-- Zero-set characterization via the extended-real feasibility gap: for maximally monotone $M$,
$x \in \mathrm{zer}(M)$ if and only if $\mathrm{Gap}_{\mathrm{feas}}(x) \le 0$. -/
theorem mem_zeroSet_iff_feasGapEReal_le_zero {M : H → Set H} (hM : IsMaximalMonotone M) (x : H) :
    x ∈ zeroSet M ↔ feasGapEReal M x ≤ 0 := by
  constructor
  · intro hx
    refine iSup_le fun p ↦ ?_
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    have hmono := hM.isSetMonotone p.2 hx
    rw [sub_zero, show p.1.1 - x = -(x - p.1.1) by abel, inner_neg_left, neg_nonneg] at hmono
    rwa [real_inner_comm] at hmono
  · intro hle
    refine hM.mem_of_monotone fun y v hv ↦ ?_
    have hle_p : (⟪v, x - y⟫_ℝ : EReal) ≤ feasGapEReal M x :=
      le_iSup (fun p : graph M ↦ (⟪p.1.2, x - p.1.1⟫_ℝ : EReal)) ⟨(y, v), hv⟩
    have hnonpos := EReal.coe_le_coe_iff.mp (hle_p.trans (hle.trans_eq EReal.coe_zero.symm))
    rw [zero_sub, inner_neg_right, neg_nonneg, real_inner_comm]
    exact hnonpos

/-- Whenever $\mathrm{zer}(M)$ is nonempty, `feasGapEReal M x` is nonnegative. -/
theorem feasGapEReal_nonneg_of_nonempty {M : H → Set H} (hzer : (zeroSet M).Nonempty) (x : H) :
    0 ≤ feasGapEReal M x := by
  obtain ⟨y₀, hy₀⟩ := hzer
  have h0 : (0 : EReal) = (⟪(0 : H), x - y₀⟫_ℝ : EReal) := by
    simp only [inner_zero_left, EReal.coe_zero]
  rw [h0]
  exact le_iSup (fun p : graph M ↦ (⟪p.1.2, x - p.1.1⟫_ℝ : EReal)) ⟨(y₀, 0), hy₀⟩

/-- For any composite operator $M = F + N_K$ and any $u \in K$, the extended-real feasibility gap
equals $\sup_{y \in K} \langle F(y), u - y \rangle$ in $\overline{\mathbb{R}}$. -/
theorem feasGapEReal_opAdd_convexNormalCone_eq_iSup {K : Set H} {F : H → H} {u : H} (hu : u ∈ K) :
    feasGapEReal (opAdd (ofFun F) (VariationalAnalysis.convexNormalCone K)) u =
      ⨆ y : K, (⟪F y.1, u - y.1⟫_ℝ : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun p ↦ ?_
    obtain ⟨_, rfl, q, hq, hp2⟩ := p.2
    have hle_y : ⟪F p.1.1 + q, u - p.1.1⟫_ℝ ≤ ⟪F p.1.1, u - p.1.1⟫_ℝ := by
      rw [inner_add_left]
      linarith [hq.2 u hu]
    refine (EReal.coe_le_coe_iff.mpr (hp2 ▸ hle_y)).trans ?_
    exact le_iSup (fun y : K ↦ (⟪F y.1, u - y.1⟫_ℝ : EReal)) ⟨p.1.1, hq.1⟩
  · refine iSup_le fun y ↦ ?_
    have hmem : F y.1 ∈ opAdd (ofFun F) (VariationalAnalysis.convexNormalCone K) y.1 :=
      ⟨F y.1, rfl, 0, VariationalAnalysis.zero_mem_convexNormalCone y.2, add_zero (F y.1)⟩
    exact le_iSup (fun p : graph (opAdd (ofFun F) (VariationalAnalysis.convexNormalCone K)) ↦
      (⟪p.1.2, u - p.1.1⟫_ℝ : EReal)) ⟨(y.1, F y.1), hmem⟩

/-- For any composite operator $M = F + N_K$ and any $u \in K$, if the real supremum
$\sup_{y \in K} \langle F(y), u - y \rangle$ is bounded above, then
$\mathrm{Gap}_{\mathrm{feas}}(u) = \sup_{y \in K} \langle F(y), u - y \rangle$. -/
theorem feasGapEReal_opAdd_convexNormalCone_eq {K : Set H} {F : H → H} {u : H} (hu : u ∈ K)
    (hbdd : BddAbove ((fun y ↦ ⟪F y, u - y⟫_ℝ) '' K)) :
    feasGapEReal (opAdd (ofFun F) (VariationalAnalysis.convexNormalCone K)) u =
      ((sSup ((fun y ↦ ⟪F y, u - y⟫_ℝ) '' K) : ℝ) : EReal) := by
  rw [feasGapEReal_opAdd_convexNormalCone_eq_iSup hu]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨y.1, y.2, rfl⟩)
  · generalize hs : (⨆ y : K, (⟪F y.1, u - y.1⟫_ℝ : EReal)) = s
    induction s with
    | bot =>
      have h0 : (0 : EReal) ≤ ⨆ y : K, (⟪F y.1, u - y.1⟫_ℝ : EReal) := by
        have hu0 : (0 : EReal) = (⟪F u, u - u⟫_ℝ : EReal) := by simp
        rw [hu0]
        exact le_iSup (fun y : K ↦ (⟪F y.1, u - y.1⟫_ℝ : EReal)) ⟨u, hu⟩
      rw [hs] at h0
      exact False.elim (not_le_of_gt (EReal.bot_lt_coe 0) h0)
    | top => exact le_top
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      refine csSup_le ⟨⟪F u, u - u⟫_ℝ, u, hu, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hle : (⟪F y, u - y⟫_ℝ : EReal) ≤ (r : EReal) := by
        rw [← hs]
        exact le_iSup (fun z : K ↦ (⟪F z.1, u - z.1⟫_ℝ : EReal)) ⟨y, hy⟩
      exact EReal.coe_le_coe_iff.mp hle

/-- The zero set $\mathrm{zer}(M)$ is **weakly sharp** of order $\rho$ with constant $\kappa$ if
$\kappa \cdot \mathrm{dist}(u, \mathrm{zer}(M))^\rho \le \mathrm{Gap}_{\mathrm{feas}}(u)$ for
all $u \in \mathrm{dom}(M)$. -/
def IsWeaklySharpZeroSet (M : H → Set H) (κ ρ : ℝ) : Prop :=
  ∀ u ∈ effectiveDomain M, ((κ * Metric.infDist u (zeroSet M) ^ ρ : ℝ) : EReal) ≤ feasGapEReal M u

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsWeaklySharpZeroSet`. -/
theorem isWeaklySharpZeroSet_def (M : H → Set H) (κ ρ : ℝ) :
    IsWeaklySharpZeroSet M κ ρ ↔
      ∀ u ∈ effectiveDomain M,
        ((κ * Metric.infDist u (zeroSet M) ^ ρ : ℝ) : EReal) ≤ feasGapEReal M u :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.MonotoneOperator.IsWeaklySharpZeroSet`. -/
@[grind =]
theorem isWeaklySharpZeroSet_iff {M : H → Set H} {κ ρ : ℝ} :
    IsWeaklySharpZeroSet M κ ρ ↔
      ∀ u ∈ effectiveDomain M,
        ((κ * Metric.infDist u (zeroSet M) ^ ρ : ℝ) : EReal) ≤ feasGapEReal M u :=
  Iff.rfl

/-- Weak sharpness bound for composite variational inequalities: if $F + N_K$ has a weakly sharp
zero set of order $\rho$ with constant $\kappa$, $u \in K$, and
$\sup_{y \in K} \langle F(y), u - y \rangle$ is bounded above, then
$\kappa \cdot \mathrm{dist}(u, \mathrm{SOL}(K, F))^\rho \le \sup_{y \in K} \langle F(y), u - y
\rangle$. -/
theorem mul_infDist_rpow_le_sSup_of_opAdd_convexNormalCone {K : Set H} {F : H → H} {κ ρ : ℝ}
    (hws : IsWeaklySharpZeroSet (opAdd (ofFun F) (VariationalAnalysis.convexNormalCone K)) κ ρ)
    {u : H} (hu : u ∈ K) (hbdd : BddAbove ((fun y ↦ ⟪F y, u - y⟫_ℝ) '' K)) :
    κ * Metric.infDist u {x : H | GameTheory.IsVariationalInequalitySol K F x} ^ ρ ≤
      sSup ((fun y ↦ ⟪F y, u - y⟫_ℝ) '' K) := by
  have hu_dom : u ∈ effectiveDomain (opAdd (ofFun F) (VariationalAnalysis.convexNormalCone K)) :=
    ⟨F u, F u, rfl, 0, VariationalAnalysis.zero_mem_convexNormalCone hu, add_zero (F u)⟩
  have h1 := hws u hu_dom
  rw [zeroSet_opAdd_convexNormalCone K F, feasGapEReal_opAdd_convexNormalCone_eq hu hbdd,
    EReal.coe_le_coe_iff] at h1
  exact h1

end GapFunctionals

end PaperLib.MonotoneOperator

/-! ### Variational Duality and Maximal Monotonicity of the Nuclear Norm Subdifferential -/

namespace PaperLib.LinearMap

section NuclearNorm

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The **nuclear norm** (trace norm) $\|T\|_* = \sum_i \sigma_i(T)$ of a linear map
$T : E \to_{\mathbb{R}} F$ between finite-dimensional real inner product spaces. -/
noncomputable def nuclearNorm (T : E →ₗ[ℝ] F) : ℝ :=
  ∑ i ∈ T.singularValues.support, T.singularValues i

/-- Definitional unfolding of `PaperLib.LinearMap.nuclearNorm`. -/
theorem nuclearNorm_def (T : E →ₗ[ℝ] F) :
    nuclearNorm T = ∑ i ∈ T.singularValues.support, T.singularValues i := by rfl

/-- The nuclear norm is always nonnegative. -/
theorem nuclearNorm_nonneg (T : E →ₗ[ℝ] F) : 0 ≤ nuclearNorm T :=
  Finset.sum_nonneg fun i _ ↦ T.singularValues_nonneg i

/-- The nuclear norm of the zero linear map is `0`. -/
@[simp]
theorem nuclearNorm_zero : nuclearNorm (0 : E →ₗ[ℝ] F) = 0 := by
  simp [nuclearNorm_def]

/-- Finite-dimensional index representation $\|T\|_* = \sum_{i < \dim E} \sigma_i(T)$. -/
theorem nuclearNorm_eq_sum_fin (T : E →ₗ[ℝ] F) :
    nuclearNorm T = ∑ i : Fin (Module.finrank ℝ E), T.singularValues i := by
  rw [nuclearNorm_def]
  have hsub : T.singularValues.support ⊆ Finset.range (Module.finrank ℝ E) := by
    intro i hi
    rw [Finset.mem_range]
    by_contra hle
    push Not at hle
    exact (Finsupp.mem_support_iff.mp hi) (T.singularValues_of_finrank_le hle)
  rw [Finset.sum_subset hsub fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi,
    Fin.sum_univ_eq_sum_range]

private lemma trace_adjoint_comp_le_nuclearNorm_aux (T : E →ₗ[ℝ] F) :
    (∀ U : E →ₗ[ℝ] F, (∀ v, ‖U v‖ ≤ ‖v‖) →
      _root_.LinearMap.trace ℝ E (U.adjoint ∘ₗ T) ≤ nuclearNorm T) ∧
      ∃ U₀ : E →ₗ[ℝ] F, (∀ v, ‖U₀ v‖ ≤ ‖v‖) ∧
        _root_.LinearMap.trace ℝ E (U₀.adjoint ∘ₗ T) = nuclearNorm T := by
  let n : ℕ := Module.finrank ℝ E
  let hS := T.isSymmetric_adjoint_comp_self
  let e : OrthonormalBasis (Fin n) ℝ E := hS.eigenvectorBasis rfl
  have hTe_orth : ∀ i j : Fin n, i ≠ j → ⟪T (e i), T (e j)⟫_ℝ = 0 := fun i j hij ↦ by
    have h1 : ⟪T (e i), T (e j)⟫_ℝ = ⟪e i, (T.adjoint ∘ₗ T) (e j)⟫_ℝ :=
      (_root_.LinearMap.adjoint_inner_right T (e i) (T (e j))).symm
    have h2 : (T.adjoint ∘ₗ T) (e j) = (T.singularValues j ^ 2) • e j := by
      have happ := hS.apply_eigenvectorBasis rfl j
      simp only [RCLike.ofReal_real_eq_id, id_eq] at happ
      rw [happ, ← T.sq_singularValues_fin rfl j]
    rw [h1, h2, real_inner_smul_right, e.inner_eq_zero hij, mul_zero]
  have hTe_norm : ∀ i : Fin n, ‖T (e i)‖ = T.singularValues i := fun i ↦ by
    have hsq : ‖T (e i)‖ ^ 2 = T.singularValues i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,
        ← _root_.LinearMap.adjoint_inner_right T (e i) (T (e i))]
      change ⟪e i, (T.adjoint ∘ₗ T) (e i)⟫_ℝ = T.singularValues i ^ 2
      have happ := hS.apply_eigenvectorBasis rfl i
      simp only [RCLike.ofReal_real_eq_id, id_eq] at happ
      rw [happ, ← T.sq_singularValues_fin rfl i, real_inner_smul_right, e.inner_eq_one i, mul_one]
    have h0 := sq_eq_sq₀ (norm_nonneg (T (e i))) (T.singularValues_nonneg i)
    exact h0.mp hsq
  have hupper : ∀ U : E →ₗ[ℝ] F, (∀ v, ‖U v‖ ≤ ‖v‖) →
      _root_.LinearMap.trace ℝ E (U.adjoint ∘ₗ T) ≤ nuclearNorm T := fun U hU ↦ by
    rw [_root_.LinearMap.trace_eq_sum_inner (U.adjoint ∘ₗ T) e, nuclearNorm_eq_sum_fin]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ⟪e i, U.adjoint (T (e i))⟫_ℝ ≤ T.singularValues i
    rw [_root_.LinearMap.adjoint_inner_right]
    calc ⟪U (e i), T (e i)⟫_ℝ ≤ ‖U (e i)‖ * ‖T (e i)‖ := real_inner_le_norm _ _
      _ ≤ ‖e i‖ * T.singularValues i := mul_le_mul (hU (e i)) (hTe_norm i).le (norm_nonneg _)
        (norm_nonneg _)
      _ = T.singularValues i := by rw [e.orthonormal.norm_eq_one, one_mul]
  let u₀ : Fin n → F := fun i ↦
    if T.singularValues i = 0 then 0 else (T.singularValues i)⁻¹ • T (e i)
  let U₀ : E →ₗ[ℝ] F := e.toBasis.constr ℝ u₀
  have hU₀_apply : ∀ i : Fin n, U₀ (e i) = u₀ i := fun i ↦ e.toBasis.constr_basis ℝ u₀ i
  have hu₀_orth : ∀ i j : Fin n, i ≠ j → ⟪u₀ i, u₀ j⟫_ℝ = 0 := fun i j hij ↦ by
    dsimp only [u₀]
    split_ifs <;> simp [inner_smul_left, inner_smul_right, hTe_orth i j hij]
  have hu₀_norm_sq : ∀ i : Fin n, ‖u₀ i‖ ^ 2 ≤ 1 := fun i ↦ by
    dsimp only [u₀]
    split_ifs with h0
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (T.singularValues_nonneg i)),
        hTe_norm i, inv_mul_cancel₀ h0, one_pow]
  have hU₀_contr : ∀ v : E, ‖U₀ v‖ ≤ ‖v‖ := fun v ↦ by
    have hv_sum : v = ∑ i : Fin n, (e.repr v i) • e i := (e.sum_repr v).symm
    have hUv : U₀ v = ∑ i : Fin n, (e.repr v i) • u₀ i := by
      conv_lhs => rw [hv_sum]
      simp only [map_sum, map_smul, hU₀_apply]
    have hsq_le : ‖U₀ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hUv, sum_inner]
      have hinner_eq : ∀ i : Fin n,
          ⟪(e.repr v i) • u₀ i, ∑ j : Fin n, (e.repr v j) • u₀ j⟫_ℝ =
            (e.repr v i) ^ 2 * ‖u₀ i‖ ^ 2 := fun i ↦ by
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
        · intro j _ hji
          rw [real_inner_smul_left, real_inner_smul_right, hu₀_orth i j hji.symm, mul_zero,
            mul_zero]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      simp_rw [hinner_eq]
      calc ∑ i : Fin n, (e.repr v i) ^ 2 * ‖u₀ i‖ ^ 2
          ≤ ∑ i : Fin n, (e.repr v i) ^ 2 * 1 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hu₀_norm_sq i) (sq_nonneg _)
        _ = ∑ i : Fin n, (e.repr v i) ^ 2 := by simp only [mul_one]
        _ = ‖e.repr v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        _ = ‖v‖ ^ 2 := by rw [e.repr.norm_map v]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
  have hU₀_trace : _root_.LinearMap.trace ℝ E (U₀.adjoint ∘ₗ T) = nuclearNorm T := by
    rw [_root_.LinearMap.trace_eq_sum_inner (U₀.adjoint ∘ₗ T) e, nuclearNorm_eq_sum_fin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪e i, U₀.adjoint (T (e i))⟫_ℝ = T.singularValues i
    rw [_root_.LinearMap.adjoint_inner_right, hU₀_apply]
    dsimp only [u₀]
    split_ifs with h0
    · simp [h0]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hTe_norm i, sq, ← mul_assoc,
        inv_mul_cancel₀ h0, one_mul]
  exact ⟨hupper, U₀, hU₀_contr, hU₀_trace⟩

/-- **Variational duality for the nuclear norm**: $\|T\|_* = \sup\{\mathrm{tr}(U^* T) \mid
U : E \to_{\mathbb{R}} F,\; \forall v,\, \|U v\| \le \|v\|\}$. -/
theorem nuclearNorm_eq_sSup_trace_adjoint_comp (T : E →ₗ[ℝ] F) :
    nuclearNorm T =
      sSup ((fun U : E →ₗ[ℝ] F ↦ _root_.LinearMap.trace ℝ E (U.adjoint ∘ₗ T)) ''
        {U : E →ₗ[ℝ] F | ∀ v, ‖U v‖ ≤ ‖v‖}) := by
  obtain ⟨hupper, U₀, hU₀_contr, hU₀_trace⟩ := trace_adjoint_comp_le_nuclearNorm_aux T
  symm
  refine IsGreatest.csSup_eq ⟨⟨U₀, hU₀_contr, hU₀_trace⟩, ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  exact hupper U hU

private lemma trace_adjoint_comp_le_nuclearNorm (T U : E →ₗ[ℝ] F)
    (hU : ∀ v, ‖U v‖ ≤ ‖v‖) :
    _root_.LinearMap.trace ℝ E (U.adjoint ∘ₗ T) ≤ nuclearNorm T :=
  (trace_adjoint_comp_le_nuclearNorm_aux T).1 U hU

/-- Triangle inequality for `PaperLib.LinearMap.nuclearNorm`. -/
theorem nuclearNorm_add_le (T₁ T₂ : E →ₗ[ℝ] F) :
    nuclearNorm (T₁ + T₂) ≤ nuclearNorm T₁ + nuclearNorm T₂ := by
  rw [nuclearNorm_eq_sSup_trace_adjoint_comp (T₁ + T₂)]
  refine csSup_le ⟨0, 0, fun _ ↦ by simp, by simp⟩ ?_
  rintro _ ⟨U, hU, rfl⟩
  dsimp only
  rw [_root_.LinearMap.comp_add, map_add]
  exact add_le_add (trace_adjoint_comp_le_nuclearNorm T₁ U hU)
    (trace_adjoint_comp_le_nuclearNorm T₂ U hU)

/-- Absolute homogeneity for `PaperLib.LinearMap.nuclearNorm`. -/
theorem nuclearNorm_smul (c : ℝ) (T : E →ₗ[ℝ] F) :
    nuclearNorm (c • T) = |c| * nuclearNorm T := by
  have hle : ∀ (a : ℝ) (S : E →ₗ[ℝ] F), nuclearNorm (a • S) ≤ |a| * nuclearNorm S := by
    intro a S
    rw [nuclearNorm_eq_sSup_trace_adjoint_comp (a • S)]
    refine csSup_le ⟨0, 0, fun _ ↦ by simp, by simp⟩ ?_
    rintro _ ⟨U, hU, rfl⟩
    dsimp only
    rw [_root_.LinearMap.comp_smul, map_smul, smul_eq_mul]
    rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (trace_adjoint_comp_le_nuclearNorm S U hU) ha
    · have hneg : ∀ v, ‖(-U) v‖ ≤ ‖v‖ := fun v ↦ by
        simpa only [_root_.LinearMap.neg_apply, norm_neg] using hU v
      have htr := trace_adjoint_comp_le_nuclearNorm S (-U) hneg
      rw [map_neg, _root_.LinearMap.neg_comp, map_neg] at htr
      rw [abs_of_neg ha]
      nlinarith
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine le_antisymm (hle c T) ?_
    have hback := hle c⁻¹ (c • T)
    rw [inv_smul_smul₀ hc, abs_inv] at hback
    have hpos : 0 < |c| := abs_pos.mpr hc
    exact (le_inv_mul_iff₀ hpos).mp hback

/-- Convexity of the nuclear norm on $E \to_{\mathbb{R}} F$. -/
theorem convexOn_nuclearNorm :
    ConvexOn ℝ Set.univ (PaperLib.LinearMap.nuclearNorm : (E →ₗ[ℝ] F) → ℝ) := by
  refine ⟨convex_univ, fun T₁ _ T₂ _ a b ha hb _ ↦ ?_⟩
  calc nuclearNorm (a • T₁ + b • T₂)
      ≤ nuclearNorm (a • T₁) + nuclearNorm (b • T₂) := nuclearNorm_add_le _ _
    _ = |a| * nuclearNorm T₁ + |b| * nuclearNorm T₂ := by rw [nuclearNorm_smul, nuclearNorm_smul]
    _ = a * nuclearNorm T₁ + b * nuclearNorm T₂ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a • nuclearNorm T₁ + b • nuclearNorm T₂ := rfl

/-- Orthonormal-basis Frobenius trace bound: for any contraction $U : E \to_{\mathbb{R}} F$ and any
$T : E \to_{\mathbb{R}} F$,
$|\mathrm{tr}(U^* T)| \le \sqrt{\dim E} \cdot \sqrt{\mathrm{tr}(T^* T)}$. -/
theorem abs_trace_adjoint_comp_le (U T : E →ₗ[ℝ] F) (hU : ∀ v, ‖U v‖ ≤ ‖v‖) :
    |_root_.LinearMap.trace ℝ E (U.adjoint ∘ₗ T)| ≤
      √(Module.finrank ℝ E) * √(_root_.LinearMap.trace ℝ E (T.adjoint ∘ₗ T)) := by
  let e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  rw [_root_.LinearMap.trace_eq_sum_inner (U.adjoint ∘ₗ T) e,
    _root_.LinearMap.trace_eq_sum_inner (T.adjoint ∘ₗ T) e]
  have hsum_T : ∑ i : Fin (Module.finrank ℝ E), ⟪e i, (T.adjoint ∘ₗ T) (e i)⟫_ℝ =
      ∑ i : Fin (Module.finrank ℝ E), ‖T (e i)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪e i, T.adjoint (T (e i))⟫_ℝ = ‖T (e i)‖ ^ 2
    rw [_root_.LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [hsum_T]
  have hcs_abs : |∑ i : Fin (Module.finrank ℝ E), ⟪e i, (U.adjoint ∘ₗ T) (e i)⟫_ℝ| ≤
      ∑ i : Fin (Module.finrank ℝ E), ‖U (e i)‖ * ‖T (e i)‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    change |⟪e i, U.adjoint (T (e i))⟫_ℝ| ≤ ‖U (e i)‖ * ‖T (e i)‖
    rw [_root_.LinearMap.adjoint_inner_right]
    exact abs_real_inner_le_norm (U (e i)) (T (e i))
  have hcs_sqrt : ∑ i : Fin (Module.finrank ℝ E), ‖U (e i)‖ * ‖T (e i)‖ ≤
      √(∑ i : Fin (Module.finrank ℝ E), ‖U (e i)‖ ^ 2) *
        √(∑ i : Fin (Module.finrank ℝ E), ‖T (e i)‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖U (e i)‖) (fun i ↦ ‖T (e i)‖)
  have hU_sum : ∑ i : Fin (Module.finrank ℝ E), ‖U (e i)‖ ^ 2 ≤ Module.finrank ℝ E := by
    calc ∑ i : Fin (Module.finrank ℝ E), ‖U (e i)‖ ^ 2
        ≤ ∑ _ : Fin (Module.finrank ℝ E), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have h1 : ‖U (e i)‖ ≤ 1 := (hU (e i)).trans_eq (e.orthonormal.norm_eq_one i)
          exact (sq_le_one_iff₀ (norm_nonneg _)).mpr h1
      _ = Module.finrank ℝ E := by simp
  refine hcs_abs.trans (hcs_sqrt.trans ?_)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hU_sum) (Real.sqrt_nonneg _)

/-- Frobenius-trace Lipschitz bound for the nuclear norm on $E \to_{\mathbb{R}} F$:
$| \|T_1\|_* - \|T_2\|_* | \le \sqrt{\dim E} \cdot \sqrt{\mathrm{tr}((T_1 - T_2)^* (T_1 - T_2))}$.
-/
theorem abs_nuclearNorm_sub_le (T₁ T₂ : E →ₗ[ℝ] F) :
    |nuclearNorm T₁ - nuclearNorm T₂| ≤
      √(Module.finrank ℝ E) *
        √(_root_.LinearMap.trace ℝ E ((T₁ - T₂).adjoint ∘ₗ (T₁ - T₂))) := by
  have hsub_le : ∀ A B : E →ₗ[ℝ] F, nuclearNorm A - nuclearNorm B ≤
      √(Module.finrank ℝ E) *
        √(_root_.LinearMap.trace ℝ E ((A - B).adjoint ∘ₗ (A - B))) := by
    intro A B
    rw [nuclearNorm_eq_sSup_trace_adjoint_comp A]
    have hcs : ∀ U : E →ₗ[ℝ] F, (∀ v, ‖U v‖ ≤ ‖v‖) →
        _root_.LinearMap.trace ℝ E (U.adjoint ∘ₗ A) ≤ nuclearNorm B +
          √(Module.finrank ℝ E) *
            √(_root_.LinearMap.trace ℝ E ((A - B).adjoint ∘ₗ (A - B))) := by
      intro U hU
      have hsplit : U.adjoint ∘ₗ A = U.adjoint ∘ₗ B + U.adjoint ∘ₗ (A - B) := by
        rw [← _root_.LinearMap.comp_add, add_sub_cancel]
      rw [hsplit, map_add]
      have h1 := trace_adjoint_comp_le_nuclearNorm B U hU
      have h2 := (le_abs_self _).trans (abs_trace_adjoint_comp_le U (A - B) hU)
      linarith
    have hsup : sSup ((fun U : E →ₗ[ℝ] F ↦ _root_.LinearMap.trace ℝ E (U.adjoint ∘ₗ A)) ''
        {U : E →ₗ[ℝ] F | ∀ v, ‖U v‖ ≤ ‖v‖}) ≤ nuclearNorm B +
          √(Module.finrank ℝ E) *
            √(_root_.LinearMap.trace ℝ E ((A - B).adjoint ∘ₗ (A - B))) := by
      refine csSup_le ⟨0, 0, fun _ ↦ by simp, by simp⟩ ?_
      rintro _ ⟨U, hU, rfl⟩
      exact hcs U hU
    linarith
  refine abs_sub_le_iff.mpr ⟨hsub_le T₁ T₂, ?_⟩
  have hadj : (T₂ - T₁).adjoint ∘ₗ (T₂ - T₁) = (T₁ - T₂).adjoint ∘ₗ (T₁ - T₂) := by
    rw [show T₂ - T₁ = -(T₁ - T₂) by abel, map_neg, _root_.LinearMap.neg_comp,
      _root_.LinearMap.comp_neg, neg_neg]
  simpa only [hadj] using hsub_le T₂ T₁

/-- Operator-norm Lipschitz continuity of `PaperLib.LinearMap.nuclearNorm` on continuous linear
maps $E \to_L F$ with Lipschitz constant $\dim E$. -/
theorem lipschitzWith_nuclearNorm :
    LipschitzWith (Module.finrank ℝ E : ℝ≥0)
      (fun T : E →L[ℝ] F ↦ nuclearNorm T.toLinearMap) := by
  refine LipschitzWith.of_dist_le_mul fun T₁ T₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_natCast]
  have htr_le : _root_.LinearMap.trace ℝ E
      ((T₁ - T₂).toLinearMap.adjoint ∘ₗ (T₁ - T₂).toLinearMap) ≤
      (Module.finrank ℝ E : ℝ) * ‖T₁ - T₂‖ ^ 2 := by
    let e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
    rw [_root_.LinearMap.trace_eq_sum_inner
      ((T₁ - T₂).toLinearMap.adjoint ∘ₗ (T₁ - T₂).toLinearMap) e]
    calc ∑ i : Fin (Module.finrank ℝ E),
          ⟪e i, ((T₁ - T₂).toLinearMap.adjoint ∘ₗ (T₁ - T₂).toLinearMap) (e i)⟫_ℝ
        = ∑ i : Fin (Module.finrank ℝ E), ‖(T₁ - T₂) (e i)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change ⟪e i, (T₁ - T₂).toLinearMap.adjoint ((T₁ - T₂).toLinearMap (e i))⟫_ℝ =
            ‖(T₁ - T₂) (e i)‖ ^ 2
          rw [_root_.LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
          rfl
      _ ≤ ∑ _ : Fin (Module.finrank ℝ E), ‖T₁ - T₂‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have h1 : ‖(T₁ - T₂) (e i)‖ ≤ ‖T₁ - T₂‖ := by
            simpa only [e.orthonormal.norm_eq_one i, mul_one] using (T₁ - T₂).le_opNorm (e i)
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (Module.finrank ℝ E : ℝ) * ‖T₁ - T₂‖ ^ 2 := by simp
  have hsqrt : √(_root_.LinearMap.trace ℝ E
      ((T₁ - T₂).toLinearMap.adjoint ∘ₗ (T₁ - T₂).toLinearMap)) ≤
      √(Module.finrank ℝ E) * ‖T₁ - T₂‖ := by
    calc √(_root_.LinearMap.trace ℝ E
          ((T₁ - T₂).toLinearMap.adjoint ∘ₗ (T₁ - T₂).toLinearMap))
        ≤ √((Module.finrank ℝ E : ℝ) * ‖T₁ - T₂‖ ^ 2) := Real.sqrt_le_sqrt htr_le
      _ = √(Module.finrank ℝ E) * √(‖T₁ - T₂‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg _) _
      _ = √(Module.finrank ℝ E) * ‖T₁ - T₂‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
  have h1 := abs_nuclearNorm_sub_le T₁.toLinearMap T₂.toLinearMap
  have hsub : T₁.toLinearMap - T₂.toLinearMap = (T₁ - T₂).toLinearMap := rfl
  rw [hsub] at h1
  calc |nuclearNorm T₁.toLinearMap - nuclearNorm T₂.toLinearMap|
      ≤ √(Module.finrank ℝ E) *
          √(_root_.LinearMap.trace ℝ E
            ((T₁ - T₂).toLinearMap.adjoint ∘ₗ (T₁ - T₂).toLinearMap)) := h1
    _ ≤ √(Module.finrank ℝ E) * (√(Module.finrank ℝ E) * ‖T₁ - T₂‖) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    _ = (√(Module.finrank ℝ E) * √(Module.finrank ℝ E)) * ‖T₁ - T₂‖ := by ring
    _ = (Module.finrank ℝ E : ℝ) * ‖T₁ - T₂‖ := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

end NuclearNorm

end PaperLib.LinearMap

namespace PaperLib.Matrix

open _root_.Matrix

section FrobeniusPairing

variable {m n : Type*}

/-- The Frobenius bilinear pairing $\langle A, B \rangle_F = \sum_{i, j} A_{ij} B_{ij}$ on
real $m \times n$ matrices as a bilinear map in the canonical matrix module structure, agreeing
with `⟪A, B⟫_ℝ` under `Matrix.Norms.Frobenius` (`PaperLib.Matrix.frobeniusPairing_eq_inner`). -/
def frobeniusPairing (m n : Type*) [Fintype m] [Fintype n] :
    _root_.Matrix m n ℝ →ₗ[ℝ] _root_.Matrix m n ℝ →ₗ[ℝ] ℝ :=
  _root_.LinearMap.mk₂ ℝ (fun A B : _root_.Matrix m n ℝ ↦ ∑ i, ∑ j, A i j * B i j)
    (fun A₁ A₂ B ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun c A B ↦ by simp [mul_assoc, Finset.mul_sum])
    (fun A B₁ B₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun c A B ↦ by simp [mul_left_comm, Finset.mul_sum])

/-- Evaluation formula for `PaperLib.Matrix.frobeniusPairing`. -/
@[simp, grind =]
theorem frobeniusPairing_apply [Fintype m] [Fintype n] (A B : _root_.Matrix m n ℝ) :
    frobeniusPairing m n A B = ∑ i, ∑ j, A i j * B i j := by rfl

private noncomputable def toEucl (A : _root_.Matrix m n ℝ) : EuclideanSpace ℝ (m × n) :=
  WithLp.toLp 2 (fun p : m × n ↦ A p.1 p.2)

private def ofEucl (v : EuclideanSpace ℝ (m × n)) : _root_.Matrix m n ℝ :=
  _root_.Matrix.of (fun i j ↦ v (i, j))

private lemma ofEucl_toEucl (A : _root_.Matrix m n ℝ) : ofEucl (toEucl A) = A := rfl

private lemma toEucl_ofEucl (v : EuclideanSpace ℝ (m × n)) : toEucl (ofEucl v) = v := rfl

private lemma ofEucl_add (v w : EuclideanSpace ℝ (m × n)) :
    ofEucl (v + w) = ofEucl v + ofEucl w := rfl

private lemma ofEucl_smul (c : ℝ) (v : EuclideanSpace ℝ (m × n)) :
    ofEucl (c • v) = c • ofEucl v := rfl

private lemma continuous_ofEucl :
    Continuous (ofEucl : EuclideanSpace ℝ (m × n) → _root_.Matrix m n ℝ) :=
  continuous_pi fun _ ↦ continuous_pi fun _ ↦ (PiLp.continuous_apply 2 _ _).comp continuous_id

section FrobeniusInner

open scoped _root_.Matrix.Norms.Frobenius

variable [Fintype m] [Fintype n]

/-- Under `Matrix.Norms.Frobenius`, `PaperLib.Matrix.frobeniusPairing m n A B` agrees with
`⟪A, B⟫_ℝ`. -/
theorem frobeniusPairing_eq_inner (A B : _root_.Matrix m n ℝ) :
    frobeniusPairing m n A B = ⟪A, B⟫_ℝ := by
  rw [frobeniusPairing_apply, _root_.Matrix.frobenius_real_inner_eq_sum_mul]

private lemma inner_toEucl (A B : _root_.Matrix m n ℝ) :
    ⟪toEucl A, toEucl B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
    _root_.Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [toEucl, WithLp.ofLp_toLp, star_trivial, mul_comm]

end FrobeniusInner

end FrobeniusPairing

section MatrixNuclearNorm

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

section Frobenius

open scoped _root_.Matrix.Norms.Frobenius

private lemma convexOn_nuclearNorm_ofEucl :
    ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (m × n) ↦ (ofEucl v).nuclearNorm) := by
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab ↦ ?_⟩
  change (ofEucl (a • v + b • w)).nuclearNorm ≤
    a * (ofEucl v).nuclearNorm + b * (ofEucl w).nuclearNorm
  rw [ofEucl_add, ofEucl_smul, ofEucl_smul]
  exact _root_.Matrix.convexOn_nuclearNorm.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma mem_subdiff_frobeniusPairing_iff_eucl {A G : _root_.Matrix m n ℝ} :
    G ∈ TauCeti.subdifferential (frobeniusPairing m n)
        (fun X : _root_.Matrix m n ℝ ↦ (X.nuclearNorm : EReal)) A ↔
      toEucl G ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (m × n)))
        (fun v : EuclideanSpace ℝ (m × n) ↦ ((ofEucl v).nuclearNorm : EReal)) (toEucl A) := by
  rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h w
    have hB := h (ofEucl w)
    rw [frobeniusPairing_eq_inner, ← inner_toEucl (ofEucl w - A) G,
      show toEucl (ofEucl w - A) = w - toEucl A from rfl] at hB
    rw [ofEucl_toEucl, innerₗ_apply_apply]
    exact hB
  · intro h B
    have hw := h (toEucl B)
    rw [innerₗ_apply_apply, ofEucl_toEucl, ofEucl_toEucl,
      show toEucl B - toEucl A = toEucl (B - A) from rfl, inner_toEucl,
      ← frobeniusPairing_eq_inner] at hw
    exact hw

/-- **Maximal monotonicity of the nuclear norm subdifferential**: in the Frobenius inner product,
the convex subdifferential $\partial \|\cdot\|_*$ on $\mathbb{R}^{m \times n}$ is maximally
monotone. -/
theorem isMaximalMonotone_subdifferential_nuclearNorm :
    _root_.MonotoneOperator.IsMaximalMonotone
      (TauCeti.subdifferential (frobeniusPairing m n)
        (fun A : _root_.Matrix m n ℝ ↦ (A.nuclearNorm : EReal))) := by
  have := FiniteDimensional.completeSpace ℝ (EuclideanSpace ℝ (m × n))
  let φ : EuclideanSpace ℝ (m × n) → EReal := fun v ↦ ((ofEucl v).nuclearNorm : EReal)
  have hproper : VariationalAnalysis.IsProperPotential φ :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hconv : Convex ℝ {q : EuclideanSpace ℝ (m × n) × ℝ | φ q.1 ≤ q.2} := by
    convert (convexOn_nuclearNorm_ofEucl (m := m) (n := n)).convex_epigraph using 1
    ext ⟨v, r⟩
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Set.mem_univ, true_and, φ]
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp
      (_root_.Matrix.continuous_nuclearNorm.comp continuous_ofEucl)).lowerSemicontinuous
  have hmax := _root_.MonotoneOperator.isMaximalMonotone_subdifferential hproper hconv hlsc
  refine ⟨fun A B U V hU hV ↦ ?_, fun A U h ↦ ?_⟩
  · rw [mem_subdiff_frobeniusPairing_iff_eucl] at hU hV
    have hmono := hmax.isSetMonotone hU hV
    rw [show toEucl A - toEucl B = toEucl (A - B) from rfl,
      show toEucl U - toEucl V = toEucl (U - V) from rfl, inner_toEucl] at hmono
    exact hmono
  · rw [mem_subdiff_frobeniusPairing_iff_eucl]
    refine hmax.mem_of_monotone fun y v hv ↦ ?_
    have hmem : ofEucl v ∈ TauCeti.subdifferential (frobeniusPairing m n)
        (fun X : _root_.Matrix m n ℝ ↦ (X.nuclearNorm : EReal)) (ofEucl y) := by
      rw [mem_subdiff_frobeniusPairing_iff_eucl, toEucl_ofEucl, toEucl_ofEucl]
      exact hv
    have hineq := h hmem
    rwa [← inner_toEucl, show toEucl (A - ofEucl y) = toEucl A - y from rfl,
      show toEucl (U - ofEucl v) = toEucl U - v from rfl] at hineq

/-- The effective domain of the nuclear norm subdifferential is all of $\mathbb{R}^{m \times n}$. -/
theorem effectiveDomain_subdifferential_nuclearNorm :
    _root_.MonotoneOperator.effectiveDomain
      (TauCeti.subdifferential (frobeniusPairing m n)
        (fun A : _root_.Matrix m n ℝ ↦ (A.nuclearNorm : EReal))) = Set.univ := by
  have := FiniteDimensional.completeSpace ℝ (EuclideanSpace ℝ (m × n))
  ext A
  simp only [_root_.MonotoneOperator.mem_effectiveDomain_iff, Set.mem_univ, iff_true]
  let f : EuclideanSpace ℝ (m × n) → ℝ := fun v ↦ (ofEucl v).nuclearNorm
  have hconv : ConvexOn ℝ Set.univ f := convexOn_nuclearNorm_ofEucl
  have hcont : Continuous f := _root_.Matrix.continuous_nuclearNorm.comp continuous_ofEucl
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt f (toEucl A) :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hconv hcont.continuousAt
  obtain ⟨g, hg⟩ := hlip.nonempty_clarkeGradSubdiff
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hconv
    hcont.continuousAt] at hg
  refine ⟨ofEucl g, mem_subdiff_frobeniusPairing_iff_eucl.mpr ?_⟩
  rw [toEucl_ofEucl, TauCeti.mem_subdifferential_coe_iff]
  intro w
  rw [innerₗ_apply_apply, real_inner_comm]
  exact hg w

end Frobenius

end MatrixNuclearNorm

end PaperLib.Matrix

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

namespace PaperLib.MonotoneOperator

open _root_.MonotoneOperator

/-- Concrete unbounded-range witness on $\mathbb{R}$: the normal cone of $[0, 1]$ is maximally
monotone with bounded effective domain $[0, 1]$, hence has unbounded range. -/
private theorem not_isBounded_operatorRange_convexNormalCone_Icc :
    ¬ Bornology.IsBounded
      (operatorRange (VariationalAnalysis.convexNormalCone (Set.Icc (0 : ℝ) 1))) := by
  have hM : IsMaximalMonotone (VariationalAnalysis.convexNormalCone (Set.Icc (0 : ℝ) 1)) :=
    isMaximalMonotone_convexNormalCone ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc 0 1)
  have hdom : Bornology.IsBounded
      (effectiveDomain (VariationalAnalysis.convexNormalCone (Set.Icc (0 : ℝ) 1))) := by
    refine Metric.isBounded_Icc (0 : ℝ) 1 |>.subset fun x hx ↦ ?_
    obtain ⟨v, hv⟩ := hx
    exact hv.1
  exact not_isBounded_operatorRange_of_isMaximalMonotone_of_isBounded_effectiveDomain hM hdom

/-- Exact evaluation of the $R$-restricted feasibility gap of $N_{[0, 1]}$ on $\mathbb{R}$ for
$R \ge 0$ and $x \ge 1$: $\mathrm{Gap}_{\mathrm{feas}}^{(R)}(x) = R (x - 1)$. -/
private theorem feasGapBounded_convexNormalCone_Icc {R x : ℝ} (hR : 0 ≤ R) (hx : 1 ≤ x) :
    feasGapBounded (VariationalAnalysis.convexNormalCone (Set.Icc (0 : ℝ) 1)) R x =
      R * (x - 1) := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · refine ⟨(1, R), ⟨⟨by norm_num, fun y hy ↦ ?_⟩, ?_⟩, ?_⟩
    · simp only [RCLike.inner_apply, conj_trivial]
      nlinarith [hy.2]
    · rw [Real.norm_of_nonneg hR]
    · simp only [RCLike.inner_apply, conj_trivial]
      ring
  · rintro _ ⟨p, ⟨⟨hp1_mem, hp1_norm⟩, hp2_le⟩, rfl⟩
    dsimp only
    simp only [RCLike.inner_apply, conj_trivial]
    rcases le_or_gt p.2 0 with hp2_nonpos | hp2_pos
    · have h1 : (x - p.1) * p.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (by linarith [hp1_mem.2]) hp2_nonpos
      have h2 : 0 ≤ R * (x - 1) := mul_nonneg hR (by linarith)
      linarith
    · have hp1_ge : 1 ≤ p.1 := by
        have hcone := hp1_norm 1 (by norm_num)
        simp only [RCLike.inner_apply, conj_trivial] at hcone
        nlinarith
      have hp1_eq : p.1 = 1 := le_antisymm hp1_mem.2 hp1_ge
      have hp2_R : p.2 ≤ R := (le_abs_self p.2).trans (by simpa [Real.norm_eq_abs] using hp2_le)
      rw [hp1_eq]
      nlinarith

/-- Sharpness witness for `optGap_le_zero_iff_isVariationalInequalitySol`: outside
$\mathrm{zer}(N_{[1, 2]}) = [1, 2]$, the optimality gap of $G = \mathrm{id}$ at $u = 0$ is
strictly negative ($-1 < 0$), showing that membership $u \in \mathrm{zer}(M)$ cannot be dropped. -/
private theorem optGap_neg_witness_outside_zeroSet :
    (0 : ℝ) ∉ zeroSet (VariationalAnalysis.convexNormalCone (Set.Icc (1 : ℝ) 2)) ∧
      optGap (VariationalAnalysis.convexNormalCone (Set.Icc (1 : ℝ) 2)) id 0 = -1 ∧
      optGap (VariationalAnalysis.convexNormalCone (Set.Icc (1 : ℝ) 2)) id 0 < 0 := by
  have hzer : zeroSet (VariationalAnalysis.convexNormalCone (Set.Icc (1 : ℝ) 2)) =
      Set.Icc (1 : ℝ) 2 := by
    ext x
    rw [mem_zeroSet_iff, VariationalAnalysis.zero_mem_convexNormalCone_iff]
  have hgap : optGap (VariationalAnalysis.convexNormalCone (Set.Icc (1 : ℝ) 2)) id 0 = -1 := by
    rw [optGap_def, hzer]
    refine IsGreatest.csSup_eq ⟨⟨1, by norm_num, by simp⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    simp only [id_eq, zero_sub, RCLike.inner_apply, conj_trivial, neg_mul]
    nlinarith [hv.1]
  refine ⟨?_, hgap, by linarith⟩
  rw [hzer]
  norm_num

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for
`exists_isVariationalInequalitySol_of_closed_convex_bounded`: the planar skew rotation on the
unit closed ball admits a variational inequality solution. -/
private theorem exists_isVariationalInequalitySol_closedBall_planarSkew :
    ∃ u : EuclideanSpace ℝ (Fin 2),
      GameTheory.IsVariationalInequalitySol (Metric.closedBall 0 1) GameTheory.planarSkew u :=
  exists_isVariationalInequalitySol_of_closed_convex_bounded
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    Metric.isClosed_closedBall
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    Metric.isBounded_closedBall
    GameTheory.lipschitzWith_one_planarSkew.continuous.continuousOn
    (GameTheory.isMonotoneOperatorOn_planarSkew (Metric.closedBall 0 1))

/-- Non-vacuity witness for `IsWeaklySharpZeroSet`: the composite operator
$\mathrm{id} + N_{[1, 2]}$ on $\mathbb{R}$ has weakly sharp zero set $\{1\}$ of order $1$ with
constant $1$. -/
private theorem isWeaklySharpZeroSet_opAdd_id_Icc :
    IsWeaklySharpZeroSet
      (opAdd (ofFun (id : ℝ → ℝ)) (VariationalAnalysis.convexNormalCone (Set.Icc (1 : ℝ) 2)))
      1 1 := by
  have hzer : zeroSet
      (opAdd (ofFun (id : ℝ → ℝ)) (VariationalAnalysis.convexNormalCone (Set.Icc (1 : ℝ) 2))) =
      {1} := by
    ext x
    rw [zeroSet_opAdd_convexNormalCone, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      GameTheory.isVariationalInequalitySol_iff]
    refine ⟨fun ⟨hx, hvi⟩ ↦ ?_, ?_⟩
    · have h1 := hvi 1 (by norm_num)
      simp only [id_eq, RCLike.inner_apply, conj_trivial] at h1
      nlinarith [hx.1]
    · rintro rfl
      refine ⟨by norm_num, fun y hy ↦ ?_⟩
      simp only [id_eq, RCLike.inner_apply, conj_trivial]
      linarith [hy.1]
  intro u hu
  obtain ⟨_, _, _, q, hq, _⟩ := hu
  have hu_mem : u ∈ Set.Icc (1 : ℝ) 2 := hq.1
  rw [hzer, Real.rpow_one, one_mul, Metric.infDist_singleton, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hu_mem.1)]
  have hmem : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by norm_num
  have hgap : (⟪(id : ℝ → ℝ) 1, u - 1⟫_ℝ : EReal) ≤
      feasGapEReal
        (opAdd (ofFun (id : ℝ → ℝ)) (VariationalAnalysis.convexNormalCone (Set.Icc (1 : ℝ) 2)))
        u := by
    have hgraph : ((1 : ℝ), (1 : ℝ)) ∈
        graph (opAdd (ofFun (id : ℝ → ℝ))
          (VariationalAnalysis.convexNormalCone (Set.Icc (1 : ℝ) 2))) :=
      ⟨1, rfl, 0, VariationalAnalysis.zero_mem_convexNormalCone hmem, add_zero 1⟩
    exact le_iSup (fun p : graph _ ↦ (⟪p.1.2, u - p.1.1⟫_ℝ : EReal)) ⟨(1, 1), hgraph⟩
  simpa only [id_eq, RCLike.inner_apply, conj_trivial, mul_one] using hgap

end PaperLib.MonotoneOperator

namespace PaperLib.Matrix

open _root_.Matrix

/-- Exact nuclear norm of the $2 \times 2$ identity matrix: $\|(1 : \mathbb{R}^{2 \times 2})\|_* =
2$. -/
private theorem nuclearNorm_one_fin_two :
    (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ).nuclearNorm = 2 := by
  rw [_root_.Matrix.nuclearNorm_def, _root_.Matrix.toLpLin_one,
    TauCeti.UnitarilyInvariantSeminorm.nuclear_apply]
  change PaperLib.LinearMap.nuclearNorm
    (_root_.LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 2
  rw [PaperLib.LinearMap.nuclearNorm_eq_sSup_trace_adjoint_comp]
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have h2 : _root_.LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      ((_root_.LinearMap.id :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).adjoint ∘ₗ
        _root_.LinearMap.id) = 2 := by
    rw [_root_.LinearMap.adjoint_id, _root_.LinearMap.id_comp, _root_.LinearMap.trace_id]
    simp
  refine IsGreatest.csSup_eq ⟨⟨_root_.LinearMap.id, fun _ ↦ le_rfl, h2⟩, ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  dsimp only
  rw [_root_.LinearMap.comp_id, _root_.LinearMap.trace_eq_sum_inner U.adjoint e]
  calc ∑ i : Fin 2, ⟪e i, U.adjoint (e i)⟫_ℝ
      = ∑ i : Fin 2, ⟪U (e i), e i⟫_ℝ := Finset.sum_congr rfl fun i _ ↦
        _root_.LinearMap.adjoint_inner_right U (e i) (e i)
    _ ≤ ∑ i : Fin 2, ‖U (e i)‖ * ‖e i‖ := Finset.sum_le_sum fun i _ ↦ real_inner_le_norm _ _
    _ ≤ ∑ _ : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have h1 : ‖U (e i)‖ ≤ 1 := (hU (e i)).trans_eq (e.orthonormal.norm_eq_one i)
        simpa only [e.orthonormal.norm_eq_one i, mul_one] using h1
    _ = 2 := by norm_num

end PaperLib.Matrix

end Witnesses
