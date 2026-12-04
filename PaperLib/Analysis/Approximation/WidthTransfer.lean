module

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import PaperLib.Analysis.Spectral.HilbertScale
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Duality
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

/-!
# Kolmogorov Width Transference, Exact-Rank Equivalence, and Spectral Ellipsoids

This module develops bounded-isomorphism transference for subset Kolmogorov $n$-widths, exact-rank
subspace equivalence, finite orthogonal and orthonormal lower bounds, and exact diagonal $\ell^2$
and fractional Hilbert-scale ellipsoid width rates.

## Main declarations

* `Metric.cleOfIsUnit`, `Metric.cleOfIsUnit_apply`, `Metric.cleOfIsUnit_symm_apply`,
  `Metric.coe_cleOfIsUnit`, `Metric.coe_cleOfIsUnit_symm`, `Metric.kolmogorovWidth_image_cle_le`,
  `Metric.le_mul_kolmogorovWidth_image_cle`, `Metric.inv_norm_mul_kolmogorovWidth_le_image_cle`,
  `Metric.kolmogorovWidth_image_cle_bounds`, `Metric.le_mul_kolmogorovWidth_image_of_isUnit`,
  `Metric.inv_norm_mul_kolmogorovWidth_le_image_of_isUnit`,
  `Metric.kolmogorovWidth_image_of_isUnit_bounds`: bounded linear isomorphism and unit operator
  transference for `Metric.kolmogorovWidth`.
* `Metric.kolmogorovWidthExactDim`, `Metric.kolmogorovWidthExactDim_def`,
  `Metric.kolmogorovWidthExactDim_nonneg`, `Metric.kolmogorovWidth_le_kolmogorovWidthExactDim`,
  `Metric.kolmogorovWidthExactDim_le_worstApproxError`, `Metric.le_kolmogorovWidthExactDim_iff`,
  `Metric.kolmogorovWidthExactDim_eq_kolmogorovWidth`,
  `Metric.kolmogorovWidthExactDim_image_cle_le`,
  `Metric.le_mul_kolmogorovWidthExactDim_image_cle`,
  `Metric.kolmogorovWidthExactDim_image_cle_bounds`: exact-dimension Kolmogorov $n$-width and its
  coincidence with `Metric.kolmogorovWidth` over division rings when $n \le \mathrm{rank}(E)$.
* `Metric.le_kolmogorovWidth_of_orthogonal`,
  `Metric.sqrt_one_sub_div_le_kolmogorovWidth_orthonormal`: $N^{-1/2}$-type lower bounds for finite
  orthogonal and orthonormal families in arbitrary inner product spaces.
* `Metric.invWeightDiagCLM`, `Metric.invWeightDiagCLM_def`, `Metric.invWeightDiagCLM_apply`,
  `Metric.norm_invWeightDiagCLM`, `Metric.kolmogorovWidth_invWeightDiagCLM_image_closedBall`,
  `HilbertBasis.kolmogorovWidth_hilbertScaleUnitBall_le`,
  `HilbertBasis.kolmogorovWidth_hilbertScaleUnitBall_poly_le`: exact diagonal $\ell^2$ ellipsoid
  widths and polynomial decay bounds on fractional Hilbert-scale balls.
-/

open scoped InnerProductSpace lp ENNReal NNReal Pointwise

namespace Metric

/-! ### Bounded-Isomorphism Transference -/

section BoundedIsomorphismTransfer

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Continuous linear equivalence induced by a unit continuous linear endomorphism `T : E →L[𝕜] E`
and its ring inverse `Ring.inverse T`. -/
@[expose] public noncomputable def cleOfIsUnit {T : E →L[𝕜] E} (hT : IsUnit T) : E ≃L[𝕜] E where
  toFun := T
  invFun := ⇑(Ring.inverse T)
  map_add' := T.map_add
  map_smul' := T.map_smul
  left_inv x := by
    have h : Ring.inverse T * T = 1 := Ring.inverse_mul_cancel T hT
    exact congrArg (fun f : E →L[𝕜] E ↦ f x) h
  right_inv x := by
    have h : T * Ring.inverse T = 1 := Ring.mul_inverse_cancel T hT
    exact congrArg (fun f : E →L[𝕜] E ↦ f x) h
  continuous_toFun := T.continuous
  continuous_invFun := (Ring.inverse T).continuous

@[simp, grind =]
public theorem cleOfIsUnit_apply {T : E →L[𝕜] E} (hT : IsUnit T) (x : E) :
    cleOfIsUnit hT x = T x :=
  rfl

@[simp, grind =]
public theorem cleOfIsUnit_symm_apply {T : E →L[𝕜] E} (hT : IsUnit T) (x : E) :
    (cleOfIsUnit hT).symm x = Ring.inverse T x :=
  rfl

@[simp, grind =]
public theorem coe_cleOfIsUnit {T : E →L[𝕜] E} (hT : IsUnit T) :
    (cleOfIsUnit hT : E →L[𝕜] E) = T := by
  ext x
  rfl

@[simp, grind =]
public theorem coe_cleOfIsUnit_symm {T : E →L[𝕜] E} (hT : IsUnit T) :
    ((cleOfIsUnit hT).symm : E →L[𝕜] E) = Ring.inverse T := by
  ext x
  rfl

/-- Applying a continuous linear equivalence `e : E ≃L[𝕜] F` to a bounded subset `S` scales its
Kolmogorov $n$-width by at most `‖(e : E →L[𝕜] F)‖`. -/
public theorem kolmogorovWidth_image_cle_le (e : E ≃L[𝕜] F) {S : Set E}
    (hS : Bornology.IsBounded S) (n : ℕ) :
    kolmogorovWidth 𝕜 (e '' S) n ≤ ‖(e : E →L[𝕜] F)‖ * kolmogorovWidth 𝕜 S n :=
  kolmogorovWidth_image_clm_le (e : E →L[𝕜] F) hS n

/-- Lower-bound transference under a continuous linear equivalence `e : E ≃L[𝕜] F` on a bounded
subset `S`, without requiring nontriviality of the ambient spaces. -/
public theorem le_mul_kolmogorovWidth_image_cle (e : E ≃L[𝕜] F) {S : Set E}
    (hS : Bornology.IsBounded S) (n : ℕ) :
    kolmogorovWidth 𝕜 S n ≤ ‖(e.symm : F →L[𝕜] E)‖ * kolmogorovWidth 𝕜 (e '' S) n := by
  have heS : Bornology.IsBounded (e '' S) :=
    (e : E →L[𝕜] F).lipschitzWith.isBounded_image hS
  have h := kolmogorovWidth_image_cle_le e.symm heS n
  rwa [e.symm_image_image] at h

/-- Inverse-norm lower bound on `Metric.kolmogorovWidth 𝕜 (e '' S) n` for a continuous linear
equivalence `e : E ≃L[𝕜] F` whose inverse has nonzero operator norm. -/
public theorem inv_norm_mul_kolmogorovWidth_le_image_cle (e : E ≃L[𝕜] F)
    (hne : ‖(e.symm : F →L[𝕜] E)‖ ≠ 0) {S : Set E} (hS : Bornology.IsBounded S) (n : ℕ) :
    ‖(e.symm : F →L[𝕜] E)‖⁻¹ * kolmogorovWidth 𝕜 S n ≤ kolmogorovWidth 𝕜 (e '' S) n := by
  have hpos : 0 < ‖(e.symm : F →L[𝕜] E)‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  exact (inv_mul_le_iff₀ hpos).mpr (le_mul_kolmogorovWidth_image_cle e hS n)

/-- Two-sided norm-equivalence bounds on `Metric.kolmogorovWidth 𝕜 (e '' S) n` under a continuous
linear equivalence `e : E ≃L[𝕜] F` satisfying `c * ‖z‖ ≤ ‖e z‖ ≤ C * ‖z‖` with `0 < c`. -/
public theorem kolmogorovWidth_image_cle_bounds (e : E ≃L[𝕜] F) {c C : ℝ} (hc : 0 < c)
    (hlow : ∀ z : E, c * ‖z‖ ≤ ‖e z‖) (hupp : ∀ z : E, ‖e z‖ ≤ C * ‖z‖)
    {S : Set E} (hS : Bornology.IsBounded S) (n : ℕ) :
    c * kolmogorovWidth 𝕜 S n ≤ kolmogorovWidth 𝕜 (e '' S) n ∧
      kolmogorovWidth 𝕜 (e '' S) n ≤ C * kolmogorovWidth 𝕜 S n := by
  refine ⟨?_, ?_⟩
  · have hinv_norm : ‖(e.symm : F →L[𝕜] E)‖ ≤ c⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun w ↦ ?_
      have hw := hlow (e.symm w)
      rw [e.apply_symm_apply] at hw
      exact (le_inv_mul_iff₀ hc).mpr hw
    have hmul := le_mul_kolmogorovWidth_image_cle e hS n
    have hle : kolmogorovWidth 𝕜 S n ≤ c⁻¹ * kolmogorovWidth 𝕜 (e '' S) n :=
      hmul.trans (mul_le_mul_of_nonneg_right hinv_norm (kolmogorovWidth_nonneg _ _ _))
    exact (le_inv_mul_iff₀ hc).mp hle
  · by_cases hnonzero : ∃ z : E, ‖z‖ ≠ 0
    · obtain ⟨z, hz⟩ := hnonzero
      have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
      have hC_nonneg : 0 ≤ C := by
        have hCz : 0 ≤ C * ‖z‖ := (norm_nonneg (e z)).trans (hupp z)
        exact nonneg_of_mul_nonneg_left hCz hzpos
      have he_norm : ‖(e : E →L[𝕜] F)‖ ≤ C :=
        ContinuousLinearMap.opNorm_le_bound _ hC_nonneg hupp
      exact (kolmogorovWidth_image_cle_le e hS n).trans
        (mul_le_mul_of_nonneg_right he_norm (kolmogorovWidth_nonneg _ _ _))
    · push Not at hnonzero
      have hS_zero : kolmogorovWidth 𝕜 S n = 0 := by
        refine le_antisymm ?_ (kolmogorovWidth_nonneg _ _ _)
        refine kolmogorovWidth_le_of_forall_infDist_le (V := (⊥ : Submodule 𝕜 E))
          (by simp) le_rfl fun x _ ↦ ?_
        rw [Submodule.bot_coe, Metric.infDist_singleton, dist_zero_right, hnonzero x]
      have heS_zero : kolmogorovWidth 𝕜 (e '' S) n = 0 := by
        refine le_antisymm ?_ (kolmogorovWidth_nonneg _ _ _)
        refine kolmogorovWidth_le_of_forall_infDist_le (V := (⊥ : Submodule 𝕜 F))
          (by simp) le_rfl ?_
        rintro _ ⟨x, -, rfl⟩
        rw [Submodule.bot_coe, Metric.infDist_singleton, dist_zero_right]
        exact (hupp x).trans (by simp [hnonzero x])
      rw [hS_zero, heS_zero, mul_zero]

/-- Lower-bound transference under a unit continuous linear endomorphism `T : E →L[𝕜] E` via
`Ring.inverse T`. -/
public theorem le_mul_kolmogorovWidth_image_of_isUnit {T : E →L[𝕜] E} (hT : IsUnit T)
    {S : Set E} (hS : Bornology.IsBounded S) (n : ℕ) :
    kolmogorovWidth 𝕜 S n ≤ ‖Ring.inverse T‖ * kolmogorovWidth 𝕜 (T '' S) n := by
  have himg : cleOfIsUnit hT '' S = T '' S :=
    Set.image_congr fun x _ ↦ cleOfIsUnit_apply hT x
  have h := le_mul_kolmogorovWidth_image_cle (cleOfIsUnit hT) hS n
  rwa [himg, coe_cleOfIsUnit_symm] at h

/-- Inverse-norm lower bound under a unit continuous linear endomorphism `T : E →L[𝕜] E` whose
ring inverse has nonzero operator norm. -/
public theorem inv_norm_mul_kolmogorovWidth_le_image_of_isUnit {T : E →L[𝕜] E} (hT : IsUnit T)
    (hne : ‖Ring.inverse T‖ ≠ 0) {S : Set E} (hS : Bornology.IsBounded S) (n : ℕ) :
    ‖Ring.inverse T‖⁻¹ * kolmogorovWidth 𝕜 S n ≤ kolmogorovWidth 𝕜 (T '' S) n := by
  have hpos : 0 < ‖Ring.inverse T‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  exact (inv_mul_le_iff₀ hpos).mpr (le_mul_kolmogorovWidth_image_of_isUnit hT hS n)

/-- Two-sided norm-equivalence bounds on `Metric.kolmogorovWidth 𝕜 (T '' S) n` under a unit
continuous linear endomorphism `T : E →L[𝕜] E` satisfying `c * ‖z‖ ≤ ‖T z‖ ≤ C * ‖z‖` with
`0 < c`. -/
public theorem kolmogorovWidth_image_of_isUnit_bounds {T : E →L[𝕜] E} (hT : IsUnit T) {c C : ℝ}
    (hc : 0 < c) (hlow : ∀ z : E, c * ‖z‖ ≤ ‖T z‖) (hupp : ∀ z : E, ‖T z‖ ≤ C * ‖z‖)
    {S : Set E} (hS : Bornology.IsBounded S) (n : ℕ) :
    c * kolmogorovWidth 𝕜 S n ≤ kolmogorovWidth 𝕜 (T '' S) n ∧
      kolmogorovWidth 𝕜 (T '' S) n ≤ C * kolmogorovWidth 𝕜 S n := by
  have himg : cleOfIsUnit hT '' S = T '' S :=
    Set.image_congr fun x _ ↦ cleOfIsUnit_apply hT x
  simpa only [himg] using kolmogorovWidth_image_cle_bounds (cleOfIsUnit hT) hc hlow hupp hS n

end BoundedIsomorphismTransfer

/-! ### Exact-Dimension Kolmogorov Width -/

section ExactDimKolmogorovWidth

/-- The exact-dimension Kolmogorov $n$-width of a subset `S : Set E` over a scalar semiring `𝕜`:
the infimum of `Metric.worstApproxError S V` over all `𝕜`-submodules `V ≤ E` of exact rank `n`
for which the distances `Metric.infDist x V` (`x ∈ S`) are bounded above. -/
@[expose] public noncomputable def kolmogorovWidthExactDim (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ V : Submodule 𝕜 E, Module.rank 𝕜 V = n ∧
    BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) ∧ worstApproxError S V = r }

/-- Definitional formula for `Metric.kolmogorovWidthExactDim`. -/
public theorem kolmogorovWidthExactDim_def (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    kolmogorovWidthExactDim 𝕜 S n =
      sInf { r : ℝ | ∃ V : Submodule 𝕜 E, Module.rank 𝕜 V = n ∧
        BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) ∧ worstApproxError S V = r } :=
  rfl

private lemma bddBelow_kolmogorovWidthExactDimSet (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    BddBelow { r : ℝ | ∃ V : Submodule 𝕜 E, Module.rank 𝕜 V = n ∧
      BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) ∧ worstApproxError S V = r } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨V, -, -, rfl⟩
  exact worstApproxError_nonneg S V

/-- The exact-dimension Kolmogorov $n$-width is always nonnegative. -/
public theorem kolmogorovWidthExactDim_nonneg (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    0 ≤ kolmogorovWidthExactDim 𝕜 S n :=
  Real.sInf_nonneg <| by
    rintro _ ⟨V, -, -, rfl⟩
    exact worstApproxError_nonneg S V

/-- Every admissible subspace `V` of exact rank `n` with bounded distance image gives an upper
bound on `Metric.kolmogorovWidthExactDim 𝕜 S n`. -/
public theorem kolmogorovWidthExactDim_le_worstApproxError {𝕜 E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} {n : ℕ} {V : Submodule 𝕜 E}
    (hV : Module.rank 𝕜 V = n) (hbdd : BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S)) :
    kolmogorovWidthExactDim 𝕜 S n ≤ worstApproxError S V :=
  csInf_le (bddBelow_kolmogorovWidthExactDimSet 𝕜 S n) ⟨V, hV, hbdd, rfl⟩

section DivisionRingExactDim

private lemma exists_sup_rank_eq {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {V₀ : Submodule 𝕜 E} {n : ℕ} (hV₀ : Module.rank 𝕜 V₀ ≤ n)
    (hn : (n : Cardinal) ≤ Module.rank 𝕜 E) :
    ∃ V : Submodule 𝕜 E, V₀ ≤ V ∧ Module.rank 𝕜 V = n := by
  classical
  have : FiniteDimensional 𝕜 V₀ :=
    Module.rank_lt_aleph0_iff.mp (hV₀.trans_lt Cardinal.natCast_lt_aleph0)
  set k : ℕ := Module.finrank 𝕜 V₀
  have hk_rank : Module.rank 𝕜 V₀ = k := (Module.finrank_eq_rank 𝕜 V₀).symm
  have hk_le : k ≤ n := by
    rw [← Nat.cast_le (α := Cardinal), ← hk_rank]
    exact hV₀
  obtain ⟨W, hVW⟩ := V₀.exists_isCompl
  have hrank_sum : Module.rank 𝕜 V₀ + Module.rank 𝕜 W = Module.rank 𝕜 E := by
    rw [← Submodule.rank_sup_add_rank_inf_eq V₀ W, hVW.sup_eq_top, hVW.inf_eq_bot, rank_top,
      rank_bot, add_zero]
  have hW_ge : ((n - k : ℕ) : Cardinal) ≤ Module.rank 𝕜 W := by
    rw [← Cardinal.add_nat_le_add_nat_iff k, ← Nat.cast_add, Nat.sub_add_cancel hk_le,
      ← hk_rank, add_comm]
    exact hrank_sum ▸ hn
  obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_rank hW_ge
  let U : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range fun i ↦ (u i : E))
  have hUW : U ≤ W := Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (u i).2)
  have hu_coe : LinearIndependent 𝕜 (fun i ↦ (u i : E)) := hu.map' W.subtype W.ker_subtype
  have hU_fin : FiniteDimensional 𝕜 U :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  have hU_rank : Module.rank 𝕜 U = (n - k : ℕ) := by
    rw [← Module.finrank_eq_rank, finrank_span_eq_card hu_coe, Fintype.card_fin]
  have hdisj : V₀ ⊓ U = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_left V₀ hUW).trans hVW.inf_eq_bot.le)
  refine ⟨V₀ ⊔ U, le_sup_left, ?_⟩
  have hsup := Submodule.rank_sup_add_rank_inf_eq V₀ U
  rw [hdisj, rank_bot, add_zero] at hsup
  rw [hsup, hk_rank, hU_rank, ← Nat.cast_add, Nat.add_sub_cancel' hk_le]

private lemma nonempty_kolmogorovWidthExactDimSet_of_isBounded (𝕜 : Type*) {E : Type*}
    [DivisionRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E}
    (hS : Bornology.IsBounded S) {n : ℕ} (hn : (n : Cardinal) ≤ Module.rank 𝕜 E) :
    { r : ℝ | ∃ V : Submodule 𝕜 E, Module.rank 𝕜 V = n ∧
      BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) ∧
        worstApproxError S V = r }.Nonempty := by
  obtain ⟨V, -, hV⟩ := exists_sup_rank_eq (V₀ := (⊥ : Submodule 𝕜 E)) (by simp) hn
  exact ⟨worstApproxError S V, V, hV, bddAbove_image_infDist_of_isBounded hS V, rfl⟩

private lemma kolmogorovWidthExactDim_eq_zero_of_rank_lt {𝕜 E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} {n : ℕ}
    (hlt : Module.rank 𝕜 E < n) :
    kolmogorovWidthExactDim 𝕜 S n = 0 := by
  rw [kolmogorovWidthExactDim_def]
  have hempty : { r : ℝ | ∃ V : Submodule 𝕜 E, Module.rank 𝕜 V = n ∧
      BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) ∧
        worstApproxError S V = r } = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨V, hV, -, -⟩
    exact hlt.not_ge (hV ▸ Submodule.rank_le V)
  rw [hempty, Real.sInf_empty]

/-- Lower-bound characterization of `Metric.kolmogorovWidthExactDim 𝕜 S n` over a division ring
when `(n : Cardinal) ≤ Module.rank 𝕜 E` and `S` is bounded. -/
theorem le_kolmogorovWidthExactDim_iff {𝕜 E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S)
    {n : ℕ} (hn : (n : Cardinal) ≤ Module.rank 𝕜 E) {r : ℝ} :
    r ≤ kolmogorovWidthExactDim 𝕜 S n ↔
      ∀ V : Submodule 𝕜 E, Module.rank 𝕜 V = n → r ≤ worstApproxError S V := by
  rw [kolmogorovWidthExactDim_def,
    le_csInf_iff (bddBelow_kolmogorovWidthExactDimSet 𝕜 S n)
      (nonempty_kolmogorovWidthExactDimSet_of_isBounded 𝕜 hS hn)]
  constructor
  · intro h V hV
    exact h (worstApproxError S V) ⟨V, hV, bddAbove_image_infDist_of_isBounded hS V, rfl⟩
  · rintro h _ ⟨V, hV, -, rfl⟩
    exact h V hV

/-- Over a division ring, the rank-at-most-`n` Kolmogorov width `Metric.kolmogorovWidth 𝕜 S n` is
always at most the exact-dimension Kolmogorov width `Metric.kolmogorovWidthExactDim 𝕜 S n`. -/
theorem kolmogorovWidth_le_kolmogorovWidthExactDim (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    kolmogorovWidth 𝕜 S n ≤ kolmogorovWidthExactDim 𝕜 S n := by
  by_cases hn : (n : Cardinal) ≤ Module.rank 𝕜 E
  · by_cases hne : { r : ℝ | ∃ V : Submodule 𝕜 E, Module.rank 𝕜 V = n ∧
        BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) ∧
          worstApproxError S V = r }.Nonempty
    · rw [kolmogorovWidth_def, kolmogorovWidthExactDim_def]
      refine csInf_le_csInf ?_ hne ?_
      · refine ⟨0, ?_⟩
        rintro _ ⟨V, -, -, rfl⟩
        exact worstApproxError_nonneg S V
      · rintro r ⟨V, hV, hbdd, rfl⟩
        exact ⟨V, hV.le, hbdd, rfl⟩
    · have hempty : { r : ℝ | ∃ V : Submodule 𝕜 E, Module.rank 𝕜 V ≤ n ∧
          BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) ∧
            worstApproxError S V = r } = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨V₀, hV₀, hbdd₀, rfl⟩
        obtain ⟨V, hsub, hV⟩ := exists_sup_rank_eq hV₀ hn
        have hbdd : BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) := by
          obtain ⟨C, hC⟩ := hbdd₀
          refine ⟨C, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          exact (Metric.infDist_le_infDist_of_subset hsub ⟨0, V₀.zero_mem⟩).trans
            (hC ⟨x, hx, rfl⟩)
        exact hne ⟨worstApproxError S V, V, hV, hbdd, rfl⟩
      rw [kolmogorovWidth_def, hempty, Real.sInf_empty]
      exact kolmogorovWidthExactDim_nonneg 𝕜 S n
  · have hlt : Module.rank 𝕜 E < n := lt_of_not_ge hn
    have : FiniteDimensional 𝕜 E :=
      Module.rank_lt_aleph0_iff.mp (hlt.trans Cardinal.natCast_lt_aleph0)
    have hdim : Module.finrank 𝕜 E ≤ n := by
      rw [← Nat.cast_le (α := Cardinal), Module.finrank_eq_rank]
      exact hlt.le
    rw [kolmogorovWidth_eq_zero_of_finrank_le 𝕜 S hdim]
    exact kolmogorovWidthExactDim_nonneg 𝕜 S n

/-- Over a division ring, for a bounded subset `S` and `(n : Cardinal) ≤ Module.rank 𝕜 E`, the
exact-dimension Kolmogorov $n$-width coincides with `Metric.kolmogorovWidth 𝕜 S n`. -/
theorem kolmogorovWidthExactDim_eq_kolmogorovWidth (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S)
    {n : ℕ} (hn : (n : Cardinal) ≤ Module.rank 𝕜 E) :
    kolmogorovWidthExactDim 𝕜 S n = kolmogorovWidth 𝕜 S n := by
  refine le_antisymm ?_ (kolmogorovWidth_le_kolmogorovWidthExactDim 𝕜 S n)
  refine (le_kolmogorovWidth_iff hS).mpr fun V₀ hV₀ ↦ ?_
  obtain ⟨V, hsub, hV⟩ := exists_sup_rank_eq hV₀ hn
  exact (kolmogorovWidthExactDim_le_worstApproxError hV
      (bddAbove_image_infDist_of_isBounded hS V)).trans
    (worstApproxError_anti_subspace hsub (bddAbove_image_infDist_of_isBounded hS V₀))

end DivisionRingExactDim

section ExactDimCLETransfer

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma rank_le_iff_of_cle (e : E ≃L[𝕜] F) {n : ℕ} :
    (n : Cardinal) ≤ Module.rank 𝕜 E ↔ (n : Cardinal) ≤ Module.rank 𝕜 F := by
  rw [← Cardinal.nat_le_lift_iff (a := Module.rank 𝕜 E),
    ← Cardinal.nat_le_lift_iff (a := Module.rank 𝕜 F), e.toLinearEquiv.lift_rank_eq]

/-- Applying a continuous linear equivalence `e : E ≃L[𝕜] F` to a bounded subset `S` scales its
exact-dimension Kolmogorov $n$-width by at most `‖(e : E →L[𝕜] F)‖`. -/
theorem kolmogorovWidthExactDim_image_cle_le (e : E ≃L[𝕜] F) {S : Set E}
    (hS : Bornology.IsBounded S) (n : ℕ) :
    kolmogorovWidthExactDim 𝕜 (e '' S) n ≤
      ‖(e : E →L[𝕜] F)‖ * kolmogorovWidthExactDim 𝕜 S n := by
  by_cases hn : (n : Cardinal) ≤ Module.rank 𝕜 E
  · have hnF : (n : Cardinal) ≤ Module.rank 𝕜 F := (rank_le_iff_of_cle e).mp hn
    have heS : Bornology.IsBounded (e '' S) :=
      (e : E →L[𝕜] F).lipschitzWith.isBounded_image hS
    rw [kolmogorovWidthExactDim_eq_kolmogorovWidth 𝕜 heS hnF,
      kolmogorovWidthExactDim_eq_kolmogorovWidth 𝕜 hS hn]
    exact kolmogorovWidth_image_cle_le e hS n
  · have hltF : Module.rank 𝕜 F < n := lt_of_not_ge ((rank_le_iff_of_cle e).not.mp hn)
    rw [kolmogorovWidthExactDim_eq_zero_of_rank_lt hltF]
    exact mul_nonneg (norm_nonneg _) (kolmogorovWidthExactDim_nonneg 𝕜 S n)

/-- Lower-bound transference for `Metric.kolmogorovWidthExactDim` under a continuous linear
equivalence `e : E ≃L[𝕜] F` on a bounded subset `S`. -/
theorem le_mul_kolmogorovWidthExactDim_image_cle (e : E ≃L[𝕜] F) {S : Set E}
    (hS : Bornology.IsBounded S) (n : ℕ) :
    kolmogorovWidthExactDim 𝕜 S n ≤
      ‖(e.symm : F →L[𝕜] E)‖ * kolmogorovWidthExactDim 𝕜 (e '' S) n := by
  have heS : Bornology.IsBounded (e '' S) :=
    (e : E →L[𝕜] F).lipschitzWith.isBounded_image hS
  have h := kolmogorovWidthExactDim_image_cle_le e.symm heS n
  rwa [e.symm_image_image] at h

/-- Two-sided norm-equivalence bounds on `Metric.kolmogorovWidthExactDim 𝕜 (e '' S) n` under a
continuous linear equivalence `e : E ≃L[𝕜] F` satisfying `c * ‖z‖ ≤ ‖e z‖ ≤ C * ‖z‖` with
`0 < c`. -/
theorem kolmogorovWidthExactDim_image_cle_bounds (e : E ≃L[𝕜] F) {c C : ℝ} (hc : 0 < c)
    (hlow : ∀ z : E, c * ‖z‖ ≤ ‖e z‖) (hupp : ∀ z : E, ‖e z‖ ≤ C * ‖z‖)
    {S : Set E} (hS : Bornology.IsBounded S) (n : ℕ) :
    c * kolmogorovWidthExactDim 𝕜 S n ≤ kolmogorovWidthExactDim 𝕜 (e '' S) n ∧
      kolmogorovWidthExactDim 𝕜 (e '' S) n ≤ C * kolmogorovWidthExactDim 𝕜 S n := by
  by_cases hn : (n : Cardinal) ≤ Module.rank 𝕜 E
  · have hnF : (n : Cardinal) ≤ Module.rank 𝕜 F := (rank_le_iff_of_cle e).mp hn
    have heS : Bornology.IsBounded (e '' S) :=
      (e : E →L[𝕜] F).lipschitzWith.isBounded_image hS
    rw [kolmogorovWidthExactDim_eq_kolmogorovWidth 𝕜 heS hnF,
      kolmogorovWidthExactDim_eq_kolmogorovWidth 𝕜 hS hn]
    exact kolmogorovWidth_image_cle_bounds e hc hlow hupp hS n
  · have hltE : Module.rank 𝕜 E < n := lt_of_not_ge hn
    have hltF : Module.rank 𝕜 F < n := lt_of_not_ge ((rank_le_iff_of_cle e).not.mp hn)
    rw [kolmogorovWidthExactDim_eq_zero_of_rank_lt hltE,
      kolmogorovWidthExactDim_eq_zero_of_rank_lt hltF, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩

end ExactDimCLETransfer

end ExactDimKolmogorovWidth

/-! ### Finite Orthogonal and Orthonormal Lower Bounds -/

section OrthogonalLowerBound

/-- **Orthogonal-system width lower bound**: in any inner product space `E` over `ℝ` or `ℂ`, an
orthogonal family `v : Fin M → E` (`M > 0`) with `∀ i, r ≤ ‖v i‖` (`0 ≤ r`) satisfies
`√(max 0 (1 - n / M)) * r ≤ kolmogorovWidth 𝕜 (Set.range v) n`. -/
theorem le_kolmogorovWidth_of_orthogonal {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {M : ℕ} (hM : 0 < M)
    {v : Fin M → E} (hv : ∀ i j, i ≠ j → ⟪v i, v j⟫_𝕜 = 0)
    {r : ℝ} (hr : 0 ≤ r) (hnorm : ∀ i, r ≤ ‖v i‖) (n : ℕ) :
    Real.sqrt (max 0 (1 - (n : ℝ) / M)) * r ≤ kolmogorovWidth 𝕜 (Set.range v) n := by
  classical
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rcases le_or_gt M n with hMn | hnM
  · have hle : 1 - (n : ℝ) / M ≤ 0 :=
      sub_nonpos.mpr ((one_le_div hMpos).mpr (by exact_mod_cast hMn))
    rw [max_eq_left hle, Real.sqrt_zero, zero_mul]
    exact kolmogorovWidth_nonneg 𝕜 (Set.range v) n
  rcases hr.eq_or_lt with rfl | hrpos
  · rw [mul_zero]
    exact kolmogorovWidth_nonneg 𝕜 (Set.range v) n
  have hS_bdd : Bornology.IsBounded (Set.range v) := (Set.finite_range v).isBounded
  have hnonneg : 0 ≤ 1 - (n : ℝ) / M :=
    sub_nonneg.mpr ((div_le_one hMpos).mpr (by exact_mod_cast hnM.le))
  rw [max_eq_right hnonneg]
  refine (le_kolmogorovWidth_iff hS_bdd).mpr fun V hV ↦ ?_
  have hbdd : BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' Set.range v) :=
    bddAbove_image_infDist_of_isBounded hS_bdd V
  set ε : ℝ := worstApproxError (Set.range v) V
  have hε : 0 ≤ ε := worstApproxError_nonneg (Set.range v) V
  have hfin : FiniteDimensional 𝕜 V :=
    Module.rank_lt_aleph0_iff.mp (hV.trans_lt Cardinal.natCast_lt_aleph0)
  have hcomp : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  have hproj : V.HasOrthogonalProjection := inferInstance
  set k : ℕ := Module.finrank 𝕜 V
  have hk_le : k ≤ n := by
    rw [← Nat.cast_le (α := Cardinal), Module.finrank_eq_rank]
    exact hV
  let b : OrthonormalBasis (Fin k) 𝕜 V := stdOrthonormalBasis 𝕜 V
  let w : Fin M → E := fun i ↦ ((‖v i‖⁻¹ : ℝ) : 𝕜) • v i
  have hw_orth : Orthonormal 𝕜 w := by
    rw [orthonormal_iff_ite]
    intro i j
    split_ifs with hij
    · subst hij
      have hvi : 0 < ‖v i‖ := hrpos.trans_le (hnorm i)
      rw [inner_self_eq_norm_sq_to_K, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr hvi), inv_mul_cancel₀ hvi.ne', RCLike.ofReal_one, one_pow]
    · rw [inner_smul_left, inner_smul_right, hv i j hij, mul_zero, mul_zero]
  have hres_le : ∀ i : Fin M, ‖Vᗮ.starProjection (w i)‖ ≤ r⁻¹ * ε := by
    intro i
    have hvi : 0 < ‖v i‖ := hrpos.trans_le (hnorm i)
    have hmap : Vᗮ.starProjection (w i) = ((‖v i‖⁻¹ : ℝ) : 𝕜) • Vᗮ.starProjection (v i) :=
      map_smul _ _ _
    rw [hmap, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hvi),
      ← infDist_eq_norm_orthogonal_starProjection V (v i)]
    exact mul_le_mul (inv_anti₀ hrpos (hnorm i))
      (infDist_le_worstApproxError hbdd ⟨i, rfl⟩) Metric.infDist_nonneg (inv_nonneg.mpr hrpos.le)
  have hb_orth : Orthonormal 𝕜 (fun j : Fin k ↦ (b j : E)) := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    simpa only [Submodule.coe_inner] using (orthonormal_iff_ite.mp b.orthonormal) j₁ j₂
  have hproj_norm : ∀ i : Fin M,
      ‖V.starProjection (w i)‖ ^ 2 = ∑ j : Fin k, ‖⟪(b j : E), w i⟫_𝕜‖ ^ 2 := by
    intro i
    have hsum : V.starProjection (w i) = ∑ j : Fin k, ⟪(b j : E), w i⟫_𝕜 • (b j : E) := by
      have hstar := DFunLike.congr_fun (b.starProjection_eq_sum_rankOne) (w i)
      simpa only [sum_apply, InnerProductSpace.rankOne_apply] using hstar
    rw [hsum, @norm_sq_eq_re_inner 𝕜, hb_orth.inner_sum _ _ Finset.univ, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hstep : ∀ i : Fin M,
      (1 : ℝ) ≤ (∑ j : Fin k, ‖⟪(b j : E), w i⟫_𝕜‖ ^ 2) + (r⁻¹ * ε) ^ 2 := by
    intro i
    have hpyth := V.norm_sq_eq_add_norm_sq_starProjection (w i)
    rw [hw_orth.1 i, one_pow, hproj_norm i] at hpyth
    have hsq : ‖Vᗮ.starProjection (w i)‖ ^ 2 ≤ (r⁻¹ * ε) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hres_le i) 2
    linarith
  have hsumM : (M : ℝ) ≤ (n : ℝ) + (M : ℝ) * (r⁻¹ * ε) ^ 2 := by
    calc
      (M : ℝ) = ∑ _i : Fin M, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin M, ((∑ j : Fin k, ‖⟪(b j : E), w i⟫_𝕜‖ ^ 2) + (r⁻¹ * ε) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hstep i
      _ = (∑ j : Fin k, ∑ i : Fin M, ‖⟪w i, (b j : E)⟫_𝕜‖ ^ 2) + (M : ℝ) * (r⁻¹ * ε) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_inner_symm]
      _ ≤ (∑ _j : Fin k, (1 : ℝ)) + (M : ℝ) * (r⁻¹ * ε) ^ 2 := by
        refine add_le_add ?_ le_rfl
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hbess := hw_orth.sum_inner_products_le (s := Finset.univ) (b j : E)
        have hbnorm : ‖(b j : E)‖ = 1 := hb_orth.1 j
        rwa [hbnorm, one_pow] at hbess
      _ = (k : ℝ) + (M : ℝ) * (r⁻¹ * ε) ^ 2 := by simp
      _ ≤ (n : ℝ) + (M : ℝ) * (r⁻¹ * ε) ^ 2 := by
        gcongr
  have hdiv : 1 - (n : ℝ) / M ≤ (r⁻¹ * ε) ^ 2 := by
    have hsub : (M : ℝ) - n ≤ M * (r⁻¹ * ε) ^ 2 := by linarith
    have h1 := (div_le_div_iff_of_pos_right hMpos).mpr hsub
    rwa [sub_div, div_self hMpos.ne', mul_div_cancel_left₀ _ hMpos.ne'] at h1
  have hmul_sq : (1 - (n : ℝ) / M) * r ^ 2 ≤ ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hdiv (sq_nonneg r)
    have h2 : (r⁻¹ * ε) ^ 2 * r ^ 2 = ε ^ 2 := by
      field_simp [hrpos.ne']
    exact h1.trans_eq h2
  calc
    Real.sqrt (1 - (n : ℝ) / M) * r
        = Real.sqrt (1 - (n : ℝ) / M) * Real.sqrt (r ^ 2) := by
          rw [Real.sqrt_sq hrpos.le]
    _ = Real.sqrt ((1 - (n : ℝ) / M) * r ^ 2) := (Real.sqrt_mul hnonneg _).symm
    _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hmul_sq
    _ = ε := Real.sqrt_sq hε

/-- Specialization of `Metric.le_kolmogorovWidth_of_orthogonal` to an orthonormal family
`v : Fin M → E` (`r = 1`). -/
theorem sqrt_one_sub_div_le_kolmogorovWidth_orthonormal {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {M : ℕ} (hM : 0 < M)
    {v : Fin M → E} (hv : Orthonormal 𝕜 v) (n : ℕ) :
    Real.sqrt (max 0 (1 - (n : ℝ) / M)) ≤ kolmogorovWidth 𝕜 (Set.range v) n := by
  simpa only [mul_one] using le_kolmogorovWidth_of_orthogonal hM
    (fun _ _ hij ↦ hv.inner_eq_zero hij) zero_le_one (fun i ↦ (hv.1 i).ge) n

end OrthogonalLowerBound

/-! ### Weighted Diagonal `ℓ²` Ellipsoids -/

section WeightedDiagonalEllipsoid

/-- Inverse-weight diagonal operator on `ℓ²(ℕ, ℝ)` multiplying the `k`-th coordinate by `(w k)⁻¹`
for a monotone positive weight sequence `w : ℕ → ℝ`. -/
noncomputable def invWeightDiagCLM (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k) (hw_mono : Monotone w) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2)
    (lp.ofAntitone ℝ (c := fun k ↦ ⟨(w k)⁻¹, inv_nonneg.mpr (hw_pos k).le⟩)
      fun i j hij ↦ by exact_mod_cast inv_anti₀ (hw_pos i) (hw_mono hij))

/-- Definitional expression for `Metric.invWeightDiagCLM` via `lp.diagonalCLM`. -/
theorem invWeightDiagCLM_def (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k) (hw_mono : Monotone w) :
    invWeightDiagCLM w hw_pos hw_mono =
      lp.diagonalCLM (p := 2)
        (lp.ofAntitone ℝ (c := fun k ↦ ⟨(w k)⁻¹, inv_nonneg.mpr (hw_pos k).le⟩)
          fun i j hij ↦ by exact_mod_cast inv_anti₀ (hw_pos i) (hw_mono hij)) :=
  rfl

@[simp, grind =]
theorem invWeightDiagCLM_apply (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k) (hw_mono : Monotone w)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    invWeightDiagCLM w hw_pos hw_mono x k = (w k)⁻¹ * x k := by
  let hc : Antitone (fun k ↦ (⟨(w k)⁻¹, inv_nonneg.mpr (hw_pos k).le⟩ : ℝ≥0)) :=
    fun i j hij ↦ by exact_mod_cast inv_anti₀ (hw_pos i) (hw_mono hij)
  change lp.diagonalCLM (p := 2) (lp.ofAntitone ℝ hc) x k = (w k)⁻¹ * x k
  rw [lp.diagonalCLM_apply]
  congr 1
  exact lp.ofAntitone_apply ℝ hc k

/-- Operator norm of `Metric.invWeightDiagCLM w hw_pos hw_mono` on `ℓ²(ℕ, ℝ)`. -/
theorem norm_invWeightDiagCLM (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k) (hw_mono : Monotone w) :
    ‖invWeightDiagCLM w hw_pos hw_mono‖ = (w 0)⁻¹ := by
  let hc : Antitone (fun k ↦ (⟨(w k)⁻¹, inv_nonneg.mpr (hw_pos k).le⟩ : ℝ≥0)) :=
    fun i j hij ↦ by exact_mod_cast inv_anti₀ (hw_pos i) (hw_mono hij)
  let d : ℓ^∞(ℕ, ℝ) := lp.ofAntitone ℝ hc
  change ‖lp.diagonalCLM (p := 2) d‖ = (w 0)⁻¹
  rw [lp.norm_diagonalCLM]
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_le (inv_nonneg.mpr (hw_pos 0).le) fun k ↦ ?_
    have hk : ‖d k‖ = (w k)⁻¹ := lp.norm_ofAntitone_apply ℝ hc k
    rw [hk]
    exact inv_anti₀ (hw_pos 0) (hw_mono (Nat.zero_le k))
  · have h0 := lp.norm_apply_le_norm (p := ∞) ENNReal.top_ne_zero d 0
    have hd0 : ‖d 0‖ = (w 0)⁻¹ := lp.norm_ofAntitone_apply ℝ hc 0
    rwa [hd0] at h0

/-- Exact Kolmogorov $n$-width of the image of the closed unit ball in `ℓ²(ℕ, ℝ)` under
`Metric.invWeightDiagCLM w hw_pos hw_mono` equals `(w n)⁻¹`. -/
theorem kolmogorovWidth_invWeightDiagCLM_image_closedBall (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_mono : Monotone w) (n : ℕ) :
    kolmogorovWidth ℝ (invWeightDiagCLM w hw_pos hw_mono '' Metric.closedBall 0 1) n =
      (w n)⁻¹ := by
  let hc : Antitone (fun k ↦ (⟨(w k)⁻¹, inv_nonneg.mpr (hw_pos k).le⟩ : ℝ≥0)) :=
    fun i j hij ↦ by exact_mod_cast inv_anti₀ (hw_pos i) (hw_mono hij)
  let d : ℓ^∞(ℕ, ℝ) := lp.ofAntitone ℝ hc
  have hanti : Antitone fun k ↦ ‖d k‖ := by
    intro i j hij
    have hi : ‖d i‖ = (w i)⁻¹ := lp.norm_ofAntitone_apply ℝ hc i
    have hj : ‖d j‖ = (w j)⁻¹ := lp.norm_ofAntitone_apply ℝ hc j
    exact (hj.trans_le (inv_anti₀ (hw_pos i) (hw_mono hij))).trans_eq hi.symm
  rw [kolmogorovWidth_image_closedBall_eq_kolmogorovNumber,
    ContinuousLinearMap.kolmogorovNumber_eq_singularValue,
    invWeightDiagCLM_def]
  change ((lp.diagonalCLM (p := 2) d).singularValue n : ℝ) = (w n)⁻¹
  rw [lp.singularValue_diagonalCLM d hanti n, coe_nnNorm]
  exact lp.norm_ofAntitone_apply ℝ hc n

end WeightedDiagonalEllipsoid

end Metric

/-! ### Fractional Hilbert-Scale Ellipsoid Widths -/

namespace HilbertBasis

section HilbertScaleEllipsoid

/-- Upper bound on the Kolmogorov $n$-width of a fractional Hilbert-scale ball of order `s / 2` and
radius `R` in `H`, transferred from `Metric.invWeightDiagCLM` on `ℓ²(ℕ, ℝ)`. -/
theorem kolmogorovWidth_hilbertScaleUnitBall_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ}
    (heig : ∀ k, 0 < eigval k) (hmono : Monotone eigval)
    {s R : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R) (n : ℕ) :
    Metric.kolmogorovWidth ℝ
      {v : H | b.MemHilbertScale eigval (s / 2) v ∧
        b.hilbertScaleNorm eigval (s / 2) v ≤ R} n ≤
      R * (eigval n) ^ (-(s / 2)) := by
  let E_R : Set H := {v : H | b.MemHilbertScale eigval (s / 2) v ∧
    b.hilbertScaleNorm eigval (s / 2) v ≤ R}
  rcases hR.eq_or_lt with rfl | hRpos
  · have hsub : E_R ⊆ ((⊥ : Submodule ℝ H) : Set H) := by
      intro v hv
      have hsq0 : ∑' k, (eigval k) ^ (2 * (s / 2)) * (b.repr v k) ^ 2 = 0 := by
        have h1 : b.hilbertScaleNorm eigval (s / 2) v = 0 :=
          le_antisymm hv.2 (b.hilbertScaleNorm_nonneg eigval (s / 2) v)
        have h2 := b.hilbertScaleNorm_sq (fun k ↦ (heig k).le) (s / 2) v
        rw [h1, zero_pow two_ne_zero] at h2
        exact h2.symm
      have hterm0 : ∀ k, (eigval k) ^ (2 * (s / 2)) * (b.repr v k) ^ 2 = 0 := fun k ↦
        le_antisymm
          (hsq0 ▸ hv.1.le_tsum k fun j _ ↦
            mul_nonneg (Real.rpow_nonneg (heig j).le _) (sq_nonneg _))
          (mul_nonneg (Real.rpow_nonneg (heig k).le _) (sq_nonneg _))
      have hv0 : v = 0 := by
        apply b.repr.injective
        ext k
        simp only [map_zero, lp.coeFn_zero, Pi.zero_apply]
        have hpos : (eigval k) ^ (2 * (s / 2)) ≠ 0 := (Real.rpow_pos_of_pos (heig k) _).ne'
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm0 k)).resolve_left hpos)
      simp [hv0]
    rw [Metric.kolmogorovWidth_eq_zero_of_subset_subspace (V := (⊥ : Submodule ℝ H)) (by simp) hsub,
      zero_mul]
  · let w : ℕ → ℝ := fun k ↦ (eigval k) ^ (s / 2)
    have hw_pos : ∀ k, 0 < w k := fun k ↦ Real.rpow_pos_of_pos (heig k) (s / 2)
    have hw_mono : Monotone w := fun i j hij ↦
      Real.rpow_le_rpow (heig i).le (hmono hij) (by positivity)
    let D := Metric.invWeightDiagCLM w hw_pos hw_mono
    let S₁ : Set (lp (fun _ : ℕ ↦ ℝ) 2) := D '' Metric.closedBall 0 R
    let L : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] H := b.repr.symm.toLinearIsometry.toContinuousLinearMap
    let S₂ : Set H := L '' S₁
    have hS₁_bdd : Bornology.IsBounded S₁ :=
      D.lipschitzWith.isBounded_image Metric.isBounded_closedBall
    have hS₂_bdd : Bornology.IsBounded S₂ :=
      L.lipschitzWith.isBounded_image hS₁_bdd
    have hsub : E_R ⊆ S₂ := by
      intro v hv
      have hmem : Memℓp (fun k ↦ w k * b.repr v k) 2 := by
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
        have hv_mem := (b.memHilbertScale_def eigval (s / 2) v).mp hv.1
        refine hv_mem.congr fun k ↦ ?_
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow, w]
        rw [← Real.rpow_two ((eigval k) ^ (s / 2)), ← Real.rpow_mul (heig k).le,
          mul_comm (s / 2) (2 : ℝ)]
      let y : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun k ↦ w k * b.repr v k, hmem⟩
      have hy_ball : y ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hnorm_sq : ‖y‖ ^ 2 = (b.hilbertScaleNorm eigval (s / 2) v) ^ 2 := by
          have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) y
          have hterm : (fun k ↦ ‖y k‖ ^ (2 : ENNReal).toReal) =
              fun k ↦ (eigval k) ^ (2 * (s / 2)) * (b.repr v k) ^ 2 := by
            ext k
            simp only [y, w, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
              mul_pow]
            rw [← Real.rpow_two ((eigval k) ^ (s / 2)), ← Real.rpow_mul (heig k).le,
              mul_comm (s / 2) (2 : ℝ)]
          rw [hterm] at hlp
          rw [b.hilbertScaleNorm_sq (fun k ↦ (heig k).le) (s / 2) v]
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hlp
        have hnorm_eq : ‖y‖ = b.hilbertScaleNorm eigval (s / 2) v := by
          nlinarith [norm_nonneg y, b.hilbertScaleNorm_nonneg eigval (s / 2) v]
        exact hnorm_eq.symm ▸ hv.2
      have hLy : L (D y) = v := by
        apply b.repr.injective
        ext k
        change b.repr (b.repr.symm (D y)) k = b.repr v k
        rw [LinearIsometryEquiv.apply_symm_apply, Metric.invWeightDiagCLM_apply]
        change (w k)⁻¹ * (w k * b.repr v k) = b.repr v k
        rw [← mul_assoc, inv_mul_cancel₀ (hw_pos k).ne', one_mul]
      exact ⟨D y, ⟨y, hy_ball, rfl⟩, hLy⟩
    have hball : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) R =
        R • Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
      ext x
      simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
      constructor
      · intro hx
        refine ⟨R⁻¹ • x, ?_, smul_inv_smul₀ hRpos.ne' x⟩
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hRpos]
        exact (inv_mul_le_iff₀ hRpos).mpr (by simpa using hx)
      · rintro ⟨y, hy, rfl⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRpos]
        exact (mul_le_mul_of_nonneg_left hy hRpos.le).trans_eq (mul_one R)
    have hS₁_smul : S₁ = R • (D '' Metric.closedBall 0 1) := by
      dsimp only [S₁]
      rw [hball]
      ext z
      simp only [Set.mem_image, Set.mem_smul_set]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨D x, ⟨x, hx, rfl⟩, (map_smul D R x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨R • x, ⟨x, hx, rfl⟩, map_smul D R x⟩
    have hS₁_width : Metric.kolmogorovWidth ℝ S₁ n = R * (eigval n) ^ (-(s / 2)) := by
      rw [hS₁_smul, Metric.kolmogorovWidth_smul R
        (D.lipschitzWith.isBounded_image Metric.isBounded_closedBall) n,
        Real.norm_of_nonneg hRpos.le,
        Metric.kolmogorovWidth_invWeightDiagCLM_image_closedBall w hw_pos hw_mono n,
        ← Real.rpow_neg (heig n).le]
    have hL_norm : ‖L‖ ≤ 1 := b.repr.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    calc
      Metric.kolmogorovWidth ℝ E_R n
          ≤ Metric.kolmogorovWidth ℝ S₂ n := Metric.kolmogorovWidth_mono_set ℝ hsub hS₂_bdd n
      _ ≤ ‖L‖ * Metric.kolmogorovWidth ℝ S₁ n := Metric.kolmogorovWidth_image_clm_le L hS₁_bdd n
      _ ≤ 1 * Metric.kolmogorovWidth ℝ S₁ n :=
        mul_le_mul_of_nonneg_right hL_norm (Metric.kolmogorovWidth_nonneg _ _ _)
      _ = R * (eigval n) ^ (-(s / 2)) := by rw [one_mul, hS₁_width]

/-- Polynomial decay upper bound on the Kolmogorov $n$-width of a fractional Hilbert-scale ball of
order `s / 2` and radius `R` when the spectral weights satisfy `C₀ * (k + 1) ^ p ≤ eigval k`. -/
theorem kolmogorovWidth_hilbertScaleUnitBall_poly_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ}
    {C₀ p s R : ℝ} (hC₀ : 0 < C₀) (hp : 0 ≤ p)
    (hpoly : ∀ k : ℕ, C₀ * ((k : ℝ) + 1) ^ p ≤ eigval k)
    (hs : 0 ≤ s) (hR : 0 ≤ R) (n : ℕ) :
    Metric.kolmogorovWidth ℝ
      {v : H | b.MemHilbertScale eigval (s / 2) v ∧
        b.hilbertScaleNorm eigval (s / 2) v ≤ R} n ≤
      R * C₀ ^ (-(s / 2)) * ((n : ℝ) + 1) ^ (-(p * s / 2)) := by
  let w : ℕ → ℝ := fun k ↦ C₀ * ((k : ℝ) + 1) ^ p
  have hw_pos : ∀ k, 0 < w k := fun k ↦ mul_pos hC₀ (Real.rpow_pos_of_pos (by positivity) p)
  have hw_mono : Monotone w := fun i j hij ↦ by
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hp) hC₀.le
    exact_mod_cast Nat.add_le_add_right hij 1
  have hw_low : ∀ k, C₀ ≤ w k := fun k ↦ by
    have hge1 : 1 ≤ ((k : ℝ) + 1) ^ p :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hp
    simpa [w] using mul_le_mul_of_nonneg_left hge1 hC₀.le
  let E_eig : Set H := {v : H | b.MemHilbertScale eigval (s / 2) v ∧
    b.hilbertScaleNorm eigval (s / 2) v ≤ R}
  let E_w : Set H := {v : H | b.MemHilbertScale w (s / 2) v ∧
    b.hilbertScaleNorm w (s / 2) v ≤ R}
  have hsub : E_eig ⊆ E_w := by
    intro v hv
    have hv_mem := (b.memHilbertScale_def eigval (s / 2) v).mp hv.1
    have hle_term : ∀ k, (w k) ^ (2 * (s / 2)) * (b.repr v k) ^ 2 ≤
        (eigval k) ^ (2 * (s / 2)) * (b.repr v k) ^ 2 := fun k ↦
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hw_pos k).le (hpoly k) (by positivity)) (sq_nonneg _)
    have hw_mem : b.MemHilbertScale w (s / 2) v := by
      rw [b.memHilbertScale_def]
      exact Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (Real.rpow_nonneg (hw_pos k).le _) (sq_nonneg _))
        hle_term hv_mem
    refine ⟨hw_mem, ?_⟩
    rw [b.hilbertScaleNorm_def]
    refine (Real.sqrt_le_sqrt (hw_mem.tsum_le_tsum hle_term hv_mem)).trans ?_
    simpa only [← b.hilbertScaleNorm_def] using hv.2
  have hEw_bdd : Bornology.IsBounded E_w := by
    refine (Metric.isBounded_closedBall (x := (0 : H))
      (r := C₀ ^ (-(s / 2)) * R)).subset fun v hv ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (b.norm_le_mul_hilbertScaleNorm hC₀ hw_low (by positivity) hv.1).trans
      (mul_le_mul_of_nonneg_left hv.2 (Real.rpow_nonneg hC₀.le _))
  have hmono_w := Metric.kolmogorovWidth_mono_set ℝ hsub hEw_bdd n
  have hmain := b.kolmogorovWidth_hilbertScaleUnitBall_le hw_pos hw_mono hs hR n
  have hrpow : (w n) ^ (-(s / 2)) = C₀ ^ (-(s / 2)) * ((n : ℝ) + 1) ^ (-(p * s / 2)) := by
    dsimp only [w]
    rw [Real.mul_rpow hC₀.le (by positivity), ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  exact (hmono_w.trans hmain).trans_eq (by rw [hrpow, mul_assoc])

end HilbertScaleEllipsoid

end HilbertBasis

/-! ### Nontrivial Witnesses -/

namespace Metric

section Witnesses

/-- Concrete exact-width witness on `ℓ²(ℕ, ℝ)` with weights `w k = k + 1`: the Kolmogorov
$n$-width of the image of the closed unit ball under `invWeightDiagCLM` equals `(n + 1)⁻¹`. -/
theorem kolmogorovWidth_invWeightDiagCLM_succ_closedBall (n : ℕ) :
    kolmogorovWidth ℝ
        (invWeightDiagCLM (fun k : ℕ ↦ (k : ℝ) + 1) (fun _ ↦ by positivity)
          (fun _ _ h ↦ by dsimp; gcongr) '' Metric.closedBall 0 1) n =
      ((n : ℝ) + 1)⁻¹ :=
  kolmogorovWidth_invWeightDiagCLM_image_closedBall _ _ _ n

/-- Concrete orthonormal lower-bound witness on `EuclideanSpace ℝ (Fin 4)`: the Kolmogorov
$2$-width of the standard basis satisfies `√(1 - 2 / 4) ≤ kolmogorovWidth`. -/
theorem sqrt_one_sub_div_le_kolmogorovWidth_euclideanFour_basisFun :
    Real.sqrt (1 - 2 / 4) ≤
      kolmogorovWidth ℝ (Set.range (EuclideanSpace.basisFun (Fin 4) ℝ)) 2 := by
  have h := sqrt_one_sub_div_le_kolmogorovWidth_orthonormal (by decide : 0 < 4)
    (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal 2
  have heq : Real.sqrt (max 0 (1 - ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ))) = Real.sqrt (1 - 2 / 4) := by
    norm_num
  exact heq ▸ h

end Witnesses

end Metric
