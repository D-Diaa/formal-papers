module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Operator.Conformal
public import TauCeti.Geometry.Euclidean.Inversion

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Linear Dilatations and Conformal Linear Rigidity

This module formalizes Väisälä's linear algebra of quasiconformal dilatations (J. Väisälä,
*Lectures on $n$-Dimensional Quasiconformal Mappings*, §14). We define the unit-sphere co-norm
`ContinuousLinearMap.minNorm` ($\ell(T)$) with sharp singular-value bounds on `LinearMap.normDet`,
and Väisälä's four linear dilatation invariants `outerDilatation` ($H_O$), `innerDilatation`
($H_I$), `linearDilatation` ($H$), and `maxDilatation` ($K$) on `ContinuousLinearEquiv`, proving
inversion duality, nonzero scalar and linear-isometry similarity invariance, submultiplicativity,
dimensional inequalities for $\dim_{\mathbb{R}} E \ge 2$, planar coincidence in dimension $2$,
five-way `List.TFAE` conformal rigidity and its `IsConformalMap` equivalence, conformality of
`EuclideanGeometry.inversionFDerivEquiv`, and uniaxial and biaxial anisotropic stretch witnesses on
$\mathbb{R}^2$ and $\mathbb{R}^3$.

## Main declarations

- `ContinuousLinearMap.minNorm`, `ContinuousLinearMap.minNorm_pos_iff`,
  `ContinuousLinearMap.minNorm_coe_continuousLinearEquiv`,
  `ContinuousLinearMap.minNorm_coe_continuousLinearEquiv_pos`,
  `ContinuousLinearMap.normDet_le_opNorm_pow`, `ContinuousLinearMap.minNorm_pow_le_normDet`,
  `ContinuousLinearMap.minNorm_pow_mul_opNorm_le_normDet`,
  `ContinuousLinearMap.normDet_le_minNorm_mul_opNorm_pow`.
- `ContinuousLinearEquiv.outerDilatation`, `ContinuousLinearEquiv.innerDilatation`,
  `ContinuousLinearEquiv.linearDilatation`, `ContinuousLinearEquiv.maxDilatation`,
  `ContinuousLinearEquiv.conformal_dilatation_tfae`,
  `ContinuousLinearEquiv.isConformalMap_iff_maxDilatation_eq_one`,
  `EuclideanGeometry.maxDilatation_inversionFDerivEquiv`,
  `ContinuousLinearEquiv.planarStretchEquiv`, `ContinuousLinearEquiv.spatialStretchEquiv`,
  `ContinuousLinearEquiv.spatialBiaxialStretchEquiv`.
-/

public section

open Module

namespace ContinuousLinearMap

section Seminormed
variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module ℝ E]
  [Module ℝ F]

/-- Minimum unit-sphere stretching $\ell(T) = \inf_{\lVert x \rVert = 1} \lVert T x \rVert$. -/
noncomputable def minNorm (T : E →L[ℝ] F) : ℝ := sInf ((fun x : E ↦ ‖T x‖) '' Metric.sphere 0 1)

/-- Definitional equation for `ContinuousLinearMap.minNorm`. -/
theorem minNorm_def (T : E →L[ℝ] F) :
    T.minNorm = sInf ((fun x : E ↦ ‖T x‖) '' Metric.sphere 0 1) := by rfl

/-- On a subsingleton domain, the unit sphere is empty and `minNorm` vanishes. -/
@[simp] theorem minNorm_of_subsingleton [Subsingleton E] (T : E →L[ℝ] F) : T.minNorm = 0 := by
  suffices ((fun x : E ↦ ‖T x‖) '' Metric.sphere 0 1) = ∅ by simp [minNorm_def, this]
  ext y; refine ⟨fun ⟨x, hx, _⟩ ↦ ?_, False.elim⟩; simp [Subsingleton.elim x 0] at hx

/-- The co-norm `ContinuousLinearMap.minNorm` is unconditionally nonnegative. -/
theorem minNorm_nonneg (T : E →L[ℝ] F) : 0 ≤ T.minNorm :=
  T.minNorm_def ▸ Real.sInf_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ norm_nonneg (T x)

/-- `T.minNorm` is bounded above by $\lVert T x \rVert$ for every $x$ on the unit sphere. -/
theorem minNorm_le_norm_of_mem_sphere (T : E →L[ℝ] F) {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    T.minNorm ≤ ‖T x‖ :=
  T.minNorm_def ▸ csInf_le ⟨0, fun _ ⟨y, _, hy⟩ ↦ hy ▸ norm_nonneg (T y)⟩ ⟨x, hx, rfl⟩
end Seminormed

section NormedDomain
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Homogeneous lower bound $\mathrm{minNorm}(T) \cdot \lVert x \rVert \le \lVert T x \rVert$. -/
theorem minNorm_mul_norm_le (T : E →L[ℝ] F) (x : E) : T.minNorm * ‖x‖ ≤ ‖T x‖ := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := T.minNorm_le_norm_of_mem_sphere (x := ‖x‖⁻¹ • x)
    (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'])
  rw [map_smul, norm_smul, norm_inv, norm_norm] at h
  simpa [mul_comm] using (le_inv_mul_iff₀ hpos).mp h

variable [Nontrivial E]

/-- On a nontrivial real normed space, `T.minNorm` does not exceed $\lVert T \rVert$. -/
theorem minNorm_le_opNorm (T : E →L[ℝ] F) : T.minNorm ≤ ‖T‖ := by
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).mpr zero_le_one
  exact (T.minNorm_le_norm_of_mem_sphere hx).trans
    ((T.le_opNorm x).trans_eq (by rw [mem_sphere_zero_iff_norm.mp hx, mul_one]))

/-- Lower bound criterion on `T.minNorm` over the unit sphere. -/
theorem le_minNorm_of_forall_mem_sphere (T : E →L[ℝ] F) {c : ℝ}
    (hc : ∀ x ∈ Metric.sphere (0 : E) 1, c ≤ ‖T x‖) : c ≤ T.minNorm :=
  T.minNorm_def ▸ le_csInf
    (((NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).mpr zero_le_one).image _)
    fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hc x hx

/-- Homogeneous lower bound criterion on `T.minNorm` over all vectors. -/
theorem le_minNorm_of_forall_mul_norm_le (T : E →L[ℝ] F) {c : ℝ} (hc : ∀ x : E, c * ‖x‖ ≤ ‖T x‖) :
    c ≤ T.minNorm :=
  T.le_minNorm_of_forall_mem_sphere fun x hx ↦ by simpa [mem_sphere_zero_iff_norm.mp hx] using hc x

/-- On a nontrivial finite-dimensional real normed space, `T.minNorm` is attained on the sphere. -/
theorem exists_mem_sphere_norm_eq_minNorm [FiniteDimensional ℝ E] (T : E →L[ℝ] F) :
    ∃ x ∈ Metric.sphere (0 : E) 1, ‖T x‖ = T.minNorm :=
  T.minNorm_def ▸ ((isCompact_sphere (0 : E) 1).image T.continuous.norm).isClosed.csInf_mem
    (((NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).mpr zero_le_one).image _)
    ⟨0, fun _ ⟨y, _, hy⟩ ↦ hy ▸ norm_nonneg (T y)⟩
end NormedDomain

section NormedSpaces
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In finite dimension, `0 < T.minNorm` holds if and only if $T$ is injective. -/
@[simp, grind =] theorem minNorm_pos_iff [FiniteDimensional ℝ E] (T : E →L[ℝ] F) :
    0 < T.minNorm ↔ Function.Injective T := by
  refine ⟨fun hpos x y hxy ↦ ?_, fun hinj ↦ ?_⟩
  · by_contra hne
    have hzero : ‖T (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
    linarith [T.minNorm_mul_norm_le (x - y), mul_pos hpos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  · obtain ⟨x, hx, hmin⟩ := T.exists_mem_sphere_norm_eq_minNorm
    rw [← hmin, norm_pos_iff]; intro hTx
    exact one_ne_zero ((mem_sphere_zero_iff_norm.mp hx).symm.trans
      (by simp [hinj (hTx.trans T.map_zero.symm)]))

private lemma opNorm_coe_equiv_pos (e : E ≃L[ℝ] F) : 0 < ‖(e : E →L[ℝ] F)‖ :=
  norm_pos_iff.mpr fun h0 ↦ let ⟨x, hx⟩ := exists_ne (0 : E)
    hx (e.injective (by simpa using congrArg (fun g : E →L[ℝ] F ↦ g x) h0))

/-- For $e : E \simeq_L F$ on nontrivial $E$, $\ell(e) = \lVert e^{-1} \rVert^{-1}$. -/
theorem minNorm_coe_continuousLinearEquiv (e : E ≃L[ℝ] F) :
    (e : E →L[ℝ] F).minNorm = ‖(e.symm : F →L[ℝ] E)‖⁻¹ := by
  have : Nontrivial F := e.symm.toEquiv.nontrivial
  have hpos : 0 < ‖(e.symm : F →L[ℝ] E)‖ := opNorm_coe_equiv_pos e.symm
  have hlow : ‖(e.symm : F →L[ℝ] E)‖⁻¹ ≤ (e : E →L[ℝ] F).minNorm :=
    (e : E →L[ℝ] F).le_minNorm_of_forall_mul_norm_le fun x ↦
      (inv_mul_le_iff₀ hpos).mpr (by simpa using (e.symm : F →L[ℝ] E).le_opNorm (e x))
  have hpos_min : 0 < (e : E →L[ℝ] F).minNorm := lt_of_lt_of_le (inv_pos.mpr hpos) hlow
  refine le_antisymm ((le_inv_comm₀ hpos_min hpos).mpr ?_) hlow
  refine opNorm_le_bound _ (inv_nonneg.mpr hpos_min.le) fun y ↦ ?_
  rw [inv_mul_eq_div, le_div_iff₀' hpos_min]
  simpa using (e : E →L[ℝ] F).minNorm_mul_norm_le (e.symm y)

/-- For $e : E \simeq_L F$ on nontrivial $E$, the co-norm $\ell(e)$ is strictly positive. -/
theorem minNorm_coe_continuousLinearEquiv_pos (e : E ≃L[ℝ] F) : 0 < (e : E →L[ℝ] F).minNorm := by
  have : Nontrivial F := e.symm.toEquiv.nontrivial
  exact minNorm_coe_continuousLinearEquiv e ▸ inv_pos.mpr (opNorm_coe_equiv_pos e.symm)
end NormedSpaces

section NormDetBounds
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma singularValues_zero_rangeRestrict_eq_opNorm (T : E →L[ℝ] F) :
    (T : E →ₗ[ℝ] F).rangeRestrict.singularValues 0 = ‖T‖ := by
  let f := (T : E →ₗ[ℝ] F).rangeRestrict
  rw [← f.norm_toContinuousLinearMap_eq_singularValues_zero]
  exact le_antisymm (opNorm_le_bound _ (norm_nonneg T) fun x ↦ by simpa [f] using T.le_opNorm x)
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      simpa [f] using f.toContinuousLinearMap.le_opNorm x)

private lemma singularValues_pred_finrank_rangeRestrict_eq_minNorm [Nontrivial E] (T : E →L[ℝ] F) :
    (T : E →ₗ[ℝ] F).rangeRestrict.singularValues (finrank ℝ E - 1) = T.minNorm := by
  let f := (T : E →ₗ[ℝ] F).rangeRestrict
  let idx : Fin (finrank ℝ E) := ⟨finrank ℝ E - 1, Nat.sub_lt Module.finrank_pos zero_lt_one⟩
  refine le_antisymm (T.le_minNorm_of_forall_mul_norm_le fun x ↦ ?_) ?_
  · have hset : {i : Fin (finrank ℝ E) | (i : ℕ) ≤ finrank ℝ E - 1} = Set.univ := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
    simpa [f] using f.singularValues_mul_norm_le_norm_apply (x := x) (by simp [hset])
  · have hmem : f.rightSingularBasis idx ∈ Metric.sphere (0 : E) 1 :=
      mem_sphere_zero_iff_norm.mpr (f.rightSingularBasis.norm_eq_one idx)
    exact (T.minNorm_le_norm_of_mem_sphere hmem).trans_eq
      ((Submodule.norm_coe (f (f.rightSingularBasis idx))).symm.trans
        (f.norm_apply_rightSingularBasis idx))

private lemma normDet_eq_prod_singularValues_rangeRestrict (T : E →L[ℝ] F) :
    (T : E →ₗ[ℝ] F).normDet =
      ∏ i ∈ Finset.range (finrank ℝ E), (T : E →ₗ[ℝ] F).rangeRestrict.singularValues i := by
  rw [← LinearMap.normDet_codRestrict fun c ↦ LinearMap.mem_range_self (T : E →ₗ[ℝ] F) c,
    LinearMap.normDet_eq_prod_singularValues]

/-- Geometric Jacobian bound $\mathrm{normDet}(T) \le \lVert T \rVert^{\dim_{\mathbb{R}} E}$. -/
theorem normDet_le_opNorm_pow (T : E →L[ℝ] F) : (T : E →ₗ[ℝ] F).normDet ≤ ‖T‖ ^ finrank ℝ E := by
  let f := (T : E →ₗ[ℝ] F).rangeRestrict
  rw [normDet_eq_prod_singularValues_rangeRestrict T]
  exact (Finset.prod_le_prod₀ (fun i _ ↦ f.singularValues_nonneg i) fun i _ ↦
      singularValues_zero_rangeRestrict_eq_opNorm T ▸ f.singularValues_antitone (Nat.zero_le i))
    |>.trans_eq (by rw [Finset.prod_const, Finset.card_range])

/-- Geometric Jacobian bound $\mathrm{minNorm}(T)^{\dim_{\mathbb{R}} E} \le \mathrm{normDet}(T)$. -/
theorem minNorm_pow_le_normDet [Nontrivial E] (T : E →L[ℝ] F) :
    T.minNorm ^ finrank ℝ E ≤ (T : E →ₗ[ℝ] F).normDet := by
  let f := (T : E →ₗ[ℝ] F).rangeRestrict
  rw [normDet_eq_prod_singularValues_rangeRestrict T]
  simpa only [Finset.prod_const, Finset.card_range] using
    Finset.prod_le_prod₀ (s := Finset.range (finrank ℝ E)) (fun _ _ ↦ T.minNorm_nonneg) fun i hi ↦
      singularValues_pred_finrank_rangeRestrict_eq_minNorm T ▸
        f.singularValues_antitone (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))

/-- Extremal singular-value lower bound on `normDet` for $\dim_{\mathbb{R}} E \ge 2$. -/
theorem minNorm_pow_mul_opNorm_le_normDet (hn : 2 ≤ finrank ℝ E) (T : E →L[ℝ] F) :
    T.minNorm ^ (finrank ℝ E - 1) * ‖T‖ ≤ (T : E →ₗ[ℝ] F).normDet := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le (by norm_num) hn)
  let f := (T : E →ₗ[ℝ] F).rangeRestrict
  rw [normDet_eq_prod_singularValues_rangeRestrict T]
  conv_rhs => rw [show finrank ℝ E = (finrank ℝ E - 1) + 1 by omega, Finset.prod_range_succ']
  rw [singularValues_zero_rangeRestrict_eq_opNorm T]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg T)
  simpa only [Finset.prod_const, Finset.card_range] using
    Finset.prod_le_prod₀ (s := Finset.range (finrank ℝ E - 1))
      (fun _ _ ↦ T.minNorm_nonneg) fun i hi ↦ by
      have hlt : i < finrank ℝ E - 1 := Finset.mem_range.mp hi
      rw [← singularValues_pred_finrank_rangeRestrict_eq_minNorm T]
      exact f.singularValues_antitone (by omega)

/-- Extremal singular-value upper bound on `normDet` for $\dim_{\mathbb{R}} E \ge 2$. -/
theorem normDet_le_minNorm_mul_opNorm_pow (hn : 2 ≤ finrank ℝ E) (T : E →L[ℝ] F) :
    (T : E →ₗ[ℝ] F).normDet ≤ T.minNorm * ‖T‖ ^ (finrank ℝ E - 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le (by norm_num) hn)
  let f := (T : E →ₗ[ℝ] F).rangeRestrict
  rw [normDet_eq_prod_singularValues_rangeRestrict T]
  conv_lhs => rw [show finrank ℝ E = (finrank ℝ E - 1) + 1 by omega, Finset.prod_range_succ]
  rw [singularValues_pred_finrank_rangeRestrict_eq_minNorm T, mul_comm _ T.minNorm]
  refine mul_le_mul_of_nonneg_left ?_ T.minNorm_nonneg
  exact (Finset.prod_le_prod₀ (fun i _ ↦ f.singularValues_nonneg i) fun i _ ↦
      singularValues_zero_rangeRestrict_eq_opNorm T ▸ f.singularValues_antitone (Nat.zero_le i))
    |>.trans_eq (by rw [Finset.prod_const, Finset.card_range])
end NormDetBounds

end ContinuousLinearMap

namespace ContinuousLinearEquiv

section LinearDilatationSeminormed
variable {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup G] [NormedSpace ℝ G]

/-- Väisälä's *linear dilatation* $H(e) = \lVert e \rVert \cdot \lVert e^{-1} \rVert$. -/
noncomputable def linearDilatation (e : E ≃L[ℝ] F) : ℝ :=
  ‖(e : E →L[ℝ] F)‖ * ‖(e.symm : F →L[ℝ] E)‖

/-- Definitional equation for `ContinuousLinearEquiv.linearDilatation`. -/
theorem linearDilatation_def (e : E ≃L[ℝ] F) :
    e.linearDilatation = ‖(e : E →L[ℝ] F)‖ * ‖(e.symm : F →L[ℝ] E)‖ := by rfl

/-- Inversion symmetry $H(e^{-1}) = H(e)$. -/
@[simp, grind =] theorem linearDilatation_symm (e : E ≃L[ℝ] F) :
    e.symm.linearDilatation = e.linearDilatation := by
  rw [linearDilatation_def, linearDilatation_def, e.symm_symm, mul_comm]

/-- Väisälä's linear dilatation `e.linearDilatation` is nonnegative. -/
theorem linearDilatation_nonneg (e : E ≃L[ℝ] F) : 0 ≤ e.linearDilatation :=
  e.linearDilatation_def ▸ mul_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma smulLeft_trans_eq_trans_smulLeft (c : ℝˣ) (e : E ≃L[ℝ] F) :
    (smulLeft c).trans e = e.trans (smulLeft c) := by ext x; simp [Units.smul_def]

private lemma coe_smulLeft_trans (c : ℝˣ) (e : E ≃L[ℝ] F) :
    (((smulLeft c).trans e : E ≃L[ℝ] F) : E →L[ℝ] F) = (c : ℝ) • (e : E →L[ℝ] F) := by
  ext x; simp [Units.smul_def]

private lemma symm_smulLeft_trans (c : ℝˣ) (e : E ≃L[ℝ] F) :
    ((smulLeft c).trans e).symm = (smulLeft c⁻¹).trans e.symm := by
  ext y; change (smulLeft c : E ≃L[ℝ] E).symm (e.symm y) = e.symm (c⁻¹ • y)
  have h1 : (smulLeft c : E ≃L[ℝ] E).symm (e.symm y) = c⁻¹ • e.symm y :=
    (smulLeft c : E ≃L[ℝ] E).injective (by simp [smul_smul])
  rw [h1, Units.smul_def, Units.smul_def, map_smul]

/-- Precomposition by nonzero scalar multiplication leaves `linearDilatation` unchanged. -/
@[simp] theorem linearDilatation_smulLeft_trans (c : ℝˣ) (e : E ≃L[ℝ] F) :
    ((smulLeft c).trans e).linearDilatation = e.linearDilatation := by
  have hc : ‖(c : ℝ)‖ ≠ 0 := norm_ne_zero_iff.mpr c.ne_zero
  rw [linearDilatation_def, linearDilatation_def, symm_smulLeft_trans, coe_smulLeft_trans,
    coe_smulLeft_trans, norm_smul, norm_smul, Units.val_inv_eq_inv_val, norm_inv]
  field_simp [hc]

/-- Postcomposition by nonzero scalar multiplication leaves `linearDilatation` unchanged. -/
@[simp] theorem linearDilatation_trans_smulLeft (e : E ≃L[ℝ] F) (c : ℝˣ) :
    (e.trans (smulLeft c)).linearDilatation = e.linearDilatation := by
  rw [← smulLeft_trans_eq_trans_smulLeft, linearDilatation_smulLeft_trans]

/-- Submultiplicativity $H(e_1.\mathrm{trans}\ e_2) \le H(e_1) \cdot H(e_2)$. -/
theorem linearDilatation_trans_le (e₁ : E ≃L[ℝ] F) (e₂ : F ≃L[ℝ] G) :
    (e₁.trans e₂).linearDilatation ≤ e₁.linearDilatation * e₂.linearDilatation := by
  rw [linearDilatation_def, linearDilatation_def, linearDilatation_def]
  exact (mul_le_mul (ContinuousLinearMap.opNorm_comp_le (e₂ : F →L[ℝ] G) (e₁ : E →L[ℝ] F))
    (ContinuousLinearMap.opNorm_comp_le (e₁.symm : F →L[ℝ] E) (e₂.symm : G →L[ℝ] F))
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
end LinearDilatationSeminormed

section LinearDilatationNormed
variable {E' E F F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- Precomposition by a linear isometry equivalence leaves `linearDilatation` unchanged. -/
@[simp] theorem linearDilatation_toContinuousLinearEquiv_trans (u₁ : E' ≃ₗᵢ[ℝ] E) (e : E ≃L[ℝ] F) :
    (u₁.toContinuousLinearEquiv.trans e).linearDilatation = e.linearDilatation := by
  rw [linearDilatation_def, linearDilatation_def,
    show ((u₁.toContinuousLinearEquiv.trans e : E' ≃L[ℝ] F) : E' →L[ℝ] F) =
      (e : E →L[ℝ] F).comp (u₁ : E' →L[ℝ] E) from rfl,
    show (((u₁.toContinuousLinearEquiv.trans e).symm : F ≃L[ℝ] E') : F →L[ℝ] E') =
      (u₁.symm : E →L[ℝ] E').comp (e.symm : F →L[ℝ] E) from rfl,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp]

/-- Postcomposition by a linear isometry equivalence leaves `linearDilatation` unchanged. -/
@[simp] theorem linearDilatation_trans_toContinuousLinearEquiv (e : E ≃L[ℝ] F) (u₂ : F ≃ₗᵢ[ℝ] F') :
    (e.trans u₂.toContinuousLinearEquiv).linearDilatation = e.linearDilatation := by
  rw [← linearDilatation_symm, show (e.trans u₂.toContinuousLinearEquiv).symm =
    u₂.symm.toContinuousLinearEquiv.trans e.symm from rfl,
    linearDilatation_toContinuousLinearEquiv_trans, linearDilatation_symm]

/-- Pre- and post-composition by linear isometries leaves `linearDilatation` unchanged. -/
theorem linearDilatation_toContinuousLinearEquiv_trans_trans
    (u₁ : E' ≃ₗᵢ[ℝ] E) (e : E ≃L[ℝ] F) (u₂ : F ≃ₗᵢ[ℝ] F') :
    (u₁.toContinuousLinearEquiv.trans (e.trans u₂.toContinuousLinearEquiv)).linearDilatation =
      e.linearDilatation := by simp

private lemma exists_smulLeft_trans_isometry_of_norm_eq {e : E ≃L[ℝ] F} {c : ℝ} (hc : 0 < c)
    (hnorm : ∀ x : E, ‖e x‖ = c * ‖x‖) :
    ∃ (s : ℝˣ) (u : E ≃ₗᵢ[ℝ] F), e = (smulLeft s).trans u.toContinuousLinearEquiv := by
  let u : E ≃ₗᵢ[ℝ] F :=
    { toLinearEquiv := ((smulLeft (Units.mk0 c⁻¹ (inv_ne_zero hc.ne'))).trans e).toLinearEquiv
      norm_map' := fun x ↦ by
        change ‖e (c⁻¹ • x)‖ = ‖x‖
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc, hnorm x,
          inv_mul_cancel_left₀ hc.ne'] }
  refine ⟨Units.mk0 c hc.ne', u, ?_⟩
  ext x; change e x = e (c⁻¹ • c • x); rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

private lemma isConformalMap_coe_iff_exists_pos_norm_eq (e : E ≃L[ℝ] F) :
    IsConformalMap (e : E →L[ℝ] F) ↔ ∃ c : ℝ, 0 < c ∧ ∀ x : E, ‖e x‖ = c * ‖x‖ := by
  refine ⟨fun ⟨c, hc, li, he⟩ ↦ ⟨|c|, abs_pos.mpr hc, fun x ↦ ?_⟩, fun ⟨c, hc, hnorm⟩ ↦ ?_⟩
  · change ‖(e : E →L[ℝ] F) x‖ = |c| * ‖x‖
    rw [he, _root_.smul_apply, norm_smul, Real.norm_eq_abs, li.coe_toContinuousLinearMap,
      li.norm_map]
  · obtain ⟨s, u, rfl⟩ := exists_smulLeft_trans_isometry_of_norm_eq hc hnorm
    exact coe_smulLeft_trans s u.toContinuousLinearEquiv ▸
      u.toLinearIsometry.isConformalMap.smul s.ne_zero

variable [Nontrivial E]

private lemma linearDilatation_eq_div_minNorm (e : E ≃L[ℝ] F) :
    e.linearDilatation = ‖(e : E →L[ℝ] F)‖ / (e : E →L[ℝ] F).minNorm := by
  rw [linearDilatation_def, ContinuousLinearMap.minNorm_coe_continuousLinearEquiv, div_inv_eq_mul]

/-- On a nontrivial real normed space, $1 \le H(e)$. -/
theorem one_le_linearDilatation (e : E ≃L[ℝ] F) : 1 ≤ e.linearDilatation := by
  rw [linearDilatation_eq_div_minNorm,
    one_le_div (ContinuousLinearMap.minNorm_coe_continuousLinearEquiv_pos e)]
  exact (e : E →L[ℝ] F).minNorm_le_opNorm

/-- On a nontrivial real normed space, every linear isometry has linear dilatation $1$. -/
@[simp] theorem linearDilatation_toContinuousLinearEquiv (u : E ≃ₗᵢ[ℝ] F) :
    u.toContinuousLinearEquiv.linearDilatation = 1 := by
  have : Nontrivial F := u.symm.toEquiv.nontrivial
  rw [linearDilatation_def, u.norm_toContinuousLinearMap,
    show ‖(u.toContinuousLinearEquiv.symm : F →L[ℝ] E)‖ = 1 from u.symm.norm_toContinuousLinearMap,
    mul_one]

/-- On a nontrivial real normed space, the identity equivalence has linear dilatation $1$. -/
@[simp] theorem linearDilatation_refl : (ContinuousLinearEquiv.refl ℝ E).linearDilatation = 1 :=
  linearDilatation_toContinuousLinearEquiv (.refl ℝ E)

/-- On a nontrivial real normed space, nonzero scalar multiplication has linear dilatation $1$. -/
@[simp] theorem linearDilatation_smulLeft (c : ℝˣ) :
    (smulLeft c : E ≃L[ℝ] E).linearDilatation = 1 := by
  rw [show (smulLeft c : E ≃L[ℝ] E) = (smulLeft c).trans (.refl ℝ E) from rfl,
    linearDilatation_smulLeft_trans, linearDilatation_refl]

private lemma linearDilatation_eq_one_iff_exists_pos_norm_eq (e : E ≃L[ℝ] F) :
    e.linearDilatation = 1 ↔ ∃ c : ℝ, 0 < c ∧ ∀ x : E, ‖e x‖ = c * ‖x‖ := by
  refine ⟨fun hlin ↦ ?_, fun ⟨c, hc, hnorm⟩ ↦ ?_⟩
  · have hmin : (e : E →L[ℝ] F).minNorm = ‖(e : E →L[ℝ] F)‖ :=
      ((div_eq_one_iff_eq (ContinuousLinearMap.minNorm_coe_continuousLinearEquiv_pos e).ne').mp
        (e.linearDilatation_eq_div_minNorm.symm.trans hlin)).symm
    exact ⟨‖(e : E →L[ℝ] F)‖, ContinuousLinearMap.opNorm_coe_equiv_pos e, fun x ↦
      le_antisymm ((e : E →L[ℝ] F).le_opNorm x)
        (by simpa [hmin] using (e : E →L[ℝ] F).minNorm_mul_norm_le x)⟩
  · obtain ⟨s, u, rfl⟩ := exists_smulLeft_trans_isometry_of_norm_eq hc hnorm; simp
end LinearDilatationNormed

section InnerProductDefs
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Väisälä's *outer dilatation* $H_O(e) = \lVert e \rVert^{\dim_{\mathbb{R}} E} / J(e)$. -/
noncomputable def outerDilatation (e : E ≃L[ℝ] F) : ℝ :=
  ‖(e : E →L[ℝ] F)‖ ^ finrank ℝ E / (e : E →ₗ[ℝ] F).normDet

/-- Väisälä's *inner dilatation* $H_I(e) = J(e) \lVert e^{-1} \rVert^{\dim_{\mathbb{R}} E}$. -/
noncomputable def innerDilatation (e : E ≃L[ℝ] F) : ℝ :=
  (e : E →ₗ[ℝ] F).normDet * ‖(e.symm : F →L[ℝ] E)‖ ^ finrank ℝ E

/-- Väisälä's *maximal dilatation* $K(e) = \max(H_O(e), H_I(e))$. -/
noncomputable def maxDilatation (e : E ≃L[ℝ] F) : ℝ := max e.outerDilatation e.innerDilatation

/-- Definitional equation for `ContinuousLinearEquiv.outerDilatation`. -/
theorem outerDilatation_def (e : E ≃L[ℝ] F) :
    e.outerDilatation = ‖(e : E →L[ℝ] F)‖ ^ finrank ℝ E / (e : E →ₗ[ℝ] F).normDet := by rfl

/-- Definitional equation for `ContinuousLinearEquiv.innerDilatation`. -/
theorem innerDilatation_def (e : E ≃L[ℝ] F) :
    e.innerDilatation = (e : E →ₗ[ℝ] F).normDet * ‖(e.symm : F →L[ℝ] E)‖ ^ finrank ℝ E := by rfl

/-- Definitional equation for `ContinuousLinearEquiv.maxDilatation`. -/
theorem maxDilatation_def (e : E ≃L[ℝ] F) :
    e.maxDilatation = max e.outerDilatation e.innerDilatation := by rfl

/-- Every continuous linear equivalence from finite-dimensional $E$ has positive `normDet`. -/
theorem normDet_pos (e : E ≃L[ℝ] F) : 0 < (e : E →ₗ[ℝ] F).normDet :=
  lt_of_le_of_ne (e : E →ₗ[ℝ] F).normDet_nonneg fun h ↦
    LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h.symm (LinearMap.ker_eq_bot.mpr e.injective)

/-- Clearing the Jacobian denominator: $\lVert e \rVert^{\dim_{\mathbb{R}} E} = H_O(e) J(e)$. -/
theorem opNorm_pow_eq_outerDilatation_mul_normDet (e : E ≃L[ℝ] F) :
    ‖(e : E →L[ℝ] F)‖ ^ finrank ℝ E = e.outerDilatation * (e : E →ₗ[ℝ] F).normDet := by
  rw [outerDilatation_def, div_mul_cancel₀ _ e.normDet_pos.ne']

/-- Väisälä's outer dilatation `e.outerDilatation` is nonnegative. -/
theorem outerDilatation_nonneg (e : E ≃L[ℝ] F) : 0 ≤ e.outerDilatation :=
  e.outerDilatation_def ▸ div_nonneg (pow_nonneg (norm_nonneg _) _) e.normDet_pos.le

/-- Väisälä's inner dilatation `e.innerDilatation` is nonnegative. -/
theorem innerDilatation_nonneg (e : E ≃L[ℝ] F) : 0 ≤ e.innerDilatation :=
  e.innerDilatation_def ▸ mul_nonneg e.normDet_pos.le (pow_nonneg (norm_nonneg _) _)

/-- Väisälä's maximal dilatation `e.maxDilatation` is nonnegative. -/
theorem maxDilatation_nonneg (e : E ≃L[ℝ] F) : 0 ≤ e.maxDilatation :=
  e.maxDilatation_def ▸ le_max_of_le_left e.outerDilatation_nonneg

/-- Unconditional lower bound $1 \le H_O(e)$. -/
theorem one_le_outerDilatation (e : E ≃L[ℝ] F) : 1 ≤ e.outerDilatation :=
  (one_le_div e.normDet_pos).mpr (e : E →L[ℝ] F).normDet_le_opNorm_pow

/-- Unconditional lower bound $1 \le K(e)$. -/
theorem one_le_maxDilatation (e : E ≃L[ℝ] F) : 1 ≤ e.maxDilatation :=
  e.maxDilatation_def ▸ le_max_of_le_left (one_le_outerDilatation e)

/-- Väisälä's product identity $H_O(e) \cdot H_I(e) = H(e)^{\dim_{\mathbb{R}} E}$. -/
theorem outerDilatation_mul_innerDilatation (e : E ≃L[ℝ] F) :
    e.outerDilatation * e.innerDilatation = e.linearDilatation ^ finrank ℝ E := by
  rw [outerDilatation_def, innerDilatation_def, linearDilatation_def, mul_pow]
  field_simp [e.normDet_pos.ne']
end InnerProductDefs

section InversionDuality
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Multiplicative inversion formula $J(e^{-1}) = J(e)^{-1}$ for `LinearMap.normDet`. -/
theorem normDet_symm (e : E ≃L[ℝ] F) :
    (e.symm : F →ₗ[ℝ] E).normDet = ((e : E →ₗ[ℝ] F).normDet)⁻¹ := by
  have hcomp : ((e.symm : F →ₗ[ℝ] E) ∘ₗ (e : E →ₗ[ℝ] F)).normDet = 1 := by
    rw [show (e.symm : F →ₗ[ℝ] E) ∘ₗ (e : E →ₗ[ℝ] F) = LinearMap.id by ext x; simp,
      LinearMap.normDet_id]
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ e.toLinearEquiv.finrank_eq] at hcomp
  exact eq_inv_of_mul_eq_one_left hcomp

/-- Inversion duality $H_O(e^{-1}) = H_I(e)$. -/
@[simp, grind =] theorem outerDilatation_symm (e : E ≃L[ℝ] F) :
    e.symm.outerDilatation = e.innerDilatation := by
  rw [outerDilatation_def, innerDilatation_def, e.toLinearEquiv.finrank_eq.symm, e.normDet_symm,
    div_inv_eq_mul, mul_comm]

/-- Inversion duality $H_I(e^{-1}) = H_O(e)$. -/
@[simp, grind =] theorem innerDilatation_symm (e : E ≃L[ℝ] F) :
    e.symm.innerDilatation = e.outerDilatation := by
  rw [innerDilatation_def, outerDilatation_def, e.toLinearEquiv.finrank_eq.symm, e.normDet_symm,
    e.symm_symm, inv_mul_eq_div]

/-- Inversion symmetry $K(e^{-1}) = K(e)$. -/
@[simp, grind =] theorem maxDilatation_symm (e : E ≃L[ℝ] F) :
    e.symm.maxDilatation = e.maxDilatation := by
  rw [maxDilatation_def, maxDilatation_def, outerDilatation_symm, innerDilatation_symm, max_comm]
end InversionDuality

section SimilarityAndRigidity
variable {E' E F F' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']

/-- Unconditional lower bound $1 \le H_I(e)$. -/
theorem one_le_innerDilatation (e : E ≃L[ℝ] F) : 1 ≤ e.innerDilatation := by
  have : FiniteDimensional ℝ F := e.toLinearEquiv.finiteDimensional
  exact e.outerDilatation_symm ▸ one_le_outerDilatation e.symm

/-- Every linear isometry equivalence has outer dilatation $1$. -/
@[simp] theorem outerDilatation_toContinuousLinearEquiv (u : E ≃ₗᵢ[ℝ] F) :
    u.toContinuousLinearEquiv.outerDilatation = 1 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [outerDilatation_def, finrank_zero_iff.mpr hE, pow_zero,
      LinearMap.normDet_of_subsingleton, div_one]
  · rw [outerDilatation_def, u.norm_toContinuousLinearMap,
      show (u.toContinuousLinearEquiv : E →ₗ[ℝ] F).normDet = 1 from
        u.toLinearIsometry.normDet_eq_one, one_pow, div_one]

/-- Every linear isometry equivalence has inner dilatation $1$. -/
@[simp] theorem innerDilatation_toContinuousLinearEquiv (u : E ≃ₗᵢ[ℝ] F) :
    u.toContinuousLinearEquiv.innerDilatation = 1 := by
  have : FiniteDimensional ℝ F := u.toLinearEquiv.finiteDimensional
  exact u.toContinuousLinearEquiv.outerDilatation_symm ▸
    outerDilatation_toContinuousLinearEquiv u.symm

/-- Every linear isometry equivalence has maximal dilatation $1$. -/
@[simp] theorem maxDilatation_toContinuousLinearEquiv (u : E ≃ₗᵢ[ℝ] F) :
    u.toContinuousLinearEquiv.maxDilatation = 1 := by
  rw [maxDilatation_def, outerDilatation_toContinuousLinearEquiv,
    innerDilatation_toContinuousLinearEquiv, max_self]

/-- The identity equivalence has outer dilatation $1$. -/
@[simp] theorem outerDilatation_refl : (ContinuousLinearEquiv.refl ℝ E).outerDilatation = 1 :=
  outerDilatation_toContinuousLinearEquiv (.refl ℝ E)

/-- The identity equivalence has inner dilatation $1$. -/
@[simp] theorem innerDilatation_refl : (ContinuousLinearEquiv.refl ℝ E).innerDilatation = 1 :=
  innerDilatation_toContinuousLinearEquiv (.refl ℝ E)

/-- The identity equivalence has maximal dilatation $1$. -/
@[simp] theorem maxDilatation_refl : (ContinuousLinearEquiv.refl ℝ E).maxDilatation = 1 :=
  maxDilatation_toContinuousLinearEquiv (.refl ℝ E)

/-- Precomposition by nonzero scalar multiplication leaves `outerDilatation` unchanged. -/
@[simp] theorem outerDilatation_smulLeft_trans (c : ℝˣ) (e : E ≃L[ℝ] F) :
    ((smulLeft c).trans e).outerDilatation = e.outerDilatation := by
  have hlin : (((smulLeft c).trans e : E ≃L[ℝ] F) : E →ₗ[ℝ] F) = (c : ℝ) • (e : E →ₗ[ℝ] F) := by
    ext x; simp [Units.smul_def]
  have hc : ‖(c : ℝ)‖ ^ finrank ℝ E ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr c.ne_zero)
  rw [outerDilatation_def, outerDilatation_def, coe_smulLeft_trans, hlin, norm_smul, mul_pow,
    LinearMap.normDet_smul, mul_div_mul_left _ _ hc]

/-- Postcomposition by nonzero scalar multiplication leaves `outerDilatation` unchanged. -/
@[simp] theorem outerDilatation_trans_smulLeft (e : E ≃L[ℝ] F) (c : ℝˣ) :
    (e.trans (smulLeft c)).outerDilatation = e.outerDilatation := by
  rw [← smulLeft_trans_eq_trans_smulLeft, outerDilatation_smulLeft_trans]

/-- Precomposition by nonzero scalar multiplication leaves `innerDilatation` unchanged. -/
@[simp] theorem innerDilatation_smulLeft_trans (c : ℝˣ) (e : E ≃L[ℝ] F) :
    ((smulLeft c).trans e).innerDilatation = e.innerDilatation := by
  have : FiniteDimensional ℝ F := e.toLinearEquiv.finiteDimensional
  rw [← outerDilatation_symm, symm_smulLeft_trans, outerDilatation_smulLeft_trans,
    outerDilatation_symm]

/-- Postcomposition by nonzero scalar multiplication leaves `innerDilatation` unchanged. -/
@[simp] theorem innerDilatation_trans_smulLeft (e : E ≃L[ℝ] F) (c : ℝˣ) :
    (e.trans (smulLeft c)).innerDilatation = e.innerDilatation := by
  rw [← smulLeft_trans_eq_trans_smulLeft, innerDilatation_smulLeft_trans]

/-- Precomposition by nonzero scalar multiplication leaves `maxDilatation` unchanged. -/
@[simp] theorem maxDilatation_smulLeft_trans (c : ℝˣ) (e : E ≃L[ℝ] F) :
    ((smulLeft c).trans e).maxDilatation = e.maxDilatation := by
  rw [maxDilatation_def, maxDilatation_def, outerDilatation_smulLeft_trans,
    innerDilatation_smulLeft_trans]

/-- Postcomposition by nonzero scalar multiplication leaves `maxDilatation` unchanged. -/
@[simp] theorem maxDilatation_trans_smulLeft (e : E ≃L[ℝ] F) (c : ℝˣ) :
    (e.trans (smulLeft c)).maxDilatation = e.maxDilatation := by
  rw [← smulLeft_trans_eq_trans_smulLeft, maxDilatation_smulLeft_trans]

/-- Nonzero scalar multiplication has outer dilatation $1$. -/
@[simp] theorem outerDilatation_smulLeft (c : ℝˣ) :
    (smulLeft c : E ≃L[ℝ] E).outerDilatation = 1 := by
  rw [show (smulLeft c : E ≃L[ℝ] E) = (smulLeft c).trans (.refl ℝ E) from rfl,
    outerDilatation_smulLeft_trans, outerDilatation_refl]

/-- Nonzero scalar multiplication has inner dilatation $1$. -/
@[simp] theorem innerDilatation_smulLeft (c : ℝˣ) :
    (smulLeft c : E ≃L[ℝ] E).innerDilatation = 1 := by
  rw [show (smulLeft c : E ≃L[ℝ] E) = (smulLeft c).trans (.refl ℝ E) from rfl,
    innerDilatation_smulLeft_trans, innerDilatation_refl]

/-- Nonzero scalar multiplication has maximal dilatation $1$. -/
@[simp] theorem maxDilatation_smulLeft (c : ℝˣ) :
    (smulLeft c : E ≃L[ℝ] E).maxDilatation = 1 := by
  rw [show (smulLeft c : E ≃L[ℝ] E) = (smulLeft c).trans (.refl ℝ E) from rfl,
    maxDilatation_smulLeft_trans, maxDilatation_refl]

/-- Precomposition by a linear isometry equivalence leaves `outerDilatation` unchanged. -/
@[simp] theorem outerDilatation_toContinuousLinearEquiv_trans (u₁ : E' ≃ₗᵢ[ℝ] E) (e : E ≃L[ℝ] F) :
    (u₁.toContinuousLinearEquiv.trans e).outerDilatation = e.outerDilatation := by
  have hdet : ((e : E →ₗ[ℝ] F) ∘ₗ u₁.toLinearIsometry.toLinearMap).normDet =
      (e : E →ₗ[ℝ] F).normDet := by
    rw [LinearMap.normDet_comp_of_finrank_eq _ _ u₁.toLinearEquiv.finrank_eq,
      u₁.toLinearIsometry.normDet_eq_one, mul_one]
  rw [outerDilatation_def, outerDilatation_def, show ((u₁.toContinuousLinearEquiv.trans e :
    E' ≃L[ℝ] F) : E' →ₗ[ℝ] F).normDet = _ from hdet, u₁.toLinearEquiv.finrank_eq,
    show ((u₁.toContinuousLinearEquiv.trans e : E' ≃L[ℝ] F) : E' →L[ℝ] F) =
      (e : E →L[ℝ] F).comp (u₁ : E' →L[ℝ] E) from rfl,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- Postcomposition by a linear isometry equivalence leaves `outerDilatation` unchanged. -/
@[simp] theorem outerDilatation_trans_toContinuousLinearEquiv (e : E ≃L[ℝ] F) (u₂ : F ≃ₗᵢ[ℝ] F') :
    (e.trans u₂.toContinuousLinearEquiv).outerDilatation = e.outerDilatation := by
  have : FiniteDimensional ℝ F := e.toLinearEquiv.finiteDimensional
  have hdet : (u₂.toLinearIsometry.toLinearMap ∘ₗ (e : E →ₗ[ℝ] F)).normDet =
      (e : E →ₗ[ℝ] F).normDet := by
    rw [LinearMap.normDet_comp_of_finrank_eq _ _ e.toLinearEquiv.finrank_eq,
      u₂.toLinearIsometry.normDet_eq_one, one_mul]
  rw [outerDilatation_def, outerDilatation_def, show ((e.trans u₂.toContinuousLinearEquiv :
    E ≃L[ℝ] F') : E →ₗ[ℝ] F').normDet = _ from hdet,
    show ((e.trans u₂.toContinuousLinearEquiv : E ≃L[ℝ] F') : E →L[ℝ] F') =
      (u₂ : F →L[ℝ] F').comp (e : E →L[ℝ] F) from rfl,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp]

/-- Pre- and post-composition by linear isometries leaves `outerDilatation` unchanged. -/
theorem outerDilatation_toContinuousLinearEquiv_trans_trans
    (u₁ : E' ≃ₗᵢ[ℝ] E) (e : E ≃L[ℝ] F) (u₂ : F ≃ₗᵢ[ℝ] F') :
    (u₁.toContinuousLinearEquiv.trans (e.trans u₂.toContinuousLinearEquiv)).outerDilatation =
      e.outerDilatation := by simp

/-- Precomposition by a linear isometry equivalence leaves `innerDilatation` unchanged. -/
@[simp] theorem innerDilatation_toContinuousLinearEquiv_trans (u₁ : E' ≃ₗᵢ[ℝ] E) (e : E ≃L[ℝ] F) :
    (u₁.toContinuousLinearEquiv.trans e).innerDilatation = e.innerDilatation := by
  have : FiniteDimensional ℝ F := e.toLinearEquiv.finiteDimensional
  rw [← outerDilatation_symm, show (u₁.toContinuousLinearEquiv.trans e).symm =
    e.symm.trans u₁.symm.toContinuousLinearEquiv from rfl,
    outerDilatation_trans_toContinuousLinearEquiv, outerDilatation_symm]

/-- Postcomposition by a linear isometry equivalence leaves `innerDilatation` unchanged. -/
@[simp] theorem innerDilatation_trans_toContinuousLinearEquiv (e : E ≃L[ℝ] F) (u₂ : F ≃ₗᵢ[ℝ] F') :
    (e.trans u₂.toContinuousLinearEquiv).innerDilatation = e.innerDilatation := by
  have : FiniteDimensional ℝ F := e.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ F' := u₂.toLinearEquiv.finiteDimensional
  rw [← outerDilatation_symm, show (e.trans u₂.toContinuousLinearEquiv).symm =
    u₂.symm.toContinuousLinearEquiv.trans e.symm from rfl,
    outerDilatation_toContinuousLinearEquiv_trans, outerDilatation_symm]

/-- Pre- and post-composition by linear isometries leaves `innerDilatation` unchanged. -/
theorem innerDilatation_toContinuousLinearEquiv_trans_trans
    (u₁ : E' ≃ₗᵢ[ℝ] E) (e : E ≃L[ℝ] F) (u₂ : F ≃ₗᵢ[ℝ] F') :
    (u₁.toContinuousLinearEquiv.trans (e.trans u₂.toContinuousLinearEquiv)).innerDilatation =
      e.innerDilatation := by simp

/-- Precomposition by a linear isometry equivalence leaves `maxDilatation` unchanged. -/
@[simp] theorem maxDilatation_toContinuousLinearEquiv_trans (u₁ : E' ≃ₗᵢ[ℝ] E) (e : E ≃L[ℝ] F) :
    (u₁.toContinuousLinearEquiv.trans e).maxDilatation = e.maxDilatation := by
  rw [maxDilatation_def, maxDilatation_def, outerDilatation_toContinuousLinearEquiv_trans,
    innerDilatation_toContinuousLinearEquiv_trans]

/-- Postcomposition by a linear isometry equivalence leaves `maxDilatation` unchanged. -/
@[simp] theorem maxDilatation_trans_toContinuousLinearEquiv (e : E ≃L[ℝ] F) (u₂ : F ≃ₗᵢ[ℝ] F') :
    (e.trans u₂.toContinuousLinearEquiv).maxDilatation = e.maxDilatation := by
  rw [maxDilatation_def, maxDilatation_def, outerDilatation_trans_toContinuousLinearEquiv,
    innerDilatation_trans_toContinuousLinearEquiv]

/-- Pre- and post-composition by linear isometries leaves `maxDilatation` unchanged. -/
theorem maxDilatation_toContinuousLinearEquiv_trans_trans
    (u₁ : E' ≃ₗᵢ[ℝ] E) (e : E ≃L[ℝ] F) (u₂ : F ≃ₗᵢ[ℝ] F') :
    (u₁.toContinuousLinearEquiv.trans (e.trans u₂.toContinuousLinearEquiv)).maxDilatation =
      e.maxDilatation := by simp

/-- Väisälä's inequality $H(e) \le H_O(e)$ for $\dim_{\mathbb{R}} E \ge 2$. -/
theorem linearDilatation_le_outerDilatation (hn : 2 ≤ finrank ℝ E) (e : E ≃L[ℝ] F) :
    e.linearDilatation ≤ e.outerDilatation := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le (by norm_num) hn)
  rw [linearDilatation_eq_div_minNorm, outerDilatation_def,
    div_le_div_iff₀ (ContinuousLinearMap.minNorm_coe_continuousLinearEquiv_pos e) e.normDet_pos]
  exact (mul_le_mul_of_nonneg_left ((e : E →L[ℝ] F).normDet_le_minNorm_mul_opNorm_pow hn)
    (norm_nonneg _)).trans_eq
    (by rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega), mul_comm])

/-- Väisälä's bound $H_O(e) \le H(e)^{\dim_{\mathbb{R}} E - 1}$ for $\dim_{\mathbb{R}} E \ge 2$. -/
theorem outerDilatation_le_linearDilatation_pow (hn : 2 ≤ finrank ℝ E) (e : E ≃L[ℝ] F) :
    e.outerDilatation ≤ e.linearDilatation ^ (finrank ℝ E - 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le (by norm_num) hn)
  rw [outerDilatation_def, linearDilatation_eq_div_minNorm, div_pow, div_le_div_iff₀ e.normDet_pos
    (pow_pos (ContinuousLinearMap.minNorm_coe_continuousLinearEquiv_pos e) _)]
  exact (show ‖(e : E →L[ℝ] F)‖ ^ finrank ℝ E * (e : E →L[ℝ] F).minNorm ^ (finrank ℝ E - 1) =
      ‖(e : E →L[ℝ] F)‖ ^ (finrank ℝ E - 1) *
        ((e : E →L[ℝ] F).minNorm ^ (finrank ℝ E - 1) * ‖(e : E →L[ℝ] F)‖) by
    rw [mul_left_comm, ← pow_succ, Nat.sub_add_cancel (by omega), mul_comm]).trans_le
    (mul_le_mul_of_nonneg_left ((e : E →L[ℝ] F).minNorm_pow_mul_opNorm_le_normDet hn)
      (pow_nonneg (norm_nonneg _) _))

/-- Väisälä's inequality $H(e) \le H_I(e)$ for $\dim_{\mathbb{R}} E \ge 2$. -/
theorem linearDilatation_le_innerDilatation (hn : 2 ≤ finrank ℝ E) (e : E ≃L[ℝ] F) :
    e.linearDilatation ≤ e.innerDilatation := by
  have : FiniteDimensional ℝ F := e.toLinearEquiv.finiteDimensional
  exact e.linearDilatation_symm ▸ e.outerDilatation_symm ▸
    linearDilatation_le_outerDilatation (e.toLinearEquiv.finrank_eq ▸ hn) e.symm

/-- Väisälä's bound $H_I(e) \le H(e)^{\dim_{\mathbb{R}} E - 1}$ for $\dim_{\mathbb{R}} E \ge 2$. -/
theorem innerDilatation_le_linearDilatation_pow (hn : 2 ≤ finrank ℝ E) (e : E ≃L[ℝ] F) :
    e.innerDilatation ≤ e.linearDilatation ^ (finrank ℝ E - 1) := by
  have : FiniteDimensional ℝ F := e.toLinearEquiv.finiteDimensional
  have hrank : finrank ℝ F = finrank ℝ E := e.toLinearEquiv.finrank_eq.symm
  rw [← outerDilatation_symm, ← linearDilatation_symm, ← hrank]
  exact outerDilatation_le_linearDilatation_pow (hrank ▸ hn) e.symm

/-- Bound $H_I(e) \le H_O(e)^{\dim_{\mathbb{R}} E - 1}$ for $\dim_{\mathbb{R}} E \ge 2$. -/
theorem innerDilatation_le_outerDilatation_pow (hn : 2 ≤ finrank ℝ E) (e : E ≃L[ℝ] F) :
    e.innerDilatation ≤ e.outerDilatation ^ (finrank ℝ E - 1) :=
  (innerDilatation_le_linearDilatation_pow hn e).trans <|
    pow_le_pow_left₀ e.linearDilatation_nonneg (linearDilatation_le_outerDilatation hn e) _

/-- Bound $H_O(e) \le H_I(e)^{\dim_{\mathbb{R}} E - 1}$ for $\dim_{\mathbb{R}} E \ge 2$. -/
theorem outerDilatation_le_innerDilatation_pow (hn : 2 ≤ finrank ℝ E) (e : E ≃L[ℝ] F) :
    e.outerDilatation ≤ e.innerDilatation ^ (finrank ℝ E - 1) :=
  (outerDilatation_le_linearDilatation_pow hn e).trans <|
    pow_le_pow_left₀ e.linearDilatation_nonneg (linearDilatation_le_innerDilatation hn e) _

/-- Planar coincidence: when $\dim_{\mathbb{R}} E = 2$, $H_O(e) = H(e)$. -/
theorem outerDilatation_eq_linearDilatation_of_finrank_eq_two
    (hn : finrank ℝ E = 2) (e : E ≃L[ℝ] F) : e.outerDilatation = e.linearDilatation :=
  le_antisymm (by simpa [hn] using outerDilatation_le_linearDilatation_pow hn.ge e)
    (linearDilatation_le_outerDilatation hn.ge e)

/-- Planar coincidence: when $\dim_{\mathbb{R}} E = 2$, $H_I(e) = H(e)$. -/
theorem innerDilatation_eq_linearDilatation_of_finrank_eq_two
    (hn : finrank ℝ E = 2) (e : E ≃L[ℝ] F) : e.innerDilatation = e.linearDilatation :=
  le_antisymm (by simpa [hn] using innerDilatation_le_linearDilatation_pow hn.ge e)
    (linearDilatation_le_innerDilatation hn.ge e)

/-- Planar coincidence: when $\dim_{\mathbb{R}} E = 2$, $K(e) = H(e)$. -/
theorem maxDilatation_eq_linearDilatation_of_finrank_eq_two
    (hn : finrank ℝ E = 2) (e : E ≃L[ℝ] F) : e.maxDilatation = e.linearDilatation := by
  rw [maxDilatation_def, outerDilatation_eq_linearDilatation_of_finrank_eq_two hn,
    innerDilatation_eq_linearDilatation_of_finrank_eq_two hn, max_self]

private lemma linearDilatation_eq_one_of_outerDilatation_eq_one [Nontrivial E]
    {e : E ≃L[ℝ] F} (hout : e.outerDilatation = 1) : e.linearDilatation = 1 := by
  by_cases hn : 2 ≤ finrank ℝ E
  · exact le_antisymm ((linearDilatation_le_outerDilatation hn e).trans_eq hout)
      e.one_le_linearDilatation
  · have h1 : finrank ℝ E = 1 := by have := Module.finrank_pos (R := ℝ) (M := E); omega
    obtain ⟨v, hv0, hvspan⟩ := finrank_eq_one_iff'.mp h1
    let u : E := ‖v‖⁻¹ • v
    have hu1 : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have heu : 0 < ‖e u‖ := norm_pos_iff.mpr fun h0 ↦
      one_ne_zero (hu1.symm.trans (by simp [e.injective (h0.trans e.map_zero.symm)]))
    refine (linearDilatation_eq_one_iff_exists_pos_norm_eq e).mpr ⟨‖e u‖, heu, fun x ↦ ?_⟩
    obtain ⟨c, rfl⟩ := hvspan x
    have hxu : c • v = (c * ‖v‖) • u := by
      simp [u, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    rw [hxu, map_smul, norm_smul, norm_smul, hu1, mul_one, mul_comm]

/-- Five-way conformal linear rigidity (`List.TFAE`) on a nontrivial finite-dimensional space. -/
theorem conformal_dilatation_tfae [Nontrivial E] (e : E ≃L[ℝ] F) :
    List.TFAE [e.outerDilatation = 1, e.innerDilatation = 1, e.maxDilatation = 1,
      e.linearDilatation = 1, ∃ c : ℝ, 0 < c ∧ ∀ x : E, ‖e x‖ = c * ‖x‖] := by
  have : FiniteDimensional ℝ F := e.toLinearEquiv.finiteDimensional
  have : Nontrivial F := e.symm.toEquiv.nontrivial
  tfae_have 3 → 1 := fun hmax ↦
    le_antisymm ((le_max_left _ _).trans (e.maxDilatation_def ▸ hmax.le)) (one_le_outerDilatation e)
  tfae_have 1 → 4 := linearDilatation_eq_one_of_outerDilatation_eq_one
  tfae_have 2 → 4 := fun hinn ↦ e.linearDilatation_symm ▸
    linearDilatation_eq_one_of_outerDilatation_eq_one (e.outerDilatation_symm.trans hinn)
  tfae_have 4 ↔ 5 := linearDilatation_eq_one_iff_exists_pos_norm_eq e
  tfae_have 5 → 3 := fun ⟨c, hc, hnorm⟩ ↦ by
    obtain ⟨s, u, rfl⟩ := exists_smulLeft_trans_isometry_of_norm_eq hc hnorm; simp
  tfae_have 5 → 2 := fun ⟨c, hc, hnorm⟩ ↦ by
    obtain ⟨s, u, rfl⟩ := exists_smulLeft_trans_isometry_of_norm_eq hc hnorm; simp
  tfae_finish

/-- Conformality of a linear equivalence is equivalent to unit maximal dilatation. -/
theorem isConformalMap_iff_maxDilatation_eq_one [Nontrivial E] (e : E ≃L[ℝ] F) :
    IsConformalMap (e : E →L[ℝ] F) ↔ e.maxDilatation = 1 := by
  refine (isConformalMap_coe_iff_exists_pos_norm_eq e).trans ⟨fun ⟨c, hc, hnorm⟩ ↦ ?_, fun hmax ↦
    (linearDilatation_eq_one_iff_exists_pos_norm_eq e).mp
      (linearDilatation_eq_one_of_outerDilatation_eq_one
        (le_antisymm ((le_max_left _ _).trans (e.maxDilatation_def ▸ hmax.le))
          (one_le_outerDilatation e)))⟩
  obtain ⟨s, u, rfl⟩ := exists_smulLeft_trans_isometry_of_norm_eq hc hnorm; simp
end SimilarityAndRigidity

section Composition
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Submultiplicativity $H_O(e_1.\mathrm{trans}\ e_2) \le H_O(e_1) \cdot H_O(e_2)$. -/
theorem outerDilatation_trans_le (e₁ : E ≃L[ℝ] F) (e₂ : F ≃L[ℝ] G) :
    (e₁.trans e₂).outerDilatation ≤ e₁.outerDilatation * e₂.outerDilatation := by
  have hrank : finrank ℝ E = finrank ℝ F := e₁.toLinearEquiv.finrank_eq
  have hdet : ((e₁.trans e₂ : E ≃L[ℝ] G) : E →ₗ[ℝ] G).normDet =
      (e₂ : F →ₗ[ℝ] G).normDet * (e₁ : E →ₗ[ℝ] F).normDet :=
    LinearMap.normDet_comp_of_finrank_eq (e₁ : E →ₗ[ℝ] F) (e₂ : F →ₗ[ℝ] G) hrank
  rw [outerDilatation_def, outerDilatation_def, outerDilatation_def, hdet, div_mul_div_comm,
    mul_comm (e₁ : E →ₗ[ℝ] F).normDet]
  refine div_le_div_of_nonneg_right ?_ (mul_pos e₂.normDet_pos e₁.normDet_pos).le
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (ContinuousLinearMap.opNorm_comp_le (e₂ : F →L[ℝ] G) (e₁ : E →L[ℝ] F)) _).trans_eq
    (by rw [mul_pow, mul_comm, ← hrank])

/-- Submultiplicativity $H_I(e_1.\mathrm{trans}\ e_2) \le H_I(e_1) \cdot H_I(e_2)$. -/
theorem innerDilatation_trans_le (e₁ : E ≃L[ℝ] F) (e₂ : F ≃L[ℝ] G) :
    (e₁.trans e₂).innerDilatation ≤ e₁.innerDilatation * e₂.innerDilatation := by
  have : FiniteDimensional ℝ G := e₂.toLinearEquiv.finiteDimensional
  rw [← outerDilatation_symm, show (e₁.trans e₂).symm = e₂.symm.trans e₁.symm from rfl,
    ← outerDilatation_symm e₁, ← outerDilatation_symm e₂, mul_comm]
  exact outerDilatation_trans_le e₂.symm e₁.symm

/-- Submultiplicativity $K(e_1.\mathrm{trans}\ e_2) \le K(e_1) \cdot K(e_2)$. -/
theorem maxDilatation_trans_le (e₁ : E ≃L[ℝ] F) (e₂ : F ≃L[ℝ] G) :
    (e₁.trans e₂).maxDilatation ≤ e₁.maxDilatation * e₂.maxDilatation :=
  e₁.trans e₂ |>.maxDilatation_def ▸ max_le
    ((outerDilatation_trans_le e₁ e₂).trans <| mul_le_mul (le_max_left _ _) (le_max_left _ _)
      e₂.outerDilatation_nonneg e₁.maxDilatation_nonneg)
    ((innerDilatation_trans_le e₁ e₂).trans <| mul_le_mul (le_max_right _ _) (le_max_right _ _)
      e₂.innerDilatation_nonneg e₁.maxDilatation_nonneg)
end Composition

section AnisotropicWitnesses
local notation "Euc" => fun n ↦ EuclideanSpace ℝ (Fin n)

private noncomputable def diagEquiv {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    Euc n ≃L[ℝ] Euc n := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ d i * x i
    map_add' := fun x y ↦ by ext i; simp [mul_add]
    map_smul' := fun c x ↦ by ext i; simp [mul_left_comm]
    invFun := fun y ↦ WithLp.toLp 2 fun i ↦ (d i)⁻¹ * y i
    left_inv := fun x ↦ by ext i; simp [inv_mul_cancel_left₀ (hd i)]
    right_inv := fun y ↦ by ext i; simp [mul_inv_cancel_left₀ (hd i)] }

private lemma diagEquiv_symm {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (diagEquiv d hd).symm = diagEquiv (fun i ↦ (d i)⁻¹) (fun i ↦ inv_ne_zero (hd i)) := by
  ext y i; rfl

private lemma diagEquiv_eq_toLin {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (diagEquiv d hd : Euc n →ₗ[ℝ] Euc n) =
      Matrix.toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Matrix.diagonal d) := by
  refine (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun i ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, Matrix.toLin_diagonal_apply_self]; ext j
  change d j * (EuclideanSpace.basisFun (Fin n) ℝ i) j =
    d i * (EuclideanSpace.basisFun (Fin n) ℝ i) j
  rw [EuclideanSpace.basisFun_apply]; rcases eq_or_ne j i with rfl | hji <;> simp [*]

private lemma normDet_diagEquiv {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    (diagEquiv d (fun i ↦ (hd i).ne') : Euc n →ₗ[ℝ] Euc n).normDet = ∏ i, d i := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [LinearMap.normDet_eq_norm_det_toMatrix _ b b, diagEquiv_eq_toLin, LinearMap.toMatrix_toLin,
    Matrix.det_diagonal, Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun i _ ↦ hd i)]

private lemma norm_diagEquiv {n : ℕ} [NeZero n] (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (π : Fin n ≃ Fin n) (hπ : Antitone fun k ↦ d (π k)) :
    ‖(diagEquiv d (fun i ↦ (hd i).ne') : Euc n →L[ℝ] Euc n)‖ = d (π 0) := by
  let f : Euc n →ₗ[ℝ] Euc n := diagEquiv d (fun i ↦ (hd i).ne')
  rw [show (diagEquiv d (fun i ↦ (hd i).ne') : Euc n →L[ℝ] Euc n) = f.toContinuousLinearMap by
      ext; rfl,
    f.norm_toContinuousLinearMap_eq_singularValues_zero, show f = _ from diagEquiv_eq_toLin d _]
  have hanti : Antitone fun k ↦ ‖d (π k)‖ := fun _ _ hij ↦ by simpa [abs_of_pos (hd _)] using hπ hij
  simpa [abs_of_pos (hd _)] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℝ) d π hanti (0 : Fin n)

private lemma norm_diagEquiv_symm {n : ℕ} (d : Fin (n + 1) → ℝ) (hd : ∀ i, 0 < d i)
    (hanti : Antitone d) :
    ‖((diagEquiv d (fun i ↦ (hd i).ne')).symm : Euc (n + 1) →L[ℝ] Euc (n + 1))‖ =
      (d (Fin.last n))⁻¹ := by
  have hpos : ∀ i, 0 < (d i)⁻¹ := fun i ↦ inv_pos.mpr (hd i)
  rw [show (diagEquiv d _).symm = diagEquiv (fun i ↦ (d i)⁻¹) (fun i ↦ (hpos i).ne') from
    diagEquiv_symm _ _]
  simpa using norm_diagEquiv (fun i ↦ (d i)⁻¹) hpos Fin.revPerm fun i j hij ↦
    inv_anti₀ (hd _) (hanti (Fin.rev_le_rev.mpr hij))

private lemma linearDilatation_diagEquiv {n : ℕ} (d : Fin (n + 1) → ℝ) (hd : ∀ i, 0 < d i)
    (hanti : Antitone d) (hlast : d (Fin.last n) = 1) :
    (diagEquiv d (fun i ↦ (hd i).ne')).linearDilatation = d 0 := by
  rw [linearDilatation_def, norm_diagEquiv d hd (.refl _) hanti, norm_diagEquiv_symm d hd hanti,
    hlast, inv_one, mul_one]; rfl

private lemma innerDilatation_diagEquiv {n : ℕ} (d : Fin (n + 1) → ℝ) (hd : ∀ i, 0 < d i)
    (hanti : Antitone d) (hlast : d (Fin.last n) = 1) :
    (diagEquiv d (fun i ↦ (hd i).ne')).innerDilatation = ∏ i, d i := by
  rw [innerDilatation_def, finrank_euclideanSpace_fin, normDet_diagEquiv d hd,
    norm_diagEquiv_symm d hd hanti, hlast, inv_one, one_pow, mul_one]

/-- Planar stretch $(x_0, x_1) \mapsto (K x_0, x_1)$ on `EuclideanSpace ℝ (Fin 2)` for $K > 0$. -/
noncomputable def planarStretchEquiv (K : ℝ) (hK : 0 < K) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  diagEquiv ![K, 1] fun i ↦ by fin_cases i <;> simp [hK.ne']

/-- Coordinate evaluation of `ContinuousLinearEquiv.planarStretchEquiv`. -/
@[simp] theorem planarStretchEquiv_apply (K : ℝ) (hK : 0 < K) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : planarStretchEquiv K hK x i = ![K, 1] i * x i := by rfl

/-- Coordinate evaluation of the inverse of `ContinuousLinearEquiv.planarStretchEquiv`. -/
@[simp] theorem planarStretchEquiv_symm_apply (K : ℝ) (hK : 0 < K) (y : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : (planarStretchEquiv K hK).symm y i = (![K, 1] i)⁻¹ * y i := by rfl

/-- For $K \ge 1$, `planarStretchEquiv K` on $\mathbb{R}^2$ has linear dilatation $K$. -/
@[simp] theorem linearDilatation_planarStretchEquiv {K : ℝ} (hK : 1 ≤ K) :
    (planarStretchEquiv K (zero_lt_one.trans_le hK)).linearDilatation = K :=
  linearDilatation_diagEquiv ![K, 1] (fun i ↦ by fin_cases i <;> simp [zero_lt_one.trans_le hK])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) rfl

/-- For $K \ge 1$, `planarStretchEquiv K` on $\mathbb{R}^2$ has outer dilatation $K$. -/
@[simp] theorem outerDilatation_planarStretchEquiv {K : ℝ} (hK : 1 ≤ K) :
    (planarStretchEquiv K (zero_lt_one.trans_le hK)).outerDilatation = K := by
  rw [outerDilatation_eq_linearDilatation_of_finrank_eq_two (finrank_euclideanSpace_fin (𝕜 := ℝ)),
    linearDilatation_planarStretchEquiv hK]

/-- For $K \ge 1$, `planarStretchEquiv K` on $\mathbb{R}^2$ has inner dilatation $K$. -/
@[simp] theorem innerDilatation_planarStretchEquiv {K : ℝ} (hK : 1 ≤ K) :
    (planarStretchEquiv K (zero_lt_one.trans_le hK)).innerDilatation = K := by
  rw [innerDilatation_eq_linearDilatation_of_finrank_eq_two (finrank_euclideanSpace_fin (𝕜 := ℝ)),
    linearDilatation_planarStretchEquiv hK]

/-- For $K \ge 1$, `planarStretchEquiv K` on $\mathbb{R}^2$ has maximal dilatation $K$. -/
@[simp] theorem maxDilatation_planarStretchEquiv {K : ℝ} (hK : 1 ≤ K) :
    (planarStretchEquiv K (zero_lt_one.trans_le hK)).maxDilatation = K := by
  rw [maxDilatation_eq_linearDilatation_of_finrank_eq_two (finrank_euclideanSpace_fin (𝕜 := ℝ)),
    linearDilatation_planarStretchEquiv hK]

/-- Uniaxial spatial stretch $(x_0, x_1, x_2) \mapsto (K x_0, x_1, x_2)$ on $\mathbb{R}^3$. -/
noncomputable def spatialStretchEquiv (K : ℝ) (hK : 0 < K) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  diagEquiv ![K, 1, 1] fun i ↦ by fin_cases i <;> simp [hK.ne']

/-- Coordinate evaluation of `ContinuousLinearEquiv.spatialStretchEquiv`. -/
@[simp] theorem spatialStretchEquiv_apply (K : ℝ) (hK : 0 < K) (x : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : spatialStretchEquiv K hK x i = ![K, 1, 1] i * x i := by rfl

/-- Coordinate evaluation of the inverse of `ContinuousLinearEquiv.spatialStretchEquiv`. -/
@[simp] theorem spatialStretchEquiv_symm_apply (K : ℝ) (hK : 0 < K) (y : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : (spatialStretchEquiv K hK).symm y i = (![K, 1, 1] i)⁻¹ * y i := by rfl

private lemma pos_spatialStretch {K : ℝ} (hK : 1 ≤ K) (i : Fin 3) :
    0 < (![K, 1, 1] : Fin 3 → ℝ) i := by fin_cases i <;> simp [zero_lt_one.trans_le hK]

private lemma antitone_spatialStretch {K : ℝ} (hK : 1 ≤ K) : Antitone (![K, 1, 1] : Fin 3 → ℝ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

/-- For $K \ge 1$, `spatialStretchEquiv K` on $\mathbb{R}^3$ has inner dilatation $K$. -/
@[simp] theorem innerDilatation_spatialStretchEquiv {K : ℝ} (hK : 1 ≤ K) :
    (spatialStretchEquiv K (zero_lt_one.trans_le hK)).innerDilatation = K :=
  (innerDilatation_diagEquiv ![K, 1, 1] (pos_spatialStretch hK) (antitone_spatialStretch hK)
    rfl).trans (by rw [Fin.prod_univ_three]; simp)

/-- For $K \ge 1$, `spatialStretchEquiv K` on $\mathbb{R}^3$ has linear dilatation $K$. -/
@[simp] theorem linearDilatation_spatialStretchEquiv {K : ℝ} (hK : 1 ≤ K) :
    (spatialStretchEquiv K (zero_lt_one.trans_le hK)).linearDilatation = K :=
  linearDilatation_diagEquiv _ (pos_spatialStretch hK) (antitone_spatialStretch hK) rfl

/-- For $K \ge 1$, `spatialStretchEquiv K` on $\mathbb{R}^3$ has outer dilatation $K^2$. -/
@[simp] theorem outerDilatation_spatialStretchEquiv {K : ℝ} (hK : 1 ≤ K) :
    (spatialStretchEquiv K (zero_lt_one.trans_le hK)).outerDilatation = K ^ 2 := by
  have h := (spatialStretchEquiv K (zero_lt_one.trans_le hK)).outerDilatation_mul_innerDilatation
  rw [innerDilatation_spatialStretchEquiv hK, linearDilatation_spatialStretchEquiv hK,
    finrank_euclideanSpace_fin] at h
  exact mul_right_cancel₀ (zero_lt_one.trans_le hK).ne' (h.trans (by ring))

/-- For $K \ge 1$, `spatialStretchEquiv K` on $\mathbb{R}^3$ has maximal dilatation $K^2$. -/
@[simp] theorem maxDilatation_spatialStretchEquiv {K : ℝ} (hK : 1 ≤ K) :
    (spatialStretchEquiv K (zero_lt_one.trans_le hK)).maxDilatation = K ^ 2 := by
  rw [maxDilatation_def, outerDilatation_spatialStretchEquiv hK,
    innerDilatation_spatialStretchEquiv hK, max_eq_left (by nlinarith)]

/-- For $K > 1$, `spatialStretchEquiv K` separates outer and inner dilatations ($H_O \ne H_I$). -/
theorem outerDilatation_ne_innerDilatation_spatialStretchEquiv {K : ℝ} (hK : 1 < K) :
    (spatialStretchEquiv K (zero_lt_one.trans hK)).outerDilatation ≠
      (spatialStretchEquiv K (zero_lt_one.trans hK)).innerDilatation := by
  rw [outerDilatation_spatialStretchEquiv hK.le, innerDilatation_spatialStretchEquiv hK.le]
  nlinarith

/-- Biaxial spatial stretch $(x_0, x_1, x_2) \mapsto (K x_0, K x_1, x_2)$ on $\mathbb{R}^3$. -/
noncomputable def spatialBiaxialStretchEquiv (K : ℝ) (hK : 0 < K) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  diagEquiv ![K, K, 1] fun i ↦ by fin_cases i <;> simp [hK.ne']

/-- Coordinate evaluation of `ContinuousLinearEquiv.spatialBiaxialStretchEquiv`. -/
@[simp] theorem spatialBiaxialStretchEquiv_apply (K : ℝ) (hK : 0 < K)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    spatialBiaxialStretchEquiv K hK x i = ![K, K, 1] i * x i := by rfl

/-- Coordinate evaluation of the inverse of `ContinuousLinearEquiv.spatialBiaxialStretchEquiv`. -/
@[simp] theorem spatialBiaxialStretchEquiv_symm_apply (K : ℝ) (hK : 0 < K)
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (spatialBiaxialStretchEquiv K hK).symm y i = (![K, K, 1] i)⁻¹ * y i := by rfl

private lemma pos_spatialBiaxialStretch {K : ℝ} (hK : 1 ≤ K) (i : Fin 3) :
    0 < (![K, K, 1] : Fin 3 → ℝ) i := by fin_cases i <;> simp [zero_lt_one.trans_le hK]

private lemma antitone_spatialBiaxialStretch {K : ℝ} (hK : 1 ≤ K) :
    Antitone (![K, K, 1] : Fin 3 → ℝ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

/-- For $K \ge 1$, `spatialBiaxialStretchEquiv K` on $\mathbb{R}^3$ has inner dilatation $K^2$. -/
@[simp] theorem innerDilatation_spatialBiaxialStretchEquiv {K : ℝ} (hK : 1 ≤ K) :
    (spatialBiaxialStretchEquiv K (zero_lt_one.trans_le hK)).innerDilatation = K ^ 2 :=
  (innerDilatation_diagEquiv ![K, K, 1] (pos_spatialBiaxialStretch hK)
    (antitone_spatialBiaxialStretch hK) rfl).trans (by rw [Fin.prod_univ_three]; simp [sq])

/-- For $K \ge 1$, `spatialBiaxialStretchEquiv K` on $\mathbb{R}^3$ has linear dilatation $K$. -/
@[simp] theorem linearDilatation_spatialBiaxialStretchEquiv {K : ℝ} (hK : 1 ≤ K) :
    (spatialBiaxialStretchEquiv K (zero_lt_one.trans_le hK)).linearDilatation = K :=
  linearDilatation_diagEquiv _ (pos_spatialBiaxialStretch hK) (antitone_spatialBiaxialStretch hK)
    rfl

/-- For $K \ge 1$, `spatialBiaxialStretchEquiv K` on $\mathbb{R}^3$ has outer dilatation $K$. -/
@[simp] theorem outerDilatation_spatialBiaxialStretchEquiv {K : ℝ} (hK : 1 ≤ K) :
    (spatialBiaxialStretchEquiv K (zero_lt_one.trans_le hK)).outerDilatation = K := by
  have h :=
    (spatialBiaxialStretchEquiv K (zero_lt_one.trans_le hK)).outerDilatation_mul_innerDilatation
  rw [innerDilatation_spatialBiaxialStretchEquiv hK, linearDilatation_spatialBiaxialStretchEquiv hK,
    finrank_euclideanSpace_fin] at h
  exact mul_right_cancel₀ (pow_ne_zero 2 (zero_lt_one.trans_le hK).ne') (h.trans (by ring))

/-- For $K \ge 1$, `spatialBiaxialStretchEquiv K` on $\mathbb{R}^3$ has maximal dilatation $K^2$. -/
@[simp] theorem maxDilatation_spatialBiaxialStretchEquiv {K : ℝ} (hK : 1 ≤ K) :
    (spatialBiaxialStretchEquiv K (zero_lt_one.trans_le hK)).maxDilatation = K ^ 2 := by
  rw [maxDilatation_def, outerDilatation_spatialBiaxialStretchEquiv hK,
    innerDilatation_spatialBiaxialStretchEquiv hK, max_eq_right (by nlinarith)]

/-- For $K > 1$, `spatialBiaxialStretchEquiv K` separates inner and outer dilatations. -/
theorem innerDilatation_ne_outerDilatation_spatialBiaxialStretchEquiv {K : ℝ} (hK : 1 < K) :
    (spatialBiaxialStretchEquiv K (zero_lt_one.trans hK)).innerDilatation ≠
      (spatialBiaxialStretchEquiv K (zero_lt_one.trans hK)).outerDilatation := by
  rw [innerDilatation_spatialBiaxialStretchEquiv hK.le,
    outerDilatation_spatialBiaxialStretchEquiv hK.le]; nlinarith
end AnisotropicWitnesses

end ContinuousLinearEquiv

namespace EuclideanGeometry

section InversionConformality
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Away from the center, `inversionFDerivEquiv` scales norms uniformly by $(R / d(z, c))^2$. -/
@[simp] theorem norm_inversionFDerivEquiv_apply
    (c z : V) (R : ℝ) (hR : R ≠ 0) (hz : z ≠ c) (u : V) :
    ‖inversionFDerivEquiv c z R hR hz u‖ = (R / dist z c) ^ 2 * ‖u‖ := by
  have hs : 0 < (R / dist z c) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hR (dist_ne_zero.mpr hz))
  have hfderiv : (inversionFDerivEquiv c z R hR hz : V →L[ℝ] V) = fderiv ℝ (inversion c R) z :=
    (hasFDerivAt_inversionFDerivEquiv c z R hR hz).fderiv.symm
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hs.le (norm_nonneg u))).mp ?_
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ ((inversionFDerivEquiv c z R hR hz : V →L[ℝ] V) u)
    ((inversionFDerivEquiv c z R hR hz : V →L[ℝ] V) u) = _
  rw [hfderiv, inner_fderiv_inversion, real_inner_self_eq_norm_sq]; ring

/-- Away from the center, `inversionFDerivEquiv` is a conformal linear map. -/
theorem isConformalMap_inversionFDerivEquiv (c z : V) (R : ℝ) (hR : R ≠ 0) (hz : z ≠ c) :
    IsConformalMap (inversionFDerivEquiv c z R hR hz : V →L[ℝ] V) :=
  (ContinuousLinearEquiv.isConformalMap_coe_iff_exists_pos_norm_eq _).mpr
    ⟨(R / dist z c) ^ 2, sq_pos_of_ne_zero (div_ne_zero hR (dist_ne_zero.mpr hz)),
      norm_inversionFDerivEquiv_apply c z R hR hz⟩

/-- Away from the center, `inversionFDerivEquiv` has linear dilatation $1$. -/
@[simp] theorem linearDilatation_inversionFDerivEquiv (c z : V) (R : ℝ) (hR : R ≠ 0) (hz : z ≠ c) :
    (inversionFDerivEquiv c z R hR hz).linearDilatation = 1 := by
  have : Nontrivial V := ⟨⟨z, c, hz⟩⟩
  exact (ContinuousLinearEquiv.linearDilatation_eq_one_iff_exists_pos_norm_eq _).mpr
    ⟨(R / dist z c) ^ 2, sq_pos_of_ne_zero (div_ne_zero hR (dist_ne_zero.mpr hz)),
      norm_inversionFDerivEquiv_apply c z R hR hz⟩

variable [FiniteDimensional ℝ V]

/-- Away from the center, `inversionFDerivEquiv` is conformal: its maximal dilatation equals $1$. -/
@[simp] theorem maxDilatation_inversionFDerivEquiv (c z : V) (R : ℝ) (hR : R ≠ 0) (hz : z ≠ c) :
    (inversionFDerivEquiv c z R hR hz).maxDilatation = 1 := by
  have : Nontrivial V := ⟨⟨z, c, hz⟩⟩
  exact (ContinuousLinearEquiv.isConformalMap_iff_maxDilatation_eq_one _).mp
    (isConformalMap_inversionFDerivEquiv c z R hR hz)

/-- Away from the center, `inversionFDerivEquiv` has outer dilatation $1$. -/
@[simp] theorem outerDilatation_inversionFDerivEquiv (c z : V) (R : ℝ) (hR : R ≠ 0) (hz : z ≠ c) :
    (inversionFDerivEquiv c z R hR hz).outerDilatation = 1 :=
  le_antisymm ((le_max_left _ _).trans ((inversionFDerivEquiv c z R hR hz).maxDilatation_def ▸
    (maxDilatation_inversionFDerivEquiv c z R hR hz).le))
    (inversionFDerivEquiv c z R hR hz).one_le_outerDilatation

/-- Away from the center, `inversionFDerivEquiv` has inner dilatation $1$. -/
@[simp] theorem innerDilatation_inversionFDerivEquiv (c z : V) (R : ℝ) (hR : R ≠ 0) (hz : z ≠ c) :
    (inversionFDerivEquiv c z R hR hz).innerDilatation = 1 :=
  le_antisymm ((le_max_right _ _).trans ((inversionFDerivEquiv c z R hR hz).maxDilatation_def ▸
    (maxDilatation_inversionFDerivEquiv c z R hR hz).le))
    (inversionFDerivEquiv c z R hR hz).one_le_innerDilatation
end InversionConformality

end EuclideanGeometry
