/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticLef.SemiclassicalBounds
public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticSymbol
public import TauCeti.Analysis.Pseudodifferential.Symbol.CutoffInverse
public import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Semiclassical Symbol Calculus and Globally Elliptic Principal Inverse

This file builds the exact finite semiclassical Leibniz rule for iterated coordinate derivatives
on Schwartz space, the nested smooth chart cutoffs `κ₀, κ₁`, the globally elliptic extension
`a₀(y, ξ) = I + κ₁(y) p_{i, 2d}(y, ξ) + (1 - κ₁(y)) ‖ξ‖^{2d} I` of the principal symbol
of `I + L_i`, its global uniform inverse `g(y, ξ) = a₀(y, ξ)⁻¹` with `g(y, 0) = I`, and
pointwise symbol composition powers `symPow`.

## Main results

* `TauCeti.exists_smooth_cutoff_between`, `TauCeti.exists_nested_chart_cutoffs`: nested smooth
  compactly supported cutoffs `κ₀, κ₁` separating `tsupport (A.chartWeight i)` from the
  boundary of `{y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1}`.
* `TauCeti.semiDerivSym`, `TauCeti.iterCoordDerivOp_quantizeUniformCLM_scaleFreq`: exact finite
  semiclassical Leibniz expansion of `(ε ∂)^l (Op(b_ε) u)` on Schwartz space, with open-set
  locality `TauCeti.semiDerivSym_congr_on_isOpen`.
* `TauCeti.localExtPrincipal`, `TauCeti.localExtPrincipalInv`: globally elliptic principal symbol
  `a₀` and its global uniform inverse `g = a₀⁻¹` with `g(y, 0) = I`.
* `TauCeti.symPow`: pointwise `M`-fold composition power of endomorphism-valued symbols.
-/

open MeasureTheory Filter Topology Metric ContinuousLinearMap Bundle
open scoped Manifold ContDiff FourierTransform SchwartzMap RealInnerProductSpace LineDeriv

namespace TauCeti

open PaperLib.Geometry.IndexTheory

public section

noncomputable section

/-! ### Part 1: Nested smooth cutoffs and symbol-class sum/support helpers -/

section CutoffsAndHelpers

variable {n : ℕ} {V W U' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U'] [NormedSpace ℂ U']

/-- A finite sum of uniform symbols is uniform. -/
theorem isUniform_sum {ι : Type*} {m : ℝ} (s : Finset ι) (a : ι → Symbol n V W m)
    (ha : ∀ i ∈ s, (a i).IsUniform) : (∑ i ∈ s, a i).IsUniform := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Symbol.isUniform_zero (n := n) (V := V) (W := W) (m := m)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))

/-- A finite sum of compactly spatially supported symbols has compact spatial support. -/
theorem hasCompactSpatialSupport_sum {ι : Type*} {m : ℝ} (s : Finset ι)
    (a : ι → Symbol n V W m) (ha : ∀ i ∈ s, (a i).HasCompactSpatialSupport) :
    (∑ i ∈ s, a i).HasCompactSpatialSupport := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Symbol.hasCompactSpatialSupport_zero (n := n) (V := V) (W := W) (m := m)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))

/-- A smooth compactly supported spatial scalar function defines a symbol of order `0` with
compact spatial support. -/
def ofSpatialScalar (κ : CoordinateSpace n → ℝ) (hκ : ContDiff ℝ ∞ κ) :
    Symbol n V V 0 :=
  Symbol.ofSpatial (fun y ↦ ((κ y : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V)
    ((Complex.ofRealCLM.contDiff.comp hκ).smul contDiff_const)

@[simp]
theorem coefficient_ofSpatialScalar (κ : CoordinateSpace n → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (ofSpatialScalar (V := V) κ hκ).coefficient p =
      ((κ p.1 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V :=
  Symbol.coefficient_ofSpatial _ _ p

theorem hasCompactSpatialSupport_ofSpatialScalar {κ : CoordinateSpace n → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hcs : HasCompactSupport κ) :
    (ofSpatialScalar (V := V) κ hκ).HasCompactSpatialSupport := by
  rw [Symbol.hasCompactSpatialSupport_iff]
  refine ⟨tsupport κ, hcs, fun y hy _ ↦ ?_⟩
  simp [image_eq_zero_of_notMem_tsupport hy]

theorem isUniform_ofSpatialScalar {κ : CoordinateSpace n → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hcs : HasCompactSupport κ) :
    (ofSpatialScalar (V := V) κ hκ).IsUniform :=
  (hasCompactSpatialSupport_ofSpatialScalar hκ hcs).isUniform

theorem isUniform_ofSpatialScalar_one_sub {κ : CoordinateSpace n → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hcs : HasCompactSupport κ) :
    (ofSpatialScalar (V := V) (fun y ↦ 1 - κ y) (contDiff_const.sub hκ)).IsUniform := by
  have heq : ofSpatialScalar (V := V) (fun y ↦ 1 - κ y) (contDiff_const.sub hκ) =
      Symbol.const (ContinuousLinearMap.id ℂ V) +
        (-1 : ℂ) • ofSpatialScalar (V := V) κ hκ := by
    apply Symbol.ext
    funext ⟨x, ξ⟩
    rw [coefficient_ofSpatialScalar, Symbol.coefficient_add, Pi.add_apply,
      Symbol.coefficient_const, Symbol.coefficient_smul, Pi.smul_apply,
      coefficient_ofSpatialScalar, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul,
      neg_one_smul, sub_eq_add_neg]
  rw [heq]
  exact (Symbol.isUniform_const _).add ((isUniform_ofSpatialScalar hκ hcs).smul (-1))

/-- Smooth compactly supported cutoff `κ : CoordinateSpace n → ℝ` with values in `[0, 1]`,
identically `1` near a compact set `K`, and `tsupport κ ⊆ U` for an open set `U ⊇ K`. -/
theorem exists_smooth_cutoff_between {K U : Set (CoordinateSpace n)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ κ : CoordinateSpace n → ℝ,
      ContDiff ℝ ∞ κ ∧
      (∀ y, κ y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᶠ y in 𝓝ˢ K, κ y = 1) ∧
      HasCompactSupport κ ∧
      tsupport κ ⊆ U := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : CoordinateSpace n)
  let U' : Set (CoordinateSpace n) := U ∩ ball 0 (max R 1)
  have hU' : IsOpen U' := hU.inter isOpen_ball
  have hKU' : K ⊆ U' := fun y hy ↦
    ⟨hKU hy, ball_subset_ball (le_max_left R 1) (hKR hy)⟩
  obtain ⟨κ, h0, h1, hIcc⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
      𝓘(ℝ, CoordinateSpace n) hU'.isClosed_compl hK.isClosed
      (Set.disjoint_compl_left_iff_subset.mpr hKU')
  have hts_U' : tsupport (κ : CoordinateSpace n → ℝ) ⊆ U' := fun y hy ↦ by
    by_contra hnot
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      ((eventually_nhdsSet_iff_forall.mp h0) y hnot)) hy
  have hcs : HasCompactSupport (κ : CoordinateSpace n → ℝ) :=
    (isCompact_closedBall (0 : CoordinateSpace n) (max R 1)).of_isClosed_subset
      (isClosed_tsupport _) (hts_U'.trans (Set.inter_subset_right.trans ball_subset_closedBall))
  exact ⟨κ, contMDiff_iff_contDiff.mp κ.contMDiff, hIcc, h1, hcs,
    hts_U'.trans Set.inter_subset_left⟩

/-- Nested smooth compactly supported cutoffs `κ₀, κ₁` in chart `i` of a fixed-point atlas:
`tsupport (A.chartWeight i) ⊆ interior {κ₀ = 1}`, `tsupport κ₀ ⊆ interior {κ₁ = 1}`,
and `tsupport κ₁ ⊆ {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1}`. -/
theorem exists_nested_chart_cutoffs {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
    {f : M → M} {U : M → Set M} (A : FixedPtAtlas I f U) (i : Fin A.m) :
    ∃ κ₀ κ₁ : CoordinateSpace (Module.finrank ℝ E) → ℝ,
      ContDiff ℝ ∞ κ₀ ∧
      (∀ y, κ₀ y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᶠ y in 𝓝ˢ (tsupport (A.chartWeight i)), κ₀ y = 1) ∧
      HasCompactSupport κ₀ ∧
      ContDiff ℝ ∞ κ₁ ∧
      (∀ y, κ₁ y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᶠ y in 𝓝ˢ (tsupport κ₀), κ₁ y = 1) ∧
      HasCompactSupport κ₁ ∧
      tsupport κ₁ ⊆ {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1} := by
  obtain ⟨κ_eta, hκ_sm, -, hκ_one, hκ_ts⟩ := exists_chartWeight_eta_cutoff A i
  let W_open : Set (CoordinateSpace (Module.finrank ℝ E)) :=
    interior {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1}
  have hcw_sub : tsupport (A.chartWeight i) ⊆ W_open := fun y hy ↦ by
    have h1 : ∀ᶠ z in 𝓝 y, κ_eta z = 1 := (eventually_nhdsSet_iff_forall.mp hκ_one) y hy
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [h1] with z hz
    exact hκ_ts (subset_tsupport κ_eta (show κ_eta z ≠ 0 by rw [hz]; exact one_ne_zero))
  have hcw_comp : IsCompact (tsupport (A.chartWeight i)) :=
    (isCompact_closedBall (0 : CoordinateSpace (Module.finrank ℝ E))
      (A.radius i)).of_isClosed_subset (isClosed_tsupport _)
      ((A.tsupport_chartWeight_subset i).trans ball_subset_closedBall)
  obtain ⟨κ₀, hκ₀_sm, hκ₀_Icc, hκ₀_one, hκ₀_cs, hκ₀_sub⟩ :=
    exists_smooth_cutoff_between hcw_comp isOpen_interior hcw_sub
  obtain ⟨κ₁, hκ₁_sm, hκ₁_Icc, hκ₁_one, hκ₁_cs, hκ₁_sub⟩ :=
    exists_smooth_cutoff_between hκ₀_cs isOpen_interior hκ₀_sub
  exact ⟨κ₀, κ₁, hκ₀_sm, hκ₀_Icc, hκ₀_one, hκ₀_cs, hκ₁_sm, hκ₁_Icc, hκ₁_one,
    hκ₁_cs, hκ₁_sub.trans interior_subset⟩

end CutoffsAndHelpers

/-! ### Part 2: Exact semiclassical Leibniz rule for coordinate derivatives -/

section SemiDerivSym

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Single coordinate derivative `∂_{e_j}` as a continuous linear map on Schwartz space. -/
def coordDerivOp (j : Fin n) :
    𝓢(CoordinateSpace n, V) →L[ℂ] 𝓢(CoordinateSpace n, V) :=
  LineDeriv.lineDerivOpCLM ℂ 𝓢(CoordinateSpace n, V) (EuclideanSpace.single j (1 : ℝ))

@[simp]
theorem coordDerivOp_apply (j : Fin n) (u : 𝓢(CoordinateSpace n, V)) :
    coordDerivOp j u = ∂_{EuclideanSpace.single j (1 : ℝ)} u := by
  dsimp only [coordDerivOp]
  rfl

/-- Iterated coordinate derivative `∂^{l}` along a list `l : List (Fin n)` on Schwartz space. -/
def iterCoordDerivOp :
    List (Fin n) → (𝓢(CoordinateSpace n, V) →L[ℂ] 𝓢(CoordinateSpace n, V))
  | [] => ContinuousLinearMap.id ℂ _
  | j :: rest => coordDerivOp j ∘L iterCoordDerivOp rest

@[simp]
theorem iterCoordDerivOp_nil :
    iterCoordDerivOp (n := n) (V := V) [] = ContinuousLinearMap.id ℂ _ := by
  dsimp only [iterCoordDerivOp]

@[simp]
theorem iterCoordDerivOp_cons (j : Fin n) (rest : List (Fin n)) :
    iterCoordDerivOp (V := V) (j :: rest) = coordDerivOp j ∘L iterCoordDerivOp rest := by
  dsimp only [iterCoordDerivOp]

/-- `iterCoordDerivOp` along any list `l` matches `LineDeriv.iteratedLineDerivOp`. -/
theorem iterCoordDerivOp_eq_iteratedLineDerivOp (l : List (Fin n))
    (u : 𝓢(CoordinateSpace n, V)) :
    iterCoordDerivOp l u =
      ∂^{fun t : Fin l.length ↦ EuclideanSpace.single (l.get t) (1 : ℝ)} u := by
  induction l with
  | nil =>
    rw [iterCoordDerivOp_nil, ContinuousLinearMap.id_apply,
      LineDeriv.iteratedLineDerivOp_fin_zero]
  | cons j rest ih =>
    rw [iterCoordDerivOp_cons, comp_apply, coordDerivOp_apply, ih,
      LineDeriv.iteratedLineDerivOp_succ_left]
    rfl

theorem iterCoordDerivOp_multiIndexList (α : Fin n → ℕ) (u : 𝓢(CoordinateSpace n, V)) :
    iterCoordDerivOp (multiIndexList α) u = ∂^{multiIndexDirs α} u :=
  iterCoordDerivOp_eq_iteratedLineDerivOp (multiIndexList α) u

/-- The order-`1` symbol `i ξ_j • id` whose quantization is `+∂_j`. -/
def derivFactorSym (j : Fin n) : Symbol n V V 1 :=
  (Complex.I : ℂ) • Symbol.ofInner (EuclideanSpace.single j (1 : ℝ))

@[simp]
theorem coefficient_derivFactorSym (j : Fin n) (p : CoordinateSpace n × CoordinateSpace n) :
    (derivFactorSym (V := V) j).coefficient p =
      (Complex.I * (⟪p.2, EuclideanSpace.single j (1 : ℝ)⟫ : ℂ)) •
        ContinuousLinearMap.id ℂ V := by
  simp only [derivFactorSym, Symbol.coefficient_smul, Pi.smul_apply, Symbol.coefficient_ofInner,
    smul_smul]

theorem isUniform_derivFactorSym (j : Fin n) : (derivFactorSym (V := V) j).IsUniform :=
  (Symbol.isUniform_ofInner (EuclideanSpace.single j (1 : ℝ))).smul Complex.I

/-- **Single-step semiclassical Leibniz rule**:
`ε ∂_j (Op(b_ε) u) = Op((i ξ_j b)_ε) u + ε Op((∂_{x_j} b)_ε) u`. -/
theorem coordDerivOp_quantizeUniformCLM_scaleFreq {m : ℝ}
    (b : Symbol n V W m) (hb : b.IsUniform) (j : Fin n) {ε : ℝ} (hε : 0 < ε)
    (u : 𝓢(CoordinateSpace n, V)) :
    (ε : ℂ) • coordDerivOp j
        (Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u) =
      Symbol.quantizeUniformCLM (((derivFactorSym j).comp b).scaleFreq hε)
          (((isUniform_derivFactorSym j).comp hb).scaleFreq hε) u +
        (ε : ℂ) • Symbol.quantizeUniformCLM ((Symbol.spatialDeriv j b).scaleFreq hε)
          ((hb.spatialDeriv j).scaleFreq hε) u := by
  rw [coordDerivOp_apply, Symbol.lineDerivOp_quantizeUniformCLM, smul_add]
  congr 1
  · ext x
    simp only [smul_apply, Symbol.quantizeUniformCLM_apply, quantizeSchwartzValue_def,
      Symbol.coefficient_scaleFreq, Symbol.coefficient_comp, coefficient_derivFactorSym,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    dsimp only
    have hF : 𝓕 (∂_{EuclideanSpace.single j (1 : ℝ)} u) ζ =
        (Complex.I *
          ((⟪(2 * Real.pi) • ζ, EuclideanSpace.single j (1 : ℝ)⟫ : ℝ) : ℂ)) •
          𝓕 u ζ := by
      rw [SchwartzMap.fourier_lineDerivOp_apply, real_inner_smul_left]
      congr 1
      push_cast
      ring
    rw [hF, map_smul, smul_comm (𝐞 ⟪ζ, x⟫), smul_smul, smul_comm _ (𝐞 ⟪ζ, x⟫)]
    congr 1
    congr 1
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    push_cast
    ring
  · congr 1
    ext x
    simp only [Symbol.quantizeUniformCLM_apply, Symbol.spatialDeriv_scaleFreq]

/-- Recursive symbol coefficients in the exact semiclassical Leibniz expansion of
`(ε ∂)^l (Op(b_ε) u) = ∑_{r=0}^{|l|} ε^r Op((semiDerivSym l r b)_ε) u`. -/
def semiDerivSym {m : ℝ} :
    (l : List (Fin n)) → (r : ℕ) → Symbol n V W m →
      Symbol n V W (m + (l.length : ℝ) - (r : ℝ))
  | [], 0, b => Symbol.inclusion (by simp) b
  | [], _ + 1, _ => 0
  | j :: rest, 0, b =>
      Symbol.inclusion (by simp only [List.length_cons]; push_cast; linarith)
        ((derivFactorSym j).comp (semiDerivSym rest 0 b))
  | j :: rest, r + 1, b =>
      Symbol.inclusion (by simp only [List.length_cons]; push_cast; linarith)
        ((derivFactorSym j).comp (semiDerivSym rest (r + 1) b)) +
      Symbol.inclusion (by simp only [List.length_cons]; push_cast; linarith)
        (Symbol.spatialDeriv j (semiDerivSym rest r b))

theorem semiDerivSym_eq_zero_of_lt {m : ℝ} (l : List (Fin n)) {r : ℕ} (hr : l.length < r)
    (b : Symbol n V W m) : semiDerivSym l r b = 0 := by
  induction l generalizing r with
  | nil =>
    cases r with
    | zero => omega
    | succ r => rfl
  | cons j rest ih =>
    cases r with
    | zero => simp at hr
    | succ r =>
      have hr1 : rest.length < r + 1 := by simp at hr; omega
      have hr2 : rest.length < r := by simp at hr; omega
      simp only [semiDerivSym, ih hr1, ih hr2, Symbol.comp_zero, map_zero, add_zero]

theorem coefficient_semiDerivSym_zero {m : ℝ} (l : List (Fin n)) (b : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (semiDerivSym l 0 b).coefficient p =
      (l.map fun j ↦ Complex.I * (⟪p.2, EuclideanSpace.single j (1 : ℝ)⟫ : ℂ)).prod •
        b.coefficient p := by
  induction l with
  | nil => simp [semiDerivSym]
  | cons j rest ih =>
    simp only [semiDerivSym, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
      coefficient_derivFactorSym, ih, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp, List.map_cons,
      List.prod_cons, smul_smul, mul_comm]

theorem semiDerivSym_add {m : ℝ} (l : List (Fin n)) (r : ℕ) (b₁ b₂ : Symbol n V W m) :
    semiDerivSym l r (b₁ + b₂) = semiDerivSym l r b₁ + semiDerivSym l r b₂ := by
  have hsd_add : ∀ {m' : ℝ} (j : Fin n) (a₁ a₂ : Symbol n V W m'),
      Symbol.spatialDeriv j (a₁ + a₂) =
        Symbol.spatialDeriv j a₁ + Symbol.spatialDeriv j a₂ := fun j a₁ a₂ ↦ by
    rw [← Symbol.spatialDerivCLM_apply, ← Symbol.spatialDerivCLM_apply,
      ← Symbol.spatialDerivCLM_apply, map_add]
  induction l generalizing r with
  | nil =>
    cases r with
    | zero => simp [semiDerivSym]
    | succ r => simp [semiDerivSym]
  | cons j rest ih =>
    cases r with
    | zero => simp only [semiDerivSym, ih 0, Symbol.comp_add, map_add]
    | succ r =>
      simp only [semiDerivSym, ih (r + 1), ih r, Symbol.comp_add, hsd_add, map_add]
      abel

theorem semiDerivSym_smul {m : ℝ} (l : List (Fin n)) (r : ℕ) (c : ℂ) (b : Symbol n V W m) :
    semiDerivSym l r (c • b) = c • semiDerivSym l r b := by
  have hsd_smul : ∀ {m' : ℝ} (j : Fin n) (c : ℂ) (a : Symbol n V W m'),
      Symbol.spatialDeriv j (c • a) = c • Symbol.spatialDeriv j a := fun j c a ↦ by
    apply Symbol.ext
    funext ⟨x, ξ⟩
    simp only [Symbol.coefficient_spatialDeriv, Symbol.coefficient_smul, Pi.smul_apply]
    exact congrFun (coordinateDeriv_const_smul [j] (fun y ↦ a.coefficient (y, ξ)) c) x
  induction l generalizing r with
  | nil =>
    cases r with
    | zero => simp [semiDerivSym]
    | succ r => simp [semiDerivSym]
  | cons j rest ih =>
    cases r with
    | zero => simp only [semiDerivSym, ih 0, Symbol.comp_smul, map_smul]
    | succ r =>
      simp only [semiDerivSym, ih (r + 1), ih r, Symbol.comp_smul, hsd_smul, map_smul, smul_add]

theorem semiDerivSym_zero {m : ℝ} (l : List (Fin n)) (r : ℕ) :
    semiDerivSym l r (0 : Symbol n V W m) = 0 := by
  simpa using semiDerivSym_smul l r (0 : ℂ) (0 : Symbol n V W m)

theorem isUniform_semiDerivSym {m : ℝ} {b : Symbol n V W m} (hb : b.IsUniform)
    (l : List (Fin n)) (r : ℕ) : (semiDerivSym l r b).IsUniform := by
  induction l generalizing r with
  | nil =>
    cases r with
    | zero => exact hb.inclusion _
    | succ r => exact Symbol.isUniform_zero
  | cons j rest ih =>
    cases r with
    | zero => exact ((isUniform_derivFactorSym j).comp (ih 0)).inclusion _
    | succ r =>
      exact (((isUniform_derivFactorSym j).comp (ih (r + 1))).inclusion _).add
        (((ih r).spatialDeriv j).inclusion _)

theorem hasCompactSpatialSupport_semiDerivSym {m : ℝ} {b : Symbol n V W m}
    (hb : b.HasCompactSpatialSupport) (l : List (Fin n)) (r : ℕ) :
    (semiDerivSym l r b).HasCompactSpatialSupport := by
  induction l generalizing r with
  | nil =>
    cases r with
    | zero => exact hb.inclusion _
    | succ r => exact Symbol.hasCompactSpatialSupport_zero
  | cons j rest ih =>
    cases r with
    | zero => exact ((ih 0).comp_left (derivFactorSym j)).inclusion _
    | succ r =>
      exact (((ih (r + 1)).comp_left (derivFactorSym j)).inclusion _).add
        (((ih r).spatialDeriv j).inclusion _)

/-- **Open-set locality of `semiDerivSym`**: if `b₁` and `b₂` agree on an open set `U`, then
`semiDerivSym l r b₁` and `semiDerivSym l r b₂` agree on `U`. -/
theorem semiDerivSym_congr_on_isOpen {m : ℝ} {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    {b₁ b₂ : Symbol n V W m}
    (h : ∀ x ∈ U, ∀ ξ, b₁.coefficient (x, ξ) = b₂.coefficient (x, ξ))
    (l : List (Fin n)) (r : ℕ) :
    ∀ x ∈ U, ∀ ξ,
      (semiDerivSym l r b₁).coefficient (x, ξ) =
        (semiDerivSym l r b₂).coefficient (x, ξ) := by
  have hsd : ∀ {m' : ℝ} {a₁ a₂ : Symbol n V W m'},
      (∀ x ∈ U, ∀ ξ, a₁.coefficient (x, ξ) = a₂.coefficient (x, ξ)) →
      ∀ (j : Fin n) (x : CoordinateSpace n), x ∈ U → ∀ ξ,
        (Symbol.spatialDeriv j a₁).coefficient (x, ξ) =
          (Symbol.spatialDeriv j a₂).coefficient (x, ξ) := by
    intro m' a₁ a₂ ha j x hx ξ
    simp only [Symbol.coefficient_spatialDeriv]
    have hev : (fun y ↦ a₁.coefficient (y, ξ)) =ᶠ[𝓝 x]
        (fun y ↦ a₂.coefficient (y, ξ)) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ ha y hy ξ
    exact (hev.coordinateDeriv [j]).eq_of_nhds
  induction l generalizing r with
  | nil =>
    cases r with
    | zero => intro x hx ξ; simpa [semiDerivSym] using h x hx ξ
    | succ r => intro x _ ξ; simp [semiDerivSym]
  | cons j rest ih =>
    cases r with
    | zero =>
      intro x hx ξ
      simp only [semiDerivSym, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
        ih 0 x hx ξ]
    | succ r =>
      intro x hx ξ
      simp only [semiDerivSym, Symbol.coefficient_add, Pi.add_apply, Symbol.coefficient_inclusion,
        Symbol.coefficient_comp, ih (r + 1) x hx ξ, hsd (ih r) j x hx ξ]

/-- **Exact finite semiclassical Leibniz expansion** for iterated coordinate derivatives on
Schwartz space. -/
theorem iterCoordDerivOp_quantizeUniformCLM_scaleFreq {m : ℝ}
    (b : Symbol n V W m) (hb : b.IsUniform) (l : List (Fin n)) {ε : ℝ} (hε : 0 < ε)
    (u : 𝓢(CoordinateSpace n, V)) :
    ((ε : ℂ) ^ l.length) •
        iterCoordDerivOp l (Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u) =
      ∑ r ∈ Finset.range (l.length + 1),
        ((ε : ℂ) ^ r) •
          Symbol.quantizeUniformCLM ((semiDerivSym l r b).scaleFreq hε)
            ((isUniform_semiDerivSym hb l r).scaleFreq hε) u := by
  induction l with
  | nil =>
    simp only [List.length_nil, pow_zero, one_smul, iterCoordDerivOp_nil,
      ContinuousLinearMap.id_apply, zero_add, Finset.range_one, Finset.sum_singleton]
    ext x
    simp [semiDerivSym]
  | cons j rest ih =>
    have hlhs : ((ε : ℂ) ^ (j :: rest).length) •
          iterCoordDerivOp (j :: rest)
            (Symbol.quantizeUniformCLM (b.scaleFreq hε) (hb.scaleFreq hε) u) =
        ∑ r ∈ Finset.range (rest.length + 1),
          ((ε : ℂ) ^ r) •
            Symbol.quantizeUniformCLM
              (((derivFactorSym j).comp (semiDerivSym rest r b)).scaleFreq hε)
              (((isUniform_derivFactorSym j).comp
                (isUniform_semiDerivSym hb rest r)).scaleFreq hε) u +
        ∑ r ∈ Finset.range (rest.length + 1),
          ((ε : ℂ) ^ (r + 1)) •
            Symbol.quantizeUniformCLM
              ((Symbol.spatialDeriv j (semiDerivSym rest r b)).scaleFreq hε)
              (((isUniform_semiDerivSym hb rest r).spatialDeriv j).scaleFreq hε) u := by
      rw [List.length_cons, pow_succ', mul_smul, iterCoordDerivOp_cons, comp_apply,
        ← map_smul (coordDerivOp j), ih, map_sum, Finset.smul_sum]
      simp_rw [map_smul, smul_comm (ε : ℂ) ((ε : ℂ) ^ _),
        coordDerivOp_quantizeUniformCLM_scaleFreq _ (isUniform_semiDerivSym hb rest _) j hε u,
        smul_add, Finset.sum_add_distrib, smul_smul, ← pow_succ]
    rw [hlhs]
    have hterm1 :
        ∑ r ∈ Finset.range (rest.length + 1),
          ((ε : ℂ) ^ r) •
            Symbol.quantizeUniformCLM
              (((derivFactorSym j).comp (semiDerivSym rest r b)).scaleFreq hε)
              (((isUniform_derivFactorSym j).comp
                (isUniform_semiDerivSym hb rest r)).scaleFreq hε) u =
        ∑ r ∈ Finset.range (rest.length + 2),
          ((ε : ℂ) ^ r) •
            Symbol.quantizeUniformCLM
              (((derivFactorSym j).comp (semiDerivSym rest r b)).scaleFreq hε)
              (((isUniform_derivFactorSym j).comp
                (isUniform_semiDerivSym hb rest r)).scaleFreq hε) u := by
      conv_rhs => rw [Finset.sum_range_succ]
      have hzero : semiDerivSym rest (rest.length + 1) b = 0 :=
        semiDerivSym_eq_zero_of_lt rest (Nat.lt_succ_self _) b
      have hq0 : Symbol.quantizeUniformCLM
          (((derivFactorSym j).comp (semiDerivSym rest (rest.length + 1) b)).scaleFreq hε)
          (((isUniform_derivFactorSym j).comp
            (isUniform_semiDerivSym hb rest (rest.length + 1))).scaleFreq hε) u = 0 := by
        ext x
        simp [hzero]
      rw [hq0, smul_zero, add_zero]
    rw [hterm1, Finset.sum_range_succ' (n := rest.length + 1)]
    have hrhs_split :
        ∑ r ∈ Finset.range ((j :: rest).length + 1),
          ((ε : ℂ) ^ r) •
            Symbol.quantizeUniformCLM ((semiDerivSym (j :: rest) r b).scaleFreq hε)
              ((isUniform_semiDerivSym hb (j :: rest) r).scaleFreq hε) u =
        (∑ r ∈ Finset.range (rest.length + 1),
          ((ε : ℂ) ^ (r + 1)) •
            Symbol.quantizeUniformCLM ((semiDerivSym (j :: rest) (r + 1) b).scaleFreq hε)
              ((isUniform_semiDerivSym hb (j :: rest) (r + 1)).scaleFreq hε) u) +
        ((ε : ℂ) ^ 0) •
          Symbol.quantizeUniformCLM ((semiDerivSym (j :: rest) 0 b).scaleFreq hε)
            ((isUniform_semiDerivSym hb (j :: rest) 0).scaleFreq hε) u := by
      exact Finset.sum_range_succ' (n := rest.length + 1) _
    rw [hrhs_split, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← smul_add]
      congr 1
      let a₁ : Symbol n V W (m + ((j :: rest).length : ℝ) - ((r + 1 : ℕ) : ℝ)) :=
        Symbol.inclusion (by simp only [List.length_cons]; push_cast; linarith)
          ((derivFactorSym j).comp (semiDerivSym rest (r + 1) b))
      let a₂ : Symbol n V W (m + ((j :: rest).length : ℝ) - ((r + 1 : ℕ) : ℝ)) :=
        Symbol.inclusion (by simp only [List.length_cons]; push_cast; linarith)
          (Symbol.spatialDeriv j (semiDerivSym rest r b))
      have ha₁ : a₁.IsUniform :=
        ((isUniform_derivFactorSym j).comp (isUniform_semiDerivSym hb rest (r + 1))).inclusion _
      have ha₂ : a₂.IsUniform :=
        ((isUniform_semiDerivSym hb rest r).spatialDeriv j).inclusion _
      have hadd := congrArg
        (fun T : 𝓢(CoordinateSpace n, V) →L[ℂ] 𝓢(CoordinateSpace n, W) ↦ T u)
        (Symbol.quantizeUniformCLM_add (ha₁.scaleFreq hε) (ha₂.scaleFreq hε))
      rw [add_apply] at hadd
      have hscale : (a₁ + a₂).scaleFreq hε = a₁.scaleFreq hε + a₂.scaleFreq hε := by
        apply Symbol.ext
        funext ⟨x, ξ⟩
        simp [Symbol.coefficient_scaleFreq, Symbol.coefficient_add]
      ext x
      have hx := congrArg (fun f : 𝓢(CoordinateSpace n, W) ↦ f x) hadd
      simp only [add_apply, Symbol.quantizeUniformCLM_apply] at hx ⊢
      change _ = quantizeSchwartzValue ((a₁ + a₂).scaleFreq hε).coefficient u x
      rw [hscale, hx]
      simp [a₁, a₂]
    · congr 1
      ext x
      simp [semiDerivSym]

end SemiDerivSym

/-! ### Part 3: Globally elliptic principal symbol `a₀` and its global uniform inverse `g` -/

section ExtendedSymbol

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Coordinate direction list `[f 0, f 0, ..., f (d - 1), f (d - 1)]` of length `2 * d` for the
Euclidean Laplacian power `(-Δ)^d = (-1)^d ∑_f ∂^{lapDirs f}`. -/
def lapDirs {n d : ℕ} (f : Fin d → Fin n) : List (Fin n) :=
  (List.finRange d).flatMap fun t ↦ [f t, f t]

@[simp]
theorem length_lapDirs {n d : ℕ} (f : Fin d → Fin n) : (lapDirs f).length = 2 * d := by
  simp only [lapDirs, List.length_flatMap, List.length_cons, List.length_nil, zero_add,
    List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  ring

/-- The polynomial symbol of `(-Δ)^d` equals `‖ξ‖^{2d}` identically on `ℝⁿ`. -/
theorem sum_prod_lapDirs {n d : ℕ} (ξ : CoordinateSpace n) :
    ((-1 : ℂ) ^ d) * ∑ f : Fin d → Fin n,
        ((lapDirs f).map
          fun j ↦ Complex.I * (⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫ : ℂ)).prod =
      ((‖ξ‖ ^ (2 * d) : ℝ) : ℂ) := by
  have hterm : ∀ f : Fin d → Fin n,
      ((lapDirs f).map
          fun j ↦ Complex.I * (⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫ : ℂ)).prod =
        (-1 : ℂ) ^ d * ∏ t : Fin d, ((ξ.ofLp (f t) : ℝ) : ℂ) ^ 2 := fun f ↦ by
    have hflat : ∀ L : List (Fin d),
        ((L.flatMap fun t ↦ [f t, f t]).map
          fun j ↦ Complex.I * (⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫ : ℂ)).prod =
        (L.map fun t ↦ (-1 : ℂ) * ((ξ.ofLp (f t) : ℝ) : ℂ) ^ 2).prod := fun L ↦ by
      induction L with
      | nil => rfl
      | cons a L ih =>
        rw [List.flatMap_cons, List.map_append, List.prod_append, ih]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
        congr 1
        linear_combination (((ξ.ofLp (f a) : ℝ) : ℂ) ^ 2) * Complex.I_sq
    rw [lapDirs, hflat, ← Fin.prod_univ_def, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
    ← Fintype.sum_pow (fun j : Fin n ↦ ((ξ.ofLp j : ℝ) : ℂ) ^ 2) d]
  have hnorm : ∑ j : Fin n, ((ξ.ofLp j : ℝ) : ℂ) ^ 2 = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]
  rw [hnorm, ← Complex.ofReal_pow, ← pow_mul]

/-- The pure order-`2d` homogeneous polynomial symbol of `L` in chart `i`. -/
def localTopPolySym (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (i : Fin A.m) :
    Symbol (Module.finrank ℝ E) (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
      (EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) ((2 * d : ℕ) : ℝ) :=
  ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (Module.finrank ℝ E))) (d + d)).attach,
    Symbol.inclusion
      (by
        have hlen : (multiIndexList α.1).length = d + d := by
          rw [length_multiIndexList, (Finset.mem_piAntidiag.mp α.2).1]
        rw [hlen]
        push_cast
        linarith)
      ((Symbol.ofSpatial (localCoeffCLM O O L i α.1)
        (contDiff_localCoeffCLM O O L i α.1)).comp
        (semiDerivSym (multiIndexList α.1) 0 (Symbol.const (ContinuousLinearMap.id ℂ _))))

omit [BoundarylessManifold I M] in
theorem coefficient_localTopPolySym (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (i : Fin A.m)
    (p : CoordinateSpace (Module.finrank ℝ E) × CoordinateSpace (Module.finrank ℝ E)) :
    (localTopPolySym O L i).coefficient p =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (Module.finrank ℝ E))) (d + d),
        ((multiIndexList α).map
          fun j ↦ Complex.I * (⟪p.2, EuclideanSpace.single j (1 : ℝ)⟫ : ℂ)).prod •
          localCoeffCLM O O L i α p.1 := by
  rw [localTopPolySym, Symbol.coefficient_sum, Finset.sum_apply,
    ← Finset.sum_attach (s := Finset.piAntidiag Finset.univ (d + d))]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Symbol.coefficient_inclusion, Symbol.coefficient_comp, Symbol.coefficient_ofSpatial,
    coefficient_semiDerivSym_zero, Symbol.coefficient_const, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_id]

omit [BoundarylessManifold I M] in
theorem coefficient_localTopPolySym_eq_principal (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E))
    {ξ : CoordinateSpace (Module.finrank ℝ E)} (hξ : ξ ≠ 0) :
    (localTopPolySym O L i).coefficient (y, ξ) =
      (localOpSymbol O O L i).principal.coefficient (y, ξ) := by
  have hprod_map : ∀ l : List (Fin (Module.finrank ℝ E)),
      (l.map fun j ↦ Complex.I * (⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫ : ℂ)).prod =
        Complex.I ^ l.length *
          ∏ j : Fin (Module.finrank ℝ E), ((ξ.ofLp j : ℝ) : ℂ) ^ (l.count j) := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      rw [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ',
        EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
      have hcnt : ∏ j : Fin (Module.finrank ℝ E),
            ((ξ.ofLp j : ℝ) : ℂ) ^ ((a :: rest).count j) =
          ((ξ.ofLp a : ℝ) : ℂ) *
            ∏ j : Fin (Module.finrank ℝ E), ((ξ.ofLp j : ℝ) : ℂ) ^ (rest.count j) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase Finset.univ
            (fun j ↦ ((ξ.ofLp j : ℝ) : ℂ) ^ (rest.count j)) (Finset.mem_univ a)]
        rw [List.count_cons_self, pow_succ', mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [List.count_cons_of_ne (Ne.symm (Finset.mem_erase.mp hj).1)]
      rw [hcnt]
      ring
  rw [coefficient_localTopPolySym, coefficient_principal_localOpSymbol_of_ne_zero O O L i y hξ]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  congr 1
  have hlen : (multiIndexList α).length = d + d := by
    rw [length_multiIndexList, (Finset.mem_piAntidiag.mp hα).1]
  rw [hprod_map, hlen]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [count_multiIndexList]

omit [BoundarylessManifold I M] in
theorem coefficient_localTopPolySym_zero (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)) :
    (localTopPolySym O L i).coefficient (y, 0) = 0 := by
  rw [coefficient_localTopPolySym]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hne : multiIndexList α ≠ [] := by
    intro h0
    have hlen : (multiIndexList α).length = d + d := by
      rw [length_multiIndexList, (Finset.mem_piAntidiag.mp hα).1]
    rw [h0, List.length_nil] at hlen
    omega
  obtain ⟨j, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
  rw [hcons, List.map_cons, List.prod_cons, inner_zero_left, Complex.ofReal_zero, mul_zero,
    zero_mul, zero_smul]

omit [BoundarylessManifold I M] in
theorem hasCompactSpatialSupport_localTopPolySym (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (i : Fin A.m) : (localTopPolySym O L i).HasCompactSpatialSupport := by
  refine hasCompactSpatialSupport_sum _ _ fun α _ ↦ ?_
  refine (((Symbol.hasCompactSpatialSupport_ofSpatial_iff _).mpr
    (hasCompactSupport_localCoeffCLM O O L i α.1)).comp_right _).inclusion _

/-- The globally elliptic extended principal symbol
`a₀(y, ξ) = I + κ₁(y) p_{i, 2d}(y, ξ) + (1 - κ₁(y)) ‖ξ‖^{2d} I` of order `2d`. -/
def localExtPrincipal (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (i : Fin A.m) (κ₁ : CoordinateSpace (Module.finrank ℝ E) → ℝ)
    (hκ₁ : ContDiff ℝ ∞ κ₁) :
    Symbol (Module.finrank ℝ E) (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
      (EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) ((2 * d : ℕ) : ℝ) :=
  Symbol.inclusion (by positivity : (0 : ℝ) ≤ ((2 * d : ℕ) : ℝ))
      (Symbol.const (ContinuousLinearMap.id ℂ _)) +
    Symbol.inclusion (by norm_num : (0 : ℝ) + ((2 * d : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ))
      ((ofSpatialScalar κ₁ hκ₁).comp (localTopPolySym O L i)) +
    Symbol.inclusion (by norm_num : (0 : ℝ) + ((2 * d : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ))
      ((ofSpatialScalar (fun y ↦ 1 - κ₁ y) (contDiff_const.sub hκ₁)).comp
        (∑ f : Fin d → Fin (Module.finrank ℝ E),
          ((-1 : ℂ) ^ d) •
            Symbol.inclusion (by rw [length_lapDirs]; push_cast; linarith)
              (semiDerivSym (lapDirs f) 0 (Symbol.const (ContinuousLinearMap.id ℂ _)))))

omit [BoundarylessManifold I M] in
theorem isUniform_localExtPrincipal (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (i : Fin A.m) {κ₁ : CoordinateSpace (Module.finrank ℝ E) → ℝ}
    (hκ₁ : ContDiff ℝ ∞ κ₁) (hκ₁_cs : HasCompactSupport κ₁) :
    (localExtPrincipal O L i κ₁ hκ₁).IsUniform := by
  refine (((Symbol.isUniform_const _).inclusion _).add
    (((isUniform_ofSpatialScalar hκ₁ hκ₁_cs).comp
      (hasCompactSpatialSupport_localTopPolySym O L i).isUniform).inclusion _)).add ?_
  refine ((isUniform_ofSpatialScalar_one_sub hκ₁ hκ₁_cs).comp ?_).inclusion _
  refine isUniform_sum Finset.univ _ fun f _ ↦ ?_
  exact ((isUniform_semiDerivSym (Symbol.isUniform_const _) (lapDirs f) 0).inclusion _).smul _

omit [BoundarylessManifold I M] in
theorem coefficient_localExtPrincipal (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (i : Fin A.m) {κ₁ : CoordinateSpace (Module.finrank ℝ E) → ℝ}
    (hκ₁ : ContDiff ℝ ∞ κ₁) (y ξ : CoordinateSpace (Module.finrank ℝ E)) :
    (localExtPrincipal O L i κ₁ hκ₁).coefficient (y, ξ) =
      ContinuousLinearMap.id ℂ _ +
        ((κ₁ y : ℝ) : ℂ) • (localTopPolySym O L i).coefficient (y, ξ) +
        (((1 - κ₁ y) * ‖ξ‖ ^ (2 * d) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ := by
  dsimp only [localExtPrincipal]
  simp only [Symbol.coefficient_add, Pi.add_apply, Symbol.coefficient_inclusion,
    Symbol.coefficient_const, Symbol.coefficient_comp, coefficient_ofSpatialScalar,
    Symbol.coefficient_sum, Finset.sum_apply, Symbol.coefficient_smul, Pi.smul_apply,
    coefficient_semiDerivSym_zero, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
  congr 1
  rw [← Finset.smul_sum, ← Finset.sum_smul, smul_smul, smul_smul, mul_assoc, sum_prod_lapDirs,
    ← Complex.ofReal_mul]

omit [BoundarylessManifold I M] in
@[simp]
theorem coefficient_localExtPrincipal_zero (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (i : Fin A.m) {κ₁ : CoordinateSpace (Module.finrank ℝ E) → ℝ}
    (hκ₁ : ContDiff ℝ ∞ κ₁) (y : CoordinateSpace (Module.finrank ℝ E)) :
    (localExtPrincipal O L i κ₁ hκ₁).coefficient (y, 0) = ContinuousLinearMap.id ℂ _ := by
  rw [coefficient_localExtPrincipal, coefficient_localTopPolySym_zero O hd L i y,
    norm_zero, zero_pow (by omega), mul_zero, Complex.ofReal_zero, smul_zero, zero_smul,
    add_zero, add_zero]

/-- **Global uniform coercivity** of `a₀(y, ξ)` on `ℝⁿ × ℝⁿ`. -/
theorem exists_coercive_localExtPrincipal (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (i : Fin A.m) {κ₁ : CoordinateSpace (Module.finrank ℝ E) → ℝ}
    (hκ₁ : ContDiff ℝ ∞ κ₁) (hκ₁_Icc : ∀ y, κ₁ y ∈ Set.Icc (0 : ℝ) 1)
    (hκ₁_cs : HasCompactSupport κ₁)
    (hκ₁_ts : tsupport κ₁ ⊆ {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1}) :
    ∃ c : ℝ, 0 < c ∧ ∀ (y ξ : CoordinateSpace (Module.finrank ℝ E))
      (v : EuclideanSpace ℂ (Fin (Module.finrank ℝ F))),
      c * (1 + ‖ξ‖ ^ 2) ^ d * ‖v‖ ^ 2 ≤
        (inner ℂ v ((localExtPrincipal O L i κ₁ hκ₁).coefficient (y, ξ) v)).re := by
  let n := Module.finrank ℝ E
  let r := Module.finrank ℝ F
  let S : Set (CoordinateSpace n × CoordinateSpace n × EuclideanSpace ℂ (Fin r)) :=
    tsupport κ₁ ×ˢ
      (sphere (0 : CoordinateSpace n) 1 ×ˢ sphere (0 : EuclideanSpace ℂ (Fin r)) 1)
  have hS_comp : IsCompact S :=
    hκ₁_cs.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  let Φ : CoordinateSpace n × CoordinateSpace n × EuclideanSpace ℂ (Fin r) → ℝ :=
    fun q ↦ (inner ℂ q.2.2 ((localTopPolySym O L i).coefficient (q.1, q.2.1) q.2.2)).re
  have hΦ_cont : Continuous Φ := by
    have hcoeff : Continuous fun q : CoordinateSpace n × CoordinateSpace n ×
        EuclideanSpace ℂ (Fin r) ↦ (localTopPolySym O L i).coefficient (q.1, q.2.1) :=
      (localTopPolySym O L i).contDiff_coefficient.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact Complex.continuous_re.comp
      (continuous_inner.comp ((continuous_snd.comp continuous_snd).prodMk
        (hcoeff.clm_apply (continuous_snd.comp continuous_snd))))
  have hΦ_pos : ∀ q ∈ S, 0 < Φ q := fun ⟨y, ξ₀, w⟩ ⟨hy, hξ₀, hw⟩ ↦ by
    have hy_mem := hκ₁_ts hy
    have hξ₀_ne : ξ₀ ≠ 0 := by
      intro h0
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hξ₀
      exact zero_ne_one hξ₀
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hw
      exact zero_ne_one hw
    dsimp only [Φ]
    rw [coefficient_localTopPolySym_eq_principal O L i y hξ₀_ne]
    exact re_inner_principal_localOpSymbol_pos O L hL_pos i hy_mem.1 hy_mem.2 hξ₀_ne hw_ne
  obtain ⟨c₀, hc₀_pos, hc₀⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ q ∈ S, c₀ ≤ Φ q := by
    by_cases hne : S.Nonempty
    · obtain ⟨q₀, hq₀, hmin⟩ := hS_comp.exists_isMinOn hne hΦ_cont.continuousOn
      exact ⟨Φ q₀, hΦ_pos q₀ hq₀, fun q hq ↦ hmin hq⟩
    · exact ⟨1, zero_lt_one, fun q hq ↦ absurd ⟨q, hq⟩ hne⟩
  let c₁ : ℝ := min 1 c₀
  have hc₁_pos : 0 < c₁ := lt_min zero_lt_one hc₀_pos
  have hhom : ∀ (y ξ : CoordinateSpace n) (v : EuclideanSpace ℂ (Fin r)),
      y ∈ tsupport κ₁ → c₀ * ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2 ≤
        (inner ℂ v ((localTopPolySym O L i).coefficient (y, ξ) v)).re := by
    intro y ξ v hy
    by_cases hξ : ξ = 0
    · rw [hξ, norm_zero, zero_pow (by omega), mul_zero, zero_mul,
        coefficient_localTopPolySym_zero O hd L i y, zero_apply,
        inner_zero_right, Complex.zero_re]
    · by_cases hv : v = 0
      · simp [hv]
      · let ξ₀ : CoordinateSpace n := ‖ξ‖⁻¹ • ξ
        let w : EuclideanSpace ℂ (Fin r) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
        have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hξ₀ : ξ₀ ∈ sphere (0 : CoordinateSpace n) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le),
            inv_mul_cancel₀ hξ_pos.ne']
        have hw : w ∈ sphere (0 : EuclideanSpace ℂ (Fin r)) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
        have hbase := hc₀ (y, ξ₀, w) ⟨hy, hξ₀, hw⟩
        have hdeg : (localTopPolySym O L i).coefficient (y, ξ) =
            ((‖ξ‖ ^ (2 * d) : ℝ) : ℂ) • (localTopPolySym O L i).coefficient (y, ξ₀) := by
          rw [coefficient_localTopPolySym, coefficient_localTopPolySym, Finset.smul_sum]
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          rw [smul_smul]
          congr 1
          have hξ_eq : ξ = ‖ξ‖ • ξ₀ := by
            dsimp only [ξ₀]
            rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
          have hlen : (multiIndexList α).length = 2 * d := by
            rw [length_multiIndexList, (Finset.mem_piAntidiag.mp hα).1]
            ring
          conv_lhs => rw [hξ_eq]
          have hmap : ∀ L : List (Fin n),
              (L.map fun j ↦
                Complex.I * (⟪‖ξ‖ • ξ₀, EuclideanSpace.single j (1 : ℝ)⟫ : ℂ)).prod =
              ((‖ξ‖ ^ L.length : ℝ) : ℂ) *
                (L.map fun j ↦
                  Complex.I * (⟪ξ₀, EuclideanSpace.single j (1 : ℝ)⟫ : ℂ)).prod := by
            intro L
            induction L with
            | nil => simp
            | cons a L ih =>
              rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
                List.length_cons, pow_succ, Complex.ofReal_mul, real_inner_smul_left,
                Complex.ofReal_mul]
              ring
          rw [hmap, hlen]
        have hv_eq : v = ((‖v‖ : ℝ) : ℂ) • w := by
          dsimp only [w]
          rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hv_pos.ne', Complex.ofReal_one,
            one_smul]
        have hre_scale :
            (inner ℂ v ((localTopPolySym O L i).coefficient (y, ξ) v)).re =
              ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2 * Φ (y, ξ₀, w) := by
          conv_lhs => rw [hv_eq, hdeg]
          simp only [smul_apply, map_smul, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal]
          rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            Complex.re_ofReal_mul]
          dsimp only [Φ]
          ring
        rw [hre_scale]
        calc c₀ * ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2
            = ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2 * c₀ := by ring
          _ ≤ ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2 * Φ (y, ξ₀, w) :=
              mul_le_mul_of_nonneg_left hbase (by positivity)
  refine ⟨c₁ / (2 : ℝ) ^ d, by positivity, fun y ξ v ↦ ?_⟩
  have hv_re : (inner ℂ v v).re = ‖v‖ ^ 2 := by
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re]
  rw [coefficient_localExtPrincipal]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right, Complex.add_re,
    Complex.re_ofReal_mul, hv_re]
  have hcomb : c₁ * ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2 ≤
      κ₁ y * (inner ℂ v ((localTopPolySym O L i).coefficient (y, ξ) v)).re +
        (1 - κ₁ y) * ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2 := by
    have h0le : 0 ≤ κ₁ y := (hκ₁_Icc y).1
    have hle1 : κ₁ y ≤ 1 := (hκ₁_Icc y).2
    have h1sub : 0 ≤ 1 - κ₁ y := sub_nonneg.mpr hle1
    rcases eq_or_lt_of_le h0le with hκ0 | hκ_pos
    · rw [← hκ0, zero_mul, zero_add, sub_zero, one_mul]
      have hc1_le : c₁ ≤ 1 := min_le_left 1 c₀
      have hnn : 0 ≤ ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2 := by positivity
      nlinarith
    · have hy_ts : y ∈ tsupport κ₁ := subset_tsupport κ₁ (ne_of_gt hκ_pos)
      have h1 := hhom y ξ v hy_ts
      have hc1_le0 : c₁ ≤ c₀ := min_le_right 1 c₀
      have hc1_le1 : c₁ ≤ 1 := min_le_left 1 c₀
      have hnn : 0 ≤ ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2 := by positivity
      have hpart1 : κ₁ y * (c₁ * ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2) ≤
          κ₁ y * (inner ℂ v ((localTopPolySym O L i).coefficient (y, ξ) v)).re :=
        mul_le_mul_of_nonneg_left (le_trans (by nlinarith) h1) h0le
      have hpart2 : (1 - κ₁ y) * (c₁ * ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2) ≤
          (1 - κ₁ y) * ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2 := by
        calc (1 - κ₁ y) * (c₁ * ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2)
            = c₁ * ((1 - κ₁ y) * (‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2)) := by ring
          _ ≤ 1 * ((1 - κ₁ y) * (‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right hc1_le1 (mul_nonneg h1sub hnn)
          _ = (1 - κ₁ y) * ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2 := by ring
      linarith
  have hpow_ineq : (1 + ‖ξ‖ ^ 2) ^ d ≤ (2 : ℝ) ^ d * (1 + ‖ξ‖ ^ (2 * d)) := by
    have hmax : 1 + ‖ξ‖ ^ 2 ≤ 2 * max (1 : ℝ) (‖ξ‖ ^ 2) := by
      have h1 : (1 : ℝ) ≤ max 1 (‖ξ‖ ^ 2) := le_max_left _ _
      have h2 : ‖ξ‖ ^ 2 ≤ max 1 (‖ξ‖ ^ 2) := le_max_right _ _
      linarith
    have h1 : (1 + ‖ξ‖ ^ 2) ^ d ≤ (2 * max (1 : ℝ) (‖ξ‖ ^ 2)) ^ d :=
      pow_le_pow_left₀ (by positivity) hmax d
    rw [mul_pow] at h1
    have h2 : (max (1 : ℝ) (‖ξ‖ ^ 2)) ^ d ≤ 1 + ‖ξ‖ ^ (2 * d) := by
      rcases le_total (1 : ℝ) (‖ξ‖ ^ 2) with hle | hle
      · rw [max_eq_right hle, ← pow_mul]
        linarith
      · rw [max_eq_left hle, one_pow]
        have hξnn : 0 ≤ ‖ξ‖ ^ (2 * d) := by positivity
        linarith
    calc (1 + ‖ξ‖ ^ 2) ^ d ≤ 2 ^ d * (max 1 (‖ξ‖ ^ 2)) ^ d := h1
      _ ≤ 2 ^ d * (1 + ‖ξ‖ ^ (2 * d)) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hc1_le1 : c₁ ≤ 1 := min_le_left 1 c₀
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  calc c₁ / (2 : ℝ) ^ d * (1 + ‖ξ‖ ^ 2) ^ d * ‖v‖ ^ 2
      ≤ c₁ / (2 : ℝ) ^ d * ((2 : ℝ) ^ d * (1 + ‖ξ‖ ^ (2 * d))) * ‖v‖ ^ 2 := by
        gcongr
    _ = c₁ * (1 + ‖ξ‖ ^ (2 * d)) * ‖v‖ ^ 2 := by field_simp [h2d_pos.ne']
    _ ≤ ‖v‖ ^ 2 + c₁ * ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
    _ ≤ ‖v‖ ^ 2 +
          κ₁ y * (inner ℂ v ((localTopPolySym O L i).coefficient (y, ξ) v)).re +
          (1 - κ₁ y) * ‖ξ‖ ^ (2 * d) * ‖v‖ ^ 2 := by linarith

/-- Pointwise global invertibility and uniform `⟨ξ⟩^{-2d}` inverse bound for `a₀(y, ξ)`. -/
theorem isInvertible_and_norm_inverse_localExtPrincipal (O : OrthoFrame A F V) {d : ℕ}
    (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (i : Fin A.m) {κ₁ : CoordinateSpace (Module.finrank ℝ E) → ℝ}
    (hκ₁ : ContDiff ℝ ∞ κ₁) (hκ₁_Icc : ∀ y, κ₁ y ∈ Set.Icc (0 : ℝ) 1)
    (hκ₁_cs : HasCompactSupport κ₁)
    (hκ₁_ts : tsupport κ₁ ⊆ {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1}) :
    (∀ y ξ, ((localExtPrincipal O L i κ₁ hκ₁).coefficient (y, ξ)).IsInvertible) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ y ξ,
      ‖((localExtPrincipal O L i κ₁ hκ₁).coefficient (y, ξ)).inverse‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ (-(((2 * d : ℕ) : ℝ)) / 2) := by
  obtain ⟨c, hc_pos, hcoerc⟩ :=
    exists_coercive_localExtPrincipal O hd L hL_pos i hκ₁ hκ₁_Icc hκ₁_cs hκ₁_ts
  have hlower : ∀ y ξ v,
      c * (1 + ‖ξ‖ ^ 2) ^ d * ‖v‖ ≤
        ‖(localExtPrincipal O L i κ₁ hκ₁).coefficient (y, ξ) v‖ := by
    intro y ξ v
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h1 : c * (1 + ‖ξ‖ ^ 2) ^ d * ‖v‖ ^ 2 ≤
          ‖v‖ * ‖(localExtPrincipal O L i κ₁ hκ₁).coefficient (y, ξ) v‖ :=
        (hcoerc y ξ v).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
      nlinarith
  have hinv : ∀ y ξ,
      ((localExtPrincipal O L i κ₁ hκ₁).coefficient (y, ξ)).IsInvertible := by
    intro y ξ
    rw [ContinuousLinearMap.isInvertible_iff_bijective]
    have hinj : Function.Injective
        ((localExtPrincipal O L i κ₁ hκ₁).coefficient (y, ξ)) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h0 := hlower y ξ v
      rw [hv, norm_zero] at h0
      have hw : 0 < c * (1 + ‖ξ‖ ^ 2) ^ d := by positivity
      have hv0 : ‖v‖ ≤ 0 := nonpos_of_mul_nonpos_right h0 hw
      exact norm_eq_zero.mp (le_antisymm hv0 (norm_nonneg v))
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := ((localExtPrincipal O L i κ₁ hκ₁).coefficient (y, ξ)).toLinearMap)).mp hinj⟩
  refine ⟨hinv, c⁻¹, inv_pos.mpr hc_pos, fun y ξ ↦ ?_⟩
  have hrpow :
      (1 + ‖ξ‖ ^ 2) ^ (-(((2 * d : ℕ) : ℝ)) / 2) = ((1 + ‖ξ‖ ^ 2) ^ d)⁻¹ := by
    rw [show -(((2 * d : ℕ) : ℝ)) / 2 = -(d : ℝ) by push_cast; ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [hrpow]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  let v := ((localExtPrincipal O L i κ₁ hκ₁).coefficient (y, ξ)).inverse w
  have hAv : (localExtPrincipal O L i κ₁ hκ₁).coefficient (y, ξ) v = w := by
    dsimp only [v]
    have hcomp := (hinv y ξ).self_comp_inverse
    exact congrArg (fun T : _ →L[ℂ] _ ↦ T w) hcomp
  have hl := hlower y ξ v
  rw [hAv] at hl
  have hw_pos : 0 < c * (1 + ‖ξ‖ ^ 2) ^ d := by positivity
  calc ‖v‖ = (c * (1 + ‖ξ‖ ^ 2) ^ d)⁻¹ * (c * (1 + ‖ξ‖ ^ 2) ^ d * ‖v‖) := by
        field_simp [hw_pos.ne']
    _ ≤ (c * (1 + ‖ξ‖ ^ 2) ^ d)⁻¹ * ‖w‖ := by gcongr
    _ = c⁻¹ * ((1 + ‖ξ‖ ^ 2) ^ d)⁻¹ * ‖w‖ := by rw [mul_inv]

/-- The global uniform inverse symbol `g(y, ξ) = a₀(y, ξ)⁻¹` of order `-2d`. -/
def localExtPrincipalInv (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (i : Fin A.m) {κ₁ : CoordinateSpace (Module.finrank ℝ E) → ℝ}
    (hκ₁ : ContDiff ℝ ∞ κ₁) (hκ₁_Icc : ∀ y, κ₁ y ∈ Set.Icc (0 : ℝ) 1)
    (hκ₁_cs : HasCompactSupport κ₁)
    (hκ₁_ts : tsupport κ₁ ⊆ {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1}) :
    Symbol (Module.finrank ℝ E) (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
      (EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) (-((2 * d : ℕ) : ℝ)) :=
  let a₀ := localExtPrincipal O L i κ₁ hκ₁
  let χ : FrequencyCutoff (CoordinateSpace (Module.finrank ℝ E)) := default
  let hdata := isInvertible_and_norm_inverse_localExtPrincipal O hd L hL_pos i hκ₁ hκ₁_Icc
    hκ₁_cs hκ₁_ts
  let g_high := a₀.cutoffInverse χ 1 (fun y ξ _ ↦ hdata.1 y ξ)
    (fun _ _ ↦ let ⟨C, _, hC⟩ := hdata.2; ⟨C, fun y _ ξ _ ↦ hC y ξ⟩)
  let hinv_cd : ContDiff ℝ ∞ (fun p ↦ (a₀.coefficient p).inverse) :=
    contDiff_iff_contDiffAt.mpr fun p ↦
      (a₀.contDiff_coefficient.contDiffAt).clm_inverse (hdata.1 p.1 p.2)
  let g_low := Symbol.ofBoundedFrequencySupport
    (fun p ↦ (1 - χ p.2) • (a₀.coefficient p).inverse)
    ((contDiff_const.sub (χ.contDiff.comp contDiff_snd)).smul hinv_cd)
    2
    (fun _ ξ hξ ↦ by simp [χ.apply_eq_one_of_two_le_norm hξ])
  g_high + g_low

@[simp]
theorem coefficient_localExtPrincipalInv (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (i : Fin A.m) {κ₁ : CoordinateSpace (Module.finrank ℝ E) → ℝ}
    (hκ₁ : ContDiff ℝ ∞ κ₁) (hκ₁_Icc : ∀ y, κ₁ y ∈ Set.Icc (0 : ℝ) 1)
    (hκ₁_cs : HasCompactSupport κ₁)
    (hκ₁_ts : tsupport κ₁ ⊆ {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1})
    (p : CoordinateSpace (Module.finrank ℝ E) × CoordinateSpace (Module.finrank ℝ E)) :
    (localExtPrincipalInv O hd L hL_pos i hκ₁ hκ₁_Icc hκ₁_cs hκ₁_ts).coefficient p =
      ((localExtPrincipal O L i κ₁ hκ₁).coefficient p).inverse := by
  dsimp only [localExtPrincipalInv]
  rw [Symbol.coefficient_add, Pi.add_apply, Symbol.coefficient_cutoffInverse,
    Symbol.coefficient_ofBoundedFrequencySupport, inv_one, one_smul, ← add_smul,
    add_sub_cancel, one_smul]

theorem coefficient_localExtPrincipal_comp_inv (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (i : Fin A.m) {κ₁ : CoordinateSpace (Module.finrank ℝ E) → ℝ}
    (hκ₁ : ContDiff ℝ ∞ κ₁) (hκ₁_Icc : ∀ y, κ₁ y ∈ Set.Icc (0 : ℝ) 1)
    (hκ₁_cs : HasCompactSupport κ₁)
    (hκ₁_ts : tsupport κ₁ ⊆ {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1})
    (p : CoordinateSpace (Module.finrank ℝ E) × CoordinateSpace (Module.finrank ℝ E)) :
    ((localExtPrincipal O L i κ₁ hκ₁).coefficient p).comp
        ((localExtPrincipalInv O hd L hL_pos i hκ₁ hκ₁_Icc hκ₁_cs hκ₁_ts).coefficient p) =
      ContinuousLinearMap.id ℂ _ := by
  rw [coefficient_localExtPrincipalInv]
  exact ((isInvertible_and_norm_inverse_localExtPrincipal O hd L hL_pos i hκ₁ hκ₁_Icc
    hκ₁_cs hκ₁_ts).1 p.1 p.2).self_comp_inverse

theorem coefficient_localExtPrincipalInv_zero (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (i : Fin A.m) {κ₁ : CoordinateSpace (Module.finrank ℝ E) → ℝ}
    (hκ₁ : ContDiff ℝ ∞ κ₁) (hκ₁_Icc : ∀ y, κ₁ y ∈ Set.Icc (0 : ℝ) 1)
    (hκ₁_cs : HasCompactSupport κ₁)
    (hκ₁_ts : tsupport κ₁ ⊆ {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1})
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    (localExtPrincipalInv O hd L hL_pos i hκ₁ hκ₁_Icc hκ₁_cs hκ₁_ts).coefficient (y, 0) =
      ContinuousLinearMap.id ℂ _ := by
  have h :=
    coefficient_localExtPrincipal_comp_inv O hd L hL_pos i hκ₁ hκ₁_Icc hκ₁_cs hκ₁_ts (y, 0)
  rwa [coefficient_localExtPrincipal_zero O hd L i hκ₁ y, ContinuousLinearMap.id_comp] at h

/-- The global inverse symbol `g = a₀⁻¹` satisfies uniform `S^{-2d}_{1,0}` bounds. -/
theorem isUniform_localExtPrincipalInv (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (i : Fin A.m) {κ₁ : CoordinateSpace (Module.finrank ℝ E) → ℝ}
    (hκ₁ : ContDiff ℝ ∞ κ₁) (hκ₁_Icc : ∀ y, κ₁ y ∈ Set.Icc (0 : ℝ) 1)
    (hκ₁_cs : HasCompactSupport κ₁)
    (hκ₁_ts : tsupport κ₁ ⊆ {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1}) :
    (localExtPrincipalInv O hd L hL_pos i hκ₁ hκ₁_Icc hκ₁_cs hκ₁_ts).IsUniform := by
  dsimp only [localExtPrincipalInv]
  refine Symbol.IsUniform.add ?_ ?_
  · have hdata := isInvertible_and_norm_inverse_localExtPrincipal O hd L hL_pos i hκ₁ hκ₁_Icc
      hκ₁_cs hκ₁_ts
    exact (isUniform_localExtPrincipal O L i hκ₁ hκ₁_cs).cutoffInverse default 1
      (fun y ξ _ ↦ hdata.1 y ξ) _
      (let ⟨C, _, hC⟩ := hdata.2; ⟨C, fun y ξ _ ↦ hC y ξ⟩)
  · -- Low-frequency piece `(1 - χ(ξ)) • a₀(y, ξ)⁻¹` is constant in `y` off `tsupport κ₁`
    -- and vanishes for `‖ξ‖ ≥ 2`.
    let a₀ := localExtPrincipal O L i κ₁ hκ₁
    let χ : FrequencyCutoff (CoordinateSpace (Module.finrank ℝ E)) := default
    let g_fn : CoordinateSpace (Module.finrank ℝ E) × CoordinateSpace (Module.finrank ℝ E) →
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
      fun p ↦ (1 - χ p.2) • (a₀.coefficient p).inverse
    let g_const : CoordinateSpace (Module.finrank ℝ E) →
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
      fun ξ ↦ ((1 - χ ξ) / (1 + ‖ξ‖ ^ (2 * d))) • ContinuousLinearMap.id ℂ _
    have hconst_eq : ∀ y ∉ tsupport κ₁, ∀ ξ, g_fn (y, ξ) = g_const ξ := by
      intro y hy ξ
      have hκ0 : κ₁ y = 0 := image_eq_zero_of_notMem_tsupport hy
      have ha₀_eq : a₀.coefficient (y, ξ) =
          (((1 + ‖ξ‖ ^ (2 * d) : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ _ := by
        dsimp only [a₀]
        rw [coefficient_localExtPrincipal, hκ0, Complex.ofReal_zero, zero_smul, add_zero,
          sub_zero, one_mul, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
      have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ (2 * d) := by positivity
      have hinv_eq : (a₀.coefficient (y, ξ)).inverse =
          (((1 + ‖ξ‖ ^ (2 * d))⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ := by
        have hcomp : (a₀.coefficient (y, ξ)).comp
            ((((1 + ‖ξ‖ ^ (2 * d))⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _) =
            ContinuousLinearMap.id ℂ _ := by
          rw [ha₀_eq, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
            ContinuousLinearMap.id_comp, smul_smul, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
        have hinv := (isInvertible_and_norm_inverse_localExtPrincipal O hd L hL_pos i hκ₁
          hκ₁_Icc hκ₁_cs hκ₁_ts).1 y ξ
        calc (a₀.coefficient (y, ξ)).inverse
            = (a₀.coefficient (y, ξ)).inverse.comp (ContinuousLinearMap.id ℂ _) := by
              rw [ContinuousLinearMap.comp_id]
          _ = (a₀.coefficient (y, ξ)).inverse.comp
                ((a₀.coefficient (y, ξ)).comp
                  ((((1 + ‖ξ‖ ^ (2 * d))⁻¹ : ℝ) : ℂ) •
                    ContinuousLinearMap.id ℂ _)) := by
              rw [hcomp]
          _ = (((a₀.coefficient (y, ξ)).inverse.comp (a₀.coefficient (y, ξ)))).comp
                ((((1 + ‖ξ‖ ^ (2 * d))⁻¹ : ℝ) : ℂ) •
                  ContinuousLinearMap.id ℂ _) := by
              rw [ContinuousLinearMap.comp_assoc]
          _ = (((1 + ‖ξ‖ ^ (2 * d))⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ := by
              rw [hinv.inverse_comp_self, ContinuousLinearMap.id_comp]
      dsimp only [g_fn, g_const]
      rw [hinv_eq, Complex.coe_smul, smul_smul, div_eq_mul_inv]
    have hg_const_cd : ContDiff ℝ ∞ g_const := by
      have hpow :
          ContDiff ℝ ∞ (fun ξ : CoordinateSpace (Module.finrank ℝ E) ↦ ‖ξ‖ ^ (2 * d)) := by
        have hsq : ContDiff ℝ ∞ (fun ξ : CoordinateSpace (Module.finrank ℝ E) ↦ ‖ξ‖ ^ 2) :=
          contDiff_norm_sq ℝ
        simpa only [← pow_mul] using hsq.pow d
      exact (((contDiff_const.sub χ.contDiff).div (contDiff_const.add hpow)
        fun ξ ↦ (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ (2 * d)).ne')).smul contDiff_const
    rw [Symbol.isUniform_iff]
    intro α β
    let K : Set (CoordinateSpace (Module.finrank ℝ E)) := tsupport κ₁
    obtain ⟨C1, hC1_nonneg, hC1⟩ :=
      (Symbol.ofBoundedFrequencySupport (m := -((2 * d : ℕ) : ℝ)) g_fn
        ((contDiff_const.sub (χ.contDiff.comp contDiff_snd)).smul
          (contDiff_iff_contDiffAt.mpr fun p ↦
            (a₀.contDiff_coefficient.contDiffAt).clm_inverse
              ((isInvertible_and_norm_inverse_localExtPrincipal O hd L hL_pos i hκ₁ hκ₁_Icc
                hκ₁_cs hκ₁_ts).1 p.1 p.2)))
        2 (fun _ ξ hξ ↦ by simp [g_fn, χ.apply_eq_one_of_two_le_norm hξ])).exists_bound
        K hκ₁_cs α β
    have hw_cont : Continuous fun ξ : CoordinateSpace (Module.finrank ℝ E) ↦
        (1 + ‖ξ‖ ^ 2) ^ ((-((2 * d : ℕ) : ℝ) - β.length) / 2) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'
    obtain ⟨C2, hC2⟩ :=
      (isCompact_closedBall (0 : CoordinateSpace (Module.finrank ℝ E))
        2).exists_bound_of_continuousOn
        (((hg_const_cd.coordinateDeriv β).continuous.norm.div hw_cont
          fun ξ ↦ (rpow_weight_pos ξ _).ne').continuousOn)
    refine ⟨max C1 (max C2 0), le_trans (le_max_right C2 0) (le_max_right C1 _), fun y ξ ↦ ?_⟩
    by_cases hy : y ∈ K
    · exact (hC1 y hy ξ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_weight_pos ξ _).le)
    · simp only [Symbol.coefficient_ofBoundedFrequencySupport]
      have hev_y : (fun z ↦ coordinateDeriv β (fun η ↦ g_fn (z, η)) ξ) =ᶠ[𝓝 y]
          (fun _ ↦ coordinateDeriv β g_const ξ) := by
        filter_upwards [(isClosed_tsupport κ₁).isOpen_compl.mem_nhds hy] with z hz
        rw [show (fun η ↦ g_fn (z, η)) = g_const from funext (hconst_eq z hz)]
      rw [mixedDeriv_def, (hev_y.coordinateDeriv α).eq_of_nhds]
      cases α with
      | nil =>
        rw [coordinateDeriv_nil]
        rcases le_or_gt ‖ξ‖ 2 with hξ | hξ
        · have hbound := (le_abs_self _).trans
            ((hC2 ξ (mem_closedBall_zero_iff.mpr hξ)).trans
              ((le_max_left C2 0).trans (le_max_right C1 _)))
          rw [Pi.div_apply, div_le_iff₀ (rpow_weight_pos ξ _)] at hbound
          exact hbound
        · have hev_ξ : g_const =ᶠ[𝓝 ξ] 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hξ] with η hη
            simp [g_const, χ.apply_eq_one_of_two_le_norm (le_of_lt hη)]
          rw [(hev_ξ.coordinateDeriv β).eq_of_nhds, coordinateDeriv_zero, Pi.zero_apply,
            norm_zero]
          exact mul_nonneg (le_trans (le_max_right C2 0) (le_max_right C1 _))
            (rpow_weight_pos ξ _).le
      | cons j rest =>
        rw [coordinateDeriv_const _ (List.cons_ne_nil j rest), Pi.zero_apply, norm_zero]
        exact mul_nonneg (le_trans (le_max_right C2 0) (le_max_right C1 _))
          (rpow_weight_pos ξ _).le

end ExtendedSymbol

/-! ### Part 4: Pointwise composition powers of symbols -/

section SymPow

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Pointwise `M`-fold composition power of an endomorphism-valued symbol `a` of order `m`. -/
def symPow {m : ℝ} (a : Symbol n V V m) : (M : ℕ) → Symbol n V V ((M : ℝ) * m)
  | 0 => Symbol.inclusion (by simp) (Symbol.const (ContinuousLinearMap.id ℂ V))
  | M + 1 => Symbol.inclusion (by push_cast; linarith) (a.comp (symPow a M))

@[simp]
theorem coefficient_symPow_zero {m : ℝ} (a : Symbol n V V m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (symPow a 0).coefficient p = ContinuousLinearMap.id ℂ V := by
  simp [symPow]

@[simp]
theorem coefficient_symPow_succ {m : ℝ} (a : Symbol n V V m) (M : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (symPow a (M + 1)).coefficient p = (a.coefficient p).comp ((symPow a M).coefficient p) := by
  simp [symPow]

theorem isUniform_symPow {m : ℝ} {a : Symbol n V V m} (ha : a.IsUniform) (M : ℕ) :
    (symPow a M).IsUniform := by
  induction M with
  | zero => exact (Symbol.isUniform_const _).inclusion _
  | succ M ih => exact (ha.comp ih).inclusion _

theorem coefficient_symPow_comp_symPow {m₁ m₂ : ℝ} (a : Symbol n V V m₁)
    (b : Symbol n V V m₂)
    (h : ∀ p, (a.coefficient p).comp (b.coefficient p) = ContinuousLinearMap.id ℂ V)
    (M : ℕ) (p : CoordinateSpace n × CoordinateSpace n) :
    ((symPow a M).coefficient p).comp ((symPow b M).coefficient p) =
      ContinuousLinearMap.id ℂ V := by
  have hstep : ∀ k : ℕ, ((symPow a (k + 1)).coefficient p).comp (b.coefficient p) =
      (symPow a k).coefficient p := by
    intro k
    induction k with
    | zero =>
      simp only [coefficient_symPow_succ, coefficient_symPow_zero, ContinuousLinearMap.comp_id, h]
    | succ k ih =>
      rw [coefficient_symPow_succ, ContinuousLinearMap.comp_assoc, ih, coefficient_symPow_succ]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [coefficient_symPow_succ (a := b), ← ContinuousLinearMap.comp_assoc, hstep M, ih]

theorem coefficient_symPow_of_eq_id {m : ℝ} (a : Symbol n V V m)
    {p : CoordinateSpace n × CoordinateSpace n}
    (ha : a.coefficient p = ContinuousLinearMap.id ℂ V) (M : ℕ) :
    (symPow a M).coefficient p = ContinuousLinearMap.id ℂ V := by
  induction M with
  | zero => exact coefficient_symPow_zero a p
  | succ M ih => rw [coefficient_symPow_succ, ha, ih, ContinuousLinearMap.id_comp]

end SymPow

end

end

end TauCeti

