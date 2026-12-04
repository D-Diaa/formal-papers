module

public import PaperLib.Analysis.MicrolocalRadialPropagation.DiffeoSobolev
public import TauCeti.Analysis.Pseudodifferential.DifferentialSymbol
public import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Coordinate Differential Operators and Smooth Euclidean Cutoffs

This module defines smooth compactly supported Schwartz cutoffs in `TauCeti.CoordinateSpace d`,
coordinate differential operators `CoordDiffOp d k`, their left-quantized `TauCeti.Symbol`s,
pointwise-conjugate operators `CoordDiffOp.conjOp`, and compact ellipticity/lower-order estimates.

## Main declarations

- `Microlocal.exists_schwartz_cutoff_between`, `Microlocal.exists_complex_schwartz_cutoff_between`
- `Microlocal.spatialScalarSymbol`
- `Microlocal.CoordDiffOp`, `Microlocal.CoordDiffOp.toSymbol`,
  `Microlocal.CoordDiffOp.applySchwartz`
- `Microlocal.CoordDiffOp.principalPoly`, `Microlocal.CoordDiffOp.conjOp`
- `Microlocal.CoordDiffOp.exists_open_elliptic_of_compact`,
  `Microlocal.CoordDiffOp.exists_elliptic_bound_on_compact`
-/

public section

noncomputable section

open MeasureTheory Real Filter Set Topology
open scoped ContDiff SchwartzMap RealInnerProductSpace LineDeriv Manifold

namespace Microlocal

/-! ### Section 1: Smooth Compactly Supported Cutoffs in `CoordinateSpace d` -/

section Cutoffs

variable {d : ℕ}

/-- Between any compact set $K$ and open set $U \supseteq K$ in $\mathbb{R}^d$, there exists a
compactly supported real Schwartz function $\eta \in \mathcal{S}(\mathbb{R}^d, \mathbb{R})$ with
values in $[0, 1]$, $\eta = 1$ on a neighborhood of $K$, and $\mathrm{supp}\eta \subseteq U$.
-/
lemma exists_schwartz_cutoff_between {K U : Set (TauCeti.CoordinateSpace d)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ η : 𝓢(TauCeti.CoordinateSpace d, ℝ),
      HasCompactSupport (η : TauCeti.CoordinateSpace d → ℝ) ∧
      tsupport (η : TauCeti.CoordinateSpace d → ℝ) ⊆ U ∧
      (∀ᶠ x in 𝓝ˢ K, η x = 1) ∧
      ∀ x, η x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : TauCeti.CoordinateSpace d)
  let V : Set (TauCeti.CoordinateSpace d) := U ∩ Metric.ball 0 (max R 1)
  have hV_open : IsOpen V := hU.inter Metric.isOpen_ball
  have hKV : K ⊆ V := fun x hx ↦
    ⟨hKU hx, Metric.ball_subset_ball (le_max_left R 1) (hR hx)⟩
  obtain ⟨W, hW_open, hKW, hW_clos⟩ := normal_exists_closure_subset hK.isClosed hV_open hKV
  have hclos_comp : IsCompact (closure W) :=
    (isCompact_closedBall (0 : TauCeti.CoordinateSpace d) (max R 1)).of_isClosed_subset
      isClosed_closure (hW_clos.trans (inter_subset_right.trans Metric.ball_subset_closedBall))
  obtain ⟨f, h1, h0, hIcc⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ, TauCeti.CoordinateSpace d))
      (n := (⊤ : ℕ∞)) hK.isClosed (hKW.trans (interior_maximal subset_closure hW_open))
  have hf_supp : Function.support (f : TauCeti.CoordinateSpace d → ℝ) ⊆ closure W := by
    intro x hx
    by_contra hnx
    exact hx (h0 x hnx)
  have hf_cs : HasCompactSupport (f : TauCeti.CoordinateSpace d → ℝ) :=
    HasCompactSupport.of_support_subset_isCompact hclos_comp hf_supp
  have hf_sm : ContDiff ℝ ∞ (f : TauCeti.CoordinateSpace d → ℝ) :=
    contMDiff_iff_contDiff.mp (by exact_mod_cast f.contMDiff)
  let η : 𝓢(TauCeti.CoordinateSpace d, ℝ) := hf_cs.toSchwartzMap hf_sm
  have hη_coe : (η : TauCeti.CoordinateSpace d → ℝ) = f :=
    funext (HasCompactSupport.toSchwartzMap_toFun hf_cs hf_sm)
  refine ⟨η, hη_coe ▸ hf_cs, ?_, ?_, fun x ↦ by rw [hη_coe]; exact hIcc x⟩
  · rw [hη_coe]
    exact (closure_minimal hf_supp isClosed_closure).trans (hW_clos.trans inter_subset_left)
  · filter_upwards [h1] with x hx
    rw [hη_coe]
    exact hx

/-- Complex-valued compactly supported Schwartz cutoff between a compact set $K$ and an open set
$U \supseteq K$ in $\mathbb{R}^d$. -/
lemma exists_complex_schwartz_cutoff_between {K U : Set (TauCeti.CoordinateSpace d)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      HasCompactSupport (φ : TauCeti.CoordinateSpace d → ℂ) ∧
      tsupport (φ : TauCeti.CoordinateSpace d → ℂ) ⊆ U ∧
      (∀ᶠ x in 𝓝ˢ K, φ x = 1) := by
  obtain ⟨η, hη_cs, hη_U, hη_1, -⟩ := exists_schwartz_cutoff_between hK hU hKU
  have hcs : HasCompactSupport (fun x ↦ (η x : ℂ)) :=
    hη_cs.comp_left Complex.ofReal_zero
  have hsm : ContDiff ℝ ∞ (fun x ↦ (η x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp η.smooth'
  let φ : 𝓢(TauCeti.CoordinateSpace d, ℂ) := hcs.toSchwartzMap hsm
  have hφ_coe : (φ : TauCeti.CoordinateSpace d → ℂ) = fun x ↦ (η x : ℂ) :=
    funext (HasCompactSupport.toSchwartzMap_toFun hcs hsm)
  refine ⟨φ, hφ_coe ▸ hcs, ?_, ?_⟩
  · rw [hφ_coe]
    exact (tsupport_comp_subset Complex.ofReal_zero _).trans hη_U
  · filter_upwards [hη_1] with x hx
    rw [hφ_coe]
    dsimp only
    rw [hx, Complex.ofReal_one]

/-- Helper turning a real or complex compactly supported Schwartz cutoff into a scalar
`TauCeti.Symbol` of order $0$. -/
def spatialScalarSymbol {d : ℕ} (f : TauCeti.CoordinateSpace d → ℂ) (hf : ContDiff ℝ ∞ f) :
    TauCeti.Symbol d ℂ ℂ 0 :=
  TauCeti.Symbol.ofSpatial (fun x ↦ f x • ContinuousLinearMap.id ℂ ℂ)
    (hf.smul contDiff_const)

@[simp]
lemma coefficient_spatialScalarSymbol {d : ℕ} (f : TauCeti.CoordinateSpace d → ℂ)
    (hf : ContDiff ℝ ∞ f) (p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d) :
    (spatialScalarSymbol f hf).coefficient p = f p.1 • ContinuousLinearMap.id ℂ ℂ := by
  rw [spatialScalarSymbol, TauCeti.Symbol.coefficient_ofSpatial]

lemma hasCompactSpatialSupport_spatialScalarSymbol {d : ℕ}
    {f : TauCeti.CoordinateSpace d → ℂ} (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) :
    (spatialScalarSymbol f hf).HasCompactSpatialSupport := by
  rw [spatialScalarSymbol, TauCeti.Symbol.hasCompactSpatialSupport_ofSpatial_iff]
  exact hcs.comp_left (g := fun c : ℂ ↦ c • ContinuousLinearMap.id ℂ ℂ) (zero_smul ℂ _)

end Cutoffs

/-! ### Section 2: Coordinate Differential Operators and Left Quantization -/

section CoordDiffOperators

/-- Finite index set of coordinate derivative words of length at most $k$ in $\mathbb{R}^d$. -/
abbrev MultiWord (d k : ℕ) := Σ j : Fin (k + 1), (Fin j.1 → Fin d)

/-- Smooth linear differential operator of order at most $k$ on `TauCeti.CoordinateSpace d`. -/
structure CoordDiffOp (d k : ℕ) where
  /-- Smooth complex coefficient function attached to each multi-index word of length at most $k$.
  -/
  coeff : MultiWord d k → TauCeti.CoordinateSpace d → ℂ
  smooth : ∀ α : MultiWord d k, ContDiff ℝ ∞ (coeff α)

variable {d k : ℕ}

/-- Monomial symbol $\prod_{i < r} (i \langle \xi, e_{w_i} \rangle) \cdot c(x) \mathrm{Id}$ of
order $r$. -/
def monomialSymbol {r : ℕ} (c : TauCeti.CoordinateSpace d → ℂ) (hc : ContDiff ℝ ∞ c)
    (w : Fin r → Fin d) : TauCeti.Symbol d ℂ ℂ r :=
  match r with
  | 0 => TauCeti.Symbol.inclusion (by simp) (spatialScalarSymbol c hc)
  | r + 1 =>
    TauCeti.Symbol.inclusion (by push_cast; linarith)
      ((Complex.I • TauCeti.Symbol.ofInner (EuclideanSpace.single (w 0) (1 : ℝ))).comp
        (monomialSymbol c hc (fun i ↦ w i.succ)))

@[simp]
lemma coefficient_monomialSymbol {r : ℕ} (c : TauCeti.CoordinateSpace d → ℂ)
    (hc : ContDiff ℝ ∞ c) (w : Fin r → Fin d)
    (p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d) :
    (monomialSymbol c hc w).coefficient p =
      (∏ i : Fin r, (Complex.I * (⟪p.2, EuclideanSpace.single (w i) (1 : ℝ)⟫ : ℂ))) •
        (c p.1 • ContinuousLinearMap.id ℂ ℂ) := by
  induction r with
  | zero =>
    simp [monomialSymbol]
  | succ r ih =>
    simp only [monomialSymbol, TauCeti.Symbol.coefficient_inclusion,
      TauCeti.Symbol.coefficient_comp, TauCeti.Symbol.coefficient_smul, Pi.smul_apply,
      TauCeti.Symbol.coefficient_ofInner, ih, Fin.prod_univ_succ]
    refine ContinuousLinearMap.ext fun z ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    ring

/-- Left Kohn–Nirenberg symbol of a coordinate differential operator `P : CoordDiffOp d k`. -/
def CoordDiffOp.toSymbol (P : CoordDiffOp d k) : TauCeti.Symbol d ℂ ℂ k :=
  ∑ α : MultiWord d k,
    TauCeti.Symbol.inclusion (by exact_mod_cast Nat.le_of_lt_succ α.1.2)
      (monomialSymbol (P.coeff α) (P.smooth α) α.2)

/-- Scalar evaluation of the full symbol of `P` at $(x, \xi)$. -/
def CoordDiffOp.symbolVal (P : CoordDiffOp d k) (x ξ : TauCeti.CoordinateSpace d) : ℂ :=
  ∑ α : MultiWord d k,
    P.coeff α x * ∏ i : Fin α.1.1, (Complex.I * (ξ (α.2 i) : ℂ))

/-- Top-order homogeneous polynomial principal symbol of `P` at $(x, \xi)$. -/
def CoordDiffOp.principalPoly (P : CoordDiffOp d k) (x ξ : TauCeti.CoordinateSpace d) : ℂ :=
  ∑ w : Fin k → Fin d,
    P.coeff ⟨Fin.last k, w⟩ x * ∏ i : Fin k, (Complex.I * (ξ (w i) : ℂ))

lemma CoordDiffOp.principalPoly_def (P : CoordDiffOp d k) (x ξ : TauCeti.CoordinateSpace d) :
    P.principalPoly x ξ =
      ∑ w : Fin k → Fin d,
        P.coeff ⟨Fin.last k, w⟩ x * ∏ i : Fin k, (Complex.I * (ξ (w i) : ℂ)) := by
  rfl

private lemma inner_single_one (ξ : TauCeti.CoordinateSpace d) (j : Fin d) :
    ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫ = ξ j := by
  simp [EuclideanSpace.inner_single_right]

lemma CoordDiffOp.coefficient_toSymbol_eq_differentialSymbol (P : CoordDiffOp d k) :
    P.toSymbol.coefficient =
      TauCeti.differentialSymbol Finset.univ
        (fun (α : MultiWord d k) (i : Fin α.1.1) ↦ EuclideanSpace.single (α.2 i) (1 : ℝ))
        (fun α x ↦ P.coeff α x • ContinuousLinearMap.id ℂ ℂ) := by
  funext p
  simp only [CoordDiffOp.toSymbol, TauCeti.Symbol.coefficient_sum, Finset.sum_apply,
    TauCeti.Symbol.coefficient_inclusion, coefficient_monomialSymbol,
    TauCeti.differentialSymbol_def]

@[simp]
lemma CoordDiffOp.coefficient_toSymbol (P : CoordDiffOp d k)
    (p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d) :
    P.toSymbol.coefficient p = P.symbolVal p.1 p.2 • ContinuousLinearMap.id ℂ ℂ := by
  rw [P.coefficient_toSymbol_eq_differentialSymbol, TauCeti.differentialSymbol_def,
    CoordDiffOp.symbolVal]
  refine ContinuousLinearMap.ext fun z ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, Finset.sum_mul, inner_single_one]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

/-- Action of a coordinate differential operator `P : CoordDiffOp d k` on a Schwartz function. -/
def CoordDiffOp.applySchwartz (P : CoordDiffOp d k)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (x : TauCeti.CoordinateSpace d) : ℂ :=
  ∑ α : MultiWord d k,
    P.coeff α x * ∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u x

lemma CoordDiffOp.applySchwartz_def (P : CoordDiffOp d k)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (x : TauCeti.CoordinateSpace d) :
    P.applySchwartz u x =
      ∑ α : MultiWord d k,
        P.coeff α x * ∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u x := by
  rfl

/-- Exact Kohn–Nirenberg quantization identity for coordinate differential operators. -/
lemma CoordDiffOp.quantizeSchwartzValue_toSymbol (P : CoordDiffOp d k)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (x : TauCeti.CoordinateSpace d) :
    TauCeti.quantizeSchwartzValue P.toSymbol.coefficient u x = P.applySchwartz u x := by
  rw [P.coefficient_toSymbol_eq_differentialSymbol,
    TauCeti.quantizeSchwartzValue_differentialSymbol, CoordDiffOp.applySchwartz]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]

/-- Locality of `CoordDiffOp.applySchwartz`: if $u = v$ near $x$, then $(Pu)(x) = (Pv)(x)$. -/
lemma CoordDiffOp.applySchwartz_congr_of_eventuallyEq (P : CoordDiffOp d k)
    {u v : 𝓢(TauCeti.CoordinateSpace d, ℂ)} {x : TauCeti.CoordinateSpace d}
    (huv : (u : TauCeti.CoordinateSpace d → ℂ) =ᶠ[𝓝 x] v) :
    P.applySchwartz u x = P.applySchwartz v x := by
  have hiter : ∀ {r : ℕ} (w : Fin r → TauCeti.CoordinateSpace d)
      {f g : 𝓢(TauCeti.CoordinateSpace d, ℂ)},
      (f : TauCeti.CoordinateSpace d → ℂ) =ᶠ[𝓝 x] g →
      ((∂^{w} f : 𝓢(TauCeti.CoordinateSpace d, ℂ)) : TauCeti.CoordinateSpace d → ℂ) =ᶠ[𝓝 x]
        (∂^{w} g : 𝓢(TauCeti.CoordinateSpace d, ℂ)) := by
    intro r
    induction r with
    | zero =>
      intro w f g hfg
      simpa [LineDeriv.iteratedLineDerivOp_fin_zero] using hfg
    | succ r ih =>
      intro w f g hfg
      have ht := ih (Fin.tail w) hfg
      rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left]
      filter_upwards [ht.eventuallyEq_nhds] with y hy
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        hy.fderiv_eq]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [(hiter (fun i ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)) huv).eq_of_nhds]

/-- Coordinate differential operator whose full symbol is the pointwise complex conjugate of the
full symbol of `P`. -/
def CoordDiffOp.conjOp (P : CoordDiffOp d k) : CoordDiffOp d k where
  coeff α x := ((-1 : ℂ) ^ α.1.1) * starRingEnd ℂ (P.coeff α x)
  smooth α := contDiff_const.mul (Complex.conjCLE.contDiff.comp (P.smooth α))

@[simp]
lemma CoordDiffOp.symbolVal_conjOp (P : CoordDiffOp d k) (x ξ : TauCeti.CoordinateSpace d) :
    P.conjOp.symbolVal x ξ = starRingEnd ℂ (P.symbolVal x ξ) := by
  simp only [CoordDiffOp.symbolVal, CoordDiffOp.conjOp, map_sum, map_mul, map_prod,
    Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hprod : ∏ i : Fin α.1.1, (-Complex.I * (ξ (α.2 i) : ℂ)) =
      (-1 : ℂ) ^ α.1.1 * ∏ i : Fin α.1.1, (Complex.I * (ξ (α.2 i) : ℂ)) := by
    have : (fun i : Fin α.1.1 ↦ -Complex.I * (ξ (α.2 i) : ℂ)) =
        fun i ↦ (-1 : ℂ) * (Complex.I * (ξ (α.2 i) : ℂ)) := by
      funext i; ring
    rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  ring

/-- Pointwise homogeneity of `CoordDiffOp.principalPoly` of degree $k$ in $\xi$. -/
lemma CoordDiffOp.principalPoly_smul (P : CoordDiffOp d k) (x ξ : TauCeti.CoordinateSpace d)
    (t : ℝ) :
    P.principalPoly x (t • ξ) = (t : ℂ) ^ k * P.principalPoly x ξ := by
  simp only [CoordDiffOp.principalPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hprod : ∏ i : Fin k, (Complex.I * (((t • ξ) (w i) : ℝ) : ℂ)) =
      (t : ℂ) ^ k * ∏ i : Fin k, (Complex.I * (ξ (w i) : ℂ)) := by
    have : (fun i : Fin k ↦ Complex.I * (((t • ξ) (w i) : ℝ) : ℂ)) =
        fun i ↦ (t : ℂ) * (Complex.I * (ξ (w i) : ℂ)) := by
      funext i
      simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  ring

/-- Continuity of `CoordDiffOp.principalPoly` in $(x, \xi)$. -/
lemma CoordDiffOp.continuous_principalPoly (P : CoordDiffOp d k) :
    Continuous (fun p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d ↦
      P.principalPoly p.1 p.2) := by
  unfold CoordDiffOp.principalPoly
  refine Finset.induction_on (Finset.univ : Finset (Fin k → Fin d))
    (by simp [continuous_const]) (fun w s hw ih ↦ ?_)
  simp only [Finset.sum_insert hw]
  refine Continuous.add ?_ ih
  refine ((P.smooth ⟨Fin.last k, w⟩).continuous.comp continuous_fst).mul ?_
  refine Finset.induction_on (Finset.univ : Finset (Fin k))
    (by simp [continuous_const]) (fun i t hi iht ↦ ?_)
  simp only [Finset.prod_insert hi]
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    ((EuclideanSpace.proj (w i)).continuous.comp continuous_snd))).mul iht

/-- Compact ellipticity on a compact set $K$ persists with half the constant on an open
neighborhood $U \supseteq K$. -/
lemma CoordDiffOp.exists_open_elliptic_of_compact (P : CoordDiffOp d k)
    {K : Set (TauCeti.CoordinateSpace d)} (hK : IsCompact K)
    (hell : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ K, ∀ ξ : TauCeti.CoordinateSpace d,
      c₀ * ‖ξ‖ ^ k ≤ ‖P.principalPoly x ξ‖) :
    ∃ U : Set (TauCeti.CoordinateSpace d), IsOpen U ∧ K ⊆ U ∧
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x ∈ U, ∀ ξ : TauCeti.CoordinateSpace d,
        c₁ * ‖ξ‖ ^ k ≤ ‖P.principalPoly x ξ‖ := by
  obtain ⟨c₀, hc₀, hbound⟩ := hell
  by_cases hd : d = 0
  · subst hd
    cases k with
    | zero =>
      let U : Set (TauCeti.CoordinateSpace 0) := {x | c₀ / 2 < ‖P.principalPoly x 0‖}
      have hU : IsOpen U :=
        isOpen_lt continuous_const
          (P.continuous_principalPoly.comp (continuous_id.prodMk continuous_const)).norm
      refine ⟨U, hU, fun x hx ↦ ?_, c₀ / 2, half_pos hc₀, fun x hx ξ ↦ ?_⟩
      · have h0 := hbound x hx 0
        rw [pow_zero, mul_one] at h0
        change c₀ / 2 < ‖P.principalPoly x 0‖
        linarith
      · have hξ0 : ξ = 0 := Subsingleton.elim ξ 0
        subst hξ0
        rw [pow_zero, mul_one]
        exact le_of_lt hx
    | succ k =>
      refine ⟨Set.univ, isOpen_univ, Set.subset_univ K, c₀ / 2, half_pos hc₀, fun x _ ξ ↦ ?_⟩
      have hξ0 : ξ = 0 := Subsingleton.elim ξ 0
      subst hξ0
      simp only [norm_zero, zero_pow (Nat.succ_ne_zero k), mul_zero, norm_nonneg]
  · have hS_comp : IsCompact (Metric.sphere (0 : TauCeti.CoordinateSpace d) 1) :=
      isCompact_sphere 0 1
    let U : Set (TauCeti.CoordinateSpace d) :=
      {x | ∀ ξ ∈ Metric.sphere (0 : TauCeti.CoordinateSpace d) 1,
        c₀ / 2 < ‖P.principalPoly x ξ‖}
    have hU : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      have hopen : IsOpen {p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d |
          c₀ / 2 < ‖P.principalPoly p.1 p.2‖} :=
        isOpen_lt continuous_const P.continuous_principalPoly.norm
      have hsub : {x} ×ˢ Metric.sphere (0 : TauCeti.CoordinateSpace d) 1 ⊆
          {p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d |
            c₀ / 2 < ‖P.principalPoly p.1 p.2‖} := by
        rintro ⟨x', ξ⟩ ⟨hx', hξ⟩
        dsimp only [mem_singleton_iff] at hx'
        subst hx'
        exact hx ξ hξ
      obtain ⟨V, W, hV, _, hxV, hSW, hVW⟩ :=
        generalized_tube_lemma isCompact_singleton hS_comp hopen hsub
      exact Filter.mem_of_superset (hV.mem_nhds (hxV (mem_singleton x)))
        fun y hy ξ hξ ↦ hVW (show (y, ξ) ∈ V ×ˢ W from ⟨hy, hSW hξ⟩)
    refine ⟨U, hU, fun x hx ξ hξ ↦ ?_, c₀ / 2, half_pos hc₀, fun x hx ξ ↦ ?_⟩
    · have h1 := hbound x hx ξ
      rw [mem_sphere_zero_iff_norm.mp hξ, one_pow, mul_one] at h1
      linarith
    · by_cases hξ0 : ξ = 0
      · subst hξ0
        cases k with
        | zero =>
          have hne : ∃ e : TauCeti.CoordinateSpace d, ‖e‖ = 1 := by
            have hpos : 0 < d := Nat.pos_of_ne_zero hd
            refine ⟨EuclideanSpace.single ⟨0, hpos⟩ (1 : ℝ), ?_⟩
            simp [PiLp.norm_single]
          obtain ⟨e, he⟩ := hne
          have hxe : c₀ / 2 < ‖P.principalPoly x e‖ := hx e (mem_sphere_zero_iff_norm.mpr he)
          have h0e : P.principalPoly x 0 = P.principalPoly x e := by
            simp [CoordDiffOp.principalPoly]
          rw [norm_zero, pow_zero, mul_one, h0e]
          exact hxe.le
        | succ k =>
          simp only [norm_zero, zero_pow (Nat.succ_ne_zero k), mul_zero, norm_nonneg]
      · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
        let η : TauCeti.CoordinateSpace d := ‖ξ‖⁻¹ • ξ
        have hη : η ∈ Metric.sphere (0 : TauCeti.CoordinateSpace d) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hnorm_pos.ne']
        have hξ_eq : ξ = ‖ξ‖ • η := by
          simp only [η, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        have hxe : c₀ / 2 < ‖P.principalPoly x η‖ := hx η hη
        conv_rhs => rw [hξ_eq, P.principalPoly_smul]
        rw [norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hnorm_pos.le, mul_comm (c₀ / 2)]
        exact mul_le_mul_of_nonneg_left hxe.le (pow_nonneg hnorm_pos.le k)

/-- Ellipticity from nonvanishing of `principalPoly` on unit spheres over a compact set $K$ (when
$d \ge 1$ or $k = 0$). -/
lemma CoordDiffOp.exists_elliptic_bound_on_compact (P : CoordDiffOp d k)
    {K : Set (TauCeti.CoordinateSpace d)} (hK : IsCompact K)
    (hnonvan : ∀ x ∈ K, ∀ ξ : TauCeti.CoordinateSpace d,
      ‖ξ‖ = 1 → P.principalPoly x ξ ≠ 0)
    (hd0 : d = 0 → k = 0 ∧ ∀ x ∈ K, P.principalPoly x 0 ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ K, ∀ ξ : TauCeti.CoordinateSpace d,
      c₀ * ‖ξ‖ ^ k ≤ ‖P.principalPoly x ξ‖ := by
  by_cases hKempty : K = ∅
  · subst hKempty
    exact ⟨1, zero_lt_one, fun _ hx ↦ hx.elim⟩
  · have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKempty
    by_cases hd : d = 0
    · obtain ⟨hk0, hnz⟩ := hd0 hd
      subst hd; subst hk0
      obtain ⟨x₀, hx₀K, hx₀min⟩ := hK.exists_isMinOn hKne
        (P.continuous_principalPoly.comp (continuous_id.prodMk continuous_const)).norm.continuousOn
      have hpos : 0 < ‖P.principalPoly x₀ 0‖ := norm_pos_iff.mpr (hnz x₀ hx₀K)
      refine ⟨‖P.principalPoly x₀ 0‖, hpos, fun x hx ξ ↦ ?_⟩
      have hξ0 : ξ = 0 := Subsingleton.elim ξ 0
      subst hξ0
      simpa using hx₀min hx
    · have hSne : (Metric.sphere (0 : TauCeti.CoordinateSpace d) 1).Nonempty := by
        have hpos : 0 < d := Nat.pos_of_ne_zero hd
        refine ⟨EuclideanSpace.single ⟨0, hpos⟩ (1 : ℝ), ?_⟩
        rw [mem_sphere_zero_iff_norm]
        simp [PiLp.norm_single]
      obtain ⟨p₀, hp₀, hp₀min⟩ := (hK.prod (isCompact_sphere 0 1)).exists_isMinOn
        (hKne.prod hSne) P.continuous_principalPoly.norm.continuousOn
      have hpos : 0 < ‖P.principalPoly p₀.1 p₀.2‖ :=
        norm_pos_iff.mpr (hnonvan p₀.1 hp₀.1 p₀.2 (mem_sphere_zero_iff_norm.mp hp₀.2))
      have hmin : ∀ x ∈ K, ∀ ξ ∈ Metric.sphere (0 : TauCeti.CoordinateSpace d) 1,
          ‖P.principalPoly p₀.1 p₀.2‖ ≤ ‖P.principalPoly x ξ‖ :=
        fun x hx ξ hξ ↦ hp₀min (show (x, ξ) ∈ K ×ˢ Metric.sphere 0 1 from ⟨hx, hξ⟩)
      refine ⟨‖P.principalPoly p₀.1 p₀.2‖, hpos, fun x hx ξ ↦ ?_⟩
      by_cases hξ0 : ξ = 0
      · subst hξ0
        cases k with
        | zero =>
          obtain ⟨e, he⟩ := hSne
          have h0e : P.principalPoly x 0 = P.principalPoly x e := by
            simp [CoordDiffOp.principalPoly]
          rw [norm_zero, pow_zero, mul_one, h0e]
          exact hmin x hx e he
        | succ k =>
          simp only [norm_zero, zero_pow (Nat.succ_ne_zero k), mul_zero, norm_nonneg]
      · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
        let η : TauCeti.CoordinateSpace d := ‖ξ‖⁻¹ • ξ
        have hη : η ∈ Metric.sphere (0 : TauCeti.CoordinateSpace d) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hnorm_pos.ne']
        have hξ_eq : ξ = ‖ξ‖ • η := by
          simp only [η, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        conv_rhs => rw [hξ_eq, P.principalPoly_smul]
        rw [norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hnorm_pos.le, mul_comm ‖P.principalPoly p₀.1 p₀.2‖]
        exact mul_le_mul_of_nonneg_left (hmin x hx η hη) (pow_nonneg hnorm_pos.le k)

/-- Lower-order remainder estimate on a compact set $K$:
$\|P.\text{symbolVal}(x, \xi) - P.\text{principalPoly}(x, \xi)\| \le C (1 + \|\xi\|)^{k - 1}$
for $k \ge 1$, and $0$ for $k = 0$. -/
lemma CoordDiffOp.exists_lower_order_bound (P : CoordDiffOp d k)
    {K : Set (TauCeti.CoordinateSpace d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ : TauCeti.CoordinateSpace d,
      ‖P.symbolVal x ξ - P.principalPoly x ξ‖ ≤ C * (1 + ‖ξ‖) ^ (k - 1) ∧
      (k = 0 → P.symbolVal x ξ = P.principalPoly x ξ) := by
  have hdiff : ∀ x ξ, P.symbolVal x ξ - P.principalPoly x ξ =
      ∑ α ∈ (Finset.univ : Finset (MultiWord d k)).filter (fun α ↦ α.1.1 < k),
        P.coeff α x * ∏ i : Fin α.1.1, (Complex.I * (ξ (α.2 i) : ℂ)) := by
    intro x ξ
    rw [CoordDiffOp.symbolVal, CoordDiffOp.principalPoly]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (MultiWord d k))
      (fun α ↦ α.1.1 < k)
      (fun α ↦ P.coeff α x * ∏ i : Fin α.1.1, (Complex.I * (ξ (α.2 i) : ℂ)))).symm
    have htop : ∑ α ∈ (Finset.univ : Finset (MultiWord d k)).filter (fun α ↦ ¬α.1.1 < k),
        P.coeff α x * ∏ i : Fin α.1.1, (Complex.I * (ξ (α.2 i) : ℂ)) =
        ∑ w : Fin k → Fin d,
          P.coeff ⟨Fin.last k, w⟩ x * ∏ i : Fin k, (Complex.I * (ξ (w i) : ℂ)) := by
      refine Finset.sum_bij (fun α hα ↦ cast (by
          have hlt := α.1.2
          have hge : k ≤ α.1.1 := Nat.not_lt.mp (Finset.mem_filter.mp hα).2
          have heq : α.1.1 = k := le_antisymm (Nat.le_of_lt_succ hlt) hge
          rw [heq]) α.2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro α₁ hα₁ α₂ hα₂ heq
        have h1 : α₁.1 = Fin.last k := Fin.ext (le_antisymm (Nat.le_of_lt_succ α₁.1.2)
          (Nat.not_lt.mp (Finset.mem_filter.mp hα₁).2))
        have h2 : α₂.1 = Fin.last k := Fin.ext (le_antisymm (Nat.le_of_lt_succ α₂.1.2)
          (Nat.not_lt.mp (Finset.mem_filter.mp hα₂).2))
        rcases α₁ with ⟨j₁, w₁⟩; rcases α₂ with ⟨j₂, w₂⟩
        dsimp only at h1 h2 heq
        subst h1; subst h2
        exact congrArg (Sigma.mk (Fin.last k)) heq
      · intro w _
        refine ⟨⟨Fin.last k, w⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩
      · intro α hα
        have h1 : α.1 = Fin.last k := Fin.ext (le_antisymm (Nat.le_of_lt_succ α.1.2)
          (Nat.not_lt.mp (Finset.mem_filter.mp hα).2))
        rcases α with ⟨j, w⟩
        dsimp only at h1
        subst h1
        rfl
    rw [hsplit, htop, add_sub_cancel_right]
  have hM : ∀ α : MultiWord d k, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖P.coeff α x‖ ≤ M := fun α ↦ by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (P.smooth α).continuous.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x hx).trans (le_max_left _ _)⟩
  choose M hM0 hM using hM
  refine ⟨∑ α : MultiWord d k, M α, Finset.sum_nonneg fun α _ ↦ hM0 α, fun x hx ξ ↦ ?_⟩
  constructor
  · rw [hdiff, Finset.sum_mul]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun α hα ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun α _ _ ↦
        mul_nonneg (hM0 α) (pow_nonneg (by positivity) _))
    have hlt : α.1.1 < k := (Finset.mem_filter.mp hα).2
    have hle : α.1.1 ≤ k - 1 := Nat.le_sub_one_of_lt hlt
    rw [norm_mul, norm_prod]
    have hprod : ∏ i : Fin α.1.1, ‖Complex.I * (ξ (α.2 i) : ℂ)‖ ≤ (1 + ‖ξ‖) ^ (k - 1) := by
      have h1 : ∏ i : Fin α.1.1, ‖Complex.I * (ξ (α.2 i) : ℂ)‖ ≤ ∏ _ : Fin α.1.1, (1 + ‖ξ‖) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        have hcoord : ‖ξ (α.2 i)‖ ≤ ‖ξ‖ := PiLp.norm_apply_le ξ (α.2 i)
        linarith
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.trans (pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) hle)
    exact mul_le_mul (hM α x hx) hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hM0 α)
  · intro hk0
    subst hk0
    have hsub : P.symbolVal x ξ - P.principalPoly x ξ = 0 := by
      rw [hdiff]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      exact absurd (Finset.mem_filter.mp hα).2 (Nat.not_lt_zero _)
    exact sub_eq_zero.mp hsub

end CoordDiffOperators


end Microlocal

end
