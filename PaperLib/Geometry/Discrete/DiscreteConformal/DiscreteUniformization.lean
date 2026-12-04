module

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.Convex.ConvexExtension
import PaperLib.Meta.Megatheorem
public import PaperLib.Geometry.DiscreteConformal.DiscreteConformality

/-!
# Gu–Luo–Sun–Wu Euclidean Discrete Uniformization Megatheorem

This module establishes variational shift-uniqueness, positive-rescaling equivariance, and the
canonical line-integral variational energy construction (`PaperLib.DiscreteConformal.glswEnergy`)
under standard Lean axioms, declares the atomic orientation-compatible Gu–Luo–Sun–Wu Euclidean
discrete uniformization `megatheorem` on compact marked polyhedral surfaces, derives the full
variational potential and shift-uniqueness package as a `@[megatheorem_corollary]`, and proves under
standard Lean axioms that omitting orientation compatibility (`IsUnorientedDiscreteConformal`)
refutes both the atomic parameterization and full variational conclusions.

## Main definitions

- `PaperLib.DiscreteConformal.zeroMeanProj`: zero-mean projection on `V → ℝ`.
- `PaperLib.DiscreteConformal.glswEnergy`: canonical line-integral variational potential constructed
  from a $C^1$ discrete Gaussian curvature field.

## Main results

- `PaperLib.DiscreteConformal.IsMarkedIsometric.scale`: positive rescaling preserves
  `IsMarkedIsometric`.
- `PaperLib.DiscreteConformal.eq_add_const_of_hasFDerivAt_eq_of_strictConvexOn_zeroMean`:
  variational shift-uniqueness under standard Lean axioms.
- `PaperLib.DiscreteConformal.hasFDerivAt_glswEnergy`,
  `PaperLib.DiscreteConformal.contDiff_two_glswEnergy`,
  `PaperLib.DiscreteConformal.strictConvexOn_zeroMean_glswEnergy`,
  `PaperLib.DiscreteConformal.glswEnergy_sub_luoSurfaceEnergy_eq`,
  `PaperLib.DiscreteConformal.glswEnergy_add_const`,
  `PaperLib.DiscreteConformal.convexOn_univ_glswEnergy`, and
  `PaperLib.DiscreteConformal.vertexCurvature_eq_imp_exists_add_const`: construction and properties
  of the global $C^2$ convex variational potential under standard Lean axioms from a $C^1$ curvature
  parameterization and Penner Delaunay cell decomposition.
- `PaperLib.DiscreteConformal.glsw_discrete_uniformization`: atomic Gu–Luo–Sun–Wu parameterization
  and Penner Delaunay cell decomposition `megatheorem`.
- `PaperLib.DiscreteConformal.glsw_discrete_uniformization_variational`: `@[megatheorem_corollary]`
  variational energy and curvature shift-uniqueness package derived from
  `glsw_discrete_uniformization`.
- `PaperLib.DiscreteConformal.exists_nontrivial_glsw_hypotheses` and
  `PaperLib.DiscreteConformal.exists_nontrivial_oriented_glsw_hypotheses`: `[Nontrivial]`
  tetrahedral hypothesis witnesses under standard Lean axioms.
- `PaperLib.DiscreteConformal.not_glsw_core_without_orientation`,
  `PaperLib.DiscreteConformal.not_glsw_conclusion_without_orientation`, and
  `PaperLib.DiscreteConformal.not_glsw_discrete_uniformization_without_orientation`:
  orientation-compatibility sharpness counterexamples under standard Lean axioms.

## References

- X. D. Gu, F. Luo, J. Sun, and T. Wu (2018), *A discrete uniformization theorem for polyhedral
  surfaces*, J. Differential Geom. 109(2), 223–256, Theorem 1.2, Corollary 4.7, Lemma 5.1,
  Proposition 5.2 (`DOI: 10.4310/jdg/1527040872`).
- A. I. Bobenko, U. Pinkall, and B. Springborn (2015), *Discrete conformal maps and ideal hyperbolic
  polyhedra*, Geom. Topol. 19(4), 2155–2215 (`DOI: 10.2140/gt.2015.19.2155`).
- F. Luo (2004), *Combinatorial Yamabe flow on surfaces*, Commun. Contemp. Math. 6(5), 765–780
  (`DOI: 10.1142/S0219199704001501`).
-/

public section

noncomputable section

open DiscreteConformal Filter Real Set Topology
open scoped ContDiff

namespace PaperLib.DiscreteConformal

/-! ### Part 1: Rescaling and Variational Shift-Uniqueness Under Standard Lean Axioms -/

/-- Positive metric rescaling preserves `IsMarkedIsometric`. -/
theorem IsMarkedIsometric.scale {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    {g₁ g₂ : PolyhedralMetric S embed} (h : IsMarkedIsometric g₁ g₂) {c : ℝ} (hc : 0 < c) :
    IsMarkedIsometric (g₁.scale c hc) (g₂.scale c hc) := by
  rw [isMarkedIsometric_def] at h ⊢
  obtain ⟨φ, hcone, hhom, hang, hflat⟩ := h
  refine ⟨φ, fun p ↦ by simpa using hcone p, hhom, fun p ↦ by simpa using hang p, fun x ↦ ?_⟩
  let x₀ : g₁.SmoothLocus := ⟨x.1, by simpa using x.2⟩
  obtain ⟨m, hm⟩ := hflat x₀
  refine ⟨⟨m.rot, (c : ℂ) * m.trans⟩, ?_⟩
  have hcont : Continuous (fun z : (g₁.scale c hc).SmoothLocus ↦
      (⟨z.1, by simpa using z.2⟩ : g₁.SmoothLocus)) :=
    continuous_subtype_val.subtype_mk _
  filter_upwards [hcont.continuousAt.eventually hm] with z hz
  rcases x with ⟨xv, hxv⟩
  rcases z with ⟨zv, hzv⟩
  have h1 := PolyhedralMetric.flatChartAt_scale_apply g₂ c hc (x := φ xv) (y := φ zv)
    (by simpa [hcone xv] using hxv) (by simpa [hcone zv] using hzv)
  have h2 := PolyhedralMetric.flatChartAt_scale_apply g₁ c hc hxv hzv
  change (g₂.scale c hc).flatChartAt ⟨φ xv, _⟩ ⟨φ zv, _⟩ =
    (⟨m.rot, (c : ℂ) * m.trans⟩ : TauCeti.EuclideanMotion2D) •
      (g₁.scale c hc).flatChartAt ⟨xv, hxv⟩ ⟨zv, hzv⟩
  rw [h1, h2, TauCeti.EuclideanMotion2D.smul_def]
  have hz' : g₂.flatChartAt ⟨φ xv, mt (hcone xv).mpr (by simpa using hxv)⟩
      ⟨φ zv, mt (hcone zv).mpr (by simpa using hzv)⟩ =
      (m.rot : ℂ) * g₁.flatChartAt ⟨xv, by simpa using hxv⟩ ⟨zv, by simpa using hzv⟩ + m.trans := by
    rw [← TauCeti.EuclideanMotion2D.smul_def]
    exact hz
  rw [hz']
  ring

private lemma hasFDerivAt_add_const_of_shift {V : Type*} [Finite V] {E : (V → ℝ) → ℝ} {a : ℝ}
    (hshift : ∀ (u : V → ℝ) (c : ℝ), E (fun v ↦ u v + c) = E u + a * c)
    {L : (V → ℝ) →L[ℝ] ℝ} {u : V → ℝ} (hu : HasFDerivAt E L u) (c : ℝ) :
    HasFDerivAt E L (fun v ↦ u v + c) := by
  cases nonempty_fintype V
  let T : (V → ℝ) → (V → ℝ) := fun w v ↦ w v - c
  have hT : HasFDerivAt T (ContinuousLinearMap.id ℝ (V → ℝ)) (fun v ↦ u v + c) := by
    have hid := (ContinuousLinearMap.id ℝ (V → ℝ)).hasFDerivAt (x := fun v ↦ u v + c)
    exact (hid.sub_const (fun _ : V ↦ c)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hTu : T (fun v ↦ u v + c) = u := by
    ext v
    dsimp [T]
    ring
  have hcomp := (((hTu ▸ hu).comp (fun v ↦ u v + c) hT).add_const (a * c)).congr_fderiv
    (ContinuousLinearMap.comp_id L)
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  have hw := hshift (T w) c
  have hTw : (fun v ↦ T w v + c) = w := by
    ext v
    dsimp [T]
    ring
  rw [hTw] at hw
  dsimp only [Function.comp_apply]
  linarith

private lemma le_of_convexOn_univ_hasFDerivAt_zero {V : Type*} [Finite V] {Ψ : (V → ℝ) → ℝ}
    (hconv : ConvexOn ℝ Set.univ Ψ) {L₀ : (V → ℝ) →L[ℝ] ℝ} (hL₀ : L₀ = 0) {w : V → ℝ}
    (hw : HasFDerivAt Ψ L₀ w) (z : V → ℝ) :
    Ψ w ≤ Ψ z := by
  cases nonempty_fintype V
  let γ : ℝ → (V → ℝ) := fun t ↦ w + t • (z - w)
  have hγ : HasDerivAt γ (z - w) 0 := by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id (0 : ℝ)
    simpa [γ] using (hid.smul_const (z - w)).const_add w
  have hγ0 : γ 0 = w := by simp [γ]
  have hd := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (0 : ℝ) (hγ0 ▸ hw) hγ
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (Ψ (γ t) - Ψ w)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_apply, hγ0, hL₀, smul_eq_mul] using hd.tendsto_slope_zero_right
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (Ψ (γ t) - Ψ w) ≤ Ψ z - Ψ w := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hseg : (1 - t) • w + t • z = γ t := by
      ext v
      simp [γ]
      ring
    have hc := hconv.2 (Set.mem_univ w) (Set.mem_univ z) ht1 ht0.le (by ring)
    rw [hseg] at hc
    rw [inv_mul_le_iff₀ ht0]
    simp only [smul_eq_mul] at hc
    linarith
  have h0le : 0 ≤ Ψ z - Ψ w := le_of_tendsto hslope hle_ev
  linarith

/-- Canonical zero-mean projection of a discrete conformal factor `u : V → ℝ` onto the hyperplane
`{w : V → ℝ | ∑ v : V, w v = 0}`. -/
def zeroMeanProj {V : Type*} [Fintype V] (u : V → ℝ) : V → ℝ :=
  fun v ↦ u v - (∑ w : V, u w) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `zeroMeanProj`. -/
theorem zeroMeanProj_def {V : Type*} [Fintype V] (u : V → ℝ) :
    zeroMeanProj u = fun v ↦ u v - (∑ w : V, u w) / (Fintype.card V : ℝ) := by
  rfl

/-- Pointwise evaluation of `zeroMeanProj`. -/
@[grind =]
theorem zeroMeanProj_apply {V : Type*} [Fintype V] (u : V → ℝ) (v : V) :
    zeroMeanProj u v = u v - (∑ w : V, u w) / (Fintype.card V : ℝ) := by
  rfl

/-- When `V` is nonempty, `zeroMeanProj u` has vertex sum `0`. -/
@[grind =]
theorem sum_zeroMeanProj {V : Type*} [Fintype V] [Nonempty V] (u : V → ℝ) :
    ∑ v : V, zeroMeanProj u v = 0 := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [zeroMeanProj_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hcard.ne']
  ring

/-- Idempotence of `zeroMeanProj` on nonempty `V`. -/
@[simp, grind =]
theorem zeroMeanProj_idem {V : Type*} [Fintype V] [Nonempty V] (u : V → ℝ) :
    zeroMeanProj (zeroMeanProj u) = zeroMeanProj u := by
  ext v
  rw [zeroMeanProj_apply, sum_zeroMeanProj, zero_div, sub_zero]

/-- Invariance of `zeroMeanProj` under uniform additive shifts `fun v ↦ u v + c`. -/
theorem zeroMeanProj_add_const {V : Type*} [Fintype V] [Nonempty V] (u : V → ℝ) (c : ℝ) :
    zeroMeanProj (fun v ↦ u v + c) = zeroMeanProj u := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  ext v
  simp only [zeroMeanProj_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hcard.ne']
  ring

/-- **Variational Shift-Uniqueness (under standard Lean axioms)**: if `E : (V → ℝ) → ℝ`
(`[Fintype V] [Nonempty V]`) is convex on `Set.univ`, strictly convex on `{u | ∑ v, u v = 0}`,
satisfies a uniform shift law `E (fun v ↦ u v + c) = E u + a * c`, and has the same Fréchet
derivative `L` at `u₁` and `u₂`, then `u₂` differs from `u₁` by a uniform additive constant. -/
theorem eq_add_const_of_hasFDerivAt_eq_of_strictConvexOn_zeroMean
    {V : Type*} [Fintype V] [Nonempty V] {E : (V → ℝ) → ℝ} {a : ℝ}
    (hconv : ConvexOn ℝ Set.univ E)
    (hsconv : StrictConvexOn ℝ {u : V → ℝ | ∑ v : V, u v = 0} E)
    (hshift : ∀ (u : V → ℝ) (c : ℝ), E (fun v ↦ u v + c) = E u + a * c)
    {L : (V → ℝ) →L[ℝ] ℝ} {u₁ u₂ : V → ℝ}
    (hu₁ : HasFDerivAt E L u₁) (hu₂ : HasFDerivAt E L u₂) :
    ∃ c : ℝ, u₂ = fun v ↦ u₁ v + c := by
  let c₁ : ℝ := -(∑ v : V, u₁ v) / (Fintype.card V : ℝ)
  let c₂ : ℝ := -(∑ v : V, u₂ v) / (Fintype.card V : ℝ)
  let w₁ : V → ℝ := fun v ↦ u₁ v + c₁
  let w₂ : V → ℝ := fun v ↦ u₂ v + c₂
  have hw₁_eq : w₁ = zeroMeanProj u₁ := by
    ext v
    dsimp [w₁, c₁, zeroMeanProj]
    ring
  have hw₂_eq : w₂ = zeroMeanProj u₂ := by
    ext v
    dsimp [w₂, c₂, zeroMeanProj]
    ring
  have hw₁_mem : w₁ ∈ {u : V → ℝ | ∑ v : V, u v = 0} := by
    rw [Set.mem_ofPred_eq, hw₁_eq, sum_zeroMeanProj]
  have hw₂_mem : w₂ ∈ {u : V → ℝ | ∑ v : V, u v = 0} := by
    rw [Set.mem_ofPred_eq, hw₂_eq, sum_zeroMeanProj]
  let Ψ : (V → ℝ) → ℝ := fun w ↦ E w - L w
  have hΨ_conv : ConvexOn ℝ Set.univ Ψ := by
    refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
    have hE := hconv.2 (Set.mem_univ x) (Set.mem_univ y) hp hq hpq
    have hL : L (p • x + q • y) = p * L x + q * L y := by simp [map_add, map_smul, smul_eq_mul]
    simp only [smul_eq_mul] at hE ⊢
    dsimp only [Ψ]
    linarith
  have hΨ₁ :=
    ((hasFDerivAt_add_const_of_shift hshift hu₁ c₁).sub L.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl : Ψ =ᶠ[𝓝 w₁] _)
  have hΨ₂ :=
    ((hasFDerivAt_add_const_of_shift hshift hu₂ c₂).sub L.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl : Ψ =ᶠ[𝓝 w₂] _)
  have hmin₁ : ∀ z : V → ℝ, Ψ w₁ ≤ Ψ z :=
    le_of_convexOn_univ_hasFDerivAt_zero hΨ_conv (sub_self L) hΨ₁
  have hmin₂ : ∀ z : V → ℝ, Ψ w₂ ≤ Ψ z :=
    le_of_convexOn_univ_hasFDerivAt_zero hΨ_conv (sub_self L) hΨ₂
  have hΨ_eq : Ψ w₁ = Ψ w₂ := le_antisymm (hmin₁ w₂) (hmin₂ w₁)
  have hw_eq : w₁ = w₂ := by
    by_contra hne
    have hstrict := hsconv.2 hw₁_mem hw₂_mem hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hLmid :
        L ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) = (1 / 2 : ℝ) * L w₁ + (1 / 2 : ℝ) * L w₂ := by
      simp [map_add, map_smul, smul_eq_mul]
    have hmid_lt : Ψ ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) < Ψ w₁ := by
      simp only [smul_eq_mul] at hstrict
      dsimp only [Ψ] at hΨ_eq ⊢
      linarith
    exact not_lt_of_ge (hmin₁ ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂)) hmid_lt
  refine ⟨c₁ - c₂, ?_⟩
  ext v
  have hv := congrFun hw_eq v
  dsimp only [w₁, w₂] at hv
  linarith

/-- Non-vacuity witness on `[Nontrivial (Fin 2)]`: the explicit potential
`E(u) = (u 0 - u 1)^2 + (u 0 + u 1)` simultaneously satisfies `ConvexOn ℝ Set.univ E`,
`StrictConvexOn ℝ {u | ∑ v, u v = 0} E`, `E (fun v ↦ u v + c) = E u + 2 * c`, and equal Fréchet
derivatives at distinct points `![1, 0] ≠ ![3, 2]` differing by a constant shift. -/
private theorem exists_nontrivial_strictConvexOn_zeroMean_witness :
    ∃ (E : (Fin 2 → ℝ) → ℝ) (L : (Fin 2 → ℝ) →L[ℝ] ℝ) (u₁ u₂ : Fin 2 → ℝ),
      u₁ ≠ u₂ ∧
      ConvexOn ℝ Set.univ E ∧
      StrictConvexOn ℝ {u : Fin 2 → ℝ | ∑ v : Fin 2, u v = 0} E ∧
      (∀ (u : Fin 2 → ℝ) (c : ℝ), E (fun v ↦ u v + c) = E u + 2 * c) ∧
      HasFDerivAt E L u₁ ∧ HasFDerivAt E L u₂ ∧
      ∃ c : ℝ, u₂ = fun v ↦ u₁ v + c := by
  let p₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let E : (Fin 2 → ℝ) → ℝ := fun u ↦ (u 0 - u 1) ^ 2 + (u 0 + u 1)
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ := (3 : ℝ) • p₀ + (-1 : ℝ) • p₁
  let u₁ : Fin 2 → ℝ := ![1, 0]
  let u₂ : Fin 2 → ℝ := ![3, 2]
  have hconv : ConvexOn ℝ Set.univ E := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [E, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdiff : a * (x 0 - x 1) ^ 2 + b * (y 0 - y 1) ^ 2 -
        (a * x 0 + b * y 0 - (a * x 1 + b * y 1)) ^ 2 =
        a * b * ((x 0 - x 1) - (y 0 - y 1)) ^ 2 := by
      calc a * (x 0 - x 1) ^ 2 + b * (y 0 - y 1) ^ 2 -
            (a * x 0 + b * y 0 - (a * x 1 + b * y 1)) ^ 2
          = (a + b) * (a * (x 0 - x 1) ^ 2 + b * (y 0 - y 1) ^ 2) -
            (a * (x 0 - x 1) + b * (y 0 - y 1)) ^ 2 := by
              rw [hab]
              ring
        _ = a * b * ((x 0 - x 1) - (y 0 - y 1)) ^ 2 := by ring
    have hnn : 0 ≤ a * b * ((x 0 - x 1) - (y 0 - y 1)) ^ 2 := by positivity
    have hlin : a * (x 0 + x 1) + b * (y 0 + y 1) =
        (a * x 0 + b * y 0) + (a * x 1 + b * y 1) := by ring
    linarith
  have hsconv : StrictConvexOn ℝ {u : Fin 2 → ℝ | ∑ v : Fin 2, u v = 0} E := by
    refine ⟨?_, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    · intro x hx y hy a b _ _ _
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hx hy ⊢
      nlinarith
    · simp only [Set.mem_ofPred_eq, Fin.sum_univ_two] at hx hy
      have hx0 : x 0 ≠ y 0 := fun h0 ↦ hxy (by
        ext i
        fin_cases i
        · exact h0
        · change x 1 = y 1
          linarith)
      have hsq : 0 < ((x 0 - x 1) - (y 0 - y 1)) ^ 2 :=
        sq_pos_of_ne_zero (by
          intro h
          apply hx0
          linarith)
      have hpos : 0 < a * b * ((x 0 - x 1) - (y 0 - y 1)) ^ 2 := mul_pos (mul_pos ha hb) hsq
      simp only [E, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hdiff : a * (x 0 - x 1) ^ 2 + b * (y 0 - y 1) ^ 2 -
          (a * x 0 + b * y 0 - (a * x 1 + b * y 1)) ^ 2 =
          a * b * ((x 0 - x 1) - (y 0 - y 1)) ^ 2 := by
        calc a * (x 0 - x 1) ^ 2 + b * (y 0 - y 1) ^ 2 -
              (a * x 0 + b * y 0 - (a * x 1 + b * y 1)) ^ 2
            = (a + b) * (a * (x 0 - x 1) ^ 2 + b * (y 0 - y 1) ^ 2) -
              (a * (x 0 - x 1) + b * (y 0 - y 1)) ^ 2 := by
                rw [hab]
                ring
          _ = a * b * ((x 0 - x 1) - (y 0 - y 1)) ^ 2 := by ring
      linarith
  have hshift : ∀ (u : Fin 2 → ℝ) (c : ℝ), E (fun v ↦ u v + c) = E u + 2 * c := fun u c ↦ by
    dsimp [E]
    ring
  have hfderiv : ∀ u : Fin 2 → ℝ, u 0 - u 1 = 1 → HasFDerivAt E L u := fun u hu ↦ by
    have hd_sub : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 - w 1) (p₀ - p₁) u :=
      p₀.hasFDerivAt.sub p₁.hasFDerivAt
    have hd_add : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 + w 1) (p₀ + p₁) u :=
      p₀.hasFDerivAt.add p₁.hasFDerivAt
    have hd_sq : HasFDerivAt (fun w : Fin 2 → ℝ ↦ (w 0 - w 1) ^ 2)
        ((u 0 - u 1) • (p₀ - p₁) + (u 0 - u 1) • (p₀ - p₁)) u :=
      (hd_sub.mul hd_sub).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        change (w 0 - w 1) ^ 2 = (w 0 - w 1) * (w 0 - w 1)
        exact sq (w 0 - w 1))
    refine (hd_sq.add hd_add).congr_fderiv ?_
    ext h
    simp only [L, p₀, p₁, hu, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hu₁ : HasFDerivAt E L u₁ := hfderiv u₁ (by simp [u₁])
  have hu₂ : HasFDerivAt E L u₂ := hfderiv u₂ (by
    dsimp [u₂]
    norm_num)
  have hne : u₁ ≠ u₂ := fun h ↦ by
    have h0 := congrFun h 0
    simp [u₁, u₂] at h0
  exact ⟨E, L, u₁, u₂, hne, hconv, hsconv, hshift, hu₁, hu₂,
    eq_add_const_of_hasFDerivAt_eq_of_strictConvexOn_zeroMean hconv hsconv hshift hu₁ hu₂⟩

/-! ### Part 1b: Canonical Line-Integral Variational Potential Under Standard Lean Axioms -/

/-- Canonical variational curvature $1$-form associated with a family of marked polyhedral metrics
`metricAt : (V → ℝ) → PolyhedralMetric S embed`:
$\alpha(u)(h) = \sum_{v \in V} K_v(g(u))\, h_v$. -/
private def glswCurvatureForm {S : Type} [TopologicalSpace S] {V : Type*} [Fintype V]
    {embed : V ↪ S} (metricAt : (V → ℝ) → PolyhedralMetric S embed) (u : V → ℝ) :
    (V → ℝ) →L[ℝ] ℝ :=
  ∑ v : V, (metricAt u).vertexCurvature v •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v

/-- Canonical global variational energy functional associated with `metricAt`, defined as the
straight-line Poincaré potential from `0`:
$\mathcal{E}(u) = \int_0^1 \sum_{v \in V} K_v(g(t u))\, u_v\, dt$. -/
def glswEnergy {S : Type} [TopologicalSpace S] {V : Type*} [Fintype V] {embed : V ↪ S}
    (metricAt : (V → ℝ) → PolyhedralMetric S embed) (u : V → ℝ) : ℝ :=
  Convex.segmentPotential (glswCurvatureForm metricAt) 0 u

/-- Normalization at the origin: `glswEnergy metricAt 0 = 0`. -/
@[simp]
theorem glswEnergy_zero {S : Type} [TopologicalSpace S] {V : Type*} [Fintype V] {embed : V ↪ S}
    (metricAt : (V → ℝ) → PolyhedralMetric S embed) :
    glswEnergy metricAt 0 = 0 :=
  Convex.segmentPotential_self (glswCurvatureForm metricAt) 0

private lemma contDiff_glswCurvatureForm {S : Type} [TopologicalSpace S] {V : Type*} [Fintype V]
    {embed : V ↪ S} {metricAt : (V → ℝ) → PolyhedralMetric S embed}
    (hC1 : ContDiff ℝ 1 (fun u : V → ℝ ↦ (metricAt u).vertexCurvature)) :
    ContDiff ℝ 1 (glswCurvatureForm metricAt) := by
  unfold glswCurvatureForm
  exact ContDiff.sum fun v _ ↦
    ((contDiff_pi.mp hC1) v).smul contDiff_const

private lemma mem_closure_interior_of_pennerCone {V : Type*} [Finite V] {A : Set (V → ℝ)}
    (hcone : IsPennerPolyhedralCone A) (hint : (interior A).Nonempty) {u : V → ℝ} (hu : u ∈ A) :
    u ∈ closure (interior A) := by
  let h : (V → ℝ) ≃ₜ PositiveOrthant V := pennerHomeomorph V
  let emb : PositiveOrthant V → (V → ℝ) := Subtype.val
  have hemb_open : Topology.IsOpenEmbedding emb :=
    (isOpen_positiveOrthant V).isOpenEmbedding_subtypeVal
  let P : Set (V → ℝ) := pennerCoord '' A
  have hP_eq : P = emb '' (h '' A) := by
    rw [Set.image_image]
    exact Set.image_congr fun w _ ↦ (pennerHomeomorph_apply_coe w).symm
  have hP_int : interior P = emb '' (h '' interior A) := by
    refine le_antisymm ?_ (interior_maximal ?_ ?_)
    · rintro z hz
      obtain ⟨w, -, rfl⟩ := hP_eq ▸ interior_subset hz
      have hpre_open : IsOpen (emb ⁻¹' interior P) := isOpen_interior.preimage hemb_open.continuous
      have hpre_sub : emb ⁻¹' interior P ⊆ h '' A := fun y hy ↦ by
        obtain ⟨y', hy', hy_eq⟩ := hP_eq ▸ interior_subset hy
        exact hemb_open.injective hy_eq ▸ hy'
      refine ⟨w, ?_, rfl⟩
      rw [h.image_interior]
      exact interior_maximal hpre_sub hpre_open hz
    · rintro z ⟨y, hy, rfl⟩
      rw [hP_eq]
      exact ⟨y, Set.image_mono interior_subset hy, rfl⟩
    · rw [h.image_interior]
      exact hemb_open.isOpenMap _ isOpen_interior
  have hintP : (interior P).Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hint
    rw [hP_int]
    exact ⟨emb (h w₀), ⟨h w₀, ⟨w₀, hw₀, rfl⟩, rfl⟩⟩
  have hcl : P ⊆ closure (interior P) := by
    rw [hcone.convex_image.closure_interior_eq_closure_of_nonempty_interior hintP]
    exact subset_closure
  have huP : pennerCoord u ∈ closure (interior P) := hcl ⟨u, hu, rfl⟩
  rw [hP_int, ← pennerHomeomorph_apply_coe u] at huP
  have hu_pos : h u ∈ closure (h '' interior A) := by
    rw [hemb_open.isEmbedding.closure_eq_preimage_closure_image]
    exact huP
  rw [← h.image_closure] at hu_pos
  obtain ⟨w, hw_cl, hw_eq⟩ := hu_pos
  exact h.injective hw_eq ▸ hw_cl

private lemma surfaceHessian_continuousOn_admissible {S : Type} [TopologicalSpace S] {V : Type*}
    [Finite V] [DecidableEq V] {embed : V ↪ S} {g : PolyhedralMetric S embed}
    (T : GeodesicTriangulation g) (v w : V) :
    ContinuousOn (fun u : V → ℝ ↦ T.surfaceHessian u v w) T.AdmissibleSet := by
  cases nonempty_fintype V
  have hAdm : T.AdmissibleSet = {u | T.IsAdmissible u} :=
    Set.ext fun _ ↦ T.mem_admissibleSet_iff
  have hcd : ContDiffOn ℝ (2 : ℕ∞ω) T.luoSurfaceEnergy T.AdmissibleSet := by
    rw [hAdm]
    exact_mod_cast T.contDiffOn_luoSurfaceEnergy (n := 2)
  have hdf : ContDiffOn ℝ (1 : ℕ∞ω) (fderiv ℝ T.luoSurfaceEnergy) T.AdmissibleSet :=
    (hcd.fderiv_of_isOpen T.isOpen_admissibleSet (by norm_num)).of_le le_rfl
  have hcont_fd : ContinuousOn
      (fun u : V → ℝ ↦ fderiv ℝ (fun x : V → ℝ ↦ fderiv ℝ T.luoSurfaceEnergy x (Pi.single v 1)) u)
      T.AdmissibleSet :=
    ((hdf.clm_apply contDiffOn_const).fderiv_of_isOpen (m := 0) T.isOpen_admissibleSet
      (by norm_num)).continuousOn
  have hev_eq : ∀ u ∈ T.AdmissibleSet,
      (fun x : V → ℝ ↦ fderiv ℝ T.luoSurfaceEnergy x (Pi.single v 1)) =ᶠ[𝓝 u]
        (fun x : V → ℝ ↦ T.scaledCurvature x v) := fun u hu ↦ by
    filter_upwards [T.isOpen_admissibleSet.mem_nhds hu] with x hx
    rw [(T.hasFDerivAt_luoSurfaceEnergy (T.mem_admissibleSet_iff.mp hx)).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine (hcont_fd.clm_apply
    (continuousOn_const : ContinuousOn (fun _ : V → ℝ ↦ Pi.single w (1 : ℝ)) T.AdmissibleSet)).congr
    fun u hu ↦ ?_
  dsimp only
  rw [(hev_eq u hu).fderiv_eq,
    (T.hasFDerivAt_scaledCurvature (T.mem_admissibleSet_iff.mp hu) v).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma fderiv_glswCurvatureForm_eq_surfaceHessian {S : Type} [TopologicalSpace S]
    {V : Type*} [Fintype V] [DecidableEq V] {embed : V ↪ S}
    {metricAt : (V → ℝ) → PolyhedralMetric S embed} {k : ℕ}
    {cell : Fin k → Set (V → ℝ)} {refPt : Fin k → (V → ℝ)}
    {cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j))}
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hint : ∀ j : Fin k, (interior (cell j)).Nonempty)
    (hcell : ∀ (j : Fin k) {u : V → ℝ}, u ∈ cell j →
      (cellTri j).IsAdmissible (u - refPt j) ∧
      (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j))
    (hC1 : ContDiff ℝ 1 (fun u : V → ℝ ↦ (metricAt u).vertexCurvature))
    {j : Fin k} {u : V → ℝ} (hu : u ∈ cell j) (h₁ h₂ : V → ℝ) :
    fderiv ℝ (glswCurvatureForm metricAt) u h₁ h₂ =
      dotProduct h₁ (((cellTri j).surfaceHessian (u - refPt j)).mulVec h₂) := by
  have hf_cont : Continuous (fun z : V → ℝ ↦ fderiv ℝ (glswCurvatureForm metricAt) z h₁ h₂) := by
    have hfd_cont : Continuous (fderiv ℝ (glswCurvatureForm metricAt)) :=
      (contDiff_glswCurvatureForm hC1).continuous_fderiv one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ h₂).continuous.comp
      ((ContinuousLinearMap.apply ℝ ((V → ℝ) →L[ℝ] ℝ) h₁).continuous.comp hfd_cont))
  have hcont_sum : ∀ (s : Finset V) {F : V → (V → ℝ) → ℝ},
      (∀ i ∈ s, ContinuousOn (F i) (cell j)) →
      ContinuousOn (fun z ↦ ∑ i ∈ s, F i z) (cell j) := fun s F hF ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  have hr_cont : ContinuousOn
      (fun z : V → ℝ ↦ dotProduct h₁ (((cellTri j).surfaceHessian (z - refPt j)).mulVec h₂))
      (cell j) := by
    simp only [dotProduct, Matrix.mulVec]
    refine hcont_sum Finset.univ fun v _ ↦ ContinuousOn.mul continuousOn_const ?_
    refine hcont_sum Finset.univ fun w _ ↦ ContinuousOn.mul ?_ continuousOn_const
    exact (surfaceHessian_continuousOn_admissible (cellTri j) v w).comp
      (continuous_id.sub continuous_const).continuousOn
      fun z hz ↦ (cellTri j).mem_admissibleSet_iff.mpr (hcell j hz).1
  have heq_int : ∀ z ∈ interior (cell j),
      fderiv ℝ (glswCurvatureForm metricAt) z h₁ h₂ =
        dotProduct h₁ (((cellTri j).surfaceHessian (z - refPt j)).mulVec h₂) := fun z hz ↦ by
    have hK_deriv : ∀ v : V, HasFDerivAt (fun x : V → ℝ ↦ (metricAt x).vertexCurvature v)
        (∑ w : V, (cellTri j).surfaceHessian (z - refPt j) v w •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) w) z := fun v ↦ by
      have hsc := ((cellTri j).hasFDerivAt_scaledCurvature (hcell j (interior_subset hz)).1 v).comp
        z (((hasFDerivAt_id z).sub_const (refPt j)))
      refine (hsc.congr_of_eventuallyEq ?_).congr_fderiv (ContinuousLinearMap.comp_id _)
      filter_upwards [isOpen_interior.mem_nhds hz] with y hy
      exact congrFun (hcell j (interior_subset hy)).2 v
    have hform_deriv : HasFDerivAt (glswCurvatureForm metricAt)
        (∑ v : V, ContinuousLinearMap.smulRight
          (∑ w : V, (cellTri j).surfaceHessian (z - refPt j) v w •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) w)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v)) z := by
      unfold glswCurvatureForm
      exact HasFDerivAt.fun_sum fun v _ ↦
        (hK_deriv v).smul_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v)
    rw [hform_deriv.fderiv]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [((cellTri j).surfaceHessian_isSymm (z - refPt j)).apply v w]
    ring
  have hcl : u ∈ closure (interior (cell j)) :=
    mem_closure_interior_of_pennerCone (hcone j) (hint j) hu
  have hne : (𝓝[interior (cell j)] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend_rhs : Tendsto
      (fun z : V → ℝ ↦ dotProduct h₁ (((cellTri j).surfaceHessian (z - refPt j)).mulVec h₂))
      (𝓝[interior (cell j)] u)
      (𝓝 (dotProduct h₁ (((cellTri j).surfaceHessian (u - refPt j)).mulVec h₂))) :=
    (hr_cont u hu).mono_left (nhdsWithin_mono u interior_subset)
  exact @tendsto_nhds_unique _ _ _ _ _ _ _ _ hne
    (hf_cont.continuousAt.tendsto.mono_left inf_le_left)
    (htend_rhs.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (heq_int z hz).symm))

private lemma fderiv_glswCurvatureForm_symm {S : Type} [TopologicalSpace S] {V : Type*} [Fintype V]
    {embed : V ↪ S} {metricAt : (V → ℝ) → PolyhedralMetric S embed} {k : ℕ}
    {cell : Fin k → Set (V → ℝ)} {refPt : Fin k → (V → ℝ)}
    {cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j))}
    (hcover : (⋃ j : Fin k, cell j) = Set.univ)
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hint : ∀ j : Fin k, (interior (cell j)).Nonempty)
    (hcell : ∀ (j : Fin k) {u : V → ℝ}, u ∈ cell j →
      (cellTri j).IsAdmissible (u - refPt j) ∧
      (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j))
    (hC1 : ContDiff ℝ 1 (fun u : V → ℝ ↦ (metricAt u).vertexCurvature))
    (z h₁ h₂ : V → ℝ) :
    fderiv ℝ (glswCurvatureForm metricAt) z h₁ h₂ =
      fderiv ℝ (glswCurvatureForm metricAt) z h₂ h₁ := by
  classical
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ z)
  rw [fderiv_glswCurvatureForm_eq_surfaceHessian hcone hint hcell hC1 hj h₁ h₂,
    fderiv_glswCurvatureForm_eq_surfaceHessian hcone hint hcell hC1 hj h₂ h₁]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ by
    rw [((cellTri j).surfaceHessian_isSymm (z - refPt j)).apply w v]
    ring

/-- **First variation of `glswEnergy`** (under standard Lean axioms):
$D\mathcal{E}(u)(h) = \sum_{v \in V} K_v(g(u))\, h_v$. -/
theorem hasFDerivAt_glswEnergy {S : Type} [TopologicalSpace S] {V : Type*} [Fintype V]
    {embed : V ↪ S} {metricAt : (V → ℝ) → PolyhedralMetric S embed} {k : ℕ}
    {cell : Fin k → Set (V → ℝ)} {refPt : Fin k → (V → ℝ)}
    {cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j))}
    (hcover : (⋃ j : Fin k, cell j) = Set.univ)
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hint : ∀ j : Fin k, (interior (cell j)).Nonempty)
    (hcell : ∀ (j : Fin k) {u : V → ℝ}, u ∈ cell j →
      (cellTri j).IsAdmissible (u - refPt j) ∧
      (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j))
    (hC1 : ContDiff ℝ 1 (fun u : V → ℝ ↦ (metricAt u).vertexCurvature))
    (u : V → ℝ) :
    HasFDerivAt (glswEnergy metricAt)
      (∑ v : V, (metricAt u).vertexCurvature v •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) u := by
  let α := glswCurvatureForm metricAt
  let f : (V → ℝ) → ℝ → ℝ := fun x t ↦ α (t • x) x
  let df : (V → ℝ) → ℝ → ((V → ℝ) →L[ℝ] ℝ) := fun x t ↦
    ((fderiv ℝ α (t • x)).flip x).comp (t • ContinuousLinearMap.id ℝ (V → ℝ)) + α (t • x)
  have hα : ContDiff ℝ 1 α := contDiff_glswCurvatureForm hC1
  have hderiv_u : ∀ t ∈ uIcc (0 : ℝ) 1, HasFDerivAt (fun y ↦ f y t) (df u t) u := fun t _ ↦ by
    have haff : HasFDerivAt (fun y : V → ℝ ↦ t • y) (t • ContinuousLinearMap.id ℝ (V → ℝ)) u :=
      (hasFDerivAt_id u).const_smul t
    exact ((hα.differentiable one_ne_zero (t • u)).hasFDerivAt.comp u haff).clm_apply
      (hasFDerivAt_id u) |>.congr_fderiv (by
        ext w
        dsimp only [df]
        simp only [add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, smul_apply,
          ContinuousLinearMap.id_apply, Function.comp_apply, id_eq, add_comm])
  have hf_cd : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ uIcc (0 : ℝ) 1) := by
    let seg : (V → ℝ) × ℝ → (V → ℝ) := fun q ↦ q.2 • q.1
    have hseg : ContDiff ℝ 1 seg := contDiff_snd.smul contDiff_fst
    exact (hα.comp hseg).clm_apply contDiff_fst |>.contDiffOn
  have hfd_int := hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume) (x₀ := u)
    Filter.univ_mem isCompact_uIcc (by simp) (subset_refl _) hf_cd
  have hpot : glswEnergy metricAt = fun x ↦ ∫ t in uIcc (0 : ℝ) 1, f x t := funext fun x ↦ by
    rw [glswEnergy, Convex.segmentPotential_def,
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    simp [α, f]
  change HasFDerivAt (glswEnergy metricAt) (α u) u
  rw [hpot]
  refine hfd_int.congr_fderiv ?_
  ext h
  have hα_fd := hα.continuous_fderiv one_ne_zero
  have hline : Continuous (fun t : ℝ ↦ t • u) := continuous_id.smul continuous_const
  have hcont_t : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (fun x ↦ f x t) u) (Icc (0 : ℝ) 1) := by
    refine ContinuousOn.congr ?_ fun t ht ↦
      (hderiv_u t (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)).fderiv
    have h1 : ContinuousOn (fun t : ℝ ↦ (fderiv ℝ α (t • u)).flip u) (Icc (0 : ℝ) 1) :=
      ((ContinuousLinearMap.flipₗᵢ ℝ (V → ℝ) (V → ℝ) ℝ).continuous.comp
        (hα_fd.comp hline)).continuousOn.clm_apply continuousOn_const
    exact (h1.clm_comp (continuousOn_id.smul continuousOn_const)).add
      (hα.continuous.comp hline).continuousOn
  change (ContinuousLinearMap.apply ℝ ℝ h)
      (∫ t in uIcc (0 : ℝ) 1, fderiv ℝ (fun x ↦ f x t) u) = α u h
  rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1), MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [← (ContinuousLinearMap.apply ℝ ℝ h).intervalIntegral_comp_comm
    (hcont_t.intervalIntegrable_of_Icc zero_le_one)]
  simp only [ContinuousLinearMap.apply_apply]
  have hftc : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s * α (s • u) h) ((fderiv ℝ (fun x ↦ f x t) u) h) t :=
    fun t ht ↦ by
      have hz_t : HasDerivAt (fun s : ℝ ↦ s • u) u t :=
        ((hasDerivAt_id' t).smul_const u).congr_deriv (one_smul _ _)
      have hval_t : HasDerivAt (fun s : ℝ ↦ α (s • u) h) ((fderiv ℝ α (t • u) u) h) t :=
        (((hα.differentiable one_ne_zero (t • u)).hasFDerivAt.comp_hasDerivAt t hz_t).clm_apply
          (hasDerivAt_const t h)).congr_deriv (by simp)
      refine ((hasDerivAt_id' t).mul hval_t).congr_deriv ?_
      rw [(hderiv_u t ht).fderiv]
      simp only [df, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq, one_mul,
        map_smul, smul_eq_mul]
      rw [fderiv_glswCurvatureForm_symm hcover hcone hint hcell hC1 (t • u) h u]
      ring
  have hcont_iv : IntervalIntegrable (fun t ↦ (fderiv ℝ (fun x ↦ f x t) u) h)
      MeasureTheory.volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ ℝ h).continuous.comp_continuousOn
      hcont_t).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hcont_iv]
  simp only [one_mul, one_smul, zero_mul, sub_zero]

/-- **Global $C^2$ regularity of `glswEnergy`** (under standard Lean axioms). -/
theorem contDiff_two_glswEnergy {S : Type} [TopologicalSpace S] {V : Type*} [Fintype V]
    {embed : V ↪ S} {metricAt : (V → ℝ) → PolyhedralMetric S embed} {k : ℕ}
    {cell : Fin k → Set (V → ℝ)} {refPt : Fin k → (V → ℝ)}
    {cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j))}
    (hcover : (⋃ j : Fin k, cell j) = Set.univ)
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hint : ∀ j : Fin k, (interior (cell j)).Nonempty)
    (hcell : ∀ (j : Fin k) {u : V → ℝ}, u ∈ cell j →
      (cellTri j).IsAdmissible (u - refPt j) ∧
      (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j))
    (hC1 : ContDiff ℝ 1 (fun u : V → ℝ ↦ (metricAt u).vertexCurvature)) :
    ContDiff ℝ 2 (glswEnergy metricAt) := by
  have hfd := hasFDerivAt_glswEnergy hcover hcone hint hcell hC1
  have hdiff : Differentiable ℝ (glswEnergy metricAt) := fun u ↦ (hfd u).differentiableAt
  have hfeq : fderiv ℝ (glswEnergy metricAt) = glswCurvatureForm metricAt :=
    funext fun u ↦ (hfd u).fderiv
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨hdiff, fun h ↦ by simp at h, ?_⟩
  rw [hfeq]
  exact contDiff_glswCurvatureForm hC1

/-- **Strict convexity of `glswEnergy` on the zero-mean hyperplane `{u | ∑ v, u v = 0}`** (under
standard Lean axioms). -/
theorem strictConvexOn_zeroMean_glswEnergy {S : Type} [TopologicalSpace S] {V : Type*} [Fintype V]
    {embed : V ↪ S} {metricAt : (V → ℝ) → PolyhedralMetric S embed} {k : ℕ}
    {cell : Fin k → Set (V → ℝ)} {refPt : Fin k → (V → ℝ)}
    {cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j))}
    (hcover : (⋃ j : Fin k, cell j) = Set.univ)
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hint : ∀ j : Fin k, (interior (cell j)).Nonempty)
    (hcell : ∀ (j : Fin k) {u : V → ℝ}, u ∈ cell j →
      (cellTri j).IsAdmissible (u - refPt j) ∧
      (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j))
    (hC1 : ContDiff ℝ 1 (fun u : V → ℝ ↦ (metricAt u).vertexCurvature)) :
    StrictConvexOn ℝ {u : V → ℝ | ∑ v : V, u v = 0} (glswEnergy metricAt) := by
  classical
  have hfd := hasFDerivAt_glswEnergy hcover hcone hint hcell hC1
  have hconv_set : Convex ℝ {u : V → ℝ | ∑ v : V, u v = 0} :=
    fun x hx y hy a b _ _ _ ↦ by
      change ∑ v : V, (a • x + b • y) v = 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, show ∑ v : V, x v = 0 from hx, show ∑ v : V, y v = 0 from hy]
      ring
  refine ⟨hconv_set, fun y hy x hx hne a b ha hb hab ↦ ?_⟩
  let d : V → ℝ := x - y
  have hd_sum : ∑ v : V, d v = 0 := by
    simp only [d, Pi.sub_apply, Finset.sum_sub_distrib, show ∑ v : V, x v = 0 from hx,
      show ∑ v : V, y v = 0 from hy, sub_zero]
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hd_nonconst : ¬ (∀ v w : V, d v = d w) := fun hconst ↦ by
    apply hd_ne
    ext v
    by_cases hv : ∃ w : V, True
    · have hsum_v : ∑ w : V, d w = (Fintype.card V : ℝ) * d v := by
        simp_rw [fun w ↦ hconst w v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_ne : (Fintype.card V : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨v⟩).ne'
      rw [hd_sum] at hsum_v
      exact (mul_eq_zero.mp hsum_v.symm).resolve_left hcard_ne
    · exact absurd ⟨v, trivial⟩ hv
  have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ y + t • d) d s := fun s ↦
    (((hasDerivAt_id s).smul_const d).const_add y).congr_deriv (one_smul _ _)
  have hsc1d : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ glswEnergy metricAt (y + t • d)) := by
    refine strictConvexOn_of_deriv2_pos' convex_univ
      (fun t _ ↦ ((hfd (y + t • d)).comp_hasDerivAt t (hline t)).continuousAt.continuousWithinAt)
      fun t _ ↦ ?_
    have hev : deriv (fun s : ℝ ↦ glswEnergy metricAt (y + s • d)) =
        fun s : ℝ ↦ glswCurvatureForm metricAt (y + s • d) d := funext fun s ↦
      ((hfd (y + s • d)).comp_hasDerivAt s (hline s)).deriv
    change 0 < deriv (deriv (fun s : ℝ ↦ glswEnergy metricAt (y + s • d))) t
    rw [hev]
    have hα_d : HasFDerivAt (glswCurvatureForm metricAt)
        (fderiv ℝ (glswCurvatureForm metricAt) (y + t • d)) (y + t • d) :=
      ((contDiff_glswCurvatureForm hC1).differentiable one_ne_zero (y + t • d)).hasFDerivAt
    have hd2 : HasDerivAt (fun s : ℝ ↦ glswCurvatureForm metricAt (y + s • d) d)
        (fderiv ℝ (glswCurvatureForm metricAt) (y + t • d) d d) t :=
      ((hα_d.comp_hasDerivAt t (hline t)).clm_apply (hasDerivAt_const t d)).congr_deriv
        (by rw [map_zero, add_zero])
    rw [hd2.deriv]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ (y + t • d))
    rw [fderiv_glswCurvatureForm_eq_surfaceHessian hcone hint hcell hC1 hj d d]
    have hadm := (hcell j hj).1
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      ((cellTri j).surfaceHessian_posSemidef hadm)).2 d
    simp only [star_trivial] at hpsd
    refine lt_of_le_of_ne hpsd fun heq ↦ hd_nonconst ?_
    exact ((cellTri j).surfaceHessian_quadForm_eq_zero_iff hadm d).mp heq.symm
  simpa [smul_eq_mul, d, show y + b • (x - y) = a • y + b • x by
    rw [show a = 1 - b by linarith]; module] using
    hsc1d.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_ne_one ha hb hab

/-- **Cellwise coincidence of `glswEnergy` and `luoSurfaceEnergy`** (under standard Lean axioms):
on each Penner Delaunay cell `cell j`, `glswEnergy metricAt u` agrees up to the cell constant
`glswEnergy metricAt (refPt j)` with `(cellTri j).luoSurfaceEnergy (u - refPt j)`. -/
theorem glswEnergy_sub_luoSurfaceEnergy_eq {S : Type} [TopologicalSpace S] {V : Type*} [Fintype V]
    {embed : V ↪ S} {metricAt : (V → ℝ) → PolyhedralMetric S embed} {k : ℕ}
    {cell : Fin k → Set (V → ℝ)} {refPt : Fin k → (V → ℝ)}
    {cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j))}
    (hcover : (⋃ j : Fin k, cell j) = Set.univ)
    (href : ∀ j : Fin k, refPt j ∈ cell j)
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hint : ∀ j : Fin k, (interior (cell j)).Nonempty)
    (hcell : ∀ (j : Fin k) {u : V → ℝ}, u ∈ cell j →
      (cellTri j).IsAdmissible (u - refPt j) ∧
      (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j))
    (hC1 : ContDiff ℝ 1 (fun u : V → ℝ ↦ (metricAt u).vertexCurvature))
    (j : Fin k) {u : V → ℝ} (hu : u ∈ cell j) :
    glswEnergy metricAt u - (cellTri j).luoSurfaceEnergy (u - refPt j) =
      glswEnergy metricAt (refPt j) := by
  have hfd := hasFDerivAt_glswEnergy hcover hcone hint hcell hC1
  let z₀ : V → ℝ := pennerCoord (refPt j)
  let z₁ : V → ℝ := pennerCoord u
  have hz_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • z₀ + t • z₁ ∈ pennerCoord '' cell j := fun t ht ↦
    (hcone j).convex_image ⟨refPt j, href j, rfl⟩ ⟨u, hu, rfl⟩
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hz_pos : ∀ t : ℝ, ∀ v : V, t ∈ Set.Icc (0 : ℝ) 1 → 0 < (1 - t) * z₀ v + t * z₁ v :=
    fun t v ht ↦ by
      obtain ⟨w, -, hw⟩ := hz_mem t ht
      have hpos := mem_positiveOrthant_iff.mp (pennerCoord_mem_positiveOrthant w) v
      rw [hw] at hpos
      simpa using hpos
  let γ : ℝ → V → ℝ := fun t v ↦ -Real.log ((1 - t) * z₀ v + t * z₁ v)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ cell j := fun t ht ↦ by
    obtain ⟨w, hw, hw_eq⟩ := hz_mem t ht
    have hpeq : pennerCoord (γ t) = pennerCoord w := by
      ext v
      rw [pennerCoord_apply, neg_neg, Real.exp_log (hz_pos t v ht)]
      exact congrFun hw_eq.symm v
    exact pennerCoord_injective hpeq ▸ hw
  have hγ0 : γ 0 = refPt j := by
    ext v
    simp [γ, z₀, pennerCoord_apply]
  have hγ1 : γ 1 = u := by
    ext v
    simp [γ, z₁, pennerCoord_apply]
  let φ : ℝ → ℝ := fun t ↦ glswEnergy metricAt (γ t) - (cellTri j).luoSurfaceEnergy (γ t - refPt j)
  have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ γ' : V → ℝ, HasDerivAt γ γ' t := fun t ht ↦ by
    let γ' : V → ℝ := fun v ↦ -((z₁ v - z₀ v) / ((1 - t) * z₀ v + t * z₁ v))
    have hcomp : ∀ v : V, HasDerivAt (fun s : ℝ ↦ γ s v) (γ' v) t := fun v ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * z₀ v + s * z₁ v) (z₁ v - z₀ v) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * z₀ v) (-1 * z₀ v) t :=
          ((hasDerivAt_id' t).const_sub 1).mul_const (z₀ v)
        have h2 : HasDerivAt (fun s : ℝ ↦ s * z₁ v) (1 * z₁ v) t :=
          (hasDerivAt_id' t).mul_const (z₁ v)
        exact (h1.add h2).congr_deriv (by ring)
      exact ((hlin.log (hz_pos t v ht).ne').neg).congr_deriv (by ring)
    have hfd_γ : HasFDerivAt γ
        (ContinuousLinearMap.pi fun v ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (γ' v)) t :=
      hasFDerivAt_pi.mpr fun v ↦ (hcomp v).hasFDerivAt
    exact ⟨γ', hfd_γ.hasDerivAt.congr_deriv (by ext v; simp)⟩
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ 0 t := fun t ht ↦ by
    obtain ⟨γ', hγ'⟩ := hγ_deriv t ht
    have hm := hγ_mem t ht
    have hadm := (hcell j hm).1
    have hcurv := (hcell j hm).2
    have h1 : HasDerivAt (fun s : ℝ ↦ glswEnergy metricAt (γ s))
        ((∑ v : V, (metricAt (γ t)).vertexCurvature v •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) γ') t :=
      (hfd (γ t)).comp_hasDerivAt t hγ'
    have h2 : HasDerivAt (fun s : ℝ ↦ (cellTri j).luoSurfaceEnergy (γ s - refPt j))
        ((∑ v : V, (metricAt (γ t)).vertexCurvature v •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) γ') t := by
      have hsub := ((cellTri j).hasFDerivAt_luoSurfaceEnergy hadm).comp (γ t)
        ((hasFDerivAt_id (γ t)).sub_const (refPt j))
      have hsub' := (hsub.congr_fderiv (ContinuousLinearMap.comp_id _)).comp_hasDerivAt t hγ'
      refine hsub'.congr_deriv ?_
      simp [hcurv]
    exact (h1.sub h2).congr_deriv (sub_self _)
  have hint0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hφ_deriv t (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht))
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint0
  have h10 : φ 1 = φ 0 := sub_eq_zero.mp hint0.symm
  dsimp only [φ] at h10
  rw [hγ1, hγ0, sub_self, (cellTri j).luoSurfaceEnergy_zero, sub_zero] at h10
  exact h10

/-- **Topological Gauss–Bonnet shift law for `glswEnergy`** (under standard Lean axioms):
$\mathcal{E}(u + c\mathbf{1}) = \mathcal{E}(u) + 2\pi \chi(S)\, c$. -/
theorem glswEnergy_add_const {S : Type} [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] {embed : V ↪ S}
    {metricAt : (V → ℝ) → PolyhedralMetric S embed} {k : ℕ}
    {cell : Fin k → Set (V → ℝ)} {refPt : Fin k → (V → ℝ)}
    {cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j))}
    (hcover : (⋃ j : Fin k, cell j) = Set.univ)
    (href : ∀ j : Fin k, refPt j ∈ cell j)
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hint : ∀ j : Fin k, (interior (cell j)).Nonempty)
    (hcell : ∀ (j : Fin k) {u : V → ℝ}, u ∈ cell j →
      (cellTri j).IsAdmissible (u - refPt j) ∧
      (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j))
    (hC1 : ContDiff ℝ 1 (fun u : V → ℝ ↦ (metricAt u).vertexCurvature))
    (u : V → ℝ) (c : ℝ) :
    glswEnergy metricAt (fun v ↦ u v + c) =
      glswEnergy metricAt u + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ u)
  have hjc : (fun v ↦ u v + c) ∈ cell j := (hcone j).add_const_mem hj c
  have h1 := glswEnergy_sub_luoSurfaceEnergy_eq hcover href hcone hint hcell hC1 j hj
  have h2 := glswEnergy_sub_luoSurfaceEnergy_eq hcover href hcone hint hcell hC1 j hjc
  have hsub_eq : (fun v ↦ u v + c) - refPt j = fun v ↦ (u - refPt j) v + c := by
    ext v; dsimp [Pi.sub_apply]; ring
  rw [hsub_eq, (cellTri j).luoSurfaceEnergy_add_const (hcell j hj).1 c] at h2
  linarith

/-- **Global convexity of `glswEnergy` on `V → ℝ`** (under standard Lean axioms). -/
theorem convexOn_univ_glswEnergy {S : Type} [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    {metricAt : (V → ℝ) → PolyhedralMetric S embed} {k : ℕ}
    {cell : Fin k → Set (V → ℝ)} {refPt : Fin k → (V → ℝ)}
    {cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j))}
    (hcover : (⋃ j : Fin k, cell j) = Set.univ)
    (href : ∀ j : Fin k, refPt j ∈ cell j)
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hint : ∀ j : Fin k, (interior (cell j)).Nonempty)
    (hcell : ∀ (j : Fin k) {u : V → ℝ}, u ∈ cell j →
      (cellTri j).IsAdmissible (u - refPt j) ∧
      (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j))
    (hC1 : ContDiff ℝ 1 (fun u : V → ℝ ↦ (metricAt u).vertexCurvature)) :
    ConvexOn ℝ Set.univ (glswEnergy metricAt) := by
  have hsconv := strictConvexOn_zeroMean_glswEnergy hcover hcone hint hcell hC1
  have hshift := glswEnergy_add_const hcover href hcone hint hcell hC1
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdecomp : ∀ u : V → ℝ, glswEnergy metricAt u =
      glswEnergy metricAt (zeroMeanProj u) +
        2 * Real.pi * (TauCeti.eulerChar S : ℝ) * ((∑ v : V, u v) / (Fintype.card V : ℝ)) :=
    fun u ↦ by
      have hu : u = fun v ↦ zeroMeanProj u v + (∑ w : V, u w) / (Fintype.card V : ℝ) := by
        ext v; simp [zeroMeanProj_apply]
      conv_lhs => rw [hu]
      exact hshift (zeroMeanProj u) ((∑ w : V, u w) / (Fintype.card V : ℝ))
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  have hzm_lin : zeroMeanProj (p • x + q • y) = p • zeroMeanProj x + q • zeroMeanProj y := by
    ext v
    simp only [zeroMeanProj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have hdiv : (p * ∑ w : V, x w + q * ∑ w : V, y w) / (Fintype.card V : ℝ) =
        p * ((∑ w : V, x w) / (Fintype.card V : ℝ)) +
          q * ((∑ w : V, y w) / (Fintype.card V : ℝ)) := by ring
    rw [hdiv]
    ring
  have hzm_conv := hsconv.convexOn.2 (sum_zeroMeanProj x) (sum_zeroMeanProj y) hp hq hpq
  rw [hdecomp (p • x + q • y), hdecomp x, hdecomp y, hzm_lin]
  simp only [smul_eq_mul] at hzm_conv ⊢
  have havg : (∑ v : V, (p • x + q • y) v) / (Fintype.card V : ℝ) =
      p * ((∑ v : V, x v) / (Fintype.card V : ℝ)) +
        q * ((∑ v : V, y v) / (Fintype.card V : ℝ)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [havg]
  linarith

/-- **Curvature shift-uniqueness from the cell decomposition** (under standard Lean axioms):
if `(metricAt u₁).vertexCurvature = (metricAt u₂).vertexCurvature`, then `u₂ = u₁ + c • 1` for
some `c : ℝ`. -/
theorem vertexCurvature_eq_imp_exists_add_const {S : Type} [TopologicalSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    {metricAt : (V → ℝ) → PolyhedralMetric S embed} {k : ℕ}
    {cell : Fin k → Set (V → ℝ)} {refPt : Fin k → (V → ℝ)}
    {cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j))}
    (hcover : (⋃ j : Fin k, cell j) = Set.univ)
    (href : ∀ j : Fin k, refPt j ∈ cell j)
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hint : ∀ j : Fin k, (interior (cell j)).Nonempty)
    (hcell : ∀ (j : Fin k) {u : V → ℝ}, u ∈ cell j →
      (cellTri j).IsAdmissible (u - refPt j) ∧
      (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j))
    (hC1 : ContDiff ℝ 1 (fun u : V → ℝ ↦ (metricAt u).vertexCurvature))
    {u₁ u₂ : V → ℝ} (hcurv : (metricAt u₁).vertexCurvature = (metricAt u₂).vertexCurvature) :
    ∃ c : ℝ, u₂ = fun v ↦ u₁ v + c := by
  have hconv := convexOn_univ_glswEnergy hcover href hcone hint hcell hC1
  have hsconv := strictConvexOn_zeroMean_glswEnergy hcover hcone hint hcell hC1
  have hshift := glswEnergy_add_const hcover href hcone hint hcell hC1
  have hfd := hasFDerivAt_glswEnergy hcover hcone hint hcell hC1
  exact eq_add_const_of_hasFDerivAt_eq_of_strictConvexOn_zeroMean hconv hsconv hshift (hfd u₁)
    (by simpa [hcurv] using hfd u₂)

/-! ### Part 2: Canonical Megatheorem — Gu–Luo–Sun–Wu Euclidean Discrete Uniformization -/

/-- Gu–Luo–Sun–Wu discrete conformal parameterization and Penner Delaunay cell decomposition
(Gu, Luo, Sun, and Wu 2018, *J. Differential Geom.* 109(2), 223–256, Theorem 1.2, Corollary 4.7,
Lemma 5.1, Proposition 5.2).

On any compact, Hausdorff, connected topological surface `S` of finite CW type with a finite
nonempty vertex set `V` embedded via `embed : V ↪ S` and a marked polyhedral metric `g` admitting a
geodesic triangulation, the orientation-preserving discrete conformal class `IsDiscreteConformal g`
is globally parameterized up to marked isometry by `u : V → ℝ` (`metricAt`), covered by finitely
many Penner polyhedral Delaunay cones `cell j` with nonempty interior and orientation-compatible
reference Delaunay triangulations `cellTri j`, with $C^1$ discrete Gaussian curvature map
`u ↦ (metricAt u).vertexCurvature`. -/
megatheorem glsw_discrete_uniformization
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    (g : PolyhedralMetric S embed) (htri : Nonempty (GeodesicTriangulation g)) :
    ∃ (metricAt : (V → ℝ) → PolyhedralMetric S embed) (k : ℕ)
      (cell : Fin k → Set (V → ℝ)) (refPt : Fin k → (V → ℝ))
      (cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j))),
      metricAt 0 = g ∧
      (∀ u : V → ℝ, IsDiscreteConformal g (metricAt u) ∧
        ∃ T : GeodesicTriangulation (metricAt u), T.IsDelaunay ∧ T.IsOrientationCompatible) ∧
      (∀ g' : PolyhedralMetric S embed, IsDiscreteConformal g g' →
        ∃! u : V → ℝ, IsMarkedIsometric g' (metricAt u)) ∧
      (∀ (u : V → ℝ) (c : ℝ), IsMarkedIsometric (metricAt (fun v ↦ u v + c))
        ((metricAt u).scale (Real.exp c) (Real.exp_pos c))) ∧
      (⋃ j : Fin k, cell j) = Set.univ ∧
      (∀ j : Fin k, refPt j ∈ cell j ∧ (cellTri j).IsOrientationCompatible ∧
        IsPennerPolyhedralCone (cell j) ∧ (interior (cell j)).Nonempty ∧
        ∀ {u : V → ℝ}, u ∈ cell j →
          (cellTri j).IsAdmissible (u - refPt j) ∧ (cellTri j).IsDelaunayAt (u - refPt j) ∧
          (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j)) ∧
      ContDiff ℝ 1 (fun u : V → ℝ ↦ (metricAt u).vertexCurvature)

/-- Full variational energy and shift-uniqueness package derived from
`glsw_discrete_uniformization` together with the standard-Lean-axiom potential construction
`glswEnergy`. -/
@[megatheorem_corollary]
theorem glsw_discrete_uniformization_variational
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    (g : PolyhedralMetric S embed) (htri : Nonempty (GeodesicTriangulation g)) :
    ∃ (metricAt : (V → ℝ) → PolyhedralMetric S embed) (energy : (V → ℝ) → ℝ) (k : ℕ)
      (cell : Fin k → Set (V → ℝ)) (refPt : Fin k → (V → ℝ))
      (cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j))),
      metricAt 0 = g ∧
      (∀ u : V → ℝ, IsDiscreteConformal g (metricAt u) ∧
        ∃ T : GeodesicTriangulation (metricAt u), T.IsDelaunay ∧ T.IsOrientationCompatible) ∧
      (∀ g' : PolyhedralMetric S embed, IsDiscreteConformal g g' →
        ∃! u : V → ℝ, IsMarkedIsometric g' (metricAt u)) ∧
      (∀ (u : V → ℝ) (c : ℝ), IsMarkedIsometric (metricAt (fun v ↦ u v + c))
        ((metricAt u).scale (Real.exp c) (Real.exp_pos c))) ∧
      0 < k ∧ (⋃ j : Fin k, cell j) = Set.univ ∧ (∀ j : Fin k, refPt j ∈ cell j) ∧
      (∀ j : Fin k, (cellTri j).IsDelaunay ∧ (cellTri j).IsOrientationCompatible) ∧
      (∀ j : Fin k, IsPennerPolyhedralCone (cell j)) ∧
      (∀ j : Fin k, (interior (cell j)).Nonempty) ∧
      (∀ (j : Fin k) {u : V → ℝ}, u ∈ cell j →
        (cellTri j).IsAdmissible (u - refPt j) ∧ (cellTri j).IsDelaunayAt (u - refPt j) ∧
        (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j) ∧
        energy u - (cellTri j).luoSurfaceEnergy (u - refPt j) = energy (refPt j)) ∧
      ContDiff ℝ 1 (fun u : V → ℝ ↦ (metricAt u).vertexCurvature) ∧ ContDiff ℝ 2 energy ∧
      ConvexOn ℝ Set.univ energy ∧
      StrictConvexOn ℝ {u : V → ℝ | ∑ v : V, u v = 0} energy ∧ energy 0 = 0 ∧
      (∀ u : V → ℝ, HasFDerivAt energy (∑ v : V, (metricAt u).vertexCurvature v •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) u) ∧
      (∀ (u : V → ℝ) (c : ℝ), energy (fun v ↦ u v + c) =
        energy u + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c) ∧
      (∀ u₁ u₂ : V → ℝ, (metricAt u₁).vertexCurvature = (metricAt u₂).vertexCurvature →
        ∃ c : ℝ, u₂ = fun v ↦ u₁ v + c) := by
  obtain ⟨metricAt, k, cell, refPt, cellTri, h0, hparam, huniq, hscale, hcover, hcells, hC1⟩ :=
    glsw_discrete_uniformization g htri
  have href : ∀ j : Fin k, refPt j ∈ cell j := fun j ↦ (hcells j).1
  have hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j) := fun j ↦ (hcells j).2.2.1
  have hint : ∀ j : Fin k, (interior (cell j)).Nonempty := fun j ↦ (hcells j).2.2.2.1
  have hcell_adm : ∀ (j : Fin k) {u : V → ℝ}, u ∈ cell j →
      (cellTri j).IsAdmissible (u - refPt j) ∧
      (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j) := fun j _ hu ↦
    ⟨((hcells j).2.2.2.2 hu).1, ((hcells j).2.2.2.2 hu).2.2⟩
  have hk : 0 < k := by
    obtain ⟨j, _⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ (0 : V → ℝ))
    exact j.pos
  have hdel_ori : ∀ j : Fin k, (cellTri j).IsDelaunay ∧ (cellTri j).IsOrientationCompatible :=
    fun j ↦ by
      have hdat := ((hcells j).2.2.2.2 (href j)).2.1
      rw [sub_self, (cellTri j).isDelaunayAt_zero_iff] at hdat
      exact ⟨hdat, (hcells j).2.1⟩
  refine ⟨metricAt, glswEnergy metricAt, k, cell, refPt, cellTri, h0, hparam, huniq, hscale, hk,
    hcover, href, hdel_ori, hcone, hint, fun j u hu ↦ ?_, hC1,
    contDiff_two_glswEnergy hcover hcone hint hcell_adm hC1,
    convexOn_univ_glswEnergy hcover href hcone hint hcell_adm hC1,
    strictConvexOn_zeroMean_glswEnergy hcover hcone hint hcell_adm hC1,
    glswEnergy_zero metricAt,
    hasFDerivAt_glswEnergy hcover hcone hint hcell_adm hC1,
    glswEnergy_add_const hcover href hcone hint hcell_adm hC1,
    fun u₁ u₂ hcurv ↦
      vertexCurvature_eq_imp_exists_add_const hcover href hcone hint hcell_adm hC1 hcurv⟩
  have hpt := (hcells j).2.2.2.2 hu
  exact ⟨hpt.1, hpt.2.1, hpt.2.2,
    glswEnergy_sub_luoSurfaceEnergy_eq hcover href hcone hint hcell_adm hC1 j hu⟩

/-- Joint `[Nontrivial]` hypothesis witness for `glsw_discrete_uniformization` under standard Lean
axioms: the canonical tetrahedral equilateral polyhedral surface (`4` vertices, $\chi = 2$)
simultaneously satisfies `[CompactSpace]`, `[T2Space]`, `[ConnectedSpace]`,
`[TauCeti.FiniteCWType]`, `[Fintype]`, `[Nontrivial]`, and admits a `GeodesicTriangulation`. -/
theorem exists_nontrivial_glsw_hypotheses :
    ∃ (S : Type) (tS : TopologicalSpace S) (V : Type) (embed : V ↪ S)
      (g : @PolyhedralMetric S tS V embed),
      Nonempty (Fintype V) ∧ Nontrivial V ∧
      @CompactSpace S tS ∧ @T2Space S tS ∧ @ConnectedSpace S tS ∧ @TauCeti.FiniteCWType S tS ∧
      Nonempty (@GeodesicTriangulation S tS V embed g) :=
  ⟨TauCeti.EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph, inferInstance,
    tetraRibbonGraph.Vertex, equilateralVertexEmbed isConnected_tetraRibbonGraph,
    equilateralPolyhedralMetric isConnected_tetraRibbonGraph isTriangulation_tetraRibbonGraph,
    ⟨inferInstance⟩, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨equilateralGeodesicTriangulation isConnected_tetraRibbonGraph
      isTriangulation_tetraRibbonGraph⟩⟩

/-- Oriented `[Nontrivial]` hypothesis witness under standard Lean axioms: the tetrahedral
equilateral polyhedral surface simultaneously satisfies all topological hypotheses of
`glsw_discrete_uniformization` and admits an orientation-compatible Delaunay geodesic triangulation.
-/
theorem exists_nontrivial_oriented_glsw_hypotheses :
    ∃ (S : Type) (tS : TopologicalSpace S) (V : Type) (embed : V ↪ S)
      (g : @PolyhedralMetric S tS V embed)
      (T : @GeodesicTriangulation S tS V embed g),
      Nonempty (Fintype V) ∧ Nontrivial V ∧
      @CompactSpace S tS ∧ @T2Space S tS ∧ @ConnectedSpace S tS ∧ @TauCeti.FiniteCWType S tS ∧
      T.IsDelaunay ∧ T.IsOrientationCompatible :=
  ⟨TauCeti.EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph, inferInstance,
    tetraRibbonGraph.Vertex, equilateralVertexEmbed isConnected_tetraRibbonGraph,
    equilateralPolyhedralMetric isConnected_tetraRibbonGraph isTriangulation_tetraRibbonGraph,
    equilateralGeodesicTriangulation isConnected_tetraRibbonGraph isTriangulation_tetraRibbonGraph,
    ⟨inferInstance⟩, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    isDelaunay_equilateralGeodesicTriangulation
      isConnected_tetraRibbonGraph isTriangulation_tetraRibbonGraph,
    isOrientationCompatible_tetraGeodesicTriangulation⟩

/-! ### Part 3: Sharpness of Orientation Compatibility Under Standard Lean Axioms -/

/-- **Pointwise sharpness of the atomic parameterization without orientation compatibility**: for
*every* marked polyhedral metric `g`, replacing `IsDiscreteConformal` by
`IsUnorientedDiscreteConformal` and dropping `(cellTri j).IsOrientationCompatible` makes even the
7-conjunct core of `glsw_discrete_uniformization` false. -/
theorem not_glsw_core_without_orientation
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    (g : PolyhedralMetric S embed) :
    ¬ (∃ (metricAt : (V → ℝ) → PolyhedralMetric S embed) (k : ℕ)
        (cell : Fin k → Set (V → ℝ)) (refPt : Fin k → (V → ℝ))
        (cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j))),
        metricAt 0 = g ∧
        (∀ u : V → ℝ, IsUnorientedDiscreteConformal g (metricAt u) ∧
          ∃ T : GeodesicTriangulation (metricAt u), T.IsDelaunay) ∧
        (∀ g' : PolyhedralMetric S embed, IsUnorientedDiscreteConformal g g' →
          ∃! u : V → ℝ, IsMarkedIsometric g' (metricAt u)) ∧
        (∀ (u : V → ℝ) (c : ℝ), IsMarkedIsometric (metricAt (fun v ↦ u v + c))
          ((metricAt u).scale (Real.exp c) (Real.exp_pos c))) ∧
        (⋃ j : Fin k, cell j) = Set.univ ∧
        (∀ j : Fin k, refPt j ∈ cell j ∧ IsPennerPolyhedralCone (cell j) ∧
          (interior (cell j)).Nonempty ∧
          ∀ {u : V → ℝ}, u ∈ cell j →
            (cellTri j).IsAdmissible (u - refPt j) ∧ (cellTri j).IsDelaunayAt (u - refPt j) ∧
            (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j)) ∧
        ContDiff ℝ 1 (fun u : V → ℝ ↦ (metricAt u).vertexCurvature)) := by
  rintro ⟨metricAt, k, cell, refPt, cellTri, h0, h1b, hparam, hscale, hcover, hcells, hC1⟩
  obtain ⟨T₀, hdel₀⟩ := (h1b 0).2
  have hdel : (h0 ▸ T₀ : GeodesicTriangulation g).IsDelaunay := by
    cases h0
    exact hdel₀
  have hconf : IsUnorientedDiscreteConformal g (conjPolyhedralMetric g) :=
    isUnorientedDiscreteConformal_conjPolyhedralMetric hdel
  obtain ⟨u, hu_iso, _⟩ := hparam (conjPolyhedralMetric g) hconf
  have hcurv : (metricAt 0).vertexCurvature = (metricAt u).vertexCurvature := by
    ext v
    rw [h0, ← hu_iso.vertexCurvature_eq v, vertexCurvature_conjPolyhedralMetric]
  have href : ∀ j : Fin k, refPt j ∈ cell j := fun j ↦ (hcells j).1
  have hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j) := fun j ↦ (hcells j).2.1
  have hint : ∀ j : Fin k, (interior (cell j)).Nonempty := fun j ↦ (hcells j).2.2.1
  have hcell_adm : ∀ (j : Fin k) {u : V → ℝ}, u ∈ cell j →
      (cellTri j).IsAdmissible (u - refPt j) ∧
      (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j) := fun j _ hu ↦
    ⟨((hcells j).2.2.2 hu).1, ((hcells j).2.2.2 hu).2.2⟩
  obtain ⟨c, rfl⟩ :=
    vertexCurvature_eq_imp_exists_add_const hcover href hcone hint hcell_adm hC1 hcurv
  have hscale_c : IsMarkedIsometric (metricAt (fun v ↦ (0 : V → ℝ) v + c))
      (g.scale (Real.exp c) (Real.exp_pos c)) := by
    simpa only [h0] using hscale 0 c
  have hiso_final : IsMarkedIsometric (conjPolyhedralMetric g)
      (g.scale (Real.exp c) (Real.exp_pos c)) :=
    hu_iso.trans hscale_c
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hne : Nonempty S := ⟨embed v₀⟩
  exact @not_isMarkedIsometric_conjPolyhedralMetric_scale S _ _ _ _ hne V embed g (Real.exp c)
    (Real.exp_pos c) hiso_final

/-- **Pointwise sharpness of orientation compatibility**: for *every* marked polyhedral metric `g`
on a compact, Hausdorff, connected surface `S` of finite CW type with nonempty finite vertex set
`V`, omitting orientation compatibility (`IsUnorientedDiscreteConformal` in place of
`IsDiscreteConformal`) makes the existential parameterization and curvature-uniqueness conclusion
false, because `conjPolyhedralMetric g` satisfies
`IsUnorientedDiscreteConformal g (conjPolyhedralMetric g)` and shares `g.vertexCurvature` yet is not
marked-isometric to any positive scalar multiple `g.scale (Real.exp c) (Real.exp_pos c)`. -/
theorem not_glsw_conclusion_without_orientation
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    (g : PolyhedralMetric S embed) :
    ¬ (∃ (metricAt : (V → ℝ) → PolyhedralMetric S embed)
        (energy : (V → ℝ) → ℝ)
        (k : ℕ)
        (cell : Fin k → Set (V → ℝ))
        (refPt : Fin k → (V → ℝ))
        (cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j))),
        metricAt 0 = g ∧
        (∀ u : V → ℝ, IsUnorientedDiscreteConformal g (metricAt u) ∧
          ∃ T : GeodesicTriangulation (metricAt u), T.IsDelaunay) ∧
        (∀ g' : PolyhedralMetric S embed, IsUnorientedDiscreteConformal g g' →
          ∃! u : V → ℝ, IsMarkedIsometric g' (metricAt u)) ∧
        (∀ (u : V → ℝ) (c : ℝ),
          IsMarkedIsometric (metricAt (fun v ↦ u v + c))
            ((metricAt u).scale (Real.exp c) (Real.exp_pos c))) ∧
        0 < k ∧
        (⋃ j : Fin k, cell j) = Set.univ ∧
        (∀ j : Fin k, refPt j ∈ cell j) ∧
        (∀ j : Fin k, (cellTri j).IsDelaunay) ∧
        (∀ j : Fin k, IsPennerPolyhedralCone (cell j)) ∧
        (∀ j : Fin k, (interior (cell j)).Nonempty) ∧
        (∀ (j : Fin k) {u : V → ℝ}, u ∈ cell j →
          (cellTri j).IsAdmissible (u - refPt j) ∧
          (cellTri j).IsDelaunayAt (u - refPt j) ∧
          (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j) ∧
          energy u - (cellTri j).luoSurfaceEnergy (u - refPt j) = energy (refPt j)) ∧
        ContDiff ℝ 1 (fun u : V → ℝ ↦ (metricAt u).vertexCurvature) ∧
        ContDiff ℝ 2 energy ∧
        ConvexOn ℝ Set.univ energy ∧
        StrictConvexOn ℝ {u : V → ℝ | ∑ v : V, u v = 0} energy ∧
        energy 0 = 0 ∧
        (∀ u : V → ℝ, HasFDerivAt energy
          (∑ v : V, (metricAt u).vertexCurvature v •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) u) ∧
        (∀ (u : V → ℝ) (c : ℝ),
          energy (fun v ↦ u v + c) =
            energy u + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c) ∧
        (∀ Kstar : V → ℝ, (∀ v : V, Kstar v < 2 * Real.pi) →
          ∑ v : V, Kstar v = 2 * Real.pi * (TauCeti.eulerChar S : ℝ) →
          ∃ u : V → ℝ, (metricAt u).vertexCurvature = Kstar) ∧
        (∀ u₁ u₂ : V → ℝ,
          (metricAt u₁).vertexCurvature = (metricAt u₂).vertexCurvature →
          ∃ c : ℝ, u₂ = fun v ↦ u₁ v + c)) := by
  rintro ⟨metricAt, _, k, cell, refPt, cellTri, h0, h1b, hparam, hscale, _, hcover, href,
    _, hcone, hint, hcell, hC1, _, _, _, _, _, _, _, _⟩
  exact not_glsw_core_without_orientation g ⟨metricAt, k, cell, refPt, cellTri, h0, h1b, hparam,
    hscale, hcover, fun j ↦ ⟨href j, hcone j, hint j, fun hu ↦
      ⟨(hcell j hu).1, (hcell j hu).2.1, (hcell j hu).2.2.1⟩⟩, hC1⟩

/-- **Sharpness of orientation compatibility in `glsw_discrete_uniformization`** (proved under
standard Lean axioms `[propext, Classical.choice, Quot.sound]`): the universally quantified discrete
uniformization statement obtained by omitting orientation compatibility
(`IsUnorientedDiscreteConformal` in place of `IsDiscreteConformal` and without
`(cellTri j).IsOrientationCompatible`) is false, refuted concretely by the `[Nontrivial]`
tetrahedral equilateral polyhedral surface (`4` vertices, $\chi = 2$) and its orientation-reversed
conjugate metric. -/
theorem not_glsw_discrete_uniformization_without_orientation :
    ¬ (∀ {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
        [TauCeti.FiniteCWType S] {V : Type} [Fintype V] [Nonempty V] {embed : V ↪ S}
        (g : PolyhedralMetric S embed), Nonempty (GeodesicTriangulation g) →
        ∃ (metricAt : (V → ℝ) → PolyhedralMetric S embed)
          (energy : (V → ℝ) → ℝ)
          (k : ℕ)
          (cell : Fin k → Set (V → ℝ))
          (refPt : Fin k → (V → ℝ))
          (cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j))),
          metricAt 0 = g ∧
          (∀ u : V → ℝ, IsUnorientedDiscreteConformal g (metricAt u) ∧
            ∃ T : GeodesicTriangulation (metricAt u), T.IsDelaunay) ∧
          (∀ g' : PolyhedralMetric S embed, IsUnorientedDiscreteConformal g g' →
            ∃! u : V → ℝ, IsMarkedIsometric g' (metricAt u)) ∧
          (∀ (u : V → ℝ) (c : ℝ),
            IsMarkedIsometric (metricAt (fun v ↦ u v + c))
              ((metricAt u).scale (Real.exp c) (Real.exp_pos c))) ∧
          0 < k ∧
          (⋃ j : Fin k, cell j) = Set.univ ∧
          (∀ j : Fin k, refPt j ∈ cell j) ∧
          (∀ j : Fin k, (cellTri j).IsDelaunay) ∧
          (∀ j : Fin k, IsPennerPolyhedralCone (cell j)) ∧
          (∀ j : Fin k, (interior (cell j)).Nonempty) ∧
          (∀ (j : Fin k) {u : V → ℝ}, u ∈ cell j →
            (cellTri j).IsAdmissible (u - refPt j) ∧
            (cellTri j).IsDelaunayAt (u - refPt j) ∧
            (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j) ∧
            energy u - (cellTri j).luoSurfaceEnergy (u - refPt j) = energy (refPt j)) ∧
          ContDiff ℝ 1 (fun u : V → ℝ ↦ (metricAt u).vertexCurvature) ∧
          ContDiff ℝ 2 energy ∧
          ConvexOn ℝ Set.univ energy ∧
          StrictConvexOn ℝ {u : V → ℝ | ∑ v : V, u v = 0} energy ∧
          energy 0 = 0 ∧
          (∀ u : V → ℝ, HasFDerivAt energy
            (∑ v : V, (metricAt u).vertexCurvature v •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) u) ∧
          (∀ (u : V → ℝ) (c : ℝ),
            energy (fun v ↦ u v + c) =
              energy u + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c) ∧
          (∀ Kstar : V → ℝ, (∀ v : V, Kstar v < 2 * Real.pi) →
            ∑ v : V, Kstar v = 2 * Real.pi * (TauCeti.eulerChar S : ℝ) →
            ∃ u : V → ℝ, (metricAt u).vertexCurvature = Kstar) ∧
          (∀ u₁ u₂ : V → ℝ,
            (metricAt u₁).vertexCurvature = (metricAt u₂).vertexCurvature →
            ∃ c : ℝ, u₂ = fun v ↦ u₁ v + c)) := by
  intro hall
  let g₀ := equilateralPolyhedralMetric isConnected_tetraRibbonGraph
    isTriangulation_tetraRibbonGraph
  have htri₀ : Nonempty (GeodesicTriangulation g₀) :=
    ⟨equilateralGeodesicTriangulation isConnected_tetraRibbonGraph
      isTriangulation_tetraRibbonGraph⟩
  exact not_glsw_conclusion_without_orientation g₀ (hall g₀ htri₀)

end PaperLib.DiscreteConformal

end
