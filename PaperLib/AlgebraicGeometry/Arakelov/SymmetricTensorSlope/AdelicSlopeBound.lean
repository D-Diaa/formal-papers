module

public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.AdelicBundle
public import TauCeti.NumberTheory.Height.Twisted.Weight.Global

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Adelic Hermitian Vector Bundle Degrees, Line-Bundle Twists, and Bifiltered Slope Dominance

This module develops metric-twisted Arakelov degree functionals, number-field adelic weighted
Hermitian vector bundles over $\mathrm{Spec}\,\mathcal{O}_K$, Harder--Narasimhan subquotient flag
dominance, and zero-defect rank-one graded tensor slope bounds following Bost (1996, 2001),
Bombieri--Gubler (2006), and Chen (2010).

## Mathematical overview

1. **Metric-twisted Arakelov degrees (`adelicShiftDegree`)**: Over any division ring $K$, shifting
   $d_\theta(U) := d(U) + \theta \dim_K(U)$ preserves `IsArakelovDegree`, shifts slopes and maximal
   slopes by $\theta$ ($c(1, r) = 0$), and preserves Harder--Narasimhan filtration steps.
2. **Number-field adelic weighted Hermitian bundles (`AdelicHermitianLattice`)**: Bundling a global
   frame twist, spanning local linear forms with finitely supported weights, and a global shift over
   $K$ yields a normalized Arakelov degree (`AdelicHermitianLattice.isArakelovDegree`).
3. **Subquotient flag reduction and Harder--Narasimhan bifiltered dominance**: Bounding maximal
   slopes of nontrivial subquotients $F_{k+1}/F_k \le B$ forces $\widehat{\mu}_{\max}(\top) \le B$,
   giving Harder--Narasimhan tensor dominance and zero defect on rank-$1$ graded factors.
4. **Concrete witnesses and sharpness**: Diagonally weighted bundles over $K$ and $\mathbb{Q}$,
   exact Harder--Narasimhan filtrations, and unstable rank-$4$ tensor sharpness witnesses.

## Main declarations

* `adelicShiftDegree`, `isArakelovDegree_adelicShiftDegree`, `arakelovSlope_adelicShiftDegree`,
  `maximalArakelovSlope_adelicShiftDegree`, `harderNarasimhanFiltration_adelicShiftDegree`.
* `AdelicHermitianLattice`, `AdelicHermitianLattice.degree`,
  `AdelicHermitianLattice.isArakelovDegree`, `diagonalWeightedBundle`,
  `degree_diagonalWeightedBundle_refl_span_single`.
* `deg_le_sum_finrank_inf_mul_of_flag_maxSlope_le`,
  `maximalArakelovSlope_top_le_of_flag_maxSlope_le`, `hnGradedRank`, `adelicBostChenDefect`,
  `maximalArakelovSlope_tensor_le_of_hn_bifiltration`,
  `maximalArakelovSlope_tensor_le_of_hn_rank_one_left`.
* `weightedPlaneBundle`, `isSlopeSemistable_weightedPlaneBundle_diag`,
  `harderNarasimhanFiltration_weightedPlaneBundle`, `weightedTensorFourBundle`,
  `ratWeightedPlaneLattice`, `ratWeightedTensorFourLattice`,
  `sharpness_unstable_tensor_slope_rat`.

## References

* J.-B. Bost (1996), *Duke Math. J.* **82**, 21--70, and (2001), *Publ. Math. IHÉS* **93**,
  161--221.
* E. Bombieri and W. Gubler (2006), *Heights in Diophantine Geometry*, Cambridge Univ. Press, §2.8.
* H. Chen (2010), *J. Alg. Geom.* **19**, 575--603, §2--§3.
-/

@[expose] public section

namespace Arakelov.SymmetricTensorSlope

/-! ### 1. Metric-Twisted Arakelov Degree Functionals over Division Rings -/

section MetricTwistBasic

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The *metric-twisted Arakelov degree functional* `U ↦ d U + θ * finrank K U`, modeling tensor
twist of a Hermitian vector bundle by a Hermitian line bundle of Arakelov slope `θ`. -/
noncomputable def adelicShiftDegree (d : Submodule K V → ℝ) (θ : ℝ) (U : Submodule K V) : ℝ :=
  d U + θ * (Module.finrank K U : ℝ)

/-- Twisting an Arakelov degree functional by `0` leaves it pointwise unchanged. -/
@[simp]
theorem adelicShiftDegree_zero (d : Submodule K V → ℝ) (U : Submodule K V) :
    adelicShiftDegree d 0 U = d U := by simp [adelicShiftDegree]

/-- Successive metric twists compose additively in the shift parameter. -/
@[simp]
theorem adelicShiftDegree_adelicShiftDegree (d : Submodule K V → ℝ) (θ₁ θ₂ : ℝ)
    (U : Submodule K V) :
    adelicShiftDegree (adelicShiftDegree d θ₁) θ₂ U = adelicShiftDegree d (θ₁ + θ₂) U := by
  simp only [adelicShiftDegree]
  ring

/-- Twisting by `θ` and then by `-θ` recovers the original degree functional. -/
theorem adelicShiftDegree_neg_cancel (d : Submodule K V → ℝ) (θ : ℝ) :
    adelicShiftDegree (adelicShiftDegree d θ) (-θ) = d := by
  ext U
  simp [add_neg_cancel]

/-- For an Arakelov degree functional `d`, `adelicShiftDegree d θ` vanishes on `⊥`. -/
@[simp]
theorem adelicShiftDegree_bot {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d] (θ : ℝ) :
    adelicShiftDegree d θ ⊥ = 0 := by
  simp [adelicShiftDegree, Submodule.IsArakelovDegree.map_bot (d := d)]

end MetricTwistBasic

section MetricTwistFiniteDimensional

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private lemma finrank_pos_of_ne_bot {U : Submodule K V} (hU : U ≠ ⊥) :
    (0 : ℝ) < (Module.finrank K U : ℝ) := by exact_mod_cast Submodule.one_le_finrank_iff.mpr hU

private lemma finrank_sub_pos_of_lt {U W : Submodule K V} (hUW : U < W) :
    (0 : ℝ) < (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) :=
  sub_pos.mpr (by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hUW)

private lemma finrank_map_mkQ_add_finrank_eq {E W : Submodule K V} (hEW : E ≤ W) :
    Module.finrank K (W.map E.mkQ) + Module.finrank K E = Module.finrank K W := by
  let f : W →ₗ[K] V ⧸ E := E.mkQ.comp W.subtype
  have hker_map : (LinearMap.ker f).map W.subtype = E := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨y, hyE, hyx⟩ ↦ hyx ▸ hyE, fun hxE ↦ ⟨⟨x, hEW hxE⟩, hxE, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rwa [LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq W (LinearMap.ker f), hker_map] at hrn

/-- Metric twisting commutes with passage to the induced quotient Arakelov degree on `V ⧸ E`. -/
theorem quotientArakelovDegree_adelicShiftDegree (d : Submodule K V → ℝ) (θ : ℝ)
    (E : Submodule K V) (Q : Submodule K (V ⧸ E)) :
    Submodule.quotientArakelovDegree (adelicShiftDegree d θ) E Q =
      adelicShiftDegree (Submodule.quotientArakelovDegree d E) θ Q := by
  set W : Submodule K V := Q.comap E.mkQ
  have hmap : W.map E.mkQ = Q := Submodule.map_comap_eq_self (by simp [Submodule.range_mkQ])
  have hrk : (Module.finrank K Q : ℝ) = (Module.finrank K W : ℝ) - (Module.finrank K E : ℝ) := by
    refine eq_sub_of_add_eq ?_
    have hrk_nat : Module.finrank K Q + Module.finrank K E = Module.finrank K W :=
      hmap ▸ finrank_map_mkQ_add_finrank_eq (Submodule.le_comap_mkQ E Q)
    exact_mod_cast hrk_nat
  rw [Submodule.quotientArakelovDegree_def, adelicShiftDegree, adelicShiftDegree,
    adelicShiftDegree, Submodule.quotientArakelovDegree_def, hrk]
  ring

/-- Shifting `d` by `θ * finrank K U` preserves `Submodule.IsArakelovDegree` for any `θ : ℝ`. -/
theorem isArakelovDegree_adelicShiftDegree {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (θ : ℝ) :
    Submodule.IsArakelovDegree (adelicShiftDegree d θ) where
  map_bot := adelicShiftDegree_bot θ
  supermodular U W := by
    have hrk : (Module.finrank K (U ⊔ W : Submodule K V) : ℝ) +
        (Module.finrank K (U ⊓ W : Submodule K V) : ℝ) =
        (Module.finrank K U : ℝ) + (Module.finrank K W : ℝ) := by
      exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U W
    have hmul : θ * ((Module.finrank K U : ℝ) + (Module.finrank K W : ℝ)) =
        θ * ((Module.finrank K (U ⊓ W : Submodule K V) : ℝ) +
          (Module.finrank K (U ⊔ W : Submodule K V) : ℝ)) := by
      rw [← hrk]
      ring
    have hsm := Submodule.IsArakelovDegree.supermodular (d := d) U W
    simp only [adelicShiftDegree]
    linarith
  finite_ge c := by
    let M : ℝ := |θ| * (Module.finrank K V : ℝ)
    refine (Submodule.IsArakelovDegree.finite_ge (d := d) (c - M)).subset fun U hU ↦ ?_
    have hrk_le : (Module.finrank K U : ℝ) ≤ (Module.finrank K V : ℝ) := by
      exact_mod_cast Submodule.finrank_le U
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self θ) (Nat.cast_nonneg (Module.finrank K U))
    have h2 : |θ| * (Module.finrank K U : ℝ) ≤ M :=
      mul_le_mul_of_nonneg_left hrk_le (abs_nonneg θ)
    simp only [Set.mem_ofPred_eq, adelicShiftDegree] at hU ⊢
    linarith

/-- Scoped `IsArakelovDegree` instance for `adelicShiftDegree d θ`. -/
scoped instance instIsArakelovDegreeAdelicShiftDegree {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (θ : ℝ) :
    Submodule.IsArakelovDegree (adelicShiftDegree d θ) := isArakelovDegree_adelicShiftDegree θ

/-- **Exact slope shift law**: twisting `d` by `θ` shifts `arakelovSlope` of `U ≠ ⊥` by `θ`. -/
theorem arakelovSlope_adelicShiftDegree (d : Submodule K V → ℝ) (θ : ℝ)
    {U : Submodule K V} (hU : U ≠ ⊥) :
    Submodule.arakelovSlope (adelicShiftDegree d θ) U = Submodule.arakelovSlope d U + θ := by
  rw [Submodule.arakelovSlope_def, Submodule.arakelovSlope_def, adelicShiftDegree, add_div,
    mul_div_cancel_right₀ θ (finrank_pos_of_ne_bot hU).ne']

/-- **Exact relative quotient slope shift law** for `U < W`. -/
theorem quotientArakelovSlope_adelicShiftDegree (d : Submodule K V → ℝ) (θ : ℝ)
    {U W : Submodule K V} (hUW : U < W) :
    Submodule.quotientArakelovSlope (adelicShiftDegree d θ) U W =
      Submodule.quotientArakelovSlope d U W + θ := by
  rw [Submodule.quotientArakelovSlope_def, Submodule.quotientArakelovSlope_def,
    adelicShiftDegree, adelicShiftDegree,
    show d W + θ * (Module.finrank K W : ℝ) - (d U + θ * (Module.finrank K U : ℝ)) =
      (d W - d U) + θ * ((Module.finrank K W : ℝ) - (Module.finrank K U : ℝ)) by ring,
    add_div, mul_div_cancel_right₀ θ (finrank_sub_pos_of_lt hUW).ne']

/-- **Zero-defect line-bundle maximal-slope twist law (`c(1, r) = 0`)** for `W ≠ ⊥`. -/
theorem maximalArakelovSlope_adelicShiftDegree {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (θ : ℝ) {W : Submodule K V} (hW : W ≠ ⊥) :
    Submodule.maximalArakelovSlope (adelicShiftDegree d θ) W =
      Submodule.maximalArakelovSlope d W + θ := by
  obtain ⟨U₁, hU₁_ne, hU₁_le, hU₁_eq⟩ :=
    Submodule.exists_arakelovSlope_eq_maximalArakelovSlope (d := adelicShiftDegree d θ) hW
  obtain ⟨U₀, hU₀_ne, hU₀_le, hU₀_eq⟩ :=
    Submodule.exists_arakelovSlope_eq_maximalArakelovSlope (d := d) hW
  refine le_antisymm ?_ ?_
  · rw [← hU₁_eq, arakelovSlope_adelicShiftDegree d θ hU₁_ne]
    linarith [Submodule.arakelovSlope_le_maximalArakelovSlope (d := d) hU₁_ne hU₁_le]
  · rw [← hU₀_eq, ← arakelovSlope_adelicShiftDegree d θ hU₀_ne]
    exact Submodule.arakelovSlope_le_maximalArakelovSlope (d := adelicShiftDegree d θ)
      hU₀_ne hU₀_le

/-- Slope-semistability is invariant under arbitrary metric shifts `adelicShiftDegree d θ`. -/
theorem isSlopeSemistable_adelicShiftDegree_iff (d : Submodule K V → ℝ) (θ : ℝ)
    {W : Submodule K V} :
    Submodule.IsSlopeSemistable (adelicShiftDegree d θ) W ↔ Submodule.IsSlopeSemistable d W := by
  rw [Submodule.isSlopeSemistable_iff, Submodule.isSlopeSemistable_iff]
  refine ⟨fun ⟨hW, hss⟩ ↦ ⟨hW, fun U hU hUW ↦ ?_⟩, fun ⟨hW, hss⟩ ↦ ⟨hW, fun U hU hUW ↦ ?_⟩⟩
  · have h := hss U hU hUW
    rw [arakelovSlope_adelicShiftDegree d θ hU, arakelovSlope_adelicShiftDegree d θ hW] at h
    linarith
  · rw [arakelovSlope_adelicShiftDegree d θ hU, arakelovSlope_adelicShiftDegree d θ hW]
    linarith [hss U hU hUW]

/-- Strict slope-stability is invariant under arbitrary metric shifts `adelicShiftDegree d θ`. -/
theorem isSlopeStable_adelicShiftDegree_iff (d : Submodule K V → ℝ) (θ : ℝ)
    {W : Submodule K V} :
    Submodule.IsSlopeStable (adelicShiftDegree d θ) W ↔ Submodule.IsSlopeStable d W := by
  rw [Submodule.isSlopeStable_iff, Submodule.isSlopeStable_iff]
  refine ⟨fun ⟨hW, hst⟩ ↦ ⟨hW, fun U hU hUW ↦ ?_⟩, fun ⟨hW, hst⟩ ↦ ⟨hW, fun U hU hUW ↦ ?_⟩⟩
  · have h := hst U hU hUW
    rw [arakelovSlope_adelicShiftDegree d θ hU, arakelovSlope_adelicShiftDegree d θ hW] at h
    linarith
  · rw [arakelovSlope_adelicShiftDegree d θ hU, arakelovSlope_adelicShiftDegree d θ hW]
    linarith [hst U hU hUW]

/-- Maximal destabilizing subspaces are unchanged under `adelicShiftDegree d θ`. -/
theorem maximalDestabilizing_adelicShiftDegree {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (θ : ℝ) {W : Submodule K V} (hW : W ≠ ⊥) :
    Submodule.maximalDestabilizing (adelicShiftDegree d θ) hW =
      Submodule.maximalDestabilizing d hW := by
  set M := Submodule.maximalDestabilizing d hW
  have hM_ne : M ≠ ⊥ := Submodule.maximalDestabilizing_ne_bot d hW
  have hM_slope : Submodule.arakelovSlope (adelicShiftDegree d θ) M =
      Submodule.maximalArakelovSlope (adelicShiftDegree d θ) W := by
    rw [arakelovSlope_adelicShiftDegree d θ hM_ne, maximalArakelovSlope_adelicShiftDegree θ hW,
      Submodule.arakelovSlope_maximalDestabilizing d hW]
  refine Submodule.maximalDestabilizing_eq (d := adelicShiftDegree d θ) hW hM_ne
    (Submodule.maximalDestabilizing_le d hW) hM_slope fun U hU hUW hU_eq ↦ ?_
  rw [arakelovSlope_adelicShiftDegree d θ hU, maximalArakelovSlope_adelicShiftDegree θ hW] at hU_eq
  exact Submodule.le_maximalDestabilizing_of_arakelovSlope_eq hW hU hUW (by linarith)

/-- Transport of a Harder--Narasimhan filtration along `adelicShiftDegree d θ`. -/
noncomputable def twistHarderNarasimhanFiltration {d : Submodule K V → ℝ} (θ : ℝ)
    (F : Submodule.HarderNarasimhanFiltration d) :
    Submodule.HarderNarasimhanFiltration (adelicShiftDegree d θ) where
  length := F.length
  step := F.step
  step_zero := F.step_zero
  step_last := F.step_last
  strictMono := F.strictMono
  semistable_quotient i := by
    rw [funext (quotientArakelovDegree_adelicShiftDegree d θ (F.step i.castSucc)),
      isSlopeSemistable_adelicShiftDegree_iff]
    exact F.semistable_quotient i
  strictAnti_slope a b hab := by
    dsimp only
    rw [quotientArakelovSlope_adelicShiftDegree d θ (F.strictMono b.castSucc_lt_succ),
      quotientArakelovSlope_adelicShiftDegree d θ (F.strictMono a.castSucc_lt_succ)]
    have hlt : Submodule.quotientArakelovSlope d (F.step b.castSucc) (F.step b.succ) <
        Submodule.quotientArakelovSlope d (F.step a.castSucc) (F.step a.succ) :=
      F.strictAnti_slope hab
    linarith

/-- Successive quotient slopes of `twistHarderNarasimhanFiltration` shift by `θ`. -/
@[simp]
theorem twistHarderNarasimhanFiltration_slope {d : Submodule K V → ℝ} (θ : ℝ)
    (F : Submodule.HarderNarasimhanFiltration d)
    (i : Fin (twistHarderNarasimhanFiltration θ F).length) :
    (twistHarderNarasimhanFiltration θ F).slope i = F.slope i + θ := by
  rw [Submodule.HarderNarasimhanFiltration.slope_def (twistHarderNarasimhanFiltration θ F) i,
    Submodule.HarderNarasimhanFiltration.slope_def F i]
  exact quotientArakelovSlope_adelicShiftDegree d θ (F.strictMono i.castSucc_lt_succ)

/-- **Harder--Narasimhan filtration invariance under metric twists**. -/
theorem harderNarasimhanFiltration_adelicShiftDegree {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (θ : ℝ) :
    Submodule.harderNarasimhanFiltration (adelicShiftDegree d θ) =
      twistHarderNarasimhanFiltration θ (Submodule.harderNarasimhanFiltration d) :=
  Submodule.harderNarasimhanFiltration_unique _ _

/-- The Harder--Narasimhan filtration length is invariant under `adelicShiftDegree`. -/
theorem harderNarasimhanFiltration_length_adelicShiftDegree {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (θ : ℝ) :
    (Submodule.harderNarasimhanFiltration (adelicShiftDegree d θ)).length =
      (Submodule.harderNarasimhanFiltration d).length := by
  rw [harderNarasimhanFiltration_adelicShiftDegree θ]
  rfl

/-- Every step of `Submodule.harderNarasimhanFiltration` is unchanged under `adelicShiftDegree`. -/
theorem harderNarasimhanFiltration_step_adelicShiftDegree {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (θ : ℝ)
    (i : Fin ((Submodule.harderNarasimhanFiltration (adelicShiftDegree d θ)).length + 1)) :
    (Submodule.harderNarasimhanFiltration (adelicShiftDegree d θ)).step i =
      (Submodule.harderNarasimhanFiltration d).step
        (i.cast (congrArg (· + 1) (harderNarasimhanFiltration_length_adelicShiftDegree θ))) := by
  suffices ∀ (T : Submodule.HarderNarasimhanFiltration (adelicShiftDegree d θ)),
      T = twistHarderNarasimhanFiltration θ (Submodule.harderNarasimhanFiltration d) →
      ∀ (hlen : T.length + 1 = (Submodule.harderNarasimhanFiltration d).length + 1)
        (j : Fin (T.length + 1)),
        T.step j = (Submodule.harderNarasimhanFiltration d).step (j.cast hlen) from
    this _ (harderNarasimhanFiltration_adelicShiftDegree θ)
      (congrArg (· + 1) (harderNarasimhanFiltration_length_adelicShiftDegree θ)) i
  rintro _ rfl _ _
  rfl

/-- Every Harder--Narasimhan graded slope shifts by `θ` under `adelicShiftDegree d θ`. -/
theorem harderNarasimhanFiltration_slope_adelicShiftDegree {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (θ : ℝ)
    (i : Fin (Submodule.harderNarasimhanFiltration (adelicShiftDegree d θ)).length) :
    (Submodule.harderNarasimhanFiltration (adelicShiftDegree d θ)).slope i =
      (Submodule.harderNarasimhanFiltration d).slope
        (i.cast (harderNarasimhanFiltration_length_adelicShiftDegree θ)) + θ := by
  suffices ∀ (T : Submodule.HarderNarasimhanFiltration (adelicShiftDegree d θ)),
      T = twistHarderNarasimhanFiltration θ (Submodule.harderNarasimhanFiltration d) →
      ∀ (hlen : T.length = (Submodule.harderNarasimhanFiltration d).length) (j : Fin T.length),
        T.slope j = (Submodule.harderNarasimhanFiltration d).slope (j.cast hlen) + θ from
    this _ (harderNarasimhanFiltration_adelicShiftDegree θ) _ i
  rintro _ rfl _ j
  exact twistHarderNarasimhanFiltration_slope θ (Submodule.harderNarasimhanFiltration d) j

end MetricTwistFiniteDimensional

/-! ### 2. Number-Field Adelic Weighted Hermitian Bundles over `Spec 𝒪_K` -/

section AdelicHermitianLatticeSection

/-- A *number-field adelic weighted Hermitian vector bundle* over `Spec 𝒪_K` on `ι → K`. -/
structure AdelicHermitianLattice (K ι Ω κ : Type*) [Field K] [NumberField K]
    [LinearOrder ι] [Finite ι] [Fintype κ] where
  /-- Global `K`-linear frame automorphism twisting `ι → K`. -/
  twist : (ι → K) ≃ₗ[K] (ι → K)
  /-- Place-indexed families of local `K`-linear forms on `ι → K`. -/
  forms : Ω → κ → Module.Dual K (ι → K)
  /-- At each place `v`, `forms v` spans `Module.Dual K (ι → K)`. -/
  spanning_forms : ∀ v, Submodule.span K (Set.range (forms v)) = ⊤
  /-- Place-indexed real logarithmic metric weights attached to `forms`. -/
  weights : Ω → κ → ℝ
  /-- Only finitely many places carry nonzero weight vectors. -/
  finite_weights : Function.HasFiniteSupport weights
  /-- Global Hermitian line-bundle shift parameter `θ` corresponding to `𝒪_K(θ)`. -/
  shift : ℝ

namespace AdelicHermitianLattice

section GeneralTheory

variable {K ι Ω κ : Type*} [Field K] [NumberField K] [LinearOrder ι] [Finite ι] [Fintype κ]

/-- The *normalized Arakelov degree* of `U ≤ (ι → K)` under `B`, normalized by `[K : ℚ]`. -/
noncomputable def degree (B : AdelicHermitianLattice K ι Ω κ) (U : Submodule K (ι → K)) : ℝ :=
  ((Submodule.adelicTwistDegree B.twist U + TauCeti.weight B.forms B.weights U) /
    (Module.finrank ℚ K : ℝ)) + B.shift * (Module.finrank K U : ℝ)

/-- The normalized Arakelov slope of `U` under `B.degree`. -/
noncomputable def slope (B : AdelicHermitianLattice K ι Ω κ) (U : Submodule K (ι → K)) : ℝ :=
  Submodule.arakelovSlope B.degree U

/-- The maximal Arakelov slope of `W` under `B.degree`. -/
noncomputable def maxSlope (B : AdelicHermitianLattice K ι Ω κ) (W : Submodule K (ι → K)) : ℝ :=
  Submodule.maximalArakelovSlope B.degree W

/-- Tensor twist of `B` by a Hermitian line bundle `𝒪_K(θ)`. -/
def twistByLine (B : AdelicHermitianLattice K ι Ω κ) (θ : ℝ) : AdelicHermitianLattice K ι Ω κ :=
  ⟨B.twist, B.forms, B.spanning_forms, B.weights, B.finite_weights, B.shift + θ⟩

/-- The normalized Arakelov degree of `⊥` vanishes for every `AdelicHermitianLattice`. -/
@[simp]
theorem degree_bot (B : AdelicHermitianLattice K ι Ω κ) : B.degree ⊥ = 0 := by simp [degree]

/-- Twisting `B` by `𝒪_K(θ)` acts on `B.degree` via `adelicShiftDegree B.degree θ`. -/
@[simp]
theorem degree_twistByLine (B : AdelicHermitianLattice K ι Ω κ) (θ : ℝ)
    (U : Submodule K (ι → K)) :
    (B.twistByLine θ).degree U = adelicShiftDegree B.degree θ U := by
  simp only [degree, twistByLine, adelicShiftDegree]
  ring

/-- Expresses `B.degree` via the absolute logarithmic subspace height `subspaceLogHeight`. -/
theorem degree_eq_neg_subspaceLogHeight_add (B : AdelicHermitianLattice K ι Ω κ)
    (U : Submodule K (ι → K)) :
    B.degree U = -(U.map B.twist.toLinearMap).subspaceLogHeight +
      TauCeti.weight B.forms B.weights U / (Module.finrank ℚ K : ℝ) +
      B.shift * (Module.finrank K U : ℝ) := by
  rw [degree, Submodule.adelicTwistDegree_def, add_div, neg_div,
    ← Submodule.subspaceLogHeight_eq_relativeSubspaceArakelovLogHeight_div]

/-- Uniform metric-weight envelope `∑_{v ∈ supp(weights)} ∑_i |weights v i|`. -/
noncomputable def weightEnvelope (B : AdelicHermitianLattice K ι Ω κ) : ℝ :=
  ∑ v ∈ B.finite_weights.toFinset, ∑ i : κ, |B.weights v i|

/-- The uniform weight envelope `B.weightEnvelope` is nonnegative. -/
theorem weightEnvelope_nonneg (B : AdelicHermitianLattice K ι Ω κ) : 0 ≤ B.weightEnvelope :=
  Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (B.weights v i)

private lemma abs_localWeight_le_sum_abs (B : AdelicHermitianLattice K ι Ω κ) (v : Ω)
    (U : Submodule K (ι → K)) :
    |TauCeti.localWeight (B.forms v) (B.weights v) U| ≤ ∑ i : κ, |B.weights v i| := by
  obtain ⟨s, _, hs_eq⟩ := TauCeti.exists_localWeight_eq_sum
    (TauCeti.localWeightBases_nonempty (B.spanning_forms v) U) (B.weights v)
  rw [hs_eq]
  exact (Finset.abs_sum_le_sum_abs (fun i ↦ B.weights v i) s).trans
    (Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg (B.weights v i))

/-- Every subspace `U ≤ (ι → K)` has global weight bounded in magnitude by `B.weightEnvelope`. -/
theorem abs_weight_le_weightEnvelope (B : AdelicHermitianLattice K ι Ω κ)
    (U : Submodule K (ι → K)) : |TauCeti.weight B.forms B.weights U| ≤ B.weightEnvelope := by
  rw [TauCeti.weight_eq_sum_of_support_subset B.forms B.weights U B.finite_weights.coe_toFinset.ge,
    weightEnvelope]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun v _ ↦ B.abs_localWeight_le_sum_abs v U)

/-- Uniform Grassmannian height-degree comparison against `subspaceLogHeight`. -/
theorem abs_degree_sub_shift_add_subspaceLogHeight_le (B : AdelicHermitianLattice K ι Ω κ)
    (U : Submodule K (ι → K)) :
    |B.degree U - B.shift * (Module.finrank K U : ℝ) +
        (U.map B.twist.toLinearMap).subspaceLogHeight| ≤
      B.weightEnvelope / (Module.finrank ℚ K : ℝ) := by
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [show B.degree U - B.shift * (Module.finrank K U : ℝ) +
      (U.map B.twist.toLinearMap).subspaceLogHeight =
      TauCeti.weight B.forms B.weights U / (Module.finrank ℚ K : ℝ) by
      rw [B.degree_eq_neg_subspaceLogHeight_add U]
      ring, abs_div, abs_of_pos hd_pos]
  exact div_le_div_of_nonneg_right (B.abs_weight_le_weightEnvelope U) hd_pos.le

/-- **Arakelov degree theorem for number-field adelic Hermitian vector bundles**. -/
theorem isArakelovDegree (B : AdelicHermitianLattice K ι Ω κ) :
    Submodule.IsArakelovDegree B.degree where
  map_bot := B.degree_bot
  supermodular U W := by
    let dK : ℝ := (Module.finrank ℚ K : ℝ)
    have htw := Submodule.IsArakelovDegree.supermodular (d := Submodule.adelicTwistDegree B.twist)
      U W
    have hwt := TauCeti.weight_inf_add_weight_sup B.spanning_forms B.finite_weights U W
    set aU := Submodule.adelicTwistDegree B.twist U + TauCeti.weight B.forms B.weights U
    set aW := Submodule.adelicTwistDegree B.twist W + TauCeti.weight B.forms B.weights W
    set aInf := Submodule.adelicTwistDegree B.twist (U ⊓ W) +
      TauCeti.weight B.forms B.weights (U ⊓ W)
    set aSup := Submodule.adelicTwistDegree B.twist (U ⊔ W) +
      TauCeti.weight B.forms B.weights (U ⊔ W)
    have hdiv_le : (aU + aW) / dK ≤ (aInf + aSup) / dK :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hsplit1 : (aU + aW) / dK = aU / dK + aW / dK := add_div aU aW dK
    have hsplit2 : (aInf + aSup) / dK = aInf / dK + aSup / dK := add_div aInf aSup dK
    have hrk : (Module.finrank K (U ⊔ W : Submodule K (ι → K)) : ℝ) +
        (Module.finrank K (U ⊓ W : Submodule K (ι → K)) : ℝ) =
        (Module.finrank K U : ℝ) + (Module.finrank K W : ℝ) := by
      exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U W
    have hsh : B.shift * ((Module.finrank K U : ℝ) + (Module.finrank K W : ℝ)) =
        B.shift * ((Module.finrank K (U ⊓ W : Submodule K (ι → K)) : ℝ) +
          (Module.finrank K (U ⊔ W : Submodule K (ι → K)) : ℝ)) := by
      rw [← hrk]
      ring
    simp only [degree]
    change aU / dK + B.shift * (Module.finrank K U : ℝ) +
      (aW / dK + B.shift * (Module.finrank K W : ℝ)) ≤
      aInf / dK + B.shift * (Module.finrank K (U ⊓ W : Submodule K (ι → K)) : ℝ) +
      (aSup / dK + B.shift * (Module.finrank K (U ⊔ W : Submodule K (ι → K)) : ℝ))
    linarith
  finite_ge c := by
    let dK : ℝ := (Module.finrank ℚ K : ℝ)
    have hdK_pos : 0 < dK := Nat.cast_pos.mpr Module.finrank_pos
    let Smax : ℝ := |B.shift| * (Module.finrank K (ι → K) : ℝ)
    refine (Submodule.IsArakelovDegree.finite_ge (d := Submodule.adelicTwistDegree B.twist)
      ((c - Smax) * dK - B.weightEnvelope)).subset fun U hU ↦ ?_
    simp only [Set.mem_ofPred_eq] at hU ⊢
    have hrk_le : (Module.finrank K U : ℝ) ≤ (Module.finrank K (ι → K) : ℝ) := by
      exact_mod_cast Submodule.finrank_le U
    have hsh1 := mul_le_mul_of_nonneg_right (le_abs_self B.shift)
      (Nat.cast_nonneg (Module.finrank K U))
    have hsh2 : |B.shift| * (Module.finrank K U : ℝ) ≤ Smax :=
      mul_le_mul_of_nonneg_left hrk_le (abs_nonneg B.shift)
    have hdiv_ge : c - Smax ≤
        (Submodule.adelicTwistDegree B.twist U + TauCeti.weight B.forms B.weights U) / dK := by
      rw [degree] at hU
      linarith
    have hmul_ge := (le_div_iff₀ hdK_pos).mp hdiv_ge
    linarith [(le_abs_self _).trans (B.abs_weight_le_weightEnvelope U)]

/-- Twisting `B` by `𝒪_K(θ)` shifts `B.slope U` by `θ` for `U ≠ ⊥`. -/
theorem slope_twistByLine (B : AdelicHermitianLattice K ι Ω κ) (θ : ℝ)
    {U : Submodule K (ι → K)} (hU : U ≠ ⊥) : (B.twistByLine θ).slope U = B.slope U + θ := by
  rw [slope, slope, funext (B.degree_twistByLine θ)]
  exact arakelovSlope_adelicShiftDegree B.degree θ hU

/-- Twisting `B` by `𝒪_K(θ)` shifts `B.maxSlope W` by `θ` for `W ≠ ⊥`. -/
theorem maxSlope_twistByLine (B : AdelicHermitianLattice K ι Ω κ) (θ : ℝ)
    {W : Submodule K (ι → K)} (hW : W ≠ ⊥) : (B.twistByLine θ).maxSlope W = B.maxSlope W + θ := by
  have _ : Submodule.IsArakelovDegree B.degree := B.isArakelovDegree
  rw [maxSlope, maxSlope, funext (B.degree_twistByLine θ)]
  exact maximalArakelovSlope_adelicShiftDegree θ hW

end GeneralTheory

end AdelicHermitianLattice

/-- Scoped `IsArakelovDegree` instance for `AdelicHermitianLattice.degree`. -/
scoped instance instIsArakelovDegreeAdelicHermitianLattice
    {K ι Ω κ : Type*} [Field K] [NumberField K] [LinearOrder ι] [Finite ι] [Fintype κ]
    (B : AdelicHermitianLattice K ι Ω κ) : Submodule.IsArakelovDegree B.degree :=
  B.isArakelovDegree

/-! #### Diagonal Coordinate-Form Adelic Hermitian Bundles over Arbitrary Number Fields -/

section DiagonalCoordinateBundles

/-- The canonical coordinate-projection linear forms `x ↦ x i` on `ι → K`. -/
def coordProjForms (K ι : Type*) [Semiring K] : ι → Module.Dual K (ι → K) := LinearMap.proj

/-- Over any field `K` and finite type `ι`, `coordProjForms K ι` is linearly independent. -/
theorem linearIndependent_coordProjForms (K ι : Type*) [Field K] [Finite ι] :
    LinearIndependent K (coordProjForms K ι) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  simpa [coordProjForms, Pi.single_apply] using LinearMap.congr_fun hg (Pi.single i (1 : K))

/-- Over any field `K` and finite type `ι`, `coordProjForms K ι` spans `Module.Dual K (ι → K)`. -/
theorem span_range_coordProjForms (K ι : Type*) [Field K] [Finite ι] :
    Submodule.span K (Set.range (coordProjForms K ι)) = ⊤ := by
  classical
  let _ := Fintype.ofFinite ι
  refine eq_top_iff.mpr fun φ _ ↦ ?_
  have hφ : φ = ∑ i : ι, φ (Pi.single i 1) • coordProjForms K ι i := LinearMap.ext fun x ↦ by
    conv_lhs => rw [show x = ∑ i : ι, x i • Pi.single i (1 : K) from
      funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply, coordProjForms,
      LinearMap.proj_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hφ]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- Canonical constructor of a *diagonally weighted adelic Hermitian vector bundle* over `K`. -/
def diagonalWeightedBundle (K ι Ω : Type*) [Field K] [NumberField K] [LinearOrder ι] [Fintype ι]
    (g : (ι → K) ≃ₗ[K] (ι → K)) (w : Ω → ι → ℝ) (hw : Function.HasFiniteSupport w) (θ : ℝ) :
    AdelicHermitianLattice K ι Ω ι :=
  ⟨g, fun _ ↦ coordProjForms K ι, fun _ ↦ span_range_coordProjForms K ι, w, hw, θ⟩

/-- Exact top-space normalized Arakelov degree of `diagonalWeightedBundle`. -/
@[simp]
theorem degree_diagonalWeightedBundle_top {K ι Ω : Type*} [Field K] [NumberField K]
    [LinearOrder ι] [Fintype ι] (g : (ι → K) ≃ₗ[K] (ι → K)) (w : Ω → ι → ℝ)
    (hw : Function.HasFiniteSupport w) (θ : ℝ) :
    (diagonalWeightedBundle K ι Ω g w hw θ).degree ⊤ =
      (∑ᶠ v, ∑ i : ι, w v i) / (Module.finrank ℚ K : ℝ) + θ * (Fintype.card ι : ℝ) := by
  simp only [AdelicHermitianLattice.degree, diagonalWeightedBundle, Submodule.adelicTwistDegree_top,
    zero_add, TauCeti.weight_top (fun _ ↦ linearIndependent_coordProjForms K ι)
      (fun _ ↦ span_range_coordProjForms K ι), finrank_top, Module.finrank_fintype_fun_eq_card]

private def equivOptionSubtypeNe {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    ι ≃ Option {i : ι // i ≠ i₀} where
  toFun i := if h : i = i₀ then none else some ⟨i, h⟩
  invFun | none => i₀ | some j => j.1
  left_inv i := by
    by_cases h : i = i₀
    · subst h
      simp
    · simp [h]
  right_inv | none => by simp | some j => by simp [j.2]

private lemma adelicTwistDegree_refl_span_single {K ι : Type*} [Field K] [NumberField K]
    [LinearOrder ι] [Finite ι] (i₀ : ι) :
    Submodule.adelicTwistDegree (LinearEquiv.refl K (ι → K))
      (K ∙ Pi.single i₀ (1 : K)) = 0 := by
  have heq : (Pi.single i₀ (1 : K) : ι → K) =
      (fun o : Option {i : ι // i ≠ i₀} ↦ o.elim (1 : K) 0) ∘ equivOptionSubtypeNe i₀ := by
    ext i
    by_cases h : i = i₀
    · subst h
      simp [equivOptionSubtypeNe]
    · simp [equivOptionSubtypeNe, h]
  have hmul : TauCeti.arakelovMulHeight
      (fun o : Option {i : ι // i ≠ i₀} ↦ o.elim (1 : K) 0) = 1 := by
    rw [← TauCeti.arakelovMulHeightAff_def, TauCeti.arakelovMulHeightAff_zero]
  rw [Submodule.adelicTwistDegree_def,
    show (K ∙ Pi.single i₀ (1 : K)).map (LinearEquiv.refl K (ι → K)).toLinearMap =
      (K ∙ Pi.single i₀ (1 : K)) from Submodule.map_id _,
    Submodule.relativeSubspaceArakelovLogHeight_span_singleton, heq,
    TauCeti.arakelovLogHeight_comp_equiv,
    TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight, hmul, Real.log_one, neg_zero]

private lemma single_one_ne_zero {K ι : Type*} [DivisionRing K] [DecidableEq ι] (i₀ : ι) :
    (Pi.single i₀ (1 : K) : ι → K) ≠ 0 := fun h ↦ by
  simpa using congrFun h i₀

/-- Exact normalized Arakelov degree of any coordinate line `K ∙ Pi.single i₀ 1` under an
untwisted `diagonalWeightedBundle` over an arbitrary number field `K`. -/
theorem degree_diagonalWeightedBundle_refl_span_single {K ι Ω : Type*} [Field K] [NumberField K]
    [LinearOrder ι] [Fintype ι] (w : Ω → ι → ℝ) (hw : Function.HasFiniteSupport w) (θ : ℝ)
    (i₀ : ι) :
    (diagonalWeightedBundle K ι Ω (LinearEquiv.refl K (ι → K)) w hw θ).degree
        (K ∙ Pi.single i₀ (1 : K)) =
      (∑ᶠ v, w v i₀) / (Module.finrank ℚ K : ℝ) + θ := by
  have hx_ne : (Pi.single i₀ (1 : K) : ι → K) ≠ 0 := single_one_ne_zero i₀
  have hloc (v : Ω) : TauCeti.localWeight (coordProjForms K ι) (w v)
      (K ∙ Pi.single i₀ (1 : K)) = w v i₀ := by
    rw [TauCeti.localWeight_span_singleton (coordProjForms K ι) (w v) hx_ne]
    have hset : {i : ι | coordProjForms K ι i (Pi.single i₀ (1 : K)) ≠ 0} = {i₀} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, coordProjForms, LinearMap.proj_apply]
      by_cases h : i = i₀
      · subst h
        simp
      · simp [h]
    rw [hset, Set.image_singleton, csInf_singleton]
  have hwt : TauCeti.weight (fun _ : Ω ↦ coordProjForms K ι) w
      (K ∙ Pi.single i₀ (1 : K)) = ∑ᶠ v, w v i₀ := by
    rw [TauCeti.weight_def]
    congr 1
    ext v
    exact hloc v
  simp only [AdelicHermitianLattice.degree, diagonalWeightedBundle,
    adelicTwistDegree_refl_span_single i₀, zero_add, hwt, finrank_span_singleton hx_ne,
    Nat.cast_one, mul_one]

end DiagonalCoordinateBundles

end AdelicHermitianLatticeSection

/-! ### 3. Subquotient Flag Maximal-Slope Reduction and Harder--Narasimhan Bifiltered Dominance -/

section SubquotientFlagReduction

private lemma map_mkQ_ne_bot_iff_lt {K T : Type*} [DivisionRing K] [AddCommGroup T] [Module K T]
    {E W : Submodule K T} (hEW : E ≤ W) :
    W.map E.mkQ ≠ ⊥ ↔ E < W := by
  rw [ne_eq, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
  exact ⟨fun h ↦ lt_of_le_of_ne hEW fun hEq ↦ h hEq.symm.le, fun hlt hle ↦ hlt.not_ge hle⟩

private lemma sum_fin_succ_sub_castSucc : ∀ n (g : Fin (n + 1) → ℝ),
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0
  | 0, g => by
    have _ := g 0
    simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [sum_fin_succ_sub_castSucc n (fun j ↦ g j.castSucc)]
    simp [Fin.succ_last, Fin.castSucc_zero]

variable {K T : Type*} [DivisionRing K] [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  {d_T : Submodule K T → ℝ} [Submodule.IsArakelovDegree d_T]

private lemma deg_inf_sub_le_of_quotient_maxSlope_le {A C : Submodule K T} (hAC : A ≤ C) {b : ℝ}
    (hb : A < C →
      Submodule.maximalArakelovSlope (Submodule.quotientArakelovDegree d_T A) (C.map A.mkQ) ≤ b)
    (W : Submodule K T) :
    d_T (W ⊓ C) - d_T (W ⊓ A) ≤
      ((Module.finrank K (W ⊓ C : Submodule K T) : ℝ) -
        (Module.finrank K (W ⊓ A : Submodule K T) : ℝ)) * b := by
  have hinf_eq : (W ⊓ C) ⊓ A = W ⊓ A := by rw [inf_assoc, inf_eq_right.mpr hAC]
  set S : Submodule K T := (W ⊓ C) ⊔ A
  have hsm : d_T (W ⊓ C) + d_T A ≤ d_T (W ⊓ A) + d_T S := by
    simpa only [hinf_eq, S] using Submodule.IsArakelovDegree.supermodular (d := d_T) (W ⊓ C) A
  have hrk_nat := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ C) A
  rw [hinf_eq] at hrk_nat
  have hrk : (Module.finrank K S : ℝ) + (Module.finrank K (W ⊓ A : Submodule K T) : ℝ) =
      (Module.finrank K (W ⊓ C : Submodule K T) : ℝ) + (Module.finrank K A : ℝ) := by
    exact_mod_cast hrk_nat
  rcases eq_or_lt_of_le (le_sup_right : A ≤ S) with hEq | hAS_lt
  · rw [show S = A from hEq.symm] at hsm hrk
    rw [show (Module.finrank K (W ⊓ C : Submodule K T) : ℝ) -
      (Module.finrank K (W ⊓ A : Submodule K T) : ℝ) = 0 by linarith, zero_mul]
    linarith
  · have hSC : S ≤ C := sup_le inf_le_right hAC
    have hQ_ne : S.map A.mkQ ≠ ⊥ := (map_mkQ_ne_bot_iff_lt hAS_lt.le).mpr hAS_lt
    have hslope_le := (Submodule.arakelovSlope_le_maximalArakelovSlope
      (d := Submodule.quotientArakelovDegree d_T A) hQ_ne (Submodule.map_mono hSC)).trans
      (hb (hAS_lt.trans_le hSC))
    rw [Submodule.arakelovSlope_quotientArakelovDegree_map d_T hAS_lt,
      Submodule.quotientArakelovSlope_def] at hslope_le
    have hdS := (div_le_iff₀ (finrank_sub_pos_of_lt hAS_lt)).mp hslope_le
    have hrk_mul : b * ((Module.finrank K S : ℝ) - (Module.finrank K A : ℝ)) =
        ((Module.finrank K (W ⊓ C : Submodule K T) : ℝ) -
          (Module.finrank K (W ⊓ A : Submodule K T) : ℝ)) * b := by
      rw [mul_comm]
      congr 1
      linarith
    linarith

/-- **Weighted subquotient flag Arakelov degree inequality** along a monotone flag
`0 = F_0 ≤ F_1 ≤ ⋯ ≤ F_N = ⊤`. -/
theorem deg_le_sum_finrank_inf_mul_of_flag_maxSlope_le {N : ℕ}
    (F : Fin (N + 1) → Submodule K T) (b : Fin N → ℝ)
    (h0 : F 0 = ⊥) (hlast : F (Fin.last N) = ⊤) (hmono : Monotone F)
    (hb : ∀ k : Fin N, F k.castSucc < F k.succ →
      Submodule.maximalArakelovSlope (Submodule.quotientArakelovDegree d_T (F k.castSucc))
        ((F k.succ).map (F k.castSucc).mkQ) ≤ b k) (W : Submodule K T) :
    d_T W ≤ ∑ k : Fin N,
      ((Module.finrank K (W ⊓ F k.succ : Submodule K T) : ℝ) -
        (Module.finrank K (W ⊓ F k.castSucc : Submodule K T) : ℝ)) * b k := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦
    deg_inf_sub_le_of_quotient_maxSlope_le (hmono k.castSucc_lt_succ.le) (hb k) W
  have hlhs := sum_fin_succ_sub_castSucc N (fun j ↦ d_T (W ⊓ F j))
  rw [hlast, inf_top_eq, h0, inf_bot_eq, Submodule.IsArakelovDegree.map_bot (d := d_T),
    sub_zero] at hlhs
  linarith

/-- Uniform degree bound `d_T W ≤ finrank K W * B_bound` from a subquotient maximal-slope bound. -/
theorem deg_le_finrank_mul_of_flag_maxSlope_le {N : ℕ}
    (F : Fin (N + 1) → Submodule K T) {B_bound : ℝ}
    (h0 : F 0 = ⊥) (hlast : F (Fin.last N) = ⊤) (hmono : Monotone F)
    (hbound : ∀ k : Fin N, F k.castSucc < F k.succ →
      Submodule.maximalArakelovSlope (Submodule.quotientArakelovDegree d_T (F k.castSucc))
        ((F k.succ).map (F k.castSucc).mkQ) ≤ B_bound) (W : Submodule K T) :
    d_T W ≤ (Module.finrank K W : ℝ) * B_bound := by
  have hdeg := deg_le_sum_finrank_inf_mul_of_flag_maxSlope_le F (fun _ ↦ B_bound) h0 hlast
    hmono hbound W
  have hrk := sum_fin_succ_sub_castSucc N
    (fun j ↦ (Module.finrank K (W ⊓ F j : Submodule K T) : ℝ))
  rw [hlast, inf_top_eq, h0, inf_bot_eq, finrank_bot, Nat.cast_zero, sub_zero] at hrk
  rwa [← Finset.sum_mul, hrk] at hdeg

/-- **Subquotient flag slope reduction**: every nonzero submodule `W ≤ T` has slope `≤ B_bound`. -/
theorem arakelovSlope_le_of_flag_maxSlope_le {N : ℕ}
    (F : Fin (N + 1) → Submodule K T) {B_bound : ℝ}
    (h0 : F 0 = ⊥) (hlast : F (Fin.last N) = ⊤) (hmono : Monotone F)
    (hbound : ∀ k : Fin N, F k.castSucc < F k.succ →
      Submodule.maximalArakelovSlope (Submodule.quotientArakelovDegree d_T (F k.castSucc))
        ((F k.succ).map (F k.castSucc).mkQ) ≤ B_bound) {W : Submodule K T} (hW : W ≠ ⊥) :
    Submodule.arakelovSlope d_T W ≤ B_bound := by
  rw [Submodule.arakelovSlope_def, div_le_iff₀ (finrank_pos_of_ne_bot hW), mul_comm]
  exact deg_le_finrank_mul_of_flag_maxSlope_le F h0 hlast hmono hbound W

/-- **Subquotient Flag Maximal-Slope Reduction Theorem**: `maximalArakelovSlope d_T ⊤ ≤ B_bound`
whenever all nontrivial subquotients `F_{k+1} / F_k` satisfy `maximalArakelovSlope ≤ B_bound`. -/
theorem maximalArakelovSlope_top_le_of_flag_maxSlope_le [Nontrivial T] {N : ℕ}
    (F : Fin (N + 1) → Submodule K T) {B_bound : ℝ}
    (h0 : F 0 = ⊥) (hlast : F (Fin.last N) = ⊤) (hmono : Monotone F)
    (hbound : ∀ k : Fin N, F k.castSucc < F k.succ →
      Submodule.maximalArakelovSlope (Submodule.quotientArakelovDegree d_T (F k.castSucc))
        ((F k.succ).map (F k.castSucc).mkQ) ≤ B_bound) :
    Submodule.maximalArakelovSlope d_T ⊤ ≤ B_bound := by
  obtain ⟨U, hU_ne, _, hU_eq⟩ := Submodule.exists_arakelovSlope_eq_maximalArakelovSlope (d := d_T)
    (top_ne_bot : (⊤ : Submodule K T) ≠ ⊥)
  rw [← hU_eq]
  exact arakelovSlope_le_of_flag_maxSlope_le F h0 hlast hmono hbound hU_ne

/-- Variant of `maximalArakelovSlope_top_le_of_flag_maxSlope_le` using `(F k.succ).map _ ≠ ⊥`. -/
theorem maximalArakelovSlope_top_le_of_flag_subquotient_ne_bot [Nontrivial T] {N : ℕ}
    (F : Fin (N + 1) → Submodule K T) {B_bound : ℝ}
    (h0 : F 0 = ⊥) (hlast : F (Fin.last N) = ⊤) (hmono : Monotone F)
    (hbound : ∀ k : Fin N, (F k.succ).map (F k.castSucc).mkQ ≠ ⊥ →
      Submodule.maximalArakelovSlope (Submodule.quotientArakelovDegree d_T (F k.castSucc))
        ((F k.succ).map (F k.castSucc).mkQ) ≤ B_bound) :
    Submodule.maximalArakelovSlope d_T ⊤ ≤ B_bound :=
  maximalArakelovSlope_top_le_of_flag_maxSlope_le F h0 hlast hmono fun k hlt ↦
    hbound k ((map_mkQ_ne_bot_iff_lt hlt.le).mpr hlt)

end SubquotientFlagReduction

/-! #### Harder--Narasimhan Graded Ranks, Bost--Chen Defect, and Bifiltered Dominance -/

section HarderNarasimhanTensorDominance

section GradedRanks

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The `i`-th graded rank `dim_K (E_{i+1} / E_i)` of a Harder--Narasimhan filtration `H`. -/
noncomputable def hnGradedRank {d : Submodule K V → ℝ}
    (H : Submodule.HarderNarasimhanFiltration d) (i : Fin H.length) : ℕ :=
  Module.finrank K ((H.step i.succ).map (H.step i.castSucc).mkQ)

/-- Additive dimension law for `hnGradedRank` and filtration step ranks. -/
@[simp]
theorem hnGradedRank_add_finrank_step {d : Submodule K V → ℝ}
    (H : Submodule.HarderNarasimhanFiltration d) (i : Fin H.length) :
    hnGradedRank H i + Module.finrank K (H.step i.castSucc) = Module.finrank K (H.step i.succ) :=
  finrank_map_mkQ_add_finrank_eq (H.strictMono i.castSucc_lt_succ).le

/-- Every Harder--Narasimhan graded piece has positive dimension (`1 ≤ hnGradedRank H i`). -/
theorem one_le_hnGradedRank {d : Submodule K V → ℝ}
    (H : Submodule.HarderNarasimhanFiltration d) (i : Fin H.length) : 1 ≤ hnGradedRank H i := by
  have hrk := Submodule.finrank_lt_finrank_of_lt (H.strictMono i.castSucc_lt_succ)
  have hadd := hnGradedRank_add_finrank_step H i
  omega

/-- Every Harder--Narasimhan graded rank is bounded above by `Module.finrank K V`. -/
theorem hnGradedRank_le_finrank {d : Submodule K V → ℝ}
    (H : Submodule.HarderNarasimhanFiltration d) (i : Fin H.length) :
    hnGradedRank H i ≤ Module.finrank K V := by
  have hle := Submodule.finrank_le (H.step i.succ)
  have hadd := hnGradedRank_add_finrank_step H i
  omega

/-- The graded ranks of any Harder--Narasimhan filtration sum to `Module.finrank K V`. -/
theorem sum_hnGradedRank_eq_finrank {d : Submodule K V → ℝ}
    (H : Submodule.HarderNarasimhanFiltration d) :
    ∑ i : Fin H.length, hnGradedRank H i = Module.finrank K V := by
  have hcast : (∑ i : Fin H.length, (hnGradedRank H i : ℝ)) = (Module.finrank K V : ℝ) := by
    have hstep (i : Fin H.length) : (hnGradedRank H i : ℝ) =
        (Module.finrank K (H.step i.succ) : ℝ) - (Module.finrank K (H.step i.castSucc) : ℝ) :=
      eq_sub_of_add_eq (by exact_mod_cast hnGradedRank_add_finrank_step H i)
    simp_rw [hstep]
    have htel := sum_fin_succ_sub_castSucc H.length (fun k ↦ (Module.finrank K (H.step k) : ℝ))
    rwa [H.step_last, finrank_top, H.step_zero, finrank_bot, Nat.cast_zero, sub_zero] at htel
  exact_mod_cast hcast

/-- Every Harder--Narasimhan graded slope is at most `Submodule.maximalArakelovSlope d ⊤`. -/
theorem hnSlope_le_maximalArakelovSlope {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d]
    (H : Submodule.HarderNarasimhanFiltration d) (i : Fin H.length) :
    H.slope i ≤ Submodule.maximalArakelovSlope d ⊤ := by
  have h0 : 0 < H.length := Nat.zero_lt_of_lt i.isLt
  have hbot_lt_top : (⊥ : Submodule K V) < ⊤ := by
    have hlt := H.strictMono (show (0 : Fin (H.length + 1)) < Fin.last H.length from h0)
    rwa [H.step_zero, H.step_last] at hlt
  have : Nontrivial V := by
    obtain ⟨x, -, hx⟩ := IsConcreteLE.exists_of_lt hbot_lt_top
    exact ⟨⟨x, 0, by simpa using hx⟩⟩
  let i₀ : Fin H.length := ⟨0, h0⟩
  have hle : H.slope i ≤ H.slope i₀ := by
    rw [Submodule.HarderNarasimhanFiltration.slope_def,
      Submodule.HarderNarasimhanFiltration.slope_def]
    exact H.strictAnti_slope.antitone (show i₀ ≤ i from Nat.zero_le i.1)
  rwa [show i₀ = ⟨0, H.length_pos⟩ from rfl, H.slope_zero_eq_maximalArakelovSlope] at hle

/-- All Harder--Narasimhan graded pieces of `H` have rank `1` iff `H.length = finrank K V`. -/
theorem forall_hnGradedRank_eq_one_iff {d : Submodule K V → ℝ}
    (H : Submodule.HarderNarasimhanFiltration d) :
    (∀ i : Fin H.length, hnGradedRank H i = 1) ↔ H.length = Module.finrank K V := by
  refine ⟨fun hall ↦ ?_, fun hlen i ↦ ?_⟩
  · rw [← sum_hnGradedRank_eq_finrank H]
    simp [hall]
  · by_contra hne
    have hgt : 1 < hnGradedRank H i := lt_of_le_of_ne (one_le_hnGradedRank H i) (Ne.symm hne)
    have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ one_le_hnGradedRank H j)
      ⟨i, Finset.mem_univ i, hgt⟩
    rw [sum_hnGradedRank_eq_finrank H] at hsum_lt
    simp [hlen] at hsum_lt

end GradedRanks

/-- The *Bost--Chen tensor rank defect* `(1 / 2) * log (min r₁ r₂)`. -/
noncomputable def adelicBostChenDefect (r₁ r₂ : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((min r₁ r₂ : ℕ) : ℝ)

/-- Symmetry of `adelicBostChenDefect`. -/
theorem adelicBostChenDefect_symm (r₁ r₂ : ℕ) :
    adelicBostChenDefect r₁ r₂ = adelicBostChenDefect r₂ r₁ := by
  simp [adelicBostChenDefect, min_comm]

/-- Nonnegativity of `adelicBostChenDefect` for all `r₁, r₂ : ℕ`. -/
theorem adelicBostChenDefect_nonneg (r₁ r₂ : ℕ) : 0 ≤ adelicBostChenDefect r₁ r₂ := by
  rw [adelicBostChenDefect]
  rcases eq_or_ne (min r₁ r₂) 0 with h0 | hpos
  · simp [h0]
  · exact mul_nonneg (by norm_num)
      (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hpos))

/-- Vanishing of `adelicBostChenDefect 1 r` for `1 ≤ r` (`c(1, r) = 0`). -/
@[simp]
theorem adelicBostChenDefect_one_left {r : ℕ} (hr : 1 ≤ r) : adelicBostChenDefect 1 r = 0 := by
  simp [adelicBostChenDefect, Nat.min_eq_left hr]

/-- Vanishing of `adelicBostChenDefect r 1` for `1 ≤ r` (`c(r, 1) = 0`). -/
@[simp]
theorem adelicBostChenDefect_one_right {r : ℕ} (hr : 1 ≤ r) : adelicBostChenDefect r 1 = 0 := by
  simp [adelicBostChenDefect, Nat.min_eq_right hr]

/-- Monotonicity of `adelicBostChenDefect` in both rank arguments across all `ℕ × ℕ`. -/
theorem adelicBostChenDefect_mono {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    adelicBostChenDefect a₁ b₁ ≤ adelicBostChenDefect a₂ b₂ := by
  have hm : min a₁ b₁ ≤ min a₂ b₂ := min_le_min ha hb
  rcases eq_or_ne (min a₁ b₁) 0 with h0 | hpos
  · rw [show adelicBostChenDefect a₁ b₁ = 0 by simp [adelicBostChenDefect, h0]]
    exact adelicBostChenDefect_nonneg a₂ b₂
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hpos)
      (by exact_mod_cast hm)) (by norm_num)

section BifilteredDominance

variable {K E F T : Type*} [DivisionRing K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup F] [Module K F] [FiniteDimensional K F]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T] [Nontrivial T]
  {d_E : Submodule K E → ℝ} {d_F : Submodule K F → ℝ} {d_T : Submodule K T → ℝ}
  [Submodule.IsArakelovDegree d_E] [Submodule.IsArakelovDegree d_F]
  [Submodule.IsArakelovDegree d_T]

/-- **Harder--Narasimhan Tensor Subquotient Reduction Theorem**: if a monotone flag `G` on `T` has
subquotient maximal slopes bounded by `FE.slope i + FF.slope j + c (rk_i, rk_j)` with `c` monotone,
then `maximalArakelovSlope d_T ⊤ ≤ maximalArakelovSlope d_E ⊤ + maximalArakelovSlope d_F ⊤ +
  c (finrank K E) (finrank K F)`. -/
theorem maximalArakelovSlope_tensor_le_of_hn_bifiltration
    (FE : Submodule.HarderNarasimhanFiltration d_E)
    (FF : Submodule.HarderNarasimhanFiltration d_F)
    {N : ℕ} (G : Fin (N + 1) → Submodule K T) (idx : Fin N → Fin FE.length × Fin FF.length)
    {c : ℕ → ℕ → ℝ} (hc_mono : ∀ {a₁ a₂ b₁ b₂ : ℕ}, a₁ ≤ a₂ → b₁ ≤ b₂ → c a₁ b₁ ≤ c a₂ b₂)
    (hG0 : G 0 = ⊥) (hGlast : G (Fin.last N) = ⊤) (hGmono : Monotone G)
    (hsubq : ∀ k : Fin N, G k.castSucc < G k.succ →
      Submodule.maximalArakelovSlope (Submodule.quotientArakelovDegree d_T (G k.castSucc))
        ((G k.succ).map (G k.castSucc).mkQ) ≤
        FE.slope (idx k).1 + FF.slope (idx k).2 +
          c (hnGradedRank FE (idx k).1) (hnGradedRank FF (idx k).2)) :
    Submodule.maximalArakelovSlope d_T ⊤ ≤
      Submodule.maximalArakelovSlope d_E ⊤ + Submodule.maximalArakelovSlope d_F ⊤ +
        c (Module.finrank K E) (Module.finrank K F) := by
  refine maximalArakelovSlope_top_le_of_flag_maxSlope_le G hG0 hGlast hGmono fun k hlt ↦ ?_
  have h1 := hsubq k hlt
  have hsE := hnSlope_le_maximalArakelovSlope FE (idx k).1
  have hsF := hnSlope_le_maximalArakelovSlope FF (idx k).2
  have hc_le := hc_mono (hnGradedRank_le_finrank FE (idx k).1)
    (hnGradedRank_le_finrank FF (idx k).2)
  linarith

/-- **Zero-Defect Rank-1 Left-Factor Harder--Narasimhan Tensor Theorem**: when every graded piece
of `FE` has rank `1` and `c 1 r = 0` for `r ≥ 1`, `maximalArakelovSlope d_T ⊤ ≤
  maximalArakelovSlope d_E ⊤ + maximalArakelovSlope d_F ⊤`. -/
theorem maximalArakelovSlope_tensor_le_of_hn_rank_one_left
    (FE : Submodule.HarderNarasimhanFiltration d_E)
    (FF : Submodule.HarderNarasimhanFiltration d_F)
    {N : ℕ} (G : Fin (N + 1) → Submodule K T) (idx : Fin N → Fin FE.length × Fin FF.length)
    {c : ℕ → ℕ → ℝ} (hc_one : ∀ r : ℕ, 1 ≤ r → c 1 r = 0)
    (hrk_one : ∀ i : Fin FE.length, hnGradedRank FE i = 1)
    (hG0 : G 0 = ⊥) (hGlast : G (Fin.last N) = ⊤) (hGmono : Monotone G)
    (hsubq : ∀ k : Fin N, G k.castSucc < G k.succ →
      Submodule.maximalArakelovSlope (Submodule.quotientArakelovDegree d_T (G k.castSucc))
        ((G k.succ).map (G k.castSucc).mkQ) ≤
        FE.slope (idx k).1 + FF.slope (idx k).2 +
          c (hnGradedRank FE (idx k).1) (hnGradedRank FF (idx k).2)) :
    Submodule.maximalArakelovSlope d_T ⊤ ≤
      Submodule.maximalArakelovSlope d_E ⊤ + Submodule.maximalArakelovSlope d_F ⊤ := by
  refine maximalArakelovSlope_top_le_of_flag_maxSlope_le G hG0 hGlast hGmono fun k hlt ↦ ?_
  have h1 := hsubq k hlt
  rw [hrk_one (idx k).1, hc_one _ (one_le_hnGradedRank FF (idx k).2), add_zero] at h1
  have hsE := hnSlope_le_maximalArakelovSlope FE (idx k).1
  have hsF := hnSlope_le_maximalArakelovSlope FF (idx k).2
  linarith

/-- **Zero-defect semistability preservation** when `E, F` are semistable and `FE` has rank-`1`
graded pieces. -/
theorem isSlopeSemistable_tensor_of_hn_rank_one_left
    (hssE : Submodule.IsSlopeSemistable d_E ⊤) (hssF : Submodule.IsSlopeSemistable d_F ⊤)
    {N : ℕ} (G : Fin (N + 1) → Submodule K T)
    (idx : Fin N →
      Fin (Submodule.harderNarasimhanFiltration d_E).length ×
        Fin (Submodule.harderNarasimhanFiltration d_F).length)
    {c : ℕ → ℕ → ℝ} (hc_one : ∀ r : ℕ, 1 ≤ r → c 1 r = 0)
    (hrk_one : ∀ i, hnGradedRank (Submodule.harderNarasimhanFiltration d_E) i = 1)
    (hG0 : G 0 = ⊥) (hGlast : G (Fin.last N) = ⊤) (hGmono : Monotone G)
    (hsubq : ∀ k : Fin N, G k.castSucc < G k.succ →
      Submodule.maximalArakelovSlope (Submodule.quotientArakelovDegree d_T (G k.castSucc))
        ((G k.succ).map (G k.castSucc).mkQ) ≤
        (Submodule.harderNarasimhanFiltration d_E).slope (idx k).1 +
          (Submodule.harderNarasimhanFiltration d_F).slope (idx k).2 +
          c (hnGradedRank (Submodule.harderNarasimhanFiltration d_E) (idx k).1)
            (hnGradedRank (Submodule.harderNarasimhanFiltration d_F) (idx k).2))
    (hslope_ge : Submodule.arakelovSlope d_E ⊤ + Submodule.arakelovSlope d_F ⊤ ≤
      Submodule.arakelovSlope d_T ⊤) :
    Submodule.IsSlopeSemistable d_T ⊤ ∧
      Submodule.arakelovSlope d_T ⊤ =
        Submodule.arakelovSlope d_E ⊤ + Submodule.arakelovSlope d_F ⊤ := by
  have hmaxE := (Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq
    (Submodule.isSlopeSemistable_iff.mp hssE).1).mp hssE
  have hmaxF := (Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq
    (Submodule.isSlopeSemistable_iff.mp hssF).1).mp hssF
  have hmax_le := maximalArakelovSlope_tensor_le_of_hn_rank_one_left
    (Submodule.harderNarasimhanFiltration d_E) (Submodule.harderNarasimhanFiltration d_F)
    G idx hc_one hrk_one hG0 hGlast hGmono hsubq
  rw [hmaxE, hmaxF] at hmax_le
  have htop_le := Submodule.arakelovSlope_le_maximalArakelovSlope (d := d_T) top_ne_bot le_rfl
  exact ⟨(Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq top_ne_bot).mpr (by linarith),
    by linarith⟩

/-- Specialization of `maximalArakelovSlope_tensor_le_of_hn_bifiltration` to
`adelicBostChenDefect`. -/
theorem maximalArakelovSlope_tensor_le_add_adelicBostChenDefect {N : ℕ}
    (G : Fin (N + 1) → Submodule K T)
    (idx : Fin N →
      Fin (Submodule.harderNarasimhanFiltration d_E).length ×
        Fin (Submodule.harderNarasimhanFiltration d_F).length)
    (hG0 : G 0 = ⊥) (hGlast : G (Fin.last N) = ⊤) (hGmono : Monotone G)
    (hsubq : ∀ k : Fin N, G k.castSucc < G k.succ →
      Submodule.maximalArakelovSlope (Submodule.quotientArakelovDegree d_T (G k.castSucc))
        ((G k.succ).map (G k.castSucc).mkQ) ≤
        (Submodule.harderNarasimhanFiltration d_E).slope (idx k).1 +
          (Submodule.harderNarasimhanFiltration d_F).slope (idx k).2 +
          adelicBostChenDefect
            (hnGradedRank (Submodule.harderNarasimhanFiltration d_E) (idx k).1)
            (hnGradedRank (Submodule.harderNarasimhanFiltration d_F) (idx k).2)) :
    Submodule.maximalArakelovSlope d_T ⊤ ≤
      Submodule.maximalArakelovSlope d_E ⊤ + Submodule.maximalArakelovSlope d_F ⊤ +
        adelicBostChenDefect (Module.finrank K E) (Module.finrank K F) :=
  maximalArakelovSlope_tensor_le_of_hn_bifiltration
    (Submodule.harderNarasimhanFiltration d_E) (Submodule.harderNarasimhanFiltration d_F)
    G idx adelicBostChenDefect_mono hG0 hGlast hGmono hsubq

end BifilteredDominance

end HarderNarasimhanTensorDominance

/-! ### 4. Concrete Number-Field Witnesses and Unstable Tensor Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness

/-- A concrete rank-`2` adelic weighted Hermitian bundle over any number field `K` on `Fin 2 → K`,
with single-place coordinate weights `[K : ℚ] * a` and `[K : ℚ] * b` and global shift `θ`. -/
noncomputable def weightedPlaneBundle (K : Type*) [Field K] [NumberField K] (a b θ : ℝ) :
    AdelicHermitianLattice K (Fin 2) Unit (Fin 2) :=
  diagonalWeightedBundle K (Fin 2) Unit (LinearEquiv.refl K (Fin 2 → K))
    (fun _ ↦ ![(Module.finrank ℚ K : ℝ) * a, (Module.finrank ℚ K : ℝ) * b])
    (Set.toFinite _) θ

/-- Exact ambient degree `(a + b) + 2 * θ` of `weightedPlaneBundle K a b θ`. -/
@[simp]
theorem degree_weightedPlaneBundle_top (K : Type*) [Field K] [NumberField K] (a b θ : ℝ) :
    (weightedPlaneBundle K a b θ).degree ⊤ = (a + b) + 2 * θ := by
  have hd_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
  have htop := degree_diagonalWeightedBundle_top (LinearEquiv.refl K (Fin 2 → K))
    (fun _ : Unit ↦ ![(Module.finrank ℚ K : ℝ) * a, (Module.finrank ℚ K : ℝ) * b])
    (Set.toFinite _) θ
  rw [weightedPlaneBundle, htop]
  simp only [finsum_unique, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fintype.card_fin, Nat.cast_ofNat]
  field_simp [hd_ne]

/-- Exact ambient slope `(a + b) / 2 + θ` of `weightedPlaneBundle K a b θ`. -/
theorem slope_weightedPlaneBundle_top (K : Type*) [Field K] [NumberField K] (a b θ : ℝ) :
    (weightedPlaneBundle K a b θ).slope ⊤ = (a + b) / 2 + θ := by
  rw [AdelicHermitianLattice.slope, Submodule.arakelovSlope_def, degree_weightedPlaneBundle_top,
    finrank_top, Module.finrank_fin_fun, Nat.cast_ofNat]
  ring

/-- Exact degree `a + θ` of the coordinate line `K ∙ ![1, 0]` in `weightedPlaneBundle K a b θ`. -/
theorem degree_weightedPlaneBundle_line0 (K : Type*) [Field K] [NumberField K] (a b θ : ℝ) :
    (weightedPlaneBundle K a b θ).degree (K ∙ ![(1 : K), 0]) = a + θ := by
  have hd_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
  have heq : (![(1 : K), 0] : Fin 2 → K) = Pi.single 0 (1 : K) := by
    ext i
    fin_cases i
    · rfl
    · rfl
  have h0 := degree_diagonalWeightedBundle_refl_span_single (K := K) (ι := Fin 2)
    (fun _ : Unit ↦ ![(Module.finrank ℚ K : ℝ) * a, (Module.finrank ℚ K : ℝ) * b])
    (Set.toFinite _) θ 0
  rw [heq, weightedPlaneBundle, h0]
  simp only [finsum_unique, Matrix.cons_val_zero]
  field_simp [hd_ne]

/-- Exact slope `a + θ` of the coordinate line `K ∙ ![1, 0]` in `weightedPlaneBundle K a b θ`. -/
theorem slope_weightedPlaneBundle_line0 (K : Type*) [Field K] [NumberField K] (a b θ : ℝ) :
    (weightedPlaneBundle K a b θ).slope (K ∙ ![(1 : K), 0]) = a + θ := by
  have hx_ne : (![(1 : K), 0] : Fin 2 → K) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  rw [AdelicHermitianLattice.slope, Submodule.arakelovSlope_def, degree_weightedPlaneBundle_line0,
    finrank_span_singleton hx_ne, Nat.cast_one, div_one]

/-- Equal-weight `weightedPlaneBundle K a a θ` is slope-semistable over every number field `K`. -/
theorem isSlopeSemistable_weightedPlaneBundle_diag (K : Type*) [Field K] [NumberField K]
    (a θ : ℝ) : Submodule.IsSlopeSemistable (weightedPlaneBundle K a a θ).degree ⊤ := by
  rw [Submodule.isSlopeSemistable_iff]
  refine ⟨top_ne_bot, fun U hU _ ↦ ?_⟩
  let dK : ℝ := (Module.finrank ℚ K : ℝ)
  have hd_pos : 0 < dK := Nat.cast_pos.mpr Module.finrank_pos
  have hne := TauCeti.localWeightBases_nonempty (span_range_coordProjForms K (Fin 2)) U
  have hconst : (![dK * a, dK * a] : Fin 2 → ℝ) = fun _ ↦ dK * a := by
    ext i
    fin_cases i
    · rfl
    · rfl
  have hwt : TauCeti.weight (fun _ : Unit ↦ coordProjForms K (Fin 2))
      (fun _ ↦ ![dK * a, dK * a]) U = (Module.finrank K U : ℝ) * (dK * a) := by
    rw [TauCeti.weight_def, finsum_unique, hconst, TauCeti.localWeight_const hne]
  have htw := Submodule.adelicTwistDegree_nonpos (LinearEquiv.refl K (Fin 2 → K)) U
  have hdeg_le : (weightedPlaneBundle K a a θ).degree U ≤ (a + θ) * (Module.finrank K U : ℝ) := by
    rw [weightedPlaneBundle, AdelicHermitianLattice.degree]
    dsimp only [diagonalWeightedBundle]
    change (Submodule.adelicTwistDegree (LinearEquiv.refl K (Fin 2 → K)) U +
      TauCeti.weight (fun _ : Unit ↦ coordProjForms K (Fin 2)) (fun _ ↦ ![dK * a, dK * a]) U) /
        dK + θ * (Module.finrank K U : ℝ) ≤ (a + θ) * (Module.finrank K U : ℝ)
    rw [hwt]
    have hdiv := div_le_div_of_nonneg_right
      (show Submodule.adelicTwistDegree (LinearEquiv.refl K (Fin 2 → K)) U +
        (Module.finrank K U : ℝ) * (dK * a) ≤ (Module.finrank K U : ℝ) * (dK * a) by linarith)
      hd_pos.le
    have hsimp : (Module.finrank K U : ℝ) * (dK * a) / dK = a * (Module.finrank K U : ℝ) := by
      field_simp [hd_pos.ne']
    linarith
  have hsl_top := slope_weightedPlaneBundle_top K a a θ
  rw [AdelicHermitianLattice.slope] at hsl_top
  rw [hsl_top, Submodule.arakelovSlope_def, div_le_iff₀ (finrank_pos_of_ne_bot hU)]
  linarith

/-- Whenever `b < a`, `weightedPlaneBundle K a b θ` is strictly slope-unstable over `K`. -/
theorem not_isSlopeSemistable_weightedPlaneBundle {K : Type*} [Field K] [NumberField K]
    {a b : ℝ} (hab : b < a) (θ : ℝ) :
    ¬ Submodule.IsSlopeSemistable (weightedPlaneBundle K a b θ).degree ⊤ := by
  rw [Submodule.isSlopeSemistable_iff]
  rintro ⟨_, hss⟩
  have hv0_ne : (![(1 : K), 0] : Fin 2 → K) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have h0_ne : (K ∙ ![(1 : K), 0] : Submodule K (Fin 2 → K)) ≠ ⊥ := fun h ↦
    hv0_ne ((Submodule.mem_bot K).mp (h ▸ Submodule.mem_span_singleton_self _))
  have hle := hss (K ∙ ![(1 : K), 0]) h0_ne le_top
  have hsl0 := slope_weightedPlaneBundle_line0 K a b θ
  have hslT := slope_weightedPlaneBundle_top K a b θ
  rw [AdelicHermitianLattice.slope] at hsl0 hslT
  rw [hsl0, hslT] at hle
  linarith

/-- **Exact Harder--Narasimhan filtration of `weightedPlaneBundle K a b θ` for `b < a`** over an
arbitrary number field `K`: length `2`, steps `⊥ < K ∙ ![1, 0] < ⊤`, slopes `a + θ > b + θ`. -/
theorem harderNarasimhanFiltration_weightedPlaneBundle (K : Type*) [Field K] [NumberField K]
    {a b : ℝ} (hab : b < a) (θ : ℝ) :
    let B := weightedPlaneBundle K a b θ
    let L₀ : Submodule K (Fin 2 → K) := K ∙ ![(1 : K), 0]
    ∃ hlen : (Submodule.harderNarasimhanFiltration B.degree).length = 2,
      (Submodule.harderNarasimhanFiltration B.degree).step 0 = ⊥ ∧
      (Submodule.harderNarasimhanFiltration B.degree).step ⟨1, by omega⟩ = L₀ ∧
      (Submodule.harderNarasimhanFiltration B.degree).step ⟨2, by omega⟩ = ⊤ ∧
      (Submodule.harderNarasimhanFiltration B.degree).slope ⟨0, by omega⟩ = a + θ ∧
      (Submodule.harderNarasimhanFiltration B.degree).slope ⟨1, by omega⟩ = b + θ := by
  dsimp only
  set B := weightedPlaneBundle K a b θ
  set L₀ : Submodule K (Fin 2 → K) := K ∙ ![(1 : K), 0]
  have hv0_ne : (![(1 : K), 0] : Fin 2 → K) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hL₀_ne : L₀ ≠ ⊥ := fun h ↦
    hv0_ne ((Submodule.mem_bot K).mp (h ▸ Submodule.mem_span_singleton_self _))
  have hrk_L₀ : Module.finrank K L₀ = 1 := finrank_span_singleton hv0_ne
  have hrk_top : Module.finrank K (⊤ : Submodule K (Fin 2 → K)) = 2 := by
    rw [finrank_top, Module.finrank_fin_fun]
  have hL₀_lt_top : L₀ < ⊤ := lt_of_le_of_ne le_top fun hEq ↦ by
    have hrk : Module.finrank K L₀ = Module.finrank K (⊤ : Submodule K (Fin 2 → K)) := by rw [hEq]
    rw [hrk_L₀, hrk_top] at hrk
    omega
  have hq0 : Submodule.quotientArakelovSlope B.degree ⊥ L₀ = a + θ := by
    rw [Submodule.quotientArakelovSlope_bot_left]
    exact slope_weightedPlaneBundle_line0 K a b θ
  have hq1 : Submodule.quotientArakelovSlope B.degree L₀ ⊤ = b + θ := by
    rw [Submodule.quotientArakelovSlope_def, degree_weightedPlaneBundle_top,
      degree_weightedPlaneBundle_line0, hrk_top, hrk_L₀]
    norm_num
    ring
  let F₀ : Submodule.HarderNarasimhanFiltration B.degree :=
    { length := 2
      step := ![⊥, L₀, ⊤]
      step_zero := rfl
      step_last := rfl
      strictMono := fun i j hij ↦ by
        fin_cases i
        · fin_cases j
          · simp at hij
          · exact bot_lt_iff_ne_bot.mpr hL₀_ne
          · exact bot_lt_top
        · fin_cases j
          · simp at hij
          · simp at hij
          · exact hL₀_lt_top
        · fin_cases j
          · simp at hij
          · simp at hij
          · simp at hij
      semistable_quotient := fun i ↦ by
        fin_cases i
        · refine Submodule.isSlopeSemistable_of_finrank_eq_one ?_
          have hr := finrank_map_mkQ_add_finrank_eq (bot_le : (⊥ : Submodule K (Fin 2 → K)) ≤ L₀)
          rwa [finrank_bot, add_zero, hrk_L₀] at hr
        · refine Submodule.isSlopeSemistable_of_finrank_eq_one ?_
          have hr := finrank_map_mkQ_add_finrank_eq (le_top : L₀ ≤ ⊤)
          rw [hrk_L₀, hrk_top] at hr
          exact Nat.add_right_cancel hr
      strictAnti_slope := fun i j hij ↦ by
        fin_cases i
        · fin_cases j
          · simp at hij
          · change Submodule.quotientArakelovSlope B.degree L₀ ⊤ <
              Submodule.quotientArakelovSlope B.degree ⊥ L₀
            rw [hq0, hq1]
            linarith
        · fin_cases j
          · simp at hij
          · simp at hij }
  suffices ∀ H : Submodule.HarderNarasimhanFiltration B.degree, H = F₀ →
      ∃ hlen : H.length = 2, H.step 0 = ⊥ ∧ H.step ⟨1, by omega⟩ = L₀ ∧
        H.step ⟨2, by omega⟩ = ⊤ ∧ H.slope ⟨0, by omega⟩ = a + θ ∧
        H.slope ⟨1, by omega⟩ = b + θ from
    this _ (Submodule.harderNarasimhanFiltration_unique _ F₀)
  rintro _ rfl
  exact ⟨rfl, rfl, rfl, rfl, (Submodule.HarderNarasimhanFiltration.slope_def _ _).trans hq0,
    (Submodule.HarderNarasimhanFiltration.slope_def _ _).trans hq1⟩

/-- Exact maximal Arakelov slope `(weightedPlaneBundle K a b θ).maxSlope ⊤ = a + θ` when `b < a`. -/
theorem maxSlope_weightedPlaneBundle_top (K : Type*) [Field K] [NumberField K]
    {a b : ℝ} (hab : b < a) (θ : ℝ) :
    (weightedPlaneBundle K a b θ).maxSlope ⊤ = a + θ := by
  obtain ⟨hlen, _, _, _, hsl0, _⟩ := harderNarasimhanFiltration_weightedPlaneBundle K hab θ
  set H := Submodule.harderNarasimhanFiltration (weightedPlaneBundle K a b θ).degree
  rw [AdelicHermitianLattice.maxSlope, ← H.slope_zero_eq_maximalArakelovSlope,
    show (⟨0, H.length_pos⟩ : Fin H.length) = ⟨0, by omega⟩ from rfl]
  exact hsl0

/-- Rank-`4` Kronecker-sum weighted adelic Hermitian bundle on `Fin 4 → K` with weights
`[2a, a+b, a+b, 2b]` (scaled by `[K : ℚ]`). -/
noncomputable def weightedTensorFourBundle (K : Type*) [Field K] [NumberField K] (a b : ℝ) :
    AdelicHermitianLattice K (Fin 4) Unit (Fin 4) :=
  diagonalWeightedBundle K (Fin 4) Unit (LinearEquiv.refl K (Fin 4 → K))
    (fun _ ↦ ![(Module.finrank ℚ K : ℝ) * (2 * a), (Module.finrank ℚ K : ℝ) * (a + b),
      (Module.finrank ℚ K : ℝ) * (a + b), (Module.finrank ℚ K : ℝ) * (2 * b)])
    (Set.toFinite _) 0

/-- Exact ambient slope `a + b` and maximal slope `2 * a` of `weightedTensorFourBundle K a b`
whenever `b ≤ a`. -/
theorem maxSlope_and_slope_weightedTensorFourBundle (K : Type*) [Field K] [NumberField K]
    {a b : ℝ} (hab : b ≤ a) :
    (weightedTensorFourBundle K a b).slope ⊤ = a + b ∧
      (weightedTensorFourBundle K a b).maxSlope ⊤ = 2 * a := by
  set T := weightedTensorFourBundle K a b
  let dK : ℝ := (Module.finrank ℚ K : ℝ)
  let v4 : Fin 4 → ℝ := ![dK * (2 * a), dK * (a + b), dK * (a + b), dK * (2 * b)]
  have hd_pos : 0 < dK := Nat.cast_pos.mpr Module.finrank_pos
  have hd_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := hd_pos.ne'
  have hdeg_top : T.degree ⊤ = 4 * (a + b) := by
    have htop := degree_diagonalWeightedBundle_top (LinearEquiv.refl K (Fin 4 → K))
      (fun _ : Unit ↦ v4) (Set.toFinite _) 0
    dsimp only [T, weightedTensorFourBundle]
    rw [htop]
    simp only [v4, dK, finsum_unique, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_mul, add_zero]
    field_simp [hd_ne]
    ring
  have hsl_top : T.slope ⊤ = a + b := by
    rw [AdelicHermitianLattice.slope, Submodule.arakelovSlope_def, hdeg_top, finrank_top,
      Module.finrank_fin_fun, Nat.cast_ofNat]
    ring
  have hline0 : T.slope (K ∙ Pi.single (0 : Fin 4) (1 : K)) = 2 * a := by
    have hx_ne : (Pi.single (0 : Fin 4) (1 : K) : Fin 4 → K) ≠ 0 := single_one_ne_zero 0
    have hdeg0 : T.degree (K ∙ Pi.single (0 : Fin 4) (1 : K)) = 2 * a := by
      have h0 := degree_diagonalWeightedBundle_refl_span_single (K := K) (ι := Fin 4)
        (fun _ : Unit ↦ v4) (Set.toFinite _) 0 0
      dsimp only [T, weightedTensorFourBundle]
      rw [h0]
      simp only [v4, dK, finsum_unique, Matrix.cons_val_zero, add_zero]
      field_simp [hd_ne]
    rw [AdelicHermitianLattice.slope, Submodule.arakelovSlope_def, hdeg0,
      finrank_span_singleton hx_ne, Nat.cast_one, div_one]
  have hne0 : (K ∙ Pi.single (0 : Fin 4) (1 : K) : Submodule K (Fin 4 → K)) ≠ ⊥ := fun h ↦
    single_one_ne_zero (0 : Fin 4)
      ((Submodule.mem_bot K).mp (h ▸ Submodule.mem_span_singleton_self _))
  have hge : 2 * a ≤ T.maxSlope ⊤ :=
    hline0 ▸ Submodule.arakelovSlope_le_maximalArakelovSlope (d := T.degree) hne0 le_top
  have hle : T.maxSlope ⊤ ≤ 2 * a := by
    obtain ⟨U, hU_ne, _, hU_eq⟩ := Submodule.exists_arakelovSlope_eq_maximalArakelovSlope
      (d := T.degree) (top_ne_bot : (⊤ : Submodule K (Fin 4 → K)) ≠ ⊥)
    rw [AdelicHermitianLattice.maxSlope, ← hU_eq, Submodule.arakelovSlope_def,
      div_le_iff₀ (finrank_pos_of_ne_bot hU_ne)]
    have hne_bases := TauCeti.localWeightBases_nonempty (span_range_coordProjForms K (Fin 4)) U
    have hpt : v4 ≤ fun _ ↦ dK * (2 * a) := fun p ↦ by
      fin_cases p
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
      · exact mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
      · exact mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
    have hwt_le : TauCeti.weight (fun _ : Unit ↦ coordProjForms K (Fin 4)) (fun _ ↦ v4) U ≤
        (Module.finrank K U : ℝ) * (dK * (2 * a)) := by
      rw [TauCeti.weight_def, finsum_unique]
      exact (TauCeti.localWeight_mono hpt).trans_eq (TauCeti.localWeight_const hne_bases _)
    have htw_le := Submodule.adelicTwistDegree_nonpos (LinearEquiv.refl K (Fin 4 → K)) U
    have hdiv := div_le_div_of_nonneg_right
      (show Submodule.adelicTwistDegree (LinearEquiv.refl K (Fin 4 → K)) U +
        TauCeti.weight (fun _ : Unit ↦ coordProjForms K (Fin 4)) (fun _ ↦ v4) U ≤
        (Module.finrank K U : ℝ) * (dK * (2 * a)) by linarith) hd_pos.le
    have hsimp : (Module.finrank K U : ℝ) * (dK * (2 * a)) / dK =
        2 * a * (Module.finrank K U : ℝ) := by field_simp [hd_pos.ne']
    dsimp only [T, weightedTensorFourBundle, AdelicHermitianLattice.degree, diagonalWeightedBundle]
    change (Submodule.adelicTwistDegree (LinearEquiv.refl K (Fin 4 → K)) U +
      TauCeti.weight (fun _ : Unit ↦ coordProjForms K (Fin 4)) (fun _ ↦ v4) U) / dK +
      0 * (Module.finrank K U : ℝ) ≤ 2 * a * (Module.finrank K U : ℝ)
    linarith
  exact ⟨hsl_top, le_antisymm hle hge⟩

/-- Closed ground rank-`2` unstable adelic Hermitian lattice over `ℚ` with weights `(4, 0)`. -/
noncomputable def ratWeightedPlaneLattice : AdelicHermitianLattice ℚ (Fin 2) Unit (Fin 2) :=
  weightedPlaneBundle ℚ 4 0 0

/-- Closed ground rank-`4` Kronecker-sum adelic Hermitian lattice over `ℚ` with weights
`(8, 4, 4, 0)`. -/
noncomputable def ratWeightedTensorFourLattice : AdelicHermitianLattice ℚ (Fin 4) Unit (Fin 4) :=
  weightedTensorFourBundle ℚ 4 0

/-- **Sharpness and Instability Counterexample over `ℚ`**: for `E = ratWeightedPlaneLattice` and
`EF = ratWeightedTensorFourLattice`, `EF.maxSlope ⊤ = 8 = E.maxSlope ⊤ + E.maxSlope ⊤`, while
`E.slope ⊤ + E.slope ⊤ + adelicBostChenDefect 2 2 < EF.maxSlope ⊤`, showing `maximalArakelovSlope`
cannot be replaced by `arakelovSlope` when factors are unstable. -/
theorem sharpness_unstable_tensor_slope_rat :
    ratWeightedPlaneLattice.slope ⊤ = 2 ∧
      ratWeightedPlaneLattice.maxSlope ⊤ = 4 ∧
      ratWeightedTensorFourLattice.slope ⊤ = 4 ∧
      ratWeightedTensorFourLattice.maxSlope ⊤ = 8 ∧
      ratWeightedPlaneLattice.slope ⊤ + ratWeightedPlaneLattice.slope ⊤ +
        adelicBostChenDefect 2 2 < ratWeightedTensorFourLattice.maxSlope ⊤ := by
  dsimp only [ratWeightedPlaneLattice, ratWeightedTensorFourLattice]
  have hE_sl : (weightedPlaneBundle ℚ 4 0 0).slope ⊤ = 2 := by
    rw [slope_weightedPlaneBundle_top]
    norm_num
  have hE_max : (weightedPlaneBundle ℚ 4 0 0).maxSlope ⊤ = 4 := by
    rw [maxSlope_weightedPlaneBundle_top ℚ (by norm_num : (0 : ℝ) < 4) 0]
    norm_num
  obtain ⟨hEF_sl, hEF_max⟩ :=
    maxSlope_and_slope_weightedTensorFourBundle ℚ (by norm_num : (0 : ℝ) ≤ 4)
  have hexp : (2 : ℝ) < Real.exp 2 := by
    linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)]
  have hlog2 : Real.log 2 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  have hdef : adelicBostChenDefect 2 2 < 1 := by
    rw [adelicBostChenDefect, min_self, Nat.cast_ofNat]
    linarith
  exact ⟨hE_sl, hE_max, by linarith, by linarith, by linarith⟩

end ConcreteWitnessesAndSharpness

end Arakelov.SymmetricTensorSlope
