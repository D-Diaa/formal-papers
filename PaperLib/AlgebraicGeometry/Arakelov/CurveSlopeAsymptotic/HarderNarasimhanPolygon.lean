module

public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.AdelicBundle
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Minimal Quotient Slopes, Instability Gaps, and Harder–Narasimhan Polygons

This module develops Bost's extremal quotient slope theory, instability slope gap, and
piecewise-linear Harder–Narasimhan polygon majorization for supermodular Arakelov degree
functionals over a division ring (Bost 1996, §§3.2–3.3; Gillet–Soulé 1991).

## Main declarations

* `Submodule.minimalArakelovSlope`, `Submodule.minimalArakelovSlope_bot`,
  `Submodule.minimalArakelovSlope_le_quotientArakelovSlope`,
  `Submodule.minimalArakelovSlope_exists_eq_quotientArakelovSlope`,
  `Submodule.minimalArakelovSlope_existsUnique_kernel`, `Submodule.minimalArakelovSlopeKernel`,
  `Submodule.minimalArakelovSlope_le_arakelovSlope`,
  `Submodule.minimalArakelovSlope_le_maximalArakelovSlope`,
  `Submodule.minimalArakelovSlope_le_quotient`.
* `Submodule.arakelovSlopeGap`, `Submodule.arakelovSlopeGap_bot`,
  `Submodule.arakelovSlopeGap_nonneg`,
  `Submodule.minimalArakelovSlope_eq_arakelovSlope_iff_isSlopeSemistable`,
  `Submodule.arakelovSlopeGap_eq_zero_iff_isSlopeSemistable`,
  `Submodule.arakelovSlopeGap_pos_iff_not_isSlopeSemistable`,
  `Submodule.arakelovSlopeGap_ge_sub_quotientArakelovSlope`.
* `Submodule.hnPolygonRestrictionDegree`, `Submodule.hnPolygonOfFiltration`, `Submodule.hnPolygon`,
  `Submodule.hnPolygon_zero`, `Submodule.hnPolygon_bot`, `Submodule.hnPolygon_finrank`,
  `Submodule.hnPolygon_concaveOn`, `Submodule.hnPolygon_ge_deg_of_le`,
  `Submodule.hnPolygon_filtration_majorization`.
* `Submodule.minimalArakelovSlope_eq_bot_of_lt`,
  `Submodule.minimalArakelovSlope_domRestrict_range_eq_bot`,
  `Submodule.minimalArakelovSlope_le_ker_of_deg_sub_le`,
  `Submodule.arakelovSlopeGap_adelicTwistDegree_refl_rat_fin_two`,
  `Submodule.arakelovSlopeGap_subspaceBoostDegree_rat_fin_two`,
  `Submodule.hnPolygon_subspaceBoostDegree_rat_fin_two`,
  `Submodule.minimalArakelovSlope_sharp_eq_rat_fin_two`.
-/

@[expose] public section

namespace Submodule

section GeneralDefs
variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]

/-! ### Minimal Quotient Arakelov Slope, Instability Gap, and Subspace Restriction -/

/-- The *minimal quotient Arakelov slope* $\widehat{\mu}_{\min}(W)$, defined as the infimum of
`quotientArakelovSlope deg U W` over proper submodules `U < W` (`0` on `⊥`). -/
noncomputable def minimalArakelovSlope (deg : Submodule K E → ℝ) (W : Submodule K E) : ℝ :=
  sInf ((fun U ↦ quotientArakelovSlope deg U W) '' {U : Submodule K E | U < W})

/-- Definitional unfolding of `Submodule.minimalArakelovSlope`. -/
theorem minimalArakelovSlope_def (deg : Submodule K E → ℝ) (W : Submodule K E) :
    minimalArakelovSlope deg W =
      sInf ((fun U ↦ quotientArakelovSlope deg U W) '' {U : Submodule K E | U < W}) := rfl

/-- The minimal quotient Arakelov slope of `⊥` is `0`. -/
@[simp, grind =] theorem minimalArakelovSlope_bot (deg : Submodule K E → ℝ) :
    minimalArakelovSlope deg ⊥ = 0 := by
  rw [minimalArakelovSlope_def]
  have hempty : {U : Submodule K E | U < ⊥} = ∅ := by
    ext U
    simp
  rw [hempty, Set.image_empty, Real.sInf_empty]

/-- The *Arakelov instability slope gap* $\widehat{\mu}_{\max}(W) - \widehat{\mu}_{\min}(W)$. -/
noncomputable def arakelovSlopeGap (deg : Submodule K E → ℝ) (W : Submodule K E) : ℝ :=
  maximalArakelovSlope deg W - minimalArakelovSlope deg W

/-- Definitional unfolding of `Submodule.arakelovSlopeGap`. -/
theorem arakelovSlopeGap_def (deg : Submodule K E → ℝ) (W : Submodule K E) :
    arakelovSlopeGap deg W = maximalArakelovSlope deg W - minimalArakelovSlope deg W := rfl

private lemma arakelovSlopeGap_maximalArakelovSlope_bot (deg : Submodule K E → ℝ) :
    maximalArakelovSlope deg ⊥ = 0 := by
  rw [maximalArakelovSlope_def]
  have hempty : {U : Submodule K E | U ≠ ⊥ ∧ U ≤ (⊥ : Submodule K E)} = ∅ := by
    ext U
    simp only [Set.mem_ofPred_eq, le_bot_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hne hEq ↦ hne hEq
  rw [hempty, Set.image_empty, Real.sSup_empty]

/-- The Arakelov instability slope gap of `⊥` is `0`. -/
@[simp, grind =] theorem arakelovSlopeGap_bot (deg : Submodule K E → ℝ) :
    arakelovSlopeGap deg ⊥ = 0 := by
  rw [arakelovSlopeGap_def, arakelovSlopeGap_maximalArakelovSlope_bot, minimalArakelovSlope_bot,
    sub_self]

/-- The *restricted Arakelov degree functional* `S ↦ deg (S.map W.subtype)` on `W`. -/
def hnPolygonRestrictionDegree (deg : Submodule K E → ℝ) (W : Submodule K E)
    (S : Submodule K W) : ℝ := deg (S.map W.subtype)

/-- Definitional unfolding of `Submodule.hnPolygonRestrictionDegree`. -/
theorem hnPolygonRestrictionDegree_def (deg : Submodule K E → ℝ) (W : Submodule K E)
    (S : Submodule K W) : hnPolygonRestrictionDegree deg W S = deg (S.map W.subtype) := rfl

/-- The restricted degree functional vanishes on `⊥` for every Arakelov degree functional. -/
@[simp, grind =] theorem hnPolygonRestrictionDegree_bot {deg : Submodule K E → ℝ}
    [IsArakelovDegree deg] (W : Submodule K E) : hnPolygonRestrictionDegree deg W ⊥ = 0 := by
  rw [hnPolygonRestrictionDegree_def, Submodule.map_bot, IsArakelovDegree.map_bot (d := deg)]

/-- Evaluating `hnPolygonRestrictionDegree deg W` at `⊤` recovers `deg W`. -/
@[simp, grind =] theorem hnPolygonRestrictionDegree_top (deg : Submodule K E → ℝ)
    (W : Submodule K E) : hnPolygonRestrictionDegree deg W ⊤ = deg W := by
  rw [hnPolygonRestrictionDegree_def, Submodule.map_top, Submodule.range_subtype]

/-- Restricting an Arakelov degree functional `deg` to `W` yields an Arakelov degree functional. -/
theorem hnPolygonRestrictionDegree_isArakelovDegree {deg : Submodule K E → ℝ}
    [IsArakelovDegree deg] (W : Submodule K E) :
    IsArakelovDegree (hnPolygonRestrictionDegree deg W) where
  map_bot := hnPolygonRestrictionDegree_bot W
  supermodular S₁ S₂ := by
    have hsm := IsArakelovDegree.supermodular (d := deg) (S₁.map W.subtype) (S₂.map W.subtype)
    rw [hnPolygonRestrictionDegree_def, hnPolygonRestrictionDegree_def,
      hnPolygonRestrictionDegree_def, hnPolygonRestrictionDegree_def,
      Submodule.map_inf W.subtype W.injective_subtype, Submodule.map_sup S₁ S₂ W.subtype]
    exact hsm
  finite_ge c := ((IsArakelovDegree.finite_ge (d := deg) c).preimage
    (Submodule.map_injective_of_injective W.injective_subtype).injOn).subset fun _ hS ↦ hS

private lemma hnPolygonRestrictionDegree_arakelovSlope (deg : Submodule K E → ℝ)
    (W : Submodule K E) (S : Submodule K W) :
    arakelovSlope (hnPolygonRestrictionDegree deg W) S = arakelovSlope deg (S.map W.subtype) := by
  rw [arakelovSlope_def, arakelovSlope_def, hnPolygonRestrictionDegree_def,
    Submodule.finrank_map_subtype_eq W S]

private lemma hnPolygonRestrictionDegree_quotientArakelovSlope (deg : Submodule K E → ℝ)
    (W : Submodule K E) (S₁ S₂ : Submodule K W) :
    quotientArakelovSlope (hnPolygonRestrictionDegree deg W) S₁ S₂ =
      quotientArakelovSlope deg (S₁.map W.subtype) (S₂.map W.subtype) := by
  rw [quotientArakelovSlope_def, quotientArakelovSlope_def, hnPolygonRestrictionDegree_def,
    hnPolygonRestrictionDegree_def, Submodule.finrank_map_subtype_eq W S₁,
    Submodule.finrank_map_subtype_eq W S₂]

private lemma hnPolygonRestrictionDegree_map_lt_of_lt_top {W : Submodule K E}
    {S : Submodule K W} (hS : S < ⊤) : S.map W.subtype < W := by
  refine lt_of_le_of_ne (Submodule.map_subtype_le W S) fun hEq ↦ hS.ne ?_
  apply Submodule.map_injective_of_injective W.injective_subtype
  rw [hEq, Submodule.map_top, Submodule.range_subtype]

private lemma hnPolygonRestrictionDegree_comap_spec {U W : Submodule K E} (hUW : U ≤ W) :
    (U.comap W.subtype).map W.subtype = U ∧
      (U < W → U.comap W.subtype < ⊤) ∧ (U ≠ ⊥ → U.comap W.subtype ≠ ⊥) := by
  have hmap : (U.comap W.subtype).map W.subtype = U :=
    Submodule.map_comap_eq_self (by rwa [Submodule.range_subtype])
  refine ⟨hmap, fun hlt ↦ lt_of_le_of_ne le_top fun hEq ↦ hlt.ne ?_,
    fun hne hb ↦ hne (by rw [← hmap, hb, Submodule.map_bot])⟩
  rw [← hmap, hEq, Submodule.map_top, Submodule.range_subtype]

private lemma hnPolygonRestrictionDegree_image_quotient_eq (deg : Submodule K E → ℝ)
    (W : Submodule K E) :
    ((fun S ↦ quotientArakelovSlope (hnPolygonRestrictionDegree deg W) S ⊤) ''
      {S : Submodule K W | S < ⊤}) =
      ((fun U ↦ quotientArakelovSlope deg U W) '' {U : Submodule K E | U < W}) := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map W.subtype, hnPolygonRestrictionDegree_map_lt_of_lt_top hS, ?_⟩
    rw [hnPolygonRestrictionDegree_quotientArakelovSlope, Submodule.map_top,
      Submodule.range_subtype]
  · rintro ⟨U, hUW, rfl⟩
    obtain ⟨hmap, hlt, _⟩ := hnPolygonRestrictionDegree_comap_spec hUW.le
    refine ⟨U.comap W.subtype, hlt hUW, ?_⟩
    rw [hnPolygonRestrictionDegree_quotientArakelovSlope, hmap, Submodule.map_top,
      Submodule.range_subtype]

private lemma hnPolygonRestrictionDegree_minimalArakelovSlope_top (deg : Submodule K E → ℝ)
    (W : Submodule K E) :
    minimalArakelovSlope (hnPolygonRestrictionDegree deg W) ⊤ = minimalArakelovSlope deg W := by
  rw [minimalArakelovSlope_def, minimalArakelovSlope_def,
    hnPolygonRestrictionDegree_image_quotient_eq]

private lemma hnPolygonRestrictionDegree_maximalArakelovSlope_top (deg : Submodule K E → ℝ)
    (W : Submodule K E) :
    maximalArakelovSlope (hnPolygonRestrictionDegree deg W) ⊤ = maximalArakelovSlope deg W := by
  rw [maximalArakelovSlope_def, maximalArakelovSlope_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, ⟨hSne, _⟩, rfl⟩
    have hUne : S.map W.subtype ≠ ⊥ := fun hb ↦ hSne <| by
      apply Submodule.map_injective_of_injective W.injective_subtype
      rw [hb, Submodule.map_bot]
    exact ⟨S.map W.subtype, ⟨hUne, Submodule.map_subtype_le W S⟩,
      (hnPolygonRestrictionDegree_arakelovSlope deg W S).symm⟩
  · rintro ⟨U, ⟨hUne, hUW⟩, rfl⟩
    obtain ⟨hmap, _, hne⟩ := hnPolygonRestrictionDegree_comap_spec hUW
    refine ⟨U.comap W.subtype, ⟨hne hUne, le_top⟩, ?_⟩
    rw [hnPolygonRestrictionDegree_arakelovSlope, hmap]

private lemma hnPolygon_strictAnti_slope {deg : Submodule K E → ℝ}
    (F : HarderNarasimhanFiltration deg) : StrictAnti F.slope := by
  intro i j hij
  rw [HarderNarasimhanFiltration.slope_def, HarderNarasimhanFiltration.slope_def]
  exact F.strictAnti_slope hij

/-- The piecewise-linear *Harder–Narasimhan polygon* `x ↦ P_F(x)` of a filtration `F`. -/
noncomputable def hnPolygonOfFiltration {deg : Submodule K E → ℝ}
    (F : HarderNarasimhanFiltration deg) (x : ℝ) : ℝ :=
  ∑ i : Fin F.length, (min (max x 0) (Module.finrank K (F.step i.succ) : ℝ) -
    min (max x 0) (Module.finrank K (F.step i.castSucc) : ℝ)) * F.slope i

/-- Definitional unfolding of `Submodule.hnPolygonOfFiltration`. -/
theorem hnPolygonOfFiltration_def {deg : Submodule K E → ℝ}
    (F : HarderNarasimhanFiltration deg) (x : ℝ) : hnPolygonOfFiltration F x =
      ∑ i : Fin F.length, (min (max x 0) (Module.finrank K (F.step i.succ) : ℝ) -
        min (max x 0) (Module.finrank K (F.step i.castSucc) : ℝ)) * F.slope i := rfl

/-- Every Harder–Narasimhan filtration polygon vanishes at `0`. -/
@[simp, grind =] theorem hnPolygonOfFiltration_zero {deg : Submodule K E → ℝ}
    (F : HarderNarasimhanFiltration deg) : hnPolygonOfFiltration F 0 = 0 := by
  rw [hnPolygonOfFiltration_def, max_self]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [min_eq_left (Nat.cast_nonneg _), min_eq_left (Nat.cast_nonneg _), sub_self, zero_mul]

/-! ### Attainment, Minimal Quotient Kernel, Slope Sandwich, and Instability Gap -/

section FiniteDimensional
variable [FiniteDimensional K E]

private lemma minimalArakelovSlope_finrank_pos_of_ne_bot {U : Submodule K E} (hU : U ≠ ⊥) :
    0 < (Module.finrank K U : ℝ) := Nat.cast_pos.mpr (Submodule.one_le_finrank_iff.mpr hU)

private lemma minimalArakelovSlope_finrank_sub_pos_of_lt {U W : Submodule K E} (hUW : U < W) :
    0 < (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) :=
  sub_pos.mpr (Nat.cast_lt.mpr (Submodule.finrank_lt_finrank_of_lt hUW))

private lemma minimalArakelovSlope_finrank_mul_slope_eq (deg : Submodule K E → ℝ)
    {U : Submodule K E} (hU : U ≠ ⊥) : (Module.finrank K U : ℝ) * arakelovSlope deg U = deg U := by
  rw [arakelovSlope_def]
  exact mul_div_cancel₀ (deg U) (minimalArakelovSlope_finrank_pos_of_ne_bot hU).ne'

private lemma minimalArakelovSlope_finrank_sub_mul_quotient_eq (deg : Submodule K E → ℝ)
    {U W : Submodule K E} (hUW : U < W) :
    ((Module.finrank K W : ℝ) - (Module.finrank K U : ℝ)) * quotientArakelovSlope deg U W =
      deg W - deg U := by
  rw [quotientArakelovSlope_def]
  exact mul_div_cancel₀ (deg W - deg U) (minimalArakelovSlope_finrank_sub_pos_of_lt hUW).ne'

private lemma hnPolygon_telescoping_sum : ∀ (n : ℕ) (g : Fin (n + 1) → ℝ),
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0
  | 0, g => by
    have _ := g 0
    simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [hnPolygon_telescoping_sum n (fun j ↦ g j.castSucc)]
    simp [Fin.succ_last, Fin.castSucc_zero]

private lemma hnPolygon_abel_sum : ∀ (k : ℕ) (u : Fin (k + 2) → ℝ), u 0 = 0 →
    ∀ (μ : Fin (k + 1) → ℝ), ∑ i : Fin (k + 1), (u i.succ - u i.castSucc) * μ i =
      u (Fin.last (k + 1)) * μ (Fin.last k) + ∑ j : Fin k, (μ j.castSucc - μ j.succ) *
        u j.succ.castSucc
  | 0, u, hu0, μ => by
    rw [Fin.sum_univ_one]
    simp [hu0]
  | k + 1, u, hu0, μ => by
    rw [Fin.sum_univ_castSucc]
    have hih := hnPolygon_abel_sum k (fun a ↦ u a.castSucc)
      (by simpa [Fin.castSucc_zero] using hu0) (fun i ↦ μ i.castSucc)
    simp_rw [Fin.castSucc_succ] at hih ⊢
    have hlast : (Fin.last k).castSucc.succ = (Fin.last (k + 1)).castSucc := by
      rw [← Fin.castSucc_succ, Fin.succ_last]
    rw [hih, Fin.sum_univ_castSucc, hlast]
    simp only [Fin.succ_last]
    ring

private lemma minimalArakelovSlope_deg_top_eq_sum {deg : Submodule K E → ℝ}
    [IsArakelovDegree deg] (F : HarderNarasimhanFiltration deg) : deg ⊤ = ∑ i : Fin F.length,
      ((Module.finrank K (F.step i.succ) : ℝ) - (Module.finrank K (F.step i.castSucc) : ℝ)) *
        F.slope i := by
  have hterm (i : Fin F.length) : ((Module.finrank K (F.step i.succ) : ℝ) -
      (Module.finrank K (F.step i.castSucc) : ℝ)) * F.slope i =
      deg (F.step i.succ) - deg (F.step i.castSucc) := by
    rw [HarderNarasimhanFiltration.slope_def]
    exact minimalArakelovSlope_finrank_sub_mul_quotient_eq deg (F.strictMono i.castSucc_lt_succ)
  simp_rw [hterm]
  rw [hnPolygon_telescoping_sum F.length (fun j ↦ deg (F.step j)), F.step_last, F.step_zero,
    IsArakelovDegree.map_bot (d := deg), sub_zero]

private noncomputable def hnPolygonCodimStep {deg : Submodule K E → ℝ}
    (F : HarderNarasimhanFiltration deg) (U : Submodule K E) (i : Fin F.length) : ℝ :=
  ((Module.finrank K (F.step i.succ) : ℝ) - (Module.finrank K (F.step i.castSucc) : ℝ)) -
    ((Module.finrank K (U ⊓ F.step i.succ : Submodule K E) : ℝ) -
      (Module.finrank K (U ⊓ F.step i.castSucc : Submodule K E) : ℝ))

private lemma minimalArakelovSlope_codim_step_nonneg {deg : Submodule K E → ℝ}
    (F : HarderNarasimhanFiltration deg) (U : Submodule K E) (i : Fin F.length) :
    0 ≤ hnPolygonCodimStep F U i := by
  dsimp only [hnPolygonCodimStep]
  have hlt : F.step i.castSucc < F.step i.succ := F.strictMono i.castSucc_lt_succ
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ F.step i.succ) (F.step i.castSucc)
  rw [inf_assoc, inf_eq_right.mpr hlt.le] at hgrass
  have hgr : (Module.finrank K ((U ⊓ F.step i.succ) ⊔ F.step i.castSucc : Submodule K E) : ℝ) +
      (Module.finrank K (U ⊓ F.step i.castSucc : Submodule K E) : ℝ) =
      (Module.finrank K (U ⊓ F.step i.succ : Submodule K E) : ℝ) +
        (Module.finrank K (F.step i.castSucc) : ℝ) := by exact_mod_cast hgrass
  have hm : (Module.finrank K ((U ⊓ F.step i.succ) ⊔ F.step i.castSucc : Submodule K E) : ℝ) ≤
      (Module.finrank K (F.step i.succ) : ℝ) :=
    Nat.cast_le.mpr (Submodule.finrank_mono (sup_le inf_le_right hlt.le))
  linarith

omit [FiniteDimensional K E] in
private lemma hnPolygon_codim_prefix_sum {deg : Submodule K E → ℝ}
    (F : HarderNarasimhanFiltration deg) (U : Submodule K E) {m : ℕ} (hm : m ≤ F.length) :
    ∑ j : Fin m, hnPolygonCodimStep F U ⟨j.1, Nat.lt_of_lt_of_le j.isLt hm⟩ =
      (Module.finrank K (F.step ⟨m, Nat.lt_succ_of_le hm⟩) : ℝ) -
        (Module.finrank K (U ⊓ F.step ⟨m, Nat.lt_succ_of_le hm⟩ : Submodule K E) : ℝ) := by
  have h := hnPolygon_telescoping_sum m (fun a ↦
    (Module.finrank K (F.step ⟨a.1, Nat.lt_succ_of_le (Nat.le_trans (Fin.le_last a) hm)⟩) : ℝ) -
      (Module.finrank K (U ⊓ F.step ⟨a.1, Nat.lt_succ_of_le
        (Nat.le_trans (Fin.le_last a) hm)⟩ : Submodule K E) : ℝ))
  have hc : ∑ j : Fin m, hnPolygonCodimStep F U ⟨j.1, Nat.lt_of_lt_of_le j.isLt hm⟩ =
      ∑ j : Fin m, (((Module.finrank K (F.step ⟨j.succ.1, Nat.lt_succ_of_le
          (Nat.le_trans (Fin.le_last j.succ) hm)⟩) : ℝ) -
        (Module.finrank K (U ⊓ F.step ⟨j.succ.1, Nat.lt_succ_of_le
          (Nat.le_trans (Fin.le_last j.succ) hm)⟩ : Submodule K E) : ℝ)) -
      ((Module.finrank K (F.step ⟨j.castSucc.1, Nat.lt_succ_of_le
          (Nat.le_trans (Fin.le_last j.castSucc) hm)⟩) : ℝ) -
        (Module.finrank K (U ⊓ F.step ⟨j.castSucc.1, Nat.lt_succ_of_le
          (Nat.le_trans (Fin.le_last j.castSucc) hm)⟩ : Submodule K E) : ℝ))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : (⟨j.1, Nat.lt_of_lt_of_le j.isLt hm⟩ : Fin F.length).succ =
        ⟨j.succ.1, Nat.lt_succ_of_le (Nat.le_trans (Fin.le_last j.succ) hm)⟩ := rfl
    have hc0 : (⟨j.1, Nat.lt_of_lt_of_le j.isLt hm⟩ : Fin F.length).castSucc =
        ⟨j.castSucc.1, Nat.lt_succ_of_le (Nat.le_trans (Fin.le_last j.castSucc) hm)⟩ := rfl
    dsimp only [hnPolygonCodimStep]
    rw [hs, hc0]
    ring
  have h0 : (⟨(0 : Fin (m + 1)).1, Nat.lt_succ_of_le (Nat.le_trans (Fin.le_last 0) hm)⟩ :
      Fin (F.length + 1)) = 0 := rfl
  have hl : (⟨(Fin.last m).1, Nat.lt_succ_of_le (Nat.le_trans (Fin.le_last (Fin.last m)) hm)⟩ :
      Fin (F.length + 1)) = ⟨m, Nat.lt_succ_of_le hm⟩ := rfl
  rw [hc, h, hl, h0, F.step_zero, inf_bot_eq, finrank_bot, Nat.cast_zero, sub_self, sub_zero]

/-- **Quotient Harder–Narasimhan polygon lower-envelope inequality**: for any Harder–Narasimhan
filtration `F` of `E` and submodule `U ≤ E`, `∑ i, c_i(U) * F.slope i ≤ deg ⊤ - deg U`. -/
theorem minimalArakelovSlope_sum_codim_mul_hn_slope_le {deg : Submodule K E → ℝ}
    [IsArakelovDegree deg] (F : HarderNarasimhanFiltration deg) (U : Submodule K E) :
    ∑ i : Fin F.length,
      (((Module.finrank K (F.step i.succ) : ℝ) - (Module.finrank K (F.step i.castSucc) : ℝ)) -
        ((Module.finrank K (U ⊓ F.step i.succ : Submodule K E) : ℝ) -
          (Module.finrank K (U ⊓ F.step i.castSucc : Submodule K E) : ℝ))) * F.slope i ≤
      deg ⊤ - deg U := by
  have hsub : ∑ i : Fin F.length, hnPolygonCodimStep F U i * F.slope i =
      (∑ i : Fin F.length, ((Module.finrank K (F.step i.succ) : ℝ) -
        (Module.finrank K (F.step i.castSucc) : ℝ)) * F.slope i) -
      (∑ i : Fin F.length, ((Module.finrank K (U ⊓ F.step i.succ : Submodule K E) : ℝ) -
        (Module.finrank K (U ⊓ F.step i.castSucc : Submodule K E) : ℝ)) * F.slope i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    dsimp only [hnPolygonCodimStep]
    ring
  dsimp only [hnPolygonCodimStep] at hsub
  linarith [F.le_sum_finrank_inf_mul_slope U, minimalArakelovSlope_deg_top_eq_sum F]

private lemma minimalArakelovSlope_last_step_dom_top [Nontrivial E] {deg : Submodule K E → ℝ}
    [IsArakelovDegree deg] (F : HarderNarasimhanFiltration deg) (U : Submodule K E) (hU : U < ⊤) :
    let iLast : Fin F.length := ⟨F.length - 1, Nat.sub_lt F.length_pos Nat.zero_lt_one⟩
    F.slope iLast ≤ quotientArakelovSlope deg U ⊤ ∧
      (quotientArakelovSlope deg U ⊤ = F.slope iLast → F.step iLast.castSucc ≤ U) := by
  dsimp only
  set iLast : Fin F.length := ⟨F.length - 1, Nat.sub_lt F.length_pos Nat.zero_lt_one⟩
  have hanti := hnPolygon_strictAnti_slope F
  have hc_sum : ∑ i : Fin F.length, hnPolygonCodimStep F U i =
      (Module.finrank K (⊤ : Submodule K E) : ℝ) - (Module.finrank K U : ℝ) := by
    have h := hnPolygon_codim_prefix_sum F U le_rfl
    have hl : (⟨F.length, Nat.lt_succ_of_le le_rfl⟩ : Fin (F.length + 1)) = Fin.last F.length := rfl
    rwa [hl, F.step_last, inf_top_eq] at h
  have hterm_ge (i : Fin F.length) :
      hnPolygonCodimStep F U i * F.slope iLast ≤ hnPolygonCodimStep F U i * F.slope i := by
    rcases eq_or_lt_of_le (show i ≤ iLast from
      Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)) with rfl | hlt
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (hanti hlt).le (minimalArakelovSlope_codim_step_nonneg F U i)
  have hlb_sum : ((Module.finrank K (⊤ : Submodule K E) : ℝ) - (Module.finrank K U : ℝ)) *
      F.slope iLast = ∑ i : Fin F.length, hnPolygonCodimStep F U i * F.slope iLast := by
    rw [← Finset.sum_mul, hc_sum]
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm_ge i
  have hpoly : ∑ i : Fin F.length, hnPolygonCodimStep F U i * F.slope i ≤ deg ⊤ - deg U :=
    minimalArakelovSlope_sum_codim_mul_hn_slope_le F U
  have hmul_le : ((Module.finrank K (⊤ : Submodule K E) : ℝ) - (Module.finrank K U : ℝ)) *
      F.slope iLast ≤ ((Module.finrank K (⊤ : Submodule K E) : ℝ) - (Module.finrank K U : ℝ)) *
        quotientArakelovSlope deg U ⊤ := by
    rw [minimalArakelovSlope_finrank_sub_mul_quotient_eq deg hU, hlb_sum]
    exact hsum_le.trans hpoly
  refine ⟨le_of_mul_le_mul_left hmul_le (minimalArakelovSlope_finrank_sub_pos_of_lt hU),
    fun hEq ↦ ?_⟩
  have hrhs_eq : ((Module.finrank K (⊤ : Submodule K E) : ℝ) - (Module.finrank K U : ℝ)) *
      F.slope iLast = deg ⊤ - deg U := hEq ▸ minimalArakelovSlope_finrank_sub_mul_quotient_eq deg hU
  have hall_eq := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hterm_ge i).mp
    (le_antisymm hsum_le (by linarith))
  have hpref0 : ∑ j : Fin (F.length - 1),
      hnPolygonCodimStep F U ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩ = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    set idx : Fin F.length := ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩
    have heq_idx := hall_eq idx (Finset.mem_univ idx)
    exact (mul_eq_zero.mp (by linarith : hnPolygonCodimStep F U idx *
      (F.slope idx - F.slope iLast) = 0)).resolve_right
      (sub_ne_zero.mpr (hanti (Fin.lt_def.mpr j.isLt)).ne')
  have hpref_tel := hnPolygon_codim_prefix_sum F U (Nat.sub_le F.length 1)
  have hcast_eq : (⟨F.length - 1, Nat.lt_succ_of_le (Nat.sub_le F.length 1)⟩ : Fin (F.length + 1)) =
      iLast.castSucc := rfl
  rw [hpref0, hcast_eq] at hpref_tel
  have hrk_eq : Module.finrank K (U ⊓ F.step iLast.castSucc : Submodule K E) =
      Module.finrank K (F.step iLast.castSucc) :=
    Nat.cast_inj.mp (by linarith :
      (Module.finrank K (U ⊓ F.step iLast.castSucc : Submodule K E) : ℝ) = _)
  exact (eq_of_le_of_not_lt inf_le_right fun hlt ↦
    (Submodule.finrank_lt_finrank_of_lt hlt).ne hrk_eq) ▸ (inf_le_left : U ⊓ _ ≤ U)

/-- When `E` is nontrivial, `minimalArakelovSlope deg ⊤` equals the last successive quotient slope
of any Harder–Narasimhan filtration `F` of `E`. -/
theorem minimalArakelovSlope_eq_hn_last_slope_top [Nontrivial E] {deg : Submodule K E → ℝ}
    [IsArakelovDegree deg] (F : HarderNarasimhanFiltration deg) : minimalArakelovSlope deg ⊤ =
      F.slope ⟨F.length - 1, Nat.sub_lt F.length_pos Nat.zero_lt_one⟩ := by
  set iLast : Fin F.length := ⟨F.length - 1, Nat.sub_lt F.length_pos Nat.zero_lt_one⟩
  have hsucc : iLast.succ = Fin.last F.length := by
    ext
    simp only [Fin.val_succ, Fin.val_last, iLast]
    have hp := F.length_pos
    omega
  have hstep_top : F.step iLast.succ = ⊤ := hsucc ▸ F.step_last
  have hlt_top : F.step iLast.castSucc < ⊤ := hstep_top ▸ F.strictMono iLast.castSucc_lt_succ
  have hq_eq : quotientArakelovSlope deg (F.step iLast.castSucc) ⊤ = F.slope iLast := by
    rw [HarderNarasimhanFiltration.slope_def, hstep_top]
  have hbdd : BddBelow
      ((fun U ↦ quotientArakelovSlope deg U ⊤) '' {U : Submodule K E | U < ⊤}) := by
    refine ⟨F.slope iLast, ?_⟩
    rintro _ ⟨U, hU, rfl⟩
    exact (minimalArakelovSlope_last_step_dom_top F U hU).1
  rw [minimalArakelovSlope_def]
  refine le_antisymm (csInf_le hbdd ⟨F.step iLast.castSucc, hlt_top, hq_eq⟩) ?_
  refine le_csInf ⟨F.slope iLast, F.step iLast.castSucc, hlt_top, hq_eq⟩ ?_
  rintro _ ⟨U, hU, rfl⟩
  exact (minimalArakelovSlope_last_step_dom_top F U hU).1

/-- For any Arakelov degree functional `deg` and nonzero `W`, the set of proper quotient slopes of
`W` is bounded below. -/
theorem minimalArakelovSlope_bddBelow {deg : Submodule K E → ℝ} [IsArakelovDegree deg]
    {W : Submodule K E} (hW : W ≠ ⊥) :
    BddBelow ((fun U ↦ quotientArakelovSlope deg U W) '' {U : Submodule K E | U < W}) := by
  obtain ⟨x, hxW, hx0⟩ := (Submodule.ne_bot_iff W).mp hW
  have : Nontrivial W := ⟨⟨⟨x, hxW⟩, 0, Subtype.coe_ne_coe.mp hx0⟩⟩
  have : IsArakelovDegree (hnPolygonRestrictionDegree deg W) :=
    hnPolygonRestrictionDegree_isArakelovDegree W
  let FW := harderNarasimhanFiltration (hnPolygonRestrictionDegree deg W)
  rw [← hnPolygonRestrictionDegree_image_quotient_eq deg W]
  refine ⟨FW.slope ⟨FW.length - 1, Nat.sub_lt FW.length_pos Nat.zero_lt_one⟩, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  exact (minimalArakelovSlope_last_step_dom_top FW S hS).1

/-- **Universal lower bound**: `minimalArakelovSlope deg W ≤ quotientArakelovSlope deg U W` for
`U < W`. -/
theorem minimalArakelovSlope_le_quotientArakelovSlope {deg : Submodule K E → ℝ}
    [IsArakelovDegree deg] {U W : Submodule K E} (hUW : U < W) :
    minimalArakelovSlope deg W ≤ quotientArakelovSlope deg U W := by
  rw [minimalArakelovSlope_def]
  exact csInf_le (minimalArakelovSlope_bddBelow (bot_le.trans_lt hUW).ne') ⟨U, hUW, rfl⟩

/-- **Existence and uniqueness of the minimal destabilizing quotient kernel** of `W ≠ ⊥`. -/
theorem minimalArakelovSlope_existsUnique_kernel (deg : Submodule K E → ℝ) [IsArakelovDegree deg]
    {W : Submodule K E} (hW : W ≠ ⊥) :
    ∃! U_min : Submodule K E, U_min < W ∧
      quotientArakelovSlope deg U_min W = minimalArakelovSlope deg W ∧
      ∀ U : Submodule K E, U < W →
        quotientArakelovSlope deg U W = minimalArakelovSlope deg W → U_min ≤ U := by
  obtain ⟨x, hxW, hx0⟩ := (Submodule.ne_bot_iff W).mp hW
  have : Nontrivial W := ⟨⟨⟨x, hxW⟩, 0, Subtype.coe_ne_coe.mp hx0⟩⟩
  have : IsArakelovDegree (hnPolygonRestrictionDegree deg W) :=
    hnPolygonRestrictionDegree_isArakelovDegree W
  let FW := harderNarasimhanFiltration (hnPolygonRestrictionDegree deg W)
  let iLast : Fin FW.length := ⟨FW.length - 1, Nat.sub_lt FW.length_pos Nat.zero_lt_one⟩
  have hsucc : iLast.succ = Fin.last FW.length := by
    ext
    simp only [Fin.val_succ, Fin.val_last, iLast]
    have hp := FW.length_pos
    omega
  have hstep_top : FW.step iLast.succ = ⊤ := hsucc ▸ FW.step_last
  set U₀ : Submodule K E := (FW.step iLast.castSucc).map W.subtype
  have hU₀_lt : U₀ < W :=
    hnPolygonRestrictionDegree_map_lt_of_lt_top (hstep_top ▸ FW.strictMono iLast.castSucc_lt_succ)
  have hmin_eq : FW.slope iLast = minimalArakelovSlope deg W := by
    rw [← hnPolygonRestrictionDegree_minimalArakelovSlope_top deg W,
      minimalArakelovSlope_eq_hn_last_slope_top FW]
  have hU₀_slope : quotientArakelovSlope deg U₀ W = minimalArakelovSlope deg W := by
    rw [← hmin_eq, HarderNarasimhanFiltration.slope_def, hstep_top,
      hnPolygonRestrictionDegree_quotientArakelovSlope, Submodule.map_top, Submodule.range_subtype]
  have hU₀_min : ∀ U : Submodule K E, U < W →
      quotientArakelovSlope deg U W = minimalArakelovSlope deg W → U₀ ≤ U := by
    intro U hUW hU_eq
    obtain ⟨hmap, hlt, _⟩ := hnPolygonRestrictionDegree_comap_spec hUW.le
    have hSle := (minimalArakelovSlope_last_step_dom_top FW (U.comap W.subtype) (hlt hUW)).2
      (by rw [hnPolygonRestrictionDegree_quotientArakelovSlope, hmap, Submodule.map_top,
            Submodule.range_subtype, hU_eq, hmin_eq])
    exact hmap ▸ Submodule.map_mono hSle
  exact ⟨U₀, ⟨hU₀_lt, hU₀_slope, hU₀_min⟩, fun U' ⟨hU'_lt, hU'_slope, hU'_min⟩ ↦
    le_antisymm (hU'_min U₀ hU₀_lt hU₀_slope) (hU₀_min U' hU'_lt hU'_slope)⟩

/-- **Attainment of `minimalArakelovSlope`** for `W ≠ ⊥`. -/
theorem minimalArakelovSlope_exists_eq_quotientArakelovSlope {deg : Submodule K E → ℝ}
    [IsArakelovDegree deg] {W : Submodule K E} (hW : W ≠ ⊥) :
    ∃ U : Submodule K E, U < W ∧ quotientArakelovSlope deg U W = minimalArakelovSlope deg W :=
  let ⟨U₀, ⟨hU₀_lt, hU₀_eq, _⟩, _⟩ := minimalArakelovSlope_existsUnique_kernel deg hW
  ⟨U₀, hU₀_lt, hU₀_eq⟩

/-- The *minimal destabilizing quotient kernel* of `W ≠ ⊥` (the penultimate HN filtration step). -/
noncomputable def minimalArakelovSlopeKernel (deg : Submodule K E → ℝ) [IsArakelovDegree deg]
    {W : Submodule K E} (hW : W ≠ ⊥) : Submodule K E :=
  (minimalArakelovSlope_existsUnique_kernel deg hW).choose

/-- `minimalArakelovSlopeKernel deg hW` is strictly contained in `W`. -/
theorem minimalArakelovSlopeKernel_lt (deg : Submodule K E → ℝ) [IsArakelovDegree deg]
    {W : Submodule K E} (hW : W ≠ ⊥) : minimalArakelovSlopeKernel deg hW < W :=
  (minimalArakelovSlope_existsUnique_kernel deg hW).choose_spec.1.1

/-- The quotient slope over `minimalArakelovSlopeKernel deg hW` equals `minimalArakelovSlope`. -/
@[simp, grind =] theorem minimalArakelovSlopeKernel_quotientArakelovSlope
    (deg : Submodule K E → ℝ) [IsArakelovDegree deg] {W : Submodule K E} (hW : W ≠ ⊥) :
    quotientArakelovSlope deg (minimalArakelovSlopeKernel deg hW) W =
      minimalArakelovSlope deg W :=
  (minimalArakelovSlope_existsUnique_kernel deg hW).choose_spec.1.2.1

/-- `minimalArakelovSlopeKernel deg hW` lies in every `U < W` attaining the minimal slope. -/
theorem minimalArakelovSlopeKernel_le_of_eq {deg : Submodule K E → ℝ} [IsArakelovDegree deg]
    {W U : Submodule K E} (hW : W ≠ ⊥) (hUW : U < W)
    (hEq : quotientArakelovSlope deg U W = minimalArakelovSlope deg W) :
    minimalArakelovSlopeKernel deg hW ≤ U :=
  (minimalArakelovSlope_existsUnique_kernel deg hW).choose_spec.1.2.2 U hUW hEq

/-- Uniqueness characterization of `Submodule.minimalArakelovSlopeKernel`. -/
theorem minimalArakelovSlopeKernel_eq {deg : Submodule K E → ℝ} [IsArakelovDegree deg]
    {W U' : Submodule K E} (hW : W ≠ ⊥) (hU'_lt : U' < W)
    (hU'_slope : quotientArakelovSlope deg U' W = minimalArakelovSlope deg W)
    (hU'_min : ∀ U : Submodule K E, U < W →
      quotientArakelovSlope deg U W = minimalArakelovSlope deg W → U' ≤ U) :
    minimalArakelovSlopeKernel deg hW = U' :=
  ((minimalArakelovSlope_existsUnique_kernel deg hW).choose_spec.2 U'
    ⟨hU'_lt, hU'_slope, hU'_min⟩).symm

/-- The quotient `W / minimalArakelovSlopeKernel deg hW` is slope-semistable. -/
theorem minimalArakelovSlopeKernel_isSlopeSemistable_quotient (deg : Submodule K E → ℝ)
    [IsArakelovDegree deg] {W : Submodule K E} (hW : W ≠ ⊥) :
    IsSlopeSemistable (quotientArakelovDegree deg (minimalArakelovSlopeKernel deg hW))
      (W.map (minimalArakelovSlopeKernel deg hW).mkQ) := by
  set U₀ := minimalArakelovSlopeKernel deg hW
  have hU₀_lt : U₀ < W := minimalArakelovSlopeKernel_lt deg hW
  have hW_ne_bot : W.map U₀.mkQ ≠ ⊥ := fun hb ↦ hU₀_lt.not_ge
    (by rwa [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
          at hb)
  rw [isSlopeSemistable_iff]
  refine ⟨hW_ne_bot, fun Q hQ hQW ↦ ?_⟩
  let F : Submodule K E := Q.comap U₀.mkQ
  have hQ_eq : F.map U₀.mkQ = Q := Submodule.map_comap_eq_self (by simp [Submodule.range_mkQ])
  have hU₀F : U₀ < F := lt_of_le_of_ne (Submodule.le_comap_mkQ U₀ Q) fun hEq ↦ hQ
    (by rw [← hQ_eq, ← hEq, Submodule.mkQ_map_self])
  have hFW : F ≤ W := by
    have hc := Submodule.comap_mono (f := U₀.mkQ) hQW
    rwa [Submodule.comap_map_mkQ, sup_eq_right.mpr hU₀_lt.le] at hc
  rw [← hQ_eq, arakelovSlope_quotientArakelovDegree_map deg hU₀F,
    arakelovSlope_quotientArakelovDegree_map deg hU₀_lt]
  rcases eq_or_lt_of_le hFW with hEqFW | hltFW
  · rw [hEqFW]
  · have hsee : ((Module.finrank K F : ℝ) - (Module.finrank K U₀ : ℝ)) *
        (quotientArakelovSlope deg U₀ W - quotientArakelovSlope deg U₀ F) =
      ((Module.finrank K W : ℝ) - (Module.finrank K F : ℝ)) *
        (quotientArakelovSlope deg F W - quotientArakelovSlope deg U₀ W) := by
      linarith [minimalArakelovSlope_finrank_sub_mul_quotient_eq deg hU₀_lt,
        minimalArakelovSlope_finrank_sub_mul_quotient_eq deg hU₀F,
        minimalArakelovSlope_finrank_sub_mul_quotient_eq deg hltFW]
    have hFW_ge : quotientArakelovSlope deg U₀ W ≤ quotientArakelovSlope deg F W :=
      (minimalArakelovSlopeKernel_quotientArakelovSlope deg hW).trans_le
        (minimalArakelovSlope_le_quotientArakelovSlope hltFW)
    have hrhs := mul_nonneg (minimalArakelovSlope_finrank_sub_pos_of_lt hltFW).le
      (sub_nonneg.mpr hFW_ge)
    rw [← hsee] at hrhs
    linarith [nonneg_of_mul_nonneg_right hrhs (minimalArakelovSlope_finrank_sub_pos_of_lt hU₀F)]

/-- **Lower slope sandwich**: for `W ≠ ⊥`, `minimalArakelovSlope deg W ≤ arakelovSlope deg W`. -/
theorem minimalArakelovSlope_le_arakelovSlope {deg : Submodule K E → ℝ} [IsArakelovDegree deg]
    {W : Submodule K E} (hW : W ≠ ⊥) : minimalArakelovSlope deg W ≤ arakelovSlope deg W := by
  rw [← quotientArakelovSlope_bot_left W]
  exact minimalArakelovSlope_le_quotientArakelovSlope (bot_lt_iff_ne_bot.mpr hW)

/-- **Extremal slope comparison**: `minimalArakelovSlope deg W ≤ maximalArakelovSlope deg W`. -/
theorem minimalArakelovSlope_le_maximalArakelovSlope (deg : Submodule K E → ℝ)
    [IsArakelovDegree deg] (W : Submodule K E) :
    minimalArakelovSlope deg W ≤ maximalArakelovSlope deg W := by
  rcases eq_or_ne W ⊥ with rfl | hW
  · rw [minimalArakelovSlope_bot, arakelovSlopeGap_maximalArakelovSlope_bot]
  · exact (minimalArakelovSlope_le_arakelovSlope hW).trans
      (arakelovSlope_le_maximalArakelovSlope hW le_rfl)

private lemma minimalArakelovSlope_finrank_map_mkQ_cast {E₀ W : Submodule K E} (hEW : E₀ ≤ W) :
    (Module.finrank K (W.map E₀.mkQ) : ℝ) =
      (Module.finrank K W : ℝ) - (Module.finrank K E₀ : ℝ) := by
  let f : W →ₗ[K] E ⧸ E₀ := E₀.mkQ.comp W.subtype
  have hker : (LinearMap.ker f).map W.subtype = E₀ := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨y, hyE, hyx⟩ ↦ hyx ▸ hyE, fun hxE ↦ ⟨⟨x, hEW hxE⟩, hxE, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq W (LinearMap.ker f), hker] at hrn
  exact eq_sub_of_add_eq (by exact_mod_cast hrn)

/-- **Quotient monotonicity**: for `E₀ < W`, passing to `W / E₀` cannot decrease
`minimalArakelovSlope`. -/
theorem minimalArakelovSlope_le_quotient {deg : Submodule K E → ℝ} [IsArakelovDegree deg]
    {E₀ W : Submodule K E} (hEW : E₀ < W) :
    minimalArakelovSlope deg W ≤
      minimalArakelovSlope (quotientArakelovDegree deg E₀) (W.map E₀.mkQ) := by
  have hQ_ne : W.map E₀.mkQ ≠ ⊥ := fun hb ↦ hEW.not_ge
    (by rwa [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
          at hb)
  obtain ⟨Q, hQW, hQ_eq⟩ := minimalArakelovSlope_exists_eq_quotientArakelovSlope
    (deg := quotientArakelovDegree deg E₀) hQ_ne
  let U : Submodule K E := Q.comap E₀.mkQ
  have hmap : U.map E₀.mkQ = Q := Submodule.map_comap_eq_self (by simp [Submodule.range_mkQ])
  have hE₀U : E₀ ≤ U := Submodule.le_comap_mkQ E₀ Q
  have hUW : U < W := by
    have hc := Submodule.comap_mono (f := E₀.mkQ) hQW.le
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hEW.le] at hc
    exact lt_of_le_of_ne hc fun hEq ↦ hQW.ne (hmap ▸ hEq ▸ rfl)
  rw [← hQ_eq, ← hmap, quotientArakelovSlope_def, quotientArakelovDegree_map_mkQ deg hE₀U,
    quotientArakelovDegree_map_mkQ deg hEW.le, minimalArakelovSlope_finrank_map_mkQ_cast hE₀U,
    minimalArakelovSlope_finrank_map_mkQ_cast hEW.le]
  have hq : (deg W - deg E₀ - (deg U - deg E₀)) /
      ((Module.finrank K W : ℝ) - (Module.finrank K E₀ : ℝ) -
        ((Module.finrank K U : ℝ) - (Module.finrank K E₀ : ℝ))) =
      quotientArakelovSlope deg U W := by
    rw [quotientArakelovSlope_def]
    congr 1
    · ring
    · ring
  rw [hq]
  exact minimalArakelovSlope_le_quotientArakelovSlope hUW

/-! ### Instability Slope Gap and Semistability Characterizations -/

/-- **Nonnegativity of `arakelovSlopeGap`**: `0 ≤ arakelovSlopeGap deg W` for every `W`. -/
theorem arakelovSlopeGap_nonneg (deg : Submodule K E → ℝ) [IsArakelovDegree deg]
    (W : Submodule K E) : 0 ≤ arakelovSlopeGap deg W :=
  arakelovSlopeGap_def deg W ▸ sub_nonneg.mpr (minimalArakelovSlope_le_maximalArakelovSlope deg W)

/-- **Minimal-slope criterion for slope-semistability**: for `W ≠ ⊥`,
`minimalArakelovSlope deg W = arakelovSlope deg W ↔ IsSlopeSemistable deg W`. -/
theorem minimalArakelovSlope_eq_arakelovSlope_iff_isSlopeSemistable {deg : Submodule K E → ℝ}
    [IsArakelovDegree deg] {W : Submodule K E} (hW : W ≠ ⊥) :
    minimalArakelovSlope deg W = arakelovSlope deg W ↔ IsSlopeSemistable deg W := by
  rw [isSlopeSemistable_iff_le_quotientArakelovSlope]
  refine ⟨fun hEq ↦ ⟨hW, fun U _ hUW ↦ hEq ▸ minimalArakelovSlope_le_quotientArakelovSlope hUW⟩,
    fun ⟨_, hss⟩ ↦ le_antisymm (minimalArakelovSlope_le_arakelovSlope hW) ?_⟩
  obtain ⟨U, hUW, hU_eq⟩ := minimalArakelovSlope_exists_eq_quotientArakelovSlope (deg := deg) hW
  rw [← hU_eq]
  rcases eq_or_ne U ⊥ with rfl | hU
  · rw [quotientArakelovSlope_bot_left]
  · exact hss U hU hUW

/-- **Instability gap characterization of slope-semistability**: for `W ≠ ⊥`,
`arakelovSlopeGap deg W = 0 ↔ IsSlopeSemistable deg W`. -/
theorem arakelovSlopeGap_eq_zero_iff_isSlopeSemistable {deg : Submodule K E → ℝ}
    [IsArakelovDegree deg] {W : Submodule K E} (hW : W ≠ ⊥) :
    arakelovSlopeGap deg W = 0 ↔ IsSlopeSemistable deg W := by
  rw [arakelovSlopeGap_def, sub_eq_zero]
  refine ⟨fun hEq ↦ (isSlopeSemistable_iff_maximalArakelovSlope_eq hW).mpr ?_, fun hss ↦ ?_⟩
  · linarith [minimalArakelovSlope_le_arakelovSlope (deg := deg) hW,
      arakelovSlope_le_maximalArakelovSlope (d := deg) hW le_rfl]
  · rw [(isSlopeSemistable_iff_maximalArakelovSlope_eq hW).mp hss,
      (minimalArakelovSlope_eq_arakelovSlope_iff_isSlopeSemistable hW).mpr hss]

/-- **Strict positivity of `arakelovSlopeGap` under slope-instability**: for `W ≠ ⊥`,
`0 < arakelovSlopeGap deg W ↔ ¬ IsSlopeSemistable deg W`. -/
theorem arakelovSlopeGap_pos_iff_not_isSlopeSemistable {deg : Submodule K E → ℝ}
    [IsArakelovDegree deg] {W : Submodule K E} (hW : W ≠ ⊥) :
    0 < arakelovSlopeGap deg W ↔ ¬ IsSlopeSemistable deg W := by
  rw [← arakelovSlopeGap_eq_zero_iff_isSlopeSemistable hW]
  have hnn := arakelovSlopeGap_nonneg deg W
  exact ⟨fun hp h0 ↦ hp.ne' h0, fun hne ↦ lt_of_le_of_ne hnn (Ne.symm hne)⟩

/-- On nontrivial `E`, `arakelovSlopeGap deg ⊤` equals `F.slope 0 - F.slope (F.length - 1)`. -/
theorem arakelovSlopeGap_eq_hn_slope_sub_top [Nontrivial E] {deg : Submodule K E → ℝ}
    [IsArakelovDegree deg] (F : HarderNarasimhanFiltration deg) : arakelovSlopeGap deg ⊤ =
      F.slope ⟨0, F.length_pos⟩ -
        F.slope ⟨F.length - 1, Nat.sub_lt F.length_pos Nat.zero_lt_one⟩ := by
  rw [arakelovSlopeGap_def, F.slope_zero_eq_maximalArakelovSlope,
    minimalArakelovSlope_eq_hn_last_slope_top F]

/-- **Subobject-quotient spread bound**: for `⊥ < U < W`,
`arakelovSlope deg U - quotientArakelovSlope deg U W ≤ arakelovSlopeGap deg W`. -/
theorem arakelovSlopeGap_ge_sub_quotientArakelovSlope {deg : Submodule K E → ℝ}
    [IsArakelovDegree deg] {U W : Submodule K E} (hU : U ≠ ⊥) (hUW : U < W) :
    arakelovSlope deg U - quotientArakelovSlope deg U W ≤ arakelovSlopeGap deg W :=
  arakelovSlopeGap_def deg W ▸ sub_le_sub (arakelovSlope_le_maximalArakelovSlope hU hUW.le)
    (minimalArakelovSlope_le_quotientArakelovSlope hUW)

/-! ### Harder–Narasimhan Polygon Concavity and Schur–Harder–Narasimhan Majorization -/

/-- The *Harder–Narasimhan polygon* `P_{deg, W} : ℝ → ℝ` of `W : Submodule K E`. -/
noncomputable def hnPolygon (deg : Submodule K E → ℝ) [IsArakelovDegree deg]
    (W : Submodule K E) (x : ℝ) : ℝ :=
  @hnPolygonOfFiltration K W _ _ _ (hnPolygonRestrictionDegree deg W)
    (@harderNarasimhanFiltration K W _ _ _ _ (hnPolygonRestrictionDegree deg W)
      (hnPolygonRestrictionDegree_isArakelovDegree W)) x

/-- Definitional unfolding of `Submodule.hnPolygon`. -/
theorem hnPolygon_def (deg : Submodule K E → ℝ) [IsArakelovDegree deg]
    (W : Submodule K E) (x : ℝ) : hnPolygon deg W x =
      @hnPolygonOfFiltration K W _ _ _ (hnPolygonRestrictionDegree deg W)
        (@harderNarasimhanFiltration K W _ _ _ _ (hnPolygonRestrictionDegree deg W)
          (hnPolygonRestrictionDegree_isArakelovDegree W)) x := rfl

/-- At `x = 0`, `hnPolygon deg W 0 = 0`. -/
@[simp, grind =] theorem hnPolygon_zero (deg : Submodule K E → ℝ) [IsArakelovDegree deg]
    (W : Submodule K E) : hnPolygon deg W 0 = 0 := by
  rw [hnPolygon_def, hnPolygonOfFiltration_zero]

/-- On `⊥`, `hnPolygon deg ⊥ x = 0` for every `x : ℝ`. -/
@[simp, grind =] theorem hnPolygon_bot (deg : Submodule K E → ℝ) [IsArakelovDegree deg] (x : ℝ) :
    hnPolygon deg ⊥ x = 0 := by
  rw [hnPolygon_def]
  have : IsArakelovDegree (hnPolygonRestrictionDegree deg (⊥ : Submodule K E)) :=
    hnPolygonRestrictionDegree_isArakelovDegree ⊥
  set F0 := harderNarasimhanFiltration (hnPolygonRestrictionDegree deg (⊥ : Submodule K E))
  have hlen0 : F0.length = 0 := by
    by_contra hne
    have hlt := F0.strictMono (show (0 : Fin (F0.length + 1)) < Fin.last F0.length from
      Nat.pos_of_ne_zero hne)
    rw [F0.step_zero, F0.step_last, Subsingleton.elim (⊤ : Submodule K (⊥ : Submodule K E)) ⊥]
      at hlt
    exact lt_irrefl _ hlt
  rw [hnPolygonOfFiltration_def]
  exact Finset.sum_eq_zero fun i _ ↦ (Nat.not_lt_zero i.1 (hlen0 ▸ i.isLt)).elim

/-- **Vertex interpolation**: `hnPolygonOfFiltration F (finrank (F.step j)) = deg (F.step j)`. -/
theorem hnPolygonOfFiltration_step {deg : Submodule K E → ℝ} [IsArakelovDegree deg]
    (F : HarderNarasimhanFiltration deg) (j : Fin (F.length + 1)) :
    hnPolygonOfFiltration F (Module.finrank K (F.step j) : ℝ) = deg (F.step j) := by
  rw [hnPolygonOfFiltration_def, max_eq_left (Nat.cast_nonneg _)]
  have hterm (i : Fin F.length) :
      (min (Module.finrank K (F.step j) : ℝ) (Module.finrank K (F.step i.succ) : ℝ) -
        min (Module.finrank K (F.step j) : ℝ) (Module.finrank K (F.step i.castSucc) : ℝ)) *
        F.slope i = deg (F.step (min j i.succ)) - deg (F.step (min j i.castSucc)) := by
    by_cases hij : i.succ ≤ j
    · have hcast : i.castSucc ≤ j := i.castSucc_lt_succ.le.trans hij
      rw [min_eq_right (Nat.cast_le.mpr (Submodule.finrank_mono (F.strictMono.monotone hij))),
        min_eq_right (Nat.cast_le.mpr (Submodule.finrank_mono (F.strictMono.monotone hcast))),
        min_eq_right hij, min_eq_right hcast, HarderNarasimhanFiltration.slope_def]
      exact minimalArakelovSlope_finrank_sub_mul_quotient_eq deg (F.strictMono i.castSucc_lt_succ)
    · have hj_le : j ≤ i.castSucc :=
        Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp (lt_of_not_ge hij)))
      have hj_succ : j ≤ i.succ := hj_le.trans i.castSucc_lt_succ.le
      rw [min_eq_left (Nat.cast_le.mpr (Submodule.finrank_mono (F.strictMono.monotone hj_succ))),
        min_eq_left (Nat.cast_le.mpr (Submodule.finrank_mono (F.strictMono.monotone hj_le))),
        sub_self, zero_mul, min_eq_left hj_succ, min_eq_left hj_le, sub_self]
  simp_rw [hterm]
  rw [hnPolygon_telescoping_sum F.length (fun a ↦ deg (F.step (min j a))),
    min_eq_left (Fin.le_last j), min_eq_right (Fin.zero_le j), F.step_zero,
    IsArakelovDegree.map_bot (d := deg), sub_zero]

/-- At `x = finrank K W`, `hnPolygon deg W (finrank K W) = deg W`. -/
@[simp, grind =] theorem hnPolygon_finrank (deg : Submodule K E → ℝ) [IsArakelovDegree deg]
    (W : Submodule K E) : hnPolygon deg W (Module.finrank K W : ℝ) = deg W := by
  have : IsArakelovDegree (hnPolygonRestrictionDegree deg W) :=
    hnPolygonRestrictionDegree_isArakelovDegree W
  let FW := harderNarasimhanFiltration (hnPolygonRestrictionDegree deg W)
  have hrk : (Module.finrank K W : ℝ) = (Module.finrank K (FW.step (Fin.last FW.length)) : ℝ) := by
    rw [FW.step_last, finrank_top]
  rw [hnPolygon_def, hrk, hnPolygonOfFiltration_step FW (Fin.last FW.length), FW.step_last,
    hnPolygonRestrictionDegree_top]

omit [FiniteDimensional K E] in
private lemma hnPolygonOfFiltration_concaveOn {deg : Submodule K E → ℝ}
    (F : HarderNarasimhanFiltration deg) {x y θ : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ (Module.finrank K E : ℝ)) (hy0 : 0 ≤ y) (hy1 : y ≤ (Module.finrank K E : ℝ))
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : (1 - θ) * hnPolygonOfFiltration F x +
      θ * hnPolygonOfFiltration F y ≤ hnPolygonOfFiltration F ((1 - θ) * x + θ * y) := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  set z : ℝ := (1 - θ) * x + θ * y
  have hz0 : 0 ≤ z := add_nonneg (mul_nonneg h1θ hx0) (mul_nonneg hθ0 hy0)
  have hz1 : z ≤ (Module.finrank K E : ℝ) := by
    calc z ≤ (1 - θ) * (Module.finrank K E : ℝ) + θ * (Module.finrank K E : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hx1 h1θ) (mul_le_mul_of_nonneg_left hy1 hθ0)
      _ = (Module.finrank K E : ℝ) := by ring
  rcases F with ⟨_ | k, step, hstep0, hsteplast, hmono, hss, hanti⟩
  · simp [hnPolygonOfFiltration_def]
  · let F' : HarderNarasimhanFiltration deg := ⟨k + 1, step, hstep0, hsteplast, hmono, hss, hanti⟩
    have hanti' := hnPolygon_strictAnti_slope F'
    have eval_abel (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ (Module.finrank K E : ℝ)) :
        hnPolygonOfFiltration F' t = t * F'.slope (Fin.last k) + ∑ j : Fin k,
          (F'.slope j.castSucc - F'.slope j.succ) *
            min t (Module.finrank K (step j.succ.castSucc) : ℝ) := by
      have hu0 : min t (Module.finrank K (step 0) : ℝ) = 0 := by
        rw [hstep0, finrank_bot, Nat.cast_zero]
        exact min_eq_right ht0
      rw [hnPolygonOfFiltration_def, max_eq_left ht0, hnPolygon_abel_sum k
        (fun a ↦ min t (Module.finrank K (step a) : ℝ)) hu0 F'.slope,
        hsteplast, finrank_top, min_eq_left ht1]
    change (1 - θ) * hnPolygonOfFiltration F' x + θ * hnPolygonOfFiltration F' y ≤
      hnPolygonOfFiltration F' z
    rw [eval_abel x hx0 hx1, eval_abel y hy0 hy1, eval_abel z hz0 hz1]
    have hsum_le : (1 - θ) * (∑ j : Fin k, (F'.slope j.castSucc - F'.slope j.succ) *
          min x (Module.finrank K (step j.succ.castSucc) : ℝ)) +
        θ * (∑ j : Fin k, (F'.slope j.castSucc - F'.slope j.succ) *
          min y (Module.finrank K (step j.succ.castSucc) : ℝ)) ≤
        ∑ j : Fin k, (F'.slope j.castSucc - F'.slope j.succ) *
          min z (Module.finrank K (step j.succ.castSucc) : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      set R := (Module.finrank K (step j.succ.castSucc) : ℝ)
      have hmin_conc : (1 - θ) * min x R + θ * min y R ≤ min z R := by
        refine le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left x R) h1θ)
          (mul_le_mul_of_nonneg_left (min_le_left y R) hθ0)) ?_
        calc (1 - θ) * min x R + θ * min y R ≤ (1 - θ) * R + θ * R :=
              add_le_add (mul_le_mul_of_nonneg_left (min_le_right x R) h1θ)
                (mul_le_mul_of_nonneg_left (min_le_right y R) hθ0)
          _ = R := by ring
      linarith [mul_le_mul_of_nonneg_left hmin_conc (sub_nonneg.mpr (hanti' j.castSucc_lt_succ).le)]
    have hlin : (1 - θ) * (x * F'.slope (Fin.last k)) + θ * (y * F'.slope (Fin.last k)) =
        z * F'.slope (Fin.last k) := by
      dsimp only [z]
      ring
    linarith

/-- **Concavity of the Harder–Narasimhan polygon** on `[0, finrank K W]`. -/
theorem hnPolygon_concaveOn {deg : Submodule K E → ℝ} [IsArakelovDegree deg] (W : Submodule K E)
    {x y θ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ (Module.finrank K W : ℝ))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (Module.finrank K W : ℝ)) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) * hnPolygon deg W x + θ * hnPolygon deg W y ≤
      hnPolygon deg W ((1 - θ) * x + θ * y) := by
  have : IsArakelovDegree (hnPolygonRestrictionDegree deg W) :=
    hnPolygonRestrictionDegree_isArakelovDegree W
  rw [hnPolygon_def, hnPolygon_def, hnPolygon_def]
  exact hnPolygonOfFiltration_concaveOn
    (harderNarasimhanFiltration (hnPolygonRestrictionDegree deg W)) hx0 hx1 hy0 hy1 hθ0 hθ1

private lemma hnPolygonOfFiltration_ge_deg {deg : Submodule K E → ℝ} [IsArakelovDegree deg]
    (F : HarderNarasimhanFiltration deg) (U : Submodule K E) :
    deg U ≤ hnPolygonOfFiltration F (Module.finrank K U : ℝ) := by
  have hdom := F.le_sum_finrank_inf_mul_slope U
  rcases F with ⟨_ | k, step, hstep0, hsteplast, hmono, hss, hanti⟩
  · have hU_bot : U = ⊥ := eq_bot_iff.mpr (le_top.trans (hsteplast.symm.trans hstep0).le)
    rw [hU_bot, IsArakelovDegree.map_bot (d := deg)]
    simp [hnPolygonOfFiltration_def]
  · let F' : HarderNarasimhanFiltration deg := ⟨k + 1, step, hstep0, hsteplast, hmono, hss, hanti⟩
    have hanti' := hnPolygon_strictAnti_slope F'
    change deg U ≤ hnPolygonOfFiltration F' (Module.finrank K U : ℝ)
    have hrU0 : 0 ≤ (Module.finrank K U : ℝ) := Nat.cast_nonneg _
    have hrU1 : (Module.finrank K U : ℝ) ≤ (Module.finrank K (step (Fin.last (k + 1))) : ℝ) := by
      rw [hsteplast]
      exact Nat.cast_le.mpr (Submodule.finrank_mono (le_top : U ≤ ⊤))
    have hu1_zero : (Module.finrank K (U ⊓ step 0 : Submodule K E) : ℝ) = 0 := by
      rw [hstep0, inf_bot_eq, finrank_bot, Nat.cast_zero]
    have hab1 := hnPolygon_abel_sum k
      (fun a ↦ (Module.finrank K (U ⊓ step a : Submodule K E) : ℝ)) hu1_zero F'.slope
    rw [hsteplast, inf_top_eq] at hab1
    have hu2_zero : min (Module.finrank K U : ℝ) (Module.finrank K (step 0) : ℝ) = 0 := by
      rw [hstep0, finrank_bot, Nat.cast_zero]
      exact min_eq_right hrU0
    have hab2 := hnPolygon_abel_sum k
      (fun a ↦ min (Module.finrank K U : ℝ) (Module.finrank K (step a) : ℝ)) hu2_zero F'.slope
    rw [min_eq_left hrU1] at hab2
    rw [hnPolygonOfFiltration_def, max_eq_left hrU0, hab2]
    have hsum_le : ∑ j : Fin k, (F'.slope j.castSucc - F'.slope j.succ) *
          (Module.finrank K (U ⊓ step j.succ.castSucc : Submodule K E) : ℝ) ≤
        ∑ j : Fin k, (F'.slope j.castSucc - F'.slope j.succ) *
          min (Module.finrank K U : ℝ) (Module.finrank K (step j.succ.castSucc) : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (le_min (Nat.cast_le.mpr (Submodule.finrank_mono (inf_le_left : U ⊓ _ ≤ U)))
          (Nat.cast_le.mpr (Submodule.finrank_mono (inf_le_right : U ⊓ _ ≤ _))))
        (sub_nonneg.mpr (hanti' j.castSucc_lt_succ).le)
    have hdom' : deg U ≤ ∑ i : Fin (k + 1),
        ((Module.finrank K (U ⊓ step i.succ : Submodule K E) : ℝ) -
          (Module.finrank K (U ⊓ step i.castSucc : Submodule K E) : ℝ)) * F'.slope i := hdom
    linarith

/-- **Subspace Harder–Narasimhan polygon dominance**: `deg U ≤ hnPolygon deg W (finrank K U)`. -/
theorem hnPolygon_ge_deg_of_le {deg : Submodule K E → ℝ} [IsArakelovDegree deg]
    {U W : Submodule K E} (hUW : U ≤ W) : deg U ≤ hnPolygon deg W (Module.finrank K U : ℝ) := by
  have : IsArakelovDegree (hnPolygonRestrictionDegree deg W) :=
    hnPolygonRestrictionDegree_isArakelovDegree W
  obtain ⟨hmap, _, _⟩ := hnPolygonRestrictionDegree_comap_spec hUW
  have hrk : (Module.finrank K (U.comap W.subtype) : ℝ) = (Module.finrank K U : ℝ) := by
    rw [← Submodule.finrank_map_subtype_eq W (U.comap W.subtype), hmap]
  have hd : deg U = hnPolygonRestrictionDegree deg W (U.comap W.subtype) := by
    rw [hnPolygonRestrictionDegree_def, hmap]
  rw [hd, ← hrk, hnPolygon_def]
  exact hnPolygonOfFiltration_ge_deg
    (harderNarasimhanFiltration (hnPolygonRestrictionDegree deg W)) (U.comap W.subtype)

private lemma hnPolygonOfFiltration_le_mul_maximal {deg : Submodule K E → ℝ} [IsArakelovDegree deg]
    (F : HarderNarasimhanFiltration deg) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ (Module.finrank K E : ℝ)) :
    hnPolygonOfFiltration F x ≤ x * maximalArakelovSlope deg ⊤ := by
  rcases eq_or_ne (⊤ : Submodule K E) ⊥ with hbot | htop_ne
  · have hx_eq : x = 0 := le_antisymm
      (hx1.trans_eq (by rw [← finrank_top, hbot, finrank_bot, Nat.cast_zero])) hx0
    rw [hx_eq, hnPolygonOfFiltration_zero, zero_mul]
  · obtain ⟨v, -, hv0⟩ := (Submodule.ne_bot_iff (⊤ : Submodule K E)).mp htop_ne
    have : Nontrivial E := ⟨⟨v, 0, hv0⟩⟩
    have hanti := hnPolygon_strictAnti_slope F
    rw [hnPolygonOfFiltration_def, max_eq_left hx0]
    let w : Fin F.length → ℝ := fun i ↦ min x (Module.finrank K (F.step i.succ) : ℝ) -
      min x (Module.finrank K (F.step i.castSucc) : ℝ)
    have hslope_le (i : Fin F.length) : F.slope i ≤ maximalArakelovSlope deg ⊤ := by
      rw [← F.slope_zero_eq_maximalArakelovSlope]
      rcases eq_or_lt_of_le (show (⟨0, F.length_pos⟩ : Fin F.length) ≤ i from
        Fin.le_def.mpr (Nat.zero_le i.1)) with hEq | hlt
      · rw [hEq]
      · exact (hanti hlt).le
    have hsum_le : ∑ i : Fin F.length, w i * F.slope i ≤
        ∑ i : Fin F.length, w i * maximalArakelovSlope deg ⊤ :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hslope_le i) (sub_nonneg.mpr
        (min_le_min_left x (Nat.cast_le.mpr
          (Submodule.finrank_mono (F.strictMono i.castSucc_lt_succ).le))))
    have hw_sum : ∑ i : Fin F.length, w i = x := by
      have h := hnPolygon_telescoping_sum F.length
        (fun a ↦ min x (Module.finrank K (F.step a) : ℝ))
      rwa [F.step_last, finrank_top, min_eq_left hx1, F.step_zero, finrank_bot, Nat.cast_zero,
        min_eq_right hx0, sub_zero] at h
    exact hsum_le.trans_eq ((Finset.sum_mul _ _ _).symm.trans (hw_sum ▸ rfl))

private lemma hnPolygonOfFiltration_le_deg_sub_mul_minimal {deg : Submodule K E → ℝ}
    [IsArakelovDegree deg] (F : HarderNarasimhanFiltration deg) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ (Module.finrank K E : ℝ)) : hnPolygonOfFiltration F x ≤
      deg ⊤ - ((Module.finrank K E : ℝ) - x) * minimalArakelovSlope deg ⊤ := by
  rcases eq_or_ne (⊤ : Submodule K E) ⊥ with hbot | htop_ne
  · have hrk0 : (Module.finrank K E : ℝ) = 0 := by
      rw [← finrank_top, hbot, finrank_bot, Nat.cast_zero]
    rw [le_antisymm (hx1.trans_eq hrk0) hx0, hrk0, hnPolygonOfFiltration_zero, hbot,
      IsArakelovDegree.map_bot (d := deg), minimalArakelovSlope_bot]
    norm_num
  · obtain ⟨v, -, hv0⟩ := (Submodule.ne_bot_iff (⊤ : Submodule K E)).mp htop_ne
    have : Nontrivial E := ⟨⟨v, 0, hv0⟩⟩
    have hanti := hnPolygon_strictAnti_slope F
    set iLast : Fin F.length := ⟨F.length - 1, Nat.sub_lt F.length_pos Nat.zero_lt_one⟩
    rw [minimalArakelovSlope_eq_hn_last_slope_top F, hnPolygonOfFiltration_def, max_eq_left hx0]
    let q : Fin F.length → ℝ := fun i ↦
      ((Module.finrank K (F.step i.succ) : ℝ) - (Module.finrank K (F.step i.castSucc) : ℝ)) -
        (min x (Module.finrank K (F.step i.succ) : ℝ) -
          min x (Module.finrank K (F.step i.castSucc) : ℝ))
    have hq_nn (i : Fin F.length) : 0 ≤ q i := by
      dsimp only [q]
      have hR : (Module.finrank K (F.step i.castSucc) : ℝ) ≤
          (Module.finrank K (F.step i.succ) : ℝ) :=
        Nat.cast_le.mpr (Submodule.finrank_mono (F.strictMono i.castSucc_lt_succ).le)
      rcases le_total x (Module.finrank K (F.step i.castSucc) : ℝ) with hxR₀ | hR₀x
      · rw [min_eq_left hxR₀, min_eq_left (hxR₀.trans hR)]
        linarith
      · rw [min_eq_right hR₀x]
        linarith [min_le_right x (Module.finrank K (F.step i.succ) : ℝ)]
    have hsum_ge : ∑ i : Fin F.length, q i * F.slope iLast ≤ ∑ i : Fin F.length, q i * F.slope i :=
      Finset.sum_le_sum fun i _ ↦ by
        rcases eq_or_lt_of_le (show i ≤ iLast from
          Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)) with rfl | hlt
        · exact le_rfl
        · exact mul_le_mul_of_nonneg_left (hanti hlt).le (hq_nn i)
    have hq_sum : ∑ i : Fin F.length, q i = (Module.finrank K E : ℝ) - x := by
      have h := hnPolygon_telescoping_sum F.length
        (fun a ↦ (Module.finrank K (F.step a) : ℝ) - min x (Module.finrank K (F.step a) : ℝ))
      have hc : ∑ i : Fin F.length, q i = ∑ i : Fin F.length,
          (((Module.finrank K (F.step i.succ) : ℝ) -
              min x (Module.finrank K (F.step i.succ) : ℝ)) -
            ((Module.finrank K (F.step i.castSucc) : ℝ) -
              min x (Module.finrank K (F.step i.castSucc) : ℝ))) := by
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        dsimp only [q]
        ring
      rw [hc, h, F.step_last, finrank_top, min_eq_left hx1, F.step_zero, finrank_bot,
        Nat.cast_zero, min_eq_right hx0, sub_self, sub_zero]
    have hlhs : ∑ i : Fin F.length, q i * F.slope iLast =
        ((Module.finrank K E : ℝ) - x) * F.slope iLast := by
      rw [← Finset.sum_mul, hq_sum]
    have hrhs : ∑ i : Fin F.length, q i * F.slope i = deg ⊤ - ∑ i : Fin F.length,
        (min x (Module.finrank K (F.step i.succ) : ℝ) -
          min x (Module.finrank K (F.step i.castSucc) : ℝ)) * F.slope i := by
      rw [minimalArakelovSlope_deg_top_eq_sum F, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      dsimp only [q]
      ring
    linarith

/-- **Initial tangent bound**: `hnPolygon deg W x ≤ x * maximalArakelovSlope deg W`. -/
theorem hnPolygon_le_mul_maximalArakelovSlope {deg : Submodule K E → ℝ} [IsArakelovDegree deg]
    (W : Submodule K E) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ (Module.finrank K W : ℝ)) :
    hnPolygon deg W x ≤ x * maximalArakelovSlope deg W := by
  have : IsArakelovDegree (hnPolygonRestrictionDegree deg W) :=
    hnPolygonRestrictionDegree_isArakelovDegree W
  rw [hnPolygon_def, ← hnPolygonRestrictionDegree_maximalArakelovSlope_top deg W]
  exact hnPolygonOfFiltration_le_mul_maximal
    (harderNarasimhanFiltration (hnPolygonRestrictionDegree deg W)) hx0 hx1

/-- **Terminal tangent upper-envelope bound**:
`hnPolygon deg W x ≤ deg W - (finrank K W - x) * minimalArakelovSlope deg W`. -/
theorem hnPolygon_le_deg_sub_mul_minimalArakelovSlope {deg : Submodule K E → ℝ}
    [IsArakelovDegree deg] (W : Submodule K E) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ (Module.finrank K W : ℝ)) :
    hnPolygon deg W x ≤ deg W - ((Module.finrank K W : ℝ) - x) * minimalArakelovSlope deg W := by
  have : IsArakelovDegree (hnPolygonRestrictionDegree deg W) :=
    hnPolygonRestrictionDegree_isArakelovDegree W
  rw [hnPolygon_def, ← hnPolygonRestrictionDegree_top deg W,
    ← hnPolygonRestrictionDegree_minimalArakelovSlope_top deg W]
  exact hnPolygonOfFiltration_le_deg_sub_mul_minimal
    (harderNarasimhanFiltration (hnPolygonRestrictionDegree deg W)) hx0 hx1

/-- **Linearity of `hnPolygon` for slope-semistable submodules** on `[0, finrank K W]`. -/
theorem hnPolygon_eq_mul_of_isSlopeSemistable {deg : Submodule K E → ℝ} [IsArakelovDegree deg]
    {W : Submodule K E} (hss : IsSlopeSemistable deg W) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ (Module.finrank K W : ℝ)) :
    hnPolygon deg W x = x * arakelovSlope deg W := by
  have hW : W ≠ ⊥ := (isSlopeSemistable_iff.mp hss).1
  refine le_antisymm (((isSlopeSemistable_iff_maximalArakelovSlope_eq hW).mp hss) ▸
    hnPolygon_le_mul_maximalArakelovSlope W hx0 hx1) ?_
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · rw [hnPolygon_finrank, minimalArakelovSlope_finrank_mul_slope_eq deg hW]
  · set rW : ℝ := (Module.finrank K W : ℝ)
    have hrW : 0 < rW := minimalArakelovSlope_finrank_pos_of_ne_bot hW
    let θ : ℝ := x / rW
    have hconc := hnPolygon_concaveOn (deg := deg) W (x := 0) (y := rW) le_rfl hrW.le hrW.le le_rfl
      (div_nonneg hx0 hrW.le) ((div_le_one hrW).mpr hlt.le)
    have hconv : (1 - θ) * (0 : ℝ) + θ * rW = x := by
      dsimp only [θ]
      rw [mul_zero, zero_add]
      exact div_mul_cancel₀ x hrW.ne'
    rw [hconv, hnPolygon_zero, hnPolygon_finrank, mul_zero, zero_add] at hconc
    have hlhs : θ * deg W = x * arakelovSlope deg W := by
      dsimp only [θ, rW]
      rw [arakelovSlope_def]
      ring
    linarith

/-- For `U ≤ W`, `deg U ≤ finrank K U * maximalArakelovSlope deg W`. -/
theorem hnPolygon_deg_le_mul_maximalArakelovSlope {deg : Submodule K E → ℝ} [IsArakelovDegree deg]
    {U W : Submodule K E} (hUW : U ≤ W) :
    deg U ≤ (Module.finrank K U : ℝ) * maximalArakelovSlope deg W :=
  (hnPolygon_ge_deg_of_le hUW).trans (hnPolygon_le_mul_maximalArakelovSlope W (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Submodule.finrank_mono hUW)))

/-- For `U ≤ W`, `(finrank K W - finrank K U) * minimalArakelovSlope deg W ≤ deg W - deg U`. -/
theorem hnPolygon_mul_minimalArakelovSlope_le_deg_sub {deg : Submodule K E → ℝ}
    [IsArakelovDegree deg] {U W : Submodule K E} (hUW : U ≤ W) :
    ((Module.finrank K W : ℝ) - (Module.finrank K U : ℝ)) * minimalArakelovSlope deg W ≤
      deg W - deg U := by
  linarith [hnPolygon_ge_deg_of_le (deg := deg) hUW,
    hnPolygon_le_deg_sub_mul_minimalArakelovSlope (deg := deg) W (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Submodule.finrank_mono hUW))]

/-- **Schur–Harder–Narasimhan Filtration Majorization**: for any filtration ending at `W`, every
vertex `(finrank K (F j), deg (F j))` lies on or below `hnPolygon deg W` and its tangent bounds. -/
theorem hnPolygon_filtration_majorization {deg : Submodule K E → ℝ} [IsArakelovDegree deg]
    {W : Submodule K E} {m : ℕ} (F : Fin (m + 1) → Submodule K E)
    (hlast : F (Fin.last m) = W) (hmono : Monotone F) (j : Fin (m + 1)) :
    deg (F j) ≤ hnPolygon deg W (Module.finrank K (F j) : ℝ) ∧
      deg (F j) ≤ (Module.finrank K (F j) : ℝ) * maximalArakelovSlope deg W ∧
      ((Module.finrank K W - Module.finrank K (F j) : ℕ) : ℝ) * minimalArakelovSlope deg W ≤
        deg W - deg (F j) := by
  have hjW : F j ≤ W := hlast ▸ hmono (Fin.le_last j)
  refine ⟨hnPolygon_ge_deg_of_le hjW, hnPolygon_deg_le_mul_maximalArakelovSlope hjW, ?_⟩
  rw [Nat.cast_sub (Submodule.finrank_mono hjW)]
  exact hnPolygon_mul_minimalArakelovSlope_le_deg_sub hjW

end FiniteDimensional
end GeneralDefs

/-! ### Slope-Separation Morphism Vanishing (Bost §3.2) -/

section MorphismVanishing

private lemma minimalArakelovSlope_domRestrict_eq {K E₁ E₂ : Type*} [DivisionRing K]
    [AddCommGroup E₁] [Module K E₁] [AddCommGroup E₂] [Module K E₂]
    {W₁ : Submodule K E₁} (f : E₁ →ₗ[K] E₂) :
    LinearMap.range (f.domRestrict W₁) = W₁.map f ∧
      (LinearMap.ker (f.domRestrict W₁)).map W₁.subtype = W₁ ⊓ LinearMap.ker f := by
  refine ⟨?_, ?_⟩
  · ext y
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, w.2, hw⟩, fun ⟨x, hx, hfx⟩ ↦ ⟨⟨x, hx⟩, hfx⟩⟩
  · ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, Submodule.mem_inf]
    exact ⟨fun ⟨w, hfw, hwx⟩ ↦ ⟨hwx ▸ w.2, hwx ▸ hfw⟩, fun ⟨hxW, hfx⟩ ↦ ⟨⟨x, hxW⟩, hfx, rfl⟩⟩

variable {K E₁ E₂ : Type*} [DivisionRing K]
  [AddCommGroup E₁] [Module K E₁] [FiniteDimensional K E₁]
  [AddCommGroup E₂] [Module K E₂] [FiniteDimensional K E₂]

/-- **Slope-Separation Morphism Vanishing (image form, Bost §3.2)**. -/
theorem minimalArakelovSlope_eq_bot_of_lt {deg₁ : Submodule K E₁ → ℝ} [IsArakelovDegree deg₁]
    {deg₂ : Submodule K E₂ → ℝ} [IsArakelovDegree deg₂]
    {W₁ : Submodule K E₁} {W₂ : Submodule K E₂} (f : E₁ →ₗ[K] E₂) (hf_map : W₁.map f ≤ W₂)
    (hf_slope : W₁.map f ≠ ⊥ →
      quotientArakelovSlope deg₁ (W₁ ⊓ LinearMap.ker f) W₁ ≤ arakelovSlope deg₂ (W₁.map f))
    (hsep : maximalArakelovSlope deg₂ W₂ < minimalArakelovSlope deg₁ W₁) : W₁.map f = ⊥ := by
  by_contra hI
  have hker_lt : W₁ ⊓ LinearMap.ker f < W₁ := lt_of_le_of_ne inf_le_left fun hEq ↦ hI <| by
    have hle : W₁ ≤ LinearMap.ker f := hEq ▸ inf_le_right
    rwa [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]
  linarith [minimalArakelovSlope_le_quotientArakelovSlope (deg := deg₁) hker_lt, hf_slope hI,
    arakelovSlope_le_maximalArakelovSlope (d := deg₂) hI hf_map]

/-- **Slope-Separation Morphism Vanishing (kernel form)**: `W₁ ≤ LinearMap.ker f`. -/
theorem minimalArakelovSlope_le_ker_of_lt {deg₁ : Submodule K E₁ → ℝ} [IsArakelovDegree deg₁]
    {deg₂ : Submodule K E₂ → ℝ} [IsArakelovDegree deg₂]
    {W₁ : Submodule K E₁} {W₂ : Submodule K E₂} (f : E₁ →ₗ[K] E₂) (hf_map : W₁.map f ≤ W₂)
    (hf_slope : W₁.map f ≠ ⊥ →
      quotientArakelovSlope deg₁ (W₁ ⊓ LinearMap.ker f) W₁ ≤ arakelovSlope deg₂ (W₁.map f))
    (hsep : maximalArakelovSlope deg₂ W₂ < minimalArakelovSlope deg₁ W₁) :
    W₁ ≤ LinearMap.ker f := by
  have hbot := minimalArakelovSlope_eq_bot_of_lt f hf_map hf_slope hsep
  rwa [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot] at hbot

/-- **Slope-Separation Morphism Vanishing (`domRestrict` range form)**. -/
theorem minimalArakelovSlope_domRestrict_range_eq_bot {deg₁ : Submodule K E₁ → ℝ}
    [IsArakelovDegree deg₁] {deg₂ : Submodule K E₂ → ℝ} [IsArakelovDegree deg₂]
    {W₁ : Submodule K E₁} {W₂ : Submodule K E₂} (f : E₁ →ₗ[K] E₂)
    (hf_range : LinearMap.range (f.domRestrict W₁) ≤ W₂)
    (hf_slope : LinearMap.range (f.domRestrict W₁) ≠ ⊥ →
      quotientArakelovSlope deg₁ ((LinearMap.ker (f.domRestrict W₁)).map W₁.subtype) W₁ ≤
        arakelovSlope deg₂ (LinearMap.range (f.domRestrict W₁)))
    (hsep : maximalArakelovSlope deg₂ W₂ < minimalArakelovSlope deg₁ W₁) :
    LinearMap.range (f.domRestrict W₁) = ⊥ ∧ W₁ ≤ LinearMap.ker f := by
  obtain ⟨hdom, hker⟩ := minimalArakelovSlope_domRestrict_eq (W₁ := W₁) f
  rw [hdom] at hf_range hf_slope ⊢
  rw [hker] at hf_slope
  exact ⟨minimalArakelovSlope_eq_bot_of_lt f hf_range hf_slope hsep,
    minimalArakelovSlope_le_ker_of_lt f hf_range hf_slope hsep⟩

/-- **Degree-compatible Slope-Separation Vanishing**: `deg₁ W₁ - deg₁ (W₁ ⊓ ker f) ≤ deg₂ (f(W₁))`
and `maximalArakelovSlope deg₂ W₂ < minimalArakelovSlope deg₁ W₁` imply `W₁ ≤ LinearMap.ker f`. -/
theorem minimalArakelovSlope_le_ker_of_deg_sub_le {deg₁ : Submodule K E₁ → ℝ}
    [IsArakelovDegree deg₁] {deg₂ : Submodule K E₂ → ℝ} [IsArakelovDegree deg₂]
    {W₁ : Submodule K E₁} {W₂ : Submodule K E₂} (f : E₁ →ₗ[K] E₂) (hf_map : W₁.map f ≤ W₂)
    (hf_deg : deg₁ W₁ - deg₁ (W₁ ⊓ LinearMap.ker f) ≤ deg₂ (W₁.map f))
    (hsep : maximalArakelovSlope deg₂ W₂ < minimalArakelovSlope deg₁ W₁) :
    W₁ ≤ LinearMap.ker f := by
  refine minimalArakelovSlope_le_ker_of_lt f hf_map (fun hI ↦ ?_) hsep
  obtain ⟨hrange, hker⟩ := minimalArakelovSlope_domRestrict_eq (W₁ := W₁) f
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W₁)
  rw [hrange, ← Submodule.finrank_map_subtype_eq W₁, hker] at hrn
  have hrk_eq : (Module.finrank K W₁ : ℝ) -
      (Module.finrank K (W₁ ⊓ LinearMap.ker f : Submodule K E₁) : ℝ) =
      (Module.finrank K (W₁.map f) : ℝ) := sub_eq_of_eq_add (by exact_mod_cast hrn.symm)
  rw [quotientArakelovSlope_def, hrk_eq, arakelovSlope_def]
  exact div_le_div_of_nonneg_right hf_deg
    (Nat.cast_pos.mpr (Submodule.one_le_finrank_iff.mpr hI)).le

/-- **Semistable Morphism Vanishing**: when `W₁` and `W₂` are slope-semistable with
`arakelovSlope deg₂ W₂ < arakelovSlope deg₁ W₁`, slope-compatible maps vanish on `W₁`. -/
theorem minimalArakelovSlope_le_ker_of_isSlopeSemistable {deg₁ : Submodule K E₁ → ℝ}
    [IsArakelovDegree deg₁] {deg₂ : Submodule K E₂ → ℝ} [IsArakelovDegree deg₂]
    {W₁ : Submodule K E₁} {W₂ : Submodule K E₂}
    (hss₁ : IsSlopeSemistable deg₁ W₁) (hss₂ : IsSlopeSemistable deg₂ W₂)
    (f : E₁ →ₗ[K] E₂) (hf_map : W₁.map f ≤ W₂)
    (hf_slope : W₁.map f ≠ ⊥ →
      quotientArakelovSlope deg₁ (W₁ ⊓ LinearMap.ker f) W₁ ≤ arakelovSlope deg₂ (W₁.map f))
    (hlt : arakelovSlope deg₂ W₂ < arakelovSlope deg₁ W₁) : W₁ ≤ LinearMap.ker f := by
  refine minimalArakelovSlope_le_ker_of_lt f hf_map hf_slope ?_
  rwa [(isSlopeSemistable_iff_maximalArakelovSlope_eq (isSlopeSemistable_iff.mp hss₂).1).mp hss₂,
    (minimalArakelovSlope_eq_arakelovSlope_iff_isSlopeSemistable
      (isSlopeSemistable_iff.mp hss₁).1).mpr hss₁]

end MorphismVanishing

/-! ### Concrete `ℚ²` Adelic and Subspace-Boosted Witnesses and Sharpness -/

section RatFinTwoWitnesses

private lemma hnPolygon_finrank_top_rat_fin_two : Module.finrank ℚ (Fin 2 → ℚ) = 2 := by
  rw [Module.finrank_fin_fun]

/-- Over `ℚ²`, the untwisted adelic bundle has `minimalArakelovSlope = 0` and
`maximalArakelovSlope = 0`. -/
theorem minimalArakelovSlope_adelicTwistDegree_refl_rat_fin_two :
    minimalArakelovSlope (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) ⊤ = 0 ∧
      maximalArakelovSlope (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) ⊤ = 0 := by
  have hss := isSlopeSemistable_adelicTwistDegree_refl_rat_fin_two
  rw [(minimalArakelovSlope_eq_arakelovSlope_iff_isSlopeSemistable top_ne_bot).mpr hss,
    (isSlopeSemistable_iff_maximalArakelovSlope_eq top_ne_bot).mp hss,
    arakelovSlope_adelicTwistDegree_top]
  exact ⟨rfl, rfl⟩

/-- Over `ℚ²`, the untwisted adelic bundle has `arakelovSlopeGap = 0` and zero polygon on
`[0, 2]`. -/
theorem arakelovSlopeGap_adelicTwistDegree_refl_rat_fin_two :
    arakelovSlopeGap (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) ⊤ = 0 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 2 →
        hnPolygon (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) ⊤ x = 0 := by
  have hss := isSlopeSemistable_adelicTwistDegree_refl_rat_fin_two
  refine ⟨(arakelovSlopeGap_eq_zero_iff_isSlopeSemistable top_ne_bot).mpr hss, fun x hx0 hx2 ↦ ?_⟩
  have hx_rk : x ≤ (Module.finrank ℚ (⊤ : Submodule ℚ (Fin 2 → ℚ)) : ℝ) := by
    rw [finrank_top, hnPolygon_finrank_top_rat_fin_two]
    exact_mod_cast hx2
  rw [hnPolygon_eq_mul_of_isSlopeSemistable hss hx0 hx_rk, arakelovSlope_adelicTwistDegree_top,
    mul_zero]

/-- Over `ℚ²`, boosting `adelicTwistDegree (.refl ℚ (Fin 2 → ℚ))` along `L₀ = ℚ ∙ ![1, 0]` with
weight `1` yields `maximalArakelovSlope = 1`, `arakelovSlope = 1 / 2`, `minimalArakelovSlope = 0`,
and minimal destabilizing quotient kernel `L₀`. -/
theorem minimalArakelovSlope_subspaceBoostDegree_rat_fin_two :
    let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
    let d := subspaceBoostDegree (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) L₀ 1
    have : IsArakelovDegree d := isArakelovDegree_subspaceBoostDegree L₀ zero_le_one
    maximalArakelovSlope d ⊤ = 1 ∧ arakelovSlope d ⊤ = 1 / 2 ∧ minimalArakelovSlope d ⊤ = 0 ∧
      minimalArakelovSlopeKernel d (top_ne_bot : (⊤ : Submodule ℚ (Fin 2 → ℚ)) ≠ ⊥) = L₀ := by
  dsimp only
  let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
  let d := subspaceBoostDegree (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) L₀ 1
  have : IsArakelovDegree d := isArakelovDegree_subspaceBoostDegree L₀ zero_le_one
  let F := harderNarasimhanFiltration d
  obtain ⟨hlen, _, hstep1, hstep2, hsl0, hsl1⟩ :
      ∃ hlen : F.length = 2, F.step 0 = ⊥ ∧ F.step ⟨1, by omega⟩ = L₀ ∧
        F.step ⟨2, by omega⟩ = ⊤ ∧ F.slope ⟨0, by omega⟩ = 1 ∧ F.slope ⟨1, by omega⟩ = 0 :=
    harderNarasimhanFiltration_subspaceBoostDegree_rat_fin_two
  have hmax : maximalArakelovSlope d ⊤ = 1 := F.slope_zero_eq_maximalArakelovSlope.symm.trans hsl0
  have hidx1 : (⟨F.length - 1, Nat.sub_lt F.length_pos Nat.zero_lt_one⟩ : Fin F.length) =
      ⟨1, by omega⟩ := Fin.ext (by simp [hlen])
  have hmin : minimalArakelovSlope d ⊤ = 0 := by
    rw [minimalArakelovSlope_eq_hn_last_slope_top F, hidx1, hsl1]
  have hrkL : Module.finrank ℚ L₀ = 1 :=
    finrank_span_singleton (fun h ↦ by simpa using congrFun h 0)
  have hslT : arakelovSlope d ⊤ = 1 / 2 := by
    dsimp only [d]
    rw [arakelovSlope_def, subspaceBoostDegree_def, top_inf_eq, adelicTwistDegree_top, hrkL,
      finrank_top, hnPolygon_finrank_top_rat_fin_two]
    norm_num
  have hL_lt : L₀ < ⊤ := hstep1 ▸ hstep2 ▸ F.strictMono (Fin.lt_def.mpr (by norm_num))
  have hqL : quotientArakelovSlope d L₀ ⊤ = 0 := by
    have hs1 := F.slope_def ⟨1, by omega⟩
    change F.slope ⟨1, by omega⟩ =
      quotientArakelovSlope d (F.step ⟨1, by omega⟩) (F.step ⟨2, by omega⟩) at hs1
    rw [hstep1, hstep2, hsl1] at hs1
    exact hs1.symm
  refine ⟨hmax, hslT, hmin, minimalArakelovSlopeKernel_eq top_ne_bot hL_lt (hqL.trans hmin.symm)
    fun U hUT hU0 ↦ ?_⟩
  have hdom := (minimalArakelovSlope_last_step_dom_top F U hUT).2
  have hc_eq : F.step (⟨F.length - 1, Nat.sub_lt F.length_pos Nat.zero_lt_one⟩ :
      Fin F.length).castSucc = L₀ := hidx1 ▸ hstep1
  dsimp only [L₀] at hc_eq
  rw [← hc_eq]
  apply hdom
  rw [hidx1, hsl1, hU0, hmin]

/-- Over `ℚ²`, the subspace-boosted degree functional has `arakelovSlopeGap = 1 > 0`. -/
theorem arakelovSlopeGap_subspaceBoostDegree_rat_fin_two :
    let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
    let d := subspaceBoostDegree (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) L₀ 1
    arakelovSlopeGap d ⊤ = 1 ∧ 0 < arakelovSlopeGap d ⊤ := by
  dsimp only
  obtain ⟨hmax, _, hmin, _⟩ := minimalArakelovSlope_subspaceBoostDegree_rat_fin_two
  have hgap : arakelovSlopeGap
      (subspaceBoostDegree (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ)))
        (ℚ ∙ ![(1 : ℚ), 0]) 1) ⊤ = 1 := by
    rw [arakelovSlopeGap_def, hmax, hmin]
    norm_num
  refine ⟨hgap, ?_⟩
  rw [hgap]
  exact zero_lt_one

/-- Over `ℚ²`, `hnPolygon` of the subspace-boosted degree functional evaluates to `(0, 1, 1)` at
`(0, 1, 2)`, exhibiting strict midpoint concavity `1 / 2 < 1`. -/
theorem hnPolygon_subspaceBoostDegree_rat_fin_two :
    let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
    let d := subspaceBoostDegree (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) L₀ 1
    have : IsArakelovDegree d := isArakelovDegree_subspaceBoostDegree L₀ zero_le_one
    hnPolygon d ⊤ 0 = 0 ∧ hnPolygon d ⊤ 1 = 1 ∧ hnPolygon d ⊤ 2 = 1 ∧
      (hnPolygon d ⊤ 0 + hnPolygon d ⊤ 2) / 2 < hnPolygon d ⊤ 1 := by
  dsimp only
  let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
  let d := subspaceBoostDegree (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) L₀ 1
  have : IsArakelovDegree d := isArakelovDegree_subspaceBoostDegree L₀ zero_le_one
  obtain ⟨hmax, _, _, _⟩ := minimalArakelovSlope_subspaceBoostDegree_rat_fin_two
  let F := harderNarasimhanFiltration d
  obtain ⟨_, hstep0, hstep1, _, hsl0, _⟩ :
      ∃ hlen : F.length = 2, F.step 0 = ⊥ ∧ F.step ⟨1, by omega⟩ = L₀ ∧
        F.step ⟨2, by omega⟩ = ⊤ ∧ F.slope ⟨0, by omega⟩ = 1 ∧ F.slope ⟨1, by omega⟩ = 0 :=
    harderNarasimhanFiltration_subspaceBoostDegree_rat_fin_two
  have hrkL : Module.finrank ℚ L₀ = 1 :=
    finrank_span_singleton (fun h ↦ by simpa using congrFun h 0)
  have hrkT : (Module.finrank ℚ (⊤ : Submodule ℚ (Fin 2 → ℚ)) : ℝ) = 2 := by
    rw [finrank_top, hnPolygon_finrank_top_rat_fin_two]
    norm_num
  have hdL : d L₀ = 1 := by
    have hs0 := F.slope_def ⟨0, by omega⟩
    change F.slope ⟨0, by omega⟩ = quotientArakelovSlope d (F.step 0) (F.step ⟨1, by omega⟩) at hs0
    rw [hstep0, hstep1, hsl0, quotientArakelovSlope_bot_left, arakelovSlope_def, hrkL] at hs0
    norm_num at hs0
    exact hs0.symm
  have hP0 : hnPolygon d ⊤ 0 = 0 := hnPolygon_zero d ⊤
  have hP2 : hnPolygon d ⊤ 2 = 1 := by
    rw [← hrkT, hnPolygon_finrank]
    dsimp only [d]
    rw [subspaceBoostDegree_def, top_inf_eq, adelicTwistDegree_top, hrkL]
    norm_num
  have hP1 : hnPolygon d ⊤ 1 = 1 := le_antisymm
    (by
      have h := hnPolygon_le_mul_maximalArakelovSlope (deg := d) ⊤ zero_le_one (hrkT ▸ one_le_two)
      rwa [hmax, mul_one] at h)
    (by
      have h := hnPolygon_ge_deg_of_le (deg := d) (le_top : L₀ ≤ ⊤)
      rwa [hrkL, Nat.cast_one, hdL] at h)
  refine ⟨hP0, hP1, hP2, ?_⟩
  rw [hP0, hP1, hP2]
  norm_num

/-- **Sharpness of strict slope separation**: when
`maximalArakelovSlope deg₂ W₂ = minimalArakelovSlope deg₁ W₁`, morphism vanishing fails for
`LinearMap.id` on the untwisted adelic bundle over `ℚ²`. -/
theorem minimalArakelovSlope_sharp_eq_rat_fin_two :
    let d₀ := adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))
    let f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := LinearMap.id
    (⊤ : Submodule ℚ (Fin 2 → ℚ)).map f ≤ ⊤ ∧
      (∀ _ : (⊤ : Submodule ℚ (Fin 2 → ℚ)).map f ≠ ⊥,
        quotientArakelovSlope d₀ (⊤ ⊓ LinearMap.ker f) ⊤ ≤
          arakelovSlope d₀ ((⊤ : Submodule ℚ (Fin 2 → ℚ)).map f)) ∧
      maximalArakelovSlope d₀ ⊤ = minimalArakelovSlope d₀ ⊤ ∧
      (⊤ : Submodule ℚ (Fin 2 → ℚ)).map f ≠ ⊥ := by
  dsimp only
  set d₀ := adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))
  obtain ⟨hmin, hmax⟩ := minimalArakelovSlope_adelicTwistDegree_refl_rat_fin_two
  refine ⟨le_top, fun _ ↦ ?_, hmax.trans hmin.symm, ?_⟩
  · rw [LinearMap.ker_id, inf_bot_eq, Submodule.map_id, quotientArakelovSlope_bot_left]
  · rw [Submodule.map_id]
    exact top_ne_bot

end RatFinTwoWitnesses
end Submodule
