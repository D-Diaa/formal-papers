module

public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.HarderNarasimhan
public import TauCeti.NumberTheory.Height.Arakelov.Subspace.Submodularity

/-!
# Twisted Adelic Vector Bundles and Concrete Slope-Stability Witnesses

This module instantiates supermodular Arakelov degree functionals on twisted trivial adelic vector
bundles over number fields via Plücker subspace Arakelov heights (`Submodule.adelicTwistDegree`,
`Submodule.instIsArakelovDegreeAdelicTwist`), proves semistability of the untwisted bundle, and
provides concrete separating witnesses over `ℚ²` for `IsArakelovDegree`, `IsSlopeSemistable`,
`IsSlopeStable`, and explicit length-2 Harder–Narasimhan filtrations under subspace boosting.

## Main declarations

* `Submodule.adelicTwistDegree`, `Submodule.instIsArakelovDegreeAdelicTwist`,
  `Submodule.adelicTwistDegree_bot`, `Submodule.adelicTwistDegree_top`,
  `Submodule.adelicTwistDegree_nonpos`, `Submodule.arakelovSlope_adelicTwistDegree_top`,
  `Submodule.isSlopeSemistable_adelicTwistDegree_top`: twisted adelic vector bundle degree
  functional and semistability of the ambient space.
* `Submodule.not_isArakelovDegree_zero_rat_fin_two`,
  `Submodule.isSlopeSemistable_adelicTwistDegree_refl_rat_fin_two`,
  `Submodule.not_isSlopeStable_adelicTwistDegree_refl_rat_fin_two`,
  `Submodule.isSlopeStable_adelicTwistDegree_span_rat_fin_two`,
  `Submodule.not_isSlopeSemistable_subspaceBoostDegree_rat_fin_two`,
  `Submodule.harderNarasimhanFiltration_subspaceBoostDegree_rat_fin_two`: concrete separating
  witnesses and an explicit length-2 Harder–Narasimhan filtration over `ℚ²`.
-/

public section

namespace Submodule

/-! ### Twisted Adelic Vector Bundles over Number Fields -/

section AdelicTwist

variable {K ι : Type*} [Field K] [NumberField K] [LinearOrder ι] [Finite ι]

/-- The *Arakelov degree functional of an adelically twisted trivial bundle* on `ι → K` associated
to a linear equivalence `g : (ι → K) ≃ₗ[K] (ι → K)`, defined by
`U ↦ -(U.map g.toLinearMap).relativeSubspaceArakelovLogHeight`. -/
noncomputable def adelicTwistDegree (g : (ι → K) ≃ₗ[K] (ι → K)) (U : Submodule K (ι → K)) : ℝ :=
  -(U.map g.toLinearMap).relativeSubspaceArakelovLogHeight

/-- Definitional unfolding of `Submodule.adelicTwistDegree`. -/
theorem adelicTwistDegree_def (g : (ι → K) ≃ₗ[K] (ι → K)) (U : Submodule K (ι → K)) :
    adelicTwistDegree g U = -(U.map g.toLinearMap).relativeSubspaceArakelovLogHeight := by rfl

/-- The twisted adelic degree functional vanishes on the zero subspace `⊥`. -/
@[simp, grind =]
theorem adelicTwistDegree_bot (g : (ι → K) ≃ₗ[K] (ι → K)) : adelicTwistDegree g ⊥ = 0 := by
  simp [adelicTwistDegree]

/-- The twisted adelic degree functional vanishes on the ambient space `⊤`. -/
@[simp, grind =]
theorem adelicTwistDegree_top (g : (ι → K) ≃ₗ[K] (ι → K)) : adelicTwistDegree g ⊤ = 0 := by
  have htop : (⊤ : Submodule K (ι → K)).map g.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]; exact g.surjective
  simp [adelicTwistDegree, htop]

/-- Every subspace `U ≤ (ι → K)` has nonpositive `adelicTwistDegree`. -/
theorem adelicTwistDegree_nonpos (g : (ι → K) ≃ₗ[K] (ι → K)) (U : Submodule K (ι → K)) :
    adelicTwistDegree g U ≤ 0 :=
  neg_nonpos.mpr (relativeSubspaceArakelovLogHeight_nonneg _)

/-- For any number field `K`, finite linearly ordered index type `ι`, and linear automorphism
`g : (ι → K) ≃ₗ[K] (ι → K)`, `adelicTwistDegree g` is an Arakelov degree functional on `ι → K`. -/
instance instIsArakelovDegreeAdelicTwist (g : (ι → K) ≃ₗ[K] (ι → K)) :
    IsArakelovDegree (adelicTwistDegree g) where
  map_bot := adelicTwistDegree_bot g
  supermodular U W := by
    have hsub := relativeSubspaceArakelovLogHeight_inf_add_sup_le
      (U.map g.toLinearMap) (W.map g.toLinearMap)
    simp only [adelicTwistDegree, Submodule.map_inf g.toLinearMap g.injective,
      Submodule.map_sup U W g.toLinearMap]; linarith
  finite_ge c := by
    have hinj : Function.Injective (fun U : Submodule K (ι → K) ↦ U.map g.toLinearMap) :=
      fun U₁ U₂ hEq ↦ by
        simpa only [Submodule.comap_map_eq_of_injective g.injective] using
          congrArg (Submodule.comap g.toLinearMap) hEq
    refine ((Northcott.finite_le
      (h := relativeSubspaceArakelovLogHeight (ι := ι) (K := K)) (-c)).preimage
      hinj.injOn).subset fun U hU ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, adelicTwistDegree] at hU ⊢; linarith

/-- The Arakelov slope of the ambient space `⊤` under `adelicTwistDegree g` is `0`. -/
@[simp, grind =]
theorem arakelovSlope_adelicTwistDegree_top (g : (ι → K) ≃ₗ[K] (ι → K)) :
    arakelovSlope (adelicTwistDegree g) ⊤ = 0 := by
  rw [arakelovSlope_def, adelicTwistDegree_top, zero_div]

/-- When `ι` is nonempty, `(⊤ : Submodule K (ι → K))` is slope-semistable of slope `0` for
`adelicTwistDegree g`. -/
theorem isSlopeSemistable_adelicTwistDegree_top [Nonempty ι] (g : (ι → K) ≃ₗ[K] (ι → K)) :
    IsSlopeSemistable (adelicTwistDegree g) ⊤ := by
  rw [isSlopeSemistable_iff]
  refine ⟨top_ne_bot, fun U _ _ ↦ ?_⟩
  rw [arakelovSlope_adelicTwistDegree_top, arakelovSlope_def]
  exact div_nonpos_of_nonpos_of_nonneg (adelicTwistDegree_nonpos g U) (Nat.cast_nonneg _)

end AdelicTwist

/-! ### Concrete Instantiations and Non-Vacuity Witnesses over `ℚ²` -/

section RatFinTwoWitnesses

private lemma vec_e0_ne_zero : ![(1 : ℚ), 0] ≠ 0 := fun h ↦ by simpa using congrFun h 0

private lemma span_e0_ne_bot : (ℚ ∙ ![(1 : ℚ), 0] : Submodule ℚ (Fin 2 → ℚ)) ≠ ⊥ := fun h ↦
  vec_e0_ne_zero ((Submodule.mem_bot ℚ).mp (h ▸ Submodule.mem_span_singleton_self _))

private lemma finrank_span_e0 :
    Module.finrank ℚ (ℚ ∙ ![(1 : ℚ), 0] : Submodule ℚ (Fin 2 → ℚ)) = 1 :=
  finrank_span_singleton vec_e0_ne_zero

private lemma finrank_top_rat_fin_two :
    Module.finrank ℚ (⊤ : Submodule ℚ (Fin 2 → ℚ)) = 2 := by
  rw [finrank_top, Module.finrank_fin_fun]

private lemma span_e0_lt_top : (ℚ ∙ ![(1 : ℚ), 0] : Submodule ℚ (Fin 2 → ℚ)) < ⊤ := by
  refine lt_of_le_of_ne le_top fun hEq ↦ ?_
  have hrk : Module.finrank ℚ (ℚ ∙ ![(1 : ℚ), 0] : Submodule ℚ (Fin 2 → ℚ)) =
      Module.finrank ℚ (⊤ : Submodule ℚ (Fin 2 → ℚ)) := by rw [hEq]
  rw [finrank_span_e0, finrank_top_rat_fin_two] at hrk; omega

private lemma finrank_map_mkQ_add_finrank_rat_fin_two {E W : Submodule ℚ (Fin 2 → ℚ)}
    (hEW : E ≤ W) :
    Module.finrank ℚ (W.map E.mkQ) + Module.finrank ℚ E = Module.finrank ℚ W := by
  let f : W →ₗ[ℚ] (Fin 2 → ℚ) ⧸ E := E.mkQ.comp W.subtype
  have hker_map : (LinearMap.ker f).map W.subtype = E := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨y, hyE, hyx⟩ ↦ hyx ▸ hyE, fun hxE ↦ ⟨⟨x, hEW hxE⟩, hxE, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rwa [LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq W (LinearMap.ker f), hker_map] at hrn

private lemma adelicTwistDegree_refl_span_e0 :
    adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ)) (ℚ ∙ ![(1 : ℚ), 0]) = 0 := by
  have heq : ![(1 : ℚ), 0] =
      (fun o : Option (Fin 1) ↦ o.elim (1 : ℚ) (0 : Fin 1 → ℚ)) ∘ finSuccEquiv 1 := by
    ext i; fin_cases i <;> rfl
  have hmul : TauCeti.arakelovMulHeight
      (fun o : Option (Fin 1) ↦ o.elim (1 : ℚ) (0 : Fin 1 → ℚ)) = 1 := by
    rw [← TauCeti.arakelovMulHeightAff_def, TauCeti.arakelovMulHeightAff_zero]
  rw [adelicTwistDegree_def, show (ℚ ∙ ![(1 : ℚ), 0]).map
      (LinearEquiv.refl ℚ (Fin 2 → ℚ)).toLinearMap = (ℚ ∙ ![(1 : ℚ), 0]) from Submodule.map_id _,
    relativeSubspaceArakelovLogHeight_span_singleton, heq, TauCeti.arakelovLogHeight_comp_equiv,
    TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight, hmul, Real.log_one, neg_zero]

/-- Non-tautology witness on `ℚ²`: the identically zero functional violates
`Submodule.IsArakelovDegree` because `ℚ²` has infinitely many lines, showing that Northcott
upper-finiteness is independent of zero-normalization and supermodularity. -/
theorem not_isArakelovDegree_zero_rat_fin_two :
    ¬ IsArakelovDegree (Function.const (Submodule ℚ (Fin 2 → ℚ)) (0 : ℝ)) := by
  intro h
  have hinf : Infinite (Submodule ℚ (Fin 2 → ℚ)) := by
    refine Infinite.of_injective (fun n : ℕ ↦ (ℚ ∙ ![(1 : ℚ), (n : ℚ)])) fun m n hmn ↦ ?_
    dsimp only at hmn
    have hmem : ![(1 : ℚ), (m : ℚ)] ∈ (ℚ ∙ ![(1 : ℚ), (n : ℚ)] : Submodule ℚ (Fin 2 → ℚ)) := by
      rw [← hmn]; exact mem_span_singleton_self _
    obtain ⟨c, hc⟩ := mem_span_singleton.mp hmem
    have hc0 : c = 1 := by simpa using congrFun hc 0
    have hc1 : c * (n : ℚ) = (m : ℚ) := by simpa using congrFun hc 1
    rw [hc0, one_mul] at hc1; exact Nat.cast_injective hc1.symm
  exact Set.infinite_univ (by simpa using h.finite_ge 0)

/-- Over `ℚ²`, the untwisted trivial adelic bundle (`adelicTwistDegree (.refl ℚ (Fin 2 → ℚ))`) is
slope-semistable. -/
theorem isSlopeSemistable_adelicTwistDegree_refl_rat_fin_two :
    IsSlopeSemistable (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) ⊤ :=
  isSlopeSemistable_adelicTwistDegree_top (LinearEquiv.refl ℚ (Fin 2 → ℚ))

/-- Over `ℚ²`, the untwisted trivial adelic bundle is not slope-stable, since `ℚ ∙ ![1, 0]` is a
proper nonzero subspace of equal slope `0`. -/
theorem not_isSlopeStable_adelicTwistDegree_refl_rat_fin_two :
    ¬ IsSlopeStable (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) ⊤ := fun hstab ↦ by
  have hlt := (isSlopeStable_iff.mp hstab).2 (ℚ ∙ ![(1 : ℚ), 0]) span_e0_ne_bot span_e0_lt_top
  rw [arakelovSlope_adelicTwistDegree_top, arakelovSlope_def, adelicTwistDegree_refl_span_e0,
    zero_div] at hlt
  exact lt_irrefl 0 hlt

/-- Over `ℚ²`, the coordinate line `ℚ ∙ ![1, 0]` is slope-stable for the untwisted adelic bundle. -/
theorem isSlopeStable_adelicTwistDegree_span_rat_fin_two :
    IsSlopeStable (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) (ℚ ∙ ![(1 : ℚ), 0]) :=
  isSlopeStable_of_finrank_eq_one finrank_span_e0

private lemma boostDegree_rat_fin_two_vals :
    subspaceBoostDegree (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ)))
      (ℚ ∙ ![(1 : ℚ), 0]) 1 (ℚ ∙ ![(1 : ℚ), 0]) = 1 ∧
    subspaceBoostDegree (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ)))
      (ℚ ∙ ![(1 : ℚ), 0]) 1 ⊤ = 1 :=
  ⟨by rw [subspaceBoostDegree_def, inf_idem, adelicTwistDegree_refl_span_e0, finrank_span_e0];
      norm_num,
   by rw [subspaceBoostDegree_def, top_inf_eq, adelicTwistDegree_top, finrank_span_e0]; norm_num⟩

/-- Boosting `adelicTwistDegree (.refl ℚ (Fin 2 → ℚ))` along `L₀ = ℚ ∙ ![1, 0]` with weight `1`
renders `⊤ : Submodule ℚ (Fin 2 → ℚ)` strictly slope-unstable (`1 > 1 / 2`). -/
theorem not_isSlopeSemistable_subspaceBoostDegree_rat_fin_two :
    ¬ IsSlopeSemistable
      (subspaceBoostDegree (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ)))
        (ℚ ∙ ![(1 : ℚ), 0]) 1) ⊤ := by
  rw [isSlopeSemistable_iff]
  rintro ⟨_, hss⟩
  obtain ⟨hdL, hdT⟩ := boostDegree_rat_fin_two_vals
  have hle := hss (ℚ ∙ ![(1 : ℚ), 0]) span_e0_ne_bot le_top
  rw [arakelovSlope_def, arakelovSlope_def, hdL, hdT, finrank_span_e0,
    finrank_top_rat_fin_two] at hle
  norm_num at hle

/-- Over `ℚ²`, the Harder–Narasimhan filtration for `adelicTwistDegree (.refl ℚ (Fin 2 → ℚ))`
boosted along `L₀ = ℚ ∙ ![1, 0]` with weight `1` has length `2`, flag `⊥ < L₀ < ⊤`, and
successive quotient slopes `1 > 0`. -/
theorem harderNarasimhanFiltration_subspaceBoostDegree_rat_fin_two :
    let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
    let d := subspaceBoostDegree (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) L₀ 1
    have : IsArakelovDegree d := isArakelovDegree_subspaceBoostDegree L₀ zero_le_one
    ∃ hlen : (harderNarasimhanFiltration d).length = 2,
      (harderNarasimhanFiltration d).step 0 = ⊥ ∧
      (harderNarasimhanFiltration d).step ⟨1, by omega⟩ = L₀ ∧
      (harderNarasimhanFiltration d).step ⟨2, by omega⟩ = ⊤ ∧
      (harderNarasimhanFiltration d).slope ⟨0, by omega⟩ = 1 ∧
      (harderNarasimhanFiltration d).slope ⟨1, by omega⟩ = 0 := by
  dsimp only
  set L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
  set d := subspaceBoostDegree (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) L₀ 1
  have : IsArakelovDegree d := isArakelovDegree_subspaceBoostDegree L₀ zero_le_one
  obtain ⟨hdL, hdT⟩ := boostDegree_rat_fin_two_vals
  have hq0 : quotientArakelovSlope d ⊥ L₀ = 1 := by
    rw [quotientArakelovSlope_def, show d L₀ = 1 from hdL,
      show d ⊥ = 0 from subspaceBoostDegree_bot L₀ 1, finrank_span_e0, finrank_bot]; norm_num
  have hq1 : quotientArakelovSlope d L₀ ⊤ = 0 := by
    rw [quotientArakelovSlope_def, show d ⊤ = 1 from hdT, show d L₀ = 1 from hdL,
      finrank_top_rat_fin_two, finrank_span_e0]; norm_num
  let F₀ : HarderNarasimhanFiltration d :=
    { length := 2
      step := ![⊥, L₀, ⊤]
      step_zero := by rfl
      step_last := by rfl
      strictMono := fun a b hab ↦ by
        have h0L : (⊥ : Submodule ℚ (Fin 2 → ℚ)) < L₀ := bot_lt_iff_ne_bot.mpr span_e0_ne_bot
        have h0T : (⊥ : Submodule ℚ (Fin 2 → ℚ)) < ⊤ := bot_lt_top
        have hLT : L₀ < ⊤ := span_e0_lt_top
        fin_cases a <;> fin_cases b <;> simp at hab
        · exact h0L
        · exact h0T
        · exact hLT
      semistable_quotient := fun i ↦ by
        fin_cases i
        · refine isSlopeSemistable_of_finrank_eq_one ?_
          have hr :=
            finrank_map_mkQ_add_finrank_rat_fin_two (bot_le : (⊥ : Submodule ℚ (Fin 2 → ℚ)) ≤ L₀)
          rwa [finrank_bot, add_zero, finrank_span_e0] at hr
        · refine isSlopeSemistable_of_finrank_eq_one ?_
          have hr := finrank_map_mkQ_add_finrank_rat_fin_two (le_top : L₀ ≤ ⊤)
          rw [finrank_span_e0, finrank_top_rat_fin_two] at hr
          exact Nat.add_right_cancel hr
      strictAnti_slope := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp at hab
        change quotientArakelovSlope d L₀ ⊤ < quotientArakelovSlope d ⊥ L₀
        rw [hq0, hq1]; norm_num }
  suffices ∀ F : HarderNarasimhanFiltration d, F = F₀ →
      ∃ hlen : F.length = 2, F.step 0 = ⊥ ∧ F.step ⟨1, by omega⟩ = L₀ ∧
        F.step ⟨2, by omega⟩ = ⊤ ∧ F.slope ⟨0, by omega⟩ = 1 ∧ F.slope ⟨1, by omega⟩ = 0 from
    this (harderNarasimhanFiltration d)
      (harderNarasimhanFiltration_unique (harderNarasimhanFiltration d) F₀)
  rintro _ rfl
  exact ⟨rfl, rfl, rfl, rfl, by rw [HarderNarasimhanFiltration.slope_def]; exact hq0,
    by rw [HarderNarasimhanFiltration.slope_def]; exact hq1⟩

end RatFinTwoWitnesses

end Submodule
