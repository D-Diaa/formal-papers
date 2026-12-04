module

public import PaperLib.AlgebraicGeometry.Toric.InvariantDivisor
public import PaperLib.AlgebraicGeometry.Toric.StackyCohomology.Integral

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries

/-!
# Concrete Witnesses for Stacky Toric Cohomology (`projectiveLineFan` and `divisorSingularFan`)

Concrete computational witnesses on `projectiveLineFan` ($\mathbb{P}^1$) and `divisorSingularFan`
($\sigma_2 = \mathrm{cone}\{(2, -1), (0, 1)\}$) verifying Proposition
`\label{prop:toric-gamma-todd-reflection}` item (iv) and exercising genuinely twisted sectors:

- `projectiveLineFan` has trivial sector `γ₀ := BoxSector.trivial projectiveLineFan` as its
  unique twisted sector (`BoxSector` is subsingleton); on `γ₀`, `D_{ρ_+} = D_{ρ_-}`,
  `D_{ρ_+} ^ 2 = 0`, `D_{ρ_+} ≠ 0`, `∫_0 F_{ρ_+} = 1`, `∫_0 F_{⊥} = 0`, `Td(0) = 1 + D_{ρ_+}`,
  and `χ(1, F_{⊥}) = 1`.
- `divisorSingularFan` has cone box cardinality `coneBoxCard divisorSingularTopCone = 2` and a
  genuine nontrivial self-dual twisted sector `γ₁` (`val = (1, 0)`) with `minCone =
  divisorSingularTopCone` and box coordinates `(1/2, 1/2)`.

## Main declarations

- `TauCeti.Toric.Fan.projectiveLineFan_isSimplicial`
- `TauCeti.Toric.Fan.projectiveLineFan_cohomology_witness`
- `TauCeti.Toric.Fan.divisorSingularFan_isSimplicial`
- `TauCeti.Toric.Fan.divisorSingularFan_twistedSector_witness`
-/

public section

namespace TauCeti.Toric.Fan

section ProjectiveLineWitness

instance instNonemptyProjectiveLineCones : Nonempty projectiveLineFan.cones :=
  ⟨⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩⟩

private theorem projectiveLinePosRay_not_le_neg :
    ¬ projectiveLinePosRay.toCone ≤
      (⟨negativeRayCone, negativeRayCone_mem_projectiveLineFan⟩ : projectiveLineFan.cones) := by
  intro h
  have hx : (1 : Fin 1 → ℝ) ∈ negativeRayCone := by
    apply Subtype.coe_le_coe.2 h
    have hg := projectiveLineFan.rayGenerator_mem projectiveLinePosRay
    simpa [rayGenerator_projectiveLinePosRay, intCast_finOne_one] using hg
  have hx0 : (1 : Fin 1 → ℝ) 0 ≤ 0 := (mem_negativeRayCone_iff _).1 hx
  norm_num at hx0

private theorem projectiveLineNegRay_not_le_pos :
    ¬ projectiveLineNegRay.toCone ≤
      (⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩ : projectiveLineFan.cones) := by
  intro h
  have hx : -(1 : Fin 1 → ℝ) ∈ affineRayCone := by
    apply Subtype.coe_le_coe.2 h
    have hg := projectiveLineFan.rayGenerator_mem projectiveLineNegRay
    simpa [rayGenerator_projectiveLineNegRay, map_neg, intCast_finOne_one] using hg
  have hx0 : 0 ≤ (-(1 : Fin 1 → ℝ)) 0 := (mem_affineRayCone_iff _).1 hx
  norm_num at hx0

/-- Every cone of `projectiveLineFan` is simplicial. -/
theorem projectiveLineFan_isSimplicial :
    ∀ σ ∈ projectiveLineFan.cones, σ.IsSimplicial := fun σ hσ ↦
  (projectiveLineFan.isSimplicial_iff.1 isRegular_projectiveLineFan.isSimplicial σ hσ).isSimplicial

private theorem eq_trivial_projectiveLineFan (γ : projectiveLineFan.BoxSector) :
    γ = BoxSector.trivial projectiveLineFan := by
  ext j
  rw [BoxSector.val_trivial, Pi.zero_apply, Fin.fin_one_eq_zero j]
  obtain ⟨σ, c, _, hc01, hsum⟩ := γ.mem_box
  have hval0 : (γ.val 0 : ℝ) =
      ∑ ρ ∈ projectiveLineFan.coneRayFinset σ,
        (c ρ : ℝ) * (projectiveLineFan.rayGenerator ρ 0 : ℝ) := by
    have h0 := congrFun hsum 0
    have hi : (((Int.castAddHom ℝ).compLeft (Fin 1)) γ.val) 0 = (γ.val 0 : ℝ) := rfl
    rw [hi, Finset.sum_apply] at h0
    refine h0.trans (Finset.sum_congr rfl fun ρ _ ↦ ?_)
    rfl
  rcases (mem_projectiveLineFan_cones σ.1).1 σ.2 with hbot | hpos | hneg
  · have hempty : projectiveLineFan.coneRayFinset σ = ∅ := by
      ext ρ; simp only [Finset.notMem_empty, iff_false, mem_coneRayFinset]
      intro hle
      have h1 : ρ.toCone.1 ≤ ⊥ := hbot ▸ Subtype.coe_le_coe.2 hle
      exact Ray.toCone_ne_bot _ ρ (le_bot_iff.1 h1)
    rw [hempty, Finset.sum_empty] at hval0
    exact Int.cast_injective (α := ℝ) (by simpa using hval0)
  · have hσeq : σ = ⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩ := Subtype.ext hpos
    have hsub : projectiveLineFan.coneRayFinset σ ⊆ {projectiveLinePosRay} := by
      intro ρ hρ
      rw [Finset.mem_singleton]
      rcases eq_projectiveLinePosRay_or_negRay ρ with rfl | rfl
      · rfl
      · exfalso; apply projectiveLineNegRay_not_le_pos
        have hle := (projectiveLineFan.mem_coneRayFinset σ projectiveLineNegRay).1 hρ
        rwa [hσeq] at hle
    have h0_nn : (0 : ℝ) ≤ (γ.val 0 : ℝ) := by
      rw [hval0]
      refine Finset.sum_nonneg fun ρ hρ ↦ ?_
      rcases Finset.mem_singleton.1 (hsub hρ) with rfl
      rw [rayGenerator_projectiveLinePosRay]
      exact mul_nonneg (Rat.cast_nonneg.2 (hc01 _).1) (by norm_num)
    have h0_lt : (γ.val 0 : ℝ) < 1 := by
      rw [hval0]
      by_cases hmem : projectiveLinePosRay ∈ projectiveLineFan.coneRayFinset σ
      · have heq : projectiveLineFan.coneRayFinset σ = {projectiveLinePosRay} :=
          Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.2 hmem)
        rw [heq, Finset.sum_singleton, rayGenerator_projectiveLinePosRay]
        have hlt : (c projectiveLinePosRay : ℝ) < 1 := by
          exact_mod_cast (hc01 projectiveLinePosRay).2
        simpa using hlt
      · have hempty : projectiveLineFan.coneRayFinset σ = ∅ :=
          Finset.eq_empty_of_forall_notMem fun ρ hρ ↦
            hmem ((Finset.mem_singleton.1 (hsub hρ)) ▸ hρ)
        rw [hempty, Finset.sum_empty]; exact zero_lt_one
    have h1 : (0 : ℤ) ≤ γ.val 0 := by exact_mod_cast h0_nn
    have h2 : γ.val 0 < (1 : ℤ) := by exact_mod_cast h0_lt
    omega
  · have hσeq : σ = ⟨negativeRayCone, negativeRayCone_mem_projectiveLineFan⟩ := Subtype.ext hneg
    have hsub : projectiveLineFan.coneRayFinset σ ⊆ {projectiveLineNegRay} := by
      intro ρ hρ
      rw [Finset.mem_singleton]
      rcases eq_projectiveLinePosRay_or_negRay ρ with rfl | rfl
      · exfalso; apply projectiveLinePosRay_not_le_neg
        have hle := (projectiveLineFan.mem_coneRayFinset σ projectiveLinePosRay).1 hρ
        rwa [hσeq] at hle
      · rfl
    have h0_le : (γ.val 0 : ℝ) ≤ 0 := by
      rw [hval0]
      refine Finset.sum_nonpos fun ρ hρ ↦ ?_
      rcases Finset.mem_singleton.1 (hsub hρ) with rfl
      rw [rayGenerator_projectiveLineNegRay]
      exact mul_nonpos_of_nonneg_of_nonpos (Rat.cast_nonneg.2 (hc01 _).1) (by norm_num)
    have h0_gt : (-1 : ℝ) < (γ.val 0 : ℝ) := by
      rw [hval0]
      by_cases hmem : projectiveLineNegRay ∈ projectiveLineFan.coneRayFinset σ
      · have heq : projectiveLineFan.coneRayFinset σ = {projectiveLineNegRay} :=
          Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.2 hmem)
        rw [heq, Finset.sum_singleton, rayGenerator_projectiveLineNegRay]
        have hlt : (c projectiveLineNegRay : ℝ) < 1 := by
          exact_mod_cast (hc01 projectiveLineNegRay).2
        simp only [Pi.neg_apply, Pi.one_apply, Int.cast_neg, Int.cast_one]
        linarith
      · have hempty : projectiveLineFan.coneRayFinset σ = ∅ :=
          Finset.eq_empty_of_forall_notMem fun ρ hρ ↦
            hmem ((Finset.mem_singleton.1 (hsub hρ)) ▸ hρ)
        rw [hempty, Finset.sum_empty]; norm_num
    have h1 : γ.val 0 ≤ (0 : ℤ) := by exact_mod_cast h0_le
    have h2 : (-1 : ℤ) < γ.val 0 := by exact_mod_cast h0_gt
    omega

private lemma evalPowerSeriesOrbifold_untwistedTodd_of_sq_zero
    {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    {x : Φ.SectorCohomology hsim γ} (hx : IsNilpotent x) (hsq : x ^ 2 = 0) :
    Φ.evalPowerSeriesOrbifold hsim γ x hx untwistedToddSeries = 1 + (1 / 2 : ℂ) • x := by
  rw [Φ.evalPowerSeriesOrbifold_eq_trunc hsim γ x hx untwistedToddSeries hsq,
    Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, untwistedToddSeries_def]
  have hc0 : PowerSeries.coeff 0 (bernoulli'PowerSeries ℂ) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.constantCoeff_bernoulli'PowerSeries]
  have hc1 : PowerSeries.coeff 1 (bernoulli'PowerSeries ℂ) = 1 / 2 := by
    rw [TauCeti.coeff_one_bernoulli'PowerSeries]
    norm_num
  rw [hc0, hc1, pow_zero, pow_one, mul_one, map_one, Algebra.smul_def]

/-- Concrete witness on `projectiveLineFan` verifying all assertions of
`\label{prop:toric-gamma-todd-reflection}` item (iv) in `Toric.tex`:
- `BoxSector` has `γ₀ := BoxSector.trivial projectiveLineFan` as its unique element;
- `D_{ρ_+} = D_{ρ_-}`, `D_{ρ_+} ^ 2 = 0`, and `D_{ρ_+} ≠ 0` in `H_0`;
- `∫_0 F_{ρ_+} = 1` and `∫_0 F_{⊥} = 0`;
- `Td(0) = 1 + D_{ρ_+}` and `χ(1, F_{⊥}) = 1`. -/
theorem projectiveLineFan_cohomology_witness :
    let hsim := projectiveLineFan_isSimplicial
    let γ₀ := BoxSector.trivial projectiveLineFan
    let botC : projectiveLineFan.SectorInteriorCone hsim γ₀ :=
      ⟨⟨⊥, projectiveLineFan.bot_mem affineRayCone_mem_projectiveLineFan⟩,
        Subtype.coe_le_coe.1 (by rw [BoxSector.minCone_trivial]),
        isComplete_projectiveLineFan.isInteriorCone _⟩
    let posC : projectiveLineFan.SectorInteriorCone hsim γ₀ :=
      ⟨⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩,
        Subtype.coe_le_coe.1 (by rw [BoxSector.minCone_trivial]; exact bot_le),
        isComplete_projectiveLineFan.isInteriorCone _⟩
    let Dp := projectiveLineFan.orbifoldDivisorClass hsim γ₀ projectiveLinePosRay
    let Dm := projectiveLineFan.orbifoldDivisorClass hsim γ₀ projectiveLineNegRay
    (∀ γ : projectiveLineFan.BoxSector, γ = γ₀) ∧
    Dp = Dm ∧
    Dp ^ 2 = 0 ∧
    Dp ≠ 0 ∧
    projectiveLineFan.orbifoldIntegral hsim γ₀
      (projectiveLineFan.compactSectorGen hsim γ₀ posC) = 1 ∧
    projectiveLineFan.orbifoldIntegral hsim γ₀
      (projectiveLineFan.compactSectorGen hsim γ₀ botC) = 0 ∧
    projectiveLineFan.orbifoldToddClass hsim γ₀ = 1 + Dp ∧
    (let _ := @Fintype.ofFinite projectiveLineFan.BoxSector
       (projectiveLineFan.finite_boxSector hsim)
     let _ := Classical.decEq projectiveLineFan.BoxSector
     projectiveLineFan.orbifoldEulerPairing hsim
       (∑ γ : projectiveLineFan.BoxSector,
         DirectSum.of (fun δ : projectiveLineFan.BoxSector ↦
           projectiveLineFan.SectorCohomology hsim δ) γ 1)
       (DirectSum.of (fun δ : projectiveLineFan.BoxSector ↦
           projectiveLineFan.CompactSectorCohomology hsim δ) γ₀
         (projectiveLineFan.compactSectorGen hsim γ₀ botC)) = 1) := by
  classical
  dsimp only
  set hsim := projectiveLineFan_isSimplicial
  set γ₀ := BoxSector.trivial projectiveLineFan
  let botC : projectiveLineFan.SectorInteriorCone hsim γ₀ :=
    ⟨⟨⊥, projectiveLineFan.bot_mem affineRayCone_mem_projectiveLineFan⟩,
      Subtype.coe_le_coe.1 (by rw [BoxSector.minCone_trivial]),
      isComplete_projectiveLineFan.isInteriorCone _⟩
  let posC : projectiveLineFan.SectorInteriorCone hsim γ₀ :=
    ⟨⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩,
      Subtype.coe_le_coe.1 (by rw [BoxSector.minCone_trivial]; exact bot_le),
      isComplete_projectiveLineFan.isInteriorCone _⟩
  set Dp := projectiveLineFan.orbifoldDivisorClass hsim γ₀ projectiveLinePosRay
  set Dm := projectiveLineFan.orbifoldDivisorClass hsim γ₀ projectiveLineNegRay
  let _ : Fintype projectiveLineFan.Ray := Fintype.ofFinite projectiveLineFan.Ray
  have huniq : ∀ γ : projectiveLineFan.BoxSector, γ = γ₀ := eq_trivial_projectiveLineFan
  have hmin : γ₀.minCone hsim = botC.1 :=
    Subtype.ext (BoxSector.minCone_trivial projectiveLineFan hsim)
  have hbot_rays : projectiveLineFan.coneRayFinset botC.1 = ∅ := by
    ext ρ
    simp only [projectiveLineFan.mem_coneRayFinset, Finset.notMem_empty, iff_false]
    intro hle
    have h1 : ρ.toCone.1 ≤ ⊥ := Subtype.coe_le_coe.2 hle
    exact Ray.toCone_ne_bot projectiveLineFan ρ (le_bot_iff.1 h1)
  have hstar_bot : ∀ ρ : projectiveLineFan.Ray,
      ρ ∈ projectiveLineFan.starLinkRays (γ₀.minCone hsim) := fun ρ ↦ by
    rw [projectiveLineFan.mem_starLinkRays, hmin]
    refine ⟨?_, ?_⟩
    · rw [projectiveLineFan.mem_starRays]
      exact ⟨ρ.toCone, Subtype.coe_le_coe.1 bot_le, le_rfl⟩
    · rw [hbot_rays]; exact Finset.notMem_empty ρ
  have huniv_ray : (Finset.univ : Finset projectiveLineFan.Ray) =
      {projectiveLinePosRay, projectiveLineNegRay} := by
    ext ρ
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun _ ↦ eq_projectiveLinePosRay_or_negRay ρ, fun _ ↦ Finset.mem_univ ρ⟩
  let μ : (Fin 1 → ℤ) →+ ℤ := ((Pi.basisFun ℤ (Fin 1)).coord 0).toAddMonoidHom
  have hDp_eq_Dm : Dp = Dm := by
    have hlin := projectiveLineFan.orbifoldDivisorLinearRel hsim γ₀ μ
    have hlin' : ∑ ρ : projectiveLineFan.Ray,
        (μ (projectiveLineFan.rayGenerator ρ) : ℂ) •
          projectiveLineFan.orbifoldDivisorClass hsim γ₀ ρ = 0 := hlin
    rw [huniv_ray, Finset.sum_pair projectiveLinePosRay_ne_negRay] at hlin'
    have hμp : μ (projectiveLineFan.rayGenerator projectiveLinePosRay) = 1 := by
      rw [rayGenerator_projectiveLinePosRay]; simp [μ, Module.Basis.coord_apply]
    have hμm : μ (projectiveLineFan.rayGenerator projectiveLineNegRay) = -1 := by
      rw [rayGenerator_projectiveLineNegRay]; simp [μ, Module.Basis.coord_apply]
    rw [hμp, hμm] at hlin'
    simp only [Int.cast_one, one_smul, Int.cast_neg, neg_one_smul] at hlin'
    exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
  have hDp_Dm_zero : Dp * Dm = 0 := by
    let pRay : projectiveLineFan.sectorLinkRays hsim γ₀ := ⟨projectiveLinePosRay, hstar_bot _⟩
    let nRay : projectiveLineFan.sectorLinkRays hsim γ₀ := ⟨projectiveLineNegRay, hstar_bot _⟩
    let J : Finset (projectiveLineFan.sectorLinkRays hsim γ₀) := {pRay, nRay}
    have hp_ne : pRay ≠ nRay := fun h ↦
      projectiveLinePosRay_ne_negRay (congrArg Subtype.val h)
    have hnot : ¬ ∃ σ ∈ projectiveLineFan.starCones (γ₀.minCone hsim),
        ∀ ρ ∈ J, ρ.1 ∈ projectiveLineFan.coneRayFinset σ := by
      rintro ⟨σ, _, hσ⟩
      have hpσ := (projectiveLineFan.mem_coneRayFinset σ projectiveLinePosRay).1
        (hσ pRay (Finset.mem_insert_self _ _))
      have hnσ := (projectiveLineFan.mem_coneRayFinset σ projectiveLineNegRay).1
        (hσ nRay (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rcases (mem_projectiveLineFan_cones σ.1).1 σ.2 with hbot | hpos | hneg
      · have h1 : projectiveLinePosRay.toCone.1 ≤ ⊥ := hbot ▸ Subtype.coe_le_coe.2 hpσ
        exact Ray.toCone_ne_bot projectiveLineFan projectiveLinePosRay (le_bot_iff.1 h1)
      · have hσeq : σ = ⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩ := Subtype.ext hpos
        rw [hσeq] at hnσ
        exact projectiveLineNegRay_not_le_pos hnσ
      · have hσeq : σ = ⟨negativeRayCone, negativeRayCone_mem_projectiveLineFan⟩ := Subtype.ext hneg
        rw [hσeq] at hpσ
        exact projectiveLinePosRay_not_le_neg hpσ
    have hprod := projectiveLineFan.prod_sectorLinkDivisor_eq_zero_of_not_star hsim γ₀ hnot
    rw [Finset.prod_pair hp_ne] at hprod
    have h1 := projectiveLineFan.orbifoldDivisorClass_of_mem_starLinkRays hsim γ₀ pRay
    have h2 := projectiveLineFan.orbifoldDivisorClass_of_mem_starLinkRays hsim γ₀ nRay
    change projectiveLineFan.orbifoldDivisorClass hsim γ₀ pRay.1 *
      projectiveLineFan.orbifoldDivisorClass hsim γ₀ nRay.1 = 0
    rw [h1, h2]
    exact hprod
  have hDp_sq : Dp ^ 2 = 0 := by rw [sq, hDp_eq_Dm]; exact (hDp_eq_Dm ▸ hDp_Dm_zero)
  have hpos_rays : projectiveLineFan.coneRayFinset posC.1 = {projectiveLinePosRay} := by
    ext ρ
    simp only [projectiveLineFan.mem_coneRayFinset, Finset.mem_singleton]
    constructor
    · intro hle
      rcases eq_projectiveLinePosRay_or_negRay ρ with rfl | rfl
      · rfl
      · exact (projectiveLineNegRay_not_le_pos hle).elim
    · rintro rfl
      have hpos_eq : projectiveLinePosRay.toCone = posC.1 := by
        apply Subtype.ext
        rcases (mem_projectiveLineFan_cones projectiveLinePosRay.toCone.1).1
            projectiveLinePosRay.toCone.2 with hbot | hpos | hneg
        · exact (Ray.toCone_ne_bot projectiveLineFan projectiveLinePosRay hbot).elim
        · exact hpos
        · exfalso; apply projectiveLinePosRay_not_le_neg
          exact Subtype.coe_le_coe.1 (le_of_eq hneg)
      exact le_of_eq hpos_eq
  have hpos_card : (projectiveLineFan.coneRayFinset posC.1).card =
      Module.finrank ℝ (Fin 1 → ℝ) := by
    rw [hpos_rays, Finset.card_singleton, Module.finrank_fin_fun]
  have hbot_card : (projectiveLineFan.coneRayFinset botC.1).card = 0 := by
    rw [hbot_rays, Finset.card_empty]
  have hbox_bot : projectiveLineFan.coneBoxCard (γ₀.minCone hsim) = 1 := by
    rw [projectiveLineFan.coneBoxCard_def]
    have _ : Subsingleton {x : Fin 1 → ℤ //
        projectiveLineFan.MemConeBox (γ₀.minCone hsim) x} := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      obtain ⟨ca, _, _, ha⟩ := a.2
      obtain ⟨cb, _, _, hb⟩ := b.2
      have hempty : projectiveLineFan.coneRayFinset (γ₀.minCone hsim) = ∅ := by rwa [hmin]
      rw [hempty, Finset.sum_empty] at ha hb
      ext j
      have h1 : (a.1 j : ℝ) = 0 := congrFun ha j
      have h2 : (b.1 j : ℝ) = 0 := congrFun hb j
      exact Int.cast_injective (α := ℝ) (h1.trans h2.symm)
    have _ : Nonempty {x : Fin 1 → ℤ // projectiveLineFan.MemConeBox (γ₀.minCone hsim) x} :=
      ⟨⟨0, projectiveLineFan.zero_memConeBox _⟩⟩
    exact Nat.card_unique
  have hvol_pos : projectiveLineFan.quotientConeVol (γ₀.minCone hsim) posC.1 = 1 := by
    have hmul := projectiveLineFan.quotientConeVol_mul_coneBoxCard hsim posC.2.1 hpos_card
    have hcm : coneMultiplicity projectiveLineFan.lattice
        (projectiveLineFan.isToricCone posC.1.2) = 1 :=
      isRegularCone_affineRayCone.coneMultiplicity_eq_one projectiveLineFan.lattice
    rw [hbox_bot, mul_one, hcm] at hmul
    exact hmul
  have hint_pos : projectiveLineFan.orbifoldIntegral hsim γ₀
      (projectiveLineFan.compactSectorGen hsim γ₀ posC) = 1 := by
    rw [projectiveLineFan.orbifoldIntegral_compactSectorGen hsim γ₀ posC,
      ite_eq_left hpos_card, hvol_pos]
    simp
  have hint_bot : projectiveLineFan.orbifoldIntegral hsim γ₀
      (projectiveLineFan.compactSectorGen hsim γ₀ botC) = 0 := by
    rw [projectiveLineFan.orbifoldIntegral_compactSectorGen hsim γ₀ botC,
      ite_eq_right (by rw [hbot_card, Module.finrank_fin_fun]; exact zero_ne_one)]
  have hDp_smul : Dp • projectiveLineFan.compactSectorGen hsim γ₀ botC =
      projectiveLineFan.compactSectorGen hsim γ₀ posC := by
    refine projectiveLineFan.orbifoldDivisorClass_smul_compactSectorGen_eq hsim γ₀ ?_ ?_
    · rw [hbot_rays]; simp
    · rw [hpos_rays, hbot_rays]; simp
  have hDp_ne : Dp ≠ 0 := by
    intro h0
    have h1 : projectiveLineFan.orbifoldIntegral hsim γ₀
        (Dp • projectiveLineFan.compactSectorGen hsim γ₀ botC) = 1 := by
      rw [hDp_smul]; exact hint_pos
    rw [h0, zero_smul (projectiveLineFan.SectorCohomology hsim γ₀), map_zero] at h1
    exact zero_ne_one h1
  have hTodd : projectiveLineFan.orbifoldToddClass hsim γ₀ = 1 + Dp := by
    rw [projectiveLineFan.orbifoldToddClass_def]
    have hcone_false : ∀ ρ : projectiveLineFan.Ray,
        ρ ∉ projectiveLineFan.coneRayFinset (γ₀.minCone hsim) := by
      intro ρ; rw [hmin, hbot_rays]; exact Finset.notMem_empty ρ
    have hprod_eq : (let _ := Fintype.ofFinite projectiveLineFan.Ray
        ∏ ρ : projectiveLineFan.Ray,
          if hcone : ρ ∈ projectiveLineFan.coneRayFinset (γ₀.minCone hsim) then
            projectiveLineFan.evalPowerSeriesOrbifold hsim γ₀
              (projectiveLineFan.orbifoldDivisorClass hsim γ₀ ρ)
              (projectiveLineFan.isNilpotent_orbifoldDivisorClass hsim γ₀ ρ)
              (twistedToddSeries (Rat.cast_pos.2 (γ₀.coord_mem_Ioo_of_mem hsim hcone).1)
                ((Rat.cast_lt.2 (γ₀.coord_mem_Ioo_of_mem hsim hcone).2).trans_eq Rat.cast_one))
          else if ρ ∈ projectiveLineFan.starLinkRays (γ₀.minCone hsim) then
            projectiveLineFan.evalPowerSeriesOrbifold hsim γ₀
              (projectiveLineFan.orbifoldDivisorClass hsim γ₀ ρ)
              (projectiveLineFan.isNilpotent_orbifoldDivisorClass hsim γ₀ ρ)
              untwistedToddSeries
          else 1) =
        ∏ ρ : projectiveLineFan.Ray,
          projectiveLineFan.evalPowerSeriesOrbifold hsim γ₀
            (projectiveLineFan.orbifoldDivisorClass hsim γ₀ ρ)
            (projectiveLineFan.isNilpotent_orbifoldDivisorClass hsim γ₀ ρ) untwistedToddSeries := by
      dsimp only
      refine Finset.prod_congr ?_ fun ρ _ ↦ ?_
      · rw [Subsingleton.elim (Fintype.ofFinite projectiveLineFan.Ray)
          ‹Fintype projectiveLineFan.Ray›]
      · rw [dite_eq_right (hcone_false ρ), ite_eq_left (hstar_bot ρ)]
    rw [hprod_eq, huniv_ray, Finset.prod_pair projectiveLinePosRay_ne_negRay]
    have h1 := evalPowerSeriesOrbifold_untwistedTodd_of_sq_zero projectiveLineFan hsim γ₀
      (projectiveLineFan.isNilpotent_orbifoldDivisorClass hsim γ₀ projectiveLinePosRay) hDp_sq
    have h2 := evalPowerSeriesOrbifold_untwistedTodd_of_sq_zero projectiveLineFan hsim γ₀
      (projectiveLineFan.isNilpotent_orbifoldDivisorClass hsim γ₀ projectiveLineNegRay)
      (show Dm ^ 2 = 0 by rw [← hDp_eq_Dm]; exact hDp_sq)
    change (projectiveLineFan.evalPowerSeriesOrbifold hsim γ₀ Dp _ untwistedToddSeries) *
        (projectiveLineFan.evalPowerSeriesOrbifold hsim γ₀ Dm _ untwistedToddSeries) = 1 + Dp
    rw [h1, h2]
    change (1 + (1 / 2 : ℂ) • Dp) * (1 + (1 / 2 : ℂ) • Dm) = 1 + Dp
    rw [← hDp_eq_Dm]
    have hsq_half : ((1 / 2 : ℂ) • Dp) * ((1 / 2 : ℂ) • Dp) = 0 := by
      rw [Algebra.smul_def, show (algebraMap ℂ (projectiveLineFan.SectorCohomology hsim γ₀)
            (1 / 2 : ℂ) * Dp) *
          (algebraMap ℂ (projectiveLineFan.SectorCohomology hsim γ₀) (1 / 2 : ℂ) * Dp) =
          (algebraMap ℂ _ (1 / 2 : ℂ) ^ 2) * Dp ^ 2 by ring, hDp_sq, mul_zero]
    calc (1 + (1 / 2 : ℂ) • Dp) * (1 + (1 / 2 : ℂ) • Dp)
        = 1 + ((1 / 2 : ℂ) • Dp + (1 / 2 : ℂ) • Dp) +
            ((1 / 2 : ℂ) • Dp) * ((1 / 2 : ℂ) • Dp) := by ring
      _ = 1 + Dp := by rw [hsq_half, add_zero, ← add_smul]; norm_num
  refine ⟨huniq, hDp_eq_Dm, hDp_sq, hDp_ne, hint_pos, hint_bot, hTodd, ?_⟩
  let _ : Fintype projectiveLineFan.BoxSector :=
    @Fintype.ofFinite projectiveLineFan.BoxSector (projectiveLineFan.finite_boxSector hsim)
  let _ : DecidableEq projectiveLineFan.BoxSector :=
    Classical.decEq projectiveLineFan.BoxSector
  change projectiveLineFan.orbifoldEulerPairing hsim _ _ = 1
  rw [projectiveLineFan.orbifoldEulerPairing_one hsim]
  have huniv_box : (Finset.univ : Finset projectiveLineFan.BoxSector) = {γ₀} := by
    ext γ
    simp only [Finset.mem_singleton]
    exact ⟨fun _ ↦ huniq γ, fun _ ↦ Finset.mem_univ γ⟩
  rw [huniv_box, Finset.sum_singleton, DirectSum.of_eq_same, hbox_bot]
  simp only [Nat.cast_one, inv_one, one_mul, hTodd, add_smul, one_smul, map_add]
  change projectiveLineFan.orbifoldIntegral hsim γ₀
      (projectiveLineFan.compactSectorGen hsim γ₀ botC) +
    projectiveLineFan.orbifoldIntegral hsim γ₀
      (Dp • projectiveLineFan.compactSectorGen hsim γ₀ botC) = 1
  rw [hint_bot, hDp_smul, hint_pos, zero_add]

end ProjectiveLineWitness

section SingularConeWitness

instance instNonemptyDivisorSingularCones : Nonempty divisorSingularFan.cones :=
  ⟨divisorSingularTopCone⟩

/-- Every cone of `divisorSingularFan` is simplicial. -/
theorem divisorSingularFan_isSimplicial :
    ∀ σ ∈ divisorSingularFan.cones, σ.IsSimplicial := fun σ hσ ↦
  (divisorSingularFan.isSimplicial_iff.1
    (Fan.isSimplicial_ofCone (isIntegralLattice_intCast 2)
      ⟨isToricCone_divisorSingularCone, isSimplicial_divisorSingularCone⟩) σ hσ).isSimplicial

/-- Concrete non-vacuity witness for genuinely twisted sectors on the singular cone
`σ₂ = cone{(2, -1), (0, 1)}` (`divisorSingularFan`): `coneBoxCard divisorSingularTopCone = 2`, and
the lattice point `(1, 0)` defines a nontrivial self-dual twisted sector `γ₁` with minimal cone
`divisorSingularTopCone` and barycentric box coordinates `(1/2, 1/2)`. -/
theorem divisorSingularFan_twistedSector_witness :
    let hsim := divisorSingularFan_isSimplicial
    ∃ γ₁ : divisorSingularFan.BoxSector,
      γ₁ ≠ BoxSector.trivial divisorSingularFan ∧
      γ₁.dual hsim = γ₁ ∧
      γ₁.minCone hsim = divisorSingularTopCone ∧
      γ₁.coord hsim divisorSingularFstRay = 1 / 2 ∧
      γ₁.coord hsim divisorSingularSndRay = 1 / 2 ∧
      divisorSingularFan.coneBoxCard divisorSingularTopCone = 2 := by
  classical
  dsimp only
  set hsim := divisorSingularFan_isSimplicial
  let e₀ : Fin 2 → ℤ := fun j ↦ if j = 0 then 1 else 0
  have hrays : divisorSingularFan.coneRayFinset divisorSingularTopCone =
      {divisorSingularFstRay, divisorSingularSndRay} := by
    ext ρ
    simp only [divisorSingularFan.mem_coneRayFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun _ ↦ eq_divisorSingularFstRay_or_sndRay ρ, ?_⟩
    rintro (rfl | rfl)
    · exact divisorSingularFstRay_le_topCone
    · exact divisorSingularSndRay_le_topCone
  have hsum_e₀ : ((Int.castAddHom ℝ).compLeft (Fin 2)) e₀ =
      ∑ ρ ∈ divisorSingularFan.coneRayFinset divisorSingularTopCone,
        ((1 / 2 : ℚ) : ℝ) •
          ((Int.castAddHom ℝ).compLeft (Fin 2)) (divisorSingularFan.rayGenerator ρ) := by
    rw [hrays, Finset.sum_pair divisorSingularFstRay_ne_sndRay,
      rayGenerator_divisorSingularFstRay, rayGenerator_divisorSingularSndRay]
    ext j
    change (e₀ j : ℝ) = ((1 / 2 : ℚ) : ℝ) * (divisorSingularVec 0 j : ℝ) +
      ((1 / 2 : ℚ) : ℝ) * (divisorSingularVec 1 j : ℝ)
    fin_cases j
    · simp [e₀, divisorSingularVec_zero, divisorSingularVec_one]
    · simp [e₀, divisorSingularVec_zero, divisorSingularVec_one]
  have hmem_e₀ : divisorSingularFan.MemConeBox divisorSingularTopCone e₀ := by
    refine ⟨fun _ ↦ 1 / 2, fun ρ hρ ↦ ?_, fun _ ↦ ⟨by norm_num, by norm_num⟩, hsum_e₀⟩
    exfalso
    apply hρ
    rw [hrays, Finset.mem_insert, Finset.mem_singleton]
    exact eq_divisorSingularFstRay_or_sndRay ρ
  let γ₁ : divisorSingularFan.BoxSector := ⟨e₀, ⟨divisorSingularTopCone, hmem_e₀⟩⟩
  have hne_triv : γ₁ ≠ BoxSector.trivial divisorSingularFan := fun h ↦ by
    have h0 : γ₁.val 0 = (BoxSector.trivial divisorSingularFan).val 0 :=
      congrFun (congrArg BoxSector.val h) 0
    rw [BoxSector.val_trivial] at h0
    exact one_ne_zero h0
  have hmin : γ₁.minCone hsim = divisorSingularTopCone :=
    γ₁.minCone_eq_of_pos_sum hsim (c := fun _ ↦ 1 / 2)
      (fun ρ hρ ↦ by
        exfalso; apply hρ
        rw [hrays, Finset.mem_insert, Finset.mem_singleton]
        exact eq_divisorSingularFstRay_or_sndRay ρ)
      (fun _ _ ↦ by norm_num) hsum_e₀
  have hcoord : γ₁.coord hsim = fun _ ↦ (1 / 2 : ℚ) :=
    (γ₁.eq_coord_of_sum hsim (σ := divisorSingularTopCone)
      (fun ρ hρ ↦ by
        exfalso; apply hρ
        rw [hrays, Finset.mem_insert, Finset.mem_singleton]
        exact eq_divisorSingularFstRay_or_sndRay ρ)
      (fun _ ↦ by norm_num) hsum_e₀).symm
  have hdual : γ₁.dual hsim = γ₁ := by
    ext j
    rw [BoxSector.val_dual, hmin, hrays, Finset.sum_pair divisorSingularFstRay_ne_sndRay,
      rayGenerator_divisorSingularFstRay, rayGenerator_divisorSingularSndRay]
    change divisorSingularVec 0 j + divisorSingularVec 1 j - e₀ j = e₀ j
    fin_cases j <;> simp [e₀, divisorSingularVec_zero, divisorSingularVec_one]
  have hcard : divisorSingularFan.coneBoxCard divisorSingularTopCone = 2 := by
    rw [divisorSingularFan.coneBoxCard_def]
    let z₀ : {x : Fin 2 → ℤ // divisorSingularFan.MemConeBox divisorSingularTopCone x} :=
      ⟨0, divisorSingularFan.zero_memConeBox _⟩
    let z₁ : {x : Fin 2 → ℤ // divisorSingularFan.MemConeBox divisorSingularTopCone x} :=
      ⟨e₀, hmem_e₀⟩
    have hz_ne : z₀ ≠ z₁ := fun h ↦ by
      have h0 : z₀.1 0 = z₁.1 0 := congrFun (congrArg Subtype.val h) 0
      exact zero_ne_one h0
    have hall : ∀ w : {x : Fin 2 → ℤ // divisorSingularFan.MemConeBox divisorSingularTopCone x},
        w = z₀ ∨ w = z₁ := fun w ↦ by
      obtain ⟨c, _, hc01, hw⟩ := w.2
      rw [hrays, Finset.sum_pair divisorSingularFstRay_ne_sndRay,
        rayGenerator_divisorSingularFstRay, rayGenerator_divisorSingularSndRay] at hw
      have hw0 : (w.1 0 : ℝ) = (c divisorSingularFstRay : ℝ) * 2 := by
        have h := congrFun hw 0
        change (w.1 0 : ℝ) = (c divisorSingularFstRay : ℝ) * (divisorSingularVec 0 0 : ℝ) +
          (c divisorSingularSndRay : ℝ) * (divisorSingularVec 1 0 : ℝ) at h
        rw [divisorSingularVec_zero, divisorSingularVec_one] at h
        simpa using h
      have hw1 : (w.1 1 : ℝ) =
          (c divisorSingularFstRay : ℝ) * (-1) + (c divisorSingularSndRay : ℝ) * 1 := by
        have h := congrFun hw 1
        change (w.1 1 : ℝ) = (c divisorSingularFstRay : ℝ) * (divisorSingularVec 0 1 : ℝ) +
          (c divisorSingularSndRay : ℝ) * (divisorSingularVec 1 1 : ℝ) at h
        rw [divisorSingularVec_zero, divisorSingularVec_one] at h
        simpa using h
      have hc0_nn : (0 : ℝ) ≤ (c divisorSingularFstRay : ℝ) := Rat.cast_nonneg.2 (hc01 _).1
      have hc0_lt : (c divisorSingularFstRay : ℝ) < 1 := by exact_mod_cast (hc01 _).2
      have hc1_nn : (0 : ℝ) ≤ (c divisorSingularSndRay : ℝ) := Rat.cast_nonneg.2 (hc01 _).1
      have hc1_lt : (c divisorSingularSndRay : ℝ) < 1 := by exact_mod_cast (hc01 _).2
      have hw0_r0 : (0 : ℝ) ≤ (w.1 0 : ℝ) := by linarith
      have hw0_r2 : (w.1 0 : ℝ) < (2 : ℝ) := by linarith
      have hw1_rm1 : (-1 : ℝ) < (w.1 1 : ℝ) := by linarith
      have hw1_r1 : (w.1 1 : ℝ) < (1 : ℝ) := by linarith
      have hw0_nn : (0 : ℤ) ≤ w.1 0 := by exact_mod_cast hw0_r0
      have hw0_lt : w.1 0 < (2 : ℤ) := by exact_mod_cast hw0_r2
      have hw1_gt : (-1 : ℤ) < w.1 1 := by exact_mod_cast hw1_rm1
      have hw1_lt : w.1 1 < (1 : ℤ) := by exact_mod_cast hw1_r1
      have hw1_eq : w.1 1 = 0 := by omega
      have hw0_or : w.1 0 = 0 ∨ w.1 0 = 1 := by omega
      rcases hw0_or with h0 | h1
      · left; apply Subtype.ext; ext j; fin_cases j
        · exact h0
        · exact hw1_eq
      · right; apply Subtype.ext; ext j; fin_cases j
        · exact h1
        · exact hw1_eq
    let eqv : Fin 2 ≃ {x : Fin 2 → ℤ // divisorSingularFan.MemConeBox divisorSingularTopCone x} :=
      Equiv.ofBijective (fun k ↦ if k = 0 then z₀ else z₁) ⟨fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · rfl
        · exact (hz_ne hab).elim
        · exact (hz_ne hab.symm).elim
        · rfl, fun w ↦ by
        rcases hall w with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩⟩
    rw [← Nat.card_congr eqv, Nat.card_fin]
  exact ⟨γ₁, hne_triv, hdual, hmin, congrFun hcoord _, congrFun hcoord _, hcard⟩

end SingularConeWitness

end TauCeti.Toric.Fan
