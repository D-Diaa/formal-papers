module

public import PaperLib.Analysis.Kakeya.DirSeparation
public import PaperLib.Analysis.Kakeya.Multiscale

/-!
# Wang–Zahl 3D Convex-Wolff Kakeya Consequences and Sharpness Witnesses

This module derives standard consequences of the three-dimensional convex-Wolff Kakeya property
`MeasureTheory.HasConvexWolffKakeyaAt 3` (announced by Wang and Zahl in 2025) under standard Lean
axioms, including the three-dimensional Kakeya volume conjecture (`KakeyaVolumeConjectureAt 3`),
vanishing of `kakeyaCriticalBeta 3`, and convex-Frostman bounds, and proves unconditional
base-case and hypothesis-sharpness results.

## Main declarations

- **Consequences of `HasConvexWolffKakeyaAt 3`**:
  `MeasureTheory.kakeyaVolumeConjectureAt_three_of_convexWolff`,
  `MeasureTheory.kakeyaCriticalBeta_three_eq_zero_of_convexWolff`,
  `MeasureTheory.typicalMultiplicity_three_le_of_isConvexFrostman_of_convexWolff`,
  `MeasureTheory.typicalMultiplicity_three_le_of_le_of_convexWolff`,
  `MeasureTheory.unionTubeSet_three_volume_ge_of_convexWolff`.
- **Standard-axiom base cases & sharpness witnesses**:
  `MeasureTheory.not_hasConvexWolffKakeyaAt_three_without_rpow_loss`,
  `MeasureTheory.hasConvexWolffKakeyaAt_le_two`,
  `MeasureTheory.not_kakeyaVolumeConjectureAt_three_without_dirSine`,
  `MeasureTheory.wangZahl_three_joint_hypothesis_witness`.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

/-! ### 1. Conditional consequences of `HasConvexWolffKakeyaAt 3` -/

section WangZahlCorollaries

/-- Resolution of the three-dimensional Kakeya volume conjecture (`KakeyaVolumeConjectureAt 3`)
as a direct consequence of `HasConvexWolffKakeyaAt 3` and
`MeasureTheory.kakeyaVolumeConjectureAt_of_hasConvexWolffKakeyaAt`. -/
theorem kakeyaVolumeConjectureAt_three_of_convexWolff (h : HasConvexWolffKakeyaAt 3) :
    KakeyaVolumeConjectureAt 3 :=
  kakeyaVolumeConjectureAt_of_hasConvexWolffKakeyaAt h

/-- Vanishing of the three-dimensional critical convex-Wolff exponent `kakeyaCriticalBeta 3 = 0`
as an immediate consequence of `HasConvexWolffKakeyaAt 3`. -/
theorem kakeyaCriticalBeta_three_eq_zero_of_convexWolff (h : HasConvexWolffKakeyaAt 3) :
    kakeyaCriticalBeta 3 = 0 :=
  (kakeyaCriticalBeta_eq_zero_iff (by norm_num)).mpr h

/-- Convex-Frostman formulation in `ℝ³` under `HasConvexWolffKakeyaAt 3`: for every `ε > 0`, any
finite `(δ, 1)`-tube family `𝕋` satisfying the convex Frostman bound `M` on a convex set `S ⊆ ℝ³`
obeys `typicalMultiplicity 𝕋 EuclideanTube.toSet ≤ C * δ ^ (-ε) * M`. -/
theorem typicalMultiplicity_three_le_of_isConvexFrostman_of_convexWolff
    (h : HasConvexWolffKakeyaAt 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ 𝕋 : Finset (EuclideanTube 3),
      (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
      ∀ S : Set (EuclideanSpace ℝ (Fin 3)), ∀ M : ℝ,
        IsConvexFrostman 𝕋 EuclideanTube.toSet S M →
        typicalMultiplicity 𝕋 EuclideanTube.toSet ≤ C * δ ^ (-ε) * M :=
  (hasConvexWolffKakeyaAt_iff_isConvexFrostman 3).mp h ε hε

/-- Bounded-density formulation in `ℝ³` under `HasConvexWolffKakeyaAt 3`: when
`maxConvexDensity 𝕋 EuclideanTube.toSet ≤ M`, one has
`typicalMultiplicity 𝕋 EuclideanTube.toSet ≤ C * δ ^ (-ε) * M`. -/
theorem typicalMultiplicity_three_le_of_le_of_convexWolff
    (h : HasConvexWolffKakeyaAt 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ 𝕋 : Finset (EuclideanTube 3),
      (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
      ∀ M : ℝ, maxConvexDensity 𝕋 EuclideanTube.toSet ≤ M →
        typicalMultiplicity 𝕋 EuclideanTube.toSet ≤ C * δ ^ (-ε) * M :=
  h.typicalMultiplicity_le_of_le hε

/-- Volume lower bound for projectively `δ`-separated `δ`-tubes in `ℝ³` under
`HasConvexWolffKakeyaAt 3`: if `𝕋` has at least `c₀ * δ ^ (-2 : ℝ)` tubes with pairwise
`δ ≤ Metric.dirSine T₁.dir T₂.dir`, then
`c * δ ^ ε ≤ volume.real (unionTubeSet 𝕋 EuclideanTube.toSet)`. -/
theorem unionTubeSet_three_volume_ge_of_convexWolff
    (h : HasConvexWolffKakeyaAt 3) {ε c₀ : ℝ} (hε : 0 < ε) (hc₀ : 0 < c₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ 𝕋 : Finset (EuclideanTube 3),
      (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
      (𝕋 : Set (EuclideanTube 3)).Pairwise (fun T₁ T₂ ↦ δ ≤ Metric.dirSine T₁.dir T₂.dir) →
      c₀ * δ ^ (-2 : ℝ) ≤ (𝕋.card : ℝ) →
      c * δ ^ ε ≤ volume.real (unionTubeSet 𝕋 EuclideanTube.toSet) := by
  obtain ⟨c, hc, hbd⟩ := kakeyaVolumeConjectureAt_three_of_convexWolff h ε hε c₀ hc₀
  refine ⟨c, hc, fun δ hδ hδ1 𝕋 h𝕋 hsep hcard ↦ hbd δ hδ hδ1 𝕋 h𝕋 hsep ?_⟩
  simpa only [Nat.cast_ofNat, show -((3 : ℝ) - 1) = (-2 : ℝ) by norm_num] using hcard

end WangZahlCorollaries

/-! ### 3. Unconditional standard-axiom base cases and sharpness witnesses -/

section BaseCasesAndSharpness

/-- **Unconditional base cases (`n ≤ 2`)**: `HasConvexWolffKakeyaAt n` and
`KakeyaVolumeConjectureAt n` hold in Lean with standard axioms whenever `n ≤ 2`. -/
theorem hasConvexWolffKakeyaAt_le_two {n : ℕ} (hn : n ≤ 2) :
    HasConvexWolffKakeyaAt n ∧ KakeyaVolumeConjectureAt n := by
  have hcw : HasConvexWolffKakeyaAt n := by
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hasConvexWolffKakeyaAt_zero
    · exact hasConvexWolffKakeyaAt_one
    · exact hasConvexWolffKakeyaAt_two
  exact ⟨hcw, kakeyaVolumeConjectureAt_of_hasConvexWolffKakeyaAt hcw⟩

/-- **Sharpness #1 (necessity of the `δ ^ (-ε)` loss in `HasConvexWolffKakeyaAt 3`)**:
for any constant `C > 0` and any exponent `ε < 0`, the bound
`typicalMultiplicity 𝕋 ≤ C * δ ^ (-ε) * maxConvexDensity 𝕋` fails in `ℝ³` on a single tube
family as `δ → 0⁺`. -/
theorem not_hasConvexWolffKakeyaAt_three_without_rpow_loss {ε : ℝ} (hε : ε < 0) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ 𝕋 : Finset (EuclideanTube 3),
      (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
      typicalMultiplicity 𝕋 EuclideanTube.toSet ≤
        C * δ ^ (-ε) * maxConvexDensity 𝕋 EuclideanTube.toSet := by
  rintro ⟨C, hC, hbound⟩
  let η : ℝ := -ε
  have hη : 0 < η := neg_pos.mpr hε
  set K : ℝ := max 1 ((2 * C) ^ (1 / η))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  set δ : ℝ := K⁻¹
  have hδ : 0 < δ := inv_pos.mpr hK_pos
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ hK1
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let T₀ : EuclideanTube 3 :=
    { center := 0
      dir := e₀
      radius := δ
      length := 1
      norm_dir := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
      radius_pos := hδ
      length_pos := one_pos }
  let 𝕋 : Finset (EuclideanTube 3) := {T₀}
  have h𝕋 : ∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1 := fun T hT ↦ by
    rw [Finset.mem_singleton.mp hT]; exact ⟨rfl, rfl⟩
  have hmult : typicalMultiplicity 𝕋 EuclideanTube.toSet = 1 := by
    rw [typicalMultiplicity_def, Finset.sum_singleton, unionTubeSet_def]
    simp only [𝕋, Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    exact div_self T₀.volume_real_toSet_pos.ne'
  have hdens : maxConvexDensity 𝕋 EuclideanTube.toSet = 1 := by
    refine le_antisymm ?_ (one_le_maxConvexDensity (Finset.mem_singleton_self T₀)
      T₀.convex_toSet T₀.volume_real_toSet_pos)
    refine csSup_le (nonempty_convexPackDensity 𝕋 EuclideanTube.toSet) ?_
    rintro _ ⟨K_c, _, hKc_pos, rfl⟩
    rw [convexPackDensity_def, Finset.sum_singleton, div_le_one hKc_pos]
    by_cases hsub : T₀.toSet ⊆ K_c
    · rw [Set.indicator_of_mem hsub]
      exact measureReal_mono hsub (ENNReal.toReal_pos_iff.mp hKc_pos).2.ne
    · rw [Set.indicator_of_notMem hsub]
      exact hKc_pos.le
  have hbd := hbound δ hδ hδ1 𝕋 h𝕋
  rw [hmult, hdens, mul_one] at hbd
  have hK_pow : 2 * C ≤ K ^ η := by
    calc 2 * C = ((2 * C) ^ (1 / η)) ^ η := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη.ne', Real.rpow_one]
      _ ≤ K ^ η := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hη.le
  have hdelta_eq : δ ^ (-ε) = (K ^ η)⁻¹ := by
    rw [show (-ε : ℝ) = η from rfl, show δ = K⁻¹ from rfl, Real.inv_rpow hK_pos.le]
  have hlt : C * δ ^ (-ε) < 1 := by
    rw [hdelta_eq, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hK_pos η), one_mul]
    linarith
  linarith

/-- **Sharpness #2 (necessity of `δ`-direction separation in `KakeyaVolumeConjectureAt 3`)**:
dropping projective `δ`-separation allows placing `c₀ * δ ^ (-2 : ℝ)` coincident (parallel) tubes at
the origin with union volume `≤ 4 * π * δ ^ 2`, refuting `c * δ ^ ε ≤ volume.real (unionTubeSet 𝕋)`
for every `ε < 2`, `c₀ > 0`, and `c > 0`. -/
theorem not_kakeyaVolumeConjectureAt_three_without_dirSine {ε : ℝ} (hε : ε < 2)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ 𝕋 : Finset (EuclideanTube 3),
      (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
      c₀ * δ ^ (-((3 : ℝ) - 1)) ≤ (𝕋.card : ℝ) →
      c * δ ^ ε ≤ volume.real (unionTubeSet 𝕋 EuclideanTube.toSet) := by
  rintro ⟨c, hc, hbound⟩
  let η : ℝ := 2 - ε
  have hη : 0 < η := sub_pos.mpr hε
  let M : ℝ := 5 * Real.pi / c
  have hM : 0 < M := by positivity
  set K : ℝ := max 1 (M ^ (1 / η))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  set δ : ℝ := K⁻¹
  have hδ : 0 < δ := inv_pos.mpr hK_pos
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ hK1
  let N : ℕ := ⌈c₀ * δ ^ (-((3 : ℝ) - 1))⌉₊ + 1
  let centerFun : Fin N → EuclideanSpace ℝ (Fin 3) := fun k ↦
    ((k : ℝ) * (δ / (2 * (N : ℝ)))) • EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have he₁_norm : ‖e₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 1
  let tubeFun : Fin N → EuclideanTube 3 := fun k ↦
    { center := centerFun k
      dir := e₁
      radius := δ
      length := 1
      norm_dir := he₁_norm
      radius_pos := hδ
      length_pos := one_pos }
  have htube_inj : Function.Injective tubeFun := fun j k hjk ↦ by
    have hc0 := congrArg (fun T : EuclideanTube 3 ↦ T.center 0) hjk
    simp only [tubeFun, centerFun, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply, ↓reduceIte, mul_one] at hc0
    have hstep : 0 < δ / (2 * (N : ℝ)) := by positivity
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hstep.ne' hc0))
  let 𝕋 : Finset (EuclideanTube 3) := Finset.univ.map ⟨tubeFun, htube_inj⟩
  have h𝕋 : ∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1 := fun T hT ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hT; exact ⟨rfl, rfl⟩
  have hcard : c₀ * δ ^ (-((3 : ℝ) - 1)) ≤ (𝕋.card : ℝ) := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hN_le : (⌈c₀ * δ ^ (-((3 : ℝ) - 1))⌉₊ : ℝ) ≤ (N : ℝ) := by
      dsimp only [N]; exact_mod_cast Nat.le_succ _
    exact (Nat.le_ceil _).trans hN_le
  let bigTube : EuclideanTube 3 :=
    { center := 0
      dir := e₁
      radius := 2 * δ
      length := 1
      norm_dir := he₁_norm
      radius_pos := by positivity
      length_pos := one_pos }
  have hunion_sub : unionTubeSet 𝕋 EuclideanTube.toSet ⊆ bigTube.toSet := by
    intro x hx
    rw [mem_unionTubeSet_iff] at hx
    obtain ⟨T, hT, hxT⟩ := hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hT
    rw [EuclideanTube.mem_toSet_iff] at hxT ⊢
    change ‖Metric.orthReject e₁ (x - centerFun k)‖ ≤ δ ∧ |⟪x - centerFun k, e₁⟫_ℝ| ≤ 1 / 2 at hxT
    change ‖Metric.orthReject e₁ (x - 0)‖ ≤ 2 * δ ∧ |⟪x - 0, e₁⟫_ℝ| ≤ 1 / 2
    have he01 : ⟪EuclideanSpace.single 0 (1 : ℝ), e₁⟫_ℝ = 0 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).2 (by decide)
    have hcenter_le : ‖centerFun k‖ ≤ δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0, mul_one]
      have hk_le : (k : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (k.isLt.le : (k : ℕ) ≤ N)
      calc (k : ℝ) * (δ / (2 * (N : ℝ)))
          ≤ (N : ℝ) * (δ / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = δ / 2 := by
            have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
            field_simp
    have hrej_le : ‖Metric.orthReject e₁ (centerFun k)‖ ≤ δ / 2 :=
      (Metric.norm_orthReject_le he₁_norm (centerFun k)).trans hcenter_le
    have horth : ‖Metric.orthReject e₁ (x - 0)‖ ≤ 2 * δ := by
      rw [sub_zero, show x = (x - centerFun k) + centerFun k by abel, Metric.orthReject_add]
      exact (norm_add_le _ _).trans (by linarith [hxT.1, hrej_le])
    have hax : |⟪x - 0, e₁⟫_ℝ| ≤ 1 / 2 := by
      rw [sub_zero, show x = (x - centerFun k) + centerFun k by abel, inner_add_left,
        show ⟪centerFun k, e₁⟫_ℝ = 0 by
          dsimp only [centerFun]; rw [real_inner_smul_left, he01, mul_zero],
        add_zero]
      exact hxT.2
    exact ⟨horth, hax⟩
  have hvol_le : volume.real (unionTubeSet 𝕋 EuclideanTube.toSet) ≤ 4 * Real.pi * δ ^ 2 := by
    refine (measureReal_mono hunion_sub bigTube.volume_toSet_lt_top.ne).trans_eq ?_
    rw [bigTube.volume_real_toSet_three]; dsimp only [bigTube]; ring
  have hbd := hbound δ hδ hδ1 𝕋 h𝕋 hcard
  have hle_pi : c * δ ^ ε ≤ 4 * Real.pi * δ ^ 2 := hbd.trans hvol_le
  have hlt_pi : 4 * Real.pi * δ ^ 2 < c * δ ^ ε := by
    have hK_pow : M ≤ K ^ η := by
      calc M = (M ^ (1 / η)) ^ η := by
            rw [← Real.rpow_mul hM.le, one_div_mul_cancel hη.ne', Real.rpow_one]
        _ ≤ K ^ η := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hη.le
    have hrpow_id : δ ^ 2 = δ ^ ε * δ ^ η := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_add hδ]; congr 1; simp [η]
    have hdelta_eta : δ ^ η = (K ^ η)⁻¹ := by
      rw [show δ = K⁻¹ from rfl, Real.inv_rpow hK_pos.le]
    have h4pi : 4 * Real.pi * δ ^ η < c := by
      rw [hdelta_eta, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hK_pos η)]
      have hM_mul : 5 * Real.pi = M * c := by dsimp [M]; field_simp [hc.ne']
      nlinarith [Real.pi_pos, hK_pow]
    rw [hrpow_id]
    nlinarith [Real.rpow_pos_of_pos hδ ε]
  linarith

/-- **Joint intended-domain witness in `ℝ³`** (`stdBasisTube3`): verifies that the hypotheses of
`HasConvexWolffKakeyaAt 3`, `KakeyaVolumeConjectureAt 3`, and `IsConvexFrostman` are jointly
satisfied on the genuine non-degenerate 3-tube orthogonal family `MeasureTheory.stdBasisTube3`
in Lean with standard axioms. -/
theorem wangZahl_three_joint_hypothesis_witness :
    let 𝕋 := Finset.univ.map ⟨stdBasisTube3, stdBasisTube3_injective⟩
    (∀ T ∈ 𝕋, T.radius = (1 / 4 : ℝ) ∧ T.length = 1) ∧
      (𝕋 : Set (EuclideanTube 3)).Pairwise
        (fun T₁ T₂ ↦ (1 / 4 : ℝ) ≤ Metric.dirSine T₁.dir T₂.dir) ∧
      IsConvexFrostman 𝕋 EuclideanTube.toSet Set.univ (maxConvexDensity 𝕋 EuclideanTube.toSet) ∧
      1 ≤ maxConvexDensity 𝕋 EuclideanTube.toSet ∧
      1 ≤ typicalMultiplicity 𝕋 EuclideanTube.toSet :=
  ⟨fun T hT ↦ by
      rcases Finset.mem_map.mp hT with ⟨i, _, rfl⟩; exact ⟨rfl, rfl⟩,
    pairwise_dirSine_stdBasisTube3,
    isConvexFrostman_univ_maxConvexDensity _ _,
    one_le_maxConvexDensity_stdBasisTube3,
    one_le_typicalMultiplicity_stdBasisTube3⟩

end BaseCasesAndSharpness

end MeasureTheory
