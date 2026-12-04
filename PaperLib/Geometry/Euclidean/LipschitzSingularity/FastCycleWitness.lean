module

public import PaperLib.Geometry.LipschitzSingularity.FastCycle

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.SphereExtension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Topology.MetricSpace.Intrinsic.Basic

/-!
# Concrete Three-Dimensional Witnesses for Thin Germs, Fast Cycles, and Fast Loops

Positive and negative `[Nontrivial]` witnesses in `EuclideanSpace ℝ (Fin 3)` for thin germs,
ambient `Set.univ` deformations, and self-ambient fast cycles, fast loops, and fast-cycle homotopy
types on `betaHorn` and `unitCone3D`.

## Main declarations

- `isClosed_betaHorn`, `coveringDim_posTangentConeAt_le_one_of_subset_betaHorn`,
  `two_le_coveringDim_of_betaHorn_ball_subset`, `two_le_coveringDim_betaHorn`: closedness and
  covering-dimension bounds for `betaHorn`.
- `isThinGerm_betaHorn`, `not_isThinGerm_unitCone3D`: positive and negative `IsThinGerm` witnesses.
- `betaHorn_meridian_pt`, `betaHorn_z_eq_of_rpow_add_sq_eq`, `betaHorn_z_reparam`,
  `betaHorn_order_ray`, `betaHorn_exists_unique_radius`: norm-parametrized meridian and radius
  reparametrization helpers for `betaHorn`.
- `not_isFastCycle_betaHorn_univ`, `not_isFastLoop_betaHorn_univ`,
  `not_hasFastCycleHomotopyType_betaHorn_univ`: ambient `Set.univ` deformation witnesses.
- `germLink_betaHorn_homeomorph_circle`, `isFastCycle_betaHorn_self`, `isFastLoop_betaHorn_self`,
  `hasFastCycleHomotopyType_betaHorn_self`: unconditional self-ambient fast-loop witnesses.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal ENNReal unitInterval

namespace LipschitzSingularity

open PaperLib.LipschitzSingularity

section BetaHornWitnesses

private lemma norm_sq_fin2 (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma norm_sq_fin3 (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, add_assoc]

private lemma norm_fin3_eq_of_sq {p : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : 0 ≤ t)
    (h : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = t ^ 2) : ‖p‖ = t := by
  have hsq : ‖p‖ ^ 2 = t ^ 2 := (norm_sq_fin3 p).trans h
  nlinarith [norm_nonneg p]

/-- `betaHorn β` is closed in `EuclideanSpace ℝ (Fin 3)` for every `β > 0`. -/
theorem isClosed_betaHorn {β : ℝ} (hβ : 0 < β) : IsClosed (betaHorn β) := by
  have hc (i : Fin 3) := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
  rw [show betaHorn β = {p : EuclideanSpace ℝ (Fin 3) |
      0 ≤ p 2 ∧ p 0 ^ 2 + p 1 ^ 2 = (max (p 2) 0) ^ (2 * β)} from Set.ext fun p ↦
    and_comm.trans (and_congr_right fun hp2 ↦ by rw [max_eq_left hp2])]
  exact (isClosed_le continuous_const (hc 2)).inter (isClosed_eq (((hc 0).pow 2).add
    ((hc 1).pow 2)) (((hc 2).max continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)))

private lemma coveringDim_posTangentConeAt_betaHorn_le_one {β : ℝ} (hβ : 1 < β) :
    coveringDim (posTangentConeAt (betaHorn β) 0) ≤ 1 := by
  let g : posTangentConeAt (betaHorn β) 0 → ℝ := fun p ↦ p.1 2
  let h : ℝ → posTangentConeAt (betaHorn β) 0 := fun r ↦
    if hr : 0 ≤ r then ⟨WithLp.toLp 2 ![0, 0, r], by
      rw [posTangentConeAt_zero_betaHorn hβ]; exact ⟨rfl, rfl, hr⟩⟩
    else ⟨0, by rw [posTangentConeAt_zero_betaHorn hβ]; exact ⟨rfl, rfl, le_rfl⟩⟩
  have hleft : Function.LeftInverse h g := fun ⟨p, hp⟩ ↦ by
    rw [posTangentConeAt_zero_betaHorn hβ] at hp; rcases hp with ⟨hp0, hp1, hp2⟩
    dsimp only [g, h]; rw [dite_eq_left hp2]; ext i; fin_cases i <;> simp [hp0, hp1]
  have hg_emb : IsClosedEmbedding g := by
    refine ⟨⟨Topology.IsInducing.of_comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val) ?_ (by
        rw [show (Subtype.val ∘ h) ∘ g = Subtype.val from
          funext fun x ↦ congrArg Subtype.val (hleft x)]
        exact Topology.IsInducing.subtypeVal), hleft.injective⟩, ?_⟩
    · rw [show (Subtype.val ∘ h : ℝ → EuclideanSpace ℝ (Fin 3)) =
          fun r ↦ WithLp.toLp 2 ![0, 0, max r 0] from funext fun r ↦ by
        dsimp only [Function.comp_apply, h]; by_cases hr : 0 ≤ r
        · rw [dite_eq_left hr, max_eq_left hr]
        · rw [dite_eq_right hr, max_eq_right (le_of_not_ge hr)]; ext i; fin_cases i <;> simp]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
    · rw [show range g = Ici (0 : ℝ) from Set.ext fun r ↦ ⟨fun ⟨⟨p, hp⟩, hr⟩ ↦ by
        rw [posTangentConeAt_zero_betaHorn hβ] at hp; exact hr ▸ hp.2.2,
        fun hr ↦ ⟨⟨WithLp.toLp 2 ![0, 0, r], by
          rw [posTangentConeAt_zero_betaHorn hβ]; exact ⟨rfl, rfl, hr⟩⟩, rfl⟩⟩]
      exact isClosed_Ici
  exact hg_emb.coveringDim_le.trans (by
    have h1 := coveringDim_pi_real_le 1
    rwa [← (Homeomorph.funUnique (Fin 1) ℝ).symm.coveringDim_congr] at h1)

/-- Any set `Y₁` whose positive tangent cone at `0` lies in `posTangentConeAt (betaHorn β) 0`
(`β > 1`) has `coveringDim (posTangentConeAt Y₁ 0) ≤ 1`. -/
theorem coveringDim_posTangentConeAt_le_one_of_subset_betaHorn {β : ℝ} (hβ : 1 < β)
    {Y₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hcone_sub : posTangentConeAt Y₁ 0 ⊆ posTangentConeAt (betaHorn β) 0) :
    coveringDim (posTangentConeAt Y₁ 0) ≤ 1 := by
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ closure (Y₁ \ {0})
  · rw [posTangentConeAt_zero_eq_radialCone_zeroRadiusLink h0]
    exact coveringDim_le_iff.mpr ((isClosed_radialCone
      (isClosed_zeroRadiusLink Y₁)).hasCoveringDimLE_of_subset
      ((posTangentConeAt_zero_eq_radialCone_zeroRadiusLink h0).symm ▸ hcone_sub)
      (coveringDim_le_iff.mp (coveringDim_posTangentConeAt_betaHorn_le_one hβ)))
  · have hsub : Subsingleton (posTangentConeAt Y₁ 0) := ⟨fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦ by
      have hv0 (v : EuclideanSpace ℝ (Fin 3)) (hv : v ∈ posTangentConeAt Y₁ 0) : v = 0 := by
        by_contra hne
        exact h0 ((zero_mem_closure_sdiff_iff_zeroRadiusLink_nonempty Y₁).mpr
          ⟨_, (mem_posTangentConeAt_zero_iff_mem_zeroRadiusLink hne).mp hv⟩)
      exact Subtype.ext ((hv0 v₁ hv₁).trans (hv0 v₂ hv₂).symm)⟩
    exact (coveringDim_le_iff.mpr (hasCoveringDimLE_zero_of_subsingleton _)).trans (by decide)

/-- Covering dimension lower bound `2 ≤ coveringDim S` whenever `S` contains a nonzero
truncated piece of `betaHorn β`. -/
theorem two_le_coveringDim_of_betaHorn_ball_subset {β ε : ℝ} (hβ : 1 < β) (hε : 0 < ε)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : {p ∈ betaHorn β | 0 < ‖p‖ ∧ ‖p‖ ≤ ε} ⊆ S) :
    (2 : WithBot ℕ∞) ≤ coveringDim S := by
  let Q := Icc (0 : Fin 2 → ℝ) 1
  have : CompactSpace Q := isCompact_iff_compactSpace.mp isCompact_Icc
  let r₀ : ℝ := min (1 / 4) (ε / 4)
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  let φ : Q → S := fun w ↦
    let u := r₀ * (1 + w.1 0); let θ := w.1 1
    ⟨WithLp.toLp 2 ![u ^ β * Real.cos θ, u ^ β * Real.sin θ, u], hS <| by
      have hw0_ge : 0 ≤ w.1 0 := w.2.1 0; have hw0_le : w.1 0 ≤ 1 := w.2.2 0
      have hu_pos : 0 < u := mul_pos hr₀_pos (by linarith)
      have hu_half : u ≤ 1 / 2 := by dsimp [u]; nlinarith [min_le_left (1 / 4) (ε / 4)]
      have hu_eps : u ≤ ε / 2 := by dsimp [u]; nlinarith [min_le_right (1 / 4) (ε / 4)]
      have hsq : (u ^ β * Real.cos θ) ^ 2 + (u ^ β * Real.sin θ) ^ 2 = u ^ (2 * β) := by
        calc _ = (u ^ β) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = u ^ (2 * β) := by
              rw [Real.cos_sq_add_sin_sq, mul_one, ← Real.rpow_two, ← Real.rpow_mul hu_pos.le,
                mul_comm]
      have hnorm_sq :
          ‖WithLp.toLp 2 ![u ^ β * Real.cos θ, u ^ β * Real.sin θ, u]‖ ^ 2 ≤ ε ^ 2 := by
        rw [norm_sq_fin3]
        change (u ^ β * Real.cos θ) ^ 2 + (u ^ β * Real.sin θ) ^ 2 + u ^ 2 ≤ ε ^ 2
        have hrpow := Real.rpow_le_rpow_of_exponent_ge hu_pos (hu_half.trans (by norm_num))
          (by linarith : (2 : ℝ) ≤ 2 * β)
        rw [Real.rpow_two] at hrpow; rw [hsq]; nlinarith [sq_nonneg u]
      refine ⟨mem_betaHorn_iff.mpr ⟨hsq, hu_pos.le⟩,
        norm_pos_iff.mpr fun h0 ↦ hu_pos.ne' (by simpa using congrArg (· 2) h0), ?_⟩
      nlinarith [norm_nonneg (WithLp.toLp 2 ![u ^ β * Real.cos θ, u ^ β * Real.sin θ, u])]⟩
  have hc (j : Fin 2) : Continuous (fun w : Q ↦ w.1 j) :=
    (continuous_apply j).comp continuous_subtype_val
  have hu_cont : Continuous (fun w : Q ↦ (r₀ * (1 + w.1 0)) ^ β) :=
    (continuous_const.mul (continuous_const.add (hc 0))).rpow_const fun w ↦ by
      have hw0 : 0 ≤ w.1 0 := w.2.1 0
      exact Or.inl (mul_pos hr₀_pos (by dsimp; linarith)).ne'
  have hφ_cont : Continuous φ :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact hu_cont.mul (Real.continuous_cos.comp (hc 1))
      · exact hu_cont.mul (Real.continuous_sin.comp (hc 1))
      · exact continuous_const.mul (continuous_const.add (hc 0)))).subtype_mk _
  have hφ_inj : Function.Injective φ := fun w₁ w₂ heq ↦ by
    have hw0 : w₁.1 0 = w₂.1 0 := by linarith [mul_left_cancel₀ hr₀_pos.ne' (congrArg (·.1 2) heq)]
    have hw1_ge : 0 ≤ w₁.1 0 := w₁.2.1 0
    have hcos : Real.cos (w₁.1 1) = Real.cos (w₂.1 1) :=
      mul_left_cancel₀ (Real.rpow_pos_of_pos (mul_pos hr₀_pos (by linarith : 0 < 1 + w₁.1 0)) β).ne'
        (by simpa [φ, hw0] using congrArg (·.1 0) heq)
    have hw1 : w₁.1 1 = w₂.1 1 := Real.strictAntiOn_cos.injOn
      ⟨w₁.2.1 1, (by simpa using w₁.2.2 1 : w₁.1 1 ≤ 1).trans (by linarith [Real.two_le_pi])⟩
      ⟨w₂.2.1 1, (by simpa using w₂.2.2 1 : w₂.1 1 ≤ 1).trans (by linarith [Real.two_le_pi])⟩ hcos
    ext j; fin_cases j <;> assumption
  have hle := (hφ_cont.isClosedEmbedding hφ_inj).coveringDim_le
  rwa [coveringDim_unitCube_pi 2] at hle

/-- The covering dimension of `betaHorn β` is at least `2` for every `β > 1`. -/
theorem two_le_coveringDim_betaHorn {β : ℝ} (hβ : 1 < β) :
    (2 : WithBot ℕ∞) ≤ coveringDim (betaHorn β) :=
  two_le_coveringDim_of_betaHorn_ball_subset hβ one_pos fun _ hp ↦ hp.1

/-- Positive thin-germ witness: for every `β > 1`, `betaHorn β` in `EuclideanSpace ℝ (Fin 3)` is a
thin germ. -/
theorem isThinGerm_betaHorn {β : ℝ} (hβ : 1 < β) : IsThinGerm (betaHorn β) := by
  rw [isThinGerm_iff]
  refine lt_of_le_of_lt (coveringDim_posTangentConeAt_betaHorn_le_one hβ)
    (lt_of_lt_of_le (by decide : (1 : WithBot ℕ∞) < 2) (le_iInf₂ fun ε hε ↦ ?_))
  exact two_le_coveringDim_of_betaHorn_ball_subset hβ hε fun _ hp ↦
    ⟨hp.1, mem_closedBall_zero_iff.mpr hp.2.2⟩

/-- Negative thin-germ witness: the 3D circular cone `unitCone3D` is not a thin germ. -/
theorem not_isThinGerm_unitCone3D : ¬ IsThinGerm unitCone3D := by
  rw [isThinGerm_iff, posTangentConeAt_zero_unitCone3D]
  exact not_lt_of_ge (germCoveringDim_le_coveringDim unitCone3D)

/-- Explicit meridian point `(r^β, 0, r) ∈ betaHorn β` and its Euclidean norm. -/
theorem betaHorn_meridian_pt {β r : ℝ} (hr : 0 ≤ r) :
    WithLp.toLp 2 ![r ^ β, 0, r] ∈ betaHorn β ∧
      ‖WithLp.toLp 2 ![r ^ β, 0, r]‖ = Real.sqrt (r ^ (2 * β) + r ^ 2) := by
  have hxy : (r ^ β) ^ 2 + 0 ^ 2 = r ^ (2 * β) := by
    rw [zero_pow two_ne_zero, add_zero, ← Real.rpow_two, ← Real.rpow_mul hr, mul_comm β 2]
  refine ⟨mem_betaHorn_iff.mpr ⟨hxy, hr⟩, norm_fin3_eq_of_sq (Real.sqrt_nonneg _) ?_⟩
  change (r ^ β) ^ 2 + 0 ^ 2 + r ^ 2 = _
  rw [hxy, Real.sq_sqrt (add_nonneg (Real.rpow_nonneg hr _) (sq_nonneg _))]

/-- Uniqueness of the positive height `r ≥ 0` solving `r ^ (2 * β) + r ^ 2 = t ^ 2` for `β > 0`. -/
theorem betaHorn_z_eq_of_rpow_add_sq_eq {β r₁ r₂ t : ℝ} (hβ : 0 < β) (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (heq₁ : r₁ ^ (2 * β) + r₁ ^ 2 = t ^ 2)
    (heq₂ : r₂ ^ (2 * β) + r₂ ^ 2 = t ^ 2) : r₁ = r₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := add_lt_add (Real.rpow_lt_rpow hr₁ hlt (by positivity : 0 < 2 * β))
      (by nlinarith : r₁ ^ 2 < r₂ ^ 2)
    linarith
  · have := add_lt_add (Real.rpow_lt_rpow hr₂ hgt (by positivity : 0 < 2 * β))
      (by nlinarith : r₂ ^ 2 < r₁ ^ 2)
    linarith

/-- Continuous height reparametrization `ρ : [0, ε₀] → [0, ε₀]` of the `β`-horn link radius
equation `ρ(t) ^ (2 * β) + ρ(t) ^ 2 = t ^ 2` for `β > 0` and `ε₀ > 0`. -/
theorem betaHorn_z_reparam {β ε₀ : ℝ} (hβ : 0 < β) (hε₀ : 0 < ε₀) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc 0 ε₀) ∧ ρ 0 = 0 ∧
      (∀ t ∈ Icc 0 ε₀, 0 ≤ ρ t ∧ (ρ t) ^ (2 * β) + (ρ t) ^ 2 = t ^ 2) ∧
      (∀ t ∈ Ioc 0 ε₀, 0 < ρ t) := by
  let ψ : ℝ → ℝ := fun r ↦ Real.sqrt (r ^ (2 * β) + r ^ 2)
  have hψ_cont : ContinuousOn ψ (Icc 0 ε₀) := ContinuousOn.sqrt
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)).add
      (continuous_pow 2).continuousOn)
  have hψ_strict : StrictMonoOn ψ (Icc 0 ε₀) := fun r₁ hr₁ r₂ hr₂ hlt ↦
    Real.sqrt_lt_sqrt (add_nonneg (Real.rpow_nonneg hr₁.1 _) (sq_nonneg _))
      (add_lt_add (Real.rpow_lt_rpow hr₁.1 hlt (by positivity)) (by nlinarith [hr₁.1]))
  have hψ0 : ψ 0 = 0 := by simp [ψ, Real.zero_rpow (by positivity : 2 * β ≠ 0)]
  have hbij : Set.BijOn ψ (Icc 0 ε₀) (Icc 0 (ψ ε₀)) :=
    ⟨fun r hr ↦ ⟨hψ0 ▸ hψ_strict.monotoneOn ⟨le_rfl, hε₀.le⟩ hr hr.1,
      hψ_strict.monotoneOn hr ⟨hε₀.le, le_rfl⟩ hr.2⟩,
     hψ_strict.injOn, fun _ hy ↦ intermediate_value_Icc hε₀.le hψ_cont ⟨hψ0.symm ▸ hy.1, hy.2⟩⟩
  have : CompactSpace (Icc (0 : ℝ) ε₀) := isCompact_iff_compactSpace.mp isCompact_Icc
  let eqv : Icc (0 : ℝ) ε₀ ≃ Icc (0 : ℝ) (ψ ε₀) := hbij.equiv
  have heqv_cont : Continuous eqv :=
    (hψ_cont.comp_continuous continuous_subtype_val fun s ↦ s.2).subtype_mk _
  let homeo := eqv.toHomeomorphOfContinuousClosed heqv_cont heqv_cont.isClosedMap
  let ρ : ℝ → ℝ := fun t ↦ if ht : t ∈ Icc (0 : ℝ) (ψ ε₀) then (homeo.symm ⟨t, ht⟩).1 else 0
  have hIcc_sub : Icc (0 : ℝ) ε₀ ⊆ Icc (0 : ℝ) (ψ ε₀) := fun t ht ↦ ⟨ht.1, ht.2.trans <|
    (Real.sqrt_sq hε₀.le).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (Real.rpow_nonneg hε₀.le _)))⟩
  have hρ_cont : ContinuousOn ρ (Icc 0 ε₀) := by
    refine ContinuousOn.mono ?_ hIcc_sub
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp homeo.symm.continuous).congr fun s ↦ by
      dsimp only [Set.domRestrict, Function.comp_apply, ρ]; rw [dite_eq_left s.2]
  have hρ_spec (t : ℝ) (ht : t ∈ Icc 0 ε₀) : 0 ≤ ρ t ∧ (ρ t) ^ (2 * β) + (ρ t) ^ 2 = t ^ 2 := by
    have ht_sub := hIcc_sub ht
    have hmem : ρ t ∈ Icc (0 : ℝ) ε₀ := by
      dsimp only [ρ]; rw [dite_eq_left ht_sub]; exact (homeo.symm ⟨t, ht_sub⟩).2
    have hψρ : ψ (ρ t) = t := by
      dsimp only [ρ]; rw [dite_eq_left ht_sub]
      exact congrArg Subtype.val (homeo.apply_symm_apply _)
    have hsq := congrArg (· ^ 2) hψρ
    rw [Real.sq_sqrt (add_nonneg (Real.rpow_nonneg hmem.1 _) (sq_nonneg _))] at hsq
    exact ⟨hmem.1, hsq⟩
  have hρ0 : ρ 0 = 0 := by
    have h0mem := hIcc_sub ⟨le_rfl, hε₀.le⟩
    dsimp only [ρ]; rw [dite_eq_left h0mem,
      ← show homeo ⟨0, le_rfl, hε₀.le⟩ = ⟨0, h0mem⟩ from Subtype.ext hψ0, homeo.symm_apply_apply]
  refine ⟨ρ, hρ_cont, hρ0, hρ_spec, fun t ht ↦ ?_⟩
  obtain ⟨hge, hsq⟩ := hρ_spec t ⟨ht.1.le, ht.2⟩
  exact lt_of_le_of_ne hge fun h0 ↦ by
    rw [← h0, Real.zero_rpow (by positivity : 2 * β ≠ 0), zero_pow two_ne_zero, zero_add] at hsq
    linarith [sq_pos_of_pos ht.1]

private lemma betaHorn_exists_meridian_arc {β : ℝ} (hβ : 0 < β) :
    ∃ γ_mer : ℝ → EuclideanSpace ℝ (Fin 3),
      IsNormArcIn (betaHorn β ∩ closedBall 0 1) γ_mer := by
  obtain ⟨ρ, hρ_cont, hρ0, hρ_eq, _⟩ := betaHorn_z_reparam hβ one_pos
  refine ⟨fun t ↦ WithLp.toLp 2 ![(ρ t) ^ β, 0, ρ t],
    by ext i; fin_cases i <;> simp [hρ0, Real.zero_rpow hβ.ne'], 1, one_pos,
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact hρ_cont.rpow_const fun _ _ ↦ Or.inr hβ.le
      · exact continuousOn_const
      · exact hρ_cont), fun t ht ↦ ?_⟩
  obtain ⟨hr_ge, hr_sq⟩ := hρ_eq t ht
  have hnorm : ‖WithLp.toLp 2 ![(ρ t) ^ β, 0, ρ t]‖ = t := by
    rw [(betaHorn_meridian_pt hr_ge).2, hr_sq, Real.sqrt_sq ht.1]
  exact ⟨⟨(betaHorn_meridian_pt hr_ge).1,
    mem_closedBall_zero_iff.mpr (hnorm.symm ▸ ht.2)⟩, hnorm⟩

/-- Any norm-parametrized arc `γ` inside `{p | p 0 ^ 2 + p 1 ^ 2 ≤ p 2 ^ (2 * β) ∧ 0 ≤ p 2}`
(`β > 1`) has outer tangency order at least `β` with the vertical ray `t ↦ t • (0, 0, 1)`. -/
theorem betaHorn_order_ray {β : ℝ} (hβ : 1 < β) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (hγ : IsNormArcIn
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ p 2 ^ (2 * β) ∧ 0 ≤ p 2} γ) :
    (β : EReal) ≤ outerTord γ (fun t ↦ t • WithLp.toLp 2 ![0, 0, 1]) := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  obtain ⟨_, ε, hε, _, hγmem⟩ := hγ
  refine coe_le_orderAtZero_of_eventually_le (α := β) (C := 2) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε one_pos)] with t ht
  obtain ⟨⟨hγU, hγ2⟩, hγnorm⟩ := hγmem t ⟨ht.1.le, (ht.2.trans_le (min_le_left _ _)).le⟩
  have hγ2_le : γ t 2 ≤ t := by
    simpa only [hγnorm, Real.norm_of_nonneg hγ2] using PiLp.norm_apply_le (γ t) 2
  have hxy_le : γ t 0 ^ 2 + γ t 1 ^ 2 ≤ t ^ (2 * β) :=
    hγU.trans (Real.rpow_le_rpow hγ2 hγ2_le (by positivity))
  have hnorm_sq : γ t 0 ^ 2 + γ t 1 ^ 2 + γ t 2 ^ 2 = t ^ 2 := by rw [← norm_sq_fin3, hγnorm]
  have hdiff_z : t - γ t 2 ≤ t ^ β :=
    (show t - γ t 2 ≤ t ^ (2 * β - 1) from by
      rw [Real.rpow_sub_one ht.1.ne']
      exact (le_div_iff₀ ht.1).mpr (by nlinarith [sub_nonneg.mpr hγ2_le, hγ2])).trans
      (Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans_le (min_le_right _ _)).le (by linarith))
  have hz_le : (γ t 2 - t) ^ 2 ≤ (t ^ β) ^ 2 := by
    nlinarith [sub_nonneg.mpr hγ2_le, Real.rpow_nonneg ht.1.le β]
  have hdist_sq : ‖γ t - t • e₂‖ ^ 2 ≤ (2 * t ^ β) ^ 2 := by
    rw [norm_sq_fin3, show (γ t - t • e₂) 0 = γ t 0 by simp [e₂],
      show (γ t - t • e₂) 1 = γ t 1 by simp [e₂], show (γ t - t • e₂) 2 = γ t 2 - t by simp [e₂]]
    have hrpow_sq : (t ^ β) ^ 2 = t ^ (2 * β) := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht.1.le, mul_comm]
    nlinarith [sq_nonneg (t ^ β)]
  rw [edist_dist, dist_eq_norm]
  exact (ENNReal.ofReal_le_ofReal
    (by nlinarith [norm_nonneg (γ t - t • e₂), Real.rpow_nonneg ht.1.le β] :
      ‖γ t - t • e₂‖ ≤ 2 * t ^ β)).trans_eq
    (by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num)

/-- Explicit ambient norm-preserving contraction of `betaHorn β` onto its tangent ray in
`Set.univ : Set (EuclideanSpace ℝ (Fin 3))`: hence `betaHorn β` is not a fast cycle in
`Set.univ`. -/
theorem not_isFastCycle_betaHorn_univ {β : ℝ} (hβ : 1 < β) :
    ¬ IsFastCycle (univ : Set (EuclideanSpace ℝ (Fin 3))) (betaHorn β) := by
  intro hfast
  let Φ : EuclideanSpace ℝ (Fin 3) → unitInterval → EuclideanSpace ℝ (Fin 3) := fun y s ↦
    WithLp.toLp 2 ![(1 - (s : ℝ)) * y 0, (1 - (s : ℝ)) * y 1,
      Real.sqrt (‖y‖ ^ 2 - (1 - (s : ℝ)) ^ 2 * (y 0 ^ 2 + y 1 ^ 2))]
  have hrad_ge (y : EuclideanSpace ℝ (Fin 3)) (s : unitInterval) :
      y 2 ^ 2 ≤ ‖y‖ ^ 2 - (1 - (s : ℝ)) ^ 2 * (y 0 ^ 2 + y 1 ^ 2) := by
    have h1s : (1 - (s : ℝ)) ^ 2 ≤ 1 := by nlinarith [s.2.1, s.2.2]
    nlinarith [norm_sq_fin3 y, sq_nonneg (y 0), sq_nonneg (y 1)]
  have hΦ_norm (y : EuclideanSpace ℝ (Fin 3)) (s : unitInterval) : ‖Φ y s‖ = ‖y‖ := by
    refine norm_fin3_eq_of_sq (norm_nonneg y) ?_
    change ((1 - (s : ℝ)) * y 0) ^ 2 + ((1 - (s : ℝ)) * y 1) ^ 2 +
      (Real.sqrt (‖y‖ ^ 2 - (1 - (s : ℝ)) ^ 2 * (y 0 ^ 2 + y 1 ^ 2))) ^ 2 = ‖y‖ ^ 2
    rw [Real.sq_sqrt ((sq_nonneg (y 2)).trans (hrad_ge y s))]; ring
  have hΦ_cont : Continuous (Function.uncurry Φ) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    have hs : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × unitInterval ↦ (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hc (j : Fin 3) : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × unitInterval ↦ p.1 j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_fst
    fin_cases i
    · exact (continuous_const.sub hs).mul (hc 0)
    · exact (continuous_const.sub hs).mul (hc 1)
    · exact Continuous.sqrt ((continuous_fst.norm.pow 2).sub
        (((continuous_const.sub hs).pow 2).mul (((hc 0).pow 2).add ((hc 1).pow 2))))
  let Y₀ : Set (EuclideanSpace ℝ (Fin 3)) := betaHorn β ∩ closedBall 0 1
  have hlink : IsLinkHomotopy univ Y₀ Φ :=
    ⟨hΦ_cont.continuousOn.mono (prod_mono inter_subset_left Subset.rfl), fun y hy ↦ by
      ext i; fin_cases i
      · simp [Φ]
      · simp [Φ]
      · dsimp only [Φ]; simp only [Icc.coe_zero, sub_zero, one_pow, one_mul, norm_sq_fin3 y]
        rw [show y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - (y 0 ^ 2 + y 1 ^ 2) = y 2 ^ 2 by ring]
        exact Real.sqrt_sq (mem_betaHorn_iff.mp hy.1).2,
      fun _ _ _ ↦ trivial, 1, one_pos, fun ε _ y hy s ↦
        mem_germLink_iff.mpr ⟨trivial, (hΦ_norm y s).trans (mem_germLink_iff.mp hy).2⟩⟩
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 0 ^ 2 + p 1 ^ 2 ≤ p 2 ^ (2 * β) ∧ 0 ≤ p 2}
  have hU_closed : IsClosed U := by
    have hc (i : Fin 3) := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
    rw [show U = {p | 0 ≤ p 2 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ (max (p 2) 0) ^ (2 * β)} from Set.ext fun p ↦
      and_comm.trans (and_congr_right fun hp2 ↦ by rw [max_eq_left hp2])]
    exact (isClosed_le continuous_const (hc 2)).inter (isClosed_le (((hc 0).pow 2).add
      ((hc 1).pow 2)) (((hc 2).max continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)))
  have hΦ_U : ∀ y ∈ Y₀, ∀ s : unitInterval, Φ y s ∈ U := fun y hy s ↦ by
    obtain ⟨hy_eq, hy2⟩ := mem_betaHorn_iff.mp hy.1
    have hz_ge : y 2 ≤ (Φ y s) 2 :=
      (Real.sqrt_sq hy2).symm.trans_le (Real.sqrt_le_sqrt (hrad_ge y s))
    have h1s : (1 - (s : ℝ)) ^ 2 ≤ 1 := by nlinarith [s.2.1, s.2.2]
    refine ⟨?_, hy2.trans hz_ge⟩
    calc (Φ y s) 0 ^ 2 + (Φ y s) 1 ^ 2 = (1 - (s : ℝ)) ^ 2 * (y 0 ^ 2 + y 1 ^ 2) := by
          change ((1 - (s : ℝ)) * y 0) ^ 2 + ((1 - (s : ℝ)) * y 1) ^ 2 = _; ring
      _ ≤ 1 * (y 0 ^ 2 + y 1 ^ 2) := mul_le_mul_of_nonneg_right h1s (by positivity)
      _ = y 2 ^ (2 * β) := by rw [one_mul, hy_eq]
      _ ≤ ((Φ y s) 2) ^ (2 * β) := Real.rpow_le_rpow hy2 hz_ge (by positivity)
  have hYU : betaHorn β ⊆ U :=
    fun p hp ↦ ⟨(mem_betaHorn_iff.mp hp).1.le, (mem_betaHorn_iff.mp hp).2⟩
  obtain ⟨γ_mer, hγ_mer₀⟩ := betaHorn_exists_meridian_arc (by linarith : 0 < β)
  have hHorn : IsHornicNeighborhood univ Y₀ U := by
    refine ⟨inter_subset_left.trans hYU, subset_univ _, ?_⟩; rw [hU_closed.closure_eq]
    refine (EReal.coe_lt_coe_iff.mpr hβ).trans_le (le_min (le_iInf₂ fun γ₁ hγ₁ ↦ ?_)
      (le_iInf₂ fun γ₂ hγ₂ ↦ ?_))
    · rw [arcSetTord_self (hγ₁.mono (inter_subset_left.trans hYU))
        (Eventually.of_forall fun _ ↦ mem_univ _)]; exact le_top
    · have h2 := betaHorn_order_ray hβ γ_mer ((hγ_mer₀.mono inter_subset_left).mono hYU)
      rw [outerTord_comm γ_mer _] at h2
      have hin_eq : innerTord univ γ₂ γ_mer = outerTord γ₂ γ_mer :=
        innerTord_eq_outerTord_of_isLNE convex_univ.isLipschitzNormallyEmbedded
          (Eventually.of_forall fun _ ↦ mem_univ _) (Eventually.of_forall fun _ ↦ mem_univ _)
      exact ((le_min (betaHorn_order_ray hβ γ₂ hγ₂) h2).trans (outerTord_triangle γ₂ _ γ_mer)).trans
        (hin_eq.symm.trans_le (le_iSup₂_of_le γ_mer hγ_mer₀ le_rfl))
  have himg_eq : (fun y ↦ Φ y 1) '' Y₀ = posTangentConeAt (betaHorn β) 0 ∩ closedBall 0 1 := by
    obtain ⟨ρ, _, _, hρ_eq, _⟩ := betaHorn_z_reparam (by linarith : 0 < β) one_pos
    rw [posTangentConeAt_zero_betaHorn hβ]; ext p; refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨-, hy_ball⟩, rfl⟩
      exact ⟨by simp [Φ, Real.sqrt_sq (norm_nonneg y)], mem_closedBall_zero_iff.mpr (by
        simpa [hΦ_norm y 1] using mem_closedBall_zero_iff.mp hy_ball)⟩
    · rintro ⟨⟨hp0, hp1, hp2⟩, hp_ball⟩
      have hp2_le : p 2 ≤ 1 := by
        have h := mem_closedBall_zero_iff.mp hp_ball
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three] at h
        simpa [hp0, hp1, Real.sqrt_sq hp2] using h
      obtain ⟨hr_ge, hr_sq⟩ := hρ_eq (p 2) ⟨hp2, hp2_le⟩
      let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(ρ (p 2)) ^ β, 0, ρ (p 2)]
      have hy_norm : ‖y‖ = p 2 := by rw [(betaHorn_meridian_pt hr_ge).2, hr_sq, Real.sqrt_sq hp2]
      refine ⟨y, ⟨(betaHorn_meridian_pt hr_ge).1,
          mem_closedBall_zero_iff.mpr (hy_norm.symm ▸ hp2_le)⟩,
        by ext i; fin_cases i <;> simp [Φ, hy_norm, Real.sqrt_sq hp2, hp0, hp1]⟩
  have hnt : ¬ IsThinGerm (posTangentConeAt (betaHorn β) 0 ∩ closedBall 0 1) := by
    rw [isThinGerm_inter_closedBall _ one_pos]
    exact not_isThinGerm_posTangentConeAt_zero (betaHorn β)
  exact hfast.2.2 ⟨1, Φ, one_pos, ⟨hlink, U, hHorn, hΦ_U⟩, fun y _ s ↦ hΦ_norm y s,
    himg_eq.symm ▸ hnt⟩

/-- Negative `IsFastLoop` witness in `Set.univ`. -/
theorem not_isFastLoop_betaHorn_univ {β : ℝ} (hβ : 1 < β) :
    ¬ IsFastLoop (univ : Set (EuclideanSpace ℝ (Fin 3))) (betaHorn β) :=
  fun h ↦ not_isFastCycle_betaHorn_univ hβ h.1

/-- Negative `HasFastCycleHomotopyType` witness in `Set.univ`. -/
theorem not_hasFastCycleHomotopyType_betaHorn_univ {β : ℝ} (hβ : 1 < β) (Z : Type*)
    [TopologicalSpace Z] :
    ¬ HasFastCycleHomotopyType (univ : Set (EuclideanSpace ℝ (Fin 3))) (betaHorn β) Z :=
  fun h ↦ not_isFastCycle_betaHorn_univ hβ h.1

/-- Unique positive vertical height `r > 0` for points of `germLink (betaHorn β) ε`. -/
theorem betaHorn_exists_unique_radius {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃! r : ℝ, 0 < r ∧ r ^ (2 * β) + r ^ 2 = ε ^ 2 := by
  obtain ⟨ρ, _, _, hρ_eq, hρ_pos⟩ := betaHorn_z_reparam hβ hε
  have hε_mem : ε ∈ Icc 0 ε := ⟨hε.le, le_rfl⟩
  exact ⟨ρ ε, ⟨hρ_pos ε ⟨hε, le_rfl⟩, (hρ_eq ε hε_mem).2⟩, fun r' ⟨hr', hsq⟩ ↦
    betaHorn_z_eq_of_rpow_add_sq_eq hβ hr'.le (hρ_eq ε hε_mem).1 hsq (hρ_eq ε hε_mem).2⟩

/-- For every `β > 0` and `ε > 0`, the spherical link `germLink (betaHorn β) ε` is homeomorphic
to `Circle`. -/
theorem germLink_betaHorn_homeomorph_circle {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    Nonempty (germLink (betaHorn β) ε ≃ₜ Circle) := by
  obtain ⟨r, ⟨hr_pos, hr_eq⟩, hr_uniq⟩ := betaHorn_exists_unique_radius hβ hε
  have hz_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ germLink (betaHorn β) ε) : p 2 = r := by
    rcases mem_germLink_iff.mp hp with ⟨hp_horn, hp_norm⟩
    rcases mem_betaHorn_iff.mp hp_horn with ⟨hxy, hp2⟩
    have hsq : p 2 ^ (2 * β) + p 2 ^ 2 = ε ^ 2 := by
      have hn := congrArg (· ^ 2) hp_norm; rw [norm_sq_fin3] at hn; linarith
    have hp2_pos : 0 < p 2 := lt_of_le_of_ne hp2 fun hp0 ↦ by
      rw [← hp0, Real.zero_rpow (by positivity : 2 * β ≠ 0), zero_pow two_ne_zero, zero_add] at hsq
      linarith [sq_pos_of_pos hε]
    exact hr_uniq (p 2) ⟨hp2_pos, hsq⟩
  have hmul : r ^ β * r ^ (-β) = 1 := by
    rw [← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero]
  refine ⟨⟨⟨fun p ↦
      ⟨((r ^ (-β) * p.1 0 : ℝ) : ℂ) + ((r ^ (-β) * p.1 1 : ℝ) : ℂ) * Complex.I, ?_⟩,
    fun z ↦ ⟨WithLp.toLp 2 ![r ^ β * z.1.re, r ^ β * z.1.im, r], ?_⟩,
    fun p ↦ ?_, fun z ↦ ?_⟩, ?_, ?_⟩⟩
  · simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, Complex.add_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_add]
    have hxy := (mem_betaHorn_iff.mp (mem_germLink_iff.mp p.2).1).1; rw [hz_eq p.2] at hxy
    have h1 : (r ^ (-β) * p.1 0) ^ 2 + (r ^ (-β) * p.1 1) ^ 2 = 1 := by
      calc _ = (r ^ (-β)) ^ 2 * (p.1 0 ^ 2 + p.1 1 ^ 2) := by ring
        _ = (r ^ (-β)) ^ 2 * r ^ (2 * β) := by rw [hxy]
        _ = (r ^ (-β) * r ^ β) ^ 2 := by
            rw [show r ^ (2 * β) = (r ^ β) ^ 2 from by
              rw [← Real.rpow_two, ← Real.rpow_mul hr_pos.le, mul_comm], ← mul_pow]
        _ = 1 := by rw [mul_comm, hmul, one_pow]
    rw [h1, Real.sqrt_one]
  · have hz_sq : z.1.re ^ 2 + z.1.im ^ 2 = 1 := by
      have h := Complex.norm_eq_sqrt_sq_add_sq z.1; rw [Circle.norm_coe z] at h
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ z.1.re ^ 2 + z.1.im ^ 2)]
    have hxy : (r ^ β * z.1.re) ^ 2 + (r ^ β * z.1.im) ^ 2 = r ^ (2 * β) := by
      calc _ = (r ^ β) ^ 2 * (z.1.re ^ 2 + z.1.im ^ 2) := by ring
        _ = r ^ (2 * β) := by
            rw [hz_sq, mul_one, ← Real.rpow_two, ← Real.rpow_mul hr_pos.le, mul_comm]
    refine mem_germLink_iff.mpr ⟨mem_betaHorn_iff.mpr ⟨hxy, hr_pos.le⟩,
      norm_fin3_eq_of_sq hε.le ?_⟩
    change (r ^ β * z.1.re) ^ 2 + (r ^ β * z.1.im) ^ 2 + r ^ 2 = ε ^ 2; rw [hxy, hr_eq]
  · ext i; fin_cases i
    · simp [← mul_assoc, hmul]
    · simp [← mul_assoc, hmul]
    · simp [(hz_eq p.2).symm]
  · refine Subtype.ext (Complex.ext ?_ ?_)
    · simpa using (by rw [← mul_assoc, mul_comm (r ^ (-β)), hmul, one_mul] :
        r ^ (-β) * (r ^ β * z.1.re) = z.1.re)
    · simpa using (by rw [← mul_assoc, mul_comm (r ^ (-β)), hmul, one_mul] :
        r ^ (-β) * (r ^ β * z.1.im) = z.1.im)
  · exact continuous_induced_rng.mpr
      ((Complex.continuous_ofReal.comp (continuous_const.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val))).add
        ((Complex.continuous_ofReal.comp (continuous_const.mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtype_val))).mul
          continuous_const))
  · exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)
      · exact continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)
      · exact continuous_const)).subtype_mk _

private def circleHomeomorphSphereFinTwo : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun z := ⟨WithLp.toLp 2 ![z.1.re, z.1.im], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h := Complex.norm_eq_sqrt_sq_add_sq z.1; rw [Circle.norm_coe z] at h
    simpa [Real.norm_eq_abs] using h.symm⟩
  invFun p := ⟨(p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I, by
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq]
    have h := mem_sphere_zero_iff_norm.mp p.2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h
    simpa only [Real.norm_eq_abs, sq_abs, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, Complex.mul_im, zero_add] using h⟩
  left_inv z := Subtype.ext (Complex.ext (by simp) (by simp))
  right_inv p := Subtype.ext (by ext i; fin_cases i <;> simp)
  continuous_toFun := continuous_induced_rng.mpr ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by
      fin_cases i
      · exact Complex.continuous_re.comp continuous_subtype_val
      · exact Complex.continuous_im.comp continuous_subtype_val))
  continuous_invFun := continuous_induced_rng.mpr
    ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
        continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
        continuous_subtype_val)).mul continuous_const))

private lemma surjective_of_homotopic_id_sphere {r : ℕ}
    {f : C(sphere (0 : EuclideanSpace ℝ (Fin r)) 1, sphere (0 : EuclideanSpace ℝ (Fin r)) 1)}
    (hf : (ContinuousMap.id _).Homotopic f) : Function.Surjective f := by
  by_contra hnsurj; simp only [Function.Surjective, not_forall] at hnsurj
  obtain ⟨q, hq⟩ := hnsurj
  have hne : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin r)) 1, ∀ t : unitInterval,
      (1 - (t : ℝ)) • (f x : EuclideanSpace ℝ (Fin r)) + (t : ℝ) • (-q : EuclideanSpace ℝ (Fin r)) ≠
        0 := fun x t h0 ↦ by
    have heq : (1 - (t : ℝ)) • (f x : EuclideanSpace ℝ (Fin r)) =
        (t : ℝ) • (q : EuclideanSpace ℝ (Fin r)) := eq_of_sub_eq_zero <| by
      simpa [sub_eq_add_neg, ← smul_neg] using h0
    have hnorm := congrArg norm heq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
      Real.norm_of_nonneg t.2.1, norm_eq_of_mem_sphere (f x), norm_eq_of_mem_sphere q,
      mul_one, mul_one] at hnorm
    have ht : (t : ℝ) = 1 / 2 := by linarith
    rw [ht] at heq; norm_num at heq; exact hq ⟨x, Subtype.ext heq⟩
  let vfun : I × sphere (0 : EuclideanSpace ℝ (Fin r)) 1 → EuclideanSpace ℝ (Fin r) := fun p ↦
    (1 - (p.1 : ℝ)) • (f p.2 : EuclideanSpace ℝ (Fin r)) +
      (p.1 : ℝ) • (-q : EuclideanSpace ℝ (Fin r))
  have hv_cont : Continuous vfun :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (f.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  let H : ContinuousMap.Homotopy f (ContinuousMap.const _ (-q)) :=
    { toFun := fun p ↦ ⟨‖vfun p‖⁻¹ • vfun p, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne p.2 p.1)))⟩
      continuous_toFun := ((hv_cont.norm.inv₀ fun p ↦ norm_ne_zero_iff.mpr (hne p.2 p.1)).smul
        hv_cont).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext <| by simp [vfun, norm_eq_of_mem_sphere (f x)]
      map_one_left := fun x ↦ Subtype.ext <| by
        simp [vfun, norm_neg, norm_eq_of_mem_sphere q] }
  exact not_nullhomotopic_id_sphere r ⟨-q, hf.trans ⟨H⟩⟩

/-- Unconditional self-ambient fast-cycle witness: for every `β > 1`, `betaHorn β` is a fast cycle
inside itself. -/
theorem isFastCycle_betaHorn_self {β : ℝ} (hβ : 1 < β) :
    IsFastCycle (betaHorn β) (betaHorn β) := by
  refine IsFastCycle.of_no_link_deformation (isThinGerm_betaHorn hβ) Subset.rfl
    fun ε₀ Φ hε₀ hΦ _ ↦ ?_
  rcases hΦ with ⟨hΦ_cont, hΦ_zero, hΦ_mem, ε₁, hε₁, hΦ_link⟩
  let Y₀ : Set (EuclideanSpace ℝ (Fin 3)) := betaHorn β ∩ closedBall 0 ε₀
  let Y₁ : Set (EuclideanSpace ℝ (Fin 3)) := (fun y ↦ Φ y 1) '' Y₀
  have hY₁_sub : Y₁ ⊆ betaHorn β := by rintro _ ⟨y, hy, rfl⟩; exact hΦ_mem y hy 1
  have hT_le : coveringDim (posTangentConeAt Y₁ 0) ≤ 1 :=
    coveringDim_posTangentConeAt_le_one_of_subset_betaHorn hβ (posTangentConeAt_zero_mono hY₁_sub)
  let ε_min : ℝ := min ε₀ ε₁
  have hball_sub : {p ∈ betaHorn β | 0 < ‖p‖ ∧ ‖p‖ ≤ ε_min} ⊆ Y₁ := by
    rintro p ⟨hp_horn, hp_pos, hp_le⟩
    have hp_link : p ∈ germLink (betaHorn β) ‖p‖ := mem_germLink_iff.mpr ⟨hp_horn, rfl⟩
    have hy₀_mem {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ germLink (betaHorn β) ‖p‖) : y ∈ Y₀ :=
      ⟨(mem_germLink_iff.mp hy).1,
        mem_closedBall_zero_iff.mpr
          ((mem_germLink_iff.mp hy).2.trans_le (hp_le.trans (min_le_left _ _)))⟩
    have hy₀_link {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ germLink (betaHorn β) ‖p‖) :
        y ∈ germLink Y₀ ‖p‖ := mem_germLink_iff.mpr ⟨hy₀_mem hy, (mem_germLink_iff.mp hy).2⟩
    obtain ⟨eC⟩ := germLink_betaHorn_homeomorph_circle (by linarith : 0 < β) hp_pos
    let e := eC.trans circleHomeomorphSphereFinTwo
    let f : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨fun x ↦ e ⟨Φ (e.symm x).1 1,
        hΦ_link ‖p‖ ⟨hp_pos, hp_le.trans (min_le_right _ _)⟩ (e.symm x).1
          (hy₀_link (e.symm x).2) 1⟩,
        e.continuous.comp ((hΦ_cont.comp_continuous
          ((continuous_subtype_val.comp e.symm.continuous).prodMk continuous_const)
          fun x ↦ ⟨hy₀_mem (e.symm x).2, trivial⟩).subtype_mk _)⟩
    let H : ContinuousMap.Homotopy (ContinuousMap.id _) f :=
      { toFun := fun q ↦ e ⟨Φ (e.symm q.2).1 q.1,
          hΦ_link ‖p‖ ⟨hp_pos, hp_le.trans (min_le_right _ _)⟩ (e.symm q.2).1
            (hy₀_link (e.symm q.2).2) q.1⟩
        continuous_toFun := e.continuous.comp ((hΦ_cont.comp_continuous
          ((continuous_subtype_val.comp (e.symm.continuous.comp continuous_snd)).prodMk
            continuous_fst)
          fun q ↦ ⟨hy₀_mem (e.symm q.2).2, trivial⟩).subtype_mk _)
        map_zero_left := fun x ↦ by simp [hΦ_zero _ (hy₀_mem (e.symm x).2)]
        map_one_left := fun _ ↦ Subtype.ext rfl }
    obtain ⟨x, hx⟩ := surjective_of_homotopic_id_sphere ⟨H⟩ (e ⟨p, hp_link⟩)
    exact ⟨(e.symm x).1, hy₀_mem (e.symm x).2,
      congrArg (fun z : germLink (betaHorn β) ‖p‖ ↦ z.1) (e.injective hx)⟩
  rw [isThinGerm_iff]
  refine lt_of_le_of_lt hT_le (lt_of_lt_of_le (by decide : (1 : WithBot ℕ∞) < 2)
    (le_iInf₂ fun δ hδ ↦ two_le_coveringDim_of_betaHorn_ball_subset hβ
      (lt_min hδ (lt_min hε₀ hε₁)) fun p ⟨hp_horn, hp_pos, hp_le⟩ ↦ ?_))
  have h1 := hball_sub ⟨hp_horn, hp_pos, hp_le.trans (min_le_right _ _)⟩
  exact ⟨h1, mem_closedBall_zero_iff.mpr (hp_le.trans (min_le_left _ _))⟩

/-- Unconditional self-ambient fast-loop witness: `betaHorn β` is a fast loop inside itself. -/
theorem isFastLoop_betaHorn_self {β : ℝ} (hβ : 1 < β) :
    IsFastLoop (betaHorn β) (betaHorn β) :=
  ⟨isFastCycle_betaHorn_self hβ, 1, one_pos,
    fun ε hε ↦ germLink_betaHorn_homeomorph_circle (by linarith) hε.1⟩

/-- Unconditional self-ambient fast-cycle homotopy type witness: `betaHorn β` has fast-cycle
homotopy type `Circle` inside itself. -/
theorem hasFastCycleHomotopyType_betaHorn_self {β : ℝ} (hβ : 1 < β) :
    HasFastCycleHomotopyType (betaHorn β) (betaHorn β) Circle := by
  refine ⟨isFastCycle_betaHorn_self hβ, (fun y _ ↦ y), ⟨⟨continuous_fst.continuousOn,
    fun _ _ ↦ rfl, fun _ hy _ ↦ hy, 1, one_pos, fun _ _ _ hy _ ↦ hy⟩, betaHorn β,
    ⟨Subset.rfl, Subset.rfl, ?_⟩, fun _ hy _ ↦ hy⟩, 1, one_pos, fun ε hε ↦ ?_⟩
  · rw [(isClosed_betaHorn (by linarith)).closure_eq, hausdorffArcDist_self Subset.rfl]
    exact EReal.coe_lt_top 1
  · obtain ⟨e⟩ := germLink_betaHorn_homeomorph_circle (by linarith : 0 < β) hε.1
    rw [show (fun y ↦ (fun y _ ↦ y) y 1) '' betaHorn β = betaHorn β from by simp]
    exact ⟨e.toHomotopyEquiv⟩

end BetaHornWitnesses

end LipschitzSingularity
