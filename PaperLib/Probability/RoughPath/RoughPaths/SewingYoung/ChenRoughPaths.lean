module

public import PaperLib.Probability.RoughPath.RoughPaths.SewingYoung.GubinelliSewing
public import PaperLib.Probability.RoughPath.RoughIntegral
public import PaperLib.Topology.ConstrainedRoughPaths.RoughPathSpace
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import PaperLib.Probability.RoughPath.PVariation.Young
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Level-Two Rough Paths, Chen's Relation, Weakly Geometric Paths, and Rough Integration

Foundational formalization in `PaperLib.ProbabilityTheory.RoughPathSewing` of level-two rough
paths, Chen's multiplicativity identity, weakly geometric (shuffle-symmetric) rough paths, the
canonical Young/smooth lift of $\alpha$-Hölder paths ($\alpha > 1/2$), and Lyons' rough integration
theorem for controlled rough paths ($\alpha > 1/3$).

## Main declarations

- `LevelTwoRoughPath`, `LevelTwoRoughPath.levelOne`, `LevelTwoRoughPath.levelTwo`,
  `chenRelation_additivity`: canonical wrapper around `RoughPath.HolderRoughPath` with full
  level-1 Chasles additivity, level-2 Chen relation, reversal identities, Hölder bounds, and
  $p$-variation embedding of the underlying path.
- `symPart`, `IsWeaklyGeometricRoughPath`, `IsWeaklyGeometricRoughPath.symPart_eq`,
  `IsWeaklyGeometricRoughPath.apply_swap_eq`: unnormalized symmetric sum `x + σ x`, shuffle
  relation, and bridge to `RoughPath.GeometricHolderRoughPath`.
- `youngIteratedIntegral`, `youngLiftRoughPath`, `isWeaklyGeometricRoughPath_youngLiftRoughPath`,
  `contDiffOneYoungLiftRoughPath`: canonical weakly geometric rough path lift of $\alpha$-Hölder
  ($\alpha > 1/2$) and $C^1$ paths using `youngIntegral` and `youngIntegral_integrationByParts`.
- `lyons_roughIntegral_controlledPath`, `lyons_roughIntegral_unique`: existence, Chasles
  additivity, $3\alpha$ Lyons remainder bound, controlled-path closure, and sewing uniqueness for
  the rough integral of `RoughPath.ControlledPath`.

## References

- T. J. Lyons, *Differential equations driven by rough signals*, Rev. Mat. Iberoam. 14 (1998),
  215–310, doi:10.4171/rmi/240.
- M. Gubinelli, *Controlling rough paths*, J. Funct. Anal. 216 (2004), 86–140,
  doi:10.1016/j.jfa.2004.01.002.
- T. J. Lyons and Z. Qian, *System Control and Rough Paths*, Oxford Univ. Press, 2002,
  doi:10.1093/acprof:oso/9780198506485.001.0001.
- P. K. Friz and N. B. Victoir, *Multidimensional Stochastic Processes as Rough Paths*, Cambridge
  Univ. Press, 2010, doi:10.1017/cbo9780511845079.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory.RoughPathSewing

/-! ### 1. Level-two rough paths, Chen's relation, and $p$-variation compatibility -/

section

/-- Level-two $\alpha$-Hölder rough path over `(V, W, B)` indexed by a pseudometric space `T`,
canonically reusing `RoughPath.HolderRoughPath`. -/
abbrev LevelTwoRoughPath {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : V →L[ℝ] V →L[ℝ] W) (α : ℝ≥0) (T : Type*) [PseudoMetricSpace T] :=
  RoughPath.HolderRoughPath B α T

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0}
  {T : Type*} [PseudoMetricSpace T]

/-- First-level increment $\mathbb{X}^1_{s, t} \in V$ of a level-two rough path. -/
@[expose] def LevelTwoRoughPath.levelOne (𝕏 : LevelTwoRoughPath B α T) (st : T × T) : V :=
  𝕏.1.1 st

theorem LevelTwoRoughPath.levelOne_def (𝕏 : LevelTwoRoughPath B α T) (st : T × T) :
    LevelTwoRoughPath.levelOne 𝕏 st = 𝕏.1.1 st := rfl

/-- Second-level area/iterated-integral increment $\mathbb{X}^2_{s, t} \in W$ of a level-two
rough path. -/
@[expose] def LevelTwoRoughPath.levelTwo (𝕏 : LevelTwoRoughPath B α T) (st : T × T) : W :=
  𝕏.1.2 st

theorem LevelTwoRoughPath.levelTwo_def (𝕏 : LevelTwoRoughPath B α T) (st : T × T) :
    LevelTwoRoughPath.levelTwo 𝕏 st = 𝕏.1.2 st := rfl

/-- Extraction of `RoughPath.IsChenMultiplicative` from `𝕏 : LevelTwoRoughPath B α T`. -/
theorem LevelTwoRoughPath.isChenMultiplicative (𝕏 : LevelTwoRoughPath B α T) :
    RoughPath.IsChenMultiplicative B.toLinearMap₁₂ (fun st ↦ (𝕏.1.1 st, 𝕏.1.2 st)) :=
  𝕏.2

/-- **Chen's relation**: for any `𝕏 : LevelTwoRoughPath B α T` and `s, u, t : T`, the first-level
increments satisfy Chasles additivity and the second-level increments satisfy
$\mathbb{X}^2_{s, t} = \mathbb{X}^2_{s, u} + \mathbb{X}^2_{u, t} + B(\mathbb{X}^1_{s, u},
\mathbb{X}^1_{u, t})$. -/
theorem chenRelation_additivity (𝕏 : LevelTwoRoughPath B α T) (s u t : T) :
    LevelTwoRoughPath.levelOne 𝕏 (s, t) =
      LevelTwoRoughPath.levelOne 𝕏 (s, u) + LevelTwoRoughPath.levelOne 𝕏 (u, t) ∧
    LevelTwoRoughPath.levelTwo 𝕏 (s, t) =
      LevelTwoRoughPath.levelTwo 𝕏 (s, u) + LevelTwoRoughPath.levelTwo 𝕏 (u, t) +
        B (LevelTwoRoughPath.levelOne 𝕏 (s, u)) (LevelTwoRoughPath.levelOne 𝕏 (u, t)) :=
  ⟨𝕏.2.fst_add s u t, 𝕏.2.snd_eq s u t⟩

theorem LevelTwoRoughPath.levelOne_add (𝕏 : LevelTwoRoughPath B α T) (s u t : T) :
    LevelTwoRoughPath.levelOne 𝕏 (s, t) =
      LevelTwoRoughPath.levelOne 𝕏 (s, u) + LevelTwoRoughPath.levelOne 𝕏 (u, t) :=
  (chenRelation_additivity 𝕏 s u t).1

theorem LevelTwoRoughPath.levelTwo_chen (𝕏 : LevelTwoRoughPath B α T) (s u t : T) :
    LevelTwoRoughPath.levelTwo 𝕏 (s, t) =
      LevelTwoRoughPath.levelTwo 𝕏 (s, u) + LevelTwoRoughPath.levelTwo 𝕏 (u, t) +
        B (LevelTwoRoughPath.levelOne 𝕏 (s, u)) (LevelTwoRoughPath.levelOne 𝕏 (u, t)) :=
  (chenRelation_additivity 𝕏 s u t).2

@[simp, grind =] theorem LevelTwoRoughPath.levelOne_diag
    (𝕏 : LevelTwoRoughPath B α T) (t : T) :
    LevelTwoRoughPath.levelOne 𝕏 (t, t) = 0 :=
  congrArg Prod.fst (𝕏.2.diag_eq_zero t)

@[simp, grind =] theorem LevelTwoRoughPath.levelTwo_diag
    (𝕏 : LevelTwoRoughPath B α T) (t : T) :
    LevelTwoRoughPath.levelTwo 𝕏 (t, t) = 0 :=
  congrArg Prod.snd (𝕏.2.diag_eq_zero t)

theorem LevelTwoRoughPath.diag_eq_zero (𝕏 : LevelTwoRoughPath B α T) (t : T) :
    LevelTwoRoughPath.levelOne 𝕏 (t, t) = 0 ∧ LevelTwoRoughPath.levelTwo 𝕏 (t, t) = 0 :=
  ⟨LevelTwoRoughPath.levelOne_diag 𝕏 t, LevelTwoRoughPath.levelTwo_diag 𝕏 t⟩

theorem LevelTwoRoughPath.levelOne_swap
    (𝕏 : LevelTwoRoughPath B α T) (s t : T) :
    LevelTwoRoughPath.levelOne 𝕏 (t, s) = -LevelTwoRoughPath.levelOne 𝕏 (s, t) :=
  𝕏.2.fst_swap_eq_neg s t

theorem LevelTwoRoughPath.levelTwo_swap_add (𝕏 : LevelTwoRoughPath B α T) (s t : T) :
    LevelTwoRoughPath.levelTwo 𝕏 (s, t) + LevelTwoRoughPath.levelTwo 𝕏 (t, s) =
      B (LevelTwoRoughPath.levelOne 𝕏 (s, t)) (LevelTwoRoughPath.levelOne 𝕏 (s, t)) := by
  have h := (LevelTwoRoughPath.levelTwo_chen 𝕏 s t s).symm
  rw [LevelTwoRoughPath.levelTwo_diag, LevelTwoRoughPath.levelOne_swap 𝕏 s t, map_neg,
    ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

theorem LevelTwoRoughPath.levelOne_holder_bound (𝕏 : LevelTwoRoughPath B α T) (s t : T) :
    ‖LevelTwoRoughPath.levelOne 𝕏 (s, t)‖ ≤ ‖𝕏.1.1‖ * dist s t ^ (α : ℝ) :=
  𝕏.1.1.norm_apply_le s t

theorem LevelTwoRoughPath.levelTwo_holder_bound (𝕏 : LevelTwoRoughPath B α T) (s t : T) :
    ‖LevelTwoRoughPath.levelTwo 𝕏 (s, t)‖ ≤ ‖𝕏.1.2‖ * dist s t ^ (2 * (α : ℝ)) := by
  rw [LevelTwoRoughPath.levelTwo_def]
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using 𝕏.1.2.norm_apply_le s t

private lemma levelOnePath_holderOnWith {a b : ℝ} (hab : a ≤ b)
    (𝕏 : LevelTwoRoughPath B α (Icc a b)) (t₀ : Icc a b) :
    HolderOnWith ‖𝕏.1.1‖₊ α (fun t : ℝ ↦ LevelTwoRoughPath.levelOne 𝕏 (t₀, projIcc a b hab t))
      (Icc a b) := by
  intro s hs t ht
  have hs' : projIcc a b hab s = ⟨s, hs⟩ := by ext; simp [projIcc_of_mem hab hs]
  have ht' : projIcc a b hab t = ⟨t, ht⟩ := by ext; simp [projIcc_of_mem hab ht]
  have hdiff : LevelTwoRoughPath.levelOne 𝕏 (t₀, projIcc a b hab s) -
      LevelTwoRoughPath.levelOne 𝕏 (t₀, projIcc a b hab t) =
      LevelTwoRoughPath.levelOne 𝕏 (⟨t, ht⟩, ⟨s, hs⟩) := by
    rw [hs', ht', LevelTwoRoughPath.levelOne_add 𝕏 t₀ ⟨t, ht⟩ ⟨s, hs⟩]; abel
  have hnorm : dist (LevelTwoRoughPath.levelOne 𝕏 (t₀, projIcc a b hab s))
      (LevelTwoRoughPath.levelOne 𝕏 (t₀, projIcc a b hab t)) ≤
      ‖𝕏.1.1‖ * dist s t ^ (α : ℝ) := by
    rw [dist_eq_norm, hdiff]
    exact (LevelTwoRoughPath.levelOne_holder_bound 𝕏 ⟨t, ht⟩ ⟨s, hs⟩).trans_eq (by
      rw [Subtype.dist_eq, dist_comm])
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal hnorm

/-- The anchored first-level trajectory `t ↦ 𝕏¹(t₀, projIcc a b hab t)` of an `α`-Hölder
level-two rough path (`0 < α`) has finite `(1 / α)`-variation on `[a, b]`. -/
theorem LevelTwoRoughPath.levelOnePath_hasFinitePVariationOn {a b : ℝ} (hab : a ≤ b)
    (hα : 0 < α) (𝕏 : LevelTwoRoughPath B α (Icc a b)) (t₀ : Icc a b) :
    HasFinitePVariationOn (1 / (α : ℝ))
      (fun t : ℝ ↦ LevelTwoRoughPath.levelOne 𝕏 (t₀, projIcc a b hab t)) (Icc a b) :=
  hasFinitePVariationOn_one_div_of_holderOnWith hα ⟨‖𝕏.1.1‖₊, levelOnePath_holderOnWith hab 𝕏 t₀⟩

/-- Explicit `(1 / α)`-variation bound for the first-level trajectory of a level-two rough path on
any subinterval `[u, v] ⊆ [a, b]`. -/
theorem LevelTwoRoughPath.levelOnePath_pVariationSeminorm_le {a b : ℝ} (hab : a ≤ b)
    (hα : 0 < α) (𝕏 : LevelTwoRoughPath B α (Icc a b)) (t₀ : Icc a b)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    pVariationSeminorm (1 / (α : ℝ))
      (fun t : ℝ ↦ LevelTwoRoughPath.levelOne 𝕏 (t₀, projIcc a b hab t)) (Icc u v) ≤
      ‖𝕏.1.1‖ * (v - u) ^ (α : ℝ) := by
  have hsub := (levelOnePath_holderOnWith hab 𝕏 t₀).mono (Icc_subset_Icc hu.1 hv.2)
  have hpv := pVariationSeminorm_one_div_le_holderSeminormOn hα huv ⟨‖𝕏.1.1‖₊, hsub⟩
  have hle : holderSeminormOn α
      (fun t : ℝ ↦ LevelTwoRoughPath.levelOne 𝕏 (t₀, projIcc a b hab t)) (Icc u v) ≤ ‖𝕏.1.1‖ :=
    NNReal.coe_le_coe.mpr (HolderOnWith.nnHolderSeminormOn_le hsub)
  exact hpv.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (sub_nonneg.mpr huv) _))

end

/-! ### 2. Weakly geometric rough paths and canonical Young / $C^1$ lifts -/

section

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Unnormalized symmetric sum `x + σ x` relative to a continuous linear map `σ : W →L[ℝ] W`
(without a `1/2` scaling factor or involution hypothesis on `σ`). -/
@[expose] def symPart (σ : W →L[ℝ] W) (x : W) : W := x + σ x

theorem symPart_def (σ : W →L[ℝ] W) (x : W) : symPart σ x = x + σ x := rfl

@[simp, grind =] theorem symPart_add (σ : W →L[ℝ] W) (x y : W) :
    symPart σ (x + y) = symPart σ x + symPart σ y := by
  simp only [symPart_def, map_add]; abel

@[simp, grind =] theorem symPart_smul (σ : W →L[ℝ] W) (c : ℝ) (x : W) :
    symPart σ (c • x) = c • symPart σ x := by
  simp only [symPart_def, map_smul, smul_add]

@[simp, grind =] theorem symPart_sub (σ : W →L[ℝ] W) (x y : W) :
    symPart σ (x - y) = symPart σ x - symPart σ y := by
  simp only [symPart_def, map_sub]; abel

/-- A level-two rough path `𝕏 : LevelTwoRoughPath B α T` is *weakly geometric* relative to
`σ : W →L[ℝ] W` if every pair `(s, t)` satisfies the step-2 geometric shuffle identity
`𝕏²_{s, t} + σ(𝕏²_{s, t}) = B(𝕏¹_{s, t}, 𝕏¹_{s, t})`. -/
@[expose] def IsWeaklyGeometricRoughPath (B : V →L[ℝ] V →L[ℝ] W) (σ : W →L[ℝ] W)
    {α : ℝ≥0} {T : Type*} [PseudoMetricSpace T] (𝕏 : LevelTwoRoughPath B α T) : Prop :=
  ∀ s t : T, RoughPath.IsGeometricStepTwo B.toLinearMap₁₂ σ.toLinearMap
    (LevelTwoRoughPath.levelOne 𝕏 (s, t), LevelTwoRoughPath.levelTwo 𝕏 (s, t))

theorem isWeaklyGeometricRoughPath_def (B : V →L[ℝ] V →L[ℝ] W) (σ : W →L[ℝ] W)
    {α : ℝ≥0} {T : Type*} [PseudoMetricSpace T] (𝕏 : LevelTwoRoughPath B α T) :
    IsWeaklyGeometricRoughPath B σ 𝕏 =
      (∀ s t : T, RoughPath.IsGeometricStepTwo B.toLinearMap₁₂ σ.toLinearMap
        (LevelTwoRoughPath.levelOne 𝕏 (s, t), LevelTwoRoughPath.levelTwo 𝕏 (s, t))) := rfl

theorem isWeaklyGeometricRoughPath_iff {B : V →L[ℝ] V →L[ℝ] W}
    {σ : W →L[ℝ] W} {α : ℝ≥0} {T : Type*} [PseudoMetricSpace T]
    {𝕏 : LevelTwoRoughPath B α T} :
    IsWeaklyGeometricRoughPath B σ 𝕏 ↔
      ∀ s t : T, LevelTwoRoughPath.levelTwo 𝕏 (s, t) + σ (LevelTwoRoughPath.levelTwo 𝕏 (s, t)) =
        B (LevelTwoRoughPath.levelOne 𝕏 (s, t)) (LevelTwoRoughPath.levelOne 𝕏 (s, t)) := by
  simp only [isWeaklyGeometricRoughPath_def, RoughPath.isGeometricStepTwo_iff]; rfl

theorem IsWeaklyGeometricRoughPath.symPart_eq {B : V →L[ℝ] V →L[ℝ] W} {σ : W →L[ℝ] W}
    {α : ℝ≥0} {T : Type*} [PseudoMetricSpace T] {𝕏 : LevelTwoRoughPath B α T}
    (h𝕏 : IsWeaklyGeometricRoughPath B σ 𝕏) (s t : T) :
    symPart σ (LevelTwoRoughPath.levelTwo 𝕏 (s, t)) =
      B (LevelTwoRoughPath.levelOne 𝕏 (s, t)) (LevelTwoRoughPath.levelOne 𝕏 (s, t)) :=
  isWeaklyGeometricRoughPath_iff.mp h𝕏 s t

/-- Reversal symmetry of weakly geometric rough paths: `σ (𝕏²_{s, t}) = 𝕏²_{t, s}`. -/
theorem IsWeaklyGeometricRoughPath.apply_swap_eq {B : V →L[ℝ] V →L[ℝ] W} {σ : W →L[ℝ] W}
    {α : ℝ≥0} {T : Type*} [PseudoMetricSpace T] {𝕏 : LevelTwoRoughPath B α T}
    (h𝕏 : IsWeaklyGeometricRoughPath B σ 𝕏) (s t : T) :
    σ (LevelTwoRoughPath.levelTwo 𝕏 (s, t)) = LevelTwoRoughPath.levelTwo 𝕏 (t, s) := by
  have h1 := h𝕏.symPart_eq s t
  have h2 := LevelTwoRoughPath.levelTwo_swap_add 𝕏 s t
  rw [symPart_def] at h1
  exact add_left_cancel (h1.trans h2.symm)

theorem isWeaklyGeometricRoughPath_iff_mem_geometricHolderRoughPathSet
    {B : V →L[ℝ] V →L[ℝ] W} {σ : W →L[ℝ] W} {α : ℝ≥0} {T : Type*} [PseudoMetricSpace T]
    {𝕏 : LevelTwoRoughPath B α T} :
    IsWeaklyGeometricRoughPath B σ 𝕏 ↔
      𝕏.1 ∈ RoughPath.geometricHolderRoughPathSet B σ α T := by
  rw [RoughPath.mem_geometricHolderRoughPathSet_iff]
  exact ⟨fun h ↦ ⟨𝕏.2, h⟩, fun h ↦ h.2⟩

/-- Coercion of a weakly geometric `LevelTwoRoughPath` into `RoughPath.GeometricHolderRoughPath`. -/
@[expose] def IsWeaklyGeometricRoughPath.toGeometricHolderRoughPath
    {B : V →L[ℝ] V →L[ℝ] W} {σ : W →L[ℝ] W} {α : ℝ≥0} {T : Type*} [PseudoMetricSpace T]
    {𝕏 : LevelTwoRoughPath B α T} (h𝕏 : IsWeaklyGeometricRoughPath B σ 𝕏) :
    RoughPath.GeometricHolderRoughPath B σ α T :=
  ⟨𝕏.1, 𝕏.2, h𝕏⟩

/-- Coercion of a `RoughPath.GeometricHolderRoughPath` to `LevelTwoRoughPath`. -/
@[expose] def ofGeometricHolderRoughPath {B : V →L[ℝ] V →L[ℝ] W} {σ : W →L[ℝ] W}
    {α : ℝ≥0} {T : Type*} [PseudoMetricSpace T]
    (𝕏 : RoughPath.GeometricHolderRoughPath B σ α T) : LevelTwoRoughPath B α T :=
  ⟨𝕏.1, 𝕏.2.1⟩

theorem isWeaklyGeometricRoughPath_ofGeometricHolderRoughPath
    {B : V →L[ℝ] V →L[ℝ] W} {σ : W →L[ℝ] W} {α : ℝ≥0} {T : Type*} [PseudoMetricSpace T]
    (𝕏 : RoughPath.GeometricHolderRoughPath B σ α T) :
    IsWeaklyGeometricRoughPath B σ (ofGeometricHolderRoughPath 𝕏) :=
  𝕏.2.2

section

/-- Canonical second-level Young iterated integral $\int_s^t B(x_r - x_s)\,\mathrm{d}x_r
= \int_s^t B(x)\,\mathrm{d}x - B(x_s)(x_t - x_s)$. -/
@[expose] noncomputable def youngIteratedIntegral (B : V →L[ℝ] V →L[ℝ] W) (x : ℝ → V)
    (st : ℝ × ℝ) : W :=
  youngIntegral (B ∘ x) x st - B (x st.1) (x st.2 - x st.1)

theorem youngIteratedIntegral_def (B : V →L[ℝ] V →L[ℝ] W) (x : ℝ → V) (st : ℝ × ℝ) :
    youngIteratedIntegral B x st = youngIntegral (B ∘ x) x st - B (x st.1) (x st.2 - x st.1) :=
  rfl

/-- Composition of an `α`-Hölder path with a continuous bilinear map `B` preserves `α`-Hölder
regularity with scaled constant `‖B‖₊ * C`. -/
theorem holderOnWith_clm_comp (B : V →L[ℝ] V →L[ℝ] W) {C α : ℝ≥0} {x : ℝ → V}
    {S : Set ℝ} (hx : HolderOnWith C α x S) :
    HolderOnWith (‖B‖₊ * C) α (B ∘ x) S := by
  intro s hs t ht
  have hle : dist (B (x s)) (B (x t)) ≤ ‖B‖ * dist (x s) (x t) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact B.le_opNorm _
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    NNReal.coe_mul, coe_nnNorm, mul_assoc]
  exact ENNReal.ofReal_le_ofReal
    (hle.trans (mul_le_mul_of_nonneg_left (hx.dist_le hs ht) (norm_nonneg B)))

omit [NormedSpace ℝ V] in
/-- First-level two-parameter Hölder regularity of `x t - x s` on `[a, b]`. -/
theorem youngLift_levelOne_holder {a b : ℝ} {C α : ℝ≥0} {x : ℝ → V}
    (hx : HolderOnWith C α x (Icc a b)) :
    RoughPath.TwoParamHolderWith C α
      (fun st : Icc a b × Icc a b ↦ x (st.2 : ℝ) - x (st.1 : ℝ)) := by
  intro s t
  simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs, abs_sub_comm] using
    hx.dist_le t.2 s.2

variable [CompleteSpace W]

/-- Exact Chen identity for `youngIteratedIntegral B x` in the Young regime `α > 1/2`. -/
theorem youngIteratedIntegral_chen (B : V →L[ℝ] V →L[ℝ] W) {a b : ℝ} {α C : ℝ≥0}
    (hα : (1 / 2 : ℝ) < (α : ℝ)) {x : ℝ → V} (hx : HolderOnWith C α x (Icc a b))
    {s u t : ℝ} (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) :
    youngIteratedIntegral B x (s, t) =
      youngIteratedIntegral B x (s, u) + youngIteratedIntegral B x (u, t) +
        B (x u - x s) (x t - x u) := by
  have hα_pos : 0 < α := NNReal.coe_pos.mp (by linarith)
  have hchas := RoughPath.isChaslesAdditiveOn_youngIntegral_of_holderOnWith hα_pos hα_pos
    (by linarith) hx (holderOnWith_clm_comp B hx) hs hu ht
  simp only [youngIteratedIntegral_def]
  change RoughPath.youngIntegral (B ∘ x) x (s, t) - B (x s) (x t - x s) =
    (RoughPath.youngIntegral (B ∘ x) x (s, u) - B (x s) (x u - x s)) +
      (RoughPath.youngIntegral (B ∘ x) x (u, t) - B (x u) (x t - x u)) +
      B (x u - x s) (x t - x u)
  rw [hchas]; simp only [map_sub, sub_apply]; abel

private lemma sigma_youngIntegral_eq_flip (B : V →L[ℝ] V →L[ℝ] W) {σ : W →L[ℝ] W}
    (hσB : ∀ u v : V, σ (B u v) = B v u) {a b : ℝ} {α C : ℝ≥0}
    (hα : (1 / 2 : ℝ) < (α : ℝ)) {x : ℝ → V} (hx : HolderOnWith C α x (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    σ (youngIntegral (B ∘ x) x (s, t)) = youngIntegral (B.flip ∘ x) x (s, t) := by
  have hα_pos : 0 < α := NNReal.coe_pos.mp (by linarith)
  let p : ℝ := 1 / (α : ℝ)
  have hp : 0 < p := one_div_pos.mpr (NNReal.coe_pos.mpr hα_pos)
  have hpp : 1 < 1 / p + 1 / p := by simp [p]; linarith
  have hcx := hx.continuousOn hα_pos
  have hpx := hasFinitePVariationOn_one_div_of_holderOnWith hα_pos ⟨C, hx⟩
  have hcBx := B.continuous.comp_continuousOn hcx
  have hpBx := hasFinitePVariationOn_one_div_of_holderOnWith hα_pos
    ⟨‖B‖₊ * C, holderOnWith_clm_comp B hx⟩
  have hcBfx := B.flip.continuous.comp_continuousOn hcx
  have hpBfx := hasFinitePVariationOn_one_div_of_holderOnWith hα_pos
    ⟨‖B.flip‖₊ * C, holderOnWith_clm_comp B.flip hx⟩
  have hle : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      σ (youngIntegral (B ∘ x) x (u, v)) = youngIntegral (B.flip ∘ x) x (u, v) :=
        fun u v hu hv huv ↦ by
    have ht1 := RoughPath.tendsto_dyadicGermSum_sewingMap
      (RoughPath.isControlOn_youngVarControl hp hp hpBx hpx)
      (RoughPath.continuousOn_youngVarControl hp hp hcBx hpBx hcx hpx)
      hpp zero_le_one (RoughPath.norm_germCoboundary_youngGerm_le_pVar hp hp hpBx hpx) hu hv huv
    have ht2 := RoughPath.tendsto_dyadicGermSum_sewingMap
      (RoughPath.isControlOn_youngVarControl hp hp hpBfx hpx)
      (RoughPath.continuousOn_youngVarControl hp hp hcBfx hpBfx hcx hpx)
      hpp zero_le_one (RoughPath.norm_germCoboundary_youngGerm_le_pVar hp hp hpBfx hpx) hu hv huv
    have hsum : (fun n ↦ σ (RoughPath.dyadicGermSum n (RoughPath.youngGerm (B ∘ x) x) (u, v))) =
        fun n ↦ RoughPath.dyadicGermSum n (RoughPath.youngGerm (B.flip ∘ x) x) (u, v) := by
      funext n
      simp only [RoughPath.dyadicGermSum_apply, RoughPath.partitionGermSum_def, map_sum,
        RoughPath.youngGerm_apply, Function.comp_apply, ContinuousLinearMap.flip_apply]
      refine Finset.sum_congr rfl fun k _ ↦ hσB _ _
    have ht1' : Tendsto
        (fun n ↦ σ (RoughPath.dyadicGermSum n (RoughPath.youngGerm (B ∘ x) x) (u, v)))
        atTop (𝓝 (σ (RoughPath.sewingMap (RoughPath.youngGerm (B ∘ x) x) (u, v)))) :=
      (σ.continuous.tendsto _).comp ht1
    change σ (RoughPath.youngIntegral (B ∘ x) x (u, v)) =
      RoughPath.youngIntegral (B.flip ∘ x) x (u, v)
    simp only [RoughPath.youngIntegral_apply]
    exact tendsto_nhds_unique ht1' (by rw [hsum]; exact ht2)
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · change σ (RoughPath.youngIntegral (B ∘ x) x (s, t)) =
      RoughPath.youngIntegral (B.flip ∘ x) x (s, t)
    rw [RoughPath.youngIntegral_swap_of_pVar hp hp hpp hcBx hpBx hcx hpx ht hs,
      RoughPath.youngIntegral_swap_of_pVar hp hp hpp hcBfx hpBfx hcx hpx ht hs, map_neg]
    exact congrArg Neg.neg (hle ht hs hts.le)

/-- Shuffle symmetry of `youngIteratedIntegral B x` in the Young regime `α > 1/2`. -/
theorem youngIteratedIntegral_symPart (B : V →L[ℝ] V →L[ℝ] W) {σ : W →L[ℝ] W}
    (hσB : ∀ u v : V, σ (B u v) = B v u) {a b : ℝ} {α C : ℝ≥0}
    (hα : (1 / 2 : ℝ) < (α : ℝ)) {x : ℝ → V} (hx : HolderOnWith C α x (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    symPart σ (youngIteratedIntegral B x (s, t)) = B (x t - x s) (x t - x s) := by
  have hα_pos : 0 < α := NNReal.coe_pos.mp (by linarith)
  let p : ℝ := 1 / (α : ℝ)
  have hp : 0 < p := one_div_pos.mpr (NNReal.coe_pos.mpr hα_pos)
  have hpp : 1 < 1 / p + 1 / p := by simp [p]; linarith
  have hcx := hx.continuousOn hα_pos
  have hpx := hasFinitePVariationOn_one_div_of_holderOnWith hα_pos ⟨C, hx⟩
  have hibp := youngIntegral_integrationByParts hp hp hpp B hcx hpx hcx hpx hs ht
  have hsig := sigma_youngIntegral_eq_flip B hσB hα hx hs ht
  rw [symPart_def, youngIteratedIntegral_def]; dsimp only
  rw [map_sub σ, hsig, hσB]
  have hsub1 : (youngIntegral (B ∘ x) x (s, t) - B (x s) (x t - x s)) +
      (youngIntegral (B.flip ∘ x) x (s, t) - B (x t - x s) (x s)) =
      (B (x t) (x t) - B (x s) (x s)) - B (x s) (x t - x s) - B (x t - x s) (x s) := by
    rw [← hibp]; abel
  rw [hsub1]; simp only [map_sub, sub_apply]; abel

/-- Second-level `(2 * α)`-Hölder estimate for `youngIteratedIntegral B x` on `[a, b]`. -/
theorem youngLift_levelTwo_holder (B : V →L[ℝ] V →L[ℝ] W) {a b : ℝ} {α C : ℝ≥0}
    (hα : (1 / 2 : ℝ) < (α : ℝ)) {x : ℝ → V} (hx : HolderOnWith C α x (Icc a b)) :
    ∃ K : ℝ≥0, RoughPath.TwoParamHolderWith K (2 * α)
      (fun st : Icc a b × Icc a b ↦ youngIteratedIntegral B x ((st.1 : ℝ), (st.2 : ℝ))) := by
  have hα_pos : 0 < α := NNReal.coe_pos.mp (by linarith)
  have h1mr : 0 < 1 - (2 : ℝ) ^ (1 - (α : ℝ) - (α : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  let K0 : ℝ := ((‖B‖ * (C : ℝ) * (C : ℝ)) / (1 - (2 : ℝ) ^ (1 - (α : ℝ) - (α : ℝ)))) +
    ‖B‖ * (C : ℝ) * (C : ℝ)
  have hK0 : 0 ≤ K0 := by positivity
  refine ⟨⟨K0, hK0⟩, fun s t ↦ ?_⟩
  have hBx := holderOnWith_clm_comp B hx
  have hord : ∀ ⦃u v : Icc a b⦄, (u : ℝ) ≤ (v : ℝ) →
      ‖youngIteratedIntegral B x ((u : ℝ), (v : ℝ))‖ ≤
        ((‖B‖ * (C : ℝ) * (C : ℝ)) / (1 - (2 : ℝ) ^ (1 - (α : ℝ) - (α : ℝ)))) *
          ((v : ℝ) - (u : ℝ)) ^ ((α : ℝ) + (α : ℝ)) := fun u v huv ↦ by
    have hb := RoughPath.norm_youngIntegral_sub_youngGerm_le_of_holderOnWith
      hα_pos hα_pos (by linarith) hx hBx u.2 v.2 huv
    simpa only [youngIteratedIntegral_def, Function.comp_apply, NNReal.coe_mul, coe_nnNorm,
      mul_assoc] using hb
  rcases le_or_gt (s : ℝ) (t : ℝ) with hst | hts
  · have h1 := hord hst
    have hd : ((t : ℝ) - (s : ℝ)) ^ ((α : ℝ) + (α : ℝ)) = dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst),
        NNReal.coe_mul, NNReal.coe_ofNat, two_mul]
    refine h1.trans ?_
    rw [hd]
    exact mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg le_rfl (by positivity))
      (Real.rpow_nonneg dist_nonneg _)
  · let p : ℝ := 1 / (α : ℝ)
    have hp : 0 < p := one_div_pos.mpr (NNReal.coe_pos.mpr hα_pos)
    have hpp : 1 < 1 / p + 1 / p := by simp [p]; linarith
    have hcx := hx.continuousOn hα_pos
    have hpx := hasFinitePVariationOn_one_div_of_holderOnWith hα_pos ⟨C, hx⟩
    have hcBx := B.continuous.comp_continuousOn hcx
    have hpBx := hasFinitePVariationOn_one_div_of_holderOnWith hα_pos ⟨‖B‖₊ * C, hBx⟩
    have hswap : youngIntegral (B ∘ x) x ((s : ℝ), (t : ℝ)) =
        -youngIntegral (B ∘ x) x ((t : ℝ), (s : ℝ)) := by
      change RoughPath.youngIntegral (B ∘ x) x ((s : ℝ), (t : ℝ)) =
        -RoughPath.youngIntegral (B ∘ x) x ((t : ℝ), (s : ℝ))
      exact RoughPath.youngIntegral_swap_of_pVar hp hp hpp hcBx hpBx hcx hpx t.2 s.2
    have hsplit : youngIteratedIntegral B x ((s : ℝ), (t : ℝ)) =
        -youngIteratedIntegral B x ((t : ℝ), (s : ℝ)) +
          B (x (s : ℝ) - x (t : ℝ)) (x (s : ℝ) - x (t : ℝ)) := by
      simp only [youngIteratedIntegral_def, hswap, map_sub, sub_apply]; abel
    have h1 := hord hts.le
    have hxs : ‖x (s : ℝ) - x (t : ℝ)‖ ≤ (C : ℝ) * ((s : ℝ) - (t : ℝ)) ^ (α : ℝ) := by
      simpa only [dist_eq_norm, Real.dist_eq, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hts.le)] using hx.dist_le s.2 t.2
    have hquad : ‖B (x (s : ℝ) - x (t : ℝ)) (x (s : ℝ) - x (t : ℝ))‖ ≤
        ‖B‖ * (C : ℝ) * (C : ℝ) * ((s : ℝ) - (t : ℝ)) ^ ((α : ℝ) + (α : ℝ)) := by
      have hmul : ‖B (x (s : ℝ) - x (t : ℝ)) (x (s : ℝ) - x (t : ℝ))‖ ≤
          ‖B‖ * ‖x (s : ℝ) - x (t : ℝ)‖ * ‖x (s : ℝ) - x (t : ℝ)‖ :=
        ((B _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
      have hst_pos : 0 < (s : ℝ) - (t : ℝ) := sub_pos.mpr hts
      have hr : ((s : ℝ) - (t : ℝ)) ^ (α : ℝ) * ((s : ℝ) - (t : ℝ)) ^ (α : ℝ) =
          ((s : ℝ) - (t : ℝ)) ^ ((α : ℝ) + (α : ℝ)) := (Real.rpow_add hst_pos _ _).symm
      calc ‖B (x (s : ℝ) - x (t : ℝ)) (x (s : ℝ) - x (t : ℝ))‖
          ≤ ‖B‖ * ‖x (s : ℝ) - x (t : ℝ)‖ * ‖x (s : ℝ) - x (t : ℝ)‖ := hmul
        _ ≤ ‖B‖ * ((C : ℝ) * ((s : ℝ) - (t : ℝ)) ^ (α : ℝ)) *
              ((C : ℝ) * ((s : ℝ) - (t : ℝ)) ^ (α : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hxs (norm_nonneg B)) hxs (norm_nonneg _)
              (mul_nonneg (norm_nonneg B) (mul_nonneg (NNReal.coe_nonneg _)
                (Real.rpow_nonneg hst_pos.le _)))
        _ = _ := by rw [← hr]; ring
    have hd : ((s : ℝ) - (t : ℝ)) ^ ((α : ℝ) + (α : ℝ)) = dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts.le),
        NNReal.coe_mul, NNReal.coe_ofNat, two_mul]
    dsimp only; rw [hsplit]
    calc ‖-youngIteratedIntegral B x ((t : ℝ), (s : ℝ)) +
            B (x (s : ℝ) - x (t : ℝ)) (x (s : ℝ) - x (t : ℝ))‖
        ≤ ‖youngIteratedIntegral B x ((t : ℝ), (s : ℝ))‖ +
            ‖B (x (s : ℝ) - x (t : ℝ)) (x (s : ℝ) - x (t : ℝ))‖ := by
          rw [← norm_neg (youngIteratedIntegral B x ((t : ℝ), (s : ℝ)))]; exact norm_add_le _ _
      _ ≤ ((‖B‖ * (C : ℝ) * (C : ℝ)) / (1 - (2 : ℝ) ^ (1 - (α : ℝ) - (α : ℝ)))) *
            ((s : ℝ) - (t : ℝ)) ^ ((α : ℝ) + (α : ℝ)) +
            ‖B‖ * (C : ℝ) * (C : ℝ) * ((s : ℝ) - (t : ℝ)) ^ ((α : ℝ) + (α : ℝ)) :=
          add_le_add h1 hquad
      _ = (K0 : ℝ) * dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by rw [hd]; dsimp [K0]; ring

/-- Canonical lift of an $\alpha$-Hölder path `x : ℝ → V` (`α > 1/2`) on `[a, b]` to a
`LevelTwoRoughPath B α (Icc a b)` via `youngIteratedIntegral`. -/
@[expose] noncomputable def youngLiftRoughPath {a b : ℝ} (B : V →L[ℝ] V →L[ℝ] W)
    {α : ℝ≥0} (hα : (1 / 2 : ℝ) < (α : ℝ)) {C : ℝ≥0} {x : ℝ → V}
    (hx : HolderOnWith C α x (Icc a b)) :
    LevelTwoRoughPath B α (Icc a b) :=
  let hK2 := (youngLift_levelTwo_holder B hα hx).choose_spec
  let X₁ := RoughPath.TwoParamHolderSpace.ofHolderWith C _ (youngLift_levelOne_holder hx)
  let X₂ := RoughPath.TwoParamHolderSpace.ofHolderWith _ _ hK2
  ⟨(X₁, X₂), by
    intro s u t
    rw [RoughPath.chenMul_def]
    refine Prod.ext ?_ ?_
    · simp only [X₁, RoughPath.TwoParamHolderSpace.ofHolderWith_apply]; abel
    · simp only [X₁, X₂, RoughPath.TwoParamHolderSpace.ofHolderWith_apply,
        ContinuousLinearMap.toLinearMap₁₂_apply]
      exact youngIteratedIntegral_chen B hα hx s.2 u.2 t.2⟩

@[simp, grind =] theorem youngLiftRoughPath_levelOne {a b : ℝ} (B : V →L[ℝ] V →L[ℝ] W)
    {α : ℝ≥0} (hα : (1 / 2 : ℝ) < (α : ℝ)) {C : ℝ≥0} {x : ℝ → V}
    (hx : HolderOnWith C α x (Icc a b)) (s t : Icc a b) :
    LevelTwoRoughPath.levelOne (youngLiftRoughPath B hα hx) (s, t) = x (t : ℝ) - x (s : ℝ) :=
  rfl

@[simp, grind =] theorem youngLiftRoughPath_levelTwo {a b : ℝ} (B : V →L[ℝ] V →L[ℝ] W)
    {α : ℝ≥0} (hα : (1 / 2 : ℝ) < (α : ℝ)) {C : ℝ≥0} {x : ℝ → V}
    (hx : HolderOnWith C α x (Icc a b)) (s t : Icc a b) :
    LevelTwoRoughPath.levelTwo (youngLiftRoughPath B hα hx) (s, t) =
      youngIteratedIntegral B x ((s : ℝ), (t : ℝ)) :=
  rfl

/-- Every Young rough-path lift (`α > 1/2`) is weakly geometric whenever `σ (B u v) = B v u`. -/
theorem isWeaklyGeometricRoughPath_youngLiftRoughPath {a b : ℝ}
    (B : V →L[ℝ] V →L[ℝ] W) {σ : W →L[ℝ] W} (hσB : ∀ u v : V, σ (B u v) = B v u)
    {α : ℝ≥0} (hα : (1 / 2 : ℝ) < (α : ℝ)) {C : ℝ≥0} {x : ℝ → V}
    (hx : HolderOnWith C α x (Icc a b)) :
    IsWeaklyGeometricRoughPath B σ (youngLiftRoughPath B hα hx) :=
  isWeaklyGeometricRoughPath_iff.mpr fun s t ↦ by
    simpa only [youngLiftRoughPath_levelOne, youngLiftRoughPath_levelTwo, symPart_def] using
      youngIteratedIntegral_symPart B hσB hα hx s.2 t.2

/-- Any globally $C^1$ path `x : ℝ → V` satisfies `HolderOnWith C 1 x (Icc a b)` for some
`C : ℝ≥0`. -/
theorem contDiff_one_holderOnWith (a b : ℝ) {x : ℝ → V} (hx : ContDiff ℝ 1 x) :
    ∃ C : ℝ≥0, HolderOnWith C 1 x (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hx.continuous_fderiv (by simp)).continuousOn (s := Icc a b))
  let C : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  refine ⟨C, holderOnWith_one.mpr ?_⟩
  refine (convex_Icc a b).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun t _ ↦ (hx.differentiable (by simp)) t) (fun t ht ↦ ?_)
  exact NNReal.coe_le_coe.mp ((hM t ht).trans (le_max_left _ _))

/-- Canonical weakly geometric rough path lift of any globally $C^1$ path `x : ℝ → V` on
`[a, b]`. -/
@[expose] noncomputable def contDiffOneYoungLiftRoughPath (a b : ℝ) (B : V →L[ℝ] V →L[ℝ] W)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) : LevelTwoRoughPath B 1 (Icc a b) :=
  youngLiftRoughPath B (by norm_num) (contDiff_one_holderOnWith a b hx).choose_spec

theorem isWeaklyGeometricRoughPath_contDiff_one (a b : ℝ) (B : V →L[ℝ] V →L[ℝ] W)
    {σ : W →L[ℝ] W} (hσB : ∀ u v : V, σ (B u v) = B v u)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) :
    IsWeaklyGeometricRoughPath B σ (contDiffOneYoungLiftRoughPath a b B hx) :=
  isWeaklyGeometricRoughPath_youngLiftRoughPath B hσB (by norm_num)
    (contDiff_one_holderOnWith a b hx).choose_spec

end

end

/-! ### 3. Controlled rough paths, Lyons' rough integral, and canonical examples -/

section

variable {V W F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Lyons' rough integration theorem for controlled rough paths** (`1/3 < α`):
for any level-two rough path `𝕏 : LevelTwoRoughPath B α (Icc a b)`, compatible contraction
`Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)`, and `𝕏`-controlled path
`Y : RoughPath.ControlledPath α a b hab 𝕏.1.1 (V →L[ℝ] F)`, the rough integral
`I = RoughPath.roughIntegral hab 𝕏 Λ Y` is Chasles-additive on `[a, b]`, satisfies the $3\alpha$
Lyons sewing remainder bound, and yields a controlled path `(Z, Y)` with `Z.deriv = Y.path`. -/
theorem lyons_roughIntegral_controlledPath {a b : ℝ} (hab : a ≤ b)
    {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0} (hα : (1 / 3 : ℝ) < (α : ℝ))
    (𝕏 : LevelTwoRoughPath B α (Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (Y : RoughPath.ControlledPath α a b hab 𝕏.1.1 (V →L[ℝ] F)) :
    let I := RoughPath.roughIntegral hab 𝕏 Λ Y
    let Z := RoughPath.roughIntegralControlled hab 𝕏 Λ hΛ hα Y
    (∀ s u t : Icc a b, I (s, t) = I (s, u) + I (u, t)) ∧
    (∀ ⦃s t : Icc a b⦄, s ≤ t →
      ‖I (s, t) - Y.path s (LevelTwoRoughPath.levelOne 𝕏 (s, t)) -
          Λ (Y.deriv s) (LevelTwoRoughPath.levelTwo 𝕏 (s, t))‖ ≤
        (RoughPath.roughCoboundaryConst 𝕏 Λ Y /
          (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ)))) * ((t : ℝ) - (s : ℝ)) ^ (3 * (α : ℝ))) ∧
    (Z.path = RoughPath.roughIntegralPath hab 𝕏 Λ Y ∧ Z.deriv = Y.path ∧
      ‖Z‖ ≤ RoughPath.roughIntegralBoundConst a b 𝕏 Λ * ‖Y‖) := by
  refine ⟨RoughPath.roughIntegral_add_chasles 𝕏 Λ hΛ hα Y,
    fun s t hst ↦ RoughPath.norm_roughIntegral_sub_le_of_le 𝕏 Λ hΛ hα Y hst,
    RoughPath.roughIntegralControlled_path hab 𝕏 Λ hΛ hα Y,
    RoughPath.roughIntegralControlled_deriv hab 𝕏 Λ hΛ hα Y,
    RoughPath.norm_roughIntegralControlled_le hab 𝕏 Λ hΛ hα Y⟩

/-- Uniqueness of Lyons' rough integral among ordered-additive maps within $O((t - s)^{3\alpha})$
of the compensated rough germ on `[a, b]` (`1/3 < α`). -/
theorem lyons_roughIntegral_unique {a b C : ℝ} (hab : a ≤ b)
    {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0} (hα : (1 / 3 : ℝ) < (α : ℝ))
    (𝕏 : LevelTwoRoughPath B α (Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (Y : RoughPath.ControlledPath α a b hab 𝕏.1.1 (V →L[ℝ] F))
    {J : ℝ × ℝ → F} (hJ : RoughPath.IsOrderedAdditiveOn J (Icc a b))
    (hJ_bd : ∀ ⦃s t : Icc a b⦄, s ≤ t →
      ‖J ((s : ℝ), (t : ℝ)) - Y.path s (LevelTwoRoughPath.levelOne 𝕏 (s, t)) -
          Λ (Y.deriv s) (LevelTwoRoughPath.levelTwo 𝕏 (s, t))‖ ≤
        C * ((t : ℝ) - (s : ℝ)) ^ (3 * (α : ℝ))) :
    ∀ ⦃s t : Icc a b⦄, s ≤ t → J ((s : ℝ), (t : ℝ)) = RoughPath.roughIntegral hab 𝕏 Λ Y (s, t) := by
  let ω : ℝ × ℝ → ℝ := fun st ↦ max (st.2 - st.1) 0
  have hω := isControlFunction_timeSub (Icc a b)
  have hcont : ContinuousOn ω (Icc a b ×ˢ Icc a b) :=
    ((continuous_snd.sub continuous_fst).max continuous_const).continuousOn
  have h3α : 1 < 3 * (α : ℝ) := by linarith
  let I' : ℝ × ℝ → F := fun st ↦
    if hs : st.1 ∈ Icc a b then
      if ht : st.2 ∈ Icc a b then RoughPath.roughIntegral hab 𝕏 Λ Y (⟨st.1, hs⟩, ⟨st.2, ht⟩)
      else 0
    else 0
  have hI'_ord : RoughPath.IsOrderedAdditiveOn I' (Icc a b) := fun s u t hs hu ht _ _ ↦ by
    simp only [I', hs, hu, ht, ↓reduceDIte]
    exact RoughPath.roughIntegral_add_chasles 𝕏 Λ hΛ hα Y ⟨s, hs⟩ ⟨u, hu⟩ ⟨t, ht⟩
  have hJ' : ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      ‖J (s, t) - RoughPath.roughGerm hab 𝕏 Λ Y (s, t)‖ ≤ C * ω (s, t) ^ (3 * (α : ℝ)) := by
    intro s t hs ht hst
    have h1 := hJ_bd (s := ⟨s, hs⟩) (t := ⟨t, ht⟩) hst
    rw [RoughPath.roughGerm_coe hab 𝕏 Λ Y ⟨s, hs⟩ ⟨t, ht⟩]
    dsimp [ω]; rw [max_eq_left (sub_nonneg.mpr hst)]
    simpa only [LevelTwoRoughPath.levelOne_def, LevelTwoRoughPath.levelTwo_def, sub_sub] using h1
  have hI'b : ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      ‖I' (s, t) - RoughPath.roughGerm hab 𝕏 Λ Y (s, t)‖ ≤
        (RoughPath.roughCoboundaryConst 𝕏 Λ Y / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ)))) *
          ω (s, t) ^ (3 * (α : ℝ)) := by
    intro s t hs ht hst
    simp only [I', hs, ht, ↓reduceDIte]
    have h1 := RoughPath.norm_roughIntegral_sub_le_of_le 𝕏 Λ hΛ hα Y (s := ⟨s, hs⟩)
      (t := ⟨t, ht⟩) hst
    rw [RoughPath.roughGerm_coe hab 𝕏 Λ Y ⟨s, hs⟩ ⟨t, ht⟩]
    rw [RoughPath.roughIntegral_apply] at h1
    dsimp [ω]; rw [max_eq_left (sub_nonneg.mpr hst)]
    simpa only [sub_sub] using h1
  intro s t hst
  have heq := gubinelli_sewing_unique_of_bigO hω hcont h3α hJ hI'_ord hJ' hI'b s.2 t.2 hst
  simpa only [I', s.2, t.2, ↓reduceDIte] using heq

section

open scoped Matrix.Norms.Elementwise

/-- The pure Lévy area geometric rough path on `[0, 1]` is a weakly geometric
`LevelTwoRoughPath` with vanishing level-1 path and nonzero level-2 area. -/
theorem exists_isWeaklyGeometricRoughPath_nontrivial :
    ∃ 𝕏 : LevelTwoRoughPath RoughPath.outerProdCLM (1 / 2) (Icc (0 : ℝ) 1),
      IsWeaklyGeometricRoughPath RoughPath.outerProdCLM RoughPath.transposeCLM 𝕏 ∧
      LevelTwoRoughPath.levelOne 𝕏 (⟨0, left_mem_Icc.mpr zero_le_one⟩,
        ⟨1, right_mem_Icc.mpr zero_le_one⟩) = 0 ∧
      LevelTwoRoughPath.levelTwo 𝕏 (⟨0, left_mem_Icc.mpr zero_le_one⟩,
        ⟨1, right_mem_Icc.mpr zero_le_one⟩) ≠ 0 := by
  let 𝕏 := ofGeometricHolderRoughPath (RoughPath.levyAreaGeometricRoughPath 1)
  refine ⟨𝕏, isWeaklyGeometricRoughPath_ofGeometricHolderRoughPath _, ?_, ?_⟩
  · change (RoughPath.levyAreaGeometricRoughPath 1).1.1 _ = 0
    rw [RoughPath.fst_levyAreaGeometricRoughPath]; rfl
  · change (RoughPath.levyAreaGeometricRoughPath 1).1.2 _ ≠ 0
    rw [RoughPath.snd_levyAreaGeometricRoughPath_apply]
    simpa using (RoughPath.finTwoSkewMatrix_ne_zero (R := ℝ))

/-- Separating example between level-two rough paths and weakly geometric ones: the pure-bracket
Itô lift `(0, (t - s) • I₂)` satisfies Chen's relation (`LevelTwoRoughPath`), yet violates
`IsWeaklyGeometricRoughPath`. -/
theorem exists_levelTwoRoughPath_not_weaklyGeometric :
    ∃ 𝕏 : LevelTwoRoughPath RoughPath.outerProdCLM (1 / 2) (Icc (0 : ℝ) 1),
      ¬ IsWeaklyGeometricRoughPath RoughPath.outerProdCLM RoughPath.transposeCLM 𝕏 := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun st ↦ ((st.2 : ℝ) - (st.1 : ℝ)) • I₂
  have hA : RoughPath.TwoParamHolderWith ‖I₂‖₊ (2 * (1 / 2 : ℝ≥0)) A := fun s t ↦ by
    have h2 : ((2 * (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ) = 1 := by norm_num
    rw [h2, Real.rpow_one]
    simp only [A, norm_smul, Real.norm_eq_abs, Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      coe_nnNorm]
    rw [mul_comm]
  let X₂ := RoughPath.TwoParamHolderSpace.ofHolderWith ‖I₂‖₊ A hA
  let 𝕏 : LevelTwoRoughPath RoughPath.outerProdCLM (1 / 2) (Icc (0 : ℝ) 1) :=
    ⟨(0, X₂), fun s u t ↦ by
      rw [RoughPath.chenMul_def]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [X₂, RoughPath.TwoParamHolderSpace.ofHolderWith_apply, A,
          RoughPath.TwoParamHolderSpace.zero_apply, map_zero, add_zero, ← add_smul]
        congr 1; ring⟩
  refine ⟨𝕏, fun hgeom ↦ ?_⟩
  have hs := isWeaklyGeometricRoughPath_iff.mp hgeom
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have h00 := congrFun (congrFun hs 0) 0
  change (X₂ (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) +
      RoughPath.transposeCLM (X₂ (⟨0, left_mem_Icc.mpr zero_le_one⟩,
        ⟨1, right_mem_Icc.mpr zero_le_one⟩))) 0 0 =
    RoughPath.outerProdCLM ((0 : RoughPath.TwoParamHolderSpace (1 / 2) (Icc (0 : ℝ) 1)
        (Fin 2 → ℝ)) (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩))
      ((0 : RoughPath.TwoParamHolderSpace (1 / 2) (Icc (0 : ℝ) 1) (Fin 2 → ℝ))
        (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) 0 0 at h00
  dsimp only [X₂] at h00
  rw [RoughPath.TwoParamHolderSpace.ofHolderWith_apply] at h00
  simp only [A, I₂, RoughPath.TwoParamHolderSpace.zero_apply, map_zero,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    sub_zero, mul_one, RoughPath.transposeCLM_apply] at h00
  norm_num at h00

end

/-- Lifting `x = id` on `[0, 1]` yields a nontrivial weakly geometric rough path with
`𝕏¹(0, 1) = 1` and `𝕏²(0, 1) = 1/2`. -/
theorem exists_youngLiftRoughPath_nontrivial :
    ∃ 𝕏 : LevelTwoRoughPath (ContinuousLinearMap.mul ℝ ℝ) 1 (Icc (0 : ℝ) 1),
      IsWeaklyGeometricRoughPath (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 𝕏 ∧
      LevelTwoRoughPath.levelOne 𝕏 (⟨0, left_mem_Icc.mpr zero_le_one⟩,
        ⟨1, right_mem_Icc.mpr zero_le_one⟩) = 1 ∧
      LevelTwoRoughPath.levelTwo 𝕏 (⟨0, left_mem_Icc.mpr zero_le_one⟩,
        ⟨1, right_mem_Icc.mpr zero_le_one⟩) = (1 / 2 : ℝ) := by
  have hx : ContDiff ℝ 1 (id : ℝ → ℝ) := contDiff_id
  let 𝕏 := contDiffOneYoungLiftRoughPath 0 1 (ContinuousLinearMap.mul ℝ ℝ) hx
  have hgeom := isWeaklyGeometricRoughPath_contDiff_one 0 1 (ContinuousLinearMap.mul ℝ ℝ)
    (σ := ContinuousLinearMap.id ℝ ℝ) (fun u v ↦ mul_comm u v) hx
  refine ⟨𝕏, hgeom, ?_, ?_⟩
  · dsimp only [𝕏, contDiffOneYoungLiftRoughPath]
    rw [youngLiftRoughPath_levelOne]; norm_num
  · have hid_pv : HasFinitePVariationOn 1 (id : ℝ → ℝ) (Icc (0 : ℝ) 1) := by
      simpa only [NNReal.coe_one, div_one] using hasFinitePVariationOn_one_div_of_holderOnWith
        one_pos ⟨1, holderOnWith_one.mpr LipschitzWith.id.lipschitzOnWith⟩
    have hibp := youngIntegral_integrationByParts one_pos one_pos (by norm_num)
      (ContinuousLinearMap.mul ℝ ℝ) continuousOn_id hid_pv continuousOn_id hid_pv
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hflip : (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ :=
      ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ mul_comm y x
    rw [hflip] at hibp
    have hval : youngIntegral (ContinuousLinearMap.mul ℝ ℝ ∘ id) id (0, 1) = (1 / 2 : ℝ) := by
      have h1 : ContinuousLinearMap.mul ℝ ℝ (id (1 : ℝ)) (id (1 : ℝ)) -
          ContinuousLinearMap.mul ℝ ℝ (id (0 : ℝ)) (id (0 : ℝ)) = 1 := by simp
      linarith
    dsimp only [𝕏, contDiffOneYoungLiftRoughPath]
    rw [youngLiftRoughPath_levelTwo, youngIteratedIntegral_def, hval]
    norm_num

/-- Integrating the anchored trace controlled path over the Young lift of `x = id` on `[0, 1]`
yields `1/2 ≠ 0`. -/
theorem exists_lyons_roughIntegral_nontrivial :
    ∃ (𝕏 : LevelTwoRoughPath (ContinuousLinearMap.mul ℝ ℝ) 1 (Icc (0 : ℝ) 1)),
      RoughPath.roughIntegral zero_le_one 𝕏 RoughPath.scalarRoughContraction
        (RoughPath.anchoredTraceControlledPath zero_le_one 𝕏 0)
        (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) =
        (1 / 2 : ℝ) := by
  obtain ⟨𝕏, _, _, h2⟩ := exists_youngLiftRoughPath_nontrivial
  refine ⟨𝕏, ?_⟩
  rw [RoughPath.roughIntegral_anchoredTraceControlledPath, RoughPath.anchoredTrace_apply,
    RoughPath.controlledBasepoint_def]
  have hdiag : 𝕏.1.1 (⟨0, left_mem_Icc.mpr zero_le_one⟩,
      ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0 := LevelTwoRoughPath.levelOne_diag 𝕏 _
  rw [hdiag, add_zero, zero_mul, zero_add]
  exact h2

end

end PaperLib.ProbabilityTheory.RoughPathSewing
