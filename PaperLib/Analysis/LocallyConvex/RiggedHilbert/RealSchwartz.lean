/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Nuclear
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Montel
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import Mathlib.Analysis.Complex.Circle
import TauCeti.Analysis.LocallyConvex.WeakDual.Annihilator

/-!
# Real Schwartz Nuclearity, Montel Structure, and Canonical Gelfand Embeddings

Retract and real-scalar restriction permanence for Schwartz (`IsSchwartzSpace`) and nuclear
(`IsNuclearSpace`) locally convex spaces, the Fréchet–Schwartz Montel criterion, nuclear/Schwartz/
Montel/barrelled structure on real Schwartz spaces `𝓢(EuclideanSpace ℝ (Fin d), ℝ)` and `𝓢(ℝ, ℝ)`
as well as finite-dimensional `EuclideanSpace ℝ (Fin N)`, weak-star density of separating dual
embeddings, and canonical symmetric positive-definite Gelfand embeddings into `WeakDual`. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.StrongDual.precompWeakDualCLM`: weak-star transpose
  `StrongDual 𝕜 F →L[𝕜] WeakDual 𝕜 E` of a continuous linear map `j : E →L[𝕜] F`.
- `PaperLib.SchwartzMap.integralWeakDualCLM`: canonical integral Gelfand embedding
  `𝓢(E, ℝ) →L[ℝ] WeakDual ℝ 𝓢(E, ℝ)`.
- `PaperLib.EuclideanSpace.innerWeakDualCLM`: canonical Euclidean Gelfand embedding
  `EuclideanSpace ℝ (Fin N) →L[ℝ] WeakDual ℝ (EuclideanSpace ℝ (Fin N))`.

## Main results

- `PaperLib.IsSchwartzSpace.of_retract`, `PaperLib.IsNuclearSpace.of_retract`: permanence of
  Schwartz and nuclear locally convex spaces under continuous linear retractions `r ∘ i = id`.
- `PaperLib.ContinuousLinearMap.mem_nuclearOperators_restrictScalars_real`,
  `PaperLib.IsSchwartzSpace.restrictScalars_real`,
  `PaperLib.IsNuclearSpace.of_restrictScalars_complex`: restriction of scalars from `ℂ` to `ℝ`
  preserves Banach nuclear operators, Schwartz spaces, and nuclear locally convex spaces.
- `PaperLib.MontelSpace.of_isFrechetSpace_of_isSchwartzSpace`,
  `PaperLib.MontelSpace.of_isFrechetSpace_of_isNuclearSpace`: every Fréchet–Schwartz (in
  particular every nuclear Fréchet) space over `[RCLike 𝕜]` is a `MontelSpace`.
- `PaperLib.SchwartzMap.isNuclearSpace_euclidean_real`,
  `PaperLib.SchwartzMap.isSchwartzSpace_euclidean_real`, `PaperLib.SchwartzMap.montelSpace_real`,
  `PaperLib.SchwartzMap.barrelledSpace_real`, `PaperLib.SchwartzMap.baireSpace`,
  `PaperLib.SchwartzMap.instIsNuclearSpaceReal`, `PaperLib.SchwartzMap.instIsSchwartzSpaceReal`,
  `PaperLib.SchwartzMap.instMontelSpaceReal`, `PaperLib.SchwartzMap.instBaireSpace`: nuclear,
  Schwartz, Montel, Baire, and barrelled properties of `𝓢(EuclideanSpace ℝ (Fin d), ℝ)`.
- `PaperLib.SchwartzMap.isNuclearSpace_real_line`,
  `PaperLib.SchwartzMap.isSchwartzSpace_real_line`, `PaperLib.SchwartzMap.montelSpace_real_line`,
  `PaperLib.SchwartzMap.barrelledSpace_real_line`,
  `PaperLib.SchwartzMap.instIsNuclearSpaceRealLine`,
  `PaperLib.SchwartzMap.instIsSchwartzSpaceRealLine`,
  `PaperLib.SchwartzMap.instMontelSpaceRealLine`,
  `PaperLib.SchwartzMap.nontrivial_real_euclideanSpace`,
  `PaperLib.SchwartzMap.nontrivial_real_line`:
  one-dimensional real Schwartz counterparts on `𝓢(ℝ, ℝ)` and non-vacuity witnesses, together with
  `PaperLib.EuclideanSpace.instIsNuclearSpace`, `PaperLib.EuclideanSpace.instIsSchwartzSpace`,
  `PaperLib.EuclideanSpace.instMontelSpace`, `PaperLib.EuclideanSpace.isNuclearSpace_real`, and
  `PaperLib.EuclideanSpace.montelSpace_real` on `EuclideanSpace ℝ (Fin N)`.
- `PaperLib.WeakDual.denseRange_of_separating`: weak-star density of any separating map into
  `WeakDual 𝕜 E`.
- `PaperLib.SchwartzMap.integralWeakDualCLM_def`, `PaperLib.SchwartzMap.integralWeakDualCLM_apply`,
  `PaperLib.SchwartzMap.integralWeakDualCLM_symm`,
  `PaperLib.SchwartzMap.integralWeakDualCLM_self_eq_norm_toLp_sq`,
  `PaperLib.SchwartzMap.integralWeakDualCLM_self_nonneg`,
  `PaperLib.SchwartzMap.integralWeakDualCLM_self_pos`,
  `PaperLib.SchwartzMap.injective_integralWeakDualCLM`,
  `PaperLib.SchwartzMap.denseRange_integralWeakDualCLM`,
  `PaperLib.EuclideanSpace.innerWeakDualCLM_def`, `PaperLib.EuclideanSpace.innerWeakDualCLM_apply`,
  `PaperLib.EuclideanSpace.innerWeakDualCLM_symm`,
  `PaperLib.EuclideanSpace.innerWeakDualCLM_self_eq_norm_sq`,
  `PaperLib.EuclideanSpace.innerWeakDualCLM_self_nonneg`,
  `PaperLib.EuclideanSpace.innerWeakDualCLM_self_pos`,
  `PaperLib.EuclideanSpace.injective_innerWeakDualCLM`,
  `PaperLib.EuclideanSpace.surjective_innerWeakDualCLM`,
  `PaperLib.EuclideanSpace.denseRange_innerWeakDualCLM`: Gelfand embedding APIs.

## References

- A. Pietsch, *Nuclear Locally Convex Spaces*, Springer Berlin Heidelberg, 1972,
  doi:10.1007/978-3-642-87665-3.
- H. H. Schaefer and M. P. Wolff, *Topological Vector Spaces*, Springer New York, 1999,
  doi:10.1007/978-1-4612-1468-7.
- K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer Netherlands, 2012,
  doi:10.1007/978-94-007-4753-1.
- J. B. Conway, *A Course in Functional Analysis*, Springer New York, 1985,
  doi:10.1007/978-1-4757-3828-5.
-/

public section

namespace PaperLib

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

/-! ### Retract permanence of Schwartz and nuclear locally convex spaces -/

section RetractPermanence

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

omit [TopologicalSpace E] [TopologicalSpace F] in
private theorem localLinkingOfLe_retract {i : E →ₗ[𝕜] F} {r : F →ₗ[𝕜] E}
    (hri : ∀ x, r (i x) = x) {p : Seminorm 𝕜 E} {qF : Seminorm 𝕜 F}
    (hpqF : p.comp r ≤ qF) :
    let hpq : p ≤ qF.comp i := fun x ↦ by simpa [hri x] using hpqF (i x)
    let ιQ : (qF.comp i).LocalCompletion →L[𝕜] qF.LocalCompletion :=
      (qF.comp i).localCompletionLift (qF.toLocalCompletion.comp i) 1 fun x ↦ by simp
    let ρP : (p.comp r).LocalCompletion →L[𝕜] p.LocalCompletion :=
      (p.comp r).localCompletionLift (p.toLocalCompletion.comp r) 1 fun y ↦ by simp
    Seminorm.localLinkingOfLe hpq =
      ρP.comp ((Seminorm.localLinkingOfLe hpqF).comp ιQ) := by
  intro hpq ιQ ρP
  ext z
  induction z using (qF.comp i).localCompletionInduction with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    simp only [Seminorm.localLinkingOfLe_apply_toLocalCompletion,
      _root_.ContinuousLinearMap.comp_apply, ιQ, ρP,
      Seminorm.localCompletionLift_apply_toLocalCompletion, LinearMap.comp_apply, hri x]

/-- **Retract permanence of Schwartz locally convex spaces**: if `i : E →L[𝕜] F` and `r : F →L[𝕜] E`
satisfy `r (i x) = x` for all `x : E` and `F` is a Schwartz space over `𝕜`, then `E` is a Schwartz
space over `𝕜`. -/
theorem IsSchwartzSpace.of_retract [hF : IsSchwartzSpace 𝕜 F] (i : E →L[𝕜] F) (r : F →L[𝕜] E)
    (hri : ∀ x, r (i x) = x) : IsSchwartzSpace 𝕜 E := by
  refine ⟨fun p hp ↦ ?_⟩
  let pF : Seminorm 𝕜 F := p.comp r.toLinearMap
  obtain ⟨qF, hqF, hpqF, hcomp⟩ := hF.exists_le_isCompactOperator pF (hp.comp r.continuous)
  let q : Seminorm 𝕜 E := qF.comp i.toLinearMap
  have hpq : p ≤ q := fun x ↦ by simpa [pF, q, hri x] using hpqF (i x)
  refine ⟨q, hqF.comp i.continuous, hpq, ?_⟩
  rw [localLinkingOfLe_retract (i := i.toLinearMap) (r := r.toLinearMap) hri hpqF,
    _root_.ContinuousLinearMap.coe_comp]
  exact (hcomp.comp_clm _).clm_comp _

/-- **Retract permanence of nuclear locally convex spaces**: if `i : E →L[𝕜] F` and `r : F →L[𝕜] E`
satisfy `r (i x) = x` for all `x : E` and `F` is a nuclear space over `𝕜`, then `E` is a nuclear
space over `𝕜`. -/
theorem IsNuclearSpace.of_retract [hF : IsNuclearSpace 𝕜 F] (i : E →L[𝕜] F) (r : F →L[𝕜] E)
    (hri : ∀ x, r (i x) = x) : IsNuclearSpace 𝕜 E := by
  refine ⟨fun p hp ↦ ?_⟩
  let pF : Seminorm 𝕜 F := p.comp r.toLinearMap
  obtain ⟨qF, hqF, hpqF, hnuc⟩ := hF.exists_le_mem_nuclearOperators pF (hp.comp r.continuous)
  let q : Seminorm 𝕜 E := qF.comp i.toLinearMap
  have hpq : p ≤ q := fun x ↦ by simpa [pF, q, hri x] using hpqF (i x)
  refine ⟨q, hqF.comp i.continuous, hpq, ?_⟩
  rw [localLinkingOfLe_retract (i := i.toLinearMap) (r := r.toLinearMap) hri hpqF]
  exact TauCeti.comp_left_mem_nuclearOperators _ (TauCeti.comp_right_mem_nuclearOperators hnuc _)

end RetractPermanence

/-! ### Restriction of scalars from `ℂ` to `ℝ` for nuclear operators and nuclear spaces -/

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

/-- **Real scalar restriction for Banach nuclear operators**: if `T : E →L[ℂ] F` is a complex
nuclear operator into a complex Banach space `F`, then `T.restrictScalars ℝ : E →L[ℝ] F` is a real
nuclear operator. -/
theorem mem_nuclearOperators_restrictScalars_real {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] {T : E →L[ℂ] F} (hT : T ∈ TauCeti.nuclearOperators ℂ E F) :
    T.restrictScalars ℝ ∈ TauCeti.nuclearOperators ℝ E F := by
  obtain ⟨f, y, hfy, hTx⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.1 hT
  let fRe : ℕ → _root_.StrongDual ℝ E := fun n ↦ Complex.reCLM.comp ((f n).restrictScalars ℝ)
  let fIm : ℕ → _root_.StrongDual ℝ E := fun n ↦ Complex.imCLM.comp ((f n).restrictScalars ℝ)
  let yIm : ℕ → F := fun n ↦ Complex.I • y n
  have hfRe_le : ∀ n, ‖fRe n‖ ≤ ‖f n‖ := fun n ↦
    opNorm_le_bound _ (norm_nonneg _) fun x ↦
      (Complex.abs_re_le_norm (f n x)).trans ((f n).le_opNorm x)
  have hfIm_le : ∀ n, ‖fIm n‖ ≤ ‖f n‖ := fun n ↦
    opNorm_le_bound _ (norm_nonneg _) fun x ↦
      (Complex.abs_im_le_norm (f n x)).trans ((f n).le_opNorm x)
  have hyIm_eq : ∀ n, ‖yIm n‖ = ‖y n‖ := fun n ↦ by simp [yIm, norm_smul]
  have hsumRe : Summable fun n ↦ ‖fRe n‖ * ‖y n‖ :=
    hfy.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      mul_le_mul_of_nonneg_right (hfRe_le n) (norm_nonneg _)
  have hsumIm : Summable fun n ↦ ‖fIm n‖ * ‖yIm n‖ :=
    hfy.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      rw [hyIm_eq]; exact mul_le_mul_of_nonneg_right (hfIm_le n) (norm_nonneg _)
  let opRe : ℕ → E →L[ℝ] F := fun n ↦ (fRe n).smulRight (y n)
  let opIm : ℕ → E →L[ℝ] F := fun n ↦ (fIm n).smulRight (yIm n)
  have hopRe : Summable opRe := .of_norm_bounded hsumRe fun n ↦ by
    simp [opRe, norm_smulRight_apply]
  have hopIm : Summable opIm := .of_norm_bounded hsumIm fun n ↦ by
    simp [opIm, norm_smulRight_apply]
  let TRe : E →L[ℝ] F := ∑' n, opRe n
  let TIm : E →L[ℝ] F := ∑' n, opIm n
  have hhasRe : ∀ x, HasSum (fun n ↦ fRe n x • y n) (TRe x) := fun x ↦ by
    simpa [opRe, TRe] using (apply ℝ F x).hasSum hopRe.hasSum
  have hhasIm : ∀ x, HasSum (fun n ↦ fIm n x • yIm n) (TIm x) := fun x ↦ by
    simpa [opIm, TIm] using (apply ℝ F x).hasSum hopIm.hasSum
  have hTRe_mem : TRe ∈ TauCeti.nuclearOperators ℝ E F :=
    TauCeti.mem_nuclearOperators_iff_exists_hasSum.2 ⟨fRe, y, hsumRe, hhasRe⟩
  have hTIm_mem : TIm ∈ TauCeti.nuclearOperators ℝ E F :=
    TauCeti.mem_nuclearOperators_iff_exists_hasSum.2 ⟨fIm, yIm, hsumIm, hhasIm⟩
  have hTeq : T.restrictScalars ℝ = TRe + TIm := by
    ext x
    have hpt : ∀ n, f n x • y n = fRe n x • y n + fIm n x • yIm n := fun n ↦ by
      symm
      change ((f n x).re : ℝ) • y n + ((f n x).im : ℝ) • (Complex.I • y n) = f n x • y n
      rw [← algebraMap_smul ℂ ((f n x).re) (y n),
        ← algebraMap_smul ℂ ((f n x).im) (Complex.I • y n), smul_smul, ← add_smul]
      exact congrArg (· • y n) (Complex.re_add_im (f n x))
    have hadd : HasSum (fun n ↦ f n x • y n) (TRe x + TIm x) :=
      ((hhasRe x).add (hhasIm x)).congr_fun hpt
    exact (hTx x).unique hadd
  rw [hTeq]
  exact Submodule.add_mem _ hTRe_mem hTIm_mem

end ContinuousLinearMap

section RealScalarRestriction

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

/-- Balanced hull of a continuous `ℝ`-seminorm along `Circle`, producing a continuous `ℂ`-seminorm
dominating `p`. -/
private theorem exists_complexSeminorm_le_of_continuous {p : Seminorm ℝ E} (hp : Continuous p) :
    ∃ q : Seminorm ℂ E, Continuous q ∧ ∀ x : E, p x ≤ q x := by
  let g : E → Circle → ℝ := fun x u ↦ p ((u : ℂ) • x)
  have hg_cont : ∀ x, Continuous (g x) := fun x ↦
    hp.comp (continuous_subtype_val.smul continuous_const)
  have hbdd : ∀ x, BddAbove (Set.range (g x)) := fun x ↦
    Set.image_univ ▸ (isCompact_univ.image (hg_cont x)).bddAbove
  let q : Seminorm ℂ E :=
    { toFun := fun x ↦ ⨆ u : Circle, g x u
      map_zero' := by simp [g, ciSup_const]
      add_le' := fun x y ↦ ciSup_le fun u ↦ by
        dsimp only [g]
        rw [smul_add]
        exact (map_add_le_add p _ _).trans (add_le_add (le_ciSup (hbdd x) u) (le_ciSup (hbdd y) u))
      neg' := fun x ↦ by
        congr 1; ext u; dsimp only [g]; rw [smul_neg, map_neg_eq_map]
      smul' := fun c x ↦ by
        rcases eq_or_ne c 0 with rfl | hc
        · simp [g, ciSup_const]
        · have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
          let u₀ : Circle :=
            ⟨c / ‖c‖, mem_sphere_zero_iff_norm.2 (by
              rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c), div_self hcn])⟩
          let r : ℝ := ‖c‖
          have hcu₀ : c = (r : ℂ) * (u₀ : ℂ) := by
            change c = (‖c‖ : ℂ) * (c / ‖c‖)
            rw [mul_div_cancel₀ c (Complex.ofReal_ne_zero.2 hcn)]
          have hstep : ∀ u : Circle, g (c • x) u = ‖c‖ * g x (u * u₀) := fun u ↦ by
            dsimp only [g]
            have hsm : (u : ℂ) • (c • x) = r • (((u * u₀ : Circle) : ℂ) • x) := by
              rw [← algebraMap_smul ℂ r _, smul_smul, smul_smul]
              congr 1
              change (u : ℂ) * c = (r : ℂ) * ((u : ℂ) * (u₀ : ℂ))
              rw [hcu₀]
              ring
            rw [hsm, map_smul_eq_mul, Real.norm_of_nonneg (norm_nonneg c)]
          simp_rw [hstep]
          have hbdd_mul : BddAbove (Set.range fun u : Circle ↦ ‖c‖ * g x (u * u₀)) :=
            ⟨‖c‖ * ⨆ z, g x z, by
              rintro _ ⟨z, rfl⟩
              exact mul_le_mul_of_nonneg_left (le_ciSup (hbdd x) (z * u₀)) (norm_nonneg c)⟩
          refine le_antisymm ?_ ?_
          · exact ciSup_le fun u ↦
              mul_le_mul_of_nonneg_left (le_ciSup (hbdd x) (u * u₀)) (norm_nonneg c)
          · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
            rw [← le_div_iff₀' hpos]
            refine ciSup_le fun v ↦ (le_div_iff₀' hpos).2 ?_
            have hv : g x ((v * u₀⁻¹) * u₀) = g x v := by rw [inv_mul_cancel_right]
            rw [← hv]
            exact le_ciSup hbdd_mul (v * u₀⁻¹) }
  have hpq : ∀ x : E, p x ≤ q x := fun x ↦ by
    change p x ≤ ⨆ u : Circle, g x u
    have h1 : g x (1 : Circle) ≤ ⨆ u : Circle, g x u := le_ciSup (hbdd x) (1 : Circle)
    simpa [g] using h1
  have hq_cont : Continuous q := by
    let Φ : Circle × E → ℝ := fun ux ↦ p ((ux.1 : ℂ) • ux.2)
    have hΦ : Continuous Φ :=
      hp.comp ((continuous_subtype_val.comp continuous_fst).smul continuous_snd)
    have hopen : IsOpen {ux : Circle × E | Φ ux < (1 / 2 : ℝ)} :=
      isOpen_lt hΦ continuous_const
    have hsub : (Set.univ : Set Circle) ×ˢ ({0} : Set E) ⊆
        {ux : Circle × E | Φ ux < (1 / 2 : ℝ)} := by
      rintro ⟨u, x⟩ ⟨-, rfl⟩
      simp [Φ]
    obtain ⟨U, V, -, hV_open, hU_univ, hV_zero, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
    refine Seminorm.continuous' (r := 1) ?_
    rw [q.closedBall_zero_eq]
    refine Filter.mem_of_superset (hV_open.mem_nhds (hV_zero rfl)) fun x hxV ↦ ?_
    change q x ≤ 1
    have hle : q x ≤ 1 / 2 := ciSup_le fun u ↦ by
      have hlt : Φ (u, x) < 1 / 2 := hUV (show (u, x) ∈ U ×ˢ V from ⟨hU_univ (mem_univ u), hxV⟩)
      exact hlt.le
    linarith
  exact ⟨q, hq_cont, hpq⟩

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] in
private def restrictScalarsRealSeminorm (q : Seminorm ℂ E) : Seminorm ℝ E where
  toFun := q
  map_zero' := map_zero q
  add_le' := map_add_le_add q
  neg' := map_neg_eq_map q
  smul' c x := by
    rw [← algebraMap_smul ℂ c x, map_smul_eq_mul]
    change ‖(c : ℂ)‖ * q x = ‖c‖ * q x
    rw [Complex.norm_real]

/-- **Real scalar restriction for Schwartz locally convex spaces**: every complex Schwartz locally
convex space `E` is also a real Schwartz locally convex space under scalar restriction. -/
theorem IsSchwartzSpace.restrictScalars_real [hE : IsSchwartzSpace ℂ E] : IsSchwartzSpace ℝ E := by
  refine ⟨fun p hp ↦ ?_⟩
  obtain ⟨q₁, hq₁, hpq₁⟩ := exists_complexSeminorm_le_of_continuous hp
  obtain ⟨q₂, hq₂, hq₁₂, hcomp⟩ := hE.exists_le_isCompactOperator q₁ hq₁
  let q : Seminorm ℝ E := restrictScalarsRealSeminorm q₂
  have hq : Continuous q := hq₂
  have hpq : p ≤ q := fun x ↦ (hpq₁ x).trans (hq₁₂ x)
  refine ⟨q, hq, hpq, ?_⟩
  let e₁ : E →ₗ[ℝ] q₁.LocalCompletion := q₁.toLocalCompletion.restrictScalars ℝ
  have he₁_dense : DenseRange e₁ := q₁.denseRange_toLocalCompletion
  have he₁_norm : ∀ x : E, ‖p.toLocalCompletion x‖ ≤ 1 * ‖e₁ x‖ := fun x ↦ by
    simpa [e₁] using hpq₁ x
  let ρP : q₁.LocalCompletion →L[ℝ] p.LocalCompletion :=
    p.toLocalCompletion.extendOfNorm e₁
  let ιQ : q.LocalCompletion →L[ℝ] q₂.LocalCompletion :=
    q.localCompletionLift (q₂.toLocalCompletion.restrictScalars ℝ) 1 fun x ↦ by
      rw [LinearMap.coe_restrictScalars, Seminorm.norm_toLocalCompletion, one_mul]
      exact le_rfl
  let J : q₂.LocalCompletion →L[ℝ] q₁.LocalCompletion :=
    (Seminorm.localLinkingOfLe hq₁₂).restrictScalars ℝ
  have hJ_comp : IsCompactOperator J := hcomp
  have hfac : Seminorm.localLinkingOfLe hpq = ρP.comp (J.comp ιQ) := by
    ext z
    induction z using q.localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      have hρ : ρP (e₁ x) = p.toLocalCompletion x :=
        LinearMap.extendOfNorm_eq he₁_dense ⟨1, he₁_norm⟩ x
      simp only [Seminorm.localLinkingOfLe_apply_toLocalCompletion,
        _root_.ContinuousLinearMap.comp_apply, ιQ,
        Seminorm.localCompletionLift_apply_toLocalCompletion, LinearMap.coe_restrictScalars,
        J, _root_.ContinuousLinearMap.coe_restrictScalars']
      exact hρ.symm
  rw [hfac, _root_.ContinuousLinearMap.coe_comp]
  exact (hJ_comp.comp_clm ιQ).clm_comp ρP

/-- **Real scalar restriction for nuclear locally convex spaces**: every complex nuclear
topological vector space `E` is also a real nuclear space under scalar restriction. -/
theorem IsNuclearSpace.of_restrictScalars_complex [hE : IsNuclearSpace ℂ E] :
    IsNuclearSpace ℝ E := by
  refine ⟨fun p hp ↦ ?_⟩
  obtain ⟨q₁, hq₁, hpq₁⟩ := exists_complexSeminorm_le_of_continuous hp
  obtain ⟨q₂, hq₂, hq₁₂, hnuc⟩ := hE.exists_le_mem_nuclearOperators q₁ hq₁
  let q : Seminorm ℝ E := restrictScalarsRealSeminorm q₂
  have hq : Continuous q := hq₂
  have hpq : p ≤ q := fun x ↦ (hpq₁ x).trans (hq₁₂ x)
  refine ⟨q, hq, hpq, ?_⟩
  let e₁ : E →ₗ[ℝ] q₁.LocalCompletion := q₁.toLocalCompletion.restrictScalars ℝ
  have he₁_dense : DenseRange e₁ := q₁.denseRange_toLocalCompletion
  have he₁_norm : ∀ x : E, ‖p.toLocalCompletion x‖ ≤ 1 * ‖e₁ x‖ := fun x ↦ by
    simpa [e₁] using hpq₁ x
  let ρP : q₁.LocalCompletion →L[ℝ] p.LocalCompletion :=
    p.toLocalCompletion.extendOfNorm e₁
  let ιQ : q.LocalCompletion →L[ℝ] q₂.LocalCompletion :=
    q.localCompletionLift (q₂.toLocalCompletion.restrictScalars ℝ) 1 fun x ↦ by
      rw [LinearMap.coe_restrictScalars, Seminorm.norm_toLocalCompletion, one_mul]
      exact le_rfl
  let J : q₂.LocalCompletion →L[ℝ] q₁.LocalCompletion :=
    (Seminorm.localLinkingOfLe hq₁₂).restrictScalars ℝ
  have hJ_nuc : J ∈ TauCeti.nuclearOperators ℝ q₂.LocalCompletion q₁.LocalCompletion :=
    PaperLib.ContinuousLinearMap.mem_nuclearOperators_restrictScalars_real hnuc
  have hfac : Seminorm.localLinkingOfLe hpq = ρP.comp (J.comp ιQ) := by
    ext z
    induction z using q.localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      have hρ : ρP (e₁ x) = p.toLocalCompletion x :=
        LinearMap.extendOfNorm_eq he₁_dense ⟨1, he₁_norm⟩ x
      simp only [Seminorm.localLinkingOfLe_apply_toLocalCompletion,
        _root_.ContinuousLinearMap.comp_apply, ιQ,
        Seminorm.localCompletionLift_apply_toLocalCompletion, LinearMap.coe_restrictScalars,
        J, _root_.ContinuousLinearMap.coe_restrictScalars']
      exact hρ.symm
  rw [hfac]
  exact TauCeti.comp_left_mem_nuclearOperators ρP
    (TauCeti.comp_right_mem_nuclearOperators hJ_nuc ιQ)

end RealScalarRestriction

/-! ### Montel property of Fréchet–Schwartz and nuclear Fréchet spaces -/

namespace MontelSpace

/-- Every Fréchet–Schwartz space over `[RCLike 𝕜]` has the Heine–Borel (`MontelSpace`) property. -/
theorem of_isFrechetSpace_of_isSchwartzSpace (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [hF : IsFrechetSpace 𝕜 E] [IsSchwartzSpace 𝕜 E] :
    _root_.MontelSpace 𝕜 E := by
  have := hF.isUniformAddGroup
  have := hF.completeSpace
  exact ⟨fun _ hs hb ↦ IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded hs hb⟩

/-- Every nuclear Fréchet space over `[RCLike 𝕜]` is a `MontelSpace`. -/
theorem of_isFrechetSpace_of_isNuclearSpace (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E] :
    _root_.MontelSpace 𝕜 E :=
  let _ : IsSchwartzSpace 𝕜 E := IsNuclearSpace.toIsSchwartzSpace
  of_isFrechetSpace_of_isSchwartzSpace 𝕜 E

end MontelSpace

/-! ### Real Schwartz spaces and finite-dimensional Euclidean spaces -/

namespace SchwartzMap

open _root_.SchwartzMap

/-- Every Schwartz space `𝓢(E, F)` with complete target `F` is a Baire space, hence barrelled. -/
theorem baireSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] : BaireSpace 𝓢(E, F) :=
  (isFrechetSpace (𝕜 := ℝ) (E := E) (F := F)).baireSpace

/-- Scoped `BaireSpace` instance on `𝓢(E, F)` for complete `F`. -/
scoped instance instBaireSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] : BaireSpace 𝓢(E, F) :=
  baireSpace

/-- **Nuclearity of real multidimensional Schwartz space**: `𝓢(EuclideanSpace ℝ (Fin d), ℝ)` is a
nuclear locally convex space over `ℝ` for every dimension `d : ℕ`. -/
theorem isNuclearSpace_euclidean_real (d : ℕ) :
    IsNuclearSpace ℝ 𝓢(_root_.EuclideanSpace ℝ (Fin d), ℝ) := by
  let _ : IsNuclearSpace ℂ 𝓢(_root_.EuclideanSpace ℝ (Fin d), ℂ) := isNuclearSpace d
  let _ : IsNuclearSpace ℝ 𝓢(_root_.EuclideanSpace ℝ (Fin d), ℂ) :=
    IsNuclearSpace.of_restrictScalars_complex
  exact IsNuclearSpace.of_retract
    (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM)
    (postcompCLM (𝕜 := ℝ) Complex.reCLM)
    fun f ↦ by ext x; simp

/-- Instance form of `PaperLib.SchwartzMap.isNuclearSpace_euclidean_real`. -/
scoped instance instIsNuclearSpaceReal (d : ℕ) :
    IsNuclearSpace ℝ 𝓢(_root_.EuclideanSpace ℝ (Fin d), ℝ) :=
  isNuclearSpace_euclidean_real d

/-- `𝓢(EuclideanSpace ℝ (Fin d), ℝ)` is a Schwartz locally convex space over `ℝ`. -/
theorem isSchwartzSpace_euclidean_real (d : ℕ) :
    IsSchwartzSpace ℝ 𝓢(_root_.EuclideanSpace ℝ (Fin d), ℝ) :=
  IsNuclearSpace.toIsSchwartzSpace

/-- Instance form of `PaperLib.SchwartzMap.isSchwartzSpace_euclidean_real`. -/
scoped instance instIsSchwartzSpaceReal (d : ℕ) :
    IsSchwartzSpace ℝ 𝓢(_root_.EuclideanSpace ℝ (Fin d), ℝ) :=
  isSchwartzSpace_euclidean_real d

/-- `𝓢(EuclideanSpace ℝ (Fin d), ℝ)` is a Montel space over `ℝ`. -/
theorem montelSpace_real (d : ℕ) :
    _root_.MontelSpace ℝ 𝓢(_root_.EuclideanSpace ℝ (Fin d), ℝ) :=
  let _ : IsFrechetSpace ℝ 𝓢(_root_.EuclideanSpace ℝ (Fin d), ℝ) := isFrechetSpace
  PaperLib.MontelSpace.of_isFrechetSpace_of_isSchwartzSpace ℝ
    𝓢(_root_.EuclideanSpace ℝ (Fin d), ℝ)

/-- Scoped instance form of `PaperLib.SchwartzMap.montelSpace_real`. -/
scoped instance instMontelSpaceReal (d : ℕ) :
    _root_.MontelSpace ℝ 𝓢(_root_.EuclideanSpace ℝ (Fin d), ℝ) :=
  montelSpace_real d

/-- `𝓢(EuclideanSpace ℝ (Fin d), ℝ)` is barrelled over `ℝ`. -/
theorem barrelledSpace_real (d : ℕ) :
    BarrelledSpace ℝ 𝓢(_root_.EuclideanSpace ℝ (Fin d), ℝ) :=
  inferInstance

/-- **Nuclearity of real Schwartz space on the line**: `𝓢(ℝ, ℝ)` is a nuclear locally convex space
over `ℝ`. -/
theorem isNuclearSpace_real_line : IsNuclearSpace ℝ 𝓢(ℝ, ℝ) := by
  let g : _root_.EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (_root_.EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  exact IsNuclearSpace.of_retract
    (compCLMOfContinuousLinearEquiv ℝ g)
    (compCLMOfContinuousLinearEquiv ℝ g.symm)
    fun f ↦ by ext x; simp

/-- Instance form of `PaperLib.SchwartzMap.isNuclearSpace_real_line`. -/
scoped instance instIsNuclearSpaceRealLine : IsNuclearSpace ℝ 𝓢(ℝ, ℝ) :=
  isNuclearSpace_real_line

/-- `𝓢(ℝ, ℝ)` is a Schwartz locally convex space over `ℝ`. -/
theorem isSchwartzSpace_real_line : IsSchwartzSpace ℝ 𝓢(ℝ, ℝ) :=
  IsNuclearSpace.toIsSchwartzSpace

/-- Instance form of `PaperLib.SchwartzMap.isSchwartzSpace_real_line`. -/
scoped instance instIsSchwartzSpaceRealLine : IsSchwartzSpace ℝ 𝓢(ℝ, ℝ) :=
  isSchwartzSpace_real_line

/-- `𝓢(ℝ, ℝ)` is a Montel space over `ℝ`. -/
theorem montelSpace_real_line : _root_.MontelSpace ℝ 𝓢(ℝ, ℝ) :=
  let _ : IsFrechetSpace ℝ 𝓢(ℝ, ℝ) := isFrechetSpace
  PaperLib.MontelSpace.of_isFrechetSpace_of_isSchwartzSpace ℝ 𝓢(ℝ, ℝ)

/-- Scoped instance form of `PaperLib.SchwartzMap.montelSpace_real_line`. -/
scoped instance instMontelSpaceRealLine : _root_.MontelSpace ℝ 𝓢(ℝ, ℝ) :=
  montelSpace_real_line

/-- `𝓢(ℝ, ℝ)` is barrelled over `ℝ`. -/
theorem barrelledSpace_real_line : BarrelledSpace ℝ 𝓢(ℝ, ℝ) :=
  inferInstance

/-- Non-vacuity witness: `𝓢(EuclideanSpace ℝ (Fin d), ℝ)` is nontrivial for every `d : ℕ`. -/
theorem nontrivial_real_euclideanSpace (d : ℕ) :
    Nontrivial 𝓢(_root_.EuclideanSpace ℝ (Fin d), ℝ) := by
  let φ : 𝓢(_root_.EuclideanSpace ℝ (Fin d), ℝ) :=
    (hermitePiSchwartz d 0).postcompCLM (𝕜 := ℝ) Complex.reCLM
  refine ⟨⟨φ, 0, fun h ↦ ?_⟩⟩
  have h0 := DFunLike.congr_fun h 0
  simp only [φ, postcompCLM_apply, hermitePiSchwartz_apply, zero_apply, Complex.reCLM_apply,
    ← Complex.ofReal_prod, Complex.ofReal_re] at h0
  have hpos : (0 : ℝ) < ∏ _i : Fin d, TauCeti.hermiteFunction 0 0 :=
    Finset.prod_pos fun _ _ ↦ by
      rw [TauCeti.hermiteFunction_zero]
      positivity
  exact hpos.ne' h0

/-- Non-vacuity witness: `𝓢(ℝ, ℝ)` is nontrivial. -/
theorem nontrivial_real_line : Nontrivial 𝓢(ℝ, ℝ) := by
  let g : ℝ ≃L[ℝ] _root_.EuclideanSpace ℝ (Fin 1) :=
    ((_root_.EuclideanSpace.equiv (Fin 1) ℝ).trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm
  obtain ⟨φ, ψ, hne⟩ := nontrivial_real_euclideanSpace 1
  refine ⟨⟨compCLMOfContinuousLinearEquiv ℝ g φ, compCLMOfContinuousLinearEquiv ℝ g ψ,
    fun h ↦ hne ?_⟩⟩
  ext x
  have hx := DFunLike.congr_fun h (g.symm x)
  simpa using hx

end SchwartzMap

namespace EuclideanSpace

/-- Finite-dimensional `EuclideanSpace 𝕜 (Fin N)` is a nuclear space over `[RCLike 𝕜]`. -/
scoped instance instIsNuclearSpace (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    IsNuclearSpace 𝕜 (_root_.EuclideanSpace 𝕜 (Fin N)) :=
  IsNuclearSpace.of_finiteDimensional

/-- Finite-dimensional `EuclideanSpace 𝕜 (Fin N)` is a Schwartz locally convex space over
`[RCLike 𝕜]`. -/
scoped instance instIsSchwartzSpace (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    IsSchwartzSpace 𝕜 (_root_.EuclideanSpace 𝕜 (Fin N)) :=
  IsNuclearSpace.toIsSchwartzSpace

/-- Finite-dimensional `EuclideanSpace 𝕜 (Fin N)` is a Montel space over `[RCLike 𝕜]`. -/
scoped instance instMontelSpace (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    _root_.MontelSpace 𝕜 (_root_.EuclideanSpace 𝕜 (Fin N)) :=
  let _ : IsFrechetSpace 𝕜 (_root_.EuclideanSpace 𝕜 (Fin N)) := IsFrechetSpace.of_normed
  PaperLib.MontelSpace.of_isFrechetSpace_of_isSchwartzSpace 𝕜 (_root_.EuclideanSpace 𝕜 (Fin N))

/-- `EuclideanSpace ℝ (Fin N)` is a real nuclear locally convex space. -/
theorem isNuclearSpace_real (N : ℕ) : IsNuclearSpace ℝ (_root_.EuclideanSpace ℝ (Fin N)) :=
  inferInstance

/-- `EuclideanSpace ℝ (Fin N)` is a real Montel space. -/
theorem montelSpace_real (N : ℕ) : _root_.MontelSpace ℝ (_root_.EuclideanSpace ℝ (Fin N)) :=
  instMontelSpace ℝ N

end EuclideanSpace

/-! ### Weak-star density criterion and canonical Gelfand embeddings -/

namespace StrongDual

open _root_.StrongDual

/-- Weak-star transpose `StrongDual 𝕜 F →L[𝕜] WeakDual 𝕜 E` of a continuous linear map
`j : E →L[𝕜] F`, continuous from the strong dual topology of a normed space `F` into the weak-star
topology on `WeakDual 𝕜 E`. -/
@[expose]
noncomputable def precompWeakDualCLM {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (j : E →L[𝕜] F) :
    _root_.StrongDual 𝕜 F →L[𝕜] _root_.WeakDual 𝕜 E where
  toFun ℓ := toWeakDual (ℓ.comp j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := _root_.WeakDual.continuous_of_continuous_eval fun x ↦
    (_root_.ContinuousLinearMap.apply 𝕜 𝕜 (j x)).continuous

@[simp, grind =]
theorem precompWeakDualCLM_apply {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (j : E →L[𝕜] F)
    (ℓ : _root_.StrongDual 𝕜 F) (x : E) :
    precompWeakDualCLM j ℓ x = ℓ (j x) :=
  rfl

end StrongDual

namespace WeakDual

open _root_.WeakDual

/-- **Weak-star density of separating dual embeddings**: if `ι : E →L[𝕜] WeakDual 𝕜 E` separates
points of `E` on the right (`(∀ x, ι x y = 0) → y = 0`), then `ι` has dense range in
`WeakDual 𝕜 E`. -/
theorem denseRange_of_separating {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (ι : E →L[𝕜] _root_.WeakDual 𝕜 E)
    (hsep : ∀ y : E, (∀ x : E, ι x y = 0) → y = 0) : DenseRange ι := by
  let L : E →ₗ[𝕜] _root_.StrongDual 𝕜 E := toStrongDual.toLinearMap.comp ι.toLinearMap
  let G : Submodule 𝕜 (_root_.StrongDual 𝕜 E) := LinearMap.range L
  have hG_map :
      G.map _root_.StrongDual.toWeakDual.toLinearMap = LinearMap.range ι.toLinearMap := by
    ext φ
    simp only [G, L, Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, toWeakDual_toStrongDual (ι x)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(ι x).toStrongDual, ⟨x, rfl⟩, toWeakDual_toStrongDual (ι x)⟩
  have hG_ortho : G.orthogonalBilin (topDualPairing 𝕜 E) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    refine hsep y fun x ↦ ?_
    have hx := Submodule.mem_orthogonalBilin.1 hy (L x) ⟨x, rfl⟩
    simpa [L] using hx
  have hbot_ortho :
      (⊥ : Submodule 𝕜 E).orthogonalBilin (topDualPairing 𝕜 E).flip = ⊤ := by
    rw [eq_top_iff]
    intro ψ _
    rw [Submodule.mem_orthogonalBilin]
    rintro y rfl
    simp
  have hcl := G.map_orthogonalBilin_flip_orthogonalBilin_eq_topologicalClosure
  rw [hG_ortho, hbot_ortho, hG_map] at hcl
  have htop_map :
      (⊤ : Submodule 𝕜 (_root_.StrongDual 𝕜 E)).map _root_.StrongDual.toWeakDual.toLinearMap =
        ⊤ :=
    eq_top_iff.2 fun φ _ ↦ ⟨φ.toStrongDual, trivial, toWeakDual_toStrongDual φ⟩
  rw [htop_map] at hcl
  rw [denseRange_iff_closure_range]
  exact congr_arg SetLike.coe hcl.symm

end WeakDual

namespace SchwartzMap

open _root_.SchwartzMap

section IntegralWeakDual

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Canonical integral Gelfand embedding** `𝓢(E, ℝ) →L[ℝ] WeakDual ℝ 𝓢(E, ℝ)` on a
finite-dimensional real inner product space `E`, sending `φ` to `ψ ↦ ∫ x : E, φ x * ψ x` via the
`L²(E)` Riesz isomorphism. -/
@[expose]
noncomputable def integralWeakDualCLM : 𝓢(E, ℝ) →L[ℝ] _root_.WeakDual ℝ 𝓢(E, ℝ) :=
  PaperLib.StrongDual.precompWeakDualCLM (toLpCLM ℝ ℝ 2 (volume : Measure E)) ∘L
    (InnerProductSpace.toDual ℝ
      (Lp ℝ 2 (volume : Measure E))).toLinearIsometry.toContinuousLinearMap ∘L
    toLpCLM ℝ ℝ 2 (volume : Measure E)

/-- Definitional factorization of `PaperLib.SchwartzMap.integralWeakDualCLM` through `Lp ℝ 2`. -/
theorem integralWeakDualCLM_def :
    integralWeakDualCLM E =
      PaperLib.StrongDual.precompWeakDualCLM (toLpCLM ℝ ℝ 2 (volume : Measure E)) ∘L
        (InnerProductSpace.toDual ℝ
          (Lp ℝ 2 (volume : Measure E))).toLinearIsometry.toContinuousLinearMap ∘L
        toLpCLM ℝ ℝ 2 (volume : Measure E) :=
  rfl

private theorem integralWeakDualCLM_apply_eq_inner_toLp (φ ψ : 𝓢(E, ℝ)) :
    integralWeakDualCLM E φ ψ = ⟪φ.toLp 2 (volume : Measure E), ψ.toLp 2 (volume : Measure E)⟫ :=
  rfl

@[simp, grind =]
theorem integralWeakDualCLM_apply (φ ψ : 𝓢(E, ℝ)) :
    integralWeakDualCLM E φ ψ = ∫ x : E, φ x * ψ x := by
  rw [integralWeakDualCLM_apply_eq_inner_toLp, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [φ.coeFn_toLp 2 (volume : Measure E), ψ.coeFn_toLp 2 (volume : Measure E)]
    with x hφ hψ
  rw [hφ, hψ, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Symmetry of the canonical Schwartz Gelfand pairing. -/
theorem integralWeakDualCLM_symm (φ ψ : 𝓢(E, ℝ)) :
    integralWeakDualCLM E φ ψ = integralWeakDualCLM E ψ φ := by
  rw [integralWeakDualCLM_apply_eq_inner_toLp, integralWeakDualCLM_apply_eq_inner_toLp,
    real_inner_comm]

/-- Quadratic identity `(integralWeakDualCLM E φ) φ = ‖φ.toLp 2 volume‖ ^ 2`. -/
theorem integralWeakDualCLM_self_eq_norm_toLp_sq (φ : 𝓢(E, ℝ)) :
    integralWeakDualCLM E φ φ = ‖φ.toLp 2 (volume : Measure E)‖ ^ 2 := by
  rw [integralWeakDualCLM_apply_eq_inner_toLp, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `(integralWeakDualCLM E φ) φ`. -/
theorem integralWeakDualCLM_self_nonneg (φ : 𝓢(E, ℝ)) :
    0 ≤ integralWeakDualCLM E φ φ := by
  rw [integralWeakDualCLM_self_eq_norm_toLp_sq]
  positivity

/-- Strict positive-definiteness of `integralWeakDualCLM E`: for `φ ≠ 0`,
`0 < integralWeakDualCLM E φ φ`. -/
theorem integralWeakDualCLM_self_pos {φ : 𝓢(E, ℝ)} (hφ : φ ≠ 0) :
    0 < integralWeakDualCLM E φ φ := by
  rw [integralWeakDualCLM_self_eq_norm_toLp_sq]
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.2 fun h0 ↦ hφ ?_)
  exact injective_toLp 2 (volume : Measure E)
    (h0.trans (map_zero (toLpCLM ℝ ℝ 2 (volume : Measure E))).symm)

/-- The canonical Schwartz Gelfand embedding `integralWeakDualCLM E` is injective. -/
theorem injective_integralWeakDualCLM : Function.Injective (integralWeakDualCLM E) := by
  intro φ ψ h
  by_contra hne
  have hpos := integralWeakDualCLM_self_pos E (sub_ne_zero.2 hne)
  have hsub : integralWeakDualCLM E (φ - ψ) = 0 := by rw [map_sub, h, sub_self]
  have hzero : integralWeakDualCLM E (φ - ψ) (φ - ψ) = 0 := by rw [hsub]; rfl
  exact hpos.ne' hzero

/-- The canonical Schwartz Gelfand embedding `integralWeakDualCLM E` has weak-star dense range in
`WeakDual ℝ 𝓢(E, ℝ)`. -/
theorem denseRange_integralWeakDualCLM : DenseRange (integralWeakDualCLM E) :=
  PaperLib.WeakDual.denseRange_of_separating (integralWeakDualCLM E) fun ψ hψ ↦ by
    by_contra hne
    exact (integralWeakDualCLM_self_pos E hne).ne' (hψ ψ)

end IntegralWeakDual

end SchwartzMap

namespace EuclideanSpace

/-- **Canonical Euclidean Gelfand embedding**
`EuclideanSpace ℝ (Fin N) →L[ℝ] WeakDual ℝ (EuclideanSpace ℝ (Fin N))` sending `x` to
`y ↦ ⟪x, y⟫`. -/
@[expose]
noncomputable def innerWeakDualCLM (N : ℕ) :
    _root_.EuclideanSpace ℝ (Fin N) →L[ℝ] _root_.WeakDual ℝ (_root_.EuclideanSpace ℝ (Fin N)) :=
  NormedSpace.Dual.continuousLinearMapToWeakDual ∘L
    (InnerProductSpace.toDual ℝ
      (_root_.EuclideanSpace ℝ (Fin N))).toLinearIsometry.toContinuousLinearMap

/-- Definitional factorization of `PaperLib.EuclideanSpace.innerWeakDualCLM`. -/
theorem innerWeakDualCLM_def (N : ℕ) :
    innerWeakDualCLM N =
      NormedSpace.Dual.continuousLinearMapToWeakDual ∘L
        (InnerProductSpace.toDual ℝ
          (_root_.EuclideanSpace ℝ (Fin N))).toLinearIsometry.toContinuousLinearMap :=
  rfl

@[simp, grind =]
theorem innerWeakDualCLM_apply (N : ℕ) (x y : _root_.EuclideanSpace ℝ (Fin N)) :
    innerWeakDualCLM N x y = ⟪x, y⟫ :=
  rfl

/-- Symmetry of the canonical Euclidean Gelfand pairing. -/
theorem innerWeakDualCLM_symm (N : ℕ) (x y : _root_.EuclideanSpace ℝ (Fin N)) :
    innerWeakDualCLM N x y = innerWeakDualCLM N y x :=
  real_inner_comm y x

/-- Quadratic identity `(innerWeakDualCLM N x) x = ‖x‖ ^ 2`. -/
theorem innerWeakDualCLM_self_eq_norm_sq (N : ℕ) (x : _root_.EuclideanSpace ℝ (Fin N)) :
    innerWeakDualCLM N x x = ‖x‖ ^ 2 :=
  real_inner_self_eq_norm_sq x

/-- Nonnegativity of `(innerWeakDualCLM N x) x`. -/
theorem innerWeakDualCLM_self_nonneg (N : ℕ) (x : _root_.EuclideanSpace ℝ (Fin N)) :
    0 ≤ innerWeakDualCLM N x x := by
  rw [innerWeakDualCLM_apply]
  exact real_inner_self_nonneg

/-- Strict positive-definiteness of `innerWeakDualCLM N` on nonzero vectors. -/
theorem innerWeakDualCLM_self_pos {N : ℕ} {x : _root_.EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    0 < innerWeakDualCLM N x x :=
  real_inner_self_pos.2 hx

/-- The canonical Euclidean Gelfand embedding `innerWeakDualCLM N` is injective. -/
theorem injective_innerWeakDualCLM (N : ℕ) : Function.Injective (innerWeakDualCLM N) := by
  intro x y h
  by_contra hne
  have hpos := innerWeakDualCLM_self_pos (sub_ne_zero.2 hne)
  have hsub : innerWeakDualCLM N (x - y) = 0 := by rw [map_sub, h, sub_self]
  have hzero : innerWeakDualCLM N (x - y) (x - y) = 0 := by rw [hsub]; rfl
  exact hpos.ne' hzero

/-- The canonical Euclidean Gelfand embedding `innerWeakDualCLM N` is surjective (and in particular
bijective onto `WeakDual ℝ (EuclideanSpace ℝ (Fin N))`). -/
theorem surjective_innerWeakDualCLM (N : ℕ) : Function.Surjective (innerWeakDualCLM N) := fun φ ↦
  ⟨(InnerProductSpace.toDual ℝ (_root_.EuclideanSpace ℝ (Fin N))).symm φ.toStrongDual,
    DFunLike.ext _ _ fun y ↦ by
      change ⟪(InnerProductSpace.toDual ℝ
        (_root_.EuclideanSpace ℝ (Fin N))).symm φ.toStrongDual, y⟫ = φ y
      simp⟩

/-- The canonical Euclidean Gelfand embedding `innerWeakDualCLM N` has dense range in
`WeakDual ℝ (EuclideanSpace ℝ (Fin N))`. -/
theorem denseRange_innerWeakDualCLM (N : ℕ) : DenseRange (innerWeakDualCLM N) :=
  PaperLib.WeakDual.denseRange_of_separating (innerWeakDualCLM N) fun y hy ↦ by
    by_contra hne
    exact (innerWeakDualCLM_self_pos hne).ne' (hy y)

end EuclideanSpace

end PaperLib
