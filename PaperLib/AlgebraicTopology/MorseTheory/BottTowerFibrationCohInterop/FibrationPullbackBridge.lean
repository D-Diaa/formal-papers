module

public import PaperLib.AlgebraicTopology.ToricTopology.BottTower.Cohomology
public import PaperLib.AlgebraicTopology.ToricTopology.BottTower.Fibration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.ContMDiff.Pi
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# Generalized Bott Tower Truncation Fibrations and Graded Cohomology Pullback Bridge

This module bridges the smooth complex geometry of stage-truncation fibrations
`GeneralizedBottManifold.truncateProj` on generalized Bott manifolds with the graded
Borel–Hirzebruch cohomology ring `GeneralizedBottTower.BottCohomologyRing` over an arbitrary
commutative ring $R$, establishing section–retraction dualities, graded injectivity, and
even-degree Morse/Poincaré polynomial formulas under standard Lean axioms.

## Main declarations

- **Geometric zero-section & stage-truncation retraction**:
  `truncateZeroSection`, `truncateZeroSection_mk`, `truncateProj_truncateZeroSection`,
  `truncateProj_comp_truncateZeroSection`, `truncateZeroSection_injective`,
  `truncateZeroSection_self`, `truncateZeroSection_comp`, `continuous_truncateZeroSection`,
  `truncateProjContMap`, `truncateZeroSectionContMap`, `truncateZeroSection_mem_bottAffineOpen`,
  `bottAffineChart_truncateZeroSection`, `contMDiff_truncateZeroSection`,
  `contMDiff_truncateZeroSection_real`, `subsingleton_bottManifold_zero`, `bottBasePoint`,
  `upperFiberZeroInclusion`, `truncateProj_upperFiberZeroInclusion`,
  `continuous_upperFiberZeroInclusion`, `upperFiberZeroInclusion_injective`.
- **Dual cohomology retractions, graded injectivity & contravariant tower duality**:
  `zeroStageCohomologyAlgEquiv`, `truncateCohomologyRetract`,
  `bottAugmentation_comp_truncateCohomology_simp`,
  `truncateCohomologyAlgHom_mem_bottHomogeneousSubmodule_iff`,
  `mem_range_truncateCohomologyAlgHom_iff`, `truncateCohomologyAlgHom_injective_graded`,
  `truncateProj_towerFunctor_section_retract`, `upperFiberCohomologyRestr`,
  `upperFiberCohomologyRestr_surjective`.
- **Homogeneous bases, Betti ranks & Poincaré polynomials**:
  `bottHomogeneousBasis`, `finrank_bottHomogeneousSubmodule`, `bottBetti`,
  `bottBetti_odd`, `bottBetti_two_mul`, `bottBetti_two_mul_eq_finrank`,
  `bottBetti_isBottTower_choose`, `bottPoincarePoly`, `bottPoincarePoly_coeff_eq_bottBetti`,
  `bottPoincarePoly_eq_prod`, `bottPoincarePoly_truncate_succ`,
  `bottTower_poincarePoly_prodOneAddT2_simp`, `bottTower_truncate_poincarePoly_prodOneAddT2`,
  `bottPoincarePoly_eval_one`, `bottPoincarePoly_eulerChar`.
- **Non-vacuity & sharpness witnesses**:
  `bottFibrationBridge_twoStage_witness`, `bottPoincarePoly_nonBott_threeStage_witness`.
-/

public section

namespace AlgebraicTopology.BottTowerFibrationInterop

open AlgebraicTopology PaperLib.AlgebraicTopology Bundle Metric Set Topology
open scoped ContDiff Manifold

/-! ### Section 1: Geometric Zero-Section and Stage-Truncation Retraction -/

section GeometricZeroSection

private noncomputable def zeroSectionSphere {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ)
    (hr : r ≤ h) (u : BottSphereSpace (B.truncate r hr)) : BottSphereSpace B :=
  fun i ↦ if hi : i.val < r then u ⟨i.val, hi⟩ else ⟨EuclideanSpace.single 0 1, by simp⟩

private lemma prod_effExponent_castLE_circle {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ)
    (hr : r ≤ h) (c : BottGaugeTorus h) (i : Fin r)
    (j : Fin ((B.truncate r hr).fiberDim i + 1)) :
    ∏ k : Fin h, c k ^ B.effExponent (Fin.castLE hr i) j k =
      ∏ l : Fin r, c (Fin.castLE hr l) ^ (B.truncate r hr).effExponent i j l := by
  rw [← Finset.prod_subset (Finset.subset_univ ((Finset.univ : Finset (Fin r)).map
    (Fin.castLEEmb hr)))]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    cases j using Fin.cases with
    | zero =>
      change c (Fin.castLE hr l) ^ B.effExponent (Fin.castLE hr i) 0 (Fin.castLE hr l) =
        c (Fin.castLE hr l) ^ (B.truncate r hr).effExponent i 0 l
      simp
    | succ s =>
      let s' : Fin (B.fiberDim (Fin.castLE hr i)) := s
      change c (Fin.castLE hr l) ^ B.effExponent (Fin.castLE hr i) s'.succ (Fin.castLE hr l) =
        c (Fin.castLE hr l) ^ (B.truncate r hr).effExponent i s.succ l
      rw [GeneralizedBottTower.effExponent_succ, GeneralizedBottTower.effExponent_succ]
      rfl
  · intro k _ hk
    have hge : Fin.castLE hr i ≤ k := by
      by_contra hlt
      push Not at hlt
      exact hk (Finset.mem_map.mpr ⟨⟨k.val, lt_trans hlt i.isLt⟩, Finset.mem_univ _, rfl⟩)
    rw [B.effExponent_eq_zero_of_ge (Fin.castLE hr i) j k hge, zpow_zero]

private lemma zeroSectionSphere_smul {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ) (hr : r ≤ h)
    (c : BottGaugeTorus r) (u : BottSphereSpace (B.truncate r hr)) :
    (fun i : Fin h ↦ if hi : i.val < r then c ⟨i.val, hi⟩ else (1 : Circle)) •
        zeroSectionSphere B r hr u =
      zeroSectionSphere B r hr (c • u) := by
  let cExt : BottGaugeTorus h := fun i ↦ if hi : i.val < r then c ⟨i.val, hi⟩ else 1
  ext i j
  by_cases hi : i.val < r
  · let i' : Fin r := ⟨i.val, hi⟩
    let j' : Fin ((B.truncate r hr).fiberDim i' + 1) := j
    change ((cExt • zeroSectionSphere B r hr u) i).1 j =
      ((zeroSectionSphere B r hr (c • u)) i).1 j
    simp only [gaugeSmul_apply, zeroSectionSphere, hi, ↓reduceDIte]
    change (B.gaugeFactor cExt (Fin.castLE hr i') j' : ℂ) * (u i').1 j' =
      ((B.truncate r hr).gaugeFactor c i' j' : ℂ) * (u i').1 j'
    congr 2
    rw [GeneralizedBottTower.gaugeFactor_def, GeneralizedBottTower.gaugeFactor_def]
    have hc : cExt (Fin.castLE hr i') = c i' := by simp [cExt, hi, i']
    rw [hc, prod_effExponent_castLE_circle B r hr cExt i' j']
    congr 1
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp [cExt, l.isLt]
  · change ((cExt • zeroSectionSphere B r hr u) i).1 j =
      ((zeroSectionSphere B r hr (c • u)) i).1 j
    simp only [gaugeSmul_apply, zeroSectionSphere, hi, ↓reduceDIte]
    cases j using Fin.cases with
    | zero =>
      rw [B.gaugeFactor_zero]
      simp [cExt, hi]
    | succ s =>
      simp [Fin.succ_ne_zero]

/-- Canonical geometric zero-section $M(B_r) \to M(B_h)$ ($r \le h$) padding stages $i \ge r$ with
the standard basepoint $[1 : 0 : \dots : 0] \in \mathbb{C}P^{n_i}$. Well-defined for arbitrary
twisting exponents because `gaugeFactor_zero` cancels all lower-stage twists on coordinate $0$. -/
noncomputable def truncateZeroSection {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ) (hr : r ≤ h) :
    GeneralizedBottManifold (B.truncate r hr) → GeneralizedBottManifold B :=
  GeneralizedBottManifold.lift
    (fun u ↦ GeneralizedBottManifold.mk (zeroSectionSphere B r hr u))
    fun c u ↦ by
      rw [← zeroSectionSphere_smul B r hr c u, GeneralizedBottManifold.mk_smul]

/-- Formula for `truncateZeroSection` on quotient representatives. -/
@[simp, grind =]
theorem truncateZeroSection_mk {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ) (hr : r ≤ h)
    (u : BottSphereSpace (B.truncate r hr)) :
    truncateZeroSection B r hr (GeneralizedBottManifold.mk u) =
      GeneralizedBottManifold.mk (show BottSphereSpace B from
        fun i ↦ if hi : i.val < r then u ⟨i.val, hi⟩ else ⟨EuclideanSpace.single 0 1, by simp⟩) :=
  GeneralizedBottManifold.lift_mk _ _ u

/-- `truncateZeroSection` is a right inverse (section) of `truncateProj`. -/
@[simp, grind =]
theorem truncateProj_truncateZeroSection {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ)
    (hr : r ≤ h) (q : GeneralizedBottManifold (B.truncate r hr)) :
    GeneralizedBottManifold.truncateProj B r hr (truncateZeroSection B r hr q) = q := by
  induction q using GeneralizedBottManifold.inductionOn with
  | h u =>
    rw [truncateZeroSection_mk, GeneralizedBottManifold.truncateProj_mk]
    congr 1
    funext i
    simp [i.isLt]; rfl

/-- Function-level section–retraction identity `truncateProj ∘ truncateZeroSection = id`. -/
@[simp]
theorem truncateProj_comp_truncateZeroSection {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ)
    (hr : r ≤ h) :
    GeneralizedBottManifold.truncateProj B r hr ∘ truncateZeroSection B r hr = id :=
  funext (truncateProj_truncateZeroSection B r hr)

/-- The geometric zero-section `truncateZeroSection B r hr` is injective. -/
theorem truncateZeroSection_injective {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ) (hr : r ≤ h) :
    Function.Injective (truncateZeroSection B r hr) :=
  Function.LeftInverse.injective (truncateProj_truncateZeroSection B r hr)

/-- At full height $r = h$, `truncateZeroSection` is the identity map. -/
@[simp]
theorem truncateZeroSection_self {h : ℕ} (B : GeneralizedBottTower h) :
    truncateZeroSection B h le_rfl = id := by
  funext q
  induction q using GeneralizedBottManifold.inductionOn with
  | h u =>
    rw [truncateZeroSection_mk]
    congr 1
    funext i
    simp [i.isLt]; rfl

/-- Functoriality of geometric zero-sections across nested truncations $r_1 \le r_2 \le h$. -/
theorem truncateZeroSection_comp {h : ℕ} (B : GeneralizedBottTower h) {r₁ r₂ : ℕ}
    (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ h) :
    truncateZeroSection B r₂ h₂ ∘ truncateZeroSection (B.truncate r₂ h₂) r₁ h₁₂ =
      truncateZeroSection B r₁ (h₁₂.trans h₂) := by
  funext q
  induction q using GeneralizedBottManifold.inductionOn with
  | h u =>
    let u' : BottSphereSpace (B.truncate r₁ (h₁₂.trans h₂)) := u
    have hL : (truncateZeroSection B r₂ h₂ ∘ truncateZeroSection (B.truncate r₂ h₂) r₁ h₁₂)
        (GeneralizedBottManifold.mk u) =
        GeneralizedBottManifold.mk (show BottSphereSpace B from fun i ↦
          if i.val < r₂ then
            if hi₁ : i.val < r₁ then u ⟨i.val, hi₁⟩ else ⟨EuclideanSpace.single 0 1, by simp⟩
          else ⟨EuclideanSpace.single 0 1, by simp⟩) := by
      rw [Function.comp_apply, truncateZeroSection_mk, truncateZeroSection_mk]
      rfl
    have hR : truncateZeroSection B r₁ (h₁₂.trans h₂) (GeneralizedBottManifold.mk u') =
        GeneralizedBottManifold.mk (show BottSphereSpace B from fun i ↦
          if hi₁ : i.val < r₁ then u' ⟨i.val, hi₁⟩ else ⟨EuclideanSpace.single 0 1, by simp⟩) :=
      truncateZeroSection_mk B r₁ (h₁₂.trans h₂) u'
    refine hL.trans (Eq.trans (congr_arg GeneralizedBottManifold.mk ?_) hR.symm)
    funext i
    by_cases h1 : i.val < r₁
    · have h2 : i.val < r₂ := lt_of_lt_of_le h1 h₁₂
      simp [h1, h2, u']
      rfl
    · by_cases h2 : i.val < r₂ <;> simp [h1, h2]

/-- The geometric zero-section `truncateZeroSection B r hr` is continuous. -/
@[fun_prop]
theorem continuous_truncateZeroSection {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ) (hr : r ≤ h) :
    Continuous (truncateZeroSection B r hr) :=
  continuous_iff_continuousAt.mpr fun q ↦ by
    induction q using GeneralizedBottManifold.inductionOn with
    | h u =>
      refine GeneralizedBottManifold.continuousAt_lift _ ?_
      refine (GeneralizedBottManifold.continuous_mk.comp (continuous_pi fun i ↦ ?_)).continuousAt
      by_cases hi : i.val < r
      · simp only [zeroSectionSphere, hi, ↓reduceDIte]
        exact continuous_apply (⟨i.val, hi⟩ : Fin r)
      · simp only [zeroSectionSphere, hi, ↓reduceDIte]
        exact continuous_const

/-- The stage-truncation projection packaged as a continuous map $M(B_h) \to M(B_r)$. -/
noncomputable def truncateProjContMap {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ) (hr : r ≤ h) :
    C(GeneralizedBottManifold B, GeneralizedBottManifold (B.truncate r hr)) :=
  ⟨GeneralizedBottManifold.truncateProj B r hr,
    GeneralizedBottManifold.continuous_truncateProj B r hr⟩

/-- Evaluation lemma for `truncateProjContMap`. -/
@[simp, grind =]
theorem truncateProjContMap_apply {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ) (hr : r ≤ h)
    (p : GeneralizedBottManifold B) :
    truncateProjContMap B r hr p = GeneralizedBottManifold.truncateProj B r hr p := by
  rfl

/-- The geometric zero-section packaged as a continuous map $M(B_r) \to M(B_h)$. -/
noncomputable def truncateZeroSectionContMap {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ)
    (hr : r ≤ h) :
    C(GeneralizedBottManifold (B.truncate r hr), GeneralizedBottManifold B) :=
  ⟨truncateZeroSection B r hr, continuous_truncateZeroSection B r hr⟩

/-- Evaluation lemma for `truncateZeroSectionContMap`. -/
@[simp, grind =]
theorem truncateZeroSectionContMap_apply {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ) (hr : r ≤ h)
    (q : GeneralizedBottManifold (B.truncate r hr)) :
    truncateZeroSectionContMap B r hr q = truncateZeroSection B r hr q := by
  rfl

/-- Continuous-map section–retraction identity
`truncateProjContMap.comp truncateZeroSectionContMap = ContinuousMap.id`. -/
@[simp]
theorem truncateProjContMap_comp_truncateZeroSectionContMap {h : ℕ} (B : GeneralizedBottTower h)
    (r : ℕ) (hr : r ≤ h) :
    (truncateProjContMap B r hr).comp (truncateZeroSectionContMap B r hr) =
      ContinuousMap.id (GeneralizedBottManifold (B.truncate r hr)) :=
  ContinuousMap.ext (truncateProj_truncateZeroSection B r hr)

/-- Composition of continuous-map truncation projections. -/
theorem truncateProjContMap_comp_truncateProjContMap {h : ℕ} (B : GeneralizedBottTower h)
    {r₁ r₂ : ℕ} (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ h) :
    (truncateProjContMap (B.truncate r₂ h₂) r₁ h₁₂).comp (truncateProjContMap B r₂ h₂) =
      truncateProjContMap B r₁ (h₁₂.trans h₂) :=
  ContinuousMap.ext fun p ↦
    congr_fun (GeneralizedBottManifold.truncateProj_comp_truncateProj B h₁₂ h₂) p

/-- Composition of continuous-map zero-sections. -/
theorem truncateZeroSectionContMap_comp_truncateZeroSectionContMap {h : ℕ}
    (B : GeneralizedBottTower h) {r₁ r₂ : ℕ} (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ h) :
    (truncateZeroSectionContMap B r₂ h₂).comp
        (truncateZeroSectionContMap (B.truncate r₂ h₂) r₁ h₁₂) =
      truncateZeroSectionContMap B r₁ (h₁₂.trans h₂) :=
  ContinuousMap.ext fun q ↦ congr_fun (truncateZeroSection_comp B h₁₂ h₂) q

/-- The zero-section maps every base affine chart domain into the extended affine chart domain
obtained by padding with coordinate index $0$ on stages $i \ge r$. -/
theorem truncateZeroSection_mem_bottAffineOpen {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ)
    (hr : r ≤ h) (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    {q : GeneralizedBottManifold (B.truncate r hr)}
    (hq : q ∈ GeneralizedBottManifold.bottAffineOpen (B.truncate r hr) k) :
    truncateZeroSection B r hr q ∈
      GeneralizedBottManifold.bottAffineOpen B
        (fun i : Fin h ↦ if hi : i.val < r then k ⟨i.val, hi⟩ else 0) := by
  induction q using GeneralizedBottManifold.inductionOn with
  | h u =>
    have hu := (GeneralizedBottManifold.mk_mem_bottAffineOpen_iff k u).mp hq
    rw [truncateZeroSection_mk, GeneralizedBottManifold.mk_mem_bottAffineOpen_iff]
    intro i
    by_cases hi : i.val < r
    · simp only [hi, ↓reduceDIte]
      exact hu ⟨i.val, hi⟩
    · simp [hi]

/-- In standard affine charts, `truncateZeroSection` preserves coordinates on stages $i < r$ and
vanishes on stages $i \ge r$. -/
theorem bottAffineChart_truncateZeroSection {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ)
    (hr : r ≤ h) (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    {q : GeneralizedBottManifold (B.truncate r hr)}
    (hq : q ∈ GeneralizedBottManifold.bottAffineOpen (B.truncate r hr) k) (i : Fin h) :
    GeneralizedBottManifold.bottAffineChart B
        (fun l : Fin h ↦ if hl : l.val < r then k ⟨l.val, hl⟩ else 0)
        (truncateZeroSection B r hr q) i =
      if hi : i.val < r then
        GeneralizedBottManifold.bottAffineChart (B.truncate r hr) k q ⟨i.val, hi⟩
      else 0 := by
  let kExt : ∀ l : Fin h, Fin (B.fiberDim l + 1) :=
    fun l ↦ if hl : l.val < r then k ⟨l.val, hl⟩ else 0
  have hq' : truncateZeroSection B r hr q ∈ GeneralizedBottManifold.bottAffineOpen B kExt :=
    truncateZeroSection_mem_bottAffineOpen B r hr k hq
  by_cases hi : i.val < r
  · simp only [hi, ↓reduceDIte]
    have hproj := GeneralizedBottManifold.bottAffineChart_truncateProj B r hr kExt hq' ⟨i.val, hi⟩
    have hk_eq : (fun l : Fin r ↦ kExt (Fin.castLE hr l)) = k :=
      funext fun l ↦ by simp [kExt, l.isLt]; rfl
    rw [hk_eq, truncateProj_truncateZeroSection] at hproj
    exact hproj.symm
  · simp only [hi, ↓reduceDIte]
    induction q using GeneralizedBottManifold.inductionOn with
    | h u =>
      rw [truncateZeroSection_mk] at hq' ⊢
      have hv := (GeneralizedBottManifold.mk_mem_bottAffineOpen_iff kExt
        (zeroSectionSphere B r hr u)).mp hq'
      change GeneralizedBottManifold.bottAffineChart B kExt
        (GeneralizedBottManifold.mk (zeroSectionSphere B r hr u)) i = 0
      rw [GeneralizedBottManifold.bottAffineChart_apply_mk kExt hv]
      ext j
      rw [GeneralizedBottManifold.bottAffineCoordRaw_def,
        GeneralizedBottManifold.torusActionRaw_def]
      have hk0 : kExt i = 0 := by simp [kExt, hi]
      have hsucc : (kExt i).succAbove j = j.succ := by rw [hk0, Fin.succAbove_zero]
      have hw0 : (zeroSectionSphere B r hr u i).1 ((kExt i).succAbove j) = 0 := by
        rw [hsucc]
        simp only [zeroSectionSphere, hi, ↓reduceDIte]
        simp [Fin.succ_ne_zero]
      rw [hw0, mul_zero]
      rfl

/-- The geometric zero-section `truncateZeroSection B r hr` is holomorphic at every regularity
order `n : ℕ∞ω`. -/
theorem contMDiff_truncateZeroSection {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ) (hr : r ≤ h)
    (n : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, BottModelSpace (B.truncate r hr)) 𝓘(ℂ, BottModelSpace B) n
      (truncateZeroSection B r hr) := by
  intro q
  obtain ⟨k, hq⟩ := GeneralizedBottManifold.exists_mem_bottAffineOpen q
  let kExt : ∀ l : Fin h, Fin (B.fiberDim l + 1) :=
    fun l ↦ if hl : l.val < r then k ⟨l.val, hl⟩ else 0
  let embLin : BottModelSpace (B.truncate r hr) → BottModelSpace B :=
    fun z i ↦ if hi : i.val < r then z ⟨i.val, hi⟩ else 0
  have hemb : ContMDiff 𝓘(ℂ, BottModelSpace (B.truncate r hr)) 𝓘(ℂ, BottModelSpace B) n embLin := by
    refine (contDiff_pi.mpr fun i ↦ ?_).contMDiff
    by_cases hi : i.val < r
    · simp only [embLin, hi, ↓reduceDIte]
      exact contDiff_apply ℂ _ (⟨i.val, hi⟩ : Fin r)
    · simp only [embLin, hi, ↓reduceDIte]
      exact contDiff_const
  have hcomp : ContMDiffAt 𝓘(ℂ, BottModelSpace (B.truncate r hr)) 𝓘(ℂ, BottModelSpace B) n
      (fun x ↦ (GeneralizedBottManifold.bottAffineChart B kExt).symm
        (embLin (GeneralizedBottManifold.bottAffineChart (B.truncate r hr) k x))) q :=
    (GeneralizedBottManifold.contMDiff_bottAffineChart_symm kExt n _).comp q
      ((hemb _).comp q ((GeneralizedBottManifold.contMDiffOn_bottAffineChart k n).contMDiffAt
        ((GeneralizedBottManifold.isOpen_bottAffineOpen k).mem_nhds hq)))
  refine hcomp.congr_of_eventuallyEq <|
    Filter.mem_of_superset ((GeneralizedBottManifold.isOpen_bottAffineOpen k).mem_nhds hq)
      fun x hx ↦ ?_
  change truncateZeroSection B r hr x =
    (GeneralizedBottManifold.bottAffineChart B kExt).symm
      (embLin (GeneralizedBottManifold.bottAffineChart (B.truncate r hr) k x))
  have hx' : truncateZeroSection B r hr x ∈
      (GeneralizedBottManifold.bottAffineChart B kExt).source := by
    rw [GeneralizedBottManifold.bottAffineChart_source]
    exact truncateZeroSection_mem_bottAffineOpen B r hr k hx
  have hchart : embLin (GeneralizedBottManifold.bottAffineChart (B.truncate r hr) k x) =
      GeneralizedBottManifold.bottAffineChart B kExt (truncateZeroSection B r hr x) :=
    funext fun i ↦ (bottAffineChart_truncateZeroSection B r hr k hx i).symm
  rw [hchart]
  exact ((GeneralizedBottManifold.bottAffineChart B kExt).left_inv hx').symm

/-- The geometric zero-section `truncateZeroSection B r hr` is real $C^n$-smooth at every
regularity order `n : ℕ∞ω`. -/
theorem contMDiff_truncateZeroSection_real {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ)
    (hr : r ≤ h) (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, BottModelSpace (B.truncate r hr)) 𝓘(ℝ, BottModelSpace B) n
      (truncateZeroSection B r hr) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (contMDiff_truncateZeroSection B r hr n).restrictScalars ℝ

/-- Every $0$-stage generalized Bott manifold is a single point (`Subsingleton`). -/
theorem subsingleton_bottManifold_zero (B : GeneralizedBottTower 0) :
    Subsingleton (GeneralizedBottManifold B) :=
  ⟨fun p q ↦ by
    induction p using GeneralizedBottManifold.inductionOn with
    | h u =>
      induction q using GeneralizedBottManifold.inductionOn with
      | h v =>
        congr 1
        funext i
        exact i.elim0⟩

/-- The canonical basepoint of `GeneralizedBottManifold B`, represented by the standard unit
vector $(1, 0, \dots, 0) \in S^{2 n_i + 1}$ in every stage. -/
noncomputable def bottBasePoint {h : ℕ} (B : GeneralizedBottTower h) :
    GeneralizedBottManifold B :=
  GeneralizedBottManifold.mk fun _ ↦ ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The canonical basepoint belongs to the $0$-th standard affine chart domain. -/
theorem bottBasePoint_mem_bottAffineOpen_zero {h : ℕ} (B : GeneralizedBottTower h) :
    bottBasePoint B ∈ GeneralizedBottManifold.bottAffineOpen B (fun _ ↦ 0) := by
  rw [bottBasePoint, GeneralizedBottManifold.mk_mem_bottAffineOpen_iff]
  intro i
  simp

/-- Stage-truncation projection sends `bottBasePoint B` to `bottBasePoint (B.truncate r hr)`. -/
@[simp, grind =]
theorem truncateProj_bottBasePoint {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ) (hr : r ≤ h) :
    GeneralizedBottManifold.truncateProj B r hr (bottBasePoint B) =
      bottBasePoint (B.truncate r hr) := by
  rw [bottBasePoint, bottBasePoint, GeneralizedBottManifold.truncateProj_mk]
  rfl

/-- Geometric zero-section sends `bottBasePoint (B.truncate r hr)` to `bottBasePoint B`. -/
@[simp, grind =]
theorem truncateZeroSection_bottBasePoint {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ)
    (hr : r ≤ h) :
    truncateZeroSection B r hr (bottBasePoint (B.truncate r hr)) = bottBasePoint B := by
  rw [bottBasePoint, bottBasePoint, truncateZeroSection_mk]
  congr 1
  funext i
  by_cases hi : i.val < r
  · simp [hi]; rfl
  · simp [hi]

/-- Canonical inclusion of the model fiber $\prod_{j=0}^{h-r-1} \mathbb{C}P^{n_{r+j}}$ into the
total space $M(B_h)$ over `bottBasePoint (B.truncate r hr)` when $B$ is upper-decoupled from
stage $r$. -/
noncomputable def upperFiberZeroInclusion {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ)
    (hr : r ≤ h) (hdec : B.IsUpperDecoupled r) :
    GeneralizedBottManifold.UpperFiber B r hr → GeneralizedBottManifold B :=
  let e := GeneralizedBottManifold.upperFiberTrivialization B r hr hdec (fun _ ↦ 0)
  fun f ↦
    (GeneralizedBottManifold.upperFiberTotalSpaceHomeomorph B r hr).symm
      (e.toOpenPartialHomeomorph.symm (bottBasePoint (B.truncate r hr), f))

/-- The image of `upperFiberZeroInclusion` lies in the fiber of `truncateProj` over
`bottBasePoint (B.truncate r hr)`. -/
theorem truncateProj_upperFiberZeroInclusion {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ)
    (hr : r ≤ h) (hdec : B.IsUpperDecoupled r) (f : GeneralizedBottManifold.UpperFiber B r hr) :
    GeneralizedBottManifold.truncateProj B r hr (upperFiberZeroInclusion B r hr hdec f) =
      bottBasePoint (B.truncate r hr) := by
  let e := GeneralizedBottManifold.upperFiberTrivialization B r hr hdec (fun _ ↦ 0)
  let b₀ := bottBasePoint (B.truncate r hr)
  have hmem_tgt : (b₀, f) ∈ e.target := by
    rw [e.target_eq, GeneralizedBottManifold.upperFiberTrivialization_baseSet]
    exact ⟨bottBasePoint_mem_bottAffineOpen_zero (B.truncate r hr), mem_univ f⟩
  have hmem_src : e.toOpenPartialHomeomorph.symm (b₀, f) ∈ e.source :=
    e.toOpenPartialHomeomorph.map_target hmem_tgt
  have hproj : (e.toOpenPartialHomeomorph.symm (b₀, f)).1 = b₀ := by
    have h1 := e.proj_toFun _ hmem_src
    have h2 := e.toOpenPartialHomeomorph.right_inv hmem_tgt
    exact h1.symm.trans (congr_arg Prod.fst h2)
  dsimp only [upperFiberZeroInclusion]
  rw [GeneralizedBottManifold.upperFiberTotalSpaceHomeomorph_symm_apply]
  exact (e.toOpenPartialHomeomorph.symm (b₀, f)).2.2.trans hproj

/-- The upper-fiber zero inclusion is continuous. -/
@[fun_prop]
theorem continuous_upperFiberZeroInclusion {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ)
    (hr : r ≤ h) (hdec : B.IsUpperDecoupled r) :
    Continuous (upperFiberZeroInclusion B r hr hdec) := by
  let e := GeneralizedBottManifold.upperFiberTrivialization B r hr hdec (fun _ ↦ 0)
  let b₀ := bottBasePoint (B.truncate r hr)
  have hpair : Continuous fun f : GeneralizedBottManifold.UpperFiber B r hr ↦ (b₀, f) :=
    continuous_const.prodMk continuous_id
  have hinv : Continuous fun f : GeneralizedBottManifold.UpperFiber B r hr ↦
      e.toOpenPartialHomeomorph.symm (b₀, f) :=
    e.continuousOn_invFun.comp_continuous hpair fun f ↦ by
      rw [e.target_eq, GeneralizedBottManifold.upperFiberTrivialization_baseSet]
      exact ⟨bottBasePoint_mem_bottAffineOpen_zero (B.truncate r hr), mem_univ f⟩
  exact (GeneralizedBottManifold.upperFiberTotalSpaceHomeomorph B r hr).symm.continuous.comp hinv

/-- The upper-fiber zero inclusion is injective. -/
theorem upperFiberZeroInclusion_injective {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ)
    (hr : r ≤ h) (hdec : B.IsUpperDecoupled r) :
    Function.Injective (upperFiberZeroInclusion B r hr hdec) := by
  intro f₁ f₂ hEq
  let e := GeneralizedBottManifold.upperFiberTrivialization B r hr hdec (fun _ ↦ 0)
  let b₀ := bottBasePoint (B.truncate r hr)
  have htot : e.toOpenPartialHomeomorph.symm (b₀, f₁) =
      e.toOpenPartialHomeomorph.symm (b₀, f₂) :=
    (GeneralizedBottManifold.upperFiberTotalSpaceHomeomorph B r hr).symm.injective hEq
  have hmem₁ : (b₀, f₁) ∈ e.target := by
    rw [e.target_eq, GeneralizedBottManifold.upperFiberTrivialization_baseSet]
    exact ⟨bottBasePoint_mem_bottAffineOpen_zero _, mem_univ _⟩
  have hmem₂ : (b₀, f₂) ∈ e.target := by
    rw [e.target_eq, GeneralizedBottManifold.upperFiberTrivialization_baseSet]
    exact ⟨bottBasePoint_mem_bottAffineOpen_zero _, mem_univ _⟩
  have h1 := e.toOpenPartialHomeomorph.right_inv hmem₁
  have h2 := e.toOpenPartialHomeomorph.right_inv hmem₂
  have hpair : (b₀, f₁) = (b₀, f₂) := h1.symm.trans ((congr_arg e htot).trans h2)
  exact congr_arg Prod.snd hpair

end GeometricZeroSection

/-! ### Section 2: Dual Cohomology Retractions, Graded Injectivity, and Contravariant Duality -/

section CohomologyRetractionsAndDuality

/-- Canonical $R$-algebra isomorphism $H^*(B_0; R) \simeq_R R$ for a $0$-stage generalized Bott
tower, given by the augmentation homomorphism. -/
noncomputable def zeroStageCohomologyAlgEquiv (B : GeneralizedBottTower 0) (R : Type*)
    [CommRing R] : B.BottCohomologyRing R ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom (B.bottAugmentation R) (Algebra.ofId R (B.BottCohomologyRing R))
    (AlgHom.ext fun _ ↦ by simp)
    (GeneralizedBottTower.bottCohomologyAlgHom_ext fun i ↦ i.elim0)

/-- The forward map of `zeroStageCohomologyAlgEquiv` is `bottAugmentation`. -/
@[simp, grind =]
theorem zeroStageCohomologyAlgEquiv_apply (B : GeneralizedBottTower 0) (R : Type*) [CommRing R]
    (x : B.BottCohomologyRing R) :
    zeroStageCohomologyAlgEquiv B R x = B.bottAugmentation R x := by
  rfl

/-- The inverse map of `zeroStageCohomologyAlgEquiv` is `algebraMap`. -/
@[simp, grind =]
theorem zeroStageCohomologyAlgEquiv_symm_apply (B : GeneralizedBottTower 0) (R : Type*)
    [CommRing R] (r : R) :
    (zeroStageCohomologyAlgEquiv B R).symm r = algebraMap R (B.BottCohomologyRing R) r := by
  rfl

private noncomputable def truncateRetractEval {h : ℕ} (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] {m : ℕ} (hm : m ≤ h) :
    MvPolynomial (Fin h) R →ₐ[R] (B.truncate m hm).BottCohomologyRing R :=
  MvPolynomial.aeval fun k : Fin h ↦
    if hk : k.val < m then (B.truncate m hm).bottCohomologyGen R ⟨k.val, hk⟩ else 0

private lemma truncateRetractEval_comp_rename {h : ℕ} (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] {m : ℕ} (hm : m ≤ h) :
    (truncateRetractEval B R hm).comp (MvPolynomial.rename (Fin.castLE hm)) =
      (B.truncate m hm).bottCohomologyMk R :=
  MvPolynomial.algHom_ext fun k ↦ by
    simp [truncateRetractEval, k.isLt, GeneralizedBottTower.bottCohomologyGen_def]

private lemma rename_castLE_stageRelationPoly_aux {h : ℕ} (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] {m : ℕ} (hm : m ≤ h) (i : Fin m) :
    MvPolynomial.rename (Fin.castLE hm) ((B.truncate m hm).stageRelationPoly R i) =
      B.stageRelationPoly R (Fin.castLE hm i) := by
  rw [GeneralizedBottTower.stageRelationPoly_def, GeneralizedBottTower.stageRelationPoly_def,
    map_mul, MvPolynomial.rename_X, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [map_add, MvPolynomial.rename_X]
  congr 1
  let r' : Fin (B.fiberDim (Fin.castLE hm i)) := r
  rw [GeneralizedBottTower.lineBundleRootPoly_eq_sum_lt (B.truncate m hm) R i r,
    GeneralizedBottTower.lineBundleRootPoly_eq_sum_lt B R (Fin.castLE hm i) r', map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, MvPolynomial.rename_X]
    rfl

/-- Algebraic cohomology retraction $H^*(B_h; R) \to_{\mathrm{Alg}} H^*(B_m; R)$ ($m \le h$)
dual to `truncateZeroSection`, sending $x_i \mapsto x_i$ for $i < m$ and $x_i \mapsto 0$ for
$i \ge m$. -/
noncomputable def truncateCohomologyRetract {h : ℕ} (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] {m : ℕ} (hm : m ≤ h) :
    B.BottCohomologyRing R →ₐ[R] (B.truncate m hm).BottCohomologyRing R :=
  B.bottCohomologyLift R (truncateRetractEval B R hm) fun i ↦ by
    by_cases hi : i.val < m
    · let i' : Fin m := ⟨i.val, hi⟩
      have hi_eq : Fin.castLE hm i' = i := Fin.ext rfl
      rw [← hi_eq, ← rename_castLE_stageRelationPoly_aux B R hm i']
      have hcomp := DFunLike.congr_fun (truncateRetractEval_comp_rename B R hm)
        ((B.truncate m hm).stageRelationPoly R i')
      rw [AlgHom.comp_apply] at hcomp
      rw [hcomp, GeneralizedBottTower.bottCohomologyMk_stageRelationPoly]
    · rw [GeneralizedBottTower.stageRelationPoly_def, map_mul, truncateRetractEval,
        MvPolynomial.aeval_X, dite_eq_right_iff.mpr fun h' ↦ absurd h' hi, zero_mul]

/-- Action of `truncateCohomologyRetract` on polynomial classes. -/
@[simp, grind =]
theorem truncateCohomologyRetract_mk {h : ℕ} (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] {m : ℕ} (hm : m ≤ h) (p : MvPolynomial (Fin h) R) :
    truncateCohomologyRetract B R hm (B.bottCohomologyMk R p) =
      MvPolynomial.aeval (fun k : Fin h ↦
        if hk : k.val < m then (B.truncate m hm).bottCohomologyGen R ⟨k.val, hk⟩ else 0) p := by
  rfl

/-- `truncateCohomologyRetract` preserves cohomology generators $x_k$ with $k < m$. -/
@[simp, grind =]
theorem truncateCohomologyRetract_gen_lt {h : ℕ} (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] {m : ℕ} (hm : m ≤ h) {k : Fin h} (hk : k.val < m) :
    truncateCohomologyRetract B R hm (B.bottCohomologyGen R k) =
      (B.truncate m hm).bottCohomologyGen R ⟨k.val, hk⟩ := by
  rw [GeneralizedBottTower.bottCohomologyGen_def, truncateCohomologyRetract_mk,
    MvPolynomial.aeval_X]
  simp only [hk, ↓reduceDIte]

/-- `truncateCohomologyRetract` annihilates cohomology generators $x_k$ with $m \le k$. -/
@[simp, grind =]
theorem truncateCohomologyRetract_gen_ge {h : ℕ} (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] {m : ℕ} (hm : m ≤ h) {k : Fin h} (hk : m ≤ k.val) :
    truncateCohomologyRetract B R hm (B.bottCohomologyGen R k) = 0 := by
  rw [GeneralizedBottTower.bottCohomologyGen_def, truncateCohomologyRetract_mk,
    MvPolynomial.aeval_X, dite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr hk)]

/-- At full height $m = h$, `truncateCohomologyRetract` is the identity algebra homomorphism. -/
@[simp]
theorem truncateCohomologyRetract_self {h : ℕ} (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] :
    truncateCohomologyRetract B R le_rfl = AlgHom.id R (B.BottCohomologyRing R) :=
  GeneralizedBottTower.bottCohomologyAlgHom_ext fun k ↦ by
    change truncateCohomologyRetract B R le_rfl (B.bottCohomologyGen R k) = B.bottCohomologyGen R k
    rw [truncateCohomologyRetract_gen_lt B R le_rfl k.isLt]
    rfl

/-- Functoriality of cohomology retractions across nested truncations $m_1 \le m_2 \le h$. -/
theorem truncateCohomologyRetract_comp {h : ℕ} (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] {m₁ m₂ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ h) :
    (truncateCohomologyRetract (B.truncate m₂ h₂) R h₁₂).comp
        (truncateCohomologyRetract B R h₂) =
      truncateCohomologyRetract B R (h₁₂.trans h₂) :=
  GeneralizedBottTower.bottCohomologyAlgHom_ext fun k ↦ by
    change truncateCohomologyRetract (B.truncate m₂ h₂) R h₁₂
        (truncateCohomologyRetract B R h₂ (B.bottCohomologyGen R k)) =
      truncateCohomologyRetract B R (h₁₂.trans h₂) (B.bottCohomologyGen R k)
    by_cases hk1 : k.val < m₁
    · have hk2 : k.val < m₂ := lt_of_lt_of_le hk1 h₁₂
      rw [truncateCohomologyRetract_gen_lt B R h₂ hk2,
        truncateCohomologyRetract_gen_lt (B.truncate m₂ h₂) R h₁₂ hk1,
        truncateCohomologyRetract_gen_lt B R (h₁₂.trans h₂) hk1]
      rfl
    · rw [truncateCohomologyRetract_gen_ge B R (h₁₂.trans h₂) (not_lt.mp hk1)]
      by_cases hk2 : k.val < m₂
      · rw [truncateCohomologyRetract_gen_lt B R h₂ hk2,
          truncateCohomologyRetract_gen_ge (B.truncate m₂ h₂) R h₁₂ (not_lt.mp hk1)]
        rfl
      · rw [truncateCohomologyRetract_gen_ge B R h₂ (not_lt.mp hk2), map_zero]
        rfl

/-- Algebraic section–retraction identity: `truncateCohomologyRetract` is a left inverse to
`truncateCohomologyAlgHom`. -/
@[simp]
theorem truncateCohomologyRetract_comp_truncateCohomologyAlgHom {h : ℕ}
    (B : GeneralizedBottTower h) (R : Type*) [CommRing R] {m : ℕ} (hm : m ≤ h) :
    (truncateCohomologyRetract B R hm).comp (B.truncateCohomologyAlgHom R hm) =
      AlgHom.id R ((B.truncate m hm).BottCohomologyRing R) :=
  GeneralizedBottTower.bottCohomologyAlgHom_ext fun k ↦ by
    change truncateCohomologyRetract B R hm
        (B.truncateCohomologyAlgHom R hm ((B.truncate m hm).bottCohomologyGen R k)) =
      (B.truncate m hm).bottCohomologyGen R k
    rw [GeneralizedBottTower.truncateCohomologyAlgHom_gen,
      truncateCohomologyRetract_gen_lt B R hm k.isLt]
    rfl

/-- Pointwise algebraic section–retraction identity. -/
@[simp, grind =]
theorem truncateCohomologyRetract_truncateCohomologyAlgHom {h : ℕ} (B : GeneralizedBottTower h)
    (R : Type*) [CommRing R] {m : ℕ} (hm : m ≤ h)
    (x : (B.truncate m hm).BottCohomologyRing R) :
    truncateCohomologyRetract B R hm (B.truncateCohomologyAlgHom R hm x) = x :=
  DFunLike.congr_fun (truncateCohomologyRetract_comp_truncateCohomologyAlgHom B R hm) x

/-- Every stage cohomology retraction `truncateCohomologyRetract B R hm` is surjective. -/
theorem truncateCohomologyRetract_surjective {h : ℕ} (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] {m : ℕ} (hm : m ≤ h) :
    Function.Surjective (truncateCohomologyRetract B R hm) :=
  Function.RightInverse.surjective (truncateCohomologyRetract_truncateCohomologyAlgHom B R hm)

private lemma isHomogeneous_aeval_degree_one {α β R : Type*} [CommRing R]
    {f : α → MvPolynomial β R} (hf : ∀ i : α, (f i).IsHomogeneous 1)
    {d : ℕ} {p : MvPolynomial α R} (hp : p.IsHomogeneous d) :
    (MvPolynomial.aeval f p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hsum : ∑ i ∈ m.support, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  have hprod : (∏ i ∈ m.support, f i ^ m i).IsHomogeneous (∑ i ∈ m.support, m i) :=
    MvPolynomial.IsHomogeneous.prod m.support (fun i ↦ f i ^ m i) (fun i ↦ m i) fun i _ ↦ by
      simpa using (hf i).pow (m i)
  rw [hsum] at hprod
  exact hprod

/-- `truncateCohomologyRetract` preserves homogeneous degree-$2d$ submodules. -/
theorem truncateCohomologyRetract_mem_bottHomogeneousSubmodule {h : ℕ}
    (B : GeneralizedBottTower h) (R : Type*) [CommRing R] {m : ℕ} (hm : m ≤ h) {d : ℕ}
    {x : B.BottCohomologyRing R} (hx : x ∈ B.bottHomogeneousSubmodule R d) :
    truncateCohomologyRetract B R hm x ∈ (B.truncate m hm).bottHomogeneousSubmodule R d := by
  obtain ⟨p, hp, rfl⟩ := GeneralizedBottTower.mem_bottHomogeneousSubmodule_iff.mp hx
  let f : Fin h → MvPolynomial (Fin m) R :=
    fun k ↦ if hk : k.val < m then MvPolynomial.X ⟨k.val, hk⟩ else 0
  have hf : ∀ k : Fin h, (f k).IsHomogeneous 1 := fun k ↦ by
    by_cases hk : k.val < m
    · simp only [f, hk, ↓reduceDIte]
      exact MvPolynomial.isHomogeneous_X R _
    · simp only [f, hk, ↓reduceDIte]
      exact MvPolynomial.isHomogeneous_zero (Fin m) R 1
  have hcomp : ((B.truncate m hm).bottCohomologyMk R).comp (MvPolynomial.aeval f) =
      truncateRetractEval B R hm :=
    MvPolynomial.algHom_ext fun k ↦ by
      by_cases hk : k.val < m
      · simp [f, truncateRetractEval, hk, GeneralizedBottTower.bottCohomologyGen_def]
      · simp [f, truncateRetractEval, hk]
  refine GeneralizedBottTower.mem_bottHomogeneousSubmodule_iff.mpr
    ⟨MvPolynomial.aeval f p, isHomogeneous_aeval_degree_one hf hp, ?_⟩
  exact DFunLike.congr_fun hcomp p

/-- Composing the $0$-stage cohomology retraction with `zeroStageCohomologyAlgEquiv` recovers the
augmentation homomorphism `bottAugmentation`. -/
theorem truncateCohomologyRetract_zero_eq_bottAugmentation {h : ℕ} (B : GeneralizedBottTower h)
    (R : Type*) [CommRing R] :
    (zeroStageCohomologyAlgEquiv (B.truncate 0 (Nat.zero_le h)) R).toAlgHom.comp
        (truncateCohomologyRetract B R (Nat.zero_le h)) =
      B.bottAugmentation R :=
  GeneralizedBottTower.bottCohomologyAlgHom_ext fun k ↦ by
    change zeroStageCohomologyAlgEquiv (B.truncate 0 (Nat.zero_le h)) R
        (truncateCohomologyRetract B R (Nat.zero_le h) (B.bottCohomologyGen R k)) =
      B.bottAugmentation R (B.bottCohomologyGen R k)
    rw [truncateCohomologyRetract_gen_ge B R (Nat.zero_le h) (Nat.zero_le k.val), map_zero,
      GeneralizedBottTower.bottAugmentation_gen]

/-- Augmentation commutes with every stage-truncation cohomology pullback. -/
@[simp, grind =]
theorem bottAugmentation_comp_truncateCohomology_simp {h : ℕ} (B : GeneralizedBottTower h)
    (R : Type*) [CommRing R] {m : ℕ} (hm : m ≤ h) :
    (B.bottAugmentation R).comp (B.truncateCohomologyAlgHom R hm) =
      (B.truncate m hm).bottAugmentation R :=
  GeneralizedBottTower.bottCohomologyAlgHom_ext fun k ↦ by
    change B.bottAugmentation R
        (B.truncateCohomologyAlgHom R hm ((B.truncate m hm).bottCohomologyGen R k)) =
      (B.truncate m hm).bottAugmentation R ((B.truncate m hm).bottCohomologyGen R k)
    rw [GeneralizedBottTower.truncateCohomologyAlgHom_gen,
      GeneralizedBottTower.bottAugmentation_gen, GeneralizedBottTower.bottAugmentation_gen]

/-- Pointwise compatibility of `bottAugmentation` with `truncateCohomologyAlgHom`. -/
@[simp, grind =]
theorem bottAugmentation_truncateCohomologyAlgHom {h : ℕ} (B : GeneralizedBottTower h)
    (R : Type*) [CommRing R] {m : ℕ} (hm : m ≤ h)
    (x : (B.truncate m hm).BottCohomologyRing R) :
    B.bottAugmentation R (B.truncateCohomologyAlgHom R hm x) =
      (B.truncate m hm).bottAugmentation R x :=
  DFunLike.congr_fun (bottAugmentation_comp_truncateCohomology_simp B R hm) x

/-- Bidirectional grading preservation: a class in $H^*(B_m; R)$ is homogeneous of degree $2d$ if
and only if its pullback to $H^*(B_h; R)$ is homogeneous of degree $2d$. -/
@[simp]
theorem truncateCohomologyAlgHom_mem_bottHomogeneousSubmodule_iff {h : ℕ}
    (B : GeneralizedBottTower h) (R : Type*) [CommRing R] {m : ℕ} (hm : m ≤ h) {d : ℕ}
    {x : (B.truncate m hm).BottCohomologyRing R} :
    B.truncateCohomologyAlgHom R hm x ∈ B.bottHomogeneousSubmodule R d ↔
      x ∈ (B.truncate m hm).bottHomogeneousSubmodule R d :=
  ⟨fun hx ↦ by
    have hret := truncateCohomologyRetract_mem_bottHomogeneousSubmodule B R hm hx
    rwa [truncateCohomologyRetract_truncateCohomologyAlgHom] at hret,
  B.truncateCohomologyAlgHom_mem_bottHomogeneousSubmodule R hm⟩

/-- A cohomology class in $H^*(B_h; R)$ belongs to the image of `truncateCohomologyAlgHom` if and
only if it is fixed by the idempotent `truncateCohomologyAlgHom ∘ truncateCohomologyRetract`. -/
theorem mem_range_truncateCohomologyAlgHom_iff {h : ℕ} (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] {m : ℕ} (hm : m ≤ h) {y : B.BottCohomologyRing R} :
    y ∈ (B.truncateCohomologyAlgHom R hm).range ↔
      B.truncateCohomologyAlgHom R hm (truncateCohomologyRetract B R hm y) = y := by
  constructor
  · rintro ⟨x, rfl⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      truncateCohomologyRetract_truncateCohomologyAlgHom]
  · intro hy
    exact ⟨truncateCohomologyRetract B R hm y, hy⟩

/-- Every stage-truncation cohomology pullback is injective, reflects and preserves every
homogeneous degree-$2d$ submodule, and induces a graded ring isomorphism onto its image
subalgebra `(B.truncateCohomologyAlgHom R hm).range`. -/
theorem truncateCohomologyAlgHom_injective_graded {h : ℕ} (B : GeneralizedBottTower h)
    (R : Type*) [CommRing R] {m : ℕ} (hm : m ≤ h) :
    Function.Injective (B.truncateCohomologyAlgHom R hm) ∧
    (∀ (d : ℕ) (x : (B.truncate m hm).BottCohomologyRing R),
      B.truncateCohomologyAlgHom R hm x ∈ B.bottHomogeneousSubmodule R d ↔
        x ∈ (B.truncate m hm).bottHomogeneousSubmodule R d) ∧
    IsGradedRingEquiv
      (fun d ↦ ((B.truncate m hm).bottHomogeneousSubmodule R d : Set _))
      (fun d ↦ {y : (B.truncateCohomologyAlgHom R hm).range |
        (y : B.BottCohomologyRing R) ∈ B.bottHomogeneousSubmodule R d})
      (AlgEquiv.ofInjective (B.truncateCohomologyAlgHom R hm)
        (B.truncateCohomologyAlgHom_injective R hm)).toRingEquiv :=
  ⟨B.truncateCohomologyAlgHom_injective R hm,
   fun _ _ ↦ truncateCohomologyAlgHom_mem_bottHomogeneousSubmodule_iff B R hm,
   fun _ x ↦ truncateCohomologyAlgHom_mem_bottHomogeneousSubmodule_iff B R hm (x := x)⟩

/-- Contravariant tower duality unifying geometric stage-truncation projections and zero-sections
with algebraic cohomology pullbacks and retractions across nested stages $m_1 \le m_2 \le h$. -/
theorem truncateProj_towerFunctor_section_retract {h : ℕ} (B : GeneralizedBottTower h)
    (R : Type*) [CommRing R] {m₁ m₂ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ h) :
    (GeneralizedBottManifold.truncateProj (B.truncate m₂ h₂) m₁ h₁₂ ∘
        GeneralizedBottManifold.truncateProj B m₂ h₂ =
      GeneralizedBottManifold.truncateProj B m₁ (h₁₂.trans h₂)) ∧
    (truncateZeroSection B m₂ h₂ ∘ truncateZeroSection (B.truncate m₂ h₂) m₁ h₁₂ =
      truncateZeroSection B m₁ (h₁₂.trans h₂)) ∧
    (GeneralizedBottManifold.truncateProj B m₂ h₂ ∘ truncateZeroSection B m₂ h₂ = id) ∧
    ((B.truncateCohomologyAlgHom R h₂).comp
        ((B.truncate m₂ h₂).truncateCohomologyAlgHom R h₁₂) =
      B.truncateCohomologyAlgHom R (h₁₂.trans h₂)) ∧
    ((truncateCohomologyRetract (B.truncate m₂ h₂) R h₁₂).comp
        (truncateCohomologyRetract B R h₂) =
      truncateCohomologyRetract B R (h₁₂.trans h₂)) ∧
    ((truncateCohomologyRetract B R h₂).comp (B.truncateCohomologyAlgHom R h₂) =
      AlgHom.id R ((B.truncate m₂ h₂).BottCohomologyRing R)) :=
  ⟨GeneralizedBottManifold.truncateProj_comp_truncateProj B h₁₂ h₂,
   truncateZeroSection_comp B h₁₂ h₂,
   truncateProj_comp_truncateZeroSection B m₂ h₂,
   B.truncateCohomologyAlgHom_comp R h₁₂ h₂,
   truncateCohomologyRetract_comp B R h₁₂ h₂,
   truncateCohomologyRetract_comp_truncateCohomologyAlgHom B R h₂⟩

/-- Cohomology restriction homomorphism from $H^*(B_h; R)$ to the cohomology ring of the trivial
upper-fiber tower $\prod_{j=0}^{h-r-1} \mathbb{C}P^{n_{r+j}}$ when $B$ is upper-decoupled from
stage $r$, sending lower generators $x_k$ ($k < r$) to $0$ and upper generators $x_{r+j}$ to
fiber generators. -/
noncomputable def upperFiberCohomologyRestr {h : ℕ} (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] (r : ℕ) (hr : r ≤ h) (hdec : B.IsUpperDecoupled r) :
    B.BottCohomologyRing R →ₐ[R]
      (GeneralizedBottTower.trivialGeneralizedBottTower
        (fun j : Fin (h - r) ↦ B.fiberDim (GeneralizedBottManifold.upperIdx r hr j))
        (fun j ↦ B.fiberDim_pos (GeneralizedBottManifold.upperIdx r hr j))).BottCohomologyRing R :=
  let F := GeneralizedBottTower.trivialGeneralizedBottTower
    (fun j : Fin (h - r) ↦ B.fiberDim (GeneralizedBottManifold.upperIdx r hr j))
    (fun j ↦ B.fiberDim_pos (GeneralizedBottManifold.upperIdx r hr j))
  let ev : MvPolynomial (Fin h) R →ₐ[R] F.BottCohomologyRing R :=
    MvPolynomial.aeval fun k : Fin h ↦
      if hk : r ≤ k.val then F.bottCohomologyGen R ⟨k.val - r, by omega⟩ else 0
  B.bottCohomologyLift R ev fun i ↦ by
    rw [GeneralizedBottTower.stageRelationPoly_def, map_mul]
    by_cases hi : r ≤ i.val
    · let j : Fin (h - r) := ⟨i.val - r, by omega⟩
      have hidx : GeneralizedBottManifold.upperIdx r hr j = i :=
        Fin.ext (show r + (i.val - r) = i.val by omega)
      have hevX : ev (MvPolynomial.X i) = F.bottCohomologyGen R j := by
        simp [ev, hi, j]
      have hroot0 : ∀ s : Fin (B.fiberDim i), ev (B.lineBundleRootPoly R i s) = 0 := fun s ↦ by
        rw [GeneralizedBottTower.lineBundleRootPoly_def, map_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [map_smul]
        by_cases hk : r ≤ k.val
        · rw [hdec i s k hi hk, Int.cast_zero, zero_smul]
        · simp [ev, hk]
      rw [hevX, map_prod]
      have hprod : ∏ s : Fin (B.fiberDim i),
          ev (MvPolynomial.X i + B.lineBundleRootPoly R i s) =
          F.bottCohomologyGen R j ^ B.fiberDim i := by
        have hterm : ∀ s : Fin (B.fiberDim i),
            ev (MvPolynomial.X i + B.lineBundleRootPoly R i s) = F.bottCohomologyGen R j :=
          fun s ↦ by rw [map_add, hevX, hroot0 s, add_zero]
        simp [hterm]
      rw [hprod, ← pow_succ', ← hidx]
      exact GeneralizedBottTower.trivialGeneralizedBottTower_bottCohomologyGen_pow_eq_zero R
        (fun j' : Fin (h - r) ↦ B.fiberDim (GeneralizedBottManifold.upperIdx r hr j'))
        (fun j' ↦ B.fiberDim_pos (GeneralizedBottManifold.upperIdx r hr j')) j
    · have hX0 : ev (MvPolynomial.X i) = 0 := by simp [ev, hi]
      rw [hX0, zero_mul]

/-- `upperFiberCohomologyRestr` annihilates base generators $x_k$ with $k < r$. -/
@[simp, grind =]
theorem upperFiberCohomologyRestr_gen_lt {h : ℕ} (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] (r : ℕ) (hr : r ≤ h) (hdec : B.IsUpperDecoupled r) {k : Fin h}
    (hk : k.val < r) :
    upperFiberCohomologyRestr B R r hr hdec (B.bottCohomologyGen R k) = 0 := by
  rw [GeneralizedBottTower.bottCohomologyGen_def, upperFiberCohomologyRestr,
    GeneralizedBottTower.bottCohomologyLift_mk, MvPolynomial.aeval_X,
    dite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le.mpr hk)]

/-- `upperFiberCohomologyRestr` sends upper stage generator $x_{r+j}$ to the $j$-th fiber
generator. -/
@[simp, grind =]
theorem upperFiberCohomologyRestr_gen_upperIdx {h : ℕ} (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] (r : ℕ) (hr : r ≤ h) (hdec : B.IsUpperDecoupled r) (j : Fin (h - r)) :
    upperFiberCohomologyRestr B R r hr hdec
        (B.bottCohomologyGen R (GeneralizedBottManifold.upperIdx r hr j)) =
      (GeneralizedBottTower.trivialGeneralizedBottTower
        (fun j' : Fin (h - r) ↦ B.fiberDim (GeneralizedBottManifold.upperIdx r hr j'))
        (fun j' ↦ B.fiberDim_pos (GeneralizedBottManifold.upperIdx r hr j'))).bottCohomologyGen
          R j := by
  rw [GeneralizedBottTower.bottCohomologyGen_def, upperFiberCohomologyRestr,
    GeneralizedBottTower.bottCohomologyLift_mk, MvPolynomial.aeval_X]
  have hle : r ≤ (GeneralizedBottManifold.upperIdx r hr j).val := Nat.le_add_right r j.val
  simp only [hle, ↓reduceDIte]
  congr 1
  exact Fin.ext (show r + j.val - r = j.val by omega)

/-- The upper-fiber cohomology restriction map is surjective (Leray–Hirsch total-non-cohomologous
to zero property for upper-decoupled generalized Bott bundles). -/
theorem upperFiberCohomologyRestr_surjective {h : ℕ} (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] (r : ℕ) (hr : r ≤ h) (hdec : B.IsUpperDecoupled r) :
    Function.Surjective (upperFiberCohomologyRestr B R r hr hdec) := by
  let F := GeneralizedBottTower.trivialGeneralizedBottTower
    (fun j : Fin (h - r) ↦ B.fiberDim (GeneralizedBottManifold.upperIdx r hr j))
    (fun j ↦ B.fiberDim_pos (GeneralizedBottManifold.upperIdx r hr j))
  have hcomp : (upperFiberCohomologyRestr B R r hr hdec).comp
      ((B.bottCohomologyMk R).comp (MvPolynomial.rename (GeneralizedBottManifold.upperIdx r hr))) =
      F.bottCohomologyMk R :=
    MvPolynomial.algHom_ext fun j ↦ by
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X,
        ← GeneralizedBottTower.bottCohomologyGen_def]
      exact upperFiberCohomologyRestr_gen_upperIdx B R r hr hdec j
  intro y
  obtain ⟨q, rfl⟩ := F.bottCohomologyMk_surjective R y
  exact ⟨B.bottCohomologyMk R (MvPolynomial.rename (GeneralizedBottManifold.upperIdx r hr) q),
    DFunLike.congr_fun hcomp q⟩

/-- Composing `upperFiberCohomologyRestr` with the base pullback `truncateCohomologyAlgHom`
factors through the base augmentation homomorphism. -/
theorem upperFiberCohomologyRestr_comp_truncateCohomologyAlgHom {h : ℕ}
    (B : GeneralizedBottTower h) (R : Type*) [CommRing R] (r : ℕ) (hr : r ≤ h)
    (hdec : B.IsUpperDecoupled r) :
    (upperFiberCohomologyRestr B R r hr hdec).comp (B.truncateCohomologyAlgHom R hr) =
      (Algebra.ofId R _).comp ((B.truncate r hr).bottAugmentation R) :=
  GeneralizedBottTower.bottCohomologyAlgHom_ext fun k ↦ by
    change upperFiberCohomologyRestr B R r hr hdec
        (B.truncateCohomologyAlgHom R hr ((B.truncate r hr).bottCohomologyGen R k)) =
      algebraMap R _
        ((B.truncate r hr).bottAugmentation R ((B.truncate r hr).bottCohomologyGen R k))
    rw [GeneralizedBottTower.truncateCohomologyAlgHom_gen,
      upperFiberCohomologyRestr_gen_lt B R r hr hdec k.isLt,
      GeneralizedBottTower.bottAugmentation_gen, map_zero]

end CohomologyRetractionsAndDuality

/-! ### Section 3: Homogeneous Bases, Betti Ranks, and Poincaré Polynomials -/

section HomogeneousBasesAndPoincare

/-- Canonical $R$-module basis of the homogeneous degree-$2d$ cohomology piece
$H^{2d}(B_h; R)$, indexed by monomial multi-indices of total degree $d$. -/
noncomputable def bottHomogeneousBasis {h : ℕ} (B : GeneralizedBottTower h) (R : Type*)
    [CommRing R] (d : ℕ) :
    Module.Basis {e : B.BottMonomialIndex // ∑ i : Fin h, (e i).val = d} R
      (B.bottHomogeneousSubmodule R d) := by
  classical
  refine Module.Basis.ofEquivFun
    { toFun := fun z e ↦ (B.bottMonomialBasis R).repr z.1 e.1
      invFun := fun c ↦
        ⟨∑ e : {e : B.BottMonomialIndex // ∑ i : Fin h, (e i).val = d},
            c e • B.bottMonomial R e.1,
          Submodule.sum_mem _ fun e _ ↦
            Submodule.smul_mem _ _ (by
              have hmem := B.bottMonomial_mem_bottHomogeneousSubmodule R e.1
              rwa [e.2] at hmem)⟩
      map_add' := fun x y ↦ funext fun e ↦ by simp
      map_smul' := fun r x ↦ funext fun e ↦ by simp
      left_inv := fun z ↦ Subtype.ext <| by
        refine (B.bottMonomialBasis R).repr.injective (Finsupp.ext fun e₀ ↦ ?_)
        rw [← Module.Basis.coord_apply, map_sum]
        by_cases hdeg : ∑ i : Fin h, (e₀ i).val = d
        · rw [Finset.sum_eq_single ⟨e₀, hdeg⟩]
          · rw [← B.bottMonomialBasis_apply R e₀, map_smul, Module.Basis.coord_apply,
              Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
          · intro e _ hne
            have hne' : e.1 ≠ e₀ := fun heq ↦ hne (Subtype.ext heq)
            rw [← B.bottMonomialBasis_apply R e.1, map_smul, Module.Basis.coord_apply,
              Module.Basis.repr_self, Finsupp.single_eq_of_ne hne'.symm, smul_zero]
          · intro habs
            exact (habs (Finset.mem_univ _)).elim
        · rw [GeneralizedBottTower.mem_bottHomogeneousSubmodule_iff_coord_eq_zero.mp z.2 e₀ hdeg]
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          have hne' : e.1 ≠ e₀ := fun heq ↦ hdeg (heq ▸ e.2)
          rw [← B.bottMonomialBasis_apply R e.1, map_smul, Module.Basis.coord_apply,
            Module.Basis.repr_self, Finsupp.single_eq_of_ne hne'.symm, smul_zero]
      right_inv := fun c ↦ funext fun e₀ ↦ by
        change (B.bottMonomialBasis R).coord e₀.1 _ = c e₀
        rw [map_sum, Finset.sum_eq_single e₀]
        · rw [← B.bottMonomialBasis_apply R e₀.1, map_smul, Module.Basis.coord_apply,
            Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
        · intro e _ hne
          have hne' : e.1 ≠ e₀.1 := fun heq ↦ hne (Subtype.ext heq)
          rw [← B.bottMonomialBasis_apply R e.1, map_smul, Module.Basis.coord_apply,
            Module.Basis.repr_self, Finsupp.single_eq_of_ne hne'.symm, smul_zero]
        · intro habs
          exact (habs (Finset.mem_univ _)).elim }

/-- Coordinate representation in `bottHomogeneousBasis` agrees with `bottMonomialBasis`. -/
@[simp, grind =]
theorem bottHomogeneousBasis_repr {h : ℕ} (B : GeneralizedBottTower h) (R : Type*) [CommRing R]
    (d : ℕ) (z : B.bottHomogeneousSubmodule R d)
    (e : {e : B.BottMonomialIndex // ∑ i : Fin h, (e i).val = d}) :
    (bottHomogeneousBasis B R d).repr z e = (B.bottMonomialBasis R).repr z.1 e.1 := by
  rfl

/-- The $e$-th basis vector of `bottHomogeneousBasis` is the canonical monomial `bottMonomial`. -/
@[simp, grind =]
theorem bottHomogeneousBasis_apply {h : ℕ} (B : GeneralizedBottTower h) (R : Type*) [CommRing R]
    (d : ℕ) (e : {e : B.BottMonomialIndex // ∑ i : Fin h, (e i).val = d}) :
    (bottHomogeneousBasis B R d e : B.BottCohomologyRing R) = B.bottMonomial R e.1 := by
  classical
  have hmem : B.bottMonomial R e.1 ∈ B.bottHomogeneousSubmodule R d := by
    have hm := B.bottMonomial_mem_bottHomogeneousSubmodule R e.1
    rwa [e.2] at hm
  have heq : bottHomogeneousBasis B R d e = ⟨B.bottMonomial R e.1, hmem⟩ :=
    (bottHomogeneousBasis B R d).repr.injective (Finsupp.ext fun e' ↦ by
      rw [Module.Basis.repr_self, Finsupp.single_apply, bottHomogeneousBasis_repr]
      change (if e = e' then 1 else 0) = (B.bottMonomialBasis R).repr (B.bottMonomial R e.1) e'.1
      rw [← B.bottMonomialBasis_apply R e.1, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases h : e = e'
      · subst h; simp
      · have h' : e.1 ≠ e'.1 := fun heq ↦ h (Subtype.ext heq)
        simp [h, h'])
  exact congr_arg Subtype.val heq

/-- Over any field $k$, the dimension of $H^{2d}(B_h; k)$ equals the number of monomial
multi-indices of total degree $d$. -/
theorem finrank_bottHomogeneousSubmodule {h : ℕ} (B : GeneralizedBottTower h) (k : Type*)
    [Field k] (d : ℕ) :
    Module.finrank k (B.bottHomogeneousSubmodule k d) =
      Fintype.card {e : B.BottMonomialIndex // ∑ i : Fin h, (e i).val = d} :=
  Module.finrank_eq_card_basis (bottHomogeneousBasis B k d)

/-- The $j$-th Betti number $b_j(B_h)$ of a generalized Bott tower $B_h$: zero in odd degrees and
equal to the count of degree-$d$ monomial basis elements in even degree $j = 2d$. -/
def bottBetti {h : ℕ} (B : GeneralizedBottTower h) (j : ℕ) : ℕ :=
  if Even j then
    Fintype.card {e : B.BottMonomialIndex // ∑ i : Fin h, (e i).val = j / 2}
  else 0

/-- Definitional unfolding of `bottBetti`. -/
theorem bottBetti_def {h : ℕ} (B : GeneralizedBottTower h) (j : ℕ) :
    bottBetti B j =
      if Even j then
        Fintype.card {e : B.BottMonomialIndex // ∑ i : Fin h, (e i).val = j / 2}
      else 0 := by
  rfl

/-- All odd Betti numbers of a generalized Bott tower vanish. -/
theorem bottBetti_odd {h : ℕ} (B : GeneralizedBottTower h) {j : ℕ} (hj : Odd j) :
    bottBetti B j = 0 := by
  rw [bottBetti_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.not_even_iff_odd.mpr hj)]

/-- Even Betti numbers count monomial multi-indices of half-degree $d$. -/
@[simp, grind =]
theorem bottBetti_two_mul {h : ℕ} (B : GeneralizedBottTower h) (d : ℕ) :
    bottBetti B (2 * d) =
      Fintype.card {e : B.BottMonomialIndex // ∑ i : Fin h, (e i).val = d} := by
  rw [bottBetti_def, ite_eq_left_iff.mpr fun h' ↦ absurd (even_two_mul d) h',
    Nat.mul_div_right d (by decide : 0 < 2)]

/-- Over any field $k$, the even Betti number $b_{2d}(B_h)$ equals
$\dim_k H^{2d}(B_h; k)$. -/
theorem bottBetti_two_mul_eq_finrank {h : ℕ} (B : GeneralizedBottTower h) (k : Type*) [Field k]
    (d : ℕ) :
    bottBetti B (2 * d) = Module.finrank k (B.bottHomogeneousSubmodule k d) := by
  rw [bottBetti_two_mul, finrank_bottHomogeneousSubmodule]

/-- For a classical Bott tower ($n_i = 1$ for all $i$), the even Betti number $b_{2d}(B_h)$
equals the binomial coefficient $\binom{h}{d}$. -/
theorem bottBetti_isBottTower_choose {h : ℕ} {B : GeneralizedBottTower h} (hB : B.IsBottTower)
    (d : ℕ) :
    bottBetti B (2 * d) = Nat.choose h d := by
  rw [bottBetti_two_mul]
  let equiv : {e : B.BottMonomialIndex // ∑ i : Fin h, (e i).val = d} ≃
      {s : Finset (Fin h) // s ∈ (Finset.univ : Finset (Fin h)).powersetCard d} :=
    { toFun := fun ⟨e, he⟩ ↦
        ⟨Finset.univ.filter fun i : Fin h ↦ (e i).val = 1, by
          refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_filter, ← he]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hdim := hB i
          have hlt := (e i).isLt
          have h01 : (e i).val = 0 ∨ (e i).val = 1 := by omega
          rcases h01 with h0 | h1
          · simp [h0]
          · simp [h1]⟩
      invFun := fun ⟨s, hs⟩ ↦
        ⟨fun i ↦ if i ∈ s then ⟨1, by rw [hB i]; decide⟩ else ⟨0, Nat.succ_pos _⟩, by
          have hcard : s.card = d := (Finset.mem_powersetCard.mp hs).2
          rw [← hcard, Finset.card_eq_sum_ones,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin h ↦ i ∈ s)]
          have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ i ∉ s),
              ((if i ∈ s then (⟨1, by rw [hB i]; decide⟩ : Fin (B.fiberDim i + 1))
                else ⟨0, Nat.succ_pos _⟩).val) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
          rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]⟩
      left_inv := fun ⟨e, _⟩ ↦ Subtype.ext <| funext fun i ↦ Fin.ext <| by
        have hdim := hB i
        have hlt := (e i).isLt
        have h01 : (e i).val = 0 ∨ (e i).val = 1 := by omega
        rcases h01 with h0 | h1
        · simp [h0]
        · simp [h1]
      right_inv := fun ⟨s, _⟩ ↦ Subtype.ext <| by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ s <;> simp [hi] }
  rw [Fintype.card_congr equiv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- The Poincaré polynomial $P_B(t) = \sum_j b_j(B) t^j \in \mathbb{N}[t]$ of a generalized Bott
tower $B$, expressed directly as the generating polynomial of its canonical monomial basis. -/
noncomputable def bottPoincarePoly {h : ℕ} (B : GeneralizedBottTower h) : Polynomial ℕ :=
  ∑ e : B.BottMonomialIndex, Polynomial.X ^ (2 * ∑ i : Fin h, (e i).val)

/-- Definitional unfolding of `bottPoincarePoly`. -/
theorem bottPoincarePoly_def {h : ℕ} (B : GeneralizedBottTower h) :
    bottPoincarePoly B =
      ∑ e : B.BottMonomialIndex, Polynomial.X ^ (2 * ∑ i : Fin h, (e i).val) := by
  rfl

/-- The $j$-th coefficient of `bottPoincarePoly B` is the $j$-th Betti number `bottBetti B j`. -/
theorem bottPoincarePoly_coeff_eq_bottBetti {h : ℕ} (B : GeneralizedBottTower h) (j : ℕ) :
    (bottPoincarePoly B).coeff j = bottBetti B j := by
  rw [bottPoincarePoly_def]
  change Polynomial.lcoeff ℕ j (∑ e : B.BottMonomialIndex,
      (Polynomial.X : Polynomial ℕ) ^ (2 * ∑ i : Fin h, (e i).val)) = bottBetti B j
  rw [map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  by_cases hj : Even j
  · obtain ⟨d, rfl⟩ := hj
    rw [← two_mul, bottBetti_two_mul, Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hiff : 2 * d = 2 * ∑ i : Fin h, (e i).val ↔ ∑ i : Fin h, (e i).val = d := by omega
    by_cases h : ∑ i : Fin h, (e i).val = d
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  · rw [bottBetti_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' hj]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hne : j ≠ 2 * ∑ i : Fin h, (e i).val := fun heq ↦ hj (heq ▸ even_two_mul _)
    simp [hne]

/-- All odd-degree coefficients of `bottPoincarePoly B` vanish. -/
theorem bottPoincarePoly_coeff_odd {h : ℕ} (B : GeneralizedBottTower h) {j : ℕ} (hj : Odd j) :
    (bottPoincarePoly B).coeff j = 0 := by
  rw [bottPoincarePoly_coeff_eq_bottBetti, bottBetti_odd B hj]

/-- Even-degree coefficients of `bottPoincarePoly B` agree with the field dimensions of the
homogeneous cohomology submodules. -/
theorem bottPoincarePoly_coeff_two_mul_eq_finrank {h : ℕ} (B : GeneralizedBottTower h)
    (k : Type*) [Field k] (d : ℕ) :
    (bottPoincarePoly B).coeff (2 * d) = Module.finrank k (B.bottHomogeneousSubmodule k d) := by
  rw [bottPoincarePoly_coeff_eq_bottBetti, bottBetti_two_mul_eq_finrank B k d]

/-- Product factorization of the Poincaré polynomial of a generalized Bott tower:
$P_B(t) = \prod_{i=0}^{h-1} \sum_{j=0}^{n_i} t^{2j}$. -/
theorem bottPoincarePoly_eq_prod {h : ℕ} (B : GeneralizedBottTower h) :
    bottPoincarePoly B =
      ∏ i : Fin h, ∑ j : Fin (B.fiberDim i + 1), (Polynomial.X : Polynomial ℕ) ^ (2 * j.val) := by
  rw [bottPoincarePoly_def, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

/-- Single-stage multiplicative recurrence for the Poincaré polynomial across truncations. -/
theorem bottPoincarePoly_truncate_succ {h : ℕ} (B : GeneralizedBottTower h) {m : ℕ}
    (hm : m + 1 ≤ h) :
    bottPoincarePoly (B.truncate (m + 1) hm) =
      bottPoincarePoly (B.truncate m (Nat.le_of_succ_le hm)) *
        ∑ j : Fin (B.fiberDim ⟨m, hm⟩ + 1), (Polynomial.X : Polynomial ℕ) ^ (2 * j.val) := by
  rw [bottPoincarePoly_eq_prod, bottPoincarePoly_eq_prod, Fin.prod_univ_castSucc]
  rfl

/-- For any classical $h$-stage Bott tower ($n_i = 1$ for all $i$), the Poincaré polynomial equals
$(1 + t^2)^h$. -/
@[simp]
theorem bottTower_poincarePoly_prodOneAddT2_simp {h : ℕ} {B : GeneralizedBottTower h}
    (hB : B.IsBottTower) :
    bottPoincarePoly B = (1 + Polynomial.X ^ 2) ^ h := by
  rw [bottPoincarePoly_eq_prod]
  have hfactor : ∀ i : Fin h,
      (∑ j : Fin (B.fiberDim i + 1), (Polynomial.X : Polynomial ℕ) ^ (2 * j.val)) =
        1 + Polynomial.X ^ 2 := fun i ↦ by
    have hi : B.fiberDim i = 1 := hB i
    rw [hi, Fin.sum_univ_two]
    simp
  simp [hfactor]

/-- Every $m$-stage truncation of a classical Bott tower has Poincaré polynomial $(1 + t^2)^m$. -/
theorem bottTower_truncate_poincarePoly_prodOneAddT2 {h : ℕ} {B : GeneralizedBottTower h}
    (hB : B.IsBottTower) (m : ℕ) (hm : m ≤ h) :
    bottPoincarePoly (B.truncate m hm) = (1 + Polynomial.X ^ 2) ^ m :=
  bottTower_poincarePoly_prodOneAddT2_simp (B.isBottTower_truncate hB m hm)

/-- Evaluating `bottPoincarePoly B` at $t = 1$ gives the total Betti rank
$\prod_{i=0}^{h-1} (n_i + 1)$. -/
theorem bottPoincarePoly_eval_one {h : ℕ} (B : GeneralizedBottTower h) :
    (bottPoincarePoly B).eval 1 = ∏ i : Fin h, (B.fiberDim i + 1) := by
  rw [bottPoincarePoly_eq_prod, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Because all odd Betti numbers vanish, the Euler characteristic $P_B(-1)$ equals the total
Betti rank $\prod_{i=0}^{h-1} (n_i + 1)$. -/
theorem bottPoincarePoly_eulerChar {h : ℕ} (B : GeneralizedBottTower h) :
    ((bottPoincarePoly B).map (Nat.castRingHom ℤ)).eval (-1) =
      ∏ i : Fin h, ((B.fiberDim i : ℤ) + 1) := by
  rw [bottPoincarePoly_eq_prod, Polynomial.map_prod, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  simp

end HomogeneousBasesAndPoincare

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on the twisted $2$-stage Bott tower (Hirzebruch surface $F_1$),
simultaneously verifying `IsBottTower`, geometric section–retraction splitting, graded cohomology
injectivity, augmentation compatibility, Betti numbers, and Poincaré polynomial $(1 + t^2)^2$. -/
theorem bottFibrationBridge_twoStage_witness :
    ∃ B : GeneralizedBottTower 2,
      B.IsBottTower ∧
      ¬ B.IsTrivialTower ∧
      (GeneralizedBottManifold.truncateProj B 1 (by decide) ∘
          truncateZeroSection B 1 (by decide) = id) ∧
      Function.Injective (B.truncateCohomologyAlgHom ℤ (by decide : 1 ≤ 2)) ∧
      ((truncateCohomologyRetract B ℤ (by decide : 1 ≤ 2)).comp
          (B.truncateCohomologyAlgHom ℤ (by decide : 1 ≤ 2)) =
        AlgHom.id ℤ ((B.truncate 1 (by decide : 1 ≤ 2)).BottCohomologyRing ℤ)) ∧
      ((B.bottAugmentation ℤ).comp (B.truncateCohomologyAlgHom ℤ (by decide : 1 ≤ 2)) =
        (B.truncate 1 (by decide : 1 ≤ 2)).bottAugmentation ℤ) ∧
      bottPoincarePoly B = (1 + Polynomial.X ^ 2) ^ 2 ∧
      bottBetti B 0 = 1 ∧ bottBetti B 2 = 2 ∧ bottBetti B 4 = 1 ∧ bottBetti B 1 = 0 := by
  let B := GeneralizedBottTower.twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ 1)
  have hB : B.IsBottTower := fun i ↦ by fin_cases i <;> rfl
  have hnotTriv : ¬ B.IsTrivialTower := fun h ↦ by
    have h10 := h 1 ⟨0, Nat.one_pos⟩ 0
    simp [B] at h10
  refine ⟨B, hB, hnotTriv,
    truncateProj_comp_truncateZeroSection B 1 (by decide),
    B.truncateCohomologyAlgHom_injective ℤ (by decide : 1 ≤ 2),
    truncateCohomologyRetract_comp_truncateCohomologyAlgHom B ℤ (by decide : 1 ≤ 2),
    bottAugmentation_comp_truncateCohomology_simp B ℤ (by decide : 1 ≤ 2),
    bottTower_poincarePoly_prodOneAddT2_simp hB, ?_, ?_, ?_, ?_⟩
  · simpa using bottBetti_isBottTower_choose hB 0
  · simpa using bottBetti_isBottTower_choose hB 1
  · simpa using bottBetti_isBottTower_choose hB 2
  · exact bottBetti_odd B (by decide)

/-- Sharpness witness showing that the classical Bott-tower hypothesis `IsBottTower` is essential
for `bottTower_poincarePoly_prodOneAddT2_simp`: the $3$-dimensional generalized Bott tower with
fiber dimensions `![1, 2]` fails `IsBottTower` and has Poincaré polynomial
$(1 + t^2)(1 + t^2 + t^4) \neq (1 + t^2)^2$. -/
theorem bottPoincarePoly_nonBott_threeStage_witness :
    ∃ B : GeneralizedBottTower 2,
      B.fiberDim = ![1, 2] ∧
      ¬ B.IsBottTower ∧
      bottPoincarePoly B =
        (1 + Polynomial.X ^ 2) * (1 + Polynomial.X ^ 2 + Polynomial.X ^ 4) ∧
      bottPoincarePoly B ≠ (1 + Polynomial.X ^ 2) ^ 2 := by
  let B := GeneralizedBottTower.twoStageBottTower 1 2 Nat.one_pos (by decide) (fun _ ↦ 0)
  have hdim : B.fiberDim = ![1, 2] := funext fun i ↦ by fin_cases i <;> rfl
  have hnotBott : ¬ B.IsBottTower := fun h ↦ by
    have h1 := h 1
    simp [B] at h1
  have hpoly : bottPoincarePoly B =
      (1 + Polynomial.X ^ 2) * (1 + Polynomial.X ^ 2 + Polynomial.X ^ 4) := by
    rw [bottPoincarePoly_eq_prod, Fin.prod_univ_two]
    have h0 : (∑ j : Fin (B.fiberDim 0 + 1), (Polynomial.X : Polynomial ℕ) ^ (2 * j.val)) =
        1 + Polynomial.X ^ 2 := by
      change (∑ j : Fin 2, (Polynomial.X : Polynomial ℕ) ^ (2 * j.val)) = _
      rw [Fin.sum_univ_two]
      simp
    have h1 : (∑ j : Fin (B.fiberDim 1 + 1), (Polynomial.X : Polynomial ℕ) ^ (2 * j.val)) =
        1 + Polynomial.X ^ 2 + Polynomial.X ^ 4 := by
      change (∑ j : Fin 3, (Polynomial.X : Polynomial ℕ) ^ (2 * j.val)) = _
      rw [Fin.sum_univ_three]
      simp [add_assoc]
    rw [h0, h1]
  have hne : bottPoincarePoly B ≠ (1 + Polynomial.X ^ 2) ^ 2 := by
    intro heq
    have heval := congr_arg (Polynomial.eval 1) heq
    rw [bottPoincarePoly_eval_one, Fin.prod_univ_two] at heval
    simp [B] at heval
  exact ⟨B, hdim, hnotBott, hpoly, hne⟩

end Witnesses

end AlgebraicTopology.BottTowerFibrationInterop
