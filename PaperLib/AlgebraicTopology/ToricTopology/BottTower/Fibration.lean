module

public import PaperLib.AlgebraicTopology.ToricTopology.BottTower.Manifold
public import TauCeti.Geometry.Manifold.FiberBundle.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars

import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Analysis.Calculus.ContDiffZPow
import TauCeti.Geometry.Manifold.ContMDiff.Pi
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# Stage Truncation Fibrations and Upper-Decoupled Smooth Fiber Bundles

This module constructs the canonical holomorphic stage-truncation projection
`truncateProj B r hr : GeneralizedBottManifold B → GeneralizedBottManifold (B.truncate r hr)`
for any $r \le h$, proves that whenever `B.IsUpperDecoupled r` it is a holomorphic (and real
$C^\infty$) fiber bundle with model fiber $\prod_{j=0}^{h-r-1} \mathbb{C}P^{n_{r+j}}$
(`UpperFiber B r hr`) via `TauCeti.ComplexProjectiveSpace` and `TauCeti.ContMDiffFiberBundle`,
and provides general fiber-transport lemmas along a model-fiber homeomorphism or diffeomorphism.

## Main declarations

- `PaperLib.AlgebraicTopology.GeneralizedBottManifold.truncateProj`, `contMDiff_truncateProj`,
  `contMDiff_truncateProj_real`: canonical stage-truncation projection and its smoothness.
- `PaperLib.AlgebraicTopology.GeneralizedBottManifold.UpperFiber`, `UpperFiberModel`,
  `UpperFiberBundle`, `upperFiberTotalSpaceHomeomorph`, `upperFiberTrivialization`,
  `upperFiberBundleInstance`, `upperFiberContMDiffFiberBundle`,
  `upperFiberContMDiffFiberBundle_real`: upper-decoupled holomorphic and real $C^\infty$ fiber
  bundle structure.
- `PaperLib.AlgebraicTopology.contMDiffFiberBundle_restrictScalars`, `trivializationTransport`,
  `fiberBundleTransport`, `contMDiffFiberBundleTransport`: scalar restriction and fiber transport.
-/

public section

open Bundle Metric Set Topology
open scoped ContDiff Manifold

namespace PaperLib.AlgebraicTopology

/-! ### Helper lemmas for products of effective exponents and rescaling -/

private lemma prod_effExponent_castLE {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ) (hr : r ≤ h)
    (f : Fin h → ℂ) (i : Fin r) (j : Fin ((B.truncate r hr).fiberDim i + 1)) :
    ∏ k : Fin h, f k ^ B.effExponent (Fin.castLE hr i) j k =
      ∏ l : Fin r, f (Fin.castLE hr l) ^ (B.truncate r hr).effExponent i j l := by
  rw [← Finset.prod_subset (Finset.subset_univ ((Finset.univ : Finset (Fin r)).map
    (Fin.castLEEmb hr)))]
  · rw [Finset.prod_map]; refine Finset.prod_congr rfl fun l _ ↦ ?_
    cases j using Fin.cases with
    | zero =>
      change f (Fin.castLE hr l) ^ B.effExponent (Fin.castLE hr i) 0 (Fin.castLE hr l) =
        f (Fin.castLE hr l) ^ (B.truncate r hr).effExponent i 0 l; simp
    | succ s =>
      let s' : Fin (B.fiberDim (Fin.castLE hr i)) := s
      change f (Fin.castLE hr l) ^ B.effExponent (Fin.castLE hr i) s'.succ (Fin.castLE hr l) =
        f (Fin.castLE hr l) ^ (B.truncate r hr).effExponent i s.succ l
      rw [GeneralizedBottTower.effExponent_succ, GeneralizedBottTower.effExponent_succ]; rfl
  · intro k _ hk
    have hge : Fin.castLE hr i ≤ k := by
      by_contra hlt; push Not at hlt
      exact hk (Finset.mem_map.mpr ⟨⟨k.val, lt_trans hlt i.isLt⟩, Finset.mem_univ _, rfl⟩)
    rw [B.effExponent_eq_zero_of_ge (Fin.castLE hr i) j k hge, zpow_zero]

private lemma effExponent_eq_zero_of_isUpperDecoupled {h : ℕ} {B : GeneralizedBottTower h}
    {r : ℕ} (hdec : B.IsUpperDecoupled r) {i k : Fin h} (hi : r ≤ i.val) (hk : r ≤ k.val)
    (t : Fin (B.fiberDim i + 1)) : B.effExponent i t k = 0 := by
  cases t using Fin.cases with
  | zero => simp
  | succ s => rw [GeneralizedBottTower.effExponent_succ]; exact hdec i s k hi hk

private lemma prod_effExponent_of_isUpperDecoupled {h : ℕ} {B : GeneralizedBottTower h}
    {r : ℕ} (hr : r ≤ h) (hdec : B.IsUpperDecoupled r) (f : Fin h → ℂ) {i : Fin h}
    (hi : r ≤ i.val) (t : Fin (B.fiberDim i + 1)) :
    ∏ k : Fin h, f k ^ B.effExponent i t k =
      ∏ l : Fin r, f (Fin.castLE hr l) ^ B.effExponent i t (Fin.castLE hr l) := by
  rw [← Finset.prod_subset (Finset.subset_univ ((Finset.univ : Finset (Fin r)).map
    (Fin.castLEEmb hr)))]
  · rw [Finset.prod_map]; rfl
  · intro k _ hk
    have hkge : r ≤ k.val := by
      by_contra hlt; push Not at hlt
      exact hk (Finset.mem_map.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, rfl⟩)
    rw [effExponent_eq_zero_of_isUpperDecoupled hdec hi hkge t, zpow_zero]

private lemma prod_effExponent_lt {h : ℕ} (B : GeneralizedBottTower h) (f : Fin h → ℂ) (m : ℕ)
    (hm : m < h) (t : Fin (B.fiberDim ⟨m, hm⟩ + 1)) :
    ∏ k : Fin h, f k ^ B.effExponent ⟨m, hm⟩ t k =
      ∏ l : Fin m, f ⟨l.val, lt_trans l.isLt hm⟩ ^
        B.effExponent ⟨m, hm⟩ t ⟨l.val, lt_trans l.isLt hm⟩ := by
  rw [← Finset.prod_subset (Finset.subset_univ ((Finset.univ : Finset (Fin m)).map
    (Fin.castLEEmb (le_of_lt hm))))]
  · rw [Finset.prod_map]; rfl
  · intro k _ hk
    have hge : (⟨m, hm⟩ : Fin h) ≤ k := by
      by_contra hlt; push Not at hlt
      exact hk (Finset.mem_map.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, rfl⟩)
    rw [B.effExponent_eq_zero_of_ge ⟨m, hm⟩ t k hge, zpow_zero]

private lemma normScale_torusActionRaw_pos {h : ℕ} (B : GeneralizedBottTower h)
    {d : Fin h → ℝ} (hd : ∀ i, 0 < d i) (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) :
    ∀ i : Fin h, GeneralizedBottManifold.normScale B
        (GeneralizedBottManifold.torusActionRaw B (fun l ↦ (d l : ℂ)) w) i =
      (d i)⁻¹ * GeneralizedBottManifold.normScale B w i := by
  have haux : ∀ (m : ℕ) (hm : m < h), GeneralizedBottManifold.normScale B
      (GeneralizedBottManifold.torusActionRaw B (fun l ↦ (d l : ℂ)) w) ⟨m, hm⟩ =
      (d ⟨m, hm⟩)⁻¹ * GeneralizedBottManifold.normScale B w ⟨m, hm⟩ := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; let i : Fin h := ⟨m, hm⟩
      let w' := GeneralizedBottManifold.torusActionRaw B (fun l ↦ (d l : ℂ)) w
      rw [GeneralizedBottManifold.normScale_unfold B w' i,
        GeneralizedBottManifold.normScale_unfold B w i]
      have hvec : (WithLp.toLp 2 fun j : Fin (B.fiberDim i + 1) ↦
            (∏ l : Fin h, (GeneralizedBottManifold.normScale B w' l : ℂ) ^ B.effExponent i j l) *
              w' i j) =
          (d i : ℂ) • WithLp.toLp 2 fun j : Fin (B.fiberDim i + 1) ↦
            (∏ l : Fin h, (GeneralizedBottManifold.normScale B w l : ℂ) ^ B.effExponent i j l) *
              w i j := by
        ext j; simp only [PiLp.smul_apply, smul_eq_mul, w',
          GeneralizedBottManifold.torusActionRaw_def]
        rw [prod_effExponent_lt B (fun l ↦ (GeneralizedBottManifold.normScale B w' l : ℂ)) m hm j,
          prod_effExponent_lt B (fun l ↦ (d l : ℂ)) m hm j,
          prod_effExponent_lt B (fun l ↦ (GeneralizedBottManifold.normScale B w l : ℂ)) m hm j]
        have hprod : ∀ l : Fin m,
            (GeneralizedBottManifold.normScale B w' ⟨l.val, lt_trans l.isLt hm⟩ : ℂ) *
              (d ⟨l.val, lt_trans l.isLt hm⟩ : ℂ) =
            (GeneralizedBottManifold.normScale B w ⟨l.val, lt_trans l.isLt hm⟩ : ℂ) := fun l ↦ by
          rw [ih l.val l.isLt (lt_trans l.isLt hm), Complex.ofReal_mul, Complex.ofReal_inv,
            mul_comm ((d _ : ℂ)⁻¹), mul_assoc,
            inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hd _))), mul_one]
        have hpm : (∏ l : Fin m, (GeneralizedBottManifold.normScale B w'
              ⟨l.val, lt_trans l.isLt hm⟩ : ℂ) ^ B.effExponent i j ⟨l.val, lt_trans l.isLt hm⟩) *
            (∏ l : Fin m, (d ⟨l.val, lt_trans l.isLt hm⟩ : ℂ) ^
              B.effExponent i j ⟨l.val, lt_trans l.isLt hm⟩) =
            ∏ l : Fin m, (GeneralizedBottManifold.normScale B w ⟨l.val, lt_trans l.isLt hm⟩ : ℂ) ^
              B.effExponent i j ⟨l.val, lt_trans l.isLt hm⟩ := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun l _ ↦ by rw [← mul_zpow, hprod l]
        rw [← mul_assoc, mul_left_comm _ (d i : ℂ), mul_assoc (d i : ℂ), hpm]
      rw [hvec, norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hd i)), mul_inv]
  exact fun i ↦ haux i.val i.isLt

private lemma normScale_torusActionRaw_circle {h : ℕ} (B : GeneralizedBottTower h)
    (c : BottGaugeTorus h) (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) :
    ∀ i : Fin h, GeneralizedBottManifold.normScale B
        (GeneralizedBottManifold.torusActionRaw B (fun l ↦ (c l : ℂ)) w) i =
      GeneralizedBottManifold.normScale B w i := by
  have haux : ∀ (m : ℕ) (hm : m < h), GeneralizedBottManifold.normScale B
      (GeneralizedBottManifold.torusActionRaw B (fun l ↦ (c l : ℂ)) w) ⟨m, hm⟩ =
      GeneralizedBottManifold.normScale B w ⟨m, hm⟩ := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; let i : Fin h := ⟨m, hm⟩
      let w' := GeneralizedBottManifold.torusActionRaw B (fun l ↦ (c l : ℂ)) w
      rw [GeneralizedBottManifold.normScale_unfold B w' i,
        GeneralizedBottManifold.normScale_unfold B w i]
      congr 1; rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpeq : (∏ l : Fin h, (GeneralizedBottManifold.normScale B w' l : ℂ) ^
            B.effExponent i j l) =
          ∏ l : Fin h, (GeneralizedBottManifold.normScale B w l : ℂ) ^ B.effExponent i j l := by
        rw [prod_effExponent_lt B _ m hm j, prod_effExponent_lt B _ m hm j]
        exact Finset.prod_congr rfl fun l _ ↦ by rw [ih l.val l.isLt (lt_trans l.isLt hm)]
      have hcoord : (∏ l : Fin h, (GeneralizedBottManifold.normScale B w' l : ℂ) ^
            B.effExponent i j l) * w' i j =
          ((c i : ℂ) * ∏ l : Fin h, (c l : ℂ) ^ B.effExponent i j l) *
            ((∏ l : Fin h, (GeneralizedBottManifold.normScale B w l : ℂ) ^ B.effExponent i j l) *
              w i j) := by
        simp only [w', GeneralizedBottManifold.torusActionRaw_def, hpeq]; ring
      change ‖(∏ l : Fin h, (GeneralizedBottManifold.normScale B w' l : ℂ) ^ B.effExponent i j l) *
          w' i j‖ ^ 2 = _
      rw [hcoord, norm_mul, norm_mul, Circle.norm_coe, norm_prod,
        Finset.prod_eq_one fun l _ ↦ by rw [norm_zpow, Circle.norm_coe, one_zpow], mul_one, one_mul]
  exact fun i ↦ haux i.val i.isLt

private lemma mk_normalizeRaw_torusActionRaw {h : ℕ} (B : GeneralizedBottTower h)
    {g : Fin h → ℂ} (hg : ∀ i, g i ≠ 0)
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) (hw : ∀ i, ∃ j, w i j ≠ 0)
    (hw' : ∀ i, ∃ j, GeneralizedBottManifold.torusActionRaw B g w i j ≠ 0) :
    GeneralizedBottManifold.mk
      (GeneralizedBottManifold.normalizeRaw B (GeneralizedBottManifold.torusActionRaw B g w) hw') =
    GeneralizedBottManifold.mk (GeneralizedBottManifold.normalizeRaw B w hw) := by
  let d : Fin h → ℝ := fun l ↦ ‖g l‖
  have hd : ∀ l, 0 < d l := fun l ↦ norm_pos_iff.mpr (hg l)
  let c : BottGaugeTorus h := fun l ↦
    ⟨g l / (d l : ℂ), by
      change g l / (d l : ℂ) ∈ sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (hd l)), div_self (ne_of_gt (hd l))]⟩
  have hgc : g = fun l ↦ (c l : ℂ) * (d l : ℂ) := funext fun l ↦
    (div_mul_cancel₀ (g l) (Complex.ofReal_ne_zero.mpr (ne_of_gt (hd l)))).symm
  have hns : ∀ l,
      GeneralizedBottManifold.normScale B (GeneralizedBottManifold.torusActionRaw B g w) l =
      (d l)⁻¹ * GeneralizedBottManifold.normScale B w l := fun l ↦ by
    rw [hgc, ← GeneralizedBottManifold.torusActionRaw_mul, normScale_torusActionRaw_circle B c,
      normScale_torusActionRaw_pos B hd w l]
  refine (GeneralizedBottManifold.mk_eq_mk_iff _ _).mpr ⟨c, ?_⟩
  ext i j
  rw [gaugeSmul_apply, GeneralizedBottManifold.normalizeRaw_apply,
    GeneralizedBottManifold.normalizeRaw_apply, GeneralizedBottTower.coe_gaugeFactor,
    ← GeneralizedBottManifold.torusActionRaw_def B (fun l ↦ (c l : ℂ)),
    GeneralizedBottManifold.torusActionRaw_mul, GeneralizedBottManifold.torusActionRaw_mul]
  congr 1; funext l; rw [hns l, hgc, Complex.ofReal_mul, Complex.ofReal_inv]
  have hdl : (d l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hd l))
  field_simp [hdl]

private lemma normScale_sphere_eq_one {h : ℕ} (B : GeneralizedBottTower h) (v : BottSphereSpace B) :
    ∀ i : Fin h, GeneralizedBottManifold.normScale B (fun m t ↦ (v m).1 t) i = 1 := by
  have haux : ∀ (m : ℕ) (hm : m < h),
      GeneralizedBottManifold.normScale B (fun r t ↦ (v r).1 t) ⟨m, hm⟩ = 1 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; rw [GeneralizedBottManifold.normScale_unfold]
      have hvec : (WithLp.toLp 2 fun j : Fin (B.fiberDim ⟨m, hm⟩ + 1) ↦
            (∏ l : Fin h, (GeneralizedBottManifold.normScale B (fun r t ↦ (v r).1 t) l : ℂ) ^
              B.effExponent ⟨m, hm⟩ j l) * (v ⟨m, hm⟩).1 j) = (v ⟨m, hm⟩).1 := by
        ext j; change (∏ l : Fin h, _) * _ = _
        rw [prod_effExponent_lt B _ m hm j, Finset.prod_eq_one fun l _ ↦ by
          rw [ih l.val l.isLt (lt_trans l.isLt hm), Complex.ofReal_one, one_zpow], one_mul]
      rw [hvec, mem_sphere_zero_iff_norm.mp (v ⟨m, hm⟩).2, inv_one]
  exact fun i ↦ haux i.val i.isLt

namespace GeneralizedBottManifold

noncomputable section

/-! ### Stage-truncation projection `truncateProj` -/

section TruncateProj

variable {h : ℕ} (B : GeneralizedBottTower h)

private def truncateSphere (r : ℕ) (hr : r ≤ h) (v : BottSphereSpace B) :
    BottSphereSpace (B.truncate r hr) := fun i ↦ v (Fin.castLE hr i)

private lemma truncateSphere_smul (r : ℕ) (hr : r ≤ h) (c : BottGaugeTorus h)
    (v : BottSphereSpace B) :
    truncateSphere B r hr (c • v) = (fun l ↦ c (Fin.castLE hr l)) • truncateSphere B r hr v := by
  ext i j; let j' : Fin (B.fiberDim (Fin.castLE hr i) + 1) := j
  change ((c • v) (Fin.castLE hr i)).1 j' =
    (((fun l ↦ c (Fin.castLE hr l)) • truncateSphere B r hr v) i).1 j
  rw [gaugeSmul_apply, gaugeSmul_apply, GeneralizedBottTower.coe_gaugeFactor,
    GeneralizedBottTower.coe_gaugeFactor,
    prod_effExponent_castLE B r hr (fun k ↦ (c k : ℂ)) i j]; rfl

/-- Canonical stage-truncation projection $M_h \to M_r$ onto the $r$-stage truncation
`GeneralizedBottManifold (B.truncate r hr)`. -/
def truncateProj (r : ℕ) (hr : r ≤ h) :
    GeneralizedBottManifold B → GeneralizedBottManifold (B.truncate r hr) :=
  GeneralizedBottManifold.lift (fun v ↦ mk (truncateSphere B r hr v)) fun c v ↦ by
    rw [truncateSphere_smul, mk_smul]

@[simp, grind =]
theorem truncateProj_mk (r : ℕ) (hr : r ≤ h) (v : BottSphereSpace B) :
    truncateProj B r hr (mk v) =
      mk (show BottSphereSpace (B.truncate r hr) from fun i ↦ v (Fin.castLE hr i)) :=
  GeneralizedBottManifold.lift_mk _ _ v

@[fun_prop]
theorem continuous_truncateProj (r : ℕ) (hr : r ≤ h) : Continuous (truncateProj B r hr) :=
  continuous_iff_continuousAt.mpr fun p ↦ by
    induction p using GeneralizedBottManifold.inductionOn with
    | h v =>
      exact continuousAt_lift _
        (continuous_mk.comp (continuous_pi fun i ↦ continuous_apply (Fin.castLE hr i))).continuousAt

theorem truncateProj_surjective (r : ℕ) (hr : r ≤ h) :
    Function.Surjective (truncateProj B r hr) := fun q ↦ by
  induction q using GeneralizedBottManifold.inductionOn with
  | h u =>
    let v : BottSphereSpace B := fun i ↦
      if hi : i.val < r then u ⟨i.val, hi⟩ else ⟨EuclideanSpace.single 0 1, by simp⟩
    exact ⟨mk v, by rw [truncateProj_mk]; congr 1; funext i; simp [v, i.isLt]; rfl⟩

@[simp]
theorem truncateProj_self : truncateProj B h le_rfl = id := by
  funext p; induction p using GeneralizedBottManifold.inductionOn with
  | h v => simp [truncateProj_mk]

theorem truncateProj_comp_truncateProj {r₁ r₂ : ℕ} (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ h) :
    truncateProj (B.truncate r₂ h₂) r₁ h₁₂ ∘ truncateProj B r₂ h₂ =
      truncateProj B r₁ (h₁₂.trans h₂) := by
  funext p; induction p using GeneralizedBottManifold.inductionOn with
  | h v => rw [Function.comp_apply, truncateProj_mk, truncateProj_mk, truncateProj_mk]; rfl

/-- Normalizing gauge coefficients of the first `r` stages agree with those of the `r`-stage
truncation `B.truncate r hr`. -/
lemma gaugeCoeff_truncate (r : ℕ) (hr : r ≤ h)
    (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) :
    ∀ i : Fin r, gaugeCoeff (B.truncate r hr) (fun l ↦ k (Fin.castLE hr l))
        (fun l ↦ w (Fin.castLE hr l)) i = gaugeCoeff B k w (Fin.castLE hr i) := by
  let k' : ∀ l : Fin r, Fin ((B.truncate r hr).fiberDim l + 1) := fun l ↦ k (Fin.castLE hr l)
  let w' : ∀ l : Fin r, Fin ((B.truncate r hr).fiberDim l + 1) → ℂ := fun l ↦ w (Fin.castLE hr l)
  have haux : ∀ (m : ℕ) (hm : m < r), gaugeCoeff (B.truncate r hr) k' w' ⟨m, hm⟩ =
      gaugeCoeff B k w ⟨m, lt_of_lt_of_le hm hr⟩ := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rw [gaugeCoeff_unfold (B.truncate r hr) k' w' ⟨m, hm⟩,
        gaugeCoeff_unfold B k w ⟨m, lt_of_lt_of_le hm hr⟩,
        prod_effExponent_lt (B.truncate r hr) _ m hm (k' ⟨m, hm⟩),
        prod_effExponent_lt B _ m (lt_of_lt_of_le hm hr) (k ⟨m, lt_of_lt_of_le hm hr⟩)]
      congr 2; refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [ih l.val l.isLt (lt_trans l.isLt hm)]
      cases hidx : k' ⟨m, hm⟩ using Fin.cases with
      | zero =>
        have hidx' : k ⟨m, lt_of_lt_of_le hm hr⟩ = 0 := hidx
        rw [hidx', GeneralizedBottTower.effExponent_zero, GeneralizedBottTower.effExponent_zero]
      | succ s =>
        let s' : Fin (B.fiberDim ⟨m, lt_of_lt_of_le hm hr⟩) := s
        have hidx' : k ⟨m, lt_of_lt_of_le hm hr⟩ = s'.succ := hidx
        rw [hidx', GeneralizedBottTower.effExponent_succ, GeneralizedBottTower.effExponent_succ]
        rfl
  exact fun i ↦ haux i.val i.isLt

/-- Raw affine coordinates of the first `r` stages agree with those of the `r`-stage truncation
`B.truncate r hr`. -/
lemma bottAffineCoordRaw_truncate (r : ℕ) (hr : r ≤ h)
    (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ)
    (i : Fin r) :
    bottAffineCoordRaw (B.truncate r hr) (fun l ↦ k (Fin.castLE hr l))
      (fun l ↦ w (Fin.castLE hr l)) i = bottAffineCoordRaw B k w (Fin.castLE hr i) := by
  ext j
  let k' : ∀ l : Fin r, Fin ((B.truncate r hr).fiberDim l + 1) := fun l ↦ k (Fin.castLE hr l)
  let w' : ∀ l : Fin r, Fin ((B.truncate r hr).fiberDim l + 1) → ℂ := fun l ↦ w (Fin.castLE hr l)
  let j' : Fin (B.fiberDim (Fin.castLE hr i)) := j
  change bottAffineCoordRaw (B.truncate r hr) k' w' i j =
    bottAffineCoordRaw B k w (Fin.castLE hr i) j'
  rw [bottAffineCoordRaw_def, bottAffineCoordRaw_def, torusActionRaw_def, torusActionRaw_def,
    gaugeCoeff_truncate B r hr k w i]
  have hpeq' : ∏ l : Fin r, gaugeCoeff (B.truncate r hr) k' w' l ^
      (B.truncate r hr).effExponent i ((k' i).succAbove j) l =
    ∏ l : Fin h, gaugeCoeff B k w l ^
      B.effExponent (Fin.castLE hr i) ((k (Fin.castLE hr i)).succAbove j') l :=
    (Finset.prod_congr rfl fun l _ ↦ by rw [gaugeCoeff_truncate B r hr k w l]).trans
      (prod_effExponent_castLE B r hr (gaugeCoeff B k w) i ((k' i).succAbove j)).symm
  rw [hpeq']; rfl

/-- `truncateProj B r hr` maps the affine chart open `bottAffineOpen B k` into the truncated
affine chart open for `fun l ↦ k (Fin.castLE hr l)`. -/
theorem truncateProj_mem_bottAffineOpen (r : ℕ) (hr : r ≤ h)
    (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) {p : GeneralizedBottManifold B}
    (hp : p ∈ bottAffineOpen B k) :
    truncateProj B r hr p ∈ bottAffineOpen (B.truncate r hr) (fun l ↦ k (Fin.castLE hr l)) := by
  let kt : ∀ l : Fin r, Fin ((B.truncate r hr).fiberDim l + 1) := fun l ↦ k (Fin.castLE hr l)
  induction p using GeneralizedBottManifold.inductionOn with
  | h v =>
    change truncateProj B r hr (mk v) ∈ bottAffineOpen (B.truncate r hr) kt; rw [truncateProj_mk]
    exact (mk_mem_bottAffineOpen_iff kt (truncateSphere B r hr v)).mpr
      fun i ↦ (mk_mem_bottAffineOpen_iff k v).mp hp (Fin.castLE hr i)

/-- In affine charts, `truncateProj B r hr` acts as restriction of coordinates to the first `r`
stages. -/
theorem bottAffineChart_truncateProj (r : ℕ) (hr : r ≤ h)
    (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) {p : GeneralizedBottManifold B}
    (hp : p ∈ bottAffineOpen B k) (i : Fin r) :
    bottAffineChart (B.truncate r hr) (fun l ↦ k (Fin.castLE hr l)) (truncateProj B r hr p) i =
      bottAffineChart B k p (Fin.castLE hr i) := by
  let kt : ∀ l : Fin r, Fin ((B.truncate r hr).fiberDim l + 1) := fun l ↦ k (Fin.castLE hr l)
  induction p using GeneralizedBottManifold.inductionOn with
  | h v =>
    have hv := (mk_mem_bottAffineOpen_iff k v).mp hp
    have hvt : ∀ l : Fin r, (truncateSphere B r hr v l).1 (kt l) ≠ 0 := fun l ↦ hv (Fin.castLE hr l)
    change bottAffineChart (B.truncate r hr) kt (truncateProj B r hr (mk v)) i = _
    rw [truncateProj_mk]
    change bottAffineChart (B.truncate r hr) kt (mk (truncateSphere B r hr v)) i = _
    rw [bottAffineChart_apply_mk kt hvt, bottAffineChart_apply_mk k hv]
    exact bottAffineCoordRaw_truncate B r hr k (fun m t ↦ (v m).1 t) i

/-- The stage-truncation projection `truncateProj B r hr` is holomorphic at every regularity
order `n : ℕ∞ω`. -/
theorem contMDiff_truncateProj (r : ℕ) (hr : r ≤ h) (n : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, BottModelSpace B) 𝓘(ℂ, BottModelSpace (B.truncate r hr)) n
      (truncateProj B r hr) := by
  intro p; obtain ⟨k, hp⟩ := exists_mem_bottAffineOpen p
  let kt : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1) := fun i ↦ k (Fin.castLE hr i)
  let projLin : BottModelSpace B → BottModelSpace (B.truncate r hr) := fun z i ↦ z (Fin.castLE hr i)
  have hproj : ContMDiff 𝓘(ℂ, BottModelSpace B) 𝓘(ℂ, BottModelSpace (B.truncate r hr)) n projLin :=
    (contDiff_pi.mpr fun i ↦ contDiff_apply ℂ _ (Fin.castLE hr i)).contMDiff
  have hcomp : ContMDiffAt 𝓘(ℂ, BottModelSpace B) 𝓘(ℂ, BottModelSpace (B.truncate r hr)) n
      (fun q ↦ (bottAffineChart (B.truncate r hr) kt).symm (projLin (bottAffineChart B k q))) p :=
    (contMDiff_bottAffineChart_symm kt n _).comp p
      ((hproj _).comp p ((contMDiffOn_bottAffineChart k n).contMDiffAt
        ((isOpen_bottAffineOpen k).mem_nhds hp)))
  refine hcomp.congr_of_eventuallyEq <|
    Filter.mem_of_superset ((isOpen_bottAffineOpen k).mem_nhds hp) fun q hq ↦ ?_
  change truncateProj B r hr q =
    (bottAffineChart (B.truncate r hr) kt).symm (projLin (bottAffineChart B k q))
  have hq' : truncateProj B r hr q ∈ (bottAffineChart (B.truncate r hr) kt).source := by
    rw [bottAffineChart_source]; exact truncateProj_mem_bottAffineOpen B r hr k hq
  have hchart : projLin (bottAffineChart B k q) =
      bottAffineChart (B.truncate r hr) kt (truncateProj B r hr q) :=
    funext fun i ↦ (bottAffineChart_truncateProj B r hr k hq i).symm
  rw [hchart]; exact ((bottAffineChart (B.truncate r hr) kt).left_inv hq').symm

/-- The stage-truncation projection `truncateProj B r hr` is real $C^n$-smooth at every
regularity order `n : ℕ∞ω`. -/
theorem contMDiff_truncateProj_real (r : ℕ) (hr : r ≤ h) (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, BottModelSpace B) 𝓘(ℝ, BottModelSpace (B.truncate r hr)) n
      (truncateProj B r hr) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (contMDiff_truncateProj B r hr n).restrictScalars ℝ

end TruncateProj

/-! ### Upper-decoupled smooth fiber bundle structure -/

section UpperFiberBundle

variable {h : ℕ} (B : GeneralizedBottTower h) (r : ℕ) (hr : r ≤ h)

/-- Index embedding `j ↦ r + j` from `Fin (h - r)` into `Fin h`. -/
abbrev upperIdx (j : Fin (h - r)) : Fin h := ⟨r + j.val, by omega⟩

/-- Model fiber $\prod_{j=0}^{h-r-1} \mathbb{C}P^{n_{r+j}}$ of an upper-decoupled truncation. -/
abbrev UpperFiber : Type :=
  ∀ j : Fin (h - r), TauCeti.ComplexProjectiveSpace (B.fiberDim (upperIdx r hr j))

/-- Complex model space of `UpperFiber B r hr`. -/
abbrev UpperFiberModel : Type := ∀ j : Fin (h - r), Fin (B.fiberDim (upperIdx r hr j)) → ℂ

/-- Complex product model with corners on `UpperFiber B r hr`. -/
abbrev UpperFiberModelWithCorners :=
  ModelWithCorners.pi fun j : Fin (h - r) ↦ 𝓘(ℂ, Fin (B.fiberDim (upperIdx r hr j)) → ℂ)

/-- Pointwise fiber of `truncateProj B r hr` over `b`. -/
abbrev UpperFiberBundle (b : GeneralizedBottManifold (B.truncate r hr)) : Type :=
  {p : GeneralizedBottManifold B // truncateProj B r hr p = b}

/-- Total space topology on `Bundle.TotalSpace (UpperFiber B r hr) (UpperFiberBundle B r hr)`. -/
instance instTopologicalSpaceTotalSpaceUpperFiberBundle :
    TopologicalSpace (Bundle.TotalSpace (UpperFiber B r hr) (UpperFiberBundle B r hr)) :=
  TopologicalSpace.induced (fun x ↦ x.2.1) inferInstance

/-- Canonical homeomorphism identifying `GeneralizedBottManifold B` with the total space. -/
def upperFiberTotalSpaceHomeomorph :
    GeneralizedBottManifold B ≃ₜ
      Bundle.TotalSpace (UpperFiber B r hr) (UpperFiberBundle B r hr) where
  toFun p := ⟨truncateProj B r hr p, ⟨p, rfl⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_id
  continuous_invFun := continuous_induced_dom

@[simp, grind =]
theorem upperFiberTotalSpaceHomeomorph_apply (p : GeneralizedBottManifold B) :
    upperFiberTotalSpaceHomeomorph B r hr p = ⟨truncateProj B r hr p, ⟨p, rfl⟩⟩ := by rfl

@[simp, grind =]
theorem upperFiberTotalSpaceHomeomorph_symm_apply
    (x : Bundle.TotalSpace (UpperFiber B r hr) (UpperFiberBundle B r hr)) :
    (upperFiberTotalSpaceHomeomorph B r hr).symm x = x.2.1 := by rfl

private def defaultUnitVec (n : ℕ) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

private def upperFiberRawVec (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    (v : BottSphereSpace B) (j : Fin (h - r)) :
    EuclideanSpace ℂ (Fin (B.fiberDim (upperIdx r hr j) + 1)) :=
  let g := gaugeCoeff (B.truncate r hr) k (fun i t ↦ (truncateSphere B r hr v i).1 t)
  WithLp.toLp 2 fun t ↦
    (∏ l : Fin r, g l ^ B.effExponent (upperIdx r hr j) t (Fin.castLE hr l)) *
      (v (upperIdx r hr j)).1 t

private lemma upperFiberRawVec_ne_zero
    (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    {v : BottSphereSpace B} (hv : ∀ i : Fin r, (truncateSphere B r hr v i).1 (k i) ≠ 0)
    (j : Fin (h - r)) : upperFiberRawVec B r hr k v j ≠ 0 := by
  let idx := upperIdx r hr j
  have hex : ∃ t : Fin (B.fiberDim idx + 1), (v idx).1 t ≠ 0 := by
    by_contra hall; push Not at hall
    have hv0 : (v idx).1 = 0 := by ext t; exact hall t
    simpa [hv0] using (v idx).2
  obtain ⟨t, ht⟩ := hex; intro h0
  have hcoord := congr_arg (fun u : EuclideanSpace ℂ (Fin (B.fiberDim idx + 1)) ↦ u t) h0
  simp only [PiLp.zero_apply, upperFiberRawVec] at hcoord
  have hprod : ∏ l : Fin r,
      gaugeCoeff (B.truncate r hr) k (fun i s ↦ (truncateSphere B r hr v i).1 s) l ^
        B.effExponent idx t (Fin.castLE hr l) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦
      zpow_ne_zero _ (gaugeCoeff_ne_zero (B.truncate r hr) k hv l)
  exact mul_ne_zero hprod ht hcoord

private lemma upperFiberRawVec_smul (hdec : B.IsUpperDecoupled r)
    (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    (c : BottGaugeTorus h) (v : BottSphereSpace B) (j : Fin (h - r)) :
    upperFiberRawVec B r hr k (c • v) j =
      (c (upperIdx r hr j) : ℂ) • upperFiberRawVec B r hr k v j := by
  let idx := upperIdx r hr j
  have htr : (fun i t ↦ (truncateSphere B r hr (c • v) i).1 t) =
      torusActionRaw (B.truncate r hr) (fun l ↦ (c (Fin.castLE hr l) : ℂ))
        (fun i t ↦ (truncateSphere B r hr v i).1 t) := by
    ext i t; rw [truncateSphere_smul, gaugeSmul_apply, torusActionRaw_def,
      GeneralizedBottTower.coe_gaugeFactor]
  have hgc : ∀ l : Fin r,
      gaugeCoeff (B.truncate r hr) k (fun i t ↦ (truncateSphere B r hr (c • v) i).1 t) l =
      (c (Fin.castLE hr l) : ℂ)⁻¹ *
        gaugeCoeff (B.truncate r hr) k (fun i t ↦ (truncateSphere B r hr v i).1 t) l := fun l ↦ by
    rw [htr]; exact gaugeCoeff_torusActionRaw (B.truncate r hr) k
      (fun m ↦ Circle.coe_ne_zero (c (Fin.castLE hr m))) _ l
  ext t; simp only [upperFiberRawVec, PiLp.smul_apply, smul_eq_mul, gaugeSmul_apply,
    GeneralizedBottTower.coe_gaugeFactor]
  rw [prod_effExponent_of_isUpperDecoupled hr hdec (fun m ↦ (c m : ℂ))
    (by dsimp [upperIdx]; omega) t]
  have hcancel : (∏ l : Fin r,
        gaugeCoeff (B.truncate r hr) k (fun i s ↦ (truncateSphere B r hr (c • v) i).1 s) l ^
          B.effExponent idx t (Fin.castLE hr l)) *
      (∏ l : Fin r, (c (Fin.castLE hr l) : ℂ) ^ B.effExponent idx t (Fin.castLE hr l)) =
      ∏ l : Fin r,
        gaugeCoeff (B.truncate r hr) k (fun i s ↦ (truncateSphere B r hr v i).1 s) l ^
          B.effExponent idx t (Fin.castLE hr l) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [← mul_zpow, hgc l, mul_comm ((c _ : ℂ)⁻¹), mul_assoc,
      inv_mul_cancel₀ (Circle.coe_ne_zero _), mul_one]
  calc _ = (c idx : ℂ) * ((∏ l : Fin r,
        gaugeCoeff (B.truncate r hr) k (fun i s ↦ (truncateSphere B r hr (c • v) i).1 s) l ^
          B.effExponent idx t (Fin.castLE hr l)) *
        (∏ l : Fin r, (c (Fin.castLE hr l) : ℂ) ^ B.effExponent idx t (Fin.castLE hr l))) *
        (v idx).1 t := by ring
    _ = _ := by rw [hcancel]; ring

private def upperFiberCoord (hdec : B.IsUpperDecoupled r)
    (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1)) :
    GeneralizedBottManifold B → UpperFiber B r hr := by
  classical
  refine GeneralizedBottManifold.lift
    (fun v j ↦ if ∀ i : Fin r, (truncateSphere B r hr v i).1 (k i) ≠ 0 then
        TauCeti.ComplexProjectiveSpace.mk _
          (TauCeti.sphereDirection (defaultUnitVec _) (upperFiberRawVec B r hr k v j))
      else TauCeti.ComplexProjectiveSpace.mk _ (defaultUnitVec _))
    fun c v ↦ ?_
  have hiff : (∀ i : Fin r, (truncateSphere B r hr (c • v) i).1 (k i) ≠ 0) ↔
      (∀ i : Fin r, (truncateSphere B r hr v i).1 (k i) ≠ 0) :=
    forall_congr' fun i ↦ by
      let ki : Fin (B.fiberDim (Fin.castLE hr i) + 1) := k i
      change ((c • v) (Fin.castLE hr i)).1 ki ≠ 0 ↔ (v (Fin.castLE hr i)).1 ki ≠ 0
      simp [gaugeSmul_apply, Circle.coe_ne_zero]
  funext j; split_ifs with h1 h2 h3
  · have hsmul := upperFiberRawVec_smul B r hr hdec k c v j
    have hnz := upperFiberRawVec_ne_zero B r hr k h2 j
    let cs : sphere (0 : ℂ) 1 := ⟨(c (upperIdx r hr j) : ℂ), (c (upperIdx r hr j)).2⟩
    have hdir :
        TauCeti.sphereDirection (defaultUnitVec _) (upperFiberRawVec B r hr k (c • v) j) =
        cs • TauCeti.sphereDirection (defaultUnitVec _) (upperFiberRawVec B r hr k v j) := by
      ext t
      rw [hsmul, TauCeti.coe_sphereDirection_of_ne_zero _ (smul_ne_zero (Circle.coe_ne_zero _) hnz)]
      change NormedSpace.normalize ((c (upperIdx r hr j) : ℂ) • upperFiberRawVec B r hr k v j) t =
        (c (upperIdx r hr j) : ℂ) *
          (TauCeti.sphereDirection (defaultUnitVec _) (upperFiberRawVec B r hr k v j)).1 t
      rw [TauCeti.coe_sphereDirection_of_ne_zero _ hnz]
      simp only [NormedSpace.normalize, norm_smul, Circle.norm_coe, one_mul,
        PiLp.smul_apply, Complex.real_smul, smul_eq_mul]; ring
    rw [hdir, TauCeti.ComplexProjectiveSpace.mk_smul]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · rfl

private lemma upperFiberCoord_mk (hdec : B.IsUpperDecoupled r)
    (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    {v : BottSphereSpace B} (hv : ∀ i : Fin r, (truncateSphere B r hr v i).1 (k i) ≠ 0)
    (j : Fin (h - r)) :
    upperFiberCoord B r hr hdec k (mk v) j =
      TauCeti.ComplexProjectiveSpace.mk _
        (TauCeti.sphereDirection (defaultUnitVec _) (upperFiberRawVec B r hr k v j)) := by
  unfold upperFiberCoord; rw [GeneralizedBottManifold.lift_mk]; simp [hv]

private lemma continuousOn_upperFiberCoord (hdec : B.IsUpperDecoupled r)
    (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1)) :
    ContinuousOn (upperFiberCoord B r hr hdec k)
      (truncateProj B r hr ⁻¹' bottAffineOpen (B.truncate r hr) k) := by
  intro p hp
  induction p using GeneralizedBottManifold.inductionOn with
  | h v =>
    have hv : ∀ i : Fin r, (truncateSphere B r hr v i).1 (k i) ≠ 0 := by
      change truncateProj B r hr (mk v) ∈ bottAffineOpen (B.truncate r hr) k at hp
      rw [truncateProj_mk] at hp
      exact (mk_mem_bottAffineOpen_iff k (truncateSphere B r hr v)).mp hp
    refine ContinuousAt.continuousWithinAt (continuousAt_lift _ ?_)
    have hev : ∀ᶠ u in 𝓝 v, ∀ i : Fin r, (truncateSphere B r hr u i).1 (k i) ≠ 0 := by
      have hopen : IsOpen (mk ⁻¹' (truncateProj B r hr ⁻¹' bottAffineOpen (B.truncate r hr) k)) :=
        ((isOpen_bottAffineOpen k).preimage (continuous_truncateProj B r hr)).preimage continuous_mk
      exact Filter.mem_of_superset (hopen.mem_nhds hp) fun u hu ↦ by
        change truncateProj B r hr (mk u) ∈ bottAffineOpen (B.truncate r hr) k at hu
        rw [truncateProj_mk] at hu
        exact (mk_mem_bottAffineOpen_iff k (truncateSphere B r hr u)).mp hu
    have hcont : ContinuousAt
        (fun u : BottSphereSpace B ↦ fun j : Fin (h - r) ↦
          TauCeti.ComplexProjectiveSpace.mk _
            (TauCeti.sphereDirection (defaultUnitVec _) (upperFiberRawVec B r hr k u j))) v := by
      refine continuousAt_pi.mpr fun j ↦ ?_
      have hcomp : ∀ (i : Fin r) (t : Fin ((B.truncate r hr).fiberDim i + 1)),
          ContinuousAt (fun u : BottSphereSpace B ↦ (truncateSphere B r hr u i).1 t) v :=
        fun i t ↦ (((PiLp.continuous_apply 2 (fun _ ↦ ℂ) t).comp continuous_subtype_val).comp
          (continuous_apply (Fin.castLE hr i))).continuousAt
      have hgc := continuousAt_gaugeCoeff (B.truncate r hr) k hcomp hv
      have hraw : ContinuousAt (fun u : BottSphereSpace B ↦ upperFiberRawVec B r hr k u j) v :=
        (PiLp.continuous_toLp 2 (fun _ ↦ ℂ)).continuousAt.comp <| continuousAt_pi.mpr fun t ↦
          (tendsto_finsetProd _ fun l _ ↦
            (hgc l).zpow₀ _ (Or.inl (gaugeCoeff_ne_zero (B.truncate r hr) k hv l))).mul
            ((((PiLp.continuous_apply 2 (fun _ ↦ ℂ) t).comp continuous_subtype_val).comp
              (continuous_apply (upperIdx r hr j))).continuousAt)
      have hsd : ContinuousAt (TauCeti.sphereDirection (defaultUnitVec _))
          (upperFiberRawVec B r hr k v j) :=
        TauCeti.continuousAt_sphereDirection (defaultUnitVec _)
          (upperFiberRawVec_ne_zero B r hr k hv j)
      exact (TauCeti.ComplexProjectiveSpace.continuous_mk _).continuousAt.comp
        (hsd.comp (f := fun u : BottSphereSpace B ↦ upperFiberRawVec B r hr k u j) hraw)
    exact hcont.congr <| hev.mono fun u hu ↦ funext fun j ↦ by simp [hu]

private lemma upperIdx_sub_eq {i : Fin h} (hi : ¬ i.val < r) :
    upperIdx r hr ⟨i.val - r, by omega⟩ = i :=
  Fin.ext (by dsimp [upperIdx]; omega)

private def combineRaw (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    (z : BottModelSpace (B.truncate r hr))
    (u : ∀ j : Fin (h - r),
      sphere (0 : EuclideanSpace ℂ (Fin (B.fiberDim (upperIdx r hr j) + 1))) 1)
    (i : Fin h) : Fin (B.fiberDim i + 1) → ℂ :=
  if hi : i.val < r then insertRaw (B.truncate r hr) k z ⟨i.val, hi⟩
  else fun t ↦ (u ⟨i.val - r, by omega⟩).1 (t.cast (by rw [upperIdx_sub_eq r hr hi]))

private lemma combineRaw_upper (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    (z : BottModelSpace (B.truncate r hr))
    (u : ∀ j : Fin (h - r),
      sphere (0 : EuclideanSpace ℂ (Fin (B.fiberDim (upperIdx r hr j) + 1))) 1)
    (j : Fin (h - r)) (t : Fin (B.fiberDim (upperIdx r hr j) + 1)) :
    combineRaw B r hr k z u (upperIdx r hr j) t = (u j).1 t := by
  have hnotlt : ¬ (upperIdx r hr j).val < r := by dsimp [upperIdx]; omega
  simp only [combineRaw, hnotlt, ↓reduceDIte]
  have haux : ∀ (j₁ j₂ : Fin (h - r)), j₁ = j₂ →
      ∀ (t₁ : Fin (B.fiberDim (upperIdx r hr j₁) + 1))
        (t₂ : Fin (B.fiberDim (upperIdx r hr j₂) + 1)),
        t₁.val = t₂.val → (u j₁).1 t₁ = (u j₂).1 t₂ := by
    intro j₁ j₂ hj; subst hj; intro t₁ t₂ ht; exact congr_arg (u j₁).1 (Fin.ext ht)
  exact haux _ j (Fin.ext (by dsimp [upperIdx]; omega)) _ t (by simp)

private lemma combineRaw_ne_zero (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    (z : BottModelSpace (B.truncate r hr))
    (u : ∀ j : Fin (h - r),
      sphere (0 : EuclideanSpace ℂ (Fin (B.fiberDim (upperIdx r hr j) + 1))) 1) :
    ∀ i : Fin h, ∃ t : Fin (B.fiberDim i + 1), combineRaw B r hr k z u i t ≠ 0 := fun i ↦ by
  by_cases hi : i.val < r
  · exact ⟨k ⟨i.val, hi⟩, by simp [combineRaw, hi]⟩
  · have hex : ∃ t : Fin (B.fiberDim (upperIdx r hr ⟨i.val - r, by omega⟩) + 1),
        (u ⟨i.val - r, by omega⟩).1 t ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : (u ⟨i.val - r, by omega⟩).1 = 0 := by ext t; exact hall t
      simpa [h0] using (u ⟨i.val - r, by omega⟩).2
    obtain ⟨t, ht⟩ := hex
    refine ⟨t.cast (by rw [upperIdx_sub_eq r hr hi]), ?_⟩
    simpa [combineRaw, hi] using ht

private lemma truncateSphere_normalizeRaw_combineRaw
    (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    (z : BottModelSpace (B.truncate r hr))
    (u : ∀ j : Fin (h - r),
      sphere (0 : EuclideanSpace ℂ (Fin (B.fiberDim (upperIdx r hr j) + 1))) 1) :
    (fun i t ↦ (truncateSphere B r hr
        (normalizeRaw B (combineRaw B r hr k z u) (combineRaw_ne_zero B r hr k z u)) i).1 t) =
      torusActionRaw (B.truncate r hr)
        (fun l ↦ (normScale B (combineRaw B r hr k z u) (Fin.castLE hr l) : ℂ))
        (insertRaw (B.truncate r hr) k z) := by
  ext i t; let t' : Fin (B.fiberDim (Fin.castLE hr i) + 1) := t
  change (normalizeRaw B (combineRaw B r hr k z u)
    (combineRaw_ne_zero B r hr k z u) (Fin.castLE hr i)).1 t' = _
  rw [normalizeRaw_apply, torusActionRaw_def, torusActionRaw_def,
    prod_effExponent_castLE B r hr (fun l ↦ (normScale B (combineRaw B r hr k z u) l : ℂ)) i t]
  simp [combineRaw, i.isLt, t']

private lemma normalizeRaw_congr {w₁ w₂ : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ} (heq : w₁ = w₂)
    (hw₁ : ∀ i, ∃ j, w₁ i j ≠ 0) (hw₂ : ∀ i, ∃ j, w₂ i j ≠ 0) :
    normalizeRaw B w₁ hw₁ = normalizeRaw B w₂ hw₂ := by subst heq; rfl

private lemma mk_normalizeRaw_combineRaw_eq (hdec : B.IsUpperDecoupled r)
    (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    (z : BottModelSpace (B.truncate r hr))
    {u₁ u₂ : ∀ j : Fin (h - r),
      sphere (0 : EuclideanSpace ℂ (Fin (B.fiberDim (upperIdx r hr j) + 1))) 1}
    (hu : ∀ j, TauCeti.ComplexProjectiveSpace.mk _ (u₁ j) =
      TauCeti.ComplexProjectiveSpace.mk _ (u₂ j)) :
    mk (normalizeRaw B (combineRaw B r hr k z u₁) (combineRaw_ne_zero B r hr k z u₁)) =
    mk (normalizeRaw B (combineRaw B r hr k z u₂) (combineRaw_ne_zero B r hr k z u₂)) := by
  choose c hc using fun j : Fin (h - r) ↦
    (TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff _ _ _).mp (hu j)
  let g : Fin h → ℂ := fun i ↦ if hi : i.val < r then 1 else (c ⟨i.val - r, by omega⟩ : ℂ)
  have hg : ∀ i : Fin h, g i ≠ 0 := fun i ↦ by
    by_cases hi : i.val < r
    · simp [g, hi]
    · simp only [g, hi, ↓reduceDIte]; exact ne_zero_of_mem_unit_sphere _
  have hrel : combineRaw B r hr k z u₁ = torusActionRaw B g (combineRaw B r hr k z u₂) := by
    ext i t; rw [torusActionRaw_def]
    by_cases hi : i.val < r
    · have hp : ∏ l : Fin h, g l ^ B.effExponent i t l = 1 :=
        Finset.prod_eq_one fun l _ ↦ by
          by_cases hl : l.val < r
          · simp [g, hl]
          · rw [B.effExponent_eq_zero_of_ge i t l (by change i.val ≤ l.val; omega), zpow_zero]
      rw [hp, mul_one]; simp [g, hi, combineRaw]
    · have hp : ∏ l : Fin h, g l ^ B.effExponent i t l = 1 :=
        Finset.prod_eq_one fun l _ ↦ by
          by_cases hl : l.val < r
          · simp [g, hl]
          · rw [effExponent_eq_zero_of_isUpperDecoupled hdec (by omega) (by omega) t, zpow_zero]
      rw [hp, mul_one]; simp only [g, hi, ↓reduceDIte, combineRaw]
      have hct := congr_arg
        (fun x : sphere (0 : EuclideanSpace ℂ
            (Fin (B.fiberDim (upperIdx r hr ⟨i.val - r, by omega⟩) + 1))) 1 ↦
          x.1 (t.cast (by rw [upperIdx_sub_eq r hr hi]))) (hc ⟨i.val - r, by omega⟩)
      exact hct.symm
  have hconv := mk_normalizeRaw_torusActionRaw B hg (combineRaw B r hr k z u₂)
    (combineRaw_ne_zero B r hr k z u₂) (by rw [← hrel]; exact combineRaw_ne_zero B r hr k z u₁)
  convert hconv using 2; exact normalizeRaw_congr B hrel _ _

private def upperFiberInvRaw (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    (b : GeneralizedBottManifold (B.truncate r hr)) (f : UpperFiber B r hr) :
    GeneralizedBottManifold B :=
  let u : ∀ j : Fin (h - r),
      sphere (0 : EuclideanSpace ℂ (Fin (B.fiberDim (upperIdx r hr j) + 1))) 1 :=
    fun j ↦ (TauCeti.ComplexProjectiveSpace.mk_surjective _ (f j)).choose
  mk (normalizeRaw B (combineRaw B r hr k (bottAffineChart (B.truncate r hr) k b) u)
    (combineRaw_ne_zero B r hr k (bottAffineChart (B.truncate r hr) k b) u))

private lemma upperFiberInvRaw_eq (hdec : B.IsUpperDecoupled r)
    (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    (b : GeneralizedBottManifold (B.truncate r hr)) (f : UpperFiber B r hr)
    (u : ∀ j : Fin (h - r),
      sphere (0 : EuclideanSpace ℂ (Fin (B.fiberDim (upperIdx r hr j) + 1))) 1)
    (hu : ∀ j, TauCeti.ComplexProjectiveSpace.mk _ (u j) = f j) :
    upperFiberInvRaw B r hr k b f =
      mk (normalizeRaw B (combineRaw B r hr k (bottAffineChart (B.truncate r hr) k b) u)
        (combineRaw_ne_zero B r hr k (bottAffineChart (B.truncate r hr) k b) u)) :=
  mk_normalizeRaw_combineRaw_eq B r hr hdec k _ fun j ↦
    ((TauCeti.ComplexProjectiveSpace.mk_surjective _ (f j)).choose_spec).trans (hu j).symm

private lemma truncateProj_upperFiberInvRaw
    (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    {b : GeneralizedBottManifold (B.truncate r hr)}
    (hb : b ∈ bottAffineOpen (B.truncate r hr) k) (f : UpperFiber B r hr) :
    truncateProj B r hr (upperFiberInvRaw B r hr k b f) = b := by
  let u : ∀ j : Fin (h - r),
      sphere (0 : EuclideanSpace ℂ (Fin (B.fiberDim (upperIdx r hr j) + 1))) 1 :=
    fun j ↦ (TauCeti.ComplexProjectiveSpace.mk_surjective _ (f j)).choose
  let z := bottAffineChart (B.truncate r hr) k b
  let w := combineRaw B r hr k z u; have hw := combineRaw_ne_zero B r hr k z u
  let v := normalizeRaw B w hw
  have hns_ne : ∀ l : Fin h, (normScale B w l : ℂ) ≠ 0 := fun l ↦
    Complex.ofReal_ne_zero.mpr (ne_of_gt (normScale_pos B hw l))
  have hvt_raw := truncateSphere_normalizeRaw_combineRaw B r hr k z u
  have hvt_nz : ∀ i : Fin r, (truncateSphere B r hr v i).1 (k i) ≠ 0 := fun i ↦ by
    have h := congr_fun (congr_fun hvt_raw i) (k i)
    change (truncateSphere B r hr (normalizeRaw B (combineRaw B r hr k z u) hw) i).1 (k i) ≠ 0
    rw [h, torusActionRaw_def, insertRaw_self, mul_one]
    exact mul_ne_zero (hns_ne _) (Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ (hns_ne _))
  have hmem₁ : truncateProj B r hr (mk v) ∈ (bottAffineChart (B.truncate r hr) k).source := by
    rw [bottAffineChart_source, truncateProj_mk, mk_mem_bottAffineOpen_iff]; exact hvt_nz
  have hmem₂ : b ∈ (bottAffineChart (B.truncate r hr) k).source := by
    rw [bottAffineChart_source]; exact hb
  have hch : bottAffineChart (B.truncate r hr) k (truncateProj B r hr (mk v)) = z := by
    rw [truncateProj_mk]
    change bottAffineChart (B.truncate r hr) k (mk (truncateSphere B r hr v)) = z
    rw [bottAffineChart_apply_mk k hvt_nz]
    change bottAffineCoordRaw (B.truncate r hr) k
      (fun i t ↦ (truncateSphere B r hr (normalizeRaw B (combineRaw B r hr k z u) hw) i).1 t) = z
    rw [hvt_raw, bottAffineCoordRaw_torusActionRaw (B.truncate r hr) k
      (fun l ↦ hns_ne (Fin.castLE hr l))]
    have hgc : gaugeCoeff (B.truncate r hr) k (insertRaw (B.truncate r hr) k z) = fun _ ↦ 1 :=
      funext (gaugeCoeff_eq_one_of_eq_one (B.truncate r hr) k fun m ↦ insertRaw_self _ k z m)
    ext i s; rw [bottAffineCoordRaw_def, hgc, torusActionRaw_one, insertRaw_succAbove]
  calc truncateProj B r hr (upperFiberInvRaw B r hr k b f)
      = (bottAffineChart (B.truncate r hr) k).symm
          (bottAffineChart (B.truncate r hr) k (truncateProj B r hr (mk v))) :=
        ((bottAffineChart (B.truncate r hr) k).left_inv hmem₁).symm
    _ = b := by rw [hch]; exact (bottAffineChart (B.truncate r hr) k).left_inv hmem₂

private lemma upperFiberCoord_upperFiberInvRaw (hdec : B.IsUpperDecoupled r)
    (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    (b : GeneralizedBottManifold (B.truncate r hr)) (f : UpperFiber B r hr) :
    upperFiberCoord B r hr hdec k (upperFiberInvRaw B r hr k b f) = f := by
  let u : ∀ j : Fin (h - r),
      sphere (0 : EuclideanSpace ℂ (Fin (B.fiberDim (upperIdx r hr j) + 1))) 1 :=
    fun j ↦ (TauCeti.ComplexProjectiveSpace.mk_surjective _ (f j)).choose
  have hu : ∀ j, TauCeti.ComplexProjectiveSpace.mk _ (u j) = f j :=
    fun j ↦ (TauCeti.ComplexProjectiveSpace.mk_surjective _ (f j)).choose_spec
  let z := bottAffineChart (B.truncate r hr) k b
  let w := combineRaw B r hr k z u; have hw := combineRaw_ne_zero B r hr k z u
  let v := normalizeRaw B w hw
  have hns_pos : ∀ l : Fin h, 0 < normScale B w l := normScale_pos B hw
  have hns_ne : ∀ l : Fin h, (normScale B w l : ℂ) ≠ 0 := fun l ↦
    Complex.ofReal_ne_zero.mpr (ne_of_gt (hns_pos l))
  have hbase_raw := truncateSphere_normalizeRaw_combineRaw B r hr k z u
  have hv_nz : ∀ i : Fin r, (truncateSphere B r hr v i).1 (k i) ≠ 0 := fun i ↦ by
    have h := congr_fun (congr_fun hbase_raw i) (k i)
    change (truncateSphere B r hr (normalizeRaw B (combineRaw B r hr k z u) hw) i).1 (k i) ≠ 0
    rw [h, torusActionRaw_def, insertRaw_self, mul_one]
    exact mul_ne_zero (hns_ne _) (Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ (hns_ne _))
  have hgc : ∀ l : Fin r,
      gaugeCoeff (B.truncate r hr) k (fun i t ↦ (truncateSphere B r hr v i).1 t) l =
        (normScale B w (Fin.castLE hr l) : ℂ)⁻¹ := fun l ↦ by
    change gaugeCoeff (B.truncate r hr) k
      (fun i t ↦ (truncateSphere B r hr (normalizeRaw B (combineRaw B r hr k z u) hw) i).1 t) l = _
    rw [hbase_raw, gaugeCoeff_torusActionRaw (B.truncate r hr) k
      (fun m ↦ hns_ne (Fin.castLE hr m)),
      gaugeCoeff_eq_one_of_eq_one (B.truncate r hr) k (fun m ↦ insertRaw_self _ k z m) l, mul_one]
  funext j; change upperFiberCoord B r hr hdec k (mk v) j = f j
  rw [upperFiberCoord_mk B r hr hdec k hv_nz j, ← hu j]
  let idx := upperIdx r hr j
  have hraw_eq : upperFiberRawVec B r hr k v j = (normScale B w idx) • (u j).1 := by
    ext t; simp only [upperFiberRawVec, PiLp.smul_apply, Complex.real_smul, v, normalizeRaw_apply,
      torusActionRaw_def]
    rw [prod_effExponent_of_isUpperDecoupled hr hdec (fun l ↦ (normScale B w l : ℂ))
      (by dsimp [upperIdx]; omega) t]
    dsimp only [w]; rw [combineRaw_upper B r hr k z u j t]
    have hcancel : (∏ l : Fin r, gaugeCoeff (B.truncate r hr) k
          (fun i s ↦ (truncateSphere B r hr v i).1 s) l ^ B.effExponent idx t (Fin.castLE hr l)) *
        (∏ l : Fin r, (normScale B w (Fin.castLE hr l) : ℂ) ^
          B.effExponent idx t (Fin.castLE hr l)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun l _ ↦ by
        rw [← mul_zpow, hgc l, inv_mul_cancel₀ (hns_ne _), one_zpow]
    calc _ = (normScale B w idx : ℂ) * ((∏ l : Fin r,
          gaugeCoeff (B.truncate r hr) k (fun i s ↦ (truncateSphere B r hr v i).1 s) l ^
            B.effExponent idx t (Fin.castLE hr l)) *
          (∏ l : Fin r, (normScale B w (Fin.castLE hr l) : ℂ) ^
            B.effExponent idx t (Fin.castLE hr l))) * (u j).1 t := by ring
      _ = _ := by rw [hcancel, mul_one]
  rw [hraw_eq, TauCeti.sphereDirection_smul_of_pos _ (hns_pos idx)]

private lemma cast_stage_eq {f : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ}
    {i₁ i₂ : Fin h} (hi : i₁ = i₂) (t : Fin (B.fiberDim i₂ + 1)) :
    f i₁ (t.cast (by rw [hi])) = f i₂ t := by subst hi; rfl

private lemma upperFiberInvRaw_left_inv (hdec : B.IsUpperDecoupled r)
    (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    {p : GeneralizedBottManifold B}
    (hp : truncateProj B r hr p ∈ bottAffineOpen (B.truncate r hr) k) :
    upperFiberInvRaw B r hr k (truncateProj B r hr p) (upperFiberCoord B r hr hdec k p) = p := by
  induction p using GeneralizedBottManifold.inductionOn with
  | h v =>
    rw [truncateProj_mk] at hp
    have hv : ∀ i : Fin r, (truncateSphere B r hr v i).1 (k i) ≠ 0 :=
      (mk_mem_bottAffineOpen_iff k (truncateSphere B r hr v)).mp hp
    let u : ∀ j : Fin (h - r),
        sphere (0 : EuclideanSpace ℂ (Fin (B.fiberDim (upperIdx r hr j) + 1))) 1 :=
      fun j ↦ TauCeti.sphereDirection (defaultUnitVec _) (upperFiberRawVec B r hr k v j)
    have hu : ∀ j, TauCeti.ComplexProjectiveSpace.mk _ (u j) =
        upperFiberCoord B r hr hdec k (mk v) j := fun j ↦
      (upperFiberCoord_mk B r hr hdec k hv j).symm
    rw [upperFiberInvRaw_eq B r hr hdec k _ _ u hu]
    let g_base := gaugeCoeff (B.truncate r hr) k (fun i t ↦ (truncateSphere B r hr v i).1 t)
    let g : Fin h → ℂ := fun i ↦ if hi : i.val < r then g_base ⟨i.val, hi⟩
      else (‖upperFiberRawVec B r hr k v ⟨i.val - r, by omega⟩‖⁻¹ : ℂ)
    have hg : ∀ i : Fin h, g i ≠ 0 := fun i ↦ by
      by_cases hi : i.val < r
      · simp only [g, hi, ↓reduceDIte]
        exact gaugeCoeff_ne_zero (B.truncate r hr) k hv ⟨i.val, hi⟩
      · simp only [g, hi, ↓reduceDIte]
        exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
          (norm_ne_zero_iff.mpr (upperFiberRawVec_ne_zero B r hr k hv ⟨i.val - r, by omega⟩)))
    have hrel : combineRaw B r hr k
        (bottAffineChart (B.truncate r hr) k (truncateProj B r hr (mk v))) u =
        torusActionRaw B g (fun m t ↦ (v m).1 t) := by
      ext i t; rw [torusActionRaw_def]
      by_cases hi : i.val < r
      · let i' : Fin r := ⟨i.val, hi⟩
        have hch : bottAffineChart (B.truncate r hr) k (truncateProj B r hr (mk v)) =
            bottAffineCoordRaw (B.truncate r hr) k (fun l s ↦ (truncateSphere B r hr v l).1 s) := by
          rw [truncateProj_mk]; exact bottAffineChart_apply_mk k hv
        rw [hch]; simp only [combineRaw, hi, ↓reduceDIte, g]
        let t' : Fin ((B.truncate r hr).fiberDim i' + 1) := t
        have hpeq : ∏ l : Fin h, g l ^ B.effExponent i t l =
            ∏ l : Fin r, g_base l ^ (B.truncate r hr).effExponent i' t' l := by
          change ∏ l : Fin h, g l ^ B.effExponent (Fin.castLE hr i') t' l = _
          rw [prod_effExponent_castLE B r hr g i' t']
          exact Finset.prod_congr rfl fun l _ ↦ by simp [g, l.isLt]
        rw [hpeq]
        change insertRaw (B.truncate r hr) k
            (bottAffineCoordRaw (B.truncate r hr) k (fun l s ↦ (truncateSphere B r hr v l).1 s))
            i' t' =
          (g_base i' * ∏ l : Fin r, g_base l ^ (B.truncate r hr).effExponent i' t' l) *
            (truncateSphere B r hr v i').1 t'
        induction t' using (k i').succAboveCases with
        | x =>
          rw [insertRaw_self]
          have hself := torusActionRaw_gaugeCoeff_self (B.truncate r hr) k hv i'
          rw [torusActionRaw_def] at hself; exact hself.symm
        | p s => rw [insertRaw_succAbove, bottAffineCoordRaw_def, torusActionRaw_def]
      · let j : Fin (h - r) := ⟨i.val - r, by omega⟩
        simp only [combineRaw, hi, ↓reduceDIte, g]
        rw [prod_effExponent_of_isUpperDecoupled hr hdec g (by omega) t]
        have hpeq : ∏ l : Fin r, g (Fin.castLE hr l) ^ B.effExponent i t (Fin.castLE hr l) =
            ∏ l : Fin r, g_base l ^ B.effExponent i t (Fin.castLE hr l) :=
          Finset.prod_congr rfl fun l _ ↦ by simp [g, l.isLt]
        rw [hpeq]
        have hval := congr_arg (fun x : EuclideanSpace ℂ _ ↦
          x (t.cast (by rw [upperIdx_sub_eq r hr hi])))
          (TauCeti.coe_sphereDirection_of_ne_zero (defaultUnitVec _)
            (upperFiberRawVec_ne_zero B r hr k hv j))
        change (u j).1 (t.cast (by rw [upperIdx_sub_eq r hr hi])) = _
        rw [hval]; simp only [NormedSpace.normalize, PiLp.smul_apply, Complex.real_smul,
          upperFiberRawVec, Complex.ofReal_inv, mul_assoc]
        congr 1; exact cast_stage_eq B
          (f := fun m s ↦ (∏ l : Fin r, g_base l ^ B.effExponent m s (Fin.castLE hr l)) *
            (v m).1 s) (upperIdx_sub_eq r hr hi) t
    have hv_ne : ∀ i : Fin h, ∃ t : Fin (B.fiberDim i + 1), (v i).1 t ≠ 0 := fun i ↦ by
      by_contra hall; push Not at hall
      have h0 : (v i).1 = 0 := by ext t; exact hall t
      simpa [h0] using (v i).2
    have hnorm_v : normalizeRaw B (fun m t ↦ (v m).1 t) hv_ne = v := by
      ext i t; simp only [normalizeRaw_apply, normScale_sphere_eq_one B v, Complex.ofReal_one,
        torusActionRaw_one]
    have hconv := mk_normalizeRaw_torusActionRaw B hg (fun m t ↦ (v m).1 t) hv_ne
      (by rw [← hrel]; exact combineRaw_ne_zero B r hr k _ u)
    rw [hnorm_v] at hconv; convert hconv using 2; exact normalizeRaw_congr B hrel _ _

private def combineChartIndex
    (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    (m : ∀ j : Fin (h - r), Fin (B.fiberDim (upperIdx r hr j) + 1))
    (i : Fin h) : Fin (B.fiberDim i + 1) :=
  if hi : i.val < r then k ⟨i.val, hi⟩
  else (m ⟨i.val - r, by omega⟩).cast (by rw [upperIdx_sub_eq r hr hi])

private def combineModel
    (zb : BottModelSpace (B.truncate r hr)) (zf : UpperFiberModel B r hr) : BottModelSpace B :=
  fun i ↦ if hi : i.val < r then zb ⟨i.val, hi⟩
    else fun s ↦ zf ⟨i.val - r, by omega⟩ (s.cast (by rw [upperIdx_sub_eq r hr hi]))

private lemma insertNth_cast_eq {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (k : Fin (n₁ + 1)) (z : Fin n₁ → ℂ) (t : Fin (n₂ + 1)) :
    Fin.insertNth (α := fun _ ↦ ℂ) k 1 z (t.cast (by rw [hn])) =
      Fin.insertNth (α := fun _ ↦ ℂ) (k.cast (by rw [hn])) 1
        (fun s ↦ z (s.cast (by rw [hn]))) t := by subst hn; rfl

private lemma upperFiberInvRaw_eq_bottAffineParam (hdec : B.IsUpperDecoupled r)
    (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    (m : ∀ j : Fin (h - r), Fin (B.fiberDim (upperIdx r hr j) + 1))
    (b : GeneralizedBottManifold (B.truncate r hr)) {f : UpperFiber B r hr}
    (hf : ∀ j : Fin (h - r), f j ∈ TauCeti.ComplexProjectiveSpace.affineOpen (m j)) :
    upperFiberInvRaw B r hr k b f =
      bottAffineParam B (combineChartIndex B r hr k m)
        (combineModel B r hr (bottAffineChart (B.truncate r hr) k b)
          (fun j ↦ TauCeti.ComplexProjectiveSpace.affineChart (m j) (f j))) := by
  let zf : UpperFiberModel B r hr :=
    fun j ↦ TauCeti.ComplexProjectiveSpace.affineChart (m j) (f j)
  let rawU : ∀ j : Fin (h - r), EuclideanSpace ℂ (Fin (B.fiberDim (upperIdx r hr j) + 1)) :=
    fun j ↦ WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) (m j) 1 (zf j))
  have hrawU_ne : ∀ j, rawU j ≠ 0 := fun j h0 ↦ by
    have hc := congr_arg (fun x : EuclideanSpace ℂ _ ↦ x (m j)) h0; simp [rawU] at hc
  let u : ∀ j : Fin (h - r),
      sphere (0 : EuclideanSpace ℂ (Fin (B.fiberDim (upperIdx r hr j) + 1))) 1 :=
    fun j ↦ ⟨NormedSpace.normalize (rawU j),
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hrawU_ne j))⟩
  have hu : ∀ j, TauCeti.ComplexProjectiveSpace.mk _ (u j) = f j := fun j ↦ by
    have hsrc : f j ∈ (TauCeti.ComplexProjectiveSpace.affineChart (m j)).source := by
      rw [TauCeti.ComplexProjectiveSpace.affineChart_source]; exact hf j
    have hratio : ∀ t, TauCeti.ComplexProjectiveSpace.ratio (m j) t
        (TauCeti.ComplexProjectiveSpace.mk _ (u j)) =
          Fin.insertNth (α := fun _ ↦ ℂ) (m j) 1 (zf j) t := fun t ↦ by
      rw [TauCeti.ComplexProjectiveSpace.ratio_mk]
      simp only [u, NormedSpace.normalize, PiLp.smul_apply, Complex.real_smul, rawU,
        Fin.insertNth_apply_same, mul_one]
      rw [mul_div_cancel_left₀ _
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hrawU_ne j))))]
    have hum : TauCeti.ComplexProjectiveSpace.mk _ (u j) ∈
        (TauCeti.ComplexProjectiveSpace.affineChart (m j)).source := by
      rw [TauCeti.ComplexProjectiveSpace.affineChart_source,
        TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff, hratio (m j), Fin.insertNth_apply_same]
      exact one_ne_zero
    have hch : TauCeti.ComplexProjectiveSpace.affineChart (m j)
        (TauCeti.ComplexProjectiveSpace.mk _ (u j)) =
        TauCeti.ComplexProjectiveSpace.affineChart (m j) (f j) := by
      ext s; rw [TauCeti.ComplexProjectiveSpace.affineChart_apply, hratio,
        Fin.insertNth_apply_succAbove]
    exact ((TauCeti.ComplexProjectiveSpace.affineChart (m j)).left_inv hum).symm.trans
      (hch ▸ (TauCeti.ComplexProjectiveSpace.affineChart (m j)).left_inv hsrc)
  rw [upperFiberInvRaw_eq B r hr hdec k b f u hu]
  let km := combineChartIndex B r hr k m
  let zm := combineModel B r hr (bottAffineChart (B.truncate r hr) k b) zf
  let g : Fin h → ℂ := fun i ↦
    if hi : i.val < r then 1 else (‖rawU ⟨i.val - r, by omega⟩‖⁻¹ : ℂ)
  have hg : ∀ i : Fin h, g i ≠ 0 := fun i ↦ by
    by_cases hi : i.val < r
    · simp [g, hi]
    · simp only [g, hi, ↓reduceDIte]
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hrawU_ne _)))
  have hrel : combineRaw B r hr k (bottAffineChart (B.truncate r hr) k b) u =
      torusActionRaw B g (insertRaw B km zm) := by
    ext i t; rw [torusActionRaw_def]
    by_cases hi : i.val < r
    · rw [Finset.prod_eq_one fun l _ ↦ by
        by_cases hl : l.val < r
        · simp [g, hl]
        · rw [B.effExponent_eq_zero_of_ge i t l (by change i.val ≤ l.val; omega), zpow_zero],
        mul_one]
      simp only [combineRaw, hi, ↓reduceDIte, g, one_mul, insertRaw_def, km, combineChartIndex,
        zm, combineModel]; rfl
    · rw [Finset.prod_eq_one fun l _ ↦ by
        by_cases hl : l.val < r
        · simp [g, hl]
        · rw [effExponent_eq_zero_of_isUpperDecoupled hdec (by omega) (by omega) t, zpow_zero],
        mul_one]
      simp only [combineRaw, hi, ↓reduceDIte, g, u, NormedSpace.normalize, PiLp.smul_apply,
        Complex.real_smul, rawU, insertRaw_def, km, combineChartIndex, zm, combineModel,
        Complex.ofReal_inv]
      congr 1; exact insertNth_cast_eq (congr_arg B.fiberDim (upperIdx_sub_eq r hr hi))
        (m ⟨i.val - r, by omega⟩) (zf ⟨i.val - r, by omega⟩) t
  let w := combineRaw B r hr k (bottAffineChart (B.truncate r hr) k b) u
  have hw := combineRaw_ne_zero B r hr k (bottAffineChart (B.truncate r hr) k b) u
  let v := normalizeRaw B w hw
  have hns_ne : ∀ l : Fin h, (normScale B w l : ℂ) ≠ 0 := fun l ↦
    Complex.ofReal_ne_zero.mpr (ne_of_gt (normScale_pos B hw l))
  have hv_raw : (fun i t ↦ (v i).1 t) =
      torusActionRaw B (fun l ↦ (normScale B w l : ℂ) * g l) (insertRaw B km zm) := by
    ext i t; change (normalizeRaw B w hw i).1 t = _
    rw [normalizeRaw_apply, ← torusActionRaw_mul, ← hrel]
  have hgl_ne : ∀ l : Fin h, (normScale B w l : ℂ) * g l ≠ 0 :=
    fun l ↦ mul_ne_zero (hns_ne l) (hg l)
  have hv_nz : ∀ i : Fin h, (v i).1 (km i) ≠ 0 := fun i ↦ by
    have h := congr_fun (congr_fun hv_raw i) (km i)
    rw [h, torusActionRaw_def, insertRaw_self, mul_one]
    exact mul_ne_zero (hgl_ne i) (Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ (hgl_ne l))
  have hmem₁ : mk v ∈ (bottAffineChart B km).source := by
    rw [bottAffineChart_source, mk_mem_bottAffineOpen_iff]; exact hv_nz
  have hch : bottAffineChart B km (mk v) = zm := by
    rw [bottAffineChart_apply_mk km hv_nz, hv_raw, bottAffineCoordRaw_torusActionRaw B km hgl_ne]
    have hgc : gaugeCoeff B km (insertRaw B km zm) = fun _ ↦ 1 :=
      funext (gaugeCoeff_eq_one_of_eq_one B km fun l ↦ insertRaw_self B km zm l)
    ext i s; rw [bottAffineCoordRaw_def, hgc, torusActionRaw_one, insertRaw_succAbove]
  exact ((bottAffineChart B km).left_inv hmem₁).symm.trans (by rw [hch, bottAffineChart_symm_apply])

private lemma continuousOn_upperFiberInvRaw (hdec : B.IsUpperDecoupled r)
    (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1)) :
    ContinuousOn (fun p : GeneralizedBottManifold (B.truncate r hr) × UpperFiber B r hr ↦
        upperFiberInvRaw B r hr k p.1 p.2)
      (bottAffineOpen (B.truncate r hr) k ×ˢ univ) := by
  rintro ⟨b, f⟩ ⟨hb, _⟩
  choose m hm using fun j : Fin (h - r) ↦ TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen (f j)
  have hU_open : IsOpen (bottAffineOpen (B.truncate r hr) k ×ˢ Set.univ.pi
      (fun j ↦ TauCeti.ComplexProjectiveSpace.affineOpen (m j))) :=
    (isOpen_bottAffineOpen k).prod <| isOpen_set_pi Set.finite_univ fun j _ ↦
      TauCeti.ComplexProjectiveSpace.isOpen_affineOpen (m j)
  have hcont_at : ContinuousAt
      (fun p : GeneralizedBottManifold (B.truncate r hr) × UpperFiber B r hr ↦
        bottAffineParam B (combineChartIndex B r hr k m)
          (combineModel B r hr (bottAffineChart (B.truncate r hr) k p.1)
            (fun j ↦ TauCeti.ComplexProjectiveSpace.affineChart (m j) (p.2 j)))) (b, f) := by
    refine (continuous_bottAffineParam _).continuousAt.comp (continuousAt_pi.mpr fun i ↦ ?_)
    by_cases hi : i.val < r
    · simp only [combineModel, hi, ↓reduceDIte]
      have hsrc : (bottAffineChart (B.truncate r hr) k).source ∈ 𝓝 b := by
        rw [bottAffineChart_source]; exact (isOpen_bottAffineOpen k).mem_nhds hb
      exact (continuous_apply (⟨i.val, hi⟩ : Fin r)).continuousAt.comp
        (((bottAffineChart (B.truncate r hr) k).continuousOn.continuousAt hsrc).comp
          continuous_fst.continuousAt)
    · simp only [combineModel, hi, ↓reduceDIte]
      let j : Fin (h - r) := ⟨i.val - r, by omega⟩
      have hsrc : (TauCeti.ComplexProjectiveSpace.affineChart (m j)).source ∈ 𝓝 (f j) := by
        rw [TauCeti.ComplexProjectiveSpace.affineChart_source]
        exact (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen (m j)).mem_nhds (hm j)
      exact continuousAt_pi.mpr fun s ↦ (continuous_apply _).continuousAt.comp <|
        ((TauCeti.ComplexProjectiveSpace.affineChart (m j)).continuousOn.continuousAt hsrc).comp
          ((continuous_apply j).continuousAt.comp continuous_snd.continuousAt)
  exact (hcont_at.congr <| Filter.mem_of_superset (hU_open.mem_nhds ⟨hb, fun j _ ↦ hm j⟩)
    fun p hp ↦ (upperFiberInvRaw_eq_bottAffineParam B r hr hdec k m p.1
      (fun j ↦ hp.2 j (mem_univ j))).symm).continuousWithinAt

/-- Local trivialization of `UpperFiberBundle B r hr` over the affine open
`bottAffineOpen (B.truncate r hr) k` when `B.IsUpperDecoupled r`. -/
def upperFiberTrivialization (hdec : B.IsUpperDecoupled r)
    (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1)) :
    Trivialization (UpperFiber B r hr)
      (Bundle.TotalSpace.proj :
        Bundle.TotalSpace (UpperFiber B r hr) (UpperFiberBundle B r hr) →
          GeneralizedBottManifold (B.truncate r hr)) := by
  classical
  exact
    { toFun := fun x ↦ (x.1, upperFiberCoord B r hr hdec k x.2.1)
      invFun := fun p ↦ if hp : p.1 ∈ bottAffineOpen (B.truncate r hr) k then
          ⟨p.1, ⟨upperFiberInvRaw B r hr k p.1 p.2,
            truncateProj_upperFiberInvRaw B r hr k hp p.2⟩⟩
        else ⟨p.1, ⟨(truncateProj_surjective B r hr p.1).choose,
            (truncateProj_surjective B r hr p.1).choose_spec⟩⟩
      source := Bundle.TotalSpace.proj ⁻¹' bottAffineOpen (B.truncate r hr) k
      target := bottAffineOpen (B.truncate r hr) k ×ˢ univ
      map_source' := fun _ hx ↦ ⟨hx, mem_univ _⟩
      map_target' := fun _ hp ↦ by simp [hp.1]
      left_inv' := fun x hx ↦ by
        have hmem : x.1 ∈ bottAffineOpen (B.truncate r hr) k := hx
        rw [dite_eq_left_of_eq_true (eq_true hmem)]
        rcases x with ⟨b, ⟨q, rfl⟩⟩; congr 1; ext1
        exact upperFiberInvRaw_left_inv B r hr hdec k hmem
      right_inv' := fun ⟨b, f⟩ ⟨hb, _⟩ ↦ by
        dsimp only; rw [dite_eq_left_of_eq_true (eq_true hb)]
        exact Prod.ext rfl (upperFiberCoord_upperFiberInvRaw B r hr hdec k b f)
      continuousOn_toFun := ContinuousOn.prodMk
        (((continuous_truncateProj B r hr).comp
          (upperFiberTotalSpaceHomeomorph B r hr).symm.continuous).continuousOn.congr fun x _ ↦
            x.2.2.symm)
        ((continuousOn_upperFiberCoord B r hr hdec k).comp
          (upperFiberTotalSpaceHomeomorph B r hr).symm.continuous.continuousOn
          fun x hx ↦ by simpa [mem_preimage, x.2.2] using hx)
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_induced_rng.mpr <|
          (continuousOn_upperFiberInvRaw B r hr hdec k).domRestrict.congr fun ⟨p, hp⟩ ↦ ?_
        dsimp only [Function.comp_apply, Set.domRestrict_apply]
        rw [dite_eq_left_of_eq_true (eq_true hp.1)]
      open_source := by
        have heq : (Bundle.TotalSpace.proj ⁻¹' bottAffineOpen (B.truncate r hr) k :
            Set (Bundle.TotalSpace (UpperFiber B r hr) (UpperFiberBundle B r hr))) =
            (upperFiberTotalSpaceHomeomorph B r hr).symm ⁻¹'
              (truncateProj B r hr ⁻¹' bottAffineOpen (B.truncate r hr) k) := by
          ext x; simp [x.2.2]
        rw [heq]
        exact ((isOpen_bottAffineOpen k).preimage (continuous_truncateProj B r hr)).preimage
          (upperFiberTotalSpaceHomeomorph B r hr).symm.continuous
      open_target := (isOpen_bottAffineOpen k).prod isOpen_univ
      baseSet := bottAffineOpen (B.truncate r hr) k
      open_baseSet := isOpen_bottAffineOpen k
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ ↦ rfl }

@[simp, grind =]
theorem upperFiberTrivialization_baseSet (hdec : B.IsUpperDecoupled r)
    (k : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1)) :
    (upperFiberTrivialization B r hr hdec k).baseSet = bottAffineOpen (B.truncate r hr) k := by
  rfl

/-- Topological fiber bundle structure on `UpperFiberBundle B r hr` when `B.IsUpperDecoupled r`. -/
@[instance_reducible]
def upperFiberBundleInstance (hdec : B.IsUpperDecoupled r) :
    FiberBundle (UpperFiber B r hr) (UpperFiberBundle B r hr) where
  totalSpaceMk_isInducing' _ := ⟨by
    rw [instTopologicalSpaceTotalSpaceUpperFiberBundle, induced_compose]; rfl⟩
  trivializationAtlas' := range (upperFiberTrivialization B r hr hdec)
  trivializationAt' b :=
    upperFiberTrivialization B r hr hdec (exists_mem_bottAffineOpen b).choose
  mem_baseSet_trivializationAt' b := (exists_mem_bottAffineOpen b).choose_spec
  trivialization_mem_atlas' _ := mem_range_self _

private lemma upperFiberTrivialization_coordChange_eq (hdec : B.IsUpperDecoupled r)
    (k₁ k₂ : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    {b : GeneralizedBottManifold (B.truncate r hr)}
    (hb₁ : b ∈ bottAffineOpen (B.truncate r hr) k₁) (f : UpperFiber B r hr) :
    (upperFiberTrivialization B r hr hdec k₁).coordChange
      (upperFiberTrivialization B r hr hdec k₂) b f =
      upperFiberCoord B r hr hdec k₂ (upperFiberInvRaw B r hr k₁ b f) := by
  let _ := Classical.propDecidable
  have hinv : (upperFiberTrivialization B r hr hdec k₁).toOpenPartialHomeomorph.symm (b, f) =
      ⟨b, ⟨upperFiberInvRaw B r hr k₁ b f, truncateProj_upperFiberInvRaw B r hr k₁ hb₁ f⟩⟩ := by
    unfold upperFiberTrivialization; exact dite_eq_left_of_eq_true (eq_true hb₁)
  change (upperFiberTrivialization B r hr hdec k₂
    ((upperFiberTrivialization B r hr hdec k₁).toOpenPartialHomeomorph.symm (b, f))).2 = _
  rw [hinv]; rfl

private lemma upperFiberTrivialization_coordChange_apply (hdec : B.IsUpperDecoupled r)
    (k₁ k₂ : ∀ i : Fin r, Fin ((B.truncate r hr).fiberDim i + 1))
    {b : GeneralizedBottManifold (B.truncate r hr)}
    (hb₁ : b ∈ bottAffineOpen (B.truncate r hr) k₁)
    (hb₂ : b ∈ bottAffineOpen (B.truncate r hr) k₂)
    (f : UpperFiber B r hr) (j : Fin (h - r))
    {m : Fin (B.fiberDim (upperIdx r hr j) + 1)}
    (hm : f j ∈ TauCeti.ComplexProjectiveSpace.affineOpen m) :
    let e₁ := upperFiberTrivialization B r hr hdec k₁
    let e₂ := upperFiberTrivialization B r hr hdec k₂
    let g₁₂ := gaugeCoeff (B.truncate r hr) k₂
      (insertRaw (B.truncate r hr) k₁ (bottAffineChart (B.truncate r hr) k₁ b))
    let lam := fun t : Fin (B.fiberDim (upperIdx r hr j) + 1) ↦
      ∏ l : Fin r, g₁₂ l ^ B.effExponent (upperIdx r hr j) t (Fin.castLE hr l)
    e₁.coordChange e₂ b f j ∈ TauCeti.ComplexProjectiveSpace.affineOpen m ∧
      ∀ s : Fin (B.fiberDim (upperIdx r hr j)),
        TauCeti.ComplexProjectiveSpace.affineChart m (e₁.coordChange e₂ b f j) s =
          (lam (m.succAbove s) / lam m) * TauCeti.ComplexProjectiveSpace.affineChart m (f j) s := by
  intro e₁ e₂ g₁₂ lam
  rw [upperFiberTrivialization_coordChange_eq B r hr hdec k₁ k₂ hb₁ f]
  let u : ∀ j' : Fin (h - r),
      sphere (0 : EuclideanSpace ℂ (Fin (B.fiberDim (upperIdx r hr j') + 1))) 1 :=
    fun j' ↦ (TauCeti.ComplexProjectiveSpace.mk_surjective _ (f j')).choose
  have hu : ∀ j', TauCeti.ComplexProjectiveSpace.mk _ (u j') = f j' :=
    fun j' ↦ (TauCeti.ComplexProjectiveSpace.mk_surjective _ (f j')).choose_spec
  let z₁ := bottAffineChart (B.truncate r hr) k₁ b
  let w := combineRaw B r hr k₁ z₁ u; have hw := combineRaw_ne_zero B r hr k₁ z₁ u
  let v := normalizeRaw B w hw
  have hns_ne : ∀ l : Fin h, (normScale B w l : ℂ) ≠ 0 := fun l ↦
    Complex.ofReal_ne_zero.mpr (ne_of_gt (normScale_pos B hw l))
  have hb₂_raw : ∀ i : Fin r, insertRaw (B.truncate r hr) k₁ z₁ i (k₂ i) ≠ 0 := by
    have hsrc : b ∈ (bottAffineChart (B.truncate r hr) k₁).source := by
      rw [bottAffineChart_source]; exact hb₁
    have hparam : bottAffineParam (B.truncate r hr) k₁ z₁ = b := by
      rw [← bottAffineChart_symm_apply]; exact (bottAffineChart (B.truncate r hr) k₁).left_inv hsrc
    exact (bottAffineParam_mem_bottAffineOpen_iff k₁ k₂ z₁).mp (hparam.symm ▸ hb₂)
  have hlam_ne : ∀ t, lam t ≠ 0 := fun t ↦
    Finset.prod_ne_zero_iff.mpr fun l _ ↦
      zpow_ne_zero _ (gaugeCoeff_ne_zero (B.truncate r hr) k₂ hb₂_raw l)
  have hbase_raw := truncateSphere_normalizeRaw_combineRaw B r hr k₁ z₁ u
  have hv_nz₂ : ∀ i : Fin r, (truncateSphere B r hr v i).1 (k₂ i) ≠ 0 := fun i ↦ by
    have h := congr_fun (congr_fun hbase_raw i) (k₂ i)
    change (truncateSphere B r hr (normalizeRaw B (combineRaw B r hr k₁ z₁ u) hw) i).1 (k₂ i) ≠ 0
    rw [h, torusActionRaw_def]
    exact mul_ne_zero (mul_ne_zero (hns_ne _)
      (Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ (hns_ne _))) (hb₂_raw i)
  have hgc₂ : ∀ l : Fin r,
      gaugeCoeff (B.truncate r hr) k₂ (fun i t ↦ (truncateSphere B r hr v i).1 t) l =
        (normScale B w (Fin.castLE hr l) : ℂ)⁻¹ * g₁₂ l := fun l ↦ by
    change gaugeCoeff (B.truncate r hr) k₂
      (fun i t ↦ (truncateSphere B r hr (normalizeRaw B (combineRaw B r hr k₁ z₁ u) hw) i).1 t)
      l = _
    rw [hbase_raw]
    exact gaugeCoeff_torusActionRaw (B.truncate r hr) k₂ (fun i ↦ hns_ne (Fin.castLE hr i)) _ l
  have hcc_eq : upperFiberCoord B r hr hdec k₂ (upperFiberInvRaw B r hr k₁ b f) j =
      TauCeti.ComplexProjectiveSpace.mk _
        (TauCeti.sphereDirection (defaultUnitVec _) (upperFiberRawVec B r hr k₂ v j)) :=
    upperFiberCoord_mk B r hr hdec k₂ hv_nz₂ j
  rw [hcc_eq]; let idx := upperIdx r hr j
  have hvec_coord : ∀ t : Fin (B.fiberDim idx + 1),
      upperFiberRawVec B r hr k₂ v j t = (normScale B w idx : ℂ) * lam t * (u j).1 t := fun t ↦ by
    simp only [upperFiberRawVec, v, normalizeRaw_apply, torusActionRaw_def]
    rw [prod_effExponent_of_isUpperDecoupled hr hdec (fun l ↦ (normScale B w l : ℂ))
      (Nat.le_add_right r j.val) t]
    have hwu : w (upperIdx r hr j) t = (u j).1 t := combineRaw_upper B r hr k₁ z₁ u j t
    rw [hwu]
    have hprod : (∏ l : Fin r, gaugeCoeff (B.truncate r hr) k₂
          (fun i s ↦ (truncateSphere B r hr v i).1 s) l ^
            B.effExponent idx t (Fin.castLE hr l)) *
        (∏ l : Fin r, (normScale B w (Fin.castLE hr l) : ℂ) ^
          B.effExponent idx t (Fin.castLE hr l)) = lam t := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [← mul_zpow, hgc₂ l, mul_comm ((normScale B w _ : ℂ)⁻¹), mul_assoc,
        inv_mul_cancel₀ (hns_ne _), mul_one]
    rw [← mul_assoc, mul_left_comm _ (normScale B w idx : ℂ), mul_assoc (normScale B w idx : ℂ),
      hprod, mul_assoc]
  have hraw_ne := upperFiberRawVec_ne_zero B r hr k₂ hv_nz₂ j
  have hum_ne : (u j).1 m ≠ 0 :=
    (TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff m (u j)).mp (hu j ▸ hm)
  have hdir_val : ∀ t,
      (TauCeti.sphereDirection (defaultUnitVec _) (upperFiberRawVec B r hr k₂ v j)).1 t =
        (‖upperFiberRawVec B r hr k₂ v j‖⁻¹ : ℂ) * ((normScale B w idx : ℂ) * lam t * (u j).1 t) :=
    fun t ↦ by
      rw [TauCeti.coe_sphereDirection_of_ne_zero _ hraw_ne]
      simp only [NormedSpace.normalize, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_inv,
        hvec_coord t]
  have hraw_norm_ne : (‖upperFiberRawVec B r hr k₂ v j‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hraw_ne)
  have hnorm_inv_ne : (‖upperFiberRawVec B r hr k₂ v j‖⁻¹ : ℂ) ≠ 0 := inv_ne_zero hraw_norm_ne
  refine ⟨?_, fun s ↦ ?_⟩
  · rw [TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff, hdir_val m]
    exact mul_ne_zero hnorm_inv_ne (mul_ne_zero (mul_ne_zero (hns_ne idx) (hlam_ne m)) hum_ne)
  · simp only [TauCeti.ComplexProjectiveSpace.affineChart_apply, ← hu j,
      TauCeti.ComplexProjectiveSpace.ratio_mk, hdir_val]
    have hns_idx := hns_ne idx; have hlamm := hlam_ne m
    field_simp [hraw_norm_ne, hnorm_inv_ne, hns_idx, hlamm, hum_ne]

/-- When `B.IsUpperDecoupled r`, `UpperFiberBundle B r hr` is a holomorphic fiber bundle at every
regularity order `n : ℕ∞ω`. -/
theorem upperFiberContMDiffFiberBundle (hdec : B.IsUpperDecoupled r) (n : ℕ∞ω) :
    let _ := upperFiberBundleInstance B r hr hdec
    TauCeti.ContMDiffFiberBundle n (UpperFiber B r hr) (UpperFiberBundle B r hr)
      𝓘(ℂ, BottModelSpace (B.truncate r hr)) (UpperFiberModelWithCorners B r hr) := by
  let _ := upperFiberBundleInstance B r hr hdec
  refine ⟨fun e₁ e₂ he₁ he₂ ↦ ?_⟩
  obtain ⟨k₁, rfl⟩ := he₁.out; obtain ⟨k₂, rfl⟩ := he₂.out
  rintro ⟨b₀, f₀⟩ ⟨⟨hb₁, hb₂⟩, _⟩
  choose m hm using fun j : Fin (h - r) ↦
    TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen (f₀ j)
  let U : Set (GeneralizedBottManifold (B.truncate r hr) × UpperFiber B r hr) :=
    (bottAffineOpen (B.truncate r hr) k₁ ∩ bottAffineOpen (B.truncate r hr) k₂) ×ˢ
      Set.univ.pi (fun j ↦ TauCeti.ComplexProjectiveSpace.affineOpen (m j))
  have hU_open : IsOpen U := ((isOpen_bottAffineOpen k₁).inter (isOpen_bottAffineOpen k₂)).prod
    (isOpen_set_pi Set.finite_univ fun j _ ↦
      TauCeti.ComplexProjectiveSpace.isOpen_affineOpen (m j))
  have hmemU : (b₀, f₀) ∈ U := ⟨⟨hb₁, hb₂⟩, fun j _ ↦ hm j⟩
  let S : Set (BottModelSpace (B.truncate r hr)) :=
    bottAffineParam (B.truncate r hr) k₁ ⁻¹' bottAffineOpen (B.truncate r hr) k₂
  have hS_open : IsOpen S := (isOpen_bottAffineOpen k₂).preimage (continuous_bottAffineParam k₁)
  have hS_nz : ∀ z ∈ S, ∀ i : Fin r, insertRaw (B.truncate r hr) k₁ z i (k₂ i) ≠ 0 :=
    fun z hz ↦ (bottAffineParam_mem_bottAffineOpen_iff k₁ k₂ z).mp hz
  have hgc_diff := contDiffOn_gaugeCoeff (r := n) (B.truncate r hr) k₂ (fun i t ↦
    ((contDiff_apply ℂ (fun _ : Fin ((B.truncate r hr).fiberDim i + 1) ↦ ℂ) t).comp
      ((contDiff_const.finInsertNth (F := fun _ ↦ ℂ) (k₁ i) contDiff_id).comp
        (contDiff_apply ℂ _ i))).contDiffOn.congr fun z _ ↦
      congr_fun (insertRaw_def (B.truncate r hr) k₁ z i) t) hS_nz
  let z₀ := bottAffineChart (B.truncate r hr) k₁ b₀
  have hz₀ : z₀ ∈ S := by
    change bottAffineParam (B.truncate r hr) k₁ (bottAffineChart (B.truncate r hr) k₁ b₀) ∈
      bottAffineOpen (B.truncate r hr) k₂
    rw [← bottAffineChart_symm_apply,
      (bottAffineChart (B.truncate r hr) k₁).left_inv (by rwa [bottAffineChart_source])]
    exact hb₂
  have hcomp_coord : ∀ j : Fin (h - r),
      ContMDiffAt (𝓘(ℂ, BottModelSpace (B.truncate r hr)).prod (UpperFiberModelWithCorners B r hr))
        𝓘(ℂ, Fin (B.fiberDim (upperIdx r hr j)) → ℂ) n
        (fun p : GeneralizedBottManifold (B.truncate r hr) × UpperFiber B r hr ↦
          TauCeti.ComplexProjectiveSpace.affineChart (m j)
            ((upperFiberTrivialization B r hr hdec k₁).coordChange
              (upperFiberTrivialization B r hr hdec k₂) p.1 p.2 j)) (b₀, f₀) := fun j ↦ by
    let idx := upperIdx r hr j
    let lamFn : BottModelSpace (B.truncate r hr) → Fin (B.fiberDim idx + 1) → ℂ := fun z t ↦
      ∏ l : Fin r, gaugeCoeff (B.truncate r hr) k₂ (insertRaw (B.truncate r hr) k₁ z) l ^
        B.effExponent idx t (Fin.castLE hr l)
    have hlam_diff : ∀ t, ContDiffOn ℂ n (fun z ↦ lamFn z t) S := fun t ↦ contDiffOn_prod fun l _ ↦
      (hgc_diff l).zpow (Or.inl fun z hz ↦ gaugeCoeff_ne_zero _ k₂ (hS_nz z hz) l)
    have hlam_ne : ∀ z ∈ S, ∀ t, lamFn z t ≠ 0 := fun z hz t ↦ Finset.prod_ne_zero_iff.mpr fun l _ ↦
      zpow_ne_zero _ (gaugeCoeff_ne_zero _ k₂ (hS_nz z hz) l)
    let ratioFn : BottModelSpace (B.truncate r hr) → Fin (B.fiberDim idx) → ℂ :=
      fun z s ↦ lamFn z ((m j).succAbove s) / lamFn z (m j)
    have hchart_b := ((contMDiffOn_bottAffineChart k₁ n).contMDiffAt
      ((isOpen_bottAffineOpen k₁).mem_nhds hb₁)).comp (b₀, f₀)
      (contMDiffAt_fst (I := 𝓘(ℂ, BottModelSpace (B.truncate r hr)))
        (J := UpperFiberModelWithCorners B r hr))
    have hchart_f := ((TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart (m j) n).contMDiffAt
      ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen (m j)).mem_nhds (hm j))).comp (b₀, f₀)
      ((contMDiff_apply (Ii := fun j' : Fin (h - r) ↦
        𝓘(ℂ, Fin (B.fiberDim (upperIdx r hr j')) → ℂ)) (i := j) f₀).comp (b₀, f₀)
        (contMDiffAt_snd (I := 𝓘(ℂ, BottModelSpace (B.truncate r hr)))
          (J := UpperFiberModelWithCorners B r hr)))
    have hprod_at : ContMDiffAt
        (𝓘(ℂ, BottModelSpace (B.truncate r hr)).prod (UpperFiberModelWithCorners B r hr))
        𝓘(ℂ, Fin (B.fiberDim idx) → ℂ) n
        (fun p : GeneralizedBottManifold (B.truncate r hr) × UpperFiber B r hr ↦
          fun s ↦ ratioFn (bottAffineChart (B.truncate r hr) k₁ p.1) s *
            TauCeti.ComplexProjectiveSpace.affineChart (m j) (p.2 j) s) (b₀, f₀) :=
      contMDiffAt_pi_module_iff.mpr fun s ↦ ContMDiffAt.mul
        ((((hlam_diff _).div (hlam_diff _) fun z hz ↦ hlam_ne z hz (m j)).contDiffAt
          (hS_open.mem_nhds hz₀)).contMDiffAt.comp (b₀, f₀) hchart_b)
        (((contDiff_apply ℂ (fun _ : Fin (B.fiberDim idx) ↦ ℂ) s).contMDiff _).comp (b₀, f₀)
          hchart_f)
    exact hprod_at.congr_of_eventuallyEq <| Filter.mem_of_superset (hU_open.mem_nhds hmemU)
      fun p hp ↦ funext fun s ↦ (upperFiberTrivialization_coordChange_apply B r hr hdec k₁ k₂
        hp.1.1 hp.1.2 p.2 j (hp.2 j (mem_univ j))).2 s
  refine (contMDiffAt_pi_iff.mpr fun j ↦ ?_).contMDiffWithinAt
  exact ((TauCeti.ComplexProjectiveSpace.contMDiff_affineChart_symm (m j) n _).comp (b₀, f₀)
    (hcomp_coord j)).congr_of_eventuallyEq <| Filter.mem_of_superset (hU_open.mem_nhds hmemU)
      fun p hp ↦ ((TauCeti.ComplexProjectiveSpace.affineChart (m j)).left_inv <| by
        rw [TauCeti.ComplexProjectiveSpace.affineChart_source]
        exact (upperFiberTrivialization_coordChange_apply B r hr hdec k₁ k₂ hp.1.1 hp.1.2 p.2 j
          (hp.2 j (mem_univ j))).1).symm

/-- When `B.IsUpperDecoupled r`, `UpperFiberBundle B r hr` is a real $C^n$-smooth fiber bundle at
every regularity order `n : ℕ∞ω`. -/
theorem upperFiberContMDiffFiberBundle_real (hdec : B.IsUpperDecoupled r) (n : ℕ∞ω) :
    let _ := upperFiberBundleInstance B r hr hdec
    TauCeti.ContMDiffFiberBundle n (UpperFiber B r hr) (UpperFiberBundle B r hr)
      𝓘(ℝ, BottModelSpace (B.truncate r hr))
      ((UpperFiberModelWithCorners B r hr).restrictScalars ℝ) := by
  let _ := upperFiberBundleInstance B r hr hdec
  have hℂ := upperFiberContMDiffFiberBundle B r hr hdec n
  refine ⟨fun e₁ e₂ _ _ ↦ ?_⟩
  have h := (hℂ.contMDiffOn_coordChange e₁ e₂).restrictScalars ℝ
  rwa [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] at h

end UpperFiberBundle

end
end GeneralizedBottManifold

/-! ### Fiber-bundle scalar restriction and transport along model-fiber equivalences -/

section FiberTransport

/-- Restricting a complex `C^n` fiber bundle (with boundaryless models) to a real `C^n` fiber
bundle. -/
theorem contMDiffFiberBundle_restrictScalars {n : ℕ∞ω} {B F : Type*} {E : B → Type*}
    {EB EF HB HF : Type*} [NormedAddCommGroup EB] [NormedSpace ℂ EB]
    [NormedAddCommGroup EF] [NormedSpace ℂ EF] [TopologicalSpace HB] [TopologicalSpace HF]
    {IB : ModelWithCorners ℂ EB HB} {IF : ModelWithCorners ℂ EF HF}
    [IB.Boundaryless] [IF.Boundaryless]
    [TopologicalSpace B] [ChartedSpace HB B] [TopologicalSpace F] [ChartedSpace HF F]
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    (h : TauCeti.ContMDiffFiberBundle n F E IB IF) :
    TauCeti.ContMDiffFiberBundle n F E (IB.restrictScalars ℝ) (IF.restrictScalars ℝ) := by
  refine ⟨fun e₁ e₂ _ _ ↦ ?_⟩
  have h' := (h.contMDiffOn_coordChange e₁ e₂).restrictScalars ℝ
  rwa [ModelWithCorners.restrictScalars_prod] at h'

/-- Transport a trivialization along a homeomorphism of the model fiber and a fiber-preserving
homeomorphism of total spaces. -/
def trivializationTransport {B Z₁ Z₂ F₁ F₂ : Type*}
    [TopologicalSpace B] [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    [TopologicalSpace F₁] [TopologicalSpace F₂] {proj₁ : Z₁ → B} {proj₂ : Z₂ → B}
    (φ : Trivialization F₁ proj₁) (hTot : Z₂ ≃ₜ Z₁) (hproj : ∀ z, proj₁ (hTot z) = proj₂ z)
    (e : F₁ ≃ₜ F₂) : Trivialization F₂ proj₂ where
  toOpenPartialHomeomorph := (hTot.toOpenPartialHomeomorph.trans
    φ.toOpenPartialHomeomorph).transHomeomorph ((Homeomorph.refl B).prodCongr e)
  baseSet := φ.baseSet
  open_baseSet := φ.open_baseSet
  source_eq := by ext z; simp [φ.source_eq, hproj]
  target_eq := by ext ⟨b, y⟩; simp [OpenPartialHomeomorph.transHomeomorph_target, φ.target_eq]
  proj_toFun z hz := by
    have hz' : hTot z ∈ φ.source := by simpa [OpenPartialHomeomorph.trans_source] using hz
    change (φ.toOpenPartialHomeomorph (hTot z)).1 = proj₂ z; rw [φ.proj_toFun _ hz', hproj]

@[simp, grind =]
theorem trivializationTransport_baseSet {B Z₁ Z₂ F₁ F₂ : Type*}
    [TopologicalSpace B] [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    [TopologicalSpace F₁] [TopologicalSpace F₂] {proj₁ : Z₁ → B} {proj₂ : Z₂ → B}
    (φ : Trivialization F₁ proj₁) (hTot : Z₂ ≃ₜ Z₁) (hproj : ∀ z, proj₁ (hTot z) = proj₂ z)
    (e : F₁ ≃ₜ F₂) : (trivializationTransport φ hTot hproj e).baseSet = φ.baseSet := by rfl

theorem trivializationTransport_coordChange {B Z₁ Z₂ F₁ F₂ : Type*}
    [TopologicalSpace B] [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    [TopologicalSpace F₁] [TopologicalSpace F₂] {proj₁ : Z₁ → B} {proj₂ : Z₂ → B}
    (φ ψ : Trivialization F₁ proj₁) (hTot : Z₂ ≃ₜ Z₁) (hproj : ∀ z, proj₁ (hTot z) = proj₂ z)
    (e : F₁ ≃ₜ F₂) (b : B) (y : F₂) :
    (trivializationTransport φ hTot hproj e).coordChange
      (trivializationTransport ψ hTot hproj e) b y = e (φ.coordChange ψ b (e.symm y)) := by
  change e ((ψ.toOpenPartialHomeomorph
    (hTot (hTot.symm (φ.toOpenPartialHomeomorph.symm (b, e.symm y))))).2) = _
  rw [Homeomorph.apply_symm_apply]; rfl

/-- Transport a `FiberBundle F₁ E` structure to a `FiberBundle F₂ E` structure along a model-fiber
homeomorphism `e : F₁ ≃ₜ F₂` and a compatible total-space homeomorphism `hTot`. -/
@[instance_reducible]
def fiberBundleTransport {B F₁ F₂ : Type*} {E : B → Type*}
    [TopologicalSpace B] [TopologicalSpace F₁] [TopologicalSpace F₂]
    [TopologicalSpace (Bundle.TotalSpace F₁ E)] [TopologicalSpace (Bundle.TotalSpace F₂ E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F₁ E]
    (hTot : Bundle.TotalSpace F₂ E ≃ₜ Bundle.TotalSpace F₁ E)
    (hmk : ∀ (b : B) (v : E b), hTot ⟨b, v⟩ = ⟨b, v⟩) (e : F₁ ≃ₜ F₂) : FiberBundle F₂ E where
  totalSpaceMk_isInducing' b := by
    have hcomp : (hTot : Bundle.TotalSpace F₂ E → Bundle.TotalSpace F₁ E) ∘
        (@Bundle.TotalSpace.mk B F₂ E b) = @Bundle.TotalSpace.mk B F₁ E b := funext fun v ↦ hmk b v
    refine ⟨?_⟩; rw [hTot.isInducing.eq_induced, induced_compose, hcomp]
    exact (FiberBundle.totalSpaceMk_isInducing F₁ E b).eq_induced
  trivializationAtlas' := (fun φ : Trivialization F₁ (π F₁ E) ↦ trivializationTransport φ hTot
    (fun x ↦ congr_arg Bundle.TotalSpace.proj (hmk x.1 x.2)) e) ''
    FiberBundle.trivializationAtlas F₁ E
  trivializationAt' b := trivializationTransport (FiberBundle.trivializationAt F₁ E b) hTot
    (fun x ↦ congr_arg Bundle.TotalSpace.proj (hmk x.1 x.2)) e
  mem_baseSet_trivializationAt' b := FiberBundle.mem_baseSet_trivializationAt F₁ E b
  trivialization_mem_atlas' b :=
    ⟨FiberBundle.trivializationAt F₁ E b, FiberBundle.trivialization_mem_atlas F₁ E b, rfl⟩

/-- Transport a `TauCeti.ContMDiffFiberBundle n F₁ E IB IF₁` structure to model fiber `F₂` along
a `C^n`-diffeomorphism `e : F₁ ≃ₘ^n⟮IF₁, IF₂⟯ F₂`. -/
theorem contMDiffFiberBundleTransport {n : ℕ∞ω} {𝕜 B F₁ F₂ : Type*} {E : B → Type*}
    [NontriviallyNormedField 𝕜]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
    {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
    {EF₁ : Type*} [NormedAddCommGroup EF₁] [NormedSpace 𝕜 EF₁] {HF₁ : Type*} [TopologicalSpace HF₁]
    {IF₁ : ModelWithCorners 𝕜 EF₁ HF₁} [TopologicalSpace F₁] [ChartedSpace HF₁ F₁]
    {EF₂ : Type*} [NormedAddCommGroup EF₂] [NormedSpace 𝕜 EF₂] {HF₂ : Type*} [TopologicalSpace HF₂]
    {IF₂ : ModelWithCorners 𝕜 EF₂ HF₂} [TopologicalSpace F₂] [ChartedSpace HF₂ F₂]
    [TopologicalSpace (Bundle.TotalSpace F₁ E)] [TopologicalSpace (Bundle.TotalSpace F₂ E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F₁ E]
    [hFB : TauCeti.ContMDiffFiberBundle n F₁ E IB IF₁]
    (hTot : Bundle.TotalSpace F₂ E ≃ₜ Bundle.TotalSpace F₁ E)
    (hmk : ∀ (b : B) (v : E b), hTot ⟨b, v⟩ = ⟨b, v⟩) (e : F₁ ≃ₘ^n⟮IF₁, IF₂⟯ F₂) :
    let _ := fiberBundleTransport hTot hmk e.toHomeomorph
    TauCeti.ContMDiffFiberBundle n F₂ E IB IF₂ := by
  let _ := fiberBundleTransport hTot hmk e.toHomeomorph
  refine ⟨fun φ' ψ' hφ' hψ' ↦ ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := hφ'.out; obtain ⟨ψ, hψ, rfl⟩ := hψ'.out
  let _ : MemTrivializationAtlas φ := ⟨hφ⟩; let _ : MemTrivializationAtlas ψ := ⟨hψ⟩
  have hcomp : ContMDiffOn (IB.prod IF₂) IF₂ n
      (fun p : B × F₂ ↦ e (φ.coordChange ψ p.1 (e.symm p.2)))
      ((φ.baseSet ∩ ψ.baseSet) ×ˢ univ) :=
    e.contMDiff.comp_contMDiffOn <| (hFB.contMDiffOn_coordChange φ ψ).comp
      (contMDiffOn_fst.prodMk (e.symm.contMDiff.comp_contMDiffOn contMDiffOn_snd))
      fun ⟨_, _⟩ ⟨hb, _⟩ ↦ ⟨hb, mem_univ _⟩
  exact hcomp.congr fun ⟨b, y⟩ _ ↦ trivializationTransport_coordChange φ ψ hTot
    (fun x ↦ congr_arg Bundle.TotalSpace.proj (hmk x.1 x.2)) e.toHomeomorph b y

end FiberTransport

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness: every $2$-stage generalized Bott tower (in particular a twisted
Hirzebruch surface `twoStageBottTower 1 1 ... (fun _ ↦ 1)`) is upper-decoupled from stage `1`
onwards and therefore admits a holomorphic `ℂP¹`-bundle structure over `ℂP¹`. -/
theorem upperDecoupled_twoStageBottTower (n₀ n₁ : ℕ) (h₀ : 0 < n₀) (h₁ : 0 < n₁)
    (a : Fin n₁ → ℤ) :
    (GeneralizedBottTower.twoStageBottTower n₀ n₁ h₀ h₁ a).IsUpperDecoupled 1 := by
  intro i j k hi hk; fin_cases i
  · simp at hi
  · fin_cases k
    · simp at hk
    · exact GeneralizedBottTower.twoStageBottTower_exponent_one_one n₀ n₁ h₀ h₁ a j

end PaperLib.AlgebraicTopology
