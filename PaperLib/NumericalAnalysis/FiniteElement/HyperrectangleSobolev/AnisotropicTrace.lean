module

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.AnisotropicInverse
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.FacetGreen
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.PolyProjection
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.TensorPolyProjection

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Reference-Square Anisotropic Trace Error Bounds and Global Smooth Sobolev Density

Develops iterated weak coordinate derivatives `FiniteElement.wkpIterCoordDeriv` on
`TauCeti.Wkp volume U 2 m`, global `C^∞(ℝ²)` Sobolev density on `(0, 1)²` and on arbitrary
nondegenerate planar open rectangles `openBox a b`, affine scaling identities for
`wkpIterCoordDeriv`, a 1D higher-order endpoint trace inequality, and the three unit-square
anisotropic trace error estimates `(I1)`–`(I3)` for the `L²((0, 1)²)` orthogonal tensor-product
polynomial projection `FiniteElement.coordPolyProj` onto `ℚ_k`: function trace (`1 ≤ m ≤ k + 1`),
tangential derivative trace (`2 ≤ m ≤ k + 1`), and normal derivative trace (`2 ≤ m ≤ k + 1`).

## Main declarations
- `FiniteElement.wkpIterCoordDeriv`, `FiniteElement.wkpIterCoordDerivL`,
  `FiniteElement.wkpPartialDerivListL`, `FiniteElement.wkpIterCoordDeriv_eq_wkpPartialDerivList`,
  `FiniteElement.value_wkpIterCoordDeriv_ae_of_contDiffOn`,
  `FiniteElement.norm_value_zero_wkpIterCoordDeriv_pullback`
- `FiniteElement.exists_smooth_unitSquare_approximation`,
  `FiniteElement.exists_smooth_openBox_approximation`
- `FiniteElement.exists_unit_endpoint_sq_le_of_iteratedDeriv`,
  `FiniteElement.exists_unitSquare_coordPolyProj_trace_sq_le`,
  `FiniteElement.exists_unitSquare_coordPolyProj_tangentialDeriv_sq_le`,
  `FiniteElement.exists_unitSquare_coordPolyProj_normalDeriv_sq_le`
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace FiniteElement

/-! ### Part 1: Weak Iterated Coordinate Derivatives & Global Smooth Sobolev Density -/

section WeakIteratedDeriv

variable {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}

/-- Iterated weak coordinate partial derivative `∂_{dir}^r u ∈ W^{m, 2}(U)` of
  `u ∈ W^{m + r, 2}(U)`. -/
def wkpIterCoordDeriv (dir : Fin n) :
    (r m : ℕ) → TauCeti.Wkp volume U 2 (m + r) → TauCeti.Wkp volume U 2 m
  | 0, _, u => u
  | r + 1, m, u => wkpIterCoordDeriv dir r m (wkpPartialDeriv dir (m + r) u)

@[simp, grind =] theorem wkpIterCoordDeriv_zero (dir : Fin n) (m : ℕ)
    (u : TauCeti.Wkp volume U 2 m) : wkpIterCoordDeriv dir 0 m u = u := by rfl

@[simp, grind =] theorem wkpIterCoordDeriv_succ (dir : Fin n) (r m : ℕ)
    (u : TauCeti.Wkp volume U 2 (m + (r + 1))) :
    wkpIterCoordDeriv dir (r + 1) m u =
      wkpIterCoordDeriv dir r m (wkpPartialDeriv dir (m + r) u) := by rfl

@[simp, grind =] theorem wkpIterCoordDeriv_zero_val (dir : Fin n) :
    ∀ (r m : ℕ), wkpIterCoordDeriv dir r m (0 : TauCeti.Wkp volume U 2 (m + r)) = 0
  | 0, _ => rfl
  | r + 1, m => by rw [wkpIterCoordDeriv_succ, wkpPartialDeriv_zero, wkpIterCoordDeriv_zero_val]

@[grind =] theorem wkpIterCoordDeriv_add (dir : Fin n) :
    ∀ (r m : ℕ) (u₁ u₂ : TauCeti.Wkp volume U 2 (m + r)),
      wkpIterCoordDeriv dir r m (u₁ + u₂) =
        wkpIterCoordDeriv dir r m u₁ + wkpIterCoordDeriv dir r m u₂
  | 0, _, _, _ => rfl
  | r + 1, m, u₁, u₂ => by
      rw [wkpIterCoordDeriv_succ, wkpPartialDeriv_add, wkpIterCoordDeriv_add dir r m]; rfl

@[grind =] theorem wkpIterCoordDeriv_sub (dir : Fin n) :
    ∀ (r m : ℕ) (u₁ u₂ : TauCeti.Wkp volume U 2 (m + r)),
      wkpIterCoordDeriv dir r m (u₁ - u₂) =
        wkpIterCoordDeriv dir r m u₁ - wkpIterCoordDeriv dir r m u₂
  | 0, _, _, _ => rfl
  | r + 1, m, u₁, u₂ => by
      rw [wkpIterCoordDeriv_succ, wkpPartialDeriv_sub, wkpIterCoordDeriv_sub dir r m]; rfl

@[grind =] theorem wkpIterCoordDeriv_smul (dir : Fin n) :
    ∀ (r m : ℕ) (c : ℝ) (u : TauCeti.Wkp volume U 2 (m + r)),
      wkpIterCoordDeriv dir r m (c • u) = c • wkpIterCoordDeriv dir r m u
  | 0, _, _, _ => rfl
  | r + 1, m, c, u => by
      rw [wkpIterCoordDeriv_succ, wkpPartialDeriv_smul, wkpIterCoordDeriv_smul dir r m]; rfl

/-- Norm contractivity `‖wkpIterCoordDeriv dir r m u‖ ≤ ‖u‖`. -/
theorem norm_wkpIterCoordDeriv_le (dir : Fin n) :
    ∀ (r m : ℕ) (u : TauCeti.Wkp volume U 2 (m + r)), ‖wkpIterCoordDeriv dir r m u‖ ≤ ‖u‖
  | 0, _, _ => le_rfl
  | r + 1, m, u => (norm_wkpIterCoordDeriv_le dir r m _).trans (norm_wkpPartialDeriv_le dir _ u)

/-- Sobolev seminorm bound `|∂_{dir}^r u|_{H^k(U)} ≤ |u|_{H^{k + r}(U)}`. -/
theorem sobolevSeminorm_wkpIterCoordDeriv_le (dir : Fin n) :
    ∀ (r : ℕ) {k m : ℕ} (hkm : k ≤ m) (u : TauCeti.Wkp volume U 2 (m + r)),
      sobolevSeminorm U k m hkm (wkpIterCoordDeriv dir r m u) ≤
        sobolevSeminorm U (k + r) (m + r) (Nat.add_le_add_right hkm r) u
  | 0, _, _, _, _ => le_rfl
  | r + 1, _, _, hkm, u => (sobolevSeminorm_wkpIterCoordDeriv_le dir r hkm _).trans
      (sobolevSeminorm_wkpPartialDeriv_le dir (Nat.add_le_add_right hkm r) u)

/-- Continuous linear iterated weak coordinate derivative operator
  `W^{m + r, 2}(U) →L[ℝ] W^{m, 2}(U)`. -/
def wkpIterCoordDerivL (dir : Fin n) :
    (r m : ℕ) → TauCeti.Wkp volume U 2 (m + r) →L[ℝ] TauCeti.Wkp volume U 2 m
  | 0, _ => ContinuousLinearMap.id ℝ _
  | r + 1, m => (wkpIterCoordDerivL dir r m).comp (wkpPartialDerivL dir (m + r))

@[simp, grind =] theorem wkpIterCoordDerivL_apply (dir : Fin n) :
    ∀ (r m : ℕ) (u : TauCeti.Wkp volume U 2 (m + r)),
      wkpIterCoordDerivL dir r m u = wkpIterCoordDeriv dir r m u
  | 0, _, _ => rfl
  | r + 1, m, u => by
      rw [wkpIterCoordDerivL, ContinuousLinearMap.comp_apply, wkpPartialDerivL_apply,
        wkpIterCoordDerivL_apply dir r m, wkpIterCoordDeriv_succ]

/-- Continuous linear iterated weak coordinate derivative along an arbitrary list of
  directions. -/
def wkpPartialDerivListL :
    (dirs : List (Fin n)) → (m : ℕ) →
      TauCeti.Wkp volume U 2 (m + dirs.length) →L[ℝ] TauCeti.Wkp volume U 2 m
  | [], _ => ContinuousLinearMap.id ℝ _
  | i :: rest, m => (wkpPartialDerivListL rest m).comp (wkpPartialDerivL i (m + rest.length))

/-- Commutation of `wkpPartialDeriv` with `lowerOrderN`. -/
theorem lowerOrderN_wkpPartialDeriv (i : Fin n) {k m : ℕ} (hkm : k ≤ m)
    (u : TauCeti.Wkp volume U 2 (m + 1)) :
    lowerOrderN U hkm (wkpPartialDeriv i m u) =
      wkpPartialDeriv i k (lowerOrderN U (Nat.succ_le_succ hkm) u) := by
  rw [wkpPartialDeriv_def, wkpPartialDeriv_def]; exact lowerOrderN_wkpLineDeriv hkm u _

/-- Commutation of `wkpIterCoordDeriv` with `lowerOrderN`. -/
theorem lowerOrderN_wkpIterCoordDeriv (dir : Fin n) :
    ∀ (r : ℕ) {k m : ℕ} (hkm : k ≤ m) (u : TauCeti.Wkp volume U 2 (m + r)),
      lowerOrderN U hkm (wkpIterCoordDeriv dir r m u) =
        wkpIterCoordDeriv dir r k (lowerOrderN U (Nat.add_le_add_right hkm r) u)
  | 0, _, _, _, _ => rfl
  | r + 1, k, m, hkm, u => by
      rw [wkpIterCoordDeriv_succ, wkpIterCoordDeriv_succ,
        lowerOrderN_wkpIterCoordDeriv dir r hkm _,
        lowerOrderN_wkpPartialDeriv dir (Nat.add_le_add_right hkm r) u]

@[simp, grind =] theorem wkpPartialDerivListL_apply :
    ∀ (dirs : List (Fin n)) (m : ℕ) (u : TauCeti.Wkp volume U 2 (m + dirs.length)),
      wkpPartialDerivListL dirs m u = wkpPartialDerivList dirs m u
  | [], _, _ => by simp [wkpPartialDerivListL, wkpPartialDerivList_nil]
  | i :: rest, m, u => by
      rw [wkpPartialDerivListL, ContinuousLinearMap.comp_apply, wkpPartialDerivL_apply,
        wkpPartialDerivListL_apply rest m, wkpPartialDerivList_cons]

/-- Agreement between `wkpIterCoordDeriv dir r m` and `wkpPartialDerivList (List.replicate r
  dir) m`. -/
theorem wkpIterCoordDeriv_eq_wkpPartialDerivList (dir : Fin n) :
    ∀ (r m : ℕ) (u : TauCeti.Wkp volume U 2 (m + r)),
      wkpIterCoordDeriv dir r m u =
        wkpPartialDerivList (List.replicate r dir) m (lowerOrderN U (by simp) u)
  | 0, _, _ => by simp [wkpPartialDerivList_nil]
  | r + 1, m, u => by
      rw [wkpIterCoordDeriv_succ, wkpIterCoordDeriv_eq_wkpPartialDerivList dir r m _]
      simp only [List.replicate_succ, wkpPartialDerivList_cons]; congr 1
      exact lowerOrderN_wkpPartialDeriv dir (k := m + (List.replicate r dir).length) (by simp) u

/-- Compatibility of `lowerOrderN` with `smoothToWkp` on bounded open sets. -/
theorem lowerOrderN_smoothToWkp (hUb : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    {k m : ℕ} (hkm : k ≤ m) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    lowerOrderN U hkm (smoothToWkp U hUb m f hf) = smoothToWkp U hUb k f hf :=
  TauCeti.Wkp.ext k (Lp.ext (by rw [value_lowerOrderN]; exact
    (value_smoothToWkp_ae U hUb m f hf).trans (value_smoothToWkp_ae U hUb k f hf).symm))

end WeakIteratedDeriv

section WeakIteratedDeriv2D

private theorem contDiff_boxAffineMap {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    ContDiff ℝ (⊤ : ℕ∞) (boxAffineMap a b) :=
  (show (boxAffineMap a b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun x ↦ boxLinearEquiv hab x + WithLp.toLp 2 a from
    funext (boxAffineMap_eq_boxLinearEquiv_add hab)) ▸
    (boxLinearEquiv hab).contDiff.add contDiff_const

private theorem contDiff_boxAffineMapInv {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    ContDiff ℝ (⊤ : ℕ∞) (boxAffineMapInv hab) :=
  (show (boxAffineMapInv hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun y ↦ (boxLinearEquiv hab).symm (y - WithLp.toLp 2 a) from
    funext fun y ↦ by ext i; simp [boxAffineMapInv_apply, boxLinearEquiv_symm_apply]; ring) ▸
    (boxLinearEquiv hab).symm.contDiff.comp (contDiff_id.sub contDiff_const)

/-- Iterating `PaperLib.Analysis.PDE.partialDeriv dir` `r` times on `partialDeriv dir f` equals
  `iteratedCoordDeriv dir (r + 1) f`. -/
theorem iteratedCoordDeriv_partialDeriv_self (dir : Fin 2) :
    ∀ (r : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      iteratedCoordDeriv dir r (PaperLib.Analysis.PDE.partialDeriv dir f) =
        iteratedCoordDeriv dir (r + 1) f
  | 0, _ => by simp only [iteratedCoordDeriv_zero, iteratedCoordDeriv_succ]
  | r + 1, f => by
      rw [iteratedCoordDeriv_succ, iteratedCoordDeriv_partialDeriv_self dir r f,
        ← iteratedCoordDeriv_succ]

/-- Classical consistency of `wkpIterCoordDeriv` on `C^{m + r}(U)` representatives in `ℝ²`. -/
theorem value_wkpIterCoordDeriv_ae_of_contDiffOn {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (dir : Fin 2) :
    ∀ (r m : ℕ) (u : TauCeti.Wkp volume U 2 (m + r)) {f : EuclideanSpace ℝ (Fin 2) → ℝ},
      ContDiffOn ℝ (m + r) f U →
      (TauCeti.Wkp.value (m + r) u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict U] f →
      (TauCeti.Wkp.value m (wkpIterCoordDeriv dir r m u) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict U] iteratedCoordDeriv dir r f
  | 0, _, _, _, _, hu => by rw [wkpIterCoordDeriv_zero, iteratedCoordDeriv_zero]; exact hu
  | r + 1, m, u, f, hf, hu => by
      have hf' : ContDiffOn ℝ (((m + r : ℕ) : WithTop ℕ∞) + 1) f U := by
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hf
      have hd_ae := value_wkpPartialDeriv_ae_of_contDiffOn dir (m + r) u
        (by simpa only [Nat.cast_add, Nat.cast_one] using hf') hu
      have hd_cd : ContDiffOn ℝ (m + r) (PaperLib.Analysis.PDE.partialDeriv dir f) U := by
        simpa only [Nat.cast_add] using
          PaperLib.Analysis.PDE.ContDiffOn.partialDeriv hf'
            (m := ((m + r : ℕ) : WithTop ℕ∞)) U.isOpen le_rfl dir
      rw [wkpIterCoordDeriv_succ]
      refine (value_wkpIterCoordDeriv_ae_of_contDiffOn dir r m
        (wkpPartialDeriv dir (m + r) u) hd_cd hd_ae).trans (Eventually.of_forall fun x ↦ ?_)
      rw [iteratedCoordDeriv_partialDeriv_self]

/-- Compatibility of `wkpIterCoordDeriv` with `smoothToWkp` in `ℝ²`. -/
theorem wkpIterCoordDeriv_smoothToWkp {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hUb : IsBounded (U : Set (EuclideanSpace ℝ (Fin 2)))) (dir : Fin 2) (r m : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    wkpIterCoordDeriv dir r m (smoothToWkp U hUb (m + r) f hf) =
      smoothToWkp U hUb m (iteratedCoordDeriv dir r f) (contDiff_iteratedCoordDeriv dir r hf) :=
  TauCeti.Wkp.ext m (Lp.ext ((value_wkpIterCoordDeriv_ae_of_contDiffOn dir r m _
    ((hf.of_le (by simp)).contDiffOn) (value_smoothToWkp_ae U hUb (m + r) f hf)).trans
      (value_smoothToWkp_ae U hUb m _ _).symm))

/-- Classical consistency of `wkpPartialDerivList (d₁ :: List.replicate r d₂) 0` on
  `C^{1 + r}(U)` representatives in `ℝ²`. -/
theorem value_wkpPartialDerivList_head_replicate_ae_of_contDiffOn
    {U : Opens (EuclideanSpace ℝ (Fin 2))} (d₁ d₂ : Fin 2) (r : ℕ)
    (u : TauCeti.Wkp volume U 2 (0 + (d₁ :: List.replicate r d₂).length))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiffOn ℝ (0 + (d₁ :: List.replicate r d₂).length) f U)
    (hu : (TauCeti.Wkp.value (0 + (d₁ :: List.replicate r d₂).length) u :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict U] f) :
    (TauCeti.Wkp.value 0 (wkpPartialDerivList (d₁ :: List.replicate r d₂) 0 u) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict U]
      iteratedCoordDeriv d₂ r (PaperLib.Analysis.PDE.partialDeriv d₁ f) := by
  rw [wkpPartialDerivList_cons]
  have hlen : (List.replicate r d₂).length = r := List.length_replicate
  have hf1 : ContDiffOn ℝ (((0 + (List.replicate r d₂).length : ℕ) : WithTop ℕ∞) + 1) f U := by
    simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_assoc] using hf
  have hd_ae := value_wkpPartialDeriv_ae_of_contDiffOn d₁ (0 + (List.replicate r d₂).length) u
    (by simpa only [Nat.cast_add, Nat.cast_one] using hf1) hu
  have hd_cd : ContDiffOn ℝ (0 + r : ℕ) (PaperLib.Analysis.PDE.partialDeriv d₁ f) U := by
    simpa only [Nat.cast_add, Nat.cast_zero, hlen] using
      PaperLib.Analysis.PDE.ContDiffOn.partialDeriv hf1
        (m := ((0 + (List.replicate r d₂).length : ℕ) : WithTop ℕ∞)) U.isOpen le_rfl d₁
  set v := wkpPartialDeriv d₁ (0 + (List.replicate r d₂).length) u
  have hv_eq : wkpPartialDerivList (List.replicate r d₂) 0 v =
      wkpIterCoordDeriv d₂ r 0 (lowerOrderN U (k := 0 + r) (by simp [hlen]) v) := by
    have h := (wkpIterCoordDeriv_eq_wkpPartialDerivList d₂ r 0
      (lowerOrderN U (k := 0 + r) (by simp [hlen]) v)).symm
    have hlow : lowerOrderN U (k := 0 + (List.replicate r d₂).length) (by simp [hlen])
        (lowerOrderN U (k := 0 + r) (by simp [hlen]) v) = v :=
      TauCeti.Wkp.ext _ (by rw [value_lowerOrderN, value_lowerOrderN])
    rwa [hlow] at h
  rw [hv_eq]; exact value_wkpIterCoordDeriv_ae_of_contDiffOn d₂ r 0 _ hd_cd
    (by simpa only [value_lowerOrderN] using hd_ae)

/-- Directional chain rule for `iteratedCoordDeriv` under `boxAffineMap a b` in `ℝ²`. -/
theorem iteratedCoordDeriv_comp_boxAffineMap {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (dir : Fin 2) :
    ∀ (r : ℕ) {g : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      ∀ x : EuclideanSpace ℝ (Fin 2),
        iteratedCoordDeriv dir r (fun z ↦ g (boxAffineMap a b z)) x =
          (b dir - a dir) ^ r * iteratedCoordDeriv dir r g (boxAffineMap a b x)
  | 0, _, _, _ => by simp
  | r + 1, g, hg, x => by
      have hfun : iteratedCoordDeriv dir r (fun z ↦ g (boxAffineMap a b z)) =
          fun z ↦ (b dir - a dir) ^ r • iteratedCoordDeriv dir r g (boxAffineMap a b z) :=
        funext (iteratedCoordDeriv_comp_boxAffineMap hab dir r hg)
      have hgr_cd := contDiff_iteratedCoordDeriv dir r hg
      have hdiff : DifferentiableAt ℝ (fun z ↦ iteratedCoordDeriv dir r g (boxAffineMap a b z)) x :=
        ((hgr_cd.comp (contDiff_boxAffineMap hab)).differentiable (by simp)) x
      rw [iteratedCoordDeriv_succ, hfun, PaperLib.Analysis.PDE.partialDeriv_const_smul dir _ hdiff,
        partialDeriv_comp_boxAffineMap hab (hgr_cd.differentiable (by simp)) dir x,
        iteratedCoordDeriv_succ, smul_eq_mul, pow_succ']; ring

/-- Every nondegenerate open box `openBox a b` admits some aspect ratio `γ ≥ 1`. -/
theorem exists_hasBoundedAspectRatio_of_lt {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) : ∃ γ ≥ 1, HasBoundedAspectRatio a b γ := by
  refine ⟨max 1 (∑ i : Fin n, boxMeshSize a b / (b i - a i)), le_max_left _ _,
    hasBoundedAspectRatio_iff.mpr ⟨by positivity, hab, fun j ↦ ?_⟩⟩
  exact (div_le_iff₀ (sub_pos.mpr (hab j))).mp <|
    (Finset.single_le_sum (fun i _ ↦ div_nonneg (boxMeshSize_nonneg fun l ↦ (hab l).le)
      (sub_pos.mpr (hab i)).le) (Finset.mem_univ j)).trans (le_max_right _ _)

/-- Pullback existence along `boxAffineMap a b` without an explicit aspect-ratio hypothesis. -/
theorem exists_pullback_openBox_of_lt {n : ℕ} (hn : 0 < n) {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) (m : ℕ) (u : TauCeti.Wkp volume (openBox a b) 2 m) :
    ∃ w : TauCeti.Wkp volume (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) 2 m,
      (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
        (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ) : Set _)]
        (fun x ↦ TauCeti.Wkp.value m u (boxAffineMap a b x)) := by
  obtain ⟨_, _, hγ⟩ := exists_hasBoundedAspectRatio_of_lt hab
  obtain ⟨w, hw, -⟩ := exists_pullback_openBox hn hγ m u; exact ⟨w, hw⟩

private theorem norm_le_sqrt_mul_of_seminorms {n : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin n))} (m : ℕ) (x : TauCeti.Wkp volume U 2 m)
    (y : TauCeti.Wkp volume V 2 m) (coeff : Fin (m + 1) → ℝ) (hcoeff : ∀ k, 0 ≤ coeff k)
    (hstep : ∀ k : Fin (m + 1), sobolevSeminorm U k.1 m (Nat.le_of_lt_succ k.2) x ≤
      coeff k * sobolevSeminorm V k.1 m (Nat.le_of_lt_succ k.2) y) :
    ‖x‖ ≤ (√(∑ k : Fin (m + 1), (coeff k) ^ 2) + 1) * ‖y‖ := by
  set M : ℝ := ∑ k : Fin (m + 1), (coeff k) ^ 2
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by positivity) (norm_nonneg y)) ?_
  rw [norm_sq_eq_sum_sobolevSeminorm_sq U m x, mul_pow]
  calc ∑ k : Fin (m + 1), (sobolevSeminorm U k.1 m (Nat.le_of_lt_succ k.2) x) ^ 2
      ≤ ∑ k : Fin (m + 1), (coeff k) ^ 2 * ‖y‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          simpa only [mul_pow] using pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _)
            ((hstep k).trans (mul_le_mul_of_nonneg_left (sobolevSeminorm_le_norm _ _ m _ y)
              (hcoeff k))) 2
    _ = M * ‖y‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ (√M + 1) ^ 2 * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right
        (by nlinarith [Real.sq_sqrt hM0, Real.sqrt_nonneg M]) (sq_nonneg _)

/-- Uniform norm comparison `‖u‖ ≤ C * ‖w‖` for a Sobolev function `u` on `openBox a b` and its
  affine pullback `w` on `(0, 1)^n`. -/
theorem exists_norm_le_pullback_openBox {n : ℕ} (hn : 0 < n) {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) (m : ℕ) :
    ∃ C > 0, ∀ (u : TauCeti.Wkp volume (openBox a b) 2 m)
      (w : TauCeti.Wkp volume (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) 2 m),
      (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
        (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ) : Set _)]
        (fun x ↦ TauCeti.Wkp.value m u (boxAffineMap a b x)) →
      ‖u‖ ≤ C * ‖w‖ := by
  obtain ⟨γ, hγ1, hγ⟩ := exists_hasBoundedAspectRatio_of_lt hab
  let c : Fin (m + 1) → ℝ := fun k ↦
    (γ / boxMeshSize a b) ^ k.1 * (∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2)
  refine ⟨√(∑ k, (c k) ^ 2) + 1, by positivity, fun u w hw ↦ ?_⟩
  obtain ⟨w', hw', -, hrev⟩ := exists_pullback_openBox hn hγ m u
  have hww' : w = w' := TauCeti.Wkp.ext m (Lp.ext (hw.trans hw'.symm)); subst hww'
  exact norm_le_sqrt_mul_of_seminorms m u w c (fun _ ↦ mul_nonneg
    (pow_nonneg (div_nonneg (by linarith) (boxMeshSize_nonneg fun i ↦ (hab i).le)) _)
    (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hab i).le) _))
    fun k ↦ hrev k.1 (Nat.le_of_lt_succ k.2)

/-- Uniform forward pullback norm comparison `‖w‖ ≤ C * ‖u‖` for an affine pullback `w` on
  `(0, 1)^n` of `u` on `openBox a b`. -/
theorem exists_pullback_norm_le_openBox {n : ℕ} (hn : 0 < n) {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) (m : ℕ) :
    ∃ C > 0, ∀ (u : TauCeti.Wkp volume (openBox a b) 2 m)
      (w : TauCeti.Wkp volume (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) 2 m),
      (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
        (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ) : Set _)]
        (fun x ↦ TauCeti.Wkp.value m u (boxAffineMap a b x)) →
      ‖w‖ ≤ C * ‖u‖ := by
  obtain ⟨_, _, hγ⟩ := exists_hasBoundedAspectRatio_of_lt hab
  let c : Fin (m + 1) → ℝ := fun k ↦
    (boxMeshSize a b) ^ k.1 * (∏ i : Fin n, (b i - a i)) ^ (-(1 : ℝ) / 2)
  refine ⟨√(∑ k, (c k) ^ 2) + 1, by positivity, fun u w hw ↦ ?_⟩
  obtain ⟨w', hw', hfwd, -⟩ := exists_pullback_openBox hn hγ m u
  have hww' : w = w' := TauCeti.Wkp.ext m (Lp.ext (hw.trans hw'.symm)); subst hww'
  exact norm_le_sqrt_mul_of_seminorms m w u c
    (fun _ ↦ mul_nonneg (pow_nonneg (boxMeshSize_nonneg fun i ↦ (hab i).le) _)
      (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hab i).le) _))
    fun k ↦ hfwd k.1 (Nat.le_of_lt_succ k.2)

end WeakIteratedDeriv2D

section SmoothSobolevDensity

private abbrev unitSquareCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))

private abbrev unitSquareOpen : Opens (EuclideanSpace ℝ (Fin 2)) :=
  openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)

private def inwardDilation (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  unitSquareCenter + s • (x - unitSquareCenter)

private theorem closure_unitSquare_subset_box {s : ℝ} (hs1 : 0 < s) (hs2 : s < 1) :
    closure (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (openBox (fun _ : Fin 2 ↦ -((1 - s) / (2 * s)))
        (fun _ : Fin 2 ↦ 1 + (1 - s) / (2 * s)) : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hsub : closure (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹' Icc 0 1 :=
    closure_minimal (fun _ hx ↦ mem_iInter.mpr fun i ↦
      ⟨(mem_openBox_iff.mp hx i).1.le, (mem_openBox_iff.mp hx i).2.le⟩)
      (isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous)
  have hδ : 0 < (1 - s) / (2 * s) := div_pos (sub_pos.mpr hs2) (by linarith)
  exact fun x hx ↦ mem_openBox_iff.mpr fun i ↦
    ⟨by linarith [(mem_iInter.mp (hsub hx) i).1], by linarith [(mem_iInter.mp (hsub hx) i).2]⟩

private theorem mapsTo_inwardDilation_open {s : ℝ} (hs1 : 0 < s) (hs2 : s < 1) :
    MapsTo (inwardDilation s)
      (openBox (fun _ : Fin 2 ↦ -((1 - s) / (2 * s)))
        (fun _ : Fin 2 ↦ 1 + (1 - s) / (2 * s)) : Set (EuclideanSpace ℝ (Fin 2)))
      (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦
  mem_openBox_iff.mpr fun i ↦ by
    have hxi := mem_openBox_iff.mp hx i
    have hm1 := (by field_simp [hs1.ne'] : -(1 - s) / 2 = s * (-((1 - s) / (2 * s)))).trans_lt
      (mul_lt_mul_of_pos_left hxi.1 hs1)
    have hm2 := (mul_lt_mul_of_pos_left hxi.2 hs1).trans_eq
      (by field_simp [hs1.ne'] : s * (1 + (1 - s) / (2 * s)) = s + (1 - s) / 2)
    change 0 < (1 / 2 : ℝ) + s * (x i - 1 / 2) ∧ (1 / 2 : ℝ) + s * (x i - 1 / 2) < 1
    constructor <;> linarith

private theorem eLpNorm_comp_inwardDilation_le {G : Type*} [NormedAddCommGroup G]
    (H : EuclideanSpace ℝ (Fin 2) → G) {s : ℝ} (hs_half : 1 / 2 ≤ s) (hs_lt : s < 1) :
    eLpNorm (fun x ↦ H (inwardDilation s x)) 2 (volume.restrict (unitSquareOpen : Set _)) ≤
      ENNReal.ofReal 2 * eLpNorm H 2 (volume.restrict (unitSquareOpen : Set _)) := by
  have hs_pos : 0 < s := by linarith
  let e := boxLinearEquiv (a := (0 : Fin 2 → ℝ)) (b := fun _ ↦ s) (fun _ ↦ hs_pos)
  let b := (1 - s) • unitSquareCenter
  have heq_pt : ∀ x, e x + b = inwardDilation s x := fun x ↦ by
    ext i
    simp only [e, b, inwardDilation, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      boxLinearEquiv_apply, Pi.zero_apply, sub_zero]
    change s * x i + (1 - s) * (1 / 2 : ℝ) = 1 / 2 + s * (x i - 1 / 2)
    ring
  have hsub : (unitSquareOpen : Set _) ⊆
      e ⁻¹' ((fun y ↦ y + b) ⁻¹' (unitSquareOpen : Set _)) := fun x hx ↦ by
    change e x + b ∈ (unitSquareOpen : Set _); rw [heq_pt x]
    exact mapsTo_inwardDilation_open hs_pos hs_lt
      (closure_unitSquare_subset_box hs_pos hs_lt (subset_closure hx))
  have h1 : eLpNorm (fun x ↦ H (inwardDilation s x)) 2 (volume.restrict (unitSquareOpen : Set _)) ≤
      eLpNorm ((fun y ↦ H (y + b)) ∘ e) 2
        (volume.restrict (e ⁻¹' ((fun y ↦ y + b) ⁻¹' (unitSquareOpen : Set _)))) :=
    (show (fun x ↦ H (inwardDilation s x)) = (fun y ↦ H (y + b)) ∘ e from
      funext fun x ↦ by dsimp only [Function.comp_apply]; rw [heq_pt x]) ▸
      eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hsub)
  have h2 := Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage volume
    (fun y ↦ H (y + b)) e (2 : ℝ≥0∞) (s := (fun y ↦ y + b) ⁻¹' (unitSquareOpen : Set _))
  have h3 := (measurePreserving_add_right volume b).eLpNorm_comp_restrict_preimage
    (measurableEmbedding_addRight b) H (2 : ℝ≥0∞) (unitSquareOpen : Set _)
  have hdet : LinearMap.det ((e : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)).toLinearMap) = s ^ 2 := by
    simpa [e] using det_boxLinearEquiv (a := (0 : Fin 2 → ℝ)) (b := fun _ ↦ s) (fun _ ↦ hs_pos)
  have hhalf : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by simp
  have hfac : ENNReal.ofReal |(LinearMap.det ((e : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)).toLinearMap))⁻¹| ^ (1 / (2 : ℝ≥0∞)).toReal ≤ ENNReal.ofReal 2 := by
    rw [hdet, abs_of_pos (inv_pos.mpr (pow_pos hs_pos 2)), hhalf,
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (pow_nonneg hs_pos.le 2)) (by positivity),
      Real.inv_rpow (pow_nonneg hs_pos.le 2), ← Real.rpow_natCast s 2,
      ← Real.rpow_mul hs_pos.le, show (2 : ℕ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ (by positivity) (by linarith))
  refine h1.trans (h2.trans_le ?_)
  rw [show (fun y ↦ H (y + b)) = H ∘ fun x ↦ x + b from rfl, h3]
  exact mul_le_mul_of_nonneg_right hfac zero_le

private theorem tendsto_eLpNorm_inwardDilation_sub {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {H : EuclideanSpace ℝ (Fin 2) → G}
    (hH : MemLp H 2 (volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))))) :
    Tendsto (fun s ↦ eLpNorm (fun x ↦ H (inwardDilation s x) - H x) 2
        (volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2)))))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal ε₀ ≤ ε :=
    if htop : ε = ⊤ then ⟨1, zero_lt_one, htop ▸ le_top⟩
    else ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  have hHext := (memLp_indicator_iff_restrict
    unitSquareOpen.isOpen.measurableSet.nullMeasurableSet).mpr hH
  obtain ⟨Φ, hΦ_cpt, hΦ_err, hΦ_cont, -⟩ := hHext.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε₀ / 4)).ne'
  obtain ⟨η, _, hη⟩ := Metric.uniformContinuous_iff.mp
    (hΦ_cpt.uniformContinuous_of_continuous hΦ_cont) (ε₀ / 4) (by positivity)
  refine Filter.eventually_of_mem
    (Ico_mem_nhdsLT (max_lt (by norm_num : (1 / 2 : ℝ) < 1) (by linarith : 1 - η < 1)))
    fun s ⟨hs_low, hs_lt⟩ ↦ ?_
  have herr_Q : eLpNorm (H - Φ) 2 (volume.restrict (unitSquareOpen : Set _)) ≤
      ENNReal.ofReal (ε₀ / 4) := by
    rw [eLpNorm_congr_ae (show H - Φ =ᵐ[volume.restrict (unitSquareOpen : Set _)]
        (unitSquareOpen : Set _).indicator H - Φ by
      filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet] with x hx
      dsimp only [Pi.sub_apply]; simp [hx])]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hΦ_err
  have h1 : eLpNorm (fun x ↦ H (inwardDilation s x) - Φ (inwardDilation s x)) 2
      (volume.restrict (unitSquareOpen : Set _)) ≤ ENNReal.ofReal (ε₀ / 2) :=
    (eLpNorm_comp_inwardDilation_le (H - Φ) ((le_max_left _ _).trans hs_low) hs_lt).trans <|
      (mul_le_mul_of_nonneg_left herr_Q (by simp)).trans_eq
        (by rw [← ENNReal.ofReal_mul zero_le_two]; ring_nf)
  have h2 : eLpNorm (fun x ↦ Φ (inwardDilation s x) - Φ x) 2
      (volume.restrict (unitSquareOpen : Set _)) ≤ ENNReal.ofReal (ε₀ / 4) := by
    have hinw : Continuous (inwardDilation s) := continuous_const.add
      (((continuous_id (X := EuclideanSpace ℝ (Fin 2))).sub continuous_const).const_smul s)
    have hmeas : AEStronglyMeasurable (fun x ↦ Φ (inwardDilation s x) - Φ x)
        (volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ((hΦ_cont.comp hinw).sub hΦ_cont).aestronglyMeasurable
    have hbound : ∀ᵐ x ∂volume.restrict (unitSquareOpen : Set _),
        ‖Φ (inwardDilation s x) - Φ x‖ ≤ ε₀ / 4 := by
      filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet] with x hx
      have h0 := mem_openBox_iff.mp hx 0; have h1' := mem_openBox_iff.mp hx 1
      simp only [Pi.zero_apply, Pi.one_apply] at h0 h1'
      have hnorm : ‖x - unitSquareCenter‖ < 1 := by
        rw [EuclideanSpace.norm_eq]; exact (Real.sqrt_lt' one_pos).mpr
          (by simp [Fin.sum_univ_two]; nlinarith [h0.1, h0.2, h1'.1, h1'.2])
      have hdist : dist (inwardDilation s x) x < η := by
        rw [dist_eq_norm, show inwardDilation s x - x = (s - 1) • (x - unitSquareCenter) by
          dsimp only [inwardDilation]; module, norm_smul, Real.norm_eq_abs,
          abs_of_neg (sub_neg.mpr hs_lt)]
        have : 1 - η ≤ s := (le_max_right _ _).trans hs_low; nlinarith
      rw [← dist_eq_norm]; exact (hη hdist).le
    have hvol : volume (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
      rw [volume_openBox]; simp
    simpa [hvol] using eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hmeas hbound
  have h3 : eLpNorm (fun x ↦ Φ x - H x) 2 (volume.restrict (unitSquareOpen : Set _)) ≤
      ENNReal.ofReal (ε₀ / 4) := by
    simpa only [show (fun x ↦ Φ x - H x) = -(H - Φ) from funext fun _ ↦ by simp, eLpNorm_neg]
      using herr_Q
  rw [show (fun x ↦ H (inwardDilation s x) - H x) =
      (fun x ↦ H (inwardDilation s x) - Φ (inwardDilation s x)) +
        ((fun x ↦ Φ (inwardDilation s x) - Φ x) + (fun x ↦ Φ x - H x)) from
      funext fun x ↦ by dsimp only [Pi.add_apply]; abel]
  refine ((eLpNorm_add_le one_le_two).trans
    (add_le_add h1 ((eLpNorm_add_le one_le_two).trans (add_le_add h2 h3)))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (ENNReal.ofReal_le_ofReal (by ring_nf; rfl)).trans hε₀_le

private theorem exists_smooth_unitSquare_norm_sub_lt (m : ℕ)
    (u : TauCeti.Wkp volume unitSquareOpen 2 m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : TauCeti.Wkp volume unitSquareOpen 2 m) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      (TauCeti.Wkp.value m v : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2)))] f ∧
      ‖v - u‖ < ε := by
  obtain ⟨v₀, f₀, hf₀, hv₀_ae, hv₀_lim⟩ :=
    TauCeti.Wkp.exists_contDiffOn_approximation (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) m u
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv₀_lim (ε / 2) (half_pos hε)
  let w := v₀ N; let g := f₀ N
  have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g unitSquareOpen := hf₀ N
  have hw_ae := hv₀_ae N
  have hH_mem := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m w (hg_cd.of_le (by simp)) hw_ae
  let δ : ℝ := ε / (2 * ((m + 1 : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  have hev_all : ∀ᶠ s in 𝓝[<] (1 : ℝ), (1 / 2 ≤ s ∧ s < 1) ∧ ∀ k : Fin (m + 1),
      eLpNorm (fun x ↦ s ^ k.1 • iteratedFDeriv ℝ k.1 g (inwardDilation s x) -
        iteratedFDeriv ℝ k.1 g x) 2 (volume.restrict (unitSquareOpen : Set _)) ≤
      ENNReal.ofReal (δ / 2) := by
    refine Filter.Eventually.and (Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))
      (Filter.eventually_all.mpr fun k ↦ ?_)
    let H := iteratedFDeriv ℝ k.1 g; have hH := hH_mem k.1 (Nat.le_of_lt_succ k.2)
    have hpow : Tendsto (fun s : ℝ ↦ ENNReal.ofReal |s ^ k.1 - 1|) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def, Pi.sub_apply, one_pow, sub_self, abs_zero,
        ENNReal.ofReal_zero] using ((ENNReal.continuous_ofReal.comp
          ((continuous_pow k.1).sub (continuous_const (y := (1 : ℝ)))).abs).continuousWithinAt
            (s := Iio (1 : ℝ)) (x := 1)).tendsto
    have hbound : ∀ᶠ s in 𝓝[<] (1 : ℝ), eLpNorm (fun x ↦ s ^ k.1 • H (inwardDilation s x) - H x) 2
          (volume.restrict (unitSquareOpen : Set _)) ≤
        ENNReal.ofReal |s ^ k.1 - 1| * (ENNReal.ofReal 2 * eLpNorm H 2
          (volume.restrict (unitSquareOpen : Set _))) +
        eLpNorm (fun x ↦ H (inwardDilation s x) - H x) 2
          (volume.restrict (unitSquareOpen : Set _)) := by
      refine Filter.eventually_of_mem (Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))
        fun s ⟨hs_half, hs_lt⟩ ↦ ?_
      rw [show (fun x ↦ s ^ k.1 • H (inwardDilation s x) - H x) =
          (s ^ k.1 - 1) • (fun x ↦ H (inwardDilation s x)) +
            fun x ↦ H (inwardDilation s x) - H x from funext fun x ↦ by simp [sub_smul]]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
      gcongr; exact eLpNorm_comp_inwardDilation_le H hs_half hs_lt
    exact (ENNReal.tendsto_nhds_zero.mp (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa only [zero_mul, zero_add] using
        (ENNReal.Tendsto.mul_const hpow (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          hH.eLpNorm_lt_top.ne))).add (tendsto_eLpNorm_inwardDilation_sub hH))
      (Eventually.of_forall fun _ ↦ zero_le) hbound)) (ENNReal.ofReal (δ / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hδ_pos))
  obtain ⟨s, ⟨⟨hs_half, hs_lt⟩, hbounds⟩, -⟩ := (hev_all.and self_mem_nhdsWithin).exists
  let U := openBox (fun _ : Fin 2 ↦ -((1 - s) / (2 * s)))
    (fun _ : Fin 2 ↦ 1 + (1 - s) / (2 * s))
  obtain ⟨χ, hχ_cd, -, hχ_one, -, hχ_ts⟩ := (isBounded_openBox (0 : Fin 2 → ℝ)
    (1 : Fin 2 → ℝ)).isCompact_closure.exists_contDiff_cutoff_eventuallyEq_one
    U.isOpen (closure_unitSquare_subset_box (by linarith) hs_lt)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ χ x * g (inwardDilation s x)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := by
    have hT : ContDiff ℝ (⊤ : ℕ∞) (inwardDilation s) :=
      contDiff_const.add (((contDiff_id (𝕜 := ℝ)).sub contDiff_const).const_smul s)
    have hgT : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ g (inwardDilation s x)) (U : Set _) :=
      hg_cd.comp hT.contDiffOn (mapsTo_inwardDilation_open (by linarith) hs_lt)
    simpa only [f, smul_eq_mul] using
      hgT.contDiff_smul_of_tsupport_subset U.isOpen hχ_cd.contDiffOn hχ_ts
  let v := smoothToWkp unitSquareOpen (isBounded_openBox 0 1) m f hf_cd
  have hv_ae := value_smoothToWkp_ae unitSquareOpen (isBounded_openBox 0 1) m f hf_cd
  have hv_sub_ae : (TauCeti.Wkp.value m (v - w) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitSquareOpen : Set _)] (fun x ↦ f x - g x) := by
    rw [show TauCeti.Wkp.value m (v - w) = TauCeti.Wkp.value m v - TauCeti.Wkp.value m w by
      simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL m) v w]
    filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value m v) (TauCeti.Wkp.value m w),
      hv_ae, hw_ae] with x hx h1 h2; rw [hx, Pi.sub_apply, h1, h2]
  have hvw_norm : ‖v - w‖ < ε / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [norm_sq_eq_sum_sobolevSeminorm_sq unitSquareOpen m (v - w)]
    have hterm (k : Fin (m + 1)) :
        (sobolevSeminorm unitSquareOpen k.1 m (Nat.le_of_lt_succ k.2) (v - w)) ^ 2 < δ ^ 2 := by
      have hcongr : eLpNorm (iteratedFDeriv ℝ k.1 (fun y ↦ f y - g y)) 2
            (volume.restrict (unitSquareOpen : Set _)) =
          eLpNorm (fun y ↦ s ^ k.1 • iteratedFDeriv ℝ k.1 g (inwardDilation s y) -
            iteratedFDeriv ℝ k.1 g y) 2 (volume.restrict (unitSquareOpen : Set _)) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet] with x hx
        have hf_k : iteratedFDeriv ℝ k.1 f x =
            s ^ k.1 • iteratedFDeriv ℝ k.1 g (inwardDilation s x) := by
          rw [((by filter_upwards [hχ_one x (subset_closure hx)] with y hy; simp [f, hy] :
              f =ᶠ[𝓝 x] fun y ↦ g (inwardDilation s y)).iteratedFDeriv ℝ k.1).eq_of_nhds,
            show (fun y ↦ g (inwardDilation s y)) =
              fun y ↦ g (s • y + (1 - s) • unitSquareCenter) from funext fun y ↦ by
                dsimp only [inwardDilation]; congr 1; module,
            TauCeti.iteratedFDeriv_comp_const_smul_apply
              (fun z ↦ g (z + (1 - s) • unitSquareCenter)) s x k.1,
            iteratedFDeriv_comp_add_right]
          simp [show s • x + (1 - s) • unitSquareCenter = inwardDilation s x by
            dsimp only [inwardDilation]; module]
        rw [fun_iteratedFDeriv_sub_apply ((hf_cd.of_le (by simp)).contDiffAt)
            (((hg_cd.contDiffAt (unitSquareOpen.isOpen.mem_nhds hx)).of_le (by simp))), hf_k]
      rw [sobolevSeminorm_of_contDiffOn unitSquareOpen k.1 m _ (v - w)
        (((hf_cd.of_le (by simp)).contDiffOn).sub (hg_cd.of_le (by simp))) hv_sub_ae, lpNorm,
        hcongr]
      have hle_real : (eLpNorm (fun y ↦ s ^ k.1 • iteratedFDeriv ℝ k.1 g (inwardDilation s y) -
          iteratedFDeriv ℝ k.1 g y) 2 (volume.restrict (unitSquareOpen : Set _))).toReal ≤
          δ / 2 := by
        simpa [ENNReal.toReal_ofReal (half_pos hδ_pos).le] using
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbounds k))
      exact pow_lt_pow_left₀ (lt_of_le_of_lt hle_real (half_lt_self hδ_pos))
        ENNReal.toReal_nonneg two_ne_zero
    calc ∑ k : Fin (m + 1),
          (sobolevSeminorm unitSquareOpen k.1 m (Nat.le_of_lt_succ k.2) (v - w)) ^ 2
        < (m + 1 : ℝ) * δ ^ 2 :=
          (Finset.sum_lt_sum (fun k _ ↦ (hterm k).le) ⟨0, Finset.mem_univ 0, hterm 0⟩).trans_eq
            (by simp)
      _ ≤ ((m + 1 : ℝ) + 1) ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_right
          (by nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]) (sq_nonneg _)
      _ = (ε / 2) ^ 2 := by dsimp only [δ]; field_simp
  refine ⟨v, f, hf_cd, hv_ae, ?_⟩
  have hw_dist : ‖w - u‖ < ε / 2 := by simpa only [dist_eq_norm] using hN N le_rfl
  calc ‖v - u‖ = ‖(v - w) + (w - u)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖v - w‖ + ‖w - u‖ := norm_add_le _ _
    _ < ε := by linarith

/-- Global `C^∞(ℝ²)` Sobolev approximation on `(0, 1)²` in the full `W^{m, 2}` norm. -/
theorem exists_smooth_unitSquare_approximation (m : ℕ)
    (u : TauCeti.Wkp volume (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) 2 m) :
    ∃ (v : ℕ → TauCeti.Wkp volume (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) 2 m)
      (f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) ∧
      (∀ j, (TauCeti.Wkp.value m (v j) : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ))] f j) ∧
      Filter.Tendsto v Filter.atTop (nhds u) := by
  choose v f hf hae hlt using fun j : ℕ ↦
    exists_smooth_unitSquare_norm_sub_lt m u (Nat.one_div_pos_of_nat (n := j))
  exact ⟨v, f, hf, hae, tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ (hlt j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)⟩

private theorem ae_pullback_openBox {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : φ₁ =ᵐ[volume.restrict (openBox a b)] φ₂) :
    (fun x ↦ φ₁ (boxAffineMap a b x)) =ᵐ[volume.restrict (unitSquareOpen : Set _)]
      (fun x ↦ φ₂ (boxAffineMap a b x)) := by
  have hfun : ∀ x, boxLinearEquiv hab x + WithLp.toLp 2 a = boxAffineMap a b x := fun x ↦
    (boxAffineMap_eq_boxLinearEquiv_add hab x).symm
  have hqmp := qmp_affine_restrict (boxLinearEquiv hab) (WithLp.toLp 2 a) (U := unitSquareOpen)
    (V := openBox a b) (by rw [show (fun x ↦ boxLinearEquiv hab x + WithLp.toLp 2 a) =
      boxAffineMap a b from funext hfun, preimage_boxAffineMap_openBox hab])
  filter_upwards [hqmp.ae hφ] with x hx
  change φ₁ (boxLinearEquiv hab x + WithLp.toLp 2 a) =
    φ₂ (boxLinearEquiv hab x + WithLp.toLp 2 a) at hx
  rwa [hfun x] at hx

private theorem pullback_sub_ae {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (m : ℕ)
    {u₁ u₂ : TauCeti.Wkp volume (openBox a b) 2 m}
    {w₁ w₂ : TauCeti.Wkp volume unitSquareOpen 2 m}
    (h₁ : (TauCeti.Wkp.value m w₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitSquareOpen : Set _)]
      fun x ↦ TauCeti.Wkp.value m u₁ (boxAffineMap a b x))
    (h₂ : (TauCeti.Wkp.value m w₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitSquareOpen : Set _)]
      fun x ↦ TauCeti.Wkp.value m u₂ (boxAffineMap a b x)) :
    (TauCeti.Wkp.value m (w₁ - w₂) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitSquareOpen : Set _)]
      fun x ↦ TauCeti.Wkp.value m (u₁ - u₂) (boxAffineMap a b x) := by
  have hsub {U : Opens (EuclideanSpace ℝ (Fin 2))} (x₁ x₂ : TauCeti.Wkp volume U 2 m) :
      (TauCeti.Wkp.value m (x₁ - x₂) : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict U] fun x ↦ TauCeti.Wkp.value m x₁ x - TauCeti.Wkp.value m x₂ x :=
    (show TauCeti.Wkp.value m (x₁ - x₂) = TauCeti.Wkp.value m x₁ - TauCeti.Wkp.value m x₂ by
      simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL m) x₁ x₂) ▸
      Lp.coeFn_sub _ _
  filter_upwards [hsub w₁ w₂, h₁, h₂, ae_pullback_openBox hab (hsub u₁ u₂)] with x ha hb hc hd
  rw [ha, hb, hc, hd]

/-- Global `C^∞(ℝ²)` Sobolev approximation on any nondegenerate planar open rectangle
  `openBox a b` in the full `W^{m, 2}` norm. -/
theorem exists_smooth_openBox_approximation {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (m : ℕ)
    (u : TauCeti.Wkp volume (openBox a b) 2 m) :
    ∃ (v : ℕ → TauCeti.Wkp volume (openBox a b) 2 m)
      (g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (g j)) ∧
      (∀ j, (TauCeti.Wkp.value m (v j) : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (openBox a b)] g j) ∧
      Filter.Tendsto v Filter.atTop (nhds u) := by
  obtain ⟨w, hw⟩ := exists_pullback_openBox_of_lt two_pos hab m u
  obtain ⟨wseq, fseq, hfseq, hwseq_ae, hwseq_lim⟩ := exists_smooth_unitSquare_approximation m w
  obtain ⟨_, _, hnorm_le⟩ := exists_norm_le_pullback_openBox two_pos hab m
  let gseq := fun j y ↦ fseq j (boxAffineMapInv hab y)
  have hgseq : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (gseq j) := fun j ↦
    (hfseq j).comp (contDiff_boxAffineMapInv hab)
  let vseq := fun j ↦ smoothToWkp (openBox a b) (isBounded_openBox a b) m (gseq j) (hgseq j)
  have hvseq_ae : ∀ j, (TauCeti.Wkp.value m (vseq j) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox a b)] gseq j := fun j ↦
    value_smoothToWkp_ae (openBox a b) (isBounded_openBox a b) m (gseq j) (hgseq j)
  have hsub_ae (j : ℕ) : (TauCeti.Wkp.value m (wseq j - w) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _)]
      fun x ↦ TauCeti.Wkp.value m (vseq j - u) (boxAffineMap a b x) := by
    refine pullback_sub_ae hab m (u₁ := vseq j) (u₂ := u) (w₁ := wseq j) (w₂ := w) ?_ hw
    filter_upwards [hwseq_ae j, ae_pullback_openBox hab (hvseq_ae j)] with x h1 h2
    rw [h1, h2]; simp [gseq]
  refine ⟨vseq, gseq, hgseq, hvseq_ae, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (fun _ ↦ norm_nonneg _) (fun j ↦ hnorm_le (vseq j - u) (wseq j - w) (hsub_ae j))
    (by simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hwseq_lim)))⟩

private theorem norm_lp_sq_eq_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : Lp ℝ (2 : ℝ≥0∞) μ) {g : α → ℝ} (hg : (w : α → ℝ) =ᵐ[μ] g) :
    ‖w‖ ^ 2 = ∫ y, (g y) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (hg.mono fun y hy ↦ by
    dsimp only; rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

private theorem norm_value_smoothToWkp_sq {a b : Fin 2 → ℝ} (m : ℕ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ‖TauCeti.Wkp.value m (smoothToWkp (openBox a b) (isBounded_openBox a b) m g hg)‖ ^ 2 =
      ∫ y in (openBox a b : Set (EuclideanSpace ℝ (Fin 2))), (g y) ^ 2 :=
  norm_lp_sq_eq_of_ae _ (value_smoothToWkp_ae (openBox a b) (isBounded_openBox a b) m g hg)

/-- Anisotropic scaling identity for `‖TauCeti.Wkp.value 0 (wkpIterCoordDeriv dir r 0 ...)‖`
  under affine pullback along `boxAffineMap a b` in `ℝ²`. -/
theorem norm_value_zero_wkpIterCoordDeriv_pullback {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (dir : Fin 2) {r m : ℕ} (hr : r ≤ m) (u : TauCeti.Wkp volume (openBox a b) 2 m)
    (w : TauCeti.Wkp volume (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) 2 m)
    (hw : (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _)]
      fun x ↦ TauCeti.Wkp.value m u (boxAffineMap a b x)) :
    ‖TauCeti.Wkp.value 0 (wkpIterCoordDeriv dir r 0
        (lowerOrderN (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) (by omega) w))‖ =
      (b dir - a dir) ^ r * ((b 0 - a 0) * (b 1 - a 1)) ^ (-(1 / 2 : ℝ)) *
        ‖TauCeti.Wkp.value 0 (wkpIterCoordDeriv dir r 0
          (lowerOrderN (openBox a b) (by omega) u))‖ := by
  let Q := openBox a b; let Q₀ := openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)
  have hsmooth (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
      ‖TauCeti.Wkp.value 0 (wkpIterCoordDeriv dir r 0 (lowerOrderN Q₀ (by omega)
          (smoothToWkp Q₀ (isBounded_openBox 0 1) m (fun x ↦ g (boxAffineMap a b x))
            (hg.comp (contDiff_boxAffineMap hab)))))‖ =
        (b dir - a dir) ^ r * ((b 0 - a 0) * (b 1 - a 1)) ^ (-(1 / 2 : ℝ)) *
          ‖TauCeti.Wkp.value 0 (wkpIterCoordDeriv dir r 0
            (lowerOrderN Q (by omega) (smoothToWkp Q (isBounded_openBox a b) m g hg)))‖ := by
    have hJ : 0 < (b 0 - a 0) * (b 1 - a 1) :=
      mul_pos (sub_pos.mpr (hab 0)) (sub_pos.mpr (hab 1))
    refine (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (mul_nonneg
      (pow_nonneg (sub_pos.mpr (hab dir)).le r) (Real.rpow_nonneg hJ.le _))
      (norm_nonneg _)) two_ne_zero).mp ?_
    rw [lowerOrderN_smoothToWkp (isBounded_openBox 0 1), wkpIterCoordDeriv_smoothToWkp,
      lowerOrderN_smoothToWkp (isBounded_openBox a b), wkpIterCoordDeriv_smoothToWkp,
      mul_pow, mul_pow, norm_value_smoothToWkp_sq, norm_value_smoothToWkp_sq,
      setIntegral_openBox_eq_mul_zero_one hab (fun y ↦ (iteratedCoordDeriv dir r g y) ^ 2),
      Fin.prod_univ_two, ← Real.rpow_natCast (((b 0 - a 0) * (b 1 - a 1)) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul hJ.le, show (-(1 / 2 : ℝ) * (2 : ℕ)) = (-1 : ℝ) from by norm_num,
      Real.rpow_neg_one]
    simp_rw [iteratedCoordDeriv_comp_boxAffineMap hab dir r hg, mul_pow]
    rw [integral_const_mul, ← pow_mul]
    field_simp [(sub_pos.mpr (hab 0)).ne', (sub_pos.mpr (hab 1)).ne']
  obtain ⟨useq, gseq, hgseq, huseq_ae, huseq_lim⟩ := exists_smooth_openBox_approximation hab m u
  obtain ⟨_, _, hnorm_w⟩ := exists_pullback_norm_le_openBox two_pos hab m
  let wseq := fun j ↦ smoothToWkp Q₀ (isBounded_openBox 0 1) m
    (fun x ↦ gseq j (boxAffineMap a b x)) ((hgseq j).comp (contDiff_boxAffineMap hab))
  have hwseq_lim : Filter.Tendsto wseq Filter.atTop (nhds w) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦
      hnorm_w (useq j - u) (wseq j - w) (pullback_sub_ae hab m (by
        filter_upwards [value_smoothToWkp_ae Q₀ (isBounded_openBox 0 1) m _ _,
          ae_pullback_openBox hab (huseq_ae j)] with x h1 h2; rw [h1, h2]) hw))
      (by simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp huseq_lim)))
  let c : ℝ := (b dir - a dir) ^ r * ((b 0 - a 0) * (b 1 - a 1)) ^ (-(1 / 2 : ℝ))
  let L (U : Opens _) := (TauCeti.Wkp.valueL (mu := volume) (Omega := U) (p := 2) 0).comp
    ((wkpIterCoordDerivL dir r 0).comp (lowerOrderNL U (k := 0 + r) (m := m) (by omega)))
  have hL_eq {U : Opens _} (z : TauCeti.Wkp volume U 2 m) :
      L U z = TauCeti.Wkp.value 0 (wkpIterCoordDeriv dir r 0 (lowerOrderN U (by omega) z)) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.Wkp.valueL_apply, wkpIterCoordDerivL_apply, ← lowerOrderN_def]
  have hres := tendsto_nhds_unique (((L Q₀).continuous.norm.tendsto w).comp hwseq_lim)
    (((tendsto_const_nhds (x := c)).mul (((L Q).continuous.norm.tendsto u).comp huseq_lim)).congr
      fun j ↦ by
        dsimp only [Function.comp_apply]
        have hu_eq := TauCeti.Wkp.ext m (Lp.ext ((huseq_ae j).trans
          (value_smoothToWkp_ae Q (isBounded_openBox a b) m (gseq j) (hgseq j)).symm))
        rw [hL_eq (useq j), hL_eq (wseq j), hu_eq]
        exact (hsmooth (gseq j) (hgseq j)).symm)
  rw [hL_eq w, hL_eq u] at hres
  exact hres

end SmoothSobolevDensity

/-! ### Part 2: 1D Higher-Order Trace Lemma & Reference-Square Anisotropic Trace Bounds -/

section ReferenceSquareTrace

private theorem intUnitIoo_of_cont {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn g (Ioo (0 : ℝ) 1) volume :=
  (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private theorem intUnitIoo_sq {h : ℝ → ℝ} (hh : Continuous h) :
    IntegrableOn (fun s ↦ (h s) ^ 2) (Ioo (0 : ℝ) 1) volume := intUnitIoo_of_cont (hh.pow 2)

private theorem setIntegral_le_add_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {u f g : α → ℝ}
    (hu : IntegrableOn u s μ) (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (c₁ c₂ : ℝ) (hle : ∀ x ∈ s, u x ≤ c₁ * f x + c₂ * g x) :
    ∫ x in s, u x ∂μ ≤ c₁ * (∫ x in s, f x ∂μ) + c₂ * (∫ x in s, g x ∂μ) := by
  refine (setIntegral_mono_on hu ((hf.const_mul c₁).add (hg.const_mul c₂)) hs hle).trans_eq ?_
  change ∫ x in s, (c₁ * f x + c₂ * g x) ∂μ = _
  rw [integral_add (hf.const_mul c₁) (hg.const_mul c₂), integral_const_mul, integral_const_mul]

private theorem contDiff_sliceIntegral {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∫ t in Ioo (0 : ℝ) 1, F x t) :=
  contDiffOn_univ.mp (hF.contDiffOn.parametric_integral isOpen_univ isCompact_Icc
    Ioo_subset_Icc_self (by simp [Real.volume_Ioo]))

private theorem unit_endpoint_sq_le_h1 {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    (h 0) ^ 2 + (h 1) ^ 2 ≤
      4 * (∫ s in Ioo (0 : ℝ) 1, (h s) ^ 2) + 2 * (∫ s in Ioo (0 : ℝ) 1, (deriv h s) ^ 2) := by
  have hdh := hh.continuous_deriv (by simp)
  have hstep (c : ℝ) (hc : -1 ≤ c ∧ c ≤ 0) :
      (1 + c) * (h 1) ^ 2 - c * (h 0) ^ 2 ≤
        2 * (∫ s in Ioo (0 : ℝ) 1, (h s) ^ 2) + ∫ s in Ioo (0 : ℝ) 1, (deriv h s) ^ 2 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ (t + c) * (h t) ^ 2)
        ((h s) ^ 2 + 2 * (s + c) * h s * deriv h s) s := fun s _ ↦
      (((hasDerivAt_id s).add_const c).mul
        (((hh.differentiable (by simp) s).hasDerivAt).pow 2)).congr_deriv (by simp; ring)
    have hc_int : Continuous (fun s ↦ (h s) ^ 2 + 2 * (s + c) * h s * deriv h s) :=
      (hh.continuous.pow 2).add
        (((continuous_const.mul (continuous_id.add continuous_const)).mul hh.continuous).mul hdh)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_int.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hi
    rw [show (1 + c) * (h 1) ^ 2 - c * (h 0) ^ 2 =
        ∫ s in Ioo (0 : ℝ) 1, ((h s) ^ 2 + 2 * (s + c) * h s * deriv h s) by
      simpa [zero_add] using hi.symm]
    simpa only [one_mul] using setIntegral_le_add_const_mul measurableSet_Ioo
      (intUnitIoo_of_cont hc_int) (intUnitIoo_sq hh.continuous) (intUnitIoo_sq hdh) 2 1
      fun s ⟨hs0, hs1⟩ ↦ by
        have hpos : 0 ≤ (1 - (s + c)) * ((1 + (s + c)) * (h s) ^ 2) :=
          mul_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
        nlinarith [sq_nonneg ((s + c) * h s - deriv h s)]
  linarith [hstep 0 (by norm_num), hstep (-1) (by norm_num)]

/-- 1D higher-order endpoint trace bound on `(0, 1)` for `1 ≤ r`:
  `g(0)^2 + g(1)^2 ≤ C * (∫_{(0, 1)} g^2 + ∫_{(0, 1)} (g^(r))^2)`. -/
theorem exists_unit_endpoint_sq_le_of_iteratedDeriv (r : ℕ) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ (g : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g →
      (g 0) ^ 2 + (g 1) ^ 2 ≤
        C * ((∫ s in Ioo (0 : ℝ) 1, (g s) ^ 2) +
          (∫ s in Ioo (0 : ℝ) 1, (iteratedDeriv r g s) ^ 2)) := by
  obtain ⟨C₀, hC₀, hpoly⟩ := exists_intervalPoly_iteratedDeriv_sub_sq_le r
  let ev (t : ℝ) : intervalPolyLpSubmodule 0 1 (r - 1) →L[ℝ] ℝ :=
    ({ toFun := fun y ↦ ((intervalPolyLpEquiv zero_lt_one (r - 1)).symm y).1 t
       map_add' := fun y₁ y₂ ↦ by rw [map_add, Submodule.coe_add, Pi.add_apply]
       map_smul' := fun c y ↦ by
         rw [map_smul, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul] } :
      intervalPolyLpSubmodule 0 1 (r - 1) →ₗ[ℝ] ℝ).toContinuousLinearMap
  let Cfd : ℝ := ‖ev 0‖ ^ 2 + ‖ev 1‖ ^ 2
  refine ⟨12 * C₀ + 4 * Cfd * (1 + C₀) + 1, by positivity, fun g hg ↦ ?_⟩
  obtain ⟨p, -, hp⟩ := hpoly g hg
  have hp_cd : ContDiff ℝ (⊤ : ℕ∞) p.1 := contDiff_of_mem_intervalPolySubmodule p.2
  have h0 := hp 0 (Nat.zero_le r); simp only [iteratedDeriv_zero] at h0
  have h1 := hp 1 hr; simp only [iteratedDeriv_one] at h1
  have hep := unit_endpoint_sq_le_h1 (hg.sub hp_cd)
  simp_rw [show ∀ s, deriv (fun x ↦ g x - p.1 x) s = deriv g s - deriv p.1 s from fun s ↦
    ((hg.differentiable (by simp) s).hasDerivAt.sub
      (hp_cd.differentiable (by simp) s).hasDerivAt).deriv] at hep
  set yp := intervalPolyLpEquiv zero_lt_one (r - 1) p
  have hyp_norm : ‖yp‖ ^ 2 = ∫ s in Ioo (0 : ℝ) 1, (p.1 s) ^ 2 := by
    change ‖(yp : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo (0 : ℝ) 1)))‖ ^ 2 = _
    rw [intervalPolyLpEquiv_apply zero_lt_one (r - 1) p]
    exact norm_lp_sq_eq_of_ae _ (intervalPolyLpMap_coeFn_ae 0 1 (r - 1) p)
  have hev (t : ℝ) : (p.1 t) ^ 2 ≤ ‖ev t‖ ^ 2 * ‖yp‖ ^ 2 := by
    have hpt : p.1 t = ev t yp := by
      change p.1 t = ((intervalPolyLpEquiv zero_lt_one (r - 1)).symm yp).1 t
      rw [LinearEquiv.symm_apply_apply]
    rw [hpt, ← mul_pow, ← sq_abs (ev t yp)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using (ev t).le_opNorm yp) 2
  have hp_ep : (p.1 0) ^ 2 + (p.1 1) ^ 2 ≤ Cfd * ∫ s in Ioo (0 : ℝ) 1, (p.1 s) ^ 2 := by
    rw [← hyp_norm]; exact (add_le_add (hev 0) (hev 1)).trans_eq (by dsimp only [Cfd]; ring)
  have hp_l2 : ∫ s in Ioo (0 : ℝ) 1, (p.1 s) ^ 2 ≤
      2 * (∫ s in Ioo (0 : ℝ) 1, (g s) ^ 2) + 2 * (∫ s in Ioo (0 : ℝ) 1, (g s - p.1 s) ^ 2) :=
    setIntegral_le_add_const_mul measurableSet_Ioo (intUnitIoo_sq hp_cd.continuous)
      (intUnitIoo_sq hg.continuous) (intUnitIoo_sq (hg.continuous.sub hp_cd.continuous)) 2 2
      fun s _ ↦ by dsimp only [Pi.sub_apply]; nlinarith [sq_nonneg (g s + (g s - p.1 s))]
  set Ig := ∫ s in Ioo (0 : ℝ) 1, (g s) ^ 2
  set Ir := ∫ s in Ioo (0 : ℝ) 1, (iteratedDeriv r g s) ^ 2
  have hIg : 0 ≤ Ig := integral_nonneg fun _ ↦ sq_nonneg _
  have hIr : 0 ≤ Ir := integral_nonneg fun _ ↦ sq_nonneg _
  have hCfd : 0 ≤ Cfd := by positivity
  have hp_ep' := hp_ep.trans (mul_le_mul_of_nonneg_left (by linarith :
    ∫ s in Ioo (0 : ℝ) 1, (p.1 s) ^ 2 ≤ 2 * Ig + 2 * C₀ * Ir) hCfd)
  calc (g 0) ^ 2 + (g 1) ^ 2
      ≤ 2 * ((g 0 - p.1 0) ^ 2 + (g 1 - p.1 1) ^ 2) + 2 * ((p.1 0) ^ 2 + (p.1 1) ^ 2) := by
        nlinarith [sq_nonneg (2 * p.1 0 - g 0), sq_nonneg (2 * p.1 1 - g 1)]
    _ ≤ 2 * (6 * C₀ * Ir) + 2 * (Cfd * (2 * Ig + 2 * C₀ * Ir)) := by linarith
    _ ≤ (12 * C₀ + 4 * Cfd * (1 + C₀) + 1) * (Ig + Ir) := by
        nlinarith [mul_nonneg hCfd hC₀.le, mul_nonneg hC₀.le hIg,
          mul_nonneg (mul_nonneg hCfd hC₀.le) hIg, mul_nonneg hCfd hIr]

private abbrev unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set (EuclideanSpace ℝ (Fin 2)))

private def pairToEuclid2 (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p.1, p.2]

private theorem contDiff_pairToEuclid2 : ContDiff ℝ (⊤ : ℕ∞) pairToEuclid2 := by
  rw [show pairToEuclid2 = fun p : ℝ × ℝ ↦ p.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      p.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from funext fun p ↦ by
    ext i; fin_cases i <;> simp [pairToEuclid2]]
  exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

private def dirSliceBase (dir : Fin 2) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if dir = 0 then WithLp.toLp 2 ![0, s] else WithLp.toLp 2 ![s, 0]

private theorem setIntegral_unitSquare_eq_dir_slice (dir : Fin 2)
    {G : EuclideanSpace ℝ (Fin 2) → ℝ} (hG : Continuous G) :
    ∫ x in unitSquare, G x =
      ∫ s in Ioo (0 : ℝ) 1, ∫ t in Ioo (0 : ℝ) 1, G (coordUpdate dir (dirSliceBase dir s) t) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv).trans
      MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e.symm volume volume :=
    ((PiLp.volume_preserving_ofLp (Fin 2)).trans (volume_preserving_finTwoArrow ℝ)).symm e
  have hpre : e.symm ⁻¹' unitSquare = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    ext ⟨s, t⟩; simp [unitSquare, mem_openBox_iff, Fin.forall_fin_two]; rfl
  have hint {H : ℝ × ℝ → ℝ} (hH : Continuous H) :
      IntegrableOn H (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (volume.prod volume) :=
    (hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [show ∫ x in unitSquare, G x =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, G (pairToEuclid2 p) ∂(volume.prod volume) by
    rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding G, hpre]; rfl]
  rcases (by fin_cases dir <;> simp : dir = 0 ∨ dir = 1) with rfl | rfl
  · rw [← setIntegral_prod_swap (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1)
        (fun p : ℝ × ℝ ↦ G (pairToEuclid2 p)) (μ := volume) (ν := volume),
      setIntegral_prod (fun p : ℝ × ℝ ↦ G (pairToEuclid2 p.swap))
        (hint (hG.comp (contDiff_pairToEuclid2.continuous.comp continuous_swap)))]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ setIntegral_congr_fun
      measurableSet_Ioo fun t _ ↦ by
        congr 1; ext j; fin_cases j <;> simp [dirSliceBase, coordUpdate_def, pairToEuclid2]
  · rw [setIntegral_prod (fun p : ℝ × ℝ ↦ G (pairToEuclid2 p))
        (hint (hG.comp contDiff_pairToEuclid2.continuous))]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ setIntegral_congr_fun
      measurableSet_Ioo fun t _ ↦ by
        congr 1; ext j; fin_cases j <;> simp [dirSliceBase, coordUpdate_def, pairToEuclid2]

private theorem intUnitSlice_sq (dir : Fin 2) {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    IntegrableOn (fun s ↦ ∫ t in Ioo (0 : ℝ) 1,
      (H (coordUpdate dir (dirSliceBase dir s) t)) ^ 2) (Ioo (0 : ℝ) 1) volume := by
  have hbase : ContDiff ℝ (⊤ : ℕ∞) (dirSliceBase dir) := by
    rcases (by fin_cases dir <;> simp : dir = 0 ∨ dir = 1) with rfl | rfl
    · exact contDiff_pairToEuclid2.comp (contDiff_const.prodMk contDiff_id)
    · exact contDiff_pairToEuclid2.comp (contDiff_id.prodMk contDiff_const)
  exact intUnitIoo_of_cont (contDiff_sliceIntegral
    (F := fun s t ↦ (H (coordUpdate dir (dirSliceBase dir s) t)) ^ 2)
    ((hH.comp ((contDiff_coordUpdate dir).comp
      ((hbase.comp contDiff_fst).prodMk contDiff_snd))).pow 2)).continuous

private theorem setIntegral_unitSquare_le_of_slice_le (dir : Fin 2) {C : ℝ}
    {L R : EuclideanSpace ℝ (Fin 2) → ℝ} (hL_cd : ContDiff ℝ (⊤ : ℕ∞) L)
    (hR_cd : ContDiff ℝ (⊤ : ℕ∞) R)
    (hslice : ∀ s ∈ Ioo (0 : ℝ) 1,
      ∫ t in Ioo (0 : ℝ) 1, (L (coordUpdate dir (dirSliceBase dir s) t)) ^ 2 ≤
        C * ∫ t in Ioo (0 : ℝ) 1, (R (coordUpdate dir (dirSliceBase dir s) t)) ^ 2) :
    ∫ x in unitSquare, (L x) ^ 2 ≤ C * ∫ x in unitSquare, (R x) ^ 2 := by
  have hL := setIntegral_unitSquare_eq_dir_slice dir (hL_cd.continuous.pow 2)
  have hR := setIntegral_unitSquare_eq_dir_slice dir (hR_cd.continuous.pow 2)
  dsimp only [Pi.pow_apply] at hL hR
  rw [hL, hR, ← integral_const_mul]
  exact setIntegral_mono_on (intUnitSlice_sq dir hL_cd) ((intUnitSlice_sq dir hR_cd).const_mul C)
    measurableSet_Ioo hslice

private theorem contDiff_sliceFun (dir : Fin 2) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ g (coordUpdate dir x t)) :=
  hg.comp ((contDiff_coordUpdate dir).comp (contDiff_const.prodMk contDiff_id))

private theorem iteratedDeriv_slice_eq (dir : Fin 2) (r : ℕ) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    iteratedDeriv r (fun τ ↦ g (coordUpdate dir x τ)) t =
      iteratedCoordDeriv dir r g (coordUpdate dir x t) := by
  rw [iteratedCoordDeriv_eq_iteratedDeriv_coordUpdate dir r hg (coordUpdate dir x t),
    coordUpdate_apply_same]; simp_rw [coordUpdate_idem]

private theorem norm_boxSideTrace_smoothToWkp_sq {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (dir : Fin 2) (upper : Bool) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ‖boxSideTrace hab dir upper
        (smoothToWkp (openBox a b) (isBounded_openBox a b) 1 g hg)‖ ^ 2 =
      ∫ t in Ioo (a dir) (b dir), (g (boxSideEmbed a b dir upper t)) ^ 2 := by
  have hv : TauCeti.W1p.value (smoothToWkp (openBox a b) (isBounded_openBox a b) 1 g hg)
      =ᵐ[volume.restrict (openBox a b)] g := by
    rw [← TauCeti.Wkp.value_one]; exact value_smoothToWkp_ae _ (isBounded_openBox a b) 1 g hg
  exact norm_lp_sq_eq_of_ae _
    (boxSideTrace_ae_eq_of_continuousOn hab dir upper hg.continuous.continuousOn hv)

private theorem setIntegral_boxSideEmbed_zero_one_sq_le (dir : Fin 2) (upper : Bool)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∫ t in Ioo (0 : ℝ) 1, (g (boxSideEmbed 0 1 dir upper t)) ^ 2 ≤
      2 * (∫ x in unitSquare, (g x) ^ 2) +
        (∫ x in unitSquare, (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) g x) ^ 2) := by
  have htr := norm_boxSideTrace_sq_le_scaled (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ))
    (fun _ ↦ zero_lt_one) dir upper (smoothToWkp unitSquareOpen (isBounded_openBox 0 1) 1 g hg)
  have hd_sq : ‖TauCeti.Wkp.value 0 (wkpPartialDeriv (finTwoOther dir) 0
      (smoothToWkp unitSquareOpen (isBounded_openBox 0 1) 1 g hg))‖ ^ 2 =
      ∫ x in unitSquare, (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) g x) ^ 2 := by
    rw [wkpPartialDeriv_smoothToWkp, norm_value_smoothToWkp_sq]
  simp only [Pi.zero_apply, Pi.one_apply, sub_zero, inv_one, mul_one, one_mul] at htr
  rwa [norm_boxSideTrace_smoothToWkp_sq (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ))
    (fun _ ↦ zero_lt_one), norm_value_smoothToWkp_sq, hd_sq] at htr

private abbrev sqProj (k : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  (coordPolyProj (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ)) (fun _ ↦ zero_lt_one)
    (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ))
      (isBounded_openBox 0 1) 0 f hf))).1

private theorem contDiff_sqProj (k : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (sqProj k f hf) :=
  contDiff_of_mem_coordPolySubmodule (coordPolyProj _ _ _).2

private theorem unitSquare_partialDeriv_sub_le (k m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ (dir : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      ∫ x in unitSquare,
          (PaperLib.Analysis.PDE.partialDeriv dir (fun y ↦ f y - sqProj k f hf y) x) ^ 2 ≤
        C * ((∫ x in unitSquare, (iteratedCoordDeriv dir m f x) ^ 2) +
          (∫ x in unitSquare, (iteratedCoordDeriv (finTwoOther dir) (m - 1)
            (PaperLib.Analysis.PDE.partialDeriv dir f) x) ^ 2)) := by
  obtain ⟨C0, hC0, hd0⟩ :=
    exists_unitSquare_partialDeriv_sub_coordPolyProj_sq_le k m hm1 hmk (dir := 1) (other := 0)
      (by decide)
  obtain ⟨C1, _, hd1⟩ :=
    exists_unitSquare_partialDeriv_sub_coordPolyProj_sq_le k m hm1 hmk (dir := 0) (other := 1)
      (by decide)
  refine ⟨max C0 C1, lt_max_of_lt_left hC0, fun dir f hf ↦ ?_⟩
  rcases (by fin_cases dir <;> simp : dir = 0 ∨ dir = 1) with rfl | rfl
  · dsimp only [unitSquare]; simp only [finTwoOther_zero]
    exact (hd0 f hf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))
  · dsimp only [unitSquare]; simp only [finTwoOther_one]
    exact (hd1 f hf).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))

private theorem unitSquare_mixedDeriv_sub_le (k m : ℕ) (hm2 : 2 ≤ m) (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ (dir : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      ∫ x in unitSquare, (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir)
          (PaperLib.Analysis.PDE.partialDeriv dir (fun y ↦ f y - sqProj k f hf y)) x) ^ 2 ≤
        C * ((∫ x in unitSquare, (iteratedCoordDeriv dir (m - 1)
            (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) f) x) ^ 2) +
          (∫ x in unitSquare, (iteratedCoordDeriv (finTwoOther dir) (m - 1)
            (PaperLib.Analysis.PDE.partialDeriv dir f) x) ^ 2)) := by
  obtain ⟨C0, hC0, hm0⟩ :=
    exists_unitSquare_mixedDeriv_sub_coordPolyProj_sq_le k m hm2 hmk (dir := 0) (other := 1)
      (by decide)
  obtain ⟨C1, _, hm1⟩ :=
    exists_unitSquare_mixedDeriv_sub_coordPolyProj_sq_le k m hm2 hmk (dir := 1) (other := 0)
      (by decide)
  refine ⟨max C0 C1, lt_max_of_lt_left hC0, fun dir f hf ↦ ?_⟩
  rcases (by fin_cases dir <;> simp : dir = 0 ∨ dir = 1) with rfl | rfl
  · dsimp only [unitSquare]; simp only [finTwoOther_zero]
    exact (hm0 f hf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))
  · dsimp only [unitSquare]; simp only [finTwoOther_one]
    exact (hm1 f hf).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))

/-- Reference-square `(I1)` trace error bound (`1 ≤ m ≤ k + 1`):
  `∫_{(0, 1)} |f - Π_k f|^2 ≤ C * (∫_{Q₀} (∂_j^m f)^2 + ∫_{Q₀} (∂_i^m f)^2 +
    ∫_{Q₀} (∂_i^{m - 1} ∂_j f)^2)`. -/
theorem exists_unitSquare_coordPolyProj_trace_sq_le (k m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ (dir : Fin 2) (upper : Bool) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      ∫ t in Ioo (0 : ℝ) 1,
          (f (boxSideEmbed 0 1 dir upper t) -
            (coordPolyProj (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ))
              (fun _ ↦ zero_lt_one) (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
                (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ))
                (isBounded_openBox 0 1) 0 f hf))).1 (boxSideEmbed 0 1 dir upper t)) ^ 2 ≤
        C * ((∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
            (iteratedCoordDeriv (finTwoOther dir) m f x) ^ 2) +
          (∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
            (iteratedCoordDeriv dir m f x) ^ 2) +
          (∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
            (iteratedCoordDeriv dir (m - 1)
              (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) f) x) ^ 2)) := by
  obtain ⟨Cv, hCv, hv⟩ := exists_unitSquare_sub_coordPolyProj_sq_le k m hm1 hmk
  obtain ⟨Cd, hCd, hpd⟩ := unitSquare_partialDeriv_sub_le k m hm1 hmk
  refine ⟨2 * Cv + Cd, by positivity, fun dir upper f hf ↦ ?_⟩
  have htr := setIntegral_boxSideEmbed_zero_one_sq_le dir upper (hf.sub (contDiff_sqProj k f hf))
  have hv' := hv f hf
  have hpd' := hpd (finTwoOther dir) f hf; rw [finTwoOther_finTwoOther] at hpd'
  set Aj := ∫ x in unitSquare, (iteratedCoordDeriv (finTwoOther dir) m f x) ^ 2
  set Ai := ∫ x in unitSquare, (iteratedCoordDeriv dir m f x) ^ 2
  set Am := ∫ x in unitSquare,
    (iteratedCoordDeriv dir (m - 1) (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) f) x) ^ 2
  have horder : (∫ x in unitSquare, (iteratedCoordDeriv 0 m f x) ^ 2) +
      (∫ x in unitSquare, (iteratedCoordDeriv 1 m f x) ^ 2) = Aj + Ai := by
    fin_cases dir <;> simp [Aj, Ai, add_comm]
  rw [horder] at hv'
  have hnn : 0 ≤ Ai := integral_nonneg fun _ ↦ sq_nonneg _
  have hmn : 0 ≤ Am := integral_nonneg fun _ ↦ sq_nonneg _
  calc ∫ t in Ioo (0 : ℝ) 1,
        (f (boxSideEmbed 0 1 dir upper t) - sqProj k f hf (boxSideEmbed 0 1 dir upper t)) ^ 2
      ≤ 2 * (Cv * (Aj + Ai)) + Cd * (Aj + Am) := htr.trans (add_le_add (by linarith) hpd')
    _ ≤ (2 * Cv + Cd) * (Aj + Ai + Am) := by
        nlinarith [mul_nonneg hCv.le hmn, mul_nonneg hCd.le hnn]

/-- Reference-square `(I2)` tangential derivative trace error bound (`2 ≤ m ≤ k + 1`):
  `∫_{(0, 1)} |∂_i (f - Π_k f)|^2 ≤ C * (∫_{Q₀} (∂_i^m f)^2 + ∫_{Q₀} (∂_i^{m - 1} ∂_j f)^2 +
    ∫_{Q₀} (∂_j^{m - 1} ∂_i f)^2)`. -/
theorem exists_unitSquare_coordPolyProj_tangentialDeriv_sq_le (k m : ℕ) (hm2 : 2 ≤ m)
    (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ (dir : Fin 2) (upper : Bool) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      ∫ t in Ioo (0 : ℝ) 1,
          (PaperLib.Analysis.PDE.partialDeriv dir (fun y ↦ f y -
            (coordPolyProj (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ))
              (fun _ ↦ zero_lt_one) (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
                (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ))
                (isBounded_openBox 0 1) 0 f hf))).1 y) (boxSideEmbed 0 1 dir upper t)) ^ 2 ≤
        C * ((∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
            (iteratedCoordDeriv dir m f x) ^ 2) +
          (∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
            (iteratedCoordDeriv dir (m - 1)
              (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) f) x) ^ 2) +
          (∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
            (iteratedCoordDeriv (finTwoOther dir) (m - 1)
              (PaperLib.Analysis.PDE.partialDeriv dir f) x) ^ 2)) := by
  obtain ⟨Cp, hCp, hp⟩ := unitSquare_partialDeriv_sub_le k m (by omega) hmk
  obtain ⟨Cm, hCm, hm⟩ := unitSquare_mixedDeriv_sub_le k m hm2 hmk
  refine ⟨2 * Cp + Cm, by positivity, fun dir upper f hf ↦ ?_⟩
  have htr := setIntegral_boxSideEmbed_zero_one_sq_le dir upper
    (PaperLib.Analysis.PDE.ContDiff.partialDeriv (hf.sub (contDiff_sqProj k f hf))
      (m := (⊤ : ℕ∞)) (by simp) dir)
  set A1 := ∫ x in unitSquare, (iteratedCoordDeriv dir m f x) ^ 2
  set A2 := ∫ x in unitSquare,
    (iteratedCoordDeriv dir (m - 1) (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) f) x) ^ 2
  set A3 := ∫ x in unitSquare,
    (iteratedCoordDeriv (finTwoOther dir) (m - 1) (PaperLib.Analysis.PDE.partialDeriv dir f) x) ^ 2
  have h1 : 0 ≤ A1 := integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ A2 := integral_nonneg fun _ ↦ sq_nonneg _
  calc ∫ t in Ioo (0 : ℝ) 1, (PaperLib.Analysis.PDE.partialDeriv dir
        (fun y ↦ f y - sqProj k f hf y) (boxSideEmbed 0 1 dir upper t)) ^ 2
      ≤ 2 * (Cp * (A1 + A3)) + Cm * (A2 + A3) :=
        htr.trans (add_le_add (mul_le_mul_of_nonneg_left (hp dir f hf) zero_le_two) (hm dir f hf))
    _ ≤ (2 * Cp + Cm) * (A1 + A2 + A3) := by
        nlinarith [mul_nonneg hCp.le h2, mul_nonneg hCm.le h1]

private theorem iteratedCoordDeriv_sub_coordSliceProj_of_ne {dir other : Fin 2}
    (h_ne : other ≠ dir) (k : ℕ) :
    ∀ (r : ℕ) (w : EuclideanSpace ℝ (Fin 2) → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w),
      iteratedCoordDeriv other r (fun y ↦ w y - coordSliceProj dir k w hw y) =
        fun y ↦ iteratedCoordDeriv other r w y -
          coordSliceProj dir k (iteratedCoordDeriv other r w)
            (contDiff_iteratedCoordDeriv other r hw) y
  | 0, _, _ => by simp only [iteratedCoordDeriv_zero]
  | r + 1, w, hw => by
      have hcd := contDiff_iteratedCoordDeriv other r hw
      have hP := contDiff_coordSliceProj dir k (iteratedCoordDeriv other r w) hcd
      have hcongr : ∀ {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) f₁)
          (h2 : ContDiff ℝ (⊤ : ℕ∞) f₂), f₁ = f₂ →
          ∀ y, coordSliceProj dir k f₁ h1 y = coordSliceProj dir k f₂ h2 y := by
        rintro _ _ _ _ rfl _; rfl
      rw [iteratedCoordDeriv_succ, iteratedCoordDeriv_sub_coordSliceProj_of_ne h_ne k r w hw]
      ext y
      rw [PaperLib.Analysis.PDE.partialDeriv_sub other
          ((hcd.differentiable (by simp)).differentiableAt)
          ((hP.differentiable (by simp)).differentiableAt),
        partialDeriv_coordSliceProj_of_ne h_ne k _ hcd]
      exact congrArg₂ (· - ·) (congrFun (iteratedCoordDeriv_succ other r w).symm y)
        (hcongr _ _ (iteratedCoordDeriv_succ other r w).symm y)

private theorem unitSquare_sub_coordSliceProj_le (k r m : ℕ) (hrm : r ≤ m) (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ (dir : Fin 2) (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g),
      ∫ x in unitSquare, (iteratedCoordDeriv dir r g x -
          iteratedCoordDeriv dir r (coordSliceProj dir k g hg) x) ^ 2 ≤
        C * ∫ x in unitSquare, (iteratedCoordDeriv dir m g x) ^ 2 := by
  obtain ⟨C, hC, h1d⟩ := exists_iteratedDeriv_sub_intervalPolyProj_unit_sq_le k r m hrm hmk
  refine ⟨C, hC, fun dir g hg ↦ setIntegral_unitSquare_le_of_slice_le dir
    ((contDiff_iteratedCoordDeriv dir r hg).sub
      (contDiff_iteratedCoordDeriv dir r (contDiff_coordSliceProj dir k g hg)))
    (contDiff_iteratedCoordDeriv dir m hg) fun s _ ↦ ?_⟩
  have hgs := contDiff_sliceFun dir hg (dirSliceBase dir s)
  have hP := contDiff_coordSliceProj dir k g hg
  simp_rw [show ∀ t, iteratedCoordDeriv dir r g (coordUpdate dir (dirSliceBase dir s) t) -
      iteratedCoordDeriv dir r (coordSliceProj dir k g hg)
        (coordUpdate dir (dirSliceBase dir s) t) =
      iteratedDeriv r (fun τ ↦ g (coordUpdate dir (dirSliceBase dir s) τ)) t -
        iteratedDeriv r (intervalPolyProjCont zero_lt_one k _ hgs.continuous.continuousOn).1 t
    from fun t ↦ by
      rw [← iteratedDeriv_slice_eq dir r hg (dirSliceBase dir s) t,
        ← iteratedDeriv_slice_eq dir r hP (dirSliceBase dir s) t,
        funext (coordSliceProj_coordUpdate dir k g hg (dirSliceBase dir s))],
    ← iteratedDeriv_slice_eq dir m hg (dirSliceBase dir s)]
  exact h1d _ hgs

private theorem boxSideEmbed_01_eq_coordUpdate_dir (dir : Fin 2) (upper : Bool) (t : ℝ) :
    boxSideEmbed 0 1 dir upper t = coordUpdate dir (boxSideEmbed 0 1 dir upper 0) t := by
  ext l; fin_cases dir <;> fin_cases l <;> simp [coordUpdate_def]

private theorem boxSideEmbed_01_eq_coordUpdate_other (dir : Fin 2) (upper : Bool) (t : ℝ) :
    boxSideEmbed 0 1 dir upper t =
      coordUpdate (finTwoOther dir) (dirSliceBase (finTwoOther dir) t)
        (if upper then 1 else 0) := by
  ext l; fin_cases dir <;> fin_cases l <;> simp [coordUpdate_def, dirSliceBase]

/-- Reference-square `(I3)` normal derivative trace error bound (`2 ≤ m ≤ k + 1`):
  `∫_{(0, 1)} |∂_j (f - Π_k f)|^2 ≤ C * (∫_{Q₀} (∂_j^m f)^2 + ∫_{Q₀} (∂_i^{m - 1} ∂_j f)^2)`. -/
theorem exists_unitSquare_coordPolyProj_normalDeriv_sq_le (k m : ℕ) (hm2 : 2 ≤ m)
    (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ (dir : Fin 2) (upper : Bool) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      ∫ t in Ioo (0 : ℝ) 1,
          (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) (fun y ↦ f y -
            (coordPolyProj (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ))
              (fun _ ↦ zero_lt_one) (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
                (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ))
                (isBounded_openBox 0 1) 0 f hf))).1 y) (boxSideEmbed 0 1 dir upper t)) ^ 2 ≤
        C * ((∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
            (iteratedCoordDeriv (finTwoOther dir) m f x) ^ 2) +
          (∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
            (iteratedCoordDeriv dir (m - 1)
              (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) f) x) ^ 2)) := by
  obtain ⟨Cep, hCep, hep⟩ := exists_unit_endpoint_sq_le_of_iteratedDeriv (m - 1) (by omega)
  obtain ⟨Cs, hCs, hs⟩ := unitSquare_sub_coordSliceProj_le k 0 (m - 1) (Nat.zero_le _) (by omega)
  obtain ⟨Cd1, hCd1, hd1⟩ := unitSquare_sub_coordSliceProj_le k 1 m (by omega) hmk
  obtain ⟨Cd2, hCd2, hd2⟩ := unitSquare_sub_coordSliceProj_le k 2 m hm2 hmk
  let C1 : ℝ := Cep * (Cs + 1); let C2 : ℝ := 2 * Cd1 + Cd2
  refine ⟨2 * C1 + 2 * C2, by positivity, fun dir upper f hf ↦ ?_⟩
  let j := finTwoOther dir; have hne : j ≠ dir := finTwoOther_ne dir
  let w := PaperLib.Analysis.PDE.partialDeriv j f
  have hw : ContDiff ℝ (⊤ : ℕ∞) w :=
    PaperLib.Analysis.PDE.ContDiff.partialDeriv hf (m := (⊤ : ℕ∞)) (by simp) j
  let Pj := coordSliceProj j k f hf; have hPj := contDiff_coordSliceProj j k f hf
  let rem := fun y ↦ f y - Pj y; have hrem := hf.sub hPj
  let drem := PaperLib.Analysis.PDE.partialDeriv j rem
  have hdrem : ContDiff ℝ (⊤ : ℕ∞) drem :=
    PaperLib.Analysis.PDE.ContDiff.partialDeriv hrem (m := (⊤ : ℕ∞)) (by simp) j
  let r₁ := fun y ↦ w y - coordSliceProj dir k w hw y
  have hr₁ := hw.sub (contDiff_coordSliceProj dir k w hw)
  let r₂ := coordSliceProj dir k drem hdrem; have hr₂ := contDiff_coordSliceProj dir k drem hdrem
  have hdecomp : ∀ y, PaperLib.Analysis.PDE.partialDeriv j (fun z ↦ f z - sqProj k f hf z) y =
      r₁ y + r₂ y := fun y ↦ by
    have hsplit : (fun z ↦ f z - sqProj k f hf z) =
        fun z ↦ (f z - coordSliceProj dir k f hf z) + coordSliceProj dir k rem hrem z := by
      ext z; dsimp only [sqProj, rem, Pj]
      rw [coordPolyProj_unitSquare_eq_coordSliceProj hne k f hf, coordSliceProj_sub dir k hf hPj]
      ring
    rw [hsplit, PaperLib.Analysis.PDE.partialDeriv_add j
        ((hf.sub (contDiff_coordSliceProj dir k f hf)).differentiable (by simp)).differentiableAt
        ((contDiff_coordSliceProj dir k rem hrem).differentiable (by simp)).differentiableAt,
      PaperLib.Analysis.PDE.partialDeriv_sub j (hf.differentiable (by simp)).differentiableAt
        ((contDiff_coordSliceProj dir k f hf).differentiable (by simp)).differentiableAt,
      partialDeriv_coordSliceProj_of_ne hne k f hf,
      partialDeriv_coordSliceProj_of_ne hne k rem hrem]
  have hemb : Continuous (boxSideEmbed 0 1 dir upper) :=
    (isometry_boxSideEmbed 0 1 dir upper).continuous
  have h_edge_split : ∫ t in Ioo (0 : ℝ) 1, (PaperLib.Analysis.PDE.partialDeriv j
        (fun z ↦ f z - sqProj k f hf z) (boxSideEmbed 0 1 dir upper t)) ^ 2 ≤
      2 * (∫ t in Ioo (0 : ℝ) 1, (r₁ (boxSideEmbed 0 1 dir upper t)) ^ 2) +
        2 * (∫ t in Ioo (0 : ℝ) 1, (r₂ (boxSideEmbed 0 1 dir upper t)) ^ 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
      congrArg (· ^ 2) (hdecomp (boxSideEmbed 0 1 dir upper t))]
    exact setIntegral_le_add_const_mul measurableSet_Ioo
      (intUnitIoo_sq ((hr₁.add hr₂).continuous.comp hemb))
      (intUnitIoo_sq (hr₁.continuous.comp hemb)) (intUnitIoo_sq (hr₂.continuous.comp hemb)) 2 2
      fun t _ ↦ by
        dsimp only [Function.comp_apply]
        have hsq : 0 ≤ (r₁ (boxSideEmbed 0 1 dir upper t) -
          r₂ (boxSideEmbed 0 1 dir upper t)) ^ 2 := sq_nonneg _
        nlinarith
  have hr₂_bd : ∫ t in Ioo (0 : ℝ) 1, (r₂ (boxSideEmbed 0 1 dir upper t)) ^ 2 ≤
      C2 * ∫ x in unitSquare, (iteratedCoordDeriv j m f x) ^ 2 := by
    have hL2 : ∫ t in Ioo (0 : ℝ) 1, (r₂ (boxSideEmbed 0 1 dir upper t)) ^ 2 ≤
        ∫ t in Ioo (0 : ℝ) 1, (drem (boxSideEmbed 0 1 dir upper t)) ^ 2 := by
      simp_rw [show ∀ t, r₂ (boxSideEmbed 0 1 dir upper t) = (intervalPolyProjCont zero_lt_one k
          (fun τ ↦ drem (coordUpdate dir (boxSideEmbed 0 1 dir upper 0) τ))
          ((contDiff_sliceFun dir hdrem _).continuous.continuousOn)).1 t from fun t ↦ by
        rw [boxSideEmbed_01_eq_coordUpdate_dir dir upper t]
        exact coordSliceProj_coordUpdate dir k drem hdrem _ t]
      exact (setIntegral_sq_intervalPolyProjCont_le zero_lt_one k _).trans_eq
        (setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
          rw [← boxSideEmbed_01_eq_coordUpdate_dir dir upper t])
    have hdrem_pt : ∀ y, drem y =
        iteratedCoordDeriv j 1 f y - iteratedCoordDeriv j 1 (coordSliceProj j k f hf) y :=
      fun y ↦ by
        dsimp only [drem, rem, Pj]
        rw [iteratedCoordDeriv_succ, iteratedCoordDeriv_zero,
          iteratedCoordDeriv_succ, iteratedCoordDeriv_zero]
        exact PaperLib.Analysis.PDE.partialDeriv_sub j
          (hf.differentiable (by simp)).differentiableAt
          (hPj.differentiable (by simp)).differentiableAt
    have hddrem_pt : ∀ y, PaperLib.Analysis.PDE.partialDeriv j drem y =
        iteratedCoordDeriv j 2 f y - iteratedCoordDeriv j 2 (coordSliceProj j k f hf) y :=
      fun y ↦ by
        rw [show drem = fun z ↦ iteratedCoordDeriv j 1 f z -
              iteratedCoordDeriv j 1 (coordSliceProj j k f hf) z from funext hdrem_pt,
          iteratedCoordDeriv_succ (r := 1), iteratedCoordDeriv_succ (r := 1)]
        exact PaperLib.Analysis.PDE.partialDeriv_sub j
          ((contDiff_iteratedCoordDeriv j 1 hf).differentiable (by simp)).differentiableAt
          ((contDiff_iteratedCoordDeriv j 1 hPj).differentiable (by simp)).differentiableAt
    have hb1 := hd1 j f hf; simp_rw [← hdrem_pt] at hb1
    have hb2 := hd2 j f hf; simp_rw [← hddrem_pt] at hb2
    exact hL2.trans ((setIntegral_boxSideEmbed_zero_one_sq_le dir upper hdrem).trans
      (by dsimp only [C2]; linarith [finTwoOther_finTwoOther dir]))
  have hr₁_bd : ∫ t in Ioo (0 : ℝ) 1, (r₁ (boxSideEmbed 0 1 dir upper t)) ^ 2 ≤
      C1 * ((∫ x in unitSquare, (iteratedCoordDeriv j m f x) ^ 2) +
        (∫ x in unitSquare, (iteratedCoordDeriv dir (m - 1) w x) ^ 2)) := by
    have hint_all := setIntegral_le_add_const_mul measurableSet_Ioo
      (intUnitIoo_sq (hr₁.continuous.comp hemb)) (intUnitSlice_sq j hr₁)
      (intUnitSlice_sq j (contDiff_iteratedCoordDeriv j (m - 1) hr₁)) Cep Cep fun t _ ↦ by
        let gt : ℝ → ℝ := fun s ↦ r₁ (coordUpdate j (dirSliceBase j t) s)
        have hside : (r₁ (boxSideEmbed 0 1 dir upper t)) ^ 2 ≤ (gt 0) ^ 2 + (gt 1) ^ 2 := by
          rw [boxSideEmbed_01_eq_coordUpdate_other dir upper t]
          cases upper <;> [exact le_add_of_nonneg_right (sq_nonneg _);
            exact le_add_of_nonneg_left (sq_nonneg _)]
        refine hside.trans ((hep gt (contDiff_sliceFun j hr₁ (dirSliceBase j t))).trans_eq ?_)
        rw [mul_add]; congr 2; exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
          congrArg (· ^ 2) (iteratedDeriv_slice_eq j (m - 1) hr₁ (dirSliceBase j t) s)
    have hL_eq := setIntegral_unitSquare_eq_dir_slice j (hr₁.continuous.pow 2)
    have hR_eq := setIntegral_unitSquare_eq_dir_slice j
      ((contDiff_iteratedCoordDeriv j (m - 1) hr₁).continuous.pow 2)
    dsimp only [Function.comp_apply, Pi.pow_apply] at hint_all hL_eq hR_eq
    rw [← hL_eq, ← hR_eq] at hint_all
    have ha_bd := hs dir w hw; simp only [iteratedCoordDeriv_zero] at ha_bd
    have hb_bd : ∫ x in unitSquare, (iteratedCoordDeriv j (m - 1) r₁ x) ^ 2 ≤
        ∫ x in unitSquare, (iteratedCoordDeriv j m f x) ^ 2 := by
      have hmw : iteratedCoordDeriv j (m - 1) w = iteratedCoordDeriv j m f := by
        dsimp only [w]; rw [iteratedCoordDeriv_partialDeriv_self, show (m - 1) + 1 = m by omega]
      have hcongr : ∀ {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) f₁)
          (h2 : ContDiff ℝ (⊤ : ℕ∞) f₂), f₁ = f₂ →
          ∀ y, f₁ y - coordSliceProj dir k f₁ h1 y = f₂ y - coordSliceProj dir k f₂ h2 y := by
        rintro _ _ _ _ rfl _; rfl
      rw [iteratedCoordDeriv_sub_coordSliceProj_of_ne hne k (m - 1) w hw, funext (hcongr _ _ hmw)]
      simpa only [one_mul] using setIntegral_unitSquare_le_of_slice_le dir (C := 1)
        ((contDiff_iteratedCoordDeriv j m hf).sub
          (contDiff_coordSliceProj dir k _ (contDiff_iteratedCoordDeriv j m hf)))
        (contDiff_iteratedCoordDeriv j m hf) fun s _ ↦ by
          rw [one_mul]
          simpa only [coordSliceProj_coordUpdate, Submodule.coe_zero, Pi.zero_apply, sub_zero]
            using setIntegral_sub_intervalPolyProjCont_sq_le zero_lt_one k
              (contDiff_sliceFun dir (contDiff_iteratedCoordDeriv j m hf)
                _).continuous.continuousOn 0
    refine hint_all.trans ?_
    set Ajm := ∫ x in unitSquare, (iteratedCoordDeriv j m f x) ^ 2
    set Adw := ∫ x in unitSquare, (iteratedCoordDeriv dir (m - 1) w x) ^ 2
    have hAjm : 0 ≤ Ajm := integral_nonneg fun _ ↦ sq_nonneg _
    have hAdw : 0 ≤ Adw := integral_nonneg fun _ ↦ sq_nonneg _
    calc Cep * (∫ x in unitSquare, (r₁ x) ^ 2) +
          Cep * (∫ x in unitSquare, (iteratedCoordDeriv j (m - 1) r₁ x) ^ 2)
        ≤ Cep * (Cs * Adw) + Cep * Ajm := by gcongr
      _ ≤ C1 * (Ajm + Adw) := by
        dsimp only [C1]
        have h1 : 0 ≤ Cep * Cs := mul_nonneg hCep.le hCs.le
        nlinarith [mul_nonneg h1 hAjm, mul_nonneg hCep.le hAdw]
  set A := ∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
    (iteratedCoordDeriv (finTwoOther dir) m f x) ^ 2
  set B := ∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
    (iteratedCoordDeriv dir (m - 1) (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) f) x) ^ 2
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  calc ∫ t in Ioo (0 : ℝ) 1, (PaperLib.Analysis.PDE.partialDeriv j
        (fun y ↦ f y - sqProj k f hf y) (boxSideEmbed 0 1 dir upper t)) ^ 2
      ≤ 2 * (C1 * (A + B)) + 2 * (C2 * A) :=
        h_edge_split.trans (add_le_add (mul_le_mul_of_nonneg_left hr₁_bd zero_le_two)
          (mul_le_mul_of_nonneg_left hr₂_bd zero_le_two))
    _ ≤ (2 * C1 + 2 * C2) * (A + B) := by nlinarith [mul_nonneg (by positivity : 0 ≤ C2) hB]

end ReferenceSquareTrace

end FiniteElement

end
