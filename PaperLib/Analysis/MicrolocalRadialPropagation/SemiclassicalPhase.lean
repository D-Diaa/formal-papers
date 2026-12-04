module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalBundle

import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Compactified Semiclassical $\mathrm{b}$-Cotangent Bundle ${}^{\mathrm{b}}\overline{T}^* X$

Constructs the compact smooth $(2n + 2)$-dimensional manifold with corners `AdaptedAtlas.Phase`
modeling the radial compactification ${}^{\mathrm{b}}\overline{T}^* X$ of the $\mathrm{b}$-cotangent
bundle over an `AdaptedAtlas`, together with its smooth bundle projection `baseProj`, smooth
radial boundary weights `radialWeight`, and a bidirectional smoothness bridge between `Phase`
and local product domains `box i ×ˢ closedBall 0 1`.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.splitBase`, `Microlocal.SemiclassicalAnalysis.splitFiber`,
  `Microlocal.SemiclassicalAnalysis.joinVec`, `Microlocal.SemiclassicalAnalysis.fiberRad`,
  `Microlocal.SemiclassicalAnalysis.fiberTo`, `Microlocal.SemiclassicalAnalysis.fiberFrom`,
  `Microlocal.SemiclassicalAnalysis.fiberDom`, `Microlocal.SemiclassicalAnalysis.fiberTarget`.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.Phase`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.phaseChart`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chartedPhase`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.isManifoldPhase`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.baseProj`.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.phaseLocalRep`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.contMDiff_phase_of_local`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.phaseLocalRep_contDiffOn`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.dense_fiberNorm_lt_one`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.radialWeight`.
-/

public section

noncomputable section

open Set Topology Filter MeasureTheory
open scoped Manifold ContDiff Matrix RealInnerProductSpace

namespace Microlocal

namespace SemiclassicalAnalysis

section FiberCharts

/-- First `n + 1` coordinates of a `(2n + 2)`-dimensional Euclidean vector. -/
def splitBase {n : ℕ} :
    EuclideanSpace ℝ (Fin (2 * n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun a : Fin (n + 1) ↦ v ⟨a.val, by omega⟩
      map_add' := fun _ _ ↦ by ext a; rfl
      map_smul' := fun _ _ ↦ by ext a; rfl }

/-- Last `n + 1` coordinates of a `(2n + 2)`-dimensional Euclidean vector. -/
def splitFiber {n : ℕ} :
    EuclideanSpace ℝ (Fin (2 * n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun a : Fin (n + 1) ↦ v ⟨n + 1 + a.val, by omega⟩
      map_add' := fun _ _ ↦ by ext a; rfl
      map_smul' := fun _ _ ↦ by ext a; rfl }

/-- Concatenate two `(n + 1)`-dimensional Euclidean vectors into `ℝ^{2n + 2}`. -/
def joinVec {n : ℕ} :
    EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 * n + 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 fun k : Fin (2 * n + 2) ↦
        if hk : k.val < n + 1 then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - (n + 1), by omega⟩
      map_add' := fun p q ↦ by
        ext k
        change (if hk : k.val < n + 1 then p.1 ⟨k.val, hk⟩ + q.1 ⟨k.val, hk⟩
            else p.2 ⟨k.val - (n + 1), by omega⟩ + q.2 ⟨k.val - (n + 1), by omega⟩) =
          (if hk : k.val < n + 1 then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - (n + 1), by omega⟩) +
          (if hk : k.val < n + 1 then q.1 ⟨k.val, hk⟩ else q.2 ⟨k.val - (n + 1), by omega⟩)
        split_ifs <;> rfl
      map_smul' := fun c p ↦ by
        ext k
        change (if hk : k.val < n + 1 then c * p.1 ⟨k.val, hk⟩
            else c * p.2 ⟨k.val - (n + 1), by omega⟩) =
          c * (if hk : k.val < n + 1 then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - (n + 1), by omega⟩)
        split_ifs <;> rfl }

/-- Coordinate evaluation of `splitBase`. -/
@[simp] lemma splitBase_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (a : Fin (n + 1)) : (splitBase v) a = v ⟨a.val, by omega⟩ := by
  unfold splitBase; rfl

/-- Coordinate evaluation of `splitFiber`. -/
@[simp] lemma splitFiber_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (a : Fin (n + 1)) : (splitFiber v) a = v ⟨n + 1 + a.val, by omega⟩ := by
  unfold splitFiber; rfl

/-- Coordinate evaluation of `joinVec`. -/
@[simp] lemma joinVec_apply {n : ℕ} (z w : EuclideanSpace ℝ (Fin (n + 1)))
    (k : Fin (2 * n + 2)) :
    (joinVec (z, w)) k =
      if hk : k.val < n + 1 then z ⟨k.val, hk⟩ else w ⟨k.val - (n + 1), by omega⟩ := by
  unfold joinVec; rfl

/-- Left projection of `joinVec` recovers the base vector. -/
@[simp] lemma splitBase_joinVec {n : ℕ} (z w : EuclideanSpace ℝ (Fin (n + 1))) :
    splitBase (joinVec (z, w)) = z := by
  ext a
  rw [splitBase_apply, joinVec_apply]
  simp [a.isLt]

/-- Right projection of `joinVec` recovers the fiber vector. -/
@[simp] lemma splitFiber_joinVec {n : ℕ} (z w : EuclideanSpace ℝ (Fin (n + 1))) :
    splitFiber (joinVec (z, w)) = w := by
  ext a
  rw [splitFiber_apply, joinVec_apply]
  have hnot : ¬ (n + 1 + a.val < n + 1) := by omega
  simp only [hnot, ↓reduceDIte]
  exact congrArg (fun k ↦ w k) (Fin.ext (by dsimp; omega))

/-- Concatenating `splitBase` and `splitFiber` reconstructs the vector. -/
@[simp] lemma joinVec_split {n : ℕ} (v : EuclideanSpace ℝ (Fin (2 * n + 2))) :
    joinVec (splitBase v, splitFiber v) = v := by
  ext k
  rw [joinVec_apply]
  split_ifs with hk
  · rw [splitBase_apply]
  · rw [splitFiber_apply]
    exact congrArg (fun j ↦ v j) (Fin.ext (by dsimp; omega))

/-- `joinVec (z, w)` is componentwise nonnegative iff both `z` and `w` are. -/
lemma joinVec_nonneg_iff {n : ℕ} (z w : EuclideanSpace ℝ (Fin (n + 1))) :
    (∀ k : Fin (2 * n + 2), 0 ≤ joinVec (z, w) k) ↔
      (∀ a : Fin (n + 1), 0 ≤ z a) ∧ (∀ a : Fin (n + 1), 0 ≤ w a) := by
  constructor
  · intro h
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · have ha := h ⟨a.val, by omega⟩
      rw [joinVec_apply] at ha
      simpa [a.isLt] using ha
    · have ha := h ⟨n + 1 + a.val, by omega⟩
      rw [joinVec_apply] at ha
      have hnot : ¬ (n + 1 + a.val < n + 1) := by omega
      simp only [hnot, ↓reduceDIte] at ha
      have hidx : (⟨n + 1 + a.val - (n + 1), by omega⟩ : Fin (n + 1)) = a :=
        Fin.ext (by dsimp; omega)
      rwa [hidx] at ha
  · rintro ⟨hz, hw⟩ k
    rw [joinVec_apply]
    split_ifs
    · exact hz _
    · exact hw _

/-- Auxiliary polynomial $1 - w_d - \sum_{b \neq d} (w_b - 2)^2$ for fiber boundary charts. -/
def fiberRad {n : ℕ} (d : Fin (n + 1)) (w : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  1 - w d - ∑ b ∈ Finset.univ.erase d, (w b - 2) ^ 2

/-- `fiberRad d` is smooth on `ℝ^{n + 1}`. -/
lemma fiberRad_contDiff {n : ℕ} (d : Fin (n + 1)) :
    ContDiff ℝ ∞ (fiberRad d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := by
  have heq : (fiberRad d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =
      fun w ↦ 1 - (EuclideanSpace.proj (𝕜 := ℝ) d) w -
        ∑ b ∈ Finset.univ.erase d, ((EuclideanSpace.proj (𝕜 := ℝ) b) w - 2) ^ 2 := rfl
  rw [heq]
  exact (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) d).contDiff).sub
    (ContDiff.sum fun b _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.sub contDiff_const).pow 2)

/-- Fiber chart forward map sending a unit-ball point `ξ` to the nonnegative quadrant. -/
def fiberTo {n : ℕ} (f : Option (Fin (n + 1) × Bool)) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  match f with
  | none => WithLp.toLp 2 fun a ↦ ξ a + 2
  | some (d, _) => WithLp.toLp 2 fun a ↦ if a = d then 1 - ‖ξ‖ ^ 2 else ξ a + 2

/-- Fiber chart inverse map sending quadrant coordinates `w` back into the unit ball. -/
def fiberFrom {n : ℕ} (f : Option (Fin (n + 1) × Bool)) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  match f with
  | none => WithLp.toLp 2 fun a ↦ w a - 2
  | some (d, sgn) =>
    WithLp.toLp 2 fun a ↦
      if a = d then (if sgn then (1 : ℝ) else -1) * √(fiberRad d w) else w a - 2

/-- Open fiber chart domain condition in `ℝ^{n+1}`. -/
def fiberDom {n : ℕ} (f : Option (Fin (n + 1) × Bool)) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  match f with
  | none => {ξ | ‖ξ‖ < 1}
  | some (d, sgn) => {ξ | 0 < (if sgn then (1 : ℝ) else -1) * ξ d}

/-- Open fiber chart target condition in `ℝ^{n+1}`. -/
def fiberTarget {n : ℕ} (f : Option (Fin (n + 1) × Bool)) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  match f with
  | none => {w | ‖fiberFrom none w‖ < 1}
  | some (d, _) => {w | 0 < fiberRad d w}

/-- Each fiber chart domain `fiberDom f` is open. -/
lemma isOpen_fiberDom {n : ℕ} (f : Option (Fin (n + 1) × Bool)) : IsOpen (fiberDom f) := by
  cases f with
  | none => exact isOpen_lt continuous_norm continuous_const
  | some p =>
    exact isOpen_lt continuous_const
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous)

/-- Each fiber chart target `fiberTarget f` is open. -/
lemma isOpen_fiberTarget {n : ℕ} (f : Option (Fin (n + 1) × Bool)) : IsOpen (fiberTarget f) := by
  cases f with
  | none =>
    have hcont : Continuous (fiberFrom (n := n) none) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦
        (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.sub continuous_const)
    exact isOpen_lt hcont.norm continuous_const
  | some p => exact isOpen_lt continuous_const (fiberRad_contDiff p.1).continuous

/-- The forward fiber chart map `fiberTo f` is smooth. -/
lemma fiberTo_contDiff {n : ℕ} (f : Option (Fin (n + 1) × Bool)) :
    ContDiff ℝ ∞ (fiberTo f) := by
  have hsum : ∀ g : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      (∀ a, ContDiff ℝ ∞ (g a)) →
      ContDiff ℝ ∞ (fun ξ ↦ WithLp.toLp 2 fun a ↦ g a ξ) := by
    intro g hg
    have heq : (fun ξ ↦ WithLp.toLp 2 fun a ↦ g a ξ) =
        fun ξ ↦ ∑ a : Fin (n + 1), g a ξ • EuclideanSpace.single a (1 : ℝ) := by
      funext ξ; ext a
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [heq]
    exact ContDiff.sum fun a _ ↦ (hg a).smul contDiff_const
  cases f with
  | none =>
    refine hsum (fun a ξ ↦ ξ a + 2) fun a ↦ ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.add contDiff_const
  | some p =>
    refine hsum (fun a ξ ↦ if a = p.1 then 1 - ‖ξ‖ ^ 2 else ξ a + 2) fun a ↦ ?_
    by_cases ha : a = p.1
    · subst ha; simp only [↓reduceIte]
      exact contDiff_const.sub (contDiff_id.norm_sq (𝕜 := ℝ))
    · simp only [ha, ↓reduceIte]
      exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.add contDiff_const

/-- The inverse fiber chart map `fiberFrom f` is smooth on `fiberTarget f`. -/
lemma fiberFrom_contDiffOn {n : ℕ} (f : Option (Fin (n + 1) × Bool)) :
    ContDiffOn ℝ ∞ (fiberFrom f) (fiberTarget f) := by
  have hsum : ∀ g : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      (∀ a, ContDiffOn ℝ ∞ (g a) (fiberTarget f)) →
      ContDiffOn ℝ ∞ (fun w ↦ WithLp.toLp 2 fun a ↦ g a w) (fiberTarget f) := by
    intro g hg
    have heq : (fun w ↦ WithLp.toLp 2 fun a ↦ g a w) =
        fun w ↦ ∑ a : Fin (n + 1), g a w • EuclideanSpace.single a (1 : ℝ) := by
      funext w; ext a
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [heq]
    exact ContDiffOn.sum fun a _ ↦ (hg a).smul contDiffOn_const
  cases f with
  | none =>
    refine hsum (fun a w ↦ w a - 2) fun a ↦ ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.sub contDiff_const).contDiffOn
  | some p =>
    refine hsum (fun a w ↦
      if a = p.1 then (if p.2 then (1 : ℝ) else -1) * √(fiberRad p.1 w) else w a - 2) fun a ↦ ?_
    by_cases ha : a = p.1
    · subst ha; simp only [↓reduceIte]
      exact contDiffOn_const.mul
        ((fiberRad_contDiff p.1).contDiffOn.sqrt fun w hw ↦ ne_of_gt hw)
    · simp only [ha, ↓reduceIte]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.sub contDiff_const).contDiffOn

/-- `fiberTo f` maps the closed unit ball into the nonnegative quadrant. -/
lemma fiberTo_nonneg {n : ℕ} (f : Option (Fin (n + 1) × Bool))
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ‖ξ‖ ≤ 1) (a : Fin (n + 1)) :
    0 ≤ fiberTo f ξ a := by
  have habs : |ξ a| ≤ 1 := by
    calc |ξ a| = ‖ξ a‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ξ‖ := PiLp.norm_apply_le ξ a
      _ ≤ 1 := hξ
  have hge : -1 ≤ ξ a := (abs_le.mp habs).1
  cases f with
  | none => change 0 ≤ ξ a + 2; linarith
  | some p =>
    change 0 ≤ if a = p.1 then 1 - ‖ξ‖ ^ 2 else ξ a + 2
    split_ifs
    · nlinarith [norm_nonneg ξ]
    · linarith

/-- `fiberRad d` evaluated on `fiberTo (some (d, sgn)) ξ` equals `(ξ d) ^ 2`. -/
lemma fiberRad_fiberTo_some {n : ℕ} (d : Fin (n + 1)) (sgn : Bool)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    fiberRad d (fiberTo (some (d, sgn)) ξ) = (ξ d) ^ 2 := by
  unfold fiberRad
  have h1 : fiberTo (some (d, sgn)) ξ d = 1 - ‖ξ‖ ^ 2 := by simp [fiberTo]
  have h2 : ∑ b ∈ Finset.univ.erase d, (fiberTo (some (d, sgn)) ξ b - 2) ^ 2 =
      ∑ b ∈ Finset.univ.erase d, (ξ b) ^ 2 := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbd : b ≠ d := Finset.ne_of_mem_erase hb
    simp [fiberTo, hbd]
  rw [h1, h2, EuclideanSpace.norm_sq_eq]
  have hsplit : ∑ b : Fin (n + 1), ‖ξ b‖ ^ 2 =
      ‖ξ d‖ ^ 2 + ∑ b ∈ Finset.univ.erase d, ‖ξ b‖ ^ 2 :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d)).symm
  rw [hsplit]
  have hsq : ∀ b : Fin (n + 1), ‖ξ b‖ ^ 2 = (ξ b) ^ 2 := fun b ↦ by
    rw [Real.norm_eq_abs, sq_abs]
  simp_rw [hsq]
  ring

/-- `fiberTo f` maps `fiberDom f` into `fiberTarget f`. -/
lemma fiberTo_mem_target {n : ℕ} (f : Option (Fin (n + 1) × Bool))
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hdom : ξ ∈ fiberDom f) :
    fiberTo f ξ ∈ fiberTarget f := by
  cases f with
  | none =>
    change ‖fiberFrom none (fiberTo none ξ)‖ < 1
    have hinv : fiberFrom none (fiberTo none ξ) = ξ := by
      ext a; change (ξ a + 2) - 2 = ξ a; ring
    rw [hinv]; exact hdom
  | some p =>
    rcases p with ⟨d, sgn⟩
    change 0 < fiberRad d (fiberTo (some (d, sgn)) ξ)
    rw [fiberRad_fiberTo_some]
    have hne : ξ d ≠ 0 := by
      intro h0
      simp [fiberDom, h0] at hdom
    exact sq_pos_of_ne_zero hne

/-- `fiberFrom f` is a left inverse to `fiberTo f` on `fiberDom f`. -/
lemma fiberFrom_fiberTo {n : ℕ} (f : Option (Fin (n + 1) × Bool))
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hdom : ξ ∈ fiberDom f) :
    fiberFrom f (fiberTo f ξ) = ξ := by
  cases f with
  | none =>
    ext a; change (ξ a + 2) - 2 = ξ a; ring
  | some p =>
    rcases p with ⟨d, sgn⟩
    ext a
    change (if a = d then (if sgn then (1 : ℝ) else -1) *
        √(fiberRad d (fiberTo (some (d, sgn)) ξ))
      else fiberTo (some (d, sgn)) ξ a - 2) = ξ a
    by_cases had : a = d
    · subst had
      simp only [↓reduceIte, fiberRad_fiberTo_some, Real.sqrt_sq_eq_abs]
      cases sgn
      · change 0 < (-1 : ℝ) * ξ a at hdom
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [abs_of_neg (by linarith)]; ring
      · change 0 < (1 : ℝ) * ξ a at hdom
        simp only [↓reduceIte]
        rw [abs_of_pos (by linarith)]; ring
    · simp [fiberTo, had]

/-- Squared norm of `fiberFrom (some (d, sgn)) w` on `fiberTarget (some (d, sgn))`. -/
lemma norm_sq_fiberFrom_some {n : ℕ} (d : Fin (n + 1)) (sgn : Bool)
    {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : w ∈ fiberTarget (some (d, sgn))) :
    ‖fiberFrom (some (d, sgn)) w‖ ^ 2 = 1 - w d := by
  rw [EuclideanSpace.norm_sq_eq,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d)]
  have h1 : ‖fiberFrom (some (d, sgn)) w d‖ ^ 2 = fiberRad d w := by
    have hd : fiberFrom (some (d, sgn)) w d = (if sgn then (1 : ℝ) else -1) * √(fiberRad d w) := by
      simp [fiberFrom]
    rw [hd, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (le_of_lt hw)]
    cases sgn <;> norm_num
  have h2 : ∑ b ∈ Finset.univ.erase d, ‖fiberFrom (some (d, sgn)) w b‖ ^ 2 =
      ∑ b ∈ Finset.univ.erase d, (w b - 2) ^ 2 := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbd : b ≠ d := Finset.ne_of_mem_erase hb
    have hb' : fiberFrom (some (d, sgn)) w b = w b - 2 := by simp [fiberFrom, hbd]
    rw [hb', Real.norm_eq_abs, sq_abs]
  rw [h1, h2, fiberRad]
  ring

/-- `fiberFrom f` maps nonnegative points in `fiberTarget f` into the closed unit ball. -/
lemma norm_fiberFrom_le_one {n : ℕ} (f : Option (Fin (n + 1) × Bool))
    {w : EuclideanSpace ℝ (Fin (n + 1))} (hw_nn : ∀ a, 0 ≤ w a) (hw : w ∈ fiberTarget f) :
    ‖fiberFrom f w‖ ≤ 1 := by
  cases f with
  | none => exact le_of_lt hw
  | some p =>
    have hsq := norm_sq_fiberFrom_some p.1 p.2 hw
    have hle : ‖fiberFrom (some p) w‖ ^ 2 ≤ 1 := by linarith [hw_nn p.1]
    nlinarith [norm_nonneg (fiberFrom (some p) w)]

/-- `fiberFrom f` maps `fiberTarget f` into `fiberDom f`. -/
lemma fiberFrom_mem_dom {n : ℕ} (f : Option (Fin (n + 1) × Bool))
    {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : w ∈ fiberTarget f) :
    fiberFrom f w ∈ fiberDom f := by
  cases f with
  | none => exact hw
  | some p =>
    rcases p with ⟨d, sgn⟩
    have hd : fiberFrom (some (d, sgn)) w d = (if sgn then (1 : ℝ) else -1) * √(fiberRad d w) := by
      simp [fiberFrom]
    change 0 < (if sgn then (1 : ℝ) else -1) * fiberFrom (some (d, sgn)) w d
    rw [hd]
    have hsq : (if sgn then (1 : ℝ) else -1) * ((if sgn then (1 : ℝ) else -1) * √(fiberRad d w)) =
        √(fiberRad d w) := by cases sgn <;> simp
    rw [hsq]
    exact Real.sqrt_pos.mpr hw

/-- `fiberTo f` is a left inverse to `fiberFrom f` on `fiberTarget f`. -/
lemma fiberTo_fiberFrom {n : ℕ} (f : Option (Fin (n + 1) × Bool))
    {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : w ∈ fiberTarget f) :
    fiberTo f (fiberFrom f w) = w := by
  cases f with
  | none =>
    ext a; change (w a - 2) + 2 = w a; ring
  | some p =>
    rcases p with ⟨d, sgn⟩
    ext a
    change (if a = d then 1 - ‖fiberFrom (some (d, sgn)) w‖ ^ 2
      else fiberFrom (some (d, sgn)) w a + 2) = w a
    by_cases had : a = d
    · subst had; simp only [↓reduceIte, norm_sq_fiberFrom_some a sgn hw]; ring
    · simp [fiberFrom, had]

/-- The fiber chart domains `fiberDom f` cover `ℝ^{n + 1}`. -/
lemma exists_mem_fiberDom {n : ℕ} (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ f : Option (Fin (n + 1) × Bool), ξ ∈ fiberDom f := by
  by_cases hlt : ‖ξ‖ < 1
  · exact ⟨none, hlt⟩
  · have hne : ξ ≠ 0 := by
      intro h0; subst h0; simp at hlt
    have hex : ∃ d : Fin (n + 1), ξ d ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (by ext d; exact hall d)
    obtain ⟨d, hd⟩ := hex
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · exact ⟨some (d, false), by change 0 < (-1 : ℝ) * ξ d; linarith⟩
    · exact ⟨some (d, true), by change 0 < (1 : ℝ) * ξ d; linarith⟩

end FiberCharts

namespace AdaptedAtlas

universe u

section BaseShift

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- Translation vector shifting `A.box i` into `EuclideanQuadrant (n + 1)` while fixing
coordinate `0`. -/
def baseShiftVec (i : Fin A.card) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun a : Fin (n + 1) ↦
    if a = 0 then 0 else (A.extChart i (A.center i)) a - A.radius i

/-- Shift `A.box i` into the nonnegative quadrant. -/
def baseShift (i : Fin A.card) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  z - A.baseShiftVec i

/-- Inverse of `baseShift i`. -/
def baseUnshift (i : Fin A.card) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  u + A.baseShiftVec i

/-- `baseUnshift i` is a left inverse to `baseShift i`. -/
@[simp] lemma baseUnshift_baseShift (i : Fin A.card) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    A.baseUnshift i (A.baseShift i z) = z := sub_add_cancel z _

/-- `baseShift i` is a left inverse to `baseUnshift i`. -/
@[simp] lemma baseShift_baseUnshift (i : Fin A.card) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    A.baseShift i (A.baseUnshift i u) = u := add_sub_cancel_right u _

/-- `baseUnshift i` preserves the `0`-th coordinate. -/
@[simp] lemma baseUnshift_zero (i : Fin A.card) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    (A.baseUnshift i u) 0 = u 0 := by
  simp [baseUnshift, baseShiftVec]

/-- `baseShift i` maps `A.box i` into the nonnegative quadrant. -/
lemma baseShift_nonneg_of_mem_box {i : Fin A.card} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ A.box i) (a : Fin (n + 1)) : 0 ≤ (A.baseShift i z) a := by
  rw [A.box_def] at hz
  cases hbi : A.isBdy i
  · simp only [hbi, Bool.false_eq_true, ↓reduceIte, mem_openCube_iff] at hz
    have h2r : 2 * A.radius i < (A.extChart i (A.center i)) 0 := by
      rw [A.extChart_def]; exact A.two_radius_lt_of_not_isBdy i hbi
    change 0 ≤ z a - (if a = 0 then 0 else (A.extChart i (A.center i)) a - A.radius i)
    split_ifs with ha0
    · subst ha0; linarith [(hz 0).1, A.radius_pos i]
    · linarith [(hz a).1]
  · simp only [hbi, ↓reduceIte, mem_halfCube_iff] at hz
    change 0 ≤ z a - (if a = 0 then 0 else (A.extChart i (A.center i)) a - A.radius i)
    refine Fin.cases ?_ (fun j ↦ ?_) a
    · simp only [↓reduceIte, sub_zero]; exact hz.1.1
    · simp only [Fin.succ_ne_zero, ↓reduceIte]; linarith [(hz.2 j).1]

/-- The base preimage of `A.box i` in `EuclideanQuadrant (2 * n + 2)` is open. -/
lemma isOpen_baseTarget (i : Fin A.card) :
    IsOpen {v : EuclideanQuadrant (2 * n + 2) | A.baseUnshift i (splitBase v.1) ∈ A.box i} := by
  rw [A.box_def]
  cases A.isBdy i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hcont : Continuous (fun v : EuclideanQuadrant (2 * n + 2) ↦
        A.baseUnshift i (splitBase v.1)) :=
      (splitBase.continuous.comp continuous_subtype_val).add continuous_const
    exact (isOpen_openCube _ _).preimage hcont
  · simp only [↓reduceIte]
    have heq : {v : EuclideanQuadrant (2 * n + 2) |
          A.baseUnshift i (splitBase v.1) ∈ halfCube (A.extChart i (A.center i)) (A.radius i)} =
        {v : EuclideanQuadrant (2 * n + 2) | (splitBase v.1) 0 < A.radius i} ∩
          ⋂ j : Fin n,
            {v : EuclideanQuadrant (2 * n + 2) |
              0 < (splitBase v.1) j.succ ∧ (splitBase v.1) j.succ < 2 * A.radius i} := by
      ext v
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_halfCube_iff]
      have hv0 : 0 ≤ (splitBase v.1) 0 := by
        rw [splitBase_apply]; exact v.2 ⟨0, by omega⟩
      have hsucc : ∀ j : Fin n,
          (A.baseUnshift i (splitBase v.1)) j.succ =
            (splitBase v.1) j.succ + ((A.extChart i (A.center i)) j.succ - A.radius i) :=
        fun j ↦ by simp [baseUnshift, baseShiftVec]
      constructor
      · intro hv
        refine ⟨by simpa only [baseUnshift_zero] using hv.1.2, fun j ↦ ?_⟩
        have hj := hv.2 j
        rw [hsucc j] at hj
        exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
      · rintro ⟨h0, hj⟩
        refine ⟨⟨by simpa only [baseUnshift_zero] using hv0,
          by simpa only [baseUnshift_zero] using h0⟩, fun j ↦ ?_⟩
        rw [hsucc j]
        exact ⟨by linarith [(hj j).1], by linarith [(hj j).2]⟩
    rw [heq]
    have hcoord : ∀ a : Fin (n + 1),
        Continuous (fun v : EuclideanQuadrant (2 * n + 2) ↦ (splitBase v.1) a) := fun a ↦
      (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
        (splitBase.continuous.comp continuous_subtype_val)
    exact (isOpen_lt (hcoord 0) continuous_const).inter
      (isOpen_iInter_of_finite fun j ↦
        (isOpen_lt continuous_const (hcoord j.succ)).inter
          (isOpen_lt (hcoord j.succ) continuous_const))

end BaseShift

section PhaseSpace

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- The compactified semiclassical $\mathrm{b}$-cotangent bundle ${}^{\mathrm{b}}\overline{T}^* X$,
realized as the closed unit disk bundle inside $X \times \mathrm{FiberAmbient}(A)$. -/
@[expose] def Phase : Type u :=
  {p : X × A.FiberAmbient // A.fiberProj p.1 p.2 = p.2 ∧ ‖p.2‖ ≤ 1}

/-- Subspace topology on `A.Phase` inherited from `X × A.FiberAmbient`. -/
instance : TopologicalSpace A.Phase :=
  inferInstanceAs (TopologicalSpace {p : X × A.FiberAmbient //
    A.fiberProj p.1 p.2 = p.2 ∧ ‖p.2‖ ≤ 1})

/-- Hausdorff separation on `A.Phase` inherited from `X × A.FiberAmbient`. -/
instance [T2Space X] : T2Space A.Phase :=
  inferInstanceAs (T2Space {p : X × A.FiberAmbient // A.fiberProj p.1 p.2 = p.2 ∧ ‖p.2‖ ≤ 1})

private lemma mem_range_quadrant {m : ℕ} {w : EuclideanSpace ℝ (Fin m)} :
    w ∈ Set.range (𝓡c m) ↔ ∀ k : Fin m, 0 ≤ w k := by
  change w ∈ Set.range (Subtype.val : EuclideanQuadrant m → _) ↔ _
  rw [range_euclideanQuadrant]; rfl

/-- Second-countability of `A.Phase` inherited from `X × A.FiberAmbient`. -/
instance [SecondCountableTopology X] : SecondCountableTopology A.Phase :=
  TopologicalSpace.secondCountableTopology_induced A.Phase (X × A.FiberAmbient) Subtype.val

/-- Compactness of `A.Phase` as a closed subset of `X × closedBall 0 1`. -/
instance [CompactSpace X] : CompactSpace A.Phase := by
  rw [← isCompact_univ_iff]
  have hclosed : IsClosed {p : X × A.FiberAmbient | A.fiberProj p.1 p.2 = p.2 ∧ ‖p.2‖ ≤ 1} :=
    (isClosed_eq A.fiberProj_continuous continuous_snd).inter
      (isClosed_le continuous_snd.norm continuous_const)
  have hcomp : IsCompact ((Set.univ : Set X) ×ˢ Metric.closedBall (0 : A.FiberAmbient) 1) :=
    isCompact_univ.prod (isCompact_closedBall 0 1)
  have hsub : {p : X × A.FiberAmbient | A.fiberProj p.1 p.2 = p.2 ∧ ‖p.2‖ ≤ 1} ⊆
      (Set.univ : Set X) ×ˢ Metric.closedBall (0 : A.FiberAmbient) 1 :=
    fun p hp ↦ ⟨trivial, by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2⟩
  exact isCompact_iff_isCompact_univ.mp (hcomp.of_isClosed_subset hclosed hsub)

/-- Base point projection of `q : A.Phase`. -/
def Phase.base {A : AdaptedAtlas ρ} (q : A.Phase) : X := q.1.1

/-- Ambient fiber vector of `q : A.Phase`. -/
def Phase.fiber {A : AdaptedAtlas ρ} (q : A.Phase) : A.FiberAmbient := q.1.2

/-- Every point `q : A.Phase` satisfies `A.fiberProj q.base q.fiber = q.fiber`. -/
lemma Phase.fiberProj_eq {A : AdaptedAtlas ρ} (q : A.Phase) :
    A.fiberProj q.base q.fiber = q.fiber := q.2.1

/-- Every point `q : A.Phase` has fiber norm at most `1`. -/
lemma Phase.norm_le_one {A : AdaptedAtlas ρ} (q : A.Phase) : ‖q.fiber‖ ≤ 1 := q.2.2

/-- Extensionality for `A.Phase` by base point and ambient fiber vector. -/
@[ext] lemma Phase.ext {A : AdaptedAtlas ρ} {q₁ q₂ : A.Phase}
    (hb : q₁.base = q₂.base) (hf : q₁.fiber = q₂.fiber) : q₁ = q₂ :=
  Subtype.ext (Prod.ext hb hf)

/-- The subtype inclusion `A.Phase → X × A.FiberAmbient` is a topological inducing map. -/
lemma isInducing_phaseVal :
    Topology.IsInducing (Subtype.val : A.Phase → X × A.FiberAmbient) :=
  ⟨rfl⟩

/-- First projection of `q.1` equals `q.base`. -/
@[simp] lemma Phase.val_fst {A : AdaptedAtlas ρ} (q : A.Phase) : q.1.1 = q.base := by
  unfold Phase.base; rfl

/-- Second projection of `q.1` equals `q.fiber`. -/
@[simp] lemma Phase.val_snd {A : AdaptedAtlas ρ} (q : A.Phase) : q.1.2 = q.fiber := by
  unfold Phase.fiber; rfl

/-- Orthonormal fiber coordinates of `q : A.Phase` in chart `k`. -/
def Phase.fiberCoord {A : AdaptedAtlas ρ} (k : Fin A.card) (q : A.Phase) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  A.orthoFrameAdj k q.base q.fiber

/-- Orthonormal fiber coordinates preserve the fiber norm over `A.chartOpen k`. -/
lemma Phase.norm_fiberCoord {A : AdaptedAtlas ρ} {k : Fin A.card} {q : A.Phase}
    (hq : q.base ∈ A.chartOpen k) :
    ‖q.fiberCoord k‖ = ‖q.fiber‖ :=
  A.norm_orthoFrameAdj_of_fiberProj hq q.fiberProj_eq

/-- Orthonormal fiber coordinates of `q : A.Phase` lie in the closed unit ball. -/
lemma Phase.norm_fiberCoord_le_one {A : AdaptedAtlas ρ} {k : Fin A.card} {q : A.Phase}
    (hq : q.base ∈ A.chartOpen k) :
    ‖q.fiberCoord k‖ ≤ 1 := by
  rw [q.norm_fiberCoord hq]; exact q.norm_le_one

/-- `A.orthoFrame k` reconstructs `q.fiber` from `q.fiberCoord k`. -/
lemma Phase.orthoFrame_fiberCoord {A : AdaptedAtlas ρ} {k : Fin A.card} {q : A.Phase}
    (hq : q.base ∈ A.chartOpen k) :
    A.orthoFrame k q.base (q.fiberCoord k) = q.fiber := by
  rw [Phase.fiberCoord, ← A.fiberProj_eq_of_mem_chartOpen hq, q.fiberProj_eq]

/-- Construct a point of `A.Phase` from base point `x ∈ A.chartOpen k` and orthonormal fiber
coordinate `ξ` with `‖ξ‖ ≤ 1`. -/
def mkOrtho (k : Fin A.card) (x : X) (hx : x ∈ A.chartOpen k)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ‖ξ‖ ≤ 1) : A.Phase :=
  ⟨(x, A.orthoFrame k x ξ), A.fiberProj_orthoFrame hx ξ, by rwa [A.norm_orthoFrame hx]⟩

/-- Base point of `A.mkOrtho k x hx ξ hξ` is `x`. -/
@[simp] lemma mkOrtho_base (k : Fin A.card) (x : X) (hx : x ∈ A.chartOpen k)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ‖ξ‖ ≤ 1) :
    (A.mkOrtho k x hx ξ hξ).base = x := by
  unfold mkOrtho Phase.base; rfl

/-- Ambient fiber vector of `A.mkOrtho k x hx ξ hξ` is `A.orthoFrame k x ξ`. -/
@[simp] lemma mkOrtho_fiber (k : Fin A.card) (x : X) (hx : x ∈ A.chartOpen k)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ‖ξ‖ ≤ 1) :
    (A.mkOrtho k x hx ξ hξ).fiber = A.orthoFrame k x ξ := by
  unfold mkOrtho Phase.fiber; rfl

/-- Chart-`k` orthonormal fiber coordinate of `A.mkOrtho k x hx ξ hξ` is `ξ`. -/
@[simp] lemma mkOrtho_fiberCoord (k : Fin A.card) (x : X) (hx : x ∈ A.chartOpen k)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ‖ξ‖ ≤ 1) :
    (A.mkOrtho k x hx ξ hξ).fiberCoord k = ξ :=
  A.orthoFrameAdj_orthoFrame hx ξ

/-- Zero-section point of `A.Phase` over `x : X`. -/
def zeroPhase (x : X) : A.Phase :=
  ⟨(x, 0), A.fiberProj_zero x, by simp⟩

/-- Base point of `A.zeroPhase x` is `x`. -/
@[simp] lemma zeroPhase_base (x : X) : (A.zeroPhase x).base = x := by
  unfold zeroPhase Phase.base; rfl

/-- Ambient fiber vector of `A.zeroPhase x` is `0`. -/
@[simp] lemma zeroPhase_fiber (x : X) : (A.zeroPhase x).fiber = 0 := by
  unfold zeroPhase Phase.fiber; rfl

/-- Coordinate chart on `A.Phase` indexed by `(i, f) : Fin A.card × Option (Fin (n + 1) × Bool)`
taking values in `EuclideanQuadrant (2 * n + 2)`. -/
def phaseChart (idx : Fin A.card × Option (Fin (n + 1) × Bool)) :
    OpenPartialHomeomorph A.Phase (EuclideanQuadrant (2 * n + 2)) where
  toFun q :=
    (𝓡c (2 * n + 2)).symm (joinVec (A.baseShift idx.1 (A.extChart idx.1 q.base),
      fiberTo idx.2 (q.fiberCoord idx.1)))
  invFun v :=
    @dite _ (A.baseUnshift idx.1 (splitBase v.1) ∈ A.box idx.1 ∧
        splitFiber v.1 ∈ fiberTarget idx.2) (Classical.propDecidable _)
      (fun hv ↦ A.mkOrtho idx.1 ((A.extChart idx.1).symm (A.baseUnshift idx.1 (splitBase v.1)))
        (A.mem_chartOpen_symm hv.1) (fiberFrom idx.2 (splitFiber v.1))
        (norm_fiberFrom_le_one idx.2 (fun a ↦ by
          rw [splitFiber_apply]; exact v.2 ⟨n + 1 + a.val, by omega⟩) hv.2))
      (fun _ ↦ A.zeroPhase (A.center idx.1))
  source := {q : A.Phase | q.base ∈ A.chartOpen idx.1 ∧ q.fiberCoord idx.1 ∈ fiberDom idx.2}
  target := {v : EuclideanQuadrant (2 * n + 2) |
    A.baseUnshift idx.1 (splitBase v.1) ∈ A.box idx.1 ∧ splitFiber v.1 ∈ fiberTarget idx.2}
  map_source' := by
    rintro q ⟨hqb, hqf⟩
    have hnn : ∀ k : Fin (2 * n + 2), 0 ≤ joinVec
        (A.baseShift idx.1 (A.extChart idx.1 q.base), fiberTo idx.2 (q.fiberCoord idx.1)) k :=
      (joinVec_nonneg_iff _ _).mpr
        ⟨A.baseShift_nonneg_of_mem_box hqb.2, fiberTo_nonneg idx.2 (q.norm_fiberCoord_le_one hqb)⟩
    have hval : ((𝓡c (2 * n + 2)).symm (joinVec
        (A.baseShift idx.1 (A.extChart idx.1 q.base), fiberTo idx.2 (q.fiberCoord idx.1)))).1 =
        joinVec (A.baseShift idx.1 (A.extChart idx.1 q.base),
          fiberTo idx.2 (q.fiberCoord idx.1)) :=
      (𝓡c (2 * n + 2)).right_inv (mem_range_quadrant.mpr hnn)
    simp only [mem_ofPred_eq, hval, splitBase_joinVec, splitFiber_joinVec, baseUnshift_baseShift]
    exact ⟨hqb.2, fiberTo_mem_target idx.2 hqf⟩
  map_target' := by
    rintro v ⟨hvb, hvf⟩
    simp only [mem_ofPred_eq, hvb, hvf, and_self, ↓reduceDIte, mkOrtho_base, mkOrtho_fiberCoord]
    exact ⟨A.mem_chartOpen_symm hvb, fiberFrom_mem_dom idx.2 hvf⟩
  left_inv' := by
    rintro q ⟨hqb, hqf⟩
    have hnn : ∀ k : Fin (2 * n + 2), 0 ≤ joinVec
        (A.baseShift idx.1 (A.extChart idx.1 q.base), fiberTo idx.2 (q.fiberCoord idx.1)) k :=
      (joinVec_nonneg_iff _ _).mpr
        ⟨A.baseShift_nonneg_of_mem_box hqb.2, fiberTo_nonneg idx.2 (q.norm_fiberCoord_le_one hqb)⟩
    have hval : ((𝓡c (2 * n + 2)).symm (joinVec
        (A.baseShift idx.1 (A.extChart idx.1 q.base), fiberTo idx.2 (q.fiberCoord idx.1)))).1 =
        joinVec (A.baseShift idx.1 (A.extChart idx.1 q.base),
          fiberTo idx.2 (q.fiberCoord idx.1)) :=
      (𝓡c (2 * n + 2)).right_inv (mem_range_quadrant.mpr hnn)
    have hcond : A.baseUnshift idx.1 (splitBase ((𝓡c (2 * n + 2)).symm (joinVec
        (A.baseShift idx.1 (A.extChart idx.1 q.base), fiberTo idx.2 (q.fiberCoord idx.1)))).1) ∈
          A.box idx.1 ∧
        splitFiber ((𝓡c (2 * n + 2)).symm (joinVec
          (A.baseShift idx.1 (A.extChart idx.1 q.base), fiberTo idx.2 (q.fiberCoord idx.1)))).1 ∈
          fiberTarget idx.2 := by
      simp only [hval, splitBase_joinVec, splitFiber_joinVec, baseUnshift_baseShift]
      exact ⟨hqb.2, fiberTo_mem_target idx.2 hqf⟩
    dsimp only
    simp only [hcond.1, hcond.2, and_self, ↓reduceDIte]
    apply Phase.ext
    · simp only [mkOrtho_base, hval, splitBase_joinVec, baseUnshift_baseShift]
      exact (A.extChart idx.1).left_inv hqb.1
    · simp only [mkOrtho_fiber, hval, splitBase_joinVec, splitFiber_joinVec,
        baseUnshift_baseShift, (A.extChart idx.1).left_inv hqb.1, fiberFrom_fiberTo idx.2 hqf]
      exact q.orthoFrame_fiberCoord hqb
  right_inv' := by
    rintro v ⟨hvb, hvf⟩
    dsimp only
    simp only [hvb, hvf, and_self, ↓reduceDIte]
    simp only [mkOrtho_base, mkOrtho_fiberCoord,
      (A.extChart idx.1).right_inv (A.box_subset_target idx.1 hvb),
      baseShift_baseUnshift, fiberTo_fiberFrom idx.2 hvf, joinVec_split]
    exact (𝓡c (2 * n + 2)).left_inv v
  open_source := by
    have hbase : Continuous (fun q : A.Phase ↦ q.base) :=
      continuous_fst.comp continuous_subtype_val
    have hfiber : Continuous (fun q : A.Phase ↦ q.fiber) :=
      continuous_snd.comp continuous_subtype_val
    have hfc_cont : ContinuousOn (fun q : A.Phase ↦ q.fiberCoord idx.1)
        {q : A.Phase | q.base ∈ A.chartOpen idx.1} := by
      have heq : (fun q : A.Phase ↦ q.fiberCoord idx.1) =
          fun q ↦ ∑ a : Fin (n + 1),
            ⟪A.orthoVec idx.1 q.base a, q.fiber⟫ • EuclideanSpace.single a (1 : ℝ) := by
        funext q; ext a
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single a]
        · simp [Phase.fiberCoord]
        · intro b _ hba; simp [Ne.symm hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [heq]
      refine continuousOn_finsetSum Finset.univ fun a _ ↦ ?_
      have ho : ContinuousOn (fun q : A.Phase ↦ A.orthoVec idx.1 q.base a)
          {q : A.Phase | q.base ∈ A.chartOpen idx.1} :=
        (A.orthoVec_contMDiffOn idx.1 a).continuousOn.comp hbase.continuousOn fun _ hq ↦ hq
      exact (ho.inner (𝕜 := ℝ) hfiber.continuousOn).smul continuousOn_const
    exact hfc_cont.isOpen_inter_preimage ((A.isOpen_chartOpen idx.1).preimage hbase)
      (isOpen_fiberDom idx.2)
  open_target :=
    (A.isOpen_baseTarget idx.1).inter
      ((isOpen_fiberTarget idx.2).preimage (splitFiber.continuous.comp continuous_subtype_val))
  continuousOn_toFun := by
    have hbase : Continuous (fun q : A.Phase ↦ q.base) :=
      continuous_fst.comp continuous_subtype_val
    have hfiber : Continuous (fun q : A.Phase ↦ q.fiber) :=
      continuous_snd.comp continuous_subtype_val
    have hext : ContinuousOn (fun q : A.Phase ↦ A.baseShift idx.1 (A.extChart idx.1 q.base))
        {q : A.Phase | q.base ∈ A.chartOpen idx.1 ∧ q.fiberCoord idx.1 ∈ fiberDom idx.2} := by
      have h1 : ContinuousOn (fun q : A.Phase ↦ A.extChart idx.1 q.base)
          {q : A.Phase | q.base ∈ A.chartOpen idx.1 ∧ q.fiberCoord idx.1 ∈ fiberDom idx.2} := by
        rw [A.extChart_def]
        exact (continuousOn_extChartAt (A.center idx.1)).comp hbase.continuousOn fun _ hq ↦
          (A.extChart_def idx.1) ▸ hq.1.1
      exact h1.sub continuousOn_const
    have hfc : ContinuousOn (fun q : A.Phase ↦ q.fiberCoord idx.1)
        {q : A.Phase | q.base ∈ A.chartOpen idx.1 ∧ q.fiberCoord idx.1 ∈ fiberDom idx.2} := by
      have heq : (fun q : A.Phase ↦ q.fiberCoord idx.1) =
          fun q ↦ ∑ a : Fin (n + 1),
            ⟪A.orthoVec idx.1 q.base a, q.fiber⟫ • EuclideanSpace.single a (1 : ℝ) := by
        funext q; ext a
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single a]
        · simp [Phase.fiberCoord]
        · intro b _ hba; simp [Ne.symm hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [heq]
      refine continuousOn_finsetSum Finset.univ fun a _ ↦ ?_
      have ho : ContinuousOn (fun q : A.Phase ↦ A.orthoVec idx.1 q.base a)
          {q : A.Phase | q.base ∈ A.chartOpen idx.1 ∧ q.fiberCoord idx.1 ∈ fiberDom idx.2} :=
        (A.orthoVec_contMDiffOn idx.1 a).continuousOn.comp hbase.continuousOn fun _ hq ↦ hq.1
      exact (ho.inner (𝕜 := ℝ) hfiber.continuousOn).smul continuousOn_const
    have hft : ContinuousOn (fun q : A.Phase ↦ fiberTo idx.2 (q.fiberCoord idx.1))
        {q : A.Phase | q.base ∈ A.chartOpen idx.1 ∧ q.fiberCoord idx.1 ∈ fiberDom idx.2} :=
      (fiberTo_contDiff idx.2).continuous.comp_continuousOn hfc
    exact (𝓡c (2 * n + 2)).continuous_symm.comp_continuousOn
      (joinVec.continuous.comp_continuousOn (hext.prodMk hft))
  continuousOn_invFun := by
    let T := {v : EuclideanQuadrant (2 * n + 2) |
      A.baseUnshift idx.1 (splitBase v.1) ∈ A.box idx.1 ∧ splitFiber v.1 ∈ fiberTarget idx.2}
    have hbx : ContinuousOn
        (fun v : EuclideanQuadrant (2 * n + 2) ↦
          (A.extChart idx.1).symm (A.baseUnshift idx.1 (splitBase v.1))) T := by
      have h1 : Continuous (fun v : EuclideanQuadrant (2 * n + 2) ↦
          A.baseUnshift idx.1 (splitBase v.1)) :=
        (splitBase.continuous.comp continuous_subtype_val).add continuous_const
      rw [A.extChart_def]
      exact (continuousOn_extChartAt_symm (A.center idx.1)).comp h1.continuousOn fun _ hv ↦
        (A.extChart_def idx.1) ▸ A.box_subset_target idx.1 hv.1
    have hff : ContinuousOn (fun v : EuclideanQuadrant (2 * n + 2) ↦
        fiberFrom idx.2 (splitFiber v.1)) T :=
      (fiberFrom_contDiffOn idx.2).continuousOn.comp
        (splitFiber.continuous.comp continuous_subtype_val).continuousOn fun _ hv ↦ hv.2
    have hof : ContinuousOn (fun v : EuclideanQuadrant (2 * n + 2) ↦
        A.orthoFrame idx.1 ((A.extChart idx.1).symm (A.baseUnshift idx.1 (splitBase v.1)))
          (fiberFrom idx.2 (splitFiber v.1))) T := by
      simp_rw [A.orthoFrame_apply]
      refine continuousOn_finsetSum Finset.univ fun a _ ↦ ?_
      have hc : ContinuousOn (fun v : EuclideanQuadrant (2 * n + 2) ↦
          (fiberFrom idx.2 (splitFiber v.1)) a) T :=
        (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp_continuousOn hff
      have ho : ContinuousOn (fun v : EuclideanQuadrant (2 * n + 2) ↦
          A.orthoVec idx.1 ((A.extChart idx.1).symm (A.baseUnshift idx.1 (splitBase v.1))) a) T :=
        (A.orthoVec_contMDiffOn idx.1 a).continuousOn.comp hbx fun _ hv ↦
          A.mem_chartOpen_symm hv.1
      exact hc.smul ho
    have hval : ContinuousOn (fun v : EuclideanQuadrant (2 * n + 2) ↦
        (@dite _ (A.baseUnshift idx.1 (splitBase v.1) ∈ A.box idx.1 ∧
            splitFiber v.1 ∈ fiberTarget idx.2) (Classical.propDecidable _)
          (fun hv ↦ A.mkOrtho idx.1 ((A.extChart idx.1).symm (A.baseUnshift idx.1 (splitBase v.1)))
            (A.mem_chartOpen_symm hv.1) (fiberFrom idx.2 (splitFiber v.1))
            (norm_fiberFrom_le_one idx.2 (fun a ↦ by
              rw [splitFiber_apply]; exact v.2 ⟨n + 1 + a.val, by omega⟩) hv.2))
          (fun _ ↦ A.zeroPhase (A.center idx.1))).1) T := by
      refine (hbx.prodMk hof).congr fun v hv ↦ ?_
      simp only [hv.1, hv.2, and_self, ↓reduceDIte, mkOrtho]
    exact continuousOn_iff_continuous_domRestrict.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hval).subtype_mk _)

/-- Every point of `A.Phase` lies in the source of some `A.phaseChart idx`. -/
lemma exists_mem_phaseChart (q : A.Phase) :
    ∃ idx : Fin A.card × Option (Fin (n + 1) × Bool), q ∈ (A.phaseChart idx).source := by
  obtain ⟨i, hi⟩ := A.exists_mem_chartOpen q.base
  obtain ⟨f, hf⟩ := exists_mem_fiberDom (q.fiberCoord i)
  exact ⟨(i, f), hi, hf⟩

/-- Canonical charted-space structure on `A.Phase` modeled on `EuclideanQuadrant (2 * n + 2)`. -/
instance chartedPhase : ChartedSpace (EuclideanQuadrant (2 * n + 2)) A.Phase where
  atlas := Set.range A.phaseChart
  chartAt q := A.phaseChart (Classical.choose (A.exists_mem_phaseChart q))
  mem_chart_source q := Classical.choose_spec (A.exists_mem_phaseChart q)
  chart_mem_atlas _ := Set.mem_range_self _

/-- Canonical smooth corner-manifold structure on `A.Phase` with model `𝓡c (2 * n + 2)`. -/
instance isManifoldPhase : IsManifold (𝓡c (2 * n + 2)) ∞ A.Phase := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨⟨i, f⟩, rfl⟩ ⟨⟨j, g⟩, rfl⟩
  let S : Set (EuclideanSpace ℝ (Fin (2 * n + 2))) :=
    (𝓡c (2 * n + 2)).symm ⁻¹' ((A.phaseChart (i, f)).symm ≫ₕ A.phaseChart (j, g)).source ∩
      Set.range (𝓡c (2 * n + 2))
  intro v hv
  have hv_mem : ∀ w ∈ S,
      A.baseUnshift i (splitBase w) ∈ A.box i ∧
      splitFiber w ∈ fiberTarget f ∧
      (A.extChart i).symm (A.baseUnshift i (splitBase w)) ∈ A.chartOpen i ∩ A.chartOpen j := by
    intro w hw
    have hws : ((𝓡c (2 * n + 2)).symm w).1 = w := (𝓡c (2 * n + 2)).right_inv hw.2
    have hsrc := hw.1
    rw [OpenPartialHomeomorph.trans_source] at hsrc
    have h1 : A.baseUnshift i (splitBase w) ∈ A.box i ∧ splitFiber w ∈ fiberTarget f := by
      simpa only [phaseChart, OpenPartialHomeomorph.symm_source, mem_preimage, mem_ofPred_eq,
        hws] using hsrc.1
    have h2 : (A.extChart i).symm (A.baseUnshift i (splitBase w)) ∈ A.chartOpen j := by
      have h2' := hsrc.2
      change ((A.phaseChart (i, f)).invFun ((𝓡c (2 * n + 2)).symm w)).base ∈ A.chartOpen j ∧ _
        at h2'
      simp only [phaseChart, hws, h1.1, h1.2, and_self, ↓reduceDIte, mkOrtho_base] at h2'
      exact h2'.1
    exact ⟨h1.1, h1.2, A.mem_chartOpen_symm h1.1, h2⟩
  have hFormula : EqOn ((𝓡c (2 * n + 2)) ∘
        ((A.phaseChart (i, f)).symm ≫ₕ A.phaseChart (j, g)) ∘ (𝓡c (2 * n + 2)).symm)
      (fun w ↦ joinVec
        (A.baseShift j (A.extChart j ((A.extChart i).symm (A.baseUnshift i (splitBase w)))),
         fiberTo g (A.orthoRot j i ((A.extChart i).symm (A.baseUnshift i (splitBase w)))
           (fiberFrom f (splitFiber w))))) S := by
    intro w hw
    obtain ⟨hwb, hwf, hwi, hwj⟩ := hv_mem w hw
    have hwnn : ∀ k : Fin (2 * n + 2), 0 ≤ w k := mem_range_quadrant.mp hw.2
    have hws : ((𝓡c (2 * n + 2)).symm w).1 = w := (𝓡c (2 * n + 2)).right_inv hw.2
    set x := (A.extChart i).symm (A.baseUnshift i (splitBase w))
    set ξ := fiberFrom f (splitFiber w)
    have hξ : ‖ξ‖ ≤ 1 := norm_fiberFrom_le_one f
      (fun a ↦ by rw [splitFiber_apply]; exact hwnn ⟨n + 1 + a.val, by omega⟩) hwf
    have hq : (A.phaseChart (i, f)).symm ((𝓡c (2 * n + 2)).symm w) =
        A.mkOrtho i x hwi ξ hξ := by
      change (A.phaseChart (i, f)).invFun ((𝓡c (2 * n + 2)).symm w) = _
      simp only [phaseChart, hws, hwb, hwf, and_self, ↓reduceDIte]
      rfl
    have hfc : (A.mkOrtho i x hwi ξ hξ).fiberCoord j = A.orthoRot j i x ξ := by
      ext a
      rw [Phase.fiberCoord, mkOrtho_base, mkOrtho_fiber, A.orthoFrameAdj_apply,
        A.orthoFrame_apply, inner_sum, A.orthoRot_apply_coord]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [real_inner_smul_right, mul_comm]
    have hxb : A.extChart j x ∈ A.box j := hwj.2
    have hξj : ‖A.orthoRot j i x ξ‖ ≤ 1 := by rwa [A.norm_orthoRot hwj hwi]
    have hnn_out : ∀ k : Fin (2 * n + 2), 0 ≤ joinVec
        (A.baseShift j (A.extChart j x), fiberTo g (A.orthoRot j i x ξ)) k :=
      (joinVec_nonneg_iff _ _).mpr ⟨A.baseShift_nonneg_of_mem_box hxb, fiberTo_nonneg g hξj⟩
    change (𝓡c (2 * n + 2)) ((A.phaseChart (j, g))
      ((A.phaseChart (i, f)).symm ((𝓡c (2 * n + 2)).symm w))) = _
    rw [hq]
    change (𝓡c (2 * n + 2)) ((𝓡c (2 * n + 2)).symm
      (joinVec (A.baseShift j (A.extChart j x), fiberTo g ((A.mkOrtho i x hwi ξ hξ).fiberCoord j))))
      = _
    rw [hfc]
    exact (𝓡c (2 * n + 2)).right_inv (mem_range_quadrant.mpr hnn_out)
  obtain ⟨hvb, hvf, hvi, hvj⟩ := hv_mem v hv
  have hu_map : MapsTo (fun w ↦ A.baseUnshift i (splitBase w)) S (A.box i) :=
    fun w hw ↦ (hv_mem w hw).1
  have hu_cd : ContDiffWithinAt ℝ ∞ (fun w ↦ A.baseUnshift i (splitBase w)) S v :=
    (splitBase.contDiff.add contDiff_const).contDiffWithinAt
  have hbase_cd : ContDiffWithinAt ℝ ∞
      (fun w ↦ A.baseShift j (A.extChart j ((A.extChart i).symm (A.baseUnshift i (splitBase w)))))
      S v := by
    have htr : ContDiffWithinAt ℝ ∞ (A.extChart j ∘ (A.extChart i).symm)
        (Set.range (𝓡∂ (n + 1))) (A.baseUnshift i (splitBase v)) := by
      have hsrc_i : (A.extChart i).symm (A.baseUnshift i (splitBase v)) ∈
          (chartAt (EuclideanHalfSpace (n + 1)) (A.center i)).source :=
        (A.extChart_source_eq i).symm ▸ hvi.1
      have hsrc_j : (A.extChart i).symm (A.baseUnshift i (splitBase v)) ∈
          (chartAt (EuclideanHalfSpace (n + 1)) (A.center j)).source :=
        (A.extChart_source_eq j).symm ▸ hvj.1
      have hrv : A.extChart i ((A.extChart i).symm (A.baseUnshift i (splitBase v))) =
          A.baseUnshift i (splitBase v) :=
        (A.extChart i).right_inv (A.box_subset_target i hvb)
      rw [← hrv, A.extChart_def j, A.extChart_def i]
      exact (𝓡∂ (n + 1)).contDiffWithinAt_extendCoordChange'
        (IsManifold.chart_mem_maximalAtlas (A.center i))
        (IsManifold.chart_mem_maximalAtlas (A.center j)) hsrc_i hsrc_j
    have hcomp : ContDiffWithinAt ℝ ∞
        ((A.extChart j ∘ (A.extChart i).symm) ∘ (fun w ↦ A.baseUnshift i (splitBase w))) S v :=
      ContDiffWithinAt.comp v htr hu_cd (hu_map.mono_right (A.box_subset_range i))
    exact hcomp.sub contDiffWithinAt_const
  have hff_cd : ContDiffWithinAt ℝ ∞ (fun w ↦ fiberFrom f (splitFiber w)) S v :=
    ((fiberFrom_contDiffOn f) _ hvf).comp v splitFiber.contDiff.contDiffWithinAt
      fun w hw ↦ (hv_mem w hw).2.1
  have hrot_entry : ∀ a b : Fin (n + 1), ContDiffWithinAt ℝ ∞
      (fun w ↦ ⟪A.orthoVec j ((A.extChart i).symm (A.baseUnshift i (splitBase w))) a,
        A.orthoVec i ((A.extChart i).symm (A.baseUnshift i (splitBase w))) b⟫) S v := by
    intro a b
    have h1 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡∂ (n + 1)) ∞
        (A.extChart i).symm (A.box i) (A.baseUnshift i (splitBase v)) := by
      rw [A.extChart_def]
      exact (contMDiffOn_extChartAt_symm (A.center i)).mono
        ((A.extChart_def i) ▸ A.box_subset_target i) _ hvb
    have h2 : ContMDiffWithinAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞
        (fun x ↦ ⟪A.orthoVec j x a, A.orthoVec i x b⟫) (A.chartOpen j ∩ A.chartOpen i)
        ((A.extChart i).symm (A.baseUnshift i (splitBase v))) :=
      (A.orthoRot_entry_contMDiffOn j i a b) _ ⟨hvj, hvi⟩
    have hsymm_cd : ContDiffWithinAt ℝ ∞
        (fun z ↦ ⟪A.orthoVec j ((A.extChart i).symm z) a,
          A.orthoVec i ((A.extChart i).symm z) b⟫)
        (A.box i ∩ (A.extChart i).symm ⁻¹' (A.chartOpen j ∩ A.chartOpen i))
        (A.baseUnshift i (splitBase v)) := by
      let Uij : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
        A.box i ∩ (A.extChart i).symm ⁻¹' (A.chartOpen j ∩ A.chartOpen i)
      have hm : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) ∞
          ((fun x ↦ ⟪A.orthoVec j x a, A.orthoVec i x b⟫) ∘ (A.extChart i).symm)
          Uij (A.baseUnshift i (splitBase v)) :=
        h2.comp (A.baseUnshift i (splitBase v)) (h1.mono (t := Uij) inter_subset_left)
          (fun _ hz ↦ hz.2)
      exact hm.contDiffWithinAt
    exact ContDiffWithinAt.comp
      (g := fun z ↦ ⟪A.orthoVec j ((A.extChart i).symm z) a,
        A.orthoVec i ((A.extChart i).symm z) b⟫)
      v hsymm_cd hu_cd fun w hw ↦
        ⟨(hv_mem w hw).1, (hv_mem w hw).2.2.2, (hv_mem w hw).2.2.1⟩
  have hrot_cd : ContDiffWithinAt ℝ ∞
      (fun w ↦ A.orthoRot j i ((A.extChart i).symm (A.baseUnshift i (splitBase w)))
        (fiberFrom f (splitFiber w))) S v := by
    have heq : (fun w ↦ A.orthoRot j i ((A.extChart i).symm (A.baseUnshift i (splitBase w)))
          (fiberFrom f (splitFiber w))) =
        fun w ↦ ∑ a : Fin (n + 1),
          (∑ b : Fin (n + 1),
            ⟪A.orthoVec j ((A.extChart i).symm (A.baseUnshift i (splitBase w))) a,
              A.orthoVec i ((A.extChart i).symm (A.baseUnshift i (splitBase w))) b⟫ *
            (fiberFrom f (splitFiber w)) b) • EuclideanSpace.single a (1 : ℝ) := by
      funext w; ext a
      symm
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single a]
      · simp [A.orthoRot_apply_coord]
      · intro c _ hca; simp [Ne.symm hca]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [heq]
    refine ContDiffWithinAt.sum fun a _ ↦ ?_
    have hsum : ContDiffWithinAt ℝ ∞
        (fun w ↦ ∑ b : Fin (n + 1),
          ⟪A.orthoVec j ((A.extChart i).symm (A.baseUnshift i (splitBase w))) a,
            A.orthoVec i ((A.extChart i).symm (A.baseUnshift i (splitBase w))) b⟫ *
          (fiberFrom f (splitFiber w)) b) S v :=
      ContDiffWithinAt.sum fun b _ ↦ (hrot_entry a b).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.contDiffAt.comp_contDiffWithinAt v hff_cd)
    exact hsum.smul (contDiffWithinAt_const (c := EuclideanSpace.single a (1 : ℝ)))
  have hfib_cd : ContDiffWithinAt ℝ ∞
      (fun w ↦ fiberTo g (A.orthoRot j i ((A.extChart i).symm (A.baseUnshift i (splitBase w)))
        (fiberFrom f (splitFiber w)))) S v :=
    (fiberTo_contDiff g).contDiffAt.comp_contDiffWithinAt v hrot_cd
  exact (joinVec.contDiff.contDiffAt.comp_contDiffWithinAt v
    (hbase_cd.prodMk hfib_cd)).congr hFormula (hFormula hv)

end PhaseSpace

section PhaseAnalysis

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- The closed unit ball in `ℝ^{n + 1}` has the unique-differentiability property. -/
lemma uniqueDiffOn_closedBall_unit {n : ℕ} :
    UniqueDiffOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  refine uniqueDiffOn_convex (convex_closedBall 0 1) ⟨0, ?_⟩
  exact (Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall)
    (by simp [Metric.mem_ball])

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- `A.box i ×ˢ closedBall 0 1` has the unique-differentiability property. -/
lemma uniqueDiffOn_box_prod_closedBall (i : Fin A.card) :
    UniqueDiffOn ℝ (A.box i ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  (A.uniqueDiffOn_box i).prod uniqueDiffOn_closedBall_unit

/-- Local coordinate representative of `F : A.Phase → E` on `A.box i ×ˢ closedBall 0 1`. -/
def phaseLocalRep {E : Type*} [Zero E] (F : A.Phase → E) (i : Fin A.card)
    (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) : E :=
  @dite _ (p.1 ∈ A.box i ∧ ‖p.2‖ ≤ 1) (Classical.propDecidable _)
    (fun hp ↦ F (A.mkOrtho i ((A.extChart i).symm p.1) (A.mem_chartOpen_symm hp.1) p.2 hp.2))
    (fun _ ↦ 0)

/-- Evaluation of `A.phaseLocalRep F i` on `A.box i ×ˢ closedBall 0 1`. -/
lemma phaseLocalRep_eq {E : Type*} [Zero E] (F : A.Phase → E) {i : Fin A.card}
    {z ξ : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i) (hξ : ‖ξ‖ ≤ 1) :
    A.phaseLocalRep F i (z, ξ) =
      F (A.mkOrtho i ((A.extChart i).symm z) (A.mem_chartOpen_symm hz) ξ hξ) := by
  simp only [phaseLocalRep, hz, hξ, and_self, ↓reduceDIte]

/-- `A.phaseLocalRep F i` recovers `F q` from chart-`i` coordinates of `q`. -/
lemma phaseLocalRep_apply_phase {E : Type*} [Zero E] (F : A.Phase → E) {i : Fin A.card}
    {q : A.Phase} (hq : q.base ∈ A.chartOpen i) :
    A.phaseLocalRep F i (A.extChart i q.base, q.fiberCoord i) = F q := by
  rw [A.phaseLocalRep_eq F hq.2 (q.norm_fiberCoord_le_one hq)]
  congr 1
  apply Phase.ext
  · exact (A.extChart i).left_inv hq.1
  · simp only [mkOrtho_fiber, (A.extChart i).left_inv hq.1]
    exact q.orthoFrame_fiberCoord hq

/-- Bidirectional smoothness bridge (sufficient direction): a function on `A.Phase` whose local
representatives on `A.box i ×ˢ closedBall 0 1` are smooth is smooth on the corner manifold
`A.Phase`. -/
theorem contMDiff_phase_of_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : A.Phase → E}
    (hloc : ∀ i : Fin A.card, ∃ F_i :
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → E,
      ContDiffOn ℝ ∞ F_i (A.box i ×ˢ Metric.closedBall 0 1) ∧
      ∀ q : A.Phase, q.base ∈ A.chartOpen i →
        F q = F_i (A.extChart i q.base, q.fiberCoord i)) :
    ContMDiff (𝓡c (2 * n + 2)) 𝓘(ℝ, E) ∞ F := by
  intro q
  obtain ⟨⟨i, f⟩, hq_src⟩ := A.exists_mem_phaseChart q
  obtain ⟨F_i, hFi_cd, hFi_eq⟩ := hloc i
  have hmem_max : A.phaseChart (i, f) ∈ IsManifold.maximalAtlas (𝓡c (2 * n + 2)) ∞ A.Phase :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self (i, f))
  rw [contMDiffAt_iff_of_mem_maximalAtlas hmem_max (IsManifold.chart_mem_maximalAtlas (F q))
    hq_src (mem_univ _)]
  refine ⟨?_, ?_⟩
  · have hq_open : IsOpen (A.phaseChart (i, f)).source := (A.phaseChart (i, f)).open_source
    have hcont : ContinuousOn (fun p : A.Phase ↦ F_i (A.extChart i p.base, p.fiberCoord i))
        (A.phaseChart (i, f)).source := by
      have hbase : Continuous (fun p : A.Phase ↦ p.base) :=
        continuous_fst.comp continuous_subtype_val
      have hfiber : Continuous (fun p : A.Phase ↦ p.fiber) :=
        continuous_snd.comp continuous_subtype_val
      have hext : ContinuousOn (fun p : A.Phase ↦ A.extChart i p.base)
          (A.phaseChart (i, f)).source := by
        rw [A.extChart_def]
        exact (continuousOn_extChartAt (A.center i)).comp hbase.continuousOn fun _ hp ↦
          (A.extChart_def i) ▸ hp.1.1
      have hfc : ContinuousOn (fun p : A.Phase ↦ p.fiberCoord i)
          (A.phaseChart (i, f)).source := by
        have heq : (fun p : A.Phase ↦ p.fiberCoord i) =
            fun p ↦ ∑ a : Fin (n + 1),
              ⟪A.orthoVec i p.base a, p.fiber⟫ • EuclideanSpace.single a (1 : ℝ) := by
          funext p; ext a
          rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single a]
          · simp [Phase.fiberCoord]
          · intro b _ hba; simp [Ne.symm hba]
          · intro h; exact absurd (Finset.mem_univ a) h
        rw [heq]
        refine continuousOn_finsetSum Finset.univ fun a _ ↦ ?_
        have ho : ContinuousOn (fun p : A.Phase ↦ A.orthoVec i p.base a)
            (A.phaseChart (i, f)).source :=
          (A.orthoVec_contMDiffOn i a).continuousOn.comp hbase.continuousOn fun _ hp ↦ hp.1
        exact (ho.inner (𝕜 := ℝ) hfiber.continuousOn).smul continuousOn_const
      exact hFi_cd.continuousOn.comp (hext.prodMk hfc) fun p hp ↦
        ⟨hp.1.2, by simpa [Metric.mem_closedBall, dist_zero_right] using
          p.norm_fiberCoord_le_one hp.1⟩
    exact (hcont.congr fun p hp ↦ hFi_eq p hp.1).continuousAt (hq_open.mem_nhds hq_src)
  · let T : Set (EuclideanSpace ℝ (Fin (2 * n + 2))) :=
      (𝓡c (2 * n + 2)).symm ⁻¹' (A.phaseChart (i, f)).target ∩ Set.range (𝓡c (2 * n + 2))
    let v₀ : EuclideanSpace ℝ (Fin (2 * n + 2)) :=
      (𝓡c (2 * n + 2)) ((A.phaseChart (i, f)) q)
    have hv₀_mem : v₀ ∈ T := by
      refine ⟨?_, Set.mem_range_self _⟩
      rw [mem_preimage, (𝓡c (2 * n + 2)).left_inv]
      exact (A.phaseChart (i, f)).map_source hq_src
    have hT_sub : ∀ w ∈ T,
        A.baseUnshift i (splitBase w) ∈ A.box i ∧
        splitFiber w ∈ fiberTarget f ∧
        fiberFrom f (splitFiber w) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
      intro w hw
      have hwnn : ∀ k : Fin (2 * n + 2), 0 ≤ w k := mem_range_quadrant.mp hw.2
      have hws : ((𝓡c (2 * n + 2)).symm w).1 = w := (𝓡c (2 * n + 2)).right_inv hw.2
      have ht : A.baseUnshift i (splitBase w) ∈ A.box i ∧ splitFiber w ∈ fiberTarget f := by
        simpa only [phaseChart, mem_preimage, mem_ofPred_eq, hws] using hw.1
      refine ⟨ht.1, ht.2, ?_⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using
        norm_fiberFrom_le_one f
          (fun a ↦ by rw [splitFiber_apply]; exact hwnn ⟨n + 1 + a.val, by omega⟩) ht.2
    have hEq : EqOn (F ∘ (A.phaseChart (i, f)).symm ∘ (𝓡c (2 * n + 2)).symm)
        (fun w ↦ F_i (A.baseUnshift i (splitBase w), fiberFrom f (splitFiber w))) T := by
      intro w hw
      obtain ⟨hwb, hwf, _⟩ := hT_sub w hw
      have hwnn : ∀ k : Fin (2 * n + 2), 0 ≤ w k := mem_range_quadrant.mp hw.2
      have hws : ((𝓡c (2 * n + 2)).symm w).1 = w := (𝓡c (2 * n + 2)).right_inv hw.2
      have hq' : (A.phaseChart (i, f)).symm ((𝓡c (2 * n + 2)).symm w) =
          A.mkOrtho i ((A.extChart i).symm (A.baseUnshift i (splitBase w)))
            (A.mem_chartOpen_symm hwb) (fiberFrom f (splitFiber w))
            (norm_fiberFrom_le_one f
              (fun a ↦ by rw [splitFiber_apply]; exact hwnn ⟨n + 1 + a.val, by omega⟩) hwf) := by
        change (A.phaseChart (i, f)).invFun ((𝓡c (2 * n + 2)).symm w) = _
        simp only [phaseChart, hws, hwb, hwf, and_self, ↓reduceDIte]
      simp only [Function.comp_apply, hq']
      rw [hFi_eq _ (by simp only [mkOrtho_base]; exact A.mem_chartOpen_symm hwb)]
      simp only [mkOrtho_base, mkOrtho_fiberCoord,
        (A.extChart i).right_inv (A.box_subset_target i hwb)]
    have hmap_cd : ContDiffWithinAt ℝ ∞
        (fun w ↦ (A.baseUnshift i (splitBase w), fiberFrom f (splitFiber w))) T v₀ :=
      (splitBase.contDiff.add contDiff_const).contDiffWithinAt.prodMk
        (((fiberFrom_contDiffOn f) _ (hT_sub v₀ hv₀_mem).2.1).comp v₀
          splitFiber.contDiff.contDiffWithinAt fun w hw ↦ (hT_sub w hw).2.1)
    have hFi_v0 : ContDiffWithinAt ℝ ∞ F_i (A.box i ×ˢ Metric.closedBall 0 1)
        (A.baseUnshift i (splitBase v₀), fiberFrom f (splitFiber v₀)) :=
      hFi_cd _ ⟨(hT_sub v₀ hv₀_mem).1, (hT_sub v₀ hv₀_mem).2.2⟩
    have hmaps : MapsTo (fun w ↦ (A.baseUnshift i (splitBase w), fiberFrom f (splitFiber w)))
        T (A.box i ×ˢ Metric.closedBall 0 1) :=
      fun w hw ↦ ⟨(hT_sub w hw).1, (hT_sub w hw).2.2⟩
    have hcomp : ContDiffWithinAt ℝ ∞
        (fun w ↦ F_i (A.baseUnshift i (splitBase w), fiberFrom f (splitFiber w))) T v₀ :=
      hFi_v0.comp v₀ hmap_cd hmaps
    have hnhds : T ∈ 𝓝[Set.range (𝓡c (2 * n + 2))] v₀ :=
      Filter.inter_mem
        (nhdsWithin_le_nhds (((𝓡c (2 * n + 2)).continuous_symm.isOpen_preimage _
          (A.phaseChart (i, f)).open_target).mem_nhds hv₀_mem.1))
        self_mem_nhdsWithin
    exact (hcomp.congr hEq (hEq hv₀_mem)).mono_of_mem_nhdsWithin hnhds

/-- Bidirectional smoothness bridge (necessary direction): every smooth map on `A.Phase` has
smooth local representatives on `A.box i ×ˢ closedBall 0 1`. -/
theorem phaseLocalRep_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : A.Phase → E} (hF : ContMDiff (𝓡c (2 * n + 2)) 𝓘(ℝ, E) ∞ F) (i : Fin A.card) :
    ContDiffOn ℝ ∞ (A.phaseLocalRep F i) (A.box i ×ˢ Metric.closedBall 0 1) := by
  rintro ⟨z, ξ⟩ ⟨hz, hξ⟩
  have hξ_le : ‖ξ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
  obtain ⟨f, hf⟩ := exists_mem_fiberDom ξ
  let q : A.Phase := A.mkOrtho i ((A.extChart i).symm z) (A.mem_chartOpen_symm hz) ξ hξ_le
  have hq_src : q ∈ (A.phaseChart (i, f)).source := by
    simp only [phaseChart, mem_ofPred_eq, q, mkOrtho_base, mkOrtho_fiberCoord]
    exact ⟨A.mem_chartOpen_symm hz, hf⟩
  have hmem_max : A.phaseChart (i, f) ∈ IsManifold.maximalAtlas (𝓡c (2 * n + 2)) ∞ A.Phase :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self (i, f))
  have hF_cd : ContDiffWithinAt ℝ ∞
      (F ∘ (A.phaseChart (i, f)).symm ∘ (𝓡c (2 * n + 2)).symm)
      (Set.range (𝓡c (2 * n + 2))) ((𝓡c (2 * n + 2)) ((A.phaseChart (i, f)) q)) :=
    ((contMDiffAt_iff_of_mem_maximalAtlas hmem_max (IsManifold.chart_mem_maximalAtlas (F q))
      hq_src (mem_univ _)).mp (hF q)).2
  let Ψ : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (2 * n + 2)) :=
    fun p ↦ joinVec (A.baseShift i p.1, fiberTo f p.2)
  have hΨ_cd : ContDiff ℝ ∞ Ψ :=
    joinVec.contDiff.comp
      ((contDiff_fst.sub contDiff_const).prodMk ((fiberTo_contDiff f).comp contDiff_snd))
  have hΨ_q : Ψ (z, ξ) = (𝓡c (2 * n + 2)) ((A.phaseChart (i, f)) q) := by
    have hnn : ∀ k : Fin (2 * n + 2), 0 ≤ Ψ (z, ξ) k :=
      (joinVec_nonneg_iff _ _).mpr ⟨A.baseShift_nonneg_of_mem_box hz, fiberTo_nonneg f hξ_le⟩
    have hrz : A.extChart i ((A.extChart i).symm z) = z :=
      (A.extChart i).right_inv (A.box_subset_target i hz)
    change Ψ (z, ξ) = (𝓡c (2 * n + 2)) ((𝓡c (2 * n + 2)).symm
      (joinVec (A.baseShift i (A.extChart i q.base), fiberTo f (q.fiberCoord i))))
    simp only [q, mkOrtho_base, mkOrtho_fiberCoord, hrz]
    exact ((𝓡c (2 * n + 2)).right_inv (mem_range_quadrant.mpr hnn)).symm
  let U : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
    (Set.univ ×ˢ fiberDom f) ∩ (A.box i ×ˢ Metric.closedBall 0 1)
  have hU_nhds : U ∈ 𝓝[A.box i ×ˢ Metric.closedBall 0 1] (z, ξ) :=
    Filter.inter_mem
      (nhdsWithin_le_nhds ((isOpen_univ.prod (isOpen_fiberDom f)).mem_nhds ⟨trivial, hf⟩))
      self_mem_nhdsWithin
  have hEq : EqOn (A.phaseLocalRep F i)
      ((F ∘ (A.phaseChart (i, f)).symm ∘ (𝓡c (2 * n + 2)).symm) ∘ Ψ) U := by
    rintro ⟨z', ξ'⟩ ⟨⟨_, hf'⟩, ⟨hz', hξ'⟩⟩
    have hξ'_le : ‖ξ'‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ'
    rw [A.phaseLocalRep_eq F hz' hξ'_le]
    have hnn : ∀ k : Fin (2 * n + 2), 0 ≤ Ψ (z', ξ') k :=
      (joinVec_nonneg_iff _ _).mpr ⟨A.baseShift_nonneg_of_mem_box hz', fiberTo_nonneg f hξ'_le⟩
    have hws : ((𝓡c (2 * n + 2)).symm (Ψ (z', ξ'))).1 = Ψ (z', ξ') :=
      (𝓡c (2 * n + 2)).right_inv (mem_range_quadrant.mpr hnn)
    have hcond : A.baseUnshift i (splitBase ((𝓡c (2 * n + 2)).symm (Ψ (z', ξ'))).1) ∈ A.box i ∧
        splitFiber ((𝓡c (2 * n + 2)).symm (Ψ (z', ξ'))).1 ∈ fiberTarget f := by
      simp only [hws, Ψ, splitBase_joinVec, splitFiber_joinVec, baseUnshift_baseShift]
      exact ⟨hz', fiberTo_mem_target f hf'⟩
    change _ = F ((A.phaseChart (i, f)).invFun ((𝓡c (2 * n + 2)).symm (Ψ (z', ξ'))))
    simp only [phaseChart, hcond.1, hcond.2, and_self, ↓reduceDIte]
    congr 1
    apply Phase.ext
    · simp only [mkOrtho_base, hws, Ψ, splitBase_joinVec, baseUnshift_baseShift]
    · simp only [mkOrtho_fiber, hws, Ψ, splitBase_joinVec, splitFiber_joinVec,
        baseUnshift_baseShift, fiberFrom_fiberTo f hf']
  have hmaps : MapsTo Ψ U (Set.range (𝓡c (2 * n + 2))) := by
    rintro ⟨z', ξ'⟩ ⟨_, ⟨hz', hξ'⟩⟩
    have hξ'_le : ‖ξ'‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ'
    exact mem_range_quadrant.mpr ((joinVec_nonneg_iff _ _).mpr
      ⟨A.baseShift_nonneg_of_mem_box hz', fiberTo_nonneg f hξ'_le⟩)
  have hcomp : ContDiffWithinAt ℝ ∞
      ((F ∘ (A.phaseChart (i, f)).symm ∘ (𝓡c (2 * n + 2)).symm) ∘ Ψ) U (z, ξ) := by
    rw [← hΨ_q] at hF_cd
    exact hF_cd.comp (z, ξ) hΨ_cd.contDiffWithinAt hmaps
  exact (hcomp.congr hEq (hEq ⟨⟨trivial, hf⟩, ⟨hz, hξ⟩⟩)).mono_of_mem_nhdsWithin hU_nhds

/-- Smooth bundle projection $\pi_{\mathrm{b}, h} : {}^{\mathrm{b}}\overline{T}^* X \to X$. -/
def baseProj : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓡∂ (n + 1), X⟯ :=
  ⟨fun q ↦ q.base, by
    intro q
    obtain ⟨⟨i, f⟩, hq_src⟩ := A.exists_mem_phaseChart q
    have hmem_src : A.phaseChart (i, f) ∈ IsManifold.maximalAtlas (𝓡c (2 * n + 2)) ∞ A.Phase :=
      IsManifold.subset_maximalAtlas (Set.mem_range_self (i, f))
    have hmem_dst : chartAt (EuclideanHalfSpace (n + 1)) (A.center i) ∈
        IsManifold.maximalAtlas (𝓡∂ (n + 1)) ∞ X :=
      IsManifold.chart_mem_maximalAtlas (A.center i)
    have hq_dst : q.base ∈ (chartAt (EuclideanHalfSpace (n + 1)) (A.center i)).source :=
      (A.extChart_source_eq i).symm ▸ hq_src.1.1
    rw [contMDiffAt_iff_of_mem_maximalAtlas hmem_src hmem_dst hq_src hq_dst]
    refine ⟨(continuous_fst.comp continuous_subtype_val).continuousAt, ?_⟩
    let T : Set (EuclideanSpace ℝ (Fin (2 * n + 2))) :=
      (𝓡c (2 * n + 2)).symm ⁻¹' (A.phaseChart (i, f)).target ∩ Set.range (𝓡c (2 * n + 2))
    let v₀ : EuclideanSpace ℝ (Fin (2 * n + 2)) :=
      (𝓡c (2 * n + 2)) ((A.phaseChart (i, f)) q)
    have hv₀_mem : v₀ ∈ T := by
      refine ⟨?_, Set.mem_range_self _⟩
      rw [mem_preimage, (𝓡c (2 * n + 2)).left_inv]
      exact (A.phaseChart (i, f)).map_source hq_src
    have hEq : EqOn
        (extChartAt (𝓡∂ (n + 1)) (A.center i) ∘ Phase.base ∘
          (A.phaseChart (i, f)).symm ∘ (𝓡c (2 * n + 2)).symm)
        (fun w ↦ A.baseUnshift i (splitBase w)) T := by
      intro w hw
      have hws : ((𝓡c (2 * n + 2)).symm w).1 = w := (𝓡c (2 * n + 2)).right_inv hw.2
      have ht : A.baseUnshift i (splitBase w) ∈ A.box i ∧ splitFiber w ∈ fiberTarget f := by
        simpa only [phaseChart, mem_preimage, mem_ofPred_eq, hws] using hw.1
      change extChartAt (𝓡∂ (n + 1)) (A.center i)
        ((A.phaseChart (i, f)).invFun ((𝓡c (2 * n + 2)).symm w)).base = _
      simp only [phaseChart, hws, ht.1, ht.2, and_self, ↓reduceDIte, mkOrtho_base,
        ← A.extChart_def i]
      exact (A.extChart i).right_inv (A.box_subset_target i ht.1)
    have hnhds : T ∈ 𝓝[Set.range (𝓡c (2 * n + 2))] v₀ :=
      Filter.inter_mem
        (nhdsWithin_le_nhds (((𝓡c (2 * n + 2)).continuous_symm.isOpen_preimage _
          (A.phaseChart (i, f)).open_target).mem_nhds hv₀_mem.1))
        self_mem_nhdsWithin
    exact ((splitBase.contDiff.add contDiff_const).contDiffWithinAt.congr hEq
      (hEq hv₀_mem)).mono_of_mem_nhdsWithin hnhds⟩

/-- Evaluation of the smooth bundle projection `A.baseProj`. -/
@[simp] lemma baseProj_apply (q : A.Phase) : A.baseProj q = q.base := by
  unfold baseProj; rfl

/-- The bundle projection `A.baseProj : A.Phase → X` is surjective. -/
lemma baseProj_surjective : Function.Surjective A.baseProj :=
  fun x ↦ ⟨A.zeroPhase x, by simp⟩

/-- Density of the finite-momentum interior `‖q.fiber‖ < 1` in `A.Phase`. -/
lemma dense_fiberNorm_lt_one : Dense {q : A.Phase | ‖q.fiber‖ < 1} := by
  intro q
  obtain ⟨i, hi⟩ := A.exists_mem_chartOpen q.base
  let seq : ℕ → A.Phase := fun m ↦
    A.mkOrtho i q.base hi (((m : ℝ) / ((m : ℝ) + 1)) • q.fiberCoord i) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (m : ℝ) / ((m : ℝ) + 1) * ‖q.fiberCoord i‖
          ≤ 1 * 1 := mul_le_mul (by rw [div_le_one (by positivity)]; linarith)
            (q.norm_fiberCoord_le_one hi) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have hseq : Tendsto seq atTop (𝓝 q) := by
    have hsub : Tendsto (fun m ↦ (seq m).1) atTop (𝓝 q.1) := by
      rw [Prod.tendsto_iff]
      refine ⟨tendsto_const_nhds, ?_⟩
      have hcoef : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
        have h1 : ∀ m : ℕ, (m : ℝ) / ((m : ℝ) + 1) = 1 - 1 / ((m : ℝ) + 1) := fun m ↦ by
          field_simp; ring
        simp_rw [h1]
        have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub h0
      have hsmul : Tendsto (fun m : ℕ ↦ ((m : ℝ) / ((m : ℝ) + 1)) • q.fiber) atTop
          (𝓝 ((1 : ℝ) • q.fiber)) :=
        hcoef.smul tendsto_const_nhds
      rw [one_smul] at hsmul
      refine hsmul.congr fun m ↦ ?_
      change ((m : ℝ) / ((m : ℝ) + 1)) • q.fiber =
        A.orthoFrame i q.base (((m : ℝ) / ((m : ℝ) + 1)) • q.fiberCoord i)
      rw [map_smul, q.orthoFrame_fiberCoord hi]
    exact tendsto_subtype_rng.mpr hsub
  have hmem : ∀ m : ℕ, seq m ∈ {p : A.Phase | ‖p.fiber‖ < 1} := fun m ↦ by
    change ‖A.orthoFrame i q.base (((m : ℝ) / ((m : ℝ) + 1)) • q.fiberCoord i)‖ < 1
    rw [A.norm_orthoFrame hi, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hlt1 : (m : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc (m : ℝ) / ((m : ℝ) + 1) * ‖q.fiberCoord i‖
        ≤ (m : ℝ) / ((m : ℝ) + 1) * 1 :=
          mul_le_mul_of_nonneg_left (q.norm_fiberCoord_le_one hi) (by positivity)
      _ < 1 := by linarith
  exact mem_closure_of_tendsto hseq (Filter.Eventually.of_forall hmem)

/-- Smooth radial boundary weight on `A.Phase`: identically `1` for `s ≤ 0`, and
`expNegInvGlue ((1 - ‖q.fiber‖^2) / s)` for `s > 0`, vanishing to infinite order at fiber
infinity `‖q.fiber‖ = 1` and multiplicative in `s ≥ 0`. -/
def radialWeight (s : ℝ) : C^∞⟮𝓡c (2 * n + 2), A.Phase; ℝ⟯ :=
  ⟨fun q ↦ if s ≤ 0 then 1 else expNegInvGlue ((1 - ‖q.fiber‖ ^ 2) / s), by
    refine A.contMDiff_phase_of_local fun i ↦ ?_
    refine ⟨fun p ↦ if s ≤ 0 then 1 else expNegInvGlue ((1 - ‖p.2‖ ^ 2) / s), ?_, ?_⟩
    · by_cases hs : s ≤ 0
      · simp only [hs, ↓reduceIte]; exact contDiffOn_const
      · simp only [hs, ↓reduceIte]
        have hpoly : ContDiff ℝ ∞
            (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
              (1 - ‖p.2‖ ^ 2) / s) :=
          (contDiff_const.sub (contDiff_snd.norm_sq (𝕜 := ℝ))).div_const s
        exact (expNegInvGlue.contDiff.comp hpoly).contDiffOn
    · intro q hq
      simp only [q.norm_fiberCoord hq]⟩

/-- `A.radialWeight s` is identically `1` for `s ≤ 0`. -/
lemma radialWeight_of_nonpos {s : ℝ} (hs : s ≤ 0) (q : A.Phase) :
    A.radialWeight s q = 1 := by
  change (if s ≤ 0 then 1 else _) = 1
  simp only [hs, ↓reduceIte]

/-- `A.radialWeight 0` is identically `1`. -/
@[simp] lemma radialWeight_zero (q : A.Phase) : A.radialWeight 0 q = 1 :=
  A.radialWeight_of_nonpos le_rfl q

/-- Formula for `A.radialWeight s` in terms of `expNegInvGlue` when `0 < s`. -/
lemma radialWeight_of_pos {s : ℝ} (hs : 0 < s) (q : A.Phase) :
    A.radialWeight s q = expNegInvGlue ((1 - ‖q.fiber‖ ^ 2) / s) := by
  change (if s ≤ 0 then 1 else _) = _
  simp only [not_le.mpr hs, ↓reduceIte]

/-- Exponential formula for `A.radialWeight s q` when `0 < s` and `‖q.fiber‖ < 1`. -/
lemma radialWeight_eq_exp {s : ℝ} (hs : 0 < s) {q : A.Phase} (hq : ‖q.fiber‖ < 1) :
    A.radialWeight s q = Real.exp (-s / (1 - ‖q.fiber‖ ^ 2)) := by
  rw [A.radialWeight_of_pos hs]
  have hpos : 0 < 1 - ‖q.fiber‖ ^ 2 := by nlinarith [norm_nonneg q.fiber]
  have hdiv_pos : 0 < (1 - ‖q.fiber‖ ^ 2) / s := div_pos hpos hs
  simp only [expNegInvGlue, not_le.mpr hdiv_pos, ↓reduceIte]
  congr 1
  field_simp [hs.ne', hpos.ne']

/-- `A.radialWeight s` vanishes at fiber infinity `‖q.fiber‖ = 1` for `0 < s`. -/
lemma radialWeight_eq_zero_of_norm_eq_one {s : ℝ} (hs : 0 < s) {q : A.Phase}
    (hq : ‖q.fiber‖ = 1) : A.radialWeight s q = 0 := by
  rw [A.radialWeight_of_pos hs, hq]
  simp

/-- `A.radialWeight s q` is strictly positive whenever `‖q.fiber‖ < 1`. -/
lemma radialWeight_pos_of_norm_lt_one (s : ℝ) {q : A.Phase} (hq : ‖q.fiber‖ < 1) :
    0 < A.radialWeight s q := by
  by_cases hs : s ≤ 0
  · rw [A.radialWeight_of_nonpos hs]; exact zero_lt_one
  · rw [A.radialWeight_eq_exp (lt_of_not_ge hs) hq]; exact Real.exp_pos _

/-- `A.radialWeight s` is everywhere nonnegative. -/
lemma radialWeight_nonneg (s : ℝ) (q : A.Phase) : 0 ≤ A.radialWeight s q := by
  by_cases hs : s ≤ 0
  · rw [A.radialWeight_of_nonpos hs]; exact zero_le_one
  · rw [A.radialWeight_of_pos (lt_of_not_ge hs)]; exact expNegInvGlue.nonneg _

/-- Multiplicativity of `A.radialWeight` in nonnegative exponents `s₁, s₂ ≥ 0`. -/
lemma radialWeight_add {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (q : A.Phase) :
    A.radialWeight (s₁ + s₂) q = A.radialWeight s₁ q * A.radialWeight s₂ q := by
  rcases eq_or_lt_of_le hs₁ with rfl | h1
  · simp
  rcases eq_or_lt_of_le hs₂ with rfl | h2
  · simp
  rcases lt_or_eq_of_le q.norm_le_one with hlt | heq
  · rw [A.radialWeight_eq_exp (add_pos h1 h2) hlt, A.radialWeight_eq_exp h1 hlt,
      A.radialWeight_eq_exp h2 hlt, ← Real.exp_add]
    congr 1; ring
  · rw [A.radialWeight_eq_zero_of_norm_eq_one (add_pos h1 h2) heq,
      A.radialWeight_eq_zero_of_norm_eq_one h1 heq, zero_mul]

end PhaseAnalysis

end AdaptedAtlas

end SemiclassicalAnalysis

end Microlocal
