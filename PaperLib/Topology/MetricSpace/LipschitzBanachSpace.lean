module

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Pointed Lipschitz Banach Spaces and Manhattan Quasiconvex Domains

This module develops three foundational tools for Lipschitz analysis on metric spaces and
planar domains under the standard Lean axioms:

1. **Pointwise limits of uniformly Lipschitz functions**: `Metric.lipschitzOnWith_of_tendsto`
   and `Metric.dist_le_of_tendsto_of_forall_dist_le` show that a pointwise limit of uniformly
   Lipschitz maps on a subset `S` inherits the same Lipschitz constant.
2. **Pointed Lipschitz Banach spaces**: For a subset `S` of a pseudometric space `X` with
   basepoint `u₀ : S` and a seminormed group `E`, `Metric.PointedLipschitzSpace S u₀ E`
   consists of Lipschitz maps `f : S → E` endowed with the norm
   `‖f‖ = ‖f u₀‖ + Metric.lipschitzSeminorm f`. We equip it with `NormedAddCommGroup`,
   `NormedSpace 𝕜`, and `CompleteSpace` instances whenever `E` is complete.
3. **Manhattan (`ℓ¹`) geometry and quasiconvex planar domains**: Using `Metric.manhattanDist`,
   coordinate partial derivatives `Metric.partialDeriv₁` and `Metric.partialDeriv₂`, and
   `Metric.IsManhattanQuasiconvex`, we prove via Fubini's theorem and one-dimensional absolute
   continuity that Lipschitz maps with almost-everywhere bounded partial derivatives satisfy a
   sharp Manhattan Lipschitz estimate, which passes to pointwise limits of sequences with
   uniformly bounded partial derivatives. Closed rectangles and closed right triangles are
   verified as `1`-Manhattan-quasiconvex domains.
-/

open Filter MeasureTheory Set
open scoped NNReal Topology Interval

public section

namespace Metric

/-! ### 1. Pointwise Limits of Uniformly Lipschitz Functions -/

section PointwiseLimits

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A pointwise limit on `S` of functions satisfying `dist (f_m x) (f_m y) ≤ α * dist x y`
inherits the same distance bound on `S`. -/
theorem dist_le_of_tendsto_of_forall_dist_le {S : Set X} {α : ℝ}
    {f_m : ℕ → X → Y} {f : X → Y}
    (hdist : ∀ m, ∀ x ∈ S, ∀ y ∈ S, dist (f_m m x) (f_m m y) ≤ α * dist x y)
    (htend : ∀ x ∈ S, Tendsto (fun m ↦ f_m m x) atTop (𝓝 (f x))) :
    ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ α * dist x y := by
  intro x hx y hy
  have hlim : Tendsto (fun m ↦ dist (f_m m x) (f_m m y)) atTop (𝓝 (dist (f x) (f y))) :=
    (htend x hx).dist (htend y hy)
  exact le_of_tendsto hlim (Eventually.of_forall fun m ↦ hdist m x hx y hy)

/-- A pointwise limit on `S` of uniformly `K`-Lipschitz functions is `K`-Lipschitz on `S`. -/
theorem lipschitzOnWith_of_tendsto {S : Set X} {K : ℝ≥0}
    {f_m : ℕ → X → Y} {f : X → Y}
    (hLip : ∀ m, LipschitzOnWith K (f_m m) S)
    (htend : ∀ x ∈ S, Tendsto (fun m ↦ f_m m x) atTop (𝓝 (f x))) :
    LipschitzOnWith K f S := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  exact dist_le_of_tendsto_of_forall_dist_le
    (fun m x hx y hy ↦ (lipschitzOnWith_iff_dist_le_mul.mp (hLip m)) x hx y hy) htend

/-- Scaling a function into a normed space over a normed field `𝕜` scales its Lipschitz
seminorm by `‖c‖`. -/
theorem lipschitzSeminorm_smul_field {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) (f : X → E) :
    lipschitzSeminorm (c • f) = ‖c‖ * lipschitzSeminorm f := by
  by_cases hc : c = 0
  · subst hc
    simp [lipschitzSeminorm_zero]
  · have hlip_iff : IsLipschitz (c • f) ↔ IsLipschitz f := by
      constructor
      · intro hcf
        rw [isLipschitz_iff_exists_real] at hcf ⊢
        obtain ⟨L, hL, hbound⟩ := hcf
        refine ⟨‖c‖⁻¹ * L, mul_nonneg (inv_nonneg.mpr (norm_nonneg c)) hL, fun x y ↦ ?_⟩
        have h := hbound x y
        simp only [Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul] at h ⊢
        have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        calc ‖f x - f y‖ = ‖c‖⁻¹ * (‖c‖ * ‖f x - f y‖) := by
              rw [inv_mul_cancel_left₀ (ne_of_gt hcpos)]
          _ ≤ ‖c‖⁻¹ * (L * dist x y) :=
              mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (le_of_lt hcpos))
          _ = (‖c‖⁻¹ * L) * dist x y := (mul_assoc _ _ _).symm
      · intro hf
        rw [isLipschitz_iff_exists_real] at hf ⊢
        obtain ⟨L, hL, hbound⟩ := hf
        refine ⟨‖c‖ * L, mul_nonneg (norm_nonneg c) hL, fun x y ↦ ?_⟩
        simp only [Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul]
        calc ‖c‖ * ‖f x - f y‖ ≤ ‖c‖ * (L * dist x y) := by
              simpa [dist_eq_norm] using mul_le_mul_of_nonneg_left (hbound x y) (norm_nonneg c)
          _ = (‖c‖ * L) * dist x y := (mul_assoc _ _ _).symm
    by_cases hf : IsLipschitz f
    · have hle₁ : lipschitzSeminorm (c • f) ≤ ‖c‖ * lipschitzSeminorm f := by
        refine lipschitzSeminorm_le_of_forall
          (mul_nonneg (norm_nonneg c) (lipschitzSeminorm_nonneg f)) fun x y ↦ ?_
        simp only [Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul]
        calc ‖c‖ * ‖f x - f y‖
            ≤ ‖c‖ * (lipschitzSeminorm f * dist x y) := by
              simpa [dist_eq_norm] using mul_le_mul_of_nonneg_left
                (dist_le_lipschitzSeminorm_mul_dist hf x y) (norm_nonneg c)
          _ = (‖c‖ * lipschitzSeminorm f) * dist x y := (mul_assoc _ _ _).symm
      have hle₂ : lipschitzSeminorm f ≤ ‖c‖⁻¹ * lipschitzSeminorm (c • f) := by
        refine lipschitzSeminorm_le_of_forall
          (mul_nonneg (inv_nonneg.mpr (norm_nonneg c)) (lipschitzSeminorm_nonneg (c • f)))
          fun x y ↦ ?_
        have h := dist_le_lipschitzSeminorm_mul_dist (hlip_iff.mpr hf) x y
        simp only [Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul] at h ⊢
        have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        calc ‖f x - f y‖ = ‖c‖⁻¹ * (‖c‖ * ‖f x - f y‖) := by
              rw [inv_mul_cancel_left₀ (ne_of_gt hcpos)]
          _ ≤ ‖c‖⁻¹ * (lipschitzSeminorm (c • f) * dist x y) :=
              mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (le_of_lt hcpos))
          _ = (‖c‖⁻¹ * lipschitzSeminorm (c • f)) * dist x y := (mul_assoc _ _ _).symm
      have hle₂' : ‖c‖ * lipschitzSeminorm f ≤ lipschitzSeminorm (c • f) := by
        have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        calc ‖c‖ * lipschitzSeminorm f
            ≤ ‖c‖ * (‖c‖⁻¹ * lipschitzSeminorm (c • f)) :=
              mul_le_mul_of_nonneg_left hle₂ (le_of_lt hcpos)
          _ = lipschitzSeminorm (c • f) := by
              rw [mul_inv_cancel_left₀ (ne_of_gt hcpos)]
      exact le_antisymm hle₁ hle₂'
    · rw [lipschitzSeminorm_eq_zero_of_not_isLipschitz hf,
        lipschitzSeminorm_eq_zero_of_not_isLipschitz (fun h ↦ hf (hlip_iff.mp h)), mul_zero]

end PointwiseLimits

/-! ### 2. Pointed Lipschitz Banach Space -/

universe u v

/-- The space of Lipschitz functions `S → E` from a subset `S` of a pseudometric space `X`
(with distinguished basepoint `u₀ : S`) into a seminormed additive commutative group `E`,
equipped with the pointed Lipschitz norm `‖f‖ = ‖f u₀‖ + Metric.lipschitzSeminorm f`. -/
structure PointedLipschitzSpace {X : Type u} [PseudoMetricSpace X]
    (S : Set X) (u₀ : S) (E : Type v) [SeminormedAddCommGroup E] where
  /-- The underlying function on `S`. -/
  toFun : S → E
  /-- Existence of a finite Lipschitz constant on `S`. -/
  exists_lipschitz : ∃ K : ℝ≥0, LipschitzWith K toFun

namespace PointedLipschitzSpace

section Basic

variable {X : Type u} [PseudoMetricSpace X] {S : Set X} {u₀ : S}
  {E : Type v} [SeminormedAddCommGroup E]

/-- Function coercion for `PointedLipschitzSpace`. -/
instance instFunLike : FunLike (PointedLipschitzSpace S u₀ E) S E where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every element of `PointedLipschitzSpace` is continuous on `S`. -/
instance instContinuousMapClass :
    ContinuousMapClass (PointedLipschitzSpace S u₀ E) S E where
  map_continuous f := let ⟨_, hK⟩ := f.exists_lipschitz; hK.continuous

@[simp]
theorem toFun_eq_coe (f : PointedLipschitzSpace S u₀ E) : f.toFun = f := rfl

@[simp]
theorem coe_mk (f : S → E) (hf : ∃ K : ℝ≥0, LipschitzWith K f) :
    ⇑(mk (u₀ := u₀) f hf) = f := rfl

@[simp]
theorem mk_apply (f : S → E) (hf : ∃ K : ℝ≥0, LipschitzWith K f) (x : S) :
    mk (u₀ := u₀) f hf x = f x := rfl

/-- Two pointed Lipschitz functions are equal if they agree pointwise on `S`. -/
@[ext]
theorem ext {f g : PointedLipschitzSpace S u₀ E} (h : ∀ x : S, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every element of `PointedLipschitzSpace` satisfies `Metric.IsLipschitz`. -/
theorem isLipschitz (f : PointedLipschitzSpace S u₀ E) : Metric.IsLipschitz (f : S → E) :=
  Metric.isLipschitz_iff.mpr f.exists_lipschitz

/-- The minimal nonnegative Lipschitz constant of `f` on `S`. -/
noncomputable def lipschitzConst (f : PointedLipschitzSpace S u₀ E) : ℝ≥0 :=
  ⟨Metric.lipschitzSeminorm (f : S → E), Metric.lipschitzSeminorm_nonneg (f : S → E)⟩

/-- Unfolding lemma for `lipschitzConst`. -/
theorem lipschitzConst_def (f : PointedLipschitzSpace S u₀ E) :
    f.lipschitzConst = ⟨Metric.lipschitzSeminorm (f : S → E),
      Metric.lipschitzSeminorm_nonneg (f : S → E)⟩ := by
  rfl

@[simp]
theorem coe_lipschitzConst (f : PointedLipschitzSpace S u₀ E) :
    (f.lipschitzConst : ℝ) = Metric.lipschitzSeminorm (f : S → E) := by
  rfl

/-- Every element of `PointedLipschitzSpace` is Lipschitz with its minimal constant. -/
theorem lipschitzWith_lipschitzConst (f : PointedLipschitzSpace S u₀ E) :
    LipschitzWith f.lipschitzConst (f : S → E) :=
  f.isLipschitz.lipschitzWith_lipschitzSeminorm

/-- Characterization of `f.lipschitzConst ≤ K`. -/
theorem lipschitzConst_le_iff (f : PointedLipschitzSpace S u₀ E) (K : ℝ≥0) :
    f.lipschitzConst ≤ K ↔ LipschitzWith K (f : S → E) := by
  constructor
  · intro hK
    exact f.lipschitzWith_lipschitzConst.weaken hK
  · intro hK
    exact_mod_cast Metric.lipschitzSeminorm_le_coe hK

/-- Constant function in `PointedLipschitzSpace`. -/
def const (c : E) : PointedLipschitzSpace S u₀ E :=
  ⟨fun _ ↦ c, ⟨0, LipschitzWith.const c⟩⟩

/-- Unfolding lemma for `PointedLipschitzSpace.const`. -/
theorem const_def (c : E) :
    const (S := S) (u₀ := u₀) c = ⟨fun _ ↦ c, ⟨0, LipschitzWith.const c⟩⟩ := by
  rfl

@[simp]
theorem const_apply (c : E) (x : S) : const (S := S) (u₀ := u₀) c x = c := by
  rfl

/-- Zero element of `PointedLipschitzSpace`. -/
instance instZero : Zero (PointedLipschitzSpace S u₀ E) where
  zero := const 0

/-- Default inhabitant `0` of `PointedLipschitzSpace`. -/
instance instInhabited : Inhabited (PointedLipschitzSpace S u₀ E) where
  default := 0

/-- Pointwise addition on `PointedLipschitzSpace`. -/
instance instAdd : Add (PointedLipschitzSpace S u₀ E) where
  add f g := ⟨f + g, Metric.isLipschitz_iff.mp (f.isLipschitz.add g.isLipschitz)⟩

/-- Pointwise negation on `PointedLipschitzSpace`. -/
instance instNeg : Neg (PointedLipschitzSpace S u₀ E) where
  neg f := ⟨-f, Metric.isLipschitz_iff.mp f.isLipschitz.neg⟩

/-- Pointwise subtraction on `PointedLipschitzSpace`. -/
instance instSub : Sub (PointedLipschitzSpace S u₀ E) where
  sub f g := ⟨f - g, Metric.isLipschitz_iff.mp (f.isLipschitz.sub g.isLipschitz)⟩

/-- Pointwise natural-number scalar multiplication on `PointedLipschitzSpace`. -/
instance instSMulNat : SMul ℕ (PointedLipschitzSpace S u₀ E) where
  smul n f := ⟨fun x ↦ n • f x, Metric.isLipschitz_iff.mp (by
    induction n with
    | zero =>
      simpa only [zero_nsmul] using Metric.isLipschitz_const (X := S) (0 : E)
    | succ k ih =>
      have heq : (fun x ↦ (k + 1) • f x) = (fun x ↦ k • f x) + ⇑f :=
        funext fun x ↦ succ_nsmul (f x) k
      exact heq ▸ ih.add f.isLipschitz)⟩

/-- Pointwise integer scalar multiplication on `PointedLipschitzSpace`. -/
instance instSMulInt : SMul ℤ (PointedLipschitzSpace S u₀ E) where
  smul n f := ⟨fun x ↦ n • f x, Metric.isLipschitz_iff.mp (by
    cases n with
    | ofNat k =>
      have heq : (fun x ↦ (Int.ofNat k) • f x) = ⇑(k • f) :=
        funext fun x ↦ natCast_zsmul (f x) k
      exact heq ▸ (k • f).isLipschitz
    | negSucc k =>
      have heq : (fun x ↦ (Int.negSucc k) • f x) = -⇑((k + 1) • f) :=
        funext fun x ↦ negSucc_zsmul (f x) k
      exact heq ▸ ((k + 1) • f).isLipschitz.neg)⟩

@[simp] theorem coe_zero : ⇑(0 : PointedLipschitzSpace S u₀ E) = 0 := by rfl

@[simp] theorem zero_apply (x : S) : (0 : PointedLipschitzSpace S u₀ E) x = 0 := by rfl

@[simp] theorem coe_add (f g : PointedLipschitzSpace S u₀ E) : ⇑(f + g) = ⇑f + ⇑g := by rfl

@[simp] theorem add_apply (f g : PointedLipschitzSpace S u₀ E) (x : S) :
    (f + g) x = f x + g x := by rfl

@[simp] theorem coe_neg (f : PointedLipschitzSpace S u₀ E) : ⇑(-f) = -⇑f := by rfl

@[simp] theorem neg_apply (f : PointedLipschitzSpace S u₀ E) (x : S) : (-f) x = -f x := by rfl

@[simp] theorem coe_sub (f g : PointedLipschitzSpace S u₀ E) : ⇑(f - g) = ⇑f - ⇑g := by rfl

@[simp] theorem sub_apply (f g : PointedLipschitzSpace S u₀ E) (x : S) :
    (f - g) x = f x - g x := by rfl

@[simp] theorem coe_nsmul (n : ℕ) (f : PointedLipschitzSpace S u₀ E) : ⇑(n • f) = n • ⇑f := by
  rfl

@[simp] theorem nsmul_apply (n : ℕ) (f : PointedLipschitzSpace S u₀ E) (x : S) :
    (n • f) x = n • f x := by rfl

@[simp] theorem coe_zsmul (n : ℤ) (f : PointedLipschitzSpace S u₀ E) : ⇑(n • f) = n • ⇑f := by
  rfl

@[simp] theorem zsmul_apply (n : ℤ) (f : PointedLipschitzSpace S u₀ E) (x : S) :
    (n • f) x = n • f x := by rfl

/-- Additive commutative group structure on `PointedLipschitzSpace`. -/
instance instAddCommGroup : AddCommGroup (PointedLipschitzSpace S u₀ E) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun f n ↦ coe_nsmul n f) (fun f n ↦ coe_zsmul n f)

/-- Pointed Lipschitz norm `‖f‖ = ‖f u₀‖ + Metric.lipschitzSeminorm f`. -/
noncomputable instance instNorm : Norm (PointedLipschitzSpace S u₀ E) where
  norm f := ‖f u₀‖ + Metric.lipschitzSeminorm (f : S → E)

/-- Unfolding formula for the norm on `PointedLipschitzSpace`. -/
@[simp]
theorem norm_def (f : PointedLipschitzSpace S u₀ E) :
    ‖f‖ = ‖f u₀‖ + Metric.lipschitzSeminorm (f : S → E) := by
  rfl

/-- The norm equals the basepoint norm plus the minimal Lipschitz constant. -/
theorem norm_eq_add_lipschitzConst (f : PointedLipschitzSpace S u₀ E) :
    ‖f‖ = ‖f u₀‖ + (f.lipschitzConst : ℝ) := by
  rfl

/-- Seminormed additive commutative group structure on `PointedLipschitzSpace`. -/
noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (PointedLipschitzSpace S u₀ E) where
  dist f g := ‖(f - g) u₀‖ + Metric.lipschitzSeminorm (⇑(f - g))
  dist_self f := by
    simp [Metric.lipschitzSeminorm_zero]
  dist_comm f g := by
    have h1 : ‖(f - g) u₀‖ = ‖(g - f) u₀‖ := by
      simp only [sub_apply, norm_sub_rev]
    have h2 : Metric.lipschitzSeminorm (⇑(f - g)) = Metric.lipschitzSeminorm (⇑(g - f)) := by
      rw [show (⇑(f - g) : S → E) = -⇑(g - f) by ext x; simp, Metric.lipschitzSeminorm_neg]
    rw [h1, h2]
  dist_triangle f g h := by
    have hadd : (⇑(f - h) : S → E) = ⇑(f - g) + ⇑(g - h) := by ext x; simp
    have h1 : ‖(f - h) u₀‖ ≤ ‖(f - g) u₀‖ + ‖(g - h) u₀‖ := by
      simpa only [sub_apply] using norm_sub_le_norm_sub_add_norm_sub (f u₀) (g u₀) (h u₀)
    have h2 : Metric.lipschitzSeminorm (⇑(f - h)) ≤
        Metric.lipschitzSeminorm (⇑(f - g)) + Metric.lipschitzSeminorm (⇑(g - h)) := by
      rw [hadd]
      exact Metric.lipschitzSeminorm_add_le (f - g).isLipschitz (g - h).isLipschitz
    linarith
  dist_eq f g := by
    change ‖(f - g) u₀‖ + Metric.lipschitzSeminorm (⇑(f - g)) =
      ‖(-f + g) u₀‖ + Metric.lipschitzSeminorm (⇑(-f + g))
    have h1 : ‖(f - g) u₀‖ = ‖(-f + g) u₀‖ := by
      rw [show (f - g) u₀ = -((-f + g) u₀) by simp; abel, norm_neg]
    have h2 : Metric.lipschitzSeminorm (⇑(f - g)) = Metric.lipschitzSeminorm (⇑(-f + g)) := by
      rw [show (⇑(f - g) : S → E) = -⇑(-f + g) by ext x; simp; abel, Metric.lipschitzSeminorm_neg]
    rw [h1, h2]

/-- The basepoint evaluation norm is bounded by the pointed Lipschitz norm. -/
theorem norm_eval_basepoint_le (f : PointedLipschitzSpace S u₀ E) : ‖f u₀‖ ≤ ‖f‖ := by
  rw [norm_def]
  linarith [Metric.lipschitzSeminorm_nonneg (f : S → E)]

/-- The Lipschitz seminorm is bounded by the pointed Lipschitz norm. -/
theorem lipschitzSeminorm_le_norm (f : PointedLipschitzSpace S u₀ E) :
    Metric.lipschitzSeminorm (f : S → E) ≤ ‖f‖ := by
  rw [norm_def]
  linarith [norm_nonneg (f u₀)]

/-- Difference evaluation bound `‖f u - f v‖ ≤ ‖f‖ * dist u v`. -/
theorem norm_eval_sub_le (f : PointedLipschitzSpace S u₀ E) (u v : S) :
    ‖f u - f v‖ ≤ ‖f‖ * dist u v := by
  calc ‖f u - f v‖ = dist (f u) (f v) := (dist_eq_norm (f u) (f v)).symm
    _ ≤ Metric.lipschitzSeminorm (f : S → E) * dist u v :=
        Metric.dist_le_lipschitzSeminorm_mul_dist f.isLipschitz u v
    _ ≤ ‖f‖ * dist u v :=
        mul_le_mul_of_nonneg_right f.lipschitzSeminorm_le_norm dist_nonneg

/-- Pointwise evaluation bound `‖f u‖ ≤ (1 + dist u u₀) * ‖f‖`. -/
theorem norm_eval_le (f : PointedLipschitzSpace S u₀ E) (u : S) :
    ‖f u‖ ≤ (1 + dist u u₀) * ‖f‖ := by
  calc ‖f u‖ = ‖f u₀ + (f u - f u₀)‖ := by abel_nf
    _ ≤ ‖f u₀‖ + ‖f u - f u₀‖ := norm_add_le _ _
    _ ≤ ‖f‖ + ‖f‖ * dist u u₀ := add_le_add f.norm_eval_basepoint_le (f.norm_eval_sub_le u u₀)
    _ = (1 + dist u u₀) * ‖f‖ := by ring

end Basic

section NormedSpace

variable {𝕜 : Type*} {X : Type u} {E : Type v} [NormedField 𝕜] [PseudoMetricSpace X]
  {S : Set X} {u₀ : S} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Pointwise scalar multiplication by `𝕜` on `PointedLipschitzSpace`. -/
instance instSMul : SMul 𝕜 (PointedLipschitzSpace S u₀ E) where
  smul c f := ⟨c • ⇑f, Metric.isLipschitz_iff.mp (Metric.isLipschitz_iff_exists_real.mpr
    ⟨‖c‖ * Metric.lipschitzSeminorm (f : S → E),
      mul_nonneg (norm_nonneg c) (Metric.lipschitzSeminorm_nonneg (f : S → E)),
      fun x y ↦ by
        simp only [Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul]
        calc ‖c‖ * ‖f x - f y‖
            ≤ ‖c‖ * (Metric.lipschitzSeminorm (f : S → E) * dist x y) := by
              simpa [dist_eq_norm] using mul_le_mul_of_nonneg_left
                (Metric.dist_le_lipschitzSeminorm_mul_dist f.isLipschitz x y) (norm_nonneg c)
          _ = (‖c‖ * Metric.lipschitzSeminorm (f : S → E)) * dist x y := (mul_assoc _ _ _).symm⟩)⟩

@[simp]
theorem coe_smul (c : 𝕜) (f : PointedLipschitzSpace S u₀ E) : ⇑(c • f) = c • ⇑f := by
  rfl

@[simp]
theorem smul_apply (c : 𝕜) (f : PointedLipschitzSpace S u₀ E) (x : S) :
    (c • f) x = c • f x := by
  rfl

/-- `𝕜`-module structure on `PointedLipschitzSpace`. -/
instance instModule : Module 𝕜 (PointedLipschitzSpace S u₀ E) :=
  DFunLike.coe_injective.module 𝕜 ⟨⟨toFun, coe_zero⟩, coe_add⟩ coe_smul

/-- Normed `𝕜`-vector space structure on `PointedLipschitzSpace`. -/
instance instNormedSpace : NormedSpace 𝕜 (PointedLipschitzSpace S u₀ E) where
  norm_smul_le c f := by
    rw [norm_def, smul_apply, norm_smul, coe_smul, Metric.lipschitzSeminorm_smul_field,
      norm_def, mul_add]

end NormedSpace

section NormedAndBanach

/-- Separated normed additive commutative group structure on `PointedLipschitzSpace` whenever
the codomain `E` is separated. -/
noncomputable instance instNormedAddCommGroup {X : Type u} [PseudoMetricSpace X]
    {S : Set X} {u₀ : S} {E : Type v} [NormedAddCommGroup E] :
    NormedAddCommGroup (PointedLipschitzSpace S u₀ E) where
  dist_eq := instSeminormedAddCommGroup.dist_eq
  eq_of_dist_eq_zero {f g} hfg := by
    ext x
    have hnorm : ‖f - g‖ = 0 := hfg
    have hx := (f - g).norm_eval_le x
    rw [hnorm, mul_zero, sub_apply] at hx
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hx)

/-- Completeness of `PointedLipschitzSpace S u₀ E` whenever `E` is complete; in particular,
`PointedLipschitzSpace S u₀ E` is a Banach space when `E` is a Banach space. -/
instance instCompleteSpace {X : Type u} [PseudoMetricSpace X]
    {S : Set X} {u₀ : S} {E : Type v} [SeminormedAddCommGroup E] [CompleteSpace E] :
    CompleteSpace (PointedLipschitzSpace S u₀ E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun seq hseq ↦ ?_
  obtain ⟨b, hb₀, hseq_b, hb_lim⟩ := cauchySeq_iff_le_tendsto_0.mp hseq
  have hpt_cauchy : ∀ x : S, CauchySeq (fun n ↦ seq n x) := fun x ↦ by
    refine cauchySeq_iff_le_tendsto_0.mpr
      ⟨fun N ↦ (1 + dist x u₀) * b N,
        fun N ↦ mul_nonneg (by linarith [dist_nonneg (x := x) (y := u₀)]) (hb₀ N),
        fun n m N hn hm ↦ ?_, by simpa using hb_lim.const_mul (1 + dist x u₀)⟩
    calc dist (seq n x) (seq m x)
        = ‖(seq n - seq m) x‖ := by rw [dist_eq_norm, sub_apply]
      _ ≤ (1 + dist x u₀) * ‖seq n - seq m‖ := (seq n - seq m).norm_eval_le x
      _ = (1 + dist x u₀) * dist (seq n) (seq m) := by rw [dist_eq_norm]
      _ ≤ (1 + dist x u₀) * b N :=
          mul_le_mul_of_nonneg_left (hseq_b n m N hn hm)
            (by linarith [dist_nonneg (x := x) (y := u₀)])
  choose gFun hg_tendsto using fun x ↦ cauchySeq_tendsto_of_complete (hpt_cauchy x)
  have hbase : ∀ n : ℕ, ‖seq n u₀ - gFun u₀‖ ≤ b n := fun n ↦ by
    have htend : Tendsto (fun m ↦ ‖seq n u₀ - seq m u₀‖) atTop (𝓝 ‖seq n u₀ - gFun u₀‖) :=
      (tendsto_const_nhds.sub (hg_tendsto u₀)).norm
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
    calc ‖seq n u₀ - seq m u₀‖
        = ‖(seq n - seq m) u₀‖ := rfl
      _ ≤ ‖seq n - seq m‖ := (seq n - seq m).norm_eval_basepoint_le
      _ = dist (seq n) (seq m) := (dist_eq_norm _ _).symm
      _ ≤ b n := hseq_b n m n le_rfl hm
  have htail : ∀ (n : ℕ) (x y : S),
      dist (seq n x - gFun x) (seq n y - gFun y) ≤ b n * dist x y := fun n x y ↦ by
    have htend : Tendsto (fun m ↦ dist (seq n x - seq m x) (seq n y - seq m y)) atTop
        (𝓝 (dist (seq n x - gFun x) (seq n y - gFun y))) :=
      (tendsto_const_nhds.sub (hg_tendsto x)).dist (tendsto_const_nhds.sub (hg_tendsto y))
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
    calc dist (seq n x - seq m x) (seq n y - seq m y)
        = ‖(seq n - seq m) x - (seq n - seq m) y‖ := by
          rw [dist_eq_norm]; rfl
      _ ≤ ‖seq n - seq m‖ * dist x y := (seq n - seq m).norm_eval_sub_le x y
      _ = dist (seq n) (seq m) * dist x y := by rw [dist_eq_norm]
      _ ≤ b n * dist x y := mul_le_mul_of_nonneg_right (hseq_b n m n le_rfl hm) dist_nonneg
  have hh₀_lip : Metric.IsLipschitz (fun x ↦ seq 0 x - gFun x) :=
    Metric.isLipschitz_iff_exists_real.mpr ⟨b 0, hb₀ 0, htail 0⟩
  have hg_lip : Metric.IsLipschitz gFun := by
    have heq : gFun = ⇑(seq 0) - fun x ↦ seq 0 x - gFun x := by ext x; simp
    rw [heq]
    exact (seq 0).isLipschitz.sub hh₀_lip
  let g : PointedLipschitzSpace S u₀ E := ⟨gFun, Metric.isLipschitz_iff.mp hg_lip⟩
  refine ⟨g, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hb_lim.add hb_lim)
  rw [dist_eq_norm, norm_def]
  refine add_le_add (hbase n) ?_
  exact Metric.lipschitzSeminorm_le_of_forall (hb₀ n) (htail n)

end NormedAndBanach

end PointedLipschitzSpace

/-! ### 3. Manhattan (`ℓ¹`) Distance, Partial Derivatives & Quasiconvex Domains -/

section ManhattanGeometry

/-- The Manhattan (`ℓ¹`) distance on `ℝ × ℝ`. -/
def manhattanDist (u v : ℝ × ℝ) : ℝ := |u.1 - v.1| + |u.2 - v.2|

/-- Unfolding formula for `manhattanDist`. -/
@[simp]
theorem manhattanDist_def (u v : ℝ × ℝ) :
    manhattanDist u v = |u.1 - v.1| + |u.2 - v.2| := by
  rfl

theorem manhattanDist_nonneg (u v : ℝ × ℝ) : 0 ≤ manhattanDist u v :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem manhattanDist_self (u : ℝ × ℝ) : manhattanDist u u = 0 := by
  simp

theorem manhattanDist_comm (u v : ℝ × ℝ) : manhattanDist u v = manhattanDist v u := by
  simp [abs_sub_comm]

theorem manhattanDist_triangle (u v w : ℝ × ℝ) :
    manhattanDist u w ≤ manhattanDist u v + manhattanDist v w := by
  simp only [manhattanDist_def]
  have h1 := abs_sub_le u.1 v.1 w.1
  have h2 := abs_sub_le u.2 v.2 w.2
  linarith

theorem manhattanDist_eq_zero {u v : ℝ × ℝ} : manhattanDist u v = 0 ↔ u = v := by
  simp only [manhattanDist_def]
  constructor
  · intro h
    have h1 : |u.1 - v.1| = 0 := by linarith [abs_nonneg (u.1 - v.1), abs_nonneg (u.2 - v.2)]
    have h2 : |u.2 - v.2| = 0 := by linarith [abs_nonneg (u.1 - v.1), abs_nonneg (u.2 - v.2)]
    exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp h1)) (sub_eq_zero.mp (abs_eq_zero.mp h2))
  · rintro rfl
    simp

/-- The product (`ℓ∞`) distance on `ℝ × ℝ` is bounded above by the Manhattan (`ℓ¹`) distance. -/
theorem dist_le_manhattanDist (u v : ℝ × ℝ) : dist u v ≤ manhattanDist u v := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, manhattanDist_def]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

/-- The Manhattan (`ℓ¹`) distance on `ℝ × ℝ` is bounded above by twice the product (`ℓ∞`)
distance. -/
theorem manhattanDist_le_two_mul_dist (u v : ℝ × ℝ) :
    manhattanDist u v ≤ 2 * dist u v := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, manhattanDist_def]
  linarith [le_max_left |u.1 - v.1| |u.2 - v.2|, le_max_right |u.1 - v.1| |u.2 - v.2|]

/-- First coordinate partial derivative `∂₁ f(u)` of a complex-valued function on `ℝ × ℝ`. -/
noncomputable def partialDeriv₁ (f : ℝ × ℝ → ℂ) (u : ℝ × ℝ) : ℂ :=
  deriv (fun x ↦ f (x, u.2)) u.1

/-- Unfolding formula for `partialDeriv₁`. -/
@[simp]
theorem partialDeriv₁_def (f : ℝ × ℝ → ℂ) (u : ℝ × ℝ) :
    partialDeriv₁ f u = deriv (fun x ↦ f (x, u.2)) u.1 := by
  rfl

/-- Second coordinate partial derivative `∂₂ f(u)` of a complex-valued function on `ℝ × ℝ`. -/
noncomputable def partialDeriv₂ (f : ℝ × ℝ → ℂ) (u : ℝ × ℝ) : ℂ :=
  deriv (fun t ↦ f (u.1, t)) u.2

/-- Unfolding formula for `partialDeriv₂`. -/
@[simp]
theorem partialDeriv₂_def (f : ℝ × ℝ → ℂ) (u : ℝ × ℝ) :
    partialDeriv₂ f u = deriv (fun t ↦ f (u.1, t)) u.2 := by
  rfl

/-- Two points in `ℝ × ℝ` form a Manhattan (axis-aligned) segment if they share a coordinate. -/
def IsManhattanSegment (u v : ℝ × ℝ) : Prop := u.1 = v.1 ∨ u.2 = v.2

/-- Unfolding formula for `IsManhattanSegment`. -/
@[simp]
theorem isManhattanSegment_def (u v : ℝ × ℝ) :
    IsManhattanSegment u v = (u.1 = v.1 ∨ u.2 = v.2) := by
  rfl

/-- A finite nonempty horizontal/vertical polygonal chain in `U` from `u` to `v`. -/
def IsManhattanChainIn (U : Set (ℝ × ℝ)) (γ : List (ℝ × ℝ)) (u v : ℝ × ℝ) : Prop :=
  γ.head? = some u ∧ γ.getLast? = some v ∧ (∀ p ∈ γ, p ∈ U) ∧
    γ.IsChain (fun p q ↦ IsManhattanSegment p q ∧ segment ℝ p q ⊆ U)

/-- Unfolding formula for `IsManhattanChainIn`. -/
@[simp]
theorem isManhattanChainIn_def (U : Set (ℝ × ℝ)) (γ : List (ℝ × ℝ)) (u v : ℝ × ℝ) :
    IsManhattanChainIn U γ u v =
      (γ.head? = some u ∧ γ.getLast? = some v ∧ (∀ p ∈ γ, p ∈ U) ∧
        γ.IsChain (fun p q ↦ IsManhattanSegment p q ∧ segment ℝ p q ⊆ U)) := by
  rfl

/-- Total Manhattan (`ℓ¹`) length of a polygonal chain in `ℝ × ℝ`. -/
def manhattanChainLength : List (ℝ × ℝ) → ℝ
  | [] => 0
  | [_] => 0
  | p :: q :: rest => manhattanDist p q + manhattanChainLength (q :: rest)

@[simp]
theorem manhattanChainLength_nil : manhattanChainLength [] = 0 := by rfl

@[simp]
theorem manhattanChainLength_singleton (p : ℝ × ℝ) : manhattanChainLength [p] = 0 := by rfl

@[simp]
theorem manhattanChainLength_cons_cons (p q : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    manhattanChainLength (p :: q :: rest) =
      manhattanDist p q + manhattanChainLength (q :: rest) := by
  rfl

theorem manhattanChainLength_nonneg (γ : List (ℝ × ℝ)) : 0 ≤ manhattanChainLength γ := by
  induction γ with
  | nil => simp
  | cons p rest ih =>
    cases rest with
    | nil => simp
    | cons q tail =>
      simp only [manhattanChainLength_cons_cons]
      exact add_nonneg (manhattanDist_nonneg p q) ih

/-- A planar domain `S ⊆ ℝ × ℝ` is `C`-Manhattan-quasiconvex if `C > 0`, `S = closure (interior S)`,
and every pair of points in `interior S` is joined by a horizontal/vertical polygonal chain in
`interior S` of Manhattan length at most `C` times their Manhattan distance. -/
def IsManhattanQuasiconvex (S : Set (ℝ × ℝ)) (C : ℝ) : Prop :=
  0 < C ∧ S = closure (interior S) ∧
    ∀ u ∈ interior S, ∀ v ∈ interior S,
      ∃ γ : List (ℝ × ℝ), IsManhattanChainIn (interior S) γ u v ∧
        manhattanChainLength γ ≤ C * manhattanDist u v

/-- Unfolding formula for `IsManhattanQuasiconvex`. -/
@[simp]
theorem isManhattanQuasiconvex_def (S : Set (ℝ × ℝ)) (C : ℝ) :
    IsManhattanQuasiconvex S C =
      (0 < C ∧ S = closure (interior S) ∧
        ∀ u ∈ interior S, ∀ v ∈ interior S,
          ∃ γ : List (ℝ × ℝ), IsManhattanChainIn (interior S) γ u v ∧
            manhattanChainLength γ ≤ C * manhattanDist u v) := by
  rfl

private theorem uIcc_prod_singleton_subset_segment (x₁ x₂ t₀ : ℝ) :
    uIcc x₁ x₂ ×ˢ ({t₀} : Set ℝ) ⊆ segment ℝ (x₁, t₀) (x₂, t₀) := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  simp only [mem_singleton_iff] at ht
  rcases ht with rfl
  rw [← segment_eq_uIcc] at hx
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  refine ⟨a, b, ha, hb, hab, Prod.ext rfl ?_⟩
  change a * t + b * t = t
  calc a * t + b * t = (a + b) * t := (add_mul a b t).symm
    _ = t := by rw [hab, one_mul]

private theorem singleton_prod_uIcc_subset_segment (x₀ t₁ t₂ : ℝ) :
    ({x₀} : Set ℝ) ×ˢ uIcc t₁ t₂ ⊆ segment ℝ (x₀, t₁) (x₀, t₂) := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  simp only [mem_singleton_iff] at hx
  rcases hx with rfl
  rw [← segment_eq_uIcc] at ht
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := ht
  refine ⟨a, b, ha, hb, hab, Prod.ext ?_ rfl⟩
  change a * x + b * x = x
  calc a * x + b * x = (a + b) * x := (add_mul a b x).symm
    _ = x := by rw [hab, one_mul]

private theorem exists_open_interval_prod_horizontal {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {x₁ x₂ t₀ : ℝ} (hseg : segment ℝ (x₁, t₀) (x₂, t₀) ⊆ U) :
    ∃ δ > 0, uIcc x₁ x₂ ×ˢ Ioo (t₀ - δ) (t₀ + δ) ⊆ U := by
  have hsub : uIcc x₁ x₂ ×ˢ ({t₀} : Set ℝ) ⊆ U :=
    (uIcc_prod_singleton_subset_segment x₁ x₂ t₀).trans hseg
  obtain ⟨V, W, _, hW, hVsub, hWsub, hVW⟩ :=
    generalized_tube_lemma isCompact_uIcc isCompact_singleton hU hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW t₀ (hWsub rfl)
  refine ⟨δ, hδ, fun p hp ↦ hVW ⟨hVsub hp.1, hball ?_⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩

private theorem exists_open_interval_prod_vertical {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {x₀ t₁ t₂ : ℝ} (hseg : segment ℝ (x₀, t₁) (x₀, t₂) ⊆ U) :
    ∃ δ > 0, Ioo (x₀ - δ) (x₀ + δ) ×ˢ uIcc t₁ t₂ ⊆ U := by
  have hsub : ({x₀} : Set ℝ) ×ˢ uIcc t₁ t₂ ⊆ U :=
    (singleton_prod_uIcc_subset_segment x₀ t₁ t₂).trans hseg
  obtain ⟨V, W, hV, _, hVsub, hWsub, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hU hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV x₀ (hVsub rfl)
  refine ⟨δ, hδ, fun p hp ↦ hVW ⟨hball ?_, hWsub hp.2⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩

private theorem exists_seq_tendsto_of_ae_Ioo {t₀ δ : ℝ} (hδ : 0 < δ) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (t₀ - δ) (t₀ + δ) → P t) :
    ∃ seq : ℕ → ℝ, (∀ n, seq n ∈ Ioo (t₀ - δ) (t₀ + δ) ∧ P (seq n)) ∧
      Tendsto seq atTop (𝓝 t₀) := by
  have hex : ∀ n : ℕ, ∃ t ∈ Ioo (t₀ - min δ (1 / ((n : ℝ) + 1)))
      (t₀ + min δ (1 / ((n : ℝ) + 1))), P t := by
    intro n
    set r : ℝ := min δ (1 / ((n : ℝ) + 1))
    have hr : 0 < r := lt_min hδ (by positivity)
    have hsub : Ioo (t₀ - r) (t₀ + r) ⊆ Ioo (t₀ - δ) (t₀ + δ) :=
      Ioo_subset_Ioo (by linarith [min_le_left δ (1 / ((n : ℝ) + 1))])
        (by linarith [min_le_left δ (1 / ((n : ℝ) + 1))])
    by_contra hno
    push Not at hno
    have hnull : volume (Ioo (t₀ - r) (t₀ + r)) = 0 := by
      refine measure_mono_null (fun t ht ↦ ?_) hP
      intro hmem
      exact hno t ht (hmem (hsub ht))
    rw [Real.volume_Ioo] at hnull
    have hpos : 0 < (t₀ + r) - (t₀ - r) := by linarith
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr hpos)) hnull
  choose seq hseq_mem hseq_P using hex
  refine ⟨seq, fun n ↦ ⟨?_, hseq_P n⟩, ?_⟩
  · have hle : min δ (1 / ((n : ℝ) + 1)) ≤ δ := min_le_left _ _
    exact ⟨by linarith [(hseq_mem n).1], by linarith [(hseq_mem n).2]⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hle₁ : min δ (1 / ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := min_le_right _ _
    have hle₂ : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact ⟨by linarith [(hseq_mem n).1], by linarith [(hseq_mem n).2]⟩

/-- Fundamental Lipschitz estimate along a horizontal segment inside an open set `U` from an
almost-everywhere bound on the first partial derivative `partialDeriv₁`. -/
theorem norm_sub_le_of_horizontal_segment {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f : ℝ × ℝ → ℂ} {K : ℝ≥0} (hf : LipschitzOnWith K f U) {D : ℝ}
    (h_ae : ∀ᵐ p ∂(volume.restrict U), ‖partialDeriv₁ f p‖ ≤ D)
    {x₁ x₂ t₀ : ℝ} (hseg : segment ℝ (x₁, t₀) (x₂, t₀) ⊆ U) :
    ‖f (x₁, t₀) - f (x₂, t₀)‖ ≤ D * |x₁ - x₂| := by
  obtain ⟨δ, hδ, hrect⟩ := exists_open_interval_prod_horizontal hU hseg
  have h1 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ U → ‖partialDeriv₁ f p‖ ≤ D :=
    (ae_restrict_iff' hU.measurableSet).mp h_ae
  have h2 : ∀ᵐ p ∂(volume.prod (volume : Measure ℝ)),
      p.swap ∈ U → ‖partialDeriv₁ f p.swap‖ ≤ D :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
  have h3 : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ),
      (x, t) ∈ U → ‖partialDeriv₁ f (x, t)‖ ≤ D :=
    Measure.ae_ae_of_ae_prod h2
  have hgood : ∀ᵐ t ∂(volume : Measure ℝ),
      t ∈ Ioo (t₀ - δ) (t₀ + δ) → ‖f (x₁, t) - f (x₂, t)‖ ≤ D * |x₁ - x₂| := by
    filter_upwards [h3] with t ht htmem
    have hlip_t : LipschitzOnWith K (fun x ↦ f (x, t)) (uIcc x₁ x₂) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro a ha b hb
      have hbound := (lipschitzOnWith_iff_dist_le_mul.mp hf) (a, t) (hrect ⟨ha, htmem⟩)
        (b, t) (hrect ⟨hb, htmem⟩)
      simpa [Prod.dist_eq] using hbound
    have hac : AbsolutelyContinuousOnInterval (fun x ↦ f (x, t)) x₁ x₂ :=
      hlip_t.absolutelyContinuousOnInterval
    have hftc : ∫ x in x₁..x₂, partialDeriv₁ f (x, t) = f (x₂, t) - f (x₁, t) :=
      hac.integral_deriv_eq_sub_of_finiteDimensional
    have hbound_ae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ι x₁ x₂ → ‖partialDeriv₁ f (x, t)‖ ≤ D := by
      filter_upwards [ht] with x hx hxmem
      exact hx (hrect ⟨uIoc_subset_uIcc hxmem, htmem⟩)
    calc ‖f (x₁, t) - f (x₂, t)‖ = ‖f (x₂, t) - f (x₁, t)‖ := norm_sub_rev _ _
      _ = ‖∫ x in x₁..x₂, partialDeriv₁ f (x, t)‖ := by rw [← hftc]
      _ ≤ D * |x₂ - x₁| := intervalIntegral.norm_integral_le_of_norm_le_const_ae hbound_ae
      _ = D * |x₁ - x₂| := by rw [abs_sub_comm]
  obtain ⟨seq, hseq, hseq_lim⟩ := exists_seq_tendsto_of_ae_Ioo hδ hgood
  have hf_cont : ContinuousOn f U := hf.continuousOn
  have ht1 : Tendsto (fun n ↦ f (x₁, seq n)) atTop (𝓝 (f (x₁, t₀))) := by
    have hcont : ContinuousAt f (x₁, t₀) :=
      hf_cont.continuousAt (hU.mem_nhds (hseg (left_mem_segment ℝ _ _)))
    exact hcont.tendsto.comp (tendsto_const_nhds.prodMk_nhds hseq_lim)
  have ht2 : Tendsto (fun n ↦ f (x₂, seq n)) atTop (𝓝 (f (x₂, t₀))) := by
    have hcont : ContinuousAt f (x₂, t₀) :=
      hf_cont.continuousAt (hU.mem_nhds (hseg (right_mem_segment ℝ _ _)))
    exact hcont.tendsto.comp (tendsto_const_nhds.prodMk_nhds hseq_lim)
  exact le_of_tendsto (ht1.sub ht2).norm (Eventually.of_forall fun n ↦ (hseq n).2)

/-- Fundamental Lipschitz estimate along a vertical segment inside an open set `U` from an
almost-everywhere bound on the second partial derivative `partialDeriv₂`. -/
theorem norm_sub_le_of_vertical_segment {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f : ℝ × ℝ → ℂ} {K : ℝ≥0} (hf : LipschitzOnWith K f U) {D : ℝ}
    (h_ae : ∀ᵐ p ∂(volume.restrict U), ‖partialDeriv₂ f p‖ ≤ D)
    {x₀ t₁ t₂ : ℝ} (hseg : segment ℝ (x₀, t₁) (x₀, t₂) ⊆ U) :
    ‖f (x₀, t₁) - f (x₀, t₂)‖ ≤ D * |t₁ - t₂| := by
  obtain ⟨δ, hδ, hrect⟩ := exists_open_interval_prod_vertical hU hseg
  have h1 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ U → ‖partialDeriv₂ f p‖ ≤ D :=
    (ae_restrict_iff' hU.measurableSet).mp h_ae
  have h2 : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ t ∂(volume : Measure ℝ),
      (x, t) ∈ U → ‖partialDeriv₂ f (x, t)‖ ≤ D :=
    Measure.ae_ae_of_ae_prod h1
  have hgood : ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ Ioo (x₀ - δ) (x₀ + δ) → ‖f (x, t₁) - f (x, t₂)‖ ≤ D * |t₁ - t₂| := by
    filter_upwards [h2] with x hx hxmem
    have hlip_x : LipschitzOnWith K (fun t ↦ f (x, t)) (uIcc t₁ t₂) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro a ha b hb
      have hbound := (lipschitzOnWith_iff_dist_le_mul.mp hf) (x, a) (hrect ⟨hxmem, ha⟩)
        (x, b) (hrect ⟨hxmem, hb⟩)
      simpa [Prod.dist_eq] using hbound
    have hac : AbsolutelyContinuousOnInterval (fun t ↦ f (x, t)) t₁ t₂ :=
      hlip_x.absolutelyContinuousOnInterval
    have hftc : ∫ t in t₁..t₂, partialDeriv₂ f (x, t) = f (x, t₂) - f (x, t₁) :=
      hac.integral_deriv_eq_sub_of_finiteDimensional
    have hbound_ae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι t₁ t₂ → ‖partialDeriv₂ f (x, t)‖ ≤ D := by
      filter_upwards [hx] with t ht htmem
      exact ht (hrect ⟨hxmem, uIoc_subset_uIcc htmem⟩)
    calc ‖f (x, t₁) - f (x, t₂)‖ = ‖f (x, t₂) - f (x, t₁)‖ := norm_sub_rev _ _
      _ = ‖∫ t in t₁..t₂, partialDeriv₂ f (x, t)‖ := by rw [← hftc]
      _ ≤ D * |t₂ - t₁| := intervalIntegral.norm_integral_le_of_norm_le_const_ae hbound_ae
      _ = D * |t₁ - t₂| := by rw [abs_sub_comm]
  obtain ⟨seq, hseq, hseq_lim⟩ := exists_seq_tendsto_of_ae_Ioo hδ hgood
  have hf_cont : ContinuousOn f U := hf.continuousOn
  have ht1 : Tendsto (fun n ↦ f (seq n, t₁)) atTop (𝓝 (f (x₀, t₁))) := by
    have hcont : ContinuousAt f (x₀, t₁) :=
      hf_cont.continuousAt (hU.mem_nhds (hseg (left_mem_segment ℝ _ _)))
    exact hcont.tendsto.comp (hseq_lim.prodMk_nhds tendsto_const_nhds)
  have ht2 : Tendsto (fun n ↦ f (seq n, t₂)) atTop (𝓝 (f (x₀, t₂))) := by
    have hcont : ContinuousAt f (x₀, t₂) :=
      hf_cont.continuousAt (hU.mem_nhds (hseg (right_mem_segment ℝ _ _)))
    exact hcont.tendsto.comp (hseq_lim.prodMk_nhds tendsto_const_nhds)
  exact le_of_tendsto (ht1.sub ht2).norm (Eventually.of_forall fun n ↦ (hseq n).2)

/-- Combined Manhattan estimate along any axis-aligned segment contained in an open set `U`. -/
theorem norm_sub_le_of_manhattanSegment {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f : ℝ × ℝ → ℂ} {K : ℝ≥0} (hf : LipschitzOnWith K f U) {D : ℝ}
    (h_ae : ∀ᵐ p ∂(volume.restrict U), ‖partialDeriv₁ f p‖ ≤ D ∧ ‖partialDeriv₂ f p‖ ≤ D)
    {p q : ℝ × ℝ} (haxis : IsManhattanSegment p q) (hseg : segment ℝ p q ⊆ U) :
    ‖f p - f q‖ ≤ D * manhattanDist p q := by
  rcases p with ⟨x₁, t₁⟩
  rcases q with ⟨x₂, t₂⟩
  rcases haxis with rfl | rfl
  · have h := norm_sub_le_of_vertical_segment hU hf (h_ae.mono fun _ hp ↦ hp.2) hseg
    simpa [manhattanDist_def] using h
  · have h := norm_sub_le_of_horizontal_segment hU hf (h_ae.mono fun _ hp ↦ hp.1) hseg
    simpa [manhattanDist_def] using h

/-- Telescope estimate along a Manhattan polygonal chain contained in an open set `U`. -/
theorem norm_sub_le_of_isManhattanChainIn {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f : ℝ × ℝ → ℂ} {K : ℝ≥0} (hf : LipschitzOnWith K f U) {D : ℝ}
    (h_ae : ∀ᵐ p ∂(volume.restrict U), ‖partialDeriv₁ f p‖ ≤ D ∧ ‖partialDeriv₂ f p‖ ≤ D)
    {γ : List (ℝ × ℝ)} {u v : ℝ × ℝ} (hγ : IsManhattanChainIn U γ u v) :
    ‖f u - f v‖ ≤ D * manhattanChainLength γ := by
  induction γ generalizing u with
  | nil =>
    simp [IsManhattanChainIn] at hγ
  | cons p rest ih =>
    cases rest with
    | nil =>
      obtain ⟨hu, hv, _, _⟩ := hγ
      simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hu hv
      subst hu; subst hv
      simp
    | cons q tail =>
      obtain ⟨hu, hv, hmem, hchain⟩ := hγ
      simp only [List.head?_cons, Option.some.injEq] at hu
      subst hu
      rw [List.isChain_cons_cons] at hchain
      have hv' : (q :: tail).getLast? = some v := by
        simpa [List.getLast?_cons_cons] using hv
      have hsub : IsManhattanChainIn U (q :: tail) q v :=
        ⟨rfl, hv', fun r hr ↦ hmem r (List.mem_cons_of_mem p hr), hchain.2⟩
      have hstep : ‖f p - f q‖ ≤ D * manhattanDist p q :=
        norm_sub_le_of_manhattanSegment hU hf h_ae hchain.1.1 hchain.1.2
      have hrest : ‖f q - f v‖ ≤ D * manhattanChainLength (q :: tail) := ih hsub
      calc ‖f p - f v‖ ≤ ‖f p - f q‖ + ‖f q - f v‖ :=
            norm_sub_le_norm_sub_add_norm_sub (f p) (f q) (f v)
        _ ≤ D * manhattanDist p q + D * manhattanChainLength (q :: tail) :=
            add_le_add hstep hrest
        _ = D * manhattanChainLength (p :: q :: tail) := by
            simp [mul_add]

/-- Sharp Manhattan Lipschitz bound on a `C`-Manhattan-quasiconvex domain `S` for a Lipschitz
function whose coordinate partial derivatives are bounded almost everywhere by `D` on `S`. -/
theorem IsManhattanQuasiconvex.manhattan_lipschitz_of_ae_partialDeriv_le
    {S : Set (ℝ × ℝ)} {C D : ℝ} {f : ℝ × ℝ → ℂ} {K : ℝ≥0}
    (hS : IsManhattanQuasiconvex S C) (hf : LipschitzOnWith K f S) (hD : 0 ≤ D)
    (h_ae : ∀ᵐ p ∂(volume.restrict S), ‖partialDeriv₁ f p‖ ≤ D ∧ ‖partialDeriv₂ f p‖ ≤ D) :
    ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ (C * D) * manhattanDist u v := by
  obtain ⟨_, hS_cl, hchains⟩ := hS
  have h_ae_int : ∀ᵐ p ∂(volume.restrict (interior S)),
      ‖partialDeriv₁ f p‖ ≤ D ∧ ‖partialDeriv₂ f p‖ ≤ D :=
    ae_restrict_of_ae_restrict_of_subset interior_subset h_ae
  have hf_int : LipschitzOnWith K f (interior S) := hf.mono interior_subset
  have hint : ∀ u ∈ interior S, ∀ v ∈ interior S,
      ‖f u - f v‖ ≤ (C * D) * manhattanDist u v := by
    intro u hu v hv
    obtain ⟨γ, hγ, hlen⟩ := hchains u hu v hv
    calc ‖f u - f v‖ ≤ D * manhattanChainLength γ :=
          norm_sub_le_of_isManhattanChainIn isOpen_interior hf_int h_ae_int hγ
      _ ≤ D * (C * manhattanDist u v) := mul_le_mul_of_nonneg_left hlen hD
      _ = (C * D) * manhattanDist u v := by ring
  intro u hu v hv
  have hu' : u ∈ closure (interior S) := hS_cl ▸ hu
  have hv' : v ∈ closure (interior S) := hS_cl ▸ hv
  obtain ⟨un, hun_mem, hun_lim⟩ := mem_closure_iff_seq_limit.mp hu'
  obtain ⟨vn, hvn_mem, hvn_lim⟩ := mem_closure_iff_seq_limit.mp hv'
  have hfu : Tendsto (fun n ↦ f (un n)) atTop (𝓝 (f u)) :=
    (hf.continuousOn u hu).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hun_lim
        (Eventually.of_forall fun n ↦ interior_subset (hun_mem n)))
  have hfv : Tendsto (fun n ↦ f (vn n)) atTop (𝓝 (f v)) :=
    (hf.continuousOn v hv).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hvn_lim
        (Eventually.of_forall fun n ↦ interior_subset (hvn_mem n)))
  have hmd : Tendsto (fun n ↦ (C * D) * manhattanDist (un n) (vn n)) atTop
      (𝓝 ((C * D) * manhattanDist u v)) := by
    have h1 : Tendsto (fun n ↦ |(un n).1 - (vn n).1|) atTop (𝓝 |u.1 - v.1|) :=
      ((continuous_fst.tendsto _ |>.comp hun_lim).sub
        (continuous_fst.tendsto _ |>.comp hvn_lim)).abs
    have h2 : Tendsto (fun n ↦ |(un n).2 - (vn n).2|) atTop (𝓝 |u.2 - v.2|) :=
      ((continuous_snd.tendsto _ |>.comp hun_lim).sub
        (continuous_snd.tendsto _ |>.comp hvn_lim)).abs
    exact (h1.add h2).const_mul (C * D)
  exact le_of_tendsto_of_tendsto (hfu.sub hfv).norm hmd
    (Eventually.of_forall fun n ↦ hint (un n) (hun_mem n) (vn n) (hvn_mem n))

/-- Standard `LipschitzOnWith` consequence of `manhattan_lipschitz_of_ae_partialDeriv_le`
with respect to the product metric on `ℝ × ℝ`. -/
theorem IsManhattanQuasiconvex.lipschitzOnWith_of_ae_partialDeriv_le
    {S : Set (ℝ × ℝ)} {C D : ℝ} {f : ℝ × ℝ → ℂ} {K : ℝ≥0}
    (hS : IsManhattanQuasiconvex S C) (hf : LipschitzOnWith K f S) (hD : 0 ≤ D)
    (h_ae : ∀ᵐ p ∂(volume.restrict S), ‖partialDeriv₁ f p‖ ≤ D ∧ ‖partialDeriv₂ f p‖ ≤ D) :
    LipschitzOnWith (Real.toNNReal (2 * C * D)) f S := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  have h := hS.manhattan_lipschitz_of_ae_partialDeriv_le hf hD h_ae u hu v hv
  rw [dist_eq_norm, Real.coe_toNNReal _ (by nlinarith [hS.1])]
  calc ‖f u - f v‖ ≤ (C * D) * manhattanDist u v := h
    _ ≤ (C * D) * (2 * dist u v) :=
        mul_le_mul_of_nonneg_left (manhattanDist_le_two_mul_dist u v)
          (mul_nonneg (le_of_lt hS.1) hD)
    _ = (2 * C * D) * dist u v := by ring

/-- Pointwise limits on a `C`-Manhattan-quasiconvex domain `S` of Lipschitz functions whose
coordinate partial derivatives are uniformly bounded almost everywhere by `τ` satisfy the
sharp Manhattan Lipschitz bound `(C * τ) * manhattanDist u v`. -/
theorem IsManhattanQuasiconvex.lipschitzOn_of_tendsto_of_ae_partialDeriv_le
    {S : Set (ℝ × ℝ)} {C τ : ℝ} {f_m : ℕ → ℝ × ℝ → ℂ} {f : ℝ × ℝ → ℂ}
    (hS : IsManhattanQuasiconvex S C) (hτ : 0 ≤ τ)
    (hLip : ∀ m, ∃ K : ℝ≥0, LipschitzOnWith K (f_m m) S)
    (h_ae : ∀ m, ∀ᵐ p ∂(volume.restrict S),
      ‖partialDeriv₁ (f_m m) p‖ ≤ τ ∧ ‖partialDeriv₂ (f_m m) p‖ ≤ τ)
    (htend : ∀ u ∈ S, Tendsto (fun m ↦ f_m m u) atTop (𝓝 (f u))) :
    ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ (C * τ) * manhattanDist u v := by
  intro u hu v hv
  have hlim : Tendsto (fun m ↦ ‖f_m m u - f_m m v‖) atTop (𝓝 ‖f u - f v‖) :=
    ((htend u hu).sub (htend v hv)).norm
  refine le_of_tendsto hlim (Eventually.of_forall fun m ↦ ?_)
  obtain ⟨K, hK⟩ := hLip m
  exact hS.manhattan_lipschitz_of_ae_partialDeriv_le hK hτ (h_ae m) u hu v hv

/-- Standard `LipschitzOnWith` consequence of `lipschitzOn_of_tendsto_of_ae_partialDeriv_le`
with respect to the product metric on `ℝ × ℝ`. -/
theorem IsManhattanQuasiconvex.lipschitzOnWith_of_tendsto_of_ae_partialDeriv_le
    {S : Set (ℝ × ℝ)} {C τ : ℝ} {f_m : ℕ → ℝ × ℝ → ℂ} {f : ℝ × ℝ → ℂ}
    (hS : IsManhattanQuasiconvex S C) (hτ : 0 ≤ τ)
    (hLip : ∀ m, ∃ K : ℝ≥0, LipschitzOnWith K (f_m m) S)
    (h_ae : ∀ m, ∀ᵐ p ∂(volume.restrict S),
      ‖partialDeriv₁ (f_m m) p‖ ≤ τ ∧ ‖partialDeriv₂ (f_m m) p‖ ≤ τ)
    (htend : ∀ u ∈ S, Tendsto (fun m ↦ f_m m u) atTop (𝓝 (f u))) :
    LipschitzOnWith (Real.toNNReal (2 * C * τ)) f S := by
  refine lipschitzOnWith_of_tendsto (fun m ↦ ?_) htend
  obtain ⟨K, hK⟩ := hLip m
  exact hS.lipschitzOnWith_of_ae_partialDeriv_le hK hτ (h_ae m)

/-! ### 4. Concrete Geometric Witnesses -/

/-- Every non-degenerate closed rectangle `[a, b] × [c, d]` is `1`-Manhattan-quasiconvex. -/
theorem isManhattanQuasiconvex_Icc_prod {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    IsManhattanQuasiconvex (Icc a b ×ˢ Icc c d) 1 := by
  have hint : interior (Icc a b ×ˢ Icc c d) = Ioo a b ×ˢ Ioo c d := by
    rw [interior_prod_eq, interior_Icc, interior_Icc]
  have hcl : Icc a b ×ˢ Icc c d = closure (interior (Icc a b ×ˢ Icc c d)) := by
    rw [hint, closure_prod_eq, closure_Ioo (ne_of_lt hab), closure_Ioo (ne_of_lt hcd)]
  have hconv : Convex ℝ (Ioo a b ×ˢ Ioo c d) := (convex_Ioo a b).prod (convex_Ioo c d)
  refine ⟨zero_lt_one, hcl, fun u hu v hv ↦ ?_⟩
  rw [hint] at hu hv ⊢
  let w : ℝ × ℝ := (v.1, u.2)
  have hw : w ∈ Ioo a b ×ˢ Ioo c d := ⟨hv.1, hu.2⟩
  refine ⟨[u, w, v], ?_, ?_⟩
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    · rw [List.isChain_cons_cons, List.isChain_cons_cons]
      refine ⟨⟨Or.inr rfl, hconv.segment_subset hu hw⟩,
        ⟨Or.inl rfl, hconv.segment_subset hw hv⟩, List.isChain_singleton _⟩
  · simp [w, manhattanChainLength, manhattanDist_def]

/-- Every non-degenerate closed right triangle `{(x, t) | 0 ≤ t ≤ x ≤ ℓ}` is
`1`-Manhattan-quasiconvex. -/
theorem isManhattanQuasiconvex_closedTriangle {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsManhattanQuasiconvex {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ ℓ} 1 := by
  let T : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ ℓ}
  let T₀ : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < ℓ}
  have hT₀_open : IsOpen T₀ := by
    have h1 : IsOpen {p : ℝ × ℝ | (0 : ℝ) < p.2} := isOpen_lt continuous_const continuous_snd
    have h2 : IsOpen {p : ℝ × ℝ | p.2 < p.1} := isOpen_lt continuous_snd continuous_fst
    have h3 : IsOpen {p : ℝ × ℝ | p.1 < ℓ} := isOpen_lt continuous_fst continuous_const
    exact h1.inter (h2.inter h3)
  have hT_closed : IsClosed T := by
    have h1 : IsClosed {p : ℝ × ℝ | (0 : ℝ) ≤ p.2} := isClosed_le continuous_const continuous_snd
    have h2 : IsClosed {p : ℝ × ℝ | p.2 ≤ p.1} := isClosed_le continuous_snd continuous_fst
    have h3 : IsClosed {p : ℝ × ℝ | p.1 ≤ ℓ} := isClosed_le continuous_fst continuous_const
    exact h1.inter (h2.inter h3)
  have hT₀_sub : T₀ ⊆ T := fun p ⟨h1, h2, h3⟩ ↦ ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩
  have hint : interior T = T₀ := by
    refine subset_antisymm ?_ (interior_maximal hT₀_sub hT₀_open)
    intro p hp
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hballT : Metric.ball p r ⊆ T := hball.trans interior_subset
    have h1 : (p.1, p.2 - r / 2) ∈ T := hballT (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [sub_self, abs_zero]
      exact max_lt hr (by rw [show p.2 - r / 2 - p.2 = -(r / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]; linarith))
    have h2 : (p.1 - r / 2, p.2) ∈ T := hballT (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [sub_self, abs_zero]
      exact max_lt (by rw [show p.1 - r / 2 - p.1 = -(r / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]; linarith) hr)
    have h3 : (p.1 + r / 2, p.2) ∈ T := hballT (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [sub_self, abs_zero]
      exact max_lt (by rw [show p.1 + r / 2 - p.1 = r / 2 by ring,
        abs_of_pos (by linarith)]; linarith) hr)
    exact ⟨by linarith [h1.1], by linarith [h2.2.1], by linarith [h3.2.2]⟩
  have hcl : T = closure (interior T) := by
    rw [hint]
    refine subset_antisymm ?_ (closure_minimal hT₀_sub hT_closed)
    intro p hp
    rw [mem_closure_iff_seq_limit]
    let q : ℝ × ℝ := (2 * ℓ / 3, ℓ / 3)
    refine ⟨fun n ↦ ((1 - 1 / ((n : ℝ) + 2)) * p.1 + (1 / ((n : ℝ) + 2)) * q.1,
        (1 - 1 / ((n : ℝ) + 2)) * p.2 + (1 / ((n : ℝ) + 2)) * q.2), fun n ↦ ?_, ?_⟩
    · have hs_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hs_lt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have h1s : 0 < 1 - 1 / ((n : ℝ) + 2) := sub_pos.mpr hs_lt
      change 0 < (1 - 1 / ((n : ℝ) + 2)) * p.2 + (1 / ((n : ℝ) + 2)) * (ℓ / 3) ∧
        (1 - 1 / ((n : ℝ) + 2)) * p.2 + (1 / ((n : ℝ) + 2)) * (ℓ / 3) <
          (1 - 1 / ((n : ℝ) + 2)) * p.1 + (1 / ((n : ℝ) + 2)) * (2 * ℓ / 3) ∧
        (1 - 1 / ((n : ℝ) + 2)) * p.1 + (1 / ((n : ℝ) + 2)) * (2 * ℓ / 3) < ℓ
      refine ⟨by nlinarith [hp.1], by nlinarith [hp.2.1], by nlinarith [hp.2.2]⟩
    · have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp only [Function.comp_apply]; push_cast; ring_nf
      have hfst : Tendsto (fun n : ℕ ↦
          (1 - 1 / ((n : ℝ) + 2)) * p.1 + (1 / ((n : ℝ) + 2)) * q.1) atTop (𝓝 p.1) := by
        simpa using
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).mul_const p.1).add (hzero.mul_const q.1)
      have hsnd : Tendsto (fun n : ℕ ↦
          (1 - 1 / ((n : ℝ) + 2)) * p.2 + (1 / ((n : ℝ) + 2)) * q.2) atTop (𝓝 p.2) := by
        simpa using
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).mul_const p.2).add (hzero.mul_const q.2)
      exact hfst.prodMk_nhds hsnd
  have hconv : Convex ℝ T₀ := by
    intro p hp q hq a b ha hb hab
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hq
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      change 0 < a * p.2 + b * q.2 ∧ a * p.2 + b * q.2 < a * p.1 + b * q.1 ∧
        a * p.1 + b * q.1 < ℓ
      refine ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2.1, hq.2.1],
        by nlinarith [hp.2.2, hq.2.2]⟩
  refine ⟨zero_lt_one, hcl, fun u hu v hv ↦ ?_⟩
  rw [hint] at hu hv ⊢
  rcases le_total u.1 v.1 with huv | hvu
  · let w : ℝ × ℝ := (v.1, u.2)
    have hw : w ∈ T₀ := ⟨hu.1, lt_of_lt_of_le hu.2.1 huv, hv.2.2⟩
    refine ⟨[u, w, v], ?_, ?_⟩
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      · rw [List.isChain_cons_cons, List.isChain_cons_cons]
        refine ⟨⟨Or.inr rfl, hconv.segment_subset hu hw⟩,
          ⟨Or.inl rfl, hconv.segment_subset hw hv⟩, List.isChain_singleton _⟩
    · simp [w, manhattanChainLength, manhattanDist_def]
  · let w : ℝ × ℝ := (u.1, v.2)
    have hw : w ∈ T₀ := ⟨hv.1, lt_of_lt_of_le hv.2.1 hvu, hu.2.2⟩
    refine ⟨[u, w, v], ?_, ?_⟩
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      · rw [List.isChain_cons_cons, List.isChain_cons_cons]
        refine ⟨⟨Or.inl rfl, hconv.segment_subset hu hw⟩,
          ⟨Or.inr rfl, hconv.segment_subset hw hv⟩, List.isChain_singleton _⟩
    · simp only [w, manhattanChainLength, manhattanDist_def, sub_self, abs_zero, zero_add,
        add_zero, one_mul]
      linarith

end ManhattanGeometry

end Metric

end
