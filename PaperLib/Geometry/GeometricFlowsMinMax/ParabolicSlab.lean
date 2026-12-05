module

public import PaperLib.Analysis.ParabolicEllipticSchauder.Stationary
public import TauCeti.Analysis.Holder.Algebra
public import TauCeti.Analysis.Holder.Inclusion
public import TauCeti.Analysis.Holder.Integral
public import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear
public import TauCeti.Analysis.PDE.Parabolic.Holder.Localization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Slab Parabolic Hölder Utilities: Small-Time, Matrix Inverse, and Difference Quotients

This module provides reusable parabolic Hölder slab infrastructure for short-time quasilinear
parabolic existence and local smoothness bootstrapping on closed slabs `E × [a, b]`:

1. **Small-time zero-initial-trace absorption**: if `u ∈ ParabolicC2HolderSpace α E F hab` has
   vanishing initial trace at `a`, then `‖valueL u‖ ≤ (b - a) ‖timeDerivL u‖`, so for `α < 1` and
   any `η > 0`, `‖valueHolderL u‖ + ‖spatialFDerivHolderL u‖ ≤ η ‖u‖` for small `b - a`.
2. **Reciprocal and matrix inverse in `HolderSpace`**: pointwise inversion of strictly positive
   scalar Hölder functions and Cramer-rule matrix inversion in `Matrix ι ι (HolderSpace α X ℝ)`,
   with explicit norm and Lipschitz bounds.
3. **Lower-exponent Hölder embedding, spatial translation, and difference-quotient convergence**:
   continuous embedding `C^α → C^β` (`0 < β ≤ α`, without boundedness of the domain), spatial
   translation continuity in `C^β`, and `C^β`-norm convergence of spatial difference quotients.
4. **Lower-exponent embedding and spatial translation on `CkHolderSpace` and
   `ParabolicC2HolderSpace`**: continuous embeddings `embedL`, spatial translations
   `translateL` / `translateSpatialL`, and difference quotients `diffQuotCk` / `diffQuotParabolic`.
-/

public noncomputable section

open MeasureTheory Set Filter Topology TauCeti ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

namespace TauCeti

/-! ### 1. Small-Time Zero-Initial-Trace Absorption -/

namespace ParabolicC2HolderSpace

section SmallTime

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}

/-- If an order-two parabolic Hölder map vanishes at the initial time `a`, then its supremum norm
is controlled by `(b - a) * ‖timeDerivL u‖`. -/
theorem norm_valueL_le_of_spatialTrace_eq_zero (u : ParabolicC2HolderSpace α E F hab)
    (h0 : u.spatialTrace ⟨a, left_mem_Icc.2 hab.le⟩ = 0) :
    ‖valueL u‖ ≤ (b - a) * ‖timeDerivL u‖ := by
  have hnonneg : 0 ≤ (b - a) * ‖timeDerivL u‖ :=
    mul_nonneg (sub_nonneg.2 hab.le) (norm_nonneg _)
  refine (BoundedContinuousFunction.norm_le hnonneg).2 fun p ↦ ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  have hinit : timeExtension hab.le u x a = 0 := by
    rw [timeExtension_of_mem hab.le u x ⟨a, left_mem_Icc.2 hab.le⟩]
    simpa [spatialTrace_apply] using congrArg (fun g : CkHolderSpace 2 α E F ↦ g x) h0
  have hbound : ∀ s (hs : s ∈ Icc a b),
      ‖timeDerivL u (slabMk x ⟨s, hs⟩)‖ ≤ ‖timeDerivL u‖ := fun s hs ↦ by
    rw [← HolderSpace.toBoundedContinuousFunction_apply]
    exact ((timeDerivL u).toBoundedContinuousFunction.norm_coe_le_norm _).trans
      (timeDerivL u).norm_toBoundedContinuousFunction_le
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := timeExtension hab.le u x)
    (f' := fun s ↦ timeDerivL u (slabMk x (projIcc a b hab.le s)))
    (fun s hs ↦ by
      simpa only [projIcc_of_mem hab.le hs] using u.hasTimeDerivWithinAt x ⟨s, hs⟩)
    (fun s hs ↦ by
      simpa only [projIcc_of_mem hab.le hs] using hbound s hs)
    (convex_Icc a b) (left_mem_Icc.2 hab.le) t.2
  rw [timeExtension_of_mem hab.le u x t, hinit, sub_zero] at hmv
  have htdist : ‖(t : ℝ) - a‖ ≤ b - a := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 t.2.1)]
    exact sub_le_sub_right t.2.2 a
  exact hmv.trans ((mul_le_mul_of_nonneg_left htdist (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- If an order-two parabolic Hölder map vanishes at the initial time `a`, then `‖valueL u‖ ≤
(b - a) * ‖u‖`. -/
theorem norm_valueL_le_mul_of_spatialTrace_eq_zero (u : ParabolicC2HolderSpace α E F hab)
    (h0 : u.spatialTrace ⟨a, left_mem_Icc.2 hab.le⟩ = 0) :
    ‖valueL u‖ ≤ (b - a) * ‖u‖ :=
  (norm_valueL_le_of_spatialTrace_eq_zero u h0).trans
    (mul_le_mul_of_nonneg_left (norm_timeDerivL_le u) (sub_nonneg.2 hab.le))

/-- **Small-time lower-order absorption for zero initial trace**: for `α < 1` and any `η > 0`,
there exists `δ > 0` (independent of `E`, `F`, `a`, `b`) such that on any slab of length at most
`δ`, every `u` with vanishing initial trace satisfies
`‖valueHolderL u‖ + ‖spatialFDerivHolderL u‖ ≤ η * ‖u‖`. -/
theorem exists_small_time_lower_order_le (hα : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ {a b : ℝ} {hab : a < b}, b - a ≤ δ →
      ∀ u : ParabolicC2HolderSpace α E F hab,
        u.spatialTrace ⟨a, left_mem_Icc.2 hab.le⟩ = 0 →
        ‖valueHolderL hα.le u‖ + ‖spatialFDerivHolderL hα.le u‖ ≤ η * ‖u‖ := by
  obtain ⟨C, hC⟩ := exists_norm_valueHolderL_add_norm_spatialFDerivHolderL_le (E := E) (F := F)
    hα (half_pos hη)
  let C' := max C 0 + 1
  have hC'_pos : 0 < C' := by positivity
  refine ⟨(η / 2) / C', div_pos (half_pos hη) hC'_pos, fun {a b hab} hba u h0 ↦ ?_⟩
  have hval := norm_valueL_le_mul_of_spatialTrace_eq_zero u h0
  have hCC' : C ≤ C' := (le_max_left C 0).trans (le_add_of_nonneg_right zero_le_one)
  have h1 : C * ‖valueL u‖ ≤ (η / 2) * ‖u‖ := by
    calc C * ‖valueL u‖
        ≤ C' * ‖valueL u‖ := mul_le_mul_of_nonneg_right hCC' (norm_nonneg _)
      _ ≤ C' * ((b - a) * ‖u‖) := mul_le_mul_of_nonneg_left hval hC'_pos.le
      _ ≤ C' * (((η / 2) / C') * ‖u‖) := by gcongr
      _ = (η / 2) * ‖u‖ := by field_simp [hC'_pos.ne']
  linarith [hC u]

end SmallTime

end ParabolicC2HolderSpace

/-! ### 2. Reciprocal and Matrix Inverse in `HolderSpace` -/

namespace HolderSpace

section Reciprocal

variable {α : ℝ≥0} {X : Type*} [MetricSpace X]

private theorem holderWith_inv_of_pos (f : HolderSpace α X ℝ) {c : ℝ} (hc : 0 < c)
    (hf : ∀ x, c ≤ f x) :
    HolderWith (NNReal.mk (c⁻¹ ^ 2) (by positivity) * nnHolderNorm α (f : X → ℝ)) α
      (fun x ↦ (f x)⁻¹) := by
  intro x y
  rw [edist_dist, Real.dist_eq]
  have hfx : 0 < f x := hc.trans_le (hf x)
  have hfy : 0 < f y := hc.trans_le (hf y)
  have hdiff : |(f x)⁻¹ - (f y)⁻¹| ≤ c⁻¹ ^ 2 * dist (f x) (f y) := by
    have heq : (f x)⁻¹ - (f y)⁻¹ = (f y - f x) / (f x * f y) := by
      field_simp [hfx.ne', hfy.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hfx hfy), div_eq_inv_mul,
      ← Real.dist_eq, dist_comm]
    have hprod : c ^ 2 ≤ f x * f y := by
      rw [sq]
      exact mul_le_mul (hf x) (hf y) hc.le hfx.le
    have hinv : (f x * f y)⁻¹ ≤ c⁻¹ ^ 2 := by
      rw [inv_pow]
      exact inv_anti₀ (sq_pos_of_pos hc) hprod
    exact mul_le_mul_of_nonneg_right hinv dist_nonneg
  have hdist :
      dist (f x) (f y) ≤ (nnHolderNorm α (f : X → ℝ) : ℝ) * dist x y ^ (α : ℝ) := by
    simpa only [coe_toBoundedContinuousFunction] using f.holderWith.dist_le x y
  have hle : |(f x)⁻¹ - (f y)⁻¹| ≤
      (c⁻¹ ^ 2 * (nnHolderNorm α (f : X → ℝ) : ℝ)) * dist x y ^ (α : ℝ) :=
    hdiff.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (by ring))
  calc ENNReal.ofReal |(f x)⁻¹ - (f y)⁻¹|
      ≤ ENNReal.ofReal
          ((c⁻¹ ^ 2 * (nnHolderNorm α (f : X → ℝ) : ℝ)) * dist x y ^ (α : ℝ)) :=
        ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal (c⁻¹ ^ 2 * (nnHolderNorm α (f : X → ℝ) : ℝ)) *
          ENNReal.ofReal (dist x y ^ (α : ℝ)) := ENNReal.ofReal_mul (by positivity)
    _ = ↑(NNReal.mk (c⁻¹ ^ 2) (by positivity) * nnHolderNorm α (f : X → ℝ)) *
          edist x y ^ (α : ℝ) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg, ← edist_dist]
        congr 1
        rw [← ENNReal.ofReal_coe_nnreal]
        simp [NNReal.coe_mul]

/-- Pointwise reciprocal of a scalar Hölder function bounded below by `c > 0`. -/
def invOfPos (f : HolderSpace α X ℝ) {c : ℝ} (hc : 0 < c) (hf : ∀ x, c ≤ f x) :
    HolderSpace α X ℝ :=
  let bcf : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ (f x)⁻¹)
    (f.continuous.inv₀ fun x ↦ (hc.trans_le (hf x)).ne')
    c⁻¹
    (fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hc.trans_le (hf x)))]
      exact inv_anti₀ hc (hf x))
  have hmem : MemHolder α (bcf : X → ℝ) := (holderWith_inv_of_pos f hc hf).memHolder
  ofBoundedContinuousFunction bcf hmem

@[simp]
theorem invOfPos_apply (f : HolderSpace α X ℝ) {c : ℝ} (hc : 0 < c)
    (hf : ∀ x, c ≤ f x) (x : X) :
    invOfPos f hc hf x = (f x)⁻¹ := by
  unfold invOfPos
  exact ofBoundedContinuousFunction_apply _ _ x

@[simp]
theorem invOfPos_mul (f : HolderSpace α X ℝ) {c : ℝ} (hc : 0 < c) (hf : ∀ x, c ≤ f x) :
    invOfPos f hc hf * f = 1 := by
  ext x
  simp only [mul_apply, invOfPos_apply, one_apply]
  exact inv_mul_cancel₀ (hc.trans_le (hf x)).ne'

@[simp]
theorem mul_invOfPos (f : HolderSpace α X ℝ) {c : ℝ} (hc : 0 < c) (hf : ∀ x, c ≤ f x) :
    f * invOfPos f hc hf = 1 := by
  rw [mul_comm, invOfPos_mul]

/-- Explicit Hölder norm bound for `invOfPos`: `‖f⁻¹‖ ≤ c⁻¹ + c⁻² ‖f‖`. -/
theorem norm_invOfPos_le (f : HolderSpace α X ℝ) {c : ℝ} (hc : 0 < c) (hf : ∀ x, c ≤ f x) :
    ‖invOfPos f hc hf‖ ≤ c⁻¹ + c⁻¹ ^ 2 * ‖f‖ := by
  rw [norm_def]
  have hsup : ‖(invOfPos f hc hf).toBoundedContinuousFunction‖ ≤ c⁻¹ := by
    refine (BoundedContinuousFunction.norm_le (inv_nonneg.2 hc.le)).2 fun x ↦ ?_
    rw [toBoundedContinuousFunction_apply, invOfPos_apply, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (hc.trans_le (hf x)))]
    exact inv_anti₀ hc (hf x)
  have hfn : ((invOfPos f hc hf).toBoundedContinuousFunction : X → ℝ) = fun x ↦ (f x)⁻¹ :=
    funext fun x ↦ by rw [toBoundedContinuousFunction_apply, invOfPos_apply]
  have hsemi :
      (nnHolderNorm α ((invOfPos f hc hf).toBoundedContinuousFunction : X → ℝ) : ℝ) ≤
      c⁻¹ ^ 2 * ‖f‖ := by
    rw [hfn]
    have h1 : (nnHolderNorm α (fun x ↦ (f x)⁻¹) : ℝ) ≤
        c⁻¹ ^ 2 * (nnHolderNorm α (f : X → ℝ) : ℝ) := by
      exact_mod_cast (holderWith_inv_of_pos f hc hf).nnholderNorm_le
    have h2 : (nnHolderNorm α (f : X → ℝ) : ℝ) ≤ ‖f‖ := by
      rw [← coe_toBoundedContinuousFunction]
      exact_mod_cast f.nnHolderNorm_le
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  exact add_le_add hsup hsemi

/-- Algebraic difference identity for `invOfPos`. -/
theorem invOfPos_sub_invOfPos (f g : HolderSpace α X ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hf : ∀ x, c₁ ≤ f x) (hc₂ : 0 < c₂) (hg : ∀ x, c₂ ≤ g x) :
    invOfPos f hc₁ hf - invOfPos g hc₂ hg =
      invOfPos f hc₁ hf * (g - f) * invOfPos g hc₂ hg := by
  ext x
  simp only [sub_apply, mul_apply, invOfPos_apply]
  have hfx : f x ≠ 0 := (hc₁.trans_le (hf x)).ne'
  have hgx : g x ≠ 0 := (hc₂.trans_le (hg x)).ne'
  field_simp [hfx, hgx]

/-- Lipschitz norm bound for `invOfPos`. -/
theorem norm_invOfPos_sub_invOfPos_le (f g : HolderSpace α X ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hf : ∀ x, c₁ ≤ f x) (hc₂ : 0 < c₂) (hg : ∀ x, c₂ ≤ g x) :
    ‖invOfPos f hc₁ hf - invOfPos g hc₂ hg‖ ≤
      ‖invOfPos f hc₁ hf‖ * ‖invOfPos g hc₂ hg‖ * ‖f - g‖ := by
  rw [invOfPos_sub_invOfPos]
  calc ‖invOfPos f hc₁ hf * (g - f) * invOfPos g hc₂ hg‖
      ≤ ‖invOfPos f hc₁ hf * (g - f)‖ * ‖invOfPos g hc₂ hg‖ := norm_mul_le _ _
    _ ≤ (‖invOfPos f hc₁ hf‖ * ‖g - f‖) * ‖invOfPos g hc₂ hg‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖invOfPos f hc₁ hf‖ * ‖invOfPos g hc₂ hg‖ * ‖f - g‖ := by
        rw [norm_sub_rev]; ring

section MatrixInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix inverse in `Matrix ι ι (HolderSpace α X ℝ)` via Cramer's rule, assuming a uniform
positive lower bound `c ≤ G.det x`. -/
def matrixInv (G : Matrix ι ι (HolderSpace α X ℝ)) {c : ℝ} (hc : 0 < c)
    (hdet : ∀ x, c ≤ G.det x) : Matrix ι ι (HolderSpace α X ℝ) :=
  invOfPos G.det hc hdet • G.adjugate

@[simp]
theorem matrixInv_mul (G : Matrix ι ι (HolderSpace α X ℝ)) {c : ℝ} (hc : 0 < c)
    (hdet : ∀ x, c ≤ G.det x) : matrixInv G hc hdet * G = 1 := by
  rw [matrixInv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, invOfPos_mul, one_smul]

@[simp]
theorem mul_matrixInv (G : Matrix ι ι (HolderSpace α X ℝ)) {c : ℝ} (hc : 0 < c)
    (hdet : ∀ x, c ≤ G.det x) : G * matrixInv G hc hdet = 1 := by
  rw [matrixInv, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, invOfPos_mul, one_smul]

/-- Pointwise evaluation of `matrixInv` agrees with the real matrix inverse. -/
theorem matrixInv_apply (G : Matrix ι ι (HolderSpace α X ℝ)) {c : ℝ} (hc : 0 < c)
    (hdet : ∀ x, c ≤ G.det x) (i j : ι) (x : X) :
    matrixInv G hc hdet i j x = (G.map fun f ↦ f x)⁻¹ i j := by
  have hmul : (G.map fun f ↦ f x) * ((matrixInv G hc hdet).map fun f ↦ f x) = 1 := by
    ext a b
    have h1 := congrArg (fun M : Matrix ι ι (HolderSpace α X ℝ) ↦ M a b x)
      (mul_matrixInv G hc hdet)
    by_cases hab : a = b
    · subst hab
      simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply_eq,
        ← evalA_apply x, map_sum, map_mul, map_one] using h1
    · simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply_ne hab,
        ← evalA_apply x, map_sum, map_mul, map_zero] using h1
  have hinv := Matrix.inv_eq_right_inv hmul
  simpa only [Matrix.map_apply] using congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hinv.symm

omit [Fintype ι] [DecidableEq ι] in
private theorem norm_finset_prod_le {s : Finset ι} (a : ι → HolderSpace α X ℝ)
    {M : ℝ} (hM : 0 ≤ M) (ha : ∀ i ∈ s, ‖a i‖ ≤ M) :
    ‖∏ i ∈ s, a i‖ ≤ M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, norm_def]
    have hsup : ‖(1 : HolderSpace α X ℝ).toBoundedContinuousFunction‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_le zero_le_one).2 fun x ↦ by
        rw [toBoundedContinuousFunction_apply, one_apply, norm_one]
    have hsemi :
        (nnHolderNorm α ((1 : HolderSpace α X ℝ).toBoundedContinuousFunction : X → ℝ) : ℝ) ≤ 0 := by
      have h0 : HolderWith 0 α ((1 : HolderSpace α X ℝ).toBoundedContinuousFunction : X → ℝ) :=
        fun x y ↦ by simp
      exact_mod_cast h0.nnholderNorm_le
    linarith
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
    have h1 := norm_mul_le (a j) (∏ i ∈ s, a i)
    have h2 := ha j (Finset.mem_insert_self j s)
    have h3 := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    exact h1.trans (mul_le_mul h2 h3 (norm_nonneg _) hM)

/-- Entrywise norm bound for `Matrix.det` over `HolderSpace α X ℝ`. -/
theorem norm_det_le (G : Matrix ι ι (HolderSpace α X ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hG : ∀ i j, ‖G i j‖ ≤ M) :
    ‖G.det‖ ≤ (Fintype.card ι).factorial * M ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  have hterm (σ : Equiv.Perm ι) : ‖(Equiv.Perm.sign σ : ℤ) • ∏ i, G (σ i) i‖ ≤
      M ^ Fintype.card ι := by
    have hsign :
        ‖(Equiv.Perm.sign σ : ℤ) • ∏ i, G (σ i) i‖ = ‖∏ i, G (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign]
    simpa only [Finset.card_univ] using
      norm_finset_prod_le (s := Finset.univ) (fun i ↦ G (σ i) i) hM (fun i _ ↦ hG (σ i) i)
  calc ‖∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) • ∏ i, G (σ i) i‖
      ≤ ∑ σ : Equiv.Perm ι,
          ‖(Equiv.Perm.sign σ : ℤ) • ∏ i, G (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, M ^ Fintype.card ι := Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = (Fintype.card ι).factorial * M ^ Fintype.card ι := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- Entrywise norm bound for `Matrix.adjugate` over `HolderSpace α X ℝ`. -/
theorem norm_adjugate_le [Nonempty X] (G : Matrix ι ι (HolderSpace α X ℝ))
    {M : ℝ} (hM : 1 ≤ M) (hG : ∀ i j, ‖G i j‖ ≤ M) (i j : ι) :
    ‖G.adjugate i j‖ ≤ (Fintype.card ι).factorial * M ^ Fintype.card ι := by
  rw [Matrix.adjugate_apply]
  refine norm_det_le _ (zero_le_one.trans hM) fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha
    rw [Matrix.updateRow_self]
    by_cases hb : b = i
    · subst hb; simp only [Pi.single_eq_same, norm_one]; exact hM
    · simp only [Pi.single_eq_of_ne hb, norm_zero]; exact zero_le_one.trans hM
  · rw [Matrix.updateRow_ne ha]
    exact hG a b

/-- Entrywise norm bound for `matrixInv`. -/
theorem norm_matrixInv_le [Nonempty X] (G : Matrix ι ι (HolderSpace α X ℝ)) {c M : ℝ}
    (hc : 0 < c) (hdet : ∀ x, c ≤ G.det x) (hM : 1 ≤ M)
    (hG : ∀ i j, ‖G i j‖ ≤ M) (i j : ι) :
    ‖matrixInv G hc hdet i j‖ ≤
      (c⁻¹ + c⁻¹ ^ 2 * ((Fintype.card ι).factorial * M ^ Fintype.card ι)) *
        ((Fintype.card ι).factorial * M ^ Fintype.card ι) := by
  change ‖invOfPos G.det hc hdet * G.adjugate i j‖ ≤ _
  have h1 : ‖invOfPos G.det hc hdet‖ ≤
      c⁻¹ + c⁻¹ ^ 2 * ((Fintype.card ι).factorial * M ^ Fintype.card ι) :=
    (norm_invOfPos_le G.det hc hdet).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (norm_det_le G (zero_le_one.trans hM) hG) (by positivity)) _)
  have h2 := norm_adjugate_le G hM hG i j
  exact (norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))

/-- Algebraic difference identity for `matrixInv`. -/
theorem matrixInv_sub_matrixInv (G₁ G₂ : Matrix ι ι (HolderSpace α X ℝ)) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hdet₁ : ∀ x, c₁ ≤ G₁.det x)
    (hc₂ : 0 < c₂) (hdet₂ : ∀ x, c₂ ≤ G₂.det x) :
    matrixInv G₁ hc₁ hdet₁ - matrixInv G₂ hc₂ hdet₂ =
      matrixInv G₂ hc₂ hdet₂ * (G₂ - G₁) * matrixInv G₁ hc₁ hdet₁ := by
  calc matrixInv G₁ hc₁ hdet₁ - matrixInv G₂ hc₂ hdet₂
      = 1 * matrixInv G₁ hc₁ hdet₁ - matrixInv G₂ hc₂ hdet₂ * 1 := by
        rw [Matrix.one_mul, Matrix.mul_one]
    _ = (matrixInv G₂ hc₂ hdet₂ * G₂) * matrixInv G₁ hc₁ hdet₁ -
          matrixInv G₂ hc₂ hdet₂ * (G₁ * matrixInv G₁ hc₁ hdet₁) := by
        rw [matrixInv_mul, mul_matrixInv]
    _ = matrixInv G₂ hc₂ hdet₂ * (G₂ - G₁) * matrixInv G₁ hc₁ hdet₁ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Entrywise Lipschitz bound for `matrixInv` in terms of entrywise norm bounds `B₁, B₂`. -/
theorem norm_matrixInv_sub_matrixInv_le (G₁ G₂ : Matrix ι ι (HolderSpace α X ℝ))
    {c₁ c₂ B₁ B₂ : ℝ}
    (hc₁ : 0 < c₁) (hdet₁ : ∀ x, c₁ ≤ G₁.det x)
    (hc₂ : 0 < c₂) (hdet₂ : ∀ x, c₂ ≤ G₂.det x)
    (hB₂ : 0 ≤ B₂)
    (h₁ : ∀ i j, ‖matrixInv G₁ hc₁ hdet₁ i j‖ ≤ B₁)
    (h₂ : ∀ i j, ‖matrixInv G₂ hc₂ hdet₂ i j‖ ≤ B₂)
    {D : ℝ} (hD : ∀ p q, ‖G₁ p q - G₂ p q‖ ≤ D) (i j : ι) :
    ‖matrixInv G₁ hc₁ hdet₁ i j - matrixInv G₂ hc₂ hdet₂ i j‖ ≤
      (Fintype.card ι : ℝ) ^ 2 * B₁ * B₂ * D := by
  have heq := congrArg (fun M : Matrix ι ι (HolderSpace α X ℝ) ↦ M i j)
    (matrixInv_sub_matrixInv G₁ G₂ hc₁ hdet₁ hc₂ hdet₂)
  change ‖(matrixInv G₁ hc₁ hdet₁ - matrixInv G₂ hc₂ hdet₂) i j‖ ≤ _
  rw [heq, Matrix.mul_apply]
  have hterm (q : ι) : ‖(matrixInv G₂ hc₂ hdet₂ * (G₂ - G₁)) i q *
      matrixInv G₁ hc₁ hdet₁ q j‖ ≤ (Fintype.card ι : ℝ) * B₁ * B₂ * D := by
    have hinner : ‖(matrixInv G₂ hc₂ hdet₂ * (G₂ - G₁)) i q‖ ≤
        (Fintype.card ι : ℝ) * B₂ * D := by
      rw [Matrix.mul_apply]
      calc ‖∑ p, matrixInv G₂ hc₂ hdet₂ i p * (G₂ p q - G₁ p q)‖
          ≤ ∑ p, ‖matrixInv G₂ hc₂ hdet₂ i p *
              (G₂ p q - G₁ p q)‖ := norm_sum_le _ _
        _ ≤ ∑ _p : ι, B₂ * D := Finset.sum_le_sum fun p _ ↦ by
            have hd' : ‖G₂ p q - G₁ p q‖ ≤ D := by rw [norm_sub_rev]; exact hD p q
            exact (norm_mul_le _ _).trans
              (mul_le_mul (h₂ i p) hd' (norm_nonneg _) hB₂)
        _ = (Fintype.card ι : ℝ) * B₂ * D := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    exact (norm_mul_le _ _).trans ((mul_le_mul hinner (h₁ q j) (norm_nonneg _)
      (by
        have hD0 : 0 ≤ D := (norm_nonneg (G₁ q q - G₂ q q)).trans (hD q q)
        positivity)).trans_eq (by ring))
  calc ‖∑ q, (matrixInv G₂ hc₂ hdet₂ * (G₂ - G₁)) i q *
          matrixInv G₁ hc₁ hdet₁ q j‖
      ≤ ∑ q, ‖(matrixInv G₂ hc₂ hdet₂ * (G₂ - G₁)) i q *
          matrixInv G₁ hc₁ hdet₁ q j‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _q : ι, (Fintype.card ι : ℝ) * B₁ * B₂ * D :=
        Finset.sum_le_sum fun q _ ↦ hterm q
    _ = (Fintype.card ι : ℝ) ^ 2 * B₁ * B₂ * D := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end MatrixInverse

end Reciprocal

/-! ### 3. Lower-Exponent Embedding, Spatial Translation, and Difference Quotients -/

section LowerExponent

variable {α β : ℝ≥0} {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem memHolder_of_le (hβα : β ≤ α) (hα : α ≠ 0) (f : HolderSpace α X Y) :
    MemHolder β (f.toBoundedContinuousFunction : X → Y) := by
  have h0 : HolderWith (2 * ‖f.toBoundedContinuousFunction‖₊) 0 (f : X → Y) :=
    holderWith_zero_of_nnnorm_le fun x ↦ by
      rw [← toBoundedContinuousFunction_apply]
      exact f.toBoundedContinuousFunction.nnNorm_coe_le_nnNorm x
  have hθ : β / α + (1 - β / α) = 1 :=
    add_tsub_cancel_of_le (div_le_one_of_le₀ hβα α.coe_nonneg)
  have hexp : α * (β / α) + 0 * (1 - β / α) = β := by
    rw [zero_mul, add_zero, mul_div_cancel₀ _ hα]
  have h := f.holderWith.interpolate h0 hθ
  rw [hexp] at h
  rw [coe_toBoundedContinuousFunction]
  exact h.memHolder

/-- Embedding `HolderSpace α X Y →L[ℝ] HolderSpace β X Y` for `β ≤ α`, `α ≠ 0`, on an
arbitrary (not necessarily bounded) metric space `X`, with operator norm at most `3`. -/
def embedL (hβα : β ≤ α) (hα : α ≠ 0) : HolderSpace α X Y →L[ℝ] HolderSpace β X Y :=
  LinearMap.mkContinuous
    { toFun f :=
        ofBoundedContinuousFunction f.toBoundedContinuousFunction (memHolder_of_le hβα hα f)
      map_add' f g := ext fun x ↦ by simp [ofBoundedContinuousFunction_apply]
      map_smul' c f := ext fun x ↦ by simp [ofBoundedContinuousFunction_apply] }
    3 fun f ↦ by
      have hint : (nnHolderNorm β (f : X → Y) : ℝ) ≤
          (nnHolderNorm α (f : X → Y) : ℝ) ^ ((β / α : ℝ≥0) : ℝ) *
            (2 * ‖f.toBoundedContinuousFunction‖) ^ ((1 - β / α : ℝ≥0) : ℝ) := by
        have h := NNReal.coe_le_coe.2 (nnHolderNorm_le_interpolate hβα hα f)
        simpa only [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat, coe_nnNorm] using h
      set M := 2 * ‖f‖
      have hM : 0 ≤ M := by positivity
      have hθ0 : 0 ≤ ((β / α : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      have hθ1 : 0 ≤ ((1 - β / α : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      have hθsum : ((β / α : ℝ≥0) : ℝ) + ((1 - β / α : ℝ≥0) : ℝ) = 1 := by
        exact_mod_cast add_tsub_cancel_of_le (div_le_one_of_le₀ hβα α.coe_nonneg)
      have hA : (nnHolderNorm α (f : X → Y) : ℝ) ≤ M := by
        have h1 : (nnHolderNorm α (f : X → Y) : ℝ) ≤ ‖f‖ := by
          rw [← coe_toBoundedContinuousFunction]
          exact_mod_cast f.nnHolderNorm_le
        linarith [norm_nonneg f]
      have hB : 2 * ‖f.toBoundedContinuousFunction‖ ≤ M :=
        mul_le_mul_of_nonneg_left f.norm_toBoundedContinuousFunction_le (by norm_num)
      have hprod : (nnHolderNorm α (f : X → Y) : ℝ) ^ ((β / α : ℝ≥0) : ℝ) *
          (2 * ‖f.toBoundedContinuousFunction‖) ^ ((1 - β / α : ℝ≥0) : ℝ) ≤ M := by
        calc _ ≤ M ^ ((β / α : ℝ≥0) : ℝ) * M ^ ((1 - β / α : ℝ≥0) : ℝ) :=
              mul_le_mul (Real.rpow_le_rpow (NNReal.coe_nonneg _) hA hθ0)
                (Real.rpow_le_rpow (by positivity) hB hθ1) (by positivity) (by positivity)
          _ = M := by
              by_cases hM0 : M = 0
              · rw [hM0]
                have hne :
                    ((β / α : ℝ≥0) : ℝ) ≠ 0 ∨ ((1 - β / α : ℝ≥0) : ℝ) ≠ 0 := by
                  by_contra h
                  push Not at h
                  linarith
                rcases hne with h1 | h2
                · rw [Real.zero_rpow h1, zero_mul]
                · rw [Real.zero_rpow h2, mul_zero]
              · rw [← Real.rpow_add (lt_of_le_of_ne hM (Ne.symm hM0)), hθsum, Real.rpow_one]
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_def,
        toBoundedContinuousFunction_ofBoundedContinuousFunction, coe_toBoundedContinuousFunction]
      linarith [f.norm_toBoundedContinuousFunction_le]

@[simp]
theorem embedL_apply (hβα : β ≤ α) (hα : α ≠ 0) (f : HolderSpace α X Y) (x : X) :
    embedL hβα hα f x = f x := by
  simp [embedL, ofBoundedContinuousFunction_apply]

@[simp]
theorem toBoundedContinuousFunction_embedL (hβα : β ≤ α) (hα : α ≠ 0)
    (f : HolderSpace α X Y) :
    (embedL hβα hα f).toBoundedContinuousFunction = f.toBoundedContinuousFunction := by
  simp [embedL, toBoundedContinuousFunction_ofBoundedContinuousFunction]

theorem norm_embedL_le (hβα : β ≤ α) (hα : α ≠ 0) :
    ‖embedL (X := X) (Y := Y) hβα hα‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- Quantitative interpolation bound for `‖embedL hβα hα f‖` via `‖f‖_∞` and `‖f‖_{C^α}`. -/
theorem norm_embedL_apply_le (hβα : β ≤ α) (hα : α ≠ 0) (f : HolderSpace α X Y) :
    ‖embedL hβα hα f‖ ≤ ‖f.toBoundedContinuousFunction‖ +
      ‖f‖ ^ ((β / α : ℝ≥0) : ℝ) *
        (2 * ‖f.toBoundedContinuousFunction‖) ^ ((1 - β / α : ℝ≥0) : ℝ) := by
  rw [norm_def, toBoundedContinuousFunction_embedL, coe_toBoundedContinuousFunction]
  have hint : (nnHolderNorm β (f : X → Y) : ℝ) ≤
      (nnHolderNorm α (f : X → Y) : ℝ) ^ ((β / α : ℝ≥0) : ℝ) *
        (2 * ‖f.toBoundedContinuousFunction‖) ^ ((1 - β / α : ℝ≥0) : ℝ) := by
    have h := NNReal.coe_le_coe.2 (nnHolderNorm_le_interpolate hβα hα f)
    simpa only [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat, coe_nnNorm] using h
  have hnn : (nnHolderNorm α (f : X → Y) : ℝ) ≤ ‖f‖ := by
    rw [← coe_toBoundedContinuousFunction]
    exact_mod_cast f.nnHolderNorm_le
  exact add_le_add le_rfl (hint.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (NNReal.coe_nonneg _) hnn (NNReal.coe_nonneg _)) (by positivity)))

/-- Pointwise multiplication commutes with `embedL`. -/
@[simp]
theorem embedL_mul {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    (hβα : β ≤ α) (hα : α ≠ 0) (f g : HolderSpace α X A) :
    embedL hβα hα (f * g) = embedL hβα hα f * embedL hβα hα g := by
  ext x; simp

end LowerExponent

section SpatialTranslation

variable {α β : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}

/-- Spatial translation `(x, t) ↦ (x + v, t)` on `HolderSpace α (slab a b) F`, of norm `≤ 1`. -/
def translateSpatialL (v : E) :
    HolderSpace α (slab (E := E) a b) F →L[ℝ] HolderSpace α (slab (E := E) a b) F :=
  compLipschitzL (slabSpaceMap (· + v)) (by
    simpa only [max_self] using
      lipschitzWith_slabSpaceMap (a := a) (b := b) (f := (· + v))
        (isometry_add_right v).lipschitzWith)

omit [NormedSpace ℝ E] in
@[simp]
theorem translateSpatialL_apply (v : E) (f : HolderSpace α (slab (E := E) a b) F)
    (p : slab (E := E) a b) :
    translateSpatialL v f p = f (slabSpaceMap (· + v) p) := by
  simp [translateSpatialL, compLipschitzL_apply]

omit [NormedSpace ℝ E] in
theorem norm_translateSpatialL_le_one (v : E) :
    ‖translateSpatialL (α := α) (E := E) (F := F) (a := a) (b := b) v‖ ≤ 1 :=
  norm_compLipschitzL_le_one _

omit [NormedSpace ℝ E] in
@[simp]
theorem translateSpatialL_mul {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    (v : E) (f g : HolderSpace α (slab (E := E) a b) A) :
    translateSpatialL v (f * g) = translateSpatialL v f * translateSpatialL v g := by
  ext p; simp

omit [NormedSpace ℝ E] in
/-- Sup-norm continuity of spatial translation for `HolderSpace α (slab a b) F`. -/
theorem norm_toBoundedContinuousFunction_translateSpatialL_sub_le
    (f : HolderSpace α (slab (E := E) a b) F) (v : E) :
    ‖(translateSpatialL v f - f).toBoundedContinuousFunction‖ ≤
      ‖f‖ * ‖v‖ ^ (α : ℝ) := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  rw [toBoundedContinuousFunction_apply, sub_apply, translateSpatialL_apply, slabSpaceMap_slabMk,
    ← dist_eq_norm]
  have hd : dist (f (slabMk (x + v) t)) (f (slabMk x t)) ≤
      (nnHolderNorm α (f : slab (E := E) a b → F) : ℝ) *
        dist (slabMk (x + v) t) (slabMk x t) ^ (α : ℝ) :=
    f.holderWith.dist_le (slabMk (x + v) t) (slabMk x t)
  have hdist : dist (slabMk (x + v) t) (slabMk x t) = ‖v‖ := by
    rw [← ENNReal.ofReal_eq_ofReal_iff dist_nonneg (norm_nonneg v), ← edist_dist, edist_slabMk,
      edist_self, ENNReal.zero_rpow_of_pos (by norm_num), add_zero, edist_dist, dist_eq_norm,
      add_sub_cancel_left]
  rw [hdist] at hd
  have hnn : (nnHolderNorm α (f : slab (E := E) a b → F) : ℝ) ≤ ‖f‖ := by
    rw [← coe_toBoundedContinuousFunction]
    exact_mod_cast f.nnHolderNorm_le
  exact hd.trans (mul_le_mul_of_nonneg_right hnn (by positivity))

private lemma holder_exp_pos_aux {β α : ℝ≥0} (hβα : β < α) :
    α ≠ 0 ∧ (0 : ℝ) < α ∧ (0 : ℝ) < ((1 - β / α : ℝ≥0) : ℝ) := by
  have hα0 : α ≠ 0 := ne_of_gt (lt_of_le_of_lt β.coe_nonneg hβα)
  have hαpos : (0 : ℝ) < α := by exact_mod_cast pos_iff_ne_zero.2 hα0
  have hlt : β / α < 1 := (div_lt_one hαpos).2 (by exact_mod_cast hβα)
  exact ⟨hα0, hαpos, by exact_mod_cast tsub_pos_of_lt hlt⟩

omit [NormedSpace ℝ E] in
/-- Spatial translation is continuous at `0` in any strictly lower Hölder norm `β < α`. -/
theorem tendsto_embedL_translateSpatialL (hβα : β < α)
    (f : HolderSpace α (slab (E := E) a b) F) :
    Tendsto (fun v : E ↦ embedL hβα.le (ne_of_gt (lt_of_le_of_lt β.coe_nonneg hβα))
      (translateSpatialL v f)) (𝓝 0)
      (𝓝 (embedL hβα.le (ne_of_gt (lt_of_le_of_lt β.coe_nonneg hβα)) f)) := by
  obtain ⟨hα0, hαpos, h1m⟩ := holder_exp_pos_aux hβα
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero
    (g := fun v : E ↦ ‖f‖ * ‖v‖ ^ (α : ℝ) +
      (2 * ‖f‖) ^ ((β / α : ℝ≥0) : ℝ) *
        (2 * (‖f‖ * ‖v‖ ^ (α : ℝ))) ^ ((1 - β / α : ℝ≥0) : ℝ))
    (fun v ↦ norm_nonneg _) (fun v ↦ ?_) ?_
  · rw [← map_sub]
    have h1 := norm_embedL_apply_le hβα.le hα0 (translateSpatialL v f - f)
    have hsup := norm_toBoundedContinuousFunction_translateSpatialL_sub_le f v
    have hnorm : ‖translateSpatialL v f - f‖ ≤ 2 * ‖f‖ := by
      have ht := (translateSpatialL v).le_of_opNorm_le (norm_translateSpatialL_le_one v) f
      linarith [norm_sub_le (translateSpatialL v f) f]
    exact h1.trans (add_le_add hsup (mul_le_mul
      (Real.rpow_le_rpow (norm_nonneg _) hnorm (NNReal.coe_nonneg _))
      (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hsup (by norm_num)) (NNReal.coe_nonneg _))
      (by positivity) (by positivity)))
  · have hv : Tendsto (fun v : E ↦ ‖v‖ ^ (α : ℝ)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hαpos.ne'] using
        (continuous_norm.rpow_const fun _ ↦ Or.inr hαpos.le).tendsto (0 : E)
    have hterm1 : Tendsto (fun v : E ↦ ‖f‖ * ‖v‖ ^ (α : ℝ)) (𝓝 0) (𝓝 0) := by
      simpa using hv.const_mul ‖f‖
    have hterm2 : Tendsto (fun v : E ↦
        (2 * (‖f‖ * ‖v‖ ^ (α : ℝ))) ^ ((1 - β / α : ℝ≥0) : ℝ))
        (𝓝 0) (𝓝 0) := by
      have hc := ((continuous_id.rpow_const fun _ ↦ Or.inr h1m.le).tendsto (0 : ℝ)).comp
        (by simpa using hterm1.const_mul 2)
      simpa only [Function.comp_def, id_eq, Real.zero_rpow h1m.ne'] using hc
    simpa using hterm1.add (hterm2.const_mul ((2 * ‖f‖) ^ ((β / α : ℝ≥0) : ℝ)))

/-- Spatial difference quotient `h⁻¹ (f(x + h v, t) - f(x, t))` on `HolderSpace α`. -/
def diffQuotHolder (h : ℝ) (v : E) (f : HolderSpace α (slab (E := E) a b) F) :
    HolderSpace α (slab (E := E) a b) F :=
  h⁻¹ • (translateSpatialL (h • v) f - f)

@[simp]
theorem diffQuotHolder_apply (h : ℝ) (v : E) (f : HolderSpace α (slab (E := E) a b) F)
    (p : slab (E := E) a b) :
    diffQuotHolder h v f p = h⁻¹ • (f (slabSpaceMap (· + h • v) p) - f p) := by
  simp [diffQuotHolder, smul_apply, sub_apply, translateSpatialL_apply]

/-- Product rule for spatial difference quotients in `HolderSpace α (slab a b) ℝ`. -/
theorem diffQuotHolder_mul (h : ℝ) (v : E) (f g : HolderSpace α (slab (E := E) a b) ℝ) :
    diffQuotHolder h v (f * g) =
      diffQuotHolder h v f * translateSpatialL (h • v) g + f * diffQuotHolder h v g := by
  ext p
  simp only [diffQuotHolder_apply, add_apply, mul_apply, translateSpatialL_apply, smul_eq_mul]
  ring

private theorem holderWith_sub_aux {X' Y' : Type*} [PseudoMetricSpace X']
    [NormedAddCommGroup Y'] {K₁ K₂ γ : ℝ≥0} {g₁ g₂ : X' → Y'}
    (h₁ : HolderWith K₁ γ g₁) (h₂ : HolderWith K₂ γ g₂) :
    HolderWith (K₁ + K₂) γ (fun x ↦ g₁ x - g₂ x) := by
  intro x y
  calc edist (g₁ x - g₂ x) (g₁ y - g₂ y)
      ≤ edist (g₁ x) (g₁ y) + edist (g₂ x) (g₂ y) := by
        rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
        have heq : (g₁ x - g₂ x) - (g₁ y - g₂ y) =
            (g₁ x - g₁ y) - (g₂ x - g₂ y) := by abel
        rw [heq]
        exact norm_sub_le _ _
    _ ≤ (K₁ : ℝ≥0∞) * edist x y ^ (γ : ℝ) +
          (K₂ : ℝ≥0∞) * edist x y ^ (γ : ℝ) :=
        add_le_add (h₁ x y) (h₂ x y)
    _ = ((K₁ + K₂ : ℝ≥0) : ℝ≥0∞) * edist x y ^ (γ : ℝ) := by
        rw [ENNReal.coe_add, add_mul]

/-- Convergence of spatial difference quotients in a strictly lower Hölder norm `β < α`,
given a directional derivative `df ∈ HolderSpace α (slab a b) F`. -/
theorem tendsto_embedL_diffQuotHolder [CompleteSpace F] (hβα : β < α) (v : E)
    (f df : HolderSpace α (slab (E := E) a b) F)
    (hdf : ∀ (t : Icc a b) (x : E),
      HasDerivAt (fun s : ℝ ↦ f (slabMk (x + s • v) t)) (df (slabMk x t)) 0) :
    Tendsto (fun h : ℝ ↦ embedL hβα.le (ne_of_gt (lt_of_le_of_lt β.coe_nonneg hβα))
      (diffQuotHolder h v f)) (𝓝[≠] 0)
      (𝓝 (embedL hβα.le (ne_of_gt (lt_of_le_of_lt β.coe_nonneg hβα)) df)) := by
  obtain ⟨hα0, hαpos, h1m⟩ := holder_exp_pos_aux hβα
  have hftc (h : ℝ) (hh : h ≠ 0) (p : slab (E := E) a b) :
      diffQuotHolder h v f p - df p =
        ∫ s in (0 : ℝ)..1, (df (slabSpaceMap (· + (s * h) • v) p) - df p) := by
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    have hd_all : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ f (slabMk (x + (r * h) • v) t))
          (h • df (slabMk (x + (s * h) • v) t)) s := fun s _ ↦ by
      have h0 := hdf t (x + (s * h) • v)
      have hlin : HasDerivAt (fun r : ℝ ↦ (r - s) * h) h s := by
        simpa using ((hasDerivAt_id s).sub_const s).mul_const h
      rw [show (0 : ℝ) = (s - s) * h by ring] at h0
      have hcomp := h0.scomp s hlin
      have heq : (fun r : ℝ ↦ f (slabMk ((x + (s * h) • v) + ((r - s) * h) • v) t)) =
          (fun r : ℝ ↦ f (slabMk (x + (r * h) • v) t)) := by
        funext r
        congr 2
        rw [add_assoc, ← add_smul]
        congr 2
        ring
      have hcomp' :
          HasDerivAt (fun r : ℝ ↦ f (slabMk ((x + (s * h) • v) + ((r - s) * h) • v) t))
          (h • df (slabMk (x + (s * h) • v) t)) s := by
        simpa only [Function.comp_def, sub_self, zero_mul] using hcomp
      rwa [heq] at hcomp'
    have hcont : Continuous (fun s : ℝ ↦ h • df (slabMk (x + (s * h) • v) t)) := by
      have : Continuous (fun s : ℝ ↦ slabMk (x + (s * h) • v) t) := by fun_prop
      exact continuous_const.smul (df.continuous.comp this)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_all
      (hcont.intervalIntegrable 0 1)
    simp only [one_mul, zero_mul, zero_smul, add_zero] at hint
    have hint' : ∫ s in (0 : ℝ)..1, df (slabMk (x + (s * h) • v) t) =
        h⁻¹ • (f (slabMk (x + h • v) t) - f (slabMk x t)) := by
      rw [← hint, intervalIntegral.integral_smul, inv_smul_smul₀ hh]
    have hcont2 : Continuous (fun s : ℝ ↦ df (slabMk (x + (s * h) • v) t)) :=
      df.continuous.comp (by fun_prop)
    rw [diffQuotHolder_apply, slabSpaceMap_slabMk, ← hint']
    simp only [slabSpaceMap_slabMk]
    rw [intervalIntegral.integral_sub (hcont2.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
  have hsup (h : ℝ) (hh : h ≠ 0) :
      ‖(diffQuotHolder h v f - df).toBoundedContinuousFunction‖ ≤
        ‖df‖ * (|h| * ‖v‖) ^ (α : ℝ) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
    rw [toBoundedContinuousFunction_apply, sub_apply, hftc h hh p]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ‖df‖ * (|h| * ‖v‖) ^ (α : ℝ))
      fun s hs ↦ ?_).trans (by norm_num)
    rw [Set.uIoc_of_le zero_le_one] at hs
    have h1 := norm_toBoundedContinuousFunction_translateSpatialL_sub_le df ((s * h) • v)
    have h2 : ‖df (slabSpaceMap (· + (s * h) • v) p) - df p‖ ≤
        ‖df‖ * ‖(s * h) • v‖ ^ (α : ℝ) := by
      have hp :=
        (translateSpatialL ((s * h) • v) df - df).toBoundedContinuousFunction.norm_coe_le_norm p
      rw [toBoundedContinuousFunction_apply, sub_apply, translateSpatialL_apply] at hp
      exact hp.trans h1
    have h3 : ‖(s * h) • v‖ ≤ |h| * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1.le]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg h) hs.2) (norm_nonneg v)
    exact h2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) h3 α.coe_nonneg) (norm_nonneg df))
  have hCα (h : ℝ) (hh : h ≠ 0) :
      ‖diffQuotHolder h v f - df‖ ≤
        ‖df‖ * (|h| * ‖v‖) ^ (α : ℝ) + 2 * ‖df‖ := by
    rw [norm_def]
    refine add_le_add (hsup h hh) ?_
    have hq_int (p : slab (E := E) a b) :
        IntervalIntegrable (fun s : ℝ ↦ df (slabSpaceMap (· + (s * h) • v) p) - df p)
          volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      have : Continuous (fun s : ℝ ↦ slabSpaceMap (· + (s * h) • v) p) := by
        obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
        simp only [slabSpaceMap_slabMk]
        fun_prop
      exact (df.continuous.comp this).sub continuous_const
    have hq_hold (s : ℝ) (_ : s ∈ uIoc (0 : ℝ) 1) :
        HolderWith (2 * nnHolderNorm α (df : slab (E := E) a b → F)) α
          (fun p ↦ df (slabSpaceMap (· + (s * h) • v) p) - df p) := by
      have hlip : LipschitzWith 1 (slabSpaceMap (a := a) (b := b) (· + (s * h) • v)) := by
        simpa only [max_self] using lipschitzWith_slabSpaceMap (a := a) (b := b)
          (f := (· + (s * h) • v)) (isometry_add_right ((s * h) • v)).lipschitzWith
      have htr : HolderWith (nnHolderNorm α (df : slab (E := E) a b → F)) α
          (fun p ↦ df (slabSpaceMap (· + (s * h) • v) p)) := by
        have hcomp := df.holderWith.comp (holderWith_one.2 hlip)
        simp only [mul_one, NNReal.one_rpow] at hcomp
        exact hcomp
      have hbase : HolderWith (nnHolderNorm α (df : slab (E := E) a b → F)) α
          (fun p ↦ df p) := df.holderWith
      simpa only [two_mul] using holderWith_sub_aux htr hbase
    have hhi := holderWith_intervalIntegral
      (fun s p ↦ df (slabSpaceMap (· + (s * h) • v) p) - df p)
      (2 * nnHolderNorm α (df : slab (E := E) a b → F)) α
      hq_int hq_hold
    have heq_fun : ((diffQuotHolder h v f - df).toBoundedContinuousFunction :
        slab (E := E) a b → F) =
        fun p ↦ ∫ s in (0 : ℝ)..1, (df (slabSpaceMap (· + (s * h) • v) p) - df p) :=
      funext fun p ↦ by rw [toBoundedContinuousFunction_apply, sub_apply, hftc h hh p]
    rw [heq_fun]
    have hnn := hhi.nnholderNorm_le
    simp only [sub_zero, nnNorm_one, one_mul] at hnn
    have hnn' : (nnHolderNorm α (fun p ↦ ∫ s in (0 : ℝ)..1,
        (df (slabSpaceMap (· + (s * h) • v) p) - df p)) : ℝ) ≤
        2 * (nnHolderNorm α (df : slab (E := E) a b → F) : ℝ) := by
      exact_mod_cast hnn
    have hdf_nn : (nnHolderNorm α (df : slab (E := E) a b → F) : ℝ) ≤ ‖df‖ := by
      rw [← coe_toBoundedContinuousFunction]
      exact_mod_cast df.nnHolderNorm_le
    exact hnn'.trans (mul_le_mul_of_nonneg_left hdf_nn (by norm_num))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      ‖embedL hβα.le hα0 (diffQuotHolder h v f) - embedL hβα.le hα0 df‖ ≤
        ‖df‖ * (|h| * ‖v‖) ^ (α : ℝ) +
          (‖df‖ * (|h| * ‖v‖) ^ (α : ℝ) + 2 * ‖df‖) ^ ((β / α : ℝ≥0) : ℝ) *
            (2 * (‖df‖ * (|h| * ‖v‖) ^ (α : ℝ))) ^ ((1 - β / α : ℝ≥0) : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [← map_sub]
    have h1 := norm_embedL_apply_le hβα.le hα0 (diffQuotHolder h v f - df)
    exact h1.trans (add_le_add (hsup h hh) (mul_le_mul
      (Real.rpow_le_rpow (norm_nonneg _) (hCα h hh) (NNReal.coe_nonneg _))
      (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (hsup h hh) (by norm_num)) (NNReal.coe_nonneg _))
      (by positivity) (by positivity)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev ?_
  have hr : Tendsto (fun h : ℝ ↦ ‖df‖ * (|h| * ‖v‖) ^ (α : ℝ))
      (𝓝[≠] 0) (𝓝 0) := by
    have hbase : Tendsto (fun h : ℝ ↦ |h| * ‖v‖) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun h : ℝ ↦ |h| * ‖v‖) := continuous_abs.mul continuous_const
      simpa using hc.continuousWithinAt (s := {0}ᶜ) (x := 0) |>.tendsto
    have hp : Tendsto (fun h : ℝ ↦ (|h| * ‖v‖) ^ (α : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
      have hc :=
        ((continuous_id.rpow_const fun _ ↦ Or.inr hαpos.le).tendsto (0 : ℝ)).comp hbase
      simpa only [Function.comp_def, id_eq, Real.zero_rpow hαpos.ne'] using hc
    simpa using hp.const_mul ‖df‖
  have hfac1 : Tendsto (fun h : ℝ ↦
      (‖df‖ * (|h| * ‖v‖) ^ (α : ℝ) + 2 * ‖df‖) ^ ((β / α : ℝ≥0) : ℝ))
      (𝓝[≠] 0)
      (𝓝 ((0 + 2 * ‖df‖) ^ ((β / α : ℝ≥0) : ℝ))) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr (NNReal.coe_nonneg _)).tendsto _).comp
      (hr.add_const (2 * ‖df‖))
  have hfac2 : Tendsto (fun h : ℝ ↦
      (2 * (‖df‖ * (|h| * ‖v‖) ^ (α : ℝ))) ^ ((1 - β / α : ℝ≥0) : ℝ))
      (𝓝[≠] 0) (𝓝 0) := by
    have hc := ((continuous_id.rpow_const fun _ ↦ Or.inr h1m.le).tendsto (0 : ℝ)).comp
      (by simpa using hr.const_mul 2)
    simpa only [Function.comp_def, id_eq, Real.zero_rpow h1m.ne'] using hc
  simpa using hr.add (hfac1.mul hfac2)

end SpatialTranslation

end HolderSpace

/-! ### 4. Embeddings and Translations on `CkHolderSpace` and `ParabolicC2HolderSpace` -/

namespace CkHolderSpace

section EmbedTranslate

variable {k : ℕ} {α β : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def embedFun (hβα : β ≤ α) (hα : α ≠ 0) (f : CkHolderSpace k α E F) :
    CkHolderSpace k β E F :=
  ofContDiff f f.contDiff
    (fun i hi ↦ ⟨‖f‖, fun x ↦ f.norm_iteratedFDeriv_apply_le hi x⟩)
    (by
      have h := (HolderSpace.embedL hβα hα f.iteratedFDerivHolder).memHolder
      have heq :
          ((HolderSpace.embedL hβα hα f.iteratedFDerivHolder).toBoundedContinuousFunction :
            E → E [×k]→L[ℝ] F) = _root_.iteratedFDeriv ℝ k (f : E → F) :=
        funext fun x ↦ by
          rw [HolderSpace.toBoundedContinuousFunction_apply, HolderSpace.embedL_apply,
            iteratedFDerivHolder_apply]
      rwa [heq] at h)

private theorem norm_embedFun_le (hβα : β ≤ α) (hα : α ≠ 0) (f : CkHolderSpace k α E F) :
    ‖embedFun hβα hα f‖ ≤ 4 * ‖f‖ := by
  rw [norm_eq (embedFun hβα hα f), norm_eq f]
  have hcoe : (embedFun hβα hα f : E → F) = (f : E → F) :=
    funext fun x ↦ by simp [embedFun, coe_ofContDiff]
  have hsum : ∑ i : Fin (k + 1), ‖(embedFun hβα hα f).iteratedFDeriv i‖ =
      ∑ i : Fin (k + 1), ‖f.iteratedFDeriv i‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; ext x; simp [← iteratedFDeriv_eq, hcoe]
  rw [hsum]
  have htop : (nnHolderNorm β (_root_.iteratedFDeriv ℝ k (embedFun hβα hα f)) : ℝ) ≤
      ‖HolderSpace.embedL hβα hα f.iteratedFDerivHolder‖ := by
    have heq : _root_.iteratedFDeriv ℝ k (embedFun hβα hα f) =
        ((HolderSpace.embedL hβα hα f.iteratedFDerivHolder).toBoundedContinuousFunction :
          E → E [×k]→L[ℝ] F) := by
      ext x m
      rw [hcoe, HolderSpace.toBoundedContinuousFunction_apply,
        HolderSpace.embedL_apply, iteratedFDerivHolder_apply]
    rw [heq]
    exact_mod_cast (HolderSpace.embedL hβα hα f.iteratedFDerivHolder).nnHolderNorm_le
  have htop2 : ‖HolderSpace.embedL hβα hα f.iteratedFDerivHolder‖ ≤
      3 * (‖f.iteratedFDeriv ⟨k, Nat.lt_succ_self k⟩‖ +
        (nnHolderNorm α (_root_.iteratedFDeriv ℝ k f) : ℝ)) := by
    have h1 := (HolderSpace.embedL hβα hα).le_of_opNorm_le
      (HolderSpace.norm_embedL_le hβα hα) f.iteratedFDerivHolder
    rw [HolderSpace.norm_def f.iteratedFDerivHolder,
      toBoundedContinuousFunction_iteratedFDerivHolder, coe_iteratedFDeriv] at h1
    exact h1
  have hk : ‖f.iteratedFDeriv ⟨k, Nat.lt_succ_self k⟩‖ ≤
      ∑ i : Fin (k + 1), ‖f.iteratedFDeriv i‖ :=
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)
  have hS0 : 0 ≤ ∑ i : Fin (k + 1), ‖f.iteratedFDeriv i‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hH0 : 0 ≤ (nnHolderNorm α (_root_.iteratedFDeriv ℝ k f) : ℝ) :=
    NNReal.coe_nonneg _
  linarith

/-- Continuous embedding `CkHolderSpace k α E F →L[ℝ] CkHolderSpace k β E F` (`β ≤ α`, `α ≠ 0`). -/
def embedL (hβα : β ≤ α) (hα : α ≠ 0) :
    CkHolderSpace k α E F →L[ℝ] CkHolderSpace k β E F :=
  LinearMap.mkContinuous
    { toFun := embedFun hβα hα
      map_add' f g := by ext x; simp [embedFun, coe_ofContDiff]
      map_smul' c f := by ext x; simp [embedFun, coe_ofContDiff] }
    4 (norm_embedFun_le hβα hα)

@[simp]
theorem embedL_apply (hβα : β ≤ α) (hα : α ≠ 0) (f : CkHolderSpace k α E F) (x : E) :
    embedL hβα hα f x = f x := by
  simp [embedL, embedFun, coe_ofContDiff]

private def translateFun (v : E) (f : CkHolderSpace k α E F) : CkHolderSpace k α E F :=
  ofContDiff (fun x ↦ f (x + v))
    (f.contDiff.comp (contDiff_id.add contDiff_const))
    (fun i hi ↦ ⟨‖f‖, fun x ↦ by
      rw [iteratedFDeriv_comp_add_right]
      exact f.norm_iteratedFDeriv_apply_le hi (x + v)⟩)
    (by
      have heq : _root_.iteratedFDeriv ℝ k (fun x ↦ f (x + v)) =
          (_root_.iteratedFDeriv ℝ k (f : E → F)) ∘ (· + v) :=
        funext fun x ↦ iteratedFDeriv_comp_add_right k v x
      rw [heq]
      have h := f.memHolder_iteratedFDeriv.holderWith.comp
        (holderWith_one.2 (isometry_add_right v).lipschitzWith)
      rw [mul_one, NNReal.one_rpow, mul_one] at h
      exact h.memHolder)

private theorem norm_translateFun_le (v : E) (f : CkHolderSpace k α E F) :
    ‖translateFun v f‖ ≤ ‖f‖ := by
  rw [norm_eq (translateFun v f), norm_eq f]
  have hcoe : (translateFun v f : E → F) = fun x ↦ f (x + v) :=
    funext fun x ↦ by simp [translateFun, coe_ofContDiff]
  have hsum : ∑ i : Fin (k + 1), ‖(translateFun v f).iteratedFDeriv i‖ ≤
      ∑ i : Fin (k + 1), ‖f.iteratedFDeriv i‖ := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ ?_
    rw [← iteratedFDeriv_eq, hcoe, iteratedFDeriv_comp_add_right, iteratedFDeriv_eq]
    exact (f.iteratedFDeriv i).norm_coe_le_norm (x + v)
  have htop : (nnHolderNorm α (_root_.iteratedFDeriv ℝ k (translateFun v f)) : ℝ) ≤
      (nnHolderNorm α (_root_.iteratedFDeriv ℝ k f) : ℝ) := by
    have heq : _root_.iteratedFDeriv ℝ k (translateFun v f) =
        (_root_.iteratedFDeriv ℝ k (f : E → F)) ∘ (· + v) := by
      ext x m; simp [hcoe, iteratedFDeriv_comp_add_right]
    rw [heq]
    have h := f.memHolder_iteratedFDeriv.holderWith.comp
      (holderWith_one.2 (isometry_add_right v).lipschitzWith)
    rw [mul_one, NNReal.one_rpow, mul_one] at h
    exact_mod_cast h.nnholderNorm_le
  exact add_le_add hsum htop

/-- Spatial translation `x ↦ f (x + v)` on `CkHolderSpace k α E F`. -/
def translateL (v : E) : CkHolderSpace k α E F →L[ℝ] CkHolderSpace k α E F :=
  LinearMap.mkContinuous
    { toFun := translateFun v
      map_add' f g := by ext x; simp [translateFun, coe_ofContDiff]
      map_smul' c f := by ext x; simp [translateFun, coe_ofContDiff] }
    (1 : ℝ) fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact norm_translateFun_le v f

@[simp]
theorem translateL_apply (v : E) (f : CkHolderSpace k α E F) (x : E) :
    translateL v f x = f (x + v) := by
  simp [translateL, translateFun, coe_ofContDiff]

/-- Difference quotient `h⁻¹ • (translateL (h • v) f - f)` on `CkHolderSpace k α E F`. -/
def diffQuotCk (h : ℝ) (v : E) (f : CkHolderSpace k α E F) : CkHolderSpace k α E F :=
  h⁻¹ • (translateL (h • v) f - f)

@[simp]
theorem diffQuotCk_apply (h : ℝ) (v : E) (f : CkHolderSpace k α E F) (x : E) :
    diffQuotCk h v f x = h⁻¹ • (f (x + h • v) - f x) := by
  have hadd (a b : CkHolderSpace k α E F) : (a + b) x = a x + b x :=
    congrFun (CkHolderSpace.coe_add a b) x
  have hneg : (-f) x = -f x :=
    eq_neg_of_add_eq_zero_left (by
      rw [← hadd, neg_add_cancel]
      exact congrFun CkHolderSpace.coe_zero x)
  have hsub : (translateL (h • v) f - f) x = translateL (h • v) f x - f x := by
    rw [sub_eq_add_neg, hadd, hneg, ← sub_eq_add_neg]
  rw [diffQuotCk, congrFun (CkHolderSpace.coe_smul h⁻¹ _) x, Pi.smul_apply, hsub, translateL_apply]

/-- If `f` is `C^{k+1}` with bounded derivatives up to order `k+1` and `α`-Hölder `k`-th
derivative of its directional derivative `df`, then `embedL (diffQuotCk h v f) → embedL df`
in `CkHolderSpace k β E F` for `β < α`. -/
theorem tendsto_embedL_diffQuotCk [CompleteSpace F] (hβα : β < α) (v : E)
    (f df : CkHolderSpace k α E F)
    (hderiv : ∀ (i : Fin (k + 1)) (x : E),
      HasDerivAt (fun s : ℝ ↦ _root_.iteratedFDeriv ℝ i f (x + s • v))
        (_root_.iteratedFDeriv ℝ i df x) 0) :
    Tendsto (fun h : ℝ ↦ embedL hβα.le (ne_of_gt (lt_of_le_of_lt β.coe_nonneg hβα))
      (diffQuotCk h v f)) (𝓝[≠] 0)
      (𝓝 (embedL hβα.le (ne_of_gt (lt_of_le_of_lt β.coe_nonneg hβα)) df)) := by
  obtain ⟨hα0, hαpos, h1m⟩ := HolderSpace.holder_exp_pos_aux hβα
  have hftc_i (i : Fin (k + 1)) (h : ℝ) (hh : h ≠ 0) (x : E) :
      _root_.iteratedFDeriv ℝ i (diffQuotCk h v f - df : CkHolderSpace k α E F) x =
        ∫ s in (0 : ℝ)..1,
          (_root_.iteratedFDeriv ℝ i df (x + (s * h) • v) -
            _root_.iteratedFDeriv ℝ i df x) := by
    have htr : (translateL (h • v) f).iteratedFDeriv i x =
        _root_.iteratedFDeriv ℝ i f (x + h • v) := by
      rw [← iteratedFDeriv_eq]
      have heq : (translateL (h • v) f : E → F) = fun y ↦ f (y + h • v) :=
        funext fun y ↦ translateL_apply _ _ _
      rw [heq, iteratedFDeriv_comp_add_right]
    have hfun : (diffQuotCk h v f - df : CkHolderSpace k α E F).iteratedFDeriv i x =
        h⁻¹ • (_root_.iteratedFDeriv ℝ i f (x + h • v) - _root_.iteratedFDeriv ℝ i f x) -
          _root_.iteratedFDeriv ℝ i df x := by
      have hL := map_sub (iteratedFDerivL (k := k) (α := α) (E := E) (F := F) i)
        (diffQuotCk h v f) df
      have hL2 := map_smul (iteratedFDerivL (k := k) (α := α) (E := E) (F := F) i) h⁻¹
        (translateL (h • v) f - f)
      have hL3 := map_sub (iteratedFDerivL (k := k) (α := α) (E := E) (F := F) i)
        (translateL (h • v) f) f
      have hx := congrArg (fun g : E →ᵇ (E [×i]→L[ℝ] F) ↦ g x) hL
      rw [iteratedFDerivL_apply, iteratedFDerivL_apply, iteratedFDerivL_apply] at hx
      rw [hx]
      simp only [diffQuotCk, sub_apply]
      have hx2 := congrArg (fun g : E →ᵇ (E [×i]→L[ℝ] F) ↦ g x) hL2
      have hx3 := congrArg (fun g : E →ᵇ (E [×i]→L[ℝ] F) ↦ g x) hL3
      simp only [iteratedFDerivL_apply, smul_apply, sub_apply] at hx2 hx3
      rw [hx2, hx3, htr, ← iteratedFDeriv_eq, ← iteratedFDeriv_eq]
    rw [iteratedFDeriv_eq, hfun]
    have hd_all : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ _root_.iteratedFDeriv ℝ i f (x + (r * h) • v))
          (h • _root_.iteratedFDeriv ℝ i df (x + (s * h) • v)) s := fun s _ ↦ by
      have h0 := hderiv i (x + (s * h) • v)
      have hlin : HasDerivAt (fun r : ℝ ↦ (r - s) * h) h s := by
        simpa using ((hasDerivAt_id s).sub_const s).mul_const h
      rw [show (0 : ℝ) = (s - s) * h by ring] at h0
      have hcomp := h0.scomp s hlin
      have hcomp' : HasDerivAt (fun r : ℝ ↦ _root_.iteratedFDeriv ℝ i f
            ((x + (s * h) • v) + ((r - s) * h) • v))
          (h • _root_.iteratedFDeriv ℝ i df (x + (s * h) • v)) s := by
        simpa only [Function.comp_def, sub_self, zero_mul] using hcomp
      have heq : (fun r : ℝ ↦ _root_.iteratedFDeriv ℝ i f
            ((x + (s * h) • v) + ((r - s) * h) • v)) =
          (fun r : ℝ ↦ _root_.iteratedFDeriv ℝ i f (x + (r * h) • v)) := by
        funext r; congr 1; rw [add_assoc, ← add_smul]; congr 2; ring
      rwa [heq] at hcomp'
    have hcont_df : Continuous (_root_.iteratedFDeriv ℝ i df) :=
      df.contDiff.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ i.2)
    have hcont : Continuous (fun s : ℝ ↦ _root_.iteratedFDeriv ℝ i df (x + (s * h) • v)) :=
      hcont_df.comp (by fun_prop)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_all
      ((hcont.const_smul h).intervalIntegrable 0 1)
    simp only [one_mul, zero_mul, zero_smul, add_zero] at hint
    rw [intervalIntegral.integral_smul] at hint
    have hint' : ∫ s in (0 : ℝ)..1, _root_.iteratedFDeriv ℝ i df (x + (s * h) • v) =
        h⁻¹ • (_root_.iteratedFDeriv ℝ i f (x + h • v) -
          _root_.iteratedFDeriv ℝ i f x) := by
      rw [← hint, inv_smul_smul₀ hh]
    rw [← hint',
      intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
  -- Lower orders `i < k`: `iteratedFDeriv i df` is Lipschitz; top order `i = k`: `α`-Hölder.
  have hsup_i (i : Fin (k + 1)) :
      Tendsto (fun h : ℝ ↦
          ‖(embedL hβα.le hα0 (diffQuotCk h v f - df)).iteratedFDeriv i‖)
        (𝓝[≠] 0) (𝓝 0) := by
    by_cases hik : (i : ℕ) < k
    · let L := ‖df.iteratedFDeriv ⟨(i : ℕ) + 1, Nat.succ_lt_succ hik⟩‖
      have hlip (x y : E) :
          ‖_root_.iteratedFDeriv ℝ i df y - _root_.iteratedFDeriv ℝ i df x‖ ≤
            L * ‖y - x‖ := by
        have hcd : ContDiff ℝ 1 (_root_.iteratedFDeriv ℝ i df) :=
          df.contDiff.iteratedFDeriv_right (m := 1)
            (by exact_mod_cast (show 1 + (i : ℕ) ≤ k by omega))
        refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z _ ↦ (hcd.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
          (fun z _ ↦ ?_) convex_univ (mem_univ x) (mem_univ y)
        rw [norm_fderiv_iteratedFDeriv]
        have hz := (df.iteratedFDeriv ⟨(i : ℕ) + 1, Nat.succ_lt_succ hik⟩).norm_coe_le_norm z
        rwa [← iteratedFDeriv_eq] at hz
      have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0,
          ‖(embedL hβα.le hα0 (diffQuotCk h v f - df)).iteratedFDeriv i‖ ≤
            L * (|h| * ‖v‖) := by
        filter_upwards [self_mem_nhdsWithin] with h hh
        refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_
        rw [← iteratedFDeriv_eq]
        have heq_e : (embedL hβα.le hα0 (diffQuotCk h v f - df) : E → F) =
            (diffQuotCk h v f - df : CkHolderSpace k α E F) :=
          funext fun y ↦ embedL_apply hβα.le hα0 _ y
        rw [heq_e, hftc_i i h hh x]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L * (|h| * ‖v‖))
          fun s hs ↦ ?_).trans (by norm_num)
        rw [Set.uIoc_of_le zero_le_one] at hs
        have h1 := hlip x (x + (s * h) • v)
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg hs.1.le] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg h) hs.2)
            (norm_nonneg v)) (norm_nonneg _))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev ?_
      have hc : Continuous (fun h : ℝ ↦ L * (|h| * ‖v‖)) :=
        continuous_const.mul (continuous_abs.mul continuous_const)
      simpa using hc.continuousWithinAt (s := {0}ᶜ) (x := 0) |>.tendsto
    · have hi_eq : (i : ℕ) = k := Nat.le_antisymm (Nat.le_of_lt_succ i.2) (Nat.not_lt.1 hik)
      have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0,
          ‖(embedL hβα.le hα0 (diffQuotCk h v f - df)).iteratedFDeriv i‖ ≤
            (nnHolderNorm α (_root_.iteratedFDeriv ℝ k df) : ℝ) *
              (|h| * ‖v‖) ^ (α : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with h hh
        refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_
        rw [← iteratedFDeriv_eq]
        have heq_e : (embedL hβα.le hα0 (diffQuotCk h v f - df) : E → F) =
            (diffQuotCk h v f - df : CkHolderSpace k α E F) :=
          funext fun y ↦ embedL_apply hβα.le hα0 _ y
        rw [heq_e, hftc_i i h hh x]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := (nnHolderNorm α (_root_.iteratedFDeriv ℝ k df) : ℝ) *
            (|h| * ‖v‖) ^ (α : ℝ))
          fun s hs ↦ ?_).trans (by norm_num)
        rw [Set.uIoc_of_le zero_le_one] at hs
        cases i with
        | mk iv hiv =>
          dsimp only at hi_eq
          subst hi_eq
          have hd := df.memHolder_iteratedFDeriv.holderWith.dist_le (x + (s * h) • v) x
          rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at hd
          refine hd.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) ?_ α.coe_nonneg) (NNReal.coe_nonneg _))
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1.le]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left (abs_nonneg h) hs.2) (norm_nonneg v)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev ?_
      have hbase : Tendsto (fun h : ℝ ↦ |h| * ‖v‖) (𝓝[≠] 0) (𝓝 0) := by
        have hc : Continuous (fun h : ℝ ↦ |h| * ‖v‖) := continuous_abs.mul continuous_const
        simpa using hc.continuousWithinAt (s := {0}ᶜ) (x := 0) |>.tendsto
      have hp : Tendsto (fun h : ℝ ↦ (|h| * ‖v‖) ^ (α : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
        have hc :=
          ((continuous_id.rpow_const fun _ ↦ Or.inr hαpos.le).tendsto (0 : ℝ)).comp hbase
        simpa only [Function.comp_def, id_eq, Real.zero_rpow hαpos.ne'] using hc
      simpa using hp.const_mul (nnHolderNorm α (_root_.iteratedFDeriv ℝ k df) : ℝ)
  -- Top-order `β`-Hölder seminorm via `nnHolderNorm_le_interpolate`.
  have hsemi : Tendsto (fun h : ℝ ↦
      (nnHolderNorm β (_root_.iteratedFDeriv ℝ k
        (embedL hβα.le hα0 (diffQuotCk h v f - df))) : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
    have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0,
        (nnHolderNorm β (_root_.iteratedFDeriv ℝ k
          (embedL hβα.le hα0 (diffQuotCk h v f - df))) : ℝ) ≤
        (2 * (nnHolderNorm α (_root_.iteratedFDeriv ℝ k df) : ℝ)) ^
          ((β / α : ℝ≥0) : ℝ) *
          (2 * ‖(embedL hβα.le hα0 (diffQuotCk h v f - df)).iteratedFDeriv
            ⟨k, Nat.lt_succ_self k⟩‖) ^ ((1 - β / α : ℝ≥0) : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      set g := (diffQuotCk h v f - df).iteratedFDerivHolder
      have hint : (nnHolderNorm β (g : E → E [×k]→L[ℝ] F) : ℝ) ≤
          (nnHolderNorm α (g : E → E [×k]→L[ℝ] F) : ℝ) ^ ((β / α : ℝ≥0) : ℝ) *
            (2 * ‖g.toBoundedContinuousFunction‖) ^ ((1 - β / α : ℝ≥0) : ℝ) := by
        have := NNReal.coe_le_coe.2 (HolderSpace.nnHolderNorm_le_interpolate hβα.le hα0 g)
        simpa only [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat, coe_nnNorm] using this
      have heq_e : (embedL hβα.le hα0 (diffQuotCk h v f - df) : E → F) =
          (diffQuotCk h v f - df : CkHolderSpace k α E F) :=
        funext fun y ↦ embedL_apply hβα.le hα0 _ y
      have heq_g : _root_.iteratedFDeriv ℝ k (embedL hβα.le hα0 (diffQuotCk h v f - df)) =
          (g : E → E [×k]→L[ℝ] F) := by
        rw [heq_e]
        funext x
        exact (iteratedFDerivHolder_apply (diffQuotCk h v f - df) x).symm
      rw [heq_g]
      have htop_α : (nnHolderNorm α (g : E → E [×k]→L[ℝ] F) : ℝ) ≤
          2 * (nnHolderNorm α (_root_.iteratedFDeriv ℝ k df) : ℝ) := by
        have heq_int : (g : E → E [×k]→L[ℝ] F) = fun x ↦
            ∫ s in (0 : ℝ)..1,
              (_root_.iteratedFDeriv ℝ k df (x + (s * h) • v) -
                _root_.iteratedFDeriv ℝ k df x) :=
          funext fun x ↦ by
            simpa [g, iteratedFDerivHolder_apply] using hftc_i ⟨k, Nat.lt_succ_self k⟩ h hh x
        rw [heq_int]
        have hhi := holderWith_intervalIntegral
          (fun s x ↦
            _root_.iteratedFDeriv ℝ k df (x + (s * h) • v) - _root_.iteratedFDeriv ℝ k df x)
          (2 * nnHolderNorm α (_root_.iteratedFDeriv ℝ k df)) α
          (fun x ↦ Continuous.intervalIntegrable
            (((df.contDiff.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)).sub
              continuous_const)
            0 1)
          (fun s _ ↦ by
            have h1 := df.memHolder_iteratedFDeriv.holderWith.comp
              (holderWith_one.2 (isometry_add_right ((s * h) • v)).lipschitzWith)
            rw [mul_one, NNReal.one_rpow, mul_one] at h1
            simpa only [two_mul, Function.comp_apply] using HolderSpace.holderWith_sub_aux h1
              df.memHolder_iteratedFDeriv.holderWith)
        have hnn := hhi.nnholderNorm_le
        simp only [sub_zero, nnNorm_one, one_mul] at hnn
        exact_mod_cast hnn
      have hsup_eq : ‖g.toBoundedContinuousFunction‖ =
          ‖(embedL hβα.le hα0 (diffQuotCk h v f - df)).iteratedFDeriv
            ⟨k, Nat.lt_succ_self k⟩‖ := by
        congr 1; ext x
        rw [toBoundedContinuousFunction_iteratedFDerivHolder, ← iteratedFDeriv_eq,
          ← iteratedFDeriv_eq, heq_e]
        rfl
      rw [hsup_eq] at hint
      exact hint.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (NNReal.coe_nonneg _) htop_α (NNReal.coe_nonneg _)) (by positivity))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _) hev ?_
    have hk_tend := hsup_i ⟨k, Nat.lt_succ_self k⟩
    have hpow : Tendsto (fun h : ℝ ↦
        (2 * ‖(embedL hβα.le hα0 (diffQuotCk h v f - df)).iteratedFDeriv
          ⟨k, Nat.lt_succ_self k⟩‖) ^ ((1 - β / α : ℝ≥0) : ℝ))
        (𝓝[≠] 0) (𝓝 0) := by
      have hk2 : Tendsto (fun h : ℝ ↦
          2 * ‖(embedL hβα.le hα0 (diffQuotCk h v f - df)).iteratedFDeriv
            ⟨k, Nat.lt_succ_self k⟩‖) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [mul_zero] using hk_tend.const_mul 2
      have hc := ((continuous_id.rpow_const fun _ ↦ Or.inr h1m.le).tendsto (0 : ℝ)).comp hk2
      simpa only [Function.comp_def, id_eq, Real.zero_rpow h1m.ne'] using hc
    simpa only [mul_zero] using hpow.const_mul
      ((2 * (nnHolderNorm α (_root_.iteratedFDeriv ℝ k df) : ℝ)) ^ ((β / α : ℝ≥0) : ℝ))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq (h : ℝ) :
      ‖embedL hβα.le hα0 (diffQuotCk h v f) - embedL hβα.le hα0 df‖ =
      (∑ i : Fin (k + 1), ‖(embedL hβα.le hα0 (diffQuotCk h v f - df)).iteratedFDeriv i‖) +
        (nnHolderNorm β (_root_.iteratedFDeriv ℝ k
          (embedL hβα.le hα0 (diffQuotCk h v f - df))) : ℝ) := by
    rw [← map_sub, norm_eq]
  simp_rw [hnorm_eq]
  have hsum_tend : Tendsto (fun h : ℝ ↦
      ∑ i : Fin (k + 1), ‖(embedL hβα.le hα0 (diffQuotCk h v f - df)).iteratedFDeriv i‖)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hsup_i i
  simpa using hsum_tend.add hsemi

end EmbedTranslate

end CkHolderSpace

namespace ParabolicC2HolderSpace

section EmbedTranslate

variable {α β : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}

private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance

private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

private def embedFun (hβα : β ≤ α) (hα : α ≠ 0) (u : ParabolicC2HolderSpace α E F hab) :
    ParabolicC2HolderSpace β E F hab :=
  mk (valueL u) (spatialFDerivL u)
    (HolderSpace.embedL hβα hα (spatialSecondFDerivL u))
    (HolderSpace.embedL hβα hα (timeDerivL u))
    u.hasSpatialFDerivAt
    (fun t x ↦ by simpa only [HolderSpace.embedL_apply] using u.hasSpatialSecondFDerivAt t x)
    (fun x t ↦ by simpa only [HolderSpace.embedL_apply] using u.hasTimeDerivWithinAt x t)

private theorem norm_embedFun_le (hβα : β ≤ α) (hα : α ≠ 0)
    (u : ParabolicC2HolderSpace α E F hab) :
    ‖embedFun hβα hα u‖ ≤ 3 * ‖u‖ := by
  rw [embedFun, norm_eq, norm_eq u,
    valueL_mk, spatialFDerivL_mk, spatialSecondFDerivL_mk, timeDerivL_mk]
  have h2 := (HolderSpace.embedL hβα hα).le_of_opNorm_le
    (HolderSpace.norm_embedL_le hβα hα) (spatialSecondFDerivL u)
  have ht := (HolderSpace.embedL hβα hα).le_of_opNorm_le
    (HolderSpace.norm_embedL_le hβα hα) (timeDerivL u)
  linarith [norm_nonneg (valueL u), norm_nonneg (spatialFDerivL u)]

/-- Continuous embedding `ParabolicC2HolderSpace α →L[ℝ] ParabolicC2HolderSpace β` (`β ≤ α`,
`α ≠ 0`), of operator norm at most `3`. -/
def embedL (hβα : β ≤ α) (hα : α ≠ 0) :
    ParabolicC2HolderSpace α E F hab →L[ℝ] ParabolicC2HolderSpace β E F hab :=
  LinearMap.mkContinuous
    { toFun := embedFun hβα hα
      map_add' u v := by ext p; simp [embedFun]
      map_smul' c u := by ext p; simp [embedFun] }
    3 (norm_embedFun_le hβα hα)

@[simp]
theorem embedL_apply (hβα : β ≤ α) (hα : α ≠ 0) (u : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a b) : embedL hβα hα u p = u p := by
  simp [embedL, embedFun]

@[simp]
theorem spatialFDerivL_embedL (hβα : β ≤ α) (hα : α ≠ 0)
    (u : ParabolicC2HolderSpace α E F hab) :
    spatialFDerivL (embedL hβα hα u) = spatialFDerivL u := by
  simp [embedL, embedFun]

@[simp]
theorem spatialSecondFDerivL_embedL (hβα : β ≤ α) (hα : α ≠ 0)
    (u : ParabolicC2HolderSpace α E F hab) :
    spatialSecondFDerivL (embedL hβα hα u) =
      HolderSpace.embedL hβα hα (spatialSecondFDerivL u) := by
  simp [embedL, embedFun]

@[simp]
theorem timeDerivL_embedL (hβα : β ≤ α) (hα : α ≠ 0)
    (u : ParabolicC2HolderSpace α E F hab) :
    timeDerivL (embedL hβα hα u) = HolderSpace.embedL hβα hα (timeDerivL u) := by
  simp [embedL, embedFun]

@[simp]
theorem spatialTrace_embedL (hβα : β ≤ α) (hα : α ≠ 0)
    (u : ParabolicC2HolderSpace α E F hab) (t : Icc a b) :
    (embedL hβα hα u).spatialTrace t = CkHolderSpace.embedL hβα hα (u.spatialTrace t) := by
  ext x; simp

private def translateSpatial (v : E) (u : ParabolicC2HolderSpace α E F hab) :
    ParabolicC2HolderSpace α E F hab :=
  let φ : C(slab (E := E) a b, slab (E := E) a b) :=
    ⟨slabSpaceMap (· + v),
      (lipschitzWith_slabSpaceMap (isometry_add_right v).lipschitzWith).continuous⟩
  mk ((valueL u).compContinuous φ) ((spatialFDerivL u).compContinuous φ)
    (HolderSpace.translateSpatialL v (spatialSecondFDerivL u))
    (HolderSpace.translateSpatialL v (timeDerivL u))
    (fun t x ↦ by
      simpa [φ, Function.comp_def] using
        (u.hasSpatialFDerivAt t (x + v)).comp x ((hasFDerivAt_id x).add_const v))
    (fun t x ↦ by
      simpa [φ, Function.comp_def] using
        (u.hasSpatialSecondFDerivAt t (x + v)).comp x ((hasFDerivAt_id x).add_const v))
    (fun x t ↦ by
      simpa [φ, timeExtension_def] using u.hasTimeDerivWithinAt (x + v) t)

private theorem norm_translateSpatial_le (v : E) (u : ParabolicC2HolderSpace α E F hab) :
    ‖translateSpatial v u‖ ≤ ‖u‖ := by
  let φ : C(slab (E := E) a b, slab (E := E) a b) :=
    ⟨slabSpaceMap (· + v),
      (lipschitzWith_slabSpaceMap (isometry_add_right v).lipschitzWith).continuous⟩
  have h0 : ‖valueL (translateSpatial v u)‖ ≤ ‖valueL u‖ := by
    rw [translateSpatial, valueL_mk]
    exact BoundedContinuousFunction.norm_compContinuous_le (valueL u) φ
  have h1 : ‖spatialFDerivL (translateSpatial v u)‖ ≤ ‖spatialFDerivL u‖ := by
    rw [translateSpatial, spatialFDerivL_mk]
    exact BoundedContinuousFunction.norm_compContinuous_le (spatialFDerivL u) φ
  have h2 : ‖spatialSecondFDerivL (translateSpatial v u)‖ ≤ ‖spatialSecondFDerivL u‖ := by
    rw [translateSpatial, spatialSecondFDerivL_mk]
    simpa only [one_mul] using (HolderSpace.translateSpatialL v).le_of_opNorm_le
      (HolderSpace.norm_translateSpatialL_le_one v) (spatialSecondFDerivL u)
  have ht : ‖timeDerivL (translateSpatial v u)‖ ≤ ‖timeDerivL u‖ := by
    rw [translateSpatial, timeDerivL_mk]
    simpa only [one_mul] using (HolderSpace.translateSpatialL v).le_of_opNorm_le
      (HolderSpace.norm_translateSpatialL_le_one v) (timeDerivL u)
  rw [norm_eq, norm_eq u]
  linarith

/-- Spatial translation `(x, t) ↦ u (x + v, t)` on `ParabolicC2HolderSpace α E F hab`. -/
def translateSpatialL (v : E) :
    ParabolicC2HolderSpace α E F hab →L[ℝ] ParabolicC2HolderSpace α E F hab :=
  LinearMap.mkContinuous
    { toFun := translateSpatial v
      map_add' u w := by ext p; simp [translateSpatial]
      map_smul' c u := by ext p; simp [translateSpatial] }
    (1 : ℝ) fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact norm_translateSpatial_le v u

@[simp]
theorem translateSpatialL_apply (v : E) (u : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a b) : translateSpatialL v u p = u (slabSpaceMap (· + v) p) := by
  simp [translateSpatialL, translateSpatial]

@[simp]
theorem spatialFDerivL_translateSpatialL (v : E) (u : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a b) :
    spatialFDerivL (translateSpatialL v u) p = spatialFDerivL u (slabSpaceMap (· + v) p) := by
  simp [translateSpatialL, translateSpatial]

@[simp]
theorem spatialSecondFDerivL_translateSpatialL (v : E) (u : ParabolicC2HolderSpace α E F hab) :
    spatialSecondFDerivL (translateSpatialL v u) =
      HolderSpace.translateSpatialL v (spatialSecondFDerivL u) := by
  simp [translateSpatialL, translateSpatial]

@[simp]
theorem timeDerivL_translateSpatialL (v : E) (u : ParabolicC2HolderSpace α E F hab) :
    timeDerivL (translateSpatialL v u) = HolderSpace.translateSpatialL v (timeDerivL u) := by
  simp [translateSpatialL, translateSpatial]

@[simp]
theorem spatialTrace_translateSpatialL (v : E) (u : ParabolicC2HolderSpace α E F hab)
    (t : Icc a b) :
    (translateSpatialL v u).spatialTrace t = CkHolderSpace.translateL v (u.spatialTrace t) := by
  ext x; simp

/-- Spatial difference quotient on `ParabolicC2HolderSpace α E F hab`. -/
def diffQuotParabolic (h : ℝ) (v : E) (u : ParabolicC2HolderSpace α E F hab) :
    ParabolicC2HolderSpace α E F hab :=
  h⁻¹ • (translateSpatialL (h • v) u - u)

@[simp]
theorem diffQuotParabolic_apply (h : ℝ) (v : E) (u : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a b) :
    diffQuotParabolic h v u p = h⁻¹ • (u (slabSpaceMap (· + h • v) p) - u p) := by
  simp [diffQuotParabolic]

@[simp]
theorem spatialFDerivL_diffQuotParabolic (h : ℝ) (v : E) (u : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a b) :
    spatialFDerivL (diffQuotParabolic h v u) p =
      h⁻¹ • (spatialFDerivL u (slabSpaceMap (· + h • v) p) - spatialFDerivL u p) := by
  simp [diffQuotParabolic]

@[simp]
theorem spatialSecondFDerivL_diffQuotParabolic (h : ℝ) (v : E)
    (u : ParabolicC2HolderSpace α E F hab) :
    spatialSecondFDerivL (diffQuotParabolic h v u) =
      HolderSpace.diffQuotHolder h v (spatialSecondFDerivL u) := by
  ext p
  simp [diffQuotParabolic, HolderSpace.diffQuotHolder]

@[simp]
theorem timeDerivL_diffQuotParabolic (h : ℝ) (v : E) (u : ParabolicC2HolderSpace α E F hab) :
    timeDerivL (diffQuotParabolic h v u) = HolderSpace.diffQuotHolder h v (timeDerivL u) := by
  ext p
  simp [diffQuotParabolic, HolderSpace.diffQuotHolder]

@[simp]
theorem spatialTrace_diffQuotParabolic (h : ℝ) (v : E) (u : ParabolicC2HolderSpace α E F hab)
    (t : Icc a b) :
    (diffQuotParabolic h v u).spatialTrace t =
      CkHolderSpace.diffQuotCk h v (u.spatialTrace t) := by
  ext x
  rw [spatialTrace_apply, diffQuotParabolic_apply, CkHolderSpace.diffQuotCk_apply,
    spatialTrace_apply, spatialTrace_apply, slabSpaceMap_slabMk]

end EmbedTranslate

end ParabolicC2HolderSpace

end TauCeti
