module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarBundleForm
public import TauCeti.Geometry.Manifold.ContMDiff.Log
public import TauCeti.Geometry.Manifold.ContMDiff.RPow
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hermitian Line Metrics, Enoki's Metric, and the Chern Connection

This module develops Hermitian fiber metrics and the Chern `(1, 0)`-connection on holomorphic line
bundles over complex manifolds, forming the geometric foundation for Kollár's Injectivity Theorem
and Enoki's curvature method:

* `AlgebraicGeometry.Kollar.HermitianLineMetric`: smooth positive Hermitian fiber metrics on a
  holomorphic line bundle `L`, with `trivial`, `dual`, `tensor`, `npow`, and Enoki's smooth
  metric `enokiMetric` built from `s ∈ H⁰(M, L^{⊗ m})` and basepoint-free `f_k ∈ H⁰(M, L^{⊗ r})`.
* Scalar complex form helpers: `mulℂ`, `wedgeC`, `del_wedgeC_of_isOfType`,
  `delBar_wedgeC_of_isOfType`, `smoothZeroForm`, `delType`, `wedgeOneZeroLeft`, and
  `del_ofReal_log_norm_sq_holomorphic`.
* `AlgebraicGeometry.Kollar.BundleDolbeaultForm.delBundle`: the Chern `(1, 0)`-differential
  `D'_L : A^{p, q}(W, L) →ₗ[ℂ] A^{p+1, q}(W, L)` locally given by `∂ + (∂ log h_i) ∧ ·`,
  satisfying `D'_L ∘ D'_L = 0` and the Leibniz rules for `mulSectionHom` and `mulNpowSectionHom`.
-/

@[expose] public section

noncomputable section

open TopologicalSpace Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate RealInnerProductSpace

namespace AlgebraicGeometry.Kollar

/-! ### 1. Hermitian metrics on holomorphic line bundles and Enoki's metric -/

section HermitianMetrics

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A smooth Hermitian metric on a holomorphic line bundle `L`, given on each `L.cover i` by a
positive smooth real weight `h_i` satisfying `h_j = ‖g_{ij}‖² · h_i` on overlaps. -/
structure HermitianLineMetric (L : HolomorphicLineBundle E M) where
  /-- Positive real weight `h_i` on `L.cover i`. -/
  weight : ∀ i : L.ι, L.cover i → ℝ
  /-- Smoothness of each local weight. -/
  smooth_weight : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (weight i)
  /-- Strict positivity of each local weight. -/
  weight_pos : ∀ i (x : L.cover i), 0 < weight i x
  /-- Cocycle compatibility on overlaps: `h_j = ‖g_{ij}‖² · h_i`. -/
  compat : ∀ i j (x : M) (hi : x ∈ L.cover i) (hj : x ∈ L.cover j),
    weight j ⟨x, hj⟩ = ‖L.cocycle i j x‖ ^ 2 * weight i ⟨x, hi⟩

namespace HermitianLineMetric

variable {L L₁ L₂ : HolomorphicLineBundle E M}

/-- Extensionality for Hermitian line metrics. -/
@[ext]
theorem ext {h₁ h₂ : HermitianLineMetric L}
    (h : ∀ i (x : L.cover i), h₁.weight i x = h₂.weight i x) : h₁ = h₂ := by
  cases h₁; cases h₂; congr; funext i x; exact h i x

variable (E M) in
/-- The standard constant-`1` Hermitian metric on the trivial holomorphic line bundle. -/
def trivial : HermitianLineMetric (HolomorphicLineBundle.trivial E M) where
  weight _ _ := 1
  smooth_weight _ := contMDiff_const
  weight_pos _ _ := zero_lt_one
  compat _ _ _ _ _ := by change (1 : ℝ) = ‖(1 : ℂ)‖ ^ 2 * 1; simp

/-- The trivial metric has constant weight `1`. -/
@[simp] theorem trivial_weight (i : (HolomorphicLineBundle.trivial E M).ι)
    (x : (HolomorphicLineBundle.trivial E M).cover i) : (trivial E M).weight i x = 1 := rfl

/-- The dual Hermitian metric on `L⁻¹`, with local weights `h_i⁻¹`. -/
def dual (h : HermitianLineMetric L) : HermitianLineMetric L.dual where
  weight i x := (h.weight i x)⁻¹
  smooth_weight i := (h.smooth_weight i).inv₀ fun x ↦ (h.weight_pos i x).ne'
  weight_pos i x := inv_pos.mpr (h.weight_pos i x)
  compat i j x hi hj := by
    change (h.weight j ⟨x, hj⟩)⁻¹ = ‖L.cocycle j i x‖ ^ 2 * (h.weight i ⟨x, hi⟩)⁻¹
    have hmul : ‖L.cocycle i j x‖ * ‖L.cocycle j i x‖ = 1 := by
      rw [← norm_mul, L.cocycle_mul_symm i j x hi hj, norm_one]
    have hsq : ‖L.cocycle j i x‖ ^ 2 * ‖L.cocycle i j x‖ ^ 2 = 1 := by
      calc ‖L.cocycle j i x‖ ^ 2 * ‖L.cocycle i j x‖ ^ 2
          = (‖L.cocycle i j x‖ * ‖L.cocycle j i x‖) ^ 2 := by ring
        _ = 1 := by rw [hmul, one_pow]
    rw [h.compat i j x hi hj, mul_inv, inv_eq_of_mul_eq_one_left hsq]

/-- Local weight of the dual Hermitian metric. -/
@[simp] theorem dual_weight (h : HermitianLineMetric L) (i : L.ι) (x : L.cover i) :
    h.dual.weight i x = (h.weight i x)⁻¹ := rfl

/-- Tensor product of Hermitian metrics on `L₁ ⊗ L₂`, with local weights `h₁,i · h₂,j`. -/
def tensor (h₁ : HermitianLineMetric L₁) (h₂ : HermitianLineMetric L₂) :
    HermitianLineMetric (L₁.tensor L₂) where
  weight p x := h₁.weight p.1 ⟨x.1, x.2.1⟩ * h₂.weight p.2 ⟨x.1, x.2.2⟩
  smooth_weight p :=
    ((h₁.smooth_weight p.1).comp (contMDiff_inclusion inf_le_left)).mul
      ((h₂.smooth_weight p.2).comp (contMDiff_inclusion inf_le_right))
  weight_pos p x := mul_pos (h₁.weight_pos p.1 ⟨x.1, x.2.1⟩) (h₂.weight_pos p.2 ⟨x.1, x.2.2⟩)
  compat p q x hp hq := by
    change h₁.weight q.1 ⟨x, hq.1⟩ * h₂.weight q.2 ⟨x, hq.2⟩ =
      ‖L₁.cocycle p.1 q.1 x * L₂.cocycle p.2 q.2 x‖ ^ 2 *
        (h₁.weight p.1 ⟨x, hp.1⟩ * h₂.weight p.2 ⟨x, hp.2⟩)
    rw [h₁.compat p.1 q.1 x hp.1 hq.1, h₂.compat p.2 q.2 x hp.2 hq.2, norm_mul, mul_pow]; ring

/-- Local weight of the tensor product Hermitian metric. -/
@[simp] theorem tensor_weight (h₁ : HermitianLineMetric L₁) (h₂ : HermitianLineMetric L₂)
    (p : L₁.ι × L₂.ι) (x : (L₁.tensor L₂).cover p) :
    (h₁.tensor h₂).weight p x = h₁.weight p.1 ⟨x.1, x.2.1⟩ * h₂.weight p.2 ⟨x.1, x.2.2⟩ := rfl

/-- The `m`-th tensor power of a Hermitian metric on `L^{⊗ m}`, with local weights `h_i^m`. -/
def npow (h : HermitianLineMetric L) (m : ℕ) : HermitianLineMetric (L.npow m) where
  weight i x := h.weight i x ^ m
  smooth_weight i := (h.smooth_weight i).pow m
  weight_pos i x := pow_pos (h.weight_pos i x) m
  compat i j x hi hj := by
    change h.weight j ⟨x, hj⟩ ^ m = ‖L.cocycle i j x ^ m‖ ^ 2 * h.weight i ⟨x, hi⟩ ^ m
    rw [h.compat i j x hi hj, mul_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm 2 m]

/-- Local weight of the `m`-th power Hermitian metric. -/
@[simp] theorem npow_weight (h : HermitianLineMetric L) (m : ℕ) (i : L.ι) (x : L.cover i) :
    (h.npow m).weight i x = h.weight i x ^ m := rfl

/-- Local denominator `Φ_i(x) = ‖s_i(x)‖^{2r} + ∑_k ‖f_{k,i}(x)‖^{2m}` of Enoki's metric. -/
def enokiPhi {m r N : ℕ} (s : HolomorphicSection (L.npow m))
    (f : Fin N → HolomorphicSection (L.npow r)) (i : L.ι) (x : L.cover i) : ℝ :=
  ‖s.sec i x‖ ^ (2 * r) + ∑ k : Fin N, ‖(f k).sec i x‖ ^ (2 * m)

/-- Unfolding lemma for `enokiPhi`. -/
@[simp] theorem enokiPhi_apply {m r N : ℕ} (s : HolomorphicSection (L.npow m))
    (f : Fin N → HolomorphicSection (L.npow r)) (i : L.ι) (x : L.cover i) :
    enokiPhi s f i x = ‖s.sec i x‖ ^ (2 * r) + ∑ k : Fin N, ‖(f k).sec i x‖ ^ (2 * m) := rfl

/-- Smoothness of `x ↦ ‖g x‖ ^ (2 * k)` for any holomorphic function `g : U → ℂ`. -/
theorem smooth_norm_two_mul_pow {U : Opens M} (g : U → ℂ) (hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ g)
    (k : ℕ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : U ↦ ‖g x‖ ^ (2 * k)) := by
  have hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g := by
    simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ
  have hfun : (fun x : U ↦ ‖g x‖ ^ (2 * k)) = fun x : U ↦ (‖g x‖ ^ 2) ^ k :=
    funext fun x ↦ pow_mul ‖g x‖ 2 k
  rw [hfun]
  exact (((contDiff_norm_sq ℝ (E := ℂ)).contMDiff).comp hgR).pow k

/-- Smoothness of `enokiPhi` on each trivializing open `L.cover i`. -/
theorem smooth_enokiPhi {m r N : ℕ} (s : HolomorphicSection (L.npow m))
    (f : Fin N → HolomorphicSection (L.npow r)) (i : L.ι) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (enokiPhi s f i) :=
  (smooth_norm_two_mul_pow (s.sec i) (s.holomorphic i) r).add
    (ContMDiff.sum fun k _ ↦ smooth_norm_two_mul_pow ((f k).sec i) ((f k).holomorphic i) m)

/-- Strict positivity of `enokiPhi` whenever the sections `f` are basepoint-free. -/
theorem enokiPhi_pos {m r N : ℕ} (s : HolomorphicSection (L.npow m))
    (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)
    (i : L.ι) (x : L.cover i) : 0 < enokiPhi s f i x := by
  cases x with | mk x hx =>
  obtain ⟨j, hj, k, hk⟩ := hf x
  have hfi : (f k).sec i ⟨x, hx⟩ ≠ 0 := by
    have hcomp := (f k).compat i j x hx hj
    change (f k).sec i ⟨x, hx⟩ = L.cocycle i j x ^ r * (f k).sec j ⟨x, hj⟩ at hcomp
    rw [hcomp]
    exact mul_ne_zero (pow_ne_zero r (L.cocycle_ne_zero i j x hx hj)) hk
  have hterm : 0 < ‖(f k).sec i ⟨x, hx⟩‖ ^ (2 * m) := pow_pos (norm_pos_iff.mpr hfi) (2 * m)
  have hsum : ‖(f k).sec i ⟨x, hx⟩‖ ^ (2 * m) ≤ ∑ l : Fin N, ‖(f l).sec i ⟨x, hx⟩‖ ^ (2 * m) :=
    Finset.single_le_sum (f := fun l : Fin N ↦ ‖(f l).sec i ⟨x, hx⟩‖ ^ (2 * m))
      (fun l _ ↦ pow_nonneg (norm_nonneg _) _) (Finset.mem_univ k)
  have hs : 0 ≤ ‖s.sec i ⟨x, hx⟩‖ ^ (2 * r) := pow_nonneg (norm_nonneg _) _
  exact add_pos_of_nonneg_of_pos hs (lt_of_lt_of_le hterm hsum)

/-- Overlap transformation of `enokiPhi`: `Φ_i(x) = ‖g_{ij}(x)‖^{2rm} · Φ_j(x)`. -/
theorem enokiPhi_compat {m r N : ℕ} (s : HolomorphicSection (L.npow m))
    (f : Fin N → HolomorphicSection (L.npow r)) (i j : L.ι) (x : M)
    (hi : x ∈ L.cover i) (hj : x ∈ L.cover j) :
    enokiPhi s f i ⟨x, hi⟩ = ‖L.cocycle i j x‖ ^ (2 * r * m) * enokiPhi s f j ⟨x, hj⟩ := by
  have hs : ‖s.sec i ⟨x, hi⟩‖ ^ (2 * r) =
      ‖L.cocycle i j x‖ ^ (2 * r * m) * ‖s.sec j ⟨x, hj⟩‖ ^ (2 * r) := by
    have hc := s.compat i j x hi hj
    change s.sec i ⟨x, hi⟩ = L.cocycle i j x ^ m * s.sec j ⟨x, hj⟩ at hc
    rw [hc, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm m (2 * r)]
  have hfk (k : Fin N) : ‖(f k).sec i ⟨x, hi⟩‖ ^ (2 * m) =
      ‖L.cocycle i j x‖ ^ (2 * r * m) * ‖(f k).sec j ⟨x, hj⟩‖ ^ (2 * m) := by
    have hc := (f k).compat i j x hi hj
    change (f k).sec i ⟨x, hi⟩ = L.cocycle i j x ^ r * (f k).sec j ⟨x, hj⟩ at hc
    rw [hc, norm_mul, mul_pow, norm_pow, ← pow_mul, show r * (2 * m) = 2 * r * m by ring]
  change ‖s.sec i ⟨x, hi⟩‖ ^ (2 * r) + ∑ k : Fin N, ‖(f k).sec i ⟨x, hi⟩‖ ^ (2 * m) =
    ‖L.cocycle i j x‖ ^ (2 * r * m) *
      (‖s.sec j ⟨x, hj⟩‖ ^ (2 * r) + ∑ k : Fin N, ‖(f k).sec j ⟨x, hj⟩‖ ^ (2 * m))
  rw [hs, Finset.sum_congr rfl fun k _ ↦ hfk k, ← Finset.mul_sum, ← mul_add]

/-- **Enoki's Hermitian metric** on `L` associated to `s ∈ H⁰(M, L^{⊗ m})` and basepoint-free
sections `f₁, …, f_N ∈ H⁰(M, L^{⊗ r})`, locally
`h_i(x) = (‖s_i(x)‖^{2r} + ∑_k ‖f_{k,i}(x)‖^{2m})^{-1/(rm)}`. -/
def enokiMetric (L : HolomorphicLineBundle E M) (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (s : HolomorphicSection (L.npow m)) {N : ℕ}
    (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0) :
    HermitianLineMetric L where
  weight i x := enokiPhi s f i x ^ (-(1 : ℝ) / ((r * m : ℕ) : ℝ))
  smooth_weight i :=
    (smooth_enokiPhi s f i).rpow_const_of_ne (fun x ↦ (enokiPhi_pos s f hf i x).ne') _
  weight_pos i x := Real.rpow_pos_of_pos (enokiPhi_pos s f hf i x) _
  compat i j x hi hj := by
    have hrm : (r * m : ℝ) ≠ 0 := by positivity
    have hgn : 0 < ‖L.cocycle i j x‖ := norm_pos_iff.mpr (L.cocycle_ne_zero i j x hi hj)
    have hphi_j : 0 < enokiPhi s f j ⟨x, hj⟩ := enokiPhi_pos s f hf j ⟨x, hj⟩
    have hpow : (‖L.cocycle i j x‖ ^ (2 * r * m)) ^ (-(1 : ℝ) / ((r * m : ℕ) : ℝ)) =
        (‖L.cocycle i j x‖ ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast ‖L.cocycle i j x‖ (2 * r * m), ← Real.rpow_mul hgn.le]
      have hexp : ((2 * r * m : ℕ) : ℝ) * (-(1 : ℝ) / ((r * m : ℕ) : ℝ)) = (-2 : ℝ) := by
        push_cast; field_simp
      rw [hexp, Real.rpow_neg hgn.le, Real.rpow_two]
    rw [enokiPhi_compat s f i j x hi hj, Real.mul_rpow (pow_nonneg hgn.le _) hphi_j.le, hpow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hgn.ne'), one_mul]

/-- Local weight of Enoki's Hermitian metric. -/
@[simp] theorem enokiMetric_weight (L : HolomorphicLineBundle E M) (m r : ℕ) (hm : 0 < m)
    (hr : 0 < r) (s : HolomorphicSection (L.npow m)) {N : ℕ}
    (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)
    (i : L.ι) (x : L.cover i) :
    (enokiMetric L m r hm hr s f hf).weight i x =
      enokiPhi s f i x ^ (-(1 : ℝ) / ((r * m : ℕ) : ℝ)) := rfl

/-- The `(r * m)`-th power of Enoki's metric has local weight `Φ_i(x)⁻¹`. -/
theorem enokiMetric_npow_weight (L : HolomorphicLineBundle E M) (m r : ℕ) (hm : 0 < m)
    (hr : 0 < r) (s : HolomorphicSection (L.npow m)) {N : ℕ}
    (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)
    (i : L.ι) (x : L.cover i) :
    ((enokiMetric L m r hm hr s f hf).npow (r * m)).weight i x = (enokiPhi s f i x)⁻¹ := by
  have hphi : 0 < enokiPhi s f i x := enokiPhi_pos s f hf i x
  have hrm : ((r * m : ℕ) : ℝ) ≠ 0 := by positivity
  rw [npow_weight, enokiMetric_weight, ← Real.rpow_natCast, ← Real.rpow_mul hphi.le]
  have hexp : -(1 : ℝ) / ((r * m : ℕ) : ℝ) * ((r * m : ℕ) : ℝ) = -1 := by field_simp
  rw [hexp, Real.rpow_neg_one]

end HermitianLineMetric

end HermitianMetrics

/-! ### 2. Smooth complex forms, `∂` on type forms, and logarithmic derivatives -/

section ScalarFormHelpers

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The real-bilinear complex multiplication pairing `ℂ →L[ℝ] ℂ →L[ℝ] ℂ`. -/
def mulℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ

/-- Evaluating `mulℂ` gives complex multiplication. -/
@[simp] theorem mulℂ_apply (a b : ℂ) : mulℂ a b = a * b := rfl

/-- Left `ℂ`-linearity of `mulℂ`. -/
theorem mulℂ_smul_left (c a b : ℂ) : mulℂ (c • a) b = c • mulℂ a b :=
  show c * a * b = c * (a * b) by ring

/-- Right `ℂ`-linearity of `mulℂ`. -/
theorem mulℂ_smul_right (c a b : ℂ) : mulℂ a (c • b) = c • mulℂ a b :=
  show a * (c * b) = c * (a * b) by ring

/-- Complex-scalar wedge product of smooth `ℂ`-valued forms on an open subset `U`. -/
def wedgeC {U : Opens M} {k l : ℕ} (φ : SmoothForm 𝓘(ℝ, E) U ℂ k)
    (ψ : SmoothForm 𝓘(ℝ, E) U ℂ l) : SmoothForm 𝓘(ℝ, E) U ℂ (k + l) :=
  SmoothForm.wedgeWith mulℂ φ ψ

/-- Unfolding `wedgeC` to `SmoothForm.wedgeWith mulℂ`. -/
@[simp] theorem wedgeC_def {U : Opens M} {k l : ℕ} (φ : SmoothForm 𝓘(ℝ, E) U ℂ k)
    (ψ : SmoothForm 𝓘(ℝ, E) U ℂ l) : wedgeC φ ψ = SmoothForm.wedgeWith mulℂ φ ψ := rfl

private theorem typeProj_mextDerivₗ_wedgeC {U : Opens M} {k l p q r s : ℕ}
    {φ : SmoothForm 𝓘(ℝ, E) U ℂ k} {ψ : SmoothForm 𝓘(ℝ, E) U ℂ l}
    (hφ : φ.IsOfType (ofComplexManifold E U) p q) (hψ : ψ.IsOfType (ofComplexManifold E U) r s)
    (a b : ℕ) (hab : a + b = 1) :
    (ofComplexManifold E U).typeProjection (p + r + a) (q + s + b)
        (mextDerivₗ 𝓘(ℝ, E) (k + l) (SmoothForm.wedgeWith mulℂ φ ψ)) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
        (show k + 1 + l = k + l + 1 by omega)
        (SmoothForm.wedgeWith mulℂ
          ((ofComplexManifold E U).typeProjection (p + a) (q + b) (mextDerivₗ 𝓘(ℝ, E) k φ)) ψ) +
      (-1 : ℝ) ^ k • LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
        (show k + (l + 1) = k + l + 1 by omega)
        (SmoothForm.wedgeWith mulℂ φ
          ((ofComplexManifold E U).typeProjection (r + a) (s + b) (mextDerivₗ 𝓘(ℝ, E) l ψ))) := by
  have hleft := hψ.typeProjection_wedgeWith_left mulℂ_smul_left mulℂ_smul_right
    (p := p + a) (q := q + b) (by rw [← hφ.add_eq]; omega) (mextDerivₗ 𝓘(ℝ, E) k φ)
  have hright := hφ.typeProjection_wedgeWith_right mulℂ_smul_left mulℂ_smul_right
    (p' := r + a) (q' := s + b) (by rw [← hψ.add_eq]; omega) (mextDerivₗ 𝓘(ℝ, E) l ψ)
  rw [Nat.add_right_comm p a r, Nat.add_right_comm q b s] at hleft
  simp only [← Nat.add_assoc] at hright
  rw [SmoothForm.mextDerivₗ_wedgeWith]
  simp only [map_add, LinearMap.map_smul_of_tower, (ofComplexManifold E U).typeProjection_cast,
    hleft, hright]

/-- Graded Leibniz rule for `∂` on a complex-scalar wedge of pure-type forms. -/
theorem del_wedgeC_of_isOfType {U : Opens M} {k l p q r s : ℕ}
    {φ : SmoothForm 𝓘(ℝ, E) U ℂ k} {ψ : SmoothForm 𝓘(ℝ, E) U ℂ l}
    (hφ : φ.IsOfType (ofComplexManifold E U) p q) (hψ : ψ.IsOfType (ofComplexManifold E U) r s) :
    (ofComplexManifold E U).del (SmoothForm.wedgeWith mulℂ φ ψ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
        (show k + 1 + l = k + l + 1 by omega)
        (SmoothForm.wedgeWith mulℂ ((ofComplexManifold E U).del φ) ψ) +
      (-1 : ℝ) ^ k • LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
        (show k + (l + 1) = k + l + 1 by omega)
        (SmoothForm.wedgeWith mulℂ φ ((ofComplexManifold E U).del ψ)) := by
  rw [(hφ.wedgeWith mulℂ_smul_left mulℂ_smul_right hψ).del_eq, hφ.del_eq, hψ.del_eq]
  simpa only [Nat.add_zero] using typeProj_mextDerivₗ_wedgeC hφ hψ 1 0 rfl

/-- Graded Leibniz rule for `∂̄` on a complex-scalar wedge of pure-type forms. -/
theorem delBar_wedgeC_of_isOfType {U : Opens M} {k l p q r s : ℕ}
    {φ : SmoothForm 𝓘(ℝ, E) U ℂ k} {ψ : SmoothForm 𝓘(ℝ, E) U ℂ l}
    (hφ : φ.IsOfType (ofComplexManifold E U) p q) (hψ : ψ.IsOfType (ofComplexManifold E U) r s) :
    (ofComplexManifold E U).delBar (SmoothForm.wedgeWith mulℂ φ ψ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
        (show k + 1 + l = k + l + 1 by omega)
        (SmoothForm.wedgeWith mulℂ ((ofComplexManifold E U).delBar φ) ψ) +
      (-1 : ℝ) ^ k • LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
        (show k + (l + 1) = k + l + 1 by omega)
        (SmoothForm.wedgeWith mulℂ φ ((ofComplexManifold E U).delBar ψ)) := by
  rw [(hφ.wedgeWith mulℂ_smul_left mulℂ_smul_right hψ).delBar_eq, hφ.delBar_eq, hψ.delBar_eq]
  simpa only [Nat.add_zero] using typeProj_mextDerivₗ_wedgeC hφ hψ 0 1 rfl

/-- Package a smooth `ℂ`-valued function on an open subset `U` as a smooth `0`-form. -/
def smoothZeroForm {U : Opens M} (g : U → ℂ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) :
    SmoothForm 𝓘(ℝ, E) U ℂ 0 :=
  ⟨RoughForm.ofFunction 𝓘(ℝ, E) g, (isSmoothForm_ofFunction_iff.mpr hg).mem_smoothBundleForms⟩

/-- Pointwise evaluation of `smoothZeroForm`. -/
@[simp] theorem smoothZeroForm_apply {U : Opens M} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) (x : U) (v : Fin 0 → E) :
    (smoothZeroForm g hg).1 x v = g x :=
  RoughForm.ofFunction_apply (I := 𝓘(ℝ, E)) (f := g) x v

/-- Pointwise evaluation of `smoothZeroForm` on `TangentSpace`. -/
theorem smoothZeroForm_apply' {U : Opens M} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) (x : U) (v : Fin 0 → TangentSpace 𝓘(ℝ, E) x) :
    (smoothZeroForm g hg).1 x v = g x :=
  RoughForm.ofFunction_apply (I := 𝓘(ℝ, E)) (f := g) x v

/-- Evaluating `smoothZeroForm` at `0 : Fin 0 → _` recovers `g`. -/
theorem smoothZeroForm_eval_zero {U : Opens M} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) :
    (fun y : U ↦ (smoothZeroForm g hg).1 y 0) = g :=
  funext fun y ↦ smoothZeroForm_apply' g hg y 0

/-- Pointwise formula for `∂` applied to a `smoothZeroForm`. -/
theorem del_smoothZeroForm_apply {U : Opens M} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    ((ofComplexManifold E U).del (smoothZeroForm g hg)).1 x ![v] =
      (2 : ℂ)⁻¹ * (mvfderiv 𝓘(ℝ, E) g x v -
        Complex.I * mvfderiv 𝓘(ℝ, E) g x (ofComplexManifold E U x v)) := by
  rw [del_apply_apply, smoothZeroForm_eval_zero]; simp only [smul_eq_mul]

private theorem smoothForm_rsmul_apply {U : Opens M} {k : ℕ} (r : ℝ)
    (φ : SmoothForm 𝓘(ℝ, E) U ℂ k) (x : U) (v : Fin k → TangentSpace 𝓘(ℝ, E) x) :
    (r • φ).1 x v = r • φ.1 x v := rfl

/-- Package a smooth `ℂ`-valued function on `U` as a `(0, 0)`-form. -/
def smoothZeroTypeForm {U : Opens M} (g : U → ℂ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) :
    (ofComplexManifold E U).typeForms (F := ℂ) 0 0 :=
  ⟨smoothZeroForm g hg,
    ((ofComplexManifold E U).mem_typeForms 0 0 _).mpr
      (SmoothForm.isOfType_zero_zero (smoothZeroForm g hg) (ofComplexManifold E U))⟩

/-- Underlying smooth form of `smoothZeroTypeForm`. -/
@[simp] theorem smoothZeroTypeForm_coe {U : Opens M} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) :
    (smoothZeroTypeForm g hg).1 = smoothZeroForm g hg := rfl

/-- Pointwise evaluation of `smoothZeroTypeForm`. -/
theorem smoothZeroTypeForm_apply {U : Opens M} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) (x : U) (v : Fin (0 + 0) → E) :
    (smoothZeroTypeForm g hg).1.1 x v = g x :=
  smoothZeroForm_apply g hg x v

private theorem typeForm_ext {U : Opens M} {p q : ℕ}
    {φ ψ : (ofComplexManifold E U).typeForms (F := ℂ) p q}
    (h : ∀ (x : U) (v : Fin (p + q) → E), φ.1.1 x v = ψ.1.1 x v) : φ = ψ :=
  Subtype.ext <| Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext (h x)

private theorem typeForm_add_apply {U : Opens M} {p q : ℕ}
    (φ ψ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U) (v : Fin (p + q) → E) :
    (φ + ψ).1.1 x v = φ.1.1 x v + ψ.1.1 x v := rfl

private theorem typeForm_sub_apply {U : Opens M} {p q : ℕ}
    (φ ψ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U) (v : Fin (p + q) → E) :
    (φ - ψ).1.1 x v = φ.1.1 x v - ψ.1.1 x v := rfl

private theorem typeForm_neg_apply {U : Opens M} {p q : ℕ}
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U) (v : Fin (p + q) → E) :
    (-φ).1.1 x v = -(φ.1.1 x v) := rfl

private theorem typeForm_smul_apply {U : Opens M} {p q : ℕ} (c : ℂ)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U) (v : Fin (p + q) → E) :
    (c • φ).1.1 x v = c * φ.1.1 x v := rfl

private theorem typeForm_ext' {U : Opens M} {p q : ℕ}
    {φ ψ : (ofComplexManifold E U).typeForms (F := ℂ) p q}
    (h : ∀ (x : U) (v : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x), φ.1.1 x v = ψ.1.1 x v) : φ = ψ :=
  Subtype.ext <| Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext (h x)

private theorem typeForm_add_apply' {U : Opens M} {p q : ℕ}
    (φ ψ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x) :
    (φ + ψ).1.1 x v = φ.1.1 x v + ψ.1.1 x v := rfl

private theorem typeForm_smul_apply' {U : Opens M} {p q : ℕ} (c : ℂ)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x) :
    (c • φ).1.1 x v = c * φ.1.1 x v := rfl

private theorem restrictTypeForm_apply' {U V : Opens M} (h : U ≤ V) {p q : ℕ}
    (φ : (ofComplexManifold E V).typeForms (F := ℂ) p q) (x : U)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x) :
    (restrictTypeForm h φ).1.1 x v = φ.1.1 (Opens.inclusion h x) v :=
  restrictTypeForm_apply h φ x v

private theorem smulSmoothTypeForm_apply' {U : Opens M} {p q : ℕ}
    (g : U → ℂ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x) :
    (smulSmoothTypeForm g hg φ).1.1 x v = g x * φ.1.1 x v :=
  smulSmoothTypeForm_apply g hg φ x v

/-- Restriction of type forms is additive. -/
theorem restrictTypeForm_add {U V : Opens M} (h : U ≤ V) {p q : ℕ}
    (φ ψ : (ofComplexManifold E V).typeForms (F := ℂ) p q) :
    restrictTypeForm h (φ + ψ) = restrictTypeForm h φ + restrictTypeForm h ψ :=
  typeForm_ext fun x v ↦ by
    rw [restrictTypeForm_apply, typeForm_add_apply, typeForm_add_apply,
      restrictTypeForm_apply, restrictTypeForm_apply]

/-- Smooth function multiplication on type forms is additive. -/
theorem smulSmoothTypeForm_add {U : Opens M} {p q : ℕ}
    (g : U → ℂ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (φ ψ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    smulSmoothTypeForm g hg (φ + ψ) =
      smulSmoothTypeForm g hg φ + smulSmoothTypeForm g hg ψ :=
  typeForm_ext fun x v ↦ by
    rw [smulSmoothTypeForm_apply, typeForm_add_apply, typeForm_add_apply,
      smulSmoothTypeForm_apply, smulSmoothTypeForm_apply, mul_add]

/-- Smooth function multiplication on type forms preserves subtraction. -/
theorem smulSmoothTypeForm_sub {U : Opens M} {p q : ℕ}
    (g : U → ℂ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (φ ψ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    smulSmoothTypeForm g hg (φ - ψ) =
      smulSmoothTypeForm g hg φ - smulSmoothTypeForm g hg ψ :=
  typeForm_ext fun x v ↦ by
    rw [smulSmoothTypeForm_apply, typeForm_sub_apply, typeForm_sub_apply,
      smulSmoothTypeForm_apply, smulSmoothTypeForm_apply, mul_sub]

/-- `∂` commutes with degree casts on smooth forms. -/
theorem del_cast {U : Opens M} {k l : ℕ} (h : k = l) (φ : SmoothForm 𝓘(ℝ, E) U ℂ k) :
    (ofComplexManifold E U).del
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n) h φ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
        (congrArg (· + 1) h) ((ofComplexManifold E U).del φ) := by
  subst h; rfl

/-- `∂̄` commutes with degree casts on smooth forms. -/
theorem delBar_cast {U : Opens M} {k l : ℕ} (h : k = l) (φ : SmoothForm 𝓘(ℝ, E) U ℂ k) :
    (ofComplexManifold E U).delBar
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n) h φ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
        (congrArg (· + 1) h) ((ofComplexManifold E U).delBar φ) := by
  subst h; rfl

/-- Restriction of `∂` to `(p, q)`-forms, landing in `(p + 1, q)`-forms. -/
def delType {U : Opens M} (p q : ℕ) :
    (ofComplexManifold E U).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold E U).typeForms (F := ℂ) (p + 1) q where
  toFun φ :=
    ⟨LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
        (show p + q + 1 = (p + 1) + q by omega) ((ofComplexManifold E U).del φ.1),
      ((ofComplexManifold E U).mem_typeForms (p + 1) q _).mpr <|
        ((((ofComplexManifold E U).mem_typeForms p q _).mp φ.2).del).cast
          (show p + q + 1 = (p + 1) + q by omega)⟩
  map_add' _ _ := Subtype.ext <| by simp only [Submodule.coe_add, map_add]
  map_smul' c φ := Subtype.ext <| by
    simp only [Submodule.coe_smul, map_smul, RingHom.id_apply]
    exact (LinearEquiv.cast (R := ℂ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
      (show p + q + 1 = (p + 1) + q by omega)).map_smul c ((ofComplexManifold E U).del φ.1)

/-- Pointwise evaluation of `delType`. -/
@[simp] theorem delType_apply {U : Opens M} (p q : ℕ)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U) (v : Fin ((p + 1) + q) → E) :
    (delType p q φ).1.1 x v =
      ((ofComplexManifold E U).del φ.1).1 x
        (v ∘ Fin.cast (show p + q + 1 = (p + 1) + q by omega)) :=
  SmoothForm.cast_apply (show p + q + 1 = (p + 1) + q by omega)
    ((ofComplexManifold E U).del φ.1) x v

private theorem delType_apply' {U : Opens M} (p q : ℕ)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U)
    (v : Fin ((p + 1) + q) → TangentSpace 𝓘(ℝ, E) x) :
    (delType p q φ).1.1 x v =
      ((ofComplexManifold E U).del φ.1).1 x
        (v ∘ Fin.cast (show p + q + 1 = (p + 1) + q by omega)) :=
  SmoothForm.cast_apply (show p + q + 1 = (p + 1) + q by omega)
    ((ofComplexManifold E U).del φ.1) x v

/-- `delType` commutes with restriction to smaller open subsets. -/
theorem delType_restrictTypeForm {U V : Opens M} (h : U ≤ V) {p q : ℕ}
    (φ : (ofComplexManifold E V).typeForms (F := ℂ) p q) :
    delType p q (restrictTypeForm h φ) = restrictTypeForm h (delType p q φ) :=
  typeForm_ext fun x v ↦ by
    rw [delType_apply, restrictTypeForm_apply, delType_apply]
    have hpb := ((ofComplexManifold E U).mpullback_del (contMDiff_inclusion h)
      (isPseudoholomorphic_ofComplexManifold_iff.mpr
        ((contMDiff_inclusion (I := 𝓘(ℂ, E)) (n := ∞) h).mdifferentiable (by simp))) φ.1).symm
    have hval := DFunLike.congr_fun
      (congrArg (fun (η : SmoothForm 𝓘(ℝ, E) U ℂ (p + q + 1)) ↦ η.1 x) hpb)
      (v ∘ Fin.cast (show p + q + 1 = (p + 1) + q by omega))
    exact hval.trans <| by
      rw [SmoothForm.coe_mpullback]
      exact DFunLike.congr_fun (mpullback_inclusion_apply h _ x) _

/-- Pointwise complex scaling helper for `SmoothForm.wedgeWith mulℂ`. -/
theorem wedgeC_scale_sum {ι : Type*} [Fintype ι] (c : ℝ) (s : ι → ℤˣ) (f : ι → ℂ) (z : ℂ) :
    c • ∑ σ : ι, s σ • (z * f σ) = z * (c • ∑ σ : ι, s σ • f σ) := by
  have h1 : ∀ (u : ℤˣ) (w : ℂ), u • w = (u : ℂ) * w := fun u w ↦ by
    rw [Units.smul_def, zsmul_eq_mul]
  simp only [Complex.real_smul, h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by ring

/-- Left wedge product of a `(1, 0)`-form with a `(p, q)`-form, landing in `(p + 1, q)`-forms. -/
def wedgeOneZeroLeft {U : Opens M} {p q : ℕ}
    (θ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    (ofComplexManifold E U).typeForms (F := ℂ) (p + 1) q :=
  ⟨LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
      (show (1 + 0) + (p + q) = (p + 1) + q by omega) (wedgeC θ.1 φ.1),
    ((ofComplexManifold E U).mem_typeForms (p + 1) q _).mpr <| by
      have hw := (((ofComplexManifold E U).mem_typeForms 1 0 _).mp θ.2).wedgeWith
        mulℂ_smul_left mulℂ_smul_right (((ofComplexManifold E U).mem_typeForms p q _).mp φ.2)
      rw [Nat.add_comm 1 p, Nat.zero_add] at hw
      exact hw.cast (show (1 + 0) + (p + q) = (p + 1) + q by omega)⟩

/-- Pointwise evaluation of `wedgeOneZeroLeft`. -/
@[simp] theorem wedgeOneZeroLeft_apply {U : Opens M} {p q : ℕ}
    (θ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U) (v : Fin ((p + 1) + q) → E) :
    (wedgeOneZeroLeft θ φ).1.1 x v =
      (wedgeC θ.1 φ.1).1 x (v ∘ Fin.cast (show (1 + 0) + (p + q) = (p + 1) + q by omega)) :=
  SmoothForm.cast_apply _ (wedgeC θ.1 φ.1) x v

/-- `wedgeOneZeroLeft` is additive in the right argument. -/
@[simp] theorem wedgeOneZeroLeft_add_right {U : Opens M} {p q : ℕ}
    (θ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (φ ψ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    wedgeOneZeroLeft θ (φ + ψ) = wedgeOneZeroLeft θ φ + wedgeOneZeroLeft θ ψ :=
  Subtype.ext <| by simp only [wedgeOneZeroLeft, wedgeC_def, Submodule.coe_add, map_add]

/-- `wedgeOneZeroLeft` is additive in the left argument. -/
@[simp] theorem wedgeOneZeroLeft_add_left {U : Opens M} {p q : ℕ}
    (θ₁ θ₂ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    wedgeOneZeroLeft (θ₁ + θ₂) φ = wedgeOneZeroLeft θ₁ φ + wedgeOneZeroLeft θ₂ φ :=
  Subtype.ext <| by
    simp only [wedgeOneZeroLeft, wedgeC_def, Submodule.coe_add, map_add, LinearMap.add_apply]

/-- `wedgeOneZeroLeft` preserves subtraction in the left argument. -/
@[simp] theorem wedgeOneZeroLeft_sub_left {U : Opens M} {p q : ℕ}
    (θ₁ θ₂ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    wedgeOneZeroLeft (θ₁ - θ₂) φ = wedgeOneZeroLeft θ₁ φ - wedgeOneZeroLeft θ₂ φ := by
  apply eq_sub_of_add_eq; rw [← wedgeOneZeroLeft_add_left, sub_add_cancel]

private theorem wedgeOneZeroLeft_apply' {U : Opens M} {p q : ℕ}
    (θ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U)
    (v : Fin ((p + 1) + q) → TangentSpace 𝓘(ℝ, E) x) :
    (wedgeOneZeroLeft θ φ).1.1 x v =
      (wedgeC θ.1 φ.1).1 x (v ∘ Fin.cast (show (1 + 0) + (p + q) = (p + 1) + q by omega)) :=
  SmoothForm.cast_apply _ (wedgeC θ.1 φ.1) x v

/-- `wedgeOneZeroLeft` is `ℂ`-linear in the right argument. -/
@[simp] theorem wedgeOneZeroLeft_smul_right {U : Opens M} {p q : ℕ}
    (θ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0) (c : ℂ)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    wedgeOneZeroLeft θ (c • φ) = c • wedgeOneZeroLeft θ φ :=
  typeForm_ext' fun x v ↦ by
    rw [wedgeOneZeroLeft_apply', typeForm_smul_apply', wedgeOneZeroLeft_apply', wedgeC_def,
      wedgeC_def, SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply]
    simp only [mulℂ_apply, typeForm_smul_apply', mul_left_comm _ c]
    exact wedgeC_scale_sum (ι := Equiv.Perm (Fin ((1 + 0) + (p + q)))) _ _ _ c

/-- `wedgeOneZeroLeft` commutes with restriction to smaller open subsets. -/
theorem wedgeOneZeroLeft_restrictTypeForm {U V : Opens M} (h : U ≤ V) {p q : ℕ}
    (θ : (ofComplexManifold E V).typeForms (F := ℂ) 1 0)
    (φ : (ofComplexManifold E V).typeForms (F := ℂ) p q) :
    wedgeOneZeroLeft (restrictTypeForm h θ) (restrictTypeForm h φ) =
      restrictTypeForm h (wedgeOneZeroLeft θ φ) :=
  typeForm_ext fun x v ↦ by
    rw [wedgeOneZeroLeft_apply, restrictTypeForm_apply, wedgeOneZeroLeft_apply,
      wedgeC_def, wedgeC_def, SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    exact congrArg₂ (fun a b ↦ mulℂ a b)
      (restrictTypeForm_apply h θ x _) (restrictTypeForm_apply h φ x _)

/-- Right scalar-function factor in `wedgeOneZeroLeft`: `θ ∧ (g • φ) = g • (θ ∧ φ)`. -/
theorem wedgeOneZeroLeft_smulSmoothTypeForm_right {U : Opens M} {p q : ℕ}
    (g : U → ℂ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (θ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    wedgeOneZeroLeft θ (smulSmoothTypeForm g hg φ) =
      smulSmoothTypeForm g hg (wedgeOneZeroLeft θ φ) :=
  typeForm_ext' fun x v ↦ by
    rw [wedgeOneZeroLeft_apply', smulSmoothTypeForm_apply', wedgeOneZeroLeft_apply',
      wedgeC_def, wedgeC_def, SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply]
    simp only [mulℂ_apply, smulSmoothTypeForm_apply', mul_left_comm _ (g x)]
    exact wedgeC_scale_sum (ι := Equiv.Perm (Fin ((1 + 0) + (p + q)))) _ _ _ (g x)

/-- Left scalar-function factor in `wedgeOneZeroLeft`: `(g • θ) ∧ φ = g • (θ ∧ φ)`. -/
theorem wedgeOneZeroLeft_smulSmoothTypeForm_left {U : Opens M} {p q : ℕ}
    (g : U → ℂ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (θ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    wedgeOneZeroLeft (smulSmoothTypeForm g hg θ) φ =
      smulSmoothTypeForm g hg (wedgeOneZeroLeft θ φ) :=
  typeForm_ext' fun x v ↦ by
    rw [wedgeOneZeroLeft_apply', smulSmoothTypeForm_apply', wedgeOneZeroLeft_apply',
      wedgeC_def, wedgeC_def, SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply]
    simp only [mulℂ_apply, smulSmoothTypeForm_apply', mul_assoc]
    exact wedgeC_scale_sum (ι := Equiv.Perm (Fin ((1 + 0) + (p + q)))) _ _ _ (g x)

/-- **Leibniz rule for `∂` on `g • φ`**: `∂(g • φ) = (∂ g) ∧ φ + g • (∂ φ)`. -/
theorem delType_smulSmoothTypeForm {U : Opens M} {p q : ℕ}
    (g : U → ℂ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    delType p q (smulSmoothTypeForm g hg φ) =
      wedgeOneZeroLeft (delType 0 0 (smoothZeroTypeForm g hg)) φ +
        smulSmoothTypeForm g hg (delType p q φ) := by
  let g0 : SmoothForm 𝓘(ℝ, E) U ℂ 0 := smoothZeroForm g hg
  have hswap : (smulSmoothTypeForm g hg φ).1 =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
        (Nat.zero_add (p + q)) (SmoothForm.wedgeWith mulℂ g0 φ.1) := by
    apply Subtype.ext; funext x; apply ContinuousAlternatingMap.ext; intro v
    rw [smulSmoothTypeForm_apply', SmoothForm.cast_apply,
      SmoothForm.wedgeWith_comm mulℂ (fun a b ↦ mul_comm a b) g0 φ.1,
      zero_mul, pow_zero, one_smul, SmoothForm.wedgeWith_apply_zero_right]
    simp only [mulℂ_apply, g0, smoothZeroForm_apply', mul_comm]; congr 1
  refine typeForm_ext' fun x v ↦ ?_
  rw [delType_apply', typeForm_add_apply', wedgeOneZeroLeft_apply', smulSmoothTypeForm_apply',
    delType_apply', hswap, del_cast, SmoothForm.cast_apply,
    del_wedgeC_of_isOfType (SmoothForm.isOfType_zero_zero g0 _)
      (((ofComplexManifold E U).mem_typeForms p q _).mp φ.2)]
  change (LinearEquiv.cast _ (SmoothForm.wedgeWith mulℂ ((ofComplexManifold E U).del g0) φ.1)).1
      x _ + ((-1 : ℝ) ^ 0 • LinearEquiv.cast _
        (SmoothForm.wedgeWith mulℂ g0 ((ofComplexManifold E U).del φ.1))).1 x _ = _
  rw [pow_zero, one_smul, SmoothForm.cast_apply, SmoothForm.cast_apply]
  congr 1
  rw [SmoothForm.wedgeWith_comm mulℂ (fun a b ↦ mul_comm a b) g0, zero_mul, pow_zero, one_smul,
    SmoothForm.wedgeWith_apply_zero_right]
  simp only [mulℂ_apply, g0, smoothZeroForm_apply', mul_comm]
  congr 2

/-- Pointwise formula for `∂ (log f)` of a positive smooth real function `f : U → ℝ`:
`∂(log f)_x(v) = (f x)⁻¹ · ∂(f)_x(v)`. -/
theorem del_ofReal_log_apply {U : Opens M} (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hfpos : ∀ x : U, 0 < f x) (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    ((ofComplexManifold E U).del
      (smoothZeroForm (fun y : U ↦ (Real.log (f y) : ℂ))
        (Complex.ofRealCLM.contMDiff.comp (hf.log fun y ↦ (hfpos y).ne')))).1 x ![v] =
      ((f x : ℂ))⁻¹ *
        ((ofComplexManifold E U).del
          (smoothZeroForm (fun y : U ↦ (f y : ℂ))
            (Complex.ofRealCLM.contMDiff.comp hf))).1 x ![v] := by
  have hlog : ∀ w : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y : U ↦ (Real.log (f y) : ℂ)) x w =
        ((f x : ℂ))⁻¹ * mvfderiv 𝓘(ℝ, E) (fun y : U ↦ (f y : ℂ)) x w := fun w ↦ by
    have h1 := Complex.ofRealCLM.mvfderiv_comp_apply
      (((hf.log fun y ↦ (hfpos y).ne') x).mdifferentiableAt (by simp)) w
    have h2 := Complex.ofRealCLM.mvfderiv_comp_apply ((hf x).mdifferentiableAt (by simp)) w
    have hd := (Real.hasDerivAt_log (hfpos x).ne').hasFDerivAt
    have hc := mvfderiv_comp_apply_of_differentiableAt hd.differentiableAt
      ((hf x).mdifferentiableAt (by simp)) w
    rw [Function.comp_def, hd.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm] at hc
    change mvfderiv 𝓘(ℝ, E) (Complex.ofRealCLM ∘ fun y : U ↦ Real.log (f y)) x w =
      ((f x : ℂ))⁻¹ * mvfderiv 𝓘(ℝ, E) (Complex.ofRealCLM ∘ f) x w
    rw [h1, h2, hc, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul,
      Complex.ofReal_inv]
  have hlhs := del_smoothZeroForm_apply (fun y : U ↦ (Real.log (f y) : ℂ))
    (Complex.ofRealCLM.contMDiff.comp (hf.log fun y ↦ (hfpos y).ne')) x v
  have hrhs := del_smoothZeroForm_apply (fun y : U ↦ (f y : ℂ))
    (Complex.ofRealCLM.contMDiff.comp hf) x v
  rw [hlhs, hrhs, hlog v, hlog (ofComplexManifold E U x v)]
  ring

/-- **Holomorphic logarithmic derivative identity**: for a nowhere-vanishing holomorphic function
`g : U → ℂ`, `∂ (log ‖g‖²) = g⁻¹ · ∂ g`. -/
theorem del_ofReal_log_norm_sq_holomorphic {U : Opens M} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ g) (hg₀ : ∀ x : U, g x ≠ 0) (x : U)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    ((ofComplexManifold E U).del
      (smoothZeroForm (fun y : U ↦ (Real.log (‖g y‖ ^ 2) : ℂ))
        (Complex.ofRealCLM.contMDiff.comp
          (((contDiff_norm_sq ℝ (E := ℂ)).contMDiff.comp
            (by simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ)).log
              fun y ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hg₀ y)))))).1 x ![v] =
      (g x)⁻¹ *
        ((ofComplexManifold E U).del
          (smoothZeroForm g (by
            simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ))).1 x
            ![v] := by
  have hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g := by
    simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ
  have hsq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y : U ↦ ‖g y‖ ^ 2) :=
    (contDiff_norm_sq ℝ (E := ℂ)).contMDiff.comp hgR
  have hsq_pos : ∀ y : U, 0 < ‖g y‖ ^ 2 := fun y ↦ pow_pos (norm_pos_iff.mpr (hg₀ y)) 2
  have hhol : ∀ w : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) g x (ofComplexManifold E U x w) = Complex.I * mvfderiv 𝓘(ℝ, E) g x w := by
    intro w
    have h0 : (ofComplexManifold E U).delBar (smoothZeroForm g hgR) = 0 :=
      (delBar_ofComplexManifold_eq_zero_iff (smoothZeroForm g hgR)).mpr <| by
        rw [smoothZeroForm_eval_zero]; exact hg.mdifferentiable (by simp)
    have hdb : ((ofComplexManifold E U).delBar (smoothZeroForm g hgR)).1 x = 0 := by rw [h0]; rfl
    have hw := (delBar_apply_eq_zero_iff (ofComplexManifold E U) (smoothZeroForm g hgR) x).mp hdb w
    rw [smoothZeroForm_eval_zero] at hw; exact hw
  have hd_norm : ∀ w : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y : U ↦ ((‖g y‖ ^ 2 : ℝ) : ℂ)) x w =
        ((2 * (mvfderiv 𝓘(ℝ, E) g x w * conj (g x)).re : ℝ) : ℂ) := fun w ↦ by
    have hc1 := Complex.ofRealCLM.mvfderiv_comp_apply ((hsq x).mdifferentiableAt (by simp)) w
    have hsqd := (contDiff_norm_sq ℝ (E := ℂ) (n := 1)).differentiable one_ne_zero (g x)
    have hc2 := mvfderiv_comp_apply_of_differentiableAt hsqd ((hgR x).mdifferentiableAt (by simp)) w
    rw [Function.comp_def] at hc2
    change mvfderiv 𝓘(ℝ, E) (Complex.ofRealCLM ∘ fun y : U ↦ ‖g y‖ ^ 2) x w = _
    rw [hc1, hc2, fderiv_norm_sq_apply, smul_apply,
      innerSL_apply_apply, Complex.inner, nsmul_eq_mul, Complex.ofRealCLM_apply]
    push_cast; ring
  have hstep := del_ofReal_log_apply (fun y : U ↦ ‖g y‖ ^ 2) hsq hsq_pos x v
  have hd1 := del_smoothZeroForm_apply (fun y : U ↦ ((‖g y‖ ^ 2 : ℝ) : ℂ))
    (Complex.ofRealCLM.contMDiff.comp hsq) x v
  have hd2 := del_smoothZeroForm_apply g hgR x v
  rw [hstep, hd1, hd2, hd_norm v, hd_norm (ofComplexManifold E U x v), hhol v]
  set z : ℂ := mvfderiv 𝓘(ℝ, E) g x v
  have hnorm_eq : ((‖g x‖ ^ 2 : ℝ) : ℂ) = g x * conj (g x) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre_div : (((z * conj (g x)).re : ℝ) : ℂ) -
      Complex.I * (((Complex.I * z * conj (g x)).re : ℝ) : ℂ) = z * conj (g x) := by
    set u : ℂ := z * conj (g x)
    have hIu : (Complex.I * z * conj (g x)).re = -u.im := by
      rw [mul_assoc, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    rw [hIu, Complex.ofReal_neg, mul_neg, sub_neg_eq_add, mul_comm Complex.I]
    exact Complex.re_add_im u
  have hgne : g x ≠ 0 := hg₀ x
  have hcgne : conj (g x) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hgne
  rw [hnorm_eq]
  calc (g x * conj (g x))⁻¹ *
        ((2 : ℂ)⁻¹ * (↑(2 * (z * conj (g x)).re) -
          Complex.I * ↑(2 * (Complex.I * z * conj (g x)).re)))
      = (g x * conj (g x))⁻¹ *
          ((↑(z * conj (g x)).re - Complex.I * ↑(Complex.I * z * conj (g x)).re)) := by
        push_cast; ring
    _ = (g x * conj (g x))⁻¹ * (z * conj (g x)) := by rw [hre_div]
    _ = (g x)⁻¹ * ((2 : ℂ)⁻¹ * (z - Complex.I * (Complex.I * z))) := by
        rw [← mul_assoc Complex.I, Complex.I_mul_I, neg_one_mul, sub_neg_eq_add]; field_simp; ring

end ScalarFormHelpers

/-! ### 3. Chern `(1, 0)`-differential `delBundle` (`D'_L`) and Leibniz rule -/

section ChernConnection

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Local smooth `(0, 0)`-form `log h_i` on `W ⊓ L.cover i`. -/
def logWeightForm {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L)
    (W : Opens M) (i : L.ι) :
    (ofComplexManifold E (W ⊓ L.cover i : Opens M)).typeForms (F := ℂ) 0 0 :=
  smoothZeroTypeForm
    (fun x ↦ (Real.log (h.weight i (Opens.inclusion inf_le_right x)) : ℂ))
    (Complex.ofRealCLM.contMDiff.comp
      (((h.smooth_weight i).comp (contMDiff_inclusion inf_le_right)).log
        fun x ↦ (h.weight_pos i (Opens.inclusion inf_le_right x)).ne'))

/-- Pointwise evaluation of `logWeightForm`. -/
@[simp] theorem logWeightForm_apply {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L)
    (W : Opens M) (i : L.ι) (x : (W ⊓ L.cover i : Opens M)) (v : Fin 0 → E) :
    (logWeightForm h W i).1.1 x v = (Real.log (h.weight i ⟨x.1, x.2.2⟩) : ℂ) :=
  RoughForm.ofFunction_apply (I := 𝓘(ℝ, E))
    (f := fun y : (W ⊓ L.cover i : Opens M) ↦
      (Real.log (h.weight i (Opens.inclusion inf_le_right y)) : ℂ)) x v

/-- Local Chern connection `(1, 0)`-form `θ_i = ∂(log h_i)` on `W ⊓ L.cover i`. -/
def connectionForm {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L)
    (W : Opens M) (i : L.ι) :
    (ofComplexManifold E (W ⊓ L.cover i : Opens M)).typeForms (F := ℂ) 1 0 :=
  delType 0 0 (logWeightForm h W i)

/-- Unfolding `connectionForm` to `delType 0 0 (logWeightForm h W i)`. -/
@[simp] theorem connectionForm_def {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L)
    (W : Opens M) (i : L.ι) :
    connectionForm h W i = delType 0 0 (logWeightForm h W i) := rfl

/-- `connectionForm` commutes with restriction to smaller open subsets. -/
theorem connectionForm_restrict {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L)
    {V W : Opens M} (hVW : V ≤ W) (i : L.ι) :
    restrictTypeForm (inf_le_inf_right (L.cover i) hVW) (connectionForm h W i) =
      connectionForm h V i := by
  rw [connectionForm_def, connectionForm_def, ← delType_restrictTypeForm]
  congr 1
  exact typeForm_ext fun x v ↦ by
    rw [restrictTypeForm_apply, logWeightForm_apply, logWeightForm_apply]

/-- Overlap transformation of the Chern connection `(1, 0)`-form:
on `O = W ⊓ (L.cover i ⊓ L.cover j)`, `θ_j = θ_i + g_{ij}⁻¹ · ∂ g_{ij}`. -/
theorem connectionForm_compat {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L)
    (W : Opens M) (i j : L.ι) :
    let O : Opens M := W ⊓ (L.cover i ⊓ L.cover j)
    let hOi : O ≤ W ⊓ L.cover i := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
    let hOj : O ≤ W ⊓ L.cover j := fun _ hx ↦ ⟨hx.1, hx.2.2⟩
    let g : O → ℂ := fun y ↦ L.cocycle i j y.1
    let hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ g :=
      (L.holomorphic_cocycle i j).comp (contMDiff_inclusion inf_le_right)
    let hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g := by
      simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ
    let hginvC : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun y : O ↦ (g y)⁻¹) :=
      hg.inv₀ fun y ↦ L.cocycle_ne_zero i j y.1 y.2.2.1 y.2.2.2
    let hginv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y : O ↦ (g y)⁻¹) := by
      simpa only [modelWithCornersSelf_restrictScalars] using hginvC.restrictScalars ℝ
    restrictTypeForm hOj (connectionForm h W j) =
      restrictTypeForm hOi (connectionForm h W i) +
        smulSmoothTypeForm (fun y : O ↦ (g y)⁻¹) hginv
          (delType 0 0 (smoothZeroTypeForm g hgR)) := by
  intro O hOi hOj g hg hgR hginvC hginv
  have hnorm_pos : ∀ y : O, 0 < ‖g y‖ ^ 2 := fun y ↦
    pow_pos (norm_pos_iff.mpr (L.cocycle_ne_zero i j y.1 y.2.2.1 y.2.2.2)) 2
  have hlog_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y : O ↦ (Real.log (‖g y‖ ^ 2) : ℂ)) :=
    Complex.ofRealCLM.contMDiff.comp
      (((contDiff_norm_sq ℝ (E := ℂ)).contMDiff.comp hgR).log fun y ↦ (hnorm_pos y).ne')
  have hlog_eq : restrictTypeForm hOj (logWeightForm h W j) =
      smoothZeroTypeForm (fun y : O ↦ (Real.log (‖g y‖ ^ 2) : ℂ)) hlog_sm +
        restrictTypeForm hOi (logWeightForm h W i) :=
    typeForm_ext fun y v ↦ by
      have hl : (restrictTypeForm hOj (logWeightForm h W j)).1.1 y v =
          (Real.log (h.weight j ⟨y.1, y.2.2.2⟩) : ℂ) :=
        (restrictTypeForm_apply hOj (logWeightForm h W j) y v).trans
          (logWeightForm_apply h W j (Opens.inclusion hOj y) v)
      have hr1 : (smoothZeroTypeForm (fun y : O ↦ (Real.log (‖g y‖ ^ 2) : ℂ)) hlog_sm).1.1 y v =
          (Real.log (‖g y‖ ^ 2) : ℂ) := smoothZeroTypeForm_apply _ hlog_sm y v
      have hr2 : (restrictTypeForm hOi (logWeightForm h W i)).1.1 y v =
          (Real.log (h.weight i ⟨y.1, y.2.2.1⟩) : ℂ) :=
        (restrictTypeForm_apply hOi (logWeightForm h W i) y v).trans
          (logWeightForm_apply h W i (Opens.inclusion hOi y) v)
      rw [hl, typeForm_add_apply, hr1, hr2, h.compat i j y.1 y.2.2.1 y.2.2.2,
        Real.log_mul (hnorm_pos y).ne' (h.weight_pos i ⟨y.1, y.2.2.1⟩).ne', Complex.ofReal_add]
  rw [connectionForm_def, connectionForm_def, ← delType_restrictTypeForm,
    ← delType_restrictTypeForm, hlog_eq, map_add,
    add_comm _ (delType 0 0 (restrictTypeForm hOi (logWeightForm h W i)))]
  congr 1
  refine typeForm_ext fun y v ↦ ?_
  have hv : v = ![v 0] := funext fun a ↦ by fin_cases a; rfl
  rw [hv, delType_apply, smulSmoothTypeForm_apply, delType_apply]
  exact del_ofReal_log_norm_sq_holomorphic g hg
    (fun z ↦ L.cocycle_ne_zero i j z.1 z.2.2.1 z.2.2.2) y (v 0)

namespace BundleDolbeaultForm

/-- **The Chern `(1, 0)`-differential `D'_L`** on smooth `L`-valued `(p, q)`-forms: locally
`(D'_L α)_i = ∂ α_i + (∂ log h_i) ∧ α_i`. -/
def delBundle {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L)
    (W : Opens M) (p q : ℕ) :
    BundleDolbeaultForm L W p q →ₗ[ℂ] BundleDolbeaultForm L W (p + 1) q where
  toFun α :=
    ⟨fun i ↦ delType p q (α.localForm i) + wedgeOneZeroLeft (connectionForm h W i) (α.localForm i),
      fun i j x hxW hi hj v ↦ by
        let O : Opens M := W ⊓ (L.cover i ⊓ L.cover j)
        have hOi : O ≤ W ⊓ L.cover i := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
        have hOj : O ≤ W ⊓ L.cover j := fun _ hx ↦ ⟨hx.1, hx.2.2⟩
        let g : O → ℂ := fun y ↦ L.cocycle i j y.1
        have hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ g :=
          (L.holomorphic_cocycle i j).comp (contMDiff_inclusion inf_le_right)
        have hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g := by
          simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ
        have hginvC : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun y : O ↦ (g y)⁻¹) :=
          hg.inv₀ fun y ↦ L.cocycle_ne_zero i j y.1 y.2.2.1 y.2.2.2
        have hginv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y : O ↦ (g y)⁻¹) := by
          simpa only [modelWithCornersSelf_restrictScalars] using hginvC.restrictScalars ℝ
        have hα : restrictTypeForm hOi (α.localForm i) =
            smulSmoothTypeForm g hgR (restrictTypeForm hOj (α.localForm j)) :=
          typeForm_ext fun y w ↦ by
            rw [restrictTypeForm_apply, smulSmoothTypeForm_apply, restrictTypeForm_apply]
            exact α.compat i j y.1 y.2.1 y.2.2.1 y.2.2.2 w
        have hθi : restrictTypeForm hOi (connectionForm h W i) =
            restrictTypeForm hOj (connectionForm h W j) -
              smulSmoothTypeForm (fun y : O ↦ (g y)⁻¹) hginv
                (delType 0 0 (smoothZeroTypeForm g hgR)) :=
          eq_sub_of_add_eq (connectionForm_compat h W i j).symm
        have hcancel :
            smulSmoothTypeForm g hgR
              (wedgeOneZeroLeft
                (smulSmoothTypeForm (fun y : O ↦ (g y)⁻¹) hginv
                  (delType 0 0 (smoothZeroTypeForm g hgR)))
                (restrictTypeForm hOj (α.localForm j))) =
              wedgeOneZeroLeft (delType 0 0 (smoothZeroTypeForm g hgR))
                (restrictTypeForm hOj (α.localForm j)) := by
          rw [wedgeOneZeroLeft_smulSmoothTypeForm_left]
          exact typeForm_ext fun y w ↦ by
            rw [smulSmoothTypeForm_apply, smulSmoothTypeForm_apply, ← mul_assoc,
              mul_inv_cancel₀ (L.cocycle_ne_zero i j y.1 y.2.2.1 y.2.2.2), one_mul]
        have hres :
            restrictTypeForm hOi
                (delType p q (α.localForm i) +
                  wedgeOneZeroLeft (connectionForm h W i) (α.localForm i)) =
              smulSmoothTypeForm g hgR
                (restrictTypeForm hOj
                  (delType p q (α.localForm j) +
                    wedgeOneZeroLeft (connectionForm h W j) (α.localForm j))) := by
          rw [restrictTypeForm_add, restrictTypeForm_add, smulSmoothTypeForm_add,
            ← delType_restrictTypeForm, ← delType_restrictTypeForm,
            ← wedgeOneZeroLeft_restrictTypeForm, ← wedgeOneZeroLeft_restrictTypeForm, hα,
            delType_smulSmoothTypeForm, wedgeOneZeroLeft_smulSmoothTypeForm_right, hθi,
            wedgeOneZeroLeft_sub_left, smulSmoothTypeForm_sub, hcancel]
          abel
        have hpt := congrArg
          (fun (η : (ofComplexManifold E O).typeForms (F := ℂ) (p + 1) q) ↦
            η.1.1 ⟨x, hxW, hi, hj⟩ v) hres
        simpa only [restrictTypeForm_apply, smulSmoothTypeForm_apply] using hpt⟩
  map_add' α β := by
    ext i x v
    have hloc : delType p q (α.localForm i + β.localForm i) +
        wedgeOneZeroLeft (connectionForm h W i) (α.localForm i + β.localForm i) =
      (delType p q (α.localForm i) + wedgeOneZeroLeft (connectionForm h W i) (α.localForm i)) +
      (delType p q (β.localForm i) + wedgeOneZeroLeft (connectionForm h W i) (β.localForm i)) := by
      rw [map_add, wedgeOneZeroLeft_add_right]; abel
    exact congrArg
      (fun (η : (ofComplexManifold E (W ⊓ L.cover i : Opens M)).typeForms (F := ℂ) (p + 1) q) ↦
        η.1.1 x v) hloc
  map_smul' c α := by
    simp only [RingHom.id_apply]
    ext i x v
    have hloc : delType p q (c • α.localForm i) +
        wedgeOneZeroLeft (connectionForm h W i) (c • α.localForm i) =
      c • (delType p q (α.localForm i) +
        wedgeOneZeroLeft (connectionForm h W i) (α.localForm i)) := by
      rw [map_smul, wedgeOneZeroLeft_smul_right, smul_add]
    exact congrArg
      (fun (η : (ofComplexManifold E (W ⊓ L.cover i : Opens M)).typeForms (F := ℂ) (p + 1) q) ↦
        η.1.1 x v) hloc

/-- Local formula for `delBundle h W p q α` on `W ⊓ L.cover i`. -/
@[simp] theorem delBundle_localForm {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L)
    (W : Opens M) (p q : ℕ) (α : BundleDolbeaultForm L W p q) (i : L.ι) :
    (delBundle h W p q α).localForm i =
      delType p q (α.localForm i) + wedgeOneZeroLeft (connectionForm h W i) (α.localForm i) := rfl

/-- `delBundle` commutes with restriction to smaller open subsets. -/
theorem delBundle_restrict {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L)
    {V W : Opens M} (hVW : V ≤ W) (p q : ℕ) (α : BundleDolbeaultForm L W p q) :
    delBundle h V p q (restrict hVW p q α) = restrict hVW (p + 1) q (delBundle h W p q α) := by
  ext i x v
  have hloc : (delBundle h V p q (restrict hVW p q α)).localForm i =
      restrictTypeForm (inf_le_inf_right (L.cover i) hVW) ((delBundle h W p q α).localForm i) := by
    rw [delBundle_localForm, delBundle_localForm, restrictTypeForm_add,
      ← delType_restrictTypeForm, ← wedgeOneZeroLeft_restrictTypeForm,
      connectionForm_restrict h hVW i]; rfl
  exact congrArg
    (fun (η : (ofComplexManifold E (V ⊓ L.cover i : Opens M)).typeForms (F := ℂ) (p + 1) q) ↦
      η.1.1 x v) hloc

private theorem wedgeC_one_self {U : Opens M} (θ : SmoothForm 𝓘(ℝ, E) U ℂ 1) :
    wedgeC θ θ = 0 := by
  apply Subtype.ext; funext x; apply ContinuousAlternatingMap.ext; intro v
  have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hv, wedgeC_def, SmoothForm.wedgeWith_apply_one_one]; simp [mul_comm]

private theorem delType_delType {U : Opens M} {p q : ℕ}
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    delType (p + 1) q (delType p q φ) = 0 :=
  typeForm_ext' fun x v ↦ by
    rw [delType_apply']
    have hc : (ofComplexManifold E U).del (delType p q φ).1 = 0 := by
      change (ofComplexManifold E U).del
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n) _
          ((ofComplexManifold E U).del φ.1)) = 0
      rw [del_cast, del_del_ofComplexManifold φ.1, map_zero]
    rw [hc]; rfl

private theorem delType_wedgeOneZeroLeft_of_del_zero {U : Opens M} {p q : ℕ}
    (θ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (hdθ : (ofComplexManifold E U).del θ.1 = 0)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    delType (p + 1) q (wedgeOneZeroLeft θ φ) = -wedgeOneZeroLeft θ (delType p q φ) :=
  typeForm_ext' fun x v ↦ by
    have hdel : (ofComplexManifold E U).del (wedgeOneZeroLeft θ φ).1 =
        (-1 : ℝ) ^ (1 + 0) •
          LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
            (show (1 + 0) + (p + q + 1) = ((p + 1) + q) + 1 by omega)
            (SmoothForm.wedgeWith mulℂ θ.1 ((ofComplexManifold E U).del φ.1)) := by
      change (ofComplexManifold E U).del
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n) _
          (SmoothForm.wedgeWith mulℂ θ.1 φ.1)) = _
      rw [del_cast, del_wedgeC_of_isOfType (((ofComplexManifold E U).mem_typeForms 1 0 _).mp θ.2)
          (((ofComplexManifold E U).mem_typeForms p q _).mp φ.2),
        hdθ, map_zero, LinearMap.zero_apply, map_zero, zero_add, LinearEquiv.map_smul]; rfl
    rw [delType_apply', hdel, smoothForm_rsmul_apply, SmoothForm.cast_apply, pow_one, neg_smul,
      one_smul]
    change _ = -(wedgeOneZeroLeft θ (delType p q φ)).1.1 x v
    rw [wedgeOneZeroLeft_apply']
    congr 1; rw [wedgeC_def, SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply]
    congr 1
    · rw [show p + q + 1 = (p + 1) + q by omega]
    · refine Fintype.sum_equiv (finCongr (show (1 + 0) + (p + q + 1) = (1 + 0) + ((p + 1) + q)
        by omega)).permCongr _ _ fun σ ↦ ?_
      simp only [Equiv.Perm.sign_permCongr]
      refine congrArg (Equiv.Perm.sign σ • ·) <| congrArg₂ (fun a b ↦ mulℂ a b) ?_ ?_
      · congr 1
      · rw [delType_apply']; congr 1

private theorem wedgeOneZeroLeft_self_zero {U : Opens M} {p q : ℕ}
    (θ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    wedgeOneZeroLeft θ (wedgeOneZeroLeft θ φ) = 0 :=
  typeForm_ext' fun x v ↦ by
    rw [wedgeOneZeroLeft_apply', wedgeC_def]
    have hassoc := SmoothForm.wedgeWith_assoc_apply mulℂ mulℂ mulℂ mulℂ
      (fun a b c ↦ mul_assoc a b c) θ.1 θ.1 φ.1 x
      (v ∘ Fin.cast (show (1 + 0) + (1 + 0) + (p + q) = (p + 1 + 1) + q by omega))
    have hzero : SmoothForm.wedgeWith mulℂ θ.1 θ.1 = 0 := wedgeC_one_self θ.1
    rw [hzero, map_zero, LinearMap.zero_apply] at hassoc
    have hrhs : (SmoothForm.wedgeWith mulℂ θ.1 (wedgeOneZeroLeft θ φ).1).1 x
        (v ∘ Fin.cast (show (1 + 0) + ((p + 1) + q) = (p + 1 + 1) + q by omega)) =
        (SmoothForm.wedgeWith mulℂ θ.1 (SmoothForm.wedgeWith mulℂ θ.1 φ.1)).1 x
          ((v ∘ Fin.cast (show (1 + 0) + (1 + 0) + (p + q) = (p + 1 + 1) + q by omega)) ∘
            Fin.cast (Nat.add_assoc (1 + 0) (1 + 0) (p + q)).symm) := by
      rw [SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply]
      congr 1
      · rw [show (p + 1) + q = (1 + 0) + (p + q) by omega]
      · refine Fintype.sum_equiv (finCongr (show (1 + 0) + ((p + 1) + q) =
            (1 + 0) + ((1 + 0) + (p + q)) by omega)).permCongr _ _ fun σ ↦ ?_
        simp only [Equiv.Perm.sign_permCongr]
        refine congrArg (Equiv.Perm.sign σ • ·) <| congrArg₂ (fun a b ↦ mulℂ a b) ?_ ?_
        · congr 1
        · rw [wedgeOneZeroLeft_apply', wedgeC_def]; congr 1
    rw [hrhs, ← hassoc]; rfl

private theorem delType_add_wedge_sq {U : Opens M} {p q : ℕ}
    (θ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (hdθ : (ofComplexManifold E U).del θ.1 = 0)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    delType (p + 1) q (delType p q φ + wedgeOneZeroLeft θ φ) +
        wedgeOneZeroLeft θ (delType p q φ + wedgeOneZeroLeft θ φ) = 0 := by
  rw [map_add, wedgeOneZeroLeft_add_right, delType_delType,
    delType_wedgeOneZeroLeft_of_del_zero θ hdθ φ, wedgeOneZeroLeft_self_zero, zero_add, add_zero,
    neg_add_cancel]

/-- **`D'_L ∘ D'_L = 0`**: the Chern `(1, 0)`-differential squares to zero. -/
@[simp] theorem delBundle_delBundle {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L)
    (W : Opens M) (p q : ℕ) (α : BundleDolbeaultForm L W p q) :
    delBundle h W (p + 1) q (delBundle h W p q α) = 0 := by
  ext i x v
  exact congrArg
    (fun (η : (ofComplexManifold E (W ⊓ L.cover i : Opens M)).typeForms (F := ℂ)
        (p + 1 + 1) q) ↦ η.1.1 x v)
    (delType_add_wedge_sq (connectionForm h W i)
      (del_del_ofComplexManifold (logWeightForm h W i).1) (α.localForm i))

end BundleDolbeaultForm

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- A global holomorphic section is real-smooth on every open `W ⊓ L.cover i`. -/
theorem HolomorphicSection.smooth_real {L : HolomorphicLineBundle E M}
    (s : HolomorphicSection L) (W : Opens M) (i : L.ι) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (s.sec i ∘ Opens.inclusion (inf_le_right : W ⊓ L.cover i ≤ L.cover i)) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    ((s.holomorphic i).comp (contMDiff_inclusion inf_le_right)).restrictScalars ℝ

/-- View a global holomorphic section `s : HolomorphicSection L` as a smooth `L`-valued
`(0, 0)`-form on any open subset `W`. -/
def HolomorphicSection.toBundleForm {L : HolomorphicLineBundle E M}
    (s : HolomorphicSection L) (W : Opens M) : BundleDolbeaultForm L W 0 0 :=
  ⟨fun i ↦ smoothZeroTypeForm
      (s.sec i ∘ Opens.inclusion inf_le_right) (s.smooth_real W i),
    fun i j x hxW hi hj v ↦
      (smoothZeroTypeForm_apply _ (s.smooth_real W i) ⟨x, hxW, hi⟩ v).trans <|
        (s.compat i j x hi hj).trans <|
          congrArg (L.cocycle i j x * ·)
            (smoothZeroTypeForm_apply _ (s.smooth_real W j) ⟨x, hxW, hj⟩ v).symm⟩

/-- Pointwise evaluation of `HolomorphicSection.toBundleForm`. -/
@[simp] theorem HolomorphicSection.toBundleForm_apply {L : HolomorphicLineBundle E M}
    (s : HolomorphicSection L) (W : Opens M) (i : L.ι) (x : (W ⊓ L.cover i : Opens M))
    (v : Fin 0 → E) :
    ((s.toBundleForm W).localForm i).1.1 x v = s.sec i ⟨x.1, x.2.2⟩ :=
  smoothZeroTypeForm_apply _ (s.smooth_real W i) x v

/-- Global holomorphic sections are `∂̄_L`-closed as `(0, 0)`-forms. -/
@[simp] theorem delBarBundle_toBundleForm {L : HolomorphicLineBundle E M}
    (s : HolomorphicSection L) (W : Opens M) :
    BundleDolbeaultForm.delBarBundle L W 0 0 (s.toBundleForm W) = 0 := by
  ext i x v
  rw [BundleDolbeaultForm.delBarBundle_localForm, coe_delBarType]
  have hhol : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (fun y : (W ⊓ L.cover i : Opens M) ↦
      ((s.toBundleForm W).localForm i).1.1 y 0) := by
    have hfun : (fun y : (W ⊓ L.cover i : Opens M) ↦
        ((s.toBundleForm W).localForm i).1.1 y 0) =
        fun y : (W ⊓ L.cover i : Opens M) ↦ s.sec i (Opens.inclusion inf_le_right y) :=
      funext fun y ↦ s.toBundleForm_apply W i y 0
    rw [hfun]
    exact ((s.holomorphic i).comp (contMDiff_inclusion inf_le_right)).mdifferentiable (by simp)
  have h0 : (ofComplexManifold E (W ⊓ L.cover i : Opens M)).delBar
      ((s.toBundleForm W).localForm i).1 = 0 :=
    (delBar_ofComplexManifold_eq_zero_iff _).mpr hhol
  rw [h0]; rfl

namespace BundleDolbeaultForm

/-- Overlap scaling helper for `wedgeOneZeroLeft`. -/
theorem wedgeOneZeroLeft_compat_eval {U V : Opens M} {p q : ℕ}
    (θ₁ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (φ₁ : (ofComplexManifold E U).typeForms (F := ℂ) p q)
    (θ₂ : (ofComplexManifold E V).typeForms (F := ℂ) 1 0)
    (φ₂ : (ofComplexManifold E V).typeForms (F := ℂ) p q)
    (x : U) (y : V) (c₁ c₂ : ℂ) (v : Fin ((p + 1) + q) → E)
    (hθ : ∀ w : Fin (1 + 0) → E, θ₁.1.1 x w = c₁ * θ₂.1.1 y w)
    (hφ : ∀ w : Fin (p + q) → E, φ₁.1.1 x w = c₂ * φ₂.1.1 y w) :
    (wedgeOneZeroLeft θ₁ φ₁).1.1 x v = (c₁ * c₂) * (wedgeOneZeroLeft θ₂ φ₂).1.1 y v := by
  rw [wedgeOneZeroLeft_apply, wedgeOneZeroLeft_apply, wedgeC_def, wedgeC_def,
    SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply]
  have h1 : ∀ (u : ℤˣ) (z : ℂ), u • z = (u : ℂ) * z := fun u z ↦ by
    rw [Units.smul_def, zsmul_eq_mul]
  have hring : ∀ (A B u w : ℂ), A * (B * ((c₁ * u) * (c₂ * w))) =
      c₁ * c₂ * (A * (B * (u * w))) := fun _ _ _ _ ↦ by ring
  simp only [mulℂ_apply, Complex.real_smul, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hθ' := hθ (fun i ↦ (v ∘ Fin.cast (show (1 + 0) + (p + q) = (p + 1) + q by omega))
    (σ (Fin.castAdd (p + q) i)))
  have hφ' := hφ (fun j ↦ (v ∘ Fin.cast (show (1 + 0) + (p + q) = (p + 1) + q by omega))
    (σ (Fin.natAdd (1 + 0) j)))
  exact (congrArg (fun z ↦ (((Nat.factorial (1 + 0) * Nat.factorial (p + q) : ℝ)⁻¹ : ℝ) : ℂ) *
    (((Equiv.Perm.sign σ : ℤ) : ℂ) * z)) (congrArg₂ (· * ·) hθ' hφ')).trans (hring _ _ _ _)

/-- Wedge product of an `L₂`-valued `(1, 0)`-form with an `L₁`-valued `(p, q)`-form, landing in
`(L₁ ⊗ L₂)`-valued `(p + 1, q)`-forms. -/
def wedgeOneZeroTensor {L₁ L₂ : HolomorphicLineBundle E M} {W : Opens M} {p q : ℕ}
    (β : BundleDolbeaultForm L₂ W 1 0) (α : BundleDolbeaultForm L₁ W p q) :
    BundleDolbeaultForm (L₁.tensor L₂) W (p + 1) q :=
  ⟨fun r ↦
    wedgeOneZeroLeft
      (restrictTypeForm (show W ⊓ (L₁.tensor L₂).cover r ≤ W ⊓ L₂.cover r.2
        from fun _ hx ↦ ⟨hx.1, hx.2.2⟩) (β.localForm r.2))
      (restrictTypeForm (show W ⊓ (L₁.tensor L₂).cover r ≤ W ⊓ L₁.cover r.1
        from fun _ hx ↦ ⟨hx.1, hx.2.1⟩) (α.localForm r.1)),
    fun r s x hxW hr hs v ↦ by
      have h1r : W ⊓ (L₁.tensor L₂).cover r ≤ W ⊓ L₁.cover r.1 := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
      have h2r : W ⊓ (L₁.tensor L₂).cover r ≤ W ⊓ L₂.cover r.2 := fun _ hx ↦ ⟨hx.1, hx.2.2⟩
      have h1s : W ⊓ (L₁.tensor L₂).cover s ≤ W ⊓ L₁.cover s.1 := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
      have h2s : W ⊓ (L₁.tensor L₂).cover s ≤ W ⊓ L₂.cover s.2 := fun _ hx ↦ ⟨hx.1, hx.2.2⟩
      change (wedgeOneZeroLeft (restrictTypeForm h2r (β.localForm r.2))
          (restrictTypeForm h1r (α.localForm r.1))).1.1 ⟨x, hxW, hr⟩ v =
        (L₁.cocycle r.1 s.1 x * L₂.cocycle r.2 s.2 x) *
          (wedgeOneZeroLeft (restrictTypeForm h2s (β.localForm s.2))
            (restrictTypeForm h1s (α.localForm s.1))).1.1 ⟨x, hxW, hs⟩ v
      rw [mul_comm (L₁.cocycle r.1 s.1 x) (L₂.cocycle r.2 s.2 x)]
      exact wedgeOneZeroLeft_compat_eval
        (restrictTypeForm h2r (β.localForm r.2)) (restrictTypeForm h1r (α.localForm r.1))
        (restrictTypeForm h2s (β.localForm s.2)) (restrictTypeForm h1s (α.localForm s.1))
        ⟨x, hxW, hr⟩ ⟨x, hxW, hs⟩ (L₂.cocycle r.2 s.2 x) (L₁.cocycle r.1 s.1 x) v
        (fun w ↦ by
          rw [restrictTypeForm_apply, restrictTypeForm_apply]; exact β.compat _ _ x hxW hr.2 hs.2 w)
        (fun w ↦ by
        rw [restrictTypeForm_apply, restrictTypeForm_apply]; exact α.compat _ _ x hxW hr.1 hs.1 w)⟩

/-- Local formula for `wedgeOneZeroTensor`. -/
@[simp] theorem wedgeOneZeroTensor_localForm {L₁ L₂ : HolomorphicLineBundle E M} {W : Opens M}
    {p q : ℕ} (β : BundleDolbeaultForm L₂ W 1 0) (α : BundleDolbeaultForm L₁ W p q)
    (r : L₁.ι × L₂.ι) :
    (wedgeOneZeroTensor β α).localForm r =
      wedgeOneZeroLeft
        (restrictTypeForm (show W ⊓ (L₁.tensor L₂).cover r ≤ W ⊓ L₂.cover r.2
          from fun _ hx ↦ ⟨hx.1, hx.2.2⟩) (β.localForm r.2))
        (restrictTypeForm (show W ⊓ (L₁.tensor L₂).cover r ≤ W ⊓ L₁.cover r.1
          from fun _ hx ↦ ⟨hx.1, hx.2.1⟩) (α.localForm r.1)) := rfl

/-- Wedge product of an `L^{⊗ m}`-valued `(1, 0)`-form with an `L`-valued `(p, q)`-form, landing
in `L^{⊗ (m + 1)}`-valued `(p + 1, q)`-forms. -/
def wedgeOneZeroNpow {L : HolomorphicLineBundle E M} {m : ℕ} {W : Opens M} {p q : ℕ}
    (β : BundleDolbeaultForm (L.npow m) W 1 0) (α : BundleDolbeaultForm L W p q) :
    BundleDolbeaultForm (L.npow (m + 1)) W (p + 1) q :=
  ⟨fun i ↦
    let im : (L.npow m).ι := i; let i0 : L.ι := i
    wedgeOneZeroLeft
      (restrictTypeForm (show W ⊓ (L.npow (m + 1)).cover i ≤ W ⊓ (L.npow m).cover im
        from fun _ hx ↦ hx) (β.localForm im))
      (restrictTypeForm (show W ⊓ (L.npow (m + 1)).cover i ≤ W ⊓ L.cover i0
        from fun _ hx ↦ hx) (α.localForm i0)),
    fun i j x hxW hi hj v ↦ by
      let im : (L.npow m).ι := i; let i0 : L.ι := i
      let jm : (L.npow m).ι := j; let j0 : L.ι := j
      have h1i : W ⊓ (L.npow (m + 1)).cover i ≤ W ⊓ L.cover i0 := fun _ hx ↦ hx
      have h2i : W ⊓ (L.npow (m + 1)).cover i ≤ W ⊓ (L.npow m).cover im := fun _ hx ↦ hx
      have h1j : W ⊓ (L.npow (m + 1)).cover j ≤ W ⊓ L.cover j0 := fun _ hx ↦ hx
      have h2j : W ⊓ (L.npow (m + 1)).cover j ≤ W ⊓ (L.npow m).cover jm := fun _ hx ↦ hx
      change (wedgeOneZeroLeft (restrictTypeForm h2i (β.localForm im))
          (restrictTypeForm h1i (α.localForm i0))).1.1 ⟨x, hxW, hi⟩ v =
        L.cocycle i0 j0 x ^ (m + 1) *
          (wedgeOneZeroLeft (restrictTypeForm h2j (β.localForm jm))
            (restrictTypeForm h1j (α.localForm j0))).1.1 ⟨x, hxW, hj⟩ v
      rw [pow_succ]
      exact wedgeOneZeroLeft_compat_eval
        (restrictTypeForm h2i (β.localForm im)) (restrictTypeForm h1i (α.localForm i0))
        (restrictTypeForm h2j (β.localForm jm)) (restrictTypeForm h1j (α.localForm j0))
        ⟨x, hxW, hi⟩ ⟨x, hxW, hj⟩ (L.cocycle i0 j0 x ^ m) (L.cocycle i0 j0 x) v
        (fun w ↦ by
          rw [restrictTypeForm_apply, restrictTypeForm_apply]; exact β.compat im jm x hxW hi hj w)
        (fun w ↦ by
          rw [restrictTypeForm_apply, restrictTypeForm_apply]; exact α.compat i0 j0 x hxW hi hj w)⟩

/-- Local formula for `wedgeOneZeroNpow`. -/
theorem wedgeOneZeroNpow_localForm {L : HolomorphicLineBundle E M} {m : ℕ} {W : Opens M}
    {p q : ℕ} (β : BundleDolbeaultForm (L.npow m) W 1 0) (α : BundleDolbeaultForm L W p q)
    (i : (L.npow (m + 1)).ι) :
    let im : (L.npow m).ι := i; let i0 : L.ι := i
    (wedgeOneZeroNpow β α).localForm i =
      wedgeOneZeroLeft
        (restrictTypeForm (show W ⊓ (L.npow (m + 1)).cover i ≤ W ⊓ (L.npow m).cover im
          from fun _ hx ↦ hx) (β.localForm im))
        (restrictTypeForm (show W ⊓ (L.npow (m + 1)).cover i ≤ W ⊓ L.cover i0
          from fun _ hx ↦ hx) (α.localForm i0)) := rfl

/-- Addition of bundle Dolbeault forms acts componentwise on local forms. -/
@[simp] theorem add_localForm {L : HolomorphicLineBundle E M} {W : Opens M} {p q : ℕ}
    (α β : BundleDolbeaultForm L W p q) (i : L.ι) :
    (α + β).localForm i = α.localForm i + β.localForm i := rfl

/-- Additivity of the connection `(1, 0)`-form for tensor products of Hermitian metrics. -/
theorem connectionForm_tensor {L₁ L₂ : HolomorphicLineBundle E M}
    (h₁ : HermitianLineMetric L₁) (h₂ : HermitianLineMetric L₂) (W : Opens M) (r : L₁.ι × L₂.ι) :
    connectionForm (h₁.tensor h₂) W r =
      restrictTypeForm (show W ⊓ (L₁.tensor L₂).cover r ≤ W ⊓ L₁.cover r.1
          from fun _ hx ↦ ⟨hx.1, hx.2.1⟩) (connectionForm h₁ W r.1) +
        restrictTypeForm (show W ⊓ (L₁.tensor L₂).cover r ≤ W ⊓ L₂.cover r.2
          from fun _ hx ↦ ⟨hx.1, hx.2.2⟩) (connectionForm h₂ W r.2) := by
  have h1 : W ⊓ (L₁.tensor L₂).cover r ≤ W ⊓ L₁.cover r.1 := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  have h2 : W ⊓ (L₁.tensor L₂).cover r ≤ W ⊓ L₂.cover r.2 := fun _ hx ↦ ⟨hx.1, hx.2.2⟩
  change delType 0 0 (logWeightForm (h₁.tensor h₂) W r) =
    restrictTypeForm h1 (delType 0 0 (logWeightForm h₁ W r.1)) +
      restrictTypeForm h2 (delType 0 0 (logWeightForm h₂ W r.2))
  rw [← delType_restrictTypeForm h1, ← delType_restrictTypeForm h2, ← map_add]
  congr 1
  exact typeForm_ext fun x v ↦ by
    have hl := logWeightForm_apply (h₁.tensor h₂) W r x v
    rw [hl, typeForm_add_apply, restrictTypeForm_apply, restrictTypeForm_apply,
      logWeightForm_apply, logWeightForm_apply, HermitianLineMetric.tensor_weight,
      Real.log_mul (h₁.weight_pos r.1 ⟨x.1, x.2.2.1⟩).ne' (h₂.weight_pos r.2 ⟨x.1, x.2.2.2⟩).ne',
      Complex.ofReal_add]

/-- Scaling of the connection `(1, 0)`-form for tensor powers of Hermitian metrics. -/
theorem connectionForm_npow {L : HolomorphicLineBundle E M}
    (h : HermitianLineMetric L) (m : ℕ) (W : Opens M) (i : L.ι) :
    connectionForm (h.npow m) W i = (m : ℂ) • connectionForm h W i := by
  change delType 0 0 (logWeightForm (h.npow m) W i) = (m : ℂ) • delType 0 0 (logWeightForm h W i)
  rw [← map_smul]; congr 1
  exact typeForm_ext fun x v ↦ by
    have hl := logWeightForm_apply (h.npow m) W i x v
    have hr := logWeightForm_apply h W i x v
    change (logWeightForm (h.npow m) W i).1.1 x v = (m : ℂ) * (logWeightForm h W i).1.1 x v
    rw [hl, hr]
    change (Real.log (h.weight i ⟨x.1, x.2.2⟩ ^ m) : ℂ) =
      (m : ℂ) * (Real.log (h.weight i ⟨x.1, x.2.2⟩) : ℂ)
    rw [Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- Negation of the connection `(1, 0)`-form for dual Hermitian metrics. -/
theorem connectionForm_dual {L : HolomorphicLineBundle E M}
    (h : HermitianLineMetric L) (W : Opens M) (i : L.ι) :
    connectionForm h.dual W i = -connectionForm h W i := by
  change delType 0 0 (logWeightForm h.dual W i) = -delType 0 0 (logWeightForm h W i)
  rw [← map_neg]; congr 1
  exact typeForm_ext fun x v ↦ by
    have hl := logWeightForm_apply h.dual W i x v
    have hr := logWeightForm_apply h W i x v
    change (logWeightForm h.dual W i).1.1 x v = -(logWeightForm h W i).1.1 x v
    rw [hl, hr]
    change (Real.log ((h.weight i ⟨x.1, x.2.2⟩)⁻¹) : ℂ) =
      -(Real.log (h.weight i ⟨x.1, x.2.2⟩) : ℂ)
    rw [Real.log_inv, Complex.ofReal_neg]

private theorem wedgeOneZeroLeft_zeroTypeForm {U : Opens M}
    (θ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0) (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) :
    wedgeOneZeroLeft θ (smoothZeroTypeForm g hg) = smulSmoothTypeForm g hg θ :=
  typeForm_ext' fun y w ↦ by
    rw [wedgeOneZeroLeft_apply', smulSmoothTypeForm_apply', wedgeC_def,
      SmoothForm.wedgeWith_apply_zero_right]
    simp only [mulℂ_apply, smoothZeroTypeForm_coe, smoothZeroForm_apply', mul_comm]
    congr 2

private theorem delType_add_wedge_smul {U : Opens M} {p q : ℕ}
    (g : U → ℂ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (θ₁ θ₂ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    delType p q (smulSmoothTypeForm g hg φ) +
        wedgeOneZeroLeft (θ₁ + θ₂) (smulSmoothTypeForm g hg φ) =
      wedgeOneZeroLeft
          (delType 0 0 (smoothZeroTypeForm g hg) +
            wedgeOneZeroLeft θ₂ (smoothZeroTypeForm g hg)) φ +
        smulSmoothTypeForm g hg (delType p q φ + wedgeOneZeroLeft θ₁ φ) := by
  rw [delType_smulSmoothTypeForm, wedgeOneZeroLeft_add_left,
    wedgeOneZeroLeft_smulSmoothTypeForm_right, wedgeOneZeroLeft_smulSmoothTypeForm_right,
    wedgeOneZeroLeft_zeroTypeForm, wedgeOneZeroLeft_add_left,
    wedgeOneZeroLeft_smulSmoothTypeForm_left, smulSmoothTypeForm_add]
  abel

private theorem delType_add_wedge_congr {U : Opens M} {p q : ℕ}
    {θ₁ θ₂ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0}
    {φ₁ φ₂ : (ofComplexManifold E U).typeForms (F := ℂ) p q}
    (hθ : θ₁ = θ₂) (hφ : φ₁ = φ₂) :
    delType p q φ₁ + wedgeOneZeroLeft θ₁ φ₁ = delType p q φ₂ + wedgeOneZeroLeft θ₂ φ₂ := by
  rw [hθ, hφ]

/-- **Leibniz rule for `delBundle` under `mulSectionHom`**:
`D'_{L₁ ⊗ L₂}(s · α) = (D'_{L₂} s) ∧ α + s · (D'_{L₁} α)`. -/
theorem delBundle_mulSectionHom {L₁ L₂ : HolomorphicLineBundle E M}
    (h₁ : HermitianLineMetric L₁) (h₂ : HermitianLineMetric L₂)
    (s : HolomorphicSection L₂) (W : Opens M) (p q : ℕ)
    (α : BundleDolbeaultForm L₁ W p q) :
    delBundle (h₁.tensor h₂) W p q
        (mapHom (HolomorphicLineBundleHom.mulSectionHom L₁ L₂ s) W p q α) =
      wedgeOneZeroTensor (delBundle h₂ W 0 0 (s.toBundleForm W)) α +
        mapHom (HolomorphicLineBundleHom.mulSectionHom L₁ L₂ s) W (p + 1) q
          (delBundle h₁ W p q α) := by
  apply BundleDolbeaultForm.ext; intro r x v
  let r' : L₁.ι × L₂.ι := r
  have h1 : W ⊓ (L₁.tensor L₂).cover r ≤ W ⊓ L₁.cover r'.1 := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  have h2 : W ⊓ (L₁.tensor L₂).cover r ≤ W ⊓ L₂.cover r'.2 := fun _ hx ↦ ⟨hx.1, hx.2.2⟩
  have h2' : W ⊓ (L₁.tensor L₂).cover r ≤ L₂.cover r'.2 := fun _ hx ↦ hx.2.2
  let g : (W ⊓ (L₁.tensor L₂).cover r : Opens M) → ℂ := s.sec r'.2 ∘ Opens.inclusion h2'
  have hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g := by
    simpa only [g, modelWithCornersSelf_restrictScalars] using
      ((s.holomorphic r'.2).comp (contMDiff_inclusion h2')).restrictScalars ℝ
  have hmap_eq : ∀ {p' q' : ℕ} (β : BundleDolbeaultForm L₁ W p' q'),
      (mapHom (HolomorphicLineBundleHom.mulSectionHom L₁ L₂ s) W p' q' β).localForm r =
        smulSmoothTypeForm g hgR (restrictTypeForm h1 (β.localForm r'.1)) :=
    fun β ↦ typeForm_ext fun y w ↦ by
      have hm := mapHom_apply_of_mem (HolomorphicLineBundleHom.mulSectionHom L₁ L₂ s) W _ _ β
        r r'.1 y y.2.2.1 w
      have hmap : (HolomorphicLineBundleHom.mulSectionHom L₁ L₂ s).map r' r'.1 y.1 = g y := by
        rw [HolomorphicLineBundleHom.mulSectionHom_map, L₁.cocycle_self r'.1 y.1 y.2.2.1, one_mul,
          s.eval_of_mem r'.2 y.2.2.2]; rfl
      exact (hm.trans (congrArg (· * _) hmap)).trans <|
        (congrArg (g y * ·) (restrictTypeForm_apply h1 (β.localForm r'.1) y w).symm).trans
          (smulSmoothTypeForm_apply g hgR (restrictTypeForm h1 (β.localForm r'.1)) y w).symm
  have hs_res : restrictTypeForm h2 ((s.toBundleForm W).localForm r'.2) =
      smoothZeroTypeForm g hgR :=
    typeForm_ext fun y w ↦ by
      rw [restrictTypeForm_apply, s.toBundleForm_apply, smoothZeroTypeForm_coe,
        smoothZeroForm_apply]; rfl
  let θ₁ := restrictTypeForm h1 (connectionForm h₁ W r'.1)
  let θ₂ := restrictTypeForm h2 (connectionForm h₂ W r'.2)
  have hconn : connectionForm (h₁.tensor h₂) W r = θ₁ + θ₂ :=
    connectionForm_tensor h₁ h₂ W r'
  have hleft : (delBundle (h₁.tensor h₂) W p q
        (mapHom (HolomorphicLineBundleHom.mulSectionHom L₁ L₂ s) W p q α)).localForm r =
      delType p q (smulSmoothTypeForm g hgR (restrictTypeForm h1 (α.localForm r'.1))) +
        wedgeOneZeroLeft (θ₁ + θ₂)
          (smulSmoothTypeForm g hgR (restrictTypeForm h1 (α.localForm r'.1))) :=
    (delBundle_localForm (h₁.tensor h₂) W p q _ r).trans (delType_add_wedge_congr hconn (hmap_eq α))
  have hright1 : (wedgeOneZeroTensor (delBundle h₂ W 0 0 (s.toBundleForm W)) α).localForm r =
      wedgeOneZeroLeft (delType 0 0 (smoothZeroTypeForm g hgR) +
          wedgeOneZeroLeft θ₂ (smoothZeroTypeForm g hgR))
        (restrictTypeForm h1 (α.localForm r'.1)) := by
    refine (wedgeOneZeroTensor_localForm (delBundle h₂ W 0 0 (s.toBundleForm W)) α r').trans ?_
    rw [delBundle_localForm, restrictTypeForm_add, ← delType_restrictTypeForm h2,
      ← wedgeOneZeroLeft_restrictTypeForm h2, hs_res]
  have hright2 : (mapHom (HolomorphicLineBundleHom.mulSectionHom L₁ L₂ s) W (p + 1) q
        (delBundle h₁ W p q α)).localForm r =
      smulSmoothTypeForm g hgR (delType p q (restrictTypeForm h1 (α.localForm r'.1)) +
        wedgeOneZeroLeft θ₁ (restrictTypeForm h1 (α.localForm r'.1))) := by
    refine (hmap_eq (delBundle h₁ W p q α)).trans ?_
    rw [delBundle_localForm, restrictTypeForm_add, ← delType_restrictTypeForm h1,
      ← wedgeOneZeroLeft_restrictTypeForm h1]
  have hfinal := hleft.trans <|
    (delType_add_wedge_smul g hgR θ₁ θ₂ (restrictTypeForm h1 (α.localForm r'.1))).trans <|
      (congrArg₂ (· + ·) hright1.symm hright2.symm).trans (add_localForm _ _ r).symm
  exact congrArg
    (fun (η : (ofComplexManifold E (W ⊓ (L₁.tensor L₂).cover r : Opens M)).typeForms (F := ℂ)
        (p + 1) q) ↦ η.1.1 x v) hfinal

private theorem connectionForm_npow_succ {L : HolomorphicLineBundle E M}
    (h : HermitianLineMetric L) (m : ℕ) (W : Opens M) (i : (L.npow (m + 1)).ι) :
    let i0 : L.ι := i
    let im : (L.npow m).ι := i
    connectionForm (h.npow (m + 1)) W i =
      restrictTypeForm (show W ⊓ (L.npow (m + 1)).cover i ≤ W ⊓ L.cover i0 from fun _ hx ↦ hx)
          (connectionForm h W i0) +
        restrictTypeForm
          (show W ⊓ (L.npow (m + 1)).cover i ≤ W ⊓ (L.npow m).cover im from fun _ hx ↦ hx)
          (connectionForm (h.npow m) W im) := by
  intro i0 im
  have h1 : W ⊓ (L.npow (m + 1)).cover i ≤ W ⊓ L.cover i0 := fun _ hx ↦ hx
  have h2 : W ⊓ (L.npow (m + 1)).cover i ≤ W ⊓ (L.npow m).cover im := fun _ hx ↦ hx
  change delType 0 0 (logWeightForm (h.npow (m + 1)) W i) =
    restrictTypeForm h1 (delType 0 0 (logWeightForm h W i0)) +
      restrictTypeForm h2 (delType 0 0 (logWeightForm (h.npow m) W im))
  rw [← delType_restrictTypeForm h1, ← delType_restrictTypeForm h2, ← map_add]
  congr 1
  exact typeForm_ext fun y w ↦ by
    rw [logWeightForm_apply, typeForm_add_apply, restrictTypeForm_apply, restrictTypeForm_apply,
      logWeightForm_apply, logWeightForm_apply]
    change (Real.log (h.weight i0 ⟨y.1, y.2.2⟩ ^ (m + 1)) : ℂ) =
      (Real.log (h.weight i0 ⟨y.1, y.2.2⟩) : ℂ) + (Real.log (h.weight i0 ⟨y.1, y.2.2⟩ ^ m) : ℂ)
    rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
    push_cast; ring

/-- **Leibniz rule for `delBundle` under `mulNpowSectionHom`**:
`D'_{L^{⊗(m+1)}}(s · α) = (D'_{L^{⊗m}} s) ∧ α + s · (D'_L α)`. -/
theorem delBundle_mulNpowSectionHom {L : HolomorphicLineBundle E M}
    (h : HermitianLineMetric L) (m : ℕ) (s : HolomorphicSection (L.npow m))
    (W : Opens M) (p q : ℕ) (α : BundleDolbeaultForm L W p q) :
    delBundle (h.npow (m + 1)) W p q
        (mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s) W p q α) =
      wedgeOneZeroNpow (delBundle (h.npow m) W 0 0 (s.toBundleForm W)) α +
        mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s) W (p + 1) q
          (delBundle h W p q α) := by
  apply BundleDolbeaultForm.ext; intro i x v
  let i0 : L.ι := i
  let im : (L.npow m).ι := i
  have h1 : W ⊓ (L.npow (m + 1)).cover i ≤ W ⊓ L.cover i0 := fun _ hx ↦ hx
  have h2 : W ⊓ (L.npow (m + 1)).cover i ≤ W ⊓ (L.npow m).cover im := fun _ hx ↦ hx
  have h2' : W ⊓ (L.npow (m + 1)).cover i ≤ (L.npow m).cover im := fun _ hx ↦ hx.2
  let g : (W ⊓ (L.npow (m + 1)).cover i : Opens M) → ℂ := s.sec im ∘ Opens.inclusion h2'
  have hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g := by
    simpa only [g, modelWithCornersSelf_restrictScalars] using
      ((s.holomorphic im).comp (contMDiff_inclusion h2')).restrictScalars ℝ
  have hmap_eq : ∀ {p' q' : ℕ} (β : BundleDolbeaultForm L W p' q'),
      (mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s) W p' q' β).localForm i =
        smulSmoothTypeForm g hgR (restrictTypeForm h1 (β.localForm i0)) :=
    fun β ↦ typeForm_ext fun y w ↦ by
      have hm := mapHom_apply_of_mem (HolomorphicLineBundleHom.mulNpowSectionHom L m s) W _ _ β
        i i0 y y.2.2 w
      have hmap : (HolomorphicLineBundleHom.mulNpowSectionHom L m s).map i0 i0 y.1 = g y := by
        rw [HolomorphicLineBundleHom.mulNpowSectionHom_map, L.cocycle_self i0 y.1 y.2.2, one_mul,
          s.eval_of_mem im y.2.2]; rfl
      exact (hm.trans (congrArg (· * _) hmap)).trans <|
        (congrArg (g y * ·) (restrictTypeForm_apply h1 (β.localForm i0) y w).symm).trans
          (smulSmoothTypeForm_apply g hgR (restrictTypeForm h1 (β.localForm i0)) y w).symm
  have hs_res : restrictTypeForm h2 ((s.toBundleForm W).localForm im) =
      smoothZeroTypeForm g hgR :=
    typeForm_ext fun y w ↦ by
      rw [restrictTypeForm_apply, s.toBundleForm_apply, smoothZeroTypeForm_apply]; rfl
  let θ₁ := restrictTypeForm h1 (connectionForm h W i0)
  let θ₂ := restrictTypeForm h2 (connectionForm (h.npow m) W im)
  have hleft : (delBundle (h.npow (m + 1)) W p q
        (mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s) W p q α)).localForm i =
      delType p q (smulSmoothTypeForm g hgR (restrictTypeForm h1 (α.localForm i0))) +
        wedgeOneZeroLeft (θ₁ + θ₂)
          (smulSmoothTypeForm g hgR (restrictTypeForm h1 (α.localForm i0))) :=
    (delBundle_localForm (h.npow (m + 1)) W p q _ i).trans
      (delType_add_wedge_congr (connectionForm_npow_succ h m W i) (hmap_eq α))
  have hs_del : restrictTypeForm h2
        ((delBundle (h.npow m) W 0 0 (s.toBundleForm W)).localForm im) =
      delType 0 0 (smoothZeroTypeForm g hgR) +
        wedgeOneZeroLeft θ₂ (smoothZeroTypeForm g hgR) := by
    rw [delBundle_localForm (h.npow m) W 0 0 (s.toBundleForm W) im, restrictTypeForm_add,
      ← delType_restrictTypeForm h2, ← wedgeOneZeroLeft_restrictTypeForm h2, hs_res]
  have hright1 : (wedgeOneZeroNpow (delBundle (h.npow m) W 0 0 (s.toBundleForm W)) α).localForm i =
      wedgeOneZeroLeft (delType 0 0 (smoothZeroTypeForm g hgR) +
          wedgeOneZeroLeft θ₂ (smoothZeroTypeForm g hgR))
        (restrictTypeForm h1 (α.localForm i0)) :=
    (wedgeOneZeroNpow_localForm (delBundle (h.npow m) W 0 0 (s.toBundleForm W)) α i).trans <|
      congrArg (fun η ↦ wedgeOneZeroLeft η (restrictTypeForm h1 (α.localForm i0))) hs_del
  have hright2 : (mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s) W (p + 1) q
        (delBundle h W p q α)).localForm i =
      smulSmoothTypeForm g hgR (delType p q (restrictTypeForm h1 (α.localForm i0)) +
        wedgeOneZeroLeft θ₁ (restrictTypeForm h1 (α.localForm i0))) := by
    refine (hmap_eq (delBundle h W p q α)).trans ?_
    rw [delBundle_localForm h W p q α i0, restrictTypeForm_add, ← delType_restrictTypeForm h1,
      ← wedgeOneZeroLeft_restrictTypeForm h1]
  have hfinal := hleft.trans <|
    (delType_add_wedge_smul g hgR θ₁ θ₂ (restrictTypeForm h1 (α.localForm i0))).trans <|
      (congrArg₂ (· + ·) hright1.symm hright2.symm).trans (add_localForm _ _ i).symm
  exact congrArg
    (fun (η : (ofComplexManifold E (W ⊓ (L.npow (m + 1)).cover i : Opens M)).typeForms (F := ℂ)
        (p + 1) q) ↦ η.1.1 x v) hfinal

end BundleDolbeaultForm

end ChernConnection

end AlgebraicGeometry.Kollar

end
