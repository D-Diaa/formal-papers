/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpSobolev.SphereVolume
public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Integral
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Sphere.Connected
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Bidaut-Véron–Véron Subcritical Semilinear Elliptic Rigidity on Round Spheres

Let `E` be a real inner product space of dimension `m + 1` with `m ≥ 2`, and let
`S = Metric.sphere (0 : E) 1` carry the unit round metric (`TauCeti.sphereRoundMetric`), with
Laplace–Beltrami operator `Δ = TauCeti.Manifold.laplaceBeltrami (𝓡 m)` (`Δ = div ∘ grad`) and
Riemannian volume measure `dV = riemannianVolume (𝓡 m) S`.

This module establishes the **Bidaut-Véron–Véron rigidity theorem** ([BVV91, Theorem 6.1]) for
strictly positive smooth solutions of the subcritical nonlinear elliptic equation
`-Δ u + s u = μ u ^ p` on `S^m`:

Whenever `m ≥ 2`, `1 < p`, `(m - 2) * p < m + 2`, `0 < s ≤ m / (p - 1)`, and `μ > 0`, every
smooth positive solution `u : S^m → ℝ` of `-Δ u + s * u = μ * u ^ p` is constant.

The proof is completely self-contained under standard Lean axioms via nonlinear power
transformation and the
integrated Bochner identity:
1. Rescale `u₁ = μ ^ (1 / (p - 1)) * u` so `-Δ u₁ + s * u₁ = u₁ ^ p`, and for any `β ≠ 0` set
   `v = u₁ ^ (1 / β) > 0` (`u₁ = v ^ β`), which satisfies
   `Δ v + (β - 1) * v⁻¹ * ‖∇v‖² = (s / β) * v - (1 / β) * v ^ r` with `r = 1 + β * (p - 1)`.
2. Testing this equation against `Δ v` and against `v⁻¹ * ‖∇v‖²` and forming `(1) + r * (2)`
   eliminates the nonlinear `v ^ (r - 1) * ‖∇v‖²` integral, leaving
   `∫ (Δ v)² + β * p * ∫ v⁻¹ * Δ v * ‖∇v‖² + (β - 1) * r * ∫ v⁻² * ‖∇v‖⁴ = (p - 1) * s * ∫ ‖∇v‖²`.
3. Combining the integrated Bochner formula on `S^m` (`Ric = (m - 1) g`) with the divergence
   identity `2 ∫ v⁻¹ Hess v(∇v, ∇v) = -∫ v⁻¹ Δ v ‖∇v‖² + ∫ v⁻² ‖∇v‖⁴` and completing the square
   between the traceless Hessian `H = Hess v - (Δ v / m) g` and the traceless rank-one gradient
   tensor `T = v⁻¹ (dv ⊗ dv - (‖∇v‖² / m) g)` at `t = -((m - 1) / (m + 2)) * β * p` cancels
   `∫ v⁻¹ Δ v ‖∇v‖²` identically, leaving a sum of nonnegative squares plus `C(β) ∫ v⁻² ‖∇v‖⁴ = 0`
   whose quadratic `C(β) = A β² + B β - 1` has strictly positive discriminant
   `B² + 4 A = (4 m p / (m + 2)²) * ((m + 2) - (m - 2) * p) > 0`.
4. Choosing `β ≠ 0` with `C(β) > 0` forces `∇v ≡ 0`, hence `v` and `u` are constant on `S^m`.

We also record the volume, integral, and Dirichlet-energy rescaling identities for
`WithMetric (sphereRoundMetricOfRadius r hr)` (`r > 0`) used to transfer the sharp subcritical
Sobolev inequality from `S^m(1)` to `S^m(r)`.

## Main declarations

* `TauCeti.Yamabe.bvv_rigidity_sphere`: Bidaut-Véron–Véron rigidity for positive smooth solutions
  of `-Δ u + s * u = μ * u ^ p` on `S^m` (`m ≥ 2`, `1 < p`, `(m - 2) * p < m + 2`,
  `0 < s ≤ m / (p - 1)`, `μ > 0`).
* `TauCeti.Yamabe.integral_sphereRoundMetricOfRadius`,
  `TauCeti.Yamabe.riemannianTotalVolume_sphereRoundMetricOfRadius`,
  `TauCeti.Yamabe.norm_sq_mgradient_sphereRoundMetricOfRadius`:
  conformal rescaling identities on `WithMetric (sphereRoundMetricOfRadius r hr)`.

## References

* M.-F. Bidaut-Véron and L. Véron, *Nonlinear elliptic equations on compact Riemannian manifolds
  and asymptotics of Emden equations*, Invent. Math. **106** (1991), no. 3, 489–539, Theorem 6.1.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold NNReal

namespace TauCeti.Yamabe

section RigidityHelpers

/-- Smoothness of `t ↦ t ^ q` on `(0, ∞)` for any real exponent `q`. -/
private theorem contDiffOn_rpow_Ioi (q : ℝ) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ t ^ q) (Ioi 0) :=
  fun _ ht ↦ (Real.contDiffAt_rpow_const_of_ne (ne_of_gt ht)).contDiffWithinAt

/-- First derivative of `t ↦ t ^ q` at `t > 0`. -/
private theorem deriv_rpow_of_pos {q t : ℝ} (ht : 0 < t) :
    deriv (fun x : ℝ ↦ x ^ q) t = q * t ^ (q - 1) :=
  (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).deriv

/-- Second derivative of `t ↦ t ^ q` at `t > 0`. -/
private theorem deriv_deriv_rpow_of_pos {q t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun x : ℝ ↦ x ^ q)) t = q * (q - 1) * t ^ (q - 2) := by
  have heq : deriv (fun x : ℝ ↦ x ^ q) =ᶠ[𝓝 t] fun x ↦ q * x ^ (q - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    exact deriv_rpow_of_pos hx
  rw [heq.deriv_eq]
  have hd := ((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl ht.ne')).const_mul q).deriv
  simpa only [sub_sub, one_add_one_eq_two, mul_assoc] using hd

/-- Algebraic choice of `β ≠ 0` making `A * β ^ 2 + B * β - 1 > 0` whenever `B ^ 2 + 4 * A > 0`
and `A < 0 → B ≠ 0`. -/
private theorem exists_ne_zero_quadratic_pos {A B : ℝ}
    (hdisc : 0 < B ^ 2 + 4 * A) (hB : A < 0 → B ≠ 0) :
    ∃ β : ℝ, β ≠ 0 ∧ 0 < A * β ^ 2 + B * β - 1 := by
  rcases lt_trichotomy A 0 with hAlt | rfl | hAgt
  · have hB0 : B ≠ 0 := hB hAlt
    refine ⟨-B / (2 * A), div_ne_zero (neg_ne_zero.mpr hB0) (mul_ne_zero two_ne_zero hAlt.ne), ?_⟩
    have hcalc : A * (-B / (2 * A)) ^ 2 + B * (-B / (2 * A)) - 1 =
        (B ^ 2 + 4 * A) / (-4 * A) := by
      have hA0 : A ≠ 0 := hAlt.ne
      field_simp [hA0]
      ring
    rw [hcalc]
    exact div_pos hdisc (by linarith)
  · have hB0 : B ≠ 0 := by
      intro h0
      rw [h0] at hdisc
      norm_num at hdisc
    refine ⟨2 / B, div_ne_zero two_ne_zero hB0, ?_⟩
    have hcalc : 0 * (2 / B) ^ 2 + B * (2 / B) - 1 = 1 := by
      field_simp [hB0]
      ring
    linarith
  · set β : ℝ := max 1 ((|B| + 1) / A) + 1
    have hβ1 : 1 < β := by
      have : 1 ≤ max 1 ((|B| + 1) / A) := le_max_left _ _
      linarith
    refine ⟨β, ( zero_lt_one.trans hβ1 ).ne', ?_⟩
    have hβA : (|B| + 1) / A < β := by
      have : (|B| + 1) / A ≤ max 1 ((|B| + 1) / A) := le_max_right _ _
      linarith
    have h1 : |B| + 1 < A * β := by rwa [div_lt_iff₀' hAgt] at hβA
    have hβpos : 0 < β := zero_lt_one.trans hβ1
    have h2 : (|B| + 1) * β < A * β ^ 2 := by
      nlinarith
    have hB_ge : -|B| * β ≤ B * β := by
      have := neg_abs_le B
      nlinarith
    nlinarith [abs_nonneg B]

/-- Discriminant positivity and `B ≠ 0` when `A < 0` in the Bidaut-Véron–Véron quadratic. -/
private theorem bvv_discriminant_pos {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 1 < p)
    (hsub : ((m : ℝ) - 2) * p < (m : ℝ) + 2) :
    let A : ℝ := (p - 1) - ((m : ℝ) - 1) ^ 2 / ((m : ℝ) + 2) ^ 2 * p ^ 2
    let B : ℝ := 2 * ((m : ℝ) + 2 - p) / ((m : ℝ) + 2)
    0 < B ^ 2 + 4 * A ∧ (A < 0 → B ≠ 0) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm_den : (0 : ℝ) < (m : ℝ) + 2 := by linarith
  have hp_pos : 0 < p := by linarith
  dsimp only
  constructor
  · have hid : (2 * ((m : ℝ) + 2 - p) / ((m : ℝ) + 2)) ^ 2 +
        4 * ((p - 1) - ((m : ℝ) - 1) ^ 2 / ((m : ℝ) + 2) ^ 2 * p ^ 2) =
        4 * (m : ℝ) * p * (((m : ℝ) + 2) - ((m : ℝ) - 2) * p) / ((m : ℝ) + 2) ^ 2 := by
      field_simp [hm_den.ne']
      ring
    rw [hid]
    have hdiff : 0 < ((m : ℝ) + 2) - ((m : ℝ) - 2) * p := sub_pos.mpr hsub
    positivity
  · intro hA hB0
    have hp_eq : p = (m : ℝ) + 2 := by
      rw [div_eq_zero_iff] at hB0
      rcases hB0 with hnum | hden
      · linarith
      · linarith
    rcases eq_or_lt_of_le hm with rfl | hm3
    · rw [hp_eq] at hA
      norm_num at hA
    · have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      rw [hp_eq] at hsub
      nlinarith

/-- Pointwise algebraic identity completing the square between the traceless Hessian
`H_{ij} = Hess v(b_i, b_j) - (Δ v / m) δ_{ij}` and the traceless gradient tensor
`T_{ij} = v⁻¹ (⟪∇v, b_i⟫ ⟪∇v, b_j⟫ - (‖∇v‖² / m) δ_{ij})` in any orthonormal basis `b`. -/
private theorem sum_traceless_hessian_add_smul_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    [Fact (finrank ℝ E = m + 1)] (hm : 2 ≤ m) {ι : Type*} [Fintype ι]
    {v : sphere (0 : E) 1 → ℝ} (hv_pos : ∀ x, 0 < v x)
    (x : sphere (0 : E) 1) (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 m) x)) (t : ℝ) :
    let Δv := Manifold.laplaceBeltrami (𝓡 m) v x
    let g := Manifold.mgradient (𝓡 m) v x
    (∑ i, ∑ j, (Manifold.hessian (𝓡 m) v x (b i) (b j) - (Δv / m) * inner ℝ (b i) (b j)) ^ 2) =
      (∑ i, ∑ j,
        ((Manifold.hessian (𝓡 m) v x (b i) (b j) - (Δv / m) * inner ℝ (b i) (b j)) +
          t * ((v x)⁻¹ * (inner ℝ g (b i) * inner ℝ g (b j) -
            (‖g‖ ^ 2 / m) * inner ℝ (b i) (b j)))) ^ 2) -
      2 * t * ((v x)⁻¹ * Manifold.hessian (𝓡 m) v x g g -
        (1 / (m : ℝ)) * (v x)⁻¹ * Δv * ‖g‖ ^ 2) -
      t ^ 2 * (((m : ℝ) - 1) / m) * ((v x)⁻¹ ^ 2 * ‖g‖ ^ 4) := by
  classical
  intro Δv g
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hv0 : v x ≠ 0 := (hv_pos x).ne'
  have hcard : Fintype.card ι = m := by
    rw [← Module.finrank_eq_card_basis b.toBasis, TauCeti.finrank_tangentSpace,
      finrank_euclideanSpace_fin]
  set H : ι → ι → ℝ := fun i j ↦
    Manifold.hessian (𝓡 m) v x (b i) (b j) - (Δv / m) * inner ℝ (b i) (b j)
  set T : ι → ι → ℝ := fun i j ↦
    (v x)⁻¹ * (inner ℝ g (b i) * inner ℝ g (b j) - (‖g‖ ^ 2 / m) * inner ℝ (b i) (b j))
  have hinner_b (i j : ι) : inner ℝ (b i) (b j) = if i = j then 1 else 0 :=
    (orthonormal_iff_ite.mp b.orthonormal) i j
  have hsum_δ : (∑ i : ι, ∑ j : ι, inner ℝ (b i) (b j) ^ 2) = (m : ℝ) := by
    simp [hinner_b, hcard]
  have hsum_g_sq : ∑ i : ι, inner ℝ g (b i) ^ 2 = ‖g‖ ^ 2 := by
    simpa only [real_inner_comm g, sq] using b.sum_sq_inner_right g
  have htrace_hess : ∑ i : ι, Manifold.hessian (𝓡 m) v x (b i) (b i) = Δv :=
    (Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 m) v x b).symm
  have hhess_sum_left {s : Finset ι} (f : ι → TangentSpace (𝓡 m) x)
      (w : TangentSpace (𝓡 m) x) :
      Manifold.hessian (𝓡 m) v x (∑ i ∈ s, f i) w =
        ∑ i ∈ s, Manifold.hessian (𝓡 m) v x (f i) w := by
    simp only [Manifold.hessian_def, map_sum, sum_inner]
  have hhess_sum_right (u_vec : TangentSpace (𝓡 m) x) {s : Finset ι}
      (f : ι → TangentSpace (𝓡 m) x) :
      Manifold.hessian (𝓡 m) v x u_vec (∑ j ∈ s, f j) =
        ∑ j ∈ s, Manifold.hessian (𝓡 m) v x u_vec (f j) := by
    simp only [Manifold.hessian_def, inner_sum]
  have hhess_gg :
      ∑ i : ι, ∑ j : ι,
        Manifold.hessian (𝓡 m) v x (b i) (b j) * (inner ℝ g (b i) * inner ℝ g (b j)) =
      Manifold.hessian (𝓡 m) v x g g := by
    have hg_exp : g = ∑ i : ι, inner ℝ (b i) g • b i := (b.sum_repr' g).symm
    conv_rhs => rw [hg_exp]
    rw [hhess_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Manifold.hessian_smul_left, hhess_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Manifold.hessian_smul_right, real_inner_comm (b i) g, real_inner_comm (b j) g]
    ring
  have hHT : ∑ i : ι, ∑ j : ι, H i j * T i j =
      (v x)⁻¹ * Manifold.hessian (𝓡 m) v x g g - (1 / (m : ℝ)) * (v x)⁻¹ * Δv * ‖g‖ ^ 2 := by
    have hexp : ∑ i : ι, ∑ j : ι, H i j * T i j =
        (v x)⁻¹ * (∑ i, ∑ j, Manifold.hessian (𝓡 m) v x (b i) (b j) *
            (inner ℝ g (b i) * inner ℝ g (b j))) -
        (v x)⁻¹ * (‖g‖ ^ 2 / m) * (∑ i, ∑ j, Manifold.hessian (𝓡 m) v x (b i) (b j) *
            inner ℝ (b i) (b j)) -
        (v x)⁻¹ * (Δv / m) * (∑ i, ∑ j, inner ℝ (b i) (b j) *
            (inner ℝ g (b i) * inner ℝ g (b j))) +
        (v x)⁻¹ * (Δv / m) * (‖g‖ ^ 2 / m) * (∑ i, ∑ j, inner ℝ (b i) (b j) ^ 2) := by
      simp only [H, T, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hs1 : ∑ i : ι, ∑ j : ι,
        Manifold.hessian (𝓡 m) v x (b i) (b j) * inner ℝ (b i) (b j) = Δv := by
      simp [hinner_b, htrace_hess]
    have hs2 : ∑ i : ι, ∑ j : ι,
        inner ℝ (b i) (b j) * (inner ℝ g (b i) * inner ℝ g (b j)) = ‖g‖ ^ 2 := by
      have h1 : ∑ i : ι, ∑ j : ι,
          inner ℝ (b i) (b j) * (inner ℝ g (b i) * inner ℝ g (b j)) =
          ∑ i : ι, inner ℝ g (b i) ^ 2 := by
        simp [hinner_b, ← sq]
      exact h1.trans hsum_g_sq
    rw [hexp, hhess_gg, hs1, hs2, hsum_δ]
    field_simp [hm0, hv0]
    ring
  have hTT : ∑ i : ι, ∑ j : ι, T i j ^ 2 =
      (((m : ℝ) - 1) / m) * ((v x)⁻¹ ^ 2 * ‖g‖ ^ 4) := by
    have hexp : ∑ i : ι, ∑ j : ι, T i j ^ 2 =
        (v x)⁻¹ ^ 2 * ((∑ i, inner ℝ g (b i) ^ 2) * (∑ j, inner ℝ g (b j) ^ 2) -
          2 * (‖g‖ ^ 2 / m) * (∑ i, ∑ j, inner ℝ (b i) (b j) *
            (inner ℝ g (b i) * inner ℝ g (b j))) +
          (‖g‖ ^ 2 / m) ^ 2 * (∑ i, ∑ j, inner ℝ (b i) (b j) ^ 2)) := by
      rw [Finset.sum_mul]
      simp only [T, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hs2 : ∑ i : ι, ∑ j : ι,
        inner ℝ (b i) (b j) * (inner ℝ g (b i) * inner ℝ g (b j)) = ‖g‖ ^ 2 := by
      have h1 : ∑ i : ι, ∑ j : ι,
          inner ℝ (b i) (b j) * (inner ℝ g (b i) * inner ℝ g (b j)) =
          ∑ i : ι, inner ℝ g (b i) ^ 2 := by
        simp [hinner_b, ← sq]
      exact h1.trans hsum_g_sq
    rw [hexp, hsum_g_sq, hs2, hsum_δ]
    field_simp [hm0]
    ring
  have hsq_sum : ∑ i : ι, ∑ j : ι, (H i j + t * T i j) ^ 2 =
      (∑ i, ∑ j, H i j ^ 2) + 2 * t * (∑ i, ∑ j, H i j * T i j) +
        t ^ 2 * (∑ i, ∑ j, T i j ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  change ∑ i, ∑ j, H i j ^ 2 =
    (∑ i, ∑ j, (H i j + t * T i j) ^ 2) - _ - _
  rw [hsq_sum, hHT, hTT]
  ring

/-- Pointwise trace-decomposition identity
`∑ i, ∑ j, (Hess v(b_i, b_j) - (Δ v / m) δ_{ij})² = (∑ i, ∑ j, Hess v(b_i, b_j)²) - (Δ v)² / m`. -/
private theorem sum_traceless_hessian_sq_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    [Fact (finrank ℝ E = m + 1)] (hm : 2 ≤ m) {ι : Type*} [Fintype ι]
    {v : sphere (0 : E) 1 → ℝ}
    (x : sphere (0 : E) 1) (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 m) x)) :
    (∑ i, ∑ j, (Manifold.hessian (𝓡 m) v x (b i) (b j) -
        (Manifold.laplaceBeltrami (𝓡 m) v x / m) * inner ℝ (b i) (b j)) ^ 2) =
      (∑ i, ∑ j, Manifold.hessian (𝓡 m) v x (b i) (b j) ^ 2) -
        Manifold.laplaceBeltrami (𝓡 m) v x ^ 2 / m := by
  classical
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hcard : Fintype.card ι = m := by
    rw [← Module.finrank_eq_card_basis b.toBasis, TauCeti.finrank_tangentSpace,
      finrank_euclideanSpace_fin]
  set Δv := Manifold.laplaceBeltrami (𝓡 m) v x
  have hinner_b (i j : ι) : inner ℝ (b i) (b j) = if i = j then 1 else 0 :=
    (orthonormal_iff_ite.mp b.orthonormal) i j
  have htrace_hess : ∑ i : ι, Manifold.hessian (𝓡 m) v x (b i) (b i) = Δv :=
    (Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 m) v x b).symm
  have hexp : ∑ i : ι, ∑ j : ι,
      (Manifold.hessian (𝓡 m) v x (b i) (b j) - (Δv / m) * inner ℝ (b i) (b j)) ^ 2 =
      (∑ i, ∑ j, Manifold.hessian (𝓡 m) v x (b i) (b j) ^ 2) -
      2 * (Δv / m) * (∑ i, ∑ j, Manifold.hessian (𝓡 m) v x (b i) (b j) * inner ℝ (b i) (b j)) +
      (Δv / m) ^ 2 * (∑ i, ∑ j, inner ℝ (b i) (b j) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hs1 : ∑ i : ι, ∑ j : ι,
      Manifold.hessian (𝓡 m) v x (b i) (b j) * inner ℝ (b i) (b j) = Δv := by
    simp [hinner_b, htrace_hess]
  have hs2 : (∑ i : ι, ∑ j : ι, inner ℝ (b i) (b j) ^ 2) = (m : ℝ) := by
    simp [hinner_b, hcard]
  rw [hexp, hs1, hs2]
  field_simp [hm0]
  ring

/-- Divergence identity and integrability for `v⁻¹ ‖∇v‖²` along `∇v` on `S^m`:
`2 ∫ v⁻¹ Hess v(∇v, ∇v) dV = -∫ v⁻¹ Δ v ‖∇v‖² dV + ∫ v⁻² ‖∇v‖⁴ dV`. -/
private theorem integrable_and_two_mul_integral_inv_hessian_mgradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} [Fact (finrank ℝ E = m + 1)]
    {v : sphere (0 : E) 1 → ℝ} (hv : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ v) (hv_pos : ∀ x, 0 < v x) :
    Integrable (fun x ↦ (v x)⁻¹ *
        Manifold.hessian (𝓡 m) v x (Manifold.mgradient (𝓡 m) v x) (Manifold.mgradient (𝓡 m) v x))
        (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ∧
      2 * ∫ x, (v x)⁻¹ *
          Manifold.hessian (𝓡 m) v x (Manifold.mgradient (𝓡 m) v x) (Manifold.mgradient (𝓡 m) v x)
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
        -(∫ x, (v x)⁻¹ * Manifold.laplaceBeltrami (𝓡 m) v x * ‖Manifold.mgradient (𝓡 m) v x‖ ^ 2
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) +
        ∫ x, (v x)⁻¹ ^ 2 * ‖Manifold.mgradient (𝓡 m) v x‖ ^ 4
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
  let _ : IsManifold (𝓡 m) ((∞ : ℕ∞ω) + 1) (sphere (0 : E) 1) := by
    simpa using (inferInstance : IsManifold (𝓡 m) ∞ (sphere (0 : E) 1))
  set μ := riemannianVolume (𝓡 m) (sphere (0 : E) 1)
  set G := Manifold.mgradient (𝓡 m) v
  set N : sphere (0 : E) 1 → ℝ := fun x ↦ ‖G x‖ ^ 2
  set F : sphere (0 : E) 1 → ℝ := fun x ↦ (v x)⁻¹ * N x
  have hv0 : ∀ x, v x ≠ 0 := fun x ↦ (hv_pos x).ne'
  have hG_smooth : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (T% G) :=
    Manifold.contMDiff_mgradient (n := ∞) (by simpa using hv)
  have hN_smooth : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ N := by
    simpa only [N, G, real_inner_self_eq_norm_sq] using
      Manifold.contMDiff_inner_mgradient (n := ∞) hv hv
  have hvinv_smooth : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (fun x ↦ (v x)⁻¹) := hv.inv₀ hv0
  have hF_smooth : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ F := hvinv_smooth.mul hN_smooth
  have hdiv := Manifold.integral_mul_divergence
    (I := 𝓡 m) (M := sphere (0 : E) 1)
    (hF_smooth.of_le (by simp)) (HasCompactSupport.of_compactSpace F)
    (hG_smooth.of_le (by simp))
  have hN_deriv (x : sphere (0 : E) 1) :
      mvfderiv (𝓡 m) N x (G x) = 2 * Manifold.hessian (𝓡 m) v x (G x) (G x) := by
    have hG_md : MDiffAt (T% G) x := (hG_smooth x).mdifferentiableAt (by simp)
    have hmc := (isMetricCompatible_leviCivitaConnection (𝓡 m)).mvfderiv_inner_eq
      G (σ := G) (τ := G) hG_md hG_md (x := x)
    have hN_eq : N = fun y ↦ inner ℝ (G y) (G y) :=
      funext fun y ↦ (real_inner_self_eq_norm_sq (G y)).symm
    rw [hN_eq]
    have hmc' : mvfderiv (𝓡 m) (fun y ↦ inner ℝ (G y) (G y)) x (G x) =
        inner ℝ (leviCivitaConnection (𝓡 m) (sphere (0 : E) 1) G x (G x)) (G x) +
          inner ℝ (G x) (leviCivitaConnection (𝓡 m) (sphere (0 : E) 1) G x (G x)) := by
      simpa only [Function.comp_apply] using hmc
    have hhess_x : inner ℝ (leviCivitaConnection (𝓡 m) (sphere (0 : E) 1) G x (G x)) (G x) =
        Manifold.hessian (𝓡 m) v x (G x) (G x) :=
      (Manifold.hessian_def (𝓡 m) v x (G x) (G x)).symm
    have hhess_x' : inner ℝ (G x) (leviCivitaConnection (𝓡 m) (sphere (0 : E) 1) G x (G x)) =
        Manifold.hessian (𝓡 m) v x (G x) (G x) := by
      rw [real_inner_comm, hhess_x]
    rw [hmc', hhess_x, hhess_x']
    ring
  have hvinv_deriv (x : sphere (0 : E) 1) :
      mvfderiv (𝓡 m) (fun y ↦ (v y)⁻¹) x (G x) = -((v x)⁻¹ ^ 2) * N x := by
    have hv_md : MDiffAt v x := (hv x).mdifferentiableAt (by simp)
    have h1 : mvfderiv (𝓡 m) (fun y ↦ (v y)⁻¹) x (G x) =
        -(v x ^ 2)⁻¹ * mvfderiv (𝓡 m) v x (G x) := by
      simpa only [Function.comp_def, fderiv_inv, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, mul_comm] using
        mvfderiv_comp_apply_of_differentiableAt (differentiableAt_inv (hv0 x)) hv_md (G x)
    rw [h1, ← Manifold.inner_mgradient, real_inner_self_eq_norm_sq]
    dsimp only [N, G]
    field_simp [hv0 x]
  have hF_deriv (x : sphere (0 : E) 1) :
      mvfderiv (𝓡 m) F x (G x) =
        2 * ((v x)⁻¹ * Manifold.hessian (𝓡 m) v x (G x) (G x)) -
          (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4 := by
    have h1 := mvfderiv_fun_mul (I := 𝓡 m)
      ((hvinv_smooth x).mdifferentiableAt (by simp))
      ((hN_smooth x).mdifferentiableAt (by simp))
    have h2 := DFunLike.congr_fun h1 (G x)
    simp only [add_apply, smul_apply, smul_eq_mul, hvinv_deriv x, hN_deriv x] at h2
    change mvfderiv (𝓡 m) F x (G x) = _ at h2
    rw [h2]
    dsimp only [N]
    ring
  have hcont_g4 : Continuous (fun x ↦ (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4) := by
    have hc4 : Continuous (fun x ↦ ‖G x‖ ^ 4) :=
      (hN_smooth.continuous.pow 2).congr fun x ↦ by dsimp only [Pi.pow_apply, N]; ring
    exact (hvinv_smooth.continuous.pow 2).mul hc4
  have hint_hess : Integrable (fun x ↦ (v x)⁻¹ * Manifold.hessian (𝓡 m) v x (G x) (G x)) μ := by
    have hcont : Continuous (fun x ↦ mvfderiv (𝓡 m) F x (G x) + (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4) := by
      have hc1 : Continuous (fun x ↦ mvfderiv (𝓡 m) F x (G x)) := by
        simpa only [Manifold.inner_mgradient] using
          (Manifold.contMDiff_inner_mgradient (n := ∞) hF_smooth hv).continuous
      exact hc1.add hcont_g4
    have hi := (hcont.const_mul (1 / 2 : ℝ)).integrable_of_compactSpace (μ := μ)
    refine hi.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hF_deriv x]
    ring
  have hint_g4 : Integrable (fun x ↦ (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4) μ :=
    hcont_g4.integrable_of_compactSpace
  have hdiv_lhs : ∫ x, F x * Manifold.divergence (𝓡 m) G x ∂μ =
      ∫ x, (v x)⁻¹ * Manifold.laplaceBeltrami (𝓡 m) v x * ‖G x‖ ^ 2 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [F, N, G, ← Manifold.laplaceBeltrami_def]
    ring
  have hdiv_rhs : ∫ x, mvfderiv (𝓡 m) F x (G x) ∂μ =
      2 * (∫ x, (v x)⁻¹ * Manifold.hessian (𝓡 m) v x (G x) (G x) ∂μ) -
        ∫ x, (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4 ∂μ := by
    rw [integral_congr_ae (Eventually.of_forall hF_deriv),
      integral_sub (hint_hess.const_mul 2) hint_g4, integral_const_mul]
  rw [hdiv_lhs, hdiv_rhs] at hdiv
  exact ⟨hint_hess, by linear_combination hdiv⟩

end RigidityHelpers

/-! ### Bidaut-Véron–Véron Rigidity Theorem on the Unit Round Sphere -/

/-- **Bidaut-Véron–Véron rigidity theorem on the unit round sphere**.
Let `S^m = sphere (0 : E) 1` (`m ≥ 2`, `finrank ℝ E = m + 1`) carry the unit round metric, and let
`1 < p` with `(m - 2) * p < m + 2`, `0 < s ≤ m / (p - 1)`, and `μ > 0`. Every smooth strictly
positive solution `u : S^m → ℝ` of `-Δ u + s * u = μ * u ^ p` is constant. -/
theorem bvv_rigidity_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} [Fact (finrank ℝ E = m + 1)]
    (hm : 2 ≤ m) {p s μ : ℝ} (hp : 1 < p) (hsub : ((m : ℝ) - 2) * p < (m : ℝ) + 2)
    (hs_pos : 0 < s) (hs_le : s ≤ (m : ℝ) / (p - 1)) (hμ : 0 < μ)
    {u : sphere (0 : E) 1 → ℝ} (hu : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ u)
    (hu_pos : ∀ x, 0 < u x)
    (hpde : ∀ x, -Manifold.laplaceBeltrami (𝓡 m) u x + s * u x = μ * u x ^ p) :
    ∃ c > 0, ∀ x, u x = c := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm_add2_pos : (0 : ℝ) < (m : ℝ) + 2 := by linarith
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  let dV := riemannianVolume (𝓡 m) (sphere (0 : E) 1)
  -- Step 1: Rescale `u₁ = κ * u` with `κ = μ ^ (1 / (p - 1)) > 0` so `-Δ u₁ + s * u₁ = u₁ ^ p`.
  let κ : ℝ := μ ^ (1 / (p - 1))
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos hμ _
  let u₁ : sphere (0 : E) 1 → ℝ := fun x ↦ κ * u x
  have hu₁_smooth : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ u₁ := contMDiff_const.mul hu
  have hu₁_pos : ∀ x, 0 < u₁ x := fun x ↦ mul_pos hκ_pos (hu_pos x)
  have hκ_pow : κ ^ (p - 1) = μ := by
    dsimp only [κ]
    rw [← Real.rpow_mul hμ.le, one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
  have hpde₁ (x : sphere (0 : E) 1) :
      Manifold.laplaceBeltrami (𝓡 m) u₁ x = s * u₁ x - u₁ x ^ p := by
    have hsmul : Manifold.laplaceBeltrami (𝓡 m) u₁ x =
        κ * Manifold.laplaceBeltrami (𝓡 m) u x :=
      Manifold.laplaceBeltrami_smul (𝓡 m) κ (hu.of_le (by simp)) x
    have hup : u₁ x ^ p = κ * (μ * u x ^ p) := by
      have hκp : κ ^ p = κ * κ ^ (p - 1) := by
        rw [mul_comm, ← Real.rpow_add_one hκ_pos.ne' (p - 1)]
        congr 1; ring
      dsimp only [u₁]
      rw [Real.mul_rpow hκ_pos.le (hu_pos x).le, hκp, hκ_pow, mul_assoc]
    have hx := hpde x
    rw [hsmul, hup]
    dsimp only [u₁]
    linear_combination -κ * hx
  -- Step 2: Choose `β ≠ 0` making the Bidaut-Véron–Véron quadratic `C(β) > 0`.
  let A : ℝ := (p - 1) - ((m : ℝ) - 1) ^ 2 / ((m : ℝ) + 2) ^ 2 * p ^ 2
  let B : ℝ := 2 * ((m : ℝ) + 2 - p) / ((m : ℝ) + 2)
  obtain ⟨hdisc, hAB⟩ := bvv_discriminant_pos hm hp hsub
  obtain ⟨β, hβ0, hCβ_pos⟩ := exists_ne_zero_quadratic_pos hdisc hAB
  let Cβ : ℝ := A * β ^ 2 + B * β - 1
  -- Step 3: Nonlinear power transform `v = u₁ ^ (1 / β) > 0`, `u₁ = v ^ β`.
  let v : sphere (0 : E) 1 → ℝ := fun x ↦ u₁ x ^ (1 / β)
  have hv_pos : ∀ x, 0 < v x := fun x ↦ Real.rpow_pos_of_pos (hu₁_pos x) _
  have hv_smooth : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ v :=
    (contDiffOn_rpow_Ioi (1 / β)).contMDiffOn.comp_contMDiff hu₁_smooth fun x ↦ hu₁_pos x
  have hv_rpow_β (x : sphere (0 : E) 1) : v x ^ β = u₁ x := by
    dsimp only [v]
    rw [← Real.rpow_mul (hu₁_pos x).le, one_div_mul_cancel hβ0, Real.rpow_one]
  let r : ℝ := 1 + β * (p - 1)
  have hv_pde (x : sphere (0 : E) 1) :
      Manifold.laplaceBeltrami (𝓡 m) v x +
        (β - 1) * ((v x)⁻¹ * ‖Manifold.mgradient (𝓡 m) v x‖ ^ 2) =
        (s / β) * v x - (1 / β) * v x ^ r := by
    have hcomp := Manifold.laplaceBeltrami_comp (𝓡 m) isOpen_Ioi
      ((contDiffOn_rpow_Ioi β).of_le (by simp)) (hv_smooth.of_le (by simp))
      (fun y ↦ hv_pos y) x
    have hfun : ((fun t : ℝ ↦ t ^ β) ∘ v) = u₁ := funext hv_rpow_β
    rw [hfun, deriv_rpow_of_pos (hv_pos x), deriv_deriv_rpow_of_pos (hv_pos x), hpde₁ x,
      ← hv_rpow_β x] at hcomp
    have hv0 : v x ≠ 0 := (hv_pos x).ne'
    have hvb1_pos : 0 < v x ^ (β - 1) := Real.rpow_pos_of_pos (hv_pos x) _
    have hpow1 : v x ^ (β - 2) = v x ^ (β - 1) * (v x)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (hv_pos x)]
      congr 1; ring
    have hpow_b : v x ^ β = v x ^ (β - 1) * v x := by
      conv_lhs => rw [show β = (β - 1) + 1 by ring, Real.rpow_add_one hv0]
    have hpow_bp : (v x ^ β) ^ p = v x ^ (β - 1) * v x ^ r := by
      rw [← Real.rpow_mul (hv_pos x).le, ← Real.rpow_add (hv_pos x)]
      congr 1; dsimp only [r]; ring
    rw [hpow_bp, hpow_b, hpow1] at hcomp
    have hdiv := congrArg (fun z ↦ z / (β * v x ^ (β - 1))) hcomp
    have hsimp_lhs :
        (s * (v x ^ (β - 1) * v x) - v x ^ (β - 1) * v x ^ r) / (β * v x ^ (β - 1)) =
          (s / β) * v x - (1 / β) * v x ^ r := by
      field_simp [hβ0, hvb1_pos.ne']
    have hsimp_rhs :
        (β * v x ^ (β - 1) * Manifold.laplaceBeltrami (𝓡 m) v x +
          β * (β - 1) * (v x ^ (β - 1) * (v x)⁻¹) * ‖Manifold.mgradient (𝓡 m) v x‖ ^ 2) /
          (β * v x ^ (β - 1)) =
          Manifold.laplaceBeltrami (𝓡 m) v x +
            (β - 1) * ((v x)⁻¹ * ‖Manifold.mgradient (𝓡 m) v x‖ ^ 2) := by
      field_simp [hβ0, hvb1_pos.ne']
    exact hsimp_rhs.symm.trans (hdiv.symm.trans hsimp_lhs)
  -- Step 4: Multiply `hv_pde` by `Δ v` and by `v⁻¹ ‖∇v‖²` and integrate over `S^m`.
  let Δv := Manifold.laplaceBeltrami (𝓡 m) v
  let G := Manifold.mgradient (𝓡 m) v
  have hΔv_smooth : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ Δv :=
    Manifold.contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hv_smooth
  have hN_smooth : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (fun x ↦ ‖G x‖ ^ 2) := by
    simpa only [G, real_inner_self_eq_norm_sq] using
      Manifold.contMDiff_inner_mgradient (n := ∞) hv_smooth hv_smooth
  have hvinv_smooth : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (fun x ↦ (v x)⁻¹) :=
    hv_smooth.inv₀ fun x ↦ (hv_pos x).ne'
  have hvr_smooth : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (fun x ↦ v x ^ r) :=
    (contDiffOn_rpow_Ioi r).contMDiffOn.comp_contMDiff hv_smooth fun x ↦ hv_pos x
  have hvr1_smooth : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (fun x ↦ v x ^ (r - 1)) :=
    (contDiffOn_rpow_Ioi (r - 1)).contMDiffOn.comp_contMDiff hv_smooth fun x ↦ hv_pos x
  have hcont_g4 : Continuous (fun x ↦ (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4) := by
    have hc4 : Continuous (fun x ↦ ‖G x‖ ^ 4) :=
      (hN_smooth.continuous.pow 2).congr fun x ↦ by dsimp only [Pi.pow_apply]; ring
    exact (hvinv_smooth.continuous.pow 2).mul hc4
  have hint_Δ2 : Integrable (fun x ↦ Δv x ^ 2) dV :=
    (hΔv_smooth.continuous.pow 2).integrable_of_compactSpace
  have hint_inv_Δ_g2 : Integrable (fun x ↦ (v x)⁻¹ * Δv x * ‖G x‖ ^ 2) dV :=
    ((hvinv_smooth.continuous.mul hΔv_smooth.continuous).mul
      hN_smooth.continuous).integrable_of_compactSpace
  have hint_g2 : Integrable (fun x ↦ ‖G x‖ ^ 2) dV :=
    hN_smooth.continuous.integrable_of_compactSpace
  have hint_g4 : Integrable (fun x ↦ (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4) dV :=
    hcont_g4.integrable_of_compactSpace
  have hint_vr1_g2 : Integrable (fun x ↦ v x ^ (r - 1) * ‖G x‖ ^ 2) dV :=
    (hvr1_smooth.continuous.mul hN_smooth.continuous).integrable_of_compactSpace
  -- Green's identity `∫ v Δv = -∫ ‖∇v‖²` and `∫ v^r Δv = -r ∫ v^(r-1) ‖∇v‖²`.
  have hgreen_v : ∫ x, v x * Δv x ∂dV = -∫ x, ‖G x‖ ^ 2 ∂dV := by
    have h := Manifold.integral_mul_laplaceBeltrami (I := 𝓡 m)
      (hv_smooth.of_le (by simp)) (HasCompactSupport.of_compactSpace v)
      (hv_smooth.of_le (by simp))
    simpa only [Δv, G, real_inner_self_eq_norm_sq] using h
  have hgreen_vr : ∫ x, v x ^ r * Δv x ∂dV = -r * ∫ x, v x ^ (r - 1) * ‖G x‖ ^ 2 ∂dV := by
    have h := Manifold.integral_mul_laplaceBeltrami (I := 𝓡 m)
      (hvr_smooth.of_le (by simp)) (HasCompactSupport.of_compactSpace _)
      (hv_smooth.of_le (by simp))
    have hpt (x : sphere (0 : E) 1) :
        inner ℝ (Manifold.mgradient (𝓡 m) (fun y ↦ v y ^ r) x) (G x) =
          r * (v x ^ (r - 1) * ‖G x‖ ^ 2) := by
      have hmgrad := Manifold.mgradient_comp_deriv (I := 𝓡 m) (f := v) (g := fun t : ℝ ↦ t ^ r)
        (x := x) (Real.differentiableAt_rpow_const_of_ne r (hv_pos x).ne')
        ((hv_smooth x).mdifferentiableAt (by simp))
      change inner ℝ (Manifold.mgradient (𝓡 m) ((fun t : ℝ ↦ t ^ r) ∘ v) x) (G x) = _
      rw [hmgrad, deriv_rpow_of_pos (hv_pos x), real_inner_smul_left,
        real_inner_self_eq_norm_sq, mul_assoc]
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul] at h
    simpa only [Δv, neg_mul] using h
  -- Identity (1): integrate `Δv * (E)`.
  have hid1 :
      (∫ x, Δv x ^ 2 ∂dV) + (β - 1) * (∫ x, (v x)⁻¹ * Δv x * ‖G x‖ ^ 2 ∂dV) =
        -(s / β) * (∫ x, ‖G x‖ ^ 2 ∂dV) + (r / β) * (∫ x, v x ^ (r - 1) * ‖G x‖ ^ 2 ∂dV) := by
    have hpt (x : sphere (0 : E) 1) :
        Δv x ^ 2 + (β - 1) * ((v x)⁻¹ * Δv x * ‖G x‖ ^ 2) =
          (s / β) * (v x * Δv x) - (1 / β) * (v x ^ r * Δv x) := by
      have hx := hv_pde x
      change Δv x + (β - 1) * ((v x)⁻¹ * ‖G x‖ ^ 2) = _ at hx
      linear_combination Δv x * hx
    have hint_vΔ : Integrable (fun x ↦ v x * Δv x) dV :=
      (hv_smooth.continuous.mul hΔv_smooth.continuous).integrable_of_compactSpace
    have hint_vrΔ : Integrable (fun x ↦ v x ^ r * Δv x) dV :=
      (hvr_smooth.continuous.mul hΔv_smooth.continuous).integrable_of_compactSpace
    have hint_eq := integral_congr_ae (μ := dV) (Eventually.of_forall hpt)
    rw [integral_add hint_Δ2 (hint_inv_Δ_g2.const_mul _), integral_const_mul,
      integral_sub (hint_vΔ.const_mul _) (hint_vrΔ.const_mul _),
      integral_const_mul, integral_const_mul, hgreen_v, hgreen_vr] at hint_eq
    linear_combination hint_eq
  -- Identity (2): integrate `(v⁻¹ ‖∇v‖²) * (E)`.
  have hid2 :
      (∫ x, (v x)⁻¹ * Δv x * ‖G x‖ ^ 2 ∂dV) +
          (β - 1) * (∫ x, (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4 ∂dV) =
        (s / β) * (∫ x, ‖G x‖ ^ 2 ∂dV) - (1 / β) * (∫ x, v x ^ (r - 1) * ‖G x‖ ^ 2 ∂dV) := by
    have hpt (x : sphere (0 : E) 1) :
        (v x)⁻¹ * Δv x * ‖G x‖ ^ 2 + (β - 1) * ((v x)⁻¹ ^ 2 * ‖G x‖ ^ 4) =
          (s / β) * ‖G x‖ ^ 2 - (1 / β) * (v x ^ (r - 1) * ‖G x‖ ^ 2) := by
      have hv0 : v x ≠ 0 := (hv_pos x).ne'
      have hx := hv_pde x
      change Δv x + (β - 1) * ((v x)⁻¹ * ‖G x‖ ^ 2) = _ at hx
      have hvr_inv : (v x)⁻¹ * v x ^ r = v x ^ (r - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add (hv_pos x)]
        congr 1; ring
      have h1 : ((v x)⁻¹ * ‖G x‖ ^ 2) * ((s / β) * v x - (1 / β) * v x ^ r) =
          (s / β) * ((v x)⁻¹ * v x) * ‖G x‖ ^ 2 -
            (1 / β) * ((v x)⁻¹ * v x ^ r) * ‖G x‖ ^ 2 := by ring
      rw [inv_mul_cancel₀ hv0, hvr_inv] at h1
      linear_combination ((v x)⁻¹ * ‖G x‖ ^ 2) * hx + h1
    have hint_eq := integral_congr_ae (μ := dV) (Eventually.of_forall hpt)
    rw [integral_add hint_inv_Δ_g2 (hint_g4.const_mul _), integral_const_mul,
      integral_sub (hint_g2.const_mul _) (hint_vr1_g2.const_mul _),
      integral_const_mul, integral_const_mul] at hint_eq
    exact hint_eq
  -- Combine `(1) + r * (2)` to eliminate `∫ v^(r - 1) ‖∇v‖²`.
  have hid3 :
      (∫ x, Δv x ^ 2 ∂dV) + β * p * (∫ x, (v x)⁻¹ * Δv x * ‖G x‖ ^ 2 ∂dV) +
          (β - 1) * r * (∫ x, (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4 ∂dV) =
        (p - 1) * s * (∫ x, ‖G x‖ ^ 2 ∂dV) := by
    have hcoeff1 : (β - 1) + r = β * p := by dsimp only [r]; ring
    have hcoeff2 : -(s / β) + r * (s / β) = (p - 1) * s := by
      dsimp only [r]; field_simp [hβ0]; ring
    have hcoeff3 : r / β - r * (1 / β) = 0 := by ring
    have hcomb := congrArg₂ (· + ·) hid1 (congrArg (r * ·) hid2)
    linear_combination hcomb +
      ((∫ x, (v x)⁻¹ * Δv x * ‖G x‖ ^ 2 ∂dV)) * (-hcoeff1) +
      (∫ x, ‖G x‖ ^ 2 ∂dV) * hcoeff2 +
      (∫ x, v x ^ (r - 1) * ‖G x‖ ^ 2 ∂dV) * hcoeff3
  -- Step 5: Integrated Bochner identity + square completion on `S^m`.
  let b (x : sphere (0 : E) 1) : OrthonormalBasis (Fin m) ℝ (TangentSpace (𝓡 m) x) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 m) x)).reindex
      (Fintype.equivFinOfCardEq <| by
        rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin])
  have hboch := Manifold.integral_sum_hessian_sq_add_ricci (I := 𝓡 m) (M := sphere (0 : E) 1)
    hv_smooth (HasCompactSupport.of_compactSpace v) b
  have hint_hess_ric := Manifold.integrable_sum_hessian_sq_add_ricci (I := 𝓡 m)
    (M := sphere (0 : E) 1) hv_smooth (HasCompactSupport.of_compactSpace v) b
  have hint_ric : Integrable (fun x ↦
      (leviCivitaConnection (𝓡 m) (sphere (0 : E) 1)).ricciTensor x (G x) (G x)) dV := by
    refine (hint_g2.const_mul ((m : ℝ) - 1)).congr (Eventually.of_forall fun x ↦ ?_)
    simp [G]
  have hint_hess_sq : Integrable (fun x ↦ ∑ i, ∑ j,
      Manifold.hessian (𝓡 m) v x (b x i) (b x j) ^ 2) dV := by
    refine (hint_hess_ric.sub hint_ric).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply, G]; ring
  let Hsq : sphere (0 : E) 1 → ℝ := fun x ↦
    ∑ i, ∑ j, (Manifold.hessian (𝓡 m) v x (b x i) (b x j) -
      (Δv x / m) * inner ℝ (b x i) (b x j)) ^ 2
  have hint_Hsq : Integrable Hsq dV := by
    refine (hint_hess_sq.sub (hint_Δ2.div_const m)).congr (Eventually.of_forall fun x ↦ ?_)
    exact (sum_traceless_hessian_sq_eq hm x (b x)).symm
  have hboch_H :
      ∫ x, Δv x ^ 2 ∂dV =
        ((m : ℝ) / ((m : ℝ) - 1)) * (∫ x, Hsq x ∂dV) + (m : ℝ) * (∫ x, ‖G x‖ ^ 2 ∂dV) := by
    have h1 : ∫ x, Hsq x ∂dV =
        (∫ x, ∑ i, ∑ j, Manifold.hessian (𝓡 m) v x (b x i) (b x j) ^ 2 ∂dV) -
          (∫ x, Δv x ^ 2 ∂dV) / m := by
      rw [integral_congr_ae (Eventually.of_forall fun x ↦ sum_traceless_hessian_sq_eq hm x (b x)),
        integral_sub hint_hess_sq (hint_Δ2.div_const m), integral_div]
    have h2 : (∫ x, ∑ i, ∑ j, Manifold.hessian (𝓡 m) v x (b x i) (b x j) ^ 2 ∂dV) +
        ((m : ℝ) - 1) * (∫ x, ‖G x‖ ^ 2 ∂dV) = ∫ x, Δv x ^ 2 ∂dV := by
      have hric_int : ∫ x, (leviCivitaConnection (𝓡 m) (sphere (0 : E) 1)).ricciTensor x
          (G x) (G x) ∂dV = ((m : ℝ) - 1) * ∫ x, ‖G x‖ ^ 2 ∂dV := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp [G]
      rw [integral_add hint_hess_sq hint_ric, hric_int] at hboch
      exact hboch
    let IH := ∫ x, Hsq x ∂dV
    let IHess := ∫ x, ∑ i, ∑ j, Manifold.hessian (𝓡 m) v x (b x i) (b x j) ^ 2 ∂dV
    let IΔ := ∫ x, Δv x ^ 2 ∂dV
    let Ig := ∫ x, ‖G x‖ ^ 2 ∂dV
    have h1' : (m : ℝ) * IH = (m : ℝ) * IHess - IΔ := by
      have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
      dsimp only [IH, IHess, IΔ]
      rw [h1]; field_simp [hm0]
    have h3 : ((m : ℝ) - 1) * IΔ = (m : ℝ) * IH + ((m : ℝ) - 1) * (m : ℝ) * Ig := by
      dsimp only [IH, IHess, IΔ, Ig] at h1' ⊢
      linear_combination -(m : ℝ) * h2 - h1'
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
    apply mul_left_cancel₀ hm1_ne
    change ((m : ℝ) - 1) * IΔ = _
    rw [h3]
    dsimp only [IH, Ig]
    field_simp [hm1_ne]
  -- Step 6: Complete the square with `t = -((m - 1) / (m + 2)) * β * p`.
  let t : ℝ := -(((m : ℝ) - 1) / ((m : ℝ) + 2)) * β * p
  let S_t : sphere (0 : E) 1 → ℝ := fun x ↦
    ∑ i, ∑ j,
      ((Manifold.hessian (𝓡 m) v x (b x i) (b x j) - (Δv x / m) * inner ℝ (b x i) (b x j)) +
        t * ((v x)⁻¹ * (inner ℝ (G x) (b x i) * inner ℝ (G x) (b x j) -
          (‖G x‖ ^ 2 / m) * inner ℝ (b x i) (b x j)))) ^ 2
  have hSt_nonneg : ∀ x, 0 ≤ S_t x := fun x ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  obtain ⟨hint_hess_gg, hhess_ibp⟩ :=
    integrable_and_two_mul_integral_inv_hessian_mgradient hv_smooth hv_pos
  have hpt_St (x : sphere (0 : E) 1) :
      S_t x = Hsq x +
        2 * t * ((v x)⁻¹ * Manifold.hessian (𝓡 m) v x (G x) (G x) -
          (1 / (m : ℝ)) * ((v x)⁻¹ * Δv x * ‖G x‖ ^ 2)) +
        t ^ 2 * (((m : ℝ) - 1) / m) * ((v x)⁻¹ ^ 2 * ‖G x‖ ^ 4) := by
    have h := sum_traceless_hessian_add_smul_sq hm hv_pos x (b x) t
    change Hsq x = S_t x -
        2 * t * ((v x)⁻¹ * Manifold.hessian (𝓡 m) v x (G x) (G x) -
          (1 / (m : ℝ)) * (v x)⁻¹ * Δv x * ‖G x‖ ^ 2) -
        t ^ 2 * (((m : ℝ) - 1) / m) * ((v x)⁻¹ ^ 2 * ‖G x‖ ^ 4) at h
    linear_combination -h
  have hint1 : Integrable (fun x ↦
      (v x)⁻¹ * Manifold.hessian (𝓡 m) v x (G x) (G x) -
        (1 / (m : ℝ)) * ((v x)⁻¹ * Δv x * ‖G x‖ ^ 2)) dV :=
    hint_hess_gg.sub (hint_inv_Δ_g2.const_mul (1 / (m : ℝ)))
  have hint_St : Integrable S_t dV :=
    ((hint_Hsq.add (hint1.const_mul (2 * t))).add
      (hint_g4.const_mul _)).congr (Eventually.of_forall fun x ↦ (hpt_St x).symm)
  have hH_int_eq :
      ∫ x, Hsq x ∂dV =
        (∫ x, S_t x ∂dV) +
          t * (((m : ℝ) + 2) / m) * (∫ x, (v x)⁻¹ * Δv x * ‖G x‖ ^ 2 ∂dV) -
          (t + t ^ 2 * (((m : ℝ) - 1) / m)) * (∫ x, (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4 ∂dV) := by
    have hint_eq := integral_congr_ae (μ := dV) (Eventually.of_forall hpt_St)
    have h12 : Integrable (fun x ↦ Hsq x +
        2 * t * ((v x)⁻¹ * Manifold.hessian (𝓡 m) v x (G x) (G x) -
          (1 / (m : ℝ)) * ((v x)⁻¹ * Δv x * ‖G x‖ ^ 2))) dV :=
      hint_Hsq.add (hint1.const_mul (2 * t))
    rw [integral_add h12 (hint_g4.const_mul _),
      integral_add hint_Hsq (hint1.const_mul (2 * t)), integral_const_mul, integral_const_mul,
      integral_sub hint_hess_gg (hint_inv_Δ_g2.const_mul (1 / (m : ℝ))),
      integral_const_mul] at hint_eq
    have hibp' : 2 * (∫ x, (v x)⁻¹ * Manifold.hessian (𝓡 m) v x (G x) (G x) ∂dV) =
        -(∫ x, (v x)⁻¹ * Δv x * ‖G x‖ ^ 2 ∂dV) + ∫ x, (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4 ∂dV := hhess_ibp
    have hm_div : 1 + 2 * (1 / (m : ℝ)) = ((m : ℝ) + 2) / m := by
      field_simp [hm_pos.ne']
    linear_combination -hint_eq - t * hibp' +
      t * (∫ x, (v x)⁻¹ * Δv x * ‖G x‖ ^ 2 ∂dV) * hm_div
  -- Step 7: Substitute `hboch_H` and `hH_int_eq` into `hid3` to get the master identity.
  have hmaster :
      ((m : ℝ) / ((m : ℝ) - 1)) * (∫ x, S_t x ∂dV) +
        ((m : ℝ) - (p - 1) * s) * (∫ x, ‖G x‖ ^ 2 ∂dV) +
        Cβ * (∫ x, (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4 ∂dV) = 0 := by
    let I_St := ∫ x, S_t x ∂dV
    let I_g2 := ∫ x, ‖G x‖ ^ 2 ∂dV
    let I_mix := ∫ x, (v x)⁻¹ * Δv x * ‖G x‖ ^ 2 ∂dV
    let I_g4 := ∫ x, (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4 ∂dV
    have hcancel_mix :
        ((m : ℝ) / ((m : ℝ) - 1)) * (t * (((m : ℝ) + 2) / m)) + β * p = 0 := by
      dsimp only [t]
      field_simp [hm1_pos.ne', hm_pos.ne', hm_add2_pos.ne']
      ring
    have hcoeff_g4 :
        -((m : ℝ) / ((m : ℝ) - 1)) * (t + t ^ 2 * (((m : ℝ) - 1) / m)) + (β - 1) * r = Cβ := by
      dsimp only [t, r, Cβ, A, B]
      field_simp [hm1_pos.ne', hm_pos.ne', hm_add2_pos.ne']
      ring
    calc ((m : ℝ) / ((m : ℝ) - 1)) * I_St + ((m : ℝ) - (p - 1) * s) * I_g2 + Cβ * I_g4
        = (((m : ℝ) / ((m : ℝ) - 1)) * (I_St + t * (((m : ℝ) + 2) / m) * I_mix -
              (t + t ^ 2 * (((m : ℝ) - 1) / m)) * I_g4) + (m : ℝ) * I_g2) +
            β * p * I_mix + (β - 1) * r * I_g4 - (p - 1) * s * I_g2 := by
          linear_combination -I_mix * hcancel_mix + I_g4 * (-hcoeff_g4)
      _ = (∫ x, Δv x ^ 2 ∂dV) + β * p * I_mix + (β - 1) * r * I_g4 - (p - 1) * s * I_g2 := by
          dsimp only [I_St, I_g2, I_mix, I_g4]
          rw [← hH_int_eq, ← hboch_H]
      _ = 0 := by
          dsimp only [I_g2, I_mix, I_g4]
          linear_combination hid3
  -- Step 8: Every term in `hmaster` is nonnegative, so `∫ v⁻² ‖∇v‖⁴ = 0`, hence `∇v ≡ 0`.
  have hSt_int_nn : 0 ≤ ∫ x, S_t x ∂dV := integral_nonneg hSt_nonneg
  have hg2_int_nn : 0 ≤ ∫ x, ‖G x‖ ^ 2 ∂dV := integral_nonneg fun x ↦ sq_nonneg _
  have hg4_int_nn : 0 ≤ ∫ x, (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4 ∂dV :=
    integral_nonneg fun x ↦ by positivity
  have hms_nn : 0 ≤ (m : ℝ) - (p - 1) * s := by
    have hps := (le_div_iff₀' hp1_pos).mp hs_le
    exact sub_nonneg.mpr hps
  have hterm1_nn : 0 ≤ ((m : ℝ) / ((m : ℝ) - 1)) * ∫ x, S_t x ∂dV :=
    mul_nonneg (div_nonneg hm_pos.le hm1_pos.le) hSt_int_nn
  have hterm2_nn : 0 ≤ ((m : ℝ) - (p - 1) * s) * ∫ x, ‖G x‖ ^ 2 ∂dV :=
    mul_nonneg hms_nn hg2_int_nn
  have hC_g4_le : Cβ * ∫ x, (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4 ∂dV ≤ 0 := by
    have heq : Cβ * ∫ x, (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4 ∂dV =
        -(((m : ℝ) / ((m : ℝ) - 1)) * ∫ x, S_t x ∂dV +
          ((m : ℝ) - (p - 1) * s) * ∫ x, ‖G x‖ ^ 2 ∂dV) := by
      linear_combination hmaster
    rw [heq]
    exact neg_nonpos.mpr (add_nonneg hterm1_nn hterm2_nn)
  have hC_g4_zero : Cβ * ∫ x, (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4 ∂dV = 0 :=
    le_antisymm hC_g4_le (mul_nonneg hCβ_pos.le hg4_int_nn)
  have hg4_int_zero : ∫ x, (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4 ∂dV = 0 :=
    (mul_eq_zero.mp hC_g4_zero).resolve_left hCβ_pos.ne'
  have hae_zero := (integral_eq_zero_iff_of_nonneg (fun x ↦ by positivity) hint_g4).mp hg4_int_zero
  have hpt_zero : ∀ x, (v x)⁻¹ ^ 2 * ‖G x‖ ^ 4 = 0 :=
    congrFun ((hcont_g4.ae_eq_iff_eq dV continuous_zero).mp hae_zero)
  have hG_zero (x : sphere (0 : E) 1) : G x = 0 := by
    have hx := hpt_zero x
    have hv2_ne : (v x)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (hv_pos x).ne')
    have hnorm4 : ‖G x‖ ^ 4 = 0 := (mul_eq_zero.mp hx).resolve_left hv2_ne
    exact norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num)).mp hnorm4)
  -- Since `S^m` is connected for `m ≥ 2`, `v` (and hence `u`) is constant.
  have hconn := TauCeti.isConnected_sphere_of_one_le (E := E) (n := m) (by omega)
  let _ : PreconnectedSpace (sphere (0 : E) 1) := Subtype.preconnectedSpace hconn.isPreconnected
  obtain ⟨x₀⟩ := hconn.nonempty.to_subtype
  have hv_const : ∀ x, v x = v x₀ := fun x ↦
    (hv_smooth.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero
      (fun z ↦ mvfderiv_eq_zero_iff.mp (Manifold.mgradient_eq_zero_iff.mp (hG_zero z))) x x₀
  refine ⟨u x₀, hu_pos x₀, fun x ↦ ?_⟩
  have hu₁_eq : u₁ x = u₁ x₀ := by rw [← hv_rpow_β x, ← hv_rpow_β x₀, hv_const x]
  exact mul_left_cancel₀ hκ_pos.ne' hu₁_eq

/-! ### Conformal Rescaling Helpers on `WithMetric (sphereRoundMetricOfRadius r hr)` -/

section SphereOfRadius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} [Fact (finrank ℝ E = m + 1)]

/-- Integrating a function `φ ∘ ofWithMetric` against the Riemannian volume of
`WithMetric (sphereRoundMetricOfRadius r hr)` multiplies the unit-sphere integral by `r ^ m`. -/
theorem integral_sphereRoundMetricOfRadius {r : ℝ} (hr : 0 < r)
    (φ : sphere (0 : E) 1 → ℝ) :
    ∫ x, φ x.ofWithMetric
        ∂riemannianVolume (𝓡 m) (WithMetric (sphereRoundMetricOfRadius (E := E) (n := m) r hr)) =
      r ^ m * ∫ y, φ y ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
  let gS := sphereRoundMetricOfRadius (E := E) (n := m) r hr
  let g₀ := sphereRoundMetric (E := E) (n := m)
  let g₂ := g₀.rescale (fun _ ↦ r ^ 2) contMDiff_const (fun _ ↦ pow_pos hr 2)
  let Ψ := (WithMetric.homeomorph gS).trans (WithMetric.homeomorph g₂).symm
  have hΨ_eq : (Ψ : WithMetric gS → WithMetric g₂) =
      WithMetric.toWithMetric g₂ ∘ WithMetric.ofWithMetric := by
    ext x; simp [Ψ, WithMetric.coe_homeomorph, WithMetric.coe_homeomorph_symm]
  have hmp_Ψ : MeasurePreserving Ψ (riemannianVolume (𝓡 m) (WithMetric gS))
      (riemannianVolume (𝓡 m) (WithMetric g₂)) := by
    refine Ψ.measurePreserving_riemannianVolume (I := 𝓡 m) (I' := 𝓡 m) fun x v w ↦ ?_
    rw [hΨ_eq, WithMetric.inner_def, WithMetric.inner_def]
    have hcomp : ∀ u : TangentSpace (𝓡 m) x,
        mfderiv (𝓡 m) (𝓡 m) WithMetric.ofWithMetric (WithMetric.toWithMetric g₂ x.ofWithMetric)
          (mfderiv (𝓡 m) (𝓡 m) (WithMetric.toWithMetric g₂ ∘ WithMetric.ofWithMetric) x u) =
          mfderiv (𝓡 m) (𝓡 m) WithMetric.ofWithMetric x u := fun u ↦ by
      rw [mfderiv_comp x
          (WithMetric.hasMFDerivAt_toWithMetric (g := g₂) _).mdifferentiableAt
          (WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt,
        ContinuousLinearMap.comp_apply,
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    rw [Function.comp_apply, hcomp v, hcomp w]
    simp only [g₂, gS, g₀, ContMDiffRiemannianMetric.rescale_inner, sphereRoundMetric_inner,
      sphereRoundMetricOfRadius_inner, inner_tangentSpace_sphere]
  have heq_S2 : ∫ x, φ x.ofWithMetric ∂riemannianVolume (𝓡 m) (WithMetric gS) =
      ∫ y, φ y.ofWithMetric ∂riemannianVolume (𝓡 m) (WithMetric g₂) := by
    have h1 := hmp_Ψ.integral_comp Ψ.measurableEmbedding (fun y : WithMetric g₂ ↦ φ y.ofWithMetric)
    simpa only [hΨ_eq, Function.comp_apply, WithMetric.ofWithMetric_toWithMetric] using h1
  rw [heq_S2]
  dsimp only [g₂]
  rw [WithMetric.integral_riemannianVolume_rescale (I := 𝓡 m) (g := g₀)
      (f := fun _ ↦ r ^ 2) (hf := contMDiff_const) (hf_pos := fun _ ↦ pow_pos hr 2),
    finrank_euclideanSpace_fin]
  have hrpow : (r ^ 2) ^ ((m : ℝ) / 2) = r ^ m := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
      show (2 : ℕ) * ((m : ℝ) / 2) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
  simp_rw [hrpow, smul_eq_mul]
  rw [integral_const_mul]
  congr 1
  have hmp₀ : MeasurePreserving (WithMetric.homeomorph g₀)
      (riemannianVolume (𝓡 m) (WithMetric g₀))
      (riemannianVolume (𝓡 m) (sphere (0 : E) 1)) := by
    refine (WithMetric.homeomorph g₀).measurePreserving_riemannianVolume
      (I := 𝓡 m) (I' := 𝓡 m) fun x v w ↦ ?_
    rw [WithMetric.coe_homeomorph, WithMetric.inner_def, sphereRoundMetric_inner,
      inner_tangentSpace_sphere]
  simpa only [WithMetric.coe_homeomorph] using
    (hmp₀.integral_comp (WithMetric.homeomorph g₀).measurableEmbedding φ)

/-- The total Riemannian volume of `WithMetric (sphereRoundMetricOfRadius r hr)` (`m ≥ 1`) is
`r ^ m * roundSphereVolume m`. -/
theorem riemannianTotalVolume_sphereRoundMetricOfRadius (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    riemannianTotalVolume (𝓡 m)
        (WithMetric (sphereRoundMetricOfRadius (E := E) (n := m) r hr)) =
      r ^ m * roundSphereVolume m := by
  have h1 := integral_sphereRoundMetricOfRadius (E := E) (m := m) hr (fun _ ↦ (1 : ℝ))
  simpa only [integral_const, smul_eq_mul, mul_one, ← riemannianTotalVolume_def,
    riemannianTotalVolume_sphere hm] using h1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise rescaling of the squared gradient norm on
`WithMetric (sphereRoundMetricOfRadius r hr)`:
`‖∇_{S^m(r)} u (toWithMetric x)‖² = r⁻² * ‖∇_{S^m(1)} (u ∘ toWithMetric) x‖²`. -/
theorem norm_sq_mgradient_sphereRoundMetricOfRadius {r : ℝ} (hr : 0 < r)
    (u : WithMetric (sphereRoundMetricOfRadius (E := E) (n := m) r hr) → ℝ)
    (x : sphere (0 : E) 1) :
    let gS := sphereRoundMetricOfRadius (E := E) (n := m) r hr
    ‖Manifold.mgradient (𝓡 m) u (WithMetric.toWithMetric gS x)‖ ^ 2 =
      (r ^ 2)⁻¹ * ‖Manifold.mgradient (𝓡 m) (u ∘ WithMetric.toWithMetric gS) x‖ ^ 2 := by
  dsimp only
  let gS := sphereRoundMetricOfRadius (E := E) (n := m) r hr
  set u₀ : sphere (0 : E) 1 → ℝ := u ∘ WithMetric.toWithMetric gS
  have hu_eq : u = u₀ ∘ WithMetric.ofWithMetric := funext fun y ↦ by simp [u₀, gS]
  set yS := WithMetric.toWithMetric gS x
  set vS := Manifold.mgradient (𝓡 m) u yS
  set w₀ := Manifold.mgradient (𝓡 m) u₀ x
  have hv_eq : mfderiv (𝓡 m) (𝓡 m) WithMetric.ofWithMetric yS vS = (r ^ 2)⁻¹ • w₀ := by
    refine ext_inner_right ℝ fun z ↦ ?_
    have h1 := Manifold.inner_mgradient (I := 𝓡 m) (f := u) (x := yS)
      (mfderiv (𝓡 m) (𝓡 m) (WithMetric.toWithMetric gS) x z)
    rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric] at h1
    change gS.inner x (mfderiv (𝓡 m) (𝓡 m) WithMetric.ofWithMetric yS vS) z = _ at h1
    rw [sphereRoundMetricOfRadius_inner] at h1
    have h2 : mvfderiv (𝓡 m) u yS (mfderiv (𝓡 m) (𝓡 m) (WithMetric.toWithMetric gS) x z) =
        mvfderiv (𝓡 m) u₀ x z := by
      rw [hu_eq, WithMetric.mvfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    rw [h2, ← Manifold.inner_mgradient] at h1
    rw [real_inner_smul_left]
    exact mul_left_cancel₀ (pow_pos hr 2).ne'
      (by linear_combination h1 - (mul_inv_cancel₀ (pow_pos hr 2).ne') * inner ℝ w₀ z)
  rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def]
  change gS.inner x (mfderiv (𝓡 m) (𝓡 m) WithMetric.ofWithMetric yS vS)
    (mfderiv (𝓡 m) (𝓡 m) WithMetric.ofWithMetric yS vS) = _
  rw [sphereRoundMetricOfRadius_inner, hv_eq, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [(pow_pos hr 2).ne']

end SphereOfRadius

end TauCeti.Yamabe
