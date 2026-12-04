module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Partial and Directional Differentiability on Finite-Dimensional Euclidean Spaces

This module develops finite-dimensional total differentiability and directional/partial
derivative characterizations for functions defined on an open subset
`Ω ⊆ EuclideanSpace k (Fin d)` (for any `[RCLike k]`, covering both `ℝ` and `ℂ`, and any
`d : ℕ` including `d = 0`), valued in an arbitrary normed `k`-vector space `F`.

## Main declarations

- `EuclideanSpace.coordLinearMap`: the continuous `k`-linear map
  `EuclideanSpace k (Fin d) →L[k] F` sending `ξ ↦ ∑ i : Fin d, ξ i • v i`, together with its
  evaluation and characterization API (`coordLinearMap_apply`, `coordLinearMap_single`,
  `coordLinearMap_zero`, `coordLinearMap_eq_of_apply_single`, `eq_sum_single`,
  `apply_eq_sum_single`).
- `EuclideanSpace.hasFDerivAt_iff_tendsto_inv_norm_mul`,
  `EuclideanSpace.hasFDerivAt_iff_tendsto_inv_norm_smul`,
  `EuclideanSpace.hasFDerivAt_iff_tendsto_inv_norm_k_smul`,
  `EuclideanSpace.hasLineDerivAt_iff_tendsto_inv_smul`,
  `EuclideanSpace.hasLineDerivAt_of_hasFDerivAt`: limit characterizations of Fréchet and
  directional derivatives.
- `EuclideanSpace.hasFDerivAt_of_continuousAt_hasLineDerivAt_single`: existence of continuous
  coordinate directional derivatives in an open neighborhood implies Fréchet differentiability,
  with Fréchet derivative given by `coordLinearMap`.
- `EuclideanSpace.differentiableOn_of_continuousOn_hasLineDerivAt_single`: open-set version
  producing `DifferentiableOn k g Ω` and the explicit derivative formula at every point.
- `EuclideanSpace.fderiv_apply_eq_sum_lineDeriv`: expansion of `fderiv k g x v` in terms of
  coordinate directional derivatives.
- `EuclideanSpace.continuousOn_fderiv_uncurry_iff_forall_single`: joint continuity of
  `(y, v) ↦ fderiv k g y v` on `Ω ×ˢ Set.univ` is equivalent to continuity of every coordinate
  directional derivative on `Ω`.
- `EuclideanSpace.conj_hasFDerivAt_real`, `EuclideanSpace.conj_hasLineDerivAt_real`,
  `EuclideanSpace.not_lineDifferentiableAt_complex_conj`,
  `EuclideanSpace.not_differentiableAt_complex_conj`: separation witness showing that complex
  conjugation is `ℝ`-Fréchet differentiable (and `ℝ`-line-differentiable in every direction) yet
  fails `ℂ`-directional differentiability in direction `1` and `ℂ`-differentiability at every
  point.
-/

open Filter Set Topology
open scoped ComplexConjugate

namespace EuclideanSpace

section CoordLinearMap

variable {k F : Type*} [RCLike k] [NormedAddCommGroup F] [NormedSpace k F] {d : ℕ}

/-- The continuous `k`-linear map on `EuclideanSpace k (Fin d)` sending a coordinate vector `ξ`
to the linear combination `∑ i : Fin d, ξ i • v i`. -/
@[expose]
public noncomputable def coordLinearMap (v : Fin d → F) : EuclideanSpace k (Fin d) →L[k] F :=
  ∑ i : Fin d, (EuclideanSpace.proj i).smulRight (v i)

/-- Definitional unfolding of `EuclideanSpace.coordLinearMap`. -/
public theorem coordLinearMap_def (v : Fin d → F) :
    coordLinearMap (k := k) v = ∑ i : Fin d, (EuclideanSpace.proj i).smulRight (v i) :=
  rfl

@[simp]
public theorem coordLinearMap_apply (v : Fin d → F) (ξ : EuclideanSpace k (Fin d)) :
    coordLinearMap (k := k) v ξ = ∑ i : Fin d, ξ i • v i := by
  simp [coordLinearMap_def]

/-- Evaluating `coordLinearMap v` on a standard basis vector `EuclideanSpace.single i a` yields
`a • v i`. -/
public theorem coordLinearMap_single (v : Fin d → F) (i : Fin d) (a : k) :
    coordLinearMap (k := k) v (EuclideanSpace.single i a) = a • v i := by
  simp [coordLinearMap_apply]

@[simp]
public theorem coordLinearMap_zero :
    coordLinearMap (k := k) (F := F) (d := d) 0 = 0 := by
  ext ξ
  simp

/-- Any `ξ : EuclideanSpace k (Fin d)` is the coordinate sum of standard basis vectors. -/
public theorem eq_sum_single (ξ : EuclideanSpace k (Fin d)) :
    ξ = ∑ i : Fin d, ξ i • EuclideanSpace.single i (1 : k) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- A continuous `k`-linear map on `EuclideanSpace k (Fin d)` expands along the standard
coordinate vectors `EuclideanSpace.single i 1`. -/
public theorem apply_eq_sum_single (L : EuclideanSpace k (Fin d) →L[k] F)
    (ξ : EuclideanSpace k (Fin d)) :
    L ξ = ∑ i : Fin d, ξ i • L (EuclideanSpace.single i (1 : k)) := by
  conv_lhs => rw [eq_sum_single ξ]
  simp [map_sum, map_smul]

@[simp]
public theorem coordLinearMap_eq_of_apply_single (L : EuclideanSpace k (Fin d) →L[k] F) :
    coordLinearMap (k := k) (fun i ↦ L (EuclideanSpace.single i (1 : k))) = L := by
  ext ξ
  rw [coordLinearMap_apply, ← apply_eq_sum_single]

end CoordLinearMap

section LimitCharacterizations

variable {k E F : Type*} [RCLike k] [NormedAddCommGroup E] [NormedSpace k E]
  [NormedAddCommGroup F] [NormedSpace k F]

/-- Fréchet differentiability of `g` at `x` with derivative `L` is equivalent to
`‖ξ - x‖⁻¹ * ‖g ξ - g x - L (ξ - x)‖ → 0` along `𝓝[≠] x`. -/
public theorem hasFDerivAt_iff_tendsto_inv_norm_mul {g : E → F} {L : E →L[k] F} {x : E} :
    HasFDerivAt g L x ↔
      Tendsto (fun ξ ↦ ‖ξ - x‖⁻¹ * ‖g ξ - g x - L (ξ - x)‖) (𝓝[≠] x) (𝓝 0) := by
  rw [hasFDerivAt_iff_tendsto]
  constructor
  · exact fun h ↦ h.mono_left nhdsWithin_le_nhds
  · intro h
    rw [← pure_sup_nhdsNE x, tendsto_sup]
    refine ⟨?_, h⟩
    have h0 : ‖x - x‖⁻¹ * ‖g x - g x - L (x - x)‖ = 0 := by simp
    simpa [h0] using
      tendsto_pure_nhds (fun ξ : E ↦ ‖ξ - x‖⁻¹ * ‖g ξ - g x - L (ξ - x)‖) x

/-- Fréchet differentiability of `g` at `x` with derivative `L` is equivalent to the real-norm
normalized difference quotient tending to `0` along `𝓝[≠] x`. -/
public theorem hasFDerivAt_iff_tendsto_inv_norm_smul [NormedSpace ℝ F]
    {g : E → F} {L : E →L[k] F} {x : E} :
    HasFDerivAt g L x ↔
      Tendsto (fun ξ ↦ (‖ξ - x‖ : ℝ)⁻¹ • (g ξ - g x - L (ξ - x))) (𝓝[≠] x) (𝓝 0) := by
  rw [hasFDerivAt_iff_tendsto_inv_norm_mul]
  conv_rhs => rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun ξ : E ↦ ‖(‖ξ - x‖ : ℝ)⁻¹ • (g ξ - g x - L (ξ - x))‖) =
      fun ξ : E ↦ ‖ξ - x‖⁻¹ * ‖g ξ - g x - L (ξ - x)‖ := by
    funext ξ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  rw [hnorm]

/-- Fréchet differentiability of `g` at `x` with derivative `L` is equivalent to the `k`-cast
norm-normalized difference quotient tending to `0` along `𝓝[≠] x`. -/
public theorem hasFDerivAt_iff_tendsto_inv_norm_k_smul {g : E → F} {L : E →L[k] F} {x : E} :
    HasFDerivAt g L x ↔
      Tendsto (fun ξ ↦ ((‖ξ - x‖ : ℝ) : k)⁻¹ • (g ξ - g x - L (ξ - x))) (𝓝[≠] x) (𝓝 0) := by
  rw [hasFDerivAt_iff_tendsto_inv_norm_mul]
  conv_rhs => rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun ξ : E ↦ ‖((‖ξ - x‖ : ℝ) : k)⁻¹ • (g ξ - g x - L (ξ - x))‖) =
      fun ξ : E ↦ ‖ξ - x‖⁻¹ * ‖g ξ - g x - L (ξ - x)‖ := by
    funext ξ
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  rw [hnorm]

/-- Directional differentiability of `g` at `x` in direction `v` with value `w` is equivalent to
the difference quotient `t⁻¹ • (g (x + t • v) - g x)` tending to `w` along `𝓝[≠] 0`. -/
public theorem hasLineDerivAt_iff_tendsto_inv_smul {g : E → F} {w : F} {x v : E} :
    HasLineDerivAt k g w x v ↔
      Tendsto (fun t : k ↦ t⁻¹ • (g (x + t • v) - g x)) (𝓝[≠] 0) (𝓝 w) :=
  hasLineDerivAt_iff_tendsto_slope_zero

/-- A Fréchet derivative `L` at `x` yields the directional derivative `L v` in every
direction `v`. -/
public theorem hasLineDerivAt_of_hasFDerivAt {g : E → F} {L : E →L[k] F} {x : E}
    (hg : HasFDerivAt g L x) (v : E) :
    HasLineDerivAt k g (L v) x v :=
  hg.hasLineDerivAt v

end LimitCharacterizations

section PartialToFrechet

variable {k : Type*} {d : ℕ}

/-- Coordinate-prefix point replacing the first `m` coordinates of `x` by those of `ξ`. -/
private noncomputable def prefixPoint (x ξ : EuclideanSpace k (Fin d)) (m : ℕ) :
    EuclideanSpace k (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ if (j : ℕ) < m then ξ j else x j

private lemma prefixPoint_zero (x ξ : EuclideanSpace k (Fin d)) :
    prefixPoint x ξ 0 = x := by
  ext j
  simp [prefixPoint]

private lemma prefixPoint_self (x ξ : EuclideanSpace k (Fin d)) :
    prefixPoint x ξ d = ξ := by
  ext j
  simp [prefixPoint]

private lemma telescope_sub_eq_sum {F : Type*} [AddCommGroup F]
    (g : EuclideanSpace k (Fin d) → F) (x ξ : EuclideanSpace k (Fin d)) :
    g ξ - g x =
      ∑ i : Fin d, (g (prefixPoint x ξ (i.1 + 1)) - g (prefixPoint x ξ i.1)) := by
  have htele : ∀ n : ℕ, n ≤ d →
      ∑ i ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < n),
        (g (prefixPoint x ξ (i.1 + 1)) - g (prefixPoint x ξ i.1)) =
      g (prefixPoint x ξ n) - g (prefixPoint x ξ 0) := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      have hm : m ≤ d := Nat.le_of_succ_le hn
      let i0 : Fin d := ⟨m, hn⟩
      have hfilt :
          Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m + 1) =
            insert i0 (Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i0]
        omega
      have hnotmem : i0 ∉ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m) := by
        simp [i0]
      rw [hfilt, Finset.sum_insert hnotmem, ih hm]
      simp [i0]
  have hfull := htele d le_rfl
  have huniv : Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < d) = Finset.univ := by
    ext j
    simp
  rw [huniv, prefixPoint_self, prefixPoint_zero] at hfull
  exact hfull.symm

private lemma exists_pos_le_all {δ₀ : ℝ} {δ : Fin d → ℝ}
    (hδ₀ : 0 < δ₀) (hδ : ∀ i : Fin d, 0 < δ i) :
    ∃ r > 0, r ≤ δ₀ ∧ ∀ i : Fin d, r ≤ δ i := by
  classical
  refine ⟨(Finset.univ.image δ).fold min δ₀ id, ?_, ?_, ?_⟩
  · have haux : ∀ s : Finset ℝ, (∀ a ∈ s, 0 < a) → 0 < s.fold min δ₀ id := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simpa using hδ₀
      | @insert a s _ ih =>
        rw [Finset.fold_insert_idem]
        exact lt_min (hs a (Finset.mem_insert_self a s))
          (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
    refine haux _ fun a ha ↦ ?_
    rcases Finset.mem_image.mp ha with ⟨i, -, rfl⟩
    exact hδ i
  · have haux : ∀ s : Finset ℝ, s.fold min δ₀ id ≤ δ₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s _ ih =>
        rw [Finset.fold_insert_idem]
        exact le_trans (min_le_right _ _) ih
    exact haux _
  · intro i
    have hmem : δ i ∈ Finset.univ.image δ := Finset.mem_image_of_mem δ (Finset.mem_univ i)
    have haux : ∀ s : Finset ℝ, ∀ a ∈ s, s.fold min δ₀ id ≤ a := by
      intro s a ha
      induction s using Finset.induction_on with
      | empty => cases ha
      | @insert b s _ ih =>
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih ha')
    exact haux _ (δ i) hmem

variable [RCLike k] {F : Type*} [NormedAddCommGroup F] [NormedSpace k F]

private lemma prefixPoint_succ (x ξ : EuclideanSpace k (Fin d)) (i : Fin d) :
    prefixPoint x ξ (i.1 + 1) =
      prefixPoint x ξ i.1 + (ξ i - x i) • EuclideanSpace.single i (1 : k) := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [prefixPoint]
  · have hlt : j ≤ i ↔ j < i := by
      exact ⟨fun h ↦ lt_of_le_of_ne h hji, le_of_lt⟩
    simp [prefixPoint, hji, hlt]

private lemma norm_prefixPoint_add_smul_sub_le (x ξ : EuclideanSpace k (Fin d)) (i : Fin d)
    {t : k} (ht : ‖t‖ ≤ ‖ξ i - x i‖) :
    ‖prefixPoint x ξ i.1 + t • EuclideanSpace.single i (1 : k) - x‖ ≤ ‖ξ - x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hji : j = i
  · subst hji
    have hval :
        (prefixPoint x ξ j.1 + t • EuclideanSpace.single j (1 : k) - x) j = t := by
      simp [prefixPoint]
    rw [hval, PiLp.sub_apply]
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using ht)
  · by_cases hjm : j < i
    · have hval :
          (prefixPoint x ξ i.1 + t • EuclideanSpace.single i (1 : k) - x) j = ξ j - x j := by
        simp [prefixPoint, hji, hjm]
      rw [hval, PiLp.sub_apply]
    · have hval :
          (prefixPoint x ξ i.1 + t • EuclideanSpace.single i (1 : k) - x) j = 0 := by
        simp [prefixPoint, hji, hjm]
      rw [hval]
      simp

/-- If all coordinate directional derivatives of `g` exist on an open set `Ω` and are continuous
at `x ∈ Ω`, then `g` is Fréchet differentiable at `x` with derivative
`coordLinearMap (fun i ↦ D i x)`. -/
public theorem hasFDerivAt_of_continuousAt_hasLineDerivAt_single
    {Ω : Set (EuclideanSpace k (Fin d))} {g : EuclideanSpace k (Fin d) → F}
    {D : Fin d → EuclideanSpace k (Fin d) → F} {x : EuclideanSpace k (Fin d)}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hD : ∀ i : Fin d, ∀ y ∈ Ω, HasLineDerivAt k g (D i y) y (EuclideanSpace.single i (1 : k)))
    (hcont : ∀ i : Fin d, ContinuousAt (D i) x) :
    HasFDerivAt g (coordLinearMap (k := k) (fun i ↦ D i x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀pos, hball₀⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hδi : ∀ i : Fin d, ∃ δ > 0, ∀ y ∈ Metric.ball x δ,
      ‖D i y - D i x‖ ≤ ε / ((d : ℝ) + 1) := by
    intro i
    have hε' : 0 < ε / ((d : ℝ) + 1) := div_pos hε (by positivity)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp (hcont i) (ε / ((d : ℝ) + 1)) hε'
    exact ⟨δ, hδpos, fun y hy ↦ (dist_eq_norm (D i y) (D i x) ▸ hδ hy).le⟩
  choose δ hδpos hδbound using hδi
  obtain ⟨δmin, hδmin_pos, hδmin_le₀, hδmin_le⟩ := exists_pos_le_all hδ₀pos hδpos
  filter_upwards [Metric.ball_mem_nhds x hδmin_pos] with ξ hξ
  have hξ_norm : ‖ξ - x‖ < δmin := by simpa [Metric.mem_ball, dist_eq_norm] using hξ
  have hdecomp :
      g ξ - g x - coordLinearMap (k := k) (fun i ↦ D i x) (ξ - x) =
        ∑ i : Fin d,
          (g (prefixPoint x ξ (i.1 + 1)) - g (prefixPoint x ξ i.1) - (ξ i - x i) • D i x) := by
    rw [telescope_sub_eq_sum g x ξ, coordLinearMap_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [PiLp.sub_apply]
  rw [hdecomp]
  have hterm : ∀ i : Fin d,
      ‖g (prefixPoint x ξ (i.1 + 1)) - g (prefixPoint x ξ i.1) - (ξ i - x i) • D i x‖ ≤
        (ε / ((d : ℝ) + 1)) * ‖ξ i - x i‖ := by
    intro i
    let e_i : EuclideanSpace k (Fin d) := EuclideanSpace.single i (1 : k)
    let p_i : EuclideanSpace k (Fin d) := prefixPoint x ξ i.1
    let φ : k → F := fun t ↦ g (p_i + t • e_i) - t • D i x
    let S : Set k := Metric.closedBall (0 : k) ‖ξ i - x i‖
    have hSconv : Convex ℝ S := convex_closedBall 0 _
    have h0S : (0 : k) ∈ S := Metric.mem_closedBall_self (norm_nonneg _)
    have htS : (ξ i - x i) ∈ S := by simp [S, Metric.mem_closedBall]
    have hmem_ball : ∀ t ∈ S, p_i + t • e_i ∈ Metric.ball x δmin := by
      intro t ht
      have ht_norm : ‖t‖ ≤ ‖ξ i - x i‖ := by simpa [S, Metric.mem_closedBall] using ht
      rw [Metric.mem_ball, dist_eq_norm]
      exact (norm_prefixPoint_add_smul_sub_le x ξ i ht_norm).trans_lt hξ_norm
    have hφ_deriv : ∀ t ∈ S, HasDerivWithinAt φ (D i (p_i + t • e_i) - D i x) S t := by
      intro t ht
      have hyΩ : p_i + t • e_i ∈ Ω :=
        hball₀ (Metric.ball_subset_ball hδmin_le₀ (hmem_ball t ht))
      have hline : HasDerivAt (fun s : k ↦ g (p_i + t • e_i + s • e_i)) (D i (p_i + t • e_i)) 0 :=
        hD i (p_i + t • e_i) hyΩ
      have hshift : HasDerivAt (fun u : k ↦ g (p_i + u • e_i)) (D i (p_i + t • e_i)) t := by
        have hcomp := hline.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
        have heq : ((fun s : k ↦ g (p_i + t • e_i + s • e_i)) ∘ fun u : k ↦ u - t) =
            fun u : k ↦ g (p_i + u • e_i) := by
          funext u
          simp only [Function.comp_apply]
          congr 1
          rw [sub_smul]
          abel
        simpa [heq] using hcomp
      have hlin : HasDerivAt (fun u : k ↦ u • D i x) (D i x) t := by
        simpa using (hasDerivAt_id t).smul_const (D i x)
      exact (hshift.sub hlin).hasDerivWithinAt
    have hφ_bound : ∀ t ∈ S, ‖D i (p_i + t • e_i) - D i x‖ ≤ ε / ((d : ℝ) + 1) := by
      intro t ht
      exact hδbound i _ (Metric.ball_subset_ball (hδmin_le i) (hmem_ball t ht))
    have hmvt :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bound hSconv h0S htS
    have hφ_diff :
        φ (ξ i - x i) - φ 0 =
          g (prefixPoint x ξ (i.1 + 1)) - g (prefixPoint x ξ i.1) - (ξ i - x i) • D i x := by
      simp only [φ, p_i, e_i, zero_smul, add_zero, sub_zero, prefixPoint_succ]
      abel
    rw [← hφ_diff]
    simpa only [sub_zero] using hmvt
  calc
    ‖∑ i : Fin d,
        (g (prefixPoint x ξ (i.1 + 1)) - g (prefixPoint x ξ i.1) - (ξ i - x i) • D i x)‖
      ≤ ∑ i : Fin d,
          ‖g (prefixPoint x ξ (i.1 + 1)) - g (prefixPoint x ξ i.1) - (ξ i - x i) • D i x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin d, (ε / ((d : ℝ) + 1)) * ‖ξ i - x i‖ := Finset.sum_le_sum fun i _ ↦ hterm i
    _ ≤ ∑ _i : Fin d, (ε / ((d : ℝ) + 1)) * ‖ξ - x‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcoord : ‖ξ i - x i‖ ≤ ‖ξ - x‖ := by
          simpa [PiLp.sub_apply] using PiLp.norm_apply_le (ξ - x) i
        exact mul_le_mul_of_nonneg_left hcoord (by positivity)
    _ = ((d : ℝ) / ((d : ℝ) + 1)) * (ε * ‖ξ - x‖) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 1 * (ε * ‖ξ - x‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hε.le (norm_nonneg _))
        rw [div_le_one (by positivity)]
        linarith
    _ = ε * ‖ξ - x‖ := one_mul _

/-- If all coordinate directional derivatives of `g` exist and are continuous on an open set `Ω`,
then `g` is `k`-differentiable on `Ω` and has explicit Fréchet derivative
`coordLinearMap (fun i ↦ D i x)` at every `x ∈ Ω`. -/
public theorem differentiableOn_of_continuousOn_hasLineDerivAt_single
    {Ω : Set (EuclideanSpace k (Fin d))} {g : EuclideanSpace k (Fin d) → F}
    {D : Fin d → EuclideanSpace k (Fin d) → F}
    (hΩ : IsOpen Ω)
    (hD : ∀ i : Fin d, ∀ y ∈ Ω, HasLineDerivAt k g (D i y) y (EuclideanSpace.single i (1 : k)))
    (hcont : ∀ i : Fin d, ContinuousOn (D i) Ω) :
    DifferentiableOn k g Ω ∧
      ∀ x ∈ Ω, HasFDerivAt g (coordLinearMap (k := k) (fun i ↦ D i x)) x := by
  have hderiv : ∀ x ∈ Ω, HasFDerivAt g (coordLinearMap (k := k) (fun i ↦ D i x)) x := fun x hx ↦
    hasFDerivAt_of_continuousAt_hasLineDerivAt_single hΩ hx hD
      fun i ↦ (hcont i x hx).continuousAt (hΩ.mem_nhds hx)
  exact ⟨fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt, hderiv⟩

/-- For a function differentiable at `x`, the Fréchet derivative applied to `v` is the
coordinate linear combination of the coordinate directional derivatives. -/
public theorem fderiv_apply_eq_sum_lineDeriv {g : EuclideanSpace k (Fin d) → F}
    {x : EuclideanSpace k (Fin d)} (hg : DifferentiableAt k g x)
    (v : EuclideanSpace k (Fin d)) :
    fderiv k g x v = ∑ i : Fin d, v i • lineDeriv k g x (EuclideanSpace.single i (1 : k)) := by
  rw [apply_eq_sum_single (fderiv k g x) v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hg.lineDeriv_eq_fderiv]

/-- For a function differentiable on an open set `Ω`, joint continuity of
`(y, v) ↦ fderiv k g y v` on `Ω ×ˢ Set.univ` is equivalent to continuity of every coordinate
directional derivative on `Ω`. -/
public theorem continuousOn_fderiv_uncurry_iff_forall_single
    {Ω : Set (EuclideanSpace k (Fin d))} {g : EuclideanSpace k (Fin d) → F}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn k g Ω) :
    ContinuousOn (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦
        fderiv k g p.1 p.2) (Ω ×ˢ Set.univ) ↔
      ∀ i : Fin d, ContinuousOn (fun y ↦ lineDeriv k g y (EuclideanSpace.single i (1 : k))) Ω := by
  have hdiff : ∀ y ∈ Ω, DifferentiableAt k g y := fun y hy ↦
    (hg y hy).differentiableAt (hΩ.mem_nhds hy)
  constructor
  · intro hcont i
    have hcomp : ContinuousOn (fun y ↦ fderiv k g y (EuclideanSpace.single i (1 : k))) Ω := by
      refine hcont.comp (continuousOn_id.prodMk continuousOn_const) ?_
      intro y hy
      exact ⟨hy, trivial⟩
    refine hcomp.congr fun y hy ↦ ?_
    exact (hdiff y hy).lineDeriv_eq_fderiv
  · intro hcont
    have hsum : ContinuousOn (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦
        ∑ i : Fin d, p.2 i • lineDeriv k g p.1 (EuclideanSpace.single i (1 : k)))
        (Ω ×ˢ Set.univ) := by
      have hterm : ∀ i : Fin d,
          ContinuousOn (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦
              p.2 i • lineDeriv k g p.1 (EuclideanSpace.single i (1 : k)))
            (Ω ×ˢ Set.univ) := by
        intro i
        have hcoord : ContinuousOn (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦
            p.2 i) (Ω ×ˢ Set.univ) :=
          ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
        have hpartial : ContinuousOn (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦
            lineDeriv k g p.1 (EuclideanSpace.single i (1 : k))) (Ω ×ˢ Set.univ) :=
          (hcont i).comp continuousOn_fst (fun p hp ↦ hp.1)
        exact hcoord.smul hpartial
      have hfin : ∀ s : Finset (Fin d),
          ContinuousOn (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦
              ∑ i ∈ s, p.2 i • lineDeriv k g p.1 (EuclideanSpace.single i (1 : k)))
            (Ω ×ˢ Set.univ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | @insert a s ha ih =>
          have hadd :
              ContinuousOn (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦
                  p.2 a • lineDeriv k g p.1 (EuclideanSpace.single a (1 : k)) +
                    ∑ i ∈ s, p.2 i • lineDeriv k g p.1 (EuclideanSpace.single i (1 : k)))
                (Ω ×ˢ Set.univ) := (hterm a).add ih
          simpa only [Finset.sum_insert ha] using hadd
      exact hfin Finset.univ
    refine hsum.congr fun p hp ↦ ?_
    exact fderiv_apply_eq_sum_lineDeriv (hdiff p.1 hp.1) p.2

end PartialToFrechet

section ComplexConjugationWitness

/-- Complex conjugation is `ℝ`-Fréchet differentiable at every `z : ℂ` with derivative
`Complex.conjCLE`. -/
public theorem conj_hasFDerivAt_real (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ conj w) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt

/-- Complex conjugation is `ℝ`-directionally differentiable at every `z : ℂ` in every
direction `v : ℂ`, with directional derivative `conj v`. -/
public theorem conj_hasLineDerivAt_real (z v : ℂ) :
    HasLineDerivAt ℝ (fun w : ℂ ↦ conj w) (conj v) z v :=
  (conj_hasFDerivAt_real z).hasLineDerivAt v

/-- Complex conjugation is not `ℂ`-directionally differentiable in direction `1` at any
`z : ℂ`. -/
public theorem not_lineDifferentiableAt_complex_conj (z : ℂ) :
    ¬ LineDifferentiableAt ℂ (fun w : ℂ ↦ conj w) z (1 : ℂ) := by
  intro h
  have hw := h.hasLineDerivAt
  rw [hasLineDerivAt_iff_tendsto_slope_zero] at hw
  set w : ℂ := lineDeriv ℂ (fun u : ℂ ↦ conj u) z (1 : ℂ)
  have hreal : Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹ • (conj (z + (t : ℂ) • (1 : ℂ)) - conj z)))
      (𝓝[≠] (0 : ℝ)) (𝓝 w) := by
    have hmap : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr ht
    exact hw.comp hmap
  have himag : Tendsto (fun t : ℝ ↦
      (((t : ℂ) * Complex.I)⁻¹ • (conj (z + ((t : ℂ) * Complex.I) • (1 : ℂ)) - conj z)))
      (𝓝[≠] (0 : ℝ)) (𝓝 w) := by
    have hmap : Tendsto (fun t : ℝ ↦ (t : ℂ) * Complex.I) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ (t : ℂ) * Complex.I) (𝓝 (0 : ℝ)) (𝓝 (0 * Complex.I)) :=
          (Complex.continuous_ofReal.tendsto 0).mul tendsto_const_nhds
        simpa using h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
    exact hw.comp hmap
  have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 w) := by
    refine hreal.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp [smul_eq_mul, map_add, Complex.conj_ofReal, inv_mul_cancel₀ ht']
  have hneg1 : Tendsto (fun _ : ℝ ↦ (-1 : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 w) := by
    refine himag.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [smul_eq_mul, mul_one, map_add, add_sub_cancel_left, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    field_simp [ht', Complex.I_ne_zero]
  have hw1 : (1 : ℂ) = w := tendsto_nhds_unique tendsto_const_nhds h1
  have hwneg1 : (-1 : ℂ) = w := tendsto_nhds_unique tendsto_const_nhds hneg1
  have hcontra : (1 : ℂ) = -1 := hw1.trans hwneg1.symm
  norm_num at hcontra

/-- Complex conjugation is not `ℂ`-Fréchet differentiable at any `z : ℂ`. -/
public theorem not_differentiableAt_complex_conj (z : ℂ) :
    ¬ DifferentiableAt ℂ (fun w : ℂ ↦ conj w) z := fun h ↦
  not_lineDifferentiableAt_complex_conj z h.lineDifferentiableAt

end ComplexConjugationWitness

end EuclideanSpace
