module

public import PaperLib.Geometry.CirclePacking.Mobius
public import PaperLib.Geometry.Packing.HyperbolicPackingAngles

import Mathlib.Topology.Order.IntermediateValue

/-!
# Hyperbolic Disk Parameters, Möbius Pair Rigidity, and Tangent Triples

Establishes the hyperbolic geometry of mutually externally tangent disks in the Poincaré disk
$\mathbb{D}$:

1. **Hyperbolic disk parameter (`PaperLib.CirclePacking.diskParam`)**: assigns to each disk
   $B(a, r) \subseteq \mathbb{D}$ its Möbius-invariant parameter
   $s(a, r) = ((1 - r)^2 - \|a\|^2) / ((1 + r)^2 - \|a\|^2) \in [0, 1)$, vanishing iff the disk is
   a horocycle ($\|a\| + r = 1$).
2. **Group laws and orientation preservation**: composition and inverse laws for `diskMobius`,
   preservation of external tangency, and preservation of positive triple orientation
   (`PaperLib.CirclePacking.IsPosOrientedTriple`) via a homotopy-IVT argument.
3. **Uniform tangency-at-origin normalization and unique oriented third disk**: every externally
   tangent pair $(C_0, C_1)$ in $\overline{\mathbb{D}}$ (interior or horocycle, without case
   splits) is carried by a unique `diskMobius` automorphism to the canonical pair touching at $0$,
   yielding both Möbius pair rigidity (`PaperLib.CirclePacking.exists_diskMobius_of_tangent_pair`)
   and the unique positively oriented third tangent disk
   (`PaperLib.CirclePacking.existsUnique_third_disk`).
4. **Origin angle formula (`PaperLib.CirclePacking.ccwAngle_eq_hypAngle_of_origin`)**: when
   $C_0$ is centered at $0$, the counterclockwise angle from $C_1$ to $C_2$ equals
   `hypAngle (diskParam 0 r₀) (diskParam c₁ r₁) (diskParam c₂ r₂)`.

## Main definitions

* `PaperLib.CirclePacking.diskParam`: Möbius-invariant hyperbolic radius parameter of a disk in
  $\overline{\mathbb{D}}$.
* `PaperLib.CirclePacking.IsPosOrientedTriple`: strict counterclockwise orientation predicate for
  three centers in $\mathbb{C}$.

## Main results

* `PaperLib.CirclePacking.diskParam_diskMobius`: Möbius invariance of `diskParam`.
* `PaperLib.CirclePacking.diskMobius_preserves_isPosOrientedTriple`: every `diskMobius` preserves
  the orientation of mutually externally tangent triples.
* `PaperLib.CirclePacking.exists_diskMobius_of_tangent_pair`,
  `PaperLib.CirclePacking.eq_of_diskMobius_eq_on_tangent_pair`: transitivity and rigidity of
  `diskMobius` on externally tangent pairs.
* `PaperLib.CirclePacking.existsUnique_third_disk`: existence and uniqueness of the positively
  oriented third mutually tangent disk with prescribed parameter `s₂ ∈ [0, 1)`.
* `PaperLib.CirclePacking.ccwAngle_eq_hypAngle_of_origin`: exact identification of `ccwAngle` with
  `hypAngle` at the origin.

## References

* K. Stephenson (2005), *Introduction to Circle Packing: The Theory of Discrete Analytic
  Functions*, Cambridge University Press, Chapters 3--6 (ISBN `978-0-521-82356-2`).
* A. F. Beardon and K. Stephenson (1990), *The uniformization theorem for circle packings*,
  *Indiana University Mathematics Journal* **39**, no. 4, 1383--1425
  (DOI: `10.1512/iumj.1990.39.39062`).
-/

public section

namespace PaperLib.CirclePacking

open PlanarPacking

/-! ### 1. Hyperbolic Disk Parameter and Möbius Invariance -/

section DiskParam

/-- The Möbius-invariant hyperbolic radius parameter `s ∈ [0, 1)` of a disk `B(a, r) ⊆ 𝔻`,
defined by `((1 - r)^2 - ‖a‖^2) / ((1 + r)^2 - ‖a‖^2)`. Equals `0` iff `‖a‖ + r = 1`
(a boundary horocycle). -/
noncomputable def diskParam (a : ℂ) (r : ℝ) : ℝ :=
  ((1 - r) ^ 2 - ‖a‖ ^ 2) / ((1 + r) ^ 2 - ‖a‖ ^ 2)

/-- Definitional unfolding of `diskParam`. -/
lemma diskParam_def (a : ℂ) (r : ℝ) :
    diskParam a r = ((1 - r) ^ 2 - ‖a‖ ^ 2) / ((1 + r) ^ 2 - ‖a‖ ^ 2) := by rfl

lemma diskParam_denom_pos {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) :
    0 < (1 + r) ^ 2 - ‖a‖ ^ 2 := by
  have h1 : ‖a‖ < 1 + r := by linarith
  have h2 : 0 ≤ ‖a‖ := norm_nonneg a
  nlinarith

lemma diskParam_nonneg {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) :
    0 ≤ diskParam a r := by
  unfold diskParam
  apply div_nonneg _ (diskParam_denom_pos hr ha).le
  have h0 : 0 ≤ ‖a‖ := norm_nonneg a
  nlinarith

lemma diskParam_lt_one {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) :
    diskParam a r < 1 := by
  unfold diskParam
  rw [div_lt_one (diskParam_denom_pos hr ha)]
  nlinarith

lemma diskParam_eq_zero_iff {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) :
    diskParam a r = 0 ↔ ‖a‖ + r = 1 := by
  unfold diskParam
  rw [div_eq_zero_iff]
  have hd : (1 + r) ^ 2 - ‖a‖ ^ 2 ≠ 0 := (diskParam_denom_pos hr ha).ne'
  simp only [hd, or_false]
  have h0 : 0 ≤ ‖a‖ := norm_nonneg a
  constructor
  · intro h
    have hfac : (1 - r - ‖a‖) * (1 - r + ‖a‖) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · linarith
  · intro h; nlinarith

lemma diskParam_pos_iff {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) :
    0 < diskParam a r ↔ ‖a‖ + r < 1 := by
  constructor
  · intro hp
    exact lt_of_le_of_ne ha (fun h ↦ hp.ne' ((diskParam_eq_zero_iff hr ha).mpr h))
  · intro hlt
    exact lt_of_le_of_ne (diskParam_nonneg hr ha)
      (fun h ↦ hlt.ne ((diskParam_eq_zero_iff hr ha).mp h.symm))

lemma diskParam_zero_center (r : ℝ) :
    diskParam 0 r = ((1 - r) / (1 + r)) ^ 2 := by
  simp [diskParam, div_pow]

private lemma diskMobiusDenom_sub_sq_sub_norm_center_num_sq_aux (w a : ℂ) (r : ℝ) :
    (diskMobiusDenom w a r - r * (1 - ‖w‖ ^ 2)) ^ 2 -
      ‖(1 + starRingEnd ℂ a * w) * (a + w) - ((r ^ 2 : ℝ) : ℂ) * w‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * ((1 - r) ^ 2 - ‖a‖ ^ 2) * diskMobiusDenom w a r := by
  rw [diskMobiusDenom_def]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma diskMobiusDenom_add_sq_sub_norm_center_num_sq_aux (w a : ℂ) (r : ℝ) :
    (diskMobiusDenom w a r + r * (1 - ‖w‖ ^ 2)) ^ 2 -
      ‖(1 + starRingEnd ℂ a * w) * (a + w) - ((r ^ 2 : ℝ) : ℂ) * w‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * ((1 + r) ^ 2 - ‖a‖ ^ 2) * diskMobiusDenom w a r := by
  rw [diskMobiusDenom_def]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Möbius invariance of `diskParam`**: every disk Möbius automorphism `diskMobius θ w`
preserves `diskParam a r`. -/
theorem diskParam_diskMobius (θ : ℝ) {w a : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) :
    diskParam (diskMobiusCenter θ w a r) (diskMobiusRadius w a r) = diskParam a r := by
  have hd_pos : 0 < diskMobiusDenom w a r := diskMobiusDenom_pos hw hr.le ha
  have hd : diskMobiusDenom w a r ≠ 0 := hd_pos.ne'
  have h1w : 1 - ‖w‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg w]
  have hsub : (1 - diskMobiusRadius w a r) ^ 2 - ‖diskMobiusCenter θ w a r‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * ((1 - r) ^ 2 - ‖a‖ ^ 2) / diskMobiusDenom w a r := by
    rw [diskMobiusCenter_def, norm_rotateComplex, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hd_pos.le, diskMobiusRadius_def, one_sub_div hd, div_pow, div_pow,
      ← sub_div, diskMobiusDenom_sub_sq_sub_norm_center_num_sq_aux]
    field_simp [hd]
  have hadd : (1 + diskMobiusRadius w a r) ^ 2 - ‖diskMobiusCenter θ w a r‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * ((1 + r) ^ 2 - ‖a‖ ^ 2) / diskMobiusDenom w a r := by
    rw [diskMobiusCenter_def, norm_rotateComplex, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hd_pos.le, diskMobiusRadius_def, one_add_div hd, div_pow, div_pow,
      ← sub_div, diskMobiusDenom_add_sq_sub_norm_center_num_sq_aux]
    field_simp [hd]
  unfold diskParam
  rw [hsub, hadd, div_div_div_cancel_right₀ hd, mul_div_mul_left _ _ h1w]

end DiskParam

/-! ### 2. Ball Uniqueness, Group Laws, Tangency, and Orientation Preservation -/

section MobiusGroupAndOrientation

/-- Two nonempty open balls in `ℂ` are equal iff they have the same center and radius. -/
lemma ball_eq_ball_iff_complex {a₁ a₂ : ℂ} {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    Metric.ball a₁ r₁ = Metric.ball a₂ r₂ ↔ a₁ = a₂ ∧ r₁ = r₂ := by
  constructor
  · intro heq
    have hrad : r₁ = r₂ := by
      have hle : ∀ {x y : ℂ} {s t : ℝ}, 0 < s → 0 < t →
          Metric.ball x s = Metric.ball y t → s ≤ t := by
        intro x y s t hs ht hxy
        by_contra hlt
        push Not at hlt
        set m : ℝ := (s + t) / 2
        have hm_pos : 0 < m := by dsimp only [m]; linarith
        have hm_lt : m < s := by dsimp only [m]; linarith
        have h1 : x + (m : ℂ) ∈ Metric.ball y t := by
          rw [← hxy, Metric.mem_ball, dist_eq_norm]
          simpa [abs_of_pos hm_pos] using hm_lt
        have h2 : x - (m : ℂ) ∈ Metric.ball y t := by
          rw [← hxy, Metric.mem_ball, dist_eq_norm]
          simpa [abs_of_pos hm_pos] using hm_lt
        rw [Metric.mem_ball, dist_eq_norm] at h1 h2
        have htri : ‖(2 * m : ℂ)‖ ≤ ‖(x + (m : ℂ)) - y‖ + ‖y - (x - (m : ℂ))‖ := by
          have : (2 * m : ℂ) = ((x + (m : ℂ)) - y) + (y - (x - (m : ℂ))) := by ring
          rw [this]; exact norm_add_le _ _
        rw [norm_sub_rev y (x - (m : ℂ))] at htri
        have h2m : ‖(2 * m : ℂ)‖ = 2 * m := by
          rw [show (2 * m : ℂ) = ((2 * m : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
        dsimp only [m] at h2m htri
        linarith
      exact le_antisymm (hle h₁ h₂ heq) (hle h₂ h₁ heq.symm)
    subst hrad
    refine ⟨?_, rfl⟩
    by_contra hne
    have hd_pos : 0 < ‖a₁ - a₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    set u : ℂ := (a₁ - a₂) / (‖a₁ - a₂‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd_pos.le, div_self hd_pos.ne']
    set t : ℝ := max (r₁ - ‖a₁ - a₂‖ / 2) 0
    have ht_lt : t < r₁ := max_lt (by linarith) h₁
    have ht_nn : 0 ≤ t := le_max_right _ _
    set z : ℂ := a₁ + (t : ℂ) * u
    have hz1 : z ∈ Metric.ball a₁ r₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : z - a₁ = (t : ℂ) * u := by simp [z]
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn, hu_norm, mul_one]
      exact ht_lt
    have hz2 : z ∈ Metric.ball a₂ r₁ := heq ▸ hz1
    rw [Metric.mem_ball, dist_eq_norm] at hz2
    have hsub : z - a₂ = ((t + ‖a₁ - a₂‖ : ℝ) : ℂ) * u := by
      have hdiff : a₁ - a₂ = (‖a₁ - a₂‖ : ℂ) * u := by
        dsimp only [u]
        have hneC : (‖a₁ - a₂‖ : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        field_simp [hneC]
      calc z - a₂ = (a₁ - a₂) + (t : ℂ) * u := by dsimp only [z]; ring
        _ = (‖a₁ - a₂‖ : ℂ) * u + (t : ℂ) * u := congrArg (· + (t : ℂ) * u) hdiff
        _ = ((t + ‖a₁ - a₂‖ : ℝ) : ℂ) * u := by push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hu_norm,
      mul_one] at hz2
    have ht_ge : r₁ - ‖a₁ - a₂‖ / 2 ≤ t := le_max_left _ _
    linarith
  · rintro ⟨rfl, rfl⟩; rfl

/-- Composition of two `diskMobius` automorphisms is again a `diskMobius` automorphism. -/
lemma diskMobius_comp (θ₁ θ₂ : ℝ) {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ < 1) (hw₂ : ‖w₂‖ < 1) :
    ∃ (θ₃ : ℝ) (w₃ : ℂ), ‖w₃‖ < 1 ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → diskMobius θ₁ w₁ (diskMobius θ₂ w₂ z) = diskMobius θ₃ w₃ z := by
  set e2 : ℂ := Complex.exp ((θ₂ : ℂ) * Complex.I)
  have he2_norm : ‖e2‖ = 1 := Complex.norm_exp_ofReal_mul_I θ₂
  have he2_conj : starRingEnd ℂ e2 = Complex.exp (-(θ₂ : ℂ) * Complex.I) := by
    dsimp only [e2]
    rw [← Complex.exp_conj]
    simp
  have he2_mul_conj : e2 * starRingEnd ℂ e2 = 1 := by
    rw [he2_conj]; dsimp only [e2]
    rw [← Complex.exp_add]; simp
  set α : ℂ := e2 + w₁ * starRingEnd ℂ w₂
  have hα_ne : α ≠ 0 := by
    intro h
    have h1 : ‖w₁ * starRingEnd ℂ w₂‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]; nlinarith [norm_nonneg w₁, norm_nonneg w₂]
    have h2 : e2 = -(w₁ * starRingEnd ℂ w₂) := eq_neg_of_add_eq_zero_left h
    have h3 : ‖e2‖ = ‖w₁ * starRingEnd ℂ w₂‖ := by rw [h2, norm_neg]
    linarith
  set w₃ : ℂ := (e2 * w₂ + w₁) / α
  have hw₃_norm : ‖w₃‖ < 1 := by
    have hmem : diskMobius 0 w₁ (rotateComplex θ₂ w₂) ∈ unitDisk :=
      diskMobius_mem_unitDisk 0 hw₁ (by
        rw [mem_unitDisk, norm_rotateComplex]; exact hw₂)
    rw [mem_unitDisk, diskMobius_def, rotateComplex_zero_angle] at hmem
    have heq : ‖w₃‖ =
        ‖(rotateComplex θ₂ w₂ + w₁) / (1 + starRingEnd ℂ w₁ * rotateComplex θ₂ w₂)‖ := by
      have hconj_eq : ‖α‖ = ‖1 + starRingEnd ℂ w₁ * (e2 * w₂)‖ := by
        have hrel : 1 + starRingEnd ℂ w₁ * (e2 * w₂) = e2 * starRingEnd ℂ α := by
          dsimp only [α]
          rw [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_add,
            he2_mul_conj]
          ring
        rw [hrel, norm_mul, he2_norm, one_mul, RCLike.norm_conj]
      rw [norm_div, norm_div, hconj_eq]
      rfl
    rw [heq]; exact hmem
  set u : ℂ := Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) * (α / starRingEnd ℂ α)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, RCLike.norm_conj,
      div_self (norm_ne_zero_iff.mpr hα_ne)]
  set θ₃ : ℝ := Complex.arg u
  have hu_eq : Complex.exp ((θ₃ : ℂ) * Complex.I) = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu_norm, Complex.ofReal_one, one_mul] at h
    exact h
  refine ⟨θ₃, w₃, hw₃_norm, fun z hz ↦ ?_⟩
  have hd2_ne : 1 + starRingEnd ℂ w₂ * z ≠ 0 := one_add_conj_mul_ne_zero hw₂ hz
  have hT2_le : ‖diskMobius θ₂ w₂ z‖ ≤ 1 := by
    have h := diskMobius_mem_closedUnitDisk θ₂ hw₂ (mem_closedUnitDisk.mpr hz)
    exact mem_closedUnitDisk.mp h
  have hd1_ne : 1 + starRingEnd ℂ w₁ * diskMobius θ₂ w₂ z ≠ 0 :=
    one_add_conj_mul_ne_zero hw₁ hT2_le
  have hd3_ne : 1 + starRingEnd ℂ w₃ * z ≠ 0 := one_add_conj_mul_ne_zero hw₃_norm hz
  have hα_conj_ne : starRingEnd ℂ α ≠ 0 := by simp [hα_ne]
  have he2_ne : e2 ≠ 0 := Complex.exp_ne_zero _
  have hw₃_conj : starRingEnd ℂ w₃ = (starRingEnd ℂ e2 * starRingEnd ℂ w₂ + starRingEnd ℂ w₁) /
      starRingEnd ℂ α := by
    dsimp only [w₃]; simp
  have hden_rel : (1 + starRingEnd ℂ w₂ * z) + starRingEnd ℂ w₁ * (e2 * (z + w₂)) =
      (e2 * starRingEnd ℂ α) * (1 + starRingEnd ℂ w₃ * z) := by
    rw [hw₃_conj]
    have h1 : (e2 * starRingEnd ℂ α) *
        (1 + (starRingEnd ℂ e2 * starRingEnd ℂ w₂ + starRingEnd ℂ w₁) / starRingEnd ℂ α * z) =
        e2 * starRingEnd ℂ α +
          e2 * (starRingEnd ℂ e2 * starRingEnd ℂ w₂ + starRingEnd ℂ w₁) * z := by
      field_simp [hα_conj_ne]
    rw [h1]
    dsimp only [α]
    rw [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hmul : e2 * starRingEnd ℂ e2 = 1 := he2_mul_conj
    calc (1 + starRingEnd ℂ w₂ * z) + starRingEnd ℂ w₁ * (e2 * (z + w₂))
        = (e2 * starRingEnd ℂ e2) + (e2 * starRingEnd ℂ e2) * starRingEnd ℂ w₂ * z +
          starRingEnd ℂ w₁ * (e2 * (z + w₂)) := by rw [hmul]; ring
      _ = e2 * (starRingEnd ℂ e2 + starRingEnd ℂ w₁ * w₂) +
          e2 * (starRingEnd ℂ e2 * starRingEnd ℂ w₂ + starRingEnd ℂ w₁) * z := by ring
  have hnum_rel : e2 * (z + w₂) + w₁ * (1 + starRingEnd ℂ w₂ * z) = α * (z + w₃) := by
    dsimp only [w₃]
    field_simp [hα_ne]
    dsimp only [α]; ring
  rw [diskMobius_def, diskMobius_def, diskMobius_def, rotateComplex_def, rotateComplex_def,
    rotateComplex_def, hu_eq]
  change Complex.exp ((θ₁ : ℂ) * Complex.I) *
      ((e2 * ((z + w₂) / (1 + starRingEnd ℂ w₂ * z)) + w₁) /
        (1 + starRingEnd ℂ w₁ * (e2 * ((z + w₂) / (1 + starRingEnd ℂ w₂ * z))))) =
    u * ((z + w₃) / (1 + starRingEnd ℂ w₃ * z))
  have hLHS :
      (e2 * ((z + w₂) / (1 + starRingEnd ℂ w₂ * z)) + w₁) /
        (1 + starRingEnd ℂ w₁ * (e2 * ((z + w₂) / (1 + starRingEnd ℂ w₂ * z)))) =
      (e2 * (z + w₂) + w₁ * (1 + starRingEnd ℂ w₂ * z)) /
        ((1 + starRingEnd ℂ w₂ * z) + starRingEnd ℂ w₁ * (e2 * (z + w₂))) := by
    have h1 : (e2 * ((z + w₂) / (1 + starRingEnd ℂ w₂ * z)) + w₁) * (1 + starRingEnd ℂ w₂ * z) =
        e2 * (z + w₂) + w₁ * (1 + starRingEnd ℂ w₂ * z) := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd2_ne]
    have h2 : (1 + starRingEnd ℂ w₁ * (e2 * ((z + w₂) / (1 + starRingEnd ℂ w₂ * z)))) *
        (1 + starRingEnd ℂ w₂ * z) =
        (1 + starRingEnd ℂ w₂ * z) + starRingEnd ℂ w₁ * (e2 * (z + w₂)) := by
      rw [add_mul, one_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hd2_ne]
    rw [← mul_div_mul_right _ _ hd2_ne, h1, h2]
  rw [hLHS, hnum_rel, hden_rel]
  dsimp only [u]
  have hexp_sub : Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ₁ : ℂ) * Complex.I) / e2 := by
    dsimp only [e2]
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  rw [hexp_sub]
  field_simp [he2_ne, hα_conj_ne, hd3_ne]

/-- If two `diskMobius` automorphisms agree on `closedUnitDisk`, they agree on `diskMobiusCenter`
and `diskMobiusRadius` for every disk in `closedUnitDisk`. -/
lemma diskMobiusCenter_radius_eq_of_eq {θ₁ θ₂ : ℝ} {w₁ w₂ a : ℂ} {r : ℝ}
    (hw₁ : ‖w₁‖ < 1) (hw₂ : ‖w₂‖ < 1) (hr : 0 < r) (ha : ‖a‖ + r ≤ 1)
    (heq : ∀ z : ℂ, ‖z‖ ≤ 1 → diskMobius θ₁ w₁ z = diskMobius θ₂ w₂ z) :
    diskMobiusCenter θ₁ w₁ a r = diskMobiusCenter θ₂ w₂ a r ∧
    diskMobiusRadius w₁ a r = diskMobiusRadius w₂ a r := by
  have hb1 := image_diskMobius_ball θ₁ hw₁ hr.le ha
  have hb2 := image_diskMobius_ball θ₂ hw₂ hr.le ha
  have himg : diskMobius θ₁ w₁ '' Metric.ball a r = diskMobius θ₂ w₂ '' Metric.ball a r := by
    refine Set.image_congr fun z hz ↦ heq z ?_
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by simpa using norm_add_le (z - a) a
    linarith
  rw [hb1, hb2] at himg
  exact (ball_eq_ball_iff_complex (diskMobiusRadius_pos hw₁ hr ha)
    (diskMobiusRadius_pos hw₂ hr ha)).mp himg

/-- Action of a composition of `diskMobius` maps on centers and radii. -/
lemma diskMobiusCenter_radius_comp {θ₁ θ₂ θ₃ : ℝ} {w₁ w₂ w₃ a : ℂ} {r : ℝ}
    (hw₁ : ‖w₁‖ < 1) (hw₂ : ‖w₂‖ < 1) (hw₃ : ‖w₃‖ < 1) (hr : 0 < r) (ha : ‖a‖ + r ≤ 1)
    (hcomp : ∀ z : ℂ, ‖z‖ ≤ 1 → diskMobius θ₁ w₁ (diskMobius θ₂ w₂ z) = diskMobius θ₃ w₃ z) :
    diskMobiusCenter θ₁ w₁ (diskMobiusCenter θ₂ w₂ a r) (diskMobiusRadius w₂ a r) =
      diskMobiusCenter θ₃ w₃ a r ∧
    diskMobiusRadius w₁ (diskMobiusCenter θ₂ w₂ a r) (diskMobiusRadius w₂ a r) =
      diskMobiusRadius w₃ a r := by
  have hr2 : 0 < diskMobiusRadius w₂ a r := diskMobiusRadius_pos hw₂ hr ha
  have ha2 : ‖diskMobiusCenter θ₂ w₂ a r‖ + diskMobiusRadius w₂ a r ≤ 1 :=
    diskMobiusCenter_norm_add_radius_le_one θ₂ hw₂ hr.le ha
  have hb1 : diskMobius θ₁ w₁ '' (diskMobius θ₂ w₂ '' Metric.ball a r) =
      Metric.ball (diskMobiusCenter θ₁ w₁ (diskMobiusCenter θ₂ w₂ a r) (diskMobiusRadius w₂ a r))
        (diskMobiusRadius w₁ (diskMobiusCenter θ₂ w₂ a r) (diskMobiusRadius w₂ a r)) := by
    rw [image_diskMobius_ball θ₂ hw₂ hr.le ha, image_diskMobius_ball θ₁ hw₁ hr2.le ha2]
  have hb3 : diskMobius θ₁ w₁ '' (diskMobius θ₂ w₂ '' Metric.ball a r) =
      Metric.ball (diskMobiusCenter θ₃ w₃ a r) (diskMobiusRadius w₃ a r) := by
    rw [← Set.image_comp, ← image_diskMobius_ball θ₃ hw₃ hr.le ha]
    refine Set.image_congr fun z hz ↦ hcomp z ?_
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by simpa using norm_add_le (z - a) a
    linarith
  rw [hb1] at hb3
  exact (ball_eq_ball_iff_complex (diskMobiusRadius_pos hw₁ hr2 ha2)
    (diskMobiusRadius_pos hw₃ hr ha)).mp hb3

/-- Left inverse action on centers and radii. -/
lemma diskMobiusCenter_radius_inv_left (θ : ℝ) {w a : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) :
    diskMobiusCenter (-θ) (-rotateComplex θ w) (diskMobiusCenter θ w a r)
        (diskMobiusRadius w a r) = a ∧
    diskMobiusRadius (-rotateComplex θ w) (diskMobiusCenter θ w a r)
        (diskMobiusRadius w a r) = r := by
  have hw' : ‖-rotateComplex θ w‖ < 1 := by simpa using hw
  have hcomp := diskMobiusCenter_radius_comp (θ₁ := -θ) (θ₂ := θ) (θ₃ := 0)
    (w₁ := -rotateComplex θ w) (w₂ := w) (w₃ := 0) hw' hw (by simp) hr ha
    (fun z hz ↦ by rw [diskMobius_inv_left θ hw hz]; simp [diskMobius_def])
  simpa [diskMobiusCenter_zero_param, diskMobiusRadius_zero_param] using hcomp

/-- `diskMobius θ w` preserves external tangency of two disks in `closedUnitDisk`. -/
lemma diskMobius_extTangent (θ : ℝ) {w a₁ a₂ : ℂ} {r₁ r₂ : ℝ}
    (hw : ‖w‖ < 1) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha₁ : ‖a₁‖ + r₁ ≤ 1) (ha₂ : ‖a₂‖ + r₂ ≤ 1) (htan : dist a₁ a₂ = r₁ + r₂) :
    dist (diskMobiusCenter θ w a₁ r₁) (diskMobiusCenter θ w a₂ r₂) =
      diskMobiusRadius w a₁ r₁ + diskMobiusRadius w a₂ r₂ := by
  have hr₁' := diskMobiusRadius_pos hw hr₁ ha₁
  have hr₂' := diskMobiusRadius_pos hw hr₂ ha₂
  have hdisj : Disjoint (Metric.ball (diskMobiusCenter θ w a₁ r₁) (diskMobiusRadius w a₁ r₁))
      (Metric.ball (diskMobiusCenter θ w a₂ r₂) (diskMobiusRadius w a₂ r₂)) := by
    rw [← image_diskMobius_ball θ hw hr₁.le ha₁, ← image_diskMobius_ball θ hw hr₂.le ha₂]
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hz₁_le : ‖z₁‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hz₁
      have : ‖z₁‖ ≤ ‖z₁ - a₁‖ + ‖a₁‖ := by simpa using norm_add_le (z₁ - a₁) a₁
      linarith
    have hz₂_le : ‖z₂‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hz₂
      have : ‖z₂‖ ≤ ‖z₂ - a₂‖ + ‖a₂‖ := by simpa using norm_add_le (z₂ - a₂) a₂
      linarith
    have hzeq : z₁ = z₂ := by
      have h := congrArg (diskMobius (-θ) (-rotateComplex θ w)) heq.symm
      rwa [diskMobius_inv_left θ hw hz₁_le, diskMobius_inv_left θ hw hz₂_le] at h
    subst hzeq
    have h0 : Disjoint (Metric.ball a₁ r₁) (Metric.ball a₂ r₂) :=
      (disjoint_ball_iff hr₁ hr₂).mpr htan.ge
    exact Set.disjoint_left.mp h0 hz₁ hz₂
  have hinter : (Metric.closedBall (diskMobiusCenter θ w a₁ r₁) (diskMobiusRadius w a₁ r₁) ∩
      Metric.closedBall (diskMobiusCenter θ w a₂ r₂) (diskMobiusRadius w a₂ r₂)).Nonempty := by
    rw [← image_diskMobius_closedBall θ hw hr₁.le ha₁,
      ← image_diskMobius_closedBall θ hw hr₂.le ha₂]
    obtain ⟨q, hq1, hq2⟩ := (inter_closedBall_nonempty_iff hr₁.le hr₂.le).mpr htan.le
    exact ⟨diskMobius θ w q, ⟨q, hq1, rfl⟩, ⟨q, hq2, rfl⟩⟩
  have hge := (disjoint_ball_iff hr₁' hr₂').mp hdisj
  have hle := (inter_closedBall_nonempty_iff hr₁'.le hr₂'.le).mp hinter
  linarith

/-- Strict counterclockwise orientation of three centers `(c₀, c₁, c₂)` in `ℂ`. -/
def IsPosOrientedTriple (c₀ c₁ c₂ : ℂ) : Prop :=
  0 < (starRingEnd ℂ (c₁ - c₀) * (c₂ - c₀)).im

lemma isPosOrientedTriple_def (c₀ c₁ c₂ : ℂ) :
    IsPosOrientedTriple c₀ c₁ c₂ ↔ 0 < (starRingEnd ℂ (c₁ - c₀) * (c₂ - c₀)).im := by rfl

lemma isPosOrientedTriple_cyc (c₀ c₁ c₂ : ℂ) :
    IsPosOrientedTriple c₀ c₁ c₂ ↔ IsPosOrientedTriple c₁ c₂ c₀ := by
  simp only [IsPosOrientedTriple, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  constructor <;> intro h <;> linarith

/-- Three mutually externally tangent disks of positive radii can never have collinear centers. -/
lemma im_mul_conj_ne_zero_of_tangent_triple {c₀ c₁ c₂ : ℂ} {r₀ r₁ r₂ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h01 : dist c₀ c₁ = r₀ + r₁) (h12 : dist c₁ c₂ = r₁ + r₂) (h20 : dist c₂ c₀ = r₂ + r₀) :
    (starRingEnd ℂ (c₁ - c₀) * (c₂ - c₀)).im ≠ 0 := by
  intro him
  set u : ℂ := c₁ - c₀
  set v : ℂ := c₂ - c₀
  have hu : ‖u‖ = r₀ + r₁ := by simpa [u, dist_eq_norm, norm_sub_rev] using h01
  have hv : ‖v‖ = r₂ + r₀ := by simpa [v, dist_eq_norm] using h20
  have huv : ‖v - u‖ = r₁ + r₂ := by
    have : v - u = c₂ - c₁ := by dsimp only [u, v]; ring
    rw [this]; simpa [dist_eq_norm, norm_sub_rev] using h12
  have hre_sq : ((starRingEnd ℂ u * v).re) ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    have hnorm : ‖starRingEnd ℂ u * v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
      rw [norm_mul, RCLike.norm_conj]
    rw [Complex.sq_norm, Complex.normSq_apply, him] at hnorm
    linarith
  have hdot : 2 * (starRingEnd ℂ u * v).re = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖v - u‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  have hval : 4 * (‖u‖ * ‖v‖) ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖v - u‖ ^ 2) ^ 2 := by nlinarith
  rw [hu, hv, huv] at hval
  have hprod : 16 * r₀ * r₁ * r₂ * (r₀ + r₁ + r₂) = 0 := by linarith
  have hpos : 0 < 16 * r₀ * r₁ * r₂ * (r₀ + r₁ + r₂) := by positivity
  linarith

/-- Every disk Möbius automorphism `diskMobius θ w` preserves positive orientation of mutually
externally tangent triples in `closedUnitDisk` (proved by linear homotopy + IVT). -/
theorem diskMobius_preserves_isPosOrientedTriple (θ : ℝ) {w c₀ c₁ c₂ : ℂ} {r₀ r₁ r₂ : ℝ}
    (hw : ‖w‖ < 1) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha₀ : ‖c₀‖ + r₀ ≤ 1) (ha₁ : ‖c₁‖ + r₁ ≤ 1) (ha₂ : ‖c₂‖ + r₂ ≤ 1)
    (h01 : dist c₀ c₁ = r₀ + r₁) (h12 : dist c₁ c₂ = r₁ + r₂) (h20 : dist c₂ c₀ = r₂ + r₀)
    (hor : IsPosOrientedTriple c₀ c₁ c₂) :
    IsPosOrientedTriple (diskMobiusCenter θ w c₀ r₀) (diskMobiusCenter θ w c₁ r₁)
      (diskMobiusCenter θ w c₂ r₂) := by
  let f : ℝ → ℝ := fun t ↦
    (starRingEnd ℂ (diskMobiusCenter (t * θ) ((t : ℂ) * w) c₁ r₁ -
        diskMobiusCenter (t * θ) ((t : ℂ) * w) c₀ r₀) *
      (diskMobiusCenter (t * θ) ((t : ℂ) * w) c₂ r₂ -
        diskMobiusCenter (t * θ) ((t : ℂ) * w) c₀ r₀)).im
  have hwt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(t : ℂ) * w‖ < 1 := fun t ht ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [norm_nonneg w, ht.2]
  have hcont_c : ∀ (a : ℂ) (r : ℝ), 0 ≤ r → ‖a‖ + r ≤ 1 →
      ContinuousOn (fun t : ℝ ↦ diskMobiusCenter (t * θ) ((t : ℂ) * w) a r) (Set.Icc 0 1) := by
    intro a r hr ha
    have heq : (fun t : ℝ ↦ diskMobiusCenter (t * θ) ((t : ℂ) * w) a r) =
        fun t ↦ Complex.exp (((t * θ : ℝ) : ℂ) * Complex.I) *
          (((1 + starRingEnd ℂ a * ((t : ℂ) * w)) * (a + (t : ℂ) * w) -
            ((r ^ 2 : ℝ) : ℂ) * ((t : ℂ) * w)) /
            ((diskMobiusDenom ((t : ℂ) * w) a r : ℝ) : ℂ)) := by
      funext t; rw [diskMobiusCenter_def, rotateComplex_def]
    rw [heq]
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) ?_ ?_)
    · have hden_eq : (fun t : ℝ ↦ ((diskMobiusDenom ((t : ℂ) * w) a r : ℝ) : ℂ)) =
          fun t : ℝ ↦ ((‖1 + a * starRingEnd ℂ ((t : ℂ) * w)‖ ^ 2 -
            r ^ 2 * ‖(t : ℂ) * w‖ ^ 2 : ℝ) : ℂ) := by
        funext t; rw [diskMobiusDenom_def]
      rw [hden_eq]; fun_prop
    · intro t ht
      exact_mod_cast (diskMobiusDenom_pos (hwt t ht) hr ha).ne'
  have hcont_f : ContinuousOn f (Set.Icc 0 1) := by
    have hc0 := hcont_c c₀ r₀ hr₀.le ha₀
    have hc1 := hcont_c c₁ r₁ hr₁.le ha₁
    have hc2 := hcont_c c₂ r₂ hr₂.le ha₂
    refine Complex.continuous_im.comp_continuousOn ?_
    exact (Complex.continuous_conj.comp_continuousOn (hc1.sub hc0)).mul (hc2.sub hc0)
  have hf0 : 0 < f 0 := by
    have : f 0 = (starRingEnd ℂ (c₁ - c₀) * (c₂ - c₀)).im := by
      simp [f, diskMobiusCenter_zero_param]
    rw [this]; exact hor
  have hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := fun t ht ↦
    im_mul_conj_ne_zero_of_tangent_triple
      (diskMobiusRadius_pos (hwt t ht) hr₀ ha₀)
      (diskMobiusRadius_pos (hwt t ht) hr₁ ha₁)
      (diskMobiusRadius_pos (hwt t ht) hr₂ ha₂)
      (diskMobius_extTangent (t * θ) (hwt t ht) hr₀ hr₁ ha₀ ha₁ h01)
      (diskMobius_extTangent (t * θ) (hwt t ht) hr₁ hr₂ ha₁ ha₂ h12)
      (diskMobius_extTangent (t * θ) (hwt t ht) hr₂ hr₀ ha₂ ha₀ h20)
  rw [isPosOrientedTriple_def]
  have hf1 : (starRingEnd ℂ (diskMobiusCenter θ w c₁ r₁ - diskMobiusCenter θ w c₀ r₀) *
      (diskMobiusCenter θ w c₂ r₂ - diskMobiusCenter θ w c₀ r₀)).im = f 1 := by
    simp [f]
  rw [hf1]
  by_contra hle
  push Not at hle
  have hlt : f 1 < 0 := lt_of_le_of_ne hle (hf_ne 1 ⟨zero_le_one, le_rfl⟩)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hlt.le, hf0.le⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hcont_f h0_mem
  exact hf_ne t ht hft

end MobiusGroupAndOrientation

/-! ### 3. Canonical Tangency-at-Origin Pair, Pair Rigidity, and Unique Third Disk -/

section CanonicalPairAndThirdDisk

/-- Radius of a disk in `closedUnitDisk` touching the origin `0` with hyperbolic parameter `s`:
`r(s) = (1 - s) / (2 * (1 + s))`. -/
noncomputable def canonPairRad (s : ℝ) : ℝ := (1 - s) / (2 * (1 + s))

@[simp] lemma canonPairRad_zero : canonPairRad 0 = 1 / 2 := by
  unfold canonPairRad; norm_num

lemma canonPairRad_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) : 0 < canonPairRad s := by
  unfold canonPairRad; apply div_pos <;> linarith

lemma canonPairRad_le_half {s : ℝ} (hs0 : 0 ≤ s) : canonPairRad s ≤ 1 / 2 := by
  unfold canonPairRad
  rw [div_le_div_iff₀ (by linarith) two_pos]
  linarith

lemma diskParam_canonPair_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    diskParam (canonPairRad s : ℂ) (canonPairRad s) = s := by
  have hr := canonPairRad_pos hs0 hs1
  unfold diskParam
  rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  unfold canonPairRad
  have h1 : 1 + s ≠ 0 := by linarith
  have h2 : (1 + (1 - s) / (2 * (1 + s))) ^ 2 - ((1 - s) / (2 * (1 + s))) ^ 2 =
      2 / (1 + s) := by field_simp [h1]; ring
  have h3 : (1 - (1 - s) / (2 * (1 + s))) ^ 2 - ((1 - s) / (2 * (1 + s))) ^ 2 =
      2 * s / (1 + s) := by field_simp [h1]; ring
  rw [h2, h3]; field_simp [h1]

lemma diskParam_canonPair_neg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    diskParam (-(canonPairRad s : ℂ)) (canonPairRad s) = s := by
  have h := diskParam_canonPair_pos hs0 hs1
  simpa [diskParam] using h

private lemma diskMobiusCenter_eq_rotateComplex (θ : ℝ) (w a : ℂ) (r : ℝ) :
    diskMobiusCenter θ w a r = rotateComplex θ (diskMobiusCenter 0 w a r) := by
  simp [diskMobiusCenter_def]

/-- For any externally tangent pair `(c₀, r₀), (c₁, r₁)` in `closedUnitDisk`, the unique point of
tangency lies strictly inside `unitDisk`, and there is a `diskMobius θ w` mapping the pair to
the canonical pair `((r₀*, r₀*), (-r₁*, r₁*))` touching at `0`. -/
theorem exists_diskMobius_to_canonPair {c₀ c₁ : ℂ} {r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (ha₀ : ‖c₀‖ + r₀ ≤ 1) (ha₁ : ‖c₁‖ + r₁ ≤ 1)
    (htan : dist c₀ c₁ = r₀ + r₁) :
    ∃ (θ : ℝ) (w : ℂ), ‖w‖ < 1 ∧
      diskMobiusCenter θ w c₀ r₀ = (canonPairRad (diskParam c₀ r₀) : ℂ) ∧
      diskMobiusRadius w c₀ r₀ = canonPairRad (diskParam c₀ r₀) ∧
      diskMobiusCenter θ w c₁ r₁ = -(canonPairRad (diskParam c₁ r₁) : ℂ) ∧
      diskMobiusRadius w c₁ r₁ = canonPairRad (diskParam c₁ r₁) := by
  have hsum_pos : 0 < r₀ + r₁ := by linarith
  -- Tangency point q on the segment between c₀ and c₁
  set q : ℂ := ((r₁ / (r₀ + r₁) : ℝ) : ℂ) * c₀ + ((r₀ / (r₀ + r₁) : ℝ) : ℂ) * c₁
  have hq_norm : ‖q‖ < 1 := by
    calc ‖q‖ ≤ ‖((r₁ / (r₀ + r₁) : ℝ) : ℂ) * c₀‖ + ‖((r₀ / (r₀ + r₁) : ℝ) : ℂ) * c₁‖ :=
          norm_add_le _ _
      _ = (r₁ / (r₀ + r₁)) * ‖c₀‖ + (r₀ / (r₀ + r₁)) * ‖c₁‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg hr₁.le hsum_pos.le),
            Real.norm_of_nonneg (div_nonneg hr₀.le hsum_pos.le)]
      _ ≤ (r₁ / (r₀ + r₁)) * (1 - r₀) + (r₀ / (r₀ + r₁)) * (1 - r₁) := by
          gcongr <;> linarith
      _ = 1 - 2 * r₀ * r₁ / (r₀ + r₁) := by field_simp [hsum_pos.ne']; ring
      _ < 1 := by
          have : 0 < 2 * r₀ * r₁ / (r₀ + r₁) := by positivity
          linarith
  have hq_sph0 : q ∈ Metric.sphere c₀ r₀ := by
    rw [Metric.mem_sphere, dist_eq_norm]
    have hdiff : q - c₀ = ((r₀ / (r₀ + r₁) : ℝ) : ℂ) * (c₁ - c₀) := by
      dsimp only [q]
      have h1 : (r₁ / (r₀ + r₁) : ℂ) - 1 = -(r₀ / (r₀ + r₁) : ℂ) := by
        have hne : (r₀ + r₁ : ℂ) ≠ 0 := by exact_mod_cast hsum_pos.ne'
        field_simp [hne]; ring
      push_cast; linear_combination h1 * c₀
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr₀.le hsum_pos.le),
      norm_sub_rev, ← dist_eq_norm, htan]
    field_simp [hsum_pos.ne']
  have hq_sph1 : q ∈ Metric.sphere c₁ r₁ := by
    rw [Metric.mem_sphere, dist_eq_norm]
    have hdiff : q - c₁ = ((r₁ / (r₀ + r₁) : ℝ) : ℂ) * (c₀ - c₁) := by
      dsimp only [q]
      have h1 : (r₀ / (r₀ + r₁) : ℂ) - 1 = -(r₁ / (r₀ + r₁) : ℂ) := by
        have hne : (r₀ + r₁ : ℂ) ≠ 0 := by exact_mod_cast hsum_pos.ne'
        field_simp [hne]; ring
      push_cast; linear_combination h1 * c₁
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr₁.le hsum_pos.le),
      ← dist_eq_norm, htan]
    field_simp [hsum_pos.ne']
  -- Translate q to 0 via diskMobius 0 (-q)
  set a₀ := diskMobiusCenter 0 (-q) c₀ r₀
  set ρ₀ := diskMobiusRadius (-q) c₀ r₀
  set a₁ := diskMobiusCenter 0 (-q) c₁ r₁
  set ρ₁ := diskMobiusRadius (-q) c₁ r₁
  have hnq : ‖-q‖ < 1 := by simpa using hq_norm
  have hρ₀_pos : 0 < ρ₀ := diskMobiusRadius_pos hnq hr₀ ha₀
  have hρ₁_pos : 0 < ρ₁ := diskMobiusRadius_pos hnq hr₁ ha₁
  have hq0 : diskMobius 0 (-q) q = 0 := by
    rw [diskMobius_def, add_neg_cancel, zero_div, rotateComplex_zero]
  have h0_sph0 : (0 : ℂ) ∈ Metric.sphere a₀ ρ₀ := by
    have h := (diskMobius_mem_sphere_iff 0 hnq hq_norm.le hr₀.le ha₀).mpr hq_sph0
    rwa [hq0] at h
  have h0_sph1 : (0 : ℂ) ∈ Metric.sphere a₁ ρ₁ := by
    have h := (diskMobius_mem_sphere_iff 0 hnq hq_norm.le hr₁.le ha₁).mpr hq_sph1
    rwa [hq0] at h
  have ha₀_norm : ‖a₀‖ = ρ₀ := by
    rw [Metric.mem_sphere, dist_zero_left] at h0_sph0; exact h0_sph0
  have ha₁_norm : ‖a₁‖ = ρ₁ := by
    rw [Metric.mem_sphere, dist_zero_left] at h0_sph1; exact h0_sph1
  have hρ₀_eq : ρ₀ = canonPairRad (diskParam c₀ r₀) := by
    have hp : diskParam a₀ ρ₀ = diskParam c₀ r₀ := diskParam_diskMobius 0 hnq hr₀ ha₀
    rw [← hp]; unfold diskParam canonPairRad
    rw [ha₀_norm]
    have h1 : (1 + ρ₀) ^ 2 - ρ₀ ^ 2 = 1 + 2 * ρ₀ := by ring
    have h2 : (1 - ρ₀) ^ 2 - ρ₀ ^ 2 = 1 - 2 * ρ₀ := by ring
    rw [h1, h2]
    have hne : 1 + 2 * ρ₀ ≠ 0 := by linarith
    field_simp [hne]; ring
  have hρ₁_eq : ρ₁ = canonPairRad (diskParam c₁ r₁) := by
    have hp : diskParam a₁ ρ₁ = diskParam c₁ r₁ := diskParam_diskMobius 0 hnq hr₁ ha₁
    rw [← hp]; unfold diskParam canonPairRad
    rw [ha₁_norm]
    have h1 : (1 + ρ₁) ^ 2 - ρ₁ ^ 2 = 1 + 2 * ρ₁ := by ring
    have h2 : (1 - ρ₁) ^ 2 - ρ₁ ^ 2 = 1 - 2 * ρ₁ := by ring
    rw [h1, h2]
    have hne : 1 + 2 * ρ₁ ≠ 0 := by linarith
    field_simp [hne]; ring
  -- Rotate by θ = -Complex.arg a₀ so a₀ becomes +ρ₀ and a₁ becomes -ρ₁
  set θ : ℝ := -Complex.arg a₀
  have hrot_a0 : rotateComplex θ a₀ = (ρ₀ : ℂ) := by
    rw [rotateComplex_def]
    have harg := Complex.norm_mul_exp_arg_mul_I a₀
    rw [ha₀_norm] at harg
    calc Complex.exp ((θ : ℂ) * Complex.I) * a₀
        = Complex.exp (-(Complex.arg a₀ : ℂ) * Complex.I) *
            ((ρ₀ : ℂ) * Complex.exp ((Complex.arg a₀ : ℂ) * Complex.I)) := by
          rw [harg]; simp [θ]
      _ = (ρ₀ : ℂ) * (Complex.exp (-(Complex.arg a₀ : ℂ) * Complex.I) *
            Complex.exp ((Complex.arg a₀ : ℂ) * Complex.I)) := by ring
      _ = (ρ₀ : ℂ) := by rw [← Complex.exp_add]; simp
  have htan' : dist a₀ a₁ = ρ₀ + ρ₁ :=
    diskMobius_extTangent 0 hnq hr₀ hr₁ ha₀ ha₁ htan
  set b₁ : ℂ := rotateComplex θ a₁
  have hb₁_norm : ‖b₁‖ = ρ₁ := by rw [norm_rotateComplex, ha₁_norm]
  have hb₁_dist : ‖(ρ₀ : ℂ) - b₁‖ = ρ₀ + ρ₁ := by
    rw [← hrot_a0, ← dist_eq_norm]
    dsimp only [b₁]
    rw [dist_rotateComplex, htan']
  have hb₁_eq : b₁ = -(ρ₁ : ℂ) := by
    have hsq1 : b₁.re ^ 2 + b₁.im ^ 2 = ρ₁ ^ 2 := by
      have := congrArg (· ^ 2) hb₁_norm
      simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using this
    have hsq2 : (ρ₀ - b₁.re) ^ 2 + b₁.im ^ 2 = (ρ₀ + ρ₁) ^ 2 := by
      have := congrArg (· ^ 2) hb₁_dist
      simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using this
    have hre : b₁.re = -ρ₁ := by nlinarith
    have him : b₁.im = 0 := by nlinarith
    apply Complex.ext <;> simp [hre, him]
  refine ⟨θ, -q, hnq, ?_, ?_, ?_, ?_⟩
  · rw [diskMobiusCenter_eq_rotateComplex, hrot_a0, hρ₀_eq]
  · exact hρ₀_eq
  · rw [diskMobiusCenter_eq_rotateComplex]; change b₁ = _; rw [hb₁_eq, hρ₁_eq]
  · exact hρ₁_eq

/-- **Pair rigidity**: if `diskMobius θ w` fixes both disks of the canonical pair
`((r₀, r₀), (-r₁, r₁))` (with `r₀, r₁ ∈ (0, 1/2]`), then `w = 0` and `diskMobius θ w z = z`
for every `z : ℂ`. -/
lemma diskMobius_eq_id_of_fix_canonPair {θ : ℝ} {w : ℂ} {r₀ r₁ : ℝ}
    (hw : ‖w‖ < 1) (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 2) (hr₁ : 0 < r₁) (hr₁' : r₁ ≤ 1 / 2)
    (hc₀ : diskMobiusCenter θ w (r₀ : ℂ) r₀ = (r₀ : ℂ))
    (hr₀_eq : diskMobiusRadius w (r₀ : ℂ) r₀ = r₀)
    (hc₁ : diskMobiusCenter θ w (-(r₁ : ℂ)) r₁ = -(r₁ : ℂ))
    (hr₁_eq : diskMobiusRadius w (-(r₁ : ℂ)) r₁ = r₁) :
    w = 0 ∧ ∀ z : ℂ, diskMobius θ w z = z := by
  have ha₀ : ‖(r₀ : ℂ)‖ + r₀ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr₀.le]; linarith
  have ha₁ : ‖-(r₁ : ℂ)‖ + r₁ ≤ 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr₁.le]; linarith
  have h0_cb0 : (0 : ℂ) ∈ Metric.closedBall (r₀ : ℂ) r₀ := by
    simp [Metric.mem_closedBall, dist_eq_norm, Real.norm_of_nonneg hr₀.le]
  have h0_cb1 : (0 : ℂ) ∈ Metric.closedBall (-(r₁ : ℂ)) r₁ := by
    simp [Metric.mem_closedBall, dist_eq_norm, Real.norm_of_nonneg hr₁.le]
  have hT0_cb0 : diskMobius θ w 0 ∈ Metric.closedBall (r₀ : ℂ) r₀ := by
    have h := (diskMobius_mem_closedBall_iff θ hw (by simp) hr₀.le ha₀).mpr h0_cb0
    rwa [hc₀, hr₀_eq] at h
  have hT0_cb1 : diskMobius θ w 0 ∈ Metric.closedBall (-(r₁ : ℂ)) r₁ := by
    have h := (diskMobius_mem_closedBall_iff θ hw (by simp) hr₁.le ha₁).mpr h0_cb1
    rwa [hc₁, hr₁_eq] at h
  have hT0_zero : diskMobius θ w 0 = 0 := by
    set z := diskMobius θ w 0
    rw [Metric.mem_closedBall, dist_eq_norm] at hT0_cb0 hT0_cb1
    have hsq0 : (z.re - r₀) ^ 2 + z.im ^ 2 ≤ r₀ ^ 2 := by
      have := sq_le_sq' (by linarith [norm_nonneg (z - (r₀ : ℂ))]) hT0_cb0
      simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using this
    have hsq1 : (z.re + r₁) ^ 2 + z.im ^ 2 ≤ r₁ ^ 2 := by
      have := sq_le_sq' (by linarith [norm_nonneg (z - -(r₁ : ℂ))]) hT0_cb1
      simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using this
    have h1 : z.re ^ 2 + z.im ^ 2 ≤ 2 * r₀ * z.re := by linarith
    have h2 : z.re ^ 2 + z.im ^ 2 ≤ -2 * r₁ * z.re := by linarith
    have hre0 : z.re = 0 := by nlinarith
    have him0 : z.im = 0 := by nlinarith
    apply Complex.ext <;> simp [hre0, him0]
  have hw0 : w = 0 := by
    have hnorm : ‖diskMobius θ w 0‖ = ‖w‖ := by
      rw [diskMobius_def, zero_add, mul_zero, add_zero, div_one, norm_rotateComplex]
    rw [hT0_zero, norm_zero] at hnorm
    exact norm_eq_zero.mp hnorm.symm
  subst hw0
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [diskMobiusCenter_zero_param, rotateComplex_def] at hc₀
    have hr0_ne : (r₀ : ℂ) ≠ 0 := by exact_mod_cast hr₀.ne'
    exact mul_right_cancel₀ hr0_ne (by simpa using hc₀)
  refine ⟨rfl, fun z ↦ ?_⟩
  simp [diskMobius_def, rotateComplex_def, hexp]

/-- **Pair transitivity**: any two externally tangent pairs in `closedUnitDisk` with matching
`diskParam` values are related by a `diskMobius θ w` (`‖w‖ < 1`). -/
theorem exists_diskMobius_of_tangent_pair
    {c₀ c₁ c₀' c₁' : ℂ} {r₀ r₁ r₀' r₁' : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (ha₀ : ‖c₀‖ + r₀ ≤ 1) (ha₁ : ‖c₁‖ + r₁ ≤ 1)
    (htan : dist c₀ c₁ = r₀ + r₁)
    (hr₀' : 0 < r₀') (hr₁' : 0 < r₁') (ha₀' : ‖c₀'‖ + r₀' ≤ 1) (ha₁' : ‖c₁'‖ + r₁' ≤ 1)
    (htan' : dist c₀' c₁' = r₀' + r₁')
    (hs₀ : diskParam c₀ r₀ = diskParam c₀' r₀')
    (hs₁ : diskParam c₁ r₁ = diskParam c₁' r₁') :
    ∃ (θ : ℝ) (w : ℂ), ‖w‖ < 1 ∧
      diskMobiusCenter θ w c₀ r₀ = c₀' ∧ diskMobiusRadius w c₀ r₀ = r₀' ∧
      diskMobiusCenter θ w c₁ r₁ = c₁' ∧ diskMobiusRadius w c₁ r₁ = r₁' := by
  obtain ⟨θ₁, w₁, hw₁, hc0_1, hr0_1, hc1_1, hr1_1⟩ :=
    exists_diskMobius_to_canonPair hr₀ hr₁ ha₀ ha₁ htan
  obtain ⟨θ₂, w₂, hw₂, hc0_2, hr0_2, hc1_2, hr1_2⟩ :=
    exists_diskMobius_to_canonPair hr₀' hr₁' ha₀' ha₁' htan'
  have hw₂' : ‖-rotateComplex θ₂ w₂‖ < 1 := by simpa using hw₂
  obtain ⟨θ, w, hw, hcomp⟩ := diskMobius_comp (-θ₂) θ₁ hw₂' hw₁
  have h0 := diskMobiusCenter_radius_comp hw₂' hw₁ hw hr₀ ha₀ hcomp
  have h1 := diskMobiusCenter_radius_comp hw₂' hw₁ hw hr₁ ha₁ hcomp
  have hinv0 := diskMobiusCenter_radius_inv_left θ₂ hw₂ hr₀' ha₀'
  have hinv1 := diskMobiusCenter_radius_inv_left θ₂ hw₂ hr₁' ha₁'
  rw [hc0_1, hr0_1, hs₀, ← hc0_2, ← hr0_2] at h0
  rw [hc1_1, hr1_1, hs₁, ← hc1_2, ← hr1_2] at h1
  exact ⟨θ, w, hw, h0.1.symm.trans hinv0.1, h0.2.symm.trans hinv0.2,
    h1.1.symm.trans hinv1.1, h1.2.symm.trans hinv1.2⟩

/-- **Pair rigidity**: if two `diskMobius` automorphisms agree on both disks of an externally
tangent pair in `closedUnitDisk`, then they are identical on `closedUnitDisk` (and hence agree
on all `diskMobiusCenter` / `diskMobiusRadius`). -/
theorem eq_of_diskMobius_eq_on_tangent_pair
    {θ₁ θ₂ : ℝ} {w₁ w₂ c₀ c₁ : ℂ} {r₀ r₁ : ℝ}
    (hw₁ : ‖w₁‖ < 1) (hw₂ : ‖w₂‖ < 1)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (ha₀ : ‖c₀‖ + r₀ ≤ 1) (ha₁ : ‖c₁‖ + r₁ ≤ 1)
    (htan : dist c₀ c₁ = r₀ + r₁)
    (hc₀ : diskMobiusCenter θ₁ w₁ c₀ r₀ = diskMobiusCenter θ₂ w₂ c₀ r₀)
    (hr₀_eq : diskMobiusRadius w₁ c₀ r₀ = diskMobiusRadius w₂ c₀ r₀)
    (hc₁ : diskMobiusCenter θ₁ w₁ c₁ r₁ = diskMobiusCenter θ₂ w₂ c₁ r₁)
    (hr₁_eq : diskMobiusRadius w₁ c₁ r₁ = diskMobiusRadius w₂ c₁ r₁) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → diskMobius θ₁ w₁ z = diskMobius θ₂ w₂ z := by
  obtain ⟨φ, u, hu, hφ0c, hφ0r, hφ1c, hφ1r⟩ :=
    exists_diskMobius_to_canonPair hr₀ hr₁ ha₀ ha₁ htan
  -- Form T = φ ∘ T₂⁻¹ ∘ T₁ ∘ φ⁻¹ fixing the canonical pair
  have hw₂' : ‖-rotateComplex θ₂ w₂‖ < 1 := by simpa using hw₂
  have hu' : ‖-rotateComplex φ u‖ < 1 := by simpa using hu
  obtain ⟨α₁, v₁, hv₁, hcomp₁⟩ := diskMobius_comp (-θ₂) θ₁ hw₂' hw₁
  obtain ⟨α₂, v₂, hv₂, hcomp₂⟩ := diskMobius_comp φ α₁ hu hv₁
  obtain ⟨α₃, v₃, hv₃, hcomp₃⟩ := diskMobius_comp α₂ (-φ) hv₂ hu'
  have hfix_map : ∀ z : ℂ, ‖z‖ ≤ 1 →
      diskMobius α₃ v₃ z =
        diskMobius φ u (diskMobius (-θ₂) (-rotateComplex θ₂ w₂)
          (diskMobius θ₁ w₁ (diskMobius (-φ) (-rotateComplex φ u) z))) := by
    intro z hz
    have hz1 : ‖diskMobius (-φ) (-rotateComplex φ u) z‖ ≤ 1 :=
      mem_closedUnitDisk.mp (diskMobius_mem_closedUnitDisk (-φ) hu' (mem_closedUnitDisk.mpr hz))
    rw [← hcomp₃ z hz, ← hcomp₂ _ hz1, ← hcomp₁ _ hz1]
  set R₀ := canonPairRad (diskParam c₀ r₀)
  set R₁ := canonPairRad (diskParam c₁ r₁)
  have hR₀_pos : 0 < R₀ := canonPairRad_pos (diskParam_nonneg hr₀ ha₀) (diskParam_lt_one hr₀ ha₀)
  have hR₀_le : R₀ ≤ 1 / 2 := canonPairRad_le_half (diskParam_nonneg hr₀ ha₀)
  have hR₁_pos : 0 < R₁ := canonPairRad_pos (diskParam_nonneg hr₁ ha₁) (diskParam_lt_one hr₁ ha₁)
  have hR₁_le : R₁ ≤ 1 / 2 := canonPairRad_le_half (diskParam_nonneg hr₁ ha₁)
  have hR₀_ha : ‖(R₀ : ℂ)‖ + R₀ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hR₀_pos.le]; linarith
  have hR₁_ha : ‖-(R₁ : ℂ)‖ + R₁ ≤ 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le]; linarith
  -- Verify α₃, v₃ fixes both canonical disks
  have hfix0 : diskMobiusCenter α₃ v₃ (R₀ : ℂ) R₀ = (R₀ : ℂ) ∧
      diskMobiusRadius v₃ (R₀ : ℂ) R₀ = R₀ := by
    have hA := diskMobiusCenter_radius_comp hv₂ hu' hv₃ hR₀_pos hR₀_ha hcomp₃
    have hinv_u : diskMobiusCenter (-φ) (-rotateComplex φ u) (R₀ : ℂ) R₀ = c₀ ∧
        diskMobiusRadius (-rotateComplex φ u) (R₀ : ℂ) R₀ = r₀ := by
      have h := diskMobiusCenter_radius_inv_left φ hu hr₀ ha₀
      rwa [hφ0c, hφ0r] at h
    rw [hinv_u.1, hinv_u.2] at hA
    have hB := diskMobiusCenter_radius_comp hu hv₁ hv₂ hr₀ ha₀ hcomp₂
    have hC := diskMobiusCenter_radius_comp hw₂' hw₁ hv₁ hr₀ ha₀ hcomp₁
    have hinv_2 := diskMobiusCenter_radius_inv_left θ₂ hw₂ hr₀ ha₀
    rw [hc₀, hr₀_eq] at hC
    rw [hinv_2.1, hinv_2.2] at hC
    rw [← hC.1, ← hC.2] at hB
    rw [hφ0c, hφ0r] at hB
    exact ⟨hA.1.symm.trans hB.1.symm, hA.2.symm.trans hB.2.symm⟩
  have hfix1 : diskMobiusCenter α₃ v₃ (-(R₁ : ℂ)) R₁ = -(R₁ : ℂ) ∧
      diskMobiusRadius v₃ (-(R₁ : ℂ)) R₁ = R₁ := by
    have hA := diskMobiusCenter_radius_comp hv₂ hu' hv₃ hR₁_pos hR₁_ha hcomp₃
    have hinv_u : diskMobiusCenter (-φ) (-rotateComplex φ u) (-(R₁ : ℂ)) R₁ = c₁ ∧
        diskMobiusRadius (-rotateComplex φ u) (-(R₁ : ℂ)) R₁ = r₁ := by
      have h := diskMobiusCenter_radius_inv_left φ hu hr₁ ha₁
      rwa [hφ1c, hφ1r] at h
    rw [hinv_u.1, hinv_u.2] at hA
    have hB := diskMobiusCenter_radius_comp hu hv₁ hv₂ hr₁ ha₁ hcomp₂
    have hC := diskMobiusCenter_radius_comp hw₂' hw₁ hv₁ hr₁ ha₁ hcomp₁
    have hinv_2 := diskMobiusCenter_radius_inv_left θ₂ hw₂ hr₁ ha₁
    rw [hc₁, hr₁_eq] at hC
    rw [hinv_2.1, hinv_2.2] at hC
    rw [← hC.1, ← hC.2] at hB
    rw [hφ1c, hφ1r] at hB
    exact ⟨hA.1.symm.trans hB.1.symm, hA.2.symm.trans hB.2.symm⟩
  have hid := (diskMobius_eq_id_of_fix_canonPair hv₃ hR₀_pos hR₀_le hR₁_pos hR₁_le
    hfix0.1 hfix0.2 hfix1.1 hfix1.2).2
  intro z hz
  have huz : ‖diskMobius φ u z‖ ≤ 1 :=
    mem_closedUnitDisk.mp (diskMobius_mem_closedUnitDisk φ hu (mem_closedUnitDisk.mpr hz))
  have h1 := hid (diskMobius φ u z)
  rw [hfix_map (diskMobius φ u z) huz, diskMobius_inv_left φ hu hz] at h1
  have h2 := congrArg (diskMobius (-φ) (-rotateComplex φ u)) h1
  have hT1z : ‖diskMobius θ₁ w₁ z‖ ≤ 1 :=
    mem_closedUnitDisk.mp (diskMobius_mem_closedUnitDisk θ₁ hw₁ (mem_closedUnitDisk.mpr hz))
  have hmid : ‖diskMobius (-θ₂) (-rotateComplex θ₂ w₂) (diskMobius θ₁ w₁ z)‖ ≤ 1 :=
    mem_closedUnitDisk.mp
      (diskMobius_mem_closedUnitDisk (-θ₂) hw₂' (mem_closedUnitDisk.mpr hT1z))
  rw [diskMobius_inv_left φ hu hmid, diskMobius_inv_left φ hu hz] at h2
  have h3 := congrArg (diskMobius θ₂ w₂) h2
  rwa [diskMobius_inv_right θ₂ hw₂ hT1z] at h3

/-- Existence and uniqueness of the positively oriented third tangent disk for the canonical
tangency-at-origin pair `((r₀, r₀), (-r₁, r₁))`. -/
private lemma existsUnique_third_disk_canon {r₀ r₁ s₂ : ℝ}
    (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 2) (hr₁ : 0 < r₁) (hr₁' : r₁ ≤ 1 / 2)
    (hs₂0 : 0 ≤ s₂) (hs₂1 : s₂ < 1) :
    ∃! p : ℂ × ℝ,
      0 < p.2 ∧ ‖p.1‖ + p.2 ≤ 1 ∧ diskParam p.1 p.2 = s₂ ∧
      dist (r₀ : ℂ) p.1 = r₀ + p.2 ∧ dist (-(r₁ : ℂ)) p.1 = r₁ + p.2 ∧
      IsPosOrientedTriple (r₀ : ℂ) (-(r₁ : ℂ)) p.1 := by
  have hsum : 0 < r₀ + r₁ := by linarith
  set lam : ℝ := 2 * r₀ * r₁ / (r₀ + r₁)
  have hlam_pos : 0 < lam := by positivity
  have hlam_le : lam ≤ 1 / 2 := by
    dsimp only [lam]
    rw [div_le_div_iff₀ hsum two_pos]
    nlinarith
  set r₂ : ℝ := (1 - s₂) / (2 * ((1 + s₂) + lam * (1 - s₂)))
  have hden_pos : 0 < 2 * ((1 + s₂) + lam * (1 - s₂)) := by nlinarith
  have hr₂_pos : 0 < r₂ := div_pos (by linarith) hden_pos
  set x : ℝ := (r₁ - r₀) / (r₀ + r₁) * r₂
  set ysq : ℝ := 4 * r₀ * r₁ / (r₀ + r₁) ^ 2 * r₂ * (r₂ + r₀ + r₁)
  have hysq_pos : 0 < ysq := by positivity
  set y : ℝ := -Real.sqrt ysq
  have hy_neg : y < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr hysq_pos)
  set c₂ : ℂ := ⟨x, y⟩
  have hc₂_norm_sq : ‖c₂‖ ^ 2 = r₂ ^ 2 + 2 * lam * r₂ := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hxy : c₂.re * c₂.re + c₂.im * c₂.im = x ^ 2 + y ^ 2 := by
      change x * x + y * y = x ^ 2 + y ^ 2; ring
    rw [hxy, show y ^ 2 = ysq by simp [y, Real.sq_sqrt hysq_pos.le]]
    dsimp only [x, ysq, lam]
    field_simp [hsum.ne']; ring
  have h1_sub_r₂ : (1 - r₂) ^ 2 - ‖c₂‖ ^ 2 = 1 - 2 * (1 + lam) * r₂ := by
    rw [hc₂_norm_sq]; ring
  have h1_add_r₂ : (1 + r₂) ^ 2 - ‖c₂‖ ^ 2 = 1 + 2 * (1 - lam) * r₂ := by
    rw [hc₂_norm_sq]; ring
  have hr₂_lt1 : r₂ < 1 := by
    dsimp only [r₂]; rw [div_lt_one hden_pos]; nlinarith
  have hparam_num : 1 - 2 * (1 + lam) * r₂ = s₂ * (1 + 2 * (1 - lam) * r₂) := by
    dsimp only [r₂]; field_simp [hden_pos.ne']; ring
  have hparam_den_pos : 0 < 1 + 2 * (1 - lam) * r₂ := by nlinarith
  have hc₂_le1 : ‖c₂‖ + r₂ ≤ 1 := by
    have hnn : 0 ≤ (1 - r₂) ^ 2 - ‖c₂‖ ^ 2 := by
      rw [h1_sub_r₂, hparam_num]; positivity
    have : ‖c₂‖ ^ 2 ≤ (1 - r₂) ^ 2 := by linarith
    have : ‖c₂‖ ≤ 1 - r₂ := by nlinarith [norm_nonneg c₂]
    linarith
  have hc₂_param : diskParam c₂ r₂ = s₂ := by
    unfold diskParam
    rw [h1_sub_r₂, h1_add_r₂, hparam_num, mul_div_cancel_right₀ s₂ hparam_den_pos.ne']
  have htan0 : dist (r₀ : ℂ) c₂ = r₀ + r₂ := by
    rw [dist_eq_norm, norm_sub_rev]
    have hsq : ‖c₂ - (r₀ : ℂ)‖ ^ 2 = (r₀ + r₂) ^ 2 := by
      have h1 : ‖c₂ - (r₀ : ℂ)‖ ^ 2 = ‖c₂‖ ^ 2 - 2 * r₀ * x + r₀ ^ 2 := by
        simp [Complex.sq_norm, Complex.normSq_apply, c₂]; ring
      rw [h1, hc₂_norm_sq]
      dsimp only [x, lam]; field_simp [hsum.ne']; ring
    nlinarith [norm_nonneg (c₂ - (r₀ : ℂ))]
  have htan1 : dist (-(r₁ : ℂ)) c₂ = r₁ + r₂ := by
    rw [dist_eq_norm, norm_sub_rev]
    have hsq : ‖c₂ - -(r₁ : ℂ)‖ ^ 2 = (r₁ + r₂) ^ 2 := by
      have h1 : ‖c₂ - -(r₁ : ℂ)‖ ^ 2 = ‖c₂‖ ^ 2 + 2 * r₁ * x + r₁ ^ 2 := by
        simp [Complex.sq_norm, Complex.normSq_apply, c₂]; ring
      rw [h1, hc₂_norm_sq]
      dsimp only [x, lam]; field_simp [hsum.ne']; ring
    nlinarith [norm_nonneg (c₂ - -(r₁ : ℂ))]
  have hor : IsPosOrientedTriple (r₀ : ℂ) (-(r₁ : ℂ)) c₂ := by
    rw [isPosOrientedTriple_def]
    have him : (starRingEnd ℂ (-(r₁ : ℂ) - (r₀ : ℂ)) * (c₂ - (r₀ : ℂ))).im = -(r₀ + r₁) * y := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, c₂]
      ring
    rw [him]; nlinarith
  refine ⟨(c₂, r₂), ⟨hr₂_pos, hc₂_le1, hc₂_param, htan0, htan1, hor⟩, ?_⟩
  rintro ⟨c, r⟩ ⟨hr_pos, hle, hpar, ht0, ht1, hor'⟩
  rw [dist_eq_norm, norm_sub_rev] at ht0 ht1
  have hsq0 : (c.re - r₀) ^ 2 + c.im ^ 2 = (r₀ + r) ^ 2 := by
    have := congrArg (· ^ 2) ht0
    simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using this
  have hsq1 : (c.re + r₁) ^ 2 + c.im ^ 2 = (r₁ + r) ^ 2 := by
    have := congrArg (· ^ 2) ht1
    simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using this
  have hcre : c.re = (r₁ - r₀) / (r₀ + r₁) * r := by
    have hdiff : 2 * (r₀ + r₁) * c.re = 2 * (r₁ - r₀) * r := by linarith
    field_simp [hsum.ne']; linarith
  have hcnorm_sq : ‖c‖ ^ 2 = r ^ 2 + 2 * lam * r := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    have h1 : c.re ^ 2 + c.im ^ 2 = r ^ 2 + 2 * r₀ * (r + c.re) := by linarith
    rw [h1, hcre]; dsimp only [lam]; field_simp [hsum.ne']; ring
  have hr_eq : r = r₂ := by
    unfold diskParam at hpar
    have hden_p : (1 + r) ^ 2 - ‖c‖ ^ 2 = 1 + 2 * (1 - lam) * r := by rw [hcnorm_sq]; ring
    have hnum_p : (1 - r) ^ 2 - ‖c‖ ^ 2 = 1 - 2 * (1 + lam) * r := by rw [hcnorm_sq]; ring
    have hd_pos := diskParam_denom_pos hr_pos hle
    rw [hden_p, hnum_p] at hpar
    rw [hden_p] at hd_pos
    have hlin : 1 - 2 * (1 + lam) * r = s₂ * (1 + 2 * (1 - lam) * r) :=
      (div_eq_iff hd_pos.ne').mp hpar
    dsimp only [r₂]; rw [eq_div_iff hden_pos.ne']; linarith
  subst hr_eq
  have hcre_eq : c.re = x := hcre
  have hcim_sq : c.im ^ 2 = ysq := by
    have h1 : c.re ^ 2 + c.im ^ 2 = r₂ ^ 2 + 2 * lam * r₂ := by
      simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using hcnorm_sq
    rw [hcre_eq] at h1
    have h2 : x ^ 2 + y ^ 2 = r₂ ^ 2 + 2 * lam * r₂ := by
      simpa [Complex.sq_norm, Complex.normSq_apply, ← sq, c₂] using hc₂_norm_sq
    rw [show y ^ 2 = ysq by simp [y, Real.sq_sqrt hysq_pos.le]] at h2
    linarith
  have hcim_neg : c.im < 0 := by
    rw [isPosOrientedTriple_def] at hor'
    have him : (starRingEnd ℂ (-(r₁ : ℂ) - (r₀ : ℂ)) * (c - (r₀ : ℂ))).im = -(r₀ + r₁) * c.im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [him] at hor'
    by_contra hge
    push Not at hge
    have hnn : 0 ≤ (r₀ + r₁) * c.im := mul_nonneg hsum.le hge
    linarith
  have hcim_eq : c.im = y := by
    have hsq : (-c.im) ^ 2 = ysq := by linarith
    have := Real.sqrt_sq (by linarith : 0 ≤ -c.im)
    rw [hsq] at this; dsimp only [y]; linarith
  ext
  · exact Complex.ext hcre_eq hcim_eq
  · rfl

/-- **Unique oriented third tangent disk**: for any externally tangent pair `(c₀, r₀), (c₁, r₁)` in
`closedUnitDisk` and any `s₂ ∈ [0, 1)`, there exists a unique disk `(c₂, r₂)` in `closedUnitDisk`
with `diskParam c₂ r₂ = s₂`, externally tangent to both `(c₀, r₀)` and `(c₁, r₁)`, and satisfying
`IsPosOrientedTriple c₀ c₁ c₂`. -/
theorem existsUnique_third_disk {c₀ c₁ : ℂ} {r₀ r₁ s₂ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (ha₀ : ‖c₀‖ + r₀ ≤ 1) (ha₁ : ‖c₁‖ + r₁ ≤ 1)
    (htan : dist c₀ c₁ = r₀ + r₁) (hs₂0 : 0 ≤ s₂) (hs₂1 : s₂ < 1) :
    ∃! p : ℂ × ℝ,
      0 < p.2 ∧ ‖p.1‖ + p.2 ≤ 1 ∧ diskParam p.1 p.2 = s₂ ∧
      dist c₀ p.1 = r₀ + p.2 ∧ dist c₁ p.1 = r₁ + p.2 ∧
      IsPosOrientedTriple c₀ c₁ p.1 := by
  obtain ⟨θ, w, hw, hc0_eq, hr0_eq, hc1_eq, hr1_eq⟩ :=
    exists_diskMobius_to_canonPair hr₀ hr₁ ha₀ ha₁ htan
  set R₀ := canonPairRad (diskParam c₀ r₀)
  set R₁ := canonPairRad (diskParam c₁ r₁)
  have hR₀_pos : 0 < R₀ := canonPairRad_pos (diskParam_nonneg hr₀ ha₀) (diskParam_lt_one hr₀ ha₀)
  have hR₀_le : R₀ ≤ 1 / 2 := canonPairRad_le_half (diskParam_nonneg hr₀ ha₀)
  have hR₁_pos : 0 < R₁ := canonPairRad_pos (diskParam_nonneg hr₁ ha₁) (diskParam_lt_one hr₁ ha₁)
  have hR₁_le : R₁ ≤ 1 / 2 := canonPairRad_le_half (diskParam_nonneg hr₁ ha₁)
  have hR₀_ha : ‖(R₀ : ℂ)‖ + R₀ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hR₀_pos.le]; linarith
  have hR₁_ha : ‖-(R₁ : ℂ)‖ + R₁ ≤ 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le]; linarith
  have hRtan : dist (R₀ : ℂ) (-(R₁ : ℂ)) = R₀ + R₁ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  obtain ⟨⟨b₂, ρ₂⟩, ⟨hρ₂_pos, hb₂_le, hb₂_par, hb₂_t0, hb₂_t1, hb₂_or⟩, huniq⟩ :=
    existsUnique_third_disk_canon hR₀_pos hR₀_le hR₁_pos hR₁_le hs₂0 hs₂1
  have hw' : ‖-rotateComplex θ w‖ < 1 := by simpa using hw
  have hinv0 := diskMobiusCenter_radius_inv_left θ hw hr₀ ha₀
  have hinv1 := diskMobiusCenter_radius_inv_left θ hw hr₁ ha₁
  rw [hc0_eq, hr0_eq] at hinv0
  rw [hc1_eq, hr1_eq] at hinv1
  set c₂ := diskMobiusCenter (-θ) (-rotateComplex θ w) b₂ ρ₂
  set r₂ := diskMobiusRadius (-rotateComplex θ w) b₂ ρ₂
  refine ⟨(c₂, r₂), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact diskMobiusRadius_pos hw' hρ₂_pos hb₂_le
  · exact diskMobiusCenter_norm_add_radius_le_one (-θ) hw' hρ₂_pos.le hb₂_le
  · rw [diskParam_diskMobius (-θ) hw' hρ₂_pos hb₂_le]; exact hb₂_par
  · rw [← hinv0.1, ← hinv0.2]
    exact diskMobius_extTangent (-θ) hw' hR₀_pos hρ₂_pos hR₀_ha hb₂_le hb₂_t0
  · rw [← hinv1.1, ← hinv1.2]
    exact diskMobius_extTangent (-θ) hw' hR₁_pos hρ₂_pos hR₁_ha hb₂_le hb₂_t1
  · rw [← hinv0.1, ← hinv1.1]
    exact diskMobius_preserves_isPosOrientedTriple (-θ) hw' hR₀_pos hR₁_pos hρ₂_pos
      hR₀_ha hR₁_ha hb₂_le hRtan hb₂_t1 (by simpa [dist_comm, add_comm] using hb₂_t0) hb₂_or
  · rintro ⟨c, r⟩ ⟨hr_pos, hle, hpar, ht0, ht1, hor⟩
    have hmap : (diskMobiusCenter θ w c r, diskMobiusRadius w c r) = (b₂, ρ₂) := by
      apply huniq
      refine ⟨diskMobiusRadius_pos hw hr_pos hle,
        diskMobiusCenter_norm_add_radius_le_one θ hw hr_pos.le hle,
        (diskParam_diskMobius θ hw hr_pos hle).trans hpar, ?_, ?_, ?_⟩
      · rw [← hc0_eq, ← hr0_eq]; exact diskMobius_extTangent θ hw hr₀ hr_pos ha₀ hle ht0
      · rw [← hc1_eq, ← hr1_eq]; exact diskMobius_extTangent θ hw hr₁ hr_pos ha₁ hle ht1
      · rw [← hc0_eq, ← hc1_eq]
        exact diskMobius_preserves_isPosOrientedTriple θ hw hr₀ hr₁ hr_pos ha₀ ha₁ hle
          htan ht1 (by simpa [dist_comm, add_comm] using ht0) hor
    have hinv := diskMobiusCenter_radius_inv_left θ hw hr_pos hle
    have hc_eq : diskMobiusCenter θ w c r = b₂ := congrArg Prod.fst hmap
    have hr_eq : diskMobiusRadius w c r = ρ₂ := congrArg Prod.snd hmap
    rw [hc_eq, hr_eq] at hinv
    exact Prod.ext hinv.1.symm hinv.2.symm

end CanonicalPairAndThirdDisk

/-! ### 4. Origin Angle Formula: `ccwAngle c₁ c₂ = hypAngle s₀ s₁ s₂` -/

section OriginAngle

/-- When `B(0, r₀)` is centered at the origin and externally tangent to `B(c₁, r₁)` and
`B(c₂, r₂)` in `closedUnitDisk` with `B(c₁, r₁)` externally tangent to `B(c₂, r₂)` and
`(0, c₁, c₂)` positively oriented, the counterclockwise angle `ccwAngle c₁ c₂` equals
`hypAngle (diskParam 0 r₀) (diskParam c₁ r₁) (diskParam c₂ r₂)`. -/
theorem ccwAngle_eq_hypAngle_of_origin {c₁ c₂ : ℂ} {r₀ r₁ r₂ : ℝ}
    (hr₀ : 0 < r₀) (hr₀' : r₀ < 1) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha₁ : ‖c₁‖ + r₁ ≤ 1) (ha₂ : ‖c₂‖ + r₂ ≤ 1)
    (h01 : ‖c₁‖ = r₀ + r₁) (h02 : ‖c₂‖ = r₀ + r₂) (h12 : dist c₁ c₂ = r₁ + r₂)
    (hor : IsPosOrientedTriple 0 c₁ c₂) :
    ccwAngle c₁ c₂ = hypAngle (diskParam 0 r₀) (diskParam c₁ r₁) (diskParam c₂ r₂) := by
  set s₀ := diskParam 0 r₀
  set s₁ := diskParam c₁ r₁
  set s₂ := diskParam c₂ r₂
  have hs₀_eq : s₀ = ((1 - r₀) / (1 + r₀)) ^ 2 := diskParam_zero_center r₀
  have hsq0 : Real.sqrt s₀ = (1 - r₀) / (1 + r₀) := by
    rw [hs₀_eq, Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]
  have hs0_0 : 0 ≤ s₀ := diskParam_nonneg hr₀ (by simpa using hr₀'.le)
  have hs0_1 : s₀ < 1 := diskParam_lt_one hr₀ (by simpa using hr₀'.le)
  have hs1_0 : 0 ≤ s₁ := diskParam_nonneg hr₁ ha₁
  have hs1_1 : s₁ < 1 := diskParam_lt_one hr₁ ha₁
  have hs2_0 : 0 ≤ s₂ := diskParam_nonneg hr₂ ha₂
  have hs2_1 : s₂ < 1 := diskParam_lt_one hr₂ ha₂
  have hratio : ∀ (c : ℂ) (r : ℝ), 0 < r → ‖c‖ + r ≤ 1 → ‖c‖ = r₀ + r →
      r / (r₀ + r) = Real.sqrt s₀ * (1 - diskParam c r) / (1 - s₀ * diskParam c r) := by
    intro c r hr ha hc
    have hden_pos : 0 < (1 + r) ^ 2 - (r₀ + r) ^ 2 := by
      have := diskParam_denom_pos hr ha; rwa [hc] at this
    have hpar : diskParam c r = ((1 - r) ^ 2 - (r₀ + r) ^ 2) / ((1 + r) ^ 2 - (r₀ + r) ^ 2) := by
      rw [diskParam_def, hc]
    have h1r0 : 1 + r₀ ≠ 0 := by linarith
    have h1mr0 : 1 - r₀ ≠ 0 := by linarith
    have h1_sub : 1 - diskParam c r = 4 * r / ((1 + r) ^ 2 - (r₀ + r) ^ 2) := by
      rw [hpar]
      field_simp [hden_pos.ne']; ring
    have h1_sub_mul : 1 - s₀ * diskParam c r =
        4 * (1 - r₀) * (r₀ + r) / ((1 + r₀) * ((1 + r) ^ 2 - (r₀ + r) ^ 2)) := by
      rw [hpar, hs₀_eq]
      field_simp [hden_pos.ne', h1r0]; ring
    rw [hsq0, h1_sub, h1_sub_mul]
    have hne2 : r₀ + r ≠ 0 := by linarith
    field_simp [hne2, hden_pos.ne', h1r0, h1mr0]
  have h1 := hratio c₁ r₁ hr₁ ha₁ h01
  have h2 := hratio c₂ r₂ hr₂ ha₂ h02
  have hprod : (r₁ / (r₀ + r₁)) * (r₂ / (r₀ + r₂)) =
      s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂)) := by
    rw [h1, h2]
    have hsq : Real.sqrt s₀ * Real.sqrt s₀ = s₀ := Real.mul_self_sqrt hs0_0
    have hnum : Real.sqrt s₀ * (1 - s₁) * (Real.sqrt s₀ * (1 - s₂)) =
        s₀ * (1 - s₁) * (1 - s₂) := by
      calc Real.sqrt s₀ * (1 - s₁) * (Real.sqrt s₀ * (1 - s₂))
          = (Real.sqrt s₀ * Real.sqrt s₀) * (1 - s₁) * (1 - s₂) := by ring
        _ = s₀ * (1 - s₁) * (1 - s₂) := by rw [hsq]
    rw [div_mul_div_comm, hnum]
  -- Compute ccwAngle c₁ c₂ from the positive cross product and law of cosines
  have hc₁_ne : c₁ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hc₂_ne : c₂ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have him_pos : 0 < (c₂ / c₁).im := by
    rw [isPosOrientedTriple_def, sub_zero, sub_zero] at hor
    have hdiv : (c₂ / c₁).im = (starRingEnd ℂ c₁ * c₂).im / Complex.normSq c₁ := by
      rw [div_eq_mul_inv, Complex.inv_def, mul_comm, Complex.mul_im]
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [hdiv]
    exact div_pos hor (Complex.normSq_pos.mpr hc₁_ne)
  have hsin_arg_pos : 0 < Real.sin (c₂ / c₁).arg := by
    rw [Complex.sin_arg]
    exact div_pos him_pos (norm_pos_iff.mpr (div_ne_zero hc₂_ne hc₁_ne))
  have harg_pos : 0 < (c₂ / c₁).arg := by
    by_contra hle
    push Not at hle
    have hneg_pi : -Real.pi ≤ (c₂ / c₁).arg := (Complex.neg_pi_lt_arg (c₂ / c₁)).le
    have hsin_le : Real.sin (c₂ / c₁).arg ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hneg_pi
    linarith
  have harg_lt : (c₂ / c₁).arg < Real.pi := by
    have hle := Complex.arg_le_pi (c₂ / c₁)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rw [heq, Real.sin_pi] at hsin_arg_pos
    exact lt_irrefl 0 hsin_arg_pos
  have hccw_eq : ccwAngle c₁ c₂ = (c₂ / c₁).arg := by
    rw [ccwAngle_def]
    simp [harg_pos.le]
  set θ := (c₂ / c₁).arg
  have hcos : Real.cos θ = ((r₀ + r₁) ^ 2 + (r₀ + r₂) ^ 2 - (r₁ + r₂) ^ 2) /
      (2 * (r₀ + r₁) * (r₀ + r₂)) := by
    have hre : Real.cos θ = (c₂ / c₁).re / ‖c₂ / c₁‖ := Complex.cos_arg (div_ne_zero hc₂_ne hc₁_ne)
    have hdot : 2 * (starRingEnd ℂ c₁ * c₂).re = ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 - ‖c₁ - c₂‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.sub_re, Complex.sub_im]
      ring
    have hre_div : (c₂ / c₁).re = (starRingEnd ℂ c₁ * c₂).re / ‖c₁‖ ^ 2 := by
      rw [div_eq_mul_inv, Complex.inv_def, Complex.sq_norm, ← mul_assoc, mul_comm c₂,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    rw [hre, hre_div, norm_div]
    have hc1n : ‖c₁‖ ≠ 0 := by linarith
    have hc2n : ‖c₂‖ ≠ 0 := by linarith
    have hdist : ‖c₁ - c₂‖ = r₁ + r₂ := by simpa [dist_eq_norm] using h12
    have hstep : (starRingEnd ℂ c₁ * c₂).re / ‖c₁‖ ^ 2 / (‖c₂‖ / ‖c₁‖) =
        2 * (starRingEnd ℂ c₁ * c₂).re / (2 * ‖c₁‖ * ‖c₂‖) := by
      field_simp [hc1n, hc2n]
    rw [hstep, hdot, h01, h02, hdist]
  have hsin_sq : Real.sin (θ / 2) ^ 2 = (r₁ / (r₀ + r₁)) * (r₂ / (r₀ + r₂)) := by
    have hhalf : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      have h1 := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    rw [hhalf, hcos]
    have hne1 : r₀ + r₁ ≠ 0 := by linarith
    have hne2 : r₀ + r₂ ≠ 0 := by linarith
    field_simp [hne1, hne2]; ring
  have hsin_eq : Real.sin (θ / 2) =
      Real.sqrt (s₀ * (1 - s₁) * (1 - s₂) / ((1 - s₀ * s₁) * (1 - s₀ * s₂))) := by
    have hnn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [← Real.sqrt_sq hnn, hsin_sq, hprod]
  rw [hccw_eq, hypAngle_def, ← hsin_eq, Real.arcsin_sin (by linarith) (by linarith)]
  ring

end OriginAngle

end PaperLib.CirclePacking
