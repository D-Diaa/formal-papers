module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.PathConnected

import TauCeti.Analysis.Complex.PlaneSeparation.LocalSeparation
import TauCeti.Topology.JordanCurve.Path

/-!
# Planar Polygonal Crossings and Simple Return Loops

Pure 2D planar topology (independent of dynamical systems) used to prove Haefliger's non-existence
of closed transverse loops in simply connected codimension-1 foliated spaces:

For an injective polygonal ray `polyRay P` crossing an oriented segment `[u, v]` strictly in one
direction (`- → +`), crossings are strictly monotone along `[u, v]`, consecutive crossings enclose
a Jordan curve separating the prefix of `P` from its suffix (`monotone_crossing_and_separation`),
and no other disjoint crossing edge can be visited more than once between consecutive crossings
(`simple_return_loop`).
-/

@[expose] public section

namespace Dynamics

open Complex Filter Metric Set Topology

/-! ### 1. Planar determinant, segments, and polygonal rays -/

section PlanarGeometry

/-- 2D cross product / oriented area determinant `w.re * z.im - w.im * z.re`. -/
def det2 (w z : ℂ) : ℝ := w.re * z.im - w.im * z.re

lemma det2_def (w z : ℂ) : det2 w z = w.re * z.im - w.im * z.re := rfl

lemma det2_eq_star_mul_im (w z : ℂ) : det2 w z = (star w * z).im := by
  simp [det2, Complex.mul_im]; ring

@[simp] lemma det2_self (w : ℂ) : det2 w w = 0 := by
  simp [det2]; ring

@[simp] lemma det2_zero_right (w : ℂ) : det2 w 0 = 0 := by
  simp [det2]

lemma det2_skew (w z : ℂ) : det2 z w = -det2 w z := by
  simp [det2]; ring

lemma det2_add_right (w z₁ z₂ : ℂ) : det2 w (z₁ + z₂) = det2 w z₁ + det2 w z₂ := by
  simp [det2]; ring

lemma det2_sub_right (w z₁ z₂ : ℂ) : det2 w (z₁ - z₂) = det2 w z₁ - det2 w z₂ := by
  simp [det2]; ring

lemma det2_smul_right (w z : ℂ) (r : ℝ) : det2 w ((r : ℂ) * z) = r * det2 w z := by
  simp [det2]; ring

lemma det2_I_mul_self (w : ℂ) : det2 w (Complex.I * w) = ‖w‖ ^ 2 := by
  have h := Complex.sq_norm w
  rw [Complex.normSq_apply] at h
  simp [det2]; linarith

lemma det2_star_neg (w z : ℂ) : det2 (-star w) (star z) = det2 w z := by
  simp [det2]

/-- Parametrized line segment `seg u v t = u + t * (v - u)`. -/
def seg (u v : ℂ) (t : ℝ) : ℂ := u + (t : ℂ) * (v - u)

lemma seg_def (u v : ℂ) (t : ℝ) : seg u v t = u + (t : ℂ) * (v - u) := rfl

@[simp] lemma seg_zero (u v : ℂ) : seg u v 0 = u := by
  simp [seg]

@[simp] lemma seg_one (u v : ℂ) : seg u v 1 = v := by
  simp [seg]

lemma seg_symm (u v : ℂ) (t : ℝ) : seg v u t = seg u v (1 - t) := by
  simp [seg]; ring

lemma seg_star (u v : ℂ) (t : ℝ) : seg (star v) (star u) (1 - t) = star (seg u v t) := by
  simp [seg, star_add, star_mul, star_sub]
  ring

lemma continuous_seg (u v : ℂ) : Continuous (seg u v) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

lemma seg_injective {u v : ℂ} (huv : u ≠ v) : Function.Injective (seg u v) := by
  intro t₁ t₂ heq
  have h1 : ((t₁ - t₂ : ℝ) : ℂ) * (v - u) = 0 := by
    have : u + (t₁ : ℂ) * (v - u) = u + (t₂ : ℂ) * (v - u) := heq
    push_cast; linear_combination this
  rcases mul_eq_zero.mp h1 with ht | hv
  · exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ht)
  · exact (sub_ne_zero.mpr huv.symm hv).elim

lemma det2_seg_sub (u v : ℂ) (t : ℝ) : det2 (v - u) (seg u v t - u) = 0 := by
  have : seg u v t - u = (t : ℂ) * (v - u) := by simp [seg]
  rw [this, det2_smul_right, det2_self, mul_zero]

lemma det2_seg_add_perp (u v : ℂ) (s y : ℝ) :
    det2 (v - u) ((seg u v s + Complex.I * (y : ℂ) * (v - u)) - u) = y * ‖v - u‖ ^ 2 := by
  have h1 : (seg u v s + Complex.I * (y : ℂ) * (v - u)) - u =
      (s : ℂ) * (v - u) + (y : ℂ) * (Complex.I * (v - u)) := by
    simp [seg]; ring
  rw [h1, det2_add_right, det2_smul_right, det2_self, mul_zero, zero_add,
    det2_smul_right, det2_I_mul_self]

lemma det2_line_param {d q : ℂ} (hd : d ≠ 0) (h0 : det2 d q = 0) :
    ∃ t : ℝ, q = (t : ℂ) * d := by
  refine ⟨(star d * q).re / ‖d‖ ^ 2, ?_⟩
  have hnorm : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  have hsq : star d * d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  have hprod : star d * q = (((star d * q).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im, ← det2_eq_star_mul_im, h0]
  have hstar_ne : star d ≠ 0 := by simpa using hd
  apply mul_left_cancel₀ hstar_ne
  calc star d * q = (((star d * q).re : ℝ) : ℂ) := hprod
    _ = (((star d * q).re / ‖d‖ ^ 2 : ℝ) : ℂ) * ((‖d‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hnorm]
    _ = (((star d * q).re / ‖d‖ ^ 2 : ℝ) : ℂ) * (star d * d) := by rw [hsq]
    _ = star d * ((((star d * q).re / ‖d‖ ^ 2 : ℝ) : ℂ) * d) := by ring

lemma complex_decomp_along {d q : ℂ} (hd : d ≠ 0) :
    ∃ x y : ℝ,
      q = (x : ℂ) * d + Complex.I * (y : ℂ) * d ∧ y = det2 d q / ‖d‖ ^ 2 := by
  refine ⟨(star d * q).re / ‖d‖ ^ 2, det2 d q / ‖d‖ ^ 2, ?_, rfl⟩
  have hnorm : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  have hsq : star d * d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; norm_cast
  have hstar_ne : star d ≠ 0 := by simpa using hd
  apply mul_left_cancel₀ hstar_ne
  have hre_im : star d * q = ((star d * q).re : ℂ) + Complex.I * ((det2 d q : ℝ) : ℂ) := by
    rw [det2_eq_star_mul_im]
    apply Complex.ext <;> simp
  calc star d * q = ((star d * q).re : ℂ) + Complex.I * ((det2 d q : ℝ) : ℂ) := hre_im
    _ = ((((star d * q).re / ‖d‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((det2 d q / ‖d‖ ^ 2 : ℝ) : ℂ)) * ((‖d‖ ^ 2 : ℝ) : ℂ) := by
        rw [add_mul, mul_assoc Complex.I, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          div_mul_cancel₀ _ hnorm, div_mul_cancel₀ _ hnorm]
    _ = ((((star d * q).re / ‖d‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((det2 d q / ‖d‖ ^ 2 : ℝ) : ℂ)) * (star d * d) := by rw [hsq]
    _ = star d * ((((star d * q).re / ‖d‖ ^ 2 : ℝ) : ℂ) * d +
          Complex.I * ((det2 d q / ‖d‖ ^ 2 : ℝ) : ℂ) * d) := by ring

lemma det2_seg_affine (w p a b : ℂ) (t : ℝ) :
    det2 w (seg a b t - p) = (1 - t) * det2 w (a - p) + t * det2 w (b - p) := by
  have h : seg a b t - p = ((1 - t : ℝ) : ℂ) * (a - p) + (t : ℂ) * (b - p) := by
    simp [seg]; ring
  rw [h, det2_add_right, det2_smul_right, det2_smul_right]

/-- Piecewise-linear polygonal ray through vertices `P : ℕ → ℂ` on `[0, ∞)`. -/
noncomputable def polyRay (P : ℕ → ℂ) (t : ℝ) : ℂ :=
  seg (P (Nat.floor t)) (P (Nat.floor t + 1)) (t - Nat.floor t)

@[simp] lemma polyRay_nat (P : ℕ → ℂ) (k : ℕ) : polyRay P (k : ℝ) = P k := by
  simp [polyRay, Nat.floor_natCast]

lemma polyRay_eq_seg {P : ℕ → ℂ} {k : ℕ} {t : ℝ}
    (ht1 : (k : ℝ) ≤ t) (ht2 : t ≤ (k : ℝ) + 1) :
    polyRay P t = seg (P k) (P (k + 1)) (t - k) := by
  rcases eq_or_lt_of_le ht2 with rfl | hlt
  · have h1 : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, polyRay_nat]
    simp [seg]
  · have hfl : Nat.floor t = k :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht1)).mpr ⟨ht1, hlt⟩
    simp [polyRay, hfl]

lemma polyRay_star (P : ℕ → ℂ) (t : ℝ) :
    polyRay (fun k ↦ star (P k)) t = star (polyRay P t) := by
  simp [polyRay, seg, star_add, star_mul, star_sub]; ring

lemma continuousOn_polyRay_Icc (P : ℕ → ℂ) (N : ℕ) :
    ContinuousOn (polyRay P) (Set.Icc (0 : ℝ) (N : ℝ)) := by
  induction N with
  | zero =>
    have h0 : Set.Icc (0 : ℝ) ((0 : ℕ) : ℝ) = {0} := by simp
    rw [h0]
    exact continuousOn_singleton _ _
  | succ N ih =>
    have hunion : Set.Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ) =
        Set.Icc (0 : ℝ) (N : ℝ) ∪ Set.Icc (N : ℝ) ((N : ℝ) + 1) := by
      ext t; simp only [Set.mem_Icc, Set.mem_union, Nat.cast_add, Nat.cast_one]
      constructor
      · intro ⟨h0, h1⟩
        by_cases hN : t ≤ (N : ℝ)
        · exact Or.inl ⟨h0, hN⟩
        · exact Or.inr ⟨le_of_not_ge hN, h1⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
        · exact ⟨h0, by linarith⟩
        · exact ⟨le_trans (Nat.cast_nonneg N) h0, h1⟩
    rw [hunion]
    have hstep : ContinuousOn (polyRay P) (Set.Icc (N : ℝ) ((N : ℝ) + 1)) := by
      have hseg : ContinuousOn (fun t : ℝ ↦ seg (P N) (P (N + 1)) (t - N))
          (Set.Icc (N : ℝ) ((N : ℝ) + 1)) :=
        ((continuous_seg _ _).comp (continuous_id.sub continuous_const)).continuousOn
      exact hseg.congr (fun t ht ↦ polyRay_eq_seg ht.1 ht.2)
    exact ih.union_of_isClosed hstep isClosed_Icc isClosed_Icc

lemma continuousOn_polyRay (P : ℕ → ℂ) : ContinuousOn (polyRay P) (Set.Ici (0 : ℝ)) := by
  intro t ht
  let N : ℕ := Nat.floor t + 1
  have ht_lt : t < (N : ℝ) := by
    have := Nat.lt_floor_add_one t
    simpa [N] using this
  have hmem : Set.Icc (0 : ℝ) (N : ℝ) ∈ 𝓝[Set.Ici (0 : ℝ)] t := by
    refine Filter.mem_of_superset
      (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht_lt)) self_mem_nhdsWithin) ?_
    intro x hx
    exact ⟨hx.2, le_of_lt hx.1⟩
  exact ((continuousOn_polyRay_Icc P N).continuousWithinAt
    ⟨ht, le_of_lt ht_lt⟩).mono_of_mem_nhdsWithin hmem

/-- Path along `polyRay P` from `P a` to `P b` (`a ≤ b`). -/
noncomputable def polyPath (P : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) : Path (P a) (P b) where
  toFun t := polyRay P ((a : ℝ) + (t : ℝ) * ((b : ℝ) - (a : ℝ)))
  continuous_toFun := by
    refine (continuousOn_polyRay P).comp_continuous
      (continuous_const.add (continuous_subtype_val.mul continuous_const)) fun t ↦ ?_
    have hba : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hab)
    have h1 : (0 : ℝ) ≤ (t : ℝ) * ((b : ℝ) - (a : ℝ)) := mul_nonneg t.2.1 hba
    have h2 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    exact Set.mem_Ici.mpr (by linarith)
  source' := by simp
  target' := by simp

lemma range_polyPath (P : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) :
    Set.range (polyPath P hab) = polyRay P '' Set.Icc (a : ℝ) (b : ℝ) := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    have hba : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hab)
    refine ⟨(a : ℝ) + (t : ℝ) * ((b : ℝ) - (a : ℝ)), ⟨?_, ?_⟩, rfl⟩
    · nlinarith [t.2.1, hba]
    · nlinarith [t.2.2, hba]
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hs : s = (a : ℝ) := le_antisymm hs2 hs1
      refine ⟨0, ?_⟩
      simp [polyPath, hs]
    · have hpos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
      let r : ℝ := (s - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
      have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hs1) hpos.le,
        (div_le_one hpos).mpr (by linarith)⟩
      refine ⟨⟨r, hr⟩, ?_⟩
      change polyRay P ((a : ℝ) + r * ((b : ℝ) - (a : ℝ))) = polyRay P s
      have heq : (a : ℝ) + r * ((b : ℝ) - (a : ℝ)) = s := by
        dsimp only [r]; field_simp [hpos.ne']; ring
      rw [heq]

lemma injective_polyPath {P : ℕ → ℂ} (hinj : Set.InjOn (polyRay P) (Set.Ici (0 : ℝ)))
    {a b : ℕ} (hab : a < b) : Function.Injective (polyPath P hab.le) := by
  intro t₁ t₂ heq
  have hba : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hab)
  have h1 : (0 : ℝ) ≤ (a : ℝ) + (t₁ : ℝ) * ((b : ℝ) - (a : ℝ)) := by
    have := Nat.cast_nonneg (α := ℝ) a; nlinarith [t₁.2.1]
  have h2 : (0 : ℝ) ≤ (a : ℝ) + (t₂ : ℝ) * ((b : ℝ) - (a : ℝ)) := by
    have := Nat.cast_nonneg (α := ℝ) a; nlinarith [t₂.2.1]
  have harg := hinj h1 h2 heq
  apply Subtype.ext
  nlinarith

/-- Straight-line path from `u` to `v`. -/
def segPath (u v : ℂ) : Path u v where
  toFun t := seg u v t
  continuous_toFun := (continuous_seg u v).comp continuous_subtype_val
  source' := seg_zero u v
  target' := seg_one u v

lemma range_segPath (u v : ℂ) : Set.range (segPath u v) = seg u v '' Set.Icc (0 : ℝ) 1 := by
  ext z; constructor
  · rintro ⟨t, rfl⟩; exact ⟨t, t.2, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩

lemma injective_segPath {u v : ℂ} (huv : u ≠ v) : Function.Injective (segPath u v) :=
  fun _ _ h ↦ Subtype.ext (seg_injective huv h)

lemma exists_pos_dist_of_isCompact_disjoint {K₁ K₂ : Set ℂ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ δ > 0, ∀ x ∈ K₁, ∀ y ∈ K₂, δ ≤ dist x y := by
  by_cases hne : (K₁ ×ˢ K₂).Nonempty
  · obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
      (hK₁.prod hK₂).exists_isMinOn hne continuous_dist.continuousOn
    have hpos : 0 < dist x₀ y₀ := dist_pos.mpr fun heq ↦
      Set.disjoint_left.mp hdisj hx₀ (heq ▸ hy₀)
    exact ⟨dist x₀ y₀, hpos, fun x hx y hy ↦ isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩⟩
  · exact ⟨1, zero_lt_one, fun x hx y hy ↦ (hne ⟨(x, y), hx, hy⟩).elim⟩

end PlanarGeometry

/-! ### 2. Monotone crossings and simple return loops via TauCeti Jordan separation -/

section MonotoneCrossing

/-- Predicate recording that a polygonal ray `P` crosses the nondegenerate oriented segment
`[u, v]` only at positive integer indices `k ≥ 1`, only in its open interior `(u, v)`, and always
strictly from the negative side (`det2 < 0`) to the positive side (`det2 > 0`). -/
structure CrossingEdge (P : ℕ → ℂ) (u v : ℂ) : Prop where
  ne : u ≠ v
  hits_at_pos_nat : ∀ t : ℝ, 0 ≤ t → polyRay P t ∈ seg u v '' Set.Icc (0 : ℝ) 1 →
    ∃ k : ℕ, 1 ≤ k ∧ t = (k : ℝ) ∧ ∃ s ∈ Set.Ioo (0 : ℝ) 1, P k = seg u v s
  cross_dir : ∀ k : ℕ, 1 ≤ k → P k ∈ seg u v '' Set.Ioo (0 : ℝ) 1 →
    det2 (v - u) (P (k - 1) - u) < 0 ∧ 0 < det2 (v - u) (P (k + 1) - u)

lemma CrossingEdge.conj_rev {P : ℕ → ℂ} {u v : ℂ} (hc : CrossingEdge P u v) :
    CrossingEdge (fun k ↦ star (P k)) (star v) (star u) where
  ne h := hc.ne ((star_injective h).symm)
  hits_at_pos_nat t ht hmem := by
    rw [polyRay_star] at hmem
    obtain ⟨s, hs, hseq⟩ := hmem
    have hmem' : polyRay P t ∈ seg u v '' Set.Icc (0 : ℝ) 1 := by
      refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      apply star_injective
      rw [← seg_star]
      simpa using hseq
    obtain ⟨k, hk1, rfl, s', hs', hPk⟩ := hc.hits_at_pos_nat t ht hmem'
    refine ⟨k, hk1, rfl, 1 - s', ⟨by linarith [hs'.2], by linarith [hs'.1]⟩, ?_⟩
    rw [seg_star, ← hPk]
  cross_dir k hk1 hmem := by
    obtain ⟨s, hs, hPk⟩ := hmem
    have hmem' : P k ∈ seg u v '' Set.Ioo (0 : ℝ) 1 := by
      refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      apply star_injective
      rw [← seg_star]
      simpa using hPk
    have hdir := hc.cross_dir k hk1 hmem'
    have hdet : ∀ z : ℂ, det2 (star u - star v) (star z - star v) = det2 (v - u) (z - u) := by
      intro z
      have h1 : star u - star v = -star (v - u) := by simp [star_sub]
      have h2 : star z - star v = star (z - u) - star (v - u) := by simp [star_sub]
      rw [h1, h2, det2_sub_right, det2_star_neg, det2_star_neg, det2_self, sub_zero]
    rw [hdet, hdet]
    exact hdir

/-- Lower-strip half of `jordan_consec_strips`: connects `aNeg` inside `Cᶜ` to
`polyRay P '' (k - 1, k)` for any crossing `k` of `[u, v]` at parameter `s < s₂`. -/
private lemma jordan_lower_strip {P : ℕ → ℂ} {u v : ℂ} (hc : CrossingEdge P u v)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) {s₁ s₂ s_m r₀ η₁ : ℝ}
    (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hPk₁ : P k₁ = seg u v s₁) (hPk₂ : P k₂ = seg u v s₂)
    (hconsec : ∀ k, k₁ < k → k < k₂ → P k ∉ seg u v '' Set.Icc (0 : ℝ) 1)
    (hsm_lt : s₁ < s_m ∧ s_m < s₂) (hη₁_pos : 0 < η₁)
    (hη₁_le : η₁ ≤ r₀ / (2 * ‖v - u‖))
    (hseg_eq : seg (P k₁) (P k₂) '' Set.Icc (0 : ℝ) 1 = seg u v '' Set.Icc s₁ s₂)
    (hline : ∀ z ∈ Metric.ball (seg u v s_m) r₀,
      z ∈ (polyRay P '' Set.Icc (k₁ : ℝ) (k₂ : ℝ) ∪
          seg (P k₁) (P k₂) '' Set.Icc (0 : ℝ) 1) ↔
        (star (v - u) * (z - seg u v s_m)).im = 0)
    (k : ℕ) (s : ℝ) (hk : 1 ≤ k) (hs : s ∈ Set.Ioo (0 : ℝ) s₂) (hPk : P k = seg u v s) :
    let C : Set ℂ :=
      polyRay P '' Set.Icc (k₁ : ℝ) (k₂ : ℝ) ∪
        seg (P k₁) (P k₂) '' Set.Icc (0 : ℝ) 1
    let aNeg : ℂ := seg u v s_m - Complex.I * ((η₁ / 2 : ℝ) : ℂ) * (v - u)
    ∃ t ∈ Set.Ioo ((k : ℝ) - 1) (k : ℝ),
      polyRay P t ∈ connectedComponentIn Cᶜ aNeg := by
  intro C aNeg
  have hd_ne : v - u ≠ 0 := sub_ne_zero.mpr hc.ne.symm
  have hd_pos : 0 < ‖v - u‖ := norm_pos_iff.mpr hd_ne
  let m : ℂ := seg u v s_m
  let ε₀ : ℝ := η₁ / 2
  have hε₀_pos : 0 < ε₀ := half_pos hη₁_pos
  let s_r : ℝ := max s_m ((s + s₂) / 2)
  have hsr_lt : s_r < s₂ := max_lt hsm_lt.2 (by linarith [hs.2])
  have hs_lt_sr : s < s_r := lt_of_lt_of_le (by linarith [hs.2]) (le_max_right _ _)
  have hsm_le_sr : s_m ≤ s_r := le_max_left _ _
  let K₂ : Set ℂ := polyRay P '' Set.Icc ((k₁ + 1 : ℕ) : ℝ) (k₂ : ℝ)
  let S₂ : Set ℂ := seg u v '' Set.Icc 0 s_r
  have hK₂_comp : IsCompact K₂ :=
    isCompact_Icc.image_of_continuousOn
      ((continuousOn_polyRay P).mono fun t ht ↦ le_trans (Nat.cast_nonneg _) ht.1)
  have hS₂_comp : IsCompact S₂ := isCompact_Icc.image (continuous_seg u v)
  have hK₂_disj : Disjoint K₂ S₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨s', hs', hseq⟩
    have hmem : polyRay P t ∈ seg u v '' Set.Icc (0 : ℝ) 1 :=
      ⟨s', ⟨hs'.1, by linarith [hs₂.2, hsr_lt, hs'.2]⟩, hseq⟩
    obtain ⟨j, _, rfl, _, _, _⟩ :=
      hc.hits_at_pos_nat t (le_trans (Nat.cast_nonneg _) ht.1) hmem
    have hj_ge : k₁ + 1 ≤ j := Nat.cast_le.mp ht.1
    have hj_le : j ≤ k₂ := Nat.cast_le.mp ht.2
    rcases eq_or_lt_of_le hj_le with rfl | hlt
    · rw [polyRay_nat, hPk₂] at hseq
      have := seg_injective hc.ne hseq
      linarith [hsr_lt, hs'.2]
    · exact hconsec j (by omega) hlt (by simpa [polyRay_nat] using hmem)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_dist⟩ :=
    exists_pos_dist_of_isCompact_disjoint hK₂_comp hS₂_comp hK₂_disj
  let η₂ : ℝ := min η₁ (δ₂ / (2 * ‖v - u‖))
  have hη₂_pos : 0 < η₂ := lt_min hη₁_pos (div_pos hδ₂_pos (by positivity))
  let strip : ℝ × ℝ → ℂ := fun p ↦ seg u v p.1 + Complex.I * (p.2 : ℂ) * (v - u)
  let RNeg : Set ℂ := strip '' (Set.Icc 0 s_r ×ˢ Set.Ioo (-η₂) 0)
  have hstrip_cont : Continuous strip :=
    ((continuous_seg u v).comp continuous_fst).add
      ((continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const)
  have hRNeg_conn : IsPreconnected RNeg :=
    (isPreconnected_Icc.prod isPreconnected_Ioo).image strip hstrip_cont.continuousOn
  have hRNeg_sub : RNeg ⊆ Cᶜ := by
    rintro z ⟨⟨s', y⟩, ⟨hs', hy⟩, rfl⟩ hzC
    have hdet_neg : det2 (v - u) (strip (s', y) - u) < 0 := by
      dsimp only [strip]; rw [det2_seg_add_perp]
      have : 0 < (-y) * ‖v - u‖ ^ 2 := by nlinarith [hy.2, sq_pos_of_pos hd_pos]
      linarith
    rcases hzC with ⟨t, ht, hteq⟩ | hzβ
    · by_cases ht_ge : ((k₁ + 1 : ℕ) : ℝ) ≤ t
      · have hmemK : strip (s', y) ∈ K₂ := ⟨t, ⟨ht_ge, ht.2⟩, hteq⟩
        have hd_ge := hδ₂_dist _ hmemK (seg u v s') ⟨s', hs', rfl⟩
        have hd_eq : dist (strip (s', y)) (seg u v s') = (-y) * ‖v - u‖ := by
          rw [dist_eq_norm]
          have : strip (s', y) - seg u v s' = Complex.I * (y : ℂ) * (v - u) := by simp [strip]
          rw [this, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_neg hy.2]
        have hη_le : η₂ ≤ δ₂ / (2 * ‖v - u‖) := min_le_right _ _
        have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖v - u‖)).mp hη_le
        have : (-y) * ‖v - u‖ < δ₂ / 2 := by nlinarith [hy.1]
        linarith
      · have ht2 : t ≤ (k₁ : ℝ) + 1 := by
          have : ((k₁ + 1 : ℕ) : ℝ) = (k₁ : ℝ) + 1 := by push_cast; ring
          linarith [lt_of_not_ge ht_ge]
        have hseg_t := polyRay_eq_seg (P := P) ht.1 ht2
        rw [← hteq, hseg_t, det2_seg_affine] at hdet_neg
        have hdir := (hc.cross_dir k₁ hk₁ ⟨s₁, hs₁, hPk₁.symm⟩).2
        have h0 : det2 (v - u) (P k₁ - u) = 0 := by rw [hPk₁]; exact det2_seg_sub u v s₁
        rw [h0, mul_zero, zero_add] at hdet_neg
        have h1 : 0 ≤ t - (k₁ : ℝ) := sub_nonneg.mpr ht.1
        nlinarith
    · rw [hseg_eq] at hzβ; obtain ⟨s'', _, hs''⟩ := hzβ
      rw [← hs'', det2_seg_sub] at hdet_neg; exact lt_irrefl 0 hdet_neg
  let ε₁ : ℝ := min ε₀ (η₂ / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε₀_pos (half_pos hη₂_pos)
  let bNeg : ℂ := strip (s_m, -ε₁)
  have hbNeg_RNeg : bNeg ∈ RNeg :=
    ⟨(s_m, -ε₁), ⟨⟨by linarith [hs₁.1, hsm_lt.1], hsm_le_sr⟩,
      ⟨by linarith [min_le_right ε₀ (η₂ / 2)], by linarith⟩⟩, rfl⟩
  have hvert_conn : IsPreconnected ((fun y : ℝ ↦ strip (s_m, -y)) '' Set.Icc ε₁ ε₀) :=
    isPreconnected_Icc.image _
      (hstrip_cont.comp (continuous_const.prodMk continuous_id.neg)).continuousOn
  have hvert_sub : (fun y : ℝ ↦ strip (s_m, -y)) '' Set.Icc ε₁ ε₀ ⊆ Cᶜ := by
    rintro _ ⟨y, hy, rfl⟩ hC
    have hy_pos : 0 < y := lt_of_lt_of_le hε₁_pos hy.1
    have hball : strip (s_m, -y) ∈ Metric.ball m r₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : strip (s_m, -y) - m = -(Complex.I * (y : ℂ) * (v - u)) := by
        simp [strip, m]
      rw [h1, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hy_pos]
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖v - u‖)).mp hη₁_le
      have : ε₀ * ‖v - u‖ ≤ r₀ / 4 := by dsimp [ε₀]; linarith
      nlinarith [hy.2]
    have him := (hline _ hball).mp hC
    rw [← det2_eq_star_mul_im] at him
    have h1 : strip (s_m, -y) - m = ((-y : ℝ) : ℂ) * (Complex.I * (v - u)) := by
      simp [strip, m]; ring
    rw [h1, det2_smul_right, det2_I_mul_self] at him
    have : 0 < y * ‖v - u‖ ^ 2 := by positivity
    linarith
  have haNeg_vert : aNeg ∈ (fun y : ℝ ↦ strip (s_m, -y)) '' Set.Icc ε₁ ε₀ :=
    ⟨ε₀, ⟨min_le_left _ _, le_rfl⟩, by simp [aNeg, strip, ε₀]; ring⟩
  have hbNeg_vert : bNeg ∈ (fun y : ℝ ↦ strip (s_m, -y)) '' Set.Icc ε₁ ε₀ :=
    ⟨ε₁, ⟨le_rfl, min_le_left _ _⟩, rfl⟩
  have hbNeg_comp : bNeg ∈ connectedComponentIn Cᶜ aNeg :=
    hvert_conn.subset_connectedComponentIn haNeg_vert hvert_sub hbNeg_vert
  have hRNeg_comp : RNeg ⊆ connectedComponentIn Cᶜ aNeg := by
    rw [connectedComponentIn_eq hbNeg_comp]
    exact hRNeg_conn.subset_connectedComponentIn hbNeg_RNeg hRNeg_sub
  have hdir_k := (hc.cross_dir k hk ⟨s, ⟨hs.1, lt_trans hs.2 hs₂.2⟩, hPk.symm⟩).1
  obtain ⟨x, y, hdecomp, hy_eq⟩ := complex_decomp_along (q := P (k - 1) - P k) hd_ne
  have hdet_eq : det2 (v - u) (P (k - 1) - P k) = det2 (v - u) (P (k - 1) - u) := by
    have : P (k - 1) - P k = (P (k - 1) - u) - (P k - u) := by ring
    rw [this, det2_sub_right, hPk, det2_seg_sub, sub_zero]
  have hy_neg : y < 0 := by
    rw [hy_eq, hdet_eq]; exact div_neg_of_neg_of_pos hdir_k (by positivity)
  let δt : ℝ := min (1 / 2)
    (min (η₂ / (2 * (-y))) (min s (s_r - s) / (2 * (|x| + 1))))
  have hδt_pos : 0 < δt :=
    lt_min (by norm_num) (lt_min (div_pos hη₂_pos (by linarith))
      (div_pos (lt_min hs.1 (sub_pos.mpr hs_lt_sr)) (by positivity)))
  have hδt_le_half : δt ≤ 1 / 2 := min_le_left _ _
  refine ⟨(k : ℝ) - δt, ⟨by linarith, by linarith⟩, ?_⟩
  apply hRNeg_comp
  have hδt_le1 : δt ≤ 1 := by linarith
  have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have : k - 1 + 1 = k := by omega
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
    linarith
  have hray : polyRay P ((k : ℝ) - δt) = strip (s + δt * x, δt * y) := by
    rw [polyRay_eq_seg (k := k - 1) (by linarith) (by linarith)]
    have hsub : (k : ℝ) - δt - ((k - 1 : ℕ) : ℝ) = 1 - δt := by linarith
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hsub, hk_eq]
    have hlin : seg (P (k - 1)) (P k) (1 - δt) = P k + (δt : ℂ) * (P (k - 1) - P k) := by
      simp [seg]; ring
    rw [hlin, hdecomp, hPk]; simp only [strip, seg]; push_cast; ring
  rw [hray]
  have hδt_y : -η₂ < δt * y := by
    have h1 : δt ≤ η₂ / (2 * (-y)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (-y))).mp h1
    linarith
  have hδt_x : δt * |x| < min s (s_r - s) := by
    have h1 : δt ≤ min s (s_r - s) / (2 * (|x| + 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|x| + 1))).mp h1
    have h3 : 0 < min s (s_r - s) := lt_min hs.1 (sub_pos.mpr hs_lt_sr)
    nlinarith [abs_nonneg x]
  have hax : -(δt * |x|) ≤ δt * x ∧ δt * x ≤ δt * |x| := by
    constructor
    · have := neg_abs_le x; nlinarith
    · have := le_abs_self x; nlinarith
  refine ⟨(s + δt * x, δt * y),
    ⟨⟨?_, ?_⟩, ⟨hδt_y, mul_neg_of_pos_of_neg hδt_pos hy_neg⟩⟩, rfl⟩
  · linarith [min_le_left s (s_r - s)]
  · linarith [min_le_right s (s_r - s)]

/-- Core Jordan-separation package for consecutive crossings `k₁ < k₂` with `s₁ < s₂`:
produces the Jordan curve `C = polyRay P [k₁, k₂] ∪ [P k₁, P k₂]`, separated test points
`aPos, aNeg`, and convex strips `RPos ⊆ Cᶜ` (connecting `aPos` to `(P k₂, P (k₂ + 1))`) and
`RNeg ⊆ Cᶜ` (connecting `aNeg` to `(P (k - 1), P k)` for any crossing `k` with `s < s₂`). -/
private lemma jordan_consec_strips {P : ℕ → ℂ} {u v : ℂ}
    (hinj : Set.InjOn (polyRay P) (Set.Ici (0 : ℝ))) (hc : CrossingEdge P u v)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ < k₂)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hPk₁ : P k₁ = seg u v s₁) (hPk₂ : P k₂ = seg u v s₂) (hs₁₂ : s₁ < s₂)
    (hconsec : ∀ k, k₁ < k → k < k₂ → P k ∉ seg u v '' Set.Icc (0 : ℝ) 1) :
    let C : Set ℂ :=
      polyRay P '' Set.Icc (k₁ : ℝ) (k₂ : ℝ) ∪
        seg (P k₁) (P k₂) '' Set.Icc (0 : ℝ) 1
    ∃ aPos aNeg : ℂ,
      aPos ∈ Cᶜ ∧ aNeg ∈ Cᶜ ∧ aNeg ∉ connectedComponentIn Cᶜ aPos ∧
      (∃ t ∈ Set.Ioo (k₂ : ℝ) ((k₂ : ℝ) + 1),
        polyRay P t ∈ connectedComponentIn Cᶜ aPos) ∧
      (∀ (k : ℕ) (s : ℝ), 1 ≤ k → s ∈ Set.Ioo (0 : ℝ) s₂ → P k = seg u v s →
        ∃ t ∈ Set.Ioo ((k : ℝ) - 1) (k : ℝ),
          polyRay P t ∈ connectedComponentIn Cᶜ aNeg) := by
  intro C
  have hd_ne : v - u ≠ 0 := sub_ne_zero.mpr hc.ne.symm
  have hd_pos : 0 < ‖v - u‖ := norm_pos_iff.mpr hd_ne
  have hPne : P k₁ ≠ P k₂ := by
    rw [hPk₁, hPk₂]; exact fun h ↦ hs₁₂.ne (seg_injective hc.ne h)
  have hseg_sub : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      seg (P k₁) (P k₂) r = seg u v (s₁ + r * (s₂ - s₁)) := by
    intro r _
    simp only [hPk₁, hPk₂, seg]; push_cast; ring
  have hseg_eq : seg (P k₁) (P k₂) '' Set.Icc (0 : ℝ) 1 = seg u v '' Set.Icc s₁ s₂ := by
    ext z; constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨s₁ + r * (s₂ - s₁), ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩,
        (hseg_sub r hr).symm⟩
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      let r := (s - s₁) / (s₂ - s₁)
      have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr hs₁₂).le,
          (div_le_one (sub_pos.mpr hs₁₂)).mpr (by linarith)⟩
      refine ⟨r, hr, ?_⟩
      rw [hseg_sub r hr]
      congr 1; dsimp only [r]; field_simp [(sub_pos.mpr hs₁₂).ne']; ring
  -- 1. Build Jordan curve `C = range α ∪ range β`.
  let α : Path (P k₁) (P k₂) := polyPath P hk₁₂.le
  let β : Path (P k₁) (P k₂) := segPath (P k₁) (P k₂)
  have hC_eq : Set.range α ∪ Set.range β = C := by
    rw [range_polyPath, range_segPath]
  have hmeet : Set.range α ∩ Set.range β = {P k₁, P k₂} := by
    ext z; constructor
    · rintro ⟨hzα, hzβ⟩
      rw [range_polyPath] at hzα; rw [range_segPath, hseg_eq] at hzβ
      obtain ⟨t, ht, rfl⟩ := hzα
      obtain ⟨s, hs, hs_eq⟩ := hzβ
      have hmem : polyRay P t ∈ seg u v '' Set.Icc (0 : ℝ) 1 :=
        ⟨s, ⟨by linarith [hs₁.1, hs.1], by linarith [hs₂.2, hs.2]⟩, hs_eq⟩
      obtain ⟨k, _, rfl, _, _, _⟩ :=
        hc.hits_at_pos_nat t (le_trans (Nat.cast_nonneg k₁) ht.1) hmem
      have hk_ge : k₁ ≤ k := Nat.cast_le.mp ht.1
      have hk_le : k ≤ k₂ := Nat.cast_le.mp ht.2
      rw [polyRay_nat]
      rcases eq_or_lt_of_le hk_ge with rfl | hlt1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hk_le with rfl | hlt2
        · exact Or.inr rfl
        · exact (hconsec k hlt1 hlt2 (by simpa [polyRay_nat] using hmem)).elim
    · rintro (rfl | rfl)
      · exact ⟨⟨0, α.source⟩, ⟨0, β.source⟩⟩
      · exact ⟨⟨1, α.target⟩, ⟨1, β.target⟩⟩
  have hC_jordan : TauCeti.IsJordanCurve C := by
    rw [← hC_eq]
    exact TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair
      (injective_polyPath hinj hk₁₂) (injective_segPath hPne) hmeet
  -- 2. Midpoint separation via TauCeti.
  let s_m : ℝ := (s₁ + s₂) / 2
  let m : ℂ := seg u v s_m
  have hsm_lt : s₁ < s_m ∧ s_m < s₂ :=
    ⟨by dsimp [s_m]; linarith, by dsimp [s_m]; linarith⟩
  have hα_compact : IsCompact (polyRay P '' Set.Icc (k₁ : ℝ) (k₂ : ℝ)) :=
    isCompact_Icc.image_of_continuousOn
      ((continuousOn_polyRay P).mono fun t ht ↦ le_trans (Nat.cast_nonneg k₁) ht.1)
  have hm_not_α : m ∉ polyRay P '' Set.Icc (k₁ : ℝ) (k₂ : ℝ) := by
    intro hm
    have hmβ : m ∈ Set.range β := by
      rw [range_segPath, hseg_eq]; exact ⟨s_m, ⟨hsm_lt.1.le, hsm_lt.2.le⟩, rfl⟩
    have hm_pair : m ∈ ({P k₁, P k₂} : Set ℂ) := by
      rw [← hmeet]; exact ⟨by rwa [range_polyPath], hmβ⟩
    rcases hm_pair with h1 | h2
    · exact hsm_lt.1.ne' (seg_injective hc.ne (h1.trans hPk₁))
    · exact hsm_lt.2.ne (seg_injective hc.ne (h2.trans hPk₂))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
    Metric.isOpen_iff.mp hα_compact.isClosed.isOpen_compl m hm_not_α
  let r₀ : ℝ := min r₁ ((s₂ - s₁) / 2 * ‖v - u‖)
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos (mul_pos (by linarith) hd_pos)
  have hline : ∀ z ∈ Metric.ball m r₀, z ∈ C ↔ (star (v - u) * (z - m)).im = 0 := by
    intro z hz
    have hz1 : z ∈ Metric.ball m r₁ := Metric.ball_subset_ball (min_le_left _ _) hz
    have hz_not_α : z ∉ polyRay P '' Set.Icc (k₁ : ℝ) (k₂ : ℝ) := hr₁_sub hz1
    have hzm : det2 (v - u) (z - m) = det2 (v - u) (z - u) := by
      have : z - m = (z - u) - (m - u) := by ring
      rw [this, det2_sub_right, det2_seg_sub, sub_zero]
    rw [← det2_eq_star_mul_im, hzm]
    constructor
    · rintro (hzα | hzβ)
      · exact (hz_not_α hzα).elim
      · rw [hseg_eq] at hzβ; obtain ⟨s, _, rfl⟩ := hzβ; exact det2_seg_sub u v s
    · intro h0
      right; rw [hseg_eq]
      rw [← hzm] at h0
      obtain ⟨t, ht⟩ := det2_line_param hd_ne h0
      have hdist : |t| * ‖v - u‖ < (s₂ - s₁) / 2 * ‖v - u‖ := by
        have hlt : ‖z - m‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hlt2 : ‖z - m‖ < (s₂ - s₁) / 2 * ‖v - u‖ :=
          lt_of_lt_of_le hlt (min_le_right _ _)
        rwa [ht, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hlt2
      have htabs : |t| < (s₂ - s₁) / 2 := (mul_lt_mul_iff_left₀ hd_pos).mp hdist
      have htb := abs_lt.mp htabs
      refine ⟨s_m + t, ⟨by dsimp [s_m]; linarith, by dsimp [s_m]; linarith⟩, ?_⟩
      have : z = m + (t : ℂ) * (v - u) := eq_add_of_sub_eq' ht
      rw [this]; simp only [m, seg]; push_cast; ring
  -- 3. Compact separation for upper strip `RPos` along `[s_m, 1]`.
  let K₁ : Set ℂ := polyRay P '' Set.Icc (k₁ : ℝ) ((k₂ - 1 : ℕ) : ℝ)
  let S₁ : Set ℂ := seg u v '' Set.Icc s_m 1
  have hK₁_comp : IsCompact K₁ :=
    isCompact_Icc.image_of_continuousOn
      ((continuousOn_polyRay P).mono fun t ht ↦ le_trans (Nat.cast_nonneg k₁) ht.1)
  have hS₁_comp : IsCompact S₁ := isCompact_Icc.image (continuous_seg u v)
  have hK₁_disj : Disjoint K₁ S₁ := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, hseq⟩
    have hmem : polyRay P t ∈ seg u v '' Set.Icc (0 : ℝ) 1 :=
      ⟨s, ⟨by linarith [hs₁.1, hsm_lt.1, hs.1], hs.2⟩, hseq⟩
    obtain ⟨k, _, rfl, _, _, _⟩ :=
      hc.hits_at_pos_nat t (le_trans (Nat.cast_nonneg k₁) ht.1) hmem
    have hk_ge : k₁ ≤ k := Nat.cast_le.mp ht.1
    have hk_le : k ≤ k₂ - 1 := Nat.cast_le.mp ht.2
    rcases eq_or_lt_of_le hk_ge with rfl | hlt
    · rw [polyRay_nat, hPk₁] at hseq
      have := seg_injective hc.ne hseq
      linarith [hsm_lt.1, hs.1]
    · exact hconsec k hlt (by omega) (by simpa [polyRay_nat] using hmem)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_dist⟩ :=
    exists_pos_dist_of_isCompact_disjoint hK₁_comp hS₁_comp hK₁_disj
  -- 4. Choose test points `aPos, aNeg` inside `ball m r₀` and inside the strips.
  let η₁ : ℝ := min (r₀ / (2 * ‖v - u‖)) (δ₁ / (2 * ‖v - u‖))
  have hη₁_pos : 0 < η₁ :=
    lt_min (div_pos hr₀_pos (by positivity)) (div_pos hδ₁_pos (by positivity))
  let ε₀ : ℝ := η₁ / 2
  have hε₀_pos : 0 < ε₀ := half_pos hη₁_pos
  let aPos : ℂ := m + Complex.I * (ε₀ : ℂ) * (v - u)
  let aNeg : ℂ := m - Complex.I * (ε₀ : ℂ) * (v - u)
  have haPos_ball : aPos ∈ Metric.ball m r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : aPos - m = Complex.I * (ε₀ : ℂ) * (v - u) := by simp [aPos]
    rw [h1, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε₀_pos]
    have hle : η₁ ≤ r₀ / (2 * ‖v - u‖) := min_le_left _ _
    have : ε₀ * ‖v - u‖ ≤ r₀ / 4 := by
      dsimp only [ε₀]
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖v - u‖)).mp hle
      linarith
    linarith
  have haNeg_ball : aNeg ∈ Metric.ball m r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : aNeg - m = -(Complex.I * (ε₀ : ℂ) * (v - u)) := by simp [aNeg]
    rw [h1, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hε₀_pos]
    have hle : η₁ ≤ r₀ / (2 * ‖v - u‖) := min_le_left _ _
    have : ε₀ * ‖v - u‖ ≤ r₀ / 4 := by
      dsimp only [ε₀]
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖v - u‖)).mp hle
      linarith
    linarith
  have haPos_im : 0 < (star (v - u) * (aPos - m)).im := by
    rw [← det2_eq_star_mul_im]
    have h1 : aPos - m = (ε₀ : ℂ) * (Complex.I * (v - u)) := by simp [aPos]; ring
    rw [h1, det2_smul_right, det2_I_mul_self]; positivity
  have haNeg_im : (star (v - u) * (aNeg - m)).im < 0 := by
    rw [← det2_eq_star_mul_im]
    have h1 : aNeg - m = ((-ε₀ : ℝ) : ℂ) * (Complex.I * (v - u)) := by simp [aNeg]; ring
    rw [h1, det2_smul_right, det2_I_mul_self]
    have : 0 < ε₀ * ‖v - u‖ ^ 2 := by positivity
    linarith
  have haPos_compl : aPos ∈ Cᶜ := fun h ↦ haPos_im.ne' ((hline aPos haPos_ball).mp h)
  have haNeg_compl : aNeg ∈ Cᶜ := fun h ↦ haNeg_im.ne ((hline aNeg haNeg_ball).mp h)
  have hsep : aNeg ∉ connectedComponentIn Cᶜ aPos :=
    hC_jordan.notMem_connectedComponentIn_of_locally_eq_line hline
      haPos_ball haNeg_ball haPos_im haNeg_im
  refine ⟨aPos, aNeg, haPos_compl, haNeg_compl, hsep, ?_, ?_⟩
  · -- 5. Upper strip `RPos ⊆ Cᶜ` connects `aPos` to `(P k₂, P (k₂ + 1))`.
    let strip : ℝ × ℝ → ℂ := fun p ↦ seg u v p.1 + Complex.I * (p.2 : ℂ) * (v - u)
    let RPos : Set ℂ := strip '' (Set.Icc s_m 1 ×ˢ Set.Ioo 0 η₁)
    have hstrip_cont : Continuous strip :=
      ((continuous_seg u v).comp continuous_fst).add
        ((continuous_const.mul
          (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const)
    have hRPos_conn : IsPreconnected RPos :=
      (isPreconnected_Icc.prod isPreconnected_Ioo).image strip hstrip_cont.continuousOn
    have haPos_RPos : aPos ∈ RPos :=
      ⟨(s_m, ε₀),
        ⟨⟨le_rfl, by linarith [hs₂.2, hsm_lt.2]⟩,
          ⟨hε₀_pos, by dsimp [ε₀]; linarith⟩⟩, rfl⟩
    have hRPos_sub : RPos ⊆ Cᶜ := by
      rintro z ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩ hzC
      have hdet_pos : 0 < det2 (v - u) (strip (s, y) - u) := by
        have hy0 : 0 < y := hy.1
        dsimp only [strip]; rw [det2_seg_add_perp]; positivity
      rcases hzC with ⟨t, ht, hteq⟩ | hzβ
      · by_cases ht_le : t ≤ ((k₂ - 1 : ℕ) : ℝ)
        · have hmemK : strip (s, y) ∈ K₁ := ⟨t, ⟨ht.1, ht_le⟩, hteq⟩
          have hd_ge := hδ₁_dist _ hmemK (seg u v s) ⟨s, hs, rfl⟩
          have hd_eq : dist (strip (s, y)) (seg u v s) = y * ‖v - u‖ := by
            rw [dist_eq_norm]
            have : strip (s, y) - seg u v s = Complex.I * (y : ℂ) * (v - u) := by simp [strip]
            rw [this, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hy.1]
          have hη_le : η₁ ≤ δ₁ / (2 * ‖v - u‖) := min_le_right _ _
          have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖v - u‖)).mp hη_le
          have : y * ‖v - u‖ < δ₁ / 2 := by nlinarith [hy.2]
          linarith
        · have ht1 : ((k₂ - 1 : ℕ) : ℝ) ≤ t := le_of_not_ge ht_le
          have ht2 : t ≤ ((k₂ - 1 : ℕ) : ℝ) + 1 := by
            have : ((k₂ - 1 : ℕ) : ℝ) + 1 = (k₂ : ℝ) := by
              have : k₂ - 1 + 1 = k₂ := by omega
              exact_mod_cast this
            linarith [ht.2]
          have hseg_t := polyRay_eq_seg (P := P) ht1 ht2
          have hlast : k₂ - 1 + 1 = k₂ := by omega
          rw [hlast] at hseg_t
          rw [← hteq, hseg_t, det2_seg_affine] at hdet_pos
          have hdir := (hc.cross_dir k₂ (by omega) ⟨s₂, hs₂, hPk₂.symm⟩).1
          have h0 : det2 (v - u) (P k₂ - u) = 0 := by rw [hPk₂]; exact det2_seg_sub u v s₂
          rw [h0, mul_zero, add_zero] at hdet_pos
          have h1 : 0 ≤ 1 - (t - ((k₂ - 1 : ℕ) : ℝ)) := by linarith
          nlinarith
      · rw [hseg_eq] at hzβ; obtain ⟨s', _, hs'⟩ := hzβ
        rw [← hs', det2_seg_sub] at hdet_pos; exact lt_irrefl 0 hdet_pos
    have hdir2 := (hc.cross_dir k₂ (by omega) ⟨s₂, hs₂, hPk₂.symm⟩).2
    obtain ⟨x, y, hdecomp, hy_eq⟩ := complex_decomp_along (q := P (k₂ + 1) - P k₂) hd_ne
    have hdet_eq : det2 (v - u) (P (k₂ + 1) - P k₂) = det2 (v - u) (P (k₂ + 1) - u) := by
      have : P (k₂ + 1) - P k₂ = (P (k₂ + 1) - u) - (P k₂ - u) := by ring
      rw [this, det2_sub_right, hPk₂, det2_seg_sub, sub_zero]
    have hy_pos : 0 < y := by rw [hy_eq, hdet_eq]; positivity
    let δt : ℝ := min (1 / 2)
      (min (η₁ / (2 * y)) (min (s₂ - s_m) (1 - s₂) / (2 * (|x| + 1))))
    have hδt_pos : 0 < δt :=
      lt_min (by norm_num) (lt_min (div_pos hη₁_pos (by positivity))
        (div_pos (lt_min (sub_pos.mpr hsm_lt.2) (sub_pos.mpr hs₂.2)) (by positivity)))
    have hδt_le_half : δt ≤ 1 / 2 := min_le_left _ _
    refine ⟨(k₂ : ℝ) + δt, ⟨by linarith, by linarith⟩, ?_⟩
    apply hRPos_conn.subset_connectedComponentIn haPos_RPos hRPos_sub
    have hδt_le1 : δt ≤ 1 := by linarith
    have hray : polyRay P ((k₂ : ℝ) + δt) = strip (s₂ + δt * x, δt * y) := by
      rw [polyRay_eq_seg (k := k₂) (by linarith) (by linarith)]
      have hsub : (k₂ : ℝ) + δt - (k₂ : ℝ) = δt := by ring
      rw [hsub]
      simp only [seg, strip]
      rw [hdecomp, hPk₂]
      simp only [seg]; push_cast; ring
    rw [hray]
    have hδt_y : δt * y < η₁ := by
      have h1 : δt ≤ η₁ / (2 * y) := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * y)).mp h1
      linarith
    have hδt_x : δt * |x| < min (s₂ - s_m) (1 - s₂) := by
      have h1 : δt ≤ min (s₂ - s_m) (1 - s₂) / (2 * (|x| + 1)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|x| + 1))).mp h1
      have h3 : 0 < min (s₂ - s_m) (1 - s₂) :=
        lt_min (sub_pos.mpr hsm_lt.2) (sub_pos.mpr hs₂.2)
      nlinarith [abs_nonneg x]
    have hax : -(δt * |x|) ≤ δt * x ∧ δt * x ≤ δt * |x| := by
      constructor
      · have := neg_abs_le x; nlinarith
      · have := le_abs_self x; nlinarith
    refine ⟨(s₂ + δt * x, δt * y),
      ⟨⟨?_, ?_⟩, ⟨mul_pos hδt_pos hy_pos, hδt_y⟩⟩, rfl⟩
    · linarith [min_le_left (s₂ - s_m) (1 - s₂)]
    · linarith [min_le_right (s₂ - s_m) (1 - s₂)]
  · -- 6. Lower strip `RNeg' ⊆ Cᶜ` connects `aNeg` to `(P (k - 1), P k)` for `s < s₂`.
    intro k s hk hs hPk
    exact jordan_lower_strip hc hk₁ hs₁ hs₂ hPk₁ hPk₂ hconsec hsm_lt hη₁_pos
      (min_le_left _ _) hseg_eq hline k s hk hs hPk

/-- **Forward monotonicity of crossings**: if `k₁ < k₂` are consecutive crossings of `[u, v]`
with `s₁ < s₂`, then the next crossing `k₃ > k₂` satisfies `s₂ < s₃`. -/
private lemma next_crossing_gt {P : ℕ → ℂ} {u v : ℂ}
    (hinj : Set.InjOn (polyRay P) (Set.Ici (0 : ℝ))) (hc : CrossingEdge P u v)
    {k₁ k₂ k₃ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ < k₂) (hk₂₃ : k₂ < k₃)
    {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1) (hs₃ : s₃ ∈ Set.Ioo (0 : ℝ) 1)
    (hPk₁ : P k₁ = seg u v s₁) (hPk₂ : P k₂ = seg u v s₂)
    (hPk₃ : P k₃ = seg u v s₃) (hs₁₂ : s₁ < s₂)
    (hconsec12 : ∀ k, k₁ < k → k < k₂ → P k ∉ seg u v '' Set.Icc (0 : ℝ) 1)
    (hconsec23 : ∀ k, k₂ < k → k < k₃ → P k ∉ seg u v '' Set.Icc (0 : ℝ) 1) :
    s₂ < s₃ := by
  by_contra hle
  push Not at hle
  have hs₃₂ : s₃ < s₂ := lt_of_le_of_ne hle fun heq ↦ by
    have hPeq : polyRay P (k₃ : ℝ) = polyRay P (k₂ : ℝ) := by
      rw [polyRay_nat, polyRay_nat, hPk₃, hPk₂, heq]
    have := hinj (Nat.cast_nonneg k₃) (Nat.cast_nonneg k₂) hPeq
    have : k₃ = k₂ := Nat.cast_injective this
    omega
  obtain ⟨aPos, aNeg, _, haNeg, hsep, ⟨tPos, htPos, hmemPos⟩, hRNeg⟩ :=
    jordan_consec_strips hinj hc hk₁ hk₁₂ hs₁ hs₂ hPk₁ hPk₂ hs₁₂ hconsec12
  obtain ⟨tNeg, htNeg, hmemNeg⟩ := hRNeg k₃ s₃ (by omega) ⟨hs₃.1, hs₃₂⟩ hPk₃
  let C : Set ℂ :=
    polyRay P '' Set.Icc (k₁ : ℝ) (k₂ : ℝ) ∪ seg (P k₁) (P k₂) '' Set.Icc (0 : ℝ) 1
  have hIoo_sub : polyRay P '' Set.Ioo (k₂ : ℝ) (k₃ : ℝ) ⊆ Cᶜ := by
    rintro _ ⟨t, ht, rfl⟩ (⟨t', ht', heq⟩ | ⟨r, hr, hreq⟩)
    · have h1 := hinj (le_trans (Nat.cast_nonneg k₂) ht.1.le)
        (le_trans (Nat.cast_nonneg k₁) ht'.1) heq.symm
      linarith [ht.1, ht'.2]
    · have hmem : polyRay P t ∈ seg u v '' Set.Icc (0 : ℝ) 1 := by
        refine ⟨s₁ + r * (s₂ - s₁), ⟨?_, ?_⟩, ?_⟩
        · nlinarith [hs₁.1, hr.1, hs₁₂]
        · nlinarith [hs₂.2, hr.2, hs₁₂]
        · rw [← hreq]; simp [hPk₁, hPk₂, seg]; ring
      obtain ⟨j, _, rfl, _, _, _⟩ :=
        hc.hits_at_pos_nat t (le_trans (Nat.cast_nonneg k₂) ht.1.le) hmem
      exact hconsec23 j (Nat.cast_lt.mp ht.1) (Nat.cast_lt.mp ht.2)
        (by simpa [polyRay_nat] using hmem)
  have hIoo_conn : IsPreconnected (polyRay P '' Set.Ioo (k₂ : ℝ) (k₃ : ℝ)) :=
    isPreconnected_Ioo.image (polyRay P)
      ((continuousOn_polyRay P).mono fun t ht ↦ le_trans (Nat.cast_nonneg k₂) ht.1.le)
  have htPos_in : tPos ∈ Set.Ioo (k₂ : ℝ) (k₃ : ℝ) :=
    ⟨htPos.1, lt_of_lt_of_le htPos.2 (by exact_mod_cast hk₂₃)⟩
  have hk23_real : (k₂ : ℝ) ≤ (k₃ : ℝ) - 1 := by
    have : (k₂ : ℝ) + 1 ≤ (k₃ : ℝ) := by exact_mod_cast hk₂₃
    linarith
  have htNeg_in : tNeg ∈ Set.Ioo (k₂ : ℝ) (k₃ : ℝ) :=
    ⟨lt_of_le_of_lt hk23_real htNeg.1, htNeg.2⟩
  have hlink : polyRay P tNeg ∈ connectedComponentIn Cᶜ aPos := by
    rw [connectedComponentIn_eq hmemPos]
    exact hIoo_conn.subset_connectedComponentIn
      ⟨tPos, htPos_in, rfl⟩ hIoo_sub ⟨tNeg, htNeg_in, rfl⟩
  have : aNeg ∈ connectedComponentIn Cᶜ aPos := by
    rw [connectedComponentIn_eq hlink, ← connectedComponentIn_eq hmemNeg]
    exact mem_connectedComponentIn haNeg
  exact hsep this

/-- **Monotone Crossing Lemma**: Along any injective polygonal ray with `CrossingEdge P u v`,
if `m : ℕ → ℕ` enumerates an infinite sequence of consecutive crossings (at parameters `s r`),
then `s` is either strictly increasing or strictly decreasing; and for every `r`, the Jordan curve
`C_r = polyRay P [m r, m (r + 1)] ∪ [P (m r), P (m (r + 1))]` separates `P k` (`k < m r`) from
`P k` (`k > m (r + 1)`). -/
theorem monotone_crossing_and_separation {P : ℕ → ℂ} {u v : ℂ}
    (hinj : Set.InjOn (polyRay P) (Set.Ici (0 : ℝ))) (hc : CrossingEdge P u v)
    {m : ℕ → ℕ} {s : ℕ → ℝ} (hm_mono : StrictMono m) (hm_pos : ∀ r, 1 ≤ m r)
    (hs_mem : ∀ r, s r ∈ Set.Ioo (0 : ℝ) 1) (hPm : ∀ r, P (m r) = seg u v (s r))
    (hconsec : ∀ k, P k ∈ seg u v '' Set.Icc (0 : ℝ) 1 → ∃ r, m r = k) :
    (StrictMono s ∨ StrictAnti s) ∧
    ∀ r : ℕ,
      let C : Set ℂ :=
        polyRay P '' Set.Icc (m r : ℝ) (m (r + 1) : ℝ) ∪
          seg (P (m r)) (P (m (r + 1))) '' Set.Icc (0 : ℝ) 1
      ∀ k₁ k₂ : ℕ, k₁ < m r → m (r + 1) < k₂ →
        P k₁ ∈ Cᶜ ∧ P k₂ ∈ Cᶜ ∧ P k₁ ∉ connectedComponentIn Cᶜ (P k₂) := by
  have hconsec_between : ∀ r k, m r < k → k < m (r + 1) →
      P k ∉ seg u v '' Set.Icc (0 : ℝ) 1 := by
    intro r k h1 h2 hmem
    obtain ⟨j, rfl⟩ := hconsec k hmem
    have hlt1 : r < j := hm_mono.lt_iff_lt.mp h1
    have hlt2 : j < r + 1 := hm_mono.lt_iff_lt.mp h2
    omega
  have hmono_core : ∀ (P' : ℕ → ℂ) (u' v' : ℂ)
      (hinj' : Set.InjOn (polyRay P') (Set.Ici (0 : ℝ)))
      (hc' : CrossingEdge P' u' v') (s' : ℕ → ℝ) (hs' : ∀ r, s' r ∈ Set.Ioo (0 : ℝ) 1)
      (hPm' : ∀ r, P' (m r) = seg u' v' (s' r))
      (hconsec' : ∀ k, P' k ∈ seg u' v' '' Set.Icc (0 : ℝ) 1 → ∃ r, m r = k)
      (h01 : s' 0 < s' 1),
      StrictMono s' ∧
      ∀ r : ℕ,
        let C : Set ℂ :=
          polyRay P' '' Set.Icc (m r : ℝ) (m (r + 1) : ℝ) ∪
            seg (P' (m r)) (P' (m (r + 1))) '' Set.Icc (0 : ℝ) 1
        ∀ k₁ k₂ : ℕ, k₁ < m r → m (r + 1) < k₂ →
          P' k₁ ∈ Cᶜ ∧ P' k₂ ∈ Cᶜ ∧
            P' k₁ ∉ connectedComponentIn Cᶜ (P' k₂) := by
    intro P' u' v' hinj' hc' s' hs' hPm' hconsec' h01
    have hcb' : ∀ r k, m r < k → k < m (r + 1) →
        P' k ∉ seg u' v' '' Set.Icc (0 : ℝ) 1 := by
      intro r k h1 h2 hmem
      obtain ⟨j, rfl⟩ := hconsec' k hmem
      have := hm_mono.lt_iff_lt.mp h1; have := hm_mono.lt_iff_lt.mp h2; omega
    have hstep : ∀ r, s' r < s' (r + 1) := by
      intro r
      induction r with
      | zero => exact h01
      | succ r ih =>
        exact next_crossing_gt hinj' hc' (hm_pos r) (hm_mono (Nat.lt_succ_self r))
          (hm_mono (Nat.lt_succ_self (r + 1))) (hs' r) (hs' (r + 1)) (hs' (r + 2))
          (hPm' r) (hPm' (r + 1)) (hPm' (r + 2)) ih (hcb' r) (hcb' (r + 1))
    have hs_mono : StrictMono s' := strictMono_nat_of_lt_succ hstep
    refine ⟨hs_mono, fun r ↦ ?_⟩
    intro C k₁ k₂ hk₁ hk₂
    obtain ⟨aPos, aNeg, _, haNeg, hsep, ⟨tPos, htPos, hmemPos⟩, hRNeg⟩ :=
      jordan_consec_strips hinj' hc' (hm_pos r) (hm_mono (Nat.lt_succ_self r))
        (hs' r) (hs' (r + 1)) (hPm' r) (hPm' (r + 1)) (hstep r) (hcb' r)
    obtain ⟨tNeg, htNeg, hmemNeg⟩ :=
      hRNeg (m r) (s' r) (hm_pos r) ⟨(hs' r).1, hstep r⟩ (hPm' r)
    have hpre_sub : polyRay P' '' Set.Ico (0 : ℝ) (m r : ℝ) ⊆ Cᶜ := by
      rintro _ ⟨t, ht, rfl⟩ (⟨t', ht', heq⟩ | ⟨q, hq, hqeq⟩)
      · have := hinj' ht.1 (le_trans (Nat.cast_nonneg _) ht'.1) heq.symm; linarith [ht.2, ht'.1]
      · have hmem : polyRay P' t ∈ seg u' v' '' Set.Icc (0 : ℝ) 1 := by
          refine ⟨s' r + q * (s' (r + 1) - s' r), ⟨?_, ?_⟩, ?_⟩
          · nlinarith [(hs' r).1, hq.1, hstep r]
          · nlinarith [(hs' (r + 1)).2, hq.2, hstep r]
          · rw [← hqeq]; simp [hPm' r, hPm' (r + 1), seg]; ring
        obtain ⟨j, _, rfl, _, _, _⟩ := hc'.hits_at_pos_nat t ht.1 hmem
        obtain ⟨i, rfl⟩ := hconsec' j (by simpa [polyRay_nat] using hmem)
        have hi : i < r := hm_mono.lt_iff_lt.mp (Nat.cast_lt.mp ht.2)
        have hsi : s' i < s' r := hs_mono hi
        have hseq : seg u' v' (s' i) = seg u' v' (s' r + q * (s' (r + 1) - s' r)) := by
          rw [← hPm' i, ← polyRay_nat P' (m i), ← hqeq]
          simp [hPm' r, hPm' (r + 1), seg]; ring
        have := seg_injective hc'.ne hseq
        nlinarith [hq.1, hstep r]
    have hsuf_sub : polyRay P' '' Set.Ioi (m (r + 1) : ℝ) ⊆ Cᶜ := by
      rintro _ ⟨t, ht, rfl⟩ (⟨t', ht', heq⟩ | ⟨q, hq, hqeq⟩)
      · have hteq := hinj' (le_trans (Nat.cast_nonneg _) (le_of_lt ht))
          (le_trans (Nat.cast_nonneg _) ht'.1) heq.symm
        have ht_gt : (m (r + 1) : ℝ) < t := ht
        linarith [ht_gt, ht'.2]
      · have hmem : polyRay P' t ∈ seg u' v' '' Set.Icc (0 : ℝ) 1 := by
          refine ⟨s' r + q * (s' (r + 1) - s' r), ⟨?_, ?_⟩, ?_⟩
          · nlinarith [(hs' r).1, hq.1, hstep r]
          · nlinarith [(hs' (r + 1)).2, hq.2, hstep r]
          · rw [← hqeq]; simp [hPm' r, hPm' (r + 1), seg]; ring
        obtain ⟨j, _, rfl, _, _, _⟩ :=
          hc'.hits_at_pos_nat t (le_trans (Nat.cast_nonneg _) (le_of_lt ht)) hmem
        obtain ⟨i, rfl⟩ := hconsec' j (by simpa [polyRay_nat] using hmem)
        have hi : r + 1 < i := hm_mono.lt_iff_lt.mp (Nat.cast_lt.mp ht)
        have hsi : s' (r + 1) < s' i := hs_mono hi
        have hseq : seg u' v' (s' i) = seg u' v' (s' r + q * (s' (r + 1) - s' r)) := by
          rw [← hPm' i, ← polyRay_nat P' (m i), ← hqeq]
          simp [hPm' r, hPm' (r + 1), seg]; ring
        have := seg_injective hc'.ne hseq
        nlinarith [hq.2, hstep r]
    have hpre_conn : IsPreconnected (polyRay P' '' Set.Ico (0 : ℝ) (m r : ℝ)) :=
      isPreconnected_Ico.image (polyRay P') ((continuousOn_polyRay P').mono fun _ ht ↦ ht.1)
    have hsuf_conn : IsPreconnected (polyRay P' '' Set.Ioi (m (r + 1) : ℝ)) :=
      isPreconnected_Ioi.image (polyRay P')
        ((continuousOn_polyRay P').mono fun _ ht ↦ le_trans (Nat.cast_nonneg _) (le_of_lt ht))
    have htNeg_pre : tNeg ∈ Set.Ico (0 : ℝ) (m r : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm_pos r
      exact ⟨by linarith [htNeg.1], htNeg.2⟩
    have hPk₁_mem : P' k₁ ∈ polyRay P' '' Set.Ico (0 : ℝ) (m r : ℝ) :=
      ⟨(k₁ : ℝ), ⟨Nat.cast_nonneg k₁, Nat.cast_lt.mpr hk₁⟩, polyRay_nat P' k₁⟩
    have hPk₂_mem : P' k₂ ∈ polyRay P' '' Set.Ioi (m (r + 1) : ℝ) :=
      ⟨(k₂ : ℝ), Nat.cast_lt.mpr hk₂, polyRay_nat P' k₂⟩
    have hPk₁_comp : P' k₁ ∈ connectedComponentIn Cᶜ aNeg := by
      rw [connectedComponentIn_eq hmemNeg]
      exact hpre_conn.subset_connectedComponentIn ⟨tNeg, htNeg_pre, rfl⟩ hpre_sub hPk₁_mem
    have hPk₂_comp : P' k₂ ∈ connectedComponentIn Cᶜ aPos := by
      rw [connectedComponentIn_eq hmemPos]
      exact hsuf_conn.subset_connectedComponentIn ⟨tPos, htPos.1, rfl⟩ hsuf_sub hPk₂_mem
    refine ⟨hpre_sub hPk₁_mem, hsuf_sub hPk₂_mem, fun h ↦ hsep ?_⟩
    have h' : P' k₁ ∈ connectedComponentIn Cᶜ (P' k₂) := h
    rw [← connectedComponentIn_eq hPk₂_comp] at h'
    have haNeg' : aNeg ∈ Cᶜ := haNeg
    change aNeg ∈ connectedComponentIn Cᶜ aPos
    rw [connectedComponentIn_eq h', ← connectedComponentIn_eq hPk₁_comp]
    exact mem_connectedComponentIn haNeg'
  have hne01 : s 0 ≠ s 1 := fun heq ↦ by
    have hPeq : polyRay P (m 0 : ℝ) = polyRay P (m 1 : ℝ) := by
      rw [polyRay_nat, polyRay_nat, hPm 0, hPm 1, heq]
    have := Nat.cast_injective (hinj (Nat.cast_nonneg _) (Nat.cast_nonneg _) hPeq)
    exact (hm_mono (Nat.lt_succ_self 0)).ne this
  rcases lt_or_gt_of_ne hne01 with hlt | hgt
  · obtain ⟨hsm, hsep⟩ := hmono_core P u v hinj hc s hs_mem hPm hconsec hlt
    exact ⟨Or.inl hsm, hsep⟩
  · let P' : ℕ → ℂ := fun k ↦ star (P k)
    let s' : ℕ → ℝ := fun r ↦ 1 - s r
    have hinj' : Set.InjOn (polyRay P') (Set.Ici (0 : ℝ)) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
      rw [polyRay_star, polyRay_star] at heq
      exact hinj ht₁ ht₂ (star_injective heq)
    have hPm' : ∀ r, P' (m r) = seg (star v) (star u) (s' r) := fun r ↦ by
      simp only [P', s', seg_star, hPm r]
    have hconsec' : ∀ k, P' k ∈ seg (star v) (star u) '' Set.Icc (0 : ℝ) 1 →
        ∃ r, m r = k := by
      rintro k ⟨q, hq, hqeq⟩
      apply hconsec k
      refine ⟨1 - q, ⟨by linarith [hq.2], by linarith [hq.1]⟩, ?_⟩
      apply star_injective; rw [← seg_star]; simpa [P'] using hqeq
    obtain ⟨hsm', hsep'⟩ := hmono_core P' (star v) (star u) hinj' hc.conj_rev s'
      (fun r ↦ ⟨by linarith [(hs_mem r).2], by linarith [(hs_mem r).1]⟩)
      hPm' hconsec' (by dsimp [s']; linarith)
    refine ⟨Or.inr (fun r₁ r₂ hlt' ↦ by have := hsm' hlt'; dsimp [s'] at this; linarith),
      fun r ↦ ?_⟩
    intro C k₁ k₂ hk₁ hk₂
    obtain ⟨h1', h2', hsep_k⟩ := hsep' r k₁ k₂ hk₁ hk₂
    let C' : Set ℂ := polyRay P' '' Set.Icc (m r : ℝ) (m (r + 1) : ℝ) ∪
      seg (P' (m r)) (P' (m (r + 1))) '' Set.Icc (0 : ℝ) 1
    have hC'_eq : C' = star '' C := by
      ext z; constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨q, hq, rfl⟩)
        · exact ⟨polyRay P t, Or.inl ⟨t, ht, rfl⟩, (polyRay_star P t).symm⟩
        · refine ⟨seg (P (m r)) (P (m (r + 1))) q, Or.inr ⟨q, hq, rfl⟩, ?_⟩
          simp [P', seg, star_add, star_mul, star_sub]; ring
      · rintro ⟨w, (⟨t, ht, rfl⟩ | ⟨q, hq, rfl⟩), rfl⟩
        · exact Or.inl ⟨t, ht, polyRay_star P t⟩
        · refine Or.inr ⟨q, hq, ?_⟩
          simp [P', seg, star_add, star_mul, star_sub]; ring
    have hC'_compl : C'ᶜ = star '' Cᶜ := by
      ext z; constructor
      · intro hz; refine ⟨star z, fun h ↦ hz ?_, star_star z⟩
        rw [hC'_eq]; exact ⟨star z, h, star_star z⟩
      · rintro ⟨w, hw, rfl⟩ hz; rw [hC'_eq] at hz
        obtain ⟨w', hw', heq⟩ := hz
        exact hw (star_injective heq ▸ hw')
    have hstar_cont : Continuous (star : ℂ → ℂ) := Complex.continuous_conj
    have h1 : P k₁ ∈ Cᶜ := fun h ↦ by
      have h1'' : P' k₁ ∈ C'ᶜ := h1'
      exact h1'' (by rw [hC'_eq]; exact ⟨P k₁, h, rfl⟩)
    have h2 : P k₂ ∈ Cᶜ := fun h ↦ by
      have h2'' : P' k₂ ∈ C'ᶜ := h2'
      exact h2'' (by rw [hC'_eq]; exact ⟨P k₂, h, rfl⟩)
    refine ⟨h1, h2, fun h ↦ hsep_k ?_⟩
    have himg :
        star '' connectedComponentIn Cᶜ (P k₂) ⊆ connectedComponentIn C'ᶜ (P' k₂) :=
      (isPreconnected_connectedComponentIn.image star
        hstar_cont.continuousOn).subset_connectedComponentIn
        ⟨P k₂, mem_connectedComponentIn h2, rfl⟩
        (by rw [hC'_compl]; exact Set.image_mono (connectedComponentIn_subset _ _))
    exact himg ⟨P k₁, h, rfl⟩

/-- **Simple Return Loop Lemma**: Between two consecutive crossings `k₁ < k₂` of an edge `e*`,
no other disjoint edge `e'` can be crossed more than once. -/
theorem simple_return_loop {P : ℕ → ℂ} {u₁ v₁ u₂ v₂ : ℂ}
    (hinj : Set.InjOn (polyRay P) (Set.Ici (0 : ℝ)))
    (hc₁ : CrossingEdge P u₁ v₁) (hc₂ : CrossingEdge P u₂ v₂)
    (hdisj : Disjoint (seg u₁ v₁ '' Set.Ioo (0 : ℝ) 1) (seg u₂ v₂ '' Set.Ioo (0 : ℝ) 1))
    {k₁ k₂ : ℕ}
    (hPk₁ : P k₁ ∈ seg u₁ v₁ '' Set.Ioo (0 : ℝ) 1)
    (hPk₂ : P k₂ ∈ seg u₁ v₁ '' Set.Ioo (0 : ℝ) 1)
    (hconsec₁ : ∀ k, k₁ < k → k < k₂ → P k ∉ seg u₁ v₁ '' Set.Icc (0 : ℝ) 1)
    {j₁ j₂ : ℕ} (hj₁ : k₁ < j₁) (hj₁₂ : j₁ < j₂) (hj₂ : j₂ < k₂)
    (hPj₁ : P j₁ ∈ seg u₂ v₂ '' Set.Ioo (0 : ℝ) 1)
    (hPj₂ : P j₂ ∈ seg u₂ v₂ '' Set.Ioo (0 : ℝ) 1) :
    False := by
  classical
  let hit₂ : ℕ → Prop := fun k ↦ P k ∈ seg u₂ v₂ '' Set.Icc (0 : ℝ) 1
  have hseg1_sub :
      seg (P k₁) (P k₂) '' Set.Icc (0 : ℝ) 1 ⊆ seg u₁ v₁ '' Set.Ioo (0 : ℝ) 1 := by
    obtain ⟨a₁, ha₁, h1⟩ := hPk₁
    obtain ⟨a₂, ha₂, h2⟩ := hPk₂
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨(1 - r) * a₁ + r * a₂, ⟨?_, ?_⟩, ?_⟩
    · rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · simpa using ha₁.1
      · have h_1 : 0 ≤ (1 - r) * a₁ := mul_nonneg (sub_nonneg.mpr hr.2) ha₁.1.le
        have h_2 : 0 < r * a₂ := mul_pos hr0 ha₂.1
        linarith
    · rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · simpa using ha₁.2
      · have h_1 : 0 ≤ (1 - r) * (1 - a₁) :=
          mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr ha₁.2.le)
        have h_2 : 0 < r * (1 - a₂) := mul_pos hr0 (sub_pos.mpr ha₂.2)
        linarith
    · simp [← h1, ← h2, seg]; ring
  let S : Finset ℕ := (Finset.range (k₂ + 1)).filter (fun k ↦ hit₂ k)
  let L : List ℕ := S.sort (· ≤ ·)
  have hL_le : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := S.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle := List.pairwise_iff_getElem.mp hL_le i j hi hj hij
    have hne : L[i] ≠ L[j] := fun h ↦ hij.ne ((hL_nodup.getElem_inj_iff).mp h)
    exact lt_of_le_of_ne hle hne
  have hL_mem : ∀ k, k ∈ L ↔ k ≤ k₂ ∧ hit₂ k := fun k ↦ by
    simp [L, S]
  have hj₁_in : j₁ ∈ L :=
    (hL_mem j₁).mpr ⟨by omega, Set.image_mono Set.Ioo_subset_Icc_self hPj₁⟩
  have hj₂_in : j₂ ∈ L :=
    (hL_mem j₂).mpr ⟨by omega, Set.image_mono Set.Ioo_subset_Icc_self hPj₂⟩
  have hL_ge2 : 2 ≤ L.length := by
    obtain ⟨i₁, hi₁, hget1⟩ := List.mem_iff_getElem.mp hj₁_in
    obtain ⟨i₂, hi₂, hget2⟩ := List.mem_iff_getElem.mp hj₂_in
    have hne_i : i₁ ≠ i₂ := fun h ↦ by subst h; omega
    omega
  have hL_param : ∀ i (hi : i < L.length),
      1 ≤ L[i] ∧ ∃ s ∈ Set.Ioo (0 : ℝ) 1, P L[i] = seg u₂ v₂ s := fun i hi ↦ by
    have hhit : hit₂ L[i] := ((hL_mem L[i]).mp (List.getElem_mem hi)).2
    obtain ⟨k, hk1, heq, s, hs, hPk⟩ :=
      hc₂.hits_at_pos_nat (L[i] : ℝ) (Nat.cast_nonneg _)
        (by simpa [hit₂, polyRay_nat] using hhit)
    have : k = L[i] := Nat.cast_injective heq.symm
    subst this
    exact ⟨hk1, s, hs, hPk⟩
  choose hL_pos sL hsL_mem hL_Pk using hL_param
  -- Prove `C'` separates `P k₁` from `P k₂` using monotonicity of `sL` along `L`.
  have hsep_fin : ∀ (P' : ℕ → ℂ) (u' v' : ℂ)
      (hinj' : Set.InjOn (polyRay P') (Set.Ici (0 : ℝ)))
      (hc' : CrossingEdge P' u' v')
      (sL' : ∀ i, i < L.length → ℝ)
      (hsL' : ∀ i (hi : i < L.length), sL' i hi ∈ Set.Ioo (0 : ℝ) 1)
      (hPL' : ∀ i (hi : i < L.length), P' L[i] = seg u' v' (sL' i hi))
      (hL_mem' : ∀ k, k ≤ k₂ → P' k ∈ seg u' v' '' Set.Icc (0 : ℝ) 1 → k ∈ L)
      (h01 : sL' 0 (by omega) < sL' 1 (by omega))
      (i₀ : ℕ) (hi₀ : i₀ + 1 < L.length)
      (hli1 : k₁ < L[i₀]) (hli2 : L[i₀ + 1] < k₂),
      let C' : Set ℂ :=
        polyRay P' '' Set.Icc (L[i₀] : ℝ) (L[i₀ + 1] : ℝ) ∪
          seg (P' L[i₀]) (P' L[i₀ + 1]) '' Set.Icc (0 : ℝ) 1
      P' k₁ ∉ connectedComponentIn C'ᶜ (P' k₂) := by
    intro P' u' v' hinj' hc' sL' hsL' hPL' hL_mem' h01 i₀ hi₀ hli1 hli2 C'
    have hcb' : ∀ i (hi : i + 1 < L.length) k, L[i] < k → k < L[i + 1] →
        P' k ∉ seg u' v' '' Set.Icc (0 : ℝ) 1 := by
      intro i hi k h1 h2 hhit
      have hk_le : k ≤ k₂ :=
        le_trans (le_of_lt h2) ((hL_mem L[i + 1]).mp (List.getElem_mem hi)).1
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hL_mem' k hk_le hhit)
      have hlt1 : i < j := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt'
        · exact lt_irrefl _ h1
        · exact (lt_trans h1
            (List.pairwise_iff_getElem.mp hL_sorted j i hj (by omega) hlt')).false
      have hlt2 : j < i + 1 := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt'
        · exact lt_irrefl _ h2
        · exact (lt_trans h2 (List.pairwise_iff_getElem.mp hL_sorted (i + 1) j hi hj hlt')).false
      omega
    have hstep' : ∀ i (hi : i + 1 < L.length), sL' i (by omega) < sL' (i + 1) hi := by
      intro i
      induction i with
      | zero => intro _; exact h01
      | succ i ih =>
        intro hi
        exact next_crossing_gt hinj' hc' (hL_pos i (by omega))
          (List.pairwise_iff_getElem.mp hL_sorted i (i + 1) (by omega) (by omega)
            (Nat.lt_succ_self i))
          (List.pairwise_iff_getElem.mp hL_sorted (i + 1) (i + 2) (by omega) hi
            (Nat.lt_succ_self _))
          (hsL' i (by omega)) (hsL' (i + 1) (by omega)) (hsL' (i + 2) hi)
          (hPL' i (by omega)) (hPL' (i + 1) (by omega)) (hPL' (i + 2) hi)
          (ih (by omega)) (hcb' i (by omega)) (hcb' (i + 1) hi)
    have hmono' : ∀ i j (hi : i < L.length) (hj : j < L.length),
        i < j → sL' i hi < sL' j hj := by
      intro i j hi hj hij
      induction j with
      | zero => omega
      | succ j ih =>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
        · exact hstep' i hj
        · exact lt_trans (ih (by omega) hlt) (hstep' j hj)
    obtain ⟨aPos, aNeg, _, haNeg, hsep, ⟨tPos, htPos, hmemPos⟩, hRNeg⟩ :=
      jordan_consec_strips hinj' hc' (hL_pos i₀ (by omega))
        (List.pairwise_iff_getElem.mp hL_sorted i₀ (i₀ + 1) (by omega) hi₀
          (Nat.lt_succ_self i₀))
        (hsL' i₀ (by omega)) (hsL' (i₀ + 1) hi₀)
        (hPL' i₀ (by omega)) (hPL' (i₀ + 1) hi₀) (hstep' i₀ hi₀) (hcb' i₀ hi₀)
    obtain ⟨tNeg, htNeg, hmemNeg⟩ :=
      hRNeg L[i₀] (sL' i₀ (by omega)) (hL_pos i₀ (by omega))
        ⟨(hsL' i₀ (by omega)).1, hstep' i₀ hi₀⟩ (hPL' i₀ (by omega))
    have hpre_sub : polyRay P' '' Set.Ico (0 : ℝ) (L[i₀] : ℝ) ⊆ C'ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ (⟨t', ht', heq⟩ | ⟨q, hq, hqeq⟩)
      · have := hinj' ht.1 (le_trans (Nat.cast_nonneg _) ht'.1) heq.symm; linarith [ht.2, ht'.1]
      · have hmem : polyRay P' t ∈ seg u' v' '' Set.Icc (0 : ℝ) 1 := by
          refine ⟨sL' i₀ (by omega) + q * (sL' (i₀ + 1) hi₀ - sL' i₀ (by omega)),
            ⟨?_, ?_⟩, ?_⟩
          · nlinarith [(hsL' i₀ (by omega)).1, hq.1, hstep' i₀ hi₀]
          · nlinarith [(hsL' (i₀ + 1) hi₀).2, hq.2, hstep' i₀ hi₀]
          · rw [← hqeq]; simp [hPL' i₀ (by omega), hPL' (i₀ + 1) hi₀, seg]; ring
        obtain ⟨k, _, rfl, _, _, _⟩ := hc'.hits_at_pos_nat t ht.1 hmem
        have hk_lt : k < L[i₀] := Nat.cast_lt.mp ht.2
        have hk_le : k ≤ k₂ := by
          have := ((hL_mem L[i₀]).mp (List.getElem_mem (by omega))).1; omega
        obtain ⟨j, hj, rfl⟩ :=
          List.mem_iff_getElem.mp (hL_mem' k hk_le (by simpa [polyRay_nat] using hmem))
        have hj_lt : j < i₀ := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hlt'
          · exact lt_irrefl _ hk_lt
          · exact (lt_trans hk_lt
              (List.pairwise_iff_getElem.mp hL_sorted i₀ j (by omega) hj hlt')).false
        have hsj := hmono' j i₀ hj (by omega) hj_lt
        have hseq : seg u' v' (sL' j hj) =
            seg u' v' (sL' i₀ (by omega) + q * (sL' (i₀ + 1) hi₀ - sL' i₀ (by omega))) := by
          rw [← hPL' j hj, ← polyRay_nat P' L[j], ← hqeq]
          simp [hPL' i₀ (by omega), hPL' (i₀ + 1) hi₀, seg]; ring
        have := seg_injective hc'.ne hseq
        nlinarith [hq.1, hstep' i₀ hi₀]
    have hsuf_sub : polyRay P' '' Set.Ioc (L[i₀ + 1] : ℝ) (k₂ : ℝ) ⊆ C'ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ (⟨t', ht', heq⟩ | ⟨q, hq, hqeq⟩)
      · have := hinj' (le_trans (Nat.cast_nonneg _) (le_of_lt ht.1))
          (le_trans (Nat.cast_nonneg _) ht'.1) heq.symm
        linarith [ht.1, ht'.2]
      · have hmem : polyRay P' t ∈ seg u' v' '' Set.Icc (0 : ℝ) 1 := by
          refine ⟨sL' i₀ (by omega) + q * (sL' (i₀ + 1) hi₀ - sL' i₀ (by omega)),
            ⟨?_, ?_⟩, ?_⟩
          · nlinarith [(hsL' i₀ (by omega)).1, hq.1, hstep' i₀ hi₀]
          · nlinarith [(hsL' (i₀ + 1) hi₀).2, hq.2, hstep' i₀ hi₀]
          · rw [← hqeq]; simp [hPL' i₀ (by omega), hPL' (i₀ + 1) hi₀, seg]; ring
        obtain ⟨k, _, rfl, _, _, _⟩ :=
          hc'.hits_at_pos_nat t (le_trans (Nat.cast_nonneg _) (le_of_lt ht.1)) hmem
        have hk_gt : L[i₀ + 1] < k := Nat.cast_lt.mp ht.1
        have hk_le : k ≤ k₂ := Nat.cast_le.mp ht.2
        obtain ⟨j, hj, rfl⟩ :=
          List.mem_iff_getElem.mp (hL_mem' k hk_le (by simpa [polyRay_nat] using hmem))
        have hj_gt : i₀ + 1 < j := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hlt'
          · exact lt_irrefl _ hk_gt
          · exact (lt_trans hk_gt
              (List.pairwise_iff_getElem.mp hL_sorted j (i₀ + 1) hj hi₀ hlt')).false
        have hsj := hmono' (i₀ + 1) j hi₀ hj hj_gt
        have hseq : seg u' v' (sL' j hj) =
            seg u' v' (sL' i₀ (by omega) + q * (sL' (i₀ + 1) hi₀ - sL' i₀ (by omega))) := by
          rw [← hPL' j hj, ← polyRay_nat P' L[j], ← hqeq]
          simp [hPL' i₀ (by omega), hPL' (i₀ + 1) hi₀, seg]; ring
        have := seg_injective hc'.ne hseq
        nlinarith [hq.2, hstep' i₀ hi₀]
    have hpre_conn : IsPreconnected (polyRay P' '' Set.Ico (0 : ℝ) (L[i₀] : ℝ)) :=
      isPreconnected_Ico.image (polyRay P') ((continuousOn_polyRay P').mono fun _ ht ↦ ht.1)
    have hsuf_conn : IsPreconnected (polyRay P' '' Set.Ioc (L[i₀ + 1] : ℝ) (k₂ : ℝ)) :=
      isPreconnected_Ioc.image (polyRay P')
        ((continuousOn_polyRay P').mono fun _ ht ↦ le_trans (Nat.cast_nonneg _) (le_of_lt ht.1))
    have htNeg_pre : tNeg ∈ Set.Ico (0 : ℝ) (L[i₀] : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (L[i₀] : ℝ) := by exact_mod_cast hL_pos i₀ (by omega)
      exact ⟨by linarith [htNeg.1], htNeg.2⟩
    have htPos_suf : tPos ∈ Set.Ioc (L[i₀ + 1] : ℝ) (k₂ : ℝ) :=
      ⟨htPos.1, le_trans htPos.2.le (by exact_mod_cast hli2)⟩
    have hPk₁_comp : P' k₁ ∈ connectedComponentIn C'ᶜ aNeg := by
      rw [connectedComponentIn_eq hmemNeg]
      exact hpre_conn.subset_connectedComponentIn ⟨tNeg, htNeg_pre, rfl⟩ hpre_sub
        ⟨(k₁ : ℝ), ⟨Nat.cast_nonneg k₁, Nat.cast_lt.mpr hli1⟩, polyRay_nat P' k₁⟩
    have hPk₂_comp : P' k₂ ∈ connectedComponentIn C'ᶜ aPos := by
      rw [connectedComponentIn_eq hmemPos]
      exact hsuf_conn.subset_connectedComponentIn ⟨tPos, htPos_suf, rfl⟩ hsuf_sub
        ⟨(k₂ : ℝ), ⟨Nat.cast_lt.mpr hli2, le_rfl⟩, polyRay_nat P' k₂⟩
    intro h
    apply hsep
    have h' : P' k₁ ∈ connectedComponentIn C'ᶜ (P' k₂) := h
    rw [← connectedComponentIn_eq hPk₂_comp] at h'
    have haNeg' : aNeg ∈ C'ᶜ := haNeg
    change aNeg ∈ connectedComponentIn C'ᶜ aPos
    rw [connectedComponentIn_eq h', ← connectedComponentIn_eq hPk₁_comp]
    exact mem_connectedComponentIn haNeg'
  -- Find the index `i₀` of `j₁` in `L`, so `L[i₀] = j₁` and `L[i₀ + 1] = j₂_pos`.
  obtain ⟨i₀, hi₀_lt, hLi₀⟩ := List.mem_iff_getElem.mp hj₁_in
  obtain ⟨i₂, hi₂_lt, hLi₂⟩ := List.mem_iff_getElem.mp hj₂_in
  have hi₀_lt_i₂ : i₀ < i₂ := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt'
    · omega
    · have := List.pairwise_iff_getElem.mp hL_sorted i₂ i₀ hi₂_lt hi₀_lt hlt'; omega
  have hi₀_next : i₀ + 1 < L.length := by omega
  have hLi₀1_lt : L[i₀ + 1] < k₂ := by
    have hle : L[i₀ + 1] ≤ L[i₂] := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi₀_lt_i₂) with rfl | hlt'
      · exact le_rfl
      · exact le_of_lt
          (List.pairwise_iff_getElem.mp hL_sorted (i₀ + 1) i₂ hi₀_next hi₂_lt hlt')
    omega
  have hli1 : k₁ < L[i₀] := by omega
  let C' : Set ℂ :=
    polyRay P '' Set.Icc (L[i₀] : ℝ) (L[i₀ + 1] : ℝ) ∪
      seg (P L[i₀]) (P L[i₀ + 1]) '' Set.Icc (0 : ℝ) 1
  -- Show `[P k₁, P k₂] ⊆ C'ᶜ`!
  have hseg1_disj : seg (P k₁) (P k₂) '' Set.Icc (0 : ℝ) 1 ⊆ C'ᶜ := by
    rintro z hz (⟨t, ht, hteq⟩ | ⟨q, hq, hqeq⟩)
    · have hz1 : z ∈ seg u₁ v₁ '' Set.Ioo (0 : ℝ) 1 := hseg1_sub hz
      have hmem1 : polyRay P t ∈ seg u₁ v₁ '' Set.Icc (0 : ℝ) 1 := by
        rw [hteq]; exact Set.image_mono Set.Ioo_subset_Icc_self hz1
      obtain ⟨k, _, rfl, _, _, _⟩ :=
        hc₁.hits_at_pos_nat t (le_trans (Nat.cast_nonneg _) ht.1) hmem1
      have hk_ge : L[i₀] ≤ k := Nat.cast_le.mp ht.1
      have hk_le : k ≤ L[i₀ + 1] := Nat.cast_le.mp ht.2
      exact hconsec₁ k (by omega) (by omega) (by simpa [polyRay_nat] using hmem1)
    · have hz1 : z ∈ seg u₁ v₁ '' Set.Ioo (0 : ℝ) 1 := hseg1_sub hz
      have hz2 : z ∈ seg u₂ v₂ '' Set.Ioo (0 : ℝ) 1 := by
        refine ⟨(1 - q) * sL i₀ hi₀_lt + q * sL (i₀ + 1) hi₀_next, ⟨?_, ?_⟩, ?_⟩
        · have ha := (hsL_mem i₀ hi₀_lt).1
          have hb := (hsL_mem (i₀ + 1) hi₀_next).1
          rcases eq_or_lt_of_le hq.1 with rfl | hqp
          · linarith
          · nlinarith [hq.2]
        · have ha := (hsL_mem i₀ hi₀_lt).2
          have hb := (hsL_mem (i₀ + 1) hi₀_next).2
          rcases eq_or_lt_of_le hq.1 with rfl | hqp
          · linarith
          · nlinarith [hq.2]
        · rw [← hqeq]
          simp [hL_Pk i₀ hi₀_lt, hL_Pk (i₀ + 1) hi₀_next, seg]; ring
      exact Set.disjoint_left.mp hdisj hz1 hz2
  have hconn1 : P k₁ ∈ connectedComponentIn C'ᶜ (P k₂) :=
    (isPreconnected_Icc.image (seg (P k₁) (P k₂))
      (continuous_seg _ _).continuousOn).subset_connectedComponentIn
      ⟨1, ⟨zero_le_one, le_rfl⟩, seg_one _ _⟩ hseg1_disj
      ⟨0, ⟨le_rfl, zero_le_one⟩, seg_zero _ _⟩
  -- Contradict `hsep_fin` (directly if `sL 0 < sL 1`, or via `star` if `sL 1 < sL 0`).
  have hne01 : sL 0 (by omega) ≠ sL 1 (by omega) := fun heq ↦ by
    have hPeq : polyRay P (L[0] : ℝ) = polyRay P (L[1] : ℝ) := by
      rw [polyRay_nat, polyRay_nat, hL_Pk 0 (by omega), hL_Pk 1 (by omega), heq]
    have := Nat.cast_injective (hinj (Nat.cast_nonneg _) (Nat.cast_nonneg _) hPeq)
    have hlt := List.pairwise_iff_getElem.mp hL_sorted 0 1 (by omega) (by omega) Nat.zero_lt_one
    omega
  rcases lt_or_gt_of_ne hne01 with hlt | hgt
  · exact hsep_fin P u₂ v₂ hinj hc₂ sL hsL_mem hL_Pk
      (fun k hk1 hk2 ↦ (hL_mem k).mpr ⟨hk1, hk2⟩) hlt i₀ hi₀_next hli1 hLi₀1_lt hconn1
  · let P' : ℕ → ℂ := fun k ↦ star (P k)
    have hinj' : Set.InjOn (polyRay P') (Set.Ici (0 : ℝ)) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
      rw [polyRay_star, polyRay_star] at heq
      exact hinj ht₁ ht₂ (star_injective heq)
    have hsep' := hsep_fin P' (star v₂) (star u₂) hinj' hc₂.conj_rev
      (fun i hi ↦ 1 - sL i hi)
      (fun i hi ↦ ⟨by linarith [(hsL_mem i hi).2], by linarith [(hsL_mem i hi).1]⟩)
      (fun i hi ↦ by simp only [P', seg_star, hL_Pk i hi])
      (fun k hk1 hk2 ↦ by
        obtain ⟨q, hq, hqeq⟩ := hk2
        refine (hL_mem k).mpr ⟨hk1, 1 - q, ⟨by linarith [hq.2], by linarith [hq.1]⟩, ?_⟩
        apply star_injective; rw [← seg_star]; simpa [P'] using hqeq)
      (by linarith) i₀ hi₀_next hli1 hLi₀1_lt
    apply hsep'
    let C'' : Set ℂ := polyRay P' '' Set.Icc (L[i₀] : ℝ) (L[i₀ + 1] : ℝ) ∪
      seg (P' L[i₀]) (P' L[i₀ + 1]) '' Set.Icc (0 : ℝ) 1
    have hC''_eq : C'' = star '' C' := by
      ext z; constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨q, hq, rfl⟩)
        · exact ⟨polyRay P t, Or.inl ⟨t, ht, rfl⟩, (polyRay_star P t).symm⟩
        · refine ⟨seg (P L[i₀]) (P L[i₀ + 1]) q, Or.inr ⟨q, hq, rfl⟩, ?_⟩
          simp [P', seg, star_add, star_mul, star_sub]; ring
      · rintro ⟨w, (⟨t, ht, rfl⟩ | ⟨q, hq, rfl⟩), rfl⟩
        · exact Or.inl ⟨t, ht, polyRay_star P t⟩
        · refine Or.inr ⟨q, hq, ?_⟩
          simp [P', seg, star_add, star_mul, star_sub]; ring
    have hC''_compl : C''ᶜ = star '' C'ᶜ := by
      ext z; constructor
      · intro hz; refine ⟨star z, fun h ↦ hz ?_, star_star z⟩
        rw [hC''_eq]; exact ⟨star z, h, star_star z⟩
      · rintro ⟨w, hw, rfl⟩ hz; rw [hC''_eq] at hz
        obtain ⟨w', hw', heq⟩ := hz; exact hw (star_injective heq ▸ hw')
    have hPk₂_compl : P k₂ ∈ C'ᶜ :=
      hseg1_disj ⟨1, ⟨zero_le_one, le_rfl⟩, seg_one _ _⟩
    have himg :
        star '' connectedComponentIn C'ᶜ (P k₂) ⊆ connectedComponentIn C''ᶜ (P' k₂) :=
      (isPreconnected_connectedComponentIn.image star
        Complex.continuous_conj.continuousOn).subset_connectedComponentIn
        ⟨P k₂, mem_connectedComponentIn hPk₂_compl, rfl⟩
        (by rw [hC''_compl]; exact Set.image_mono (connectedComponentIn_subset _ _))
    exact himg ⟨P k₁, hconn1, rfl⟩

end MonotoneCrossing

end Dynamics
